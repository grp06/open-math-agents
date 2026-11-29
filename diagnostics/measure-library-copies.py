"""Time the production source-staging functions on a pinned checkout and compare their files."""
from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
import time

root = Path("upstream").resolve()
check = (root / "tools/check.sh").read_text()
definition = check[check.index("prepare_library() {"):check.index("if ! prepare_library")]
scratch = Path(tempfile.mkdtemp(dir=os.environ["RUNNER_TEMP"]))
entry = scratch / "prepare.sh"
entry.write_text("set -euo pipefail\n" + definition +
                 "prepare_library reductions OMAReductions R_\nprepare_library statements OMAStatements S_\n")
report = {"pin": subprocess.check_output(["git", "-C", root, "rev-parse", "HEAD"], text=True).strip(),
          "files": {d: sum(1 for f in (root/d).glob("*.lean")) for d in ("reductions","statements")},
          "runner_image": os.environ.get("ImageVersion"), "runs":[]}
try:
    for i in range(3):
        work = scratch / f"work{i}"
        work.mkdir()
        t = time.monotonic()
        subprocess.run(["cp","-al",*(root/d for d in ("tools","data","reductions","statements")),work],check=True)
        hardlink_time = time.monotonic() - t
        compiler = scratch / "compiler"
        compiler.mkdir()
        (compiler / "lakefile.toml").write_text("")
        t = time.monotonic()
        subprocess.run(["bash",entry],cwd=compiler,env={**os.environ,"ROOT":str(work)},check=True)
        elapsed = time.monotonic() - t
        # Content and count check every iteration. Normalized name collisions follow the shell's glob order.
        digest = hashlib.sha256()
        count = 0
        for f in sorted(compiler.glob("*/*.lean")):
            digest.update(f.relative_to(compiler).as_posix().encode()+b"\0"+hashlib.sha256(f.read_bytes()).digest())
            count += 1
        report["runs"].append(dict(hardlink_sec=round(hardlink_time,3),compile_source_prep_sec=round(elapsed,3),
                                   digest=digest.hexdigest(),merged_modules=count))
        shutil.rmtree(compiler); shutil.rmtree(work)
    expected = sum(len({re.sub(r"[^A-Za-z0-9]", "_", f.stem) for f in (root / d).glob("*.lean")})
                   for d in ("reductions", "statements"))
    assert len(set(r["digest"] for r in report["runs"])) == 1
    assert expected > 0 and all(r["merged_modules"] == expected for r in report["runs"])
    print(json.dumps(report))
    Path("preparation.json").write_text(json.dumps(report,indent=2)+"\n")
finally:
    shutil.rmtree(scratch)
