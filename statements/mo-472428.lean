import Mathlib

/-!
# Enumerating box vertices by their distance to a ray

Source: https://mathoverflow.net/questions/472428
Credit: @grp06

Coordinates are Euclidean. The ray starts inside a nondegenerate axis-aligned
box and has unit direction. All corners, including tied corners, are emitted
once each. We use exact real arithmetic and comparison (the real-RAM model).

A fresh face evaluates at most n+1 corners. A trace visits just the path of
the emitted corner in a sparse binary tree. The work counter charges a unit
for each tree visit, each child-key query and the comparison of two keys.
Each charged action uses polynomial time: evaluating a key of a fresh face
tests n+1 parameters and compares squared distances, each computed from
coordinate sums. Fixed coordinates are stored as at most n updates. Cached
child keys avoid searching either previously explored subtree. The search
can stop after any output.
-/
namespace OMA.S_mo_472428

abbrev Corner (n : ℕ) := Fin n → Bool
abbrev Face (n : ℕ) := Fin n → Option Bool

structure Box (n : ℕ) where
  lo : Fin n → ℝ
  hi : Fin n → ℝ
  origin : Fin n → ℝ
  direction : Fin n → ℝ

def coord {n : ℕ} (B : Box n) (v : Corner n) (i : Fin n) : ℝ :=
  if v i then B.hi i else B.lo i

noncomputable def atTime {n : ℕ} (B : Box n) (v : Corner n) (t : ℝ) : ℝ :=
  ∑ i, (coord B v i - (B.origin i + t * B.direction i))^2

noncomputable def project {n : ℕ} (B : Box n) (v : Corner n) : ℝ :=
  max 0 (∑ i, (coord B v i - B.origin i)*B.direction i)

noncomputable def score {n : ℕ} (B : Box n) (v : Corner n) := atTime B v (project B v)

noncomputable def crossing {n : ℕ} (B : Box n) (i : Fin n) :=
  ((B.lo i + B.hi i)/2 - B.origin i)/B.direction i

/-- At a crossing choose the endpoint approached immediately afterwards. -/
noncomputable def sample {n : ℕ} (B : Box n) (f : Face n) (t : ℝ) : Corner n := fun i =>
  (f i).getD (if 0 < B.direction i then decide (crossing B i ≤ t)
    else if B.direction i < 0 then decide (t < crossing B i)
    else decide ((B.lo i + B.hi i)/2 ≤ B.origin i))

noncomputable def prefer {n : ℕ} (B : Box n) (v w : Corner n) : Corner n :=
  if score B v ≤ score B w then v else w

noncomputable def faceBest {n : ℕ} (B : Box n) (f : Face n) : Corner n :=
  (List.finRange n).foldl (fun acc i => prefer B acc (sample B f (max 0 (crossing B i))))
    (sample B f 0)

inductive Tree (n : ℕ) where
  | fresh
  | empty
  | node (key : Option (Corner n)) (left right : Tree n)

noncomputable def key {n : ℕ} (B : Box n) (f : Face n) : Tree n → Option (Corner n)
  | .fresh => some (faceBest B f)
  | .empty => none
  | .node k _ _ => k

noncomputable def better {n : ℕ} (B : Box n) : Option (Corner n) → Option (Corner n) → Option (Corner n)
  | none, w => w
  | some v, none => some v
  | some v, some w => some (prefer B v w)

def children {n : ℕ} : Tree n → Tree n × Tree n
  | .fresh => (.fresh,.fresh)
  | .empty => (.empty,.empty)
  | .node _ l r => (l,r)

def fix {n : ℕ} (f : Face n) (i : Fin n) (b : Bool) : Face n := Function.update f i (some b)

/-- Remove one emitted vertex, counting one visit, two child-key queries and
one comparison at each internal node. -/
noncomputable def remove {n : ℕ} (B : Box n) (v : Corner n) :
    List (Fin n) → Face n → Tree n → Tree n × ℕ
  | [], _, _ => (.empty,1)
  | i::is, f, tr =>
    let (l,r) := children tr
    let f₀ := fix f i false
    let f₁ := fix f i true
    let ans := if v i then remove B v is f₁ r else remove B v is f₀ l
    let left := if v i then l else ans.1
    let right := if v i then ans.1 else r
    (.node (better B (key B f₀ left) (key B f₁ right)) left right, ans.2 + 4)

def root {n : ℕ} : Face n := fun _ => none

noncomputable def step {n : ℕ} (B : Box n) (tr : Tree n) : Tree n × ℕ :=
  match key B root tr with
  | none => (tr,1)
  | some v =>
    let ans := remove B v (List.finRange n) root tr
    (ans.1, ans.2+1)

noncomputable def state {n : ℕ} (B : Box n) : ℕ → Tree n
  | 0 => .fresh
  | j+1 => (step B (state B j)).1

noncomputable def output {n : ℕ} (B : Box n) (j : ℕ) := key B root (state B j)

/-- The algorithm achieves polynomial delay, enumerates all corners once, and
at every emission minimizes the actual squared distance to the ray among
the unreported corners. The minimizing parameter lies on the ray. -/
theorem main : ∀ (n : ℕ) (B : Box n),
    (∀ i, B.lo i < B.hi i) → (∀ i, B.lo i ≤ B.origin i ∧ B.origin i ≤ B.hi i) →
    (∑ i, B.direction i ^ 2) = 1 →
    (∀ j, (step B (state B j)).2 ≤ 4*n+2) ∧
    (∀ v : Corner n, ∃! j, output B j = some v) ∧
    (∀ j, output B j = none ↔ 2^n ≤ j) ∧
    (∀ j v, output B j = some v → 0 ≤ project B v ∧
      ∀ w : Corner n, (∀ i < j, output B i ≠ some w) →
        ∀ t : ℝ, 0 ≤ t → atTime B v (project B v) ≤ atTime B w t) := by
  sorry

end OMA.S_mo_472428
