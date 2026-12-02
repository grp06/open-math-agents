import Mathlib

/-!
# An exact minimum square k-part-cover of an orthogonal polygon
Source: https://mathoverflow.net/questions/138136
Credit: @grp06

The polygon is given by any nonempty finite rectangular dissection with real
coordinates and positive-area cells. A layout uses positive closed axis-parallel
squares. Its union is exactly the polygon. Each of the k labels occurs, and
squares of different labels have disjoint interiors; boundaries may be shared.
The piece of a label is the union of its squares. Within a piece overlaps are
allowed. An optional connectivity condition requires a traversal of each
piece by successively intersecting squares.

The operations below are finite ordered-real arithmetic algorithms. Eliminate
one linear variable by testing every affine root, midpoints of pairs of roots,
points one unit to either side of each root, and zero. Witness reconstruction
returns actual coordinates. For rational vertices these operations stay rational.
The stock layout splits each cell into k strips and covers every strip by
overlapping squares of its shorter side. Its length bounds the search.

For a unit-height rectangle the two-part optimum is four at width 1, three
at every width strictly between 1 and 2, and the ceiling of the width from 2
onwards. In particular, width 5/4 contradicts the four-square claim in the
source. Two overlapping squares cover an L-shaped piece and a third square
fills the remaining corner.
-/
namespace OMA.S_mo_138136
noncomputable section
abbrev V (n : ℕ) := Fin n → ℝ
structure Row (n : ℕ) where
  c : ℝ
  a : V n
namespace Row
def val {n} (r : Row n) (x : V n) := r.c + ∑ i, r.a i * x i
def const {n} (c : ℝ) : Row n := ⟨c,0⟩
def var {n} (i : Fin n) : Row n := ⟨0,Pi.single i 1⟩
def add {n} (r s : Row n) : Row n := ⟨r.c+s.c,r.a+s.a⟩
def sub {n} (r s : Row n) : Row n := ⟨r.c-s.c,r.a-s.a⟩
def scale {n} (c : ℝ) (r : Row n) : Row n := ⟨c*r.c,fun i => c*r.a i⟩
def lift {n} (r : Row n) : Row (n+1) := ⟨r.c,Fin.cons 0 r.a⟩
def drop {n} (r : Row (n+1)) : Row n := ⟨r.c,Fin.tail r.a⟩
def subst {n} (r : Row (n+1)) (s : Row n) := r.drop.add (s.scale (r.a 0))
def root {n} (r : Row (n+1)) := r.drop.scale (-(r.a 0)⁻¹)
end Row
inductive Formula (n : ℕ) where
  | yes
  | ge (r : Row n)
  | both (p q : Formula n)
  | neg (p : Formula n)
namespace Formula
def test {n} : Formula n → V n → Bool
  | .yes,_ => true
  | .ge r,x => decide (0 ≤ r.val x)
  | .both p q,x => p.test x && q.test x
  | .neg p,x => !(p.test x)
def either {n} (p q : Formula n) := (p.neg.both q.neg).neg
def allF {n} (fs : List (Formula n)) := fs.foldr both yes
def anyF {n} (fs : List (Formula n)) := (allF (fs.map neg)).neg
def leF {n} (r s : Row n) := ge (s.sub r)
def ltF {n} (r s : Row n) := (leF s r).neg
def subst {n} (s : Row n) : Formula (n+1) → Formula n
  | .yes => .yes
  | .ge r => .ge (r.subst s)
  | .both p q => .both (p.subst s) (q.subst s)
  | .neg p => .neg (p.subst s)
def roots {n} : Formula (n+1) → List (Row n)
  | .yes => []
  | .ge r => if r.a 0 = 0 then [] else [r.root]
  | .both p q => p.roots ++ q.roots
  | .neg p => p.roots
def samples {n} (p : Formula (n+1)) : List (Row n) :=
  let rs := p.roots
  [Row.const 0] ++ rs ++ rs.map (fun a => a.sub (Row.const 1)) ++
    rs.map (fun a => a.add (Row.const 1)) ++
    rs.flatMap (fun a => rs.map (fun b => (a.add b).scale (1/2)))
def existsF {n} (p : Formula (n+1)) := anyF (p.samples.map (fun s => p.subst s))
def forallF {n} (p : Formula (n+1)) := p.neg.existsF.neg
def witness : (n : ℕ) → Formula n → Option (V n)
  | 0,p => if p.test 0 then some 0 else none
  | n+1,p => do
    let x ← witness n p.existsF
    let s ← p.samples.find? (fun s => p.test (Fin.cons (s.val x) x))
    return Fin.cons (s.val x) x
end Formula
end
end OMA.S_mo_138136

namespace OMA.S_mo_138136
noncomputable section
structure Box (α : Type) where
  l : α
  r : α
  b : α
  t : α
def Box.map {α β} (a : Box α) (f : α → β) : Box β := ⟨f a.l,f a.r,f a.b,f a.t⟩
def Box.contains (a : Box ℝ) (x y : ℝ) := a.l ≤ x ∧ x ≤ a.r ∧ a.b ≤ y ∧ y ≤ a.t
def Box.separate (a b : Box ℝ) := a.r ≤ b.l ∨ b.r ≤ a.l ∨ a.t ≤ b.b ∨ b.t ≤ a.b
structure Square where
  x : ℝ
  y : ℝ
  side : ℝ
def Square.box (s : Square) : Box ℝ := ⟨s.x,s.x+s.side,s.y,s.y+s.side⟩
abbrev Layout (k n : ℕ) := (Fin n → Fin k) × (Fin n → Square)
def valid {k n} (P : List (Box ℝ)) (L : Layout k n) : Prop :=
  Function.Surjective L.1 ∧ (∀ i, 0 < (L.2 i).side) ∧
  (∀ i j, L.1 i ≠ L.1 j → (L.2 i).box.separate (L.2 j).box) ∧
  ∀ x y, (∃ r ∈ P, r.contains x y) ↔ ∃ i, (L.2 i).box.contains x y

def enum (ι : Type) [Fintype ι] : List ι := Finset.univ.toList
def ix {n} (i : Fin n) : Fin (n+n+n) := (i.castAdd n).castAdd n
def iy {n} (i : Fin n) : Fin (n+n+n) := (Fin.natAdd n i).castAdd n
def iw {n} (i : Fin n) : Fin (n+n+n) := Fin.natAdd (n+n) i
def squareAt {n} (v : V (n+n+n)) (i : Fin n) : Square := ⟨v (ix i),v (iy i),v (iw i)⟩
def squareRows {n} (i : Fin n) : Box (Row (n+n+n)) :=
  let x := Row.var (ix i)
  let y := Row.var (iy i)
  let s := Row.var (iw i)
  ⟨x,x.add s,y,y.add s⟩
def inF {n} (b : Box (Row n)) (x y : Row n) : Formula n :=
  open Formula in allF [leF b.l x,leF x b.r,leF b.b y,leF y b.t]
def apartF {n} (a b : Box (Row n)) : Formula n :=
  open Formula in anyF [leF a.r b.l,leF b.r a.l,leF a.t b.b,leF b.t a.b]
def equivF {n} (p q : Formula n) := (p.neg.either q).both (q.neg.either p)
def coversF {n} (P : List (Box ℝ)) (ss : List (Box (Row n))) : Formula n :=
  let x : Row (n+1+1) := Row.var 0
  let y : Row (n+1+1) := Row.var (Fin.succ 0)
  let a := Formula.anyF (P.map fun r => inF (r.map Row.const) x y)
  let b := Formula.anyF (ss.map fun r => inF (r.map fun v => v.lift.lift) x y)
  (equivF a b).forallF.forallF
def layoutF {k n} (P : List (Box ℝ)) (c : Fin n → Fin k) : Formula (n+n+n) :=
  let ids := enum (Fin n)
  let positive := Formula.allF (ids.map fun i => Formula.ltF (Row.const 0) (Row.var (iw i)))
  let separate := Formula.allF (ids.flatMap fun i =>
    (ids.filter fun j => c i ≠ c j).map fun j => apartF (squareRows i) (squareRows j))
  positive.both (separate.both (coversF P (ids.map squareRows)))
def Box.touches (a b : Box ℝ) := a.l ≤ b.r ∧ b.l ≤ a.r ∧ a.b ≤ b.t ∧ b.b ≤ a.t
/-- Each nonempty color class admits a traversal starting with one square and
adding each subsequent closed square along an intersection with an earlier one. -/
def joined {k n} (L : Layout k n) := ∃ e : Equiv.Perm (Fin n), ∀ i : Fin n,
  (∃ j < i, L.1 (e j) = L.1 (e i)) →
  ∃ j < i, L.1 (e j) = L.1 (e i) ∧ (L.2 (e j)).box.touches (L.2 (e i)).box
def touchF {n} (a b : Box (Row n)) : Formula n :=
  open Formula in allF [leF a.l b.r,leF b.l a.r,leF a.b b.t,leF b.b a.t]
def earlier {n k} (c : Fin n → Fin k) (e : Equiv.Perm (Fin n)) (i : Fin n) :=
  (enum (Fin n)).filter fun j => j < i ∧ c (e j) = c (e i)
def chainF {n k} (c : Fin n → Fin k) : Formula (n+n+n) :=
  Formula.anyF ((enum (Equiv.Perm (Fin n))).map fun e =>
    Formula.allF ((enum (Fin n)).map fun i =>
      let js := earlier c e i
      if js.isEmpty then Formula.yes else Formula.anyF (js.map fun j => touchF (squareRows (e j)) (squareRows (e i)))))
def wanted {k n} (P : List (Box ℝ)) (connected : Bool) (L : Layout k n) :=
  valid P L ∧ (connected = true → joined L)
def condition {k n} (P : List (Box ℝ)) (connected : Bool) (c : Fin n → Fin k) :=
  if connected then (layoutF P c).both (chainF c) else layoutF P c
def solve (P : List (Box ℝ)) (k n : ℕ) (connected : Bool := false) : Option (Layout k n) :=
  ((enum (Fin n → Fin k)).filter fun c => (enum (Fin k)).all (fun j =>
    (enum (Fin n)).any fun i => c i == j)).findSome? fun c =>
      ((condition P connected c).witness (n+n+n)).map (fun v => (c,squareAt v))
def minimum (P : List (Box ℝ)) (k B : ℕ) (connected : Bool := false) : Option ℕ :=
  let ns := (Finset.range (B+1)).filter (fun n => (solve P k n connected).isSome)
  if h : ns.Nonempty then some (ns.min' h) else none
end
end OMA.S_mo_138136

namespace OMA.S_mo_138136
noncomputable section
def Box.positive (b : Box ℝ) := b.l < b.r ∧ b.b < b.t
def dissection (P : List (Box ℝ)) := P ≠ [] ∧ (∀ b ∈ P, b.positive) ∧
  ∀ a ∈ P, ∀ b ∈ P, a ≠ b → a.separate b
def stepX (r : Box ℝ) (k : ℕ) := (r.r-r.l)/k
def slab {k} (r : Box ℝ) (j : Fin k) : Box ℝ :=
  ⟨r.l+j.val*stepX r k,r.l+(j.val+1)*stepX r k,r.b,r.t⟩
def shortSide (r : Box ℝ) := min (r.r-r.l) (r.t-r.b)
def starts (l h s : ℝ) : List ℝ :=
  (List.range (⌈(h-l)/s⌉₊+1)).map fun i : ℕ => min (l+(i:ℝ)*s) (h-s)
def squares (r : Box ℝ) : List Square :=
  let s := shortSide r
  (starts r.l r.r s).flatMap fun x => (starts r.b r.t s).map fun y => ⟨x,y,s⟩
def stock (P : List (Box ℝ)) (k : ℕ) : List (Fin k × Square) :=
  P.flatMap fun r => (enum (Fin k)).flatMap fun j => (squares (slab r j)).map (fun s => (j,s))
def budget (P : List (Box ℝ)) (k : ℕ) := (stock P k).length
end
end OMA.S_mo_138136

namespace OMA.S_mo_138136
noncomputable section
def rectangle (w : ℝ) : List (Box ℝ) := [⟨0,w,0,1⟩]
def twoPartCount (w : ℝ) : ℕ := if w = 1 then 4 else if w < 2 then 3 else ⌈w⌉₊
end
end OMA.S_mo_138136
namespace OMA.S_mo_138136
/-- Without an extra connectivity constraint every positive k has a certified
finite search bound computed directly from the rectangular dissection. The
bounded solver also handles the connected-piece convention, and returns a
globally minimum layout as soon as its budget admits any feasible layout. -/
theorem main :
    (∀ (P : List (Box ℝ)) (k : ℕ), dissection P → 0 < k →
      ∃ m L, minimum P k (budget P k) = some m ∧ solve P k m = some L ∧ valid P L ∧
        ∀ n (C : Layout k n), valid P C → m ≤ n) ∧
    (∀ (P : List (Box ℝ)) (k n : ℕ) (con : Bool),
      ((solve P k n con).isSome ↔ ∃ L : Layout k n, wanted P con L) ∧
      (∀ L, solve P k n con = some L → wanted P con L)) ∧
    (∀ (P : List (Box ℝ)) (k B : ℕ) (con : Bool),
      (∃ n ≤ B, ∃ L : Layout k n, wanted P con L) →
      ∃ m L, minimum P k B con = some m ∧ solve P k m con = some L ∧ wanted P con L ∧
        ∀ n (C : Layout k n), wanted P con C → m ≤ n) ∧
    (∀ w : ℝ, 1 ≤ w → IsLeast {n | ∃ L : Layout 2 n, valid (rectangle w) L} (twoPartCount w)) := by
  sorry
end OMA.S_mo_138136
