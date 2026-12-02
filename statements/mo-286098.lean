import Mathlib

/-!
# Recognizing affine hyperplane arrangements in a max-plus expression
Source: https://mathoverflow.net/questions/286098
Credit: @grp06

The question identifies the relevant locus with the points of nonlinearity.
We use the complement of the open set of points where the function agrees
locally with an affine function. A hyperplane arrangement is a finite union
of entire proper affine hyperplanes, including the empty union.

The input is a finite lattice expression in affine forms. This includes
max-plus polynomials: addition distributes over max, so sums can be pushed
down to affine leaves. Allowing min also covers signs in signed sums of
maxima, since negation interchanges min and max. The algorithm uses only
finite lists and ordered-field arithmetic on the supplied coefficients.
-/
namespace OMA.S_mo_286098
noncomputable section
abbrev V (n : ℕ) := Fin n → ℝ
structure Row (n : ℕ) where
  c : ℝ
  a : V n
def val {n} (r : Row n) (x : V n) := r.c + ∑ i, r.a i * x i
def zeroSet {n} (r : Row n) := {x : V n | val r x = 0}

inductive Expr (ι : Type) where
  | leaf (i : ι)
  | high (p q : Expr ι)
  | low (p q : Expr ι)
def Expr.eval {ι} (v : ι → ℝ) : Expr ι → ℝ
  | .leaf i => v i
  | .high p q => max (p.eval v) (q.eval v)
  | .low p q => min (p.eval v) (q.eval v)
def value {n m} (a : Fin m → Row n) (e : Expr (Fin m)) (x : V n) :=
  e.eval (fun i => val (a i) x)

def regular {n} (f : V n → ℝ) (x : V n) : Prop :=
  ∃ r : Row n, ∃ U : Set (V n), IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, f y = val r y
def arrangement {n} (f : V n → ℝ) : Prop :=
  ∃ h : List (Row n), (∀ r ∈ h, r.a ≠ 0) ∧
    ∀ x, ¬regular f x ↔ ∃ r ∈ h, x ∈ zeroSet r

def dropRow {n} (r : Row (n+1)) : Row n := ⟨r.c,Fin.tail r.a⟩
def combineRow {n} (l u : Row (n+1)) : Row n :=
  ⟨l.a 0 * u.c - u.a 0 * l.c,fun i => l.a 0 * u.a i.succ - u.a 0 * l.a i.succ⟩
def eliminate {n} (rows : List (Row (n+1))) : List (Row n) :=
  ((rows.filter (fun r => r.a 0 = 0)).map dropRow) ++
    (rows.filter (fun r => 0 < r.a 0)).flatMap (fun l =>
      (rows.filter (fun r => r.a 0 < 0)).map (combineRow l))
def feasible : (n : ℕ) → List (Row n) → Bool
  | 0, rows => rows.all (fun r => 0 ≤ r.c)
  | n+1, rows => feasible n (eliminate rows)

abbrev Table (m : ℕ) := Fin m → Fin m → Bool
def selectLeaf {m} (t : Table m) : Expr (Fin m) → Fin m
  | .leaf i => i
  | .high p q => let i := selectLeaf t p; let j := selectLeaf t q; if t i j then j else i
  | .low p q => let i := selectLeaf t p; let j := selectLeaf t q; if t i j then i else j

def wall {n} (r s : Row n) : Row n := ⟨r.c-s.c,fun i => r.a i-s.a i⟩
def enumerate (ι : Type) [Fintype ι] : List ι := Finset.univ.toList
def pairs (m : ℕ) := enumerate (Fin m × Fin m)

/-- Homogeneous scaling turns every strict inequality into a margin of one.
The first variable is a common scale, constrained to be at least one. -/
def constraints {n m} (a : Fin m → Row n) (t : Table m) : List (Row (n+1)) :=
  ⟨-1,Fin.cons 1 0⟩ :: (pairs m).map fun (i,j) =>
    if t i j then
      let w := wall (a j) (a i)
      ⟨0,Fin.cons w.c w.a⟩
    else
      let w := wall (a i) (a j)
      ⟨-1,Fin.cons w.c w.a⟩

def tables {n m} (a : Fin m → Row n) : List (Table m) :=
  (enumerate (Table m)).filter fun t => feasible (n+1) (constraints a t)
def extendsTable {m} (s t : Table m) : Bool :=
  (pairs m).all fun (i,j) => s i j || !(t i j)
def tie {m} (s : Table m) (ij : Fin m × Fin m) := s ij.1 ij.2 && s ij.2 ij.1
def smoothTable {m} (ts : List (Table m)) (e : Expr (Fin m)) (s : Table m) : Bool :=
  (enumerate (Fin m)).any fun i => ts.all fun t =>
    !(extendsTable s t) || tie t (i,selectLeaf t e)
def fullWalls {n m} (a : Fin m → Row n) (e : Expr (Fin m)) (ts : List (Table m)) :=
  (pairs m).filter fun (i,j) =>
    ((enumerate (Fin n)).any fun k => decide ((a i).a k ≠ (a j).a k)) &&
    ts.all fun t => !(tie t (i,j)) || !(smoothTable ts e t)
def recognize {n m} (a : Fin m → Row n) (e : Expr (Fin m)) : Bool :=
  let ts := tables a
  let ws := fullWalls a e ts
  ts.all fun t => smoothTable ts e t || ws.any (tie t)

/-- The returned list identifies all candidate equality walls lying entirely
in the singular locus. A positive answer recovers the actual arrangement. -/
theorem main : ∀ n m (a : Fin m → Row n) (e : Expr (Fin m)),
    (recognize a e = true ↔ arrangement (value a e)) ∧
    (recognize a e = true → ∀ x, ¬regular (value a e) x ↔
      ∃ ij ∈ fullWalls a e (tables a), x ∈ zeroSet (wall (a ij.1) (a ij.2))) := by
  sorry
end
end OMA.S_mo_286098
