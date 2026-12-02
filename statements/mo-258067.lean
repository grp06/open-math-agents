import Mathlib

/-!
# Finding a minimum-volume stereographic projection
Source: https://mathoverflow.net/questions/258067
Credit: @grp06

Normalize the sphere by translation and uniform scaling. For a unit pole s,
rotate the tangent plane to a fixed coordinate plane by the Householder
reflection taking s to the first basis vector (the identity when s already
equals it). In these orthonormal coordinates the intersections of the rays
from s with the antipodal tangent plane have coordinates `project`.

The result constructs one finite ordered-field formula per pair of dimensions.
Its free variables are all input coordinates and the proposed pole. Its
solutions are exactly the globally optimal poles. Thus real closed field
quantifier elimination and sample-point construction (for example cylindrical
algebraic decomposition) calculate a pole, or detect an empty solution set.
Coordinates supplied as exact real parameters require exact ordered-field
operations on their generated field. Division below is total with x/0=0 and
can be replaced by a polynomial graph with a separate zero case.
-/
namespace OMA.S_mo_258067
noncomputable section
open Set MeasureTheory
abbrev Vect (k : ℕ) := Fin k → ℝ

def dot {k} (a b : Vect k) := ∑ i, a i * b i
def valid {n m} (p : Fin m → Vect (n+1)) (s : Vect (n+1)) : Prop :=
  dot s s = 1 ∧ ∀ i, p i ≠ s

def project {n} (s p : Vect (n+1)) : Vect n :=
  let u : Vect (n+1) := s - Pi.single 0 1
  let x : Vect (n+1) := s + (2 / (1 - dot s p)) • (p - s)
  fun j => x j.succ - (2 * dot u x / dot u u) * u j.succ

def hullVolume {n m} (p : Fin m → Vect (n+1)) (s : Vect (n+1)) : ℝ :=
  volume.real (convexHull ℝ (Set.range fun i => project s (p i)))

inductive Term (α : Type) where
  | var (i : α)
  | lit (i : ℤ)
  | add (x y : Term α)
  | mul (x y : Term α)
  | neg (x : Term α)
  | div (x y : Term α)

def Term.eval {α} (ρ : α → ℝ) : Term α → ℝ
  | .var i => ρ i
  | .lit z => z
  | .add x y => x.eval ρ + y.eval ρ
  | .mul x y => x.eval ρ * y.eval ρ
  | .neg x => -x.eval ρ
  | .div x y => x.eval ρ / y.eval ρ

/-- Finite first-order formulas. A binder introduces a finite tuple of reals. -/
inductive Formula : Type → Type 1 where
  | le {α} (x y : Term α) : Formula α
  | both {α} (p q : Formula α) : Formula α
  | no {α} (p : Formula α) : Formula α
  | ex {α} (k : ℕ) (p : Formula (Fin k ⊕ α)) : Formula α

def Formula.holds {α} (p : Formula α) (ρ : α → ℝ) : Prop :=
  match p with
  | .le x y => x.eval ρ ≤ y.eval ρ
  | .both a b => a.holds ρ ∧ b.holds ρ
  | .no a => ¬ a.holds ρ
  | .ex k a => ∃ x : Vect k, a.holds (Sum.elim x ρ)

theorem main : ∃ compile : (n m : ℕ) → Formula ((Fin m × Fin (n+1)) ⊕ Fin (n+1)),
    ∀ n m (p : Fin m → Vect (n+1)), (∀ i, dot (p i) (p i) = 1) →
      ∀ s, (compile n m).holds (Sum.elim (fun ij => p ij.1 ij.2) s) ↔
        valid p s ∧ ∀ t, valid p t → hullVolume p s ≤ hullVolume p t := by
  sorry
end
end OMA.S_mo_258067
