import Mathlib

/-!
# Sharp bounds for the error in an updated spectral truncation

Source: https://mathoverflow.net/questions/99611
Credit: @grp06

The k largest eigenvalues are meant in algebraic order. We use the Ky Fan
variational characterization: a top-k orthogonal projector maximizes
tr(PA) among rank-k orthogonal projectors. This permits all choices at a tie.
The truncated matrix is P*A. A real symmetric idempotent has rank equal to
its trace. The squared Frobenius norm is tr(XᵀX).

All certificate tests use the known matrices A, B, and the given truncation
of A. They require no eigendecomposition of A+B. The upper bound can be made
arbitrarily close to the worst actual error over ties. A trial projector Q
and the two positive-semidefinite tests give a certificate for any proposed
bound. These are matrix-arithmetic tests even for repeated eigenvalues.
-/
namespace OMA.S_mo_99611
open Matrix
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def projectors (n k : ℕ) : Set (Mat n) :=
  {P | P.transpose = P ∧ P * P = P ∧ P.trace = (k:ℝ)}

def value {n : ℕ} (P X : Mat n) : ℝ := (P * X).trace

def top {n : ℕ} (k : ℕ) (X P : Mat n) : Prop :=
  P ∈ projectors n k ∧ ∀ Q ∈ projectors n k, value Q X ≤ value P X

def frobSq {n : ℕ} (X : Mat n) : ℝ := (X.transpose * X).trace

def weight {n : ℕ} (C T : Mat n) : Mat n := (C-T)*(C-T) - T*T

def feasible {n : ℕ} (k : ℕ) (C T Q U : Mat n) (t s : ℝ) : Prop :=
  Q ∈ projectors n k ∧ 0 ≤ t ∧ U.PosSemidef ∧
    (U - (weight C T + t • C - s • (1 : Mat n))).PosSemidef

def bound {n : ℕ} (k : ℕ) (C T Q U : Mat n) (t s : ℝ) : ℝ :=
  (T*T).trace + (k:ℝ)*s + U.trace - t*value Q C

theorem main : ∀ (n k : ℕ) (A B P₀ : Mat n), k ≤ n → A.PosSemidef → B.IsHermitian →
    top k A P₀ → (P₀*A).IsHermitian →
    let C := A+B
    let T := P₀*A+B
    (∀ P, top k C P → frobSq (P*C-T) = (T*T).trace + value P (weight C T)) ∧
    (∀ Q U t s, feasible k C T Q U t s → ∀ P, top k C P →
      frobSq (P*C-T) ≤ bound k C T Q U t s) ∧
    ∃ P, top k C P ∧ (∀ R, top k C R → frobSq (R*C-T) ≤ frobSq (P*C-T)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ Q U t s, feasible k C T Q U t s ∧
        bound k C T Q U t s < frobSq (P*C-T) + ε := by
  sorry
end OMA.S_mo_99611
