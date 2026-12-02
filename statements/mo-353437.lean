import Mathlib

/-!
# The farthest coupling in squared Wasserstein distance
Source: https://mathoverflow.net/questions/353437
Credit: @grp06

The outer player chooses any coupling of two prescribed marginal laws.
The inner player transports it to a prescribed joint reference law with
squared Euclidean cost. For arbitrary probability measures the sum of the
two marginal transport costs is a lower bound. Independent transport to
the reference gives an upper bound depending only on the two pairs of
marginals. Both bounds use the actual optimization over probability measures.

For three empirical laws with n equal-weight labeled samples, the maximum
is attained by matching the two marginal samples through a permutation s.
For each s solve the ordinary assignment from the pairs (x_i,y_{s(i)})
to the n reference samples. Return the largest of these n! minimum costs.
The theorem allows fractional outer and inner plans. Scaling mass by n
gives the row/column sums in the definitions below. Splitting repeated atoms
among their sample labels leaves the costs unchanged. A minimizing three-index
plan at the worst outer coupling can be chosen binary in this normalization.

The proof uses the Birkhoff-von Neumann theorem twice. The optimal inner
cost is bounded above on a mixture by mixing inner plans for its components.
At a permutation coupling all off-graph mass vanishes, leaving the usual
two-index assignment problem. Moving every sample coordinate by at most e
inside the cube changes the answer by at most 4(k₁+k₂)e. This last bound
concerns perturbations of the fixed equal-weight empirical inputs.
-/
open Finset
namespace OMA.S_mo_353437
noncomputable section
abbrev Mass (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Flow (n : ℕ) := Fin n → Fin n → Fin n → ℝ
abbrev Order (n : ℕ) := Equiv.Perm (Fin n)
/-- Variables are masses multiplied by n, so all one-dimensional sums are one. -/
def admits {n : ℕ} (A : Mass n) (B : Flow n) : Prop :=
  (∀ i j k, 0 ≤ B i j k) ∧ (∀ i j, ∑ k, B i j k = A i j) ∧ (∀ k, ∑ i, ∑ j, B i j k = 1)
def bill {n : ℕ} (c B : Flow n) := (∑ i, ∑ j, ∑ k, B i j k * c i j k) / n
def value {n : ℕ} (c : Flow n) (A : Mass n) :=
  sInf {v : ℝ | ∃ B, admits A B ∧ bill c B = v}
def outer {n : ℕ} (c : Flow n) :=
  {v : ℝ | ∃ A ∈ doublyStochastic ℝ (Fin n), value c A = v}
def route {n : ℕ} (c : Flow n) (s t : Order n) :=
  (∑ i, c i (s i) (t i)) / n
def best {n : ℕ} (c : Flow n) (s : Order n) := univ.inf' univ_nonempty (route c s)
def answer {n : ℕ} (c : Flow n) := univ.sup' univ_nonempty (best c)
def graphMass {n : ℕ} (s : Order n) : Mass n := fun i j => if s i=j then 1 else 0
def plan {n : ℕ} (s t : Order n) : Flow n := fun i j k => if s i=j ∧ t i=k then 1 else 0
def costs {n k₁ k₂ : ℕ} (X : Fin n → Fin k₁ → ℝ) (Y : Fin n → Fin k₂ → ℝ)
    (Z₁ : Fin n → Fin k₁ → ℝ) (Z₂ : Fin n → Fin k₂ → ℝ) : Flow n :=
  fun i j k => (∑ l, (X i l-Z₁ k l)^2) + ∑ l, (Y j l-Z₂ k l)^2
end
end OMA.S_mo_353437
open MeasureTheory
open scoped ENNReal
namespace OMA.S_mo_353437
noncomputable section
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
abbrev Couplings (a : Measure X) (b : Measure Y) :=
  {P : Measure (X × Y) // IsProbabilityMeasure P ∧ P.map Prod.fst = a ∧ P.map Prod.snd = b}
def transport (a : Measure X) (b : Measure Y) (c : X × Y → ℝ≥0∞) :=
  ⨅ P : Couplings a b, ∫⁻ z, c z ∂P.val
def sumCost (cx : X × X → ℝ≥0∞) (cy : Y × Y → ℝ≥0∞)
    (z : (X × Y) × (X × Y)) := cx (z.1.1,z.2.1) + cy (z.1.2,z.2.2)
def farthest (a : Measure X) (b : Measure Y) (d : Measure (X × Y))
    (cx : X × X → ℝ≥0∞) (cy : Y × Y → ℝ≥0∞) :=
  ⨆ P : Couplings a b, transport P.val d (sumCost cx cy)
end
end OMA.S_mo_353437
namespace OMA.S_mo_353437
open MeasureTheory
open scoped ENNReal
abbrev Cube (k : ℕ) := Fin k → Set.Icc (0:ℝ) 1
noncomputable def squareCost {k : ℕ} (u : Cube k × Cube k) : ℝ≥0∞ :=
  ENNReal.ofReal (∑ l, ((u.1 l:ℝ) - (u.2 l:ℝ))^2)
theorem main :
  (∀ k l (a : Measure (Cube k)) (b : Measure (Cube l)) (d : Measure (Cube k × Cube l))
     [IsProbabilityMeasure a] [IsProbabilityMeasure b] [IsProbabilityMeasure d],
     transport a (d.map Prod.fst) squareCost + transport b (d.map Prod.snd) squareCost ≤
       farthest a b d squareCost squareCost ∧
     farthest a b d squareCost squareCost ≤
       (∫⁻ z, squareCost z ∂a.prod (d.map Prod.fst)) + (∫⁻ z, squareCost z ∂b.prod (d.map Prod.snd))) ∧
  (∀ n k l, 0 < n → ∀ (X A : Fin n → Fin k → ℝ) (Y B : Fin n → Fin l → ℝ),
    let c := costs X Y A B
    IsGreatest (outer c) (answer c) ∧ ∃ s t : Order n,
      graphMass s ∈ doublyStochastic ℝ (Fin n) ∧ admits (graphMass s) (plan s t) ∧
      bill c (plan s t) = answer c ∧ value c (graphMass s) = answer c) ∧
  (∀ n k l, 0 < n → ∀ (X X' A A' : Fin n → Cube k) (Y Y' B B' : Fin n → Cube l) (e : ℝ),
    (∀ i j, |(X i j:ℝ)-X' i j| ≤ e) → (∀ i j, |(A i j:ℝ)-A' i j| ≤ e) →
    (∀ i j, |(Y i j:ℝ)-Y' i j| ≤ e) → (∀ i j, |(B i j:ℝ)-B' i j| ≤ e) →
    |answer (costs (fun i j => X i j) (fun i j => Y i j) (fun i j => A i j) (fun i j => B i j)) -
      answer (costs (fun i j => X' i j) (fun i j => Y' i j) (fun i j => A' i j) (fun i j => B' i j))| ≤
        ((k:ℝ)+l)*(4*e)) := by
  sorry
end OMA.S_mo_353437
