import Mathlib

/-!
# Canonical adjacency distance versus edge edit distance
Source: https://mathoverflow.net/questions/221066
Credit: @grp06

The matrix norm is the entrywise l1 norm. Halving the adjacency distance
counts disagreements on unordered pairs of distinct vertices. Editing costs
one per edge added or removed, and vertex relabeling is free. A labeler
selects a permutation for each input graph; all the results therefore apply
to nauty with any fixed settings. There is no assumption that its chosen
labels minimize the distance between a specific pair of graphs.

The question specifies no sampling distribution. For iid graphs from any
law P, the mean canonical distance is exactly the sum of 2q(1-q) over
edges, where q is the canonical edge marginal. For independent G(n,p)
graphs put M=choose(n,2) and r=2p(1-p). The nonnegative expected excess
is at most sqrt(2 M r log(n!)) minus twice the sum of (q-p)^2. In
particular the excess per possible edge tends to zero for fixed density.
The estimates use binomial mismatch counts for each fixed permutation;
distances for different permutations need not be independent.

The discrepancy can be forced for every labeler. On four vertices use
the one-edge graph, a perfect matching, a star, a triangle, and a triangle
with a pendant edge. If all six relevant pair distances were attained,
the first edge would belong to the matching, star and triangle, and all
three would lie in the same pendant triangle. No such edge exists. The
finite certificate checks the relabelings on the actual six unordered
edges. It yields an iid law with expected excess at least one and a
strict lower bound even for independent uniform four-vertex graphs.
-/
open Finset
namespace OMA.S_mo_221066
noncomputable section
abbrev Edge (n : ℕ) := {s : Finset (Fin n) // s.card = 2}
abbrev Graph (n : ℕ) := Edge n → Bool
abbrev Labels (n : ℕ) := Graph n → Equiv.Perm (Fin n)
def edgePerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Edge n) where
  toFun e := ⟨e.val.map σ.toEmbedding,by simp [e.property]⟩
  invFun e := ⟨e.val.map σ.symm.toEmbedding,by simp [e.property]⟩
  left_inv e := by ext v; simp
  right_inv e := by ext v; simp
def relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (g : Graph n) : Graph n := fun e => g (edgePerm σ e)
def can {n : ℕ} (L : Labels n) (g : Graph n) := relabel (L g) g
def ham {n : ℕ} (g h : Graph n) : ℝ := ∑ e, if g e = h e then 0 else 1
def edit {n : ℕ} (g h : Graph n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun σ : Equiv.Perm (Fin n) => ham g (relabel σ h))
def expectation {n : ℕ} (P : Graph n → ℝ) (f : Graph n → ℝ) := ∑ g, P g * f g
def pairMean {n : ℕ} (P : Graph n → ℝ) (f : Graph n → Graph n → ℝ) :=
  expectation P (fun g => expectation P (f g))
def matrixMean {n : ℕ} (P : Graph n → ℝ) (L : Labels n) :=
  pairMean P (fun g h => ham (can L g) (can L h))
def gap {n : ℕ} (P : Graph n → ℝ) (L : Labels n) := matrixMean P L - pairMean P edit
def bit (p : ℝ) (b : Bool) := if b then p else 1-p
def er (n : ℕ) (p : ℝ) (g : Graph n) := ∏ e, bit p (g e)
def edgeMass {n : ℕ} (P : Graph n → ℝ) (L : Labels n) (e : Edge n) :=
  expectation P (fun g => if can L g e then 1 else 0)
def bias {n : ℕ} (p : ℝ) (L : Labels n) := 2 * ∑ e, (edgeMass (er n p) L e-p)^2
def edgeCount (n : ℕ) := Fintype.card (Edge n)
def mismatch (p : ℝ) := 2*p*(1-p)
end
end OMA.S_mo_221066
namespace OMA.S_mo_221066
theorem main :
    (∀ n, edgeCount n = n.choose 2) ∧
    (∀ n (L : Labels n) (P : Graph n → ℝ), (∀ g, 0 ≤ P g) → ∑ g, P g = 1 →
      0 ≤ gap P L ∧ matrixMean P L = ∑ i, 2*edgeMass P L i*(1-edgeMass P L i)) ∧
    (∀ n (L : Labels n) (p : ℝ), p ∈ Set.Icc 0 1 →
      matrixMean (er n p) L + bias p L = (edgeCount n:ℝ)*mismatch p ∧
      0 ≤ gap (er n p) L ∧ gap (er n p) L + bias p L ≤
        Real.sqrt (2*Real.log (n.factorial:ℝ)*(edgeCount n:ℝ)*mismatch p)) ∧
    (∀ L : Labels 4, (∃ P : Graph 4 → ℝ, (∀ g, 0 ≤ P g) ∧ ∑ g, P g = 1 ∧
      1 ≤ gap P L) ∧ (1:ℝ)/2048 ≤ gap (er 4 (1/2)) L) := by
  sorry
end OMA.S_mo_221066
