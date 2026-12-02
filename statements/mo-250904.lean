import Mathlib

/-!
# Uniform weighted energies of midpoint sine expansions
Source: https://mathoverflow.net/questions/250904
Credit: @grp06

The mesh is the unit square with midpoints (k+1/2)/N in each direction.
The sine frequencies run from 1 through N, including the terminal mode.
The author's formula for gamma/h² and the simplified polynomial weights
lead to different results. We give a characterization for the literal
formula and a sufficient condition directly on the initial function for
the simplified formula. Fits means equality to the given samples on every
node. All energies use the coefficients in that expansion.

For the literal formula we allow any spectrum uniformly bounded below by
a positive multiple of gamma/h² on all sufficiently fine meshes. Exactly
the data vanishing on all sampled nodes satisfy the bound. For continuous
data this means vanishing on the whole closed square.

Voronin and Laevsky, Siberian Electronic Mathematical Reports 12 (2015),
Section 3, DOI 10.17377/semi.2015.12.061, give the mixed finite element
eigenvalue 6 gamma² / ((6-gamma²) h²) and compare its energy to the
simplified expression. We include that comparison to specify which scale
applies. Our regularity result applies to a fixed function before sampling:
a sine series with sum of |a| n²(m+n)³ finite has uniformly bounded
simplified energies even when high frequencies alias into the mesh.
The square of this same sum is a common bound at every mesh size.
-/
open Filter Topology
namespace OMA.S_mo_250904
noncomputable section
abbrev FieldData := ℝ × ℝ → ℝ
abbrev Grid (N : ℕ) := Fin N × Fin N
def freq {N : ℕ} (i : Fin N) : ℕ := i.val+1
def node (N k : ℕ) : ℝ := ((k:ℝ)+1/2)/(N:ℝ)
def wave (m : ℕ) (x : ℝ) := Real.sin (Real.pi * (m:ℝ) * x)
def basis {N : ℕ} (i k : Grid N) : ℝ :=
  wave (freq i.1) (node N k.1) * wave (freq i.2) (node N k.2)
def sample {N : ℕ} (f : FieldData) (k : Grid N) := f (node N k.1, node N k.2)
def fits {N : ℕ} (f : FieldData) (c : Grid N → ℝ) : Prop :=
  ∀ k, sample f k = ∑ i, c i * basis i k
def energy {N : ℕ} (w : Grid N → ℝ) (c : Grid N → ℝ) := ∑ i, (c i)^2 * w i
def bounded (f : FieldData) (weight : (N : ℕ) → Grid N → ℝ) : Prop :=
  ∃ C : ℝ, ∀ N, 0 < N → ∃ c : Grid N → ℝ, fits f c ∧ energy (weight N) c ≤ C
def scale (N m : ℕ) : ℝ := 2*(N:ℝ)^2 * Real.sin (Real.pi * m /(2*N))
def literal (lam : ℕ → ℕ → ℝ) (N : ℕ) (i : Grid N) : ℝ :=
  (lam N (freq i.2))^2 * (lam N (freq i.1) + lam N (freq i.2))^3
def weight (m n : ℕ) : ℝ := (n:ℝ)^4 * ((m:ℝ)^2+(n:ℝ)^2)^3
def simple (N : ℕ) (i : Grid N) := weight (freq i.1) (freq i.2)
def box := Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1
end
end OMA.S_mo_250904

namespace OMA.S_mo_250904
noncomputable section
def cost (m n : ℕ) : ℝ := (n:ℝ)^2 * ((m:ℝ)+n)^3
def expansion (a : ℕ → ℝ) (m n : ℕ → ℕ) : FieldData :=
  fun x => ∑' t, a t * wave (m t) x.1 * wave (n t) x.2
end
end OMA.S_mo_250904

namespace OMA.S_mo_250904
noncomputable def squaredScale (N m : ℕ) : ℝ :=
  (2*(N:ℝ)*Real.sin (Real.pi*m/(2*N)))^2
/-- The Dirichlet spectrum in Voronin and Laevsky, Section 3. -/
noncomputable def femScale (N m : ℕ) : ℝ :=
  6/(6-(2*Real.sin (Real.pi*m/(2*N)))^2) * squaredScale N m
end OMA.S_mo_250904
namespace OMA.S_mo_250904
theorem main :
    (∀ (f : FieldData) (lam : ℕ → ℕ → ℝ) (b : ℝ), 0 < b → ∀ N₀ : ℕ,
      (∀ N ≥ N₀, ∀ m, 1 ≤ m → m ≤ N → b * scale N m ≤ lam N m) →
      (bounded f (literal lam) ↔ ∀ N (k : Grid N), sample f k = 0) ∧
      (ContinuousOn f box → (bounded f (literal lam) ↔ ∀ x ∈ box, f x = 0))) ∧
    (∀ f, bounded f (literal femScale) ↔ bounded f simple) ∧
    (∀ (a : ℕ → ℝ) (m n : ℕ → ℕ), (∀ t, 0 < m t) → (∀ t, 0 < n t) →
      Summable (fun t => |a t| * cost (m t) (n t)) →
      ∀ N, 0 < N → ∃ c : Grid N → ℝ, fits (expansion a m n) c ∧
        energy (simple N) c ≤ (∑' t, |a t| * cost (m t) (n t))^2) := by
  sorry
end OMA.S_mo_250904
