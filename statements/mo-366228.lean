import Mathlib

/-!
# A random walk in independent switching scenery
Source: https://mathoverflow.net/questions/366228
Credit: @grp06

A rate-one simple walk on the integers is killed the first time its site has
the opposite sign to its initial site. Each site's initial sign is independently
fair and flips at the times of its own rate-l Poisson process, independently
of the walk. By global sign symmetry the starting sign can be fixed positive.

The mean below is defined by decomposing the elapsed time into the successive
holding intervals of this very walk. At a positive site, the expected time
up to the next jump or killing flip is 1/(1+l). The density for a surviving
jump at time t is exp(-(1+l)t). During this wait the parity of the number of
flips at each other site is independently even with probability
(1+exp(-2lt))/2, by the Poisson parity formula. At a jump the walk chooses
either neighbor uniformly and is killed if its new sign is negative.
For n remaining jumps only sites from -n to n can be read. The old origin
has not flipped on the surviving branch. Summing the nonnegative expected
residence times counts all elapsed time before death.

The right hand side makes no time integration or spin-state enumeration:
each finite subset represents a product of signs. Shift it, erase the known
old origin, and expand the arrival indicator into a constant and a sign.
Each resulting coefficient is divided by 1+l+2l times the cardinality
of its subset (that is, by 1+l+2*l*card). Only empty subsets survive the
initial fair-spin average. For rational rates this is exact rational arithmetic.
-/
open MeasureTheory
namespace OMA.S_mo_366228
noncomputable section
abbrev Spin := ℤ → Bool
abbrev Sites := Finset ℤ
abbrev Term := Sites × ℝ
def window (n : ℕ) : Sites := (Finset.Icc (-(n:ℤ)) (n:ℤ)).erase 0
def flip (x : ℤ) (s : Spin) : Spin := Function.update s x (!s x)
/-- Independent two-state transitions, with mean sign multiplier b at each listed site. -/
def noise (b : ℝ) : List ℤ → (Spin → ℝ) → Spin → ℝ
  | [],f,s => f s
  | x::xs,f,s => (1+b)/2 * noise b xs f s + (1-b)/2 * noise b xs f (flip x s)
def shift (d : ℤ) (s : Spin) : Spin := fun x => if x+d = 0 then true else s (x+d)
def land (f : Spin → ℝ) (s : Spin) : ℝ :=
  ((if s 1 then f (shift 1 s) else 0) + (if s (-1) then f (shift (-1) s) else 0))/2
/-- Expected residence time between the n-th and (n+1)-st jumps, counted only while
the walker has continuously seen its original sign. Position zero is currently positive.
Independent jump and current-site flip clocks give the factor exp(-(1+λ)t).
At a surviving jump the other sites undergo independent telegraph transitions. -/
def residence (l : ℝ) : ℕ → Spin → ℝ
  | 0,_ => 1/(1+l)
  | n+1,s => ∫ t : ℝ in Set.Ioi 0, Real.exp (-(1+l)*t) *
      noise (Real.exp (-2*l*t)) (window (n+1)).toList (land (residence l n)) s
def layer (l : ℝ) (n : ℕ) : ℝ :=
  noise 0 (window n).toList (residence l n) (fun _ => true)
def meanTime (l : ℝ) : ℝ := ∑' n, layer l n
def translate (d : ℤ) (A : Sites) : Sites := (A.image (fun x => x+d)).erase 0
def toggle (x : ℤ) (A : Sites) := if x ∈ A then A.erase x else insert x A
def descend (d : ℤ) (z : Term) : List Term :=
  let B := translate d z.1
  [(B,z.2/4),(toggle d B,z.2/4)]
def arrivals (z : Term) := descend 1 z ++ descend (-1) z
def discount (l : ℝ) (z : Term) : Term := (z.1,z.2/(1+l+2*l*z.1.card))
def terms (l : ℝ) : ℕ → List Term
  | 0 => [(∅,1/(1+l))]
  | n+1 => ((terms l n).flatMap arrivals).map (discount l)
def coeff (l : ℝ) (n : ℕ) :=
  ((terms l n).map (fun z => if z.1 = ∅ then z.2 else 0)).sum
def approx (l : ℝ) (N : ℕ) := ∑ n ∈ Finset.range N, coeff l n
end
end OMA.S_mo_366228
namespace OMA.S_mo_366228
/-- The mean for every positive switching rate, with certified errors for
every finite partial sum. The data-dependent second bound can be smaller. -/
theorem main : ∀ l : ℝ, 0 < l →
    (∀ n, layer l n = coeff l n) ∧ HasSum (coeff l) (meanTime l) ∧ ∀ N,
      0 ≤ meanTime l - approx l N ∧
      meanTime l - approx l N ≤ (1/(1+l))^N/l ∧
      meanTime l - approx l N ≤ ((terms l N).map Prod.snd).sum/(1-1/(1+l)) := by
  sorry
end OMA.S_mo_366228
