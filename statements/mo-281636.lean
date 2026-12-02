import Mathlib

/-!
# Optimal average crossing queries for a fixed knot shadow

Source: https://mathoverflow.net/questions/281636
Credit: @grp06

For a fixed n-crossing projection, number the crossings and encode each over/under resolution
by its Boolean word. Precompute the Boolean unknot label of each complete word, for example by
unknot recognition. Computation other than crossing queries is free in the question. The theorem
works for every resulting table, and for all nonnegative weights of resolutions, including all
priors uniform over distinguishable knot types. The expected cost is total divided by mass when
the mass is positive. Correctness is required on every resolution even when it has zero prior.

The dynamic program returns an optimal tree and its unnormalized cost. Each split fixes a fresh
coordinate. Values can be stored for the at most 3^n partial assignments. The invariant criterion
says when a precomputed invariant determines the recognition table on this particular shadow.
A nontrivial Alexander polynomial certifies knottedness, but equality to 1 does not in general
certify the unknot (for example the Kinoshita–Terasaka knot).

The closure of a two-strand braid with three crossings reduces by cancellation to exponent
-3, -1, 1 or 3. The extremes give the two mirror trefoils; the middle two give unknots. A
three-curl unknot projection has the same crossing count and always resolves to the unknot by
three Reidemeister I moves. The finite examples below encode these recognition tables. Even on
the braid alone the two positive priors have equal total weight on each of the three knot types,
yet give distinct optimal costs. Choosing uniform resolutions within each type is one possible
completion of the prior, and `byType` explicitly realizes it.
-/
namespace OMA.S_mo_281636
abbrev Word (n : ℕ) := Fin n → Bool
inductive Strategy (n : ℕ) where
  | answer (b : Bool)
  | ask (i : Fin n) (no yes : Strategy n)
  deriving DecidableEq, Repr

def outcome {n} : Strategy n → Word n → Bool
  | .answer b, _ => b
  | .ask i l r, x => if x i then outcome r x else outcome l x

def queries {n} : Strategy n → Word n → ℕ
  | .answer _, _ => 0
  | .ask i l r, x => 1 + if x i then queries r x else queries l x

def agrees {n} (f : Word n → Bool) (s : Finset (Word n)) (t : Strategy n) :=
  ∀ x ∈ s, outcome t x = f x

def side {n} (s : Finset (Word n)) (i : Fin n) (b : Bool) := s.filter (fun x => x i = b)
def mass {K n} [AddCommMonoid K] (w : Word n → K) (s : Finset (Word n)) := ∑ x ∈ s, w x
def total {K n} [Semiring K] (w : Word n → K) (s : Finset (Word n)) (t : Strategy n) :=
  ∑ x ∈ s, w x * (queries t x : K)

def cheaper {K T} [LE K] [DecidableLE K] (a b : K × T) := if a.1 ≤ b.1 then a else b

/-- The fallback is used only outside the feasible recursion, or with insufficient fuel. -/
def minimumWith {K T} [LE K] [DecidableLE K] (fallback : K × T) : List (K × T) → K × T
  | [] => fallback
  | [a] => a
  | a :: b :: rest => cheaper a (minimumWith fallback (b :: rest))

def splits {n} (s : Finset (Word n)) (i : Fin n) : Prop :=
  (side s i false).Nonempty ∧ (side s i true).Nonempty
instance {n} (s : Finset (Word n)) (i : Fin n) : Decidable (splits s i) :=
  inferInstanceAs (Decidable ((side s i false).Nonempty ∧ (side s i true).Nonempty))
def choices {n} (s : Finset (Word n)) := (List.finRange n).filter (fun i => decide (splits s i))

/-- Dynamic program for a fixed shadow, given the unknot recognizer on complete resolutions
and the unnormalized weight of each resolution. At a split, both child costs are unnormalized. -/
def solve {K n} [AddCommMonoid K] [LinearOrder K] (f : Word n → Bool) (w : Word n → K) :
    ℕ → Finset (Word n) → K × Strategy n
  | fuel, s =>
    if ∀ x ∈ s, f x = false then (0,.answer false)
    else if ∀ x ∈ s, f x = true then (0,.answer true)
    else match fuel with
    | 0 => (0,.answer false)
    | k+1 =>
      minimumWith (0,.answer false) ((choices s).map fun i =>
        let a := solve f w k (side s i false)
        let b := solve f w k (side s i true)
        (mass w s + a.1 + b.1,.ask i a.2 b.2))
end OMA.S_mo_281636

namespace OMA.S_mo_281636
/-- The closure of the two-strand braid on three signed crossings has total exponent
-3, -1, 1 or 3. The two extreme words give the two trefoils and the mixed words the unknot. -/
def braidClass (x : Word 3) : Fin 3 :=
  if x 0 && x 1 && x 2 then 2 else if !(x 0 || x 1 || x 2) then 0 else 1

def braidLabel (x : Word 3) := decide (braidClass x = 1)
def braidWeight (x : Word 3) : ℚ := if braidLabel x then 1 else 6
def skewWeight (x : Word 3) : ℚ :=
  if braidLabel x then (if !x 0 && !x 1 && x 2 then 7 else 1) else 12

def classMass (w : Word 3 → ℚ) (j : Fin 3) := mass w (Finset.univ.filter (fun x => braidClass x = j))
end OMA.S_mo_281636
open OMA.S_mo_281636
namespace OMA.S_mo_281636
variable {n : ℕ} {τ : Type} [DecidableEq τ]
def resolutions (kind : Word n → τ) (j : τ) := Finset.univ.filter (fun x => kind x = j)
/-- Unit weight per represented knot type, split evenly among its complete resolutions. -/
def byType (kind : Word n → τ) (x : Word n) : ℚ := 1 / ((resolutions kind (kind x)).card : ℚ)
end OMA.S_mo_281636

namespace OMA.S_mo_281636
theorem main :
    (∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (n : ℕ)
       (f : Word n → Bool) (w : Word n → K), (∀ x, 0 ≤ w x) → ∀ s : Finset (Word n),
       let a := solve f w n s
       agrees f s a.2 ∧ total w s a.2 = a.1 ∧ (∀ x, queries a.2 x ≤ n) ∧
       ∀ t : Strategy n, agrees f s t → a.1 ≤ total w s t) ∧
    (∀ (n : ℕ) (τ : Type) [DecidableEq τ] (kind : Word n → τ) (j : τ),
      j ∈ Set.range kind → mass (byType kind) (resolutions kind j) = 1) ∧
    (∀ (n : ℕ) (ι : Type) (f : Word n → Bool) (v : Word n → ι),
      (∃ d : ι → Bool, ∀ x, d (v x) = f x) ↔ ∀ x y, v x = v y → f x = f y) ∧
    (∀ j, classMass braidWeight j = 6 ∧ classMass skewWeight j = 12) ∧
    (solve braidLabel braidWeight 3 Finset.univ).1 / mass braidWeight Finset.univ = 25/9 ∧
    (solve braidLabel skewWeight 3 Finset.univ).1 / mass skewWeight Finset.univ = 49/18 ∧
    (solve (fun _ : Word 3 => true) braidWeight 3 Finset.univ).1 = 0 := by
  sorry
end OMA.S_mo_281636
