import Mathlib

/-!
# Maximum area covered by k inscribed rectangles
Source: https://mathoverflow.net/questions/477503
Credit: @grp06

The polygon is given by the horizontal strips between consecutive vertex
heights. An orthogonally convex polygon has an interval as each horizontal
section in an open strip. Closed strips include their horizontal boundary
segments. Taking all such strips gives the original closed polygon.

The finite search uses exact comparisons and real arithmetic. Each candidate
is specified by its first and last strip. The objective is the ordinary
Lebesgue area of the union, so overlaps count only once. Competitors may use
arbitrary real coordinates. Zero-area rectangles may be dropped.
-/
namespace OMA.S_mo_477503
open MeasureTheory
noncomputable section
structure Rect where
  left : ℝ
  right : ℝ
  bot : ℝ
  top : ℝ
deriving DecidableEq

def Rect.pts (B : Rect) : Set (ℝ × ℝ) :=
  Set.Icc B.left B.right ×ˢ Set.Icc B.bot B.top

def Rect.positive (B : Rect) : Prop := B.left < B.right ∧ B.bot < B.top

def Rect.meet (B D : Rect) : Rect :=
  ⟨max B.left D.left, min B.right D.right, max B.bot D.bot, min B.top D.top⟩

def Rect.area (B : Rect) : ℝ := max (B.right-B.left) 0 * max (B.top-B.bot) 0

structure Strips where
  count : ℕ
  level : ℕ → ℝ
  left : ℕ → ℝ
  right : ℕ → ℝ

def Strips.region (P : Strips) : Set (ℝ × ℝ) :=
  {z | ∃ i < P.count, z ∈ (Rect.mk (P.left i) (P.right i) (P.level i) (P.level (i+1))).pts}

def Strips.block (P : Strips) (a b : ℕ) : Rect :=
  let I := Finset.Icc a (max a b)
  have hI : I.Nonempty := ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩⟩
  ⟨I.sup' hI P.left, I.inf' hI P.right, P.level a, P.level (b+1)⟩

def Strips.candidates (P : Strips) : Finset Rect := by
  classical
  let pairs := (Finset.range P.count ×ˢ Finset.range P.count).filter (fun t => t.1 ≤ t.2)
  exact (pairs.image (fun t => P.block t.1 t.2)).filter Rect.positive

def cover (s : Finset Rect) : Set (ℝ × ℝ) := {z | ∃ B ∈ s, z ∈ B.pts}

def areaAux : ℕ → List Rect → ℝ
  | 0, _ => 0
  | _+1, [] => 0
  | n+1, B::l => B.area + areaAux n l - areaAux n (l.map B.meet)

def score (s : Finset Rect) : ℝ := areaAux s.toList.length s.toList

def packs (s : Finset Rect) (k : ℕ) : Finset (Finset Rect) :=
  (Finset.range (min k s.card + 1)).biUnion fun j => s.powersetCard j

def best : List (Finset Rect) → Finset Rect
  | [] => ∅
  | s::l => let t := best l; if score t < score s then s else t

def solve (P : Strips) (k : ℕ) : Finset Rect := best (packs P.candidates k).toList

theorem main : ∀ (P : Strips), StrictMono P.level → ∀ k : ℕ,
    let s := solve P k
    P.candidates.card ≤ P.count^2 ∧ s.card ≤ k ∧
    (∀ B ∈ s, B.positive ∧ B.pts ⊆ P.region) ∧
    score s = volume.real (cover s) ∧
    ∀ t : Finset Rect, t.card ≤ k → (∀ B ∈ t, B.positive ∧ B.pts ⊆ P.region) →
      volume.real (cover t) ≤ score s := by
  sorry
end
end OMA.S_mo_477503
