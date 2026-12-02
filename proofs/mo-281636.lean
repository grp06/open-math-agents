import OMAStatements.S_mo_281636
import Mathlib

open OMA.S_mo_281636
namespace KnotProof
variable {n : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem min_spec {T : Type} (d : K × T) (l : List (K × T)) (hl : l ≠ []) :
    minimumWith d l ∈ l ∧ ∀ e ∈ l, (minimumWith d l).1 ≤ e.1 := by
  induction l with
  | nil => contradiction
  | cons a tail ih =>
    cases tail with
    | nil => simp [minimumWith]
    | cons b rest =>
      obtain ⟨hm, hle⟩ := ih (by simp)
      rw [minimumWith]
      unfold cheaper
      split_ifs with hab
      · refine ⟨List.mem_cons_self, ?_⟩
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact le_rfl
        · exact hab.trans (hle _ he)
      · refine ⟨List.mem_cons_of_mem _ hm, ?_⟩
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact le_of_lt (lt_of_not_ge hab)
        · exact hle _ he

theorem side_mem {s : Finset (Word n)} {i : Fin n} {b : Bool} {x : Word n} :
    x ∈ side s i b ↔ x ∈ s ∧ x i = b := Finset.mem_filter

theorem split_small {s : Finset (Word n)} {i : Fin n} (h : splits s i) (b : Bool) :
    (side s i b).card < s.card := by
  apply Finset.card_lt_card
  have hn : (side s i (!b)).Nonempty := by cases b <;> simp_all [splits]
  obtain ⟨x,hx⟩ := hn
  apply Finset.ssubset_iff_of_subset (Finset.filter_subset _ _) |>.mpr
  exact ⟨x,(side_mem.mp hx).1, fun hg => by have := (side_mem.mp hx).2.symm.trans (side_mem.mp hg).2; cases b <;> contradiction⟩

theorem has_split {s : Finset (Word n)} {f : Word n → Bool}
    (hf : ¬∀ x ∈ s, f x = false) (ht : ¬∀ x ∈ s, f x = true) : ∃ i, splits s i := by
  push Not at hf ht
  obtain ⟨x,hx,fx⟩ := hf
  obtain ⟨y,hy,fy⟩ := ht
  have hxy : x ≠ y := by rintro rfl; cases h : f x <;> simp_all
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by by_contra! h; exact hxy (funext h)
  use i
  have hx' := side_mem.mpr ⟨hx,rfl (a := x i)⟩
  have hy' := side_mem.mpr ⟨hy,rfl (a := y i)⟩
  cases h : x i <;> cases k : y i <;> simp_all [splits] <;> grind [Finset.Nonempty]

@[simp] theorem choices_mem {s : Finset (Word n)} {i : Fin n} : i ∈ choices s ↔ splits s i := by
  simp [choices]

theorem total_node (w : Word n → K) (s : Finset (Word n)) (i : Fin n) (l r : Strategy n) :
    total w s (.ask i l r) = mass w s + total w (side s i false) l + total w (side s i true) r := by
  unfold total mass side
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  cases hi : x i <;> simp [queries,hi,mul_add]

theorem total_nonneg (w : Word n → K) (hw : ∀ x, 0 ≤ w x) (s : Finset (Word n)) (t : Strategy n) :
    0 ≤ total w s t := Finset.sum_nonneg (fun x _ => mul_nonneg (hw x) (Nat.cast_nonneg _))

theorem agrees_node {s : Finset (Word n)} {i : Fin n} {f : Word n → Bool} {l r : Strategy n} :
    agrees f s (.ask i l r) ↔ agrees f (side s i false) l ∧ agrees f (side s i true) r := by
  constructor
  · intro h
    constructor <;> intro x hx <;> obtain ⟨hs,hi⟩ := side_mem.mp hx <;> simpa [outcome,hi] using h x hs
  · rintro ⟨hl,hr⟩ x hx
    cases hi : x i
    · simpa [outcome,hi] using hl x (side_mem.mpr ⟨hx,hi⟩)
    · simpa [outcome,hi] using hr x (side_mem.mpr ⟨hx,hi⟩)
end KnotProof

open OMA.S_mo_281636
namespace KnotProof
variable {n : ℕ}
def remaining (s : Finset (Word n)) := Finset.univ.filter (splits s)
theorem rem_le (s : Finset (Word n)) : (remaining s).card ≤ n := by
  simpa [remaining] using Finset.card_le_card (Finset.filter_subset (splits s) Finset.univ)
theorem rem_lt {s : Finset (Word n)} {i : Fin n} (hi : splits s i) (b : Bool) :
    (remaining (side s i b)).card < (remaining s).card := by
  have sub : remaining (side s i b) ⊆ remaining s := by
    intro j hj
    simp only [remaining,Finset.mem_filter,Finset.mem_univ,true_and] at hj ⊢
    obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := hj
    exact ⟨⟨x,side_mem.mpr ⟨(side_mem.mp (side_mem.mp hx).1).1,(side_mem.mp hx).2⟩⟩,
           ⟨y,side_mem.mpr ⟨(side_mem.mp (side_mem.mp hy).1).1,(side_mem.mp hy).2⟩⟩⟩
  apply Finset.card_lt_card ((Finset.ssubset_iff_of_subset sub).2 ⟨i,by simpa [remaining] using hi,?_⟩)
  simp only [remaining,Finset.mem_filter,Finset.mem_univ,true_and]
  rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
  have h₁ := (side_mem.mp (side_mem.mp hx).1).2.symm.trans (side_mem.mp hx).2
  have h₂ := (side_mem.mp (side_mem.mp hy).1).2.symm.trans (side_mem.mp hy).2
  cases b <;> contradiction
end KnotProof

open OMA.S_mo_281636
namespace KnotProof
variable {n : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def entry (f : Word n → Bool) (w : Word n → K) (k : ℕ) (s : Finset (Word n)) (i : Fin n) : K × Strategy n :=
  let a := solve f w k (side s i false)
  let b := solve f w k (side s i true)
  (mass w s + a.1 + b.1,.ask i a.2 b.2)

theorem leaf_false (f : Word n → Bool) (w : Word n → K) (k : ℕ) (s : Finset (Word n))
    (h : ∀ x ∈ s, f x = false) : solve f w k s = (0,.answer false) := by
  cases k <;> rw [solve,if_pos h]

theorem leaf_true (f : Word n → Bool) (w : Word n → K) (k : ℕ) (s : Finset (Word n))
    (nf : ¬∀ x ∈ s, f x = false) (h : ∀ x ∈ s, f x = true) : solve f w k s = (0,.answer true) := by
  cases k <;> rw [solve,if_neg nf,if_pos h]

theorem branches (f : Word n → Bool) (w : Word n → K) (k : ℕ) (s : Finset (Word n))
    (nf : ¬∀ x ∈ s, f x = false) (nt : ¬∀ x ∈ s, f x = true) :
    (∃ i, splits s i ∧ solve f w (k+1) s = entry f w k s i) ∧
    ∀ i, splits s i → (solve f w (k+1) s).1 ≤ (entry f w k s i).1 := by
  rw [solve,if_neg nf,if_neg nt]
  change (∃ i, splits s i ∧ minimumWith (0,.answer false) ((choices s).map (entry f w k s)) = _) ∧ _
  obtain ⟨j,hj⟩ := has_split nf nt
  have hm : entry f w k s j ∈ (choices s).map (entry f w k s) := List.mem_map.mpr ⟨j,choices_mem.mpr hj,rfl⟩
  have ne : (choices s).map (entry f w k s) ≠ [] := fun h => by simp [h] at hm
  obtain ⟨hm',hle⟩ := min_spec (0,Strategy.answer false) _ ne
  obtain ⟨i,hi,he⟩ := List.mem_map.mp hm'
  exact ⟨⟨i,choices_mem.mp hi,he.symm⟩,fun j h => hle _ (List.mem_map.mpr ⟨j,choices_mem.mpr h,rfl⟩)⟩

theorem realizes (f : Word n → Bool) (w : Word n → K) (k : ℕ) (s : Finset (Word n)) (hk : (remaining s).card ≤ k) :
    agrees f s (solve f w k s).2 ∧ total w s (solve f w k s).2 = (solve f w k s).1 := by
  induction k generalizing s with
  | zero =>
    by_cases h : ∀ x ∈ s, f x = false
    · rw [leaf_false _ _ _ _ h]
      exact ⟨fun x hx => (h x hx).symm,by simp [total,queries]⟩
    by_cases g : ∀ x ∈ s, f x = true
    · rw [leaf_true _ _ _ _ h g]
      exact ⟨fun x hx => (g x hx).symm,by simp [total,queries]⟩
    obtain ⟨i,hi⟩ := has_split h g
    have := rem_lt hi false
    omega
  | succ k ih =>
    by_cases h : ∀ x ∈ s, f x = false
    · rw [leaf_false _ _ _ _ h]
      exact ⟨fun x hx => (h x hx).symm,by simp [total,queries]⟩
    by_cases g : ∀ x ∈ s, f x = true
    · rw [leaf_true _ _ _ _ h g]
      exact ⟨fun x hx => (g x hx).symm,by simp [total,queries]⟩
    obtain ⟨i,hi,he⟩ := (branches f w k s h g).1
    have child (b : Bool) := @ih (side s i b) (by have := rem_lt hi b; omega)
    rw [he]
    change agrees _ _ (.ask _ _ _) ∧ total _ _ (.ask _ _ _) = _
    exact ⟨agrees_node.mpr ⟨(child false).1,(child true).1⟩,by rw [total_node,(child false).2,(child true).2]; rfl⟩
end KnotProof

open OMA.S_mo_281636
namespace KnotProof
variable {n : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem other_full {s : Finset (Word n)} {i : Fin n} {b : Bool} (h : ¬(side s i (!b)).Nonempty) : side s i b = s := by
  ext x
  refine ⟨fun hx => (side_mem.mp hx).1, fun hx => side_mem.mpr ⟨hx,?_⟩⟩
  cases b <;> cases e : x i <;> try rfl
  all_goals exact False.elim (h ⟨x,side_mem.mpr ⟨hx,e⟩⟩)

theorem lower (f : Word n → Bool) (w : Word n → K) (hw : ∀ x, 0 ≤ w x) (t : Strategy n)
    (k : ℕ) (s : Finset (Word n)) (hk : (remaining s).card ≤ k) (h : agrees f s t) :
    (solve f w k s).1 ≤ total w s t := by
  induction t generalizing k s with
  | answer b =>
    have he : ∀ x ∈ s, f x = b := fun x hx => (h x hx).symm
    cases b
    · rw [leaf_false _ _ _ _ he]; exact total_nonneg w hw _ _
    · by_cases g : ∀ x ∈ s, f x = false
      · rw [leaf_false _ _ _ _ g]; exact total_nonneg w hw _ _
      · rw [leaf_true _ _ _ _ g he]; exact total_nonneg w hw _ _
  | ask i l r ihl ihr =>
    have hm : 0 ≤ mass w s := Finset.sum_nonneg (fun x _ => hw x)
    by_cases g : ∀ x ∈ s, f x = false
    · rw [leaf_false _ _ _ _ g]; exact total_nonneg w hw _ _
    by_cases e : ∀ x ∈ s, f x = true
    · rw [leaf_true _ _ _ _ g e]; exact total_nonneg w hw _ _
    obtain ⟨hl,hr⟩ := agrees_node.mp h
    rw [total_node]
    by_cases hs : splits s i
    · cases k with
      | zero => have := rem_lt hs false; omega
      | succ k =>
        have a := ihl k _ (by have := rem_lt hs false; omega) hl
        have b := ihr k _ (by have := rem_lt hs true; omega) hr
        exact ((branches f w k s g e).2 i hs).trans (add_le_add (add_le_add le_rfl a) b)
    · by_cases hn : (side s i true).Nonempty
      · have he : ¬(side s i false).Nonempty := fun hh => hs ⟨hh,hn⟩
        have hh := other_full (b := true) he
        rw [hh] at hr ⊢
        have a := ihr k s hk hr
        have b := total_nonneg w hw (side s i false) l
        linarith
      · have hh := other_full (b := false) hn
        rw [hh] at hl ⊢
        have a := ihl k s hk hl
        have b := total_nonneg w hw (side s i true) r
        linarith
end KnotProof

open OMA.S_mo_281636
namespace KnotProof
variable {n : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
theorem bounded (f : Word n → Bool) (w : Word n → K) (k : ℕ) (s : Finset (Word n)) (x : Word n) :
    queries (solve f w k s).2 x ≤ k := by
  induction k generalizing s with
  | zero => rw [solve]; split_ifs <;> simp [queries]
  | succ k ih =>
    by_cases hf : ∀ x ∈ s, f x = false
    · rw [leaf_false _ _ _ _ hf]; simp [queries]
    by_cases ht : ∀ x ∈ s, f x = true
    · rw [leaf_true _ _ _ _ hf ht]; simp [queries]
    obtain ⟨i,_,hi⟩ := (branches f w k s hf ht).1
    rw [hi]; unfold entry; dsimp only
    have hn := ih (side s i false)
    have hy := ih (side s i true)
    cases h : x i <;> simp [queries,h] <;> omega
end KnotProof

namespace KnotProof
variable {n : ℕ} {τ : Type} [DecidableEq τ]
theorem class_unit (kind : Word n → τ) (j : τ) (hj : j ∈ Set.range kind) :
    mass (byType kind) (resolutions kind j) = 1 := by
  obtain ⟨x,hx⟩ := hj
  have hn : 0 < (resolutions kind j).card := Finset.card_pos.mpr ⟨x,by simpa [resolutions] using hx⟩
  unfold mass
  calc ∑ y ∈ resolutions kind j, byType kind y = ∑ _y ∈ resolutions kind j, 1 / ((resolutions kind j).card : ℚ) := by
         apply Finset.sum_congr rfl
         intro y hy
         have h : kind y = j := (Finset.mem_filter.mp hy).2
         simp [byType,h]
       _ = 1 := by simp [nsmul_eq_mul,ne_of_gt hn]

theorem factoring {ι : Type} (f : Word n → Bool) (v : Word n → ι) :
    (∃ d : ι → Bool, ∀ x, d (v x) = f x) ↔ ∀ x y, v x = v y → f x = f y := by
  classical
  constructor
  · rintro ⟨d,h⟩ x y e
    rw [← h x,← h y,e]
  · intro h
    refine ⟨fun j => decide (∃ x, v x = j ∧ f x = true),fun x => ?_⟩
    cases e : f x
    · simp only [decide_eq_false_iff_not]
      rintro ⟨y,hy,hf⟩
      rw [h y x hy,e] at hf
      contradiction
    · simp only [decide_eq_true_eq]
      exact ⟨x,rfl,e⟩
end KnotProof

namespace KnotProof
open OMA.S_mo_281636
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem examples :
    (∀ j, classMass braidWeight j = 6 ∧ classMass skewWeight j = 12) ∧
    (solve braidLabel braidWeight 3 Finset.univ).1 / mass braidWeight Finset.univ = 25/9 ∧
    (solve braidLabel skewWeight 3 Finset.univ).1 / mass skewWeight Finset.univ = 49/18 ∧
    (solve (fun _ : Word 3 => true) braidWeight 3 Finset.univ).1 = 0 := by
  decide +kernel
end KnotProof

open OMA.S_mo_281636
theorem OMA.solution : type_of% @OMA.S_mo_281636.main := by
  refine ⟨?_,?_,?_,KnotProof.examples⟩
  · intro K _ _ _ n f w hw s
    obtain ⟨ha,hv⟩ := KnotProof.realizes f w n s (KnotProof.rem_le s)
    exact ⟨ha,hv,KnotProof.bounded f w n s,fun t ht => KnotProof.lower f w hw t n s (KnotProof.rem_le s) ht⟩
  · intro n τ _ kind j hj
    exact KnotProof.class_unit kind j hj
  · intro n ι f v
    exact KnotProof.factoring f v
