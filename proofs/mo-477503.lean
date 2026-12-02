import OMAStatements.S_mo_477503
import Mathlib

/-! Snap each inscribed rectangle to its full strip block, then maximize the exact union area. -/

namespace RectProof
open OMA.S_mo_477503
open MeasureTheory
theorem left_strip (y : ℕ → ℝ) (_hy : StrictMono y) (n : ℕ) (t : ℝ)
    (h0 : y 0 ≤ t) (hn : t < y n) : ∃ i < n, y i ≤ t ∧ t < y (i+1) := by
  induction n with
  | zero => exact (not_lt_of_ge h0 hn).elim
  | succ n ih =>
    by_cases h : t < y n
    · obtain ⟨i, hi, hp⟩ := ih h
      exact ⟨i, by omega, hp⟩
    · exact ⟨n, by omega, le_of_not_gt h, hn⟩

theorem right_strip (y : ℕ → ℝ) (_hy : StrictMono y) (n : ℕ) (t : ℝ)
    (h0 : y 0 < t) (hn : t ≤ y n) : ∃ i < n, y i < t ∧ t ≤ y (i+1) := by
  induction n with
  | zero => exact (not_lt_of_ge hn h0).elim
  | succ n ih =>
    by_cases h : t ≤ y n
    · obtain ⟨i, hi, hp⟩ := ih h
      exact ⟨i, by omega, hp⟩
    · exact ⟨n, by omega, lt_of_not_ge h, hn⟩

theorem points_iff (B : Rect) (z : ℝ × ℝ) :
    z ∈ B.pts ↔ (B.left ≤ z.1 ∧ z.1 ≤ B.right) ∧ B.bot ≤ z.2 ∧ z.2 ≤ B.top := Iff.rfl

theorem bounds_of_mem {P : Strips} (hy : StrictMono P.level) {x y : ℝ}
    (hz : (x,y) ∈ P.region) : P.level 0 ≤ y ∧ y ≤ P.level P.count := by
  obtain ⟨j, hj, h⟩ := hz
  exact ⟨(hy.monotone (Nat.zero_le j)).trans h.2.1,
    h.2.2.trans (hy.monotone (by omega))⟩

theorem interior_mem {P : Strips} (hy : StrictMono P.level) {x y : ℝ} {i : ℕ}
    (hu : P.level i < y) (hv : y < P.level (i+1)) (hz : (x,y) ∈ P.region) :
    P.left i ≤ x ∧ x ≤ P.right i := by
  obtain ⟨j, _, h⟩ := hz
  have H := (points_iff _ _).mp h
  change (_ ≤ x ∧ x ≤ _) ∧ _ ≤ y ∧ y ≤ _ at H
  have hji : j = i := by
    by_contra hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact (not_lt_of_ge ((H.2.2).trans (hy.monotone (by omega : j+1 ≤ i)))) hu
    · exact (not_lt_of_ge ((hy.monotone (by omega : i+1 ≤ j)).trans H.2.1)) hv
  subst j
  exact H.1

theorem mem_block_bounds {P : Strips} {a b i : ℕ} (ha : a ≤ i) (hb : i ≤ b) :
    P.left i ≤ (P.block a b).left ∧ (P.block a b).right ≤ P.right i := by
  have hi : i ∈ Finset.Icc a (max a b) := Finset.mem_Icc.mpr ⟨ha,hb.trans (le_max_right _ _)⟩
  exact ⟨Finset.le_sup' _ hi, Finset.inf'_le _ hi⟩

theorem block_inside (P : Strips) (hy : StrictMono P.level) {a b : ℕ} (hab : a ≤ b)
    (hb : b < P.count) : (P.block a b).pts ⊆ P.region := by
  intro z hz
  obtain ⟨hx,hlo,hhi⟩ := (points_iff _ _).mp hz
  change P.level a ≤ z.2 at hlo
  change z.2 ≤ P.level (b+1) at hhi
  by_cases he : z.2 = P.level a
  · have h := mem_block_bounds (P:=P) (a:=a) le_rfl hab
    exact ⟨a, by omega, (points_iff _ _).mpr ⟨⟨h.1.trans hx.1,hx.2.trans h.2⟩,
      hlo, he.le.trans (hy.monotone (by omega))⟩⟩
  · have lt := lt_of_le_of_ne hlo (Ne.symm he)
    obtain ⟨i,hi,h1,h2⟩ := right_strip P.level hy (b+1) z.2
      ((hy.monotone (Nat.zero_le a)).trans_lt lt) hhi
    have hai : a ≤ i := by
      by_contra! h
      exact (not_le_of_gt lt) (h2.trans (hy.monotone (by omega)))
    have h := mem_block_bounds (P:=P) hai (by omega : i ≤ b)
    exact ⟨i,by omega,(points_iff _ _).mpr ⟨⟨h.1.trans hx.1,hx.2.trans h.2⟩,h1.le,h2⟩⟩
end RectProof

namespace RectProof
open OMA.S_mo_477503
theorem candidate_iff (P : Strips) (D : Rect) : D ∈ P.candidates ↔
    (∃ a < P.count, ∃ b < P.count, a ≤ b ∧ P.block a b = D) ∧ D.positive := by
  classical
  simp only [Strips.candidates,Finset.mem_filter,Finset.mem_image,Finset.mem_product,
    Finset.mem_range,Prod.exists]
  constructor
  · rintro ⟨⟨a,b,⟨⟨ha,hb⟩,hab⟩,hd⟩,hp⟩
    exact ⟨⟨a,ha,b,hb,hab,hd⟩,hp⟩
  · rintro ⟨⟨a,ha,b,hb,hab,hd⟩,hp⟩
    exact ⟨⟨a,b,⟨⟨ha,hb⟩,hab⟩,hd⟩,hp⟩

theorem snap (P : Strips) (hy : StrictMono P.level) (B : Rect) (hp : B.positive)
    (hs : B.pts ⊆ P.region) : ∃ D ∈ P.candidates, B.pts ⊆ D.pts := by
  obtain ⟨hw,ht⟩ := hp
  have bot := (bounds_of_mem hy (hs (show (B.left,B.bot) ∈ B.pts from
    ⟨⟨le_rfl,hw.le⟩,le_rfl,ht.le⟩))).1
  have top := (bounds_of_mem hy (hs (show (B.right,B.top) ∈ B.pts from
    ⟨⟨hw.le,le_rfl⟩,ht.le,le_rfl⟩))).2
  obtain ⟨a,ha,hal,har⟩ := left_strip P.level hy P.count B.bot bot (ht.trans_le top)
  obtain ⟨b,hb,hbl,hbr⟩ := right_strip P.level hy P.count B.top (bot.trans_lt ht) top
  have hab : a ≤ b := by
    by_contra! h
    exact (not_le_of_gt ht) (hbr.trans ((hy.monotone (by omega)).trans hal))
  have row : ∀ i ∈ Finset.Icc a (max a b), P.left i ≤ B.left ∧ B.right ≤ P.right i := by
    intro i hi
    rw [max_eq_right hab,Finset.mem_Icc] at hi
    have h1 := har.trans_le (hy.monotone (Nat.succ_le_succ hi.1))
    have h2 := (hy.monotone hi.2).trans_lt hbl
    have h3 := hy (Nat.lt_succ_self i)
    let l := max B.bot (P.level i)
    let u := min B.top (P.level (i+1))
    have hlu : l < u := max_lt (lt_min ht h1) (lt_min h2 h3)
    obtain ⟨y,hly,hyu⟩ := exists_between hlu
    have hyi : P.level i < y := (le_max_right _ _).trans_lt hly
    have hyj : y < P.level (i+1) := hyu.trans_le (min_le_right _ _)
    have hyr : B.bot ≤ y ∧ y ≤ B.top :=
      ⟨(le_max_left _ _).trans hly.le,hyu.le.trans (min_le_left _ _)⟩
    exact ⟨(interior_mem hy hyi hyj (hs (show (B.left,y) ∈ B.pts from
      ⟨⟨le_rfl,hw.le⟩,hyr⟩))).1, (interior_mem hy hyi hyj (hs (show (B.right,y) ∈ B.pts from
      ⟨⟨hw.le,le_rfl⟩,hyr⟩))).2⟩
  have hi : (Finset.Icc a (max a b)).Nonempty := ⟨a,Finset.mem_Icc.mpr ⟨le_rfl,le_max_left _ _⟩⟩
  have hl : (P.block a b).left ≤ B.left := Finset.sup'_le hi _ (fun i hi => (row i hi).1)
  have hr : B.right ≤ (P.block a b).right := Finset.le_inf' hi _ (fun i hi => (row i hi).2)
  have hpos : (P.block a b).positive := ⟨hl.trans_lt (hw.trans_le hr), hal.trans_lt (ht.trans_le hbr)⟩
  refine ⟨P.block a b,(candidate_iff _ _).mpr ⟨⟨a,ha,b,hb,hab,rfl⟩,hpos⟩,?_⟩
  intro z hz
  exact ⟨⟨hl.trans hz.1.1,hz.1.2.trans hr⟩,hal.trans hz.2.1,hz.2.2.trans hbr⟩

theorem count_candidates (P : Strips) : P.candidates.card ≤ P.count^2 := by
  classical
  unfold Strips.candidates
  apply le_trans (Finset.card_filter_le _ _)
  apply le_trans Finset.card_image_le
  apply le_trans (Finset.card_filter_le _ _)
  simp [pow_two]
end RectProof

namespace RectProof
open OMA.S_mo_477503 MeasureTheory
def lc (l : List Rect) : Set (ℝ × ℝ) := {z | ∃ B ∈ l, z ∈ B.pts}

theorem lc_nil : lc [] = ∅ := by ext; simp [lc]
theorem lc_cons (B : Rect) (l : List Rect) : lc (B::l) = B.pts ∪ lc l := by
  ext z
  simp [lc]
theorem compact_pts (B : Rect) : IsCompact B.pts := isCompact_Icc.prod isCompact_Icc
theorem compact_lc (l : List Rect) : IsCompact (lc l) := by
  induction l with
  | nil => rw [lc_nil]; exact isCompact_empty
  | cons B l ih => rw [lc_cons]; exact (compact_pts B).union ih

theorem real_area (B : Rect) : volume.real B.pts = B.area := by
  rw [Measure.real_def,Rect.pts,MeasureTheory.Measure.volume_eq_prod,Measure.prod_prod,
    Real.volume_Icc,Real.volume_Icc,ENNReal.toReal_mul]
  simp [Rect.area,ENNReal.toReal_ofReal']

theorem meet_mem (B D : Rect) (z : ℝ × ℝ) : z ∈ (B.meet D).pts ↔ z ∈ B.pts ∧ z ∈ D.pts := by
  simp only [Rect.meet,Rect.pts,Set.mem_prod,Set.mem_Icc,max_le_iff,le_min_iff]
  tauto

theorem inter_lc (B : Rect) (l : List Rect) : B.pts ∩ lc l = lc (l.map B.meet) := by
  ext z
  simp only [Set.mem_inter_iff,lc,Set.mem_ofPred_eq,List.mem_map]
  constructor
  · rintro ⟨hz, D,hD,hd⟩
    exact ⟨B.meet D,⟨D,hD,rfl⟩,(meet_mem _ _ _).mpr ⟨hz,hd⟩⟩
  · rintro ⟨_,⟨D,hd,rfl⟩,hz⟩
    obtain ⟨h1,h2⟩ := (meet_mem _ _ _).mp hz
    exact ⟨h1,D,hd,h2⟩

theorem exact_area (n : ℕ) (l : List Rect) (hl : l.length ≤ n) : areaAux n l = volume.real (lc l) := by
  induction n generalizing l with
  | zero =>
    have he : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l
    simp [areaAux,lc_nil]
  | succ n ih =>
    cases l with
    | nil => simp [areaAux,lc_nil]
    | cons B l =>
      have ht : l.length ≤ n := by simpa using hl
      rw [areaAux,ih _ ht,ih _ (by simpa using ht),lc_cons,← inter_lc,← real_area]
      have h := measureReal_union_add_inter (μ:=volume) (s:=B.pts)
        (compact_lc l).measurableSet (compact_pts B).measure_lt_top.ne (compact_lc l).measure_lt_top.ne
      linarith

theorem lc_fin (s : Finset Rect) : lc s.toList = cover s := by ext z; simp [lc,cover]
theorem score_eq (s : Finset Rect) : score s = volume.real (cover s) := by
  rw [score,exact_area _ _ le_rfl,lc_fin]
theorem compact_cover (s : Finset Rect) : IsCompact (cover s) := lc_fin s ▸ compact_lc s.toList
end RectProof

namespace RectProof
open OMA.S_mo_477503
theorem packs_iff (s t : Finset Rect) (k : ℕ) : t ∈ packs s k ↔ t ⊆ s ∧ t.card ≤ k := by
  classical
  simp only [packs,Finset.mem_biUnion,Finset.mem_range,Finset.mem_powersetCard]
  constructor
  · rintro ⟨j,hj,h,he⟩
    exact ⟨h,by omega⟩
  · rintro ⟨h,hk⟩
    exact ⟨t.card,by have := Finset.card_le_card h; omega,h,rfl⟩

theorem best_from (l : List (Finset Rect)) : best l = ∅ ∨ best l ∈ l := by
  induction l with
  | nil => exact Or.inl rfl
  | cons s l ih =>
    rw [best]
    split
    · exact Or.inr (by simp)
    · exact ih.imp_right (fun h => List.mem_cons_of_mem _ h)

theorem best_dominates (l : List (Finset Rect)) : ∀ t ∈ l, score t ≤ score (best l) := by
  induction l with
  | nil => simp
  | cons s l ih =>
    intro t ht
    rw [best]
    rcases List.mem_cons.mp ht with rfl | h
    · split <;> grind
    · have := ih t h
      split <;> linarith

theorem valid_sol (P : Strips) (k : ℕ) : solve P k ⊆ P.candidates ∧ (solve P k).card ≤ k := by
  obtain h | h := best_from (packs P.candidates k).toList
  · change solve P k = ∅ at h
    simp [h]
  · exact (packs_iff _ _ _).mp (Finset.mem_toList.mp h)
end RectProof

namespace RectProof
open OMA.S_mo_477503 MeasureTheory
theorem optimum (P : Strips) (hy : StrictMono P.level) (k : ℕ) (t : Finset Rect)
    (hk : t.card ≤ k) (h : ∀ B ∈ t, B.positive ∧ B.pts ⊆ P.region) :
    volume.real (cover t) ≤ score (solve P k) := by
  classical
  have ex : ∀ B ∈ t, ∃ D ∈ P.candidates, B.pts ⊆ D.pts :=
    fun B hb => snap P hy B (h B hb).1 (h B hb).2
  let f (B : Rect) := if hb : B ∈ t then (ex B hb).choose else B
  have prop (B : Rect) (hb : B ∈ t) : f B ∈ P.candidates ∧ B.pts ⊆ (f B).pts := by
    simpa only [f,dif_pos hb] using (ex B hb).choose_spec
  have sub : t.image f ⊆ P.candidates := by
    rintro _ hd
    obtain ⟨B,hb,rfl⟩ := Finset.mem_image.mp hd
    exact (prop B hb).1
  have hpack := (packs_iff P.candidates (t.image f) k).mpr
    ⟨sub,Finset.card_image_le.trans hk⟩
  have hull : cover t ⊆ cover (t.image f) := by
    rintro z ⟨B,hb,hz⟩
    exact ⟨f B,Finset.mem_image_of_mem _ hb,(prop B hb).2 hz⟩
  calc
    volume.real (cover t) ≤ volume.real (cover (t.image f)) :=
      measureReal_mono hull (compact_cover _).measure_lt_top.ne
    _ = score (t.image f) := (score_eq _).symm
    _ ≤ score (solve P k) := best_dominates _ _ (Finset.mem_toList.mpr hpack)

end RectProof

open RectProof OMA.S_mo_477503 MeasureTheory
theorem OMA.solution : type_of% @OMA.S_mo_477503.main := by
  intro P hy k
  obtain ⟨hsub,hk⟩ := valid_sol P k
  refine ⟨count_candidates P,hk,?_,score_eq _,optimum P hy k⟩
  intro B hb
  obtain ⟨⟨a,_,b,hb',hab,rfl⟩,hp⟩ := (candidate_iff _ _).mp (hsub hb)
  exact ⟨hp,block_inside P hy hab hb'⟩
