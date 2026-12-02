import OMAStatements.S_mo_258067
import Mathlib

/-!
A lexicographically least barycentric representative selects a triangulation
even with repeated points or in a proper affine subspace. Full-dimensional
simplices are measured by edge determinants, with one common positive factor.
Their memberships and determinants are definable over the ordered field. The
uniform formula compares the resulting scores to all admissible poles, so
real closed field sample-point algorithms can recover a global minimizer.
-/

namespace StereoProof
open Set

/-- A negative entry at the first changed coordinate. -/
def negFirst {m : ℕ} (w : Fin m → ℝ) : Prop :=
  ∃ i, w i < 0 ∧ ∀ j < i, w j = 0

theorem first_sign {m : ℕ} (w : Fin m → ℝ) (hn : w ≠ 0) :
    negFirst w ∨ negFirst (-w) := by
  classical
  let a := Finset.univ.filter fun i => w i ≠ 0
  have ha : a.Nonempty := by
    by_contra he
    apply hn
    ext i
    by_contra hi
    exact he ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let i := a.min' ha
  have hi : w i ≠ 0 := (Finset.mem_filter.mp (a.min'_mem ha)).2
  have prev (j : Fin m) (hj : j < i) : w j = 0 := by
    by_contra h
    exact (not_le_of_gt hj) (a.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  rcases lt_or_gt_of_ne hi with h|h
  · exact Or.inl ⟨i,h,prev⟩
  · exact Or.inr ⟨i,by simpa using neg_lt_zero.mpr h,fun j hj => by simp [prev j hj]⟩

theorem compact_lex {m : ℕ} (s : Set (Fin m → ℝ)) (hs : IsCompact s) (hne : s.Nonempty) :
    ∃ a ∈ s, ∀ b ∈ s, ¬ negFirst (b-a) := by
  classical
  have aux (k : ℕ) : ∃ t : Set (Fin m → ℝ), IsCompact t ∧ t.Nonempty ∧ t ⊆ s ∧
      (∀ a ∈ t, ∀ b ∈ s, (∀ j : Fin m, j.val < k → b j = a j) → b ∈ t) ∧
      ∀ a ∈ t, ∀ b ∈ s, ∀ i : Fin m, i.val < k →
        (∀ j < i, b j = a j) → a i ≤ b i := by
    induction k with
    | zero => exact ⟨s,hs,hne,Subset.rfl,by simp,by simp⟩
    | succ k ih =>
      obtain ⟨t,ht,htn,hts,hslice,h⟩ := ih
      by_cases hk : k < m
      · let i : Fin m := ⟨k,hk⟩
        obtain ⟨v,hv,hmin⟩ := ht.exists_isMinOn htn (continuous_apply i).continuousOn
        let t' := t ∩ {x | x i = v i}
        refine ⟨t',ht.inter_right (isClosed_eq (continuous_apply i) continuous_const),⟨v,hv,rfl⟩,
          fun _ ha => hts ha.1,?_,?_⟩
        · intro a ha b hb hm
          exact ⟨hslice a ha.1 b hb (fun j hj => hm j (by omega)), (hm i (by simp [i])).trans ha.2⟩
        · intro a ha b hb j hj hm
          by_cases hjk : j.val < k
          · exact h a ha.1 b hb j hjk hm
          · have he : j = i := Fin.ext (by dsimp [i]; omega)
            subst j
            have hbt := hslice a ha.1 b hb (fun l hl => hm l (show l.val < k from hl))
            exact ha.2.symm ▸ hmin hbt
      · exact ⟨t,ht,htn,hts,fun a ha b hb hm => hslice a ha b hb (fun j hj => hm j (by omega)),fun a ha b hb i _ => h a ha b hb i (by omega)⟩
  obtain ⟨t,_,⟨a,ha⟩,ht,_,hmin⟩ := aux m
  refine ⟨a,ht ha,fun b hb ⟨i,hi,hj⟩ => ?_⟩
  have h := hmin a ha b hb i i.isLt (fun j hj' => sub_eq_zero.mp (hj j hj'))
  exact (not_lt_of_ge h) (sub_neg.mp hi)

end StereoProof

namespace StereoProof
open Set
noncomputable section
abbrev Vec (d : ℕ) := Fin d → ℝ

def mix {m n : ℕ} (v : Fin m → Vec n) : Vec m →ₗ[ℝ] Vec n :=
  ∑ i, (LinearMap.proj (R := ℝ) i).smulRight (v i)

theorem mix_apply {m n} (v : Fin m → Vec n) (a : Vec m) :
    mix v a = ∑ i, a i • v i := by simp [mix]

theorem mix_hull {m n} (v : Fin m → Vec n) :
    mix v '' stdSimplex ℝ (Fin m) = convexHull ℝ (range v) := by
  classical
  rw [← convexHull_rangle_single_eq_stdSimplex, LinearMap.image_convexHull, ← range_comp]
  congr 2
  funext i
  change mix v (Pi.single i 1) = v i
  simp [mix_apply,Pi.single_apply,ite_smul]

def admissible {m n} (v : Fin m → Vec n) (b : Finset (Fin m)) : Prop :=
  ∀ w : Vec m, (∑ i, w i) = 0 → mix v w = 0 →
    (∀ i ∉ b, 0 ≤ w i) → ¬ negFirst w

def cell {m n} (v : Fin m → Vec n) (b : Finset (Fin m)) : Set (Vec n) :=
  {x | ∃ a ∈ stdSimplex ℝ (Fin m), (∀ i, 0 < a i ↔ i ∈ b) ∧ mix v a = x}

theorem feasible_step {m : ℕ} (a w : Vec m) (ha : ∀ i, 0 ≤ a i)
    (hw : ∀ i, a i = 0 → 0 ≤ w i) :
    ∃ e : ℝ, 0 < e ∧ ∀ i, 0 ≤ a i + e*w i := by
  classical
  let r (i : Fin m) := if w i < 0 then a i / (-w i) else 1
  have hr (i : Fin m) : 0 < r i := by
    dsimp [r]
    split_ifs with h
    · exact div_pos (lt_of_le_of_ne (ha i) (fun h0 => (not_lt_of_ge (hw i h0.symm)) h))
        (neg_pos.mpr h)
    · norm_num
  let f := insert (1:ℝ) (Finset.univ.image r)
  have hf : f.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  let e := f.min' hf
  have he : 0 < e := by
    have h := f.min'_mem hf
    change e ∈ insert (1:ℝ) (Finset.univ.image r) at h
    rcases Finset.mem_insert.mp h with h|h
    · rw [h]; norm_num
    · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
      exact hj ▸ hr j
  refine ⟨e,he,fun i => ?_⟩
  by_cases hi : w i < 0
  · have hle : e ≤ r i := f.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem r (Finset.mem_univ i)))
    rw [show r i = a i / (-w i) by simp [r,hi]] at hle
    have := (le_div_iff₀ (neg_pos.mpr hi)).mp hle
    linarith
  · exact add_nonneg (ha i) (mul_nonneg he.le (le_of_not_gt hi))

theorem covered {m n} (v : Fin m → Vec n) (x : Vec n) (hx : x ∈ convexHull ℝ (range v)) :
    ∃ b : Finset (Fin m), admissible v b ∧ x ∈ cell v b := by
  classical
  rw [← mix_hull] at hx
  let s := stdSimplex ℝ (Fin m) ∩ {a | mix v a = x}
  have hs : IsCompact s := (isCompact_stdSimplex ℝ (Fin m)).inter_right
    (isClosed_eq (mix v).continuous_of_finiteDimensional continuous_const)
  obtain ⟨t,ht,hneg⟩ := compact_lex s hs (by obtain ⟨a,ha,e⟩ := hx; exact ⟨a,ha,e⟩)
  let b := Finset.univ.filter fun i => 0 < t i
  have hb (i : Fin m) : 0 < t i ↔ i ∈ b := by simp [b]
  refine ⟨b,?_,t,ht.1,hb,ht.2⟩
  intro w hsum hmix hpos hbad
  obtain ⟨e,he,hstep⟩ := feasible_step t w ht.1.1 (fun i hz => hpos i (by simpa [b,hz]))
  let a : Vec m := t + e • w
  have ha : a ∈ s := by
    refine ⟨⟨hstep,?_⟩,?_⟩
    · change ∑ i, (t i + e * w i) = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum,hsum,mul_zero,add_zero,ht.1.2]
    · change mix v (t + e • w) = x
      rw [map_add,map_smul,hmix,smul_zero,add_zero,ht.2]
  obtain ⟨i,hi,hj⟩ := hbad
  apply hneg a ha
  refine ⟨i,?_,fun j h => ?_⟩
  · change t i + e*w i - t i < 0
    nlinarith [mul_neg_of_pos_of_neg he hi]
  · change t j + e*w j - t j = 0
    rw [hj j h]; ring
end
end StereoProof

namespace StereoProof
open Set MeasureTheory
noncomputable section

def restrictedHull {m n} (v : Fin m → Vec n) (b : Finset (Fin m)) : Set (Vec n) :=
  convexHull ℝ (v '' (b : Set (Fin m)))

def zeroExtend {m} {V : Type*} [Zero V] (b : Finset (Fin m)) (f : b → V) (i : Fin m) : V :=
  if h : i ∈ b then f ⟨i,h⟩ else 0

theorem sum_ext {m} {V : Type*} [AddCommMonoid V] (b : Finset (Fin m)) (f : Fin m → V)
    (h : ∀ i ∉ b, f i = 0) : ∑ i, f i = ∑ i : b, f i := by
  calc
    _ = ∑ i ∈ b, f i := (Finset.sum_subset (Finset.subset_univ b) (fun i _ => h i)).symm
    _ = _ := b.sum_subtype (fun _ => Iff.rfl) f

theorem hull_rep {m n} (v : Fin m → Vec n) (b : Finset (Fin m)) (x : Vec n) :
    x ∈ restrictedHull v b ↔ ∃ a ∈ stdSimplex ℝ (Fin m), (∀ i ∉ b, a i = 0) ∧ mix v a = x := by
  classical
  constructor
  · let t := {a : Vec m | a ∈ stdSimplex ℝ (Fin m) ∧ ∀ i ∉ b, a i = 0}
    have ht : Convex ℝ t := by
      intro f hf g hg A B hA hB hAB
      exact ⟨convex_stdSimplex ℝ (Fin m) hf.1 hg.1 hA hB hAB,
        fun i hi => by simp [hf.2 i hi,hg.2 i hi]⟩
    intro hx
    have hx' : x ∈ mix v '' t := convexHull_min (s := v '' (b : Set (Fin m))) (t := mix v '' t)
      (by
        rintro _ ⟨i,hi,rfl⟩
        refine ⟨Pi.single i 1,⟨?_,?_⟩,?_⟩
        · exact ⟨fun j => by simp [Pi.single_apply]; split <;> norm_num, by simp [Pi.single_apply]⟩
        · intro j hj
          simp [Pi.single_apply,show j ≠ i by rintro rfl; exact hj hi,eq_comm]
        · simp [mix_apply,Pi.single_apply,ite_smul]) (ht.linear_image _) hx
    obtain ⟨a,⟨ha,hb⟩,e⟩ := hx'
    exact ⟨a,ha,hb,e⟩
  · rintro ⟨a,ha,hb,rfl⟩
    rw [mix_apply,← Finset.sum_subset (Finset.subset_univ b) (fun i _ hi => by rw [hb i hi,zero_smul])]
    apply (convex_convexHull ℝ _).sum_mem (fun i _ => ha.1 i)
    · exact (Finset.sum_subset (Finset.subset_univ b) (fun i _ => hb i)).trans ha.2
    · intro i hi
      exact subset_convexHull ℝ _ ⟨i,hi,rfl⟩

theorem reps_unique {m n} {v : Fin m → Vec n} {b c : Finset (Fin m)}
    (hb : admissible v b) (hc : admissible v c) {a d : Vec m}
    (ha : a ∈ stdSimplex ℝ (Fin m)) (hd : d ∈ stdSimplex ℝ (Fin m))
    (hab : ∀ i ∉ b, a i = 0) (hdc : ∀ i ∉ c, d i = 0) (hx : mix v a = mix v d) :
    a = d := by
  by_contra h
  have hh := first_sign (a-d) (sub_ne_zero.mpr h)
  have s₁ : ∑ i, (a-d) i = 0 := by simp [Pi.sub_apply,Finset.sum_sub_distrib,ha.2,hd.2]
  have s₂ : ∑ i, (d-a) i = 0 := by simp [Pi.sub_apply,Finset.sum_sub_distrib,ha.2,hd.2]
  rcases hh with h1|h2
  · exact hc _ s₁ (by simp [hx]) (fun i hi => by simpa [hdc i hi] using ha.1 i) h1
  · rw [neg_sub] at h2
    exact hb _ s₂ (by simp [hx]) (fun i hi => by simpa [hab i hi] using hd.1 i) h2

theorem independent_face {m n} {v : Fin m → Vec n} {b : Finset (Fin m)} (hb : admissible v b) :
    AffineIndependent ℝ (fun i : b => v i) := by
  classical
  rw [affineIndependent_iff_of_fintype]
  intro a hsum hmix j
  let w := zeroExtend b a
  have hz (i) (hi : i ∉ b) : w i = 0 := by simp [w,zeroExtend,hi]
  have hw (i : b) : w i = a i := by simp [w,zeroExtend,i.property]
  have hs : ∑ i, w i = 0 := by rw [sum_ext b w hz]; simpa only [hw] using hsum
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hsum (0 : Vec n),
      Finset.weightedVSubOfPoint_apply] at hmix
  have hm : mix v w = 0 := by
    rw [mix_apply,sum_ext b _ (fun i hi => by rw [hz i hi,zero_smul])]
    simpa only [hw,vsub_eq_sub,sub_zero] using hmix
  have hneg := hb w hs hm (fun i hi => (hz i hi).ge)
  have hpos := hb (-w) (by simp [Finset.sum_neg_distrib,hs]) (by simp [hm])
    (fun i hi => by simp [hz i hi])
  have h0 : w = 0 := by
    by_contra h
    exact (first_sign w h).elim hneg hpos
  exact (hw j).symm.trans (congrFun h0 j)

end
end StereoProof

namespace StereoProof
open Set MeasureTheory
open scoped Pointwise
noncomputable section

def vertices (n : ℕ) : Set (Vec n) := insert 0 (range fun i : Fin n => Pi.single i (1:ℝ))
def unitHull (n : ℕ) := convexHull ℝ (vertices n)
def simplexConstant (n : ℕ) : ℝ := volume.real (unitHull n)

theorem unitCompact (n : ℕ) : IsCompact (unitHull n) :=
  ((finite_range _).insert _).isCompact_convexHull ℝ

theorem constant_pos (n : ℕ) : 0 < simplexConstant n := by
  have hs : affineSpan ℝ (vertices n) = ⊤ := by
    apply SetLike.coe_injective
    rw [vertices,affineSpan_insert_zero]
    have he : (fun i : Fin n => Pi.single i (1:ℝ)) = (Pi.basisFun ℝ (Fin n) : Fin n → Vec n) :=
      funext fun i => (Pi.basisFun_apply ℝ (Fin n) i).symm
    rw [he,(Pi.basisFun ℝ (Fin n)).span_eq]
    rfl
  have hi : (interior (unitHull n)).Nonempty := by
    apply (convex_convexHull ℝ _).interior_nonempty_iff_affineSpan_eq_top.mpr
    rwa [affineSpan_convexHull]
  exact ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le
    (isOpen_interior.measure_pos volume hi) (measure_mono interior_subset))) (unitCompact n).measure_ne_top

def edgeMatrix {n} (p : Fin (n+1) → Vec n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => p j.succ i - p 0 i

theorem simplex_measure {n} (p : Fin (n+1) → Vec n) :
    volume.real (convexHull ℝ (range p)) = |(edgeMatrix p).det| * simplexConstant n := by
  classical
  let L := (edgeMatrix p).toLin'
  let F : Vec n →ᵃ[ℝ] Vec n :=
    (AffineEquiv.constVAdd ℝ (Vec n) (p 0)).toAffineMap.comp L.toAffineMap
  have evalF (x : Vec n) : F x = p 0 + L x := rfl
  have hcol (j : Fin n) : L (Pi.single j 1) = p j.succ - p 0 := by
    change (edgeMatrix p).toLin' (Pi.single j 1) = _
    rw [Matrix.toLin'_apply,Matrix.mulVec_single]
    simp [edgeMatrix,Matrix.col]
    rfl
  have hv : F '' vertices n = range p := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      rcases hx with rfl|⟨j,rfl⟩
      · exact ⟨0,by simp [evalF]⟩
      · exact ⟨j.succ,by simp [evalF,hcol]⟩
    · rintro ⟨i,rfl⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ⟨0,Or.inl rfl,by simp [evalF]⟩
      · exact ⟨Pi.single j 1,Or.inr ⟨j,rfl⟩,by simp [evalF,hcol]⟩
  have hset : convexHull ℝ (range p) = (p 0) +ᵥ (L '' unitHull n) := by
    rw [← hv,← F.image_convexHull]
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨L x,⟨x,hx,rfl⟩,rfl⟩
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨x,hx,rfl⟩
  rw [hset,measureReal_def,measure_vadd,Measure.addHaar_image_linearMap,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _),LinearMap.det_toLin']
  rfl

end
end StereoProof

namespace StereoProof
open Set MeasureTheory
noncomputable section

theorem down {m n} {v : Fin m → Vec n} {b c : Finset (Fin m)}
    (hc : admissible v c) (h : b ⊆ c) : admissible v b :=
  fun w hs hm hp => hc w hs hm (fun i hi => hp i (fun hbi => hi (h hbi)))

theorem card_bound {m n} {v : Fin m → Vec n} {b : Finset (Fin m)} (h : admissible v b) :
    b.card ≤ n+1 := by
  have hh := (independent_face h).card_le_finrank_succ
  have hd := Submodule.finrank_le (vectorSpan ℝ (range (fun i : b => v i)))
  simp [Vec] at hh hd
  omega

theorem faceRange {m n} (v : Fin m → Vec n) (b : Finset (Fin m)) :
    v '' (b : Set (Fin m)) = range (fun i : b => v i) := by ext; simp

theorem small_null {m n} {v : Fin m → Vec n} {b : Finset (Fin m)}
    (h : admissible v b) (hsmall : b.card ≠ n+1) : volume (restrictedHull v b) = 0 := by
  rw [restrictedHull,faceRange]
  apply measure_mono_null (convexHull_subset_affineSpan _)
  apply Measure.addHaar_affineSubspace
  intro hfull
  have := (independent_face h).affineSpan_eq_top_iff_card_eq_finrank_add_one.mp hfull
  exact hsmall (by simpa [Vec] using this)

theorem disjoint_measure {m n} {v : Fin m → Vec n} {b c : Finset (Fin m)}
    (hb : admissible v b) (hc : admissible v c) (hne : b ≠ c) :
    volume (restrictedHull v b ∩ restrictedHull v c) = 0 := by
  classical
  have hcard : (b ∩ c).card ≠ n+1 := by
    intro he
    have b_le := card_bound hb
    have c_le := card_bound hc
    have h₁ : b ∩ c = b := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have h₂ : b ∩ c = c := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hne (h₁.symm.trans h₂)
  apply measure_mono_null (t := restrictedHull v (b ∩ c)) _ (small_null (down hb Finset.inter_subset_left) hcard)
  intro x hx
  obtain ⟨a,ha,hab,e⟩ := (hull_rep v b x).mp hx.1
  obtain ⟨d,hd,hdc,f⟩ := (hull_rep v c x).mp hx.2
  obtain rfl := reps_unique hb hc ha hd hab hdc (e.trans f.symm)
  apply (hull_rep v _ x).mpr
  exact ⟨a,ha,fun i hi => by
    by_cases h : i ∈ b
    · exact hdc i (fun hc' => hi (Finset.mem_inter.mpr ⟨h,hc'⟩))
    · exact hab i h,e⟩

def chosen {m n} (v : Fin m → Vec n) : Finset (Finset (Fin m)) := by
  classical exact Finset.univ.filter (admissible v)

theorem union_cells {m n} (v : Fin m → Vec n) :
    (⋃ b ∈ chosen v, restrictedHull v b) = convexHull ℝ (range v) := by
  classical
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨b,_,hx⟩
    exact convexHull_mono (image_subset_range _ _) hx
  · intro hx
    obtain ⟨b,hb,a,ha,hb',e⟩ := covered v x hx
    refine ⟨b,by simpa [chosen] using hb,(hull_rep v _ _).mpr ⟨a,ha,?_,e⟩⟩
    intro i hi
    exact le_antisymm (le_of_not_gt (fun hp => hi ((hb' i).mp hp))) (ha.1 i)

def orderPoints {m n} (v : Fin m → Vec n) (b : Finset (Fin m)) (h : b.card = n+1) :
    Fin (n+1) → Vec n := fun j => v (b.orderIsoOfFin h j)

def faceScore {m n} (v : Fin m → Vec n) (b : Finset (Fin m)) : ℝ :=
  if h : b.card = n+1 then |(edgeMatrix (orderPoints v b h)).det| else 0

def score {m n} (v : Fin m → Vec n) : ℝ := ∑ b ∈ chosen v, faceScore v b

theorem face_volume {m n} {v : Fin m → Vec n} {b : Finset (Fin m)} (hb : admissible v b) :
    volume.real (restrictedHull v b) = faceScore v b * simplexConstant n := by
  by_cases h : b.card = n+1
  · have eqv : v '' (b : Set (Fin m)) = range (orderPoints v b h) := by
      rw [faceRange]
      ext x
      constructor
      · rintro ⟨i,rfl⟩
        obtain ⟨j,rfl⟩ := (b.orderIsoOfFin h).surjective i
        exact ⟨j,rfl⟩
      · rintro ⟨j,rfl⟩
        exact ⟨b.orderIsoOfFin h j,rfl⟩
    simpa [restrictedHull,eqv,faceScore,h] using simplex_measure (orderPoints v b h)
  · simp [faceScore,h,measureReal_def,small_null hb h]

theorem score_correct {m n} (v : Fin m → Vec n) :
    volume.real (convexHull ℝ (range v)) = score v * simplexConstant n := by
  classical
  have hc (b : Finset (Fin m)) : IsCompact (restrictedHull v b) :=
    (b.finite_toSet.image v).isCompact_convexHull ℝ
  rw [← union_cells v,measureReal_biUnion_finset₀ (h := fun b _ => (hc b).measure_ne_top),score,Finset.sum_mul]
  · exact Finset.sum_congr rfl (fun b hb => face_volume (by simpa [chosen] using hb))
  · intro b hb c hc' hne
    change volume (restrictedHull v b ∩ restrictedHull v c) = 0
    exact disjoint_measure (by simpa [chosen] using hb) (by simpa [chosen] using hc') hne
  · exact fun b _ => (hc b).isClosed.measurableSet.nullMeasurableSet

end
end StereoProof

namespace StereoProof
open OMA.S_mo_258067
noncomputable section
abbrev Env (α : Type) := α → ℝ
def TD {α} (f : Env α → ℝ) := ∃ e : Term α, ∀ ρ, e.eval ρ = f ρ
def FD {α} (P : Env α → Prop) := ∃ e : Formula α, ∀ ρ, e.holds ρ ↔ P ρ
variable {α : Type}

theorem td_var (i : α) : TD (fun ρ : Env α => ρ i) := ⟨.var i,fun _ => rfl⟩
theorem td_lit (i : ℤ) : TD (fun _ : Env α => (i:ℝ)) := ⟨.lit i,fun _ => rfl⟩
theorem td_zero : TD (fun _ : Env α => (0:ℝ)) := by simpa using (td_lit (α := α) 0)
theorem td_one : TD (fun _ : Env α => (1:ℝ)) := by simpa using (td_lit (α := α) 1)
theorem TD.add {f g : Env α → ℝ} (a : TD f) (b : TD g) : TD (fun ρ => f ρ + g ρ) := by
  obtain ⟨e,he⟩ := a; obtain ⟨d,hd⟩ := b; exact ⟨.add e d,fun ρ => congrArg₂ (· + ·) (he ρ) (hd ρ)⟩
theorem TD.neg {f : Env α → ℝ} (a : TD f) : TD (fun ρ => -f ρ) := by
  obtain ⟨e,he⟩ := a; exact ⟨.neg e,fun ρ => congrArg Neg.neg (he ρ)⟩
theorem TD.sub {f g : Env α → ℝ} (a : TD f) (b : TD g) : TD (fun ρ => f ρ - g ρ) := by
  simpa [sub_eq_add_neg] using a.add b.neg
theorem TD.mul {f g : Env α → ℝ} (a : TD f) (b : TD g) : TD (fun ρ => f ρ * g ρ) := by
  obtain ⟨e,he⟩ := a; obtain ⟨d,hd⟩ := b; exact ⟨.mul e d,fun ρ => congrArg₂ (· * ·) (he ρ) (hd ρ)⟩
theorem TD.div {f g : Env α → ℝ} (a : TD f) (b : TD g) : TD (fun ρ => f ρ / g ρ) := by
  obtain ⟨e,he⟩ := a; obtain ⟨d,hd⟩ := b; exact ⟨.div e d,fun ρ => congrArg₂ (· / ·) (he ρ) (hd ρ)⟩
theorem TD.le {f g : Env α → ℝ} (a : TD f) (b : TD g) : FD (fun ρ => f ρ ≤ g ρ) := by
  obtain ⟨e,he⟩ := a; obtain ⟨d,hd⟩ := b; exact ⟨.le e d,fun ρ => by simp [Formula.holds,he,hd]⟩
theorem FD.not {p : Env α → Prop} (a : FD p) : FD (fun ρ => ¬p ρ) := by
  obtain ⟨e,he⟩ := a; exact ⟨.no e,fun ρ => not_congr (he ρ)⟩
theorem FD.and {p q : Env α → Prop} (a : FD p) (b : FD q) : FD (fun ρ => p ρ ∧ q ρ) := by
  obtain ⟨e,he⟩ := a; obtain ⟨d,hd⟩ := b; exact ⟨.both e d,fun ρ => and_congr (he ρ) (hd ρ)⟩
theorem FD.or {p q : Env α → Prop} (a : FD p) (b : FD q) : FD (fun ρ => p ρ ∨ q ρ) := by
  simpa only [not_and_or,not_not] using (a.not.and b.not).not
theorem FD.imp {p q : Env α → Prop} (a : FD p) (b : FD q) : FD (fun ρ => p ρ → q ρ) := by
  simpa [imp_iff_not_or] using a.not.or b
theorem TD.eq {f g : Env α → ℝ} (a : TD f) (b : TD g) : FD (fun ρ => f ρ = g ρ) := by
  simpa only [le_antisymm_iff] using (a.le b).and (b.le a)
theorem TD.lt {f g : Env α → ℝ} (a : TD f) (b : TD g) : FD (fun ρ => f ρ < g ρ) := by
  simpa using (b.le a).not
theorem fd_const (p : Prop) : FD (fun _ : Env α => p) := by
  classical
  by_cases h : p
  · simpa [h,FD,Formula.holds] using (show FD (fun _ : Env α => (0:ℝ) ≤ 0) from td_zero.le td_zero)
  · simpa [h, show ¬ (1:ℝ) ≤ 0 by norm_num] using (show FD (fun _ : Env α => (1:ℝ) ≤ 0) from td_one.le td_zero)
theorem fd_all {ι : Type} [Fintype ι] (p : ι → Env α → Prop) (h : ∀ i, FD (p i)) :
    FD (fun ρ => ∀ i, p i ρ) := by
  classical
  have aux (s : Finset ι) : FD (fun ρ => ∀ i ∈ s, p i ρ) := by
    induction s using Finset.induction_on with
    | empty => simpa using (fd_const (α := α) True)
    | insert i s _ ih => simpa using (h i).and ih
  simpa using aux Finset.univ
theorem fd_any {ι : Type} [Fintype ι] (p : ι → Env α → Prop) (h : ∀ i, FD (p i)) :
    FD (fun ρ => ∃ i, p i ρ) := by
  simpa using (fd_all (fun i ρ => ¬ p i ρ) (fun i => (h i).not)).not
theorem fd_ex {k} (p : (Fin k → ℝ) → Env α → Prop)
    (h : FD (fun r : Env (Fin k ⊕ α) => p (r ∘ Sum.inl) (r ∘ Sum.inr))) :
    FD (fun ρ => ∃ x, p x ρ) := by
  obtain ⟨e,he⟩ := h
  exact ⟨.ex k e,fun ρ => exists_congr fun x => he (Sum.elim x ρ)⟩
theorem fd_forall {k} (p : (Fin k → ℝ) → Env α → Prop)
    (h : FD (fun r : Env (Fin k ⊕ α) => p (r ∘ Sum.inl) (r ∘ Sum.inr))) :
    FD (fun ρ => ∀ x, p x ρ) := by
  simpa only [not_exists,not_not] using (fd_ex (fun x ρ => ¬p x ρ) h.not).not

def ren {β} (f : α → β) : Term α → Term β
  | .var i => .var (f i)
  | .lit z => .lit z
  | .add a b => .add (ren f a) (ren f b)
  | .mul a b => .mul (ren f a) (ren f b)
  | .neg a => .neg (ren f a)
  | .div a b => .div (ren f a) (ren f b)
theorem ren_eval {β} (f : α → β) (a : Term α) (ρ : Env β) : (ren f a).eval ρ = a.eval (ρ ∘ f) := by
  induction a <;> simp_all [ren, Term.eval]
theorem TD.renamed {β} {g : Env α → ℝ} (h : TD g) (f : α → β) :
    TD (fun ρ => g (ρ ∘ f)) := by
  obtain ⟨e,he⟩ := h; exact ⟨ren f e,fun ρ => (ren_eval f e ρ).trans (he _)⟩

theorem td_sum {ι : Type} (s : Finset ι) (f : ι → Env α → ℝ) (h : ∀ i, TD (f i)) :
    TD (fun ρ => ∑ i ∈ s, f i ρ) := by
  classical induction s using Finset.induction_on with
  | empty => simpa using (td_zero (α := α))
  | insert i s hi ih => simpa [hi] using (h i).add ih
theorem td_prod {ι : Type} (s : Finset ι) (f : ι → Env α → ℝ) (h : ∀ i, TD (f i)) :
    TD (fun ρ => ∏ i ∈ s, f i ρ) := by
  classical induction s using Finset.induction_on with
  | empty => simpa using (td_one (α := α))
  | insert i s hi ih => simpa [hi] using (h i).mul ih
end
end StereoProof

namespace StereoProof
open OMA.S_mo_258067
noncomputable section
variable {α : Type}
/-- A finite piecewise term can be substituted in any definable test. -/
def PW (f : Env α → ℝ) : Prop :=
  ∀ K : Env α → ℝ → Prop, (∀ g, TD g → FD (fun ρ => K ρ (g ρ))) → FD (fun ρ => K ρ (f ρ))

theorem TD.pw {f : Env α → ℝ} (h : TD f) : PW f := fun _ hk => hk _ h
theorem pw_if (c : Env α → Prop) [DecidablePred c] {f g : Env α → ℝ}
    (hc : FD c) (hf : PW f) (hg : PW g) : PW (fun ρ => if c ρ then f ρ else g ρ) := by
  intro K h
  convert (hc.and (hf K h)).or (hc.not.and (hg K h)) using 1
  funext ρ
  by_cases hc' : c ρ <;> simp [hc']
theorem PW.add {f g : Env α → ℝ} (a : PW f) (b : PW g) : PW (fun ρ => f ρ + g ρ) := by
  intro K h
  exact a (fun ρ x => K ρ (x+g ρ)) (fun u hu =>
    b (fun ρ y => K ρ (u ρ+y)) (fun v hv => h _ (hu.add hv)))
theorem PW.le {f g : Env α → ℝ} (a : PW f) (b : PW g) : FD (fun ρ => f ρ ≤ g ρ) :=
  a (fun ρ x => x ≤ g ρ) (fun u hu => b (fun ρ y => u ρ ≤ y) (fun _ hv => hu.le hv))
theorem TD.abs_pw {f : Env α → ℝ} (a : TD f) : PW (fun ρ => |f ρ|) := by
  simpa only [abs, max_def] using pw_if (fun ρ => f ρ ≤ -f ρ) (a.le a.neg) a.neg.pw a.pw
theorem pw_sum {ι : Type} (s : Finset ι) (f : ι → Env α → ℝ) (h : ∀ i, PW (f i)) :
    PW (fun ρ => ∑ i ∈ s, f i ρ) := by
  classical induction s using Finset.induction_on with
  | empty => simpa using (td_zero (α := α)).pw
  | insert i s hi ih => simpa [hi] using (h i).add ih

theorem td_det {n : ℕ} (M : Env α → Matrix (Fin n) (Fin n) ℝ) (h : ∀ i j, TD (fun ρ => M ρ i j)) :
    TD (fun ρ => (M ρ).det) := by
  simp only [Matrix.det_apply']
  exact td_sum _ _ (fun σ => (td_lit ((Equiv.Perm.sign σ : ℤˣ) : ℤ)).mul
    (td_prod _ _ (fun i => h (σ i) i)))
end
end StereoProof

namespace StereoProof
open OMA.S_mo_258067
noncomputable section
variable {α : Type}

theorem fd_negFirst {m} (w : Env α → Vec m) (h : ∀ i, TD (fun ρ => w ρ i)) :
    FD (fun ρ => negFirst (w ρ)) := by
  unfold negFirst
  exact fd_any _ (fun i => ((h i).lt td_zero).and (fd_all _ (fun j =>
    (fd_const (j < i)).imp ((h j).eq td_zero))))

theorem fd_mixzero {m n} (v : Env α → Fin m → Vec n) (w : Env α → Vec m)
    (hv : ∀ i j, TD (fun ρ => v ρ i j)) (hw : ∀ i, TD (fun ρ => w ρ i)) :
    FD (fun ρ => mix (v ρ) (w ρ) = 0) := by
  have he (ρ) : mix (v ρ) (w ρ) = 0 ↔ ∀ j, (∑ i, w ρ i * v ρ i j) = 0 := by
    simp only [mix_apply,funext_iff,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
  simp only [he]
  exact fd_all _ (fun j => (td_sum _ _ (fun i => (hw i).mul (hv i j))).eq td_zero)

theorem fd_adm {m n} (v : Env α → Fin m → Vec n) (hv : ∀ i j, TD (fun ρ => v ρ i j))
    (b : Finset (Fin m)) : FD (fun ρ => admissible (v ρ) b) := by
  classical
  unfold admissible
  apply fd_forall
  let w : Env (Fin m ⊕ α) → Vec m := fun ρ i => ρ (Sum.inl i)
  let v' : Env (Fin m ⊕ α) → Fin m → Vec n := fun ρ => v (ρ ∘ Sum.inr)
  have hw (i) : TD (fun ρ => w ρ i) := td_var _
  have hv' (i j) : TD (fun ρ => v' ρ i j) := (hv i j).renamed _
  exact ((td_sum _ _ hw).eq td_zero).imp ((fd_mixzero v' w hv' hw).imp
    ((fd_all _ (fun i => (fd_const (i ∉ b)).imp (td_zero.le (hw i)))).imp (fd_negFirst w hw).not))

theorem pw_score {m n} (v : Env α → Fin m → Vec n) (hv : ∀ i j, TD (fun ρ => v ρ i j)) :
    PW (fun ρ => score (v ρ)) := by
  classical
  simp only [score,chosen,Finset.sum_filter]
  apply pw_sum
  intro b
  apply pw_if _ (fd_adm v hv b) _ td_zero.pw
  by_cases hb : b.card = n+1
  · simp only [faceScore,dif_pos hb]
    apply TD.abs_pw
    apply td_det
    intro i j
    exact (hv _ i).sub (hv _ i)
  · simpa [faceScore,hb] using (td_zero (α := α)).pw

end
end StereoProof

namespace StereoProof
open OMA.S_mo_258067
noncomputable section
variable {α : Type}

theorem td_dot {k} (f g : Env α → Vec k)
    (hf : ∀ i, TD fun ρ => f ρ i) (hg : ∀ i, TD fun ρ => g ρ i) :
    TD (fun ρ => dot (f ρ) (g ρ)) := td_sum _ _ (fun i => (hf i).mul (hg i))

theorem fd_valid {n m} (p : Env α → Fin m → Vec (n+1)) (s : Env α → Vec (n+1))
    (hp : ∀ i j, TD fun ρ => p ρ i j) (hs : ∀ j, TD fun ρ => s ρ j) :
    FD (fun ρ => valid (p ρ) (s ρ)) := by
  have hne (ρ : Env α) (i) : p ρ i ≠ s ρ ↔ ¬ ∀ j, p ρ i j = s ρ j := not_congr funext_iff
  simp only [valid,hne]
  exact ((td_dot s s hs hs).eq td_one).and
    (fd_all _ (fun i => (fd_all _ (fun j => (hp i j).eq (hs j))).not))

theorem td_project {n} (s p : Env α → Vec (n+1))
    (hs : ∀ j, TD fun ρ => s ρ j) (hp : ∀ j, TD fun ρ => p ρ j) (j : Fin n) :
    TD (fun ρ => project (s ρ) (p ρ) j) := by
  let u : Env α → Vec (n+1) := fun ρ => s ρ - Pi.single 0 1
  let x : Env α → Vec (n+1) := fun ρ => s ρ + (2 / (1-dot (s ρ) (p ρ))) • (p ρ-s ρ)
  have two : TD (fun _ : Env α => (2:ℝ)) := by simpa using td_lit (α := α) 2
  have hu (i) : TD (fun ρ => u ρ i) := by
    apply (hs i).sub
    by_cases hi : 0 = i
    · subst i; simpa using (td_one (α := α))
    · simpa [Pi.single_apply,hi] using (td_zero (α := α))
  have hx (i) : TD (fun ρ => x ρ i) :=
    (hs i).add ((two.div (td_one.sub (td_dot s p hs hp))).mul ((hp i).sub (hs i)))
  exact (hx j.succ).sub (((two.mul (td_dot u x hu hx)).div (td_dot u u hu hu)).mul (hu j.succ))

theorem pw_project {n m} (p : Env α → Fin m → Vec (n+1)) (s : Env α → Vec (n+1))
    (hp : ∀ i j, TD fun ρ => p ρ i j) (hs : ∀ j, TD fun ρ => s ρ j) :
    PW (fun ρ => score (fun i => project (s ρ) (p ρ i))) :=
  pw_score _ (fun i j => td_project s (fun ρ => p ρ i) hs (hp i) j)

theorem fd_optimal (n m : ℕ) :
    let α := (Fin m × Fin (n+1)) ⊕ Fin (n+1)
    let p : Env α → Fin m → Vec (n+1) := fun ρ i j => ρ (Sum.inl (i,j))
    let s : Env α → Vec (n+1) := fun ρ j => ρ (Sum.inr j)
    FD (fun ρ => valid (p ρ) (s ρ) ∧ ∀ t, valid (p ρ) t → hullVolume (p ρ) (s ρ) ≤ hullVolume (p ρ) t) := by
  dsimp only
  let β := (Fin m × Fin (n+1)) ⊕ Fin (n+1)
  let p : Env β → Fin m → Vec (n+1) := fun ρ i j => ρ (Sum.inl (i,j))
  let s : Env β → Vec (n+1) := fun ρ j => ρ (Sum.inr j)
  apply (fd_valid p s (fun _ _ => td_var _) (fun _ => td_var _)).and
  apply fd_forall
  let p' : Env (Fin (n+1) ⊕ β) → Fin m → Vec (n+1) := fun ρ => p (ρ ∘ Sum.inr)
  let s' : Env (Fin (n+1) ⊕ β) → Vec (n+1) := fun ρ => s (ρ ∘ Sum.inr)
  let t' : Env (Fin (n+1) ⊕ β) → Vec (n+1) := fun ρ j => ρ (Sum.inl j)
  apply (fd_valid p' t' (fun _ _ => td_var _) (fun _ => td_var _)).imp
  simp only [hullVolume,score_correct,mul_le_mul_iff_left₀ (constant_pos n)]
  exact (pw_project p' s' (fun _ _ => td_var _) (fun _ => td_var _)).le
    (pw_project p' t' (fun _ _ => td_var _) (fun _ => td_var _))
end
end StereoProof

theorem OMA.solution : type_of% @OMA.S_mo_258067.main := by
  classical
  choose code spec using StereoProof.fd_optimal
  exact ⟨code, fun n m p _ s => spec n m (Sum.elim (fun ij => p ij.1 ij.2) s)⟩
