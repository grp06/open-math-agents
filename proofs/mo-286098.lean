import OMAStatements.S_mo_286098
import Mathlib

/-!
Recognize the full singular locus by checking a finite set of order patterns
of affine functions. Mixed strict and weak inequalities use a homogeneous
scale and Fourier-Motzkin elimination. Local affinity is tested on all
realizable refinements. The convex-cover lemma forces every complete
hyperplane in the singular locus to be one of the candidate equality walls.
-/

namespace MaxProof
open OMA.S_mo_286098
noncomputable section
theorem val_drop {n} (r : Row (n+1)) (t : ℝ) (x : Fin n → ℝ) :
    val r (Fin.cons t x) = r.a 0*t + val (dropRow r) x := by
  simp [val,dropRow,Fin.sum_univ_succ,Fin.tail]; ring


theorem val_combine {n} (l u : Row (n+1)) (x : Fin n → ℝ) :
    val (combineRow l u) x = l.a 0 * val (dropRow u) x - u.a 0 * val (dropRow l) x := by
  simp only [val,combineRow,dropRow,Fin.tail,sub_mul,Finset.sum_sub_distrib,
    mul_assoc,Finset.mul_sum, mul_add]
  ring


theorem bounds_between (lo hi : Finset ℝ) (hc : ∀ a ∈ lo, ∀ b ∈ hi, a ≤ b) :
    ∃ t : ℝ, (∀ a ∈ lo, a ≤ t) ∧ ∀ b ∈ hi, t ≤ b := by
  classical
  by_cases h : lo.Nonempty
  · exact ⟨lo.max' h,fun a hmem => lo.le_max' a hmem,hc _ (lo.max'_mem h)⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    by_cases hh : hi.Nonempty
    · exact ⟨hi.min' hh,by simp,fun b hb => hi.min'_le b hb⟩
    · exact ⟨0,by simp,by simp [Finset.not_nonempty_iff_eq_empty.mp hh]⟩


theorem eliminate_iff {n} (rows : List (Row (n+1))) (x : Fin n → ℝ) :
    (∀ r ∈ eliminate rows, 0 ≤ val r x) ↔
    ∃ t : ℝ, ∀ r ∈ rows, 0 ≤ val r (Fin.cons t x) := by
  classical
  constructor
  · intro h
    let cut (r : Row (n+1)) := -val (dropRow r) x / r.a 0
    let ls := (rows.filter (fun r => 0 < r.a 0)).map cut
    let us := (rows.filter (fun r => r.a 0 < 0)).map cut
    obtain ⟨t,htl,htu⟩ := bounds_between ls.toFinset us.toFinset (by
      intro a ha b hb
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha : a ∈ ls)
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb : b ∈ us)
      have hl' : 0 < l.a 0 := of_decide_eq_true (List.mem_filter.mp hl).2
      have hu' : u.a 0 < 0 := of_decide_eq_true (List.mem_filter.mp hu).2
      have hh := h (combineRow l u) (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨l,hl,List.mem_map.mpr ⟨u,hu,rfl⟩⟩))
      rw [val_combine] at hh
      dsimp [cut]
      rw [div_le_iff₀ hl',div_mul_eq_mul_div,le_div_iff_of_neg hu']
      nlinarith)
    refine ⟨t,fun r hr => ?_⟩
    rw [val_drop]
    rcases lt_trichotomy (r.a 0) 0 with hn|hz|hp
    · have ha := htu (cut r) (List.mem_toFinset.mpr (List.mem_map.mpr
          ⟨r,List.mem_filter.mpr ⟨hr,decide_eq_true hn⟩,rfl⟩) : cut r ∈ us.toFinset)
      have := (le_div_iff_of_neg hn).mp ha
      linarith
    · have hh := h (dropRow r) (List.mem_append_left _ (List.mem_map.mpr
          ⟨r,List.mem_filter.mpr ⟨hr,decide_eq_true hz⟩,rfl⟩))
      simpa [hz] using hh
    · have ha := htl (cut r) (List.mem_toFinset.mpr (List.mem_map.mpr
          ⟨r,List.mem_filter.mpr ⟨hr,decide_eq_true hp⟩,rfl⟩) : cut r ∈ ls.toFinset)
      have := (div_le_iff₀ hp).mp ha
      linarith
  · rintro ⟨t,h⟩ r hr
    rcases List.mem_append.mp hr with hz|hp
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hz
      have hs0 : s.a 0 = 0 := of_decide_eq_true (List.mem_filter.mp hs).2
      simpa [val_drop,hs0] using h s (List.mem_filter.mp hs).1
    · obtain ⟨l,hl,hw⟩ := List.mem_flatMap.mp hp
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
      have hl' : 0 < l.a 0 := of_decide_eq_true (List.mem_filter.mp hl).2
      have hu' : u.a 0 < 0 := of_decide_eq_true (List.mem_filter.mp hu).2
      have a := h l (List.mem_filter.mp hl).1
      have b := h u (List.mem_filter.mp hu).1
      rw [val_drop] at a b
      rw [val_combine]
      nlinarith [mul_nonneg hl'.le b,mul_nonneg (neg_nonneg.mpr hu'.le) a]


theorem feasible_iff (n) (rows : List (Row n)) :
    feasible n rows = true ↔ ∃ x : Fin n → ℝ, ∀ r ∈ rows, 0 ≤ val r x := by
  induction n with
  | zero =>
    simp [feasible,val]
  | succ n ih =>
    rw [feasible,ih]
    simp_rw [eliminate_iff]
    constructor
    · rintro ⟨x,t,h⟩
      exact ⟨Fin.cons t x,h⟩
    · rintro ⟨x,h⟩
      exact ⟨Fin.tail x,x 0,by simpa using h⟩
end
end MaxProof

namespace MaxProof
open OMA.S_mo_286098 Set Filter
open scoped Topology
noncomputable section
theorem continuous_val {n} (r : Row n) : Continuous (val r) := by unfold val; fun_prop
def segmentPt {n} (x y : V n) (t : ℝ) := (1-t) • x + t • y
theorem val_segment {n} (r : Row n) (x y : V n) (t : ℝ) :
    val r (segmentPt x y t) = (1-t)*val r x + t*val r y := by
  simp only [val,segmentPt,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  have h₁ : (∑ i, r.a i * ((1-t)*x i)) = ∑ i, (1-t)*(r.a i*x i) :=
    Finset.sum_congr rfl fun _ _ => by ring
  have h₂ : (∑ i, r.a i * (t*y i)) = ∑ i, t*(r.a i*y i) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [h₁,h₂]; ring

theorem near_segment {n} {U : Set (V n)} (hU : IsOpen U) {x : V n} (hx : x ∈ U) (y : V n) :
    ∃ t : ℝ, t ∈ Ioo 0 1 ∧ segmentPt x y t ∈ U := by
  have hcont : Continuous (segmentPt x y) := by unfold segmentPt; fun_prop
  have hx' : segmentPt x y 0 ∈ U := by simpa [segmentPt] using hx
  have hnear : ∀ᶠ t in 𝓝[>] (0:ℝ), segmentPt x y t ∈ U :=
    nhdsWithin_le_nhds (hcont.continuousAt (hU.mem_nhds hx'))
  have hi : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 1 := Ioo_mem_nhdsGT (by norm_num)
  exact (hi.and hnear).exists

theorem wall_value {n} (r s : Row n) (x : V n) : val (wall r s) x = val r x - val s x := by
  simp [val,wall,sub_mul,Finset.sum_sub_distrib]; ring

/-- A convex set covered by finitely many affine zero sets lies in one of them. -/
theorem covering {n} (C : Set (V n)) (hC : Convex ℝ C) (hN : C.Nonempty) (rs : List (Row n))
    (h : ∀ x ∈ C, ∃ r ∈ rs, val r x = 0) : ∃ r ∈ rs, ∀ x ∈ C, val r x = 0 := by
  classical
  by_contra hall
  push Not at hall
  have avoid (ss : List (Row n)) (hs : ∀ r ∈ ss, ∃ x ∈ C, val r x ≠ 0) :
      ∃ x ∈ C, ∀ r ∈ ss, val r x ≠ 0 := by
    induction ss with
    | nil => obtain ⟨x,hx⟩ := hN; exact ⟨x,hx,by simp⟩
    | cons r ss ih =>
      obtain ⟨x,hx,hgood⟩ := ih (fun r' hr' => hs r' (List.mem_cons_of_mem _ hr'))
      by_cases hh : val r x = 0
      · obtain ⟨y,hy,hn⟩ := hs r (List.mem_cons_self ..)
        let U := {z : V n | ∀ q ∈ ss, val q z ≠ 0}
        have ho : IsOpen U := by
          classical
          have eqU : U = ⋂ q : {q // q ∈ ss.toFinset}, {z | val q.val z ≠ 0} := by
            ext z; simp [U]
          rw [eqU]
          exact isOpen_iInter_of_finite fun q => isOpen_ne_fun (continuous_val _) continuous_const
        obtain ⟨t,ht,hu⟩ := near_segment ho hgood y
        refine ⟨segmentPt x y t,hC hx hy (by linarith [ht.2]) ht.1.le (by ring),?_⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl|hq
        · simp [val_segment,hh,ht.1.ne',hn]
        · exact hu q hq
      · exact ⟨x,hx,by simpa [hh] using hgood⟩
  obtain ⟨x,hx,hx'⟩ := avoid rs hall
  obtain ⟨r,hr,he⟩ := h x hx
  exact hx' r hr he

theorem zeroSet_convex {n} (r : Row n) : Convex ℝ (zeroSet r) := by
  intro x hx y hy a b ha hb hab
  change val r (a • x + b • y) = 0
  rw [show a = 1-b by linarith]
  change val r (segmentPt x y b) = 0
  rw [val_segment,show val r x=0 from hx,show val r y=0 from hy]; ring

theorem val_bump {n} (r : Row n) (x : V n) (i : Fin n) (d : ℝ) :
    val r (x + d • Pi.single i 1) = val r x + d*r.a i := by
  classical
  simp [val,Pi.single_apply,Pi.add_apply,Pi.smul_apply,mul_add,Finset.sum_add_distrib,
    mul_ite,ite_mul,add_mul,add_assoc,mul_comm]

theorem vanishes_on_open {n} (r : Row n) {U : Set (V n)} (ho : IsOpen U) (hn : U.Nonempty)
    (h : ∀ x ∈ U, val r x = 0) : ∀ x, val r x = 0 := by
  obtain ⟨x,hx⟩ := hn
  have ha (i : Fin n) : r.a i = 0 := by
    obtain ⟨t,ht,hu⟩ := near_segment ho hx (x+Pi.single i 1)
    have he : segmentPt x (x+Pi.single i 1) t = x+t • Pi.single i 1 := by
      unfold segmentPt; module
    rw [he] at hu
    have hz := h _ hu
    rw [val_bump,h _ hx,zero_add] at hz
    exact (mul_eq_zero.mp hz).resolve_left ht.1.ne'
  have hc : r.c = 0 := by simpa [val,ha] using h x hx
  simp [val,ha,hc]
end
end MaxProof

namespace MaxProof
open OMA.S_mo_286098
noncomputable section

def pattern {n m} (a : Fin m → Row n) (x : V n) : Table m := fun i j => decide (val (a i) x ≤ val (a j) x)

@[simp] theorem mem_enum {ι : Type} [Fintype ι] (i : ι) : i ∈ enumerate ι := by simp [enumerate]
@[simp] theorem mem_pairs {m} (i : Fin m × Fin m) : i ∈ pairs m := mem_enum i
theorem val_wall {n} (r s : Row n) (x : V n) : val (wall r s) x = val r x - val s x := by
  simp [val,wall,sub_mul,Finset.sum_sub_distrib]; ring

theorem val_hom {n} (r : Row n) (b t : ℝ) (x : V n) :
    val (⟨b,Fin.cons r.c r.a⟩ : Row (n+1)) (Fin.cons t (t • x)) = b + t * val r x := by
  simp only [val,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Pi.smul_apply,smul_eq_mul,mul_add,Finset.mul_sum]
  congr 1
  rw [mul_comm r.c t]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem constraints_iff {n m} (a : Fin m → Row n) (s : Table m) (t : ℝ) (x : V n) :
    (∀ r ∈ constraints a s, 0 ≤ val r (Fin.cons t (t • x))) ↔
    1 ≤ t ∧ ∀ i j, if s i j then 0 ≤ t * (val (a j) x - val (a i) x)
      else 1 ≤ t * (val (a i) x - val (a j) x) := by
  have h0 : val (⟨-1, Fin.cons 1 0⟩ : Row (n+1)) (Fin.cons t (t • x)) = -1+t := by
    simp [val,Fin.sum_univ_succ]
  simp only [constraints,List.forall_mem_cons,List.forall_mem_map,h0]
  constructor
  · rintro ⟨h,hs⟩
    refine ⟨by linarith,fun i j => ?_⟩
    specialize hs (i,j) (mem_pairs _)
    cases hh : s i j <;> simpa [hh,val_hom,val_wall] using hs
  · rintro ⟨h,hs⟩
    refine ⟨by linarith,?_⟩
    rintro ⟨i,j⟩ _
    specialize hs i j
    cases hh : s i j <;> simpa [hh,val_hom,val_wall] using hs

theorem tables_iff {n m} (a : Fin m → Row n) (s : Table m) :
    s ∈ tables a ↔ ∃ x, pattern a x = s := by
  classical
  simp only [tables,List.mem_filter,mem_enum,true_and,feasible_iff]
  constructor
  · rintro ⟨z,hz⟩
    let t := z 0
    have h : 1 ≤ t := by
      have h' := hz (⟨-1,Fin.cons 1 0⟩ : Row (n+1)) (by simp [constraints])
      change 0 ≤ val (⟨-1,Fin.cons 1 0⟩ : Row (n+1)) z at h'
      simpa [val,Fin.sum_univ_succ,t] using h'
    have ht : 0 < t := by linarith
    let x : V n := t⁻¹ • Fin.tail z
    have eqz : Fin.cons t (t • x) = z := by simp [x,smul_smul,ht.ne',t]
    have hh := ((constraints_iff a s t x).mp (eqz.symm ▸ hz)).2
    refine ⟨x,funext₂ fun i j => ?_⟩
    specialize hh i j
    cases e : s i j
    · simp [e] at hh
      apply decide_eq_false
      intro hle
      have := mul_nonpos_of_nonneg_of_nonpos ht.le (sub_nonpos.mpr hle)
      linarith
    · simp [e] at hh
      exact decide_eq_true (sub_nonneg.mp (nonneg_of_mul_nonneg_right hh ht))
  · rintro ⟨x,rfl⟩
    let f (ij : Fin m × Fin m) : ℝ := |(val (a ij.1) x - val (a ij.2) x)⁻¹|
    let t := 1 + ∑ ij, f ij
    have h : 1 ≤ t := by dsimp [t]; exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    refine ⟨Fin.cons t (t • x),(constraints_iff _ _ _ _).mpr ⟨h,fun i j => ?_⟩⟩
    by_cases hle : val (a i) x ≤ val (a j) x
    · simp [pattern,hle,mul_nonneg (by linarith : 0 ≤ t) (sub_nonneg.mpr hle)]
    · simp only [pattern,decide_eq_false hle,Bool.false_eq_true,if_false]
      have hp := sub_pos.mpr (lt_of_not_ge hle)
      have hsum := Finset.single_le_sum (f := f) (fun k _ => abs_nonneg _) (Finset.mem_univ (i,j))
      have hle' : (val (a i) x - val (a j) x)⁻¹ ≤ t := by
        change |(val (a i) x - val (a j) x)⁻¹| ≤ _ at hsum
        rw [abs_of_pos (inv_pos.mpr hp)] at hsum
        dsimp [t]; linarith
      simpa [hp.ne'] using mul_le_mul_of_nonneg_right hle' hp.le

theorem select_eval {n m} (a : Fin m → Row n) (e : Expr (Fin m)) (x : V n) :
    value a e x = val (a (selectLeaf (pattern a x) e)) x := by
  induction e with
  | leaf i => rfl
  | high p q hp hq =>
    change max (value a p x) (value a q x) = _
    simp only [hp,hq,selectLeaf,pattern,decide_eq_true_eq]
    split <;> rename_i h
    · exact max_eq_right h
    · exact max_eq_left (le_of_not_ge h)
  | low p q hp hq =>
    change min (value a p x) (value a q x) = _
    simp only [hp,hq,selectLeaf,pattern,decide_eq_true_eq]
    split <;> rename_i h
    · exact min_eq_left h
    · exact min_eq_right (le_of_not_ge h)
end
end MaxProof

namespace MaxProof
open OMA.S_mo_286098 Set
noncomputable section

theorem agrees_leaf {n m} (a : Fin m → Row n) (e : Expr (Fin m)) {x : V n}
    (h : regular (value a e) x) :
    ∃ i, ∃ U : Set (V n), IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, value a e y = val (a i) y := by
  classical
  obtain ⟨r,U,ho,hx,ha⟩ := h
  obtain ⟨d,hd,hb⟩ := Metric.isOpen_iff.mp ho x hx
  let B := Metric.ball x d
  let rs := (enumerate (Fin m)).map (fun i => wall r (a i))
  have hC := covering B (convex_ball x d) ⟨x,Metric.mem_ball_self hd⟩ rs (by
    intro z hz
    let i := selectLeaf (pattern a z) e
    refine ⟨wall r (a i),List.mem_map.mpr ⟨i,mem_enum _,rfl⟩,?_⟩
    rw [wall_value,← ha z (hb hz),select_eval a e z,sub_self])
  obtain ⟨q,hq,hzero⟩ := hC
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
  have hglobal := vanishes_on_open (wall r (a i)) Metric.isOpen_ball ⟨x,Metric.mem_ball_self hd⟩ hzero
  exact ⟨i,U,ho,hx,fun z hz => (ha z hz).trans (sub_eq_zero.mp (wall_value r (a i) z ▸ hglobal z))⟩

theorem extends_iff {m} (s t : Table m) : extendsTable s t = true ↔
    ∀ i j, s i j = false → t i j = false := by
  simp only [extendsTable,List.all_eq_true,mem_pairs,true_implies,Prod.forall,Bool.or_eq_true,Bool.not_eq_true']
  constructor
  · intro h i j hs
    exact (h i j).resolve_left (by simp [hs])
  · intro h i j
    cases hs : s i j with
    | false => exact Or.inr (h i j hs)
    | true => exact Or.inl rfl

theorem tie_iff {n m} (a : Fin m → Row n) (x : V n) (i j : Fin m) :
    tie (pattern a x) (i,j) = true ↔ val (a i) x = val (a j) x := by
  simp only [tie,pattern,Bool.and_eq_true,decide_eq_true_eq]; exact le_antisymm_iff.symm

theorem segment_pattern {n m} (a : Fin m → Row n) (x y : V n)
    (h : extendsTable (pattern a x) (pattern a y) = true) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    pattern a (segmentPt x y t) = pattern a y := by
  have hh := (extends_iff _ _).mp h
  funext i j
  by_cases h' : val (a i) y ≤ val (a j) y
  · have hx : val (a i) x ≤ val (a j) x := by
      by_contra hh'
      have := hh i j (by simpa [pattern] using hh')
      simp [pattern,h'] at this
    simp only [pattern,decide_eq_true h']
    apply decide_eq_true
    rw [val_segment,val_segment]
    exact add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2.le)) (mul_le_mul_of_nonneg_left h' ht.1.le)
  · have hy := lt_of_not_ge h'
    have hx : val (a j) x ≤ val (a i) x := by
      by_contra hh'
      have := hh j i (by simpa [pattern] using hh')
      simp [pattern,hy.le] at this
    simp only [pattern,decide_eq_false h']
    apply decide_eq_false
    rw [val_segment,val_segment]
    exact not_le.mpr (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2.le))
      (mul_lt_mul_of_pos_left hy ht.1))

theorem extends_near {n m} (a : Fin m → Row n) (x : V n) :
    ∃ U : Set (V n), IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, extendsTable (pattern a x) (pattern a y) = true := by
  classical
  let C := {ij : Fin m × Fin m // val (a ij.2) x < val (a ij.1) x}
  let U := ⋂ ij : C, {y : V n | val (a ij.val.2) y < val (a ij.val.1) y}
  refine ⟨U,isOpen_iInter_of_finite fun ij => isOpen_lt (continuous_val _) (continuous_val _),?_,?_⟩
  · exact mem_iInter.mpr fun ij => ij.property
  · intro y hy
    apply (extends_iff _ _).mpr
    intro i j hij
    have h' : val (a j) x < val (a i) x := by simpa [pattern] using hij
    have h'' := mem_iInter.mp hy (⟨(i,j),h'⟩ : C)
    exact decide_eq_false (not_le.mpr h'')

theorem smooth_iff {n m} (a : Fin m → Row n) (e : Expr (Fin m)) (x : V n) :
    smoothTable (tables a) e (pattern a x) = true ↔ regular (value a e) x := by
  classical
  simp only [smoothTable,List.any_eq_true,List.all_eq_true,mem_enum,true_and,Bool.or_eq_true,
    Bool.not_eq_true']
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨U,ho,hx,hU⟩ := extends_near a x
    refine ⟨a i,U,ho,hx,fun y hy => ?_⟩
    have hh := h (pattern a y) ((tables_iff a _).mpr ⟨y,rfl⟩)
    have h' := hh.resolve_left (by simp [hU y hy])
    exact (select_eval a e y).trans ((tie_iff _ _ _ _).mp h').symm
  · intro h
    obtain ⟨i,U,ho,hx,he⟩ := agrees_leaf a e h
    refine ⟨i,fun s hs => ?_⟩
    obtain ⟨y,rfl⟩ := (tables_iff a s).mp hs
    by_cases hc : extendsTable (pattern a x) (pattern a y) = true
    · right
      obtain ⟨t,ht,hu⟩ := near_segment ho hx y
      have eqt := segment_pattern a x y hc ht
      rw [← eqt]
      apply (tie_iff _ _ _ _).mpr
      exact (he _ hu).symm.trans (select_eval _ _ _)
    · exact Or.inl (by simpa using hc)
end
end MaxProof

namespace MaxProof
open OMA.S_mo_286098 Set
noncomputable section

theorem pivot {n} (r : Row n) (h : r.a ≠ 0) : ∃ i, r.a i ≠ 0 := by
  by_contra! h'
  exact h (funext h')

theorem zero_nonempty {n} (r : Row n) (h : r.a ≠ 0) : (zeroSet r).Nonempty := by
  obtain ⟨i,hi⟩ := pivot r h
  refine ⟨0 + (-(val r 0) / r.a i) • Pi.single i 1,?_⟩
  change val r _ = 0
  rw [val_bump]; field_simp; ring

theorem plane_eq {n} (r q : Row n) (hr : r.a ≠ 0) (hq : q.a ≠ 0)
    (h : zeroSet r ⊆ zeroSet q) : zeroSet r = zeroSet q := by
  obtain ⟨i,hi⟩ := pivot r hr
  have hrel (x : V n) : val q x * r.a i = val r x * q.a i := by
    let d := -val r x / r.a i
    have hy : x + d • Pi.single i 1 ∈ zeroSet r := by
      change val r _ = 0
      rw [val_bump]; dsimp [d]; field_simp; ring
    have hy' := h hy
    change val q _ = 0 at hy'
    rw [val_bump] at hy'
    dsimp [d] at hy'
    field_simp [hi] at hy'
    linarith
  have hqi : q.a i ≠ 0 := by
    intro hz
    have hall (x : V n) : val q x = 0 := by simpa [hz,hi] using hrel x
    apply hq
    funext k
    have hz := hall ((0 : V n) + (1:ℝ) • Pi.single k 1)
    rw [val_bump,hall 0,zero_add,one_mul] at hz
    exact hz
  exact Subset.antisymm h (fun x hx => by
    change val q x = 0 at hx
    change val r x = 0
    simpa [hx,hqi] using (hrel x).symm)

def properPairs {n m} (a : Fin m → Row n) :=
  (pairs m).filter fun (i,j) => (enumerate (Fin n)).any fun k => decide ((a i).a k ≠ (a j).a k)

theorem proper_iff {n m} (a : Fin m → Row n) (ij : Fin m × Fin m) :
    ij ∈ properPairs a ↔ (wall (a ij.1) (a ij.2)).a ≠ 0 := by
  classical
  simp [properPairs,List.any_eq_true,wall,funext_iff,sub_eq_zero]

theorem continuous_value {n m} (a : Fin m → Row n) (e : Expr (Fin m)) : Continuous (value a e) := by
  induction e with
  | leaf i => exact continuous_val _
  | high p q hp hq => exact hp.max hq
  | low p q hp hq => exact hp.min hq

theorem singular_pair {n m} (a : Fin m → Row n) (e : Expr (Fin m)) (x : V n)
    (hx : ¬regular (value a e) x) : ∃ ij ∈ properPairs a, x ∈ zeroSet (wall (a ij.1) (a ij.2)) := by
  classical
  by_contra! h
  let j := selectLeaf (pattern a x) e
  have hj : value a e x = val (a j) x := select_eval a e x
  let I := {i : Fin m // value a e x ≠ val (a i) x}
  let U := ⋂ i : I, {y | value a e y ≠ val (a i.val) y}
  have hU : IsOpen U := isOpen_iInter_of_finite fun i => isOpen_ne_fun (continuous_value a e) (continuous_val _)
  apply hx
  refine ⟨a j,U,hU,mem_iInter.mpr (fun i => i.property),fun y hy => ?_⟩
  let i := selectLeaf (pattern a y) e
  have hi : value a e y = val (a i) y := select_eval a e y
  have eqx : val (a i) x = val (a j) x := by
    by_contra hne
    exact (mem_iInter.mp hy (⟨i,fun hh => hne (hh.symm.trans hj)⟩ : I)) hi
  have hs : (a i).a = (a j).a := by
    by_contra hne
    apply h (i,j) ((proper_iff a _).mpr (by simpa [wall,funext_iff,sub_eq_zero] using hne))
    change val (wall _ _) x = 0
    rw [wall_value,eqx,sub_self]
  have hc : (a i).c = (a j).c := by simpa [val,hs] using eqx
  simpa [val,hs,hc] using hi

theorem plane_candidate {n m} (a : Fin m → Row n) (e : Expr (Fin m)) (r : Row n) (hr : r.a ≠ 0)
    (hB : ∀ x ∈ zeroSet r, ¬regular (value a e) x) :
    ∃ ij ∈ properPairs a, zeroSet r = zeroSet (wall (a ij.1) (a ij.2)) := by
  let rs := (properPairs a).map fun ij => wall (a ij.1) (a ij.2)
  obtain ⟨q,hq,he⟩ := covering _ (zeroSet_convex r) (zero_nonempty r hr) rs (by
    intro x hx
    obtain ⟨ij,hi,hh⟩ := singular_pair a e x (hB x hx)
    exact ⟨_,List.mem_map.mpr ⟨ij,hi,rfl⟩,hh⟩)
  obtain ⟨ij,hi,rfl⟩ := List.mem_map.mp hq
  exact ⟨ij,hi,plane_eq _ _ hr ((proper_iff _ _).mp hi) (fun x hx => he x hx)⟩
end
end MaxProof

namespace MaxProof
open OMA.S_mo_286098 Set
noncomputable section

theorem full_iff {n m} (a : Fin m → Row n) (e : Expr (Fin m)) (ij : Fin m × Fin m) :
    ij ∈ fullWalls a e (tables a) ↔ ij ∈ properPairs a ∧
    ∀ x ∈ zeroSet (wall (a ij.1) (a ij.2)), ¬regular (value a e) x := by
  rcases ij with ⟨i,j⟩
  simp only [fullWalls,properPairs,List.mem_filter,mem_pairs,true_and,Bool.and_eq_true,
    List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true']
  apply and_congr_right
  intro _
  constructor
  · intro h x hx hreg
    have he : val (a i) x = val (a j) x := sub_eq_zero.mp (wall_value _ _ _ ▸ hx)
    have h' := (h (pattern a x) ((tables_iff _ _).mpr ⟨x,rfl⟩)).resolve_left
      (by simp [(tie_iff _ _ _ _).mpr he])
    rw [(smooth_iff _ _ _).mpr hreg] at h'
    contradiction
  · intro h s hs
    obtain ⟨x,rfl⟩ := (tables_iff _ _).mp hs
    by_cases h' : tie (pattern a x) (i,j) = true
    · right
      apply Bool.eq_false_iff.mpr
      intro hh
      apply h x _ ((smooth_iff _ _ _).mp hh)
      change val (wall _ _) x = 0
      rw [wall_value,(tie_iff _ _ _ _).mp h',sub_self]
    · exact Or.inl (by simpa using h')

theorem recog_iff {n m} (a : Fin m → Row n) (e : Expr (Fin m)) : recognize a e = true ↔
    ∀ x, ¬regular (value a e) x →
      ∃ ij ∈ fullWalls a e (tables a), x ∈ zeroSet (wall (a ij.1) (a ij.2)) := by
  simp only [recognize,List.all_eq_true,Bool.or_eq_true,List.any_eq_true]
  constructor
  · intro h x hreg
    obtain ⟨ij,hi,he⟩ := (h (pattern a x) ((tables_iff _ _).mpr ⟨x,rfl⟩)).resolve_left
      (fun hh => hreg ((smooth_iff _ _ _).mp hh))
    refine ⟨ij,hi,?_⟩
    change val (wall _ _) x = 0
    rw [wall_value,(tie_iff _ _ _ _).mp he,sub_self]
  · intro h s hs
    obtain ⟨x,rfl⟩ := (tables_iff _ _).mp hs
    by_cases hr : regular (value a e) x
    · exact Or.inl ((smooth_iff _ _ _).mpr hr)
    · obtain ⟨ij,hi,he⟩ := h x hr
      exact Or.inr ⟨ij,hi,(tie_iff _ _ _ _).mpr (sub_eq_zero.mp (wall_value _ _ _ ▸ he))⟩

theorem recognition {n m} (a : Fin m → Row n) (e : Expr (Fin m)) :
    (recognize a e = true ↔ arrangement (value a e)) ∧
    (recognize a e = true → ∀ x, ¬regular (value a e) x ↔
      ∃ ij ∈ fullWalls a e (tables a), x ∈ zeroSet (wall (a ij.1) (a ij.2))) := by
  have spec (h : recognize a e = true) (x : V n) : ¬regular (value a e) x ↔
      ∃ ij ∈ fullWalls a e (tables a), x ∈ zeroSet (wall (a ij.1) (a ij.2)) := by
    refine ⟨(recog_iff _ _).mp h x,?_⟩
    rintro ⟨ij,hj,hx⟩
    exact ((full_iff _ _ _).mp hj).2 x hx
  refine ⟨⟨?_,?_⟩,spec⟩
  · intro h
    let rs := (fullWalls a e (tables a)).map (fun ij => wall (a ij.1) (a ij.2))
    refine ⟨rs,?_,?_⟩
    · intro r hr
      obtain ⟨ij,hi,rfl⟩ := List.mem_map.mp hr
      exact (proper_iff _ _).mp ((full_iff _ _ _).mp hi).1
    · intro x
      simp only [spec h x,rs,List.mem_map]
      aesop
  · rintro ⟨rs,hp,hs⟩
    apply (recog_iff _ _).mpr
    intro x hx
    obtain ⟨r,hr,hm⟩ := (hs x).mp hx
    have hB (y) (hy : y ∈ zeroSet r) := (hs y).mpr ⟨r,hr,hy⟩
    obtain ⟨ij,hij,eqr⟩ := plane_candidate a e r (hp r hr) hB
    exact ⟨ij,(full_iff _ _ _).mpr ⟨hij,eqr ▸ hB⟩,eqr ▸ hm⟩
end
end MaxProof

theorem OMA.solution : type_of% @OMA.S_mo_286098.main :=
  fun _ _ a e => MaxProof.recognition a e
