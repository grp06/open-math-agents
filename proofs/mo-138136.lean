import OMAStatements.S_mo_138136
import Mathlib

namespace CoverProof
open OMA.S_mo_138136
noncomputable section
@[simp] theorem val_const {n} (c) (x : V n) : (Row.const c).val x = c := by simp [Row.val,Row.const]
@[simp] theorem val_var {n} (i : Fin n) (x : V n) : (Row.var i).val x = x i := by
  classical
  simp [Row.val,Row.var,Pi.single_apply,ite_mul]
@[simp] theorem val_add {n} (r s : Row n) (x) : (r.add s).val x = r.val x+s.val x := by
  simp [Row.val,Row.add,Pi.add_apply,add_mul,Finset.sum_add_distrib]; ring
@[simp] theorem val_sub {n} (r s : Row n) (x) : (r.sub s).val x = r.val x-s.val x := by
  simp [Row.val,Row.sub,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]; ring
@[simp] theorem val_scale {n} (c) (r : Row n) (x) : (r.scale c).val x = c*r.val x := by
  simp [Row.val,Row.scale,mul_assoc,mul_add,Finset.mul_sum]
theorem val_cons {n} (r : Row (n+1)) (t : ℝ) (x : V n) :
    r.val (Fin.cons t x) = r.a 0*t+r.drop.val x := by
  simp [Row.val,Row.drop,Fin.sum_univ_succ,Fin.tail]; ring
@[simp] theorem val_lift {n} (r : Row n) (t) (x) : r.lift.val (Fin.cons t x) = r.val x := by
  simp [Row.lift,Row.val,Fin.sum_univ_succ]
@[simp] theorem val_subst {n} (r : Row (n+1)) (s : Row n) (x) :
    (r.subst s).val x = r.val (Fin.cons (s.val x) x) := by
  simp [Row.subst,val_cons,add_comm]
@[simp] theorem test_subst {n} (p : Formula (n+1)) (s : Row n) (x) :
    (p.subst s).test x = p.test (Fin.cons (s.val x) x) := by
  induction p <;> simp_all [Formula.subst,Formula.test]
@[simp] theorem test_all {n} (ps : List (Formula n)) (x) :
    (Formula.allF ps).test x = true ↔ ∀ p ∈ ps, p.test x = true := by
  induction ps with
  | nil => simp [Formula.allF,Formula.test]
  | cons a ps ih => simpa [Formula.allF,Formula.test] using and_congr_right (fun _ : a.test x = true => ih)
@[simp] theorem test_any {n} (ps : List (Formula n)) (x) :
    (Formula.anyF ps).test x = true ↔ ∃ p ∈ ps, p.test x = true := by
  change (!(Formula.allF (ps.map Formula.neg)).test x) = true ↔ _
  rw [Bool.not_eq_true',Bool.eq_false_iff]
  simp only [ne_eq,test_all]
  simp [Formula.test]
theorem equivalent {n} (p : Formula (n+1)) (x : V n) (t s : ℝ)
    (h : ∀ r ∈ p.roots, (t ≤ r.val x ↔ s ≤ r.val x) ∧ (r.val x ≤ t ↔ r.val x ≤ s)) :
    p.test (Fin.cons t x) = p.test (Fin.cons s x) := by
  induction p with
  | yes => rfl
  | ge r =>
    by_cases hz : r.a 0 = 0
    · simp [Formula.test,val_cons,hz]
    · obtain ⟨hl,hr⟩ := h r.root (by simp [Formula.roots,hz])
      have v : r.root.val x = -r.drop.val x / r.a 0 := by simp [Row.root,div_eq_inv_mul]
      rw [v] at hl hr
      simp only [Formula.test,val_cons,decide_eq_decide]
      rcases lt_or_gt_of_ne hz with hn|hp
      · rw [le_div_iff_of_neg hn,le_div_iff_of_neg hn] at hl
        constructor <;> intro ht
        · have := hl.mp (by linarith [mul_comm t (r.a 0)]); linarith [mul_comm s (r.a 0)]
        · have := hl.mpr (by linarith [mul_comm s (r.a 0)]); linarith [mul_comm t (r.a 0)]
      · rw [div_le_iff₀ hp,div_le_iff₀ hp] at hr
        constructor <;> intro ht
        · have := hr.mp (by linarith [mul_comm t (r.a 0)]); linarith [mul_comm s (r.a 0)]
        · have := hr.mpr (by linarith [mul_comm s (r.a 0)]); linarith [mul_comm t (r.a 0)]
  | both p q hp hq =>
    simp only [Formula.test,hp (fun r hr => h r (List.mem_append_left _ hr)),
      hq (fun r hr => h r (List.mem_append_right _ hr))]
  | neg p ih => simp only [Formula.test,ih h]
end
end CoverProof

namespace CoverProof
open OMA.S_mo_138136
noncomputable section
set_option maxHeartbeats 800000 in
theorem sample_complete {n} (p : Formula (n+1)) (x : V n) (t : ℝ) :
    ∃ s ∈ p.samples, p.test (Fin.cons t x) = p.test (Fin.cons (s.val x) x) := by
  classical
  let vs := (p.roots.map (fun r => r.val x)).toFinset
  have inV {v} : v ∈ vs ↔ ∃ r ∈ p.roots, r.val x = v := by simp [vs]
  have rootSample {r : Row n} (h : r ∈ p.roots) : r ∈ p.samples := by simp [Formula.samples,h]
  by_cases ht : t ∈ vs
  · obtain ⟨r,hr,hv⟩ := inV.mp ht
    exact ⟨r,rootSample hr,by rw [hv]⟩
  let lo := vs.filter (· < t)
  let hi := vs.filter (t < ·)
  have build (s : Row n) (hs : s ∈ p.samples)
      (hl : ∀ z ∈ lo, z < s.val x) (hu : ∀ z ∈ hi, s.val x < z) :
      ∃ s ∈ p.samples, p.test (Fin.cons t x) = p.test (Fin.cons (s.val x) x) := by
    refine ⟨s,hs,equivalent p x t _ (fun r hr => ?_)⟩
    have hv := inV.mpr ⟨r,hr,rfl⟩
    have hne : r.val x ≠ t := fun he => ht (he ▸ hv)
    rcases lt_or_gt_of_ne hne with ha|ha
    · have hb := hl _ (Finset.mem_filter.mpr ⟨hv,ha⟩)
      exact ⟨iff_of_false (not_le.mpr ha) (not_le.mpr hb),iff_of_true ha.le hb.le⟩
    · have hb := hu _ (Finset.mem_filter.mpr ⟨hv,ha⟩)
      exact ⟨iff_of_true ha.le hb.le,iff_of_false (not_le.mpr ha) (not_le.mpr hb)⟩
  by_cases hl : lo.Nonempty
  · obtain ⟨hm,lt₁⟩ := Finset.mem_filter.mp (lo.max'_mem hl)
    obtain ⟨a,ha,va⟩ := inV.mp hm
    by_cases hh : hi.Nonempty
    · obtain ⟨hm,lt₂⟩ := Finset.mem_filter.mp (hi.min'_mem hh)
      obtain ⟨b,hb,vb⟩ := inV.mp hm
      refine build ((a.add b).scale (1/2)) (by
        have hm : (a.add b).scale (1/2) ∈ p.roots.flatMap (fun u => p.roots.map (fun v => (u.add v).scale (1/2))) := List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩
        simp only [Formula.samples,List.mem_append]; tauto) ?_ ?_
      · intro z hz
        have := lo.le_max' z hz
        simp only [val_scale,val_add,va,vb]; linarith
      · intro z hz
        have := hi.min'_le z hz
        simp only [val_scale,val_add,va,vb]; linarith
    · refine build (a.add (Row.const 1)) (by
        have hm := List.mem_map_of_mem (f := fun u : Row n => u.add (Row.const 1)) ha
        simp only [Formula.samples,List.mem_append]; tauto) ?_
        (fun z hz => False.elim (hh ⟨z,hz⟩))
      intro z hz
      have := lo.le_max' z hz
      simp only [val_add,val_const,va]; linarith
  · by_cases hh : hi.Nonempty
    · obtain ⟨hm,_⟩ := Finset.mem_filter.mp (hi.min'_mem hh)
      obtain ⟨b,hb,vb⟩ := inV.mp hm
      refine build (b.sub (Row.const 1)) (by
        have hm := List.mem_map_of_mem (f := fun u : Row n => u.sub (Row.const 1)) hb
        simp only [Formula.samples,List.mem_append]; tauto)
        (fun z hz => False.elim (hl ⟨z,hz⟩)) ?_
      intro z hz
      have := hi.min'_le z hz
      simp only [val_sub,val_const,vb]; linarith
    · exact build (Row.const 0) (by simp [Formula.samples])
        (fun z hz => False.elim (hl ⟨z,hz⟩)) (fun z hz => False.elim (hh ⟨z,hz⟩))

@[simp] theorem existsF_spec {n} (p : Formula (n+1)) (x) :
    p.existsF.test x = true ↔ ∃ t : ℝ, p.test (Fin.cons t x) = true := by
  simp only [Formula.existsF,test_any,List.mem_map,exists_exists_and_eq_and,test_subst]
  constructor
  · rintro ⟨s,_,hs⟩; exact ⟨_,hs⟩
  · rintro ⟨t,ht⟩
    obtain ⟨s,hs,he⟩ := sample_complete p x t
    exact ⟨s,hs,he ▸ ht⟩
@[simp] theorem forallF_spec {n} (p : Formula (n+1)) (x) :
    p.forallF.test x = true ↔ ∀ t : ℝ, p.test (Fin.cons t x) = true := by
  change (!p.neg.existsF.test x) = true ↔ _
  rw [Bool.not_eq_true',Bool.eq_false_iff]
  simp only [ne_eq,existsF_spec]
  simp [Formula.test]
end
end CoverProof

namespace CoverProof
open OMA.S_mo_138136
noncomputable section
theorem witness_spec (n : ℕ) (p : Formula n) :
    (∀ x, Formula.witness n p = some x → p.test x = true) ∧
    ((∃ x, p.test x = true) → ∃ x, Formula.witness n p = some x) := by
  induction n with
  | zero =>
    have eq0 (x : V 0) : x = 0 := Subsingleton.elim _ _
    by_cases h : p.test 0 = true
    · simp [Formula.witness,h]
    · refine ⟨by simp [Formula.witness,h],?_⟩
      rintro ⟨x,hx⟩
      exact False.elim (h (eq0 x ▸ hx))
  | succ n ih =>
    obtain ⟨sound,complete⟩ := ih p.existsF
    cases hw : Formula.witness n p.existsF with
    | none =>
      refine ⟨by simp [Formula.witness,hw],?_⟩
      rintro ⟨v,hv⟩
      obtain ⟨x,hx⟩ := complete ⟨Fin.tail v,(existsF_spec _ _).mpr ⟨v 0,by simpa using hv⟩⟩
      simp [hw] at hx
    | some x =>
      obtain ⟨t,ht⟩ := (existsF_spec _ _).mp (sound x hw)
      obtain ⟨s,hs,he⟩ := sample_complete p x t
      have hsome : (p.samples.find? (fun s => p.test (Fin.cons (s.val x) x))).isSome := by
        exact List.find?_isSome.mpr ⟨s,hs,he ▸ ht⟩
      obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp hsome
      have hv := (List.find?_eq_some_iff_append.mp ha).1
      simp [Formula.witness,hw,ha,hv]
end
end CoverProof

namespace CoverProof
open OMA.S_mo_138136
noncomputable section
@[simp] theorem mem_enum {ι} [Fintype ι] (i : ι) : i ∈ enum ι := by simp [enum]
@[simp] theorem leF_spec {n} (r s : Row n) (v) :
    (Formula.leF r s).test v = true ↔ r.val v ≤ s.val v := by simp [Formula.leF,Formula.test]
@[simp] theorem ltF_spec {n} (r s : Row n) (v) :
    (Formula.ltF r s).test v = true ↔ r.val v < s.val v := by
  change (!(Formula.leF s r).test v) = true ↔ _
  rw [Bool.not_eq_true',Bool.eq_false_iff]
  simp only [ne_eq,leF_spec,not_le]
@[simp] theorem inF_spec {n} (b : Box (Row n)) (x y : Row n) (v) :
    (inF b x y).test v = true ↔ (b.map (fun r => r.val v)).contains (x.val v) (y.val v) := by
  simp [inF,Box.map,Box.contains]
@[simp] theorem apartF_spec {n} (a b : Box (Row n)) (v) :
    (apartF a b).test v = true ↔ (a.map (fun r => r.val v)).separate (b.map (fun r => r.val v)) := by
  simp [apartF,Box.map,Box.separate]
@[simp] theorem equivF_spec {n} (p q : Formula n) (x) :
    (equivF p q).test x = true ↔ (p.test x = true ↔ q.test x = true) := by
  cases hp : p.test x <;> cases hq : q.test x <;> simp [equivF,Formula.either,Formula.test,hp,hq]
@[simp] theorem map_const {n} (b : Box ℝ) (v : V n) :
    (b.map Row.const).map (fun r => r.val v) = b := by cases b; simp [Box.map]
@[simp] theorem map_lift {n} (b : Box (Row n)) (x y) (v : V n) :
    (b.map (fun r => r.lift.lift)).map (fun r => r.val (Fin.cons x (Fin.cons y v))) =
      b.map (fun r => r.val v) := by cases b; simp [Box.map]
@[simp] theorem coversF_spec {n} (P) (ss : List (Box (Row n))) (v) :
    (coversF P ss).test v = true ↔ ∀ x y : ℝ, (∃ b ∈ P, b.contains x y) ↔
        ∃ b ∈ ss, (b.map (fun r => r.val v)).contains x y := by
  simp only [coversF,forallF_spec,equivF_spec,test_any,List.mem_map,
    exists_exists_and_eq_and,inF_spec,val_var,Fin.cons_zero,Fin.cons_succ,map_const,map_lift]
  exact forall_comm
@[simp] theorem squareRows_at {n} (i : Fin n) (v) :
    (squareRows i).map (fun r => r.val v) = (squareAt v i).box := by
  simp [squareRows,Box.map,squareAt,Square.box]
theorem layoutF_spec {n k} (P) (c : Fin n → Fin k) (v) (hc : Function.Surjective c) :
    (layoutF P c).test v = true ↔ valid P (c,squareAt v) := by
  simp [layoutF,Formula.test,coversF_spec,valid,hc,squareAt]
  intro _ _
  constructor
  · intro h i j hij
    simpa [squareAt] using (apartF_spec _ _ _).mp (h _ i j hij rfl)
  · rintro h _ i j hij rfl
    apply (apartF_spec _ _ _).mpr
    simpa [squareAt] using h i j hij
theorem encode {n} (s : Fin n → Square) : ∃ v, squareAt v = s := by
  refine ⟨Fin.append (Fin.append (fun i => (s i).x) (fun i => (s i).y)) (fun i => (s i).side),?_⟩
  funext i
  simp only [squareAt,ix,iy,iw,Fin.append_left,Fin.append_right]
@[simp] theorem touchF_spec {n} (a b : Box (Row n)) (v) :
    (touchF a b).test v = true ↔ (a.map (fun r => r.val v)).touches (b.map (fun r => r.val v)) := by
  simp [touchF,Box.map,Box.touches]
theorem chainF_spec {k n} (c : Fin n → Fin k) (v) :
    (chainF c).test v = true ↔ joined (c,squareAt v) := by
  have step (e : Equiv.Perm (Fin n)) (i : Fin n) :
      (if (earlier c e i).isEmpty then Formula.yes else
        Formula.anyF ((earlier c e i).map fun j => touchF (squareRows (e j)) (squareRows (e i)))).test v = true ↔
        (∃ j < i, c (e j) = c (e i)) →
          ∃ j < i, c (e j) = c (e i) ∧ (squareAt v (e j)).box.touches (squareAt v (e i)).box := by
    by_cases h : (earlier c e i).isEmpty
    · have empty := List.isEmpty_iff.mp h
      have hn : ¬ ∃ j < i, c (e j) = c (e i) := by
        rintro ⟨j,hj,hc⟩
        have hj' : j ∈ earlier c e i := by simp [earlier,hj,hc]
        simp [empty] at hj'
      simp [h,hn,Formula.test]
    · obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil (earlier c e i) (fun e' => h (by simp [e']))
      have hp : ∃ j < i, c (e j) = c (e i) := ⟨j,by simpa [earlier] using hj⟩
      rw [if_neg h]
      simp [hp,earlier,and_assoc]
  unfold chainF joined
  rw [test_any]
  constructor
  · rintro ⟨q,hq,hh⟩
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hq
    exact ⟨e,fun i => (step e i).mp ((test_all _ _).mp hh _ (List.mem_map_of_mem (mem_enum i)))⟩
  · rintro ⟨e,he⟩
    refine ⟨_,List.mem_map_of_mem (mem_enum e),(test_all _ _).mpr ?_⟩
    intro q hq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
    exact (step e i).mpr (he i)
theorem condition_spec {n k} (P) (con : Bool) (c : Fin n → Fin k) (v) (hc : Function.Surjective c) :
    (condition P con c).test v = true ↔ wanted P con (c,squareAt v) := by
  cases con <;> simp [condition,wanted,Formula.test,layoutF_spec _ _ _ hc,chainF_spec]
end
end CoverProof

namespace CoverProof
open OMA.S_mo_138136
noncomputable section
theorem enum_surj {n k} (c : Fin n → Fin k) :
    (enum (Fin k)).all (fun j => (enum (Fin n)).any fun i => c i == j) = true ↔
    Function.Surjective c := by simp [Function.Surjective]
theorem solve_sound (P k n) (con : Bool) (L : Layout k n) (h : solve P k n con = some L) : wanted P con L := by
  classical
  obtain ⟨c,hc,hv⟩ := List.exists_of_findSome?_eq_some h
  have hs := (enum_surj c).mp (List.mem_filter.mp hc).2
  obtain ⟨v,hw,rfl⟩ := Option.map_eq_some_iff.mp hv
  exact (condition_spec P con c v hs).mp ((witness_spec _ _).1 _ hw)
theorem solve_complete (P k n) (con : Bool) (L : Layout k n) (h : wanted P con L) : (solve P k n con).isSome := by
  classical
  obtain ⟨c,s⟩ := L
  obtain ⟨v,rfl⟩ := encode s
  obtain ⟨x,hx⟩ := (witness_spec _ _).2 ⟨v,(condition_spec _ _ _ _ h.1.1).mpr h⟩
  unfold solve
  apply List.findSome?_isSome_iff.mpr
  exact ⟨c,List.mem_filter.mpr ⟨mem_enum _,(enum_surj _).mpr h.1.1⟩,by simp [hx]⟩
theorem solve_iff (P k n) (con : Bool) : (solve P k n con).isSome ↔ ∃ L : Layout k n, wanted P con L := by
  constructor
  · intro h; obtain ⟨L,hL⟩ := Option.isSome_iff_exists.mp h; exact ⟨L,solve_sound _ _ _ _ _ hL⟩
  · rintro ⟨L,hL⟩; exact solve_complete _ _ _ _ _ hL
theorem minimum_spec (P k B) (con : Bool) (hB : ∃ n ≤ B, ∃ L : Layout k n, wanted P con L) :
    ∃ m L, minimum P k B con = some m ∧ solve P k m con = some L ∧ wanted P con L ∧
      ∀ n (C : Layout k n), wanted P con C → m ≤ n := by
  classical
  let ns := (Finset.range (B+1)).filter (fun n => (solve P k n con).isSome)
  have hm {n} : n ∈ ns ↔ n ≤ B ∧ ∃ L : Layout k n, wanted P con L := by
    simp [ns,Nat.lt_succ_iff,solve_iff]
  obtain ⟨n,hn,hC⟩ := hB
  have hne : ns.Nonempty := ⟨n,hm.mpr ⟨hn,hC⟩⟩
  let m := ns.min' hne
  obtain ⟨hb,hv⟩ := hm.mp (ns.min'_mem hne)
  obtain ⟨L,hL⟩ := Option.isSome_iff_exists.mp ((solve_iff _ _ _ _).mpr hv)
  refine ⟨m,L,by simp [minimum,ns,m,hne],hL,solve_sound _ _ _ _ _ hL,?_⟩
  intro t C ht
  by_cases h : t ≤ B
  · exact ns.min'_le t (hm.mpr ⟨h,C,ht⟩)
  · exact hb.trans (le_of_not_ge h)
end
end CoverProof

namespace CoverProof
open OMA.S_mo_138136
noncomputable section
def inside (a b : Box ℝ) := b.l ≤ a.l ∧ a.r ≤ b.r ∧ b.b ≤ a.b ∧ a.t ≤ b.t
theorem contains_up {a b x y} (h : inside a b) (hp : a.contains x y) : b.contains x y :=
  ⟨h.1.trans hp.1,hp.2.1.trans h.2.1,h.2.2.1.trans hp.2.2.1,hp.2.2.2.trans h.2.2.2⟩
theorem inside_trans {a b c} (h : inside a b) (g : inside b c) : inside a c :=
  ⟨g.1.trans h.1,h.2.1.trans g.2.1,g.2.2.1.trans h.2.2.1,h.2.2.2.trans g.2.2.2⟩
theorem apart_down {a b c d} (h : a.separate b) (g : inside c a) (j : inside d b) :
    c.separate d := by
  rcases h with h|h|h|h
  · exact Or.inl (g.2.1.trans (h.trans j.1))
  · exact Or.inr (Or.inl (j.2.1.trans (h.trans g.1)))
  · exact Or.inr (Or.inr (Or.inl (g.2.2.2.trans (h.trans j.2.2.1))))
  · exact Or.inr (Or.inr (Or.inr (j.2.2.2.trans (h.trans g.2.2.1))))
theorem step_props {k : ℕ} (hk : 0 < k) {r : Box ℝ} (h : r.positive) :
    0 < stepX r k ∧ (k : ℝ)*stepX r k = r.r-r.l := by
  have hp : 0 < (k : ℝ) := by exact_mod_cast hk
  exact ⟨div_pos (sub_pos.mpr h.1) hp,by dsimp [stepX]; field_simp⟩
theorem slab_props {k} {r : Box ℝ} (h : r.positive) (j : Fin k) :
    (slab r j).positive ∧ inside (slab r j) r := by
  obtain ⟨hd,he⟩ := step_props (Nat.zero_lt_of_lt j.isLt) h
  have hj : (j.val : ℝ)+1 ≤ k := by exact_mod_cast j.isLt
  have hu := mul_le_mul_of_nonneg_right hj hd.le
  have hl : 0 ≤ (j.val : ℝ)*stepX r k := mul_nonneg (Nat.cast_nonneg _) hd.le
  simp only [Box.positive,inside,slab,le_refl,and_true]
  exact ⟨⟨by linarith,h.2⟩,by linarith,by linarith⟩
theorem slab_apart {k} {r : Box ℝ} (h : r.positive) {i j : Fin k} (hne : i ≠ j) :
    (slab r i).separate (slab r j) := by
  have hd := (step_props (Nat.zero_lt_of_lt i.isLt) h).1
  rcases lt_or_gt_of_ne hne with h'|h'
  · left
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast h' : (i.val : ℝ)+1 ≤ j.val) hd.le) _
  · right; left
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast h' : (j.val : ℝ)+1 ≤ i.val) hd.le) _
theorem slab_cover {k} (hk : 0 < k) {r : Box ℝ} (h : r.positive) {x y} (hp : r.contains x y) :
    ∃ j : Fin k, (slab r j).contains x y := by
  obtain ⟨hd,he⟩ := step_props hk h
  let u := (x-r.l)/stepX r k
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hp.1) hd.le
  have hu' : u ≤ k := (div_le_iff₀ hd).mpr (by linarith [hp.2.1])
  let j := min ⌊u⌋₊ (k-1)
  have hj : j < k := lt_of_le_of_lt (min_le_right _ _) (by omega)
  have hlo : (j : ℝ) ≤ u := (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le hu)
  have hup : u ≤ (j : ℝ)+1 := by
    by_cases h' : ⌊u⌋₊ ≤ k-1
    · simpa [j,min_eq_left h'] using (Nat.lt_floor_add_one u).le
    · have heq : ((k-1 : ℕ) : ℝ)+1 = k := by exact_mod_cast (show k-1+1=k by omega)
      simpa [j,min_eq_right (le_of_not_ge h'),heq] using hu'
  have h1 := (le_div_iff₀ hd).mp hlo
  have h2 := (div_le_iff₀ hd).mp hup
  exact ⟨⟨j,hj⟩,by change r.l+j*stepX r k ≤ x; linarith,
    by change x ≤ r.l+(j+1)*stepX r k; linarith,hp.2.2⟩
end
end CoverProof

namespace CoverProof
open OMA.S_mo_138136
noncomputable section
theorem starts_inside {l h s u : ℝ} (hs : 0 < s) (hh : s ≤ h-l) (hu : u ∈ starts l h s) :
    l ≤ u ∧ u+s ≤ h := by
  unfold starts at hu
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
  have hn : 0 ≤ (i : ℝ)*s := mul_nonneg (Nat.cast_nonneg _) hs.le
  exact ⟨le_min (by linarith) (by linarith),by linarith [min_le_right (l+(i:ℝ)*s) (h-s)]⟩
theorem starts_cover {l h s x : ℝ} (hs : 0 < s) (hl : l ≤ x) (hh : x ≤ h) :
    ∃ u ∈ starts l h s, u ≤ x ∧ x ≤ u+s := by
  let i := ⌊(x-l)/s⌋₊
  have hx : 0 ≤ (x-l)/s := div_nonneg (sub_nonneg.mpr hl) hs.le
  have low := (le_div_iff₀ hs).mp (Nat.floor_le hx)
  have high := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one ((x-l)/s))
  have hi : i ≤ ⌈(h-l)/s⌉₊ := (Nat.floor_le_ceil _).trans
    (Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith) hs.le))
  refine ⟨min (l+i*s) (h-s),List.mem_map.mpr ⟨i,(show i ∈ List.range (⌈(h-l)/s⌉₊+1) from List.mem_range.mpr (Nat.lt_succ_of_le hi)),rfl⟩,?_,?_⟩
  · exact (min_le_left _ _).trans (by dsimp [i]; linarith)
  · rw [← min_add_add_right]
    exact le_min (by dsimp [i]; linarith) (by linarith)
theorem square_inside {r : Box ℝ} (h : r.positive) {s} (hs : s ∈ squares r) :
    0 < s.side ∧ inside s.box r := by
  have hpos : 0 < shortSide r := lt_min (sub_pos.mpr h.1) (sub_pos.mpr h.2)
  obtain ⟨x,hx,hxy⟩ := List.mem_flatMap.mp hs
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hxy
  obtain ⟨hl,hr⟩ := starts_inside hpos (min_le_left _ _) hx
  obtain ⟨hb,ht⟩ := starts_inside hpos (min_le_right _ _) hy
  exact ⟨hpos,hl,hr,hb,ht⟩
theorem square_cover {r : Box ℝ} (h : r.positive) {x y} (hp : r.contains x y) :
    ∃ s ∈ squares r, s.box.contains x y := by
  have hpos : 0 < shortSide r := lt_min (sub_pos.mpr h.1) (sub_pos.mpr h.2)
  obtain ⟨a,ha,hl,hr⟩ := starts_cover hpos hp.1 hp.2.1
  obtain ⟨b,hb,hbot,htop⟩ := starts_cover hpos hp.2.2.1 hp.2.2.2
  exact ⟨⟨a,b,shortSide r⟩,List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩,
    hl,hr,hbot,htop⟩
end
end CoverProof

namespace CoverProof
open OMA.S_mo_138136
noncomputable section
theorem stock_mem {P k j s} : (j,s) ∈ stock P k ↔ ∃ r ∈ P, s ∈ squares (slab r j) := by
  simp [stock]
theorem stock_valid (P : List (Box ℝ)) (k : ℕ) (hk : 0 < k) (hP : dissection P) :
    ∃ L : Layout k (budget P k), valid P L := by
  let T := stock P k
  let a : Fin (budget P k) → Fin k × Square := fun i => T[i.val]
  have elem (i) : a i ∈ T := List.getElem_mem _
  have idx {w} (hw : w ∈ T) : ∃ i, a i = w := by
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hw
    exact ⟨⟨i,hi⟩,he⟩
  have origin (i) := stock_mem.mp (show ((a i).1,(a i).2) ∈ stock P k from elem i)
  refine ⟨(fun i => (a i).1,fun i => (a i).2),?_,?_,?_,?_⟩
  · intro j
    obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ hP.1
    have hh := (slab_props (hP.2.1 r hr) j).1
    let b := slab r j
    have bp : b.contains b.l b.b := ⟨le_rfl,hh.1.le,le_rfl,hh.2.le⟩
    obtain ⟨s,hs,_⟩ := square_cover hh bp
    obtain ⟨i,he⟩ := idx (stock_mem.mpr ⟨r,hr,hs⟩)
    exact ⟨i,congrArg Prod.fst he⟩
  · intro i
    obtain ⟨r,hr,hs⟩ := origin i
    exact (square_inside (slab_props (hP.2.1 r hr) _).1 hs).1
  · intro i j hne
    obtain ⟨r,hr,hi⟩ := origin i
    obtain ⟨r',hr',hj⟩ := origin j
    obtain ⟨hp,hi'⟩ := slab_props (hP.2.1 r hr) (a i).1
    obtain ⟨hq,hj'⟩ := slab_props (hP.2.1 r' hr') (a j).1
    have hs := (square_inside hp hi).2
    have ht := (square_inside hq hj).2
    by_cases he : r = r'
    · subst r'; exact apart_down (slab_apart (hP.2.1 _ hr) hne) hs ht
    · exact apart_down (hP.2.2 _ hr _ hr' he) (inside_trans hs hi') (inside_trans ht hj')
  · intro x y
    constructor
    · rintro ⟨r,hr,hxy⟩
      obtain ⟨j,hj⟩ := slab_cover hk (hP.2.1 r hr) hxy
      obtain ⟨s,hs,hsxy⟩ := square_cover (slab_props (hP.2.1 r hr) j).1 hj
      obtain ⟨i,he⟩ := idx (stock_mem.mpr ⟨r,hr,hs⟩)
      exact ⟨i,by change (a i).2.box.contains x y; rw [he]; exact hsxy⟩
    · rintro ⟨i,hi⟩
      obtain ⟨r,hr,hs⟩ := origin i
      obtain ⟨hp,hh⟩ := slab_props (hP.2.1 r hr) (a i).1
      exact ⟨r,hr,contains_up (inside_trans (square_inside hp hs).2 hh) hi⟩
end
end CoverProof

namespace CoverProof
open OMA.S_mo_138136
noncomputable section
def bounded (w : ℝ) (s : Square) := 0 ≤ s.x ∧ s.x+s.side ≤ w ∧ 0 ≤ s.y ∧ s.y+s.side ≤ 1
def atPoint (s : Square) (x y : ℝ) := s.x ≤ x ∧ x ≤ s.x+s.side ∧ s.y ≤ y ∧ y ≤ s.y+s.side
theorem point_iff {n} {w} {L : Layout 2 n} (h : valid (rectangle w) L) (x y) :
    (0 ≤ x ∧ x ≤ w ∧ 0 ≤ y ∧ y ≤ 1) ↔ ∃ i, atPoint (L.2 i) x y := by
  simpa [rectangle,Box.contains,Square.box,atPoint] using h.2.2.2 x y
theorem bounded_of {n} {w} {L : Layout 2 n} (h : valid (rectangle w) L) (i) : bounded w (L.2 i) := by
  let s := L.2 i
  have hs : 0 < s.side := h.2.1 i
  have ha := (point_iff h s.x s.y).mpr ⟨i,le_rfl,by dsimp [s] at *; linarith [h.2.1 i],
    le_rfl,by dsimp [s] at *; linarith [h.2.1 i]⟩
  have hb := (point_iff h (s.x+s.side) (s.y+s.side)).mpr
    ⟨i,by dsimp [s] at *; linarith [h.2.1 i],le_rfl,by dsimp [s] at *; linarith [h.2.1 i],le_rfl⟩
  exact ⟨ha.1,hb.2.1,ha.2.2.1,hb.2.2.2⟩
theorem build_valid {n} {w} (L : Layout 2 n) (hc : Function.Surjective L.1)
    (hp : ∀ i, 0 < (L.2 i).side) (hb : ∀ i, bounded w (L.2 i))
    (hs : ∀ i j, L.1 i ≠ L.1 j → (L.2 i).box.separate (L.2 j).box)
    (cover : ∀ x y : ℝ, 0 ≤ x → x ≤ w → 0 ≤ y → y ≤ 1 → ∃ i, atPoint (L.2 i) x y) :
    valid (rectangle w) L := by
  refine ⟨hc,hp,hs,fun x y => ?_⟩
  simp only [rectangle,List.mem_singleton,exists_eq_left,Box.contains,Square.box]
  constructor
  · rintro ⟨hx,hw,hy,hh⟩; exact cover x y hx hw hy hh
  · rintro ⟨i,hl,hr,hd,hu⟩
    obtain ⟨a,b,c,d⟩ := hb i
    exact ⟨a.trans hl,hr.trans b,c.trans hd,hu.trans d⟩
theorem n_two {n} {L : Layout 2 n} (hc : Function.Surjective L.1) : 2 ≤ n := by
  simpa using Fintype.card_le_of_surjective L.1 hc
theorem three_le {w : ℝ} (hw : 1 < w) (hw' : w < 2) {n} {L : Layout 2 n}
    (h : valid (rectangle w) L) : 3 ≤ n := by
  have hn := n_two h.1
  by_contra! hn'
  obtain rfl : n = 2 := by omega
  have H (x y : ℝ) (a : 0 ≤ x) (b : x ≤ w) (c : 0 ≤ y) (d : y ≤ 1) :=
    (point_iff h x y).mp ⟨a,b,c,d⟩
  obtain ⟨i,A⟩ := H 0 0 le_rfl (by linarith) le_rfl (by norm_num)
  obtain ⟨j,B⟩ := H 0 1 le_rfl (by linarith) (by norm_num) le_rfl
  obtain ⟨u,C⟩ := H w 0 (by linarith) le_rfl le_rfl (by norm_num)
  obtain ⟨v,D⟩ := H w 1 (by linarith) le_rfl (by norm_num) le_rfl
  have diff {i j : Fin 2} {y z} (a : atPoint (L.2 i) 0 y) (b : atPoint (L.2 j) w z) : i ≠ j := by
    rintro rfl
    obtain ⟨_,_,lo,hi⟩ := bounded_of h i
    linarith [a.1,b.2.1]
  have diu := diff A C
  have div' := diff A D
  have dju := diff B C
  have ht : i = j := by apply Fin.ext; omega
  have hu : u = v := by apply Fin.ext; omega
  subst j; subst v
  have hc : Function.Injective L.1 := (Finite.injective_iff_surjective).mpr h.1
  have hs := h.2.2.1 i u (fun e => diu (hc e))
  obtain ⟨ia,ib,ic,id⟩ := bounded_of h i
  obtain ⟨ua,ub,uc,ud⟩ := bounded_of h u
  rcases A with ⟨a,b,c,d⟩; rcases B with ⟨e,f,g,j⟩
  rcases C with ⟨k,l,m,o⟩; rcases D with ⟨p,q,r,s⟩
  rcases hs with hh|hh|hh|hh <;> dsimp [Square.box] at hh <;> linarith
end
end CoverProof

namespace CoverProof
open OMA.S_mo_138136
noncomputable section
theorem width_le {n} {w} {L : Layout 2 n} (h : valid (rectangle w) L) : ⌈w⌉₊ ≤ n := by
  classical
  apply Nat.ceil_le.mpr
  by_contra! hw
  have hn := n_two h.1
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  let d := w/n
  have hd : 1 < d := (lt_div_iff₀ hn').mpr (by linarith)
  have he : (n : ℝ)*d = w := by dsimp [d]; field_simp
  have pick (i : Fin (n+1)) : ∃ j, atPoint (L.2 j) ((i.val:ℝ)*d) 0 := by
    refine (point_iff h _ _).mp ⟨mul_nonneg (Nat.cast_nonneg _) (by linarith),?_,le_rfl,by norm_num⟩
    have hi : (i.val : ℝ) ≤ n := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
    exact (mul_le_mul_of_nonneg_right hi (by linarith)).trans he.le
  choose f hf using pick
  have diff {i j : Fin (n+1)} (hij : i < j) : f i ≠ f j := by
    intro eq
    have ha := hf i
    have hb := hf j
    rw [← eq] at hb
    obtain ⟨_,_,hy,ht⟩ := bounded_of h (f i)
    have hgap : (i.val : ℝ)+1 ≤ j.val := by exact_mod_cast hij
    have hh := mul_le_mul_of_nonneg_right hgap (show 0 ≤ d by linarith)
    nlinarith [ha.1,hb.2.1]
  have hf' : Function.Injective f := fun i j h' => by
    rcases lt_trichotomy i j with a|a|a
    · exact False.elim (diff a h')
    · exact a
    · exact False.elim (diff a h'.symm)
  have := Fintype.card_le_of_injective f hf'; simp at this

theorem four_le {n} {L : Layout 2 n} (h : valid (rectangle 1) L) : 4 ≤ n := by
  classical
  have small (i) : (L.2 i).side < 1 := by
    by_contra! hh
    obtain ⟨a,b,c,d⟩ := bounded_of h i
    let k : Fin 2 := if L.1 i = 0 then 1 else 0
    have hk : L.1 i ≠ k := by dsimp [k]; split <;> simp_all
    obtain ⟨j,hj⟩ := h.1 k
    obtain ⟨p,q,r,s⟩ := bounded_of h j
    have hp := h.2.1 j
    have sep := h.2.2.1 i j (fun he => hk (he.trans hj))
    rcases sep with he|he|he|he <;> dsimp [Square.box] at he <;> linarith
  let xs : Fin 4 → ℝ := ![0,0,1,1]
  let ys : Fin 4 → ℝ := ![0,1,0,1]
  have pick (i : Fin 4) : ∃ j, atPoint (L.2 j) (xs i) (ys i) := by
    apply (point_iff h _ _).mp
    fin_cases i <;> norm_num [xs,ys]
  choose f hf using pick
  have inject : Function.Injective f := by
    intro i j he
    have ha := hf i
    have hb := hf j
    rw [←he] at hb
    have hs := small (f i)
    by_contra ne
    have gap : xs i + 1 ≤ xs j ∨ xs j + 1 ≤ xs i ∨ ys i + 1 ≤ ys j ∨ ys j + 1 ≤ ys i := by
      fin_cases i <;> fin_cases j <;> norm_num [xs,ys] at *
    rcases ha with ⟨a,b,c,d⟩; rcases hb with ⟨p,q,r,s⟩
    rcases gap with g|g|g|g <;> linarith
  simpa using Fintype.card_le_of_injective f inject
end
end CoverProof

namespace CoverProof
open OMA.S_mo_138136
noncomputable section
theorem three_small (r : ℝ) (hr : 0 < r) (hh : 2*r ≤ 1) :
    ∃ L : Layout 2 3, valid (rectangle (1+r)) L := by
  let col : Fin 3 → Fin 2 := ![0,0,1]
  let sq : Fin 3 → Square := ![⟨0,0,1⟩,⟨2*r,0,1-r⟩,⟨1,1-r,r⟩]
  refine ⟨(col,sq),build_valid _ ?_ ?_ ?_ ?_ ?_⟩
  · intro i; fin_cases i
    · exact ⟨0,rfl⟩
    · exact ⟨2,rfl⟩
  · intro i; fin_cases i <;> norm_num [sq] <;> linarith
  · intro i; fin_cases i <;> norm_num [sq,bounded] <;> (repeat' constructor) <;> linarith
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [col,sq,Square.box,Box.separate] <;> grind
  · intro x y a b c d
    by_cases hx : x ≤ 1
    · exact ⟨0,a,by simpa [sq] using hx,c,by simpa [sq] using d⟩
    · by_cases hy : y ≤ 1-r
      · refine ⟨1,?_⟩; norm_num [sq,atPoint]; exact ⟨by linarith,by linarith,c,hy⟩
      · refine ⟨2,?_⟩; change 1 ≤ x ∧ x ≤ 1+r ∧ 1-r ≤ y ∧ y ≤ 1-r+r; exact ⟨by linarith,b,by linarith,by linarith⟩

theorem three_large (r : ℝ) (hr : r < 1) (hh : 1 ≤ 2*r) :
    ∃ L : Layout 2 3, valid (rectangle (1+r)) L := by
  let col : Fin 3 → Fin 2 := ![0,1,1]
  let sq : Fin 3 → Square := ![⟨0,0,1⟩,⟨1,0,r⟩,⟨1,1-r,r⟩]
  refine ⟨(col,sq),build_valid _ ?_ ?_ ?_ ?_ ?_⟩
  · intro i; fin_cases i
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  · intro i; fin_cases i <;> norm_num [sq] <;> linarith
  · intro i; fin_cases i <;> norm_num [sq,bounded] <;> (repeat' constructor) <;> linarith
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [col,sq,Square.box,Box.separate]
  · intro x y a b c d
    by_cases hx : x ≤ 1
    · exact ⟨0,a,by simpa [sq] using hx,c,by simpa [sq] using d⟩
    · by_cases hy : y ≤ r
      · refine ⟨1,?_⟩; norm_num [sq,atPoint]; exact ⟨by linarith,b,c,hy⟩
      · refine ⟨2,?_⟩; change 1 ≤ x ∧ x ≤ 1+r ∧ 1-r ≤ y ∧ y ≤ 1-r+r; exact ⟨by linarith,b,by linarith,by linarith⟩
theorem square_four : ∃ L : Layout 2 4, valid (rectangle 1) L := by
  let col : Fin 4 → Fin 2 := ![0,0,1,1]
  let sq : Fin 4 → Square := ![⟨0,0,1/2⟩,⟨0,1/2,1/2⟩,⟨1/2,0,1/2⟩,⟨1/2,1/2,1/2⟩]
  refine ⟨(col,sq),build_valid _ ?_ ?_ ?_ ?_ ?_⟩
  · intro i; fin_cases i
    · exact ⟨0,rfl⟩
    · exact ⟨2,rfl⟩
  · intro i; fin_cases i <;> norm_num [sq]
  · intro i; fin_cases i <;> norm_num [sq,bounded]
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [col,sq,Square.box,Box.separate]
  · intro x y a b c d
    by_cases hx : x ≤ 1/2 <;> by_cases hy : y ≤ 1/2
    · refine ⟨0,?_⟩; change 0 ≤ x ∧ x ≤ 0+1/2 ∧ 0 ≤ y ∧ y ≤ 0+1/2; (repeat' constructor) <;> linarith
    · refine ⟨1,?_⟩; change 0 ≤ x ∧ x ≤ 0+1/2 ∧ 1/2 ≤ y ∧ y ≤ 1/2+1/2; (repeat' constructor) <;> linarith
    · refine ⟨2,?_⟩; change 1/2 ≤ x ∧ x ≤ 1/2+1/2 ∧ 0 ≤ y ∧ y ≤ 0+1/2; (repeat' constructor) <;> linarith
    · refine ⟨3,?_⟩; change 1/2 ≤ x ∧ x ≤ 1/2+1/2 ∧ 1/2 ≤ y ∧ y ≤ 1/2+1/2; (repeat' constructor) <;> linarith
end
end CoverProof

namespace CoverProof
open OMA.S_mo_138136
noncomputable section
theorem long_cover (w : ℝ) (hw : 2 ≤ w) : ∃ L : Layout 2 ⌈w⌉₊, valid (rectangle w) L := by
  let N := ⌈w⌉₊
  have hwN : w ≤ (N : ℝ) := Nat.le_ceil _
  have hn : 2 ≤ N := by exact_mod_cast (show (2:ℝ) ≤ N from hw.trans hwN)
  let col : Fin N → Fin 2 := fun i => if i.val = 0 then 0 else 1
  let sq : Fin N → Square := fun i => ⟨min (i.val : ℝ) (w-1),0,1⟩
  refine ⟨(col,sq),build_valid _ ?_ (fun _ => by norm_num [sq]) ?_ ?_ ?_⟩
  · intro c; fin_cases c
    · exact ⟨⟨0,by omega⟩,rfl⟩
    · exact ⟨⟨1,by omega⟩,rfl⟩
  · intro i
    refine ⟨le_min (Nat.cast_nonneg _) (by linarith),?_,le_rfl,by norm_num [sq]⟩
    change min (i.val:ℝ) (w-1)+1 ≤ w
    linarith [min_le_right (i.val:ℝ) (w-1)]
  · intro i j hc
    change col i ≠ col j at hc
    by_cases hi : i.val = 0
    · have hj : j.val ≠ 0 := by intro he; simp [col,hi,he] at hc
      have ha : (1:ℝ) ≤ j.val := by exact_mod_cast (show 1≤j.val by omega)
      left; change min (i.val:ℝ) (w-1)+1 ≤ min (j.val:ℝ) (w-1)
      exact le_min (by linarith [min_le_left (i.val:ℝ) (w-1),show (i.val:ℝ)=0 by exact_mod_cast hi])
        (by linarith [min_le_left (i.val:ℝ) (w-1),show (i.val:ℝ)=0 by exact_mod_cast hi])
    · have hj : j.val = 0 := by by_contra he; simp [col,hi,he] at hc
      have hnat : 1 ≤ i.val := Nat.one_le_iff_ne_zero.mpr hi
      have ha : (1:ℝ) ≤ i.val := by exact_mod_cast hnat
      right; left; change min (j.val:ℝ) (w-1)+1 ≤ min (i.val:ℝ) (w-1)
      exact le_min (by linarith [min_le_left (j.val:ℝ) (w-1),show (j.val:ℝ)=0 by exact_mod_cast hj])
        (by linarith [min_le_left (j.val:ℝ) (w-1),show (j.val:ℝ)=0 by exact_mod_cast hj])
  · intro x y hx hu hy ht
    let i := min ⌊x⌋₊ (N-1)
    have hi : i < N := (min_le_right _ _).trans_lt (by omega)
    have lo : (i:ℝ) ≤ x := (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le hx)
    have up : x ≤ (i:ℝ)+1 := by
      by_cases h : ⌊x⌋₊ ≤ N-1
      · simpa [i,min_eq_left h] using (Nat.lt_floor_add_one x).le
      · have eq : ((N-1:ℕ):ℝ)+1 = N := by exact_mod_cast (show N-1+1=N by omega)
        simpa [i,min_eq_right (le_of_not_ge h),eq] using hu.trans hwN
    refine ⟨⟨i,hi⟩,(min_le_left _ _).trans lo,?_,hy,?_⟩
    · change x ≤ min (i:ℝ) (w-1)+1
      rw [← min_add_add_right]; exact le_min up (by linarith)
    · simpa [sq] using ht
end
end CoverProof

namespace CoverProof
open OMA.S_mo_138136
noncomputable section
theorem aspect_formula (w : ℝ) (hw : 1 ≤ w) :
    IsLeast {n | ∃ L : Layout 2 n, valid (rectangle w) L} (twoPartCount w) := by
  by_cases he : w = 1
  · subst w
    simpa [twoPartCount] using (show IsLeast {n | ∃ L : Layout 2 n, valid (rectangle 1) L} 4 from
      ⟨square_four,fun _ ⟨_,h⟩ => four_le h⟩)
  by_cases ht : w < 2
  · have hp : 0 < w-1 := by linarith [lt_of_le_of_ne hw (Ne.symm he)]
    have ex : ∃ L : Layout 2 3, valid (rectangle w) L := by
      by_cases h : 2*(w-1) ≤ 1
      · simpa using three_small (w-1) hp h
      · simpa using three_large (w-1) (by linarith) (le_of_not_ge h)
    simpa [twoPartCount,he,ht] using (show IsLeast {n | ∃ L : Layout 2 n, valid (rectangle w) L} 3 from
      ⟨ex,fun _ ⟨_,h⟩ => three_le (by linarith) ht h⟩)
  · simpa [twoPartCount,he,ht] using (show IsLeast {n | ∃ L : Layout 2 n, valid (rectangle w) L} ⌈w⌉₊ from
      ⟨long_cover w (le_of_not_gt ht),fun _ ⟨_,h⟩ => width_le h⟩)
end
end CoverProof

open OMA.S_mo_138136 in
theorem OMA.solution : type_of% @OMA.S_mo_138136.main := by
  refine ⟨?_,fun P k n c => ⟨CoverProof.solve_iff P k n c,CoverProof.solve_sound P k n c⟩,
    CoverProof.minimum_spec,CoverProof.aspect_formula⟩
  intro P k hP hk
  obtain ⟨L,hL⟩ := CoverProof.stock_valid P k hk hP
  have hB : ∃ n ≤ budget P k, ∃ L : Layout k n, wanted P false L :=
    ⟨_,le_rfl,L,hL,by simp⟩
  obtain ⟨m,S,hm,hS,hv,hl⟩ := CoverProof.minimum_spec P k _ false hB
  exact ⟨m,S,hm,hS,hv.1,fun n C hC => hl n C ⟨hC,by simp⟩⟩
