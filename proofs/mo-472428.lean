import OMAStatements.S_mo_472428
import Mathlib

/-!
Coordinate-midplane crossings supply an optimal corner on each face of a box.
At a simultaneous crossing, all ties are resolved toward the right. Replacing
the current winner by a persistent path of cached minima deletes precisely
that one corner. The invariant identifies the remaining pool at every step,
proving completeness, distance order and the per-output work bound.
-/

open OMA.S_mo_472428
namespace RayProof

def fits {n : ℕ} (f : Face n) (v : Corner n) := ∀ i b, f i = some b → v i = b

theorem sample_fits {n : ℕ} (B : Box n) (f : Face n) (t : ℝ) : fits f (sample B f t) := by
  intro i b h
  simp [sample,h]

theorem square_form {n : ℕ} (B : Box n) (v : Corner n) (t : ℝ) :
    atTime B v t = atTime B v 0 - 2*t*(∑ i, (coord B v i - B.origin i)*B.direction i)
      + t^2*(∑ i, B.direction i^2) := by
  simp only [atTime,zero_mul,add_zero,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intros
  ring

theorem projection_min {n : ℕ} (B : Box n) (hd : (∑ i, B.direction i^2)=1)
    (v : Corner n) {t : ℝ} (ht : 0 ≤ t) : score B v ≤ atTime B v t := by
  unfold score
  rw [square_form B v (project B v),square_form B v t,hd]
  let d := ∑ i, (coord B v i - B.origin i)*B.direction i
  change _ - 2 * max 0 d * d + _ ≤ _ - 2*t*d + _
  by_cases h : 0 ≤ d
  · simp only [max_eq_right h, project,show (∑ i, (coord B v i - B.origin i)*B.direction i)=d from rfl,mul_one]
    nlinarith [sq_nonneg (d-t)]
  · have h' : d ≤ 0 := le_of_not_ge h
    simp only [max_eq_left h',project,show (∑ i, (coord B v i - B.origin i)*B.direction i)=d from rfl,mul_one]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ht h',sq_nonneg t]

theorem hi_is_nearer {l h y : ℝ} (lh : l ≤ h) (hm : (l+h)/2 ≤ y) : (h-y)^2 ≤ (l-y)^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr lh) (show 0 ≤ 2*y-(l+h) by linarith)]

theorem lo_is_nearer {l h y : ℝ} (lh : l ≤ h) (hm : y ≤ (l+h)/2) : (l-y)^2 ≤ (h-y)^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr lh) (show 0 ≤ (l+h)-2*y by linarith)]

theorem sample_near {n : ℕ} (B : Box n) (hl : ∀ i, B.lo i < B.hi i) (f : Face n)
    {v : Corner n} (hv : fits f v) (t : ℝ) :
    atTime B (sample B f t) t ≤ atTime B v t := by
  unfold atTime
  apply Finset.sum_le_sum
  intro i _
  cases hf : f i with
  | some b => simp [coord, sample, hf, hv i b hf]
  | none =>
    have min_hi (hm : (B.lo i + B.hi i)/2 ≤ B.origin i + t*B.direction i) :
        (B.hi i-(B.origin i+t*B.direction i))^2 ≤ (coord B v i-(B.origin i+t*B.direction i))^2 := by
      cases h : v i <;> simp [coord,h,hi_is_nearer (hl i).le hm]
    have min_lo (hm : B.origin i + t*B.direction i ≤ (B.lo i + B.hi i)/2) :
        (B.lo i-(B.origin i+t*B.direction i))^2 ≤ (coord B v i-(B.origin i+t*B.direction i))^2 := by
      cases h : v i <;> simp [coord,h,lo_is_nearer (hl i).le hm]
    by_cases hp : 0 < B.direction i
    · by_cases h : crossing B i ≤ t
      · have h' := (div_le_iff₀ hp).mp h
        simpa [coord,sample,hf,hp,h] using min_hi (by linarith)
      · have h' := (lt_div_iff₀ hp).mp (lt_of_not_ge h)
        simpa [coord,sample,hf,hp,h] using min_lo (by linarith)
    · by_cases hn : B.direction i < 0
      · by_cases h : t < crossing B i
        · have h' := (lt_div_iff_of_neg hn).mp h
          simpa [coord,sample,hf,hp,hn,h] using min_hi (by linarith)
        · have h' := (div_le_iff_of_neg hn).mp (le_of_not_gt h)
          simpa [coord,sample,hf,hp,hn,h] using min_lo (by linarith)
      · have hz : B.direction i = 0 := by linarith
        by_cases h : (B.lo i+B.hi i)/2 ≤ B.origin i
        · simpa [coord,sample,hf,hz,h] using min_hi (by simpa [hz] using h)
        · simpa [coord,sample,hf,hz,h] using min_lo (by simpa [hz] using (le_of_not_ge h))

end RayProof

open OMA.S_mo_472428
namespace RayProof

theorem sampled_face {n : ℕ} (B : Box n) (f : Face n) {t : ℝ} (ht : 0 ≤ t) :
    ∃ u : ℝ, (u=0 ∨ ∃ i, u=max 0 (crossing B i)) ∧ sample B f t = sample B f u := by
  classical
  let knots : Finset ℝ := insert 0 (Finset.univ.image fun i => max 0 (crossing B i))
  let valid := knots.filter (· ≤ t)
  have hz : 0 ∈ valid := by simp [valid,knots,ht]
  let u := valid.max' ⟨0,hz⟩
  have hu : u ∈ valid := Finset.max'_mem _ _
  have hut : u ≤ t := (Finset.mem_filter.mp hu).2
  refine ⟨u,?_,?_⟩
  · have := (Finset.mem_filter.mp hu).1
    simpa [knots,eq_comm] using this
  · funext i
    have equivalent : crossing B i ≤ t ↔ crossing B i ≤ u := by
      refine ⟨fun h => ?_, fun h => h.trans hut⟩
      apply le_trans (le_max_right 0 _)
      apply Finset.le_max' (s:=valid)
      exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)),max_le ht h⟩
    have equiv' : t < crossing B i ↔ u < crossing B i := by
      simpa only [not_le] using not_congr equivalent
    simp only [sample,equivalent,equiv']

theorem prefer_eq {n : ℕ} (B : Box n) (v w : Corner n) : prefer B v w = v ∨ prefer B v w = w := by
  unfold prefer
  split <;> simp

theorem prefer_min {n : ℕ} (B : Box n) (v w : Corner n) :
    score B (prefer B v w) ≤ score B v ∧ score B (prefer B v w) ≤ score B w := by
  unfold prefer
  split <;> constructor <;> linarith

theorem fold_min {n : ℕ} (B : Box n) (f : Face n) (is : List (Fin n)) (v : Corner n) (hv : fits f v) :
    let pick := fun i => sample B f (max 0 (crossing B i))
    let w := is.foldl (fun a i => prefer B a (pick i)) v
    fits f w ∧ score B w ≤ score B v ∧ ∀ i ∈ is, score B w ≤ score B (pick i) := by
  induction is generalizing v with
  | nil => simp [hv]
  | cons i is ih =>
    let u := sample B f (max 0 (crossing B i))
    have hfu : fits f (prefer B v u) := by
      rcases prefer_eq B v u with h|h
      · rwa [h]
      · rw [h]; exact sample_fits B f _
    obtain ⟨hfit,hv',hi⟩ := ih _ hfu
    exact ⟨hfit,hv'.trans (prefer_min B v u).1,fun j hj => by
      rcases List.mem_cons.mp hj with rfl|hm
      · exact hv'.trans (prefer_min B v u).2
      · exact hi _ hm⟩

theorem best_fits {n : ℕ} (B : Box n) (f : Face n) : fits f (faceBest B f) :=
  (fold_min B f (List.finRange n) _ (sample_fits B f 0)).1

theorem best_le {n : ℕ} (B : Box n) (hl : ∀ i, B.lo i < B.hi i)
    (hd : (∑ i, B.direction i^2)=1) {f : Face n} {v : Corner n} (hv : fits f v) :
    score B (faceBest B f) ≤ score B v := by
  let t := project B v
  have ht : 0 ≤ t := le_max_left _ _
  obtain ⟨u,hu,heq⟩ := sampled_face B f ht
  obtain ⟨_,h0,hi⟩ := fold_min B f (List.finRange n) _ (sample_fits B f 0)
  have hm : score B (faceBest B f) ≤ score B (sample B f u) := by
    rcases hu with rfl|⟨i,rfl⟩
    · exact h0
    · exact hi i (by simp)
  rw [←heq] at hm
  exact hm.trans ((projection_min B hd _ ht).trans (sample_near B hl f hv t))

end RayProof

open OMA.S_mo_472428
namespace RayProof

def side {α : Type*} (b : Bool) (l r : α) := if b then r else l

def alive {n : ℕ} : List (Fin n) → Tree n → Corner n → Prop
  | _, .fresh, _ => True
  | _, .empty, _ => False
  | [], .node .., _ => False
  | i::is, .node _ l r, v => alive is (side (v i) l r) v

def pool {n : ℕ} (is : List (Fin n)) (f : Face n) (tr : Tree n) : Set (Corner n) :=
  {v | fits f v ∧ alive is tr v}

def optimal {n : ℕ} (B : Box n) (S : Set (Corner n)) : Option (Corner n) → Prop
  | none => ∀ v, v ∉ S
  | some v => v ∈ S ∧ ∀ w ∈ S, score B v ≤ score B w

def ready {n : ℕ} (B : Box n) : List (Fin n) → Face n → Tree n → Prop
  | _, _, .fresh => True
  | _, _, .empty => True
  | [], _, .node .. => False
  | i::is, f, .node k l r =>
      ready B is (fix f i false) l ∧ ready B is (fix f i true) r ∧
      optimal B (pool (i::is) f (.node k l r)) k

def free {n : ℕ} (f : Face n) (is : List (Fin n)) := ∀ i, f i = none ↔ i ∈ is

theorem free_child {n : ℕ} {i : Fin n} {is : List (Fin n)} {f : Face n}
    (hf : free f (i::is)) (hi : i ∉ is) (b : Bool) : free (fix f i b) is := by
  intro j
  by_cases h : j=i
  · subst j; simp [fix,hi]
  · simp [fix,hf j,h]

theorem fits_fix {n : ℕ} {f : Face n} {i : Fin n} (hf : f i=none) (b : Bool) (v : Corner n) :
    fits (fix f i b) v ↔ fits f v ∧ v i=b := by
  constructor
  · intro h
    refine ⟨?_,h i b (by simp [fix])⟩
    intro j t hj
    have hne : j ≠ i := fun e => by subst j; simp [hf] at hj
    exact h j t (by simpa [fix,Function.update_of_ne hne] using hj)
  · rintro ⟨h,hb⟩ j t hj
    by_cases hji : j=i
    · subst j; simpa [fix,hb] using congrArg (Option.getD · b) hj
    · exact h j t (by simpa [fix,Function.update_of_ne hji] using hj)

theorem alive_child {n : ℕ} (i : Fin n) (is : List (Fin n)) (tr : Tree n) (v : Corner n) :
    alive (i::is) tr v ↔ alive is (side (v i) (children tr).1 (children tr).2) v := by
  cases tr <;> cases h : v i <;> simp [alive,children,side,h]

theorem child_pool {n : ℕ} {i : Fin n} {f : Face n} (hf : f i=none)
    (is : List (Fin n)) (tr : Tree n) (b : Bool) (v : Corner n) :
    v ∈ pool is (fix f i b) (side b (children tr).1 (children tr).2) ↔
    v ∈ pool (i::is) f tr ∧ v i=b := by
  change fits (fix f i b) v ∧ _ ↔ (fits f v ∧ _) ∧ _
  rw [fits_fix hf,alive_child]
  constructor
  · rintro ⟨⟨h,e⟩,a⟩
    exact ⟨⟨h,by rwa [e]⟩,e⟩
  · rintro ⟨⟨h,a⟩,e⟩
    exact ⟨⟨h,e⟩,by rwa [←e]⟩

theorem pool_union {n : ℕ} {i : Fin n} {f : Face n} (hf : f i=none)
    (is : List (Fin n)) (tr : Tree n) :
    pool (i::is) f tr =
      pool is (fix f i false) (children tr).1 ∪ pool is (fix f i true) (children tr).2 := by
  ext v
  have l := child_pool hf is tr false v
  have r := child_pool hf is tr true v
  simp only [side,Bool.false_eq_true,if_false,if_true] at l r
  rw [Set.mem_union,l,r]
  cases v i <;> simp

theorem ready_children {n : ℕ} {B : Box n} {i is f} {tr : Tree n} (h : ready B (i::is) f tr) :
    ready B is (fix f i false) (children tr).1 ∧ ready B is (fix f i true) (children tr).2 := by
  cases tr with
  | fresh => cases is <;> exact ⟨trivial,trivial⟩
  | empty => cases is <;> exact ⟨trivial,trivial⟩
  | node _ _ _ => exact ⟨h.1,h.2.1⟩

theorem key_opt {n : ℕ} (B : Box n) (hl : ∀ i, B.lo i < B.hi i) (hd : (∑ i, B.direction i^2)=1)
    {is f tr} (h : ready B is f tr) : optimal B (pool is f tr) (key B f tr) := by
  cases tr with
  | fresh => cases is <;> exact ⟨⟨best_fits B f,trivial⟩,fun w hw => best_le B hl hd hw.1⟩
  | empty => cases is <;> exact fun w hw => hw.2
  | node k l r => cases is with
    | nil => exact False.elim h
    | cons i t => exact h.2.2

theorem better_opt {n : ℕ} (B : Box n) {S T : Set (Corner n)} {v w : Option (Corner n)}
    (hv : optimal B S v) (hw : optimal B T w) : optimal B (S∪T) (better B v w) := by
  cases v with
  | none =>
    cases w with
    | none => exact fun x hx => hx.elim (hv x) (hw x)
    | some w => exact ⟨Or.inr hw.1,fun x hx => hx.elim (fun h => (hv x h).elim) (hw.2 x)⟩
  | some v =>
    cases w with
    | none => exact ⟨Or.inl hv.1,fun x hx => hx.elim (hv.2 x) (fun h => (hw x h).elim)⟩
    | some w =>
      simp only [better,prefer]
      split
      next h => exact ⟨Or.inl hv.1,fun x hx => hx.elim (hv.2 x) (fun h' => h.trans (hw.2 x h'))⟩
      next h => exact ⟨Or.inr hw.1,fun x hx => hx.elim (fun h' => (le_of_not_ge h).trans (hv.2 x h')) (hw.2 x)⟩

end RayProof

open OMA.S_mo_472428
namespace RayProof

theorem fits_unique {n : ℕ} {f : Face n} (hf : free f []) {v w : Corner n}
    (hv : fits f v) (hw : fits f w) : v=w := by
  funext i
  cases h : f i with
  | none => exact False.elim (by simpa using (hf i).mp h)
  | some b => exact (hv i b h).trans (hw i b h).symm

theorem delete_left_set {V : Type*} {L R : Set V} {v : V} (hr : v ∉ R) :
    (L \ {v}) ∪ R = (L ∪ R) \ {v} := by
  ext x
  by_cases h : x=v
  · subst x; simp [hr]
  · simp [h]

theorem delete_right_set {V : Type*} {L R : Set V} {v : V} (hl : v ∉ L) :
    L ∪ (R \ {v}) = (L ∪ R) \ {v} := by
  rw [Set.union_comm L,Set.union_comm L R,delete_left_set hl]

theorem node_ready {n : ℕ} (B : Box n) (hl : ∀ i, B.lo i < B.hi i) (hd : (∑ i, B.direction i^2)=1)
    {i : Fin n} {is f} (hi : f i=none) {l r : Tree n}
    (h₀ : ready B is (fix f i false) l) (h₁ : ready B is (fix f i true) r) :
    ready B (i::is) f (.node (better B (key B (fix f i false) l) (key B (fix f i true) r)) l r) := by
  refine ⟨h₀,h₁,?_⟩
  rw [pool_union hi]
  exact better_opt B (key_opt B hl hd h₀) (key_opt B hl hd h₁)

theorem remove_ok {n : ℕ} (B : Box n) (hl : ∀ i, B.lo i < B.hi i) (hd : (∑ i, B.direction i^2)=1)
    (v : Corner n) (is : List (Fin n)) {f tr} (hf : free f is) (hn : is.Nodup)
    (hv : fits f v) (hr : ready B is f tr) :
    ready B is f (remove B v is f tr).1 ∧
    pool is f (remove B v is f tr).1 = pool is f tr \ {v} := by
  induction is generalizing f tr with
  | nil =>
    refine ⟨trivial,?_⟩
    ext w
    change (fits f w ∧ False) ↔ (w ∈ pool [] f tr ∧ w ∉ ({v} : Set _))
    constructor
    · exact fun h => h.2.elim
    · rintro ⟨hw,hne⟩
      exact (hne (fits_unique hf hw.1 hv)).elim
  | cons i is ih =>
    have hnone := (hf i).mpr (List.mem_cons_self ..)
    have hch := ready_children hr
    have hn' := List.nodup_cons.mp hn
    have hp := pool_union hnone is tr
    cases hb : v i with
    | false =>
      have hfit := (fits_fix hnone false v).mpr ⟨hv,hb⟩
      obtain ⟨hnew,heq⟩ := ih (free_child hf hn'.1 false) hn'.2 hfit hch.1
      have hex : v ∉ pool is (fix f i true) (children tr).2 := by
        intro h
        have h' := ((fits_fix hnone true v).mp h.1).2
        simp_all
      simp only [remove,hb,Bool.false_eq_true,if_false]
      refine ⟨node_ready B hl hd hnone hnew hch.2,?_⟩
      rw [pool_union hnone]
      rw [hp]
      exact (congrArg (fun S => S ∪ pool is (fix f i true) (children tr).2) heq).trans (delete_left_set hex)
    | true =>
      have hfit := (fits_fix hnone true v).mpr ⟨hv,hb⟩
      obtain ⟨hnew,heq⟩ := ih (free_child hf hn'.1 true) hn'.2 hfit hch.2
      have hex : v ∉ pool is (fix f i false) (children tr).1 := by
        intro h
        have h' := ((fits_fix hnone false v).mp h.1).2
        simp_all
      simp only [remove,hb,if_true]
      refine ⟨node_ready B hl hd hnone hch.1 hnew,?_⟩
      rw [pool_union hnone]
      rw [hp]
      exact (congrArg (fun S => pool is (fix f i false) (children tr).1 ∪ S) heq).trans (delete_right_set hex)

theorem work_count {n : ℕ} (B : Box n) (v : Corner n) (is : List (Fin n)) (f tr) :
    (remove B v is f tr).2 = 4*is.length+1 := by
  induction is generalizing f tr with
  | nil => rfl
  | cons i is ih =>
    cases h : v i <;> simp [remove,h,ih] <;> omega

end RayProof

open OMA.S_mo_472428
namespace RayProof

noncomputable def remaining {n : ℕ} (tr : Tree n) : Finset (Corner n) := by
  classical exact (pool (List.finRange n) root tr).toFinset

theorem mem_rem {n : ℕ} (tr : Tree n) (v : Corner n) :
    v ∈ remaining tr ↔ v ∈ pool (List.finRange n) root tr := by
  classical simp [remaining]

theorem free_root (n : ℕ) : free (root (n:=n)) (List.finRange n) := by
  simp [free,root]

theorem fresh_ready {n : ℕ} (B : Box n) (is : List (Fin n)) (f : Face n) : ready B is f .fresh := by
  cases is <;> trivial

theorem fresh_rem (n : ℕ) : remaining (Tree.fresh (n:=n)) = Finset.univ := by
  ext v
  rw [mem_rem]
  have ha (is : List (Fin n)) : alive is .fresh v := by cases is <;> trivial
  simp [pool,fits,root,ha]

theorem step_cost {n : ℕ} (B : Box n) (tr : Tree n) : (step B tr).2 ≤ 4*n+2 := by
  cases h : key B root tr <;> simp [step,h,work_count]

theorem invariants {n : ℕ} (B : Box n) (hl : ∀ i, B.lo i < B.hi i) (hd : (∑ i, B.direction i^2)=1)
    (j : ℕ) : ready B (List.finRange n) root (state B j) ∧
    (∀ v, v ∈ remaining (state B j) ↔ ∀ i < j, output B i ≠ some v) ∧
    (remaining (state B j)).card = 2^n-j := by
  classical
  induction j with
  | zero =>
    refine ⟨fresh_ready B _ _,?_,?_⟩
    · simp [state,fresh_rem]
    · simp [state,fresh_rem,Fintype.card_pi]
  | succ j ih =>
    obtain ⟨readyJ,hprev,hcard⟩ := ih
    have hopt := key_opt B hl hd readyJ
    cases hk : key B root (state B j) with
    | none =>
      rw [hk] at hopt
      have hempty : remaining (state B j) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro v hv
        exact hopt v ((mem_rem _ _).mp hv)
      have hnext : state B (j+1) = state B j := by simp [state,step,hk]
      rw [hnext]
      refine ⟨readyJ,?_,?_⟩
      · intro v
        rw [hprev]
        constructor
        · intro h i hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h'|rfl
          · exact h _ h'
          · simp [output,hk]
        · exact fun h i hi => h i (by omega)
      · rw [hempty,Finset.card_empty] at hcard ⊢
        omega
    | some v =>
      rw [hk] at hopt
      have hvrem := (mem_rem _ _).mpr hopt.1
      obtain ⟨hnew,hpool⟩ := remove_ok B hl hd v (List.finRange n) (free_root _) (List.nodup_finRange _) hopt.1.1 readyJ
      have hnext : state B (j+1) = (remove B v (List.finRange n) root (state B j)).1 := by
        simp [state,step,hk]
      have hdel : remaining (state B (j+1)) = (remaining (state B j)).erase v := by
        ext w
        rw [hnext,mem_rem,hpool,Finset.mem_erase,mem_rem]
        simp [and_comm]
      refine ⟨hnext ▸ hnew,?_,?_⟩
      · intro w
        rw [hdel,Finset.mem_erase,hprev]
        constructor
        · rintro ⟨hneq,h⟩ i hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h'|rfl
          · exact h i h'
          · simpa [output,hk] using hneq.symm
        · intro h
          have hne := h j (Nat.lt_succ_self j)
          exact ⟨by simpa [output,hk,ne_comm] using hne,fun i hi => h i (by omega)⟩
      · rw [hdel,Finset.card_erase_of_mem hvrem,hcard]
        omega

end RayProof

open OMA.S_mo_472428
namespace RayProof

theorem output_opt {n : ℕ} (B : Box n) (hl : ∀ i, B.lo i < B.hi i) (hd : (∑ i, B.direction i^2)=1)
    (j : ℕ) : optimal B (pool (List.finRange n) root (state B j)) (output B j) :=
  key_opt B hl hd (invariants B hl hd j).1

theorem output_none {n : ℕ} (B : Box n) (hl : ∀ i, B.lo i < B.hi i) (hd : (∑ i, B.direction i^2)=1)
    (j : ℕ) : output B j = none ↔ 2^n ≤ j := by
  obtain ⟨_,_,hc⟩ := invariants B hl hd j
  have ho := output_opt B hl hd j
  constructor
  · intro h
    rw [h] at ho
    have hempty : remaining (state B j) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      fun v hv => ho v ((mem_rem _ _).mp hv)
    rw [hempty,Finset.card_empty] at hc
    omega
  · intro h
    cases hk : output B j with
    | none => rfl
    | some v =>
      rw [hk] at ho
      have := Finset.card_pos.mpr ⟨v,(mem_rem _ _).mpr ho.1⟩
      omega

theorem once {n : ℕ} (B : Box n) (hl : ∀ i, B.lo i < B.hi i) (hd : (∑ i, B.direction i^2)=1)
    (v : Corner n) : ∃! j, output B j = some v := by
  have ex : ∃ j < 2^n, output B j = some v := by
    by_contra! h
    obtain ⟨_,hist,card⟩ := invariants B hl hd (2^n)
    have hm := (hist v).mpr h
    have hp := Finset.card_pos.mpr ⟨v,hm⟩
    omega
  obtain ⟨j,_,hj⟩ := ex
  refine ⟨j,hj,?_⟩
  intro i hi
  have prev (k : ℕ) (hk : output B k = some v) :
      ∀ t < k, output B t ≠ some v := by
    have h := output_opt B hl hd k
    rw [hk] at h
    exact ((invariants B hl hd k).2.1 v).mp ((mem_rem _ _).mpr h.1)
  rcases lt_trichotomy i j with lt|eq|gt
  · exact (prev j hj i lt hi).elim
  · exact eq
  · exact (prev i hi j gt hj).elim

theorem distance_order {n : ℕ} (B : Box n) (hl : ∀ i, B.lo i < B.hi i) (hd : (∑ i, B.direction i^2)=1)
    (j : ℕ) (v : Corner n) (hv : output B j = some v) :
    0 ≤ project B v ∧ ∀ w : Corner n, (∀ i < j, output B i ≠ some w) →
        ∀ t : ℝ, 0 ≤ t → atTime B v (project B v) ≤ atTime B w t := by
  refine ⟨le_max_left _ _,?_⟩
  intro w hw t ht
  have ho := output_opt B hl hd j
  rw [hv] at ho
  have rem := ((invariants B hl hd j).2.1 w).mpr hw
  exact (ho.2 w ((mem_rem _ _).mp rem)).trans (projection_min B hd w ht)

end RayProof

theorem OMA.solution : type_of% @OMA.S_mo_472428.main := by
  intro n B hl _ hd
  exact ⟨fun j => RayProof.step_cost B _, RayProof.once B hl hd,
    RayProof.output_none B hl hd, RayProof.distance_order B hl hd⟩
