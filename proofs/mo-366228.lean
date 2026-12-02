import OMAStatements.S_mo_366228
import Mathlib

open OMA.S_mo_366228
namespace SceneryProof
noncomputable section
def sign (s : Spin) (i : ℤ) : ℝ := if s i then 1 else -1
def chi (A : Sites) (s : Spin) : ℝ := ∏ i ∈ A, sign s i
def value (zs : List Term) (s : Spin) : ℝ := (zs.map (fun z => z.2 * chi z.1 s)).sum

theorem sign_sq (s : Spin) (d : ℤ) : sign s d * sign s d = 1 := by
  cases h : s d <;> simp [sign,h]
theorem chi_toggle (d : ℤ) (A : Sites) (s : Spin) :
    chi (toggle d A) s = sign s d * chi A s := by
  by_cases h : d ∈ A
  · have he : chi A s = sign s d * chi (A.erase d) s :=
      (Finset.mul_prod_erase A (sign s) h).symm
    rw [toggle,if_pos h,he,← mul_assoc,sign_sq,one_mul]
  · simp [toggle,h,chi,Finset.prod_insert]
theorem sign_flip (x : ℤ) (s : Spin) : sign (OMA.S_mo_366228.flip x s) x = - sign s x := by
  cases h : s x <;> simp [sign,OMA.S_mo_366228.flip,h]
theorem chi_flip (A : Sites) (s : Spin) (x : ℤ) :
    chi A (OMA.S_mo_366228.flip x s) = (if x ∈ A then -1 else 1) * chi A s := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [chi]
  | @insert y A hy ih =>
    by_cases h : y = x
    · subst y
      simp [chi,Finset.prod_insert,hy,sign_flip] at ih ⊢
      rw [ih] <;> simp
    · have hs : sign (OMA.S_mo_366228.flip x s) y = sign s y := by simp [sign,OMA.S_mo_366228.flip,Function.update_of_ne h]
      simp only [chi,Finset.prod_insert hy] at ih ⊢
      rw [hs,ih]
      simp [Finset.mem_insert,Ne.symm h] <;> ring
theorem chi_shift (A : Sites) (s : Spin) (d : ℤ) : chi A (shift d s) = chi (translate d A) s := by
  classical
  let f := fun (x : ℤ) => x+d
  let B := A.image f
  have hi : Function.Injective f := fun _ _ h => add_right_cancel h
  let g := fun (y : ℤ) => if y = 0 then (1:ℝ) else sign s y
  have hf (i : ℤ) : sign (shift d s) i = g (f i) := by
    by_cases h : i+d=0 <;> simp [g,f,sign,shift,h]
  have hp : chi A (shift d s) = ∏ j ∈ B, g j := by
    simp only [chi,hf,B,Finset.prod_image hi.injOn]
  rw [hp]
  have he : ∏ j ∈ B, g j = ∏ j ∈ B.erase 0, g j := by
    by_cases h : 0 ∈ B
    · simpa [g] using (Finset.mul_prod_erase B g h).symm
    · rw [Finset.erase_eq_of_notMem h]
  rw [he]
  exact Finset.prod_congr rfl (fun j hj => if_neg (Finset.mem_erase.mp hj).1)
theorem branch_value (d : ℤ) (z : Term) (s : Spin) :
    value (descend d z) s = (if s d then z.2 * chi z.1 (shift d s) else 0)/2 := by
  simp only [value,descend,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,chi_toggle,chi_shift]
  cases h : s d <;> simp [h,sign] <;> ring
theorem value_append (a b : List Term) (s : Spin) :
    value (a++b) s = value a s + value b s := by simp [value]
theorem arrivals_value (zs : List Term) (s : Spin) :
    value (zs.flatMap arrivals) s = land (value zs) s := by
  induction zs with
  | nil => simp [value,land]
  | cons z zs ih =>
    simp only [List.flatMap_cons,value_append,ih,arrivals,branch_value,land]
    simp only [value,List.map_cons,List.sum_cons]
    cases s 1 <;> cases s (-1) <;> simp <;> ring
end
end SceneryProof

open OMA.S_mo_366228
namespace SceneryProof
noncomputable section
theorem noise_zero (b : ℝ) (L : List ℤ) (s : Spin) : noise b L (fun _ => 0) s = 0 := by
  induction L generalizing s with
  | nil => rfl
  | cons x L ih => simp [noise,ih]
theorem noise_add (b : ℝ) (L : List ℤ) (f g : Spin → ℝ) (s : Spin) :
    noise b L (fun u => f u + g u) s = noise b L f s + noise b L g s := by
  induction L generalizing s with
  | nil => rfl
  | cons x L ih => simp only [noise,ih]; ring
theorem noise_scale (b c : ℝ) (L : List ℤ) (f : Spin → ℝ) (s : Spin) :
    noise b L (fun u => c*f u) s = c*noise b L f s := by
  induction L generalizing s with
  | nil => rfl
  | cons x L ih => simp only [noise,ih]; ring
theorem noise_chi (b : ℝ) (L : List ℤ) (A : Sites) (s : Spin) :
    noise b L (chi A) s = b^(L.filter (fun x => decide (x ∈ A))).length * chi A s := by
  induction L generalizing s with
  | nil => simp [noise]
  | cons x L ih =>
    simp only [noise,ih,chi_flip]
    by_cases h : x ∈ A <;> simp [h,pow_succ] <;> ring
theorem noise_chi_full (b : ℝ) (W A : Sites) (h : A ⊆ W) (s : Spin) :
    noise b W.toList (chi A) s = b^A.card * chi A s := by
  rw [noise_chi]
  let L := W.toList.filter (fun x => decide (x ∈ A))
  have hn : L.Nodup := W.nodup_toList.filter _
  have he : L.toFinset = A := by
    ext x
    simp [L]
    exact fun ha => h ha
  have hlen : L.length = A.card := by rw [← he,List.toFinset_card_of_nodup hn]
  rw [show (W.toList.filter (fun x => decide (x ∈ A))).length = A.card from hlen]
theorem noise_value (b : ℝ) (W : Sites) (zs : List Term) (h : ∀ z ∈ zs, z.1 ⊆ W) (s : Spin) :
    noise b W.toList (value zs) s =
    (zs.map (fun z => z.2 * (b^z.1.card * chi z.1 s))).sum := by
  induction zs with
  | nil => exact noise_zero _ _ _
  | cons z zs ih =>
    change noise b W.toList (fun u => z.2 * chi z.1 u + value zs u) s = _
    rw [noise_add,noise_scale,noise_chi_full _ _ _ (h _ (by simp)),ih (fun v hv => h v (by simp [hv]))]
    rfl
end
end SceneryProof

open OMA.S_mo_366228
namespace SceneryProof
noncomputable section
theorem step_support (n : ℕ) (d : ℤ) (hd : d=1 ∨ d = -1) (z : Term)
    (hz : z.1 ⊆ window n) (v : Term) (hv : v ∈ descend d z) :
    v.1 ⊆ window (n+1) := by
  have hdw : d ∈ window (n+1) := by
    rcases hd with rfl|rfl <;> simp [window] <;> omega
  have hB : translate d z.1 ⊆ window (n+1) := by
    intro x hx
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hylo,hyhi⟩ := Finset.mem_Icc.mp (Finset.mem_erase.mp (hz hy)).2
    apply Finset.mem_erase.mpr
    refine ⟨hne,Finset.mem_Icc.mpr ⟨?_,?_⟩⟩ <;> push_cast <;> omega
  simp only [descend,List.mem_cons,List.mem_nil_iff,or_false] at hv
  rcases hv with rfl|rfl
  · exact hB
  · change toggle d (translate d z.1) ⊆ _
    unfold toggle
    split
    · exact Finset.Subset.trans (Finset.erase_subset _ _) hB
    · exact Finset.insert_subset hdw hB
theorem arrivals_support (n : ℕ) (zs : List Term) (h : ∀ z ∈ zs, z.1 ⊆ window n)
    (v : Term) (hv : v ∈ zs.flatMap arrivals) : v.1 ⊆ window (n+1) := by
  obtain ⟨z,hz,hm⟩ := List.mem_flatMap.mp hv
  rcases List.mem_append.mp hm with h'|h'
  · exact step_support n _ (Or.inl rfl) z (h z hz) v h'
  · exact step_support n _ (Or.inr rfl) z (h z hz) v h'
theorem terms_support (l : ℝ) (n : ℕ) (v : Term) (hv : v ∈ terms l n) : v.1 ⊆ window n := by
  induction n generalizing v with
  | zero =>
    simp [terms] at hv
    rw [hv]
    exact Finset.empty_subset _
  | succ n ih =>
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv
    exact arrivals_support _ _ ih z hz
end
end SceneryProof

open MeasureTheory OMA.S_mo_366228
namespace SceneryProof
noncomputable section
def integrand (l : ℝ) (s : Spin) (z : Term) (t : ℝ) :=
  Real.exp (-(1+l+2*l*z.1.card)*t) * (z.2 * chi z.1 s)
theorem expand_integrand (l t : ℝ) (zs : List Term) (s : Spin) :
    Real.exp (-(1+l)*t) * (zs.map (fun z => z.2 *
      (Real.exp (-2*l*t)^z.1.card * chi z.1 s))).sum =
    (zs.map (fun z => integrand l s z t)).sum := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    simp only [List.map_cons,List.sum_cons,mul_add,ih,integrand]
    congr 1
    rw [← Real.exp_nat_mul]
    have h : -(1+l+2*l*z.1.card)*t = -(1+l)*t + (z.1.card:ℝ)*(-2*l*t) := by ring
    rw [h,Real.exp_add]
    ring
theorem integ_sum (l : ℝ) (hl : 0<l) (zs : List Term) (s : Spin) :
    IntegrableOn (fun t => (zs.map (fun z => integrand l s z t)).sum) (Set.Ioi 0) ∧
    (∫ t : ℝ in Set.Ioi 0, (zs.map (fun z => integrand l s z t)).sum) =
      value (zs.map (discount l)) s := by
  induction zs with
  | nil => simp [value]
  | cons z zs ih =>
    have hc : -(1+l+2*l*z.1.card) < 0 := neg_lt_zero.mpr (by positivity)
    have hi : IntegrableOn (integrand l s z) (Set.Ioi 0) := (integrableOn_exp_mul_Ioi hc 0).mul_const (z.2 * chi z.1 s)
    change IntegrableOn (fun t => integrand l s z t + _) _ ∧ _
    refine ⟨hi.add ih.1,?_⟩
    simp only [List.map_cons,List.sum_cons]
    rw [integral_add hi ih.1,ih.2]
    change (∫ t : ℝ in Set.Ioi 0, Real.exp (_*t) * (z.2 * chi z.1 s)) + _ = _
    rw [integral_mul_const,integral_exp_mul_Ioi hc]
    simp only [mul_zero,Real.exp_zero,div_neg,neg_div,neg_neg]
    simp [value,discount,div_eq_mul_inv] <;> ring
theorem residence_value (l : ℝ) (hl : 0<l) (n : ℕ) : residence l n = value (terms l n) := by
  induction n with
  | zero => funext s; simp [residence,terms,value,chi]
  | succ n ih =>
    funext s
    simp only [residence,ih]
    let zs := (terms l n).flatMap arrivals
    have he : land (value (terms l n)) = value zs := funext (fun u => (arrivals_value _ u).symm)
    rw [he]
    have h : ∀ z ∈ zs, z.1 ⊆ window (n+1) :=
      arrivals_support n _ (terms_support l n)
    change (∫ t : ℝ in Set.Ioi 0, Real.exp (-(1+l)*t) *
      noise (Real.exp (-2*l*t)) (window (n+1)).toList (value zs) s) = _
    simp_rw [noise_value _ _ _ h,expand_integrand]
    exact (integ_sum l hl zs s).2
theorem layer_coeff (l : ℝ) (hl : 0<l) (n : ℕ) : layer l n = coeff l n := by
  rw [layer,residence_value l hl,noise_value _ _ _ (terms_support l n)]
  unfold coeff
  congr 1
  apply List.map_congr_left
  intro z _
  by_cases hz : z.1 = ∅
  · simp [hz,chi]
  · have hc : z.1.card ≠ 0 := by simpa using hz
    simp [hz,zero_pow hc]
end
end SceneryProof

open OMA.S_mo_366228
namespace SceneryProof
noncomputable section
def mass (zs : List Term) : ℝ := (zs.map Prod.snd).sum
def positive (zs : List Term) := ∀ z ∈ zs, 0 ≤ z.2
theorem mass_arrivals (zs : List Term) : mass (zs.flatMap arrivals) = mass zs := by
  induction zs with
  | nil => simp [mass]
  | cons z zs ih =>
    simp only [List.flatMap_cons,mass,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    simp [arrivals,descend]
    ring
theorem pos_arrivals (zs : List Term) (h : positive zs) : positive (zs.flatMap arrivals) := by
  intro v hv
  obtain ⟨z,hz,hm⟩ := List.mem_flatMap.mp hv
  have hw := h z hz
  simp [arrivals,descend] at hm
  rcases hm with rfl|rfl|rfl|rfl <;> exact div_nonneg hw (by norm_num)
theorem pos_terms (l : ℝ) (hl : 0<l) (n : ℕ) : positive (terms l n) := by
  induction n with
  | zero =>
    intro v hv; simp [terms] at hv; rw [hv]; change 0 ≤ (1+l)⁻¹; positivity
  | succ n ih =>
    intro v hv
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv
    have hw := pos_arrivals _ ih z hz
    exact div_nonneg hw (by positivity)
theorem discount_mass (l : ℝ) (hl : 0<l) (zs : List Term) (h : positive zs) :
    mass (zs.map (discount l)) ≤ (1/(1+l))*mass zs := by
  induction zs with
  | nil => simp [mass]
  | cons z zs ih =>
    have hw := h z (by simp)
    have hr := ih (fun v hv => h v (by simp [hv]))
    change z.2/(1+l+2*l*z.1.card) + mass (zs.map (discount l)) ≤ _ * (z.2 + mass zs)
    rw [mul_add]
    apply add_le_add _ hr
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left hw (by positivity) (le_add_of_nonneg_right (by positivity))
theorem mass_step (l : ℝ) (hl : 0<l) (n : ℕ) :
    mass (terms l (n+1)) ≤ (1/(1+l))*mass (terms l n) := by
  simpa [terms,mass_arrivals] using discount_mass l hl _ (pos_arrivals _ (pos_terms l hl n))
theorem mass_after (l : ℝ) (hl : 0<l) (n k : ℕ) :
    mass (terms l (n+k)) ≤ (1/(1+l))^k * mass (terms l n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ ≤ (1/(1+l))*mass (terms l (n+k)) := mass_step _ hl _
      _ ≤ _ := by
        rw [pow_succ]; nlinarith [mul_le_mul_of_nonneg_left ih (show 0≤1/(1+l) by positivity)]
theorem mass_bound (l : ℝ) (hl : 0<l) (n : ℕ) :
    mass (terms l n) ≤ (1/(1+l))^n * (1/(1+l)) := by
  simpa [terms,mass] using mass_after l hl 0 n
theorem choose_mass (zs : List Term) (h : positive zs) :
    0 ≤ (zs.map (fun z => if z.1=∅ then z.2 else 0)).sum ∧
    (zs.map (fun z => if z.1=∅ then z.2 else 0)).sum ≤ mass zs := by
  induction zs with
  | nil => simp [mass]
  | cons z zs ih =>
    have hw := h z (by simp)
    obtain ⟨ha,hb⟩ := ih (fun v hv => h v (by simp [hv]))
    simp only [List.map_cons,List.sum_cons]
    change 0 ≤ _ + _ ∧ _ + _ ≤ z.2 + mass zs
    split_ifs <;> constructor <;> linarith
end
end SceneryProof

open OMA.S_mo_366228
namespace SceneryProof
noncomputable section
theorem series_result (l : ℝ) (hl : 0<l) :
    HasSum (coeff l) (meanTime l) ∧ ∀ N,
      0 ≤ meanTime l - approx l N ∧
      meanTime l - approx l N ≤ (1/(1+l))^N/l ∧
      meanTime l - approx l N ≤ mass (terms l N)/(1-1/(1+l)) := by
  let q := 1/(1+l)
  have hq : 0 < q := by dsimp [q]; positivity
  have h1 : q < 1 := by dsimp [q]; exact (div_lt_one (by positivity)).mpr (by linarith)
  have geom := summable_geometric_of_lt_one hq.le h1
  have pos (n : ℕ) : 0 ≤ coeff l n := (choose_mass _ (pos_terms l hl n)).1
  have bound (n : ℕ) : coeff l n ≤ mass (terms l n) := (choose_mass _ (pos_terms l hl n)).2
  have sum : Summable (coeff l) :=
    .of_nonneg_of_le pos (fun n => (bound n).trans (mass_bound l hl n)) (geom.mul_right q)
  have eqm : meanTime l = ∑' n, coeff l n := by simp only [meanTime,layer_coeff l hl]
  rw [eqm]
  refine ⟨sum.hasSum,?_⟩
  intro N
  have splitting := sum.sum_add_tsum_nat_add N
  have diff : (∑' n, coeff l n) - approx l N = ∑' k, coeff l (k+N) := by
    unfold approx; linarith
  rw [diff]
  have bm (k : ℕ) : coeff l (k+N) ≤ q^k * mass (terms l N) :=
    (bound _).trans (by simpa [q,Nat.add_comm] using mass_after l hl N k)
  have right := geom.mul_right (mass (terms l N))
  have tail := Summable.of_nonneg_of_le (fun k => pos (k+N)) bm right
  have sharp : (∑' k, coeff l (k+N)) ≤ mass (terms l N)/(1-q) := by
    calc
      _ ≤ ∑' k, q^k * mass (terms l N) := tail.tsum_le_tsum bm right
      _ = _ := by rw [tsum_mul_right,tsum_geometric_of_lt_one hq.le h1]; ring
  refine ⟨tsum_nonneg (fun k => pos (k+N)),sharp.trans ?_,sharp⟩
  calc
    mass (terms l N)/(1-q) ≤ (q^N*q)/(1-q) :=
      div_le_div_of_nonneg_right (mass_bound l hl N) (by linarith)
    _ = _ := by dsimp [q]; field_simp [hl.ne',show 1+l ≠ 0 by positivity] <;> ring <;> simp [hl.ne']
end
end SceneryProof
theorem OMA.solution : type_of% @OMA.S_mo_366228.main := by
  intro l hl
  exact ⟨SceneryProof.layer_coeff l hl, SceneryProof.series_result l hl⟩
