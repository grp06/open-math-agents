import OMAStatements.S_mo_221066
import Mathlib

open Finset OMA.S_mo_221066
namespace GedProof
theorem edge_trans {n : ℕ} (a b : Equiv.Perm (Fin n)) (e : Edge n) :
    edgePerm (a.trans b) e = edgePerm b (edgePerm a e) := by
  apply Subtype.ext
  change _ = Finset.map _ (Finset.map _ e.val)
  rw [Finset.map_map]; rfl
theorem edit_le {n : ℕ} (L : Labels n) (g h : Graph n) :
    edit g h ≤ ham (can L g) (can L h) := by
  let a := L g
  let b := L h
  let σ := a.symm.trans b
  have hh : ham g (relabel σ h) = ham (can L g) (can L h) := by
    unfold ham
    rw [← Equiv.sum_comp (edgePerm a) (fun e => if g e = relabel σ h e then (0:ℝ) else 1)]
    apply sum_congr rfl; intro i _
    have hh : edgePerm a.symm (edgePerm a i) = i := (edgePerm a).left_inv i
    have he : edgePerm σ (edgePerm a i) = edgePerm b i := by rw [edge_trans,hh]
    exact congrArg (fun j : Edge n => if g (edgePerm a i) = h j then (0:ℝ) else 1) he
  rw [←hh]
  exact inf'_le _ (mem_univ σ)
theorem e_sum {n : ℕ} {ι : Type*} [Fintype ι] (P : Graph n → ℝ)
    (f : ι → Graph n → ℝ) :
    expectation P (fun g => ∑ i, f i g) = ∑ i, expectation P (f i) := by
  unfold expectation; simp_rw [mul_sum]; rw [sum_comm]
theorem e_mul {n : ℕ} (P : Graph n → ℝ) (f : Graph n → ℝ) (a : ℝ) :
    expectation P (fun g => a*f g) = a * expectation P f := by
  unfold expectation; rw [mul_sum]; apply sum_congr rfl; intros; ring
theorem e_add {n : ℕ} (P : Graph n → ℝ) (f h : Graph n → ℝ) :
    expectation P (fun g => f g + h g) = expectation P f + expectation P h := by
  unfold expectation; simp [mul_add,sum_add_distrib]
theorem e_const {n : ℕ} (P : Graph n → ℝ) (hP : ∑ g, P g = 1) (a : ℝ) :
    expectation P (fun _ => a) = a := by unfold expectation; rw [←sum_mul,hP,one_mul]
theorem monotone_mean {n : ℕ} {P : Graph n → ℝ} (hp : ∀ g, 0 ≤ P g)
    {f h : Graph n → Graph n → ℝ} (hh : ∀ g k, f g k ≤ h g k) :
    pairMean P f ≤ pairMean P h :=
  sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hh g k) (hp k)) (hp g)
theorem gap_pos {n : ℕ} (L : Labels n) {P : Graph n → ℝ} (hp : ∀ g, 0 ≤ P g) : 0 ≤ gap P L := by
  exact sub_nonneg.mpr (monotone_mean hp (edit_le L))
end GedProof

open Finset OMA.S_mo_221066
namespace GedProof
theorem product_law {n : ℕ} (p : ℝ) (F : Edge n → Bool → ℝ) :
    expectation (er n p) (fun g => ∏ e, F e (g e)) =
    ∏ e, ∑ b, bit p b * F e b := by
  unfold expectation er
  simp_rw [←prod_mul_distrib]
  exact (Fintype.prod_sum (fun (e : Edge n) (b : Bool) => bit p b * F e b)).symm
theorem er_one (n : ℕ) (p : ℝ) : ∑ g, er n p g = 1 := by
  simpa [expectation,Fintype.sum_bool,bit] using product_law (n:=n) p (fun _ _ => 1)
theorem er_pos {n : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (g : Graph n) : 0 ≤ er n p g := by
  apply prod_nonneg; intro e _; cases g e <;> simp [bit,hp.1,sub_nonneg.mpr hp.2]
theorem er_relabel {n : ℕ} (p : ℝ) (σ : Equiv.Perm (Fin n)) (g : Graph n) :
    er n p (relabel σ g) = er n p g := Equiv.prod_comp (edgePerm σ) (fun e => bit p (g e))
private def graphPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Graph n) :=
  (edgePerm σ).symm.arrowCongr (Equiv.refl Bool)
theorem mean_relabel {n : ℕ} (p : ℝ) (σ : Equiv.Perm (Fin n)) (f : Graph n → ℝ) :
    expectation (er n p) (fun h => f (relabel σ h)) = expectation (er n p) f := by
  unfold expectation
  calc _ = ∑ g, er n p (relabel σ g)*f (relabel σ g) := by simp [er_relabel]
       _ = _ := Equiv.sum_comp (graphPerm σ) (fun g => er n p g*f g)
theorem marginal {n : ℕ} (p : ℝ) (i : Edge n) :
    expectation (er n p) (fun g => if g i then 1 else 0) = p := by
  classical
  let F (e : Edge n) (b : Bool) : ℝ := if e=i then (if b then 1 else 0) else 1
  have prodG (g : Graph n) : (∏ e, F e (g e)) = (if g i then 1 else 0) := by
    rw [prod_eq_single i] <;> simp_all [F]
  have prodB : (∏ e, ∑ b, bit p b * F e b) = p := by
    rw [prod_eq_single i]
    · simp [F,bit]
    · intro b _ hb; simp [F,hb,bit]
    · simp
  simpa only [prodG,prodB] using product_law p F
end GedProof

open Finset OMA.S_mo_221066
namespace GedProof
private def indicator (b : Bool) : ℝ := if b then 1 else 0
private theorem mismatch_bit (a b : Bool) : (if a=b then 0 else 1 : ℝ) =
    indicator a + indicator b - 2*indicator a*indicator b := by cases a <;> cases b <;> norm_num [indicator]
private theorem pe_sum {n : ℕ} {ι : Type*} [Fintype ι] (P : Graph n → ℝ)
    (f : ι → Graph n → Graph n → ℝ) :
    pairMean P (fun a b => ∑ i, f i a b) = ∑ i, pairMean P (f i) := by
  unfold pairMean
  simp_rw [e_sum]
private theorem kernel {n : ℕ} (P : Graph n → ℝ) (hP : ∑ g, P g = 1) (f : Graph n → Bool) :
    pairMean P (fun a b => if f a = f b then 0 else 1) =
    2 * expectation P (fun a => indicator (f a)) * (1-expectation P (fun a => indicator (f a))) := by
  let u (a : Graph n) := indicator (f a)
  let t := expectation P u
  have inner (a : Graph n) : expectation P (fun b => if f a = f b then 0 else 1) =
      u a + t - 2*u a*t := by
    simp_rw [mismatch_bit]
    change (∑ b, P b*(u a + u b - 2*u a*u b)) = _
    simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
    rw [←sum_mul,hP,one_mul]
    change _ + t - _ = _
    congr 1
    simpa only [t,expectation,mul_sum] using
      (sum_congr (s₁:=univ) rfl (fun b _ => show P b*(2*u a*u b) = 2*u a*(P b*u b) by ring))
  unfold pairMean
  simp_rw [inner]
  change (∑ a, P a*(u a+t-2*u a*t)) = 2*t*(1-t)
  have hterm (a : Graph n) : P a*(u a+t-2*u a*t) = P a*u a + P a*t - (2*t)*(P a*u a) := by ring
  simp_rw [hterm]; rw [sum_sub_distrib,sum_add_distrib,←sum_mul,←mul_sum,hP,one_mul]
  change t+t-2*t*t=2*t*(1-t)
  ring

theorem canon_identity {n : ℕ} (L : Labels n) (P : Graph n → ℝ) (hP : ∑ g, P g = 1) :
    matrixMean P L = ∑ i, 2 * edgeMass P L i * (1-edgeMass P L i) := by
  unfold matrixMean ham; rw [pe_sum]
  apply sum_congr rfl; intro i _
  exact kernel P hP (fun g => can L g i)
theorem mass_sum {n : ℕ} (L : Labels n) (p : ℝ) :
    ∑ i, edgeMass (er n p) L i = (edgeCount n : ℝ) * p := by
  unfold edgeMass; rw [←e_sum]
  have e (g : Graph n) : (∑ i, if can L g i then (1:ℝ) else 0) = ∑ i, if g i then 1 else 0 :=
    Equiv.sum_comp (edgePerm (L g)) (fun i => if g i then (1:ℝ) else 0)
  simp_rw [e]; rw [e_sum]
  simp only [marginal,sum_const,card_univ,nsmul_eq_mul,edgeCount]

theorem canon_bias {n : ℕ} (L : Labels n) (p : ℝ) :
    matrixMean (er n p) L + bias p L = (edgeCount n:ℝ)*mismatch p := by
  rw [canon_identity _ _ (er_one _ _)]
  unfold bias; rw [mul_sum,←sum_add_distrib]
  have he (i : Edge n) : 2 * edgeMass (er n p) L i * (1-edgeMass (er n p) L i) +
      2*(edgeMass (er n p) L i-p)^2 = (2-4*p)*edgeMass (er n p) L i + 2*p^2 := by ring
  simp_rw [he]; rw [sum_add_distrib,←mul_sum,mass_sum]
  simp only [sum_const,card_univ,nsmul_eq_mul,edgeCount,mismatch]; ring
end GedProof

open Finset OMA.S_mo_221066
namespace GedProof
private noncomputable def term (t : ℝ) (a b : Bool) := if a=b then (1:ℝ) else Real.exp (-t)
private theorem exp_ham {n : ℕ} (t : ℝ) (g h : Graph n) :
    Real.exp (-t*ham g h) = ∏ e, term t (g e) (h e) := by
  unfold ham; rw [mul_sum,Real.exp_sum]
  apply prod_congr rfl; intro e _
  by_cases hh : g e=h e <;> simp [term,hh]
theorem law_fixed {n : ℕ} (p t : ℝ) (σ : Equiv.Perm (Fin n)) :
    pairMean (er n p) (fun g h => Real.exp (-t * ham g (relabel σ h))) =
    (1-mismatch p + mismatch p * Real.exp (-t))^(edgeCount n) := by
  unfold pairMean
  have rel (g : Graph n) : expectation (er n p) (fun h => Real.exp (-t*ham g (relabel σ h))) =
      expectation (er n p) (fun h => Real.exp (-t*ham g h)) :=
    mean_relabel p σ (fun h => Real.exp (-t*ham g h))
  simp_rw [rel,exp_ham]
  have ih (g : Graph n) : expectation (er n p) (fun h => ∏ e, term t (g e) (h e)) =
      ∏ e, ∑ b, bit p b * term t (g e) b := product_law p _
  simp_rw [ih]
  rw [product_law p (fun _ a => ∑ b, bit p b * term t a b)]
  have scalar : (∑ a, bit p a * ∑ b, bit p b * term t a b) = 1-mismatch p + mismatch p*Real.exp (-t) := by
    simp [term,bit,mismatch]; ring
  simp only [scalar,prod_const,card_univ,edgeCount]
end GedProof

open Finset OMA.S_mo_221066
namespace GedProof
private theorem jensen {n : ℕ} {P : Graph n → ℝ} (hp : ∀ g, 0 ≤ P g) (hP : ∑ g, P g = 1) (F : Graph n → ℝ) :
    Real.exp (expectation P F) ≤ expectation P (fun g => Real.exp (F g)) := by
  simpa [expectation] using (convexOn_exp.map_sum_le (w:=P) (p:=F) (t:=univ)
    (fun i _ => hp i) hP (fun _ _ => Set.mem_univ _))
private theorem pair_jensen {n : ℕ} {P : Graph n → ℝ} (hp : ∀ g, 0 ≤ P g) (hP : ∑ g, P g = 1)
    (f : Graph n → Graph n → ℝ) :
    Real.exp (pairMean P f) ≤ pairMean P (fun g h => Real.exp (f g h)) :=
  (jensen hp hP _).trans (sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (jensen hp hP (f g)) (hp g))
private theorem p_mul {n : ℕ} (P : Graph n → ℝ) (a : ℝ) (f : Graph n → Graph n → ℝ) :
    pairMean P (fun g h => a*f g h) = a*pairMean P f := by
  unfold pairMean; simp_rw [e_mul]
private theorem p_sum {n : ℕ} {ι : Type*} [Fintype ι] (P : Graph n → ℝ) (f : ι → Graph n → Graph n → ℝ) :
    pairMean P (fun g h => ∑ i, f i g h) = ∑ i, pairMean P (f i) := by
  unfold pairMean; simp_rw [e_sum]

theorem mgf_bound (n : ℕ) (p t : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    Real.exp (-t * pairMean (er n p) edit) ≤
      (n.factorial:ℝ) * (1-mismatch p + mismatch p*Real.exp (-t))^(edgeCount n) := by
  let P := er n p
  have major (g h : Graph n) : Real.exp (-t*edit g h) ≤
      ∑ σ : Equiv.Perm (Fin n), Real.exp (-t * ham g (relabel σ h)) := by
    obtain ⟨σ,_,he⟩ := exists_mem_eq_inf' univ_nonempty (fun σ : Equiv.Perm (Fin n) => ham g (relabel σ h))
    change edit g h = _ at he
    rw [he]; exact single_le_sum (f:=fun σ => Real.exp (-t*ham g (relabel σ h))) (fun i _ => (Real.exp_pos _).le) (mem_univ σ)
  have j := pair_jensen (P:=P) (er_pos hp) (er_one n p) (fun g h => -t*edit g h)
  rw [p_mul] at j
  refine j.trans ((monotone_mean (er_pos hp) major).trans_eq ?_)
  rw [p_sum]; simp only [law_fixed,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]

theorem exp_taylor (t : ℝ) (ht : 0 ≤ t) : Real.exp (-t) ≤ 1-t+t^2/2 := by
  have h := Real.sum_le_exp_of_nonneg ht 3
  norm_num [sum_range_succ,Nat.factorial] at h
  have hnon : 0 ≤ 1-t+t^2/2 := by nlinarith [sq_nonneg (t-1)]
  rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have hmul := mul_le_mul_of_nonneg_right h hnon
  nlinarith [sq_nonneg (t^2)]
end GedProof

open Finset OMA.S_mo_221066
namespace GedProof
theorem r_bounds {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) : 0 ≤ mismatch p ∧ mismatch p ≤ 1 := by
  unfold mismatch; constructor
  · exact mul_nonneg (mul_nonneg (by norm_num) hp.1) (sub_nonneg.mpr hp.2)
  · nlinarith [sq_nonneg (2*p-1)]
theorem log_bound (n : ℕ) (p t : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) (ht : 0 < t) :
    (edgeCount n:ℝ)*mismatch p - pairMean (er n p) edit ≤
      Real.log (n.factorial:ℝ)/t + (edgeCount n:ℝ)*mismatch p*t/2 := by
  let r := mismatch p
  let M := edgeCount n
  let z := 1-r + r*Real.exp (-t)
  let u := r*(-t+t^2/2)
  obtain ⟨hr0,hr1⟩ := r_bounds hp
  have hz : 0 ≤ z := add_nonneg (sub_nonneg.mpr hr1) (mul_nonneg hr0 (Real.exp_pos _).le)
  have hzu : z ≤ Real.exp u := by
    refine le_trans ?_ (Real.add_one_le_exp u)
    dsimp [z,u,r]
    nlinarith [mul_le_mul_of_nonneg_left (exp_taylor t ht.le) hr0]
  have hK : 0 < (n.factorial:ℝ) := by positivity
  have H := mgf_bound n p t hp
  have hpwr := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hzu M) hK.le
  have hfinal : Real.exp (-t*pairMean (er n p) edit) ≤ Real.exp (Real.log (n.factorial:ℝ)+(M:ℝ)*u) := by
    rw [Real.exp_add,Real.exp_log hK,Real.exp_nat_mul]
    exact H.trans hpwr
  have h := Real.exp_le_exp.mp hfinal
  dsimp [M,u,r] at h
  calc _ ≤ (Real.log (n.factorial:ℝ) + (edgeCount n:ℝ)*mismatch p*t^2/2)/t :=
         (le_div_iff₀ ht).2 (by nlinarith only [h])
       _ = _ := by field_simp
end GedProof

open Finset OMA.S_mo_221066
namespace GedProof
private theorem optimize (A B x : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ t : ℝ, 0 < t → x ≤ A/t+B*t/2) : x ≤ Real.sqrt (2*A*B) := by
  by_cases hx : 0 < x
  · by_cases hb : 0 < B
    · let t := x/B
      have ht : 0 < t := div_pos hx hb
      have he : t*B=x := div_mul_cancel₀ _ hb.ne'
      have hq := mul_le_mul_of_nonneg_right (h t ht) ht.le
      rw [add_mul,div_mul_cancel₀ _ ht.ne'] at hq
      have hm := mul_le_mul_of_nonneg_right hq hb.le
      apply (Real.le_sqrt hx.le (by positivity)).2
      linear_combination 2*hm + (B*t-x)*he
    · have hz : B=0 := le_antisymm (le_of_not_gt hb) hB
      subst B
      let t := (A+1)/x
      have ht : 0 < t := div_pos (by linarith) hx
      have hq := h t ht
      simp only [zero_mul,zero_div,add_zero] at hq
      have hle := (le_div_iff₀ ht).1 hq
      have hc : t*x=A+1 := div_mul_cancel₀ _ hx.ne'
      linarith
  · exact (le_of_not_gt hx).trans (Real.sqrt_nonneg _)
theorem final_gap {n : ℕ} (L : Labels n) (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ gap (er n p) L ∧
    gap (er n p) L + bias p L ≤
      Real.sqrt (2*Real.log (n.factorial:ℝ)*(edgeCount n:ℝ)*mismatch p) := by
  refine ⟨gap_pos L (er_pos hp),?_⟩
  have hM : 0 ≤ (edgeCount n:ℝ)*mismatch p := mul_nonneg (Nat.cast_nonneg _) (r_bounds hp).1
  have hlog : 0 ≤ Real.log (n.factorial:ℝ) := Real.log_nonneg (by exact_mod_cast Nat.factorial_pos n)
  have h := optimize (Real.log (n.factorial:ℝ)) _ _ hlog hM (fun t ht => log_bound n p t hp ht)
  have hc := canon_bias L p
  rw [gap,show matrixMean (er n p) L - pairMean (er n p) edit + bias p L =
      matrixMean (er n p) L + bias p L - pairMean (er n p) edit by ring,hc]
  convert h using 2 <;> ring
end GedProof

open Finset OMA.S_mo_221066
namespace GedProof
def e4 (a b : Fin 4) (hab : a ≠ b) : Edge 4 := ⟨{a,b},by simp [hab]⟩
def six : Fin 6 → Edge 4 := ![e4 0 1 (by decide), e4 0 2 (by decide), e4 0 3 (by decide),
    e4 1 2 (by decide), e4 1 3 (by decide), e4 2 3 (by decide)]
theorem six_bij : Function.Bijective six := by
  constructor
  · exact of_decide_eq_true rfl
  · exact of_decide_eq_true rfl
def pack (g : Graph 4) : ℕ := ∑ j : Fin 6, if g (six j) then 2^j.val else 0
def fromBits (m : ℕ) : Graph 4 := fun e => decide (∃ j : Fin 6, six j=e ∧ m.testBit j.val)
def distBits (a b : ℕ) := ∑ j : Fin 6, if a.testBit j.val = b.testBit j.val then 0 else 1
private theorem bit_pack (g : Graph 4) (j : Fin 6) : (pack g).testBit j.val = g (six j) := by
  let f (u : Fin 6 → Bool) := ∑ k : Fin 6, if u k then 2^k.val else 0
  have all : ∀ (u : Fin 6 → Bool) (i : Fin 6), (f u).testBit i.val = u i := by decide +revert
  exact all (fun k => g (six k)) j
theorem pack_dist (g h : Graph 4) : ham g h = (distBits (pack g) (pack h):ℝ) := by
  classical
  let E := Equiv.ofBijective _ six_bij
  unfold ham distBits; push_cast
  rw [← Equiv.sum_comp E (fun e => if g e=h e then (0:ℝ) else 1)]
  apply sum_congr rfl; intro i _
  simp only [bit_pack]; change (if g (six i) = h (six i) then (0:ℝ) else 1) = _
  split_ifs <;> rfl
end GedProof

open Finset OMA.S_mo_221066
namespace GedProof
private def repa : Fin 6 → ℕ := ![1,2,4,8,16,32]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem choicesa : ∀ σ : Equiv.Perm (Fin 4), ∃ j, pack (relabel σ (fromBits 1)) = repa j := by decide
private def repb : Fin 3 → ℕ := ![12,18,33]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem choicesb : ∀ σ : Equiv.Perm (Fin 4), ∃ j, pack (relabel σ (fromBits 12)) = repb j := by decide
private def repc : Fin 4 → ℕ := ![7,25,42,52]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem choicesc : ∀ σ : Equiv.Perm (Fin 4), ∃ j, pack (relabel σ (fromBits 7)) = repc j := by decide
private def repd : Fin 4 → ℕ := ![11,21,38,56]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem choicesd : ∀ σ : Equiv.Perm (Fin 4), ∃ j, pack (relabel σ (fromBits 11)) = repd j := by decide
private def repe : Fin 12 → ℕ := ![15,23,27,29,39,43,46,53,54,57,58,60]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem choicese : ∀ σ : Equiv.Perm (Fin 4), ∃ j, pack (relabel σ (fromBits 15)) = repe j := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem edab : edit (fromBits 1) (fromBits 12) ≤ 1 := by
  have ex : ∃ σ : Equiv.Perm (Fin 4), distBits (pack (fromBits 1)) (pack (relabel σ (fromBits 12))) ≤ 1 := by decide
  obtain ⟨σ,hs⟩ := ex
  have he : edit (fromBits 1) (fromBits 12) ≤ ham (fromBits 1) (relabel σ (fromBits 12)) := inf'_le _ (mem_univ σ)
  rw [pack_dist] at he
  exact he.trans (by exact_mod_cast hs)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem edac : edit (fromBits 1) (fromBits 7) ≤ 2 := by
  have ex : ∃ σ : Equiv.Perm (Fin 4), distBits (pack (fromBits 1)) (pack (relabel σ (fromBits 7))) ≤ 2 := by decide
  obtain ⟨σ,hs⟩ := ex
  have he : edit (fromBits 1) (fromBits 7) ≤ ham (fromBits 1) (relabel σ (fromBits 7)) := inf'_le _ (mem_univ σ)
  rw [pack_dist] at he
  exact he.trans (by exact_mod_cast hs)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem edad : edit (fromBits 1) (fromBits 11) ≤ 2 := by
  have ex : ∃ σ : Equiv.Perm (Fin 4), distBits (pack (fromBits 1)) (pack (relabel σ (fromBits 11))) ≤ 2 := by decide
  obtain ⟨σ,hs⟩ := ex
  have he : edit (fromBits 1) (fromBits 11) ≤ ham (fromBits 1) (relabel σ (fromBits 11)) := inf'_le _ (mem_univ σ)
  rw [pack_dist] at he
  exact he.trans (by exact_mod_cast hs)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem edbe : edit (fromBits 12) (fromBits 15) ≤ 2 := by
  have ex : ∃ σ : Equiv.Perm (Fin 4), distBits (pack (fromBits 12)) (pack (relabel σ (fromBits 15))) ≤ 2 := by decide
  obtain ⟨σ,hs⟩ := ex
  have he : edit (fromBits 12) (fromBits 15) ≤ ham (fromBits 12) (relabel σ (fromBits 15)) := inf'_le _ (mem_univ σ)
  rw [pack_dist] at he
  exact he.trans (by exact_mod_cast hs)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem edce : edit (fromBits 7) (fromBits 15) ≤ 1 := by
  have ex : ∃ σ : Equiv.Perm (Fin 4), distBits (pack (fromBits 7)) (pack (relabel σ (fromBits 15))) ≤ 1 := by decide
  obtain ⟨σ,hs⟩ := ex
  have he : edit (fromBits 7) (fromBits 15) ≤ ham (fromBits 7) (relabel σ (fromBits 15)) := inf'_le _ (mem_univ σ)
  rw [pack_dist] at he
  exact he.trans (by exact_mod_cast hs)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem edde : edit (fromBits 11) (fromBits 15) ≤ 1 := by
  have ex : ∃ σ : Equiv.Perm (Fin 4), distBits (pack (fromBits 11)) (pack (relabel σ (fromBits 15))) ≤ 1 := by decide
  obtain ⟨σ,hs⟩ := ex
  have he : edit (fromBits 11) (fromBits 15) ≤ ham (fromBits 11) (relabel σ (fromBits 15)) := inf'_le _ (mem_univ σ)
  rw [pack_dist] at he
  exact he.trans (by exact_mod_cast hs)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem no_section : ∀ (a : Fin 6) (b : Fin 3) (c : Fin 4) (d : Fin 4) (e : Fin 12),
    3 ≤ distBits (repa a) (repb b) ∨
    4 ≤ distBits (repa a) (repc c) ∨
    4 ≤ distBits (repa a) (repd d) ∨
    4 ≤ distBits (repb b) (repe e) ∨
    3 ≤ distBits (repc c) (repe e) ∨
    3 ≤ distBits (repd d) (repe e) := by decide
theorem obstruction (L : Labels 4) :
    ∃ g h : Graph 4, edit g h + 2 ≤ ham (can L g) (can L h) := by
  obtain ⟨a,ha⟩ := choicesa (L (fromBits 1))
  obtain ⟨b,hb⟩ := choicesb (L (fromBits 12))
  obtain ⟨c,hc⟩ := choicesc (L (fromBits 7))
  obtain ⟨d,hd⟩ := choicesd (L (fromBits 11))
  obtain ⟨e,he⟩ := choicese (L (fromBits 15))
  rcases no_section a b c d e with H | H | H | H | H | H
  · refine ⟨fromBits 1,fromBits 12,?_⟩
    rw [pack_dist]; change _ ≤ (distBits (pack (relabel (L _) _)) (pack (relabel (L _) _)) : ℝ)
    rw [ha,hb]; have hle : (3:ℝ) ≤ distBits (repa a) (repb b) := by exact_mod_cast H
    linarith only [edab,hle]
  · refine ⟨fromBits 1,fromBits 7,?_⟩
    rw [pack_dist]; change _ ≤ (distBits (pack (relabel (L _) _)) (pack (relabel (L _) _)) : ℝ)
    rw [ha,hc]; have hle : (4:ℝ) ≤ distBits (repa a) (repc c) := by exact_mod_cast H
    linarith only [edac,hle]
  · refine ⟨fromBits 1,fromBits 11,?_⟩
    rw [pack_dist]; change _ ≤ (distBits (pack (relabel (L _) _)) (pack (relabel (L _) _)) : ℝ)
    rw [ha,hd]; have hle : (4:ℝ) ≤ distBits (repa a) (repd d) := by exact_mod_cast H
    linarith only [edad,hle]
  · refine ⟨fromBits 12,fromBits 15,?_⟩
    rw [pack_dist]; change _ ≤ (distBits (pack (relabel (L _) _)) (pack (relabel (L _) _)) : ℝ)
    rw [hb,he]; have hle : (4:ℝ) ≤ distBits (repb b) (repe e) := by exact_mod_cast H
    linarith only [edbe,hle]
  · refine ⟨fromBits 7,fromBits 15,?_⟩
    rw [pack_dist]; change _ ≤ (distBits (pack (relabel (L _) _)) (pack (relabel (L _) _)) : ℝ)
    rw [hc,he]; have hle : (3:ℝ) ≤ distBits (repc c) (repe e) := by exact_mod_cast H
    linarith only [edce,hle]
  · refine ⟨fromBits 11,fromBits 15,?_⟩
    rw [pack_dist]; change _ ≤ (distBits (pack (relabel (L _) _)) (pack (relabel (L _) _)) : ℝ)
    rw [hd,he]; have hle : (3:ℝ) ≤ distBits (repd d) (repe e) := by exact_mod_cast H
    linarith only [edde,hle]
end GedProof

open Finset OMA.S_mo_221066
namespace GedProof
private theorem swap_dist {n : ℕ} (g h : Graph n) (σ : Equiv.Perm (Fin n)) :
    ham h (relabel σ.symm g) = ham g (relabel σ h) := by
  unfold ham
  rw [←Equiv.sum_comp (edgePerm σ) (fun i => if h i = relabel σ.symm g i then (0:ℝ) else 1)]
  apply sum_congr rfl; intro i _
  have he : edgePerm σ.symm (edgePerm σ i) = i := (edgePerm σ).left_inv i
  calc (if h (edgePerm σ i)=relabel σ.symm g (edgePerm σ i) then (0:ℝ) else 1) =
      (if h (edgePerm σ i)=g i then 0 else 1) :=
        congrArg (fun k => if h (edgePerm σ i)=g k then (0:ℝ) else 1) he
       _ = _ := by unfold relabel; cases g i <;> cases h (edgePerm σ i) <;> rfl
private theorem edit_swap {n : ℕ} (g h : Graph n) : edit h g = edit g h := by
  have le (g h : Graph n) : edit h g ≤ edit g h := by
    obtain ⟨σ,_,he⟩ := exists_mem_eq_inf' univ_nonempty (fun σ : Equiv.Perm (Fin n) => ham g (relabel σ h))
    change edit g h = _ at he
    rw [he,←swap_dist]
    exact inf'_le _ (mem_univ σ.symm)
  exact le_antisymm (le g h) (le h g)
private theorem ham_swap {n : ℕ} (g h : Graph n) : ham h g = ham g h := by
  unfold ham; apply sum_congr rfl; intro i _; cases g i <;> cases h i <;> rfl
private noncomputable def two {n : ℕ} (a b g : Graph n) : ℝ :=
  (if g=a then 1/2 else 0) + (if g=b then 1/2 else 0)
private theorem two_mean {n : ℕ} (a b : Graph n) (f : Graph n → ℝ) :
    expectation (two a b) f = (f a+f b)/2 := by
  classical
  unfold expectation two
  simp [add_mul,ite_mul,sum_add_distrib]; ring
private theorem two_sum {n : ℕ} (a b : Graph n) : ∑ g, two a b g = 1 := by
  classical simp [two,sum_add_distrib]; norm_num
private theorem two_pos {n : ℕ} (a b g : Graph n) : 0 ≤ two a b g := by unfold two; split_ifs <;> norm_num
private theorem two_pair {n : ℕ} (a b : Graph n) (f : Graph n → Graph n → ℝ) :
    pairMean (two a b) f = (f a a + f a b + f b a + f b b)/4 := by
  unfold pairMean; simp_rw [two_mean]; ring

theorem positive_law {n : ℕ} (L : Labels n) (a b : Graph n) (h : edit a b + 2 ≤ ham (can L a) (can L b)) :
    ∃ P : Graph n → ℝ, (∀ g, 0 ≤ P g) ∧ ∑ g, P g = 1 ∧ 1 ≤ gap P L := by
  refine ⟨two a b,two_pos a b,two_sum a b,?_⟩
  unfold gap matrixMean; rw [two_pair,two_pair]
  rw [edit_swap a b,ham_swap (can L a) (can L b)]
  linarith only [h,edit_le L a a,edit_le L b b]
end GedProof

open Finset OMA.S_mo_221066
namespace GedProof
private theorem half_mass (g : Graph 4) : er 4 (1/2) g = 1/64 := by
  have he : Fintype.card (Edge 4) = 6 := by exact (Fintype.card_congr (Equiv.ofBijective six six_bij)).symm.trans (Fintype.card_fin 6)
  have hbit (b : Bool) : bit (1/2) b = 1/2 := by cases b <;> norm_num [bit]
  unfold er; simp only [hbit,prod_const,card_univ,he]; norm_num
theorem fair_positive (L : Labels 4) : (1:ℝ)/2048 ≤ gap (er 4 (1/2)) L := by
  let P := er 4 (1/2)
  let f (g h : Graph 4) := ham (can L g) (can L h) - edit g h
  have hf (g h : Graph 4) : 0 ≤ f g h := sub_nonneg.mpr (edit_le L g h)
  have hp (g : Graph 4) : 0 ≤ P g := (half_mass g).ge.trans' (by norm_num)
  obtain ⟨a,b,hab⟩ := obstruction L
  have H : P a * (P b * f a b) ≤ pairMean P f := by
    calc _ ≤ P a * (∑ h, P h * f a h) := mul_le_mul_of_nonneg_left (single_le_sum (fun h _ => mul_nonneg (hp h) (hf a h)) (mem_univ b)) (hp a)
         _ ≤ _ := single_le_sum (fun g _ => mul_nonneg (hp g) (sum_nonneg fun h _ => mul_nonneg (hp h) (hf g h))) (mem_univ a)
  have eq : pairMean P f = gap P L := by
    unfold pairMean expectation f gap matrixMean
    unfold pairMean expectation
    simp only [mul_sub,sum_sub_distrib]
  rw [eq] at H; change er 4 (1/2) a * (er 4 (1/2) b * (ham (can L a) (can L b)-edit a b)) ≤ _ at H
  rw [half_mass,half_mass] at H
  change _ ≤ gap P L
  linarith only [hab,H]
end GedProof
theorem OMA.solution : type_of% @OMA.S_mo_221066.main := by
  refine ⟨?_,?_,?_,?_⟩
  · intro n
    simpa [OMA.S_mo_221066.edgeCount,OMA.S_mo_221066.Edge] using (Fintype.card_finset_len (α:=Fin n) 2)
  · intro n L P hp hP
    exact ⟨GedProof.gap_pos L hp,GedProof.canon_identity L P hP⟩
  · intro n L p hp
    exact ⟨GedProof.canon_bias L p,GedProof.final_gap L p hp⟩
  · intro L
    obtain ⟨a,b,h⟩ := GedProof.obstruction L
    exact ⟨GedProof.positive_law L a b h,GedProof.fair_positive L⟩
