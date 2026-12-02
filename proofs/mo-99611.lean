import OMAStatements.S_mo_99611
import Mathlib

/-! Split the Frobenius error exactly, then expose its optimal value on the top spectral face by a linear penalty. -/

namespace SpecProof
open OMA.S_mo_99611 Matrix
variable {n k : ℕ} {P C T : Mat n}
theorem real_star (X : Mat n) : X.conjTranspose = X.transpose := by ext; rfl

theorem split_error (hC : C.IsHermitian) (hT : T.IsHermitian) (hP : P ∈ projectors n k) :
    frobSq (P*C-T) = (T*T).trace + value P (weight C T) := by
  obtain ⟨hp,hi,_⟩ := hP
  have hc : C.transpose = C := (real_star C).symm.trans hC
  have ht : T.transpose = T := (real_star T).symm.trans hT
  have eqn : (P*C-T).transpose*(P*C-T) = C*P*C - C*P*T - T*P*C + T*T := by
    rw [transpose_sub,transpose_mul,hc,hp,ht]
    calc
      _ = C*(P*P)*C - C*P*T - T*P*C + T*T := by noncomm_ring
      _ = _ := by rw [hi]
  have eqw : P*weight C T = P*C*C-P*C*T-P*T*C := by unfold weight; noncomm_ring
  rw [frobSq,eqn,value,eqw]
  simp only [trace_add,trace_sub]
  have rot (X Y : Mat n) : (X*P*Y).trace = (P*Y*X).trace :=
    (trace_mul_cycle P Y X).symm
  rw [rot C C,rot C T,rot T C]
  ring

theorem positive_trace {V : Mat n} (hV : V.PosSemidef) (hp : P.transpose=P) (hi : P*P=P) :
    0 ≤ value P V := by
  have h := (hV.conjTranspose_mul_mul_same P).trace_nonneg
  rw [real_star,hp,trace_mul_cycle,hi] at h
  exact h

theorem complement (hp : P.transpose=P) (hi : P*P=P) :
    (1-P).transpose=1-P ∧ (1-P)*(1-P)=1-P := by
  constructor
  · simp [hp]
  · calc
      _ = 1-P-P+P*P := by noncomm_ring
      _ = _ := by rw [hi]; abel

theorem certificate {Q U : Mat n} {t s : ℝ} (h : feasible k C T Q U t s) (hP : top k C P) :
    (T*T).trace + value P (weight C T) ≤ bound k C T Q U t s := by
  obtain ⟨hq,ht,hu,hd⟩ := h
  obtain ⟨⟨hp,hi,hk⟩,hmax⟩ := hP
  have hm := mul_le_mul_of_nonneg_left (hmax Q hq) ht
  have h1 := positive_trace hd hp hi
  have hc := complement hp hi
  have h2 := positive_trace hu hc.1 hc.2
  simp only [value,mul_sub,mul_add,sub_mul,Matrix.mul_smul,Matrix.mul_one,one_mul,
    trace_sub,trace_add,trace_smul,smul_eq_mul,hk] at h1 h2
  unfold bound
  unfold value at hm ⊢
  linarith
end SpecProof

namespace SpecProof
open OMA.S_mo_99611 Matrix
theorem compact_K (n k : ℕ) : IsCompact (projectors n k) := by
  let box := (Set.Icc (-1:ℝ) 1).matrix (m:=Fin n) (n:=Fin n)
  have hb : IsCompact box := isCompact_Icc.matrix
  apply hb.of_isClosed_subset
  · change IsClosed ({P : Mat n | P.transpose=P} ∩ ({P : Mat n | P*P=P} ∩
      {P : Mat n | P.trace=(k:ℝ)}))
    exact (isClosed_eq (by fun_prop) continuous_id).inter
      ((isClosed_eq (by fun_prop) continuous_id).inter (isClosed_eq (by fun_prop) continuous_const))
  · intro P h i j
    obtain ⟨hp,hi,_⟩ := h
    have symm (a b : Fin n) : P b a=P a b := congrFun (congrFun hp a) b
    have row : ∑ z, (P i z)^2 = P i i := by
      calc
        _ = (P*P) i i := by simp only [mul_apply]; apply Finset.sum_congr rfl; intro z _; rw [symm z i]; ring
        _ = _ := congrFun (congrFun hi i) i
    have entry (a : Fin n) : (P i a)^2 ≤ P i i := by
      rw [← row]
      exact Finset.single_le_sum (fun b _ => sq_nonneg (P i b)) (Finset.mem_univ a)
    have h1 := entry i
    have h2 := entry j
    exact ⟨by nlinarith [sq_nonneg (P i i-1)], by nlinarith [sq_nonneg (P i i-1)]⟩
end SpecProof

namespace SpecProof
open OMA.S_mo_99611 Matrix
theorem select {n : ℕ} (d : Fin n → ℝ) (k : ℕ) (hk : k ≤ n) :
    ∃ (S : Finset (Fin n)) (s : ℝ), S.card=k ∧ (∀ i ∈ S, s ≤ d i) ∧ ∀ i ∉ S, d i ≤ s := by
  classical
  induction k with
  | zero =>
    refine ⟨∅,∑ i, |d i|,rfl,by simp,?_⟩
    intro i _
    exact (le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (d j)) (Finset.mem_univ i))
  | succ k ih =>
    obtain ⟨S,s,hs,hl,hr⟩ := ih (by omega)
    have hc : (Sᶜ : Finset (Fin n)).Nonempty := Finset.card_pos.mp (by simp [Finset.card_compl,hs]; omega)
    obtain ⟨j,hj,hjmax⟩ := Finset.exists_max_image Sᶜ d hc
    have hjn : j ∉ S := Finset.mem_compl.mp hj
    refine ⟨insert j S,d j,by simp [hjn,hs],?_,?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact le_rfl
      · exact (hr _ hjn).trans (hl _ hi)
    · intro i hi
      exact hjmax i (Finset.mem_compl.mpr (fun h => hi (Finset.mem_insert_of_mem h)))
end SpecProof

namespace SpecProof
open OMA.S_mo_99611 Matrix
variable {n k : ℕ}
theorem expose {K : Set (Mat n)} (hK : IsCompact K) (hne : K.Nonempty)
    (f g : Mat n → ℝ) (hf : Continuous f) (hg : Continuous g) :
    ∃ P ∈ K, (∀ R ∈ K, f R ≤ f P) ∧
      (∀ R ∈ K, f R = f P → g R ≤ g P) ∧
      ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 ≤ t ∧
        ∀ R ∈ K, g R + t * (f R-f P) < g P + ε := by
  obtain ⟨M,hM,hm⟩ := hK.exists_isMaxOn hne hf.continuousOn
  have H (R) (h : R ∈ K) : f R ≤ f M := hm h
  let face := K ∩ {R | f R = f M}
  have hface : IsCompact face := hK.inter_right (isClosed_eq hf continuous_const)
  obtain ⟨P,hP,hp⟩ := hface.exists_isMaxOn ⟨M,hM,rfl⟩ hg.continuousOn
  have e : f P=f M := hP.2
  have topF (R) (hr : R ∈ K) : f R ≤ f P := e.symm ▸ H R hr
  have topG (R) (hr : R ∈ K) (h : f R = f P) : g R ≤ g P := hp ⟨hr,h.trans e⟩
  refine ⟨P,hP.1,topF,topG,?_⟩
  intro ε he
  let bad := K ∩ {R | g P+ε ≤ g R}
  have cbad : IsCompact bad := hK.inter_right (isClosed_le continuous_const hg)
  by_cases hb : bad.Nonempty
  · obtain ⟨D,hD,hmax⟩ := cbad.exists_isMaxOn hb hf.continuousOn
    obtain ⟨B,hB,hmG⟩ := hK.exists_isMaxOn hne hg.continuousOn
    have gap : f D < f P := lt_of_le_of_ne (topF D hD.1) (by
      intro heq
      have h1 := topG D hD.1 heq
      have h2 : g P+ε ≤ g D := hD.2
      linarith)
    let t := (g B - g P + 1)/(f P - f D)
    have gb : g P ≤ g B := hmG hP.1
    have t0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have eqn : t * (f P-f D) = g B-g P+1 := div_mul_cancel₀ _ (ne_of_gt (by linarith))
    refine ⟨t,t0,?_⟩
    intro R hr
    by_cases h : g P+ε ≤ g R
    · have h1 : f R ≤ f D := hmax ⟨hr,h⟩
      have h2 : g R ≤ g B := hmG hr
      nlinarith [mul_nonneg t0 (sub_nonneg.mpr h1)]
    · have h1 := mul_nonpos_of_nonneg_of_nonpos t0 (sub_nonpos.mpr (topF R hr))
      linarith
  · refine ⟨0,le_rfl,?_⟩
    intro R hr
    simpa only [zero_mul,add_zero] using (lt_of_not_ge (fun h => hb ⟨R,hr,h⟩) : g R < g P+ε)
end SpecProof

namespace SpecProof
open OMA.S_mo_99611 Matrix
theorem dual {n k : ℕ} (hk : k ≤ n) (M : Mat n) (hM : M.IsHermitian) :
    ∃ (R U : Mat n) (s : ℝ), R ∈ projectors n k ∧ U.PosSemidef ∧
      (U-(M-s • (1 : Mat n))).PosSemidef ∧ (k:ℝ)*s + U.trace = value R M := by
  classical
  let d := hM.eigenvalues
  let e := Unitary.conjStarAlgAut ℝ (Mat n) hM.eigenvectorUnitary
  have diagM : M = e (diagonal d) := by simpa [e,d,Function.comp_def] using hM.spectral_theorem
  have tr (X : Mat n) : (e X).trace=X.trace := by
    dsimp only [e]
    rw [Unitary.conjStarAlgAut_apply,trace_mul_cycle,Unitary.coe_star_mul_self,one_mul]
  have pos (v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i) : (e (diagonal v)).PosSemidef := by
    exact (posSemidef_diagonal_iff.mpr hv).mul_mul_conjTranspose_same _
  obtain ⟨S,s,hs,hl,hr⟩ := select d k hk
  let p (i : Fin n) : ℝ := if i ∈ S then 1 else 0
  let u (i : Fin n) : ℝ := if i ∈ S then d i - s else 0
  let v (i : Fin n) : ℝ := u i - (d i - s)
  have hp : ∑ i, p i = (k:ℝ) := by simp [p,hs]
  have ps : ∀ i, 0 ≤ p i := by intro i; dsimp [p]; split <;> norm_num
  have us : ∀ i, 0 ≤ u i := by intro i; by_cases h : i ∈ S <;> simp [u,h,hl i]
  have vs : ∀ i, 0 ≤ v i := by intro i; by_cases h : i ∈ S <;> simp [v,u,h,hr i]
  have idemp : diagonal p * diagonal p = diagonal p := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    simp [p]
  have hrep : e (diagonal v) = e (diagonal u) - (M-s • (1 : Mat n)) := by
    have he : diagonal v = diagonal u - (diagonal d - s • (1 : Mat n)) := by
      ext i j
      by_cases hij : i=j
      · subst j; simp [v]
      · simp [hij]
    rw [he,map_sub,map_sub,map_smul,map_one,← diagM]
  refine ⟨e (diagonal p),e (diagonal u),s,⟨(real_star _).symm.trans (pos p ps).1,?_,?_⟩,
    pos u us,hrep ▸ pos v vs,?_⟩
  · rw [← map_mul,idemp]
  · rw [tr,trace_diagonal,hp]
  · unfold value
    rw [diagM,← map_mul,tr,tr,diagonal_mul_diagonal,trace_diagonal,trace_diagonal,← hp,Finset.sum_mul,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i ∈ S <;> simp [p,u,h]
end SpecProof

namespace SpecProof
open OMA.S_mo_99611 Matrix
theorem full {n k : ℕ} (hk : k ≤ n) (C T : Mat n) (hC : C.IsHermitian) (hT : T.IsHermitian)
    (hne : (projectors n k).Nonempty) :
    ∃ P, top k C P ∧ (∀ R, top k C R → frobSq (R*C-T) ≤ frobSq (P*C-T)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ Q U t s, feasible k C T Q U t s ∧
        bound k C T Q U t s < frobSq (P*C-T) + ε := by
  let H := weight C T
  have hh : H.IsHermitian := by
    dsimp [H,weight]
    simpa only [pow_two] using ((hC.sub hT).pow 2).sub (hT.pow 2)
  have cv (X : Mat n) : Continuous (fun P => value P X) := by unfold value; fun_prop
  obtain ⟨P,hp,hf,hg,hlim⟩ := expose (compact_K n k) hne
    (fun P => value P C) (fun P => value P H) (cv _) (cv _)
  have htop : top k C P := ⟨hp,hf⟩
  refine ⟨P,htop,?_,?_⟩
  · intro R hr
    have eqn := le_antisymm (hf R hr.1) (hr.2 P hp)
    have h := hg R hr.1 eqn
    rw [split_error hC hT hr.1, split_error hC hT hp]
    exact add_le_add le_rfl h
  · intro ε he
    obtain ⟨t,ht,hineq⟩ := hlim ε he
    obtain ⟨R,U,s,hR,hu,hd,eqn⟩ := dual hk (H+t • C) (hh.add (hC.smul (by rfl)))
    refine ⟨P,U,t,s,⟨hp,ht,hu,hd⟩,?_⟩
    have h := hineq R hR
    rw [split_error hC hT hp,bound]
    change (T*T).trace + (k:ℝ)*s + U.trace - t*value P C < (T*T).trace + value P H + ε
    have lin : value R (H+t • C) = value R H+t*value R C := by
      simp [value,mul_add]
    rw [lin] at eqn
    linarith

end SpecProof

open SpecProof OMA.S_mo_99611
theorem OMA.solution : type_of% @OMA.S_mo_99611.main := by
  intro n k A B P₀ hk ha hb hp hpa
  have hc := ha.1.add hb
  have ht := hpa.add hb
  refine ⟨fun P h => split_error hc ht h.1,?_,full hk _ _ hc ht ⟨P₀,hp.1⟩⟩
  intro Q U t s h P hP
  rw [split_error hc ht hP.1]
  exact certificate h hP
