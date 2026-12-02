import OMAStatements.S_mo_353437
import Mathlib

open Finset OMA.S_mo_353437
namespace TransportProof
theorem perm_eq {n : ℕ} (s : Order n) : s.permMatrix ℝ = graphMass s := by
  ext i j; simp [graphMass,Equiv.Perm.permMatrix,PEquiv.toMatrix_apply,Equiv.toPEquiv_apply]
theorem decomposition {n : ℕ} {A : Mass n} (h : A ∈ doublyStochastic ℝ (Fin n)) :
    ∃ w : Order n → ℝ, (∀ s, 0 ≤ w s) ∧ ∑ s, w s = 1 ∧
      ∀ i j, ∑ s, w s * graphMass s i j = A i j := by
  obtain ⟨w,hw,hs,hA⟩ := exists_eq_sum_perm_of_mem_doublyStochastic h
  refine ⟨w,hw,hs,fun i j => ?_⟩
  have e := congrArg (fun M : Mass n => M i j) hA
  simpa [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,perm_eq] using e
theorem plan_ok {n : ℕ} (s t : Order n) : admits (graphMass s) (plan s t) := by
  classical
  refine ⟨fun i j k => by simp only [plan]; split_ifs <;> norm_num, fun i j => ?_,fun k => ?_⟩
  · by_cases e : s i=j <;> simp [plan,graphMass,e]
  · have row (i : Fin n) : (∑ j, plan s t i j k) = if t i=k then 1 else 0 := by
      by_cases e : t i=k <;> simp [plan,e]
    simp_rw [row]
    have e := Equiv.sum_comp t (fun j : Fin n => if j=k then (1:ℝ) else 0)
    simpa using e
theorem plan_bill {n : ℕ} (c : Flow n) (s t : Order n) : bill c (plan s t) = route c s t := by
  unfold bill route
  congr 1; apply sum_congr rfl; intro i _
  have inner (j : Fin n) : (∑ k, plan s t i j k*c i j k) = if s i=j then c i j (t i) else 0 := by
    by_cases h : s i=j <;> simp [plan,h,ite_mul]
  simp_rw [inner]; simp
theorem attain_best {n : ℕ} (c : Flow n) (s : Order n) : ∃ t, best c s = route c s t := by
  obtain ⟨t,_,h⟩ := exists_mem_eq_inf' univ_nonempty (route c s); exact ⟨t,h⟩
theorem attain_answer {n : ℕ} (c : Flow n) : ∃ s, answer c = best c s := by
  obtain ⟨s,_,h⟩ := exists_mem_eq_sup' univ_nonempty (best c); exact ⟨s,h⟩
end TransportProof

open Finset OMA.S_mo_353437
namespace TransportProof
theorem mix_sum {S I : Type*} [Fintype S] [Fintype I] (w : S → ℝ) (f : S → I → ℝ) :
    (∑ i, ∑ s, w s*f s i) = ∑ s, w s*∑ i, f s i := by simp_rw [mul_sum]; rw [sum_comm]
private def mixed {n : ℕ} (w : Order n → ℝ) (t : Order n → Order n) : Flow n :=
  fun i j k => ∑ s, w s * plan s (t s) i j k
theorem mix_ok {n : ℕ} {A : Mass n} (w : Order n → ℝ) (t : Order n → Order n) (hw : ∀ s, 0 ≤ w s)
    (hs : ∑ s, w s = 1) (hA : ∀ i j, ∑ s, w s * graphMass s i j = A i j) :
    admits A (mixed w t) := by
  refine ⟨fun i j k => sum_nonneg fun s _ => mul_nonneg (hw s) ((plan_ok s (t s)).1 i j k),?_,?_⟩
  · intro i j; unfold mixed; rw [mix_sum]; simpa only [(plan_ok _ _).2.1] using hA i j
  · intro k; unfold mixed
    simp_rw [mix_sum]
    simpa only [(plan_ok _ _).2.2,mul_one] using hs
private theorem mix_bill {n : ℕ} (c : Flow n) (w : Order n → ℝ) (t : Order n → Order n) :
    bill c (mixed w t) = ∑ s, w s * route c s (t s) := by
  have flat (i j k : Fin n) : mixed w t i j k*c i j k = ∑ s, w s*(plan s (t s) i j k*c i j k) := by
    unfold mixed; rw [sum_mul]; apply sum_congr rfl; intros; ring
  unfold bill; simp_rw [flat,mix_sum]; rw [sum_div]
  apply sum_congr rfl; intro s _
  rw [←plan_bill]
  unfold bill; ring

theorem upper {n : ℕ} (c : Flow n) (A : Mass n) (hA : A ∈ doublyStochastic ℝ (Fin n)) :
    ∃ B, admits A B ∧ bill c B ≤ answer c := by
  obtain ⟨w,hw,hs,ha⟩ := decomposition hA
  choose t ht using attain_best c
  refine ⟨mixed w t,mix_ok w t hw hs ha,?_⟩
  rw [mix_bill]
  calc _ ≤ ∑ s, w s*answer c := sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
          (by rw [←ht]; exact le_sup' _ (mem_univ s)) (hw s)
       _ = _ := by rw [←sum_mul,hs,one_mul]
end TransportProof

open Finset OMA.S_mo_353437
namespace TransportProof
private theorem off_zero {n : ℕ} {s : Order n} {B : Flow n} (h : admits (graphMass s) B)
    (i j k : Fin n) (hij : s i ≠ j) : B i j k = 0 := by
  have he := h.2.1 i j
  simp [graphMass,hij] at he
  have le := single_le_sum (fun x (_ : x ∈ (univ : Finset (Fin n))) => h.1 i j x) (mem_univ k)
  exact le_antisymm (le.trans he.le) (h.1 i j k)
private theorem pick_sum {n : ℕ} {s : Order n} {B : Flow n} (h : admits (graphMass s) B)
    (i k : Fin n) (g : Fin n → ℝ) : (∑ j, B i j k*g j) = B i (s i) k*g (s i) := by
  apply sum_eq_single (s i)
  · intro b _ hb; rw [off_zero h i b k (Ne.symm hb),zero_mul]
  · simp
private theorem collapse {n : ℕ} {s : Order n} {B : Flow n} (h : admits (graphMass s) B) :
    (Matrix.of fun (i k : Fin n) => B i (s i) k) ∈ doublyStochastic ℝ (Fin n) := by
  apply mem_doublyStochastic_iff_sum.mpr
  refine ⟨fun i k => h.1 _ _ _,fun i => by simpa [graphMass] using h.2.1 i (s i),fun k => ?_⟩
  have he := h.2.2 k
  have col (i : Fin n) : (∑ j, B i j k) = B i (s i) k := by simpa using pick_sum h i k (fun _ => 1)
  simpa only [col,Matrix.of_apply] using he

theorem lower {n : ℕ} (c : Flow n) (s : Order n) (B : Flow n) (h : admits (graphMass s) B) :
    best c s ≤ bill c B := by
  obtain ⟨w,hw,h1,hD⟩ := decomposition (collapse h)
  simp only [Matrix.of_apply] at hD
  have hx (i k : Fin n) : B i (s i) k*c i (s i) k =
      ∑ t : Order n, w t*(graphMass t i k*c i (s i) k) := by
    rw [← hD i k,sum_mul]; apply sum_congr rfl; intros; ring
  have H (i : Fin n) : (∑ j, ∑ k, B i j k*c i j k) = ∑ k, B i (s i) k*c i (s i) k := by
    rw [sum_comm]; apply sum_congr rfl; intro k _; exact pick_sum h i k _
  have single (t : Order n) (i : Fin n) :
      (∑ k, graphMass t i k * c i (s i) k) = c i (s i) (t i) := by simp [graphMass,ite_mul]
  have mix (f : Order n → Fin n → ℝ) :
      (∑ i, ∑ t, w t*f t i) = ∑ t, w t*∑ i, f t i := by simp_rw [mul_sum]; rw [sum_comm]
  have he : bill c B = ∑ t, w t * route c s t := by
    have row (i : Fin n) : (∑ k, B i (s i) k*c i (s i) k) = ∑ t, w t * c i (s i) (t i) := by
      calc _ = ∑ k, ∑ t, w t*(graphMass t i k*c i (s i) k) := sum_congr rfl (fun k _ => hx i k)
           _ = ∑ t, w t*∑ k, graphMass t i k*c i (s i) k := mix _
           _ = _ := sum_congr rfl (fun t _ => congrArg (fun x => w t*x) (single t i))
    unfold bill
    simp_rw [H,row]
    rw [mix (fun (t : Order n) (i : Fin n) => c i (s i) (t i)),sum_div]
    apply sum_congr rfl; intro t _; unfold route; ring
  rw [he]
  calc best c s = ∑ t, w t * best c s := by rw [←sum_mul,h1,one_mul]
       _ ≤ _ := sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (inf'_le _ (mem_univ t)) (hw t)
end TransportProof

open Finset OMA.S_mo_353437
namespace TransportProof
theorem optimum {n : ℕ} (c : Flow n) (s : Order n) :
    value c (graphMass s) = best c s := by
  obtain ⟨t,ht⟩ := attain_best c s
  have hmin : IsLeast {v : ℝ | ∃ B, admits (graphMass s) B ∧ bill c B = v} (best c s) := by
    refine ⟨⟨plan s t,plan_ok s t,(plan_bill c s t).trans ht.symm⟩,?_⟩
    rintro b ⟨B,h,rfl⟩; exact lower c s B h
  exact hmin.csInf_eq

theorem game {n : ℕ} (c : Flow n) (hc : ∀ i j k, 0 ≤ c i j k) : IsGreatest (outer c) (answer c) ∧
    ∃ s t : Order n, graphMass s ∈ doublyStochastic ℝ (Fin n) ∧
      admits (graphMass s) (plan s t) ∧ bill c (plan s t) = answer c ∧ value c (graphMass s) = answer c := by
  obtain ⟨s,hs⟩ := attain_answer c
  obtain ⟨t,ht⟩ := attain_best c s
  have perm : graphMass s ∈ doublyStochastic ℝ (Fin n) := by rw [←perm_eq]; exact permMatrix_mem_doublyStochastic
  have bound (A : Mass n) (ha : A ∈ doublyStochastic ℝ (Fin n)) : value c A ≤ answer c := by
    obtain ⟨B,hB,he⟩ := upper c A ha
    refine le_trans (csInf_le (a:=bill c B) ?_ ⟨B,hB,rfl⟩) he
    refine ⟨0,?_⟩; rintro v ⟨T,hT,rfl⟩
    exact div_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ => sum_nonneg fun k _ =>
      mul_nonneg (hT.1 i j k) (hc i j k)) (Nat.cast_nonneg _)
  have hval := (optimum c s).trans hs.symm
  exact ⟨⟨⟨graphMass s,perm,hval⟩,by rintro v ⟨A,ha,rfl⟩; exact bound A ha⟩,
         s,t,perm,plan_ok s t,(plan_bill c s t).trans (ht.symm.trans hs.symm),hval⟩
end TransportProof

open MeasureTheory OMA.S_mo_353437
open scoped ENNReal
namespace TransportProof
variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
noncomputable def independent (a : Measure X) (b : Measure Y) [IsProbabilityMeasure a] [IsProbabilityMeasure b] :
    Couplings a b := ⟨a.prod b,inferInstance,by simp,by simp⟩
noncomputable def project {a b : Measure X} (P : Couplings a b) (f : X → Z) (hf : Measurable f) :
    Couplings (a.map f) (b.map f) := by
  letI : IsProbabilityMeasure P.val := P.property.1
  let F := Prod.map f f
  have hF : Measurable F := hf.prodMap hf
  refine ⟨P.val.map F,Measure.isProbabilityMeasure_map hF.aemeasurable,?_,?_⟩
  · rw [Measure.map_map measurable_fst hF]
    exact (Measure.map_map hf measurable_fst).symm.trans (congrArg (Measure.map f) P.property.2.1)
  · rw [Measure.map_map measurable_snd hF]
    exact (Measure.map_map hf measurable_snd).symm.trans (congrArg (Measure.map f) P.property.2.2)
theorem coord_integral {a b : Measure X} (P : Couplings a b) (f : X → Z) (hf : Measurable f)
    (c : Z × Z → ℝ≥0∞) (hc : Measurable c) :
    (∫⁻ z, c z ∂(project P f hf).val) = ∫⁻ z, c (Prod.map f f z) ∂P.val :=
  lintegral_map hc (hf.prodMap hf)
theorem independent_integral (a b : Measure X) [IsProbabilityMeasure a] [IsProbabilityMeasure b]
    (f : X → Z) (hf : Measurable f) (c : Z × Z → ℝ≥0∞) (hc : Measurable c) :
    (∫⁻ z, c (Prod.map f f z) ∂a.prod b) = ∫⁻ z, c z ∂(a.map f).prod (b.map f) := by
  rw [Measure.map_prod_map _ _ hf hf,lintegral_map hc (hf.prodMap hf)]
end TransportProof

open MeasureTheory OMA.S_mo_353437
open scoped ENNReal
namespace TransportProof
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
theorem envelope (a : Measure X) (b : Measure Y) (d : Measure (X × Y))
    [IsProbabilityMeasure a] [IsProbabilityMeasure b] [IsProbabilityMeasure d]
    (cx : X × X → ℝ≥0∞) (cy : Y × Y → ℝ≥0∞) (hx : Measurable cx) (hy : Measurable cy) :
    transport a (d.map Prod.fst) cx + transport b (d.map Prod.snd) cy ≤ farthest a b d cx cy ∧
    farthest a b d cx cy ≤ (∫⁻ z, cx z ∂a.prod (d.map Prod.fst)) +
                            (∫⁻ z, cy z ∂b.prod (d.map Prod.snd)) := by
  have splitcost (m : Measure ((X × Y) × (X × Y))) :
      (∫⁻ z, sumCost cx cy z ∂m) =
      (∫⁻ z, cx (Prod.map Prod.fst Prod.fst z) ∂m) +
      (∫⁻ z, cy (Prod.map Prod.snd Prod.snd z) ∂m) :=
    lintegral_add_left (hx.comp (measurable_fst.prodMap measurable_fst)) _
  constructor
  · let P := independent a b
    apply le_trans _ (le_iSup (fun Q : Couplings a b => transport Q.val d (sumCost cx cy)) P)
    apply le_iInf; intro T
    rw [splitcost]
    have bound {Z : Type} [MeasurableSpace Z] (f : X × Y → Z) (hf : Measurable f)
        (c : Z × Z → ℝ≥0∞) (hc : Measurable c) :
        transport (P.val.map f) (d.map f) c ≤ ∫⁻ z, c (Prod.map f f z) ∂T.val :=
      (iInf_le _ (project T f hf)).trans_eq (coord_integral T f hf c hc)
    have u := bound Prod.fst measurable_fst cx hx
    have v := bound Prod.snd measurable_snd cy hy
    rw [P.property.2.1] at u
    rw [P.property.2.2] at v
    exact add_le_add u v
  · apply iSup_le; intro P
    letI : IsProbabilityMeasure P.val := P.property.1
    apply le_trans (iInf_le _ (independent P.val d))
    change (∫⁻ z, sumCost cx cy z ∂P.val.prod d) ≤ _
    rw [splitcost,independent_integral _ _ _ measurable_fst cx hx,
      independent_integral _ _ _ measurable_snd cy hy,P.property.2.1,P.property.2.2]
end TransportProof

open Finset OMA.S_mo_353437
namespace TransportProof
theorem shifted {n : ℕ} (hn : 0 < n) (c d : Flow n) (e : ℝ)
    (h : ∀ i j k, c i j k ≤ d i j k + e) : answer c ≤ answer d + e := by
  obtain ⟨s,hs⟩ := attain_answer c
  obtain ⟨t,ht⟩ := attain_best d s
  have hr : route c s t ≤ route d s t + e := by
    unfold route
    have u := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ => h i (s i) (t i))
    rw [sum_add_distrib] at u
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    apply (div_le_iff₀ hn').2
    rw [add_mul,div_mul_cancel₀ _ hn'.ne']
    simpa [mul_comm] using u
  rw [hs]
  calc best c s ≤ route c s t := inf'_le _ (mem_univ t)
       _ ≤ route d s t + e := hr
       _ = best d s + e := by rw [ht]
       _ ≤ answer d + e := add_le_add_left (le_sup' _ (mem_univ s)) _
theorem stable {n : ℕ} (hn : 0 < n) (c d : Flow n) (e : ℝ)
    (h : ∀ i j k, |c i j k-d i j k| ≤ e) : |answer c - answer d| ≤ e := by
  apply abs_le.mpr
  have h1 := shifted hn c d e fun i j k => by have := (abs_le.mp (h i j k)).2; linarith
  have h2 := shifted hn d c e fun i j k => by have := (abs_le.mp (h i j k)).1; linarith
  constructor <;> linarith
end TransportProof

open Finset OMA.S_mo_353437
namespace TransportProof
private theorem block {n k : ℕ} (x x' z z' : Fin n → Fin k → ℝ)
    (hx : ∀ i l, x i l ∈ Set.Icc 0 1) (hz : ∀ i l, z i l ∈ Set.Icc 0 1)
    (hx' : ∀ i l, x' i l ∈ Set.Icc 0 1) (hz' : ∀ i l, z' i l ∈ Set.Icc 0 1)
    (e : ℝ) (dx : ∀ i l, |x i l-x' i l| ≤ e) (dz : ∀ i l, |z i l-z' i l| ≤ e)
    (i j : Fin n) :
    |(∑ l, (x i l-z j l)^2) - (∑ l, (x' i l-z' j l)^2)| ≤ k*(4*e) := by
  rw [←sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  calc _ ≤ ∑ _l : Fin k, 4*e := by
             apply sum_le_sum; intro l _
             have a := abs_le.mp (dx i l)
             have b := abs_le.mp (dz j l)
             have h1 : |(x i l-z j l)-(x' i l-z' j l)| ≤ 2*e := abs_le.mpr ⟨by linarith [a.1,b.2],by linarith [a.2,b.1]⟩
             have h2 : |(x i l-z j l)+(x' i l-z' j l)| ≤ 2 := by
               apply abs_le.mpr; constructor <;> linarith [(hx i l).1,(hx i l).2,(hz j l).1,(hz j l).2,
                 (hx' i l).1,(hx' i l).2,(hz' j l).1,(hz' j l).2]
             rw [sq_sub_sq,abs_mul]
             nlinarith [mul_le_mul h2 h1 (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2),
               mul_le_mul h1 h2 (abs_nonneg _) (le_trans (abs_nonneg _) h1)]
       _ = _ := by simp
theorem mesh {n k l : ℕ} (hn : 0 < n) (X X' A A' : Fin n → Fin k → ℝ)
    (Y Y' B B' : Fin n → Fin l → ℝ) (e : ℝ)
    (hx : ∀ i j, X i j ∈ Set.Icc 0 1) (hx' : ∀ i j, X' i j ∈ Set.Icc 0 1)
    (ha : ∀ i j, A i j ∈ Set.Icc 0 1) (ha' : ∀ i j, A' i j ∈ Set.Icc 0 1)
    (hy : ∀ i j, Y i j ∈ Set.Icc 0 1) (hy' : ∀ i j, Y' i j ∈ Set.Icc 0 1)
    (hb : ∀ i j, B i j ∈ Set.Icc 0 1) (hb' : ∀ i j, B' i j ∈ Set.Icc 0 1)
    (dx : ∀ i j, |X i j-X' i j| ≤ e) (da : ∀ i j, |A i j-A' i j| ≤ e)
    (dy : ∀ i j, |Y i j-Y' i j| ≤ e) (db : ∀ i j, |B i j-B' i j| ≤ e) :
    |answer (costs X Y A B) - answer (costs X' Y' A' B')| ≤ ((k:ℝ)+l)*(4*e) := by
  apply stable hn; intro i j m
  have u := block X X' A A' hx ha hx' ha' e dx da i m
  have v := block Y Y' B B' hy hb hy' hb' e dy db j m
  unfold costs
  rw [add_sub_add_comm,add_mul]
  exact (abs_add_le _ _).trans (add_le_add u v)
end TransportProof
open OMA.S_mo_353437
theorem OMA.solution : type_of% @OMA.S_mo_353437.main := by
  refine ⟨?_,?_,?_⟩
  · intro k l a b d _ _ _
    apply TransportProof.envelope <;> unfold squareCost <;> fun_prop
  · intro n k l hn X A Y B
    apply TransportProof.game
    intro i j m
    unfold costs
    positivity
  · intro n k l hn X X' A A' Y Y' B B' e dx da dy db
    exact TransportProof.mesh hn _ _ _ _ _ _ _ _ e
      (fun i j => (X i j).property) (fun i j => (X' i j).property)
      (fun i j => (A i j).property) (fun i j => (A' i j).property)
      (fun i j => (Y i j).property) (fun i j => (Y' i j).property)
      (fun i j => (B i j).property) (fun i j => (B' i j).property) dx da dy db
