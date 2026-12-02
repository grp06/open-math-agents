import OMAStatements.S_mo_250904
import Mathlib

open Filter Topology Finset OMA.S_mo_250904
namespace MidProof
theorem scale_lower {N m : ℕ} (hN : 0 < N) (hm : 1 ≤ m) (hmN : m ≤ N) :
    (N:ℝ) ≤ scale N m := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hmn : (m:ℝ) ≤ N := by exact_mod_cast hmN
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have ha : Real.pi * m / (2*N) ≤ Real.pi/2 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ)<2*N)).2
    nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hmn)]
  have hs := Real.mul_le_sin (x:= Real.pi*m/(2*N)) (by positivity) ha
  have he : 2/Real.pi*(Real.pi*m/(2*N)) = (m:ℝ)/N := by field_simp
  rw [he] at hs
  have h := mul_le_mul_of_nonneg_left hs (show (0:ℝ)≤2*(N:ℝ)^2 by positivity)
  unfold scale
  calc (N:ℝ) ≤ 2*N*m := by nlinarith [mul_nonneg hn.le (sub_nonneg.mpr hm1)]
       _ = 2*(N:ℝ)^2*(m/N) := by field_simp
       _ ≤ _ := h

theorem nodal_estimate {N : ℕ} (hN : 0<N) (lam : ℕ → ℕ → ℝ) (b : ℝ) (hb : 0<b)
    (hl : ∀ m, 1 ≤ m → m ≤ N → b*scale N m ≤ lam N m)
    {f : FieldData} {c : Grid N → ℝ} (hc : fits f c) (k : Grid N) :
    (sample f k)^2 * (b^5 * (N:ℝ)^3) ≤ energy (literal lam N) c := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have L (i : Fin N) : b*N ≤ lam N (freq i) :=
    (mul_le_mul_of_nonneg_left (scale_lower hN (by simp [freq]) (by have := i.isLt; unfold freq; omega)) hb.le).trans
      (hl _ (by simp [freq]) (by have := i.isLt; unfold freq; omega))
  have w (i : Grid N) : (b*N)^5 ≤ literal lam N i := by
    have h₁ := L i.1
    have h₂ := L i.2
    have h : 0 ≤ b*(N:ℝ) := by positivity
    unfold literal
    calc (b*(N:ℝ))^5 = (b*N)^2*(b*N)^3 := by ring
         _ ≤ _ := mul_le_mul (pow_le_pow_left₀ h h₂ 2) (pow_le_pow_left₀ h (by linarith) 3) (by positivity) (sq_nonneg _)
  have he : (∑ i, (c i)^2) * (b*N)^5 ≤ energy (literal lam N) c := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (w i) (sq_nonneg _)
  have hbs (i : Grid N) : (basis i k)^2 ≤ 1 := by
    have hs (m : ℕ) (x : ℝ) : (wave m x)^2 ≤ 1 :=
      (sq_le_one_iff_abs_le_one _).2 (Real.abs_sin_le_one _)
    rw [basis,mul_pow]
    simpa using mul_le_mul (hs _ _) (hs _ _) (sq_nonneg _) (by norm_num : (0:ℝ)≤1)
  have hs : (sample f k)^2 ≤ (N:ℝ)^2 * ∑ i, (c i)^2 := by
    rw [hc k]
    calc _ ≤ (Finset.univ : Finset (Grid N)).card * ∑ i, (c i * basis i k)^2 := sq_sum_le_card_mul_sum_sq
         _ ≤ _ := by
           simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
           rw [sq (N:ℝ)]
           apply mul_le_mul_of_nonneg_left _ (by positivity)
           apply Finset.sum_le_sum
           intro i _
           rw [mul_pow]; simpa using mul_le_mul_of_nonneg_left (hbs i) (sq_nonneg (c i))
  calc _ ≤ ((N:ℝ)^2 * ∑ i, (c i)^2) * (b^5*N^3) := mul_le_mul_of_nonneg_right hs (by positivity)
       _ = (∑ i, (c i)^2) * (b*N)^5 := by ring
       _ ≤ _ := he
end MidProof

open Filter Topology Finset OMA.S_mo_250904
namespace MidProof
private def finer {N : ℕ} (t : ℕ) (k : Fin N) : Fin (N*(2*t+1)) :=
  ⟨k*(2*t+1)+t, by
    have h := Nat.mul_le_mul_right (2*t+1) (show k.val+1 ≤ N from k.isLt)
    simp only [Nat.add_mul,one_mul] at h; omega⟩
private theorem finer_eq {N : ℕ} (t : ℕ) (k : Fin N) :
    node (N*(2*t+1)) (finer t k) = node N k := by
  have hn := k.pos
  unfold node finer
  push_cast
  field_simp
  <;> ring

theorem all_nodes {f : FieldData} {lam : ℕ → ℕ → ℝ} {b : ℝ} (hb : 0<b) (N₀ : ℕ)
    (hl : ∀ N ≥ N₀, ∀ m, 1 ≤ m → m ≤ N → b * scale N m ≤ lam N m) :
    bounded f (literal lam) ↔ ∀ N (k : Grid N), sample f k = 0 := by
  constructor
  · rintro ⟨C,hC⟩ N k
    by_contra h
    have hp : 0 < (sample f k)^2 * b^5 := mul_pos (sq_pos_of_ne_zero h) (pow_pos hb _)
    obtain ⟨t,ht⟩ := exists_nat_gt (C / ((sample f k)^2 * b^5))
    let r := max t N₀
    let M := N*(2*r+1)
    have hN := k.1.pos
    have ho : 0 < M := Nat.mul_pos hN (by omega)
    have hbnd : 2*r+1 ≤ M := Nat.le_mul_of_pos_left _ hN
    have htM : t ≤ M := by have := le_max_left t N₀; dsimp [r] at hbnd; omega
    have h₀ : N₀ ≤ M := by have := le_max_right t N₀; dsimp [r] at hbnd; omega
    obtain ⟨c,hf,he⟩ := hC M ho
    have hfin := (nodal_estimate ho lam b hb (hl M h₀) hf (finer r k.1, finer r k.2)).trans he
    change (f (node M (finer r k.1),node M (finer r k.2)))^2 * (b^5*(M:ℝ)^3) ≤ C at hfin
    dsimp only [M] at hfin
    rw [finer_eq,finer_eq] at hfin
    change (sample f k)^2 * (b^5*(M:ℝ)^3) ≤ C at hfin
    have hM : (1:ℝ) ≤ M := by exact_mod_cast ho
    have hm3 : (t:ℝ) ≤ (M:ℝ)^3 := calc
      (t:ℝ) ≤ M := by exact_mod_cast htM
      _ = (M:ℝ)^1 := by ring
      _ ≤ _ := pow_le_pow_right₀ hM (by decide)
    have hlt := (div_lt_iff₀ hp).1 ht
    have hle := mul_le_mul_of_nonneg_left hm3 hp.le
    nlinarith only [hfin, hlt, hle]
  · intro h
    refine ⟨0,fun N _ => ⟨fun _ => 0,fun k => ?_,?_⟩⟩
    · simpa using h N k
    · simp [energy]
end MidProof

open Filter Topology OMA.S_mo_250904
namespace MidProof
private noncomputable def pickNode (x : ℝ) (t : ℕ) : Fin (t+1) :=
  ⟨min ⌊x*(t+1)⌋₊ t, Nat.lt_succ_of_le (min_le_right _ _)⟩
private theorem inside {N : ℕ} (k : Fin N) : node N k ∈ Set.Icc (0:ℝ) 1 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast k.pos
  have hk : (k:ℝ)+1 ≤ N := by exact_mod_cast k.isLt
  constructor
  · unfold node; positivity
  · unfold node; apply (div_le_iff₀ hn).2; linarith
private theorem near (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (t : ℕ) :
    |node (t+1) (pickNode x t) - x| ≤ 1/((t:ℝ)+1) := by
  have hp : 0 < (t:ℝ)+1 := by positivity
  have hlow := Nat.floor_le (mul_nonneg hx.1 hp.le)
  have hhi := Nat.lt_floor_add_one (x*((t:ℝ)+1))
  have hcap : x*((t:ℝ)+1) ≤ t+1 := by simpa using mul_le_mul_of_nonneg_right hx.2 hp.le
  unfold node pickNode
  push_cast
  rw [abs_le]
  constructor
  · apply (le_sub_iff_add_le).2
    apply (le_div_iff₀ hp).2
    rw [add_mul,neg_mul,one_div_mul_cancel hp.ne']
    rcases le_total (⌊x*((t:ℝ)+1)⌋₊ : ℝ) t with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  · apply (sub_le_iff_le_add).2
    apply (div_le_iff₀ hp).2
    rw [add_mul,one_div_mul_cancel hp.ne']
    have him := min_le_left (⌊x*((t:ℝ)+1)⌋₊ : ℝ) (t:ℝ)
    linarith
private theorem converges (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun t => node (t+1) (pickNode x t)) atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt he
  refine ⟨t, fun n hn => ?_⟩
  rw [Real.dist_eq]
  exact (near x hx n).trans_lt ((one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)).trans_lt ht)

theorem zero_box {f : FieldData} (cf : ContinuousOn f box) :
    (∀ N (k : Grid N), sample f k = 0) ↔ ∀ x ∈ box, f x = 0 := by
  constructor
  · intro h p hp
    let xs (n : ℕ) := (node (n+1) (pickNode p.1 n), node (n+1) (pickNode p.2 n))
    have lim : Tendsto xs atTop (𝓝 p) := (converges _ hp.1).prodMk_nhds (converges _ hp.2)
    have wi : Tendsto xs atTop (𝓝[box] p) := tendsto_nhdsWithin_iff.mpr ⟨lim,
      Filter.Eventually.of_forall fun _ => ⟨inside _, inside _⟩⟩
    have both := (cf p hp).tendsto.comp wi
    have heq : f ∘ xs = fun _ => (0:ℝ) := funext fun n => h (n+1) (pickNode p.1 n,pickNode p.2 n)
    rw [heq] at both
    exact tendsto_nhds_unique both tendsto_const_nhds
  · intro h N k
    exact h _ ⟨inside k.1,inside k.2⟩
end MidProof

open OMA.S_mo_250904
namespace MidProof
private theorem wave_add (N k a : ℕ) (hN : 0<N) :
    wave (a+2*N) (node N k) = - wave a (node N k) := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
  have h : Real.pi * ((a+2*N:ℕ):ℝ) * node N k =
      Real.pi * a * node N k + (2*k+1:ℕ)*Real.pi := by
    unfold node; push_cast; field_simp
  rw [wave,h,Real.sin_add_nat_mul_pi]
  simp [pow_add,pow_mul,wave]
private theorem wave_reflect (N k a : ℕ) (ha : a ≤ 2*N) (hN : 0<N) :
    wave (2*N-a) (node N k) = wave a (node N k) := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
  have h : Real.pi * ((2*N-a:ℕ):ℝ) * node N k =
      (2*k+1:ℕ)*Real.pi - Real.pi*a*node N k := by
    unfold node; rw [Nat.cast_sub ha]; push_cast; field_simp
  rw [wave,h,Real.sin_nat_mul_pi_sub]
  simp [pow_add,pow_mul,wave]

theorem fold_exists (N : ℕ) (hN : 0<N) (m : ℕ) (hm : 0 < m) :
    ∃ i : Fin N, ∃ s : ℝ, freq i ≤ m ∧ |s| ≤ 1 ∧
      ∀ k : ℕ, wave m (node N k) = s * wave (freq i) (node N k) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases low : m ≤ N
    · use ⟨m-1,by omega⟩, 1
      have hi : m-1+1 = m := by omega
      simp [freq,hi]
    by_cases high : m < 2*N
    · let a := 2*N-m
      have ha : 0 < a := by dsimp [a]; omega
      have hsmall : a ≤ N := by dsimp [a]; omega
      use ⟨a-1,by omega⟩, 1
      have hi : a-1+1=a := by omega
      refine ⟨by simp [freq,hi]; omega,by norm_num,fun k => ?_⟩
      simp only [freq,hi,one_mul]
      exact (wave_reflect N k m high.le hN).symm
    by_cases eq : m = 2*N
    · use ⟨0,hN⟩,0
      refine ⟨by simp [freq]; omega,by norm_num,fun k => ?_⟩
      subst m
      simpa [wave] using wave_add N k 0 hN
    let a := m-2*N
    have ha : 0 < a := by dsimp [a]; omega
    have hh : a < m := by dsimp [a]; omega
    have hadd : a+2*N=m := by dsimp [a]; omega
    obtain ⟨i,s,hi,hs,h⟩ := ih a hh ha
    refine ⟨i,-s,hi.trans hh.le,by simpa using hs,fun k => ?_⟩
    rw [← hadd,wave_add N k a hN,h k,neg_mul]
end MidProof

open Finset OMA.S_mo_250904
namespace MidProof
theorem less_cost {m n u v : ℕ} (h₁ : m ≤ u) (h₂ : n ≤ v) :
    cost m n ≤ cost u v := by unfold cost; gcongr
theorem cost_pos {m n : ℕ} (hm : 0 < m) (hn : 0 < n) : 1 ≤ cost m n := by
  calc (1:ℝ) ≤ cost 1 1 := by norm_num [cost]
       _ ≤ _ := less_cost hm hn
theorem weight_cost (m n : ℕ) : weight m n ≤ (cost m n)^2 := by
  have h : (m:ℝ)^2 + (n:ℝ)^2 ≤ ((m:ℝ)+n)^2 := by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (Nat.cast_nonneg (α:=ℝ) n)]
  calc _ ≤ (n:ℝ)^4 * (((m:ℝ)+n)^2)^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 3) (by positivity)
       _ = _ := by unfold cost; ring
theorem l1bound {N : ℕ} (c : Grid N → ℝ) :
    energy (simple N) c ≤ (∑ i, |c i| *cost (freq i.1) (freq i.2))^2 := by
  calc energy (simple N) c ≤ ∑ i, (|c i| *cost (freq i.1) (freq i.2))^2 := by
         apply sum_le_sum; intro i _
         rw [mul_pow,sq_abs]
         exact mul_le_mul_of_nonneg_left (weight_cost _ _) (sq_nonneg _)
       _ ≤ _ := sum_sq_le_sq_sum_of_nonneg fun i _ => mul_nonneg (abs_nonneg _) (by unfold cost; positivity)
end MidProof

open Finset
namespace MidProof
private def slot {ι : Type*} [DecidableEq ι] (p : ℕ → ι) (i : ι) (v : ℕ → ℝ) (t : ℕ) :=
  if p t = i then v t else 0

theorem fold_series {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℕ → ι) (v d : ℕ → ℝ)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : Summable d)
    (hv : ∀ t, |v t| ≤ d t) (hvw : ∀ t, |v t| *w (p t) ≤ d t) :
    ∃ c : ι → ℝ, (∀ g : ι → ℝ, (∑' t, v t*g (p t)) = ∑ i, c i*g i) ∧
      ∑ i, |c i| * w i ≤ ∑' t, d t := by
  classical
  have hd t : 0 ≤ d t := (abs_nonneg _).trans (hv t)
  have ss (i : ι) : Summable (slot p i v) := hs.of_norm_bounded fun t => by
    rw [Real.norm_eq_abs]; by_cases h : p t = i <;> simp [slot,h,hv,hd]
  have sd (i : ι) : Summable (slot p i d) := hs.of_norm_bounded fun t => by
    rw [Real.norm_eq_abs]; by_cases h : p t = i <;> simp [slot,h,abs_of_nonneg (hd t),hd]
  let c (i : ι) := ∑' t, slot p i v t
  refine ⟨c, ?_, ?_⟩
  · intro g
    calc (∑' t, v t*g (p t)) = ∑' t, ∑ i, slot p i v t * g i := by
           congr 1; funext t; simp [slot,ite_mul]
         _ = ∑ i, ∑' t, slot p i v t * g i := Summable.tsum_finsetSum fun i _ => (ss i).mul_right _
         _ = _ := by simp [c,tsum_mul_right]
  · have per (i : ι) : |c i| *w i ≤ ∑' t, slot p i d t := by
      have hn := tsum_of_norm_bounded (E:=ℝ) (f:=fun t => slot p i v t * w i) (sd i).hasSum
      rw [tsum_mul_right, Real.norm_eq_abs, abs_mul,abs_of_nonneg (hw i)] at hn
      apply hn; intro t
      by_cases h : p t = i
      · simpa [slot,h,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hw i)] using hvw t
      · simp [slot,h]
    calc _ ≤ ∑ i, ∑' t, slot p i d t := sum_le_sum fun i _ => per i
         _ = ∑' t, ∑ i, slot p i d t := (Summable.tsum_finsetSum fun i _ => sd i).symm
         _ = _ := by simp [slot]
end MidProof

open Finset OMA.S_mo_250904
namespace MidProof
theorem series_bound (a : ℕ → ℝ) (m n : ℕ → ℕ) (hm : ∀ t, 0 < m t) (hn : ∀ t, 0 < n t)
    (hs : Summable (fun t => |a t| * cost (m t) (n t))) :
    ∀ N, 0 < N → ∃ c : Grid N → ℝ, fits (expansion a m n) c ∧
      energy (simple N) c ≤ (∑' t, |a t| * cost (m t) (n t))^2 := by
  intro N hN
  choose ix sx hx bx ex using fun t => fold_exists N hN (m t) (hm t)
  choose iy sy hy byy ey using fun t => fold_exists N hN (n t) (hn t)
  let p (t : ℕ) : Grid N := (ix t,iy t)
  let v (t : ℕ) := a t * sx t * sy t
  let w (i : Grid N) := cost (freq i.1) (freq i.2)
  have hw (i : Grid N) : 0 ≤ w i := by dsimp [w,cost]; positivity
  have hsmall t : |v t| ≤ |a t| := by
    calc |v t| = |a t| * |sx t| * |sy t| := by simp [v,abs_mul]
         _ ≤ |a t| *1*1 := by gcongr <;> first | exact bx t | exact byy t
         _ = _ := by ring
  have hval t : |v t| ≤ |a t| * cost (m t) (n t) :=
    (hsmall t).trans (le_mul_of_one_le_right (abs_nonneg _) (cost_pos (hm t) (hn t)))
  have hvalw t : |v t| * w (p t) ≤ |a t| * cost (m t) (n t) :=
    mul_le_mul (hsmall t) (less_cost (hx t) (hy t)) (hw _) (abs_nonneg _)
  obtain ⟨c,hc,he⟩ := fold_series p v _ w hw hs hval hvalw
  refine ⟨c,fun k => ?_,(l1bound c).trans ((sq_le_sq₀ (sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hw i))
    ((sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hw i)).trans he)).2 he)⟩
  unfold sample expansion
  rw [← hc (fun i => basis i k)]
  congr 1; funext t
  rw [ex t k.1, ey t k.2]
  dsimp [v,p,basis]; ring
end MidProof

open Finset OMA.S_mo_250904
namespace MidProof
theorem sin_bounds {N m : ℕ} (hn : 0 < N) (hm : m ≤ N) :
    (m:ℝ)^2 ≤ squaredScale N m ∧ squaredScale N m ≤ Real.pi^2*(m:ℝ)^2 := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hm' : (m:ℝ) ≤ N := by exact_mod_cast hm
  let x := Real.pi*m/(2*N)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx' : x ≤ Real.pi/2 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ)<2*N)).2
    nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hm')]
  have low := mul_le_mul_of_nonneg_left (Real.mul_le_sin hx hx') (show (0:ℝ)≤2*N by positivity)
  have high := mul_le_mul_of_nonneg_left (Real.sin_le hx) (show (0:ℝ)≤2*N by positivity)
  have lo : 2*(N:ℝ)*(2/Real.pi*x) = 2*m := by dsimp [x]; field_simp
  have hi : 2*(N:ℝ)*x = Real.pi*m := by dsimp [x]; field_simp
  rw [lo] at low; rw [hi] at high
  refine ⟨pow_le_pow_left₀ (Nat.cast_nonneg _) (show (m:ℝ) ≤ 2*N*Real.sin x by linarith [Nat.cast_nonneg (α:=ℝ) m]) 2,?_⟩
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by linarith [Nat.cast_nonneg (α:=ℝ) m]) high 2


private theorem fem_bounds {N m : ℕ} (hn : 0 < N) (hm : m ≤ N) :
    (m:ℝ)^2 ≤ femScale N m ∧ femScale N m ≤ (3*Real.pi^2)*(m:ℝ)^2 := by
  let z := Real.sin (Real.pi*m/(2*N))
  have hz := (sq_le_one_iff_abs_le_one z).2 (Real.abs_sin_le_one _)
  have hp : 0 < 6-(2*z)^2 := by nlinarith
  have lower : 1 ≤ 6/(6-(2*z)^2) := (le_div_iff₀ hp).2 (by nlinarith [sq_nonneg (2*z)])
  have upper : 6/(6-(2*z)^2) ≤ 3 := (div_le_iff₀ hp).2 (by nlinarith)
  obtain ⟨lo,hi⟩ := sin_bounds hn hm
  have pos := (sq_nonneg (m:ℝ)).trans lo
  refine ⟨lo.trans (le_mul_of_one_le_left pos lower),?_⟩
  change 6/(6-(2*z)^2)*squaredScale N m ≤ _
  calc _ ≤ 3*(Real.pi^2*(m:ℝ)^2) := mul_le_mul upper hi pos (by norm_num)
       _ = _ := by ring

theorem compare (N : ℕ) (hn : 0 < N) (i : Grid N) :
    simple N i ≤ literal femScale N i ∧ literal femScale N i ≤ (3*Real.pi^2)^5 * simple N i := by
  obtain ⟨lx,ux⟩ := fem_bounds hn (show freq i.1 ≤ N by have := i.1.isLt; unfold freq; omega)
  obtain ⟨ly,uy⟩ := fem_bounds hn (show freq i.2 ≤ N by have := i.2.isLt; unfold freq; omega)
  let a : ℝ := (freq i.1:ℝ)^2
  let b : ℝ := (freq i.2:ℝ)^2
  let X := femScale N (freq i.1)
  let Y := femScale N (freq i.2)
  change a ≤ X at lx; change b ≤ Y at ly
  change X ≤ (3*Real.pi^2)*a at ux; change Y ≤ (3*Real.pi^2)*b at uy
  have ha : 0 ≤ a := sq_nonneg _
  have hb : 0 ≤ b := sq_nonneg _
  have hs : simple N i = b^2*(a+b)^3 := by unfold simple weight; dsimp [a,b]; ring
  have hX := ha.trans lx
  have hY := hb.trans ly
  have hcube : 0 ≤ (X+Y)^3 := by positivity
  rw [hs]; change _ ≤ Y^2*(X+Y)^3 ∧ Y^2*(X+Y)^3 ≤ _
  constructor
  · gcongr
  · calc _ ≤ ((3*Real.pi^2)*b)^2*((3*Real.pi^2)*a+(3*Real.pi^2)*b)^3 := by gcongr
         _ = _ := by ring

theorem square_equiv (f : FieldData) : bounded f (literal femScale) ↔ bounded f simple := by
  constructor
  · rintro ⟨C,H⟩
    refine ⟨C,fun N hN => ?_⟩
    obtain ⟨c,hc,he⟩ := H N hN
    exact ⟨c,hc,(sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (compare N hN i).1 (sq_nonneg _)).trans he⟩
  · rintro ⟨C,H⟩
    refine ⟨(3*Real.pi^2)^5*C,fun N hN => ?_⟩
    obtain ⟨c,hc,he⟩ := H N hN
    refine ⟨c,hc,?_⟩
    calc energy _ c ≤ ∑ i, (c i)^2*((3*Real.pi^2)^5*simple N i) :=
           sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (compare N hN i).2 (sq_nonneg _)
         _ = (3*Real.pi^2)^5*energy (simple N) c := by unfold energy; rw [Finset.mul_sum]; apply sum_congr rfl; intros; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
end MidProof
theorem OMA.solution : type_of% @OMA.S_mo_250904.main := by
  refine ⟨?_,MidProof.square_equiv,MidProof.series_bound⟩
  intro f lam b hb N₀ h
  have e := MidProof.all_nodes (f:=f) hb N₀ h
  exact ⟨e,fun cf => e.trans (MidProof.zero_box cf)⟩
