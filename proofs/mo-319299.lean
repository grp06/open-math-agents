import OMAStatements.S_mo_319299
import Mathlib

/-!
# The phase ratios of the greedy nested radical permutation

Source: https://mathoverflow.net/questions/319299
Phase landmarks: https://math.stackexchange.com/a/2483954
Credit: @grp06

Represent each step between roots s and t by its label t² − s.
At a phase boundary with root r and preceding root p, the used labels
are disjoint integer intervals ending at t² − L(t). A new root fills
one outstanding label in each old interval gap it can reach. The first
root R with no gap left satisfies R = 2r + p − 1. The greedy walk then
uses every ordered edge of the square on r+1 through R, ending in the
unique drop of one. Counting high and low labels gives exact peak and
change indices. The shifted roots satisfy the Pell recurrence, yielding
all four consecutive-term ratios.
-/

namespace PhaseWalk
open OMA.S_mo_319299

def label (s t : ℕ) : ℤ := (t : ℤ)^2 - s

def marked (n : ℕ) (z : ℤ) : Prop := z ≤ 0 ∨ z.toNat ∈ (state n).2

def atFrame (n s : ℕ) (U : ℤ → Prop) : Prop :=
  (state n).1 = s ∧ ∀ z, marked n z ↔ U z

theorem frame_congr {n s : ℕ} {U V : ℤ → Prop} (h : atFrame n s U)
    (hUV : ∀ z, U z ↔ V z) : atFrame n s V :=
  ⟨h.1, fun z => (h.2 z).trans (hUV z)⟩

theorem takeEdge {n s t : ℕ} {U : ℤ → Prop} (h : atFrame n s U)
    (fresh : ¬U (label s t)) (least : ∀ j < t, U (label s j)) :
    (a (n+1) : ℤ) = label s t ∧
    atFrame (n+1) t (fun z => U z ∨ z = label s t) := by
  have hfresh : ¬marked n (label s t) := fun hm => fresh ((h.2 _).mp hm)
  have pos : 0 < label s t := lt_of_not_ge (fun hn => hfresh (Or.inl hn))
  let k := (label s t).toNat
  have hk : (k : ℤ) = label s t := Int.toNat_of_nonneg pos.le
  have hsum : k + s = t*t := by
    zify
    dsimp [label] at hk
    nlinarith
  have hkp : 0 < k := by omega
  have hkn : k ∉ (state n).2 := fun hh => hfresh (Or.inr hh)
  have hmem : k ∈ {i : ℕ | 0 < i ∧ i ∉ (state n).2 ∧ IsSquare (i + s)} :=
    ⟨hkp, hkn, t, hsum⟩
  have heq : nextTerm s (state n).2 = k := by
    apply le_antisymm (Nat.sInf_le hmem)
    apply le_csInf ⟨k, hmem⟩
    rintro j ⟨hp, hu, b, hb⟩
    by_contra! hj
    have hbt : b < t := by
      by_contra! ht
      have := Nat.mul_self_le_mul_self ht
      omega
    have hbj : label s b = j := by
      dsimp [label]
      zify at hb
      nlinarith
    have hm := (h.2 _).mpr (least b hbt)
    rw [hbj] at hm
    rcases hm with hnon | hin
    · omega
    · exact hu (by simpa using hin)
  have ha : a (n+1) = k := by simp [a, h.1, heq]
  have hs : state (n+1) = (t, insert k (state n).2) := by
    simp [state, h.1, heq, hsum, Nat.sqrt_eq]
  refine ⟨by rwa [ha], by simp [hs], ?_⟩
  intro z
  unfold marked
  rw [hs]
  change (z ≤ 0 ∨ z.toNat ∈ insert k (state n).2) ↔ U z ∨ z = label s t
  rw [← h.2]
  simp only [Finset.mem_insert, marked]
  by_cases hz : z ≤ 0
  · simp [hz]
  · have hz' : (z.toNat : ℤ) = z := Int.toNat_of_nonneg (by omega)
    have hzk : z.toNat = k ↔ z = label s t := by omega
    tauto

theorem pos_mem {n i : ℕ} (hi : 0 < i) (hin : i ≤ n) : a i ∈ (state n).2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hin with rfl | hlt
    · simp [state, a]
    · exact Finset.mem_insert_of_mem (ih (by omega))

theorem label_mono {s t u : ℕ} (h : t < u) : label s t < label s u := by
  unfold label
  have hh : (t : ℤ) < u := by exact_mod_cast h
  nlinarith [sq_nonneg ((u : ℤ)-t-1)]

def quiet (base n : ℕ) : Prop :=
  ∀ i, base < i → i ≤ n → a (i-1) ≠ a i + 1

theorem quiet_succ {base n : ℕ} (h : quiet base n) (hn : a n ≠ a (n+1) + 1) :
    quiet base (n+1) := by
  intro i hlo hhi
  rcases Nat.eq_or_lt_of_le hhi with rfl | hlt
  · simpa using hn
  · exact h i hlo (by omega)

theorem no_turn {x y z : ℕ} (hz : 1 ≤ z) (h : (x ≤ y ∧ z < y) ∨ (y ≤ x ∧ y < z)) :
    label x y ≠ label y z + 1 := by
  unfold label
  rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · have hy : (z : ℤ)+1 ≤ y := by exact_mod_cast h2
    have hx : (x : ℤ) ≤ y := by exact_mod_cast h1
    have zz : (1:ℤ) ≤ z := by exact_mod_cast hz
    nlinarith [mul_nonneg (show 0 ≤ (y:ℤ)-z-1 by omega) (show 0 ≤ (y:ℤ)+z+1 by positivity)]
  · have hy : (y : ℤ)+1 ≤ z := by exact_mod_cast h2
    have hx : (y : ℤ) ≤ x := by exact_mod_cast h1
    nlinarith [mul_nonneg (show 0 ≤ (z:ℤ)-y-1 by omega) (show 0 ≤ (z:ℤ)+y+1 by positivity)]

end PhaseWalk

namespace PhaseWalk
open OMA.S_mo_319299

structure Position (b n x y : ℕ) (U : ℤ → Prop) : Prop where
  frame : atFrame n y U
  last : (a n : ℤ) = label x y
  silent : quiet b n

theorem Position.map {b n x y : ℕ} {U V : ℤ → Prop} (P : Position b n x y U)
    (h : ∀ z, U z ↔ V z) : Position b n x y V :=
  ⟨frame_congr P.frame h, P.last, P.silent⟩

theorem Position.go {b n x y t : ℕ} {U : ℤ → Prop} (P : Position b n x y U)
    (hf : ¬U (label y t)) (hl : ∀ j < t, U (label y j))
    (hn : label x y ≠ label y t + 1) :
    Position b (n+1) y t (fun z => U z ∨ z = label y t) := by
  obtain ⟨ha,hF⟩ := takeEdge P.frame hf hl
  refine ⟨hF,ha,quiet_succ P.silent ?_⟩
  intro he
  apply hn
  rw [← P.last, ← ha, he]
  simp

def grid (l h x y : ℕ) : Prop := l ≤ x ∧ x ≤ h ∧ l ≤ y ∧ y ≤ h

structure GridSpace (l h : ℕ) (V : ℤ → Prop) : Prop where
  lower : ∀ x y, l ≤ x → x ≤ h → y < l → V (label x y)
  clear : ∀ x y, grid l h x y → ¬V (label x y)
  unique : ∀ x y s t, grid l h x y → grid l h s t →
    label x y = label s t → x = s ∧ y = t

def painted (l h : ℕ) (V : ℤ → Prop) (E : ℕ → ℕ → Prop) (z : ℤ) : Prop :=
  V z ∨ ∃ x y, grid l h x y ∧ E x y ∧ z = label x y

theorem painted_iff {l h s t : ℕ} {V : ℤ → Prop} {E : ℕ → ℕ → Prop}
    (G : GridSpace l h V) (gst : grid l h s t) :
    painted l h V E (label s t) ↔ E s t := by
  constructor
  · rintro (hV | ⟨x,y,hxy,hE,he⟩)
    · exact (G.clear _ _ gst hV).elim
    · obtain ⟨rfl,rfl⟩ := G.unique _ _ _ _ gst hxy he
      exact hE
  · exact fun hE => Or.inr ⟨_,_,gst,hE,rfl⟩

theorem paint_move {l h b n x s t : ℕ} {V : ℤ → Prop} {E F : ℕ → ℕ → Prop}
    (G : GridSpace l h V) (gst : grid l h s t)
    (P : Position b n x s (painted l h V E))
    (fresh : ¬E s t) (least : ∀ j, l ≤ j → j < t → E s j)
    (hn : label x s ≠ label s t + 1)
    (add : ∀ u v, grid l h u v → (F u v ↔ E u v ∨ u = s ∧ v = t)) :
    Position b (n+1) s t (painted l h V F) := by
  have hle j (hj : j < t) : painted l h V E (label s j) := by
    by_cases hlow : j < l
    · exact Or.inl (G.lower _ _ gst.1 gst.2.1 hlow)
    · exact (painted_iff G ⟨gst.1,gst.2.1,by omega,by have := gst.2.2.2; omega⟩).mpr
        (least _ (by omega) hj)
  apply (P.go (fun hh => fresh ((painted_iff G gst).mp hh)) hle hn).map
  intro z
  constructor
  · rintro ((hv | ⟨u,v,guv,huv,he⟩) | he)
    · exact Or.inl hv
    · exact Or.inr ⟨_,_,guv,(add _ _ guv).mpr (Or.inl huv),he⟩
    · exact Or.inr ⟨_,_,gst,(add _ _ gst).mpr (Or.inr ⟨rfl,rfl⟩),he⟩
  · rintro (hv | ⟨u,v,guv,hf,he⟩)
    · exact Or.inl (Or.inl hv)
    · rcases (add _ _ guv).mp hf with he' | ⟨rfl,rfl⟩
      · exact Or.inl (Or.inr ⟨_,_,guv,he',he⟩)
      · exact Or.inr he

def past (i x y : ℕ) := x < i ∨ y < i

-- The distinguished largest vertex enters the row and then alternates with its lower end.
def during (i h j x y : ℕ) : Prop :=
  past i x y ∨ (x = h ∧ y = i) ∨ (x = i ∧ y ∈ Set.Ico i j) ∨
    (y = i ∧ x ∈ Set.Ico i j)

theorem grid_row {l h b n prev i : ℕ} {V : ℤ → Prop}
    (G : GridSpace l h V) (hl : 0 < l) (hli : l ≤ i) (hih : i < h)
    (hp : prev ≤ h) (P : Position b n prev h (painted l h V (past i))) :
    Position b (n + (2*(h-i)+1)) i h (painted l h V (past (i+1))) := by
  let enter := fun x y => past i x y ∨ x=h ∧ y=i
  have P1 : Position b (n+1) h i (painted l h V enter) := by
    apply paint_move G (by unfold grid; omega) P
    · simp [past]; omega
    · intro j _ hj; exact Or.inr hj
    · exact no_turn (by omega) (Or.inl ⟨hp,hih⟩)
    · intros; rfl
  have P2 : Position b (n+2) i i (painted l h V (during i h (i+1))) := by
    apply paint_move G (by unfold grid; omega) P1
    · simp [enter,past]; omega
    · intro j _ hj; exact Or.inl (Or.inr hj)
    · unfold label; omega
    · intro u v _; simp only [during,enter,Set.mem_Ico]; unfold past; omega
  have loop (j : ℕ) (hij : i < j) (hjh : j ≤ h) :
      ∃ w, i ≤ w ∧ Position b (n+2+2*(j-(i+1))) w i (painted l h V (during i h j)) := by
    induction j, hij using Nat.le_induction with
    | base => exact ⟨i,le_rfl,by simpa using P2⟩
    | succ j hij ih =>
      obtain ⟨w,hw,S⟩ := ih (by omega)
      let extra := fun x y => during i h j x y ∨ x=i ∧ y=j
      have S1 : Position b (n+2+2*(j-(i+1))+1) i j (painted l h V extra) := by
        apply paint_move G (by unfold grid; omega) S
        · simp only [during,past,Set.mem_Ico]; omega
        · intro k _ hk
          by_cases hki : k < i
          · exact Or.inl (Or.inr hki)
          · exact Or.inr (Or.inr (Or.inl ⟨rfl,by omega,hk⟩))
        · exact no_turn (by omega) (Or.inr ⟨hw,hij⟩)
        · intros; rfl
      have S2 : Position b (n+2+2*(j-(i+1))+1+1) j i
          (painted l h V (during i h (j+1))) := by
        apply paint_move G (by unfold grid; omega) S1
        · simp only [extra,during,past,Set.mem_Ico]; omega
        · intro k _ hk; simp only [extra,during,past,Set.mem_Ico]; omega
        · exact no_turn (by omega) (Or.inl ⟨by omega,hij⟩)
        · intro u v _; simp only [extra,during,past,Set.mem_Ico]; omega
      exact ⟨j,by omega,by convert S2 using 1 <;> omega⟩
  obtain ⟨w,hw,S⟩ := loop h hih le_rfl
  have S' : Position b (n+2+2*(h-(i+1))+1) i h (painted l h V (past (i+1))) := by
    apply paint_move G (by unfold grid; omega) S
    · simp only [during,past,Set.mem_Ico]; omega
    · intro k _ hk
      by_cases hki : k < i
      · exact Or.inl (Or.inr hki)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl,by omega,hk⟩))
    · exact no_turn (by omega) (Or.inr ⟨hw,hih⟩)
    · intro u v hg; unfold grid at hg; simp only [during,past,Set.mem_Ico]; omega
  convert S' using 1 <;> omega

end PhaseWalk

namespace PhaseWalk
open OMA.S_mo_319299

/-- Complete the square of directed edges, recording its one and only drop of one. -/
theorem grid_finish {l h b n prev : ℕ} {V : ℤ → Prop}
    (G : GridSpace l h V) (hl : 0 < l) (hlh : l < h)
    (hp : prev ≤ h) (P : Position b n prev h V) :
    ∃ m, m = n+(h-l+1)^2 ∧ quiet b (m-1) ∧ a (m-1) = a m+1 ∧
      (a m : ℤ) = label h h ∧ atFrame m h (painted l h V (fun _ _ => True)) := by
  have P0 : Position b n prev h (painted l h V (past l)) := by
    apply P.map
    intro z; constructor
    · exact Or.inl
    · rintro (hv | ⟨s,t,hg,he,_⟩)
      · exact hv
      · unfold grid at hg; unfold past at he; omega
  have step (i : ℕ) (hi : l ≤ i) (hh : i ≤ h) :
      ∃ m w, m+(h-i+1)^2 = n+(h-l+1)^2 ∧ (i = l ∧ w = prev ∨ l < i ∧ w+1 = i) ∧
        w ≤ h ∧ Position b m w h (painted l h V (past i)) := by
    induction i,hi using Nat.le_induction with
    | base => exact ⟨n,prev,rfl,Or.inl ⟨rfl,rfl⟩,hp,P0⟩
    | succ i hi ih =>
      obtain ⟨m,w,hm,_,hw,S⟩ := ih (by omega)
      have hh' : i < h := by omega
      have eq : h-i = h-(i+1)+1 := by omega
      refine ⟨_,i,?_,Or.inr ⟨by omega,rfl⟩,by omega,grid_row G hl hi hh' hw S⟩
      rw [← hm,eq]
      ring
  obtain ⟨m,w,hm,hw,_,S⟩ := step h hlh.le le_rfl
  have hw' : w+1 = h := by omega
  obtain ⟨ha,hF⟩ := takeEdge S.frame
    (fun he => by
      have := (painted_iff G (s:=h) (t:=h) (by unfold grid; omega)).mp he
      unfold past at this; omega)
    (t:=h) (fun j hj => by
      by_cases hjl : j < l
      · exact Or.inl (G.lower _ _ hlh.le le_rfl hjl)
      · exact (painted_iff G (s:=h) (t:=j) (by unfold grid; omega)).mpr (Or.inr hj))
  refine ⟨m+1,by simpa using hm,by simpa using S.silent,?_,ha,?_⟩
  · simp only [Nat.add_one_sub_one]
    have he := S.last; unfold label at he ha; omega
  · apply frame_congr hF
    intro z; constructor
    · rintro ((hv | ⟨s,t,hg,_,he⟩) | he)
      · exact Or.inl hv
      · exact Or.inr ⟨s,t,hg,trivial,he⟩
      · exact Or.inr ⟨h,h,by unfold grid; omega,trivial,he⟩
    · rintro (hv | ⟨s,t,hg,_,he⟩)
      · exact Or.inl (Or.inl hv)
      · by_cases hs : s=h ∧ t=h
        · obtain ⟨rfl,rfl⟩ := hs; exact Or.inr he
        · exact Or.inl (Or.inr ⟨s,t,hg,by unfold grid at hg; unfold past; omega,he⟩)

end PhaseWalk

namespace PhaseWalk
open OMA.S_mo_319299

theorem chosen_props (s : ℕ) (U : Finset ℕ) :
    0 < nextTerm s U ∧ nextTerm s U ∉ U ∧ IsSquare (nextTerm s U+s) := by
  unfold nextTerm
  apply Nat.sInf_mem (s:={k : ℕ | 0 < k ∧ k ∉ U ∧ IsSquare (k+s)})
  let u := U.sup id
  let t := u+s+2
  have hsq : u+s < t*t := by dsimp [t]; nlinarith
  refine ⟨t*t-s,by omega,?_,t,by omega⟩
  intro hin
  have hh : t*t-s ≤ u := Finset.le_sup (f:=id) hin
  omega

theorem card_state (n : ℕ) : (state n).2.card = n := by
  induction n with
  | zero => simp [state]
  | succ n ih =>
    have h := chosen_props (state n).1 (state n).2
    simpa [state,Finset.card_insert_of_notMem h.2.1] using ih

theorem positive_state {u n : ℕ} (hh : u ∈ (state n).2) : 0 < u := by
  induction n with
  | zero => simp [state] at hh
  | succ n ih =>
    change u ∈ insert _ _ at hh
    rcases Finset.mem_insert.mp hh with rfl | he
    · exact (chosen_props _ _).1
    · exact ih he

noncomputable def lowCount (M : ℤ) (n : ℕ) := ((state n).2.filter (fun v : ℕ => (v:ℤ) ≤ M)).card

theorem low_delta (M : ℤ) (n : ℕ) :
    lowCount M (n+1) = lowCount M n + if (a (n+1):ℤ) ≤ M then 1 else 0 := by
  have h := chosen_props (state n).1 (state n).2
  have hn : a (n+1) ∉ (state n).2 := h.2.1
  change ((insert (a (n+1)) (state n).2).filter (fun v : ℕ => (v:ℤ) ≤ M)).card = _
  rw [Finset.filter_insert]
  split_ifs with ha
  · rw [Finset.card_insert_of_notMem]
    · rfl
    · exact fun hh => hn (Finset.mem_filter.mp hh).1
  · simp [lowCount]

theorem low_start {n s : ℕ} {U : ℤ → Prop} {M : ℤ}
    (h : atFrame n s U) (hU : ∀ z, U z → z ≤ M) : lowCount M n = n := by
  unfold lowCount
  rw [Finset.filter_eq_self.mpr,card_state]
  intro v hv
  exact hU _ ((h.2 v).mp (Or.inr (by simpa using hv)))

theorem low_end {n s : ℕ} {U : ℤ → Prop} {M : ℤ}
    (h : atFrame n s U) (hU : ∀ z, z ≤ M → U z) : lowCount M n = M.toNat := by
  have eq : (state n).2.filter (fun v : ℕ => (v:ℤ) ≤ M) = Finset.Icc 1 M.toNat := by
    ext v
    simp only [Finset.mem_filter,Finset.mem_Icc]
    constructor
    · rintro ⟨hv,hm⟩
      have := positive_state hv
      omega
    · rintro ⟨hp,hm⟩
      have hz : (v:ℤ) ≤ M := by omega
      have hh := (h.2 v).mpr (hU _ hz)
      rcases hh with hbad | hh
      · omega
      · exact ⟨by simpa using hh,hz⟩
  simp [lowCount,eq,Nat.card_Icc]

-- Difference between elapsed steps and twice the number of small labels already collected.
def balanced (M : ℤ) (b n : ℕ) (e : ℤ) :=
  (n:ℤ) - 2 * (lowCount M n : ℤ) = (b:ℤ) - 2 * (lowCount M b : ℤ) + e

theorem balance_up {M : ℤ} {b n : ℕ} {e : ℤ} (h : balanced M b n e)
    (hh : M < (a (n+1):ℤ)) : balanced M b (n+1) (e+1) := by
  unfold balanced at *
  rw [low_delta,if_neg (by omega)]
  push_cast; linarith

theorem balance_down {M : ℤ} {b n : ℕ} {e : ℤ} (h : balanced M b n e)
    (hh : (a (n+1):ℤ) ≤ M) : balanced M b (n+1) (e-1) := by
  unfold balanced at *
  rw [low_delta,if_pos hh]
  push_cast; linarith

end PhaseWalk

namespace PhaseWalk

def cap (L : ℕ → ℕ) (t : ℕ) : ℕ := 2*(t-1) + L (t-1)

structure Bands where
  p : ℕ
  r : ℕ
  L : ℕ → ℕ
  ppos : 2 ≤ p
  roomy : p+2 ≤ r
  firstGap : r+1 ≤ cap L (p+1)
  ordered : ∀ u v, p ≤ u → u ≤ v → v ≤ r → L u ≤ L v
  penult : L (r-1) = p
  last : L r = p

namespace Bands

def R (D : Bands) := 2*D.r+D.p-1
def top (D : Bands) (t : ℕ) := label (D.L t) t
def initial (D : Bands) (z : ℤ) :=
  z ≤ D.top D.p ∨ ∃ t, D.p < t ∧ t ≤ D.r ∧ label D.r t ≤ z ∧ z ≤ D.top t
def low (D : Bands) (k t : ℕ) := D.r < k ∧ D.p < t ∧ t ≤ D.r ∧ k ≤ cap D.L t
def high (D : Bands) (t k : ℕ) :=
  D.r < k ∧ k ≤ D.R ∧ D.p < t ∧ t ≤ D.r ∧ (t = D.r ∨ k ≤ cap D.L t)

theorem far (D : Bands) : D.r+2 ≤ D.R := by
  unfold R
  have := D.roomy; have := D.ppos; omega

theorem L_upper (D : Bands) {t : ℕ} (hp : D.p ≤ t) (hr : t ≤ D.r) : D.L t ≤ D.p := by
  simpa [D.last] using D.ordered _ _ hp hr le_rfl

theorem cap_order (D : Bands) {s t : ℕ} (hps : D.p < s) (hst : s ≤ t) (htr : t ≤ D.r) :
    cap D.L s + 2*(t-s) ≤ cap D.L t := by
  have hh := D.ordered (s-1) (t-1) (by omega) (by omega) (by omega)
  unfold cap
  omega

theorem cap_low (D : Bands) {t : ℕ} (ht : D.p < t) (hr : t ≤ D.r) : D.r+1 ≤ cap D.L t := by
  have := D.cap_order (s:=D.p+1) (t:=t) (by omega) (by omega) hr
  have := D.firstGap; omega

theorem cap_last (D : Bands) : cap D.L D.r + 1 = D.R := by
  simp only [cap,D.penult,R]
  have := D.roomy; omega

theorem cap_le (D : Bands) {t : ℕ} (ht : D.p < t) (hr : t ≤ D.r) : cap D.L t < D.R := by
  have := D.cap_order ht hr le_rfl
  have := D.cap_last; omega

theorem edge_cap (D : Bands) {t : ℕ} (ht : 0 < t) :
    label (cap D.L t) t = D.top (t-1) + 1 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  simp only [label,cap,top,Nat.add_one_sub_one,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
    Nat.cast_one,Nat.succ_eq_add_one]
  push_cast
  ring

theorem floor_gt (D : Bands) {t : ℕ} (ht : D.p < t) (hr : t ≤ D.r) :
    D.top (t-1) < label D.r t := by
  have hh := D.cap_low ht hr
  have he := D.edge_cap (t:=t) (by omega)
  unfold label at he ⊢; omega

theorem floor_le_top (D : Bands) {t : ℕ} (ht : D.p ≤ t) (hr : t ≤ D.r) :
    label D.r t ≤ D.top t := by
  have := D.L_upper ht hr
  have := D.roomy
  unfold top label; omega

theorem top_mono (D : Bands) {s t : ℕ} (hps : D.p ≤ s) (hst : s ≤ t) (htr : t ≤ D.r) :
    D.top s ≤ D.top t := by
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ t hst ih =>
    have hstep := D.floor_gt (t:=t+1) (by omega) htr
    simp only [Nat.add_one_sub_one] at hstep
    exact le_trans (ih (by omega)) (le_trans hstep.le (D.floor_le_top (by omega) htr))

theorem initial_le (D : Bands) {z : ℤ} (hz : D.initial z) : z ≤ D.top D.r := by
  obtain hz | ⟨t,hpt,htr,_,hz⟩ := hz
  · exact le_trans hz (D.top_mono le_rfl (by have := D.roomy; omega) le_rfl)
  · exact le_trans hz (D.top_mono (by omega) htr le_rfl)

theorem low_bounds (D : Bands) {k t : ℕ} (hh : D.low k t) :
    D.top (t-1) < label k t ∧ label k t < label D.r t := by
  obtain ⟨hr,hp,ht,hk⟩ := hh
  have he := D.edge_cap (t:=t) (by omega)
  unfold label at he ⊢; omega

theorem low_clear (D : Bands) {k t : ℕ} (hh : D.low k t) : ¬D.initial (label k t) := by
  obtain ⟨hlo,hhi⟩ := D.low_bounds hh
  have ⟨_,hpt,htr,_⟩ := hh
  rintro (hsmall | ⟨u,hpu,hur,hu,hU⟩)
  · have := D.top_mono (s:=D.p) (t:=t-1) le_rfl (by omega) (by omega); omega
  · rcases lt_trichotomy u t with h | rfl | h
    · have := D.top_mono (s:=u) (t:=t-1) (by omega) (by omega) (by omega); omega
    · omega
    · have h1 := D.floor_le_top (t:=t) (by omega) htr
      have h2 := D.top_mono (s:=t) (t:=u-1) (by omega) (by omega) (by omega)
      have h3 := D.floor_gt hpu hur
      omega

theorem cover_to (D : Bands) {t : ℕ} (hp : D.p ≤ t) (hr : t ≤ D.r) {z : ℤ}
    (hz : z ≤ D.top t) : D.initial z ∨ ∃ k u, D.low k u ∧ u ≤ t ∧ z = label k u := by
  induction t, hp using Nat.le_induction with
  | base => exact Or.inl (Or.inl hz)
  | succ t hp ih =>
    by_cases hsmall : z ≤ D.top t
    · rcases ih (by omega) hsmall with h | ⟨k,u,he,hu,hz'⟩
      · exact Or.inl h
      · exact Or.inr ⟨_,_,he,by omega,hz'⟩
    by_cases hband : label D.r (t+1) ≤ z
    · exact Or.inl (Or.inr ⟨_,by omega,hr,hband,hz⟩)
    let k := (((t+1 : ℕ) : ℤ)^2-z).toNat
    have hnon : 0 ≤ ((t+1 : ℕ) : ℤ)^2-z := by unfold label at hband; omega
    have hk : (k:ℤ) = ((t+1 : ℕ) : ℤ)^2-z := Int.toNat_of_nonneg hnon
    have he := D.edge_cap (t:=t+1) (by omega)
    simp only [Nat.add_one_sub_one] at he
    unfold label at he hband
    exact Or.inr ⟨k,t+1,⟨by omega,by omega,hr,by omega⟩,le_rfl,by unfold label; omega⟩

theorem low_unique (D : Bands) {k t j u : ℕ} (h1 : D.low k t) (h2 : D.low j u)
    (he : label k t = label j u) : k = j ∧ t = u := by
  have ht : t = u := by
    by_contra hn
    obtain ⟨lo1,hi1⟩ := D.low_bounds h1
    obtain ⟨lo2,hi2⟩ := D.low_bounds h2
    have ⟨_,htp,htr,_⟩ := h1
    have ⟨_,hup,hur,_⟩ := h2
    rcases lt_or_gt_of_ne hn with h | h
    · have := D.top_mono (s:=t) (t:=u-1) (by omega) (by omega) (by omega)
      have := D.floor_le_top (by omega : D.p ≤ t) htr; omega
    · have := D.top_mono (s:=u) (t:=t-1) (by omega) (by omega) (by omega)
      have := D.floor_le_top (by omega : D.p ≤ u) hur; omega
  subst u; unfold label at he; exact ⟨by omega,rfl⟩

theorem square_jump {v w : ℕ} (h : v < w) : 2*(v:ℤ)+1 ≤ (w:ℤ)^2-(v:ℤ)^2 := by
  have hv : (v:ℤ)+1 ≤ w := by exact_mod_cast h
  nlinarith [mul_nonneg (show 0 ≤ (w:ℤ)-v-1 by omega) (show 0 ≤ (w:ℤ)+v+1 by positivity)]

theorem separate (D : Bands) {s t v w : ℕ} (hrv : D.r ≤ v) (hvw : v < w)
    (hps : D.p ≤ s) (htR : t ≤ D.R) : label s v < label t w := by
  have := square_jump hvw
  unfold R at htR
  unfold label; omega

theorem old_covered (D : Bands) {s y : ℕ} (hps : D.p < s) (hsr : s ≤ D.r)
    (hyr : y ≤ D.r) : D.initial (label s y) := by
  by_cases hyp : y ≤ D.p
  · apply Or.inl
    have hsq : (y:ℤ)^2 ≤ (D.p:ℤ)^2 := by gcongr <;> exact_mod_cast hyp
    have := D.L_upper (t:=D.p) le_rfl (by omega)
    unfold top label; omega
  · apply Or.inr
    have := D.L_upper (by omega : D.p ≤ y) hyr
    exact ⟨y,by omega,hyr,by unfold label; omega,by unfold top label; omega⟩

theorem old_backup (D : Bands) {q y : ℕ} (hrq : D.r < q) (hyr : y ≤ D.r) :
    D.initial (label q y) ∨ ∃ k t, D.low k t ∧ label q y = label k t ∧
      (k < q ∨ k = q ∧ t = y) := by
  have hp := D.roomy
  by_cases hyp : y ≤ D.p
  · apply Or.inl; apply Or.inl
    have hsq : (y:ℤ)^2 ≤ (D.p:ℤ)^2 := by gcongr <;> exact_mod_cast hyp
    have := D.L_upper (t:=D.p) le_rfl (by omega); unfold top label; omega
  have hy : D.p ≤ y := by omega
  have htop : label q y ≤ D.top y := by
    have := D.L_upper hy hyr; unfold top label; omega
  rcases D.cover_to hy hyr htop with h | ⟨k,t,hl,ht,he⟩
  · exact Or.inl h
  · refine Or.inr ⟨k,t,hl,he,?_⟩
    rcases ht.eq_or_lt with rfl | h
    · right; unfold label at he; exact ⟨by omega,rfl⟩
    · left; have := label_mono (s:=0) h
      unfold label at he this; omega

end Bands
end PhaseWalk

namespace PhaseWalk.Bands

theorem hasCut (D : Bands) (q : ℕ) :
    ∃ t, D.p < t ∧ t ≤ D.r ∧ (t = D.r ∨ q ≤ cap D.L t) :=
  ⟨D.r, by have := D.roomy; omega, le_rfl, Or.inl rfl⟩

noncomputable def cut (D : Bands) (q : ℕ) : ℕ := by classical exact Nat.find (D.hasCut q)

theorem cut_spec (D : Bands) (q : ℕ) :
    D.p < D.cut q ∧ D.cut q ≤ D.r ∧ (D.cut q = D.r ∨ q ≤ cap D.L (D.cut q)) := by
  classical
  exact Nat.find_spec (D.hasCut q)

theorem cut_le_iff (D : Bands) {q t : ℕ} (ht : t ≤ D.r) :
    D.cut q ≤ t ↔ D.p < t ∧ (t = D.r ∨ q ≤ cap D.L t) := by
  classical
  constructor
  · intro h
    obtain ⟨hp,hr,hc⟩ := D.cut_spec q
    refine ⟨by omega,?_⟩
    rcases hc with hh | hh
    · exact Or.inl (by omega)
    · have := D.cap_order hp h ht; exact Or.inr (by omega)
  · rintro ⟨hp,ht'⟩
    exact Nat.find_min' (D.hasCut q) ⟨hp,ht,ht'⟩

theorem cut_mono (D : Bands) : Monotone D.cut := by
  intro u v huv; have ⟨hp,hr,hh⟩ := D.cut_spec v
  apply (D.cut_le_iff hr).mpr
  exact ⟨hp,hh.imp id (fun he => le_trans huv he)⟩

theorem end_cut (D : Bands) {q : ℕ} (hq : D.R-1 ≤ q) : D.cut q = D.r := by
  obtain ⟨hp,hr,hc⟩ := D.cut_spec q
  rcases hc with hh | hh
  · exact hh
  · have := D.cap_order hp hr le_rfl; have := D.cap_last; omega

noncomputable def nextL (D : Bands) (q : ℕ) : ℕ := if q ≤ D.r then D.p else D.cut q

noncomputable def next (D : Bands) : Bands where
  p := D.r
  r := D.R
  L := D.nextL
  ppos := by have := D.ppos; have := D.roomy; omega
  roomy := D.far
  firstGap := by
    simp only [cap,Nat.add_one_sub_one,nextL,le_refl,if_true,R]
    have := D.roomy; omega
  ordered := by
    intro u v hu huv hv
    unfold nextL
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact (D.cut_spec v).1.le
    · omega
    · exact D.cut_mono huv
  penult := by
    have h := D.far
    simp only [nextL,if_neg (show ¬D.R-1 ≤ D.r by omega)]
    exact D.end_cut le_rfl
  last := by
    have h := D.far
    simp only [nextL,if_neg (show ¬D.R ≤ D.r by omega)]
    exact D.end_cut (by omega)

theorem high_bounds (D : Bands) {s q : ℕ} (H : D.high s q) :
    D.top D.r < label s q := by
  have ⟨hr,_,hp,hs,_⟩ := H
  have := D.far
  rw [top,D.last]
  exact D.separate le_rfl hr le_rfl (by omega)

theorem low_small (D : Bands) {q t : ℕ} (H : D.low q t) : label q t ≤ D.top D.r := by
  have ⟨_,ht,hr,_⟩ := H
  exact le_trans (D.low_bounds H).2.le
    (le_trans (D.floor_le_top ht.le hr) (D.top_mono ht.le hr le_rfl))

theorem new_unique (D : Bands) {s q t k : ℕ} (hq : D.r < q) (hk : D.r < k)
    (hs : D.p ≤ s) (ht : D.p ≤ t) (hs' : s ≤ D.R) (ht' : t ≤ D.R)
    (he : label s q = label t k) : s=t ∧ q=k := by
  have hqk : q=k := by
    rcases lt_trichotomy q k with h | h | h
    · have := D.separate hq.le h hs ht'; omega
    · exact h
    · have := D.separate hk.le h ht hs'; omega
  subst k; unfold label at he; exact ⟨by omega,rfl⟩

def ink (D : Bands) (A B : ℕ → ℕ → Prop) (z : ℤ) :=
  D.initial z ∨ (∃ q t, D.low q t ∧ A q t ∧ z=label q t) ∨
    ∃ t q, D.high t q ∧ B t q ∧ z=label t q

theorem low_ink (D : Bands) {A B : ℕ → ℕ → Prop} {q t : ℕ} (H : D.low q t) :
    D.ink A B (label q t) ↔ A q t := by
  constructor
  · rintro (hh | ⟨k,u,hl,ha,he⟩ | ⟨u,k,hh,_,he⟩)
    · exact (D.low_clear H hh).elim
    · obtain ⟨rfl,rfl⟩ := D.low_unique H hl he; exact ha
    · have := D.high_bounds hh; have := D.low_small H; omega
  · exact fun ha => Or.inr (Or.inl ⟨_,_,H,ha,rfl⟩)

theorem high_ink (D : Bands) {A B : ℕ → ℕ → Prop} {t q : ℕ} (H : D.high t q) :
    D.ink A B (label t q) ↔ B t q := by
  constructor
  · rintro (hh | ⟨k,u,hl,_,he⟩ | ⟨u,k,hh,hb,he⟩)
    · have := D.initial_le hh; have := D.high_bounds H; omega
    · have := D.low_small hl; have := D.high_bounds H; omega
    · have ⟨hq,_,ht,htr,_⟩ := H
      have ⟨hk,_,hu,hur,_⟩ := hh
      have hh' := D.far
      obtain ⟨rfl,rfl⟩ := D.new_unique hq hk ht.le hu.le (by omega) (by omega) he
      exact hb
  · exact fun hb => Or.inr (Or.inr ⟨_,_,H,hb,rfl⟩)

theorem ink_agree (D : Bands) {A B C E : ℕ → ℕ → Prop}
    (ha : ∀ q t, D.low q t → (A q t ↔ C q t))
    (hb : ∀ t q, D.high t q → (B t q ↔ E t q)) (z : ℤ) :
    D.ink A B z ↔ D.ink C E z := by
  unfold ink; constructor <;> rintro (h | ⟨u,v,hg,hh,hz⟩ | ⟨u,v,hg,hh,hz⟩)
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨u,v,hg,(ha _ _ hg).mp hh,hz⟩)
  · exact Or.inr (Or.inr ⟨u,v,hg,(hb _ _ hg).mp hh,hz⟩)
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨u,v,hg,(ha _ _ hg).mpr hh,hz⟩)
  · exact Or.inr (Or.inr ⟨u,v,hg,(hb _ _ hg).mpr hh,hz⟩)


theorem add_low {D : Bands} {A B C E : ℕ → ℕ → Prop} {q t : ℕ} (H : D.low q t)
    (ha : ∀ k u, D.low k u → (C k u ↔ A k u ∨ k=q ∧ u=t))
    (hb : ∀ u k, D.high u k → (E u k ↔ B u k)) (z : ℤ) :
    (D.ink A B z ∨ z=label q t) ↔ D.ink C E z := by
  constructor
  · rintro ((hz | ⟨k,u,hh,hk,he⟩ | ⟨u,k,hh,hk,he⟩) | he)
    · exact Or.inl hz
    · exact Or.inr (Or.inl ⟨k,u,hh,(ha _ _ hh).mpr (Or.inl hk),he⟩)
    · exact Or.inr (Or.inr ⟨u,k,hh,(hb _ _ hh).mpr hk,he⟩)
    · exact Or.inr (Or.inl ⟨q,t,H,(ha _ _ H).mpr (Or.inr ⟨rfl,rfl⟩),he⟩)
  · rintro (hz | ⟨k,u,hh,hk,he⟩ | ⟨u,k,hh,hk,he⟩)
    · exact Or.inl (Or.inl hz)
    · rcases (ha _ _ hh).mp hk with h | ⟨rfl,rfl⟩
      · exact Or.inl (Or.inr (Or.inl ⟨k,u,hh,h,he⟩))
      · exact Or.inr he
    · exact Or.inl (Or.inr (Or.inr ⟨u,k,hh,(hb _ _ hh).mp hk,he⟩))

theorem add_high {D : Bands} {A B C E : ℕ → ℕ → Prop} {t q : ℕ} (H : D.high t q)
    (ha : ∀ k u, D.low k u → (C k u ↔ A k u))
    (hb : ∀ u k, D.high u k → (E u k ↔ B u k ∨ u=t ∧ k=q)) (z : ℤ) :
    (D.ink A B z ∨ z=label t q) ↔ D.ink C E z := by
  constructor
  · rintro ((hz | ⟨k,u,hh,hk,he⟩ | ⟨u,k,hh,hk,he⟩) | he)
    · exact Or.inl hz
    · exact Or.inr (Or.inl ⟨k,u,hh,(ha _ _ hh).mpr hk,he⟩)
    · exact Or.inr (Or.inr ⟨u,k,hh,(hb _ _ hh).mpr (Or.inl hk),he⟩)
    · exact Or.inr (Or.inr ⟨t,q,H,(hb _ _ H).mpr (Or.inr ⟨rfl,rfl⟩),he⟩)
  · rintro (hz | ⟨k,u,hh,hk,he⟩ | ⟨u,k,hh,hk,he⟩)
    · exact Or.inl (Or.inl hz)
    · exact Or.inl (Or.inr (Or.inl ⟨k,u,hh,(ha _ _ hh).mp hk,he⟩))
    · rcases (hb _ _ hh).mp hk with h | ⟨rfl,rfl⟩
      · exact Or.inl (Or.inr (Or.inr ⟨u,k,hh,h,he⟩))
      · exact Or.inr he

end PhaseWalk.Bands

namespace PhaseWalk.Bands
open OMA.S_mo_319299

structure SweepAt (D : Bands) (b n x y : ℕ) (A B : ℕ → ℕ → Prop) (e : ℤ) : Prop where
  pos : Position b n x y (D.ink A B)
  bal : balanced (D.top D.r) b n e

theorem ascend {D : Bands} {b n prev t q : ℕ} {A B C E : ℕ → ℕ → Prop} {e : ℤ}
    (S : SweepAt D b n prev t A B e) (H : D.high t q) (hp : t ≤ prev)
    (fresh : ¬B t q) (before : ∀ j, D.r < j → j < q → B t j)
    (ha : ∀ k u, D.low k u → (C k u ↔ A k u))
    (hb : ∀ u k, D.high u k → (E u k ↔ B u k ∨ u=t ∧ k=q)) :
    SweepAt D b (n+1) t q C E (e+1) := by
  have ⟨hrq,hqR,hpt,htr,hcap⟩ := H
  have hle j (hj : j < q) : D.ink A B (label t j) := by
    by_cases h : j ≤ D.r
    · exact Or.inl (D.old_covered hpt htr h)
    · have H' : D.high t j := ⟨by omega,by omega,hpt,htr,hcap.imp id (by omega)⟩
      exact (D.high_ink H').mpr (before _ (by omega) hj)
  have P := S.pos.go (fun he => fresh ((D.high_ink H).mp he)) hle
    (no_turn (by omega) (Or.inr ⟨hp,by omega⟩))
  refine ⟨P.map (add_high H ha hb),balance_up S.bal ?_⟩
  rw [P.last]
  exact D.high_bounds H

theorem descend {D : Bands} {b n prev q t : ℕ} {A B C E : ℕ → ℕ → Prop} {e : ℤ}
    (S : SweepAt D b n prev q A B e) (H : D.low q t) (hp : prev ≤ q)
    (fresh : ¬A q t) (before : ∀ k u, D.low k u → (k<q ∨ k=q ∧ u<t) → A k u)
    (ha : ∀ k u, D.low k u → (C k u ↔ A k u ∨ k=q ∧ u=t))
    (hb : ∀ u k, D.high u k → (E u k ↔ B u k)) :
    SweepAt D b (n+1) q t C E (e-1) := by
  have ⟨hrq,hpt,htr,hcap⟩ := H
  have hle j (hj : j < t) : D.ink A B (label q j) := by
    rcases D.old_backup hrq (y:=j) (by omega) with h | ⟨k,u,hL,he,hbefore⟩
    · exact Or.inl h
    · rw [he]; apply (D.low_ink hL).mpr; apply before _ _ hL; omega
  have P := S.pos.go (fun he => fresh ((D.low_ink H).mp he)) hle
    (no_turn (by omega) (Or.inl ⟨hp,by omega⟩))
  refine ⟨P.map (add_low H ha hb),balance_down S.bal ?_⟩
  rw [P.last]
  exact D.low_small H

def earlierLo (q k _t : ℕ) := k < q
def earlierHi (q _t k : ℕ) := k < q
def rowLo (q j k t : ℕ) := k < q ∨ k = q ∧ t < j
def rowHi (D : Bands) (q j t k : ℕ) := k < q ∨ k = q ∧ (t = D.r ∨ t < j)

theorem start_row {D : Bands} {b n prev q : ℕ} (hrq : D.r < q) (hR : q ≤ D.R)
    (hp : D.r ≤ prev) (S : SweepAt D b n prev D.r (earlierLo q) (earlierHi q) 0) :
    SweepAt D b (n+1) D.r q (rowLo q (D.cut q)) (D.rowHi q (D.cut q)) 1 := by
  have hpr := D.roomy
  apply ascend S ⟨hrq,hR,by omega,le_rfl,Or.inl rfl⟩ hp
  · simp [earlierHi]
  · intro j _ hj; exact hj
  · intro k u hL
    have ⟨_,hpu,hur,hcap⟩ := hL
    have hcut := (D.cut_le_iff (q:=k) hur).mpr ⟨hpu,Or.inr hcap⟩
    unfold rowLo earlierLo
    by_cases he : k=q
    · subst k; omega
    · omega
  · intro u k hH
    have ⟨_,_,hpu,hur,hcap⟩ := hH
    have hcut := (D.cut_le_iff (q:=k) hur).mpr ⟨hpu,hcap⟩
    unfold rowHi earlierHi
    by_cases he : k=q
    · subst k; omega
    · omega

theorem sweep_row {D : Bands} {b n prev q : ℕ} (hrq : D.r < q) (hR : q < D.R)
    (hp : D.r ≤ prev) (S : SweepAt D b n prev D.r (earlierLo q) (earlierHi q) 0) :
    ∃ m, n < m ∧ SweepAt D b m q D.r (earlierLo (q+1)) (earlierHi (q+1)) 0 := by
  have S0 := start_row hrq hR.le hp S
  have Hcut := D.cut_spec q
  have loop (t : ℕ) (hct : D.cut q ≤ t) (htr : t ≤ D.r) :
      ∃ m w, n < m ∧ w ≤ q ∧ SweepAt D b m w q (rowLo q t) (D.rowHi q t) 1 := by
    induction t,hct using Nat.le_induction with
    | base => exact ⟨_,_,by omega,hrq.le,S0⟩
    | succ t hct ih =>
      have ht : t < D.r := by omega
      obtain ⟨m,w,hnm,hw,P⟩ := ih ht.le
      obtain ⟨hpt,hcap⟩ := (D.cut_le_iff ht.le).mp hct
      have hL : D.low q t := ⟨hrq,hpt,ht.le,by omega⟩
      have S1 : SweepAt D b (m+1) q t (rowLo q (t+1)) (D.rowHi q t) 0 := by
        apply descend P hL hw
        · simp [rowLo]
        · intro k u _ hin; exact hin
        · intro k u _; unfold rowLo; omega
        · intros; rfl
      have S2 : SweepAt D b (m+2) t q (rowLo q (t+1)) (D.rowHi q (t+1)) 1 := by
        apply ascend S1 ⟨hrq,hR.le,hpt,ht.le,Or.inr hL.2.2.2⟩ (by omega)
        · unfold rowHi; omega
        · intro j _ hj; exact Or.inl hj
        · intros; rfl
        · intro u k _; unfold rowHi; omega
      exact ⟨_,_,by omega,by omega,S2⟩
  obtain ⟨m,w,hnm,hw,P⟩ := loop D.r Hcut.2.1 le_rfl
  have hL : D.low q D.r :=
    ⟨hrq,by have := D.roomy; omega,le_rfl,by have := D.cap_last; omega⟩
  refine ⟨m+1,by omega,?_⟩
  apply descend P hL hw
  · simp [rowLo]
  · intro k u _ hin; exact hin
  · intro k u hL'; have hu := hL'.2.2.1; unfold earlierLo rowLo; omega
  · intro u k hH; have hu := hH.2.2.2.1; unfold earlierHi rowHi; omega

end PhaseWalk.Bands

namespace PhaseWalk.Bands
open OMA.S_mo_319299

def filled (D : Bands) (z : ℤ) := z ≤ D.top D.r ∨ ∃ s q, D.high s q ∧ z=label s q

theorem all_low (D : Bands) {z : ℤ} (hz : z ≤ D.top D.r) :
    D.initial z ∨ ∃ k t, D.low k t ∧ z=label k t := by
  have hp := D.roomy
  rcases D.cover_to (by omega : D.p ≤ D.r) le_rfl hz with hh | ⟨k,t,h,_,he⟩
  · exact Or.inl hh
  · exact Or.inr ⟨k,t,h,he⟩

theorem fill_equiv (D : Bands) (z : ℤ) :
    D.ink (rowLo D.R (D.cut D.R)) (D.rowHi D.R (D.cut D.R)) z ↔ D.filled z := by
  have hc := D.end_cut (q:=D.R) (by omega)
  constructor
  · rintro (hi | ⟨k,t,hL,_,he⟩ | ⟨s,q,hH,_,he⟩)
    · exact Or.inl (D.initial_le hi)
    · exact Or.inl (he ▸ D.low_small hL)
    · exact Or.inr ⟨_,_,hH,he⟩
  · rintro (h | ⟨s,q,hH,he⟩)
    · rcases D.all_low h with hh | ⟨k,t,hL,he⟩
      · exact Or.inl hh
      · have ⟨_,hp,hr,hcap⟩ := hL
        have := D.cap_le hp hr
        exact Or.inr (Or.inl ⟨_,_,hL,Or.inl (by omega),he⟩)
    · have ⟨_,hq,hp,hr,hcap⟩ := hH
      have := D.cap_le hp hr
      exact Or.inr (Or.inr ⟨_,_,hH,by unfold rowHi; omega,he⟩)

theorem finish_sweep (D : Bands) {b : ℕ}
    (F : atFrame b D.r D.initial) (last : (a b:ℤ) = label D.r D.r) :
    ∃ k, b < k ∧ (k:ℤ) = 2 * D.top D.r - b + 1 ∧
      Position b k D.r D.R D.filled := by
  have hh := D.far
  have P : Position b b D.r D.r D.initial := ⟨F,last,by intro i hi hi'; omega⟩
  have start : SweepAt D b b D.r D.r (earlierLo (D.r+1)) (earlierHi (D.r+1)) 0 := by
    refine ⟨P.map ?_,by unfold balanced; omega⟩
    intro z; constructor
    · exact Or.inl
    · rintro (hz | ⟨q,t,hL,hq,_⟩ | ⟨t,q,hH,hq,_⟩)
      · exact hz
      · have := hL.1; unfold earlierLo at hq; omega
      · have := hH.1; unfold earlierHi at hq; omega
  have rows (q : ℕ) (hqr : D.r+1 ≤ q) (hR : q ≤ D.R) :
      ∃ n prev, b ≤ n ∧ D.r ≤ prev ∧
        SweepAt D b n prev D.r (earlierLo q) (earlierHi q) 0 := by
    induction q,hqr using Nat.le_induction with
    | base => exact ⟨b,D.r,le_rfl,le_rfl,start⟩
    | succ q hqr ih =>
      obtain ⟨m,prev,hbm,hp,S⟩ := ih (by omega)
      obtain ⟨k,hmk,S'⟩ := sweep_row (by omega) (by omega) hp S
      exact ⟨k,q,by omega,by omega,S'⟩
  obtain ⟨n,prev,hn,hp,S⟩ := rows D.R (by omega) le_rfl
  have T := start_row (by omega) le_rfl hp S
  have pos := T.pos.map D.fill_equiv
  have low0 := low_start F (fun _ => D.initial_le)
  have low1 := low_end (M:=D.top D.r) pos.frame (fun _ => Or.inl)
  have hz : 0 ≤ D.top D.r := by
    have hpr := D.roomy
    rw [top,D.last,label]
    have hr : (D.p:ℤ) ≤ D.r := by exact_mod_cast (by omega : D.p ≤ D.r)
    have hr1 : (1:ℤ) ≤ D.r := by exact_mod_cast (by omega : 1 ≤ D.r)
    nlinarith [mul_nonneg (show 0 ≤ (D.r:ℤ)-1 by omega) (show 0 ≤ (D.r:ℤ) by positivity)]
  have bal := T.bal
  unfold balanced at bal
  rw [low0,low1,Int.toNat_of_nonneg hz] at bal
  exact ⟨_,by omega,by omega,pos⟩

theorem full_grid (D : Bands) : GridSpace (D.r+1) D.R D.filled := by
  have hpr := D.roomy
  have hR := D.far
  constructor
  · intro s t hs _ ht
    apply Or.inl; rw [top,D.last]
    have hsq : (t:ℤ)^2 ≤ (D.r:ℤ)^2 := by
      have h : t ≤ D.r := by omega
      gcongr
    unfold label; omega
  · intro s t hg
    obtain ⟨hrs,hsR,hrt,htR⟩ := hg
    rintro (h | ⟨u,q,hH,he⟩)
    · rw [top,D.last] at h
      have := D.separate (s:=D.p) (t:=s) le_rfl (by omega : D.r<t) le_rfl hsR
      omega
    · have ⟨hq,_,hp,hur,_⟩ := hH
      obtain ⟨he',_⟩ := D.new_unique (by omega) hq (by omega) hp.le hsR (by omega) he
      omega
  · intro s t u q hg hg' he
    unfold grid at hg hg'
    exact D.new_unique (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) he

theorem next_equiv (D : Bands) (z : ℤ) :
    painted (D.r+1) D.R D.filled (fun _ _ => True) z ↔ D.next.initial z := by
  have hp := D.roomy
  have hR := D.far
  change _ ↔ z ≤ label (D.nextL D.r) D.r ∨ ∃ t, D.r < t ∧ t ≤ D.R ∧
    label D.R t ≤ z ∧ z ≤ label (D.nextL t) t
  rw [show D.nextL D.r = D.p by simp [nextL]]
  constructor
  · rintro ((hm | ⟨s,q,hH,rfl⟩) | ⟨s,q,hg,_,rfl⟩)
    · left; rwa [top,D.last] at hm
    · right
      obtain ⟨hrq,hq,hps,hs,hh⟩ := hH
      have hc := (D.cut_le_iff (q:=q) hs).mpr ⟨hps,hh⟩
      refine ⟨q,hrq,hq,?_,?_⟩
      · unfold label; omega
      · rw [nextL,if_neg (by omega)]; unfold label; omega
    · right
      obtain ⟨hrs,hsR,hrq,hqR⟩ := hg
      have hc := (D.cut_spec q).2.1
      refine ⟨q,by omega,hqR,?_,?_⟩
      · unfold label; omega
      · rw [nextL,if_neg (by omega)]; unfold label; omega
  · rintro (hm | ⟨q,hrq,hqR,hlo,hhi⟩)
    · exact Or.inl (Or.inl (by rwa [top,D.last]))
    · rw [nextL,if_neg (by omega)] at hhi
      let s := (((q:ℤ)^2-z).toNat)
      have hnon : 0 ≤ (q:ℤ)^2-z := by unfold label at hhi; omega
      have he : (s:ℤ) = (q:ℤ)^2-z := Int.toNat_of_nonneg hnon
      unfold label at hlo hhi
      have hsR : s ≤ D.R := by omega
      have hcs : D.cut q ≤ s := by omega
      have heq : z=label s q := by unfold label; omega
      by_cases hs : s ≤ D.r
      · obtain ⟨hps,hh⟩ := (D.cut_le_iff hs).mp hcs
        exact Or.inl (Or.inr ⟨s,q,⟨hrq,hqR,hps,hs,hh⟩,heq⟩)
      · exact Or.inr ⟨s,q,⟨by omega,hsR,by omega,hqR⟩,trivial,heq⟩

theorem phase_transition (D : Bands) {b : ℕ} (F : atFrame b D.r D.initial)
    (last : (a b:ℤ) = label D.r D.r) :
    ∃ k m, b < k ∧ k < m ∧ (k:ℤ) = 2*D.top D.r-b+1 ∧
      m = k+(D.R-D.r)^2 ∧ (a k:ℤ) = label D.r D.R ∧
      quiet b (m-1) ∧ a (m-1)=a m+1 ∧ (a m:ℤ)=label D.R D.R ∧
      atFrame m D.R D.next.initial := by
  obtain ⟨k,hbk,hk,P⟩ := D.finish_sweep F last
  have hR := D.far
  obtain ⟨m,hm,hquiet,hdrop,ha,FF⟩ := grid_finish D.full_grid (by omega) (by omega) (by omega) P
  have hd : D.R-(D.r+1)+1 = D.R-D.r := by omega
  rw [hd] at hm
  have hpos : 0 < (D.R-D.r)^2 := pow_pos (by omega) _
  exact ⟨k,m,hbk,by omega,hk,hm,P.last,hquiet,hdrop,ha,frame_congr FF D.next_equiv⟩

end PhaseWalk.Bands

namespace PhaseWalk
open OMA.S_mo_319299

def seedRoots : List ℕ := [0,1,2,2,3,3,4,3,5,3,6,4,4,5,4,6,5,5,6,6]
def seedRoot (n : ℕ) : ℕ := seedRoots.getD n 0
def seedA (n : ℕ) : ℕ := (label (seedRoot (n-1)) (seedRoot n)).toNat
def seedUsed : ℕ → Finset ℕ
  | 0 => ∅
  | n+1 => insert (seedA (n+1)) (seedUsed n)

theorem seed_check : ∀ i : Fin 19, let n := i.val
    0 < label (seedRoot n) (seedRoot (n+1)) ∧
    seedA (n+1) ∉ seedUsed n ∧
    ∀ j : Fin (seedRoot (n+1)), label (seedRoot n) j ≤ 0 ∨
      (label (seedRoot n) j).toNat ∈ seedUsed n := by decide

theorem seed_real (n : ℕ) (hn : n ≤ 19) :
    a n = seedA n ∧ atFrame n (seedRoot n) (fun z => z ≤ 0 ∨ z.toNat ∈ seedUsed n) := by
  induction n with
  | zero =>
    refine ⟨by decide,by decide,?_⟩
    intro z
    rfl
  | succ n ih =>
    obtain ⟨_,P⟩ := ih (by omega)
    obtain ⟨hz,hnew,hmin⟩ := seed_check ⟨n,by omega⟩
    change 0 < label (seedRoot n) (seedRoot (n+1)) at hz
    have hr : (seedA (n+1):ℤ) = label (seedRoot n) (seedRoot (n+1)) := by
      exact Int.toNat_of_nonneg hz.le
    obtain ⟨ha,F⟩ := takeEdge (t:=seedRoot (n+1)) P
      (by rintro (h | h); exact (by omega); exact hnew h)
      (fun j hj => hmin ⟨j,hj⟩)
    refine ⟨by omega,frame_congr F ?_⟩
    intro z
    change ((z ≤ 0 ∨ z.toNat ∈ seedUsed n) ∨ z = _) ↔
      (z ≤ 0 ∨ z.toNat ∈ insert (seedA (n+1)) (seedUsed n))
    rw [Finset.mem_insert]
    by_cases h : z ≤ 0
    · simp [h]
    · have zz : (z.toNat:ℤ) = z := Int.toNat_of_nonneg (by omega)
      have he : z.toNat = seedA (n+1) ↔ z = label (seedRoot n) (seedRoot (n+1)) := by omega
      tauto

def seedBands : Bands where
  p := 3
  r := 6
  L := fun t => if t ≤ 3 then 2 else 3
  ppos := by decide
  roomy := by decide
  firstGap := by decide
  ordered := by intro u v _ h _; split_ifs <;> omega
  penult := by decide
  last := by decide

theorem seed_frame : atFrame 19 seedBands.r seedBands.initial := by
  have P := (seed_real 19 (by decide)).2
  change atFrame 19 (seedRoot 19) seedBands.initial
  apply frame_congr P
  have used : seedUsed 19 = {1,3,2,7,6,13,5,22,4,33,10,12,21,11,32,19,20,31,30} := by decide
  intro z
  change (z ≤ 0 ∨ z.toNat ∈ seedUsed 19) ↔ z ≤ 7 ∨
    ∃ t : ℕ, 3 < t ∧ t ≤ 6 ∧ label 6 t ≤ z ∧ z ≤ seedBands.top t
  have hshape : (∃ t : ℕ, 3 < t ∧ t ≤ 6 ∧ label 6 t ≤ z ∧ z ≤ seedBands.top t) ↔
      (10 ≤ z ∧ z ≤ 13) ∨ (19 ≤ z ∧ z ≤ 22) ∨ (30 ≤ z ∧ z ≤ 33) := by
    constructor
    · rintro ⟨t,ht,hh,lo,hi⟩
      interval_cases t <;> norm_num [Bands.top,seedBands,label] at lo hi <;> omega
    · rintro (hh | hh | hh)
      · exact ⟨4,by decide,by decide,hh⟩
      · exact ⟨5,by decide,by decide,hh⟩
      · exact ⟨6,by decide,by decide,hh⟩
  rw [hshape,used]
  simp only [Finset.mem_insert,Finset.mem_singleton]
  omega

theorem seed_drops {i : ℕ} (hi : 2 ≤ i) (hl : i ≤ 19) :
    a (i-1) = a i+1 ↔ i=3 ∨ i=5 ∨ i=19 := by
  rw [(seed_real _ (by omega : i-1 ≤ 19)).1,(seed_real _ hl).1]
  have check : ∀ j : Fin 20, 2 ≤ j.val →
      (seedA (j.val-1) = seedA j.val+1 ↔ j.val=3 ∨ j.val=5 ∨ j.val=19) := by decide
  exact check ⟨i,by omega⟩ hi

end PhaseWalk

namespace PhaseWalk
open OMA.S_mo_319299

noncomputable def phase : ℕ → Bands
  | 0 => seedBands
  | n+1 => (phase n).next

noncomputable def pair : ℕ → ℕ × ℕ
  | 0 => (10,19)
  | n+1 =>
    let D := phase n
    let k := (2*D.top D.r - ((pair n).2:ℤ) + 1).toNat
    (k,k+(D.R-D.r)^2)

noncomputable def peakAt (n : ℕ) := (pair n).1
noncomputable def endAt (n : ℕ) := (pair n).2

structure Sound (n : ℕ) : Prop where
  peak_pos : 0 < peakAt n
  order : peakAt n < endAt n
  width : endAt n = peakAt n + ((phase n).r-(phase n).p)^2
  peakVal : (a (peakAt n):ℤ) = label (phase n).p (phase n).r
  lastVal : (a (endAt n):ℤ) = label (phase n).r (phase n).r
  drop : a (endAt n-1) = a (endAt n)+1
  frame : atFrame (endAt n) (phase n).r (phase n).initial

theorem sound_zero : Sound 0 := by
  have ha10 := (seed_real 10 (by decide)).1
  have ha19 := (seed_real 19 (by decide)).1
  refine ⟨by decide,by decide,by decide,?_,?_,(seed_drops (i:=19) (by decide) (by decide)).mpr (by decide),seed_frame⟩
  · change (a 10:ℤ) = 33; rw [ha10]; decide
  · change (a 19:ℤ) = 30; rw [ha19]; decide

theorem sound_step {n : ℕ} (S : Sound n) :
    Sound (n+1) ∧ endAt n < peakAt (n+1) ∧ quiet (endAt n) (endAt (n+1)-1) ∧
      (peakAt (n+1):ℤ) = 2*(phase n).top (phase n).r - endAt n + 1 := by
  obtain ⟨k,m,hbk,hkm,hk,hm,peakVal,hquiet,hdrop,lastVal,hF⟩ :=
    (phase n).phase_transition S.frame S.lastVal
  have heq : peakAt (n+1) = k := by
    change (2*(phase n).top (phase n).r - (endAt n:ℤ) + 1).toNat = k
    rw [← hk, Int.toNat_natCast]
  have heq' : endAt (n+1) = m := by
    change peakAt (n+1) + ((phase n).R-(phase n).r)^2 = m
    rw [heq,hm]
  refine ⟨⟨by omega,by omega,?_,?_,?_,?_,?_⟩,by omega,?_,?_⟩
  · rfl
  · rw [heq]; exact peakVal
  · rw [heq']; exact lastVal
  · rwa [heq']
  · rw [heq']; exact hF
  · rwa [heq']
  · rwa [heq]

theorem sound (n : ℕ) : Sound n := by
  induction n with
  | zero => exact sound_zero
  | succ n h => exact (sound_step h).1

theorem end_strict : StrictMono endAt := by
  apply strictMono_nat_of_lt_succ; intro n
  exact lt_trans (sound_step (sound n)).2.1 (sound (n+1)).order

theorem peak_bound {i n : ℕ} (hi : 1 ≤ i) (he : i ≤ endAt n) : a i ≤ a (peakAt n) := by
  have S := sound n
  have hmem := pos_mem (n:=endAt n) hi he
  have hm := (S.frame.2 (a i)).mp (Or.inr (by simpa using hmem))
  have hh := (phase n).initial_le hm
  rw [Bands.top,(phase n).last,← S.peakVal] at hh
  exact_mod_cast hh

noncomputable def ends : ℕ → ℕ
  | 0 => 3
  | 1 => 5
  | n+2 => endAt n

noncomputable def peaks : ℕ → ℕ
  | 0 => 2
  | 1 => 4
  | n+2 => peakAt n

theorem ends_strict : StrictMono ends := by
  apply strictMono_nat_of_lt_succ
  rintro (_ | _ | n)
  · decide
  · decide
  · exact end_strict (Nat.lt_succ_self n)

theorem all_drops : Set.range ends = {i : ℕ | 2 ≤ i ∧ a (i-1) = a i+1} := by
  ext i; constructor
  · rintro ⟨(_ | _ | n),rfl⟩
    · exact ⟨by decide,(seed_drops (i:=3) (by decide) (by decide)).mpr (by decide)⟩
    · exact ⟨by decide,(seed_drops (i:=5) (by decide) (by decide)).mpr (by decide)⟩
    · have h := end_strict.monotone (Nat.zero_le n)
      change 19 ≤ endAt n at h
      exact ⟨by change 2 ≤ endAt n; omega,(sound n).drop⟩
  · rintro ⟨hi,hd⟩
    by_cases h : i ≤ 19
    · rcases (seed_drops hi h).mp hd with rfl | rfl | rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
    have cover (n : ℕ) (hhi : i ≤ endAt n) : ∃ j, endAt j = i := by
      induction n with
      | zero => change i ≤ 19 at hhi; omega
      | succ n ih =>
        by_cases hx : i ≤ endAt n
        · exact ih hx
        · by_cases he : endAt (n+1)=i
          · exact ⟨_,he⟩
          · exact False.elim ((sound_step (sound n)).2.2.1 i (by omega) (by omega) hd)
    obtain ⟨j,hj⟩ := cover i (end_strict.id_le i)
    exact ⟨j+2,hj⟩

theorem peaks_ok (n : ℕ) : 1 ≤ peaks n ∧ peaks n < ends n ∧
    ∀ i, 1 ≤ i → i < ends n → a i ≤ a (peaks n) := by
  rcases n with _ | _ | n
  · refine ⟨by decide,by decide,?_⟩
    intro i hi hh; change i<3 at hh; change a i ≤ a 2
    rw [(seed_real _ (by omega : i ≤ 19)).1,(seed_real 2 (by decide)).1]
    interval_cases i <;> decide
  · refine ⟨by decide,by decide,?_⟩
    intro i hi hh; change i<5 at hh; change a i ≤ a 4
    rw [(seed_real _ (by omega : i ≤ 19)).1,(seed_real 4 (by decide)).1]
    interval_cases i <;> decide
  · exact ⟨(sound n).peak_pos,(sound n).order,fun _ hi hh => peak_bound hi hh.le⟩

end PhaseWalk

namespace PhaseWalk
open OMA.S_mo_319299 Filter
open scoped Topology

noncomputable def lam : ℝ := 1+Real.sqrt 2
noncomputable def mu : ℝ := 1-Real.sqrt 2
noncomputable def coeff : ℝ := (5+3*Real.sqrt 2)/4
noncomputable def altCoeff : ℝ := (5-3*Real.sqrt 2)/4

theorem lam_gt : 1 < lam := by unfold lam; linarith [Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)]
theorem lam_pos : 0 < lam := by linarith [lam_gt]
theorem coeff_pos : 0 < coeff := by unfold coeff; positivity
theorem lam_quad : lam^2=2*lam+1 := by unfold lam; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
theorem mu_quad : mu^2=2*mu+1 := by unfold mu; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

noncomputable def leftR (n : ℕ) : ℝ := (phase n).p
noncomputable def rightR (n : ℕ) : ℝ := (phase n).r

theorem left_next (n : ℕ) : leftR (n+1) = rightR n := rfl
theorem right_next (n : ℕ) : rightR (n+1) = 2*rightR n+leftR n-1 := by
  have hp := (phase n).roomy
  change (((2*(phase n).r+(phase n).p-1 : ℕ):ℝ))=_
  rw [Nat.cast_sub (by omega)]
  push_cast; rfl

theorem root_forms (n : ℕ) :
    leftR n = 1/2 + coeff*lam^n + altCoeff*mu^n ∧
    rightR n = 1/2 + coeff*lam*lam^n + altCoeff*mu*mu^n := by
  induction n with
  | zero =>
    change (3:ℝ)=_ ∧ (6:ℝ)=_
    simp only [pow_zero,mul_one,coeff,altCoeff,lam,mu]
    constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  | succ n ih =>
    rw [left_next,right_next,ih.1,ih.2,pow_succ,pow_succ]
    constructor
    · ring
    · linear_combination -(coeff*lam^n)*lam_quad - (altCoeff*mu^n)*mu_quad

theorem peak_step_real (n : ℕ) :
    (peakAt (n+1):ℝ) = 2*((rightR n)^2-leftR n) - endAt n + 1 := by
  have hh := (sound_step (sound n)).2.2.2
  rw [Bands.top,(phase n).last,label] at hh
  unfold rightR leftR
  exact_mod_cast hh

theorem width_real (n : ℕ) :
    (endAt n:ℝ) = peakAt n+(rightR n-leftR n)^2 := by
  have hp := (phase n).roomy
  rw [(sound n).width,Nat.cast_add,Nat.cast_pow,Nat.cast_sub (by omega)]
  rfl

theorem count_form (n : ℕ) :
    2*(endAt n:ℝ) = leftR n^2+rightR n^2-9*leftR n+3*rightR n+3-(-1:ℝ)^n := by
  induction n with
  | zero => change 2*(19:ℝ)=3^2+6^2-9*3+3*6+3-(-1)^0; norm_num
  | succ n ih =>
    rw [width_real,peak_step_real,left_next,right_next,pow_succ (-1:ℝ) n]
    linear_combination -ih

noncomputable def shrink (n : ℕ) : ℝ := (lam⁻¹)^n

theorem shrink_zero : Tendsto shrink atTop (𝓝 0) := by
  apply tendsto_pow_atTop_nhds_zero_of_abs_lt_one
  rw [abs_of_pos (inv_pos.mpr lam_pos)]
  exact inv_lt_one_of_one_lt₀ lam_gt

theorem opposite_zero : Tendsto (fun n : ℕ => (mu/lam)^n) atTop (𝓝 0) := by
  apply tendsto_pow_atTop_nhds_zero_of_abs_lt_one
  rw [abs_div,abs_of_pos lam_pos,div_lt_one lam_pos,abs_lt]
  unfold mu lam; constructor <;> linarith [Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)]

theorem root_scale (n : ℕ) :
    leftR n*shrink n = (1/2)*shrink n + coeff + altCoeff*(mu/lam)^n ∧
    rightR n*shrink n = (1/2)*shrink n + coeff*lam + altCoeff*mu*(mu/lam)^n := by
  have h1 : lam^n * shrink n = 1 := by
    unfold shrink; rw [← mul_pow,mul_inv_cancel₀ lam_pos.ne',one_pow]
  have h2 : mu^n * shrink n = (mu/lam)^n := by unfold shrink; rw [← mul_pow,div_eq_mul_inv]
  rw [(root_forms n).1,(root_forms n).2]
  constructor <;> first | linear_combination coeff*h1 + altCoeff*h2 | linear_combination coeff*lam*h1 + altCoeff*mu*h2

theorem left_limit : Tendsto (fun n => leftR n*shrink n) atTop (𝓝 coeff) := by
  simp_rw [(root_scale _).1]
  simpa using ((shrink_zero.const_mul (1/2:ℝ)).add_const coeff).add (opposite_zero.const_mul altCoeff)

theorem right_limit : Tendsto (fun n => rightR n*shrink n) atTop (𝓝 (coeff*lam)) := by
  simp_rw [(root_scale _).2]
  simpa using ((shrink_zero.const_mul (1/2:ℝ)).add_const (coeff*lam)).add
    (opposite_zero.const_mul (altCoeff*mu))

theorem parity_zero : Tendsto (fun n : ℕ => (-1:ℝ)^n*shrink n^2) atTop (𝓝 0) := by
  have h : |(-1:ℝ)*(lam⁻¹)^2| < 1 := by
    rw [abs_mul,abs_neg,abs_one,one_mul,abs_of_nonneg (sq_nonneg _)]
    have h := inv_lt_one_of_one_lt₀ lam_gt
    nlinarith [mul_pos (show 0 < 1-lam⁻¹ by linarith) (show 0 < 1+lam⁻¹ by positivity [lam_pos])]
  convert (tendsto_pow_atTop_nhds_zero_of_abs_lt_one h) using 1
  ext n; rw [mul_pow]; unfold shrink; ring

noncomputable def endConst : ℝ := (coeff^2+(coeff*lam)^2)/2
noncomputable def peakConst : ℝ := endConst-(coeff*lam-coeff)^2

theorem end_const_pos : 0 < endConst := by unfold endConst; positivity [coeff_pos]
theorem peak_const_pos : 0 < peakConst := by
  have h : peakConst = coeff^2*(lam-1) := by
    unfold peakConst endConst
    linear_combination -(coeff^2/2)*lam_quad
  rw [h]; exact mul_pos (sq_pos_of_pos coeff_pos) (sub_pos.mpr lam_gt)

theorem end_limit : Tendsto (fun n => (endAt n:ℝ)*shrink n^2) atTop (𝓝 endConst) := by
  have h n : (endAt n:ℝ)*shrink n^2 =
      ((leftR n*shrink n)^2 + (rightR n*shrink n)^2 -
       9*(leftR n*shrink n)*shrink n + 3*(rightR n*shrink n)*shrink n +
       3*shrink n^2 - (-1:ℝ)^n*shrink n^2)/2 := by
    linear_combination (shrink n^2/2) * count_form n
  simp_rw [h]
  simpa [endConst] using ((((((left_limit.pow 2).add (right_limit.pow 2)).sub
    ((left_limit.const_mul 9).mul shrink_zero)).add
    ((right_limit.const_mul 3).mul shrink_zero)).add
    ((shrink_zero.pow 2).const_mul 3)).sub parity_zero).div_const 2

theorem peak_limit : Tendsto (fun n => (peakAt n:ℝ)*shrink n^2) atTop (𝓝 peakConst) := by
  have h n : (peakAt n:ℝ)*shrink n^2 =
      (endAt n:ℝ)*shrink n^2 - (rightR n*shrink n-leftR n*shrink n)^2 := by
    linear_combination -(shrink n^2)*width_real n
  simp_rw [h]
  exact end_limit.sub ((right_limit.sub left_limit).pow 2)

theorem height_limit (v : ℕ → ℕ) (f : ℕ → ℝ) (K : ℝ)
    (hf : Tendsto (fun n => f n*shrink n) atTop (𝓝 K))
    (he : ∀ n, (v n:ℝ)=rightR n^2-f n) :
    Tendsto (fun n => (v n:ℝ)*shrink n^2) atTop (𝓝 ((coeff*lam)^2)) := by
  have hn n : (v n:ℝ)*shrink n^2 = (rightR n*shrink n)^2 - (f n*shrink n)*shrink n := by
    rw [he]; ring
  simp_rw [hn]
  simpa using (right_limit.pow 2).sub (hf.mul shrink_zero)

theorem ratio_tail (u : ℕ → ℕ) {K : ℝ} (hK : K ≠ 0)
    (hu : Tendsto (fun n => (u (n+2):ℝ)*shrink n^2) atTop (𝓝 K)) : hasPhaseRatio u := by
  unfold hasPhaseRatio
  apply (tendsto_add_atTop_iff_nat 2).mp
  have hsucc := hu.comp (tendsto_add_atTop_nat 1)
  have hlim := (hsucc.div hu hK).mul_const (lam^2)
  convert hlim using 1
  · ext n
    change (u (n+2+1):ℝ)/u (n+2) =
      ((u (n+1+2):ℝ)*shrink (n+1)^2 / ((u (n+2):ℝ)*shrink n^2)) * lam^2
    unfold shrink
    rw [pow_succ (lam⁻¹) n]
    have h0 := lam_pos.ne'
    by_cases hz : (u (n+2):ℝ) = 0
    · simp [hz]
    · field_simp
  · simp [hK,lam]

theorem all_ratios :
    hasPhaseRatio ends ∧ hasPhaseRatio (a ∘ ends) ∧
    hasPhaseRatio peaks ∧ hasPhaseRatio (a ∘ peaks) := by
  refine ⟨ratio_tail ends end_const_pos.ne' end_limit,?_,
    ratio_tail peaks peak_const_pos.ne' peak_limit,?_⟩
  · apply ratio_tail _ (show (coeff*lam)^2 ≠ 0 by positivity [coeff_pos,lam_pos])
    apply height_limit (fun n => a (endAt n)) rightR (coeff*lam) right_limit
    intro n; have h := (sound n).lastVal
    unfold label at h; unfold rightR
    exact_mod_cast h
  · apply ratio_tail _ (show (coeff*lam)^2 ≠ 0 by positivity [coeff_pos,lam_pos])
    apply height_limit (fun n => a (peakAt n)) leftR coeff left_limit
    intro n; have h := (sound n).peakVal
    unfold label at h; unfold rightR leftR
    exact_mod_cast h

end PhaseWalk

theorem OMA.solution : type_of% @OMA.S_mo_319299.main :=
  ⟨PhaseWalk.ends, PhaseWalk.peaks, PhaseWalk.ends_strict, PhaseWalk.all_drops,
    PhaseWalk.peaks_ok, PhaseWalk.all_ratios⟩
