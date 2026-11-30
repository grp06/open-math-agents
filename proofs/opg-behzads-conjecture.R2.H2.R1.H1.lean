import OMAReductions.R_opg_behzads_conjecture_R2_H2_R1

-- Step opg-behzads-conjecture.R2.H2.R1.H1: hypothesis H1 of reduction opg-behzads-conjecture.R2.H2.R1
-- Credit: @josusanmartin
-- With at most maxDegree+1 vertices, number them below an odd m at most maxDegree+2 and color vertex i by 2i and edge ij by i+j mod m; distinct indices below odd m keep all incident and adjacent colors distinct.

open OMA.S_opg_behzads_conjecture

lemma oma_modc (m s t : ℕ) (hm : 0 < m) (hs : s < 2 * m) (ht : t < 2 * m) (h : s % m = t % m) :
    s = t ∨ s = t + m ∨ t = s + m := by
  have h1 := Nat.div_add_mod s m
  have h2 := Nat.div_add_mod t m
  have q1 : s / m < 2 := (Nat.div_lt_iff_lt_mul hm).mpr (by omega)
  have q2 : t / m < 2 := (Nat.div_lt_iff_lt_mul hm).mpr (by omega)
  rw [h] at h1
  interval_cases hx : s / m <;> interval_cases hy : t / m <;> omega

lemma oma_sym_val {V : Type} (g : V → ℕ) (e : Sym2 V) (v x : V) (he : e = s(v, x)) :
    Sym2.lift ⟨fun a b => g a + g b, fun a b => Nat.add_comm _ _⟩ e = g v + g x := by
  rw [he, Sym2.lift_mk]

theorem OMA.solution : OMA.R_opg_behzads_conjecture_R2_H2_R1.H1 := by
  intro V _ G _ h6 hN
  set D := G.maxDegree with hD
  set m := 2 * ((D + 1) / 2) + 1 with hm
  have hm1 : m ≤ D + 2 := by omega
  have hm0 : 0 < m := by omega
  let f := Fintype.equivFin V
  let g : V → ℕ := fun v => (f v : ℕ)
  have hg : ∀ v, g v < m := fun v => by
    have := (f v).isLt
    show (f v : ℕ) < m
    omega
  have hginj : ∀ u v, g u = g v → u = v := fun u v h => f.injective (Fin.ext h)
  let L : Sym2 V → ℕ := Sym2.lift ⟨fun a b => g a + g b, fun a b => Nat.add_comm _ _⟩
  refine ⟨fun v => ⟨(2 * g v) % m, by have := Nat.mod_lt (2 * g v) hm0; omega⟩,
    fun e => ⟨L e.1 % m, by have := Nat.mod_lt (L e.1) hm0; omega⟩, ?_, ?_, ?_⟩
  · intro u v huv h
    have h' := congrArg Fin.val h
    simp only at h'
    have hu := hg u
    have hv := hg v
    rcases oma_modc m _ _ hm0 (by omega) (by omega) h' with h1 | h1 | h1
    · exact G.ne_of_adj huv (hginj u v (by omega))
    · omega
    · omega
  · intro e e' hne ⟨v, hve, hve'⟩ h
    have h' := congrArg Fin.val h
    simp only at h'
    obtain ⟨x, hx⟩ := Sym2.mem_iff_exists.mp hve
    obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.mp hve'
    have ex := oma_sym_val g e.1 v x hx
    have ey := oma_sym_val g e'.1 v y hy
    change L e.1 % m = L e'.1 % m at h'
    have ex' : L e.1 = g v + g x := ex
    have ey' : L e'.1 = g v + g y := ey
    rw [ex', ey'] at h'
    have := hg v
    have := hg x
    have := hg y
    rcases oma_modc m _ _ hm0 (by omega) (by omega) h' with h1 | h1 | h1
    · apply hne
      apply Subtype.ext
      rw [hx, hy, hginj x y (by omega)]
    · omega
    · omega
  · intro e v hve h
    have h' := congrArg Fin.val h
    simp only at h'
    obtain ⟨x, hx⟩ := Sym2.mem_iff_exists.mp hve
    have ex := oma_sym_val g e.1 v x hx
    change L e.1 % m = (2 * g v) % m at h'
    have ex' : L e.1 = g v + g x := ex
    rw [ex'] at h'
    have hadj : G.Adj v x := by
      have := e.2
      rw [hx] at this
      exact this
    have := hg v
    have := hg x
    rcases oma_modc m _ _ hm0 (by omega) (by omega) h' with h1 | h1 | h1
    · exact G.ne_of_adj hadj (hginj v x (by omega))
    · omega
    · omega
