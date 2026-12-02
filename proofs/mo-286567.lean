import OMAStatements.S_mo_286567
import Mathlib

/-!
The translation lattice with side lengths 1,c,...,c^(n-1) realizes ratio two.
For an arbitrary group, conjugation by the similarity produces a subgroup whose
fundamental volume is c^n times greater. A proper subgroup packs at least two
original open fundamental domains. Surjectivity contradicts the increase in
volume. This argument does not assume that the images of the tiles subdivide.
`literal_impossible` also checks the opposite inclusion printed in the source.
-/
open MeasureTheory Set
open scoped ENNReal Pointwise
namespace LatticeProof
open OMA.S_mo_286567
abbrev Iso (n : ℕ) := Eucl n ≃ᵃⁱ[ℝ] Eucl n
variable {n : ℕ}

noncomputable section
scoped instance action : MulAction (Iso n) (Eucl n) where
  smul g x := g x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem iso_mp (g : Iso n) : MeasurePreserving g volume volume := by
  have hv : ∀ x : Eucl n, g x = g.linearIsometryEquiv x + g 0 := by
    intro x
    simpa only [vadd_eq_add,add_zero] using g.map_vadd 0 x
  exact (show MeasurePreserving (fun x : Eucl n => g.linearIsometryEquiv x + g 0) volume volume from
    (measurePreserving_add_right volume (g 0)).comp g.linearIsometryEquiv.measurePreserving).congr g.continuous.measurable
      (Filter.Eventually.of_forall fun x => (hv x).symm)

theorem countable_group (G : Subgroup (Iso n)) (hg : IsDiscrete G) : Countable G := by
  have inc : (G : Set (Iso n)) ⊆ ⋃ k : ℕ, {g : Iso n | g ∈ G ∧ dist (g 0) 0 ≤ (k : ℝ)} := by
    intro g h
    obtain ⟨k,hk⟩ := exists_nat_ge (dist (g 0) 0)
    exact mem_iUnion.mpr ⟨k,h,hk⟩
  exact ((countable_iUnion fun k : ℕ => (hg 0 k).countable).mono inc).to_subtype

theorem poly_compact {U : Set (Eucl n)} (h : IsConvexPolytope U) : IsCompact U := by
  obtain ⟨s,rfl⟩ := h
  exact s.finite_toSet.isCompact_convexHull ℝ

theorem poly_convex {U : Set (Eucl n)} (h : IsConvexPolytope U) : Convex ℝ U := by
  obtain ⟨s,rfl⟩ := h
  exact convex_convexHull _ _

theorem poly_positive {U : Set (Eucl n)} (h : (interior U).Nonempty) : 0 < volume U :=
  (isOpen_interior.measure_pos volume h).trans_le (measure_mono interior_subset)

theorem sim_volume (c : ℝ) (hc : 0 < c) (O : Eucl n ≃ₗᵢ[ℝ] Eucl n) (s : Set (Eucl n)) :
    volume (sim c O '' s) = ENNReal.ofReal (c^n) * volume s := by
  have hor : volume (O '' s) = volume s := by
    have h := O.measurePreserving.measure_preimage_emb O.toHomeomorph.measurableEmbedding (O '' s)
    simpa only [Set.preimage_image_eq _ O.injective] using h.symm
  have hset : sim c O '' s = c • (O '' s) := by
    change (fun x => c • O x) '' s = (fun y => c • y) '' (O '' s)
    rw [Set.image_image]
  rw [hset,Measure.addHaar_smul,hor,finrank_euclideanSpace_fin,abs_of_pos (pow_pos hc _)]

theorem sim_homeo (c : ℝ) (hc : 0 < c) (O : Eucl n ≃ₗᵢ[ℝ] Eucl n) :
    ∃ e : Eucl n ≃ₜ Eucl n, ∀ x, e x = sim c O x := by
  exact ⟨O.toHomeomorph.trans (Homeomorph.smulOfNeZero c hc.ne'),fun _ => rfl⟩
end
end LatticeProof
open MeasureTheory Set
open scoped ENNReal Pointwise LatticeProof
namespace LatticeProof
open OMA.S_mo_286567
variable {n : ℕ}
scoped instance iso_invariant : SMulInvariantMeasure (Iso n) (Eucl n) volume where
  measure_preimage_smul g _ hm := (iso_mp g).measure_preimage hm.nullMeasurableSet
scoped instance iso_meas : MeasurableConstSMul (Iso n) (Eucl n) where
  measurable_const_smul g := g.continuous.measurable

theorem domain {G : Subgroup (Iso n)} [Countable G] {U : Set (Eucl n)} (hu : IsFundamentalPolytope G U) :
    IsFundamentalDomain G (interior U) volume := by
  obtain ⟨hp,_,cover,disj⟩ := hu
  have interior_ae := interior_ae_eq_of_null_frontier ((poly_convex hp).addHaar_frontier volume)
  have enter (x : Eucl n) : ∃ g : G, (g : Iso n) x ∈ U := by
    have hm : x ∈ ⋃ g ∈ G, g '' U := cover.symm ▸ mem_univ x
    obtain ⟨g,hg,y,hy,rfl⟩ := by simpa only [mem_iUnion,exists_prop,mem_image] using hm
    exact ⟨⟨g⁻¹,G.inv_mem hg⟩,by simpa using hy⟩
  have hall : ∀ᵐ x ∂volume, ∀ g : G, (g : Iso n) x ∈ interior U ↔ (g : Iso n) x ∈ U := by
    apply ae_all_iff.mpr; intro g
    exact (iso_mp g).quasiMeasurePreserving.ae (interior_ae.mono fun x hx => Iff.of_eq hx)
  apply IsFundamentalDomain.mk'' isOpen_interior.measurableSet.nullMeasurableSet
  · filter_upwards [hall] with x hx
    obtain ⟨g,hg⟩ := enter x
    exact ⟨g,(hx g).2 hg⟩
  · intro g hne
    exact (disj g g.2 (fun h => hne (Subtype.ext h))).aedisjoint
  · intro g; exact (iso_mp (g : Iso n)).quasiMeasurePreserving

theorem conjugation {G : Subgroup (Iso n)} {c : ℝ} {O : Eucl n ≃ₗᵢ[ℝ] Eucl n}
    {e : Eucl n ≃ₜ Eucl n} (he : ∀ x, e x = sim c O x) (h : ConjInto G c O) :
    ∃ φ : G →* Iso n, Function.Injective φ ∧ φ.range ≤ G ∧ ∀ (g : G) x, φ g (e x) = e ((g : Iso n) x) := by
  classical
  have ex (g : G) : ∃ z : Iso n, z ∈ G ∧ ∀ x, z (e x) = e ((g : Iso n) x) := by
    obtain ⟨z,hz,q⟩ := h g g.2
    exact ⟨z,hz,fun x => by simpa only [he] using (q x).symm⟩
  choose f hf hfun using ex
  let φ : G →* Iso n := {
    toFun := f
    map_one' := by apply AffineIsometryEquiv.ext; intro x; obtain ⟨y,rfl⟩ := e.surjective x; exact hfun 1 y
    map_mul' := by
      intro a b; apply AffineIsometryEquiv.ext; intro x; obtain ⟨y,rfl⟩ := e.surjective x
      change f (a*b) (e y) = f a (f b (e y)); rw [hfun,hfun,hfun]; rfl }
  refine ⟨φ,?_,?_,hfun⟩
  · intro a b hab; apply Subtype.ext; apply AffineIsometryEquiv.ext; intro x; apply e.injective
    rw [← hfun a,← hfun b]; exact congrArg (fun z : Iso n => z (e x)) hab
  · rintro _ ⟨a,rfl⟩; exact hf a
end LatticeProof
open MeasureTheory Set
open scoped ENNReal Pointwise LatticeProof
namespace LatticeProof
open OMA.S_mo_286567
variable {n : ℕ}

theorem disj_trans {G : Subgroup (Iso n)} {U : Set (Eucl n)} (hu : IsFundamentalPolytope G U)
    {a b : Iso n} (ha : a ∈ G) (hb : b ∈ G) (hne : a ≠ b) : Disjoint (a '' interior U) (b '' interior U) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  have hne' : b⁻¹*a ≠ 1 := fun h => hne (inv_mul_eq_one.mp h).symm
  have hxy : (b⁻¹*a) x = y := by
    change b.symm (a x) = y; rw [← he]; simp
  exact Set.disjoint_left.mp (hu.2.2.2 _ (G.mul_mem (G.inv_mem hb) ha) hne') ⟨x,hx,hxy⟩ hy

theorem mp_image (g : Iso n) (S : Set (Eucl n)) : volume (g '' S) = volume S := by
  have h := (iso_mp g).measure_preimage_emb g.toHomeomorph.measurableEmbedding (g '' S)
  simpa only [Set.preimage_image_eq _ g.injective] using h.symm

theorem pack_two {G H : Subgroup (Iso n)} [Countable H] {I V U : Set (Eucl n)} (hI : I = interior U)
    (hu : IsFundamentalPolytope G U) (fd : IsFundamentalDomain H V volume) (incl : H ≤ G)
    {g : Iso n} (hg : g ∈ G) (hout : g ∉ H) : volume I + volume I ≤ volume V := by
  subst I
  let I := interior U
  have hi : IsOpen I := isOpen_interior
  have hm : IsOpen (g '' I) := g.toHomeomorph.isOpenMap _ hi
  have hne : (1 : Iso n) ≠ g := fun h => hout (h ▸ H.one_mem)
  have hd : Disjoint I (g '' I) := by simpa [I,AffineIsometryEquiv.coe_one] using disj_trans hu G.one_mem hg hne
  calc volume I + volume I = volume (I ∪ g '' I) := by rw [measure_union hd hm.measurableSet, mp_image]
       _ ≤ volume V := by
         apply fd.measure_le_of_pairwise_disjoint (hi.union hm).measurableSet.nullMeasurableSet
         intro a b hab
         apply Disjoint.aedisjoint
         apply Disjoint.inf_left; apply Disjoint.inf_right
         change Disjoint ((a : Iso n) '' (I ∪ g '' I)) ((b : Iso n) '' (I ∪ g '' I))
         simp only [image_union,image_image]
         have ab : (a : Iso n) ≠ b := fun h => hab (Subtype.ext h)
         have sep (u v : H) : (u : Iso n) ≠ (v : Iso n)*g := by
           intro e
           have h : (v : Iso n)⁻¹ * u ∈ H := H.mul_mem (H.inv_mem v.2) u.2
           rw [e,inv_mul_cancel_left] at h; exact hout h
         exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨disj_trans hu (incl a.2) (incl b.2) ab,
           disj_trans hu (incl a.2) (G.mul_mem (incl b.2) hg) (sep a b)⟩,
           disjoint_union_right.mpr ⟨disj_trans hu (G.mul_mem (incl a.2) hg) (incl b.2) (Ne.symm (sep b a)),
             disj_trans hu (G.mul_mem (incl a.2) hg) (G.mul_mem (incl b.2) hg) (fun h => ab (mul_right_cancel h))⟩⟩
end LatticeProof
open MeasureTheory Set
open scoped ENNReal Pointwise LatticeProof
namespace LatticeProof
open OMA.S_mo_286567
variable {n : ℕ}

theorem image_domain {G : Subgroup (Iso n)} {U : Set (Eucl n)} {c : ℝ} {O : Eucl n ≃ₗᵢ[ℝ] Eucl n}
    (hc : 0 < c) (e : Eucl n ≃ₜ Eucl n) (he : ∀ x, e x = sim c O x)
    (φ : G →* Iso n) (hinj : Function.Injective φ) (act : ∀ (g : G) x, φ g (e x) = e ((g : Iso n) x))
    (fd : IsFundamentalDomain G U volume) : IsFundamentalDomain φ.range (e '' U) volume := by
  have hq : Measure.QuasiMeasurePreserving e.symm volume volume := by
    refine ⟨e.symm.continuous.measurable,?_⟩
    intro S hS
    rw [e.symm.measurableEmbedding.map_apply]
    have hs : e.symm ⁻¹' S = e '' S := by ext x; exact ⟨fun hx => ⟨e.symm x,hx,e.apply_symm_apply x⟩,fun ⟨y,hy,h⟩ => h ▸ (by simpa using hy)⟩
    rw [hs]
    change volume (e '' S) = 0
    rw [show (e : Eucl n → Eucl n) = sim c O from funext he,sim_volume c hc O,hS,mul_zero]
  let equiv := MonoidHom.ofInjective hinj
  apply fd.image_of_equiv e.toEquiv hq equiv.symm.toEquiv
  intro g x
  change e (((equiv.symm g : G) : Iso n) x) = (g : Iso n) (e x)
  rw [← act]
  exact congrArg (fun z : Iso n => z (e x)) (MonoidHom.apply_ofInjective_symm hinj g)

theorem lower_ratio {G : Subgroup (Iso n)} {U : Set (Eucl n)} {c : ℝ} (O : Eucl n ≃ₗᵢ[ℝ] Eucl n)
    (hn : n ≠ 0) (hd : IsDiscrete G) (hu : IsFundamentalPolytope G U) (hc : 1 < c) (ha : ConjInto G c O) :
    2 ≤ volume (sim c O '' U) / volume U := by
  letI := countable_group G hd
  obtain ⟨e,he⟩ := sim_homeo c (by linarith) O
  obtain ⟨φ,hi,hsub,hact⟩ := conjugation he ha
  letI : Countable φ.range := φ.rangeRestrict_surjective.countable
  have fd := domain hu
  have fd' := image_domain (by linarith : 0 < c) e he φ hi hact fd
  have volI : volume (interior U) = volume U := measure_interior_of_null_frontier ((poly_convex hu.1).addHaar_frontier volume)
  have volA (s : Set (Eucl n)) : volume (e '' s) = ENNReal.ofReal (c^n) * volume s := by
    rw [show (e : Eucl n → Eucl n) = sim c O from funext he,sim_volume c (by linarith) O]
  have vu := poly_positive hu.2.1
  have vf := (poly_compact hu.1).measure_lt_top (μ := volume)
  have gain : (1 : ℝ≥0∞) < ENNReal.ofReal (c^n) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one |>.mpr (one_lt_pow₀ hc hn)
  have strict : volume (interior U) < volume (e '' interior U) := by
    rw [volA,volI]; simpa [mul_comm] using (ENNReal.mul_lt_mul_right vu.ne' vf.ne gain)
  have proper : ¬ G ≤ φ.range := by
    intro rel
    have eq := le_antisymm hsub rel
    rw [eq] at fd'
    exact strict.ne (fd.measure_eq fd')
  obtain ⟨g,hg,hout⟩ := Set.not_subset.mp proper
  have bound := pack_two rfl hu fd' hsub hg hout
  rw [volA,volI] at bound
  rw [sim_volume c (by linarith) O]
  apply (ENNReal.le_div_iff_mul_le (Or.inl vu.ne') (Or.inl vf.ne)).mpr
  simpa [two_mul] using bound
end LatticeProof
open MeasureTheory Set Submodule
open scoped ENNReal Pointwise LatticeProof
namespace LatticeProof
open OMA.S_mo_286567
noncomputable section
variable {n : ℕ}
abbrev shift (v : Eucl n) : Iso n := AffineIsometryEquiv.constVAdd ℝ (Eucl n) v
@[simp] theorem shift_apply (v x : Eucl n) : shift v x = v + x := rfl

def translations (L : Submodule ℤ (Eucl n)) : Subgroup (Iso n) where
  carrier := shift '' (L : Set (Eucl n))
  one_mem' := ⟨0,L.zero_mem,by apply AffineIsometryEquiv.ext; intro x; change 0+x=x; simp⟩
  mul_mem' := by
    rintro _ _ ⟨v,hv,rfl⟩ ⟨w,hw,rfl⟩; refine ⟨v+w,L.add_mem hv hw,?_⟩
    apply AffineIsometryEquiv.ext; intro x; exact add_assoc _ _ _
  inv_mem' := by
    rintro _ ⟨v,hv,rfl⟩; refine ⟨-v,L.neg_mem hv,?_⟩
    apply AffineIsometryEquiv.ext; intro x; apply (shift v).injective
    change v + (-v + x) = (shift v) ((shift v).symm x); simp

abbrev Latt (b : Module.Basis (Fin n) ℝ (Eucl n)) := span ℤ (range b)

theorem orientation (L : Submodule ℤ (Eucl n)) : IsOrientationPreserving (translations L) := by
  rintro _ ⟨v,hv,rfl⟩
  change 0 < LinearMap.det (LinearMap.id : Eucl n →ₗ[ℝ] Eucl n)
  simp

theorem discrete (b : Module.Basis (Fin n) ℝ (Eucl n)) : IsDiscrete (translations (Latt b)) := by
  intro x R
  have h := (ZSpan.setFinite_inter b (Metric.isBounded_closedBall (x := (0 : Eucl n)) (r := R))).image shift
  apply h.subset
  rintro _ ⟨⟨v,hv,rfl⟩,hd⟩
  refine ⟨v,⟨?_,hv⟩,rfl⟩
  simpa [Metric.mem_closedBall,dist_eq_norm, sub_eq_add_neg,add_assoc] using hd

theorem poly_box (b : Module.Basis (Fin n) ℝ (Eucl n)) : IsConvexPolytope (_root_.parallelepiped b) := by
  classical
  have h : (∑ i, ({0,b i} : Set (Eucl n))).Finite := by
    apply Finset.sum_induction (p := Set.Finite)
    · exact fun _ _ => Set.Finite.add
    · exact Set.finite_singleton (0 : Eucl n)
    · intro i _; exact Set.Finite.insert _ (Set.finite_singleton _)
  exact ⟨h.toFinset,by simpa using parallelepiped_eq_convexHull b⟩

theorem box_interior (b : Module.Basis (Fin n) ℝ (Eucl n)) : interior (_root_.parallelepiped b) ⊆ ZSpan.fundamentalDomain b := by
  let e := b.equivFunL.toHomeomorph
  have he : _root_.parallelepiped b = e ⁻¹' (Set.univ.pi fun _ : Fin n => Set.Icc (0 : ℝ) 1) := by
    ext x; rw [parallelepiped_basis_eq]; change (∀ i, b.repr x i ∈ Set.Icc 0 1) ↔ _
    exact Set.mem_univ_pi.symm
  rw [he,← e.preimage_interior,interior_pi_set Set.finite_univ]
  intro x hx i
  have hh := (Set.mem_univ_pi.mp hx) i
  rw [interior_Icc] at hh
  exact ⟨hh.1.le,hh.2⟩
end
end LatticeProof
open MeasureTheory Set Submodule
open scoped ENNReal Pointwise LatticeProof
namespace LatticeProof
open OMA.S_mo_286567
variable {n : ℕ}

theorem cocompact (b : Module.Basis (Fin n) ℝ (Eucl n)) : IsCocompact (translations (Latt b)) := by
  refine ⟨_root_.parallelepiped b,b.parallelepiped.isCompact,?_⟩
  intro x
  obtain ⟨v,hv,_⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain b x
  exact ⟨shift v,⟨v,v.2,rfl⟩, ZSpan.fundamentalDomain_subset_parallelepiped b hv⟩

theorem fundamental (b : Module.Basis (Fin n) ℝ (Eucl n)) :
    IsFundamentalPolytope (translations (Latt b)) (_root_.parallelepiped b) := by
  refine ⟨poly_box b,b.parallelepiped.interior_nonempty,eq_univ_of_forall ?_,?_⟩
  · intro x
    obtain ⟨v,hv,_⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain b x
    apply Set.mem_iUnion.mpr ⟨shift (-v : Latt b),?_⟩
    refine Set.mem_iUnion.mpr ⟨⟨-v,( -v : Latt b).2,rfl⟩,v +ᵥ x,ZSpan.fundamentalDomain_subset_parallelepiped b hv,?_⟩
    change -(v : Eucl n) + ((v : Eucl n) + x) = x; simp
  · rintro _ ⟨v,hv,rfl⟩ hne
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ hh
    let u : Latt b := ⟨v,hv⟩
    have hu : u +ᵥ x ∈ ZSpan.fundamentalDomain b := box_interior b hh
    have hz : (0 : Latt b) +ᵥ x ∈ ZSpan.fundamentalDomain b := by simpa using box_interior b hx
    have e := (ZSpan.exist_unique_vadd_mem_fundamentalDomain b x).unique hu hz
    apply hne
    have vzero : v=0 := congrArg (fun a : Latt b => (a : Eucl n)) e
    subst v; apply AffineIsometryEquiv.ext; intro y; change 0+y=y; simp

theorem compatible (b : Module.Basis (Fin n) ℝ (Eucl n)) (c : ℝ) (O : Eucl n ≃ₗᵢ[ℝ] Eucl n)
    (h : ∀ i, sim c O (b i) ∈ Latt b) : ConjInto (translations (Latt b)) c O := by
  let A : Eucl n →ₗ[ℝ] Eucl n := c • O.toLinearEquiv.toLinearMap
  have hz : Latt b ≤ (Latt b).comap (A.restrictScalars ℤ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩; exact h i
  rintro _ ⟨v,hv,rfl⟩
  refine ⟨shift (A v),⟨A v,hz hv,rfl⟩,?_⟩
  intro x; exact A.map_add v x
end LatticeProof
open MeasureTheory Set Submodule
open scoped ENNReal Pointwise LatticeProof
namespace LatticeProof
open OMA.S_mo_286567
noncomputable section

theorem cyclic_basis (d : ℕ) (c : ℝ) (hc : 0 < c) (wrap : c ^ (d+1) = 2) :
    ∃ (b : Module.Basis (Fin (d+1)) ℝ (Eucl (d+1))) (O : Eucl (d+1) ≃ₗᵢ[ℝ] Eucl (d+1)),
      ∀ i, sim c O (b i) ∈ Latt b := by
  let u := EuclideanSpace.basisFun (Fin (d+1)) ℝ
  let p := finRotate (d+1)
  let O := u.equiv u p
  let b := u.toBasis.unitsSMul (fun i => Units.mk0 (c ^ (i : ℕ)) (pow_ne_zero _ hc.ne'))
  have hb (i : Fin (d+1)) : b i = c^(i : ℕ) • u i := by
    simp [b,Module.Basis.unitsSMul_apply,Units.smul_def]
  have rot (i : Fin (d+1)) : O (u i) = u (p i) := OrthonormalBasis.equiv_apply_basis _ _ _ _
  have hs (i : Fin (d+1)) : sim c O (b i) = c^((i : ℕ)+1) • u (p i) := by
    rw [sim,hb,O.map_smul,rot,smul_smul,pow_succ,mul_comm]
  have mem (i : Fin (d+1)) : b i ∈ Latt b := Submodule.subset_span ⟨i,rfl⟩
  refine ⟨b,O,fun i => ?_⟩
  rw [hs]; by_cases h : i = Fin.last d
  · subst i; simp only [Fin.val_last,wrap]; rw [show p (Fin.last d) = 0 from finRotate_last]
    have h₀ : u 0 = b 0 := by simp [hb]
    rw [h₀,two_smul]; exact add_mem (mem 0) (mem 0)
  · have v : (p i : ℕ) = (i : ℕ)+1 := (coe_finRotate i).trans (if_neg h)
    rw [← v,← hb]; exact mem _

theorem attainable {n : ℕ} (hn : n ≠ 0) : (2 : ℝ≥0∞) ∈ ratios n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  let c : ℝ := (2 : ℝ) ^ (((d + 1 : ℕ) : ℝ)⁻¹)
  have hc : 1 < c := Real.one_lt_rpow (by norm_num) (by positivity)
  have wrap : c^(d+1) = 2 := Real.rpow_inv_natCast_pow (by norm_num) (by omega)
  obtain ⟨b,O,hb⟩ := cyclic_basis d c (by linarith) wrap
  let U := _root_.parallelepiped b
  have hu := fundamental b
  refine ⟨translations (Latt b),U,c,O,⟨discrete b,cocompact b⟩,orientation _,hu,hc,compatible b c O hb,?_⟩
  rw [sim_volume c (by linarith) O,wrap,ENNReal.mul_div_cancel_right (poly_positive hu.2.1).ne' (poly_compact hu.1).measure_lt_top.ne]
  norm_num
end
end LatticeProof
open MeasureTheory Set
open scoped ENNReal Pointwise LatticeProof
namespace LatticeProof
open OMA.S_mo_286567
/-- With the displayed order of conjugation in the question, the admissible family is empty. -/
theorem literal_impossible {n : ℕ} (hn : n ≠ 0) {G : Subgroup (Iso n)} (hd : IsDiscrete G)
    (hco : IsCocompact G) {c : ℝ} (hc : 1 < c) (O : Eucl n ≃ₗᵢ[ℝ] Eucl n) :
    ¬ (∀ g ∈ G, ∃ h ∈ G, ∀ x, g (sim c O x) = sim c O (h x)) := by
  classical
  letI : NeZero n := ⟨hn⟩
  intro contra
  obtain ⟨K,hK,hcover⟩ := hco
  obtain ⟨B,hB⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  obtain ⟨x,hx⟩ := NormedSpace.exists_lt_norm ℝ (Eucl n) B
  obtain ⟨g,hg,hgx⟩ := hcover x
  have hgpos : 0 < ‖g 0‖ := by
    apply norm_pos_iff.mpr; intro eq
    have h := g.isometry.dist_eq x 0
    rw [eq,dist_zero_right,dist_zero_right] at h
    have := hB _ hgx; linarith
  let S : Set (Iso n) := {k | k ∈ G ∧ 0 < ‖k 0‖ ∧ ‖k 0‖ ≤ ‖g 0‖}
  have hfin : S.Finite := (hd 0 ‖g 0‖).subset (fun k hk => ⟨hk.1,by simpa using hk.2.2⟩)
  obtain ⟨k,hk,hmin⟩ := Set.exists_min_image S (fun k : Iso n => ‖k 0‖) hfin ⟨g,hg,hgpos,le_rfl⟩
  obtain ⟨h,hh,he⟩ := contra k hk.1
  have key := congrArg norm (he 0)
  simp [sim,norm_smul,Real.norm_eq_abs,abs_of_pos (lt_trans zero_lt_one hc)] at key
  have hp : 0 < ‖h 0‖ := by by_contra! bad; have := norm_nonneg (h 0); have := hk.2.1; nlinarith
  have hl : ‖h 0‖ < ‖k 0‖ := by nlinarith only [key,mul_pos (sub_pos.mpr hc) hp]
  exact (not_lt_of_ge (hmin h ⟨hh,hp,hl.le.trans hk.2.2⟩)) hl
end LatticeProof
namespace LatticeProof
open OMA.S_mo_286567
open MeasureTheory Set
open scoped ENNReal Pointwise LatticeProof

theorem result {n : ℕ} (hn : n ≠ 0) : IsLeast (ratios n) 2 := by
  refine ⟨attainable hn,?_⟩
  rintro _ ⟨G,U,c,O,⟨hd,_⟩,_,hu,hc,ha,rfl⟩
  exact lower_ratio O hn hd hu hc ha
end LatticeProof

theorem OMA.solution : type_of% @OMA.S_mo_286567.main := by
  intro n hn
  exact LatticeProof.result (by omega)
