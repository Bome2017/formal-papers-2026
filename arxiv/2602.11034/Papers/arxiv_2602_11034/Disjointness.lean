module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: María Isabel Cortez, Till Hauser, "Induced
   dynamics and quasifactors for minimal equicontinuous actions on Stone spaces",
   arXiv:2602.11034, https://arxiv.org/abs/2602.11034. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_11034.Subodometers
public import Papers.arxiv_2602_11034.AlmostPeriodicity

/-!
# Disjointness and Common Factors with Subodometers (`arXiv:2602.11034`)

Formalizes Section 6 and Introduction Theorems 1.4–1.6 of Cortez–Hauser (`arXiv:2602.11034`):
common-factor predicates, finite subodometers, disjointness to subodometers, absence of
nontrivial common factors, scale criteria, and disjointness to all subodometers together with the
`S_3` non-odometer remark.

## Source correspondence

- `main.tex`: Introduction (`195-241`), Section 6 (`1447-1456`),
  Section 6.1 (`1458-1524`), Section 6.2 (`1567-1639`), Section 6.3 (`1643-1677`), Section 6.4
  (`1681-1729`), and Section 6.5 (`1733-1790`).
-/

open Filter Set TopologicalSpace UniformSpace
open scoped Pointwise Topology Uniformity Papers.arxiv_2602_11034

namespace Papers.arxiv_2602_11034

public section

/-! ### Private Transport, Uniformity, and Quotient Helpers -/

@[instance_reducible]
private def instMulActionULift {G X : Type*} [Monoid G] [MulAction G X] : MulAction G (ULift X) :=
  { smul := (· • ·), one_smul := fun x ↦ ULift.ext (one_smul G x.down),
    mul_smul := fun g h x ↦ ULift.ext (mul_smul g h x.down) }

attribute [local instance] instMulActionULift

private instance instContinuousConstSMulULift {G X : Type*} [TopologicalSpace X] [SMul G X]
    [ContinuousConstSMul G X] : ContinuousConstSMul G (ULift X) :=
  ⟨fun g ↦ continuous_induced_rng.mpr ((continuous_const_smul g).comp continuous_uliftDown)⟩

private lemma ulift_areConjugated.{u_w, u_g, u_x} (G : Type u_g) (X : Type u_x)
    [TopologicalSpace X] [SMul G X] : AreConjugated G X (ULift.{u_w} X) :=
  areConjugated_iff.mpr ⟨Homeomorph.ulift.symm, fun _ _ ↦ rfl⟩

private lemma isFactorOf_ulift.{u_w, u_g, u_x, u_y} {G : Type u_g} {X : Type u_x}
    {Y : Type u_y} [TopologicalSpace X] [TopologicalSpace Y] [SMul G X] [SMul G Y]
    (h : IsFactorOf G X Y) : IsFactorOf G X (ULift.{u_w} Y) :=
  h.trans (ulift_areConjugated.{u_w} G Y).isFactorOf

private lemma finite_quot {G : Type*} [Group G] (Γ : Subgroup G) [Γ.FiniteIndex] :
    Finite (G ⧸ Γ) := Subgroup.fintypeQuotientOfFiniteIndex.finite

private lemma smul_mk_eq {G : Type*} [Group G] (Γ : Subgroup G) (g a b : G)
    (h : (g * a)⁻¹ * b ∈ Γ) : g • QuotientGroup.mk (s := Γ) a = QuotientGroup.mk b :=
  QuotientGroup.eq.mpr h

private lemma isFactorOf_refl {G X : Type*} [TopologicalSpace X] [SMul G X] : IsFactorOf G X X :=
  isFactorOf_iff.mpr ⟨id, isFactorMap_iff.mpr
    ⟨continuous_id, Function.surjective_id, fun _ _ ↦ rfl⟩⟩

private lemma isFactorOf_scaleProj {G : Type*} [Group G] {Γ Λ : Subgroup G} (h : Γ ≤ Λ) :
    IsFactorOf G (G ⧸ Γ) (G ⧸ Λ) :=
  isFactorOf_iff.mpr ⟨scaleProj h, isFactorMap_iff.mpr
    ⟨continuous_scaleProj h, surjective_scaleProj h, scaleProj_smul h⟩⟩

private lemma isFactorOf_conjSubgroup {G : Type*} [Group G] (Γ : Subgroup G) [Γ.FiniteIndex]
    (g : G) : IsFactorOf G (G ⧸ Γ) (G ⧸ conjSubgroup Γ g) :=
  (mem_eigenvalues_iff.mp ((isConjugationInvariant_iff.mp (isConjugationInvariant_eigenvalues G
    (G ⧸ Γ))) Γ (mem_eigenvalues_iff.mpr ⟨‹_›, isFactorOf_refl⟩) g)).2

private lemma isMinimal_of_factor {G X Z : Type*} [Monoid G] [TopologicalSpace X]
    [TopologicalSpace Z] [MulAction G X] [MulAction G Z] [MulAction.IsMinimal G X]
    (hXZ : IsFactorOf G X Z) : MulAction.IsMinimal G Z :=
  let ⟨_, hπ⟩ := isFactorOf_iff.mp hXZ; let ⟨hc, hs, he⟩ := isFactorMap_iff.mp hπ
  MulAction.IsMinimal.of_surjective_equivariant (φ := id) hc hs he

private lemma subsingleton_of_factor_subsingleton {G X Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] [SMul G X] [SMul G Z] [Subsingleton X] (hXZ : IsFactorOf G X Z) :
    Subsingleton Z :=
  let ⟨_, hπ⟩ := isFactorOf_iff.mp hXZ; (isFactorMap_iff.mp hπ).2.1.subsingleton

private lemma conjSubgroup_sup {G : Type*} [Group G] (Γ Λ : Subgroup G) (g : G) :
    conjSubgroup (Γ ⊔ Λ) g = conjSubgroup Γ g ⊔ conjSubgroup Λ g := by
  have heq (K : Subgroup G) : conjSubgroup K g = K.map (MulAut.conj g).toMonoidHom := by
    ext x; simp only [mem_conjSubgroup_iff, Subgroup.mem_map]
    exact ⟨fun h ↦ ⟨_, h, by rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group⟩,
      fun ⟨_, hy, hyx⟩ ↦ by subst hyx; simpa [MulAut.conj_apply, mul_assoc] using hy⟩
  simpa only [heq] using Subgroup.map_sup Γ Λ (MulAut.conj g).toMonoidHom

private lemma subsingleton_quotient_iff {G : Type*} [Group G] {Γ : Subgroup G} :
    Subsingleton (G ⧸ Γ) ↔ Γ = ⊤ :=
  ⟨fun h ↦ eq_top_iff.mpr fun g _ ↦ by
      simpa using QuotientGroup.eq.mp (h.elim (QuotientGroup.mk (s := Γ) 1) (QuotientGroup.mk g)),
   fun h ↦ ⟨fun a b ↦ Quotient.inductionOn₂ a b fun _ _ ↦
     QuotientGroup.eq.mpr (h ▸ Subgroup.mem_top _)⟩⟩

private lemma eq_top_of_subsingleton_ulift_quot.{u_w, u_g} {G : Type u_g} [Group G]
    {Δ : Subgroup G} (h : Subsingleton (ULift.{u_w} (G ⧸ Δ))) : Δ = ⊤ :=
  subsingleton_quotient_iff.mp ⟨fun a b ↦ congrArg ULift.down (h.elim (ULift.up a) (ULift.up b))⟩

@[reducible]
private noncomputable def compactUniformSpace (Z : Type*) [TopologicalSpace Z] [CompactSpace Z]
    [T2Space Z] : UniformSpace Z :=
  uniformSpaceOfCompactR1.replaceTopology (TopologicalSpace.ext_nhds fun z ↦
    (uniformSpaceOfCompactR1.nhds_eq_comap_uniformity z).trans
      (@nhds_eq_comap_uniformity Z uniformSpaceOfCompactR1 z).symm)

private lemma top_mem_eigenvalues (G Z : Type*) [Group G] [TopologicalSpace Z] [Nonempty Z]
    [MulAction G Z] : (⊤ : Subgroup G) ∈ eigenvalues G Z :=
  mem_eigenvalues_iff.mpr ⟨inferInstance, isFactorOf_iff.mpr ⟨fun _ ↦ QuotientGroup.mk 1,
    isFactorMap_iff.mpr ⟨continuous_const, fun q ↦ Quotient.inductionOn q fun _ ↦
      ⟨‹Nonempty Z›.some, QuotientGroup.eq.mpr trivial⟩,
      fun _ _ ↦ (QuotientGroup.eq.mpr trivial).symm⟩⟩⟩

private lemma quotient_factor_of_inv_rel {G Y : Type*} [Group G] [UniformSpace Y] [CompactSpace Y]
    [MulAction G Y] [MulAction.IsMinimal G Y] (y₀ : Y) {R : Set (Y × Y)} (hR : R ∈ 𝓤 Y)
    (hReq : Equivalence fun a b : Y ↦ (a, b) ∈ R)
    (hRinv : ∀ g : G, ∀ ⦃a b : Y⦄, (a, b) ∈ R → (g • a, g • b) ∈ R) :
    ∃ (Γ : Subgroup G) (_ : Γ.FiniteIndex) (π : Y → G ⧸ Γ),
      IsFactorMap G π ∧ ∀ y₁ y₂ : Y, π y₁ = π y₂ → (y₁, y₂) ∈ R := by
  let s : Setoid Y := ⟨fun a b ↦ (a, b) ∈ R, hReq⟩
  have _ : DiscreteTopology (Quotient s) := discreteTopology_iff_isOpen_singleton.mpr fun q ↦
    Quotient.inductionOn q fun _ ↦ isOpen_coinduced.mpr <| isOpen_iff_mem_nhds.mpr fun b hb ↦
      Filter.mem_of_superset (mem_nhds_left b hR) fun _ hz ↦
        Quotient.sound (hReq.symm (hReq.trans (hReq.symm (Quotient.eq.mp hb)) hz))
  have _ : Finite (Quotient s) := finite_of_compact_of_discrete
  let _ := MulAction.quotientAction hRinv; have _ := MulAction.isMinimal_quotient hRinv
  let q₀ := Quotient.mk s y₀; let Γ := MulAction.stabilizer G q₀
  have _ := finiteIndex_stabilizer_of_finite (G := G) q₀; have _ := finite_quot Γ
  obtain ⟨ι, hι, _⟩ := (exists_conjugacy_iff_stabilizer_eq q₀
    (QuotientGroup.mk (s := Γ) 1)).mpr (MulAction.stabilizer_quotient Γ).symm
  exact ⟨Γ, ‹_›, ι ∘ Quotient.mk s, isFactorMap_iff.mpr ⟨ι.continuous.comp continuous_quotient_mk',
    ι.surjective.comp Quotient.mk_surjective, fun g y ↦ ((isConjugacy_iff.mp hι) g _).symm ▸
      congrArg ι (MulAction.quotientAction_smul_mk hRinv g y).symm⟩,
    fun _ _ h ↦ Quotient.exact (ι.injective h)⟩

/-! ### Common-Factor Predicates and Disjointness Invariance -/

/-- `(X, G)` and `(Y, G)` have no nontrivial common compact Hausdorff factor in universe `u_z`. -/
def HasNoNontrivialCommonFactor.{u_z, u_g, u_x, u_y} (G : Type u_g) (X : Type u_x) (Y : Type u_y)
    [Monoid G] [TopologicalSpace X] [TopologicalSpace Y] [SMul G X] [SMul G Y] : Prop :=
  ∀ (Z : Type u_z) [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [MulAction G Z]
    [ContinuousConstSMul G Z], IsFactorOf G X Z → IsFactorOf G Y Z → Subsingleton Z

/-- Definitional unfolding of `HasNoNontrivialCommonFactor`. -/
theorem hasNoNontrivialCommonFactor_def.{u_z, u_g, u_x, u_y} (G : Type u_g) (X : Type u_x)
    (Y : Type u_y) [Monoid G] [TopologicalSpace X] [TopologicalSpace Y] [SMul G X] [SMul G Y] :
    HasNoNontrivialCommonFactor.{u_z, u_g, u_x, u_y} G X Y = ∀ (Z : Type u_z) [TopologicalSpace Z]
      [CompactSpace Z] [T2Space Z] [MulAction G Z] [ContinuousConstSMul G Z],
      IsFactorOf G X Z → IsFactorOf G Y Z → Subsingleton Z := by rfl

/-- Characterization of `HasNoNontrivialCommonFactor`. -/
@[simp] theorem hasNoNontrivialCommonFactor_iff.{u_z, u_g, u_x, u_y} {G : Type u_g} {X : Type u_x}
    {Y : Type u_y} [Monoid G] [TopologicalSpace X] [TopologicalSpace Y] [SMul G X] [SMul G Y] :
    HasNoNontrivialCommonFactor.{u_z, u_g, u_x, u_y} G X Y ↔ ∀ (Z : Type u_z) [TopologicalSpace Z]
      [CompactSpace Z] [T2Space Z] [MulAction G Z] [ContinuousConstSMul G Z],
      IsFactorOf G X Z → IsFactorOf G Y Z → Subsingleton Z := Iff.rfl

/-- `(X, G)` and `(Y, G)` have no nontrivial common finite Hausdorff factor in universe `u_z`. -/
def HasNoNontrivialCommonFiniteFactor.{u_z, u_g, u_x, u_y} (G : Type u_g) (X : Type u_x)
    (Y : Type u_y) [Monoid G] [TopologicalSpace X] [TopologicalSpace Y] [SMul G X] [SMul G Y] :
    Prop :=
  ∀ (Z : Type u_z) [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [Finite Z] [MulAction G Z]
    [ContinuousConstSMul G Z], IsFactorOf G X Z → IsFactorOf G Y Z → Subsingleton Z

/-- Definitional unfolding of `HasNoNontrivialCommonFiniteFactor`. -/
theorem hasNoNontrivialCommonFiniteFactor_def.{u_z, u_g, u_x, u_y} (G : Type u_g) (X : Type u_x)
    (Y : Type u_y) [Monoid G] [TopologicalSpace X] [TopologicalSpace Y] [SMul G X] [SMul G Y] :
    HasNoNontrivialCommonFiniteFactor.{u_z, u_g, u_x, u_y} G X Y = ∀ (Z : Type u_z)
      [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [Finite Z] [MulAction G Z]
      [ContinuousConstSMul G Z], IsFactorOf G X Z → IsFactorOf G Y Z → Subsingleton Z := by rfl

/-- Characterization of `HasNoNontrivialCommonFiniteFactor`. -/
@[simp] theorem hasNoNontrivialCommonFiniteFactor_iff.{u_z, u_g, u_x, u_y} {G : Type u_g}
    {X : Type u_x} {Y : Type u_y} [Monoid G] [TopologicalSpace X] [TopologicalSpace Y] [SMul G X]
    [SMul G Y] : HasNoNontrivialCommonFiniteFactor.{u_z, u_g, u_x, u_y} G X Y ↔ ∀ (Z : Type u_z)
      [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [Finite Z] [MulAction G Z]
      [ContinuousConstSMul G Z], IsFactorOf G X Z → IsFactorOf G Y Z → Subsingleton Z := Iff.rfl

/-- Having no nontrivial common factor implies having no nontrivial common finite factor. -/
theorem HasNoNontrivialCommonFactor.hasNoNontrivialCommonFiniteFactor.{u_z, u_g, u_x, u_y}
    {G : Type u_g} {X : Type u_x} {Y : Type u_y} [Monoid G] [TopologicalSpace X]
    [TopologicalSpace Y] [SMul G X] [SMul G Y]
    (h : HasNoNontrivialCommonFactor.{u_z, u_g, u_x, u_y} G X Y) :
    HasNoNontrivialCommonFiniteFactor.{u_z, u_g, u_x, u_y} G X Y := fun Z _ _ _ _ _ _ ↦ h Z

private lemma exists_factor_ulift_of_nontrivial.{u_w, u_g, u_z} {G : Type u_g} {Z : Type u_z}
    [Monoid G] [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [MulAction G Z]
    [ContinuousConstSMul G Z] {z₁ z₂ : Z} (hne : z₁ ≠ z₂) :
    ∃ (K : Type (max u_g u_w)) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K)
      (_ : MulAction G K) (_ : ContinuousConstSMul G K),
      IsFactorOf G Z K ∧ ¬ Subsingleton K ∧ (Finite Z → Finite K) := by
  obtain ⟨f, hf0, hf1, _⟩ := exists_continuous_zero_one_of_isClosed (isClosed_singleton (x := z₁))
    (isClosed_singleton (x := z₂)) (Set.disjoint_singleton.mpr hne)
  let Φ : Z → (G → ℝ) := fun z g ↦ f (g • z)
  have hΦc : Continuous Φ := continuous_pi fun g ↦ f.continuous.comp (continuous_const_smul g)
  have hΦeq (h : G) (z : Z) : Φ (h • z) = fun g ↦ Φ z (g * h) :=
    funext fun g ↦ show f (g • (h • z)) = f ((g * h) • z) by rw [mul_smul]
  let _ : MulAction G (Set.range Φ) :=
    { smul := fun h p ↦ ⟨fun g ↦ p.1 (g * h), ⟨h • p.2.choose, by rw [hΦeq, p.2.choose_spec]⟩⟩
      one_smul := fun p ↦ Subtype.ext (funext fun g ↦ show p.1 (g * 1) = p.1 g by rw [mul_one])
      mul_smul := fun a b p ↦ Subtype.ext (funext fun g ↦
        show p.1 (g * (a * b)) = p.1 (g * a * b) by rw [mul_assoc]) }
  have _ : ContinuousConstSMul G (Set.range Φ) := ⟨fun h ↦ continuous_induced_rng.mpr
    (continuous_pi fun g ↦ (continuous_apply (g * h)).comp continuous_subtype_val)⟩
  have _ : CompactSpace (Set.range Φ) := isCompact_iff_compactSpace.mp (isCompact_range hΦc)
  refine ⟨ULift.{u_w} (Set.range Φ), inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, isFactorOf_ulift.{u_w} (isFactorOf_iff.mpr ⟨Set.rangeFactorization Φ,
      isFactorMap_iff.mpr ⟨hΦc.subtype_mk _, Set.rangeFactorization_surjective,
        fun h z ↦ Subtype.ext (hΦeq h z)⟩⟩), fun hsub ↦ by
      have hv := congrArg (fun p : ULift.{u_w} (Set.range Φ) ↦ p.down.1 1)
        (hsub.elim (ULift.up ⟨Φ z₁, z₁, rfl⟩) (ULift.up ⟨Φ z₂, z₂, rfl⟩))
      change Φ z₁ 1 = Φ z₂ 1 at hv; simp only [Φ, one_smul, hf0 rfl, hf1 rfl] at hv
      exact zero_ne_one hv, fun _ ↦ let _ := Set.finite_range Φ; inferInstance⟩

/-- Testing common factors in `Type (max u_g u_w)` suffices for any universe `u_z`. -/
theorem HasNoNontrivialCommonFactor.subsingleton_of_isFactorOf.{u_w, u_z, u_g, u_x, u_y}
    {G : Type u_g} {X : Type u_x} {Y : Type u_y} {Z : Type u_z} [Monoid G] [TopologicalSpace X]
    [TopologicalSpace Y] [SMul G X] [SMul G Y] [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    [MulAction G Z] [ContinuousConstSMul G Z]
    (h : HasNoNontrivialCommonFactor.{max u_g u_w, u_g, u_x, u_y} G X Y)
    (hXZ : IsFactorOf G X Z) (hYZ : IsFactorOf G Y Z) : Subsingleton Z := by
  by_contra hnt; obtain ⟨_, _, hne⟩ := not_subsingleton_iff_nontrivial.mp hnt
  obtain ⟨K, _, _, _, _, _, hZK, hKnt, _⟩ := exists_factor_ulift_of_nontrivial.{u_w} (G := G) hne
  exact hKnt (h K (hXZ.trans hZK) (hYZ.trans hZK))

/-- Universe transfer for `HasNoNontrivialCommonFactor`. -/
theorem HasNoNontrivialCommonFactor.to_any_univ.{u_w, u_z, u_g, u_x, u_y} {G : Type u_g}
    {X : Type u_x} {Y : Type u_y} [Monoid G] [TopologicalSpace X] [TopologicalSpace Y]
    [SMul G X] [SMul G Y] (h : HasNoNontrivialCommonFactor.{max u_g u_w, u_g, u_x, u_y} G X Y) :
    HasNoNontrivialCommonFactor.{u_z, u_g, u_x, u_y} G X Y :=
  fun _ _ _ _ _ _ hXZ hYZ ↦ h.subsingleton_of_isFactorOf hXZ hYZ

/-- Testing common finite factors in `Type (max u_g u_w)` suffices for any universe `u_z`. -/
theorem HasNoNontrivialCommonFiniteFactor.subsingleton_of_isFactorOf.{u_w, u_z, u_g, u_x, u_y}
    {G : Type u_g} {X : Type u_x} {Y : Type u_y} {Z : Type u_z} [Monoid G] [TopologicalSpace X]
    [TopologicalSpace Y] [SMul G X] [SMul G Y] [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    [Finite Z] [MulAction G Z] [ContinuousConstSMul G Z]
    (h : HasNoNontrivialCommonFiniteFactor.{max u_g u_w, u_g, u_x, u_y} G X Y)
    (hXZ : IsFactorOf G X Z) (hYZ : IsFactorOf G Y Z) : Subsingleton Z := by
  by_contra hnt; obtain ⟨_, _, hne⟩ := not_subsingleton_iff_nontrivial.mp hnt
  obtain ⟨K, _, _, _, _, _, hZK, hKnt, hKf⟩ := exists_factor_ulift_of_nontrivial.{u_w} (G := G) hne
  have _ := hKf inferInstance; exact hKnt (h K (hXZ.trans hZK) (hYZ.trans hZK))

/-- Disjoint minimal compact Hausdorff actions have no nontrivial common factor. -/
theorem MulAction.AreDisjoint.hasNoNontrivialCommonFactor.{u_z, u_g, u_x, u_y} {G : Type u_g}
    {X : Type u_x} {Y : Type u_y} [Monoid G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MulAction G X] [ContinuousConstSMul G X]
    [MulAction.IsMinimal G X] [MulAction G Y] [ContinuousConstSMul G Y] [MulAction.IsMinimal G Y]
    (hdisj : MulAction.AreDisjoint G X Y) :
    HasNoNontrivialCommonFactor.{u_z, u_g, u_x, u_y} G X Y := by
  intro Z _ _ _ _ _ hXZ hYZ
  rcases isEmpty_or_nonempty X with _ | hX; · exact subsingleton_of_factor_subsingleton hXZ
  rcases isEmpty_or_nonempty Y with _ | _; · exact subsingleton_of_factor_subsingleton hYZ
  obtain ⟨πX, hπX⟩ := isFactorOf_iff.mp hXZ; obtain ⟨πY, hπY⟩ := isFactorOf_iff.mp hYZ
  obtain ⟨cX, sX, eX⟩ := isFactorMap_iff.mp hπX; obtain ⟨cY, sY, eY⟩ := isFactorMap_iff.mp hπY
  have _ : Nonempty Z := ⟨πX hX.some⟩; have _ := isMinimal_of_factor hXZ
  exact MulAction.subsingleton_of_areDisjoint_self
    ((hdisj.of_factor_left cX sX eX).of_factor_right cY sY eY)

/-- Factor persistence of disjointness on the right via `IsFactorOf`. -/
theorem MulAction.AreDisjoint.of_isFactorOf_right {G X Y Z : Type*} [Monoid G]
    [TopologicalSpace X] [CompactSpace X] [Nonempty X] [T2Space X] [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] [TopologicalSpace Z] [T2Space Z] [MulAction G X]
    [ContinuousConstSMul G X] [MulAction.IsMinimal G X] [MulAction G Y] [ContinuousConstSMul G Y]
    [MulAction.IsMinimal G Y] [MulAction G Z] [ContinuousConstSMul G Z]
    (hdisj : MulAction.AreDisjoint G X Y) (hYZ : IsFactorOf G Y Z) : MulAction.AreDisjoint G X Z :=
  let ⟨_, hπ⟩ := isFactorOf_iff.mp hYZ; let ⟨c, s, eq⟩ := isFactorMap_iff.mp hπ
  hdisj.of_factor_right c s eq

/-- Factor persistence of disjointness on the left via `IsFactorOf`. -/
theorem MulAction.AreDisjoint.of_isFactorOf_left {G X Y Z : Type*} [Monoid G]
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y] [CompactSpace Y]
    [Nonempty Y] [T2Space Y] [TopologicalSpace Z] [T2Space Z] [MulAction G X]
    [ContinuousConstSMul G X] [MulAction.IsMinimal G X] [MulAction G Y] [ContinuousConstSMul G Y]
    [MulAction.IsMinimal G Y] [MulAction G Z] [ContinuousConstSMul G Z]
    (hdisj : MulAction.AreDisjoint G X Y) (hXZ : IsFactorOf G X Z) : MulAction.AreDisjoint G Z Y :=
  let ⟨_, hπ⟩ := isFactorOf_iff.mp hXZ; let ⟨c, s, eq⟩ := isFactorMap_iff.mp hπ
  hdisj.of_factor_left c s eq

/-- Invariance of `MulAction.AreDisjoint` under conjugacy in the first factor. -/
theorem MulAction.AreDisjoint.of_areConjugated_left {G X X' Y : Type*} [TopologicalSpace X]
    [TopologicalSpace X'] [TopologicalSpace Y] [SMul G X] [SMul G X'] [SMul G Y]
    (hXX' : AreConjugated G X X') (hdisj : MulAction.AreDisjoint G X Y) :
    MulAction.AreDisjoint G X' Y := by
  obtain ⟨φ, hφ⟩ := areConjugated_iff.mp hXX'; rw [MulAction.areDisjoint_iff] at hdisj ⊢
  intro J hJ; obtain ⟨hJcl, hJinv, hJfst, hJsnd⟩ := MulAction.isTopologicalJoining_iff.mp hJ
  let e := φ.prodCongr (Homeomorph.refl Y)
  have hpre : e ⁻¹' J = Set.univ := hdisj <| MulAction.isTopologicalJoining_iff.mpr
    ⟨hJcl.preimage e.continuous, fun g ↦ by
        rintro _ ⟨⟨x, y⟩, hxJ, rfl⟩; change (φ (g • x), g • y) ∈ J
        rw [hφ]; exact hJinv g ⟨(φ x, y), hxJ, rfl⟩,
      Set.eq_univ_of_forall fun x ↦ let ⟨⟨_, y⟩, hx, h⟩ := hJfst ▸ Set.mem_univ (φ x)
        ⟨(x, y), by dsimp [e]; simpa [← h] using hx, rfl⟩,
      Set.eq_univ_of_forall fun y ↦ let ⟨⟨x', _⟩, hx, h⟩ := hJsnd ▸ Set.mem_univ y
        ⟨(φ.symm x', y), by dsimp [e]; simpa [← h] using hx, rfl⟩⟩
  exact Set.eq_univ_of_forall fun p ↦
    by simpa using (hpre ▸ Set.mem_univ (e.symm p) : e.symm p ∈ e ⁻¹' J)

/-- Invariance of `MulAction.AreDisjoint` under conjugacy in the second factor. -/
theorem MulAction.AreDisjoint.of_areConjugated_right {G X Y Y' : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Y'] [SMul G X] [SMul G Y] [SMul G Y']
    (hYY' : AreConjugated G Y Y') (hdisj : MulAction.AreDisjoint G X Y) :
    MulAction.AreDisjoint G X Y' :=
  (MulAction.AreDisjoint.of_areConjugated_left hYY' hdisj.symm).symm

/-- Conjugacy congruence for `MulAction.AreDisjoint`. -/
theorem areDisjoint_congr {G X X' Y Y' : Type*} [TopologicalSpace X] [TopologicalSpace X']
    [TopologicalSpace Y] [TopologicalSpace Y'] [SMul G X] [SMul G X'] [SMul G Y] [SMul G Y']
    (hXX' : AreConjugated G X X') (hYY' : AreConjugated G Y Y') :
    MulAction.AreDisjoint G X Y ↔ MulAction.AreDisjoint G X' Y' :=
  ⟨fun h ↦ MulAction.AreDisjoint.of_areConjugated_right hYY'
      (MulAction.AreDisjoint.of_areConjugated_left hXX' h),
   fun h ↦ MulAction.AreDisjoint.of_areConjugated_right hYY'.symm
      (MulAction.AreDisjoint.of_areConjugated_left hXX'.symm h)⟩

/-- Invariance of `HasNoNontrivialCommonFactor` under conjugacy in both factors. -/
theorem hasNoNontrivialCommonFactor_congr.{u_z, u_g, u_x, u_x', u_y, u_y'} {G : Type u_g}
    {X : Type u_x} {X' : Type u_x'} {Y : Type u_y} {Y' : Type u_y'} [Monoid G]
    [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y] [TopologicalSpace Y']
    [SMul G X] [SMul G X'] [SMul G Y] [SMul G Y'] (hXX' : AreConjugated G X X')
    (hYY' : AreConjugated G Y Y') :
    HasNoNontrivialCommonFactor.{u_z, u_g, u_x, u_y} G X Y ↔
      HasNoNontrivialCommonFactor.{u_z, u_g, u_x', u_y'} G X' Y' :=
  ⟨fun h Z _ _ _ _ _ h1 h2 ↦ h Z (hXX'.isFactorOf.trans h1) (hYY'.isFactorOf.trans h2),
   fun h Z _ _ _ _ _ h1 h2 ↦ h Z (hXX'.symm.isFactorOf.trans h1) (hYY'.symm.isFactorOf.trans h2)⟩

/-! ### Section 6.1: Finite Subodometers -/

/-- Two coset actions `(G ⧸ Γ, G)` and `(G ⧸ Λ, G)` are disjoint if and only if `Γ * Λ = univ`. -/
theorem areDisjoint_quotient_iff {G : Type*} [Group G] (Γ Λ : Subgroup G) :
    MulAction.AreDisjoint G (G ⧸ Γ) (G ⧸ Λ) ↔ (Γ : Set G) * (Λ : Set G) = Set.univ := by
  rw [MulAction.areDisjoint_iff]; refine ⟨fun hdisj ↦ Set.eq_univ_of_forall fun g ↦ ?_, ?_⟩
  · let p₀ : (G ⧸ Γ) × (G ⧸ Λ) := (QuotientGroup.mk 1, QuotientGroup.mk 1)
    have hJ : MulAction.IsTopologicalJoining G (MulAction.orbit G p₀) :=
      MulAction.isTopologicalJoining_iff.mpr ⟨isClosed_discrete _,
        fun g ↦ by rintro _ ⟨_, ⟨h, rfl⟩, rfl⟩; exact ⟨g * h, mul_smul g h p₀⟩,
        Set.eq_univ_of_forall fun q ↦ Quotient.inductionOn q fun k ↦
          ⟨k • p₀, ⟨k, rfl⟩, congrArg _ (mul_one k)⟩,
        Set.eq_univ_of_forall fun q ↦ Quotient.inductionOn q fun k ↦
          ⟨k • p₀, ⟨k, rfl⟩, congrArg _ (mul_one k)⟩⟩
    obtain ⟨h, hh⟩ := (hdisj hJ).symm ▸ Set.mem_univ (QuotientGroup.mk 1, QuotientGroup.mk g)
    have hh1 : QuotientGroup.mk (s := Γ) h = QuotientGroup.mk 1 := by
      simpa [p₀] using congrArg Prod.fst hh
    exact ⟨h, by simpa using QuotientGroup.eq.mp hh1.symm, h⁻¹ * g,
      QuotientGroup.eq.mp (by simpa [p₀] using congrArg Prod.snd hh), mul_inv_cancel_left h g⟩
  · intro hmul J hJ; obtain ⟨_, hJinv, hJfst, _⟩ := MulAction.isTopologicalJoining_iff.mp hJ
    obtain ⟨⟨_, q₂⟩, hqJ, hq₁⟩ := hJfst.symm ▸ Set.mem_univ (QuotientGroup.mk (s := Γ) 1)
    dsimp only at hq₁; subst hq₁; obtain ⟨x, rfl⟩ := Quotient.exists_rep q₂
    obtain ⟨γ, hγ, _, hl, hxl⟩ := Set.mem_mul.mp (hmul.symm ▸ Set.mem_univ x)
    have hp₀J : (QuotientGroup.mk (s := Γ) 1, QuotientGroup.mk (s := Λ) 1) ∈ J := by
      simpa [smul_mk_eq Γ γ⁻¹ 1 1 (by simpa using hγ), smul_mk_eq Λ γ⁻¹ x 1
        (by simpa [← hxl, mul_assoc] using hl)] using hJinv γ⁻¹ ⟨_, hqJ, rfl⟩
    refine Set.eq_univ_of_forall fun ⟨a, b⟩ ↦ ?_
    obtain ⟨g, rfl⟩ := Quotient.exists_rep a; obtain ⟨g', rfl⟩ := Quotient.exists_rep b
    obtain ⟨h, hh, _, hh', hgg'⟩ := Set.mem_mul.mp (hmul.symm ▸ Set.mem_univ (g⁻¹ * g'))
    simpa [smul_mk_eq Γ (g * h) 1 g (by simpa using Γ.inv_mem hh), smul_mk_eq Λ (g * h) 1 g'
      (by simpa [mul_assoc, ← hgg'] using hh')] using hJinv (g * h) ⟨_, hp₀J, rfl⟩

/-- Sufficient condition in any universe `u_z`: if `conjSubgroup Γ g ⊔ Λ = ⊤` for all `g : G`,
then `(G ⧸ Γ, G)` and `(G ⧸ Λ, G)` have no nontrivial common factor in `Type u_z`. -/
theorem hasNoNontrivialCommonFactor_quotient_of_forall_sup_eq_top.{u_z, u_g} {G : Type u_g}
    [Group G] (Γ Λ : Subgroup G) [Γ.FiniteIndex] (hsup : ∀ g : G, conjSubgroup Γ g ⊔ Λ = ⊤) :
    HasNoNontrivialCommonFactor.{u_z, u_g, u_g, u_g} G (G ⧸ Γ) (G ⧸ Λ) := by
  intro Z _ _ _ _ _ hΓZ hΛZ
  obtain ⟨π₁, hπ₁⟩ := isFactorOf_iff.mp hΓZ; obtain ⟨π₂, hπ₂⟩ := isFactorOf_iff.mp hΛZ
  obtain ⟨_, hπ₁s, hπ₁eq⟩ := isFactorMap_iff.mp hπ₁; obtain ⟨_, _, hπ₂eq⟩ := isFactorMap_iff.mp hπ₂
  have _ := finite_quot Γ; have _ : Finite Z := Finite.of_surjective π₁ hπ₁s
  have _ := isMinimal_of_factor hΓZ; let z : Z := π₂ (QuotientGroup.mk 1)
  obtain ⟨_, hy, g, hgy⟩ := (MulAction.dense_orbit G
    (π₁ (QuotientGroup.mk 1))).inter_open_nonempty {z} (isOpen_discrete _) ⟨z, rfl⟩
  have h1 : g • π₁ (QuotientGroup.mk 1) = z := hgy.trans (Set.mem_singleton_iff.mp hy)
  have hz_eq : z = π₁ (QuotientGroup.mk g) := by
    rw [← h1, ← hπ₁eq]; exact congrArg π₁ (congrArg QuotientGroup.mk (mul_one g))
  have hstab : MulAction.stabilizer G z = ⊤ := eq_top_iff.mpr <| (hsup g).symm ▸ sup_le
    (fun x hx ↦ by rw [MulAction.mem_stabilizer_iff, hz_eq, ← hπ₁eq,
      smul_mk_eq Γ x g g (by simpa [mul_assoc] using Γ.inv_mem (mem_conjSubgroup_iff.mp hx))])
    (fun x hx ↦ by rw [MulAction.mem_stabilizer_iff]; dsimp [z]; rw [← hπ₂eq,
      smul_mk_eq Λ x 1 1 (by simpa using Λ.inv_mem hx)])
  have huniv : (Set.univ : Set Z) ⊆ {z} := (MulAction.dense_orbit G z).closure_eq ▸
    closure_minimal (fun _ ⟨k, hk⟩ ↦ hk ▸ MulAction.mem_stabilizer_iff.mp
      (hstab ▸ Subgroup.mem_top k)) isClosed_singleton
  exact ⟨fun a b ↦ (huniv (Set.mem_univ a)).trans (huniv (Set.mem_univ b)).symm⟩

/-- Two finite coset actions `(G ⧸ Γ, G)` and `(G ⧸ Λ, G)` have no nontrivial common factor if and
only if `conjSubgroup Γ g ⊔ Λ = ⊤` for all `g : G`. -/
theorem hasNoNontrivialCommonFactor_quotient_iff.{u_w, u_g} {G : Type u_g} [Group G]
    (Γ Λ : Subgroup G) [Γ.FiniteIndex] [Λ.FiniteIndex] :
    HasNoNontrivialCommonFactor.{max u_g u_w, u_g, u_g, u_g} G (G ⧸ Γ) (G ⧸ Λ) ↔
      ∀ g : G, conjSubgroup Γ g ⊔ Λ = ⊤ := by
  refine ⟨fun h g ↦ ?_, hasNoNontrivialCommonFactor_quotient_of_forall_sup_eq_top Γ Λ⟩
  let Δ := conjSubgroup Γ g ⊔ Λ; have _ : Δ.FiniteIndex := Subgroup.finiteIndex_of_le le_sup_right
  have _ := finite_quot Δ
  exact eq_top_of_subsingleton_ulift_quot (h (ULift.{u_w} (G ⧸ Δ))
    (isFactorOf_ulift ((isFactorOf_conjSubgroup Γ g).trans (isFactorOf_scaleProj le_sup_left)))
    (isFactorOf_ulift (isFactorOf_scaleProj le_sup_right)))

/-- When either `Γ` or `Λ` is normal of finite index, disjointness, `Γ * Λ = univ`, `Γ ⊔ Λ = ⊤`,
and having no nontrivial common factor for `(G ⧸ Γ, G)` and `(G ⧸ Λ, G)` are all equivalent. -/
theorem areDisjoint_quotient_iff_of_normal.{u_w, u_g} {G : Type u_g} [Group G] (Γ Λ : Subgroup G)
    [Γ.FiniteIndex] [Λ.FiniteIndex] (hnorm : Γ.Normal ∨ Λ.Normal) :
    List.TFAE
      [ MulAction.AreDisjoint G (G ⧸ Γ) (G ⧸ Λ), (Γ : Set G) * (Λ : Set G) = Set.univ,
        Γ ⊔ Λ = ⊤,
        HasNoNontrivialCommonFactor.{max u_g u_w, u_g, u_g, u_g} G (G ⧸ Γ) (G ⧸ Λ) ] := by
  have hmul_sup : (Γ : Set G) * (Λ : Set G) = ((Γ ⊔ Λ : Subgroup G) : Set G) :=
    hnorm.elim (fun _ ↦ (Subgroup.normal_mul Γ Λ).symm) fun _ ↦ (Subgroup.mul_normal Γ Λ).symm
  tfae_have 1 ↔ 2 := areDisjoint_quotient_iff Γ Λ
  tfae_have 2 ↔ 3 := hmul_sup ▸ ⟨fun h ↦ eq_top_iff.mpr fun g _ ↦
    SetLike.mem_coe.mp (h ▸ Set.mem_univ g), fun h ↦ by rw [h]; rfl⟩
  tfae_have 3 ↔ 4 := by
    rw [hasNoNontrivialCommonFactor_quotient_iff.{u_w}]
    rcases hnorm with hΓ | hΛ
    · simp only [(normal_iff_forall_conjSubgroup Γ).mp hΓ]; exact ⟨fun h _ ↦ h, fun h ↦ h 1⟩
    · refine ⟨fun h g ↦ ?_, fun h ↦ by simpa using h 1⟩
      rw [← (normal_iff_forall_conjSubgroup Λ).mp hΛ g, ← conjSubgroup_sup, h]; ext x; simp
  tfae_finish

/-! ### Section 6.2: Disjointness to Subodometers -/

/-- For a minimal compact action `(X, G)`, point `x : X`, and finite-index normal subgroup
`Γ ≤ G`, `B := closure (orbit Γ x)` is clopen and `Γ ≤ stabilizer G B ∈ eigenvalues G X`. -/
theorem lem_preparationForDisjointnessCharacterization {G X : Type*} [Group G]
    [TopologicalSpace X] [CompactSpace X] [MulAction G X] [ContinuousConstSMul G X]
    [MulAction.IsMinimal G X] (x : X) (Γ : Subgroup G) [Γ.Normal] [Γ.FiniteIndex] :
    let B := closure (MulAction.orbit Γ x)
    IsClopen B ∧ Γ ≤ MulAction.stabilizer G B ∧ MulAction.stabilizer G B ∈ eigenvalues G X := by
  intro B; have hBmin := MulAction.isMinimalSet_closure_orbit_of_finiteIndex_normal Γ x
  have hΓle : Γ ≤ MulAction.stabilizer G B := fun γ hγ ↦ MulAction.mem_stabilizer_iff.mpr <|
    Subset.antisymm (fun _ ⟨_, hb, h⟩ ↦ h ▸ hBmin.smul_mem ⟨γ, hγ⟩ hb)
      (fun b hb ↦ ⟨γ⁻¹ • b, hBmin.smul_mem ⟨γ⁻¹, Γ.inv_mem hγ⟩ hb, smul_inv_smul γ b⟩)
  let Q := {C : Set X | MulAction.IsMinimalSet Γ C}
  let _ : TopologicalSpace Q := ⊥; have _ : DiscreteTopology Q := ⟨rfl⟩
  have _ : Finite Q :=
    (MulAction.finite_setOf_isMinimalSet_of_finiteIndex_normal (X := X) Γ).to_subtype
  let _ : MulAction G Q :=
    { smul := fun g C ↦ ⟨g • (C : Set X), C.2.smul_of_normal g⟩
      one_smul := fun _ ↦ Subtype.ext (one_smul G _)
      mul_smul := fun g h _ ↦ Subtype.ext (mul_smul g h _) }
  have _ : ContinuousConstSMul G Q := ⟨fun _ ↦ continuous_of_discreteTopology⟩
  let π : X → Q := fun y ↦ ⟨closure (MulAction.orbit Γ y),
    MulAction.isMinimalSet_closure_orbit_of_finiteIndex_normal Γ y⟩
  have hπc : Continuous π := continuous_discrete_rng.mpr fun C ↦ (by
    ext y; exact ⟨fun h ↦ h ▸ subset_closure (MulAction.mem_orbit_self y),
      fun hy ↦ Subtype.ext (C.2.closure_orbit_eq hy)⟩ : π ⁻¹' {C} = (C : Set X)) ▸
    C.2.isClopen_of_finiteIndex_normal.isOpen
  have hπs : Function.Surjective π :=
    fun C ↦ let ⟨y, hy⟩ := C.2.nonempty; ⟨y, Subtype.ext (C.2.closure_orbit_eq hy)⟩
  have hπeq (g : G) (y : X) : π (g • y) = g • π y := Subtype.ext <|
    ((MulAction.isMinimalSet_closure_orbit_of_finiteIndex_normal Γ y).smul_of_normal
      g).closure_orbit_eq ⟨y, subset_closure (MulAction.mem_orbit_self y), rfl⟩
  have _ := MulAction.IsMinimal.of_surjective_equivariant (φ := id) hπc hπs hπeq
  have hstab_eq : MulAction.stabilizer G (π x) = MulAction.stabilizer G B := by
    ext g; simp only [MulAction.mem_stabilizer_iff, Subtype.ext_iff, π]; rfl
  have _ : (MulAction.stabilizer G B).FiniteIndex := Subgroup.finiteIndex_of_le hΓle
  exact ⟨hBmin.isClopen_of_finiteIndex_normal, hΓle, mem_eigenvalues_iff.mpr ⟨‹_›,
    (isFactorOf_iff.mpr ⟨π, isFactorMap_iff.mpr ⟨hπc, hπs, hπeq⟩⟩).of_areConjugated
      (hstab_eq ▸ areConjugated_quotient_stabilizer (π x))⟩⟩

/-- **Disjointness Characterization (`the:disjointnessCharacterization`)**: five-way equivalence
for disjointness between a minimal action `(X, G)` and a subodometer `(Y, G)`. -/
theorem tfae_disjointness_subodometer.{u_w, u_g, u_x, u_y} {G : Type u_g} {X : Type u_x}
    {Y : Type u_y} [Group G] [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    [MulAction G X] [ContinuousConstSMul G X] [MulAction.IsMinimal G X] [UniformSpace Y]
    [MulAction G Y] (hY : IsSubodometer G Y) :
    List.TFAE
      [ MulAction.AreDisjoint G X Y,
        ∀ (Z : Type (max u_g u_w)) [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
          [MulAction G Z] [ContinuousConstSMul G Z],
          Finite Z → IsFactorOf G X Z → MulAction.AreDisjoint G Z Y,
        ∀ (Z' : Type (max u_g u_w)) [TopologicalSpace Z'] [CompactSpace Z'] [T2Space Z']
          [MulAction G Z'] [ContinuousConstSMul G Z'],
          Finite Z' → IsFactorOf G Y Z' → MulAction.AreDisjoint G X Z',
        ∀ (Z Z' : Type (max u_g u_w)) [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
          [MulAction G Z] [ContinuousConstSMul G Z] [TopologicalSpace Z'] [CompactSpace Z']
          [T2Space Z'] [MulAction G Z'] [ContinuousConstSMul G Z'],
          Finite Z → IsFactorOf G X Z → Finite Z' → IsFactorOf G Y Z' →
            MulAction.AreDisjoint G Z Z',
        ∀ Λ ∈ eigenvalues G X, ∀ Γ ∈ eigenvalues G Y, (Λ : Set G) * (Γ : Set G) = Set.univ ] := by
  obtain ⟨_, _, _, hYne, _, _⟩ := isSubodometer_iff.mp hY
  tfae_have 1 → 2 := fun hXY Z _ _ _ _ _ _ hXZ ↦ MulAction.AreDisjoint.of_isFactorOf_left hXY hXZ
  tfae_have 2 → 4 := fun h Z Z' _ _ _ _ _ _ _ _ _ _ hZf hXZ _ hYZ' ↦
    let ⟨π, _⟩ := isFactorOf_iff.mp hXZ; have _ : Nonempty Z := ⟨π ‹Nonempty X›.some⟩
    have _ := isMinimal_of_factor hXZ; MulAction.AreDisjoint.of_isFactorOf_right (h Z hZf hXZ) hYZ'
  tfae_have 4 → 5 := fun h Λ hΛ Γ hΓ ↦ by
    obtain ⟨_, hXΛ⟩ := mem_eigenvalues_iff.mp hΛ; obtain ⟨_, hYΓ⟩ := mem_eigenvalues_iff.mp hΓ
    have _ := finite_quot Λ; have _ := finite_quot Γ
    have hΛu := ulift_areConjugated.{u_w} G (G ⧸ Λ); have hΓu := ulift_areConjugated.{u_w} G (G ⧸ Γ)
    exact (areDisjoint_quotient_iff Λ Γ).mp ((areDisjoint_congr hΛu hΓu).mpr
      (h _ _ inferInstance (hXΛ.of_areConjugated hΛu) inferInstance (hYΓ.of_areConjugated hΓu)))
  tfae_have 5 → 3 := fun h Z' _ _ _ _ _ _ hYZ' ↦ by
    let ⟨π', _⟩ := isFactorOf_iff.mp hYZ'; have _ : Nonempty Z' := ⟨π' hYne.some⟩
    have _ := isMinimal_of_factor hYZ'; let z₀ : Z' := ‹Nonempty Z'›.some
    let Γ := MulAction.stabilizer G z₀
    have _ := finiteIndex_stabilizer_of_finite (G := G) z₀; have _ := finite_quot Γ
    have hZ'Γ : AreConjugated G Z' (G ⧸ Γ) := areConjugated_quotient_stabilizer z₀
    refine MulAction.AreDisjoint.of_areConjugated_right hZ'Γ.symm <|
      MulAction.areDisjoint_iff.mpr fun J hJ ↦ ?_
    obtain ⟨hJcl, hJinv, _, hJsnd⟩ := MulAction.isTopologicalJoining_iff.mp hJ
    obtain ⟨⟨x₀, _⟩, hx₀J, hq₀⟩ := hJsnd.symm ▸ Set.mem_univ (QuotientGroup.mk (s := Γ) 1)
    dsimp only at hq₀; subst hq₀; let N := Γ.normalCore
    have _ := Subgroup.finiteIndex_normalCore Γ
    let B := closure (MulAction.orbit N x₀); let Λ := MulAction.stabilizer G B
    obtain ⟨hBcl, _, hΛeig⟩ := lem_preparationForDisjointnessCharacterization x₀ N
    have hBJ : ∀ x ∈ B, (x, QuotientGroup.mk (s := Γ) 1) ∈ J := closure_minimal (by
      rintro _ ⟨⟨γ, hγ⟩, rfl⟩
      simpa [smul_mk_eq Γ γ 1 1 (by simpa using Γ.inv_mem (Subgroup.normalCore_le Γ hγ))]
        using hJinv γ ⟨_, hx₀J, rfl⟩) (hJcl.preimage (continuous_id.prodMk continuous_const))
    have _ := (mem_eigenvalues_iff.mp hΛeig).1; have _ := finite_quot Λ
    have hmin := MulAction.isMinimal_prod_iff_areDisjoint.mpr ((areDisjoint_quotient_iff Λ Γ).mpr
      (h Λ hΛeig Γ (mem_eigenvalues_iff.mpr ⟨‹_›, hYZ'.of_areConjugated hZ'Γ⟩)))
    refine Set.eq_univ_of_forall fun ⟨x, y⟩ ↦ ?_
    obtain ⟨_, hkx, k₁, rfl⟩ := (MulAction.dense_orbit G x).inter_open_nonempty B hBcl.isOpen
      ⟨x₀, subset_closure (MulAction.mem_orbit_self x₀)⟩
    obtain ⟨g₂, rfl⟩ := Quotient.exists_rep y
    obtain ⟨_, hqh, h_el, heqh⟩ := (hmin.dense_orbit (QuotientGroup.mk (s := Λ) 1,
      QuotientGroup.mk (s := Γ) 1)).inter_open_nonempty
      {(QuotientGroup.mk k₁⁻¹, QuotientGroup.mk g₂)} (isOpen_discrete _) ⟨_, rfl⟩
    have heq := heqh.trans (Set.mem_singleton_iff.mp hqh)
    have hmemB : h_el⁻¹ • x ∈ B := by
      simpa [mul_smul, MulAction.mem_stabilizer_iff.mp (QuotientGroup.eq.mp
        (by simpa using congrArg Prod.fst heq))] using
        Set.smul_mem_smul_set (a := h_el⁻¹ * k₁⁻¹) hkx
    simpa [smul_inv_smul, show h_el • QuotientGroup.mk (s := Γ) 1 = QuotientGroup.mk g₂ from
      by simpa [mul_one] using congrArg Prod.snd heq] using hJinv h_el ⟨_, hBJ _ hmemB, rfl⟩
  tfae_have 3 → 1 := fun h ↦ MulAction.isMinimal_prod_iff_areDisjoint.mp ⟨fun ⟨x₀, y₀⟩ ↦
    dense_iff_inter_open.mpr fun W hWo ⟨⟨x₁, y₁⟩, hW⟩ ↦ by
      obtain ⟨U, V, hUo, hVo, hx₁U, hy₁V, hUVW⟩ := isOpen_prod_iff.mp hWo x₁ y₁ hW
      obtain ⟨ε, hε, hεV⟩ :=
        Filter.mem_comap.mp (nhds_eq_comap_uniformity (x := y₁) ▸ hVo.mem_nhds hy₁V)
      obtain ⟨R, hR, hRε, _, hReq, hRinv⟩ :=
        (isSubodometer_iff_basis_invariant_eqRel G Y).mp hY ε hε
      obtain ⟨Γ, _, π₀, hπ₀, hπ₀R⟩ := quotient_factor_of_inv_rel y₀ hR hReq hRinv
      have _ := finite_quot Γ
      have hYfac := isFactorOf_ulift.{u_w} (isFactorOf_iff.mpr ⟨π₀, hπ₀⟩)
      have _ := isMinimal_of_factor hYfac
      obtain ⟨_, ⟨hgx, hgy⟩, g, rfl⟩ := ((MulAction.isMinimal_prod_iff_areDisjoint.mpr
        (h _ inferInstance hYfac)).dense_orbit (x₀, ULift.up (π₀ y₀))).inter_open_nonempty
        (U ×ˢ {ULift.up (π₀ y₁)}) (hUo.prod (isOpen_discrete _)) ⟨(x₁, _), hx₁U, rfl⟩
      have hgy' := (congrArg ULift.up ((isFactorMap_iff.mp hπ₀).2.2 g y₀)).trans hgy
      exact ⟨g • (x₀, y₀), hUVW ⟨hgx, hεV (hRε (hReq.symm
        (hπ₀R (g • y₀) y₁ (ULift.up_injective hgy'))))⟩, ⟨g, rfl⟩⟩⟩
  tfae_finish

/-! ### Section 6.3: Common Factors with Subodometers -/

/-- If `Λ ⊔ Γ = ⊤` for all `Λ ∈ eigenvalues G X` and `Γ ∈ eigenvalues G Y`, then `X` and the
subodometer `Y` share no nontrivial common factor in any universe `u_z`. -/
theorem HasNoNontrivialCommonFactor.of_eigenvalues_sup_eq_top.{u_z, u_g, u_x, u_y} {G : Type u_g}
    {X : Type u_x} {Y : Type u_y} [Group G] [TopologicalSpace X] [MulAction G X]
    [UniformSpace Y] [MulAction G Y] (hY : IsSubodometer G Y)
    (hsup : ∀ Λ ∈ eigenvalues G X, ∀ Γ ∈ eigenvalues G Y, Λ ⊔ Γ = ⊤) :
    HasNoNontrivialCommonFactor.{u_z, u_g, u_x, u_y} G X Y := by
  intro Z _ _ _ _ _ hXZ hYZ; let _ : UniformSpace Z := compactUniformSpace Z
  have hZsub := IsSubodometer.of_isFactorOf hY hYZ
  obtain ⟨_, _, _, _, _, _⟩ := isSubodometer_iff.mp hZsub
  by_contra hnt; obtain ⟨z₁, z₂, hne⟩ := not_subsingleton_iff_nontrivial.mp hnt
  obtain ⟨ε, hε, hεne⟩ :=
    Filter.mem_comap.mp (nhds_eq_comap_uniformity (x := z₁) ▸ isOpen_ne.mem_nhds hne)
  obtain ⟨R, hR, hRε, _, hReq, hRinv⟩ := (isSubodometer_iff_basis_invariant_eqRel G Z).mp hZsub ε hε
  obtain ⟨Γ, _, π, hπ, hπR⟩ := quotient_factor_of_inv_rel z₁ hR hReq hRinv
  let hZΓ := isFactorOf_iff.mpr ⟨π, hπ⟩
  have htop : Γ = ⊤ := by
    simpa using hsup Γ (mem_eigenvalues_iff.mpr ⟨‹_›, hXZ.trans hZΓ⟩)
      Γ (mem_eigenvalues_iff.mpr ⟨‹_›, hYZ.trans hZΓ⟩)
  exact hεne (hRε (hπR z₁ z₂ ((subsingleton_quotient_iff.mpr htop).elim _ _))) rfl

/-- **Common Factor Characterization (`the:characterizationNNCFsubodometers`)**: four-way
equivalence for absence of nontrivial common factors between `(X, G)` and `(Y, G)`. -/
theorem tfae_noNontrivialCommonFactor_subodometer.{u_w, u_g, u_x, u_y} {G : Type u_g}
    {X : Type u_x} {Y : Type u_y} [Group G] [TopologicalSpace X] [Nonempty X] [MulAction G X]
    [UniformSpace Y] [MulAction G Y] (hY : IsSubodometer G Y) :
    List.TFAE
      [ HasNoNontrivialCommonFactor.{max u_g u_w, u_g, u_x, u_y} G X Y,
        HasNoNontrivialCommonFiniteFactor.{max u_g u_w, u_g, u_x, u_y} G X Y,
        ∀ Λ ∈ eigenvalues G X, ∀ Γ ∈ eigenvalues G Y, Λ ⊔ Γ = ⊤,
        eigenvalues G X ∩ eigenvalues G Y = {⊤} ] := by
  have _ : Nonempty Y := (isSubodometer_iff.mp hY).2.2.2.1
  tfae_have 1 → 2 := fun h ↦ h.hasNoNontrivialCommonFiniteFactor
  tfae_have 2 → 3 := fun h Λ hΛ Γ hΓ ↦ by
    obtain ⟨_, hXΛ⟩ := mem_eigenvalues_iff.mp hΛ; obtain ⟨_, hYΓ⟩ := mem_eigenvalues_iff.mp hΓ
    let Δ := Λ ⊔ Γ; have _ : Δ.FiniteIndex := Subgroup.finiteIndex_of_le le_sup_left
    have _ := finite_quot Δ
    exact eq_top_of_subsingleton_ulift_quot
      (h (ULift.{u_w} (G ⧸ Δ)) (isFactorOf_ulift (hXΛ.trans (isFactorOf_scaleProj le_sup_left)))
        (isFactorOf_ulift (hYΓ.trans (isFactorOf_scaleProj le_sup_right))))
  tfae_have 3 → 4 := fun h ↦ Set.eq_singleton_iff_unique_mem.mpr
    ⟨⟨top_mem_eigenvalues G X, top_mem_eigenvalues G Y⟩, fun Γ ⟨a, b⟩ ↦ by simpa using h Γ a Γ b⟩
  tfae_have 4 → 3 := fun h Λ hΛ Γ hΓ ↦ by
    have _ : Λ.FiniteIndex := (mem_eigenvalues_iff.mp hΛ).1
    have _ : (Λ ⊔ Γ).FiniteIndex := Subgroup.finiteIndex_of_le le_sup_left
    exact Set.mem_singleton_iff.mp (h ▸ ⟨(isUpwardClosed_iff.mp
        (isUpwardClosed_eigenvalues G X)) Λ hΛ (Λ ⊔ Γ) ‹_› le_sup_left,
      (isUpwardClosed_iff.mp (isUpwardClosed_eigenvalues G Y)) Γ hΓ (Λ ⊔ Γ) ‹_› le_sup_right⟩)
  tfae_have 3 → 1 := fun h ↦ HasNoNontrivialCommonFactor.of_eigenvalues_sup_eq_top hY h
  tfae_finish

/-! ### Section 6.4: Common Factors and Disjointness via Scales -/

private lemma subsingleton_of_emptyScale {G Y : Type*} [Group G] [UniformSpace Y] [MulAction G Y]
    {S : Set (Subgroup G)} (hSne : ¬ S.Nonempty)
    (hYS : AreConjugated G Y (SubodometerLimit G S)) : Subsingleton Y := by
  rw [Set.not_nonempty_iff_eq_empty] at hSne; obtain ⟨φ, _⟩ := areConjugated_iff.mp hYS
  exact ⟨fun a b ↦ φ.injective (SubodometerLimit.ext_coord fun ⟨_, h⟩ ↦ by simp [hSne] at h)⟩

private lemma eigenvalues_eq_eigenhull_of_scale {G Y : Type*} [Group G] [UniformSpace Y]
    [MulAction G Y] (hY : IsSubodometer G Y) {S : Set (Subgroup G)} (hS : IsScale S)
    (hSne : S.Nonempty) (hYS : AreConjugated G Y (SubodometerLimit G S)) :
    eigenvalues G Y = eigenhull S ∧ S ⊆ eigenvalues G Y :=
  let h := (isGeneratedByScale_iff_eigenvalues_eq_eigenhull hY hS hSne).mp hYS
  ⟨h, h ▸ subset_eigenhull (isScale_iff.mp hS).1⟩

/-- Disjointness between minimal `(X, G)` and a subodometer `(Y, G)` generated by scale `S`
is equivalent to `Λ * Γ = univ` for all `Λ ∈ eigenvalues G X` and `Γ ∈ S`. -/
theorem areDisjoint_iff_mul_eq_univ_of_scale {G X Y : Type*} [Group G] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [Nonempty X] [MulAction G X] [ContinuousConstSMul G X]
    [MulAction.IsMinimal G X] [UniformSpace Y] [MulAction G Y] (hY : IsSubodometer G Y)
    {S : Set (Subgroup G)} (hS : IsScale S) (hYS : AreConjugated G Y (SubodometerLimit G S)) :
    MulAction.AreDisjoint G X Y ↔
      ∀ Λ ∈ eigenvalues G X, ∀ Γ ∈ S, (Λ : Set G) * (Γ : Set G) = Set.univ := by
  by_cases hSne : S.Nonempty
  · obtain ⟨heig, hSsub⟩ := eigenvalues_eq_eigenhull_of_scale hY hS hSne hYS
    have hiff := (tfae_disjointness_subodometer.{0, _, _, _} (X := X) hY).out 1 5; rw [hiff]
    refine ⟨fun h Λ hΛ Γ hΓ ↦ h Λ hΛ Γ (hSsub hΓ), fun h Λ hΛ Γ hΓ ↦ ?_⟩
    obtain ⟨_, Γ', hΓ'S, g, hle⟩ := mem_eigenhull_iff.mp (heig ▸ hΓ)
    have _ := (mem_eigenvalues_iff.mp hΛ).1; have _ := (isScale_iff.mp hS).1 Γ' hΓ'S
    have _ := finite_quot Λ; have _ := finite_quot Γ'
    exact (areDisjoint_quotient_iff Λ Γ).mp (MulAction.AreDisjoint.of_isFactorOf_right
      ((areDisjoint_quotient_iff Λ Γ').mpr (h Λ hΛ Γ' hΓ'S))
      ((isFactorOf_conjSubgroup Γ' g).trans (isFactorOf_scaleProj hle)))
  · have _ := subsingleton_of_emptyScale hSne hYS
    exact ⟨fun _ _ _ Γ hΓ ↦ absurd ⟨Γ, hΓ⟩ hSne,
      fun _ ↦ MulAction.areDisjoint_of_subsingleton_right _ _ _⟩

/-- Absence of nontrivial common factors between minimal `(X, G)` and a subodometer `(Y, G)`
generated by scale `S` is equivalent to `Λ ⊔ Γ = ⊤` for all `Λ ∈ eigenvalues G X` and `Γ ∈ S`. -/
theorem hasNoNontrivialCommonFactor_iff_sup_eq_top_of_scale.{u_w, u_g, u_x, u_y} {G : Type u_g}
    {X : Type u_x} {Y : Type u_y} [Group G] [TopologicalSpace X] [Nonempty X] [MulAction G X]
    [UniformSpace Y] [MulAction G Y] (hY : IsSubodometer G Y) {S : Set (Subgroup G)}
    (hS : IsScale S) (hYS : AreConjugated G Y (SubodometerLimit G S)) :
    HasNoNontrivialCommonFactor.{max u_g u_w, u_g, u_x, u_y} G X Y ↔
      ∀ Λ ∈ eigenvalues G X, ∀ Γ ∈ S, Λ ⊔ Γ = ⊤ := by
  by_cases hSne : S.Nonempty
  · obtain ⟨heig, hSsub⟩ := eigenvalues_eq_eigenhull_of_scale hY hS hSne hYS
    have hiff :=
      (tfae_noNontrivialCommonFactor_subodometer.{u_w, u_g, u_x, u_y} (X := X) hY).out 1 3
    rw [hiff]; refine ⟨fun h Λ hΛ Γ hΓ ↦ h Λ hΛ Γ (hSsub hΓ), fun h Λ hΛ Γ hΓ ↦ ?_⟩
    obtain ⟨_, Γ', hΓ'S, g, hle⟩ := mem_eigenhull_iff.mp (heig ▸ hΓ)
    have hct : conjSubgroup (conjSubgroup Λ g⁻¹ ⊔ Γ') g = ⊤ := by
      rw [h _ ((isConjugationInvariant_iff.mp (isConjugationInvariant_eigenvalues G X)) Λ hΛ g⁻¹)
        Γ' hΓ'S]; ext x; simp
    rw [conjSubgroup_sup, conjSubgroup_conjSubgroup, mul_inv_cancel, conjSubgroup_one] at hct
    exact eq_top_iff.mpr (hct ▸ sup_le le_sup_left (hle.trans le_sup_right))
  · have _ := subsingleton_of_emptyScale hSne hYS
    exact ⟨fun _ _ _ Γ hΓ ↦ absurd ⟨Γ, hΓ⟩ hSne,
      fun _ _ _ _ _ _ _ _ hYZ ↦ subsingleton_of_factor_subsingleton hYZ⟩

/-- Disjointness between two subodometers `(X, G)` and `(Y, G)` generated by scales `S'` and `S`
is equivalent to `Λ * Γ = univ` for all `Λ ∈ S'` and `Γ ∈ S`. -/
theorem areDisjoint_iff_mul_eq_univ_of_scales {G X Y : Type*} [Group G] [UniformSpace X]
    [MulAction G X] [UniformSpace Y] [MulAction G Y] (hX : IsSubodometer G X)
    (hY : IsSubodometer G Y) {S' S : Set (Subgroup G)} (hS' : IsScale S')
    (hXS' : AreConjugated G X (SubodometerLimit G S')) (hS : IsScale S)
    (hYS : AreConjugated G Y (SubodometerLimit G S)) :
    MulAction.AreDisjoint G X Y ↔ ∀ Λ ∈ S', ∀ Γ ∈ S, (Λ : Set G) * (Γ : Set G) = Set.univ := by
  obtain ⟨_, _, _, _, _, _⟩ := isSubodometer_iff.mp hX
  by_cases hS'ne : S'.Nonempty
  · obtain ⟨heig', hS'sub⟩ := eigenvalues_eq_eigenhull_of_scale hX hS' hS'ne hXS'
    rw [areDisjoint_iff_mul_eq_univ_of_scale hY hS hYS]
    refine ⟨fun h Λ hΛ Γ hΓ ↦ h Λ (hS'sub hΛ) Γ hΓ, fun h Λ' hΛ' Γ hΓ ↦ ?_⟩
    obtain ⟨_, Λ, hΛS', g, hle⟩ := mem_eigenhull_iff.mp (heig' ▸ hΛ')
    have _ := (isScale_iff.mp hS').1 Λ hΛS'; have _ := (isScale_iff.mp hS).1 Γ hΓ
    have _ := finite_quot Λ; have _ := finite_quot Γ
    exact (areDisjoint_quotient_iff Λ' Γ).mp (MulAction.AreDisjoint.of_isFactorOf_left
      ((areDisjoint_quotient_iff Λ Γ).mpr (h Λ hΛS' Γ hΓ))
      ((isFactorOf_conjSubgroup Λ g).trans (isFactorOf_scaleProj hle)))
  · have _ := subsingleton_of_emptyScale hS'ne hXS'
    exact ⟨fun _ Λ hΛ _ _ ↦ absurd ⟨Λ, hΛ⟩ hS'ne,
      fun _ ↦ MulAction.areDisjoint_of_subsingleton_left G X Y⟩

/-- Absence of nontrivial common factors between two subodometers `(X, G)` and `(Y, G)`
generated by scales `S'` and `S` is equivalent to `conjSubgroup Λ g ⊔ Γ = ⊤` for all `Λ ∈ S'`,
`Γ ∈ S`, and `g : G`. -/
theorem hasNoNontrivialCommonFactor_iff_conj_sup_eq_top_of_scales.{u_w, u_g, u_x, u_y}
    {G : Type u_g} {X : Type u_x} {Y : Type u_y} [Group G] [UniformSpace X] [MulAction G X]
    [UniformSpace Y] [MulAction G Y] (hX : IsSubodometer G X) (hY : IsSubodometer G Y)
    {S' S : Set (Subgroup G)} (hS' : IsScale S')
    (hXS' : AreConjugated G X (SubodometerLimit G S')) (hS : IsScale S)
    (hYS : AreConjugated G Y (SubodometerLimit G S)) :
    HasNoNontrivialCommonFactor.{max u_g u_w, u_g, u_x, u_y} G X Y ↔
      ∀ Λ ∈ S', ∀ Γ ∈ S, ∀ g : G, conjSubgroup Λ g ⊔ Γ = ⊤ := by
  obtain ⟨_, _, _, _, _, _⟩ := isSubodometer_iff.mp hX
  by_cases hS'ne : S'.Nonempty
  · obtain ⟨heig', hS'sub⟩ := eigenvalues_eq_eigenhull_of_scale hX hS' hS'ne hXS'
    rw [hasNoNontrivialCommonFactor_iff_sup_eq_top_of_scale.{u_w, u_g, u_x, u_y} hY hS hYS]
    refine ⟨fun h Λ hΛ Γ hΓ g ↦ h _ ((isConjugationInvariant_iff.mp
        (isConjugationInvariant_eigenvalues G X)) Λ (hS'sub hΛ) g) Γ hΓ, fun h Λ' hΛ' Γ hΓ ↦ ?_⟩
    obtain ⟨_, Λ, hΛS', g, hle⟩ := mem_eigenhull_iff.mp (heig' ▸ hΛ')
    exact eq_top_iff.mpr ((h Λ hΛS' Γ hΓ g) ▸ sup_le (hle.trans le_sup_left) le_sup_right)
  · have _ := subsingleton_of_emptyScale hS'ne hXS'
    exact ⟨fun _ Λ hΛ _ _ _ ↦ absurd ⟨Λ, hΛ⟩ hS'ne,
      fun _ _ _ _ _ _ _ hXZ _ ↦ subsingleton_of_factor_subsingleton hXZ⟩

/-- A minimal compact Hausdorff action `(X, G)` is disjoint from an odometer `(Y, G)` if and only
if they share no nontrivial common factor. -/
theorem areDisjoint_iff_hasNoNontrivialCommonFactor_of_isOdometer.{u_w, u_g, u_x, u_y}
    {G : Type u_g} {X : Type u_x} {Y : Type u_y} [Group G] [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [Nonempty X] [MulAction G X] [ContinuousConstSMul G X] [MulAction.IsMinimal G X]
    [UniformSpace Y] [MulAction G Y] (hY : IsOdometer G Y) :
    MulAction.AreDisjoint G X Y ↔
      HasNoNontrivialCommonFactor.{max u_g u_w, u_g, u_x, u_y} G X Y := by
  have hYsub := (isOdometer_iff.mp hY).1; obtain ⟨_, _, _, _, _, _⟩ := isSubodometer_iff.mp hYsub
  refine ⟨fun h ↦ MulAction.AreDisjoint.hasNoNontrivialCommonFactor h, fun h ↦ ?_⟩
  obtain ⟨S, hS, hSN, hYS⟩ := ((isOdometer_tfae hYsub).out 1 2).mp hY
  have hsup := (hasNoNontrivialCommonFactor_iff_sup_eq_top_of_scale.{u_w} hYsub hS hYS).mp h
  refine (areDisjoint_iff_mul_eq_univ_of_scale hYsub hS hYS).mpr fun Λ hΛ Γ hΓ ↦ ?_
  have _ : Γ.Normal := hSN Γ hΓ; rw [← Subgroup.mul_normal Λ Γ, hsup Λ hΛ Γ hΓ]; rfl

/-! ### Section 6.5: Disjointness to All Subodometers and `S_3` Remark -/

private lemma subsingleton_of_finite_isFactorOf_connected_mef {G X Z : Type*} [Group G]
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MulAction G X] [MulAction.IsMinimal G X]
    (hconn : ConnectedSpace (MulAction.MaximalEquicontinuousFactor G X)) [TopologicalSpace Z]
    [CompactSpace Z] [T2Space Z] [MulAction G Z] (hZf : Finite Z) (hXZ : IsFactorOf G X Z) :
    Subsingleton Z := by
  rcases isEmpty_or_nonempty Z with _ | _; · exact inferInstance
  obtain ⟨π, hπ⟩ := isFactorOf_iff.mp hXZ; obtain ⟨hπc, hπs, hπeq⟩ := isFactorMap_iff.mp hπ
  have _ := isMinimal_of_factor hXZ; let _ : UniformSpace Z := compactUniformSpace Z
  have _ := (isSubodometer_iff.mp (isSubodometer_of_finite G Z)).2.2.2.2.2
  have hZconn : ConnectedSpace Z := connectedSpace_iff_univ.mpr <|
    (MulAction.surjective_maximalEquicontinuousFactorLift hπc hπs hπeq).range_eq ▸
      isConnected_range (MulAction.continuous_maximalEquicontinuousFactorLift hπc hπeq)
  exact ⟨fun a b ↦ (Set.mem_singleton_iff.mp (((connectedSpace_iff_clopen.mp hZconn).2 {a}
    ⟨isClosed_discrete _, isOpen_discrete _⟩ |>.resolve_left
    (Set.singleton_nonempty a).ne_empty).symm ▸ Set.mem_univ b)).symm⟩

/-- If `MaximalEquicontinuousFactor G X` is connected, then `(X, G)` is disjoint from every
subodometer `(Y, G)` in any universe `u_y`. -/
theorem areDisjoint_of_connectedSpace_maximalEquicontinuousFactor {G X Y : Type*} [Group G]
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X] [MulAction G X]
    [ContinuousConstSMul G X] [MulAction.IsMinimal G X] [UniformSpace Y] [MulAction G Y]
    (hY : IsSubodometer G Y)
    (hconn : ConnectedSpace (MulAction.MaximalEquicontinuousFactor G X)) :
    MulAction.AreDisjoint G X Y := by
  refine ((tfae_disjointness_subodometer.{0, _, _, _} (X := X) hY).out 2 1).mp ?_
  intro Z _ _ _ _ _ hZf hXZ
  have _ := subsingleton_of_finite_isFactorOf_connected_mef hconn hZf hXZ
  exact MulAction.areDisjoint_of_subsingleton_left G Z Y

/-- **Disjointness to All Subodometers (`the:characterizationDisjointnessToSubodometers`)**:
six-way equivalence classifying minimal compact Hausdorff actions `(X, G)` disjoint from all
subodometers. -/
theorem tfae_disjointness_to_all_subodometers.{u_w, u_g, u_x} {G : Type u_g} {X : Type u_x}
    [Group G] [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X] [MulAction G X]
    [ContinuousConstSMul G X] [MulAction.IsMinimal G X] :
    List.TFAE
      [ ∀ (Y : Type (max u_g u_w)) [UniformSpace Y] [MulAction G Y],
          IsSubodometer G Y → MulAction.AreDisjoint G X Y,
        ∀ (Y : Type (max u_g u_w)) [UniformSpace Y] [MulAction G Y],
          IsOdometer G Y → MulAction.AreDisjoint G X Y,
        ∀ (Y : Type (max u_g u_w)) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
          [MulAction G Y] [ContinuousConstSMul G Y],
          Finite Y → Nonempty Y → MulAction.IsMinimal G Y → MulAction.AreDisjoint G X Y,
        ∀ (Y : Type (max u_g u_w)) [UniformSpace Y] [MulAction G Y],
          IsOdometer G Y → Finite Y → MulAction.AreDisjoint G X Y,
        ∀ (Y : Type (max u_g u_w)) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
          [MulAction G Y] [ContinuousConstSMul G Y],
          Finite Y → IsFactorOf G X Y → Subsingleton Y,
        ConnectedSpace (MulAction.MaximalEquicontinuousFactor G X) ] := by
  tfae_have 1 → 2 := fun h Y _ _ hYo ↦ h Y (isOdometer_iff.mp hYo).1
  tfae_have 2 → 4 := fun h Y _ _ hYo _ ↦ h Y hYo
  tfae_have 1 → 3 := fun h Y _ _ _ _ _ _ _ _ ↦
    let _ : UniformSpace Y := compactUniformSpace Y; h Y (isSubodometer_of_finite G Y)
  tfae_have 3 → 4 := fun h Y _ _ hYo hYf ↦
    let ⟨_, _, _, hYne, hYmin, _⟩ := isSubodometer_iff.mp (isOdometer_iff.mp hYo).1
    h Y hYf hYne hYmin
  tfae_have 4 → 1 := fun h Y _ _ hY ↦
    ((tfae_disjointness_subodometer.{u_w, u_g, u_x, max u_g u_w} (X := X) hY).out 5 1).mp
      fun Λ hΛ Γ hΓ ↦ by
        obtain ⟨_, hXΛ⟩ := mem_eigenvalues_iff.mp hΛ; obtain ⟨_, _⟩ := mem_eigenvalues_iff.mp hΓ
        let N := Γ.normalCore; have _ : N.FiniteIndex := Subgroup.finiteIndex_normalCore Γ
        have _ := finite_quot N; let Z := ULift.{u_w} (G ⧸ N)
        have hNu := ulift_areConjugated.{u_w} G (G ⧸ N)
        have _ := isMinimal_of_factor hNu.isFactorOf; let _ : Group Z := Equiv.ulift.group
        have _ : IsTopologicalGroup Z :=
          { continuous_mul := continuous_of_discreteTopology,
            continuous_inv := continuous_of_discreteTopology }
        have hZodo : IsOdometer G Z := isOdometer_iff.mpr ⟨isSubodometer_of_finite G Z,
          isGroupRotation_iff.mpr ⟨‹_›, ‹_›,
            ⟨⟨fun g ↦ ULift.up (QuotientGroup.mk g), rfl⟩, fun _ _ ↦ rfl⟩,
            fun g ⟨q⟩ ↦ Quotient.inductionOn q fun _ ↦ rfl⟩⟩
        exact (areDisjoint_quotient_iff Λ Γ).mp (MulAction.AreDisjoint.of_isFactorOf_right
          (MulAction.AreDisjoint.of_areConjugated_right hNu.symm
            (MulAction.AreDisjoint.of_isFactorOf_left (h Z hZodo inferInstance) hXΛ))
          (isFactorOf_scaleProj (Subgroup.normalCore_le Γ)))
  tfae_have 1 → 5 := fun h Y _ _ _ _ _ _ hXY ↦ by
    rcases isEmpty_or_nonempty Y with _ | _; · exact inferInstance
    have _ := isMinimal_of_factor hXY; let _ : UniformSpace Y := compactUniformSpace Y
    exact MulAction.AreDisjoint.hasNoNontrivialCommonFactor
      (h Y (isSubodometer_of_finite G Y)) Y hXY isFactorOf_refl
  tfae_have 5 → 6 := fun h ↦ by
    by_contra hnc; let MEF := MulAction.MaximalEquicontinuousFactor G X
    have h0 := not_and.mp ((connectedSpace_iff_clopen (α := MEF)).not.mp hnc) inferInstance
    push Not at h0; obtain ⟨A, hAcl, ⟨a, ha⟩, hAneU⟩ := h0
    obtain ⟨b, hb⟩ := Set.nonempty_compl.mpr hAneU
    let ρ : Set (MEF × MEF) := {p | p.1 ∈ A ↔ p.2 ∈ A}
    have hρo : IsOpen ρ := (by ext ⟨x, y⟩; simp [ρ, iff_iff_and_or_not_and_not] :
        ρ = A ×ˢ A ∪ Aᶜ ×ˢ Aᶜ) ▸ (hAcl.isOpen.prod hAcl.isOpen).union
      (hAcl.compl.isOpen.prod hAcl.compl.isOpen)
    obtain ⟨δ, hδ, hδρ⟩ := MulAction.isUniformEquicontinuous_iff_entourage.mp
      (inferInstance : MulAction.IsUniformEquicontinuous G MEF) ρ
      (nhdsSet_diagonal_eq_uniformity (α := MEF) ▸ hρo.mem_nhdsSet.mpr
        fun ⟨x, _⟩ hxy ↦ by change x = _ at hxy; subst hxy; exact Iff.rfl)
    let R : Set (MEF × MEF) := {p | ∀ g : G, g • p.1 ∈ A ↔ g • p.2 ∈ A}
    obtain ⟨Γ, _, π₀, hπ₀, hπ₀R⟩ := quotient_factor_of_inv_rel (R := R) a
      (Filter.mem_of_superset hδ fun _ hp g ↦ hδρ hp g)
      ⟨fun _ _ ↦ Iff.rfl, fun h g ↦ (h g).symm, fun h1 h2 g ↦ (h1 g).trans (h2 g)⟩
      fun g _ _ hxy k ↦ by simpa only [mul_smul] using hxy (k * g)
    have _ := finite_quot Γ
    have hXMEF : IsFactorOf G X MEF := isFactorOf_iff.mpr ⟨_, isFactorMap_iff.mpr
      ⟨MulAction.continuous_maximalEquicontinuousFactorMk G X,
       MulAction.surjective_maximalEquicontinuousFactorMk G X,
       MulAction.maximalEquicontinuousFactorMk_smul G X⟩⟩
    exact hb ((by simpa using hπ₀R a b (ULift.up_injective ((h (ULift.{u_w} (G ⧸ Γ)) inferInstance
      (isFactorOf_ulift (hXMEF.trans (isFactorOf_iff.mpr ⟨π₀, hπ₀⟩)))).elim _ _)) 1 :
      a ∈ A ↔ b ∈ A).mp ha)
  tfae_have 6 → 1 := fun h _ _ _ hY ↦ areDisjoint_of_connectedSpace_maximalEquicontinuousFactor hY h
  tfae_finish

/-- The `S_3` subodometer `(Equiv.Perm (Fin 3) ⧸ ⟨(0 1)⟩, Equiv.Perm (Fin 3))` is a nontrivial
subodometer that is not an odometer and admits no nontrivial odometer factor. -/
theorem s3_subodometer_no_nontrivial_odometer_factor.{u_z} :
    let G := Equiv.Perm (Fin 3)
    let Γ : Subgroup G := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)
    IsSubodometer G (G ⧸ Γ) ∧ ¬ IsOdometer G (G ⧸ Γ) ∧ Nontrivial (G ⧸ Γ) ∧
      ∀ (Z : Type u_z) [UniformSpace Z] [MulAction G Z],
        IsOdometer G Z → IsFactorOf G (G ⧸ Γ) Z → Subsingleton Z := by
  intro G Γ; have _ : Finite G := inferInstance; have _ : Γ.FiniteIndex := inferInstance
  have _ := finite_quot Γ
  have hfix2 : ∀ g ∈ Γ, g (2 : Fin 3) = 2 := fun _ hg ↦ Subgroup.zpowers_le.mpr
    (MulAction.mem_stabilizer_iff.mpr
      (by decide : Equiv.swap (0 : Fin 3) 1 • (2 : Fin 3) = 2)) hg
  refine ⟨isSubodometer_of_finite G (G ⧸ Γ), fun hodo ↦ (by decide : ((Equiv.swap (1 : Fin 3) 2 *
      Equiv.swap 0 1 * (Equiv.swap 1 2)⁻¹ : G) (2 : Fin 3)) ≠ 2) (hfix2 _ (((
      isOdometer_quotient_iff_normal Γ).mp hodo).conj_mem _ (Subgroup.mem_zpowers _)
      (Equiv.swap 1 2))), ⟨⟨QuotientGroup.mk 1, QuotientGroup.mk (Equiv.swap 0 2), fun h ↦
      (by decide : Equiv.swap (0 : Fin 3) 2 (2 : Fin 3) ≠ 2)
        (hfix2 _ (by simpa using QuotientGroup.eq.mp h))⟩⟩, fun Z _ _ hZodo hfac ↦ ?_⟩
  obtain ⟨grpZ, _, φ, hact⟩ := isGroupRotation_iff.mp (isOdometer_iff.mp hZodo).2
  let _ := grpZ; obtain ⟨π, hπ⟩ := isFactorOf_iff.mp hfac
  obtain ⟨_, hπs, hπeq⟩ := isFactorMap_iff.mp hπ
  have hs01 : Equiv.swap (0 : Fin 3) 1 ∈ φ.ker := mul_right_cancel <| by
    rw [← hact, ← hπeq, smul_mk_eq Γ (Equiv.swap 0 1) 1 1
      (by simpa using Γ.inv_mem (Subgroup.mem_zpowers _)), one_mul]
  have hs02 : Equiv.swap (0 : Fin 3) 2 ∈ φ.ker := (by decide : Equiv.swap (1 : Fin 3) 2 *
    Equiv.swap 0 1 * (Equiv.swap 1 2)⁻¹ = Equiv.swap 0 2) ▸ φ.normal_ker.conj_mem _ hs01 _
  have hs12 : Equiv.swap (1 : Fin 3) 2 ∈ φ.ker := (by decide : Equiv.swap (0 : Fin 3) 2 *
    Equiv.swap 0 1 * (Equiv.swap 0 2)⁻¹ = Equiv.swap 1 2) ▸ φ.normal_ker.conj_mem _ hs01 _
  have htop : φ.ker = ⊤ := eq_top_iff.mpr <| Equiv.Perm.closure_isSwap (α := Fin 3) ▸
    (Subgroup.closure_le φ.ker).mpr fun σ ⟨a, b, hab, hσ⟩ ↦ hσ ▸ by
      fin_cases a <;> fin_cases b <;>
        first | exact absurd rfl hab | assumption | rwa [Equiv.swap_comm]
  have hconst (z : Z) : z = π (QuotientGroup.mk 1) := by
    obtain ⟨q, rfl⟩ := hπs z; obtain ⟨g, rfl⟩ := Quotient.exists_rep q
    change π (QuotientGroup.mk g) = _
    rw [← congrArg QuotientGroup.mk (mul_one g), ← show g • QuotientGroup.mk (s := Γ) 1 =
      QuotientGroup.mk (g * 1) from rfl, hπeq, hact,
      MonoidHom.mem_ker.mp (htop ▸ Subgroup.mem_top g), one_mul]
  exact ⟨fun a b ↦ (hconst a).trans (hconst b).symm⟩

end

end Papers.arxiv_2602_11034
