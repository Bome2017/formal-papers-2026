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
# Regular Recurrence, $G$-Tiles, and Induced Dynamics (`arXiv:2602.11034`)

Formalizes Sections 3.2–3.5 and Theorem 1.2 (`main.tex:159-162, 600-896`) of María Isabel Cortez
and Till Hauser, *"Induced dynamics and quasifactors for minimal equicontinuous actions on Stone
spaces"* (`arXiv:2602.11034`).

## Main declarations

- `IsGTile.finite_range`, `IsGTile.isClopen`: compactness forces $G$-tile partitions to be finite
  and $G$-tiles to be clopen.
- `isRegularlyRecurrent_iff_exists_isGTile_subset`: a point in a minimal compact Hausdorff action
  is regularly recurrent if and only if it has a neighborhood base of $G$-tiles.
- `isSubodometer_iff_basis_isGTile`, `isSubodometer_iff_nhds_basis_isGTile`: characterization of
  subodometers by topological bases of $G$-tiles.
- `isPointwiseRegularlyRecurrent_iff_decomposesIntoSubodometers`,
  `isSubodometer_iff_isPointwiseRegularlyRecurrent`: equivalence between pointwise regular
  recurrence and decomposition into subodometers.
- `IsUniformlyRegularlyRecurrent.isPointwiseRegularlyRecurrent`,
  `IsUniformlyRegularlyRecurrent.isUniformlyAlmostPeriodic`,
  `IsUniformlyRegularlyRecurrent.isUniformEquicontinuous`,
  `isUniformlyRegularlyRecurrent_iff_pointwise_and_equicontinuous`,
  `isSubodometer_iff_isUniformlyRegularlyRecurrent`,
  `isUniformEquicontinuous_iff_isUniformlyRegularlyRecurrent_of_totallyDisconnected`:
  equivalence between uniform regular recurrence, pointwise regular recurrence plus
  equicontinuity, and equicontinuity on Stone spaces.
- `lem_regularRecurrenceInCX`, `lem_regularRecurrenceInCX_pointwise`,
  `tfae_uniformRegularRecurrence_induced`, `isUniformlyRegularlyRecurrent_iff_nonemptyCompacts`,
  `isUniformlyRegularlyRecurrent_iff_regularProbabilityMeasure`,
  `IsUniformlyRegularlyRecurrent.decomposesIntoSubodometers_induced`,
  `IsSubodometer.decomposesIntoSubodometers_induced`,
  `isPointwiseRegularlyRecurrent_nonemptyCompacts_iff_uniform`,
  `isPointwiseRegularlyRecurrent_regularProbabilityMeasure_iff_uniform`: inheritance of uniform
  regular recurrence and subodometer decomposition on `NonemptyCompacts X` and
  `RegularProbabilityMeasure X`.
- `lem_regularRecurrenceAndEigensets`, `isOdometer_iff_isIntrinsicallyRegularlyRecurrent`:
  intrinsic regular recurrence and characterization of odometers.

## Source correspondence

- `main.tex`: Theorem
  `the:INTROInducedDynamicsOfSubodometerDecompose` (`159-162`), Section 3.2 (`600-669`),
  Section 3.3 (`673-742`), Section 3.4 (`747-835`), and Section 3.5 (`846-896`).
-/

open Filter MeasureTheory Set TopologicalSpace UniformSpace
open scoped Pointwise Topology Uniformity MeasureTheory.RegularProbabilityMeasure
  Papers.arxiv_2602_11034

namespace Papers.arxiv_2602_11034

public section

private lemma finiteIndex_biInf {G ι : Type*} [Group G] (s : Finset ι) (Γ : ι → Subgroup G)
    (hΓ : ∀ i ∈ s, (Γ i).FiniteIndex) : (⨅ i ∈ s, Γ i).FiniteIndex := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.notMem_empty, iInf_false, iInf_top]
    infer_instance
  | insert a t hat ih =>
    rw [Finset.iInf_insert]
    have hΓa : (Γ a).FiniteIndex := hΓ a (Finset.mem_insert_self a t)
    have hΓt : (⨅ i ∈ t, Γ i).FiniteIndex := ih fun i hi ↦ hΓ i (Finset.mem_insert_of_mem hi)
    infer_instance

private lemma isOpen_eqRel_ball_left {X : Type*} [UniformSpace X] {R : Set (X × X)}
    (hR : R ∈ 𝓤 X) (hReq : Equivalence (fun a b ↦ (a, b) ∈ R)) (x : X) :
    IsOpen {y : X | (x, y) ∈ R} :=
  isOpen_iff_mem_nhds.mpr fun y hy ↦
    Filter.mem_of_superset (mem_nhds_left y hR) fun _ hz ↦ hReq.trans hy hz

private lemma isOpen_eqRel_ball_right {X : Type*} [UniformSpace X] {R : Set (X × X)}
    (hR : R ∈ 𝓤 X) (hReq : Equivalence (fun a b ↦ (a, b) ∈ R)) (y : X) :
    IsOpen {x : X | (x, y) ∈ R} :=
  isOpen_iff_mem_nhds.mpr fun z hz ↦
    Filter.mem_of_superset (mem_nhds_left z hR) fun _ hw ↦ hReq.trans (hReq.symm hw) hz

private lemma isPointwiseRegularlyRecurrent_of_inducing {G X Y : Type*} [Group G]
    [TopologicalSpace X] [TopologicalSpace Y] [SMul G X] [SMul G Y] (e : X → Y)
    (he : Topology.IsInducing e) (heq : ∀ (g : G) (x : X), e (g • x) = g • e x)
    (hY : IsPointwiseRegularlyRecurrent G Y) : IsPointwiseRegularlyRecurrent G X := by
  rw [isPointwiseRegularlyRecurrent_iff] at hY ⊢
  intro x
  rw [isRegularlyRecurrent_iff]
  intro U hUo hxU
  obtain ⟨W, hWo, hWU⟩ := he.isOpen_iff.mp hUo
  have hxW : e x ∈ W := by rwa [← Set.mem_preimage, hWU]
  obtain ⟨Γ, hΓfi, hΓW⟩ := (isRegularlyRecurrent_iff.mp (hY (e x))) W hWo hxW
  refine ⟨Γ, hΓfi, fun g hg ↦ ?_⟩
  rw [← hWU, Set.mem_preimage, heq g x]
  exact hΓW g hg

/-! ### Section 3.2: $G$-Tiles and Pointwise Regular Recurrence -/

/-- A $G$-tile on a compact space admits only finitely many distinct $G$-translates. -/
theorem IsGTile.finite_range {G X : Type*} [Group G] [TopologicalSpace X] [CompactSpace X]
    [MulAction G X] [ContinuousConstSMul G X] {A : Set X} (hA : IsGTile G A) :
    (Set.range fun g : G ↦ g • A).Finite := by
  obtain ⟨hAo, hAne, hcov, hdisj⟩ := isGTile_iff.mp hA
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun g : G ↦ g • A)
    (fun g ↦ hAo.smul g) (hcov ▸ subset_rfl)
  refine (s.image fun g : G ↦ g • A).finite_toSet.subset ?_
  rintro _ ⟨g, rfl⟩
  obtain ⟨a, ha⟩ := hAne
  have hga : g • a ∈ ⋃ h ∈ s, h • A := hs (Set.mem_univ (g • a))
  obtain ⟨h, hhs, hmem⟩ := Set.mem_iUnion₂.mp hga
  rcases hdisj g h with heq | hdis
  · exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨h, hhs, heq.symm⟩)
  · exact False.elim (Set.disjoint_left.mp hdis (Set.smul_mem_smul_set ha) hmem)

/-- Every $G$-tile is clopen. -/
theorem IsGTile.isClopen {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] {A : Set X} (hA : IsGTile G A) : IsClopen A := by
  obtain ⟨hAo, _, hcov, hdisj⟩ := isGTile_iff.mp hA
  refine ⟨isOpen_compl_iff.mp ?_, hAo⟩
  have hcompl : Aᶜ = ⋃ (g : G) (_ : g • A ≠ A), g • A := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop]
    constructor
    · intro hxA
      have hx : x ∈ ⋃ g : G, g • A := hcov ▸ Set.mem_univ x
      obtain ⟨g, hgx⟩ := Set.mem_iUnion.mp hx
      exact ⟨g, fun h ↦ hxA (h ▸ hgx), hgx⟩
    · rintro ⟨g, hne, hgx⟩ hxA
      have h1 : g • A ≠ (1 : G) • A := by rwa [one_smul]
      rcases hdisj g 1 with heq | hdis
      · exact h1 heq
      · exact Set.disjoint_left.mp hdis hgx (by rwa [one_smul])
  rw [hcompl]
  exact isOpen_iUnion fun g : G ↦ isOpen_iUnion fun _ ↦ hAo.smul g

/-- **Neighborhood Base of $G$-Tiles (`pro:regularlyRecurrentPointsAndGTiles`)**: in a minimal
compact Hausdorff action `(X, G)`, a point `x : X` is regularly recurrent iff it admits a
neighborhood base consisting of $G$-tiles. -/
theorem isRegularlyRecurrent_iff_exists_isGTile_subset {G X : Type*} [Group G]
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X]
    [MulAction.IsMinimal G X] (x : X) :
    IsRegularlyRecurrent G x ↔
      ∀ U : Set X, IsOpen U → x ∈ U → ∃ A : Set X, IsGTile G A ∧ x ∈ A ∧ A ⊆ U := by
  constructor
  · intro hx U hUo hxU
    obtain ⟨C, hCx, hCcl, hCU⟩ := exists_mem_nhds_isClosed_subset (hUo.mem_nhds hxU)
    obtain ⟨V, hVC, hVo, hxV⟩ := _root_.mem_nhds_iff.mp hCx
    have hVclU : closure V ⊆ U := (closure_minimal hVC hCcl).trans hCU
    obtain ⟨Γ, hΓfi, hΓn, hΓV⟩ := hx.exists_normal_finiteIndex hVo hxV
    have _ : Γ.FiniteIndex := hΓfi
    have _ : Γ.Normal := hΓn
    let A : Set X := closure (MulAction.orbit Γ x)
    have hsmul_A (g : G) : g • A = closure (MulAction.orbit Γ (g • x)) := by
      have himg : (Homeomorph.smul (G := G) g) '' A =
          closure ((Homeomorph.smul (G := G) g) '' MulAction.orbit Γ x) :=
        (Homeomorph.smul (G := G) g).image_closure (MulAction.orbit Γ x)
      have horb : (Homeomorph.smul (G := G) g) '' MulAction.orbit Γ x =
          MulAction.orbit Γ (g • x) := by
        ext y
        simp only [Set.mem_image, Homeomorph.smul_apply, MulAction.mem_orbit_iff]
        constructor
        · rintro ⟨_, ⟨γ, rfl⟩, rfl⟩
          exact ⟨⟨g * γ.1 * g⁻¹, hΓn.conj_mem γ.1 γ.2 g⟩, by
            change (g * γ.1 * g⁻¹) • (g • x) = g • (γ.1 • x)
            simp [mul_smul]⟩
        · rintro ⟨γ, rfl⟩
          exact ⟨(⟨g⁻¹ * γ.1 * g, hΓn.conj_mem' γ.1 γ.2 g⟩ : Γ) • x, ⟨_, rfl⟩, by
            change g • ((g⁻¹ * γ.1 * g) • x) = γ.1 • (g • x)
            simp [mul_smul]⟩
      change (Homeomorph.smul (G := G) g) '' A = closure (MulAction.orbit Γ (g • x))
      rw [himg, horb]
    have hmin (g : G) : MulAction.IsMinimalSet Γ (g • A) := by
      rw [hsmul_A g]
      exact MulAction.isMinimalSet_closure_orbit_of_finiteIndex_normal Γ (g • x)
    have hminA : MulAction.IsMinimalSet Γ A := by simpa using hmin 1
    have hAo : IsOpen A := (hminA.isClopen_of_finiteIndex_normal).isOpen
    have hxA : x ∈ A := subset_closure (MulAction.mem_orbit_self x)
    have hAU : A ⊆ U := (closure_mono (by
      rintro _ ⟨γ, rfl⟩
      exact hΓV γ.1 γ.2)).trans hVclU
    refine ⟨A, isGTile_iff.mpr ⟨hAo, ⟨x, hxA⟩, ?_, ?_⟩, hxA, hAU⟩
    · obtain ⟨R, _, hR⟩ := hminA.exists_finset_biUnion_smul_eq_univ
      exact Set.eq_univ_iff_forall.mpr fun y ↦
        let ⟨g, _, hgy⟩ := Set.mem_iUnion₂.mp (hR ▸ Set.mem_univ y)
        Set.mem_iUnion.mpr ⟨g, hgy⟩
    · exact fun g h ↦ (hmin g).eq_or_disjoint (hmin h)
  · intro h
    rw [isRegularlyRecurrent_iff]
    intro U hUo hxU
    obtain ⟨A, hA, hxA, hAU⟩ := h U hUo hxU
    let P : SubMulAction G (Set X) :=
      { carrier := Set.range fun g : G ↦ g • A
        smul_mem' := fun g _ ⟨k, hk⟩ ↦ ⟨g * k, hk ▸ mul_smul g k A⟩ }
    have _ : Finite P := hA.finite_range.to_subtype
    let A₀ : P := ⟨A, ⟨1, one_smul G A⟩⟩
    let Γ := MulAction.stabilizer G A₀
    refine ⟨Γ, finiteIndex_stabilizer_of_finite A₀, fun γ hγ ↦ ?_⟩
    have hfix : γ • A = A := congrArg Subtype.val (MulAction.mem_stabilizer_iff.mp hγ)
    exact hAU (hfix ▸ Set.smul_mem_smul_set hxA)

/-- Neighborhood-base $G$-tile characterization of subodometers. -/
theorem isSubodometer_iff_nhds_basis_isGTile {G X : Type*} [Group G] [UniformSpace X]
    [CompactSpace X] [T2Space X] [Nonempty X] [MulAction G X] [ContinuousConstSMul G X]
    [MulAction.IsMinimal G X] :
    IsSubodometer G X ↔
      ∀ (x : X) (U : Set X), IsOpen U → x ∈ U → ∃ A : Set X, IsGTile G A ∧ x ∈ A ∧ A ⊆ U := by
  rw [isSubodometer_iff_basis_invariant_eqRel']
  constructor
  · intro hbasis x U hUo hxU
    obtain ⟨ε, hε, hεU⟩ := Filter.mem_comap.mp
      (nhds_eq_comap_uniformity (x := x) ▸ hUo.mem_nhds hxU)
    obtain ⟨R, hR, hRε, hReq, hRinv⟩ := hbasis ε hε
    let A : Set X := {y : X | (x, y) ∈ R}
    have hsmul_A (g : G) (y : X) : y ∈ g • A ↔ (g • x, y) ∈ R := by
      rw [Set.mem_smul_set_iff_inv_smul_mem]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · simpa using hRinv g x (g⁻¹ • y) h
      · change (x, g⁻¹ • y) ∈ R
        simpa using hRinv g⁻¹ (g • x) y h
    refine ⟨A, isGTile_iff.mpr ⟨isOpen_eqRel_ball_left hR hReq x, ⟨x, hReq.refl x⟩, ?_, ?_⟩,
      hReq.refl x, fun y hy ↦ hεU (hRε hy)⟩
    · refine Set.eq_univ_of_forall fun y ↦ ?_
      obtain ⟨_, hy', g, rfl⟩ := (MulAction.dense_orbit G x).inter_open_nonempty
        {z : X | (z, y) ∈ R} (isOpen_eqRel_ball_right hR hReq y) ⟨y, hReq.refl y⟩
      exact Set.mem_iUnion.mpr ⟨g, (hsmul_A g y).mpr hy'⟩
    · intro g h
      by_cases hne : ((g • A) ∩ (h • A)).Nonempty
      · left
        obtain ⟨y, hgy, hhy⟩ := hne
        have hgh : (g • x, h • x) ∈ R :=
          hReq.trans ((hsmul_A g y).mp hgy) (hReq.symm ((hsmul_A h y).mp hhy))
        ext z
        rw [hsmul_A g z, hsmul_A h z]
        exact ⟨fun hgz ↦ hReq.trans (hReq.symm hgh) hgz, fun hhz ↦ hReq.trans hgh hhz⟩
      · right
        exact Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hne)
  · intro htile ε hε
    obtain ⟨δ, hδ, hδsym, hδcomp⟩ := comp_symm_mem_uniformity_sets hε
    have hcov (x : X) : ∃ A : Set X, IsGTile G A ∧ x ∈ A ∧ A ×ˢ A ⊆ ε := by
      obtain ⟨V, hVsub, hVo, hxV⟩ := _root_.mem_nhds_iff.mp (mem_nhds_left x hδ)
      obtain ⟨A, hA, hxA, hAV⟩ := htile x V hVo hxV
      refine ⟨A, hA, hxA, fun ⟨a, b⟩ ⟨ha, hb⟩ ↦ hδcomp ?_⟩
      exact SetRel.mem_comp.mpr ⟨x, SetRel.symm δ (hVsub (hAV ha)), hVsub (hAV hb)⟩
    choose A hA hxA hAsub using hcov
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover A (fun x ↦ (isGTile_iff.mp (hA x)).1)
      fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxA x⟩
    let R_x (x : X) : Set (X × X) := ⋃ g : G, (g • A x) ×ˢ (g • A x)
    have hR_x_mem (x : X) : R_x x ∈ 𝓤 X := by
      have hopen : IsOpen (R_x x) := isOpen_iUnion fun g ↦
        ((isGTile_iff.mp (hA x)).1.smul g).prod ((isGTile_iff.mp (hA x)).1.smul g)
      have hdiag : Set.diagonal X ⊆ R_x x := by
        rintro ⟨a, b⟩ hab
        obtain rfl : a = b := hab
        have hcovx := (isGTile_iff.mp (hA x)).2.2.1
        obtain ⟨g, hga⟩ := Set.mem_iUnion.mp (hcovx ▸ Set.mem_univ a)
        exact Set.mem_iUnion.mpr ⟨g, ⟨hga, hga⟩⟩
      exact nhdsSet_diagonal_eq_uniformity (α := X) ▸ hopen.mem_nhdsSet.mpr hdiag
    have hR_x_eq (x : X) : Equivalence (fun a b ↦ (a, b) ∈ R_x x) := by
      refine ⟨fun a ↦ ?_, fun h ↦ ?_, fun {a b c} h1 h2 ↦ ?_⟩
      · have hcovx := (isGTile_iff.mp (hA x)).2.2.1
        obtain ⟨g, hga⟩ := Set.mem_iUnion.mp (hcovx ▸ Set.mem_univ a)
        exact Set.mem_iUnion.mpr ⟨g, hga, hga⟩
      · obtain ⟨g, hga, hgb⟩ := Set.mem_iUnion.mp h
        exact Set.mem_iUnion.mpr ⟨g, hgb, hga⟩
      · obtain ⟨g, hga, hgb⟩ := Set.mem_iUnion.mp h1
        obtain ⟨h, hhb, hhc⟩ := Set.mem_iUnion.mp h2
        rcases (isGTile_iff.mp (hA x)).2.2.2 g h with heq | hdis
        · exact Set.mem_iUnion.mpr ⟨g, hga, heq ▸ hhc⟩
        · exact False.elim (Set.disjoint_left.mp hdis hgb hhb)
    refine ⟨⋂ x ∈ s, R_x x, (Filter.biInter_finset_mem s).mpr fun x _ ↦ hR_x_mem x,
      fun ⟨a, b⟩ hab ↦ ?_, ?_, fun g a b hab ↦ ?_⟩
    · obtain ⟨x, hxs, hax⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ a))
      obtain ⟨g, hga, hgb⟩ := Set.mem_iUnion.mp (Set.mem_iInter₂.mp hab x hxs)
      rcases (isGTile_iff.mp (hA x)).2.2.2 g 1 with heq | hdis
      · rw [one_smul] at heq
        exact hAsub x ⟨hax, heq ▸ hgb⟩
      · exact False.elim (Set.disjoint_left.mp hdis hga (by rwa [one_smul]))
    · exact ⟨fun a ↦ Set.mem_iInter₂.mpr fun x _ ↦ (hR_x_eq x).refl a,
        fun h ↦ Set.mem_iInter₂.mpr fun x hx ↦ (hR_x_eq x).symm (Set.mem_iInter₂.mp h x hx),
        fun h1 h2 ↦ Set.mem_iInter₂.mpr fun x hx ↦
          (hR_x_eq x).trans (Set.mem_iInter₂.mp h1 x hx) (Set.mem_iInter₂.mp h2 x hx)⟩
    · refine Set.mem_iInter₂.mpr fun x hx ↦ ?_
      obtain ⟨k, hka, hkb⟩ := Set.mem_iUnion.mp (Set.mem_iInter₂.mp hab x hx)
      exact Set.mem_iUnion.mpr ⟨g * k,
        ⟨mul_smul g k (A x) ▸ Set.smul_mem_smul_set hka,
         mul_smul g k (A x) ▸ Set.smul_mem_smul_set hkb⟩⟩

/-- **$G$-Tile Characterization of Subodometers (`pro:characterizationGTiles`)**: a minimal
compact Hausdorff action `(X, G)` is a subodometer iff its $G$-tiles form a topological basis for
`X`. -/
theorem isSubodometer_iff_basis_isGTile {G X : Type*} [Group G] [UniformSpace X] [CompactSpace X]
    [T2Space X] [Nonempty X] [MulAction G X] [ContinuousConstSMul G X] [MulAction.IsMinimal G X] :
    IsSubodometer G X ↔ TopologicalSpace.IsTopologicalBasis {A : Set X | IsGTile G A} := by
  rw [isSubodometer_iff_nhds_basis_isGTile]
  constructor
  · intro h
    exact TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
      (fun A hA ↦ (isGTile_iff.mp hA).1) fun x U hxU hUo ↦ h x U hUo hxU
  · intro hb x U hUo hxU
    exact hb.exists_subset_of_mem_open hxU hUo

/-- **Pointwise Regular Recurrence and Subodometer Decomposition
(`cor:characterizationSubodometersViaRegularRecurrence`)**: a compact Hausdorff action `(X, G)` is
pointwise regularly recurrent if and only if it decomposes into a disjoint union of
subodometers. -/
theorem isPointwiseRegularlyRecurrent_iff_decomposesIntoSubodometers {G X : Type*} [Group G]
    [UniformSpace X] [CompactSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X] :
    IsPointwiseRegularlyRecurrent G X ↔ DecomposesIntoSubodometers G X := by
  rw [decomposesIntoSubodometers_iff]
  constructor
  · intro h
    refine ⟨isPointwiseAlmostPeriodic_iff_sUnion_isMinimalSet.mp h.isPointwiseAlmostPeriodic,
      fun K hK ↦ ?_⟩
    let Y := SubMulAction.ofIsMinimalSet hK
    have _ : CompactSpace Y := SubMulAction.compactSpace_of_isClosed
      (by rw [SubMulAction.coe_ofIsMinimalSet]; exact hK.isClosed)
    have _ : Nonempty Y :=
      ⟨⟨hK.nonempty.some, (SubMulAction.mem_ofIsMinimalSet_iff hK).mpr hK.nonempty.some_mem⟩⟩
    have _ : MulAction.IsMinimal G Y := SubMulAction.isMinimal_of_isMinimalSet hK
    refine isSubodometer_iff_nhds_basis_isGTile.mpr fun y U hUo hyU ↦ ?_
    refine (isRegularlyRecurrent_iff_exists_isGTile_subset y).mp ?_ U hUo hyU
    rw [isRegularlyRecurrent_iff]
    intro V hVo hyV
    obtain ⟨W, hWo, rfl⟩ := isOpen_induced_iff.mp hVo
    obtain ⟨Γ, hΓfi, hΓW⟩ :=
      (isRegularlyRecurrent_iff.mp ((isPointwiseRegularlyRecurrent_iff.mp h) (y : X))) W hWo hyV
    exact ⟨Γ, hΓfi, fun g hg ↦ hΓW g hg⟩
  · rintro ⟨hcov, hsub⟩
    rw [isPointwiseRegularlyRecurrent_iff]
    intro x
    have hx : x ∈ ⋃₀ {K : Set X | MulAction.IsMinimalSet G K} := hcov ▸ Set.mem_univ x
    obtain ⟨K, hK, hxK⟩ := Set.mem_sUnion.mp hx
    let Y := SubMulAction.ofIsMinimalSet hK
    have hYsub := hsub K hK
    have ⟨hYcpt, hYt2, _, hYne, hYmin, _⟩ := isSubodometer_iff.mp hYsub
    have _ := hYcpt; have _ := hYt2; have _ := hYne; have _ := hYmin
    let y : Y := ⟨x, (SubMulAction.mem_ofIsMinimalSet_iff hK).mpr hxK⟩
    have hy : IsRegularlyRecurrent G y :=
      (isRegularlyRecurrent_iff_exists_isGTile_subset y).mpr
        (isSubodometer_iff_nhds_basis_isGTile.mp hYsub y)
    rw [isRegularlyRecurrent_iff] at hy ⊢
    intro U hUo hxU
    obtain ⟨Γ, hΓfi, hΓU⟩ := hy (Subtype.val ⁻¹' U) (hUo.preimage continuous_subtype_val) hxU
    exact ⟨Γ, hΓfi, fun g hg ↦ hΓU g hg⟩

/-- A minimal compact Hausdorff action `(X, G)` is a subodometer if and only if it is pointwise
regularly recurrent. -/
theorem isSubodometer_iff_isPointwiseRegularlyRecurrent {G X : Type*} [Group G] [UniformSpace X]
    [CompactSpace X] [T2Space X] [Nonempty X] [MulAction G X] [ContinuousConstSMul G X]
    [MulAction.IsMinimal G X] :
    IsSubodometer G X ↔ IsPointwiseRegularlyRecurrent G X := by
  rw [isSubodometer_iff_nhds_basis_isGTile, isPointwiseRegularlyRecurrent_iff]
  exact ⟨fun h x ↦ (isRegularlyRecurrent_iff_exists_isGTile_subset x).mpr (h x),
    fun h x ↦ (isRegularlyRecurrent_iff_exists_isGTile_subset x).mp (h x)⟩

/-! ### Section 3.3: Uniform Regular Recurrence -/

/-- Every uniformly regularly recurrent action is pointwise regularly recurrent. -/
theorem IsUniformlyRegularlyRecurrent.isPointwiseRegularlyRecurrent {G X : Type*} [Group G]
    [UniformSpace X] [SMul G X] (h : IsUniformlyRegularlyRecurrent G X) :
    IsPointwiseRegularlyRecurrent G X := by
  rw [isUniformlyRegularlyRecurrent_iff] at h
  rw [isPointwiseRegularlyRecurrent_iff]
  intro x
  rw [isRegularlyRecurrent_iff]
  intro U hUo hxU
  obtain ⟨ε, hε, hεU⟩ := Filter.mem_comap.mp
    (nhds_eq_comap_uniformity (x := x) ▸ hUo.mem_nhds hxU)
  obtain ⟨Γ, hΓfi, hΓ⟩ := h (ε ∩ Prod.swap ⁻¹' ε) (symmetrize_mem_uniformity hε)
  exact ⟨Γ, hΓfi, fun g hg ↦ hεU (hΓ x g hg).2⟩

/-- Every uniformly regularly recurrent action is uniformly almost periodic. -/
theorem IsUniformlyRegularlyRecurrent.isUniformlyAlmostPeriodic {G X : Type*} [Group G]
    [UniformSpace X] [SMul G X] (h : IsUniformlyRegularlyRecurrent G X) :
    IsUniformlyAlmostPeriodic G X := by
  rw [isUniformlyRegularlyRecurrent_iff] at h
  rw [isUniformlyAlmostPeriodic_iff]
  intro ε hε
  obtain ⟨Γ, hΓfi, hΓ⟩ := h ε hε
  exact ⟨(Γ : Set G), (Subgroup.isSyndeticSet_coe_iff_finiteIndex Γ).mpr hΓfi, hΓ⟩

/-- Every uniformly regularly recurrent compact Hausdorff action is uniformly equicontinuous. -/
theorem IsUniformlyRegularlyRecurrent.isUniformEquicontinuous {G X : Type*} [Group G]
    [UniformSpace X] [CompactSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X]
    (h : IsUniformlyRegularlyRecurrent G X) : MulAction.IsUniformEquicontinuous G X :=
  isUniformEquicontinuous_iff_isUniformlyAlmostPeriodic.mpr h.isUniformlyAlmostPeriodic

/-- **Uniform vs. Pointwise Regular Recurrence
(`pro:uniformRegularRecurrenceVSPointwiseRegularRecurrence`)**: a compact Hausdorff action
`(X, G)` is uniformly regularly recurrent if and only if it is pointwise regularly recurrent and
uniformly equicontinuous. -/
theorem isUniformlyRegularlyRecurrent_iff_pointwise_and_equicontinuous {G X : Type*} [Group G]
    [UniformSpace X] [CompactSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X] :
    IsUniformlyRegularlyRecurrent G X ↔
      IsPointwiseRegularlyRecurrent G X ∧ MulAction.IsUniformEquicontinuous G X := by
  refine ⟨fun h ↦ ⟨h.isPointwiseRegularlyRecurrent, h.isUniformEquicontinuous⟩, ?_⟩
  rintro ⟨hPRR, heq⟩
  rw [isUniformlyRegularlyRecurrent_iff]
  intro ε hε
  obtain ⟨ε₁, hε₁, _, hε₁comp⟩ := comp_symm_mem_uniformity_sets hε
  obtain ⟨ε₂, hε₂, hε₂sym, hε₂comp⟩ := comp_symm_mem_uniformity_sets hε₁
  obtain ⟨η, hη, hη_eq⟩ := MulAction.isUniformEquicontinuous_iff_entourage.mp heq ε₂ hε₂
  let δ : Set (X × X) := {p : X × X | ∀ g : G, (g • p.1, g • p.2) ∈ ε₂}
  have hδ : δ ∈ 𝓤 X := Filter.mem_of_superset hη fun ⟨_, _⟩ hab g ↦ hη_eq hab g
  have hδsym : ∀ {a b : X}, (a, b) ∈ δ → (b, a) ∈ δ :=
    fun hab g ↦ SetRel.symm ε₂ (hab g)
  have hδinv : ∀ (g : G) {a b : X}, (a, b) ∈ δ → (g • a, g • b) ∈ δ := fun g a b hab k ↦ by
    change (k • (g • a), k • (g • b)) ∈ ε₂
    simpa only [mul_smul] using hab (k * g)
  have hδ3 : ∀ {a b c d : X}, (a, b) ∈ δ → (b, c) ∈ δ → (c, d) ∈ δ → (a, d) ∈ ε := by
    intro a b c d hab hbc hcd
    have h1 : (a, b) ∈ ε₂ := by simpa using hab 1
    have h2 : (b, c) ∈ ε₂ := by simpa using hbc 1
    have h3 : (c, d) ∈ ε₂ := by simpa using hcd 1
    exact hε₁comp (SetRel.mem_comp.mpr
      ⟨c, hε₂comp (SetRel.mem_comp.mpr ⟨b, h1, h2⟩),
       hε₂comp (SetRel.mem_comp.mpr ⟨c, refl_mem_uniformity hε₂, h3⟩)⟩)
  have hcov (x : X) : ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V, (x, y) ∈ δ := by
    obtain ⟨V, hVsub, hVo, hxV⟩ := _root_.mem_nhds_iff.mp (mem_nhds_left x hδ)
    exact ⟨V, hVo, hxV, fun _ hy ↦ hVsub hy⟩
  choose V hVo hxV hVδ using hcov
  obtain ⟨F, hFcov⟩ := isCompact_univ.elim_finite_subcover V hVo
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxV x⟩
  have hrec (x : X) : ∃ Γ : Subgroup G, Γ.FiniteIndex ∧ ∀ g ∈ Γ, g • x ∈ V x :=
    (isRegularlyRecurrent_iff.mp (isPointwiseRegularlyRecurrent_iff.mp hPRR x))
      (V x) (hVo x) (hxV x)
  choose Γ_of hΓfi hΓV using hrec
  refine ⟨⨅ x ∈ F, Γ_of x, finiteIndex_biInf F Γ_of fun x _ ↦ hΓfi x, fun x g hg ↦ ?_⟩
  obtain ⟨x', hx'F, hxV'⟩ := Set.mem_iUnion₂.mp (hFcov (Set.mem_univ x))
  have hxx' : (x', x) ∈ δ := hVδ x' x hxV'
  simp only [Subgroup.mem_iInf] at hg
  have hgx' : (g • x', x') ∈ δ := hδsym (hVδ x' (g • x') (hΓV x' g (hg x' hx'F)))
  have hgx : (g • x, g • x') ∈ δ := hδsym (hδinv g hxx')
  exact hδ3 hgx hgx' hxx'

/-- **Subodometers vs. Uniform Regular Recurrence
(`cor:subodometersUniformlyRegularlyRecurrent`)**: a minimal compact Hausdorff action `(X, G)` is
a subodometer if and only if it is uniformly regularly recurrent. -/
theorem isSubodometer_iff_isUniformlyRegularlyRecurrent {G X : Type*} [Group G] [UniformSpace X]
    [CompactSpace X] [T2Space X] [Nonempty X] [MulAction G X] [ContinuousConstSMul G X]
    [MulAction.IsMinimal G X] :
    IsSubodometer G X ↔ IsUniformlyRegularlyRecurrent G X := by
  refine ⟨fun hX ↦ ?_, fun h ↦ isSubodometer_iff_isPointwiseRegularlyRecurrent.mpr
    h.isPointwiseRegularlyRecurrent⟩
  have ⟨_, _, _, _, _, heq⟩ := isSubodometer_iff.mp hX
  exact isUniformlyRegularlyRecurrent_iff_pointwise_and_equicontinuous.mpr
    ⟨isSubodometer_iff_isPointwiseRegularlyRecurrent.mp hX, heq⟩

/-- **Stone Space Uniform Regular Recurrence (`cor:uniformRegularRecurrenceAndStoneSpaces`)**: on
a Stone space `X`, an action `(X, G)` is uniformly equicontinuous if and only if it is uniformly
regularly recurrent. -/
theorem isUniformEquicontinuous_iff_isUniformlyRegularlyRecurrent_of_totallyDisconnected
    {G X : Type*} [Group G] [UniformSpace X] [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] [MulAction G X] [ContinuousConstSMul G X] :
    MulAction.IsUniformEquicontinuous G X ↔ IsUniformlyRegularlyRecurrent G X := by
  refine ⟨fun heq ↦ isUniformlyRegularlyRecurrent_iff_pointwise_and_equicontinuous.mpr ⟨?_, heq⟩,
    IsUniformlyRegularlyRecurrent.isUniformEquicontinuous⟩
  refine isPointwiseRegularlyRecurrent_iff_decomposesIntoSubodometers.mpr ?_
  refine decomposesIntoSubodometers_iff.mpr ⟨Set.eq_univ_of_forall fun x ↦ ?_,
    fun K hK ↦ SubMulAction.isSubodometer_of_isMinimalSet hK⟩
  exact ⟨closure (MulAction.orbit G x),
    MulAction.isMinimalSet_closure_orbit_of_isUniformEquicontinuous x,
    subset_closure (MulAction.mem_orbit_self x)⟩

/-! ### Section 3.4: Uniform Regular Recurrence of Induced Actions -/

/-- **Uniform Regular Recurrence on $C(X)$ (`lem:regularRecurrenceInCX`)**: for a uniformly
regularly recurrent action `(X, G)`, continuous `f : C(X, ℝ)`, and `ε > 0`, there exists a
finite-index subgroup `Γ ≤ G` such that `‖f - g^* f‖_∞ ≤ ε` for all `g ∈ Γ`. -/
theorem lem_regularRecurrenceInCX {G X : Type*} [Group G] [UniformSpace X] [CompactSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (h : IsUniformlyRegularlyRecurrent G X)
    (f : C(X, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ Γ : Subgroup G, Γ.FiniteIndex ∧
      ∀ g ∈ Γ, ‖f - f.comp ⟨(g • ·), continuous_const_smul g⟩‖ ≤ ε := by
  have huc : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous f.continuous
  have hball : {p : ℝ × ℝ | dist p.1 p.2 < ε} ∈ 𝓤 ℝ :=
    Metric.uniformity_basis_dist.mem_iff.mpr ⟨ε, hε, subset_rfl⟩
  obtain ⟨Γ, hΓfi, hΓ⟩ := (isUniformlyRegularlyRecurrent_iff.mp h) _ (huc hball)
  refine ⟨Γ, hΓfi, fun g hg ↦ (ContinuousMap.norm_le _ hε.le).mpr fun x ↦ ?_⟩
  change ‖f x - f (g • x)‖ ≤ ε
  rw [Real.norm_eq_abs, abs_sub_comm]
  simpa [Real.dist_eq] using (hΓ x g hg).le

/-- Pointwise form of `lem_regularRecurrenceInCX`: `|f x - f (g • x)| ≤ ε` uniformly in `x`. -/
theorem lem_regularRecurrenceInCX_pointwise {G X : Type*} [Group G] [UniformSpace X]
    [CompactSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (h : IsUniformlyRegularlyRecurrent G X) (f : C(X, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ Γ : Subgroup G, Γ.FiniteIndex ∧ ∀ g ∈ Γ, ∀ x : X, |f x - f (g • x)| ≤ ε := by
  obtain ⟨Γ, hΓfi, hΓ⟩ := lem_regularRecurrenceInCX h f hε
  refine ⟨Γ, hΓfi, fun g hg x ↦ ?_⟩
  simpa [Real.norm_eq_abs] using
    (ContinuousMap.norm_coe_le_norm (f - f.comp ⟨(g • ·), continuous_const_smul g⟩) x).trans
      (hΓ g hg)

/-- Equivalence between uniform regular recurrence of `(X, G)` and `(NonemptyCompacts X, G)`. -/
theorem isUniformlyRegularlyRecurrent_iff_nonemptyCompacts {G X : Type*} [Group G]
    [UniformSpace X] [MulAction G X] [ContinuousConstSMul G X] :
    IsUniformlyRegularlyRecurrent G X ↔ IsUniformlyRegularlyRecurrent G (NonemptyCompacts X) := by
  rw [isUniformlyRegularlyRecurrent_iff, isUniformlyRegularlyRecurrent_iff]
  constructor
  · intro hX η hη
    obtain ⟨ε, hε, hsym, hsub⟩ := exists_symm_hausdorffEntourageSet_subset hη
    obtain ⟨Γ, hΓfi, hΓ⟩ := hX ε hε
    refine ⟨Γ, hΓfi, fun A g hg ↦ hsub (mem_hausdorffEntourageSet_iff.mpr ⟨?_, ?_⟩)⟩
    · intro y hy
      rw [coe_smul_nonemptyCompacts] at hy
      obtain ⟨x, hxA, rfl⟩ := Set.mem_smul_set.mp hy
      exact mem_ballEntourageSet_iff.mpr ⟨x, hxA, hΓ x g hg⟩
    · intro x hxA
      refine mem_ballEntourageSet_iff.mpr ⟨g • x, ?_, ?_⟩
      · rw [coe_smul_nonemptyCompacts]
        exact Set.smul_mem_smul_set hxA
      · have hmem : (g • x, x) ∈ ε := hΓ x g hg
        change (x, g • x) ∈ Prod.swap ⁻¹' ε at hmem
        rwa [← hsym] at hmem
  · intro hH ε hε
    let δ : Set (X × X) := ε ∩ Prod.swap ⁻¹' ε
    have hδ : δ ∈ 𝓤 X := symmetrize_mem_uniformity hε
    have hδsym : δ = Prod.swap ⁻¹' δ := by ext ⟨a, b⟩; simp [δ, and_comm]
    obtain ⟨Γ, hΓfi, hΓ⟩ :=
      hH (hausdorffEntourageSet δ) (hausdorffEntourageSet_mem_uniformity hδ hδsym)
    refine ⟨Γ, hΓfi, fun x g hg ↦ ?_⟩
    have hpair := (mem_hausdorffEntourageSet_iff.mp (hΓ ({x} : NonemptyCompacts X) g hg)).1
    have hmem : g • x ∈ ((g • ({x} : NonemptyCompacts X) : NonemptyCompacts X) : Set X) := by
      rw [coe_smul_nonemptyCompacts]
      exact Set.smul_mem_smul_set (Set.mem_singleton x)
    obtain ⟨y, hyx, hxy⟩ := mem_ballEntourageSet_iff.mp (hpair hmem)
    obtain rfl : y = x := Set.mem_singleton_iff.mp hyx
    exact hxy.1

private lemma smul_regularProbabilityMeasure_dirac {G X : Type*} [Group G] [TopologicalSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (g : G) (x : X) :
    g • RegularProbabilityMeasure.dirac x = RegularProbabilityMeasure.dirac (g • x) := by
  apply RegularProbabilityMeasure.toMeasure_injective
  rw [toMeasure_smul_regularProbabilityMeasure, RegularProbabilityMeasure.toMeasure_dirac',
    RegularProbabilityMeasure.toMeasure_dirac', Measure.map_dirac]

/-- Equivalence between uniform regular recurrence of `(X, G)` and of
`(RegularProbabilityMeasure X, G)`. -/
theorem isUniformlyRegularlyRecurrent_iff_regularProbabilityMeasure {G X : Type*} [Group G]
    [UniformSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousConstSMul G X] :
    IsUniformlyRegularlyRecurrent G X ↔
      IsUniformlyRegularlyRecurrent G (RegularProbabilityMeasure X) := by
  constructor
  · intro hX
    rw [isUniformlyRegularlyRecurrent_iff]
    intro η hη
    obtain ⟨⟨s, ε⟩, hε, hsub⟩ :=
      RegularProbabilityMeasure.hasBasis_uniformity_weakStarEntourage.mem_iff.mp hη
    have hrec (f : C(X, ℝ)) :
        ∃ Γ : Subgroup G, Γ.FiniteIndex ∧ ∀ g ∈ Γ, ∀ x : X, |f x - f (g • x)| ≤ ε :=
      lem_regularRecurrenceInCX_pointwise hX f hε
    choose Γ_of hΓfi hΓf using hrec
    refine ⟨⨅ f ∈ s, Γ_of f, finiteIndex_biInf s Γ_of fun f _ ↦ hΓfi f, fun μ g hg ↦ ?_⟩
    refine hsub (RegularProbabilityMeasure.mem_weakStarEntourage_iff.mpr fun f hf ↦ ?_)
    simp only [Subgroup.mem_iInf] at hg
    rw [integral_smul_regularProbabilityMeasure g μ f]
    have hf1 : Integrable (fun x ↦ f (g • x)) μ.toMeasure :=
      (f.continuous.comp (continuous_const_smul g)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hf2 : Integrable (fun x ↦ f x) μ.toMeasure :=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub hf1 hf2]
    calc |∫ x, (f (g • x) - f x) ∂μ.toMeasure|
        ≤ ∫ x, |f (g • x) - f x| ∂μ.toMeasure := abs_integral_le_integral_abs
      _ ≤ ∫ _ : X, ε ∂μ.toMeasure := by
        refine integral_mono (hf1.sub hf2).abs (integrable_const ε) fun x ↦ ?_
        rw [abs_sub_comm]
        exact hΓf f g (hg f hf) x
      _ = ε := by simp [MeasureTheory.integral_const, μ.measureReal_univ]
  · intro hM
    rw [isUniformlyRegularlyRecurrent_iff] at hM ⊢
    intro ε hε
    obtain ⟨η, hη, hηsub⟩ := Filter.mem_comap.mp
      ((RegularProbabilityMeasure.isUniformEmbedding_dirac (X := X)).comap_uniformity ▸ hε)
    obtain ⟨Γ, hΓfi, hΓ⟩ := hM η hη
    refine ⟨Γ, hΓfi, fun x g hg ↦ hηsub ?_⟩
    change (RegularProbabilityMeasure.dirac (g • x), RegularProbabilityMeasure.dirac x) ∈ η
    rw [← smul_regularProbabilityMeasure_dirac g x]
    exact hΓ (RegularProbabilityMeasure.dirac x) g hg

/-- **Inheritance of Uniform Regular Recurrence (`the:HMinheritanceUniformRegularRecurrence`)**:
uniform regular recurrence of `(X, G)`, `(NonemptyCompacts X, G)`, and
`(RegularProbabilityMeasure X, G)` are equivalent. -/
theorem tfae_uniformRegularRecurrence_induced {G X : Type*} [Group G] [UniformSpace X]
    [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] [MulAction G X]
    [ContinuousConstSMul G X] :
    List.TFAE
      [ IsUniformlyRegularlyRecurrent G X,
        IsUniformlyRegularlyRecurrent G (NonemptyCompacts X),
        IsUniformlyRegularlyRecurrent G (RegularProbabilityMeasure X) ] := by
  tfae_have 1 ↔ 2 := isUniformlyRegularlyRecurrent_iff_nonemptyCompacts
  tfae_have 1 ↔ 3 := isUniformlyRegularlyRecurrent_iff_regularProbabilityMeasure
  tfae_finish

/-- **Induced Decomposition (`cor:InducedDynamicsDecompose`)**: if `(X, G)` is uniformly regularly
recurrent, then `(NonemptyCompacts X, G)` and `(RegularProbabilityMeasure X, G)` both decompose
into a disjoint union of subodometers. -/
theorem IsUniformlyRegularlyRecurrent.decomposesIntoSubodometers_induced {G X : Type*} [Group G]
    [UniformSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (h : IsUniformlyRegularlyRecurrent G X) :
    DecomposesIntoSubodometers G (NonemptyCompacts X) ∧
      DecomposesIntoSubodometers G (RegularProbabilityMeasure X) :=
  ⟨isPointwiseRegularlyRecurrent_iff_decomposesIntoSubodometers.mp
      (isUniformlyRegularlyRecurrent_iff_nonemptyCompacts.mp h).isPointwiseRegularlyRecurrent,
    isPointwiseRegularlyRecurrent_iff_decomposesIntoSubodometers.mp
      (isUniformlyRegularlyRecurrent_iff_regularProbabilityMeasure.mp
        h).isPointwiseRegularlyRecurrent⟩

/-- **Induced Dynamics of a Subodometer (`the:INTROInducedDynamicsOfSubodometerDecompose`)**: for
any subodometer `(X, G)`, both `(NonemptyCompacts X, G)` and `(RegularProbabilityMeasure X, G)`
decompose into a disjoint union of subodometers. -/
theorem IsSubodometer.decomposesIntoSubodometers_induced {G X : Type*} [Group G] [UniformSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (hX : IsSubodometer G X) :
    DecomposesIntoSubodometers G (NonemptyCompacts X) ∧
      DecomposesIntoSubodometers G (RegularProbabilityMeasure X) := by
  have ⟨hXcpt, _, _, hXne, hXmin, _⟩ := isSubodometer_iff.mp hX
  have _ := hXcpt; have _ := hXne; have _ := hXmin
  exact (isSubodometer_iff_isUniformlyRegularlyRecurrent.mp hX).decomposesIntoSubodometers_induced

/-- On a minimal compact Hausdorff action `(X, G)`, pointwise and uniform regular recurrence
coincide for `(NonemptyCompacts X, G)`. -/
theorem isPointwiseRegularlyRecurrent_nonemptyCompacts_iff_uniform {G X : Type*} [Group G]
    [UniformSpace X] [CompactSpace X] [T2Space X] [Nonempty X] [MulAction G X]
    [ContinuousConstSMul G X] [MulAction.IsMinimal G X] :
    IsPointwiseRegularlyRecurrent G (NonemptyCompacts X) ↔
      IsUniformlyRegularlyRecurrent G (NonemptyCompacts X) := by
  refine ⟨fun hH ↦ ?_, IsUniformlyRegularlyRecurrent.isPointwiseRegularlyRecurrent⟩
  have heq (g : G) (x : X) :
      ({g • x} : NonemptyCompacts X) = g • ({x} : NonemptyCompacts X) := by
    ext z; rw [coe_smul_nonemptyCompacts]; simp [Set.smul_set_singleton]
  have hind : Topology.IsInducing ({·} : X → NonemptyCompacts X) :=
    (NonemptyCompacts.isClosedEmbedding_singleton_iff.mpr inferInstance).isEmbedding.isInducing
  have hPRR : IsPointwiseRegularlyRecurrent G X :=
    isPointwiseRegularlyRecurrent_of_inducing ({·} : X → NonemptyCompacts X) hind heq hH
  exact isUniformlyRegularlyRecurrent_iff_nonemptyCompacts.mp
    (isSubodometer_iff_isUniformlyRegularlyRecurrent.mp
      (isSubodometer_iff_isPointwiseRegularlyRecurrent.mpr hPRR))

/-- On a minimal compact Hausdorff action `(X, G)`, pointwise and uniform regular recurrence
coincide for `(RegularProbabilityMeasure X, G)`. -/
theorem isPointwiseRegularlyRecurrent_regularProbabilityMeasure_iff_uniform
    {G X : Type*} [Group G] [UniformSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X]
    [MulAction.IsMinimal G X] :
    IsPointwiseRegularlyRecurrent G (RegularProbabilityMeasure X) ↔
      IsUniformlyRegularlyRecurrent G (RegularProbabilityMeasure X) := by
  refine ⟨fun hM ↦ ?_, IsUniformlyRegularlyRecurrent.isPointwiseRegularlyRecurrent⟩
  have hPRR : IsPointwiseRegularlyRecurrent G X :=
    isPointwiseRegularlyRecurrent_of_inducing
      (RegularProbabilityMeasure.dirac : X → RegularProbabilityMeasure X)
      RegularProbabilityMeasure.isClosedEmbedding_dirac.isEmbedding.isInducing
      (fun g x ↦ (smul_regularProbabilityMeasure_dirac g x).symm) hM
  exact isUniformlyRegularlyRecurrent_iff_regularProbabilityMeasure.mp
    (isSubodometer_iff_isUniformlyRegularlyRecurrent.mp
      (isSubodometer_iff_isPointwiseRegularlyRecurrent.mpr hPRR))

/-! ### Section 3.5: Intrinsic Regular Recurrence -/

/-- **Regular Recurrence via Basepoint Eigenvalues (`lem:regularRecurrenceAndEigensets`)**: in a
subodometer `(X, G)`, for every entourage `ε ∈ 𝓤 X` and point `x : X`, there exists a basepoint
eigenvalue `Γ ∈ basepointEigenvalues G x` such that `(g • x, x) ∈ ε` for all `g ∈ Γ`. -/
theorem lem_regularRecurrenceAndEigensets {G X : Type*} [Group G] [UniformSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (hX : IsSubodometer G X) {ε : Set (X × X)} (hε : ε ∈ 𝓤 X) (x : X) :
    ∃ Γ ∈ basepointEigenvalues G x, ∀ g ∈ Γ, (g • x, x) ∈ ε := by
  have ⟨hXcpt, hXt2, _, hXne, hXmin, _⟩ := isSubodometer_iff.mp hX
  have _ := hXcpt; have _ := hXt2; have _ := hXne; have _ := hXmin
  obtain ⟨R, hR, hRε, _, hReq, hRinv⟩ := (isSubodometer_iff_basis_invariant_eqRel G X).mp hX ε hε
  let s : Setoid X := ⟨fun a b ↦ (a, b) ∈ R, hReq⟩
  have _ : DiscreteTopology (Quotient s) := discreteTopology_iff_isOpen_singleton.mpr fun q ↦
    Quotient.inductionOn q fun _ ↦ isOpen_coinduced.mpr <| isOpen_iff_mem_nhds.mpr fun b hb ↦
      Filter.mem_of_superset (mem_nhds_left b hR) fun _ hz ↦
        Quotient.sound (hReq.symm (hReq.trans (hReq.symm (Quotient.eq.mp hb)) hz))
  have _ : Finite (Quotient s) := finite_of_compact_of_discrete
  let _ := MulAction.quotientAction hRinv; have _ := MulAction.isMinimal_quotient hRinv
  let q₀ := Quotient.mk s x; let Γ := MulAction.stabilizer G q₀
  have _ := finiteIndex_stabilizer_of_finite (G := G) q₀
  have _ : Finite (G ⧸ Γ) := Subgroup.fintypeQuotientOfFiniteIndex.finite
  obtain ⟨ι, hι, hιq₀⟩ := (exists_conjugacy_iff_stabilizer_eq q₀
    (QuotientGroup.mk (s := Γ) 1)).mpr (MulAction.stabilizer_quotient Γ).symm
  let π : X → G ⧸ Γ := ι ∘ Quotient.mk s
  have hπ : IsFactorMap G π := isFactorMap_iff.mpr
    ⟨ι.continuous.comp continuous_quotient_mk', ι.surjective.comp Quotient.mk_surjective,
      fun g z ↦ (congrArg ι (MulAction.quotientAction_smul_mk hRinv g z).symm).trans
        ((isConjugacy_iff.mp hι) g (Quotient.mk s z))⟩
  refine ⟨Γ, mem_basepointEigenvalues_iff.mpr ⟨‹_›, π, hπ, hιq₀⟩, fun g hg ↦ hRε ?_⟩
  have hq : g • q₀ = q₀ := MulAction.mem_stabilizer_iff.mp hg
  change (MulAction.quotientAction hRinv).toSMul.smul g (Quotient.mk s x) = Quotient.mk s x at hq
  rw [MulAction.quotientAction_smul_mk] at hq; exact Quotient.exact hq

/-- **Odometer Characterization via Intrinsic Regular Recurrence
(`pro:characterizationOdometerAsIntrinsicallyRegularlyRecurrent`)**: a minimal compact Hausdorff
action `(X, G)` is an odometer if and only if it is intrinsically regularly recurrent. -/
theorem isOdometer_iff_isIntrinsicallyRegularlyRecurrent {G X : Type*} [Group G] [UniformSpace X]
    [CompactSpace X] [T2Space X] [Nonempty X] [MulAction G X] [ContinuousConstSMul G X]
    [MulAction.IsMinimal G X] :
    IsOdometer G X ↔ IsIntrinsicallyRegularlyRecurrent G X := by
  constructor
  · intro hodo
    have hXsub : IsSubodometer G X := (isOdometer_iff.mp hodo).1
    have hscale : IsScale (eigenvalues G X) := ((isOdometer_tfae hXsub).out 1 3).mp hodo
    have hIC := isIntersectionClosed_iff.mp
      ((isScale_eigenvalues_iff_isIntersectionClosed G X).mp hscale)
    rw [isIntrinsicallyRegularlyRecurrent_iff]; intro ε hε
    obtain ⟨R, hR, hRε, _, hReq, hRinv⟩ :=
      (isSubodometer_iff_basis_invariant_eqRel G X).mp hXsub ε hε
    obtain ⟨F, hFcov⟩ := isCompact_univ.elim_finite_subcover
      (fun x : X ↦ {y : X | (x, y) ∈ R}) (fun x ↦ isOpen_eqRel_ball_left hR hReq x)
      fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hReq.refl x⟩
    have hFne : F.Nonempty := let ⟨x₀⟩ := ‹Nonempty X›
      let ⟨x, hxF, _⟩ := Set.mem_iUnion₂.mp (hFcov (Set.mem_univ x₀)); ⟨x, hxF⟩
    have heig (x : X) : ∃ Γ ∈ eigenvalues G X, ∀ g ∈ Γ, (g • x, x) ∈ R := by
      obtain ⟨Γ, hΓbp, hΓR⟩ := lem_regularRecurrenceAndEigensets hXsub hR x
      exact ⟨Γ, basepointEigenvalues_subset_eigenvalues x hΓbp, hΓR⟩
    choose Γ_of hΓeig hΓR using heig
    have hmem (s : Finset X) (hs : s.Nonempty) : s.inf' hs Γ_of ∈ eigenvalues G X := by
      classical
      exact hs.cons_induction (fun a ↦ by simpa using hΓeig a) fun a s _ hne ih ↦ by
        rw [Finset.inf'_cons]; exact hIC (Γ_of a) (hΓeig a) (s.inf' hne Γ_of) ih
    refine ⟨F.inf' hFne Γ_of, hmem F hFne, fun x g hg ↦ hRε ?_⟩
    obtain ⟨x', hx'F, hxx'⟩ := Set.mem_iUnion₂.mp (hFcov (Set.mem_univ x))
    exact hReq.trans (hReq.trans (hReq.symm (hRinv g x' x hxx'))
      (hΓR x' g ((Finset.inf'_le Γ_of hx'F) hg))) hxx'
  · intro hIRR
    have hURR : IsUniformlyRegularlyRecurrent G X := by
      rw [isUniformlyRegularlyRecurrent_iff]; intro ε hε
      obtain ⟨Γ, hΓ, hball⟩ := (isIntrinsicallyRegularlyRecurrent_iff.mp hIRR) ε hε
      exact ⟨Γ, (mem_eigenvalues_iff.mp hΓ).1, hball⟩
    have hXsub : IsSubodometer G X := isSubodometer_iff_isUniformlyRegularlyRecurrent.mpr hURR
    refine ((isOdometer_tfae hXsub).out 3 1).mp (isScale_iff.mpr
      ⟨fun _ h ↦ (mem_eigenvalues_iff.mp h).1, fun Γ₁ hΓ₁ Γ₂ hΓ₂ ↦ ?_⟩)
    obtain ⟨π₁, hπ₁⟩ := isFactorOf_iff.mp (mem_eigenvalues_iff.mp hΓ₁).2
    obtain ⟨π₂, hπ₂⟩ := isFactorOf_iff.mp (mem_eigenvalues_iff.mp hΓ₂).2
    obtain ⟨hπ₁c, hπ₁s, hπ₁eq⟩ := isFactorMap_iff.mp hπ₁
    obtain ⟨hπ₂c, hπ₂s, hπ₂eq⟩ := isFactorMap_iff.mp hπ₂
    let ε₁ : Set (X × X) := (Prod.map π₁ π₁) ⁻¹' Set.diagonal (G ⧸ Γ₁)
    let ε₂ : Set (X × X) := (Prod.map π₂ π₂) ⁻¹' Set.diagonal (G ⧸ Γ₂)
    have hε₁ : ε₁ ∈ 𝓤 X := nhdsSet_diagonal_eq_uniformity (α := X) ▸
      ((isOpen_discrete _).preimage (hπ₁c.prodMap hπ₁c)).mem_nhdsSet.mpr
        fun ⟨_, _⟩ (h : _ = _) ↦ congrArg π₁ h
    have hε₂ : ε₂ ∈ 𝓤 X := nhdsSet_diagonal_eq_uniformity (α := X) ▸
      ((isOpen_discrete _).preimage (hπ₂c.prodMap hπ₂c)).mem_nhdsSet.mpr
        fun ⟨_, _⟩ (h : _ = _) ↦ congrArg π₂ h
    obtain ⟨Γ, hΓ, hball⟩ := (isIntrinsicallyRegularlyRecurrent_iff.mp hIRR) (ε₁ ∩ ε₂)
      (Filter.inter_mem hε₁ hε₂)
    refine ⟨Γ, hΓ, le_inf (fun g hg ↦ ?_) (fun g hg ↦ ?_)⟩
    · obtain ⟨x₁, hx₁⟩ := hπ₁s (QuotientGroup.mk 1)
      have heq : π₁ (g • x₁) = π₁ x₁ := (hball x₁ g hg).1
      rw [hπ₁eq, hx₁] at heq
      have hmem : (1 : G)⁻¹ * g ∈ Γ₁ := QuotientGroup.eq.mp (by simpa using heq.symm)
      simpa using hmem
    · obtain ⟨x₂, hx₂⟩ := hπ₂s (QuotientGroup.mk 1)
      have heq : π₂ (g • x₂) = π₂ x₂ := (hball x₂ g hg).2
      rw [hπ₂eq, hx₂] at heq
      have hmem : (1 : G)⁻¹ * g ∈ Γ₂ := QuotientGroup.eq.mp (by simpa using heq.symm)
      simpa using hmem

end

end Papers.arxiv_2602_11034
