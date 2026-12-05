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
# Hyperspaces and Quasifactors of Subodometers (`arXiv:2602.11034`)

Formalizes Section 4 (`main.tex:907-1188`) and the hyperspace characterization in the Introduction
(`main.tex:171-173`) of María Isabel Cortez and Till Hauser, *"Induced dynamics and quasifactors
for minimal equicontinuous actions on Stone spaces"* (`arXiv:2602.11034`).

## Main declarations

- `exists_quasifactor_areConjugated_of_isFactorOf` (`pro:hyperspacefactorsAsQuasifactors`):
  every Hausdorff factor of a subodometer is conjugated to a quasifactor.
- `isFactorOf_of_isQuasifactor_of_isOdometer`, `quasifactor_iff_isFactorOf_of_isOdometer`
  (`pro:hyperspaceOdometersQFareExactlyF`): for an odometer, the quasifactors are up to conjugacy
  precisely the factors.
- `isFactorOf_envelopingOdometer_of_isQuasifactor`
  (`cor:hyperspaceQuasifactorsAreFactorsOfEnvelopingOdometer`): every quasifactor of a subodometer
  is a factor of its enveloping odometer.
- `lem_quasiFactorConstruction_stabilizer`, `lem_quasiFactorConstruction_not_factor`
  (`lem:quasiFactorConstruction`): construction of finite non-factor quasifactors from non-normal
  settled eigenvalues.
- `conjSubgroup_conjInter`, `eq_conjSubgroup_of_le`, `exists_subset_conjInter_eq`
  (`lem:conjugationInsights`), `lem_creatingEsettledSets`,
  `isOdometer_iff_forall_isSettled_normal` (`pro:filteredEigensetsViaEsettled`),
  `exists_eigenvalue_ssubset` (`lem:indicesInInfiniteEigensets`),
  `exists_eigenvalue_le_relIndex_ge`: settled-subgroup and infinite-eigenset machinery.
- `tfae_isOdometer_hyperspace_quasifactors`, `isOdometer_iff_isAutoRegular_of_infinite`,
  `isOdometer_iff_forall_isQuasifactor_isFactorOf`,
  `isOdometer_iff_forall_finite_isQuasifactor_isFactorOf`
  (`the:hyperspaceCharacterizationOdometerViaQuasifactors`),
  `isOdometer_iff_decomposesIntoFactors_nonemptyCompacts`: main characterization of infinite
  odometers via hyperspace quasifactors and factor decompositions.
- `pro_verySmallPhaseSpaces`, `isOdometer_of_natCard_le_two`: small phase-space results (`|X| ≤ 3`
  and `|X| ≤ 2`).

## Source correspondence

- `main.tex`: Introduction (`171-173`) and Section 4 (`907-1188`).
- Note: in `pro:verySmallPhaseSpaces`, `[Finite X]` is stated explicitly to distinguish finite
  spaces of cardinality `≤ 3` from infinite types (where `Nat.card X = 0` in Mathlib).
-/

open Filter Set TopologicalSpace UniformSpace
open scoped Pointwise Topology Uniformity Papers.arxiv_2602_11034

namespace Papers.arxiv_2602_11034

public section

/-! ### Section 1: Factors as Quasifactors and the Enveloping Odometer Corollary -/

/-- **Proposition (`pro:hyperspacefactorsAsQuasifactors`)**: any Hausdorff factor of a subodometer
`(X, G)` is conjugated to a quasifactor of `(X, G)`. -/
theorem exists_quasifactor_areConjugated_of_isFactorOf {G X Y : Type*} [Group G]
    [UniformSpace X] [TopologicalSpace Y] [T2Space Y] [MulAction G X] [ContinuousConstSMul G X]
    [MulAction G Y] [ContinuousConstSMul G Y] (hX : IsSubodometer G X) (hXY : IsFactorOf G X Y) :
    ∃ (Z : Set (NonemptyCompacts X)) (hZ : IsQuasifactor G Z),
      AreConjugated G Y (SubMulAction.ofIsMinimalSet (isQuasifactor_iff.mp hZ)) := by
  have ⟨_, _, _, ⟨x₀⟩, _, _⟩ := isSubodometer_iff.mp hX
  obtain ⟨π, hπ⟩ := isFactorOf_iff.mp hXY
  obtain ⟨hπc, hπs, hπeq⟩ := isFactorMap_iff.mp hπ
  have hopen : IsOpenMap π :=
    MulAction.isOpenMap_of_equivariant_of_isMinimal_isUniformEquicontinuous hπc hπs hπeq
  have hemb := NonemptyCompacts.isClosedEmbedding_nonemptyCompactFiberMap π hπc hπs hopen
  let φ := Topology.nonemptyCompactFiberMap π hπc hπs
  have hφeq (g : G) (y : Y) : φ (g • y) = g • φ y := SetLike.coe_injective <| by
    ext x
    rw [Topology.coe_nonemptyCompactFiberMap, coe_smul_nonemptyCompacts,
      Set.mem_smul_set_iff_inv_smul_mem, Topology.coe_nonemptyCompactFiberMap,
      Set.mem_preimage, Set.mem_singleton_iff, Set.mem_preimage, Set.mem_singleton_iff,
      hπeq g⁻¹ x, inv_smul_eq_iff]
  have _ : CompactSpace Y := hπs.compactSpace hπc
  have _ : Nonempty Y := ⟨π x₀⟩
  have _ : MulAction.IsMinimal G Y :=
    MulAction.IsMinimal.of_surjective_equivariant (φ := id) hπc hπs hπeq
  let Z : Set (NonemptyCompacts X) := Set.range φ
  have hZ_min : MulAction.IsMinimalSet G Z := by
    rw [show Z = φ '' Set.univ from Set.image_univ.symm]
    exact (MulAction.isMinimalSet_univ_iff.mpr ⟨‹_›, ‹_›⟩).image_of_surjective
      Function.surjective_id hemb.continuous hφeq isCompact_univ
  have hZ : IsQuasifactor G Z := isQuasifactor_iff.mpr hZ_min
  let ψ : Y → SubMulAction.ofIsMinimalSet (isQuasifactor_iff.mp hZ) := fun y ↦
    ⟨φ y, (SubMulAction.mem_ofIsMinimalSet_iff (isQuasifactor_iff.mp hZ)).mpr
      (Set.mem_range_self y)⟩
  have hψ_bij : Function.Bijective ψ :=
    ⟨fun _ _ h ↦ hemb.injective (congrArg Subtype.val h), fun ⟨_, hA⟩ ↦
      let ⟨y, hy⟩ := (SubMulAction.mem_ofIsMinimalSet_iff (isQuasifactor_iff.mp hZ)).mp hA
      ⟨y, Subtype.ext hy⟩⟩
  refine ⟨Z, hZ, areConjugated_iff.mpr ⟨Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective ψ hψ_bij) (hemb.continuous.subtype_mk _),
    fun g y ↦ Subtype.ext (hφeq g y)⟩⟩

private lemma isFactorOf_of_isAutoRegular_of_isQuasifactor {G X : Type*} [Group G]
    [UniformSpace X] [CompactSpace X] [T2Space X] [Nonempty X] [MulAction G X]
    [ContinuousConstSMul G X] [MulAction.IsMinimal G X] [MulAction.IsUniformEquicontinuous G X]
    [MulAction.IsAutoRegular G X] {Y : Set (NonemptyCompacts X)} (hY : IsQuasifactor G Y) :
    IsFactorOf G X (SubMulAction.ofIsMinimalSet (isQuasifactor_iff.mp hY)) := by
  have hYm := isQuasifactor_iff.mp hY
  obtain ⟨π, hπrng, hπc, hπeq⟩ := MulAction.exists_factorMap_of_isAutoRegular_of_quasifactor
    (G := G) hYm.nonempty hYm.isClosed (fun g A hA ↦ by
      rw [← smul_nonemptyCompacts_eq_map]; exact hYm.smul_mem g hA)
    fun Z hZY hZne hZcl hZinv ↦ hYm.eq_of_subset hZY hZne hZcl fun g ↦ by
      rintro _ ⟨A, hA, rfl⟩
      change g • A ∈ Z
      rw [smul_nonemptyCompacts_eq_map]
      exact hZinv g A hA
  let ρ : X → SubMulAction.ofIsMinimalSet hYm := fun x ↦
    ⟨π x, (SubMulAction.mem_ofIsMinimalSet_iff hYm).mpr (hπrng ▸ Set.mem_range_self x)⟩
  refine isFactorOf_iff.mpr ⟨ρ, isFactorMap_iff.mpr ⟨hπc.subtype_mk _, ?_, fun g x ↦ ?_⟩⟩
  · rintro ⟨A, hA⟩
    obtain ⟨x, hx⟩ := hπrng ▸ (SubMulAction.mem_ofIsMinimalSet_iff hYm).mp hA
    exact ⟨x, Subtype.ext hx⟩
  · exact Subtype.ext ((hπeq g x).trans (smul_nonemptyCompacts_eq_map g (π x)).symm)

/-- For an odometer `(X, G)`, every quasifactor of `(X, G)` is a factor of `(X, G)`. -/
theorem isFactorOf_of_isQuasifactor_of_isOdometer {G X : Type*} [Group G] [UniformSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (hX : IsOdometer G X)
    {Y : Set (NonemptyCompacts X)} (hY : IsQuasifactor G Y) :
    IsFactorOf G X (SubMulAction.ofIsMinimalSet (isQuasifactor_iff.mp hY)) := by
  obtain ⟨hXsub, hXrot⟩ := isOdometer_iff.mp hX
  have ⟨_, _, _, _, _, _⟩ := isSubodometer_iff.mp hXsub
  obtain ⟨grp, topgrp, φ, hact⟩ := isGroupRotation_iff.mp hXrot
  let _ := grp; let _ := topgrp
  have _ := MulAction.IsAutoRegular.of_groupRotation φ hact
  exact isFactorOf_of_isAutoRegular_of_isQuasifactor hY

/-- **Proposition (`pro:hyperspaceOdometersQFareExactlyF`)**: whenever `(X, G)` is an odometer,
up to conjugacy the quasifactors of `(X, G)` are precisely the factors of `(X, G)`. -/
theorem quasifactor_iff_isFactorOf_of_isOdometer {G X Y : Type*} [Group G] [UniformSpace X]
    [TopologicalSpace Y] [T2Space Y] [MulAction G X] [ContinuousConstSMul G X] [MulAction G Y]
    [ContinuousConstSMul G Y] (hX : IsOdometer G X) :
    IsFactorOf G X Y ↔
      ∃ (Z : Set (NonemptyCompacts X)) (hZ : IsQuasifactor G Z),
        AreConjugated G Y (SubMulAction.ofIsMinimalSet (isQuasifactor_iff.mp hZ)) :=
  ⟨exists_quasifactor_areConjugated_of_isFactorOf (isOdometer_iff.mp hX).1,
   fun ⟨_, hZ, hconj⟩ ↦
     (isFactorOf_of_isQuasifactor_of_isOdometer hX hZ).of_areConjugated hconj.symm⟩

/-- **Corollary (`cor:hyperspaceQuasifactorsAreFactorsOfEnvelopingOdometer`)**: any quasifactor
of a subodometer `(X, G)` is a factor of its enveloping odometer `EnvelopingOdometer G X`. -/
theorem isFactorOf_envelopingOdometer_of_isQuasifactor {G X : Type*} [Group G] [UniformSpace X]
    [MulAction G X] [MulAction.IsUniformEquicontinuous G X] (hX : IsSubodometer G X)
    {Y : Set (NonemptyCompacts X)} (hY : IsQuasifactor G Y) :
    IsFactorOf G (EnvelopingOdometer G X)
      (SubMulAction.ofIsMinimalSet (isQuasifactor_iff.mp hY)) := by
  have ⟨_, _, _, ⟨x₀⟩, _, _⟩ := isSubodometer_iff.mp hX
  let π : EnvelopingOdometer G X → X := EnvelopingOdometer.eval x₀
  obtain ⟨hπc, hπs, hπeq⟩ := isFactorMap_iff.mp (EnvelopingOdometer.isFactorMap_eval (G := G) x₀)
  let πH : NonemptyCompacts (EnvelopingOdometer G X) → NonemptyCompacts X :=
    NonemptyCompacts.map π hπc
  have hπHc : Continuous πH := hπc.nonemptyCompacts_map
  have hπHeq (g : G) (A : NonemptyCompacts (EnvelopingOdometer G X)) : πH (g • A) = g • πH A :=
    SetLike.coe_injective <| by
      ext x
      simp only [πH, NonemptyCompacts.coe_map, coe_smul_nonemptyCompacts, Set.mem_image,
        Set.mem_smul_set]
      constructor
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨π p, ⟨p, hp, rfl⟩, (hπeq g p).symm⟩
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨g • p, ⟨p, hp, rfl⟩, hπeq g p⟩
  have hπHs : Function.Surjective πH := fun K ↦ by
    obtain ⟨x, hx⟩ := K.nonempty
    obtain ⟨p, hp⟩ := hπs x
    refine ⟨⟨⟨π ⁻¹' (K : Set X), (K.isCompact.isClosed.preimage hπc).isCompact⟩,
      ⟨p, by change EnvelopingOdometer.eval x₀ p ∈ (K : Set X); rw [hp]; exact hx⟩⟩,
      SetLike.coe_injective (Set.image_preimage_eq (K : Set X) hπs)⟩
  have hYm := isQuasifactor_iff.mp hY
  let C : Set (NonemptyCompacts (EnvelopingOdometer G X)) := πH ⁻¹' Y
  have hCne : C.Nonempty :=
    let ⟨K, hKY⟩ := hYm.nonempty
    let ⟨A, hA⟩ := hπHs K
    ⟨A, by change πH A ∈ Y; rw [hA]; exact hKY⟩
  have hCcl : IsClosed C := hYm.isClosed.preimage hπHc
  have hCinv : ∀ g : G, g • C ⊆ C := by
    rintro g _ ⟨A, hAC, rfl⟩; change πH (g • A) ∈ Y; rw [hπHeq]; exact hYm.smul_mem g hAC
  obtain ⟨Z, hZC, hZm⟩ :=
    MulAction.exists_isMinimalSet_of_isCompact_isClosed hCne hCcl.isCompact hCcl hCinv
  have hZ : IsQuasifactor G Z := isQuasifactor_iff.mpr hZm
  have hImg : πH '' Z = Y := hYm.eq_of_subset (Set.image_subset_iff.mpr hZC)
    (hZm.nonempty.image πH) (hZm.isClosed.isCompact.image hπHc).isClosed fun g ↦ by
      rintro _ ⟨_, ⟨A, hAZ, rfl⟩, rfl⟩
      exact ⟨g • A, hZm.smul_mem g hAZ, hπHeq g A⟩
  have hZY :
      IsFactorOf G (SubMulAction.ofIsMinimalSet hZm) (SubMulAction.ofIsMinimalSet hYm) := by
    refine isFactorOf_iff.mpr ⟨fun A ↦ ⟨πH A.1, (SubMulAction.mem_ofIsMinimalSet_iff hYm).mpr
      (hImg ▸ Set.mem_image_of_mem πH ((SubMulAction.mem_ofIsMinimalSet_iff hZm).mp A.2))⟩,
      isFactorMap_iff.mpr ⟨(hπHc.comp continuous_subtype_val).subtype_mk _, fun ⟨B, hB⟩ ↦ ?_,
        fun g A ↦ Subtype.ext (hπHeq g A.1)⟩⟩
    obtain ⟨A, hAZ, hAB⟩ := hImg.symm ▸ (SubMulAction.mem_ofIsMinimalSet_iff hYm).mp hB
    exact ⟨⟨A, (SubMulAction.mem_ofIsMinimalSet_iff hZm).mpr hAZ⟩, Subtype.ext hAB⟩
  exact (isFactorOf_of_isQuasifactor_of_isOdometer EnvelopingOdometer.isOdometer hZ).trans hZY

/-! ### Section 2: Quasifactors via Settled Subgroups -/

/-- **Lemma (`lem:quasiFactorConstruction`, part (i))**: for `Λ ≤ Γ` with `[Γ : Λ] ≥ 3`,
`g ∉ Γ`, and `A = π_Γ⁻¹(Γ) ∪ π_Λ⁻¹(gΛ)`, the stabilizer of `A` in `G` is
`Γ ⊓ conjSubgroup Λ g`. -/
theorem lem_quasiFactorConstruction_stabilizer {G X : Type*} [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] {g : G} {Γ Λ : Subgroup G} (hΛΓ : Λ ≤ Γ)
    {π_Λ : X → G ⧸ Λ} (hπΛ : IsFactorMap G π_Λ) {A : NonemptyCompacts X}
    (hA : (A : Set X) =
      (scaleProj hΛΓ ∘ π_Λ) ⁻¹' {QuotientGroup.mk 1} ∪ π_Λ ⁻¹' {QuotientGroup.mk g})
    (hg : g ∉ Γ) (hidx : 3 ≤ Λ.relIndex Γ) :
    MulAction.stabilizer G A = Γ ⊓ conjSubgroup Λ g := by
  obtain ⟨_, hπΛs, hπΛeq⟩ := isFactorMap_iff.mp hπΛ
  let C₀ : Set (G ⧸ Λ) := scaleProj hΛΓ ⁻¹' {QuotientGroup.mk 1}
  let S : Set (G ⧸ Λ) := C₀ ∪ {QuotientGroup.mk g}
  have hA_pre : (A : Set X) = π_Λ ⁻¹' S := by rw [hA]; rfl
  have hsmul_pre (k : G) : k • (π_Λ ⁻¹' S) = π_Λ ⁻¹' (k • S) := by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_preimage, Set.mem_preimage, hπΛeq k⁻¹ x,
      ← Set.mem_smul_set_iff_inv_smul_mem]
  have hstab_iff (h : G) : h ∈ MulAction.stabilizer G A ↔ h • S = S := by
    rw [MulAction.mem_stabilizer_iff, ← SetLike.coe_set_eq, coe_smul_nonemptyCompacts,
      hA_pre, hsmul_pre]
    exact (Set.preimage_injective.mpr hπΛs).eq_iff
  have hC₀_mk (x : G) : QuotientGroup.mk (s := Λ) x ∈ C₀ ↔ x ∈ Γ := by
    change scaleProj hΛΓ (QuotientGroup.mk (s := Λ) x) = QuotientGroup.mk (s := Γ) 1 ↔ x ∈ Γ
    rw [scaleProj_mk, QuotientGroup.eq, mul_one, Γ.inv_mem_iff]
  have hC₀_smul {h : G} (hh : h ∈ Γ) {q : G ⧸ Λ} (hq : q ∈ C₀) : h • q ∈ C₀ := by
    change scaleProj hΛΓ (h • q) = QuotientGroup.mk (s := Γ) 1
    rw [scaleProj_smul, show scaleProj hΛΓ q = QuotientGroup.mk (s := Γ) 1 from hq]
    change QuotientGroup.mk (s := Γ) (h * 1) = QuotientGroup.mk 1
    rw [mul_one, QuotientGroup.eq]
    simpa using Γ.inv_mem hh
  ext h
  rw [hstab_iff]
  constructor
  · intro hS
    let e : (Γ ⧸ Λ.subgroupOf Γ) ≃ C₀ :=
      { toFun := Quotient.lift (fun x : Γ ↦ ⟨QuotientGroup.mk (s := Λ) x.1,
          (hC₀_mk x.1).mpr x.2⟩) fun x y hxy ↦ Subtype.ext <| QuotientGroup.eq.mpr <|
            (QuotientGroup.leftRel_apply.mp hxy : x⁻¹ * y ∈ Λ.subgroupOf Γ)
        invFun := fun ⟨q, hq⟩ ↦ QuotientGroup.mk ⟨q.out, (hC₀_mk q.out).mp <| by
          simpa [Quotient.out_eq'] using hq⟩
        left_inv := fun q ↦ Quotient.inductionOn q fun x ↦ QuotientGroup.eq.mpr <| by
          change (Quotient.out (QuotientGroup.mk (s := Λ) x.1))⁻¹ * x.1 ∈ Λ
          exact QuotientGroup.eq.mp (Quotient.out_eq' (QuotientGroup.mk (s := Λ) x.1))
        right_inv := fun ⟨q, hq⟩ ↦ Subtype.ext (Quotient.out_eq' q) }
    have hcard : 3 ≤ Nat.card C₀ := by
      rw [← Nat.card_congr e]
      exact hidx
    have hnt : Nontrivial C₀ := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      have hle : Nat.card C₀ ≤ 1 := by
        by_cases hne : Nonempty C₀
        · rw [Nat.card_unique]
        · have : IsEmpty C₀ := not_nonempty_iff.mp hne
          rw [Nat.card_of_isEmpty]
          omega
      omega
    obtain ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩, hqne⟩ := hnt
    have hne' : h • q₁ ≠ h • q₂ := fun heq ↦
      hqne (Subtype.ext (by simpa using congrArg (h⁻¹ • ·) heq))
    have hq₁S : h • q₁ ∈ S := hS ▸ Set.smul_mem_smul_set (Or.inl hq₁)
    have hq₂S : h • q₂ ∈ S := hS ▸ Set.smul_mem_smul_set (Or.inl hq₂)
    have hhit : ∃ q ∈ C₀, h • q ∈ C₀ := by
      rcases hq₁S with h1 | h1
      · exact ⟨q₁, hq₁, h1⟩
      · rcases hq₂S with h2 | h2
        · exact ⟨q₂, hq₂, h2⟩
        · exact False.elim (hne' (h1.trans h2.symm))
    obtain ⟨q, hqC, hhqC⟩ := hhit
    have hhΓ : h ∈ Γ := by
      have heq1 : scaleProj hΛΓ q = QuotientGroup.mk (s := Γ) 1 := hqC
      have heq2 : scaleProj hΛΓ (h • q) = QuotientGroup.mk (s := Γ) 1 := hhqC
      rw [scaleProj_smul, heq1] at heq2
      change QuotientGroup.mk (s := Γ) (h * 1) = QuotientGroup.mk 1 at heq2
      rw [mul_one, QuotientGroup.eq] at heq2
      simpa using Γ.inv_mem heq2
    refine ⟨hhΓ, ?_⟩
    have hgS : h • QuotientGroup.mk (s := Λ) g ∈ S :=
      hS ▸ Set.smul_mem_smul_set (Or.inr rfl)
    rcases hgS with hC | hpt
    · exfalso
      have hback : QuotientGroup.mk (s := Λ) g ∈ C₀ := by
        simpa using hC₀_smul (Γ.inv_mem hhΓ) hC
      exact hg ((hC₀_mk g).mp hback)
    · rw [Set.mem_singleton_iff] at hpt
      change QuotientGroup.mk (s := Λ) (h * g) = QuotientGroup.mk g at hpt
      rw [QuotientGroup.eq] at hpt
      exact mem_conjSubgroup_iff.mpr (by simpa [mul_assoc] using Λ.inv_mem hpt)
  · rintro ⟨hhΓ, hhΛ⟩
    have hsub {k : G} (hkΓ : k ∈ Γ) (hkΛ : k ∈ conjSubgroup Λ g) : k • S ⊆ S := by
      rintro _ ⟨q, hqS, rfl⟩
      rcases hqS with hqC | rfl
      · exact Or.inl (hC₀_smul hkΓ hqC)
      · refine Or.inr ?_
        change QuotientGroup.mk (s := Λ) (k * g) = QuotientGroup.mk g
        rw [QuotientGroup.eq]
        simpa [mul_assoc] using Λ.inv_mem (mem_conjSubgroup_iff.mp hkΛ)
    refine Set.Subset.antisymm (hsub hhΓ hhΛ) fun q hqS ↦ ?_
    have hinv_sub := hsub (Γ.inv_mem hhΓ) ((conjSubgroup Λ g).inv_mem hhΛ)
    simpa using Set.smul_mem_smul_set (a := h) (hinv_sub (Set.smul_mem_smul_set (a := h⁻¹) hqS))

/-- **Lemma (`lem:quasiFactorConstruction`, part (ii))**: if `Γ` is settled,
`conjSubgroup Γ g ≠ Γ`, and `3 ≤ Λ.relIndex Γ`, then `Y := closure (MulAction.orbit G A)` is a
finite quasifactor of `(X, G)` that is not a factor of `(X, G)`. -/
theorem lem_quasiFactorConstruction_not_factor {G X : Type*} [Group G] [TopologicalSpace X]
    [T2Space X] [MulAction G X] [ContinuousConstSMul G X] {g : G} {Γ Λ : Subgroup G}
    (hΓ : IsSettled G (X := X) Γ) (hΛ : Λ ∈ eigenvalues G X) (hΛΓ : Λ ≤ Γ)
    {π_Λ : X → G ⧸ Λ} (hπΛ : IsFactorMap G π_Λ) {A : NonemptyCompacts X}
    (hA : (A : Set X) =
      (scaleProj hΛΓ ∘ π_Λ) ⁻¹' {QuotientGroup.mk 1} ∪ π_Λ ⁻¹' {QuotientGroup.mk g})
    (hg : conjSubgroup Γ g ≠ Γ) (hidx : 3 ≤ Λ.relIndex Γ) :
    ∃ hY : IsQuasifactor G (closure (MulAction.orbit G A)),
      (closure (MulAction.orbit G A)).Finite ∧
        ¬ IsFactorOf G X (SubMulAction.ofIsMinimalSet (isQuasifactor_iff.mp hY)) := by
  have hgnot : g ∉ Γ := fun hgΓ ↦ hg <| Subgroup.ext fun x ↦ by
    rw [mem_conjSubgroup_iff, Γ.mul_mem_cancel_right hgΓ, Γ.mul_mem_cancel_left (Γ.inv_mem hgΓ)]
  have hstab : MulAction.stabilizer G A = Γ ⊓ conjSubgroup Λ g :=
    lem_quasiFactorConstruction_stabilizer hΛΓ hπΛ hA hgnot hidx
  have hΓfi : Γ.FiniteIndex := (mem_eigenvalues_iff.mp (isSettled_iff.mp hΓ).1).1
  have hΛfi : Λ.FiniteIndex := (mem_eigenvalues_iff.mp hΛ).1
  have _ : (conjSubgroup Λ g).FiniteIndex := finiteIndex_conjSubgroup Λ g
  have hstab_fi : (MulAction.stabilizer G A).FiniteIndex := by rw [hstab]; infer_instance
  have _ : Finite (G ⧸ MulAction.stabilizer G A) :=
    Subgroup.fintypeQuotientOfFiniteIndex.finite
  have horb_fin : (MulAction.orbit G A).Finite :=
    Set.finite_coe_iff.mp <| (Equiv.finite_iff (MulAction.orbitEquivQuotientStabilizer G A)).mpr
      inferInstance
  have hcl_eq : closure (MulAction.orbit G A) = MulAction.orbit G A :=
    horb_fin.isClosed.closure_eq
  have hY_min : MulAction.IsMinimalSet G (closure (MulAction.orbit G A)) :=
    MulAction.isMinimalSet_of_forall_closure_orbit_eq (MulAction.nonempty_orbit A).closure
      isClosed_closure (fun k ↦ smul_closure_orbit_subset k A) fun B hB ↦ by
        rw [hcl_eq] at hB ⊢
        obtain ⟨k, rfl⟩ := hB
        rw [MulAction.orbit_smul, hcl_eq]
  have hY : IsQuasifactor G (closure (MulAction.orbit G A)) := isQuasifactor_iff.mpr hY_min
  have hY_fin : (closure (MulAction.orbit G A)).Finite := by rw [hcl_eq]; exact horb_fin
  refine ⟨hY, hY_fin, fun hfac ↦ ?_⟩
  let S := SubMulAction.ofIsMinimalSet (isQuasifactor_iff.mp hY)
  have _ : Finite S := Set.finite_coe_iff.mp <| by
    rw [SubMulAction.coe_ofIsMinimalSet]; exact hY_fin
  have _ : MulAction.IsMinimal G S := SubMulAction.isMinimal_of_isMinimalSet hY_min
  let a₀ : S := ⟨A, (SubMulAction.mem_ofIsMinimalSet_iff (isQuasifactor_iff.mp hY)).mpr
    (subset_closure (MulAction.mem_orbit_self A))⟩
  have hstab_a₀ : MulAction.stabilizer G a₀ = Γ ⊓ conjSubgroup Λ g := by
    rw [← hstab]
    ext k
    simp only [MulAction.mem_stabilizer_iff, Subtype.ext_iff, SubMulAction.val_smul]
    rfl
  have hconj : AreConjugated G S (G ⧸ (Γ ⊓ conjSubgroup Λ g)) :=
    hstab_a₀ ▸ areConjugated_quotient_stabilizer a₀
  have hfac_quot : IsFactorOf G X (G ⧸ (Γ ⊓ conjSubgroup Λ g)) := hfac.of_areConjugated hconj
  have hmem_inf : Γ ⊓ conjSubgroup Λ g ∈ eigenvalues G X :=
    mem_eigenvalues_iff.mpr ⟨hstab ▸ hstab_fi, hfac_quot⟩
  have hle : Γ ⊓ conjSubgroup Λ g ≤ conjSubgroup Γ g ⊓ Γ :=
    le_inf (inf_le_right.trans (conjSubgroup_mono hΛΓ g)) inf_le_left
  have _ : (conjSubgroup Γ g).FiniteIndex := finiteIndex_conjSubgroup Γ g
  have hmem_settled : conjSubgroup Γ g ⊓ Γ ∈ eigenvalues G X :=
    (isUpwardClosed_iff.mp (isUpwardClosed_eigenvalues G X)) _ hmem_inf _ inferInstance hle
  exact hg ((isSettled_iff.mp hΓ).2 g hmem_settled)

/-! ### Section 3: Odometers and Settled Subgroups -/

/-- **Lemma (`lem:conjugationInsights`, part (i))**: `(Γ_I)^g = Γ_{gI}`. -/
theorem conjSubgroup_conjInter {G : Type*} [Group G] (Γ : Subgroup G) (I : Set G) (g : G) :
    conjSubgroup (conjInter Γ I) g = conjInter Γ ((g * ·) '' I) := by
  ext x
  simp only [mem_conjSubgroup_iff, mem_conjInter_iff, Set.mem_image, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]
  constructor <;> intro h h' hh'
  · simpa [mul_inv_rev, mul_assoc] using h h' hh'
  · simpa [mul_inv_rev, mul_assoc] using h h' hh'

/-- **Lemma (`lem:conjugationInsights`, part (ii))**: if `Γ.FiniteIndex` and
`Γ ≤ conjSubgroup Γ g`, then `Γ = conjSubgroup Γ g`. -/
theorem eq_conjSubgroup_of_le {G : Type*} [Group G] {Γ : Subgroup G} [Γ.FiniteIndex]
    {g : G} (h : Γ ≤ conjSubgroup Γ g) : Γ = conjSubgroup Γ g :=
  eq_of_le_of_index_eq h (index_conjSubgroup Γ g).symm

/-- **Lemma (`lem:conjugationInsights`, part (iii))**: for any fundamental domain `F` of `Γ`,
every `I ⊆ G` admits `J ⊆ F` with `conjInter Γ I = conjInter Γ J`. -/
theorem exists_subset_conjInter_eq {G : Type*} [Group G] {Γ : Subgroup G} {F : Set G}
    (hF : IsFundamentalDomain Γ F) (I : Set G) :
    ∃ J ⊆ F, conjInter Γ I = conjInter Γ J := by
  let J : Set G := {f ∈ F | ∃ g ∈ I, ∃ γ ∈ Γ, f * γ = g}
  refine ⟨J, fun _ hf ↦ hf.1, Subgroup.ext fun x ↦ ?_⟩
  simp only [mem_conjInter_iff]
  have hswap {f g γ : G} (hγ : γ ∈ Γ) (hfg : f * γ = g) :
      g⁻¹ * x * g ∈ Γ ↔ f⁻¹ * x * f ∈ Γ := by
    have heq : g⁻¹ * x * g = γ⁻¹ * (f⁻¹ * x * f) * γ := by rw [← hfg]; group
    rw [heq, Γ.mul_mem_cancel_right hγ, Γ.mul_mem_cancel_left (Γ.inv_mem hγ)]
  refine ⟨fun h f ⟨_, g, hgI, γ, hγ, hfg⟩ ↦ (hswap hγ hfg).mp (h g hgI), fun h g hgI ↦ ?_⟩
  obtain ⟨⟨⟨f, hfF⟩, ⟨γ, hγ⟩⟩, hfg, _⟩ := (isFundamentalDomain_iff.mp hF) g
  exact (hswap hγ hfg).mpr (h f ⟨hfF, g, hgI, γ, hγ, hfg⟩)

/-- **Lemma (`lem:creatingEsettledSets`)**: for every eigenvalue `Γ ∈ eigenvalues G X`, there
exists a nonempty finite subset `I : Finset G` such that `conjInter Γ (I : Set G)` is settled. -/
theorem lem_creatingEsettledSets {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
    {Γ : Subgroup G} (hΓ : Γ ∈ eigenvalues G X) :
    ∃ I : Finset G, I.Nonempty ∧ IsSettled G (X := X) (conjInter Γ (I : Set G)) := by
  classical
  have _ : Γ.FiniteIndex := (mem_eigenvalues_iff.mp hΓ).1
  obtain ⟨F, hF, h1F⟩ := exists_fundamentalDomain_one_mem Γ
  have hFfin : F.Finite := (finite_and_natCard_of_isFundamentalDomain hF).1
  let Ffin : Finset G := hFfin.toFinset
  let 𝒮 : Finset (Finset G) :=
    Ffin.powerset.filter fun I ↦ conjInter Γ (I : Set G) ∈ eigenvalues G X
  have h1_mem : ({1} : Finset G) ∈ 𝒮 := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun z hz ↦ ?_, ?_⟩
    · rw [Finset.mem_singleton.mp hz, hFfin.mem_toFinset]; exact h1F
    · convert hΓ using 1; ext x; simp [mem_conjInter_iff]
  obtain ⟨I, hI𝒮, hImax⟩ := Finset.exists_max_image 𝒮 Finset.card ⟨{1}, h1_mem⟩
  have hIF : (I : Set G) ⊆ F := fun z hz ↦
    hFfin.mem_toFinset.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hI𝒮).1 hz)
  have hI_eig : conjInter Γ (I : Set G) ∈ eigenvalues G X := (Finset.mem_filter.mp hI𝒮).2
  have hI_ne : I.Nonempty := Finset.card_pos.mp <| by simpa using hImax {1} h1_mem
  refine ⟨I, hI_ne, isSettled_iff.mpr ⟨hI_eig, fun g hg ↦ ?_⟩⟩
  obtain ⟨J, hJF, hJeq⟩ := exists_subset_conjInter_eq hF ((g * ·) '' (I : Set G))
  let Jfin : Finset G := (hFfin.subset hJF).toFinset
  have hJfin_coe : (Jfin : Set G) = J := (hFfin.subset hJF).coe_toFinset
  let Î : Finset G := I ∪ Jfin
  have hÎ_coe : (Î : Set G) = (I : Set G) ∪ (Jfin : Set G) := Finset.coe_union I Jfin
  have hÎ_eig : conjInter Γ (Î : Set G) ∈ eigenvalues G X := by
    have heq : conjInter Γ (Î : Set G) =
        conjSubgroup (conjInter Γ (I : Set G)) g ⊓ conjInter Γ (I : Set G) := by
      rw [conjSubgroup_conjInter, hJeq, ← hJfin_coe, hÎ_coe]
      ext x
      simp only [mem_conjInter_iff, Set.mem_union, Subgroup.mem_inf]
      exact ⟨fun h ↦ ⟨fun z hz ↦ h z (Or.inr hz), fun z hz ↦ h z (Or.inl hz)⟩,
        fun h z hz ↦ hz.elim (fun hzI ↦ h.2 z hzI) (fun hzJ ↦ h.1 z hzJ)⟩
    rwa [heq]
  have hÎ𝒮 : Î ∈ 𝒮 := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr fun z hz ↦ by
      rw [hFfin.mem_toFinset]
      exact (Finset.mem_union.mp hz).elim (fun h ↦ hIF h) fun h ↦
        hJF ((hFfin.subset hJF).mem_toFinset.mp h), hÎ_eig⟩
  have hI_eq_Î : I = Î := Finset.eq_of_subset_of_card_le Finset.subset_union_left (hImax Î hÎ𝒮)
  have hJI : J ⊆ (I : Set G) := by
    rw [← hJfin_coe, hI_eq_Î]
    exact Finset.subset_union_right
  have hle : conjInter Γ (I : Set G) ≤ conjSubgroup (conjInter Γ (I : Set G)) g := by
    rw [conjSubgroup_conjInter, hJeq]
    intro x hx
    rw [mem_conjInter_iff] at hx ⊢
    exact fun z hzJ ↦ hx z (hJI hzJ)
  have _ : (conjInter Γ (I : Set G)).FiniteIndex := (mem_eigenvalues_iff.mp hI_eig).1
  exact (eq_conjSubgroup_of_le hle).symm

/-- **Proposition (`pro:filteredEigensetsViaEsettled`)**: a subodometer `(X, G)` is an odometer
if and only if every settled `Γ ∈ eigenvalues G X` is normal in `G`. -/
theorem isOdometer_iff_forall_isSettled_normal {G X : Type*} [Group G] [UniformSpace X]
    [MulAction G X] (hX : IsSubodometer G X) :
    IsOdometer G X ↔ ∀ Γ : Subgroup G, IsSettled G (X := X) Γ → Γ.Normal := by
  constructor
  · intro hodo Γ hΓ
    have hIC := (isScale_eigenvalues_iff_isIntersectionClosed G X).mp
      (((isOdometer_tfae hX).out 1 3).mp hodo)
    refine (normal_iff_forall_conjSubgroup Γ).mpr fun g ↦ (isSettled_iff.mp hΓ).2 g ?_
    exact (isIntersectionClosed_iff.mp hIC) _
      ((isConjugationInvariant_iff.mp (isConjugationInvariant_eigenvalues G X)) Γ
        (isSettled_iff.mp hΓ).1 g) _ (isSettled_iff.mp hΓ).1
  · intro hnorm
    refine ((isOdometer_tfae hX).out 4 1).mp <| isCoreStable_iff.mpr fun Λ hΛ ↦ ?_
    obtain ⟨I, hIne, hset⟩ := lem_creatingEsettledSets hΛ
    let Γ := conjInter Λ (I : Set G)
    have hΓN : Γ.Normal := hnorm Γ hset
    have hΓeig : Γ ∈ eigenvalues G X := (isSettled_iff.mp hset).1
    obtain ⟨i₀, hi₀⟩ := hIne
    have hΓ_le_Λ : Γ ≤ Λ := fun x hx ↦ by
      have hconj := (normal_iff_forall_conjSubgroup Γ).mp hΓN i₀⁻¹
      have hx' : x ∈ conjSubgroup Γ i₀⁻¹ := hconj.symm ▸ hx
      have hi₀x : i₀ * x * i₀⁻¹ ∈ Γ := by simpa [mem_conjSubgroup_iff] using hx'
      simpa [mul_assoc] using (mem_conjInter_iff.mp hi₀x) i₀ hi₀
    have hΓ_le_core : Γ ≤ Λ.normalCore := by
      rw [normalCore_eq_iInf_conjSubgroup]
      exact le_iInf fun g x hx ↦ mem_conjSubgroup_iff.mpr (hΓ_le_Λ (hΓN.conj_mem' x hx g))
    have _ : Λ.FiniteIndex := (mem_eigenvalues_iff.mp hΛ).1
    exact (isUpwardClosed_iff.mp (isUpwardClosed_eigenvalues G X)) Γ hΓeig Λ.normalCore
      (Subgroup.finiteIndex_normalCore Λ) hΓ_le_core

/-- **Lemma (`lem:indicesInInfiniteEigensets`)**: in an infinite subodometer `(X, G)`, every
`Γ ∈ eigenvalues G X` strictly contains some `Λ ∈ eigenvalues G X`. -/
theorem exists_eigenvalue_ssubset {G X : Type*} [Group G] [UniformSpace X] [MulAction G X]
    (hX : IsSubodometer G X) [Infinite X] {Γ : Subgroup G} (hΓ : Γ ∈ eigenvalues G X) :
    ∃ Λ ∈ eigenvalues G X, Λ < Γ := by
  have ⟨_, _, _, _, _, _⟩ := isSubodometer_iff.mp hX
  obtain ⟨hΓfi, hfac⟩ := mem_eigenvalues_iff.mp hΓ
  obtain ⟨π, hπ⟩ := isFactorOf_iff.mp hfac
  obtain ⟨x, hx⟩ := (isFactorMap_iff.mp hπ).2.1 (QuotientGroup.mk 1)
  have hΓx : Γ ∈ basepointEigenvalues G x := mem_basepointEigenvalues_iff.mpr ⟨hΓfi, π, hπ, hx⟩
  by_contra hno
  push Not at hno
  have hS_le : ∀ Λ : basepointEigenvalues G x, Γ ≤ Λ.1 := fun ⟨Λ, hΛx⟩ ↦ by
    have hF := isFilter_basepointEigenvalues G x
    have hinf : Γ ⊓ Λ ∈ eigenvalues G X := basepointEigenvalues_subset_eigenvalues x
      ((isIntersectionClosed_iff.mp hF.isIntersectionClosed) Γ hΓx Λ hΛx)
    have hnotlt : ¬ (Γ ⊓ Λ < Γ) := hno (Γ ⊓ Λ) hinf
    have heq : Γ ⊓ Λ = Γ := (lt_or_eq_of_le inf_le_left).resolve_left hnotlt
    exact heq ▸ inf_le_right
  let S := basepointEigenvalues G x
  let p : SubodometerLimit G S → G ⧸ Γ := SubodometerLimit.proj ⟨Γ, hΓx⟩
  have hp_inj : Function.Injective p := fun u v huv ↦ SubodometerLimit.ext_coord fun Λ ↦ by
    dsimp only [p] at huv
    rw [SubodometerLimit.proj_apply, SubodometerLimit.proj_apply] at huv
    have hcompat := hS_le Λ
    rw [← u.compat (Γ := ⟨Γ, hΓx⟩) (Λ := Λ) hcompat,
      ← v.compat (Γ := ⟨Γ, hΓx⟩) (Λ := Λ) hcompat]
    exact congrArg (scaleProj hcompat) huv
  have _ : Γ.FiniteIndex := hΓfi
  have _ : Finite (G ⧸ Γ) := Subgroup.fintypeQuotientOfFiniteIndex.finite
  have _ : Finite (SubodometerLimit G S) := Finite.of_injective p hp_inj
  obtain ⟨φ, _⟩ := areConjugated_iff.mp (areConjugated_subodometerLimit_basepointEigenvalues hX x)
  have _ : Finite X := Finite.of_equiv _ φ.toEquiv.symm
  exact _root_.not_finite X

/-- In an infinite subodometer `(X, G)`, every `Γ ∈ eigenvalues G X` contains an eigenvalue
`Λ ≤ Γ` of arbitrarily large relative index `n ≤ Λ.relIndex Γ`. -/
theorem exists_eigenvalue_le_relIndex_ge {G X : Type*} [Group G] [UniformSpace X] [MulAction G X]
    (hX : IsSubodometer G X) [Infinite X] {Γ : Subgroup G} (hΓ : Γ ∈ eigenvalues G X) (n : ℕ) :
    ∃ Λ ∈ eigenvalues G X, Λ ≤ Γ ∧ n ≤ Λ.relIndex Γ := by
  induction n with
  | zero => exact ⟨Γ, hΓ, le_rfl, Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨Λ₀, hΛ₀, hΛ₀Γ, hn⟩ := ih
    obtain ⟨Λ, hΛ, hΛΛ₀⟩ := exists_eigenvalue_ssubset hX hΛ₀
    have hΓfi : Γ.FiniteIndex := (mem_eigenvalues_iff.mp hΓ).1
    have hΛ₀fi : Λ₀.FiniteIndex := (mem_eigenvalues_iff.mp hΛ₀).1
    have hΛfi : Λ.FiniteIndex := (mem_eigenvalues_iff.mp hΛ).1
    have h2 : 2 ≤ Λ.relIndex Λ₀ := by
      have hne0 : Λ.relIndex Λ₀ ≠ 0 := fun h0 ↦
        Subgroup.FiniteIndex.index_ne_zero (H := Λ) <| by
          rw [← index_mul_relIndex_eq hΛΛ₀.le, h0, mul_zero]
      have hne1 : Λ.relIndex Λ₀ ≠ 1 := fun h1 ↦
        hΛΛ₀.ne (le_antisymm hΛΛ₀.le (Subgroup.relIndex_eq_one.mp h1))
      omega
    have hmul : Λ.relIndex Γ = Λ₀.relIndex Γ * Λ.relIndex Λ₀ :=
      Nat.mul_left_cancel (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero) <| by
        rw [index_mul_relIndex_eq (hΛΛ₀.le.trans hΛ₀Γ), ← mul_assoc,
          index_mul_relIndex_eq hΛ₀Γ, index_mul_relIndex_eq hΛΛ₀.le]
    have hpos : 1 ≤ Λ₀.relIndex Γ := Nat.pos_of_ne_zero fun h0 ↦
      Subgroup.FiniteIndex.index_ne_zero (H := Λ₀) <| by
        rw [← index_mul_relIndex_eq hΛ₀Γ, h0, mul_zero]
    refine ⟨Λ, hΛ, hΛΛ₀.le.trans hΛ₀Γ, ?_⟩
    rw [hmul]
    nlinarith

/-! ### Section 4: Main Characterization Theorem -/

/-- **Theorem (`the:hyperspaceCharacterizationOdometerViaQuasifactors`)**: four-way
equivalence characterizing infinite odometers among infinite subodometers via auto-regularity and
hyperspace quasifactors. -/
theorem tfae_isOdometer_hyperspace_quasifactors {G X : Type*} [Group G] [UniformSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (hX : IsSubodometer G X) [Infinite X] :
    List.TFAE
      [ IsOdometer G X,
        MulAction.IsAutoRegular G X,
        ∀ (Y : Set (NonemptyCompacts X)) (hY : IsQuasifactor G Y),
          IsFactorOf G X (SubMulAction.ofIsMinimalSet (isQuasifactor_iff.mp hY)),
        ∀ (Y : Set (NonemptyCompacts X)), Y.Finite → (hY : IsQuasifactor G Y) →
          IsFactorOf G X (SubMulAction.ofIsMinimalSet (isQuasifactor_iff.mp hY)) ] := by
  have ⟨_, _, _, _, _, _⟩ := isSubodometer_iff.mp hX
  tfae_have 1 → 2 := fun hodo ↦ by
    obtain ⟨grp, topgrp, φ, hact⟩ := isGroupRotation_iff.mp (isOdometer_iff.mp hodo).2
    let _ := grp; let _ := topgrp
    exact MulAction.IsAutoRegular.of_groupRotation φ hact
  tfae_have 2 → 3 := fun _ Y hY ↦ isFactorOf_of_isAutoRegular_of_isQuasifactor hY
  tfae_have 3 → 4 := fun h Y _ hY ↦ h Y hY
  tfae_have 4 → 1 := fun hall ↦ by
    by_contra hnot
    have hnot_norm : ¬ ∀ Γ : Subgroup G, IsSettled G (X := X) Γ → Γ.Normal :=
      mt (isOdometer_iff_forall_isSettled_normal hX).mpr hnot
    push Not at hnot_norm
    obtain ⟨Γ, hΓset, hΓnot⟩ := hnot_norm
    obtain ⟨g, hg⟩ : ∃ g : G, conjSubgroup Γ g ≠ Γ := by
      by_contra hall_eq
      push Not at hall_eq
      exact hΓnot ((normal_iff_forall_conjSubgroup Γ).mpr hall_eq)
    obtain ⟨Λ, hΛ, hΛΓ, hidx⟩ :=
      exists_eigenvalue_le_relIndex_ge hX (isSettled_iff.mp hΓset).1 3
    obtain ⟨π_Λ, hπ_Λ⟩ := isFactorOf_iff.mp (mem_eigenvalues_iff.mp hΛ).2
    obtain ⟨hπc, hπs, _⟩ := isFactorMap_iff.mp hπ_Λ
    have hAcl : IsClosed ((scaleProj hΛΓ ∘ π_Λ) ⁻¹' {QuotientGroup.mk 1} ∪
        π_Λ ⁻¹' {QuotientGroup.mk g}) :=
      ((isClosed_discrete _).preimage ((continuous_scaleProj hΛΓ).comp hπc)).union
        ((isClosed_discrete _).preimage hπc)
    have hAne : ((scaleProj hΛΓ ∘ π_Λ) ⁻¹' {QuotientGroup.mk 1} ∪
        π_Λ ⁻¹' {QuotientGroup.mk g}).Nonempty :=
      let ⟨x, hx⟩ := hπs (QuotientGroup.mk g)
      ⟨x, Or.inr hx⟩
    let A : NonemptyCompacts X := ⟨⟨_, hAcl.isCompact⟩, hAne⟩
    obtain ⟨hY, hYfin, hnotfac⟩ :=
      lem_quasiFactorConstruction_not_factor hΓset hΛ hΛΓ hπ_Λ (A := A) rfl hg hidx
    exact hnotfac (hall (closure (MulAction.orbit G A)) hYfin hY)
  tfae_finish

/-- Explicit equivalence between `IsOdometer G X` and `MulAction.IsAutoRegular G X` for an
infinite subodometer `(X, G)`. -/
theorem isOdometer_iff_isAutoRegular_of_infinite {G X : Type*} [Group G] [UniformSpace X]
    [MulAction G X] (hX : IsSubodometer G X) [Infinite X] :
    IsOdometer G X ↔ MulAction.IsAutoRegular G X := by
  have ⟨_, _, _, _, _, _⟩ := isSubodometer_iff.mp hX
  exact (tfae_isOdometer_hyperspace_quasifactors hX).out 1 2

/-- Explicit equivalence between `IsOdometer G X` and all quasifactors of `(X, G)` being factors
for an infinite subodometer `(X, G)`. -/
theorem isOdometer_iff_forall_isQuasifactor_isFactorOf {G X : Type*} [Group G] [UniformSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (hX : IsSubodometer G X) [Infinite X] :
    IsOdometer G X ↔ ∀ (Y : Set (NonemptyCompacts X)) (hY : IsQuasifactor G Y),
      IsFactorOf G X (SubMulAction.ofIsMinimalSet (isQuasifactor_iff.mp hY)) :=
  (tfae_isOdometer_hyperspace_quasifactors hX).out 1 3

/-- Explicit equivalence between `IsOdometer G X` and all finite quasifactors of `(X, G)` being
factors for an infinite subodometer `(X, G)`. -/
theorem isOdometer_iff_forall_finite_isQuasifactor_isFactorOf {G X : Type*} [Group G]
    [UniformSpace X] [MulAction G X] [ContinuousConstSMul G X] (hX : IsSubodometer G X)
    [Infinite X] :
    IsOdometer G X ↔ ∀ (Y : Set (NonemptyCompacts X)), Y.Finite → (hY : IsQuasifactor G Y) →
      IsFactorOf G X (SubMulAction.ofIsMinimalSet (isQuasifactor_iff.mp hY)) :=
  (tfae_isOdometer_hyperspace_quasifactors hX).out 1 4

private lemma sUnion_isMinimalSet_nonemptyCompacts {G X : Type*} [Group G] [UniformSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (hX : IsSubodometer G X) :
    ⋃₀ {K : Set (NonemptyCompacts X) | MulAction.IsMinimalSet G K} = Set.univ := by
  have ⟨_, _, _, _, _, _⟩ := isSubodometer_iff.mp hX
  have _ := isUniformEquicontinuous_nonemptyCompacts G X
  exact isPointwiseAlmostPeriodic_iff_sUnion_isMinimalSet.mp
    (isUniformEquicontinuous_iff_isUniformlyAlmostPeriodic.mp
      (isUniformEquicontinuous_nonemptyCompacts G X)).isPointwiseAlmostPeriodic

/-- **Introduction Theorem (`main.tex:171-173`)**: an infinite subodometer `(X, G)` is an
odometer if and only if `(NonemptyCompacts X, G)` decomposes into factors of `(X, G)`. -/
theorem isOdometer_iff_decomposesIntoFactors_nonemptyCompacts {G X : Type*} [Group G]
    [UniformSpace X] [MulAction G X] [ContinuousConstSMul G X] (hX : IsSubodometer G X)
    [Infinite X] :
    IsOdometer G X ↔ DecomposesIntoFactors G X (NonemptyCompacts X) := by
  rw [decomposesIntoFactors_iff]
  refine ⟨fun hodo ↦ ⟨sUnion_isMinimalSet_nonemptyCompacts hX, fun K hK ↦ ?_⟩, fun ⟨_, hall⟩ ↦ ?_⟩
  · exact isFactorOf_of_isQuasifactor_of_isOdometer hodo (isQuasifactor_iff.mpr hK)
  · exact (isOdometer_iff_forall_isQuasifactor_isFactorOf hX).mpr
      fun Y hY ↦ hall Y (isQuasifactor_iff.mp hY)

/-! ### Section 5: Small Phase Spaces (`|X| ≤ 3` and `|X| ≤ 2`) -/

private lemma finite_minimal_orbit_eq (G : Type*) {X : Type*} [Group G] [TopologicalSpace X]
    [T2Space X] [Finite X] [MulAction G X] [MulAction.IsMinimal G X] (x y : X) :
    ∃ g : G, g • x = y := by
  obtain ⟨_, hy, g, rfl⟩ :=
    (MulAction.dense_orbit G x).inter_open_nonempty {y} (isOpen_discrete {y}) ⟨y, rfl⟩
  exact ⟨g, hy⟩

/-- **Proposition (`pro:verySmallPhaseSpaces`)**: for any finite minimal Hausdorff action `(X, G)`
with `Nat.card X ≤ 3`, every quasifactor of `(X, G)` is a factor of `(X, G)`. -/
theorem pro_verySmallPhaseSpaces {G X : Type*} [Group G] [TopologicalSpace X] [T2Space X]
    [Finite X] [MulAction G X] [ContinuousConstSMul G X] [MulAction.IsMinimal G X]
    (hcard : Nat.card X ≤ 3) {Y : Set (NonemptyCompacts X)} (hY : IsQuasifactor G Y) :
    IsFactorOf G X (SubMulAction.ofIsMinimalSet (isQuasifactor_iff.mp hY)) := by
  have hYm := isQuasifactor_iff.mp hY
  obtain ⟨A, hAY⟩ := hYm.nonempty
  obtain ⟨xA, hxA⟩ := A.nonempty
  have _ : Nonempty X := ⟨xA⟩
  have hAfin : (A : Set X).Finite := Set.toFinite _
  have _ : Finite (NonemptyCompacts X) := Finite.of_injective SetLike.coe SetLike.coe_injective
  have hY_eq : Y = MulAction.orbit G A :=
    (hYm.closure_orbit_eq hAY).symm.trans (Set.Finite.isClosed (Set.toFinite _)).closure_eq
  let k : ℕ := (A : Set X).ncard
  have hk_pos : 1 ≤ k := Set.Nonempty.ncard_pos hAfin A.nonempty
  have hk_le : k ≤ Nat.card X := by
    rw [← Set.ncard_univ (α := X)]
    exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  have hk_cases : k = 1 ∨ k = Nat.card X ∨ (Nat.card X = 3 ∧ k = 2) := by omega
  rcases hk_cases with hk1 | hkuniv | ⟨hX3, hk2⟩
  · obtain ⟨x₀, hx₀⟩ := Set.ncard_eq_one.mp hk1
    let π : X → NonemptyCompacts X := fun x ↦
      ⟨⟨{x}, isCompact_singleton⟩, Set.singleton_nonempty x⟩
    have hπeq (g : G) (x : X) : π (g • x) = g • π x := SetLike.coe_injective <| by
      change ({g • x} : Set X) = ((g • π x : NonemptyCompacts X) : Set X)
      rw [coe_smul_nonemptyCompacts]
      ext z; simp [π]
    have hπx₀ : π x₀ = A := SetLike.coe_injective hx₀.symm
    have hπ_mem (x : X) : π x ∈ SubMulAction.ofIsMinimalSet hYm := by
      obtain ⟨g, rfl⟩ := finite_minimal_orbit_eq G x₀ x
      rw [SubMulAction.mem_ofIsMinimalSet_iff, hπeq, hπx₀]
      exact hYm.smul_mem g hAY
    refine isFactorOf_iff.mpr ⟨fun x ↦ ⟨π x, hπ_mem x⟩,
      isFactorMap_iff.mpr ⟨continuous_of_discreteTopology, fun ⟨B, hB⟩ ↦ ?_,
        fun g x ↦ Subtype.ext (hπeq g x)⟩⟩
    obtain ⟨g, rfl⟩ := hY_eq ▸ (SubMulAction.mem_ofIsMinimalSet_iff hYm).mp hB
    exact ⟨g • x₀, Subtype.ext ((hπeq g x₀).trans (congrArg (g • ·) hπx₀))⟩
  · have hA_univ : (A : Set X) = Set.univ :=
      Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by simpa [Set.ncard_univ] using hkuniv.ge)
        (Set.toFinite _)
    have hsmul_A (g : G) : g • A = A := SetLike.coe_injective <| by
      rw [coe_smul_nonemptyCompacts, hA_univ]
      ext z; simp
    refine isFactorOf_iff.mpr ⟨fun _ ↦ ⟨A, (SubMulAction.mem_ofIsMinimalSet_iff hYm).mpr hAY⟩,
      isFactorMap_iff.mpr ⟨continuous_const, fun ⟨B, hB⟩ ↦ ?_,
        fun g _ ↦ Subtype.ext (hsmul_A g).symm⟩⟩
    obtain ⟨g, rfl⟩ := hY_eq ▸ (SubMulAction.mem_ofIsMinimalSet_iff hYm).mp hB
    exact ⟨xA, Subtype.ext (hsmul_A g).symm⟩
  · have hcompl_one : (A : Set X)ᶜ.ncard = 1 := by
      have hsum := Set.ncard_compl_add_ncard (A : Set X) hAfin (Set.toFinite _)
      omega
    obtain ⟨x₀, hx₀c⟩ := Set.ncard_eq_one.mp hcompl_one
    have hA_eq : (A : Set X) = ({x₀} : Set X)ᶜ := by rw [← hx₀c, compl_compl]
    have hnt : Nontrivial X := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      have hle : Nat.card X ≤ 1 := by rw [Nat.card_unique]
      omega
    let π : X → NonemptyCompacts X := fun x ↦
      ⟨⟨({x} : Set X)ᶜ, (Set.toFinite _).isCompact⟩,
        let ⟨y, hy⟩ := exists_ne x; ⟨y, hy⟩⟩
    have hπeq (g : G) (x : X) : π (g • x) = g • π x := SetLike.coe_injective <| by
      change ({g • x} : Set X)ᶜ = ((g • π x : NonemptyCompacts X) : Set X)
      rw [coe_smul_nonemptyCompacts]
      ext z
      simp [π, Set.mem_smul_set_iff_inv_smul_mem, inv_smul_eq_iff]
    have hπx₀ : π x₀ = A := SetLike.coe_injective hA_eq.symm
    have hπ_mem (x : X) : π x ∈ SubMulAction.ofIsMinimalSet hYm := by
      obtain ⟨g, rfl⟩ := finite_minimal_orbit_eq G x₀ x
      rw [SubMulAction.mem_ofIsMinimalSet_iff, hπeq, hπx₀]
      exact hYm.smul_mem g hAY
    refine isFactorOf_iff.mpr ⟨fun x ↦ ⟨π x, hπ_mem x⟩,
      isFactorMap_iff.mpr ⟨continuous_of_discreteTopology, fun ⟨B, hB⟩ ↦ ?_,
        fun g x ↦ Subtype.ext (hπeq g x)⟩⟩
    obtain ⟨g, rfl⟩ := hY_eq ▸ (SubMulAction.mem_ofIsMinimalSet_iff hYm).mp hB
    exact ⟨g • x₀, Subtype.ext ((hπeq g x₀).trans (congrArg (g • ·) hπx₀))⟩

/-- **Remark (`main.tex:1187`)**: any minimal finite Hausdorff action `(X, G)` with
`Nat.card X ≤ 2` is an odometer. -/
theorem isOdometer_of_natCard_le_two {G X : Type*} [Group G] [UniformSpace X] [T2Space X]
    [Finite X] [Nonempty X] [MulAction G X] [MulAction.IsMinimal G X]
    (hcard : Nat.card X ≤ 2) : IsOdometer G X := by
  have hXsub : IsSubodometer G X := isSubodometer_of_finite G X
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let Γ := MulAction.stabilizer G x₀
  have _ : Γ.FiniteIndex := finiteIndex_stabilizer_of_finite (G := G) x₀
  have hconj : AreConjugated G X (G ⧸ Γ) := areConjugated_quotient_stabilizer x₀
  obtain ⟨φ, _⟩ := areConjugated_iff.mp hconj
  have hidx : Γ.index ≤ 2 := by
    change Nat.card (G ⧸ Γ) ≤ 2
    rw [← Nat.card_congr φ.toEquiv]
    exact hcard
  have hpos : 1 ≤ Γ.index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have hΓnorm : Γ.Normal := by
    rcases (by omega : Γ.index = 1 ∨ Γ.index = 2) with h1 | h2
    · rw [Subgroup.index_eq_one.mp h1]; infer_instance
    · exact Subgroup.normal_of_index_eq_two h2
  have hGΓ : IsOdometer G (G ⧸ Γ) := (isOdometer_quotient_iff_normal Γ).mpr hΓnorm
  have heig : eigenvalues G X = eigenvalues G (G ⧸ Γ) :=
    (areConjugated_iff_eigenvalues_eq hXsub (isOdometer_iff.mp hGΓ).1).mp hconj
  have hcore : IsCoreStable (eigenvalues G X) := by
    rw [heig]
    exact ((isOdometer_tfae (isOdometer_iff.mp hGΓ).1).out 1 4).mp hGΓ
  exact ((isOdometer_tfae hXsub).out 4 1).mp hcore

end

end Papers.arxiv_2602_11034
