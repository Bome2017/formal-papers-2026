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

public import Papers.arxiv_2602_11034.Defs

/-!
# Inverse-Limit Subodometers, Universal Odometer, and Enveloping Odometer (`arXiv:2602.11034`)

Formalizes the inverse-system projections `scaleProj`, the inverse-limit subodometers
`SubodometerLimit G S`, the universal odometer `UniversalOdometer G`, and the enveloping odometer
`EnvelopingOdometer G X` (Ellis semigroup action) from Section 2.4 of Cortez–Hauser
(`arXiv:2602.11034`).

## Main declarations

- `scaleProj`: canonical factor maps `G ⧸ Γ → G ⧸ Λ` for `Γ ≤ Λ` and functoriality laws.
- `SubodometerLimit`: inverse limit `varprojlim_{Γ ∈ S} G ⧸ Γ` with canonical Stone uniformity,
  `G`-action, equicontinuity, minimality on scales (`SubodometerLimit.isMinimal`), subodometer
  structure, and odometer structure for normal scales (`SubodometerLimit.isOdometer_of_normal`).
- `UniversalOdometer`: inverse limit over `normalSubfin G` and `UniversalOdometer.isOdometer`.
- `EnvelopingOdometer`: `O(X)` built on `MulAction.EllisSemigroup G X` with uniform equicontinuity,
  minimality, group rotation, odometer structure, and the evaluation factor maps
  `EnvelopingOdometer.eval x₀`.

## Source correspondence

- `main.tex`: Section 2.4 (`512-560`).
-/

open Filter Set TopologicalSpace UniformSpace

namespace Papers.arxiv_2602_11034

public section

private lemma totallyDisconnectedSpace_of_continuous_injective {α β : Type*}
    [TopologicalSpace α] [TopologicalSpace β] [TotallyDisconnectedSpace β]
    {f : α → β} (hfc : Continuous f) (hfi : Function.Injective f) :
    TotallyDisconnectedSpace α :=
  totallyDisconnectedSpace_iff_connectedComponent_subsingleton.mpr fun x y hy z hz ↦ hfi <| by
    have hy' : f y ∈ f '' connectedComponent x := Set.mem_image_of_mem f hy
    have hz' : f z ∈ f '' connectedComponent x := Set.mem_image_of_mem f hz
    rw [hfc.image_connectedComponent_eq_singleton x] at hy' hz'
    exact hy'.trans hz'.symm

/-! ### Inverse-System Quotient Projections -/

/-- Canonical projection `π_Λ^Γ : G ⧸ Γ → G ⧸ Λ` for subgroups `Γ ≤ Λ`. -/
def scaleProj {G : Type*} [Group G] {Γ Λ : Subgroup G} (h : Γ ≤ Λ) : G ⧸ Γ → G ⧸ Λ :=
  Quotient.lift (fun g ↦ QuotientGroup.mk (s := Λ) g) fun _ _ hxy ↦
    QuotientGroup.eq.mpr (h (QuotientGroup.eq.mp (Quotient.sound hxy)))

/-- Evaluation of `scaleProj` on coset representatives. -/
@[simp]
theorem scaleProj_mk {G : Type*} [Group G] {Γ Λ : Subgroup G} (h : Γ ≤ Λ) (g : G) :
    scaleProj h (QuotientGroup.mk g) = QuotientGroup.mk g := by
  rfl

/-- `G`-equivariance of `scaleProj`. -/
@[simp]
theorem scaleProj_smul {G : Type*} [Group G] {Γ Λ : Subgroup G} (h : Γ ≤ Λ) (g : G) (q : G ⧸ Γ) :
    scaleProj h (g • q) = g • scaleProj h q := by
  induction q using Quotient.inductionOn with
  | h x => rfl

/-- Continuity of `scaleProj`. -/
theorem continuous_scaleProj {G : Type*} [Group G] {Γ Λ : Subgroup G} (h : Γ ≤ Λ) :
    Continuous (scaleProj h) :=
  continuous_of_discreteTopology

/-- Surjectivity of `scaleProj`. -/
theorem surjective_scaleProj {G : Type*} [Group G] {Γ Λ : Subgroup G} (h : Γ ≤ Λ) :
    Function.Surjective (scaleProj h) := by
  intro q
  induction q using Quotient.inductionOn with
  | h g => exact ⟨QuotientGroup.mk g, rfl⟩

/-- Identity law for `scaleProj`. -/
theorem scaleProj_refl {G : Type*} [Group G] (Γ : Subgroup G) (q : G ⧸ Γ) :
    scaleProj (le_refl Γ) q = q := by
  induction q using Quotient.inductionOn with
  | h _ => rfl

/-- Composition law for `scaleProj`. -/
theorem scaleProj_comp {G : Type*} [Group G] {Γ₁ Γ₂ Γ₃ : Subgroup G}
    (h₁₂ : Γ₁ ≤ Γ₂) (h₂₃ : Γ₂ ≤ Γ₃) (q : G ⧸ Γ₁) :
    scaleProj h₂₃ (scaleProj h₁₂ q) = scaleProj (h₁₂.trans h₂₃) q := by
  induction q using Quotient.inductionOn with
  | h _ => rfl

/-! ### Inverse-Limit Subodometers -/

/-- The inverse-limit `S`-subodometer `varprojlim_{Γ ∈ S} G / Γ` attached to a family `S` of
finite-index subgroups of `G`. -/
@[ext]
structure SubodometerLimit (G : Type*) [Group G] (S : Set (Subgroup G)) where
  /-- Component in `G ⧸ Γ` at each `Γ ∈ S`. -/
  coord : ∀ Γ : S, G ⧸ Γ.1
  /-- Compatibility along inclusions `Γ ≤ Λ` in `S`. -/
  compat : ∀ ⦃Γ Λ : S⦄ (h : Γ.1 ≤ Λ.1), scaleProj h (coord Γ) = coord Λ

/-- Coordinatewise extensionality for `SubodometerLimit`. -/
@[ext]
theorem SubodometerLimit.ext_coord {G : Type*} [Group G] {S : Set (Subgroup G)}
    {x y : SubodometerLimit G S} (h : ∀ Γ : S, x.coord Γ = y.coord Γ) : x = y :=
  SubodometerLimit.ext (funext h)

/-- Canonical basepoint `(Γ)_{Γ ∈ S}` of `SubodometerLimit G S`. -/
def SubodometerLimit.basePt (G : Type*) [Group G] (S : Set (Subgroup G)) :
    SubodometerLimit G S where
  coord _ := QuotientGroup.mk 1
  compat _ _ _ := rfl

section SubodometerLimitAPI

variable {G : Type*} [Group G] {S : Set (Subgroup G)}

/-- Canonical uniform structure on `SubodometerLimit G S` induced from `Π Γ : S, G ⧸ Γ.1`. -/
instance SubodometerLimit.instUniformSpace : UniformSpace (SubodometerLimit G S) :=
  UniformSpace.comap (fun x (Γ : S) ↦ x.coord Γ) inferInstance

private lemma subodometerLimit_isClosedEmbedding :
    Topology.IsClosedEmbedding (fun x : SubodometerLimit G S ↦ fun Γ : S ↦ x.coord Γ) := by
  refine ⟨⟨⟨rfl⟩, fun x y h ↦ SubodometerLimit.ext_coord fun Γ ↦ congrFun h Γ⟩, ?_⟩
  have hrng : Set.range (fun x : SubodometerLimit G S ↦ fun Γ : S ↦ x.coord Γ) =
      ⋂ (Γ : S) (Λ : S) (h : Γ.1 ≤ Λ.1),
        {f : ∀ Δ : S, G ⧸ Δ.1 | scaleProj h (f Γ) = f Λ} := by
    ext f
    simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, rfl⟩ Γ Λ h
      exact x.compat h
    · intro hf
      exact ⟨⟨f, fun Γ Λ h ↦ hf Γ Λ h⟩, rfl⟩
  rw [hrng]
  exact isClosed_iInter fun Γ ↦ isClosed_iInter fun Λ ↦ isClosed_iInter fun h ↦
    isClosed_eq ((continuous_scaleProj h).comp (continuous_apply Γ)) (continuous_apply Λ)

/-- Compactness of `SubodometerLimit G S` when every `Γ ∈ S` has finite index. -/
theorem SubodometerLimit.compactSpace (hS : ∀ Γ ∈ S, Γ.FiniteIndex) :
    CompactSpace (SubodometerLimit G S) :=
  have _ : ∀ Γ : S, Finite (G ⧸ Γ.1) := fun Γ ↦
    have _ : Γ.1.FiniteIndex := hS Γ.1 Γ.2
    Subgroup.fintypeQuotientOfFiniteIndex.finite
  have _ : ∀ Γ : S, CompactSpace (G ⧸ Γ.1) := fun _ ↦ inferInstance
  subodometerLimit_isClosedEmbedding.compactSpace

instance SubodometerLimit.instCompactSpace [∀ Γ : S, Γ.1.FiniteIndex] :
    CompactSpace (SubodometerLimit G S) :=
  SubodometerLimit.compactSpace fun Γ hΓ ↦ ‹∀ Δ : S, Δ.1.FiniteIndex› ⟨Γ, hΓ⟩

/-- Hausdorffness of `SubodometerLimit G S`. -/
instance SubodometerLimit.instT2Space : T2Space (SubodometerLimit G S) :=
  subodometerLimit_isClosedEmbedding.isEmbedding.t2Space

/-- Total disconnectedness of `SubodometerLimit G S`. -/
instance SubodometerLimit.instTotallyDisconnectedSpace :
    TotallyDisconnectedSpace (SubodometerLimit G S) :=
  totallyDisconnectedSpace_of_continuous_injective
    subodometerLimit_isClosedEmbedding.continuous subodometerLimit_isClosedEmbedding.injective

instance SubodometerLimit.instNonempty : Nonempty (SubodometerLimit G S) :=
  ⟨SubodometerLimit.basePt G S⟩

/-- Componentwise left `G`-action on `SubodometerLimit G S`. -/
instance SubodometerLimit.instMulAction : MulAction G (SubodometerLimit G S) where
  smul g x :=
    { coord := fun Γ ↦ g • x.coord Γ
      compat := fun Γ Λ h ↦ by rw [scaleProj_smul, x.compat h] }
  one_smul x := SubodometerLimit.ext_coord fun Γ ↦ one_smul G (x.coord Γ)
  mul_smul g h x := SubodometerLimit.ext_coord fun Γ ↦ mul_smul g h (x.coord Γ)

/-- Evaluation of the `G`-action on coordinates of `SubodometerLimit G S`. -/
@[simp]
theorem SubodometerLimit.coord_smul (g : G) (x : SubodometerLimit G S) (Γ : S) :
    (g • x).coord Γ = g • x.coord Γ := by
  rfl

/-- Evaluation of `SubodometerLimit.basePt` on coordinates. -/
@[simp]
theorem SubodometerLimit.coord_basePt (Γ : S) :
    (SubodometerLimit.basePt G S).coord Γ = QuotientGroup.mk 1 := by
  rfl

/-- Continuity of translations on `SubodometerLimit G S`. -/
instance SubodometerLimit.instContinuousConstSMul :
    ContinuousConstSMul G (SubodometerLimit G S) where
  continuous_const_smul g :=
    subodometerLimit_isClosedEmbedding.isEmbedding.continuous_iff.mpr
      (continuous_pi fun Γ ↦ (continuous_const_smul g).comp
        ((continuous_apply Γ).comp subodometerLimit_isClosedEmbedding.continuous))

/-- Uniform equicontinuity of `(SubodometerLimit G S, G)`. -/
instance SubodometerLimit.instIsUniformEquicontinuous :
    MulAction.IsUniformEquicontinuous G (SubodometerLimit G S) := by
  rw [MulAction.isUniformEquicontinuous_iff_entourage]
  intro V hV
  obtain ⟨t', ht', ht'V⟩ := Filter.mem_comap.mp hV
  rw [Pi.uniformity, Filter.mem_iInf] at ht'
  obtain ⟨t, htfin, W, hW, rfl⟩ := ht'
  refine ⟨(fun p : SubodometerLimit G S × SubodometerLimit G S ↦
      (fun Γ : S ↦ p.1.coord Γ, fun Γ : S ↦ p.2.coord Γ)) ⁻¹'
      (⋂ Γ : t, (fun fg : (∀ Δ : S, G ⧸ Δ.1) × (∀ Δ : S, G ⧸ Δ.1) ↦
        (fg.1 Γ.1, fg.2 Γ.1)) ⁻¹' SetRel.id), ?_, fun x y hxy g ↦ ht'V ?_⟩
  · refine Filter.preimage_mem_comap ?_
    rw [Pi.uniformity, Filter.mem_iInf]
    refine ⟨t, htfin, fun Γ ↦
      (fun fg : (∀ Δ : S, G ⧸ Δ.1) × (∀ Δ : S, G ⧸ Δ.1) ↦ (fg.1 Γ.1, fg.2 Γ.1)) ⁻¹' SetRel.id,
      fun Γ ↦ Filter.preimage_mem_comap ?_, rfl⟩
    rw [DiscreteUniformity.eq_principal_setRelId (X := G ⧸ Γ.1.1)]
    exact Filter.mem_principal_self _
  · simp only [Set.mem_preimage, Set.mem_iInter]
    intro Γ
    obtain ⟨U, hU, hUW⟩ := Filter.mem_comap.mp (hW Γ)
    apply hUW
    have heq : x.coord Γ.1 = y.coord Γ.1 := Set.mem_iInter.mp hxy Γ
    change (g • x.coord Γ.1, g • y.coord Γ.1) ∈ U
    rw [heq]
    exact refl_mem_uniformity hU

/-- Canonical coordinate projection `SubodometerLimit G S → G ⧸ Γ.1`. -/
def SubodometerLimit.proj (Γ : S) (x : SubodometerLimit G S) : G ⧸ Γ.1 :=
  x.coord Γ

/-- Evaluation of `SubodometerLimit.proj`. -/
theorem SubodometerLimit.proj_apply (Γ : S) (x : SubodometerLimit G S) :
    SubodometerLimit.proj Γ x = x.coord Γ := by
  rfl

/-- Continuity of `SubodometerLimit.proj`. -/
theorem SubodometerLimit.continuous_proj (Γ : S) :
    Continuous (SubodometerLimit.proj (G := G) (S := S) Γ) :=
  (continuous_apply Γ).comp subodometerLimit_isClosedEmbedding.continuous

/-- Equivariance of `SubodometerLimit.proj`. -/
@[simp]
theorem SubodometerLimit.proj_smul (Γ : S) (g : G) (x : SubodometerLimit G S) :
    SubodometerLimit.proj Γ (g • x) = g • SubodometerLimit.proj Γ x := by
  rfl

/-- Surjectivity of the coordinate projection `SubodometerLimit.proj Γ`. -/
theorem SubodometerLimit.surjective_proj (Γ : S) :
    Function.Surjective (SubodometerLimit.proj (G := G) (S := S) Γ) := fun q ↦
  Quotient.inductionOn q fun g ↦ ⟨g • SubodometerLimit.basePt G S, by
    change QuotientGroup.mk (s := Γ.1) (g * 1) = QuotientGroup.mk g
    rw [mul_one]⟩

/-- Each coordinate projection `SubodometerLimit.proj Γ` is a factor map. -/
theorem SubodometerLimit.isFactorMap_proj (Γ : S) :
    IsFactorMap G (SubodometerLimit.proj (G := G) (S := S) Γ) := by
  rw [isFactorMap_iff]
  exact ⟨SubodometerLimit.continuous_proj Γ, SubodometerLimit.surjective_proj Γ,
    SubodometerLimit.proj_smul Γ⟩

/-- An element `g : G` fixes `SubodometerLimit.basePt G S` if and only if `g ∈ Γ` for all
`Γ ∈ S`. -/
@[simp]
theorem SubodometerLimit.smul_basePt_eq_basePt_iff {g : G} :
    g • SubodometerLimit.basePt G S = SubodometerLimit.basePt G S ↔ ∀ Γ ∈ S, g ∈ Γ := by
  constructor
  · intro h Γ hΓ
    have hq := congrArg (fun z : SubodometerLimit G S ↦ z.coord ⟨Γ, hΓ⟩) h
    change QuotientGroup.mk (s := Γ) (g * 1) = QuotientGroup.mk 1 at hq
    rw [mul_one, QuotientGroup.eq] at hq
    simpa using hq
  · intro h
    ext ⟨Γ, hΓ⟩
    change QuotientGroup.mk (s := Γ) (g * 1) = QuotientGroup.mk 1
    rw [mul_one, QuotientGroup.eq]
    simpa using (Γ.inv_mem (h Γ hΓ))

/-- Minimality of `SubodometerLimit G S` whenever `S` is a scale. -/
theorem SubodometerLimit.isMinimal (hS : IsScale S) :
    MulAction.IsMinimal G (SubodometerLimit G S) := by
  classical
  rw [isScale_iff] at hS
  refine ⟨fun x ↦ dense_iff_inter_open.mpr fun U hUo ⟨y, hyU⟩ ↦ ?_⟩
  by_cases hSne : S.Nonempty
  · obtain ⟨Γ₀, hΓ₀⟩ := hSne
    have hlower : ∀ t : Finset S, ∃ Λ ∈ S, ∀ Γ ∈ t, Λ ≤ Γ.1 := fun t ↦ by
      induction t using Finset.induction with
      | empty => exact ⟨Γ₀, hΓ₀, fun _ h ↦ by simp at h⟩
      | insert a s _ ih =>
        obtain ⟨Λ₁, hΛ₁, hΛ₁_le⟩ := ih
        obtain ⟨Λ, hΛ, hΛ_le⟩ := hS.2 a.1 a.2 Λ₁ hΛ₁
        refine ⟨Λ, hΛ, fun Γ hΓ ↦ ?_⟩
        rcases Finset.mem_insert.mp hΓ with rfl | hΓs
        · exact hΛ_le.trans inf_le_left
        · exact (hΛ_le.trans inf_le_right).trans (hΛ₁_le Γ hΓs)
    change @IsOpen _ (TopologicalSpace.induced _ _) U at hUo
    rw [isOpen_induced_iff] at hUo
    obtain ⟨V, hVo, rfl⟩ := hUo
    rw [isOpen_pi_iff] at hVo
    obtain ⟨t, W, hW, hWV⟩ := hVo _ hyU
    obtain ⟨Λ, hΛ, hΛ_le⟩ := hlower t
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G (x.coord ⟨Λ, hΛ⟩) (y.coord ⟨Λ, hΛ⟩)
    refine ⟨g • x, hWV fun Γ hΓ ↦ ?_, ⟨g, rfl⟩⟩
    change (g • x).coord Γ ∈ W Γ
    have hcoord : (g • x).coord Γ = y.coord Γ := by
      rw [SubodometerLimit.coord_smul, ← x.compat (Γ := ⟨Λ, hΛ⟩) (Λ := Γ) (hΛ_le Γ hΓ),
        ← scaleProj_smul, hg, y.compat (Γ := ⟨Λ, hΛ⟩) (Λ := Γ) (hΛ_le Γ hΓ)]
    rw [hcoord]
    exact (hW Γ hΓ).2
  · rw [Set.not_nonempty_iff_eq_empty] at hSne
    have hsub : Subsingleton (SubodometerLimit G S) :=
      ⟨fun a b ↦ SubodometerLimit.ext_coord fun ⟨Γ, hΓ⟩ ↦
        False.elim (by simp [hSne] at hΓ)⟩
    exact ⟨x, Subsingleton.elim x y ▸ hyU, ⟨1, one_smul G x⟩⟩

/-- For any scale `S ⊆ subfin G`, `(SubodometerLimit G S, G)` is a subodometer. -/
theorem SubodometerLimit.isSubodometer (hS : IsScale S) :
    IsSubodometer G (SubodometerLimit G S) := by
  rw [isSubodometer_iff]
  exact ⟨SubodometerLimit.compactSpace (isScale_iff.mp hS).1, SubodometerLimit.instT2Space,
    SubodometerLimit.instTotallyDisconnectedSpace, SubodometerLimit.instNonempty,
    SubodometerLimit.isMinimal hS, SubodometerLimit.instIsUniformEquicontinuous⟩

/-- When every `Γ ∈ S` is normal, `SubodometerLimit G S` is a group rotation of `G`. -/
theorem SubodometerLimit.isGroupRotation_of_normal (hN : ∀ Γ ∈ S, Γ.Normal) :
    IsGroupRotation G (SubodometerLimit G S) := by
  rw [isGroupRotation_iff]
  have hnorm (Γ : S) : Γ.1.Normal := hN Γ.1 Γ.2
  have hcompat_mul : ∀ {Γ Λ : S} (h : Γ.1 ≤ Λ.1) (a b : G ⧸ Γ.1),
      let _ := hnorm Γ; let _ := hnorm Λ
      scaleProj h (a * b) = scaleProj h a * scaleProj h b := fun {Γ Λ} h a b ↦ by
    let _ := hnorm Γ; let _ := hnorm Λ
    induction a using Quotient.inductionOn with
    | h g₁ =>
      induction b using Quotient.inductionOn with
      | h g₂ => rfl
  have hcompat_inv : ∀ {Γ Λ : S} (h : Γ.1 ≤ Λ.1) (a : G ⧸ Γ.1),
      let _ := hnorm Γ; let _ := hnorm Λ
      scaleProj h a⁻¹ = (scaleProj h a)⁻¹ := fun {Γ Λ} h a ↦ by
    let _ := hnorm Γ; let _ := hnorm Λ
    induction a using Quotient.inductionOn with
    | h g => rfl
  let grp : Group (SubodometerLimit G S) :=
    { mul := fun x y ↦ ⟨fun Γ ↦ let _ := hnorm Γ; x.coord Γ * y.coord Γ, fun Γ Λ h ↦ by
        let _ := hnorm Γ; let _ := hnorm Λ
        rw [hcompat_mul h, x.compat h, y.compat h]⟩
      one := SubodometerLimit.basePt G S
      inv := fun x ↦ ⟨fun Γ ↦ let _ := hnorm Γ; (x.coord Γ)⁻¹, fun Γ Λ h ↦ by
        let _ := hnorm Γ; let _ := hnorm Λ
        rw [hcompat_inv h, x.compat h]⟩
      mul_assoc := fun x y z ↦ SubodometerLimit.ext_coord fun Γ ↦ by
        let _ := hnorm Γ; exact mul_assoc _ _ _
      one_mul := fun x ↦ SubodometerLimit.ext_coord fun Γ ↦ by
        let _ := hnorm Γ; exact one_mul _
      mul_one := fun x ↦ SubodometerLimit.ext_coord fun Γ ↦ by
        let _ := hnorm Γ; exact mul_one _
      inv_mul_cancel := fun x ↦ SubodometerLimit.ext_coord fun Γ ↦ by
        let _ := hnorm Γ; exact inv_mul_cancel _ }
  have htopgrp : IsTopologicalGroup (SubodometerLimit G S) :=
    { continuous_mul := by
        refine subodometerLimit_isClosedEmbedding.isEmbedding.continuous_iff.mpr
          (continuous_pi fun Γ ↦ ?_)
        let _ := hnorm Γ
        change Continuous fun p : SubodometerLimit G S × SubodometerLimit G S ↦
          p.1.coord Γ * p.2.coord Γ
        exact continuous_mul.comp
          (((SubodometerLimit.continuous_proj Γ).comp continuous_fst).prodMk
            ((SubodometerLimit.continuous_proj Γ).comp continuous_snd))
      continuous_inv := by
        refine subodometerLimit_isClosedEmbedding.isEmbedding.continuous_iff.mpr
          (continuous_pi fun Γ ↦ ?_)
        let _ := hnorm Γ
        change Continuous fun x : SubodometerLimit G S ↦ (x.coord Γ)⁻¹
        exact continuous_inv.comp (SubodometerLimit.continuous_proj Γ) }
  let φ : G →* SubodometerLimit G S :=
    { toFun := fun g ↦ ⟨fun Γ ↦ QuotientGroup.mk g, fun _ _ _ ↦ rfl⟩
      map_one' := SubodometerLimit.ext_coord fun _ ↦ rfl
      map_mul' := fun _ _ ↦ SubodometerLimit.ext_coord fun Γ ↦ by
        let _ := hnorm Γ; rfl }
  refine ⟨grp, htopgrp, φ, fun g x ↦ SubodometerLimit.ext_coord fun Γ ↦ ?_⟩
  let _ := hnorm Γ
  change g • x.coord Γ = QuotientGroup.mk g * x.coord Γ
  induction x.coord Γ using Quotient.inductionOn with
  | h y => rfl

/-- When `S ⊆ normalSubfin G` is a scale of normal finite-index subgroups,
`(SubodometerLimit G S, G)` is an odometer. -/
theorem SubodometerLimit.isOdometer_of_normal (hS : IsScale S) (hN : ∀ Γ ∈ S, Γ.Normal) :
    IsOdometer G (SubodometerLimit G S) := by
  rw [isOdometer_iff]
  exact ⟨SubodometerLimit.isSubodometer hS, SubodometerLimit.isGroupRotation_of_normal hN⟩

end SubodometerLimitAPI

/-! ### Universal Odometer and Enveloping Odometer -/

/-- `normalSubfin G` is a scale of normal finite-index subgroups of `G`. -/
theorem normalSubfin_isScale (G : Type*) [Group G] : IsScale (normalSubfin G) := by
  rw [isScale_iff]
  refine ⟨fun _ h ↦ (mem_normalSubfin_iff.mp h).1, fun Γ hΓ Λ hΛ ↦ ?_⟩
  have hΓ' := mem_normalSubfin_iff.mp hΓ
  have hΛ' := mem_normalSubfin_iff.mp hΛ
  have : Γ.FiniteIndex := hΓ'.1
  have : Λ.FiniteIndex := hΛ'.1
  have : Γ.Normal := hΓ'.2
  have : Λ.Normal := hΛ'.2
  exact ⟨Γ ⊓ Λ, mem_normalSubfin_iff.mpr ⟨inferInstance, inferInstance⟩, le_rfl⟩

/-- The universal odometer of `G`: the inverse limit `varprojlim_{Γ ∈ normalSubfin G} G ⧸ Γ`. -/
abbrev UniversalOdometer (G : Type*) [Group G] : Type _ :=
  SubodometerLimit G (normalSubfin G)

/-- `(UniversalOdometer G, G)` is an odometer. -/
theorem UniversalOdometer.isOdometer (G : Type*) [Group G] :
    IsOdometer G (UniversalOdometer G) :=
  SubodometerLimit.isOdometer_of_normal (normalSubfin_isScale G)
    (fun _ h ↦ (mem_normalSubfin_iff.mp h).2)

/-- The enveloping odometer `O(X)` of an equicontinuous minimal action `(X, G)`, defined on
the Ellis semigroup `EllisSemigroup G X`. -/
@[ext]
structure EnvelopingOdometer (G X : Type*) [TopologicalSpace X] [SMul G X] where
  /-- Underlying element of the Ellis semigroup `EllisSemigroup G X`. -/
  toEllis : MulAction.EllisSemigroup G X

section EnvelopingOdometerAPI

/-- Canonical uniformity on `EnvelopingOdometer G X` induced by evaluation on `X`. -/
instance EnvelopingOdometer.instUniformSpace {G X : Type*} [UniformSpace X] [SMul G X] :
    UniformSpace (EnvelopingOdometer G X) :=
  UniformSpace.comap (fun p : EnvelopingOdometer G X ↦ (p.toEllis : X → X)) inferInstance

/-- Homeomorphism between `EnvelopingOdometer G X` and `MulAction.EllisSemigroup G X`. -/
def EnvelopingOdometer.toEllisHomeomorph {G X : Type*} [UniformSpace X] [SMul G X] :
    EnvelopingOdometer G X ≃ₜ MulAction.EllisSemigroup G X where
  toFun p := p.toEllis
  invFun q := ⟨q⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (MulAction.EllisSemigroup.isInducing_coe (M := G) (X := X)).continuous_iff.mpr
      continuous_induced_dom
  continuous_invFun :=
    continuous_induced_rng.mpr (MulAction.EllisSemigroup.continuous_coe (M := G) (X := X))

/-- Forward evaluation of `EnvelopingOdometer.toEllisHomeomorph`. -/
@[simp]
theorem EnvelopingOdometer.toEllisHomeomorph_apply {G X : Type*} [UniformSpace X] [SMul G X]
    (p : EnvelopingOdometer G X) :
    EnvelopingOdometer.toEllisHomeomorph p = p.toEllis := by
  rfl

/-- Inverse evaluation of `EnvelopingOdometer.toEllisHomeomorph`. -/
@[simp]
theorem EnvelopingOdometer.toEllisHomeomorph_symm_apply {G X : Type*} [UniformSpace X] [SMul G X]
    (q : MulAction.EllisSemigroup G X) :
    EnvelopingOdometer.toEllisHomeomorph.symm q = ⟨q⟩ := by
  rfl

instance EnvelopingOdometer.instCompactSpace {G X : Type*} [UniformSpace X] [CompactSpace X]
    [SMul G X] : CompactSpace (EnvelopingOdometer G X) :=
  (EnvelopingOdometer.toEllisHomeomorph (G := G) (X := X)).symm.compactSpace

instance EnvelopingOdometer.instT2Space {G X : Type*} [UniformSpace X] [T2Space X] [SMul G X] :
    T2Space (EnvelopingOdometer G X) :=
  (EnvelopingOdometer.toEllisHomeomorph (G := G) (X := X)).isEmbedding.t2Space

instance EnvelopingOdometer.instTotallyDisconnectedSpace {G X : Type*} [UniformSpace X]
    [TotallyDisconnectedSpace X] [SMul G X] :
    TotallyDisconnectedSpace (EnvelopingOdometer G X) :=
  totallyDisconnectedSpace_of_continuous_injective
    (continuous_induced_dom :
      Continuous fun p : EnvelopingOdometer G X ↦ (p.toEllis : X → X))
    fun _ _ h ↦ EnvelopingOdometer.ext (MulAction.EllisSemigroup.ext (congrFun h))

instance EnvelopingOdometer.instNonempty {G X : Type*} [UniformSpace X] [Nonempty G] [SMul G X] :
    Nonempty (EnvelopingOdometer G X) :=
  ⟨⟨MulAction.EllisSemigroup.toEllisSemigroup (Classical.arbitrary G)⟩⟩

noncomputable instance EnvelopingOdometer.instGroup {G X : Type*} [Group G] [UniformSpace X]
    [CompactSpace X] [T2Space X] [MulAction G X] [MulAction.IsUniformEquicontinuous G X] :
    Group (EnvelopingOdometer G X) where
  mul p q := ⟨p.toEllis * q.toEllis⟩
  one := ⟨1⟩
  inv p := ⟨p.toEllis⁻¹⟩
  mul_assoc p q r := EnvelopingOdometer.ext (mul_assoc _ _ _)
  one_mul p := EnvelopingOdometer.ext (one_mul _)
  mul_one p := EnvelopingOdometer.ext (mul_one _)
  inv_mul_cancel p := EnvelopingOdometer.ext (inv_mul_cancel _)

@[simp]
theorem EnvelopingOdometer.toEllis_one {G X : Type*} [Group G] [UniformSpace X] [CompactSpace X]
    [T2Space X] [MulAction G X] [MulAction.IsUniformEquicontinuous G X] :
    (1 : EnvelopingOdometer G X).toEllis = 1 :=
  rfl

@[simp]
theorem EnvelopingOdometer.toEllis_mul {G X : Type*} [Group G] [UniformSpace X] [CompactSpace X]
    [T2Space X] [MulAction G X] [MulAction.IsUniformEquicontinuous G X]
    (p q : EnvelopingOdometer G X) :
    (p * q).toEllis = p.toEllis * q.toEllis :=
  rfl

@[simp]
theorem EnvelopingOdometer.toEllis_inv {G X : Type*} [Group G] [UniformSpace X] [CompactSpace X]
    [T2Space X] [MulAction G X] [MulAction.IsUniformEquicontinuous G X]
    (p : EnvelopingOdometer G X) :
    p⁻¹.toEllis = p.toEllis⁻¹ :=
  rfl

instance EnvelopingOdometer.instIsTopologicalGroup {G X : Type*} [Group G] [UniformSpace X]
    [CompactSpace X] [T2Space X] [MulAction G X] [MulAction.IsUniformEquicontinuous G X] :
    IsTopologicalGroup (EnvelopingOdometer G X) where
  continuous_mul := by
    let e := EnvelopingOdometer.toEllisHomeomorph (G := G) (X := X)
    change Continuous fun p : EnvelopingOdometer G X × EnvelopingOdometer G X ↦
      e.symm (e p.1 * e p.2)
    exact e.symm.continuous.comp
      ((e.continuous.comp continuous_fst).mul (e.continuous.comp continuous_snd))
  continuous_inv := by
    let e := EnvelopingOdometer.toEllisHomeomorph (G := G) (X := X)
    change Continuous fun p : EnvelopingOdometer G X ↦ e.symm (e p)⁻¹
    exact e.symm.continuous.comp e.continuous.inv

noncomputable instance EnvelopingOdometer.instMulAction {G X : Type*} [Group G] [UniformSpace X]
    [MulAction G X] [MulAction.IsUniformEquicontinuous G X] :
    MulAction G (EnvelopingOdometer G X) where
  smul g p := ⟨MulAction.EllisSemigroup.toEllisSemigroup g * p.toEllis⟩
  one_smul p := EnvelopingOdometer.ext (by
    change MulAction.EllisSemigroup.toEllisSemigroup (1 : G) * p.toEllis = p.toEllis
    rw [MulAction.EllisSemigroup.toEllisSemigroup_one, one_mul])
  mul_smul g h p := EnvelopingOdometer.ext (by
    change MulAction.EllisSemigroup.toEllisSemigroup (g * h) * p.toEllis =
      MulAction.EllisSemigroup.toEllisSemigroup g *
        (MulAction.EllisSemigroup.toEllisSemigroup h * p.toEllis)
    rw [MulAction.EllisSemigroup.toEllisSemigroup_mul, mul_assoc])

@[simp]
theorem EnvelopingOdometer.toEllis_smul {G X : Type*} [Group G] [UniformSpace X]
    [MulAction G X] [MulAction.IsUniformEquicontinuous G X]
    (g : G) (p : EnvelopingOdometer G X) :
    (g • p).toEllis = MulAction.EllisSemigroup.toEllisSemigroup g * p.toEllis :=
  rfl

instance EnvelopingOdometer.instContinuousConstSMul {G X : Type*} [Group G] [UniformSpace X]
    [CompactSpace X] [T2Space X] [MulAction G X] [MulAction.IsUniformEquicontinuous G X] :
    ContinuousConstSMul G (EnvelopingOdometer G X) where
  continuous_const_smul _ := continuous_const.mul continuous_id

/-- `(EnvelopingOdometer G X, G)` is uniformly equicontinuous whenever `(X, G)` is. -/
instance EnvelopingOdometer.instIsUniformEquicontinuous {G X : Type*} [Group G] [UniformSpace X]
    [MulAction G X] [MulAction.IsUniformEquicontinuous G X] :
    MulAction.IsUniformEquicontinuous G (EnvelopingOdometer G X) := by
  rw [MulAction.isUniformEquicontinuous_iff_entourage]
  intro V hV
  obtain ⟨t', ht', ht'V⟩ := Filter.mem_comap.mp hV
  rw [Pi.uniformity, Filter.mem_iInf] at ht'
  obtain ⟨t, htfin, W, hW, rfl⟩ := ht'
  choose U hU_mem hUW using fun x : t ↦ Filter.mem_comap.mp (hW x)
  choose U' hU'_mem hU'_eq using fun x : t ↦
    MulAction.isUniformEquicontinuous_iff_entourage.mp
      (inferInstance : MulAction.IsUniformEquicontinuous G X) (U x) (hU_mem x)
  refine ⟨(fun p : EnvelopingOdometer G X × EnvelopingOdometer G X ↦
      ((p.1.toEllis : X → X), (p.2.toEllis : X → X))) ⁻¹'
      (⋂ x : t, (fun fg : (X → X) × (X → X) ↦ (fg.1 x.1, fg.2 x.1)) ⁻¹' U' x),
    ?_, fun p q hpq g ↦ ht'V ?_⟩
  · refine Filter.preimage_mem_comap ?_
    rw [Pi.uniformity, Filter.mem_iInf]
    exact ⟨t, htfin, fun x ↦ (fun fg : (X → X) × (X → X) ↦ (fg.1 x.1, fg.2 x.1)) ⁻¹' U' x,
      fun x ↦ Filter.preimage_mem_comap (hU'_mem x), rfl⟩
  · simp only [Set.mem_preimage, Set.mem_iInter]
    intro x
    apply hUW x
    have hpx : (p.toEllis x.1, q.toEllis x.1) ∈ U' x := Set.mem_iInter.mp hpq x
    change (g • p.toEllis x.1, g • q.toEllis x.1) ∈ U x
    exact hU'_eq x hpx g

/-- `(EnvelopingOdometer G X, G)` is minimal whenever `(X, G)` is minimal equicontinuous. -/
instance EnvelopingOdometer.instIsMinimal {G X : Type*} [Group G] [UniformSpace X]
    [CompactSpace X] [T2Space X] [MulAction G X] [MulAction.IsUniformEquicontinuous G X] :
    MulAction.IsMinimal G (EnvelopingOdometer G X) where
  dense_orbit p := by
    let e := (EnvelopingOdometer.toEllisHomeomorph (G := G) (X := X)).symm
    let mulR : EnvelopingOdometer G X ≃ₜ EnvelopingOdometer G X := Homeomorph.mulRight p
    have hcomp : (fun g : G ↦ g • p) = mulR ∘ e ∘ MulAction.EllisSemigroup.toEllisSemigroup := by
      ext g; rfl
    intro q
    change q ∈ closure (Set.range (fun g : G ↦ g • p))
    rw [hcomp]
    have hd : DenseRange (e ∘ MulAction.EllisSemigroup.toEllisSemigroup (M := G) (X := X)) :=
      e.surjective.denseRange.comp MulAction.EllisSemigroup.denseRange_toEllisSemigroup
        e.continuous
    have hd2 : DenseRange
        (mulR ∘ e ∘ MulAction.EllisSemigroup.toEllisSemigroup (M := G) (X := X)) :=
      mulR.surjective.denseRange.comp hd mulR.continuous
    exact hd2 q

/-- `(EnvelopingOdometer G X, G)` is a group rotation of `G`. -/
theorem EnvelopingOdometer.isGroupRotation {G X : Type*} [Group G] [UniformSpace X]
    [CompactSpace X] [T2Space X] [MulAction G X] [MulAction.IsUniformEquicontinuous G X] :
    IsGroupRotation G (EnvelopingOdometer G X) := by
  rw [isGroupRotation_iff]
  exact ⟨inferInstance, inferInstance,
    { toFun := fun g ↦ ⟨MulAction.EllisSemigroup.toEllisSemigroup g⟩
      map_one' := EnvelopingOdometer.ext MulAction.EllisSemigroup.toEllisSemigroup_one
      map_mul' := fun g h ↦
        EnvelopingOdometer.ext (MulAction.EllisSemigroup.toEllisSemigroup_mul g h) },
    fun _ _ ↦ rfl⟩

/-- `(EnvelopingOdometer G X, G)` is an odometer whenever `X` is totally disconnected. -/
theorem EnvelopingOdometer.isOdometer {G X : Type*} [Group G] [UniformSpace X]
    [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] [MulAction G X]
    [MulAction.IsUniformEquicontinuous G X] :
    IsOdometer G (EnvelopingOdometer G X) := by
  rw [isOdometer_iff, isSubodometer_iff]
  exact ⟨⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩,
    EnvelopingOdometer.isGroupRotation⟩

/-- Canonical evaluation map `p ↦ p x₀ : EnvelopingOdometer G X → X`. -/
def EnvelopingOdometer.eval {G X : Type*} [TopologicalSpace X] [SMul G X] (x₀ : X) :
    EnvelopingOdometer G X → X :=
  fun p ↦ p.toEllis x₀

/-- Evaluation of `EnvelopingOdometer.eval`. -/
theorem EnvelopingOdometer.eval_apply {G X : Type*} [TopologicalSpace X] [SMul G X] (x₀ : X)
    (p : EnvelopingOdometer G X) :
    EnvelopingOdometer.eval (G := G) x₀ p = p.toEllis x₀ := by
  rfl

/-- Continuity of `EnvelopingOdometer.eval`. -/
theorem EnvelopingOdometer.continuous_eval {G X : Type*} [UniformSpace X] [SMul G X] (x₀ : X) :
    Continuous (EnvelopingOdometer.eval (G := G) x₀) :=
  (MulAction.EllisSemigroup.continuous_eval x₀).comp
    (EnvelopingOdometer.toEllisHomeomorph (G := G) (X := X)).continuous

/-- `G`-equivariance of `EnvelopingOdometer.eval`. -/
@[simp]
theorem EnvelopingOdometer.eval_smul {G X : Type*} [Group G] [UniformSpace X]
    [MulAction G X] [MulAction.IsUniformEquicontinuous G X]
    (x₀ : X) (g : G) (p : EnvelopingOdometer G X) :
    EnvelopingOdometer.eval x₀ (g • p) = g • EnvelopingOdometer.eval x₀ p := by
  simp only [EnvelopingOdometer.eval, EnvelopingOdometer.toEllis_smul,
    MulAction.EllisSemigroup.mul_apply, MulAction.EllisSemigroup.toEllisSemigroup_apply]

/-- Surjectivity of `EnvelopingOdometer.eval` when `(X, G)` is minimal. -/
theorem EnvelopingOdometer.surjective_eval {G X : Type*} [Group G] [UniformSpace X]
    [CompactSpace X] [T2Space X] [MulAction G X] [MulAction.IsMinimal G X]
    (x₀ : X) : Function.Surjective (EnvelopingOdometer.eval (G := G) x₀) := by
  intro y
  have hy : y ∈ closure (MulAction.orbit G x₀) :=
    (MulAction.IsMinimal.dense_orbit (M := G) x₀).closure_eq ▸ Set.mem_univ y
  rw [MulAction.EllisSemigroup.closure_orbit_eq_range x₀] at hy
  obtain ⟨q, rfl⟩ := hy
  exact ⟨⟨q⟩, rfl⟩

/-- `EnvelopingOdometer.eval x₀` is a factor map `EnvelopingOdometer G X → X`. -/
theorem EnvelopingOdometer.isFactorMap_eval {G X : Type*} [Group G] [UniformSpace X]
    [CompactSpace X] [T2Space X] [MulAction G X] [MulAction.IsMinimal G X]
    [MulAction.IsUniformEquicontinuous G X] (x₀ : X) :
    IsFactorMap G (EnvelopingOdometer.eval (G := G) x₀) := by
  rw [isFactorMap_iff]
  exact ⟨EnvelopingOdometer.continuous_eval x₀, EnvelopingOdometer.surjective_eval x₀,
    EnvelopingOdometer.eval_smul x₀⟩

end EnvelopingOdometerAPI

end

end Papers.arxiv_2602_11034
