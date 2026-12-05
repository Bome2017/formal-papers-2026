module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Shen, Zuodong Wang, "Two nodally
   bound-preserving and mass-conservative discontinuous Galerkin methods for reaction-diffusion
   problems", arXiv:2611.13588 (v1), https://arxiv.org/licenses/by/4.0/, provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
   Full attribution:
   Adapted from: Jie Shen, Zuodong Wang, "Two nodally bound-preserving and mass-conservative
   discontinuous Galerkin methods for reaction-diffusion problems", arXiv:2611.13588 (v1),
   https://arxiv.org/abs/2611.13588v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0.
-/

public import Papers.arxiv_2611_13588.AposterioriResidual

/-!
# Dual Residual Bounds for Volume, Interior Flux, and Neumann Terms

Helper inequalities and weighted Cauchy-Schwarz bounds for the volume residual, interior
normal-flux jump, and Neumann residual terms in the prediction-step a posteriori error analysis.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2611_13588

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open FiniteElement NumericalAnalysis.DiscontinuousGalerkin
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

section DualBoundHelpers

lemma sqrt_mul_pair {a x y : ℝ} (ha : 0 < a) :
    Real.sqrt x * Real.sqrt y = Real.sqrt (a ^ 2 * x) * Real.sqrt (a⁻¹ ^ 2 * y) := by
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha.le,
    Real.sqrt_sq (inv_nonneg.mpr ha.le)]
  calc Real.sqrt x * Real.sqrt y
      = (a * a⁻¹) * (Real.sqrt x * Real.sqrt y) := by rw [mul_inv_cancel₀ ha.ne', one_mul]
    _ = a * Real.sqrt x * (a⁻¹ * Real.sqrt y) := by ring

lemma sqrt_mul_half_pair {a x y : ℝ} (ha : 0 < a) :
    Real.sqrt x * Real.sqrt y =
      Real.sqrt (a ^ 2 / 2 * x) * Real.sqrt (2 * a⁻¹ ^ 2 * y) := by
  have hsq2 : (Real.sqrt 2)⁻¹ * Real.sqrt 2 = 1 :=
    inv_mul_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [Real.sqrt_mul (div_nonneg (sq_nonneg _) (by norm_num)),
    Real.sqrt_mul (mul_nonneg (by norm_num) (sq_nonneg _)),
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq ha.le,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (inv_nonneg.mpr ha.le)]
  calc Real.sqrt x * Real.sqrt y
      = (a * a⁻¹) * ((Real.sqrt 2)⁻¹ * Real.sqrt 2) * (Real.sqrt x * Real.sqrt y) := by
        rw [mul_inv_cancel₀ ha.ne', hsq2, one_mul, one_mul]
    _ = a / Real.sqrt 2 * Real.sqrt x * (Real.sqrt 2 * a⁻¹ * Real.sqrt y) := by ring

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
  {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}

omit [NeZero d] in
private lemma alpha4CellSq_eq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (T : MeshSimplex[d]) :
    alpha4CellSq data T = (data.kMaxCell T / cellDiam T) * alpha3Cell data T ^ 2 := rfl

private lemma etaJCellSq_eq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ) (v : BrokenDGSpace hmesh p)
    (T : {S // S ∈ mesh}) :
    etaJCellSq data hmesh p v T =
      (alpha3Cell data T.1 ^ 2 / 2) * ∑ F ∈ (cellOrientedInteriorFacets hmesh T.1).attach,
        let hF := orientedInteriorFacets_subset hmesh
          (Iff.mp (mem_cellOrientedInteriorFacets_iff hmesh) F.2).1
        ∫ x in simplexFace F.1.1 F.1.2,
          ⟪data.cellK F.1.1 (v.cellGrad ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩ x) -
            data.cellK (hmesh.interiorPartner F.1).1 (v.cellGrad ⟨(hmesh.interiorPartner F.1).1,
              (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩ x),
            simplexOutwardNormal F.1.1 F.1.2⟫ ^ 2 ∂μHE[d - 1] := rfl

omit [NeZero d] in
private lemma etaNCellSq_eq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (p : ℕ) (v : BrokenDGSpace hmesh p) (T : {S // S ∈ mesh}) :
    etaNCellSq data hmesh hpart p v T =
      alpha3Cell data T.1 ^ 2 * ∑ F ∈ (cellNeumannFacets Γ_N T.1).attach,
        let hF := hpart.subset_neumann (Iff.mp mem_cellNeumannFacets_iff F.2).1
        ∫ x in simplexFace F.1.1 F.1.2, (data.gN x - ⟪data.cellK F.1.1 (v.cellGrad ⟨F.1.1,
          (mem_boundaryMeshFacets_iff.mp hF).1⟩ x), simplexOutwardNormal F.1.1 F.1.2⟫) ^ 2
            ∂μHE[d - 1] := rfl

private lemma eta0CellSq_eq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (p : ℕ) (ubar : BrokenDGSpace hmesh p) (T : {S // S ∈ mesh}) :
    eta0CellSq data hmesh hpart p ubar T =
      etaRCellSq data hmesh p ubar T + etaJCellSq data hmesh p ubar T +
        etaNCellSq data hmesh hpart p ubar T +
        data.chiK hmesh * (etaiCellSq data hmesh p ubar T + etaDCellSq data hmesh hpart p ubar T) :=
  rfl

theorem sigmaF_le_kMaxCell_partner (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) {F : MeshSimplex[d] × Fin (d + 1)}
    (hF : F ∈ interiorMeshFacets Ω mesh) :
    data.sigmaF hmesh F ≤ data.kMaxCell (hmesh.interiorPartner F).1 := by
  rw [← data.sigmaF_partner hmesh hF]
  exact data.sigmaF_le_kMaxCell hmesh
    (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1

theorem alpha3_sq_mul_sigmaF_div_faceDiam_le (hd : 2 ≤ d)
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    {T : {S // S ∈ mesh}} {F : MeshSimplex[d] × Fin (d + 1)} (hFm : F.1 ∈ mesh)
    (hsig : data.sigmaF hmesh F ≤ data.kMaxCell T.1)
    (hdiam : cellDiam T.1 ≤ 2 * σ * faceDiam F) :
    alpha3Cell data T.1 ^ 2 * (data.sigmaF hmesh F / faceDiam F) ≤
      2 * σ * alpha4CellSq data T.1 := by
  have hσ_pos : 0 < σ := by linarith [hmesh.two_le_σ]
  have hfd_pos := faceDiam_pos hd F
  have hTd_pos := diam_closedInterior_pos T.1
  have hsig_pos := data.sigmaF_pos hmesh hFm
  have hdiv : data.sigmaF hmesh F / faceDiam F ≤
      2 * σ * (data.kMaxCell T.1 / cellDiam T.1) := by
    rw [div_le_iff₀ hfd_pos]
    calc data.sigmaF hmesh F
        ≤ data.kMaxCell T.1 := hsig
      _ = (data.kMaxCell T.1 / cellDiam T.1) * cellDiam T.1 :=
          (div_mul_cancel₀ _ hTd_pos.ne').symm
      _ ≤ (data.kMaxCell T.1 / cellDiam T.1) * (2 * σ * faceDiam F) := by
          gcongr
          exact div_nonneg ((data.hkMin_pos T.1 T.2).le.trans (data.kMinCell_le_kMaxCell T.2))
            hTd_pos.le
      _ = 2 * σ * (data.kMaxCell T.1 / cellDiam T.1) * faceDiam F := by ring
  calc alpha3Cell data T.1 ^ 2 * (data.sigmaF hmesh F / faceDiam F)
      ≤ alpha3Cell data T.1 ^ 2 * (2 * σ * (data.kMaxCell T.1 / cellDiam T.1)) :=
        mul_le_mul_of_nonneg_left hdiv (sq_nonneg _)
    _ = 2 * σ * alpha4CellSq data T.1 := by rw [alpha4CellSq_eq]; ring

theorem cellOrientedInteriorFacets_sum_le {α_fn : Fin (d + 1) → ℝ}
    (hnn : ∀ i : Fin (d + 1), 0 ≤ α_fn i) (hmesh : IsConformingMesh Ω mesh σ Q)
    (T : {S // S ∈ mesh}) (g : MeshSimplex[d] × Fin (d + 1) → ℝ)
    (hg : ∀ F ∈ cellOrientedInteriorFacets hmesh T.1,
      g F ≤ α_fn (let := Classical.propDecidable; if F.1 = T.1 then F.2 else
        (hmesh.interiorPartner F).2)) :
    ∑ F ∈ cellOrientedInteriorFacets hmesh T.1, g F ≤ ∑ i : Fin (d + 1), α_fn i := by
  classical
  let idx : MeshSimplex[d] × Fin (d + 1) → Fin (d + 1) := fun F ↦
    if F.1 = T.1 then F.2 else (hmesh.interiorPartner F).2
  have hinj : Set.InjOn idx (cellOrientedInteriorFacets hmesh T.1 : Set _) := by
    intro F₁ hF₁ F₂ hF₂ heq
    rw [Finset.mem_coe, mem_cellOrientedInteriorFacets_iff] at hF₁ hF₂
    have hF₁i := orientedInteriorFacets_subset hmesh hF₁.1
    have hF₂i := orientedInteriorFacets_subset hmesh hF₂.1
    have hface₁ : simplexFace F₁.1 F₁.2 = simplexFace T.1 (idx F₁) := by
      dsimp only [idx]
      split_ifs with h1
      · rw [h1]
      · have hp := (hmesh.interiorPartner_spec hF₁i).2.1
        rw [hp, hF₁.2.resolve_left h1]
    have hface₂ : simplexFace F₂.1 F₂.2 = simplexFace T.1 (idx F₂) := by
      dsimp only [idx]
      split_ifs with h2
      · rw [h2]
      · have hp := (hmesh.interiorPartner_spec hF₂i).2.1
        rw [hp, hF₂.2.resolve_left h2]
    have hface_eq : simplexFace F₂.1 F₂.2 = simplexFace F₁.1 F₁.2 := by
      rw [hface₂, ← heq, ← hface₁]
    by_cases h1 : F₁.1 = T.1 <;> by_cases h2 : F₂.1 = T.1
    · dsimp only [idx] at heq
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)] at heq
      exact Prod.ext (h1.trans h2.symm) heq
    · have h2p := hF₂.2.resolve_left h2
      dsimp only [idx] at heq
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
        at heq
      have hT1_eq : F₁ = (T.1, F₁.2) := Prod.ext h1 rfl
      have hT2_eq : hmesh.interiorPartner F₂ = (T.1, (hmesh.interiorPartner F₂).2) :=
        Prod.ext h2p rfl
      have hF₁_eq : F₁ = hmesh.interiorPartner F₂ := by rw [hT1_eq, hT2_eq, heq]
      rw [hF₁_eq] at hF₁
      exact absurd hF₁.1 ((mem_orientedInteriorFacets_iff_partner_notMem hmesh hF₂i).mp hF₂.1)
    · have h1p := hF₁.2.resolve_left h1
      dsimp only [idx] at heq
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
        at heq
      have hT1_eq : hmesh.interiorPartner F₁ = (T.1, (hmesh.interiorPartner F₁).2) :=
        Prod.ext h1p rfl
      have hT2_eq : F₂ = (T.1, F₂.2) := Prod.ext h2 rfl
      have hF₂_eq : F₂ = hmesh.interiorPartner F₁ := by rw [hT2_eq, hT1_eq, heq]
      rw [hF₂_eq] at hF₂
      exact absurd hF₂.1 ((mem_orientedInteriorFacets_iff_partner_notMem hmesh hF₁i).mp hF₁.1)
    · have h1p := hF₁.2.resolve_left h1
      have h2p := hF₂.2.resolve_left h2
      dsimp only [idx] at heq
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h2)] at heq
      have hpeq : hmesh.interiorPartner F₁ = hmesh.interiorPartner F₂ :=
        Prod.ext (h1p.trans h2p.symm) heq
      have h := congrArg hmesh.interiorPartner hpeq
      rwa [hmesh.interiorPartner_interiorPartner hF₁i,
        hmesh.interiorPartner_interiorPartner hF₂i] at h
  calc ∑ F ∈ cellOrientedInteriorFacets hmesh T.1, g F
      ≤ ∑ F ∈ cellOrientedInteriorFacets hmesh T.1, α_fn (idx F) :=
        Finset.sum_le_sum fun F hF ↦ by simpa only [idx] using hg F hF
    _ = ∑ i ∈ (cellOrientedInteriorFacets hmesh T.1).image idx, α_fn i :=
        (Finset.sum_image fun _ h₁ _ h₂ heq ↦ hinj h₁ h₂ heq).symm
    _ ≤ ∑ i : Fin (d + 1), α_fn i := Finset.sum_le_univ_sum_of_nonneg hnn

omit [NeZero d] in
theorem cellSubset_face_sum_le
    {α_fn : Fin (d + 1) → ℝ} (hnn : ∀ i : Fin (d + 1), 0 ≤ α_fn i)
    (Γ : Finset (MeshSimplex[d] × Fin (d + 1))) (T : {S // S ∈ mesh})
    {hdec : DecidablePred (fun p : MeshSimplex[d] × Fin (d + 1) ↦ p.1 = T.1)}
    (g : MeshSimplex[d] × Fin (d + 1) → ℝ)
    (hg : ∀ F ∈ @Finset.filter _ (fun p ↦ p.1 = T.1) hdec Γ, g F ≤ α_fn F.2) :
    ∑ F ∈ @Finset.filter _ (fun p ↦ p.1 = T.1) hdec Γ, g F ≤ ∑ i : Fin (d + 1), α_fn i := by
  let s := @Finset.filter _ (fun p ↦ p.1 = T.1) hdec Γ
  have hinj : Set.InjOn Prod.snd (s : Set (MeshSimplex[d] × Fin (d + 1))) := by
    intro F₁ hF₁ F₂ hF₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hF₁ hF₂
    exact Prod.ext (hF₁.2.trans hF₂.2.symm) heq
  calc ∑ F ∈ s, g F
      ≤ ∑ F ∈ s, α_fn F.2 := Finset.sum_le_sum fun F hF ↦ hg F hF
    _ = ∑ i ∈ s.image Prod.snd, α_fn i :=
        (Finset.sum_image fun _ h₁ _ h₂ heq ↦ hinj h₁ h₂ heq).symm
    _ ≤ ∑ i : Fin (d + 1), α_fn i := Finset.sum_le_univ_sum_of_nonneg hnn

theorem alpha1Cell_pos (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    {T : MeshSimplex[d]} (hT : T ∈ mesh) : 0 < alpha1Cell data T := by
  rw [alpha1Cell_def]
  exact lt_min (div_pos (diam_closedInterior_pos T) (Real.sqrt_pos.mpr (data.hkMin_pos T hT)))
    (one_div_pos.mpr (Real.sqrt_pos.mpr data.hμ))

theorem alpha3Cell_pos (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    {T : MeshSimplex[d]} (hT : T ∈ mesh) : 0 < alpha3Cell data T := by
  rw [alpha3Cell_def]
  exact lt_min (Real.sqrt_pos.mpr (div_pos (diam_closedInterior_pos T) (data.hkMin_pos T hT)))
    (one_div_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr
      (mul_pos data.hμ (data.hkMin_pos T hT)))))

theorem eta0CellSq_terms_nonneg (hd : 2 ≤ d) (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (p : ℕ) (ubar : BrokenDGSpace hmesh p) (T : {S // S ∈ mesh}) :
    0 ≤ etaRCellSq data hmesh p ubar T ∧
      0 ≤ etaJCellSq data hmesh p ubar T ∧
      0 ≤ etaNCellSq data hmesh hpart p ubar T ∧
      0 ≤ etaiCellSq data hmesh p ubar T ∧
      0 ≤ etaDCellSq data hmesh hpart p ubar T ∧
      0 ≤ eta0CellSq data hmesh hpart p ubar T := by
  have h1 : 0 ≤ etaRCellSq data hmesh p ubar T :=
    mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
  have h2 : 0 ≤ etaJCellSq data hmesh p ubar T :=
    mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num))
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  have h3 : 0 ≤ etaNCellSq data hmesh hpart p ubar T :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  have ha24 : 0 ≤ alpha2CellSq data T.1 + alpha4CellSq data T.1 := by
    have hk := (data.hkMin_pos T.1 T.2).le.trans (data.kMinCell_le_kMaxCell T.2)
    have h2' : 0 ≤ alpha2CellSq data T.1 :=
      div_nonneg (add_nonneg hk (mul_nonneg data.hμ.le (sq_nonneg _)))
        (data.hkMin_pos T.1 T.2).le
    have h4' : 0 ≤ alpha4CellSq data T.1 :=
      mul_nonneg (div_nonneg hk (diam_closedInterior_pos T.1).le) (sq_nonneg _)
    linarith
  have h4 : 0 ≤ etaiCellSq data hmesh p ubar T :=
    mul_nonneg (div_nonneg ha24 (by norm_num)) (Finset.sum_nonneg fun F _ ↦ by
      have hF := orientedInteriorFacets_subset hmesh
        (Iff.mp (mem_cellOrientedInteriorFacets_iff hmesh) F.2).1
      exact mul_nonneg (div_nonneg (data.sigmaF_pos hmesh (mem_interiorMeshFacets_iff.mp hF).1).le
        (faceDiam_pos hd F.1).le)
        (integral_nonneg fun _ ↦ sq_nonneg _))
  have h5 : 0 ≤ etaDCellSq data hmesh hpart p ubar T :=
    mul_nonneg ha24 (Finset.sum_nonneg fun F _ ↦ by
      have hF := hpart.subset_dirichlet (Iff.mp mem_cellDirichletFacets_iff F.2).1
      exact mul_nonneg (div_nonneg (data.sigmaF_pos hmesh (mem_boundaryMeshFacets_iff.mp hF).1).le
        (faceDiam_pos hd F.1).le)
        (integral_nonneg fun _ ↦ sq_nonneg _))
  have hchi : 0 ≤ data.chiK hmesh := zero_le_one.trans (data.one_le_chiK hmesh)
  exact ⟨h1, h2, h3, h4, h5, by
    rw [eta0CellSq_eq]; exact add_nonneg (add_nonneg (add_nonneg h1 h2) h3)
      (mul_nonneg hchi (add_nonneg h4 h5))⟩

theorem eta0Sq_sum_bounds (hd : 2 ≤ d) (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (p : ℕ) (ubar : BrokenDGSpace hmesh p) :
    (∑ T ∈ mesh.attach, etaRCellSq data hmesh p ubar T ≤ eta0Sq data hmesh hpart p ubar) ∧
      (∑ T ∈ mesh.attach, etaJCellSq data hmesh p ubar T ≤ eta0Sq data hmesh hpart p ubar) ∧
      (∑ T ∈ mesh.attach, etaNCellSq data hmesh hpart p ubar T ≤ eta0Sq data hmesh hpart p ubar) ∧
      (∑ T ∈ mesh.attach, etaiCellSq data hmesh p ubar T ≤ eta0Sq data hmesh hpart p ubar) ∧
      (∑ T ∈ mesh.attach, etaDCellSq data hmesh hpart p ubar T ≤ eta0Sq data hmesh hpart p ubar) ∧
      0 ≤ eta0Sq data hmesh hpart p ubar := by
  have heta_nn : ∀ T : {S // S ∈ mesh}, _ :=
    fun T ↦ eta0CellSq_terms_nonneg hd data hmesh hpart p ubar T
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Finset.sum_le_sum fun T _ ↦ ?_
    obtain ⟨_, h2, h3, h4, h5, _⟩ := heta_nn T
    have hchi := zero_le_one.trans (data.one_le_chiK hmesh)
    rw [eta0CellSq_eq]; linarith [mul_nonneg hchi (add_nonneg h4 h5)]
  · refine Finset.sum_le_sum fun T _ ↦ ?_
    obtain ⟨h1, _, h3, h4, h5, _⟩ := heta_nn T
    have hchi := zero_le_one.trans (data.one_le_chiK hmesh)
    rw [eta0CellSq_eq]; linarith [mul_nonneg hchi (add_nonneg h4 h5)]
  · refine Finset.sum_le_sum fun T _ ↦ ?_
    obtain ⟨h1, h2, _, h4, h5, _⟩ := heta_nn T
    have hchi := zero_le_one.trans (data.one_le_chiK hmesh)
    rw [eta0CellSq_eq]; linarith [mul_nonneg hchi (add_nonneg h4 h5)]
  · refine Finset.sum_le_sum fun T _ ↦ ?_
    obtain ⟨h1, h2, h3, h4, h5, _⟩ := heta_nn T
    have hchi := data.one_le_chiK hmesh
    have hle : etaiCellSq data hmesh p ubar T ≤ data.chiK hmesh * etaiCellSq data hmesh p ubar T :=
      le_mul_of_one_le_left h4 hchi
    have hchi_nn : 0 ≤ data.chiK hmesh := zero_le_one.trans hchi
    rw [eta0CellSq_eq]; linarith [mul_nonneg hchi_nn h5]
  · refine Finset.sum_le_sum fun T _ ↦ ?_
    obtain ⟨h1, h2, h3, h4, h5, _⟩ := heta_nn T
    have hchi := data.one_le_chiK hmesh
    have hle : etaDCellSq data hmesh hpart p ubar T ≤
        data.chiK hmesh * etaDCellSq data hmesh hpart p ubar T :=
      le_mul_of_one_le_left h5 hchi
    have hchi_nn : 0 ≤ data.chiK hmesh := zero_le_one.trans hchi
    rw [eta0CellSq_eq]; linarith [mul_nonneg hchi_nn h4]
  · exact Finset.sum_nonneg fun T _ ↦ (heta_nn T).2.2.2.2.2

/-- Local cell energy contribution `‖v‖_{E,T}^2` for `v : BrokenH1Fun hmesh`. -/
def cellEnergyLocal (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    {hmesh : IsConformingMesh Ω mesh σ Q} (v : BrokenH1Fun hmesh) (T : {S // S ∈ mesh}) : ℝ :=
  data.μ * (∫ x in interior T.1.closedInterior, (TauCeti.W1p.value (v.cell T) x) ^ 2) +
    ∫ x in interior T.1.closedInterior,
      ⟪data.cellK T.1 (TauCeti.W1p.gradient (v.cell T) x), TauCeti.W1p.gradient (v.cell T) x⟫

omit [NeZero d] in
theorem cellEnergyLocal_nonneg (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    {hmesh : IsConformingMesh Ω mesh σ Q} (v : BrokenH1Fun hmesh) (T : {S // S ∈ mesh}) :
    0 ≤ cellEnergyLocal data v T :=
  add_nonneg (mul_nonneg data.hμ.le (integral_nonneg fun _ ↦ sq_nonneg _))
    (integral_nonneg fun _ ↦ (mul_nonneg (data.hkMin_pos T.1 T.2).le (sq_nonneg _)).trans
      (data.hk_bounds T.1 T.2 _).1)

theorem cellEnergyLocal_sum_eq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    {hmesh : IsConformingMesh Ω mesh σ Q} (v : BrokenH1Fun hmesh) :
    ∑ T ∈ mesh.attach, cellEnergyLocal data v T = brokenEnergyNormSq data hmesh v := by
  rw [brokenEnergyNormSq_def', brokenContBilinear_def']
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have : IsFiniteMeasure (volume.restrict (interior T.1.closedInterior)) :=
    ⟨by rw [Measure.restrict_apply_univ, ← coe_simplexOpen T.1]
        exact (isBounded_simplexOpen T.1).measure_lt_top⟩
  have h1 : Integrable (fun x ↦ data.μ * (TauCeti.W1p.value (v.cell T) x *
        TauCeti.W1p.value (v.cell T) x)) (volume.restrict (interior T.1.closedInterior)) := by
    rw [← coe_simplexOpen T.1]; exact ((Lp.memLp _).integrable_mul (Lp.memLp _)).const_mul _
  have h2 : Integrable (fun x ↦ ⟪data.cellK T.1 (TauCeti.W1p.gradient (v.cell T) x),
        TauCeti.W1p.gradient (v.cell T) x⟫) (volume.restrict (interior T.1.closedInterior)) := by
    rw [← coe_simplexOpen T.1]
    have hK := lpCompCLM_coeFn (data.cellK T.1) (TauCeti.W1p.gradient (v.cell T))
    refine (L2.integrable_inner (lpCompCLM (data.cellK T.1)
      (TauCeti.W1p.gradient (v.cell T))) (TauCeti.W1p.gradient (v.cell T))).congr ?_
    filter_upwards [hK] with x hx; rw [hx]
  dsimp only [cellEnergyLocal]; rw [integral_add h1 h2, integral_const_mul]
  congr 2; refine integral_congr_ae (.of_forall fun x ↦ ?_); ring

theorem sum_orientedInteriorFacets_cell_split (hmesh : IsConformingMesh Ω mesh σ Q)
    (g : {S // S ∈ mesh} → MeshSimplex[d] × Fin (d + 1) → ℝ) :
    (∑ F ∈ (orientedInteriorFacets hmesh).attach,
      let hF := orientedInteriorFacets_subset hmesh F.2
      let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
      let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
        (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
      g T1 F.1 + g T2 F.1) =
    ∑ T ∈ mesh.attach, ∑ F ∈ cellOrientedInteriorFacets hmesh T.1, g T F := by
  classical
  have hswap : ∀ T : {S // S ∈ mesh}, ∑ F ∈ cellOrientedInteriorFacets hmesh T.1, g T F =
      ∑ F ∈ orientedInteriorFacets hmesh,
        ((if F.1 = T.1 then g T F else 0) +
          (if (hmesh.interiorPartner F).1 = T.1 then g T F else 0)) := fun T ↦ by
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
    have hdisj : Disjoint
        ((orientedInteriorFacets hmesh).filter fun F ↦ F.1 = T.1)
        ((orientedInteriorFacets hmesh).filter fun F ↦ (hmesh.interiorPartner F).1 = T.1) :=
      Finset.disjoint_left.mpr fun F h1 h2 ↦ by
        rw [Finset.mem_filter] at h1 h2
        exact (interiorPartner_fst_ne hmesh (orientedInteriorFacets_subset hmesh h1.1))
          (h2.2.trans h1.2.symm)
    rw [← Finset.sum_union hdisj]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext F
    simp [mem_cellOrientedInteriorFacets_iff, Finset.mem_union, Finset.mem_filter, and_or_left]
  simp_rw [hswap, Finset.sum_comm (s := mesh.attach) (t := orientedInteriorFacets hmesh)]
  rw [← Finset.sum_attach (orientedInteriorFacets hmesh) fun F ↦
    ∑ T ∈ mesh.attach, ((if F.1 = T.1 then g T F else 0) +
      (if (hmesh.interiorPartner F).1 = T.1 then g T F else 0))]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  have hF := orientedInteriorFacets_subset hmesh F.2
  let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
  let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
    (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single T1 (fun T _ hne ↦
      ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h.symm) hne)
      (fun h ↦ absurd (Finset.mem_attach _ _) h)]
    simp only [T1, ↓reduceIte]
  · rw [Finset.sum_eq_single T2 (fun T _ hne ↦
      ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h.symm) hne)
      (fun h ↦ absurd (Finset.mem_attach _ _) h)]
    simp only [T2, ↓reduceIte]

theorem sum_orientedInteriorFacets_trace_le (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (φ : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)
    (C_pt : ℝ)
    (hpt : ∀ T : {S // S ∈ mesh},
      let uφ := w1pToBrokenH1 hmesh φ
      let cT := cellMeanValue T.1 (TauCeti.W1p.value (uφ.cell T))
      (alpha3Cell data T.1)⁻¹ ^ 2 * (∑ i : Fin (d + 1), ∫ x in simplexFace T.1 i,
        (uφ.facetTrace T i x - cT) ^ 2 ∂μHE[d - 1]) ≤ C_pt * cellEnergyLocal data uφ T) :
    let uφ := w1pToBrokenH1 hmesh φ
    let c : {S // S ∈ mesh} → ℝ := fun T ↦ cellMeanValue T.1 (TauCeti.W1p.value (uφ.cell T))
    ∑ F ∈ (orientedInteriorFacets hmesh).attach,
      (let hF := orientedInteriorFacets_subset hmesh F.2
      let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
      let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
        (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
      (alpha3Cell data T1.1)⁻¹ ^ 2 * (∫ x in simplexFace F.1.1 F.1.2,
        (uφ.facetTrace T1 F.1.2 x - c T1) ^ 2 ∂μHE[d - 1]) +
      (alpha3Cell data T2.1)⁻¹ ^ 2 * (∫ x in simplexFace F.1.1 F.1.2,
        (uφ.facetTrace T2 (hmesh.interiorPartner F.1).2 x - c T2) ^ 2 ∂μHE[d - 1])) ≤
      C_pt * brokenEnergyNormSq data hmesh uφ := by
  classical
  intro uφ c
  let g : {S // S ∈ mesh} → MeshSimplex[d] × Fin (d + 1) → ℝ := fun T F ↦
    (alpha3Cell data T.1)⁻¹ ^ 2 * ∫ x in simplexFace F.1 F.2,
      (uφ.facetTrace T (if F.1 = T.1 then F.2 else (hmesh.interiorPartner F).2) x - c T) ^ 2
        ∂μHE[d - 1]
  have hge : ∀ F : {q // q ∈ orientedInteriorFacets hmesh},
      (let hF := orientedInteriorFacets_subset hmesh F.2
      let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
      let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
        (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
      (alpha3Cell data T1.1)⁻¹ ^ 2 * (∫ x in simplexFace F.1.1 F.1.2,
        (uφ.facetTrace T1 F.1.2 x - c T1) ^ 2 ∂μHE[d - 1]) +
      (alpha3Cell data T2.1)⁻¹ ^ 2 * (∫ x in simplexFace F.1.1 F.1.2,
        (uφ.facetTrace T2 (hmesh.interiorPartner F.1).2 x - c T2) ^ 2 ∂μHE[d - 1])) =
      g ⟨F.1.1, (mem_interiorMeshFacets_iff.mp (orientedInteriorFacets_subset hmesh F.2)).1⟩ F.1 +
        g ⟨(hmesh.interiorPartner F.1).1, (mem_interiorMeshFacets_iff.mp
          (hmesh.interiorPartner_spec (orientedInteriorFacets_subset hmesh F.2)).1).1⟩ F.1 :=
    fun F ↦ by
      have hF := orientedInteriorFacets_subset hmesh F.2
      have hne := interiorPartner_fst_ne hmesh hF
      dsimp only [g]
      simp only [↓reduceIte, hne.symm]
  simp_rw [hge]
  rw [sum_orientedInteriorFacets_cell_split hmesh g]
  calc ∑ T ∈ mesh.attach, ∑ F ∈ cellOrientedInteriorFacets hmesh T.1, g T F
      ≤ ∑ T ∈ mesh.attach, (alpha3Cell data T.1)⁻¹ ^ 2 * ∑ i : Fin (d + 1),
          ∫ x in simplexFace T.1 i, (uφ.facetTrace T i x - c T) ^ 2 ∂μHE[d - 1] := by
        refine Finset.sum_le_sum fun T _ ↦ ?_
        rw [Finset.mul_sum]
        refine cellOrientedInteriorFacets_sum_le
          (fun i ↦ mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)) hmesh T (g T)
          fun F hF ↦ ?_
        dsimp only [g]
        rw [mem_cellOrientedInteriorFacets_iff] at hF
        split_ifs with h1
        · rw [h1]
        · have hFi := orientedInteriorFacets_subset hmesh hF.1
          have hp := (hmesh.interiorPartner_spec hFi).2.1
          have hp1 := hF.2.resolve_left h1
          conv_lhs => rw [hp, hp1]
    _ ≤ ∑ T ∈ mesh.attach, C_pt * cellEnergyLocal data uφ T :=
        Finset.sum_le_sum fun T _ ↦ hpt T
    _ = C_pt * brokenEnergyNormSq data hmesh uφ := by
        rw [← Finset.mul_sum, cellEnergyLocal_sum_eq]

end DualBoundHelpers

section DualTermBounds

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
  {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}

/-- Weighted Cauchy-Schwarz bound for the volume cell-residual term. -/
theorem abs_residual_volume_le (hd : 2 ≤ d) (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    {p : ℕ} (ubar : BrokenDGSpace hmesh p) (φ : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)
    {C_pt : ℝ} (hCpt_pos : 0 < C_pt)
    (hpt : ∀ T : {S // S ∈ mesh},
      let uφ := w1pToBrokenH1 hmesh φ
      let cT := cellMeanValue T.1 (TauCeti.W1p.value (uφ.cell T))
      (alpha1Cell data T.1)⁻¹ ^ 2 * (∫ x in T.1.closedInterior,
        (TauCeti.W1p.value (uφ.cell T) x - cT) ^ 2) ≤ C_pt * cellEnergyLocal data uφ T) :
    let uφ := w1pToBrokenH1 hmesh φ
    let c : {S // S ∈ mesh} → ℝ := fun T ↦ cellMeanValue T.1 (TauCeti.W1p.value (uφ.cell T))
    |∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior,
        (cellResidual data ubar T x - cellMeanValue T.1 (cellResidual data ubar T)) *
          (TauCeti.W1p.value (uφ.cell T) x - c T)| ≤
      Real.sqrt C_pt * Real.sqrt (eta0Sq data hmesh hpart p ubar) *
        Real.sqrt (brokenEnergyNormSq data hmesh uφ) := by
  intro uφ c
  have heta_nn : ∀ T : {S // S ∈ mesh}, _ :=
    fun T ↦ eta0CellSq_terms_nonneg hd data hmesh hpart p ubar T
  have hsum_R_le := (eta0Sq_sum_bounds hd data hmesh hpart p ubar).1
  have : ∀ T : {S // S ∈ mesh}, IsFiniteMeasure (volume.restrict T.1.closedInterior) := fun T ↦
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedInterior T.1).measure_lt_top⟩
  have hr_lp : ∀ T : {S // S ∈ mesh}, MemLp
      (fun x ↦ cellResidual data ubar T x - cellMeanValue T.1 (cellResidual data ubar T)) 2
      (volume.restrict T.1.closedInterior) := fun T ↦ by
    have hfT : MemLp data.f 2 (volume.restrict T.1.closedInterior) := by
      rw [← Measure.restrict_congr_set (ae_eq_volume_interior_closedInterior T.1)]
      exact data.hf.mono_measure (Measure.restrict_mono (hmesh.interior_subset T.2) le_rfl)
    exact ((hfT.add (memLp_closedInterior_continuous
      (cellDivKGrad_cont (data.cellK T.1) ubar T))).sub
      ((memLp_closedInterior_continuous (dg_poly_cont ubar T)).const_mul data.μ)).sub
      (memLp_const _)
  have hw_lp : ∀ T : {S // S ∈ mesh},
      MemLp (fun x ↦ TauCeti.W1p.value (uφ.cell T) x - c T) 2
        (volume.restrict T.1.closedInterior) := fun T ↦ by
    have h1 : MemLp (TauCeti.W1p.value (uφ.cell T) : Euc[d] → ℝ) 2
        (volume.restrict T.1.closedInterior) := by
      rw [← Measure.restrict_congr_set (ae_eq_volume_interior_closedInterior T.1),
        ← coe_simplexOpen T.1]
      exact Lp.memLp _
    exact h1.sub (memLp_const _)
  have hcs : |∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior,
        (cellResidual data ubar T x - cellMeanValue T.1 (cellResidual data ubar T)) *
          (TauCeti.W1p.value (uφ.cell T) x - c T)| ≤
      Real.sqrt (∑ T ∈ mesh.attach, etaRCellSq data hmesh p ubar T) *
        Real.sqrt (∑ T ∈ mesh.attach, (alpha1Cell data T.1)⁻¹ ^ 2 *
          ∫ x in T.1.closedInterior, (TauCeti.W1p.value (uφ.cell T) x - c T) ^ 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ T ∈ mesh.attach,
        |∫ x in T.1.closedInterior,
            (cellResidual data ubar T x - cellMeanValue T.1 (cellResidual data ubar T)) *
              (TauCeti.W1p.value (uφ.cell T) x - c T)| ≤
          Real.sqrt (etaRCellSq data hmesh p ubar T) *
            Real.sqrt ((alpha1Cell data T.1)⁻¹ ^ 2 *
              ∫ x in T.1.closedInterior, (TauCeti.W1p.value (uφ.cell T) x - c T) ^ 2) :=
      fun T _ ↦ by
        have ha1 := alpha1Cell_pos data T.2
        have hsq := abs_setIntegral_mul_le_sqrt' (hr_lp T).integrable_sq (hw_lp T).integrable_sq
          ((hr_lp T).integrable_mul (hw_lp T))
        exact hsq.trans_eq (sqrt_mul_pair ha1)
    have hcs_sq := Finset.sum_mul_sq_le_sq_mul_sq mesh.attach
      (fun T ↦ Real.sqrt (etaRCellSq data hmesh p ubar T))
      (fun T ↦ Real.sqrt ((alpha1Cell data T.1)⁻¹ ^ 2 *
        ∫ x in T.1.closedInterior, (TauCeti.W1p.value (uφ.cell T) x - c T) ^ 2))
    have h1 : ∑ T ∈ mesh.attach, (Real.sqrt (etaRCellSq data hmesh p ubar T)) ^ 2 =
        ∑ T ∈ mesh.attach, etaRCellSq data hmesh p ubar T :=
      Finset.sum_congr rfl fun T _ ↦ Real.sq_sqrt (heta_nn T).1
    have h2 : ∑ T ∈ mesh.attach, (Real.sqrt ((alpha1Cell data T.1)⁻¹ ^ 2 *
          ∫ x in T.1.closedInterior, (TauCeti.W1p.value (uφ.cell T) x - c T) ^ 2)) ^ 2 =
        ∑ T ∈ mesh.attach, (alpha1Cell data T.1)⁻¹ ^ 2 *
          ∫ x in T.1.closedInterior, (TauCeti.W1p.value (uφ.cell T) x - c T) ^ 2 :=
      Finset.sum_congr rfl fun T _ ↦ Real.sq_sqrt
        (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))
    rw [h1, h2] at hcs_sq
    exact (Finset.sum_le_sum hterm).trans ((Real.le_sqrt_of_sq_le hcs_sq).trans_eq
      (Real.sqrt_mul (Finset.sum_nonneg fun T _ ↦ (heta_nn T).1) _))
  refine hcs.trans ?_
  have hw_sum : ∑ T ∈ mesh.attach, (alpha1Cell data T.1)⁻¹ ^ 2 *
        ∫ x in T.1.closedInterior, (TauCeti.W1p.value (uφ.cell T) x - c T) ^ 2 ≤
      C_pt * brokenEnergyNormSq data hmesh uφ := by
    calc _ ≤ ∑ T ∈ mesh.attach, C_pt * cellEnergyLocal data uφ T :=
          Finset.sum_le_sum fun T _ ↦ hpt T
      _ = C_pt * brokenEnergyNormSq data hmesh uφ := by
          rw [← Finset.mul_sum, cellEnergyLocal_sum_eq]
  calc _ ≤ Real.sqrt (eta0Sq data hmesh hpart p ubar) *
          Real.sqrt (C_pt * brokenEnergyNormSq data hmesh uφ) :=
        mul_le_mul (Real.sqrt_le_sqrt hsum_R_le) (Real.sqrt_le_sqrt hw_sum)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt C_pt * Real.sqrt (eta0Sq data hmesh hpart p ubar) *
          Real.sqrt (brokenEnergyNormSq data hmesh uφ) := by
        rw [Real.sqrt_mul hCpt_pos.le]; ring

/-- Weighted Cauchy-Schwarz bound for the interior normal-flux jump term. -/
theorem abs_residual_interior_flux_le (hd : 2 ≤ d) (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    {p : ℕ} (ubar : BrokenDGSpace hmesh p) (φ : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)
    {C_pt : ℝ} (hCpt_pos : 0 < C_pt)
    (hw_face_sum :
      let uφ := w1pToBrokenH1 hmesh φ
      let c : {S // S ∈ mesh} → ℝ := fun T ↦ cellMeanValue T.1 (TauCeti.W1p.value (uφ.cell T))
      ∑ F ∈ (orientedInteriorFacets hmesh).attach,
        (let hF := orientedInteriorFacets_subset hmesh F.2
        let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
        let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
          (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
        (alpha3Cell data T1.1)⁻¹ ^ 2 * (∫ x in simplexFace F.1.1 F.1.2,
          (uφ.facetTrace T1 F.1.2 x - c T1) ^ 2 ∂μHE[d - 1]) +
        (alpha3Cell data T2.1)⁻¹ ^ 2 * (∫ x in simplexFace F.1.1 F.1.2,
          (uφ.facetTrace T2 (hmesh.interiorPartner F.1).2 x - c T2) ^ 2 ∂μHE[d - 1])) ≤
        C_pt * brokenEnergyNormSq data hmesh uφ) :
    let uφ := w1pToBrokenH1 hmesh φ
    let c : {S // S ∈ mesh} → ℝ := fun T ↦ cellMeanValue T.1 (TauCeti.W1p.value (uφ.cell T))
    |∑ F ∈ (orientedInteriorFacets hmesh).attach,
        (let hF := orientedInteriorFacets_subset hmesh F.2
        let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
        let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
          (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
        ∫ x in simplexFace F.1.1 F.1.2,
          ⟪data.cellK T1.1 (ubar.cellGrad T1 x) - data.cellK T2.1 (ubar.cellGrad T2 x),
            simplexOutwardNormal F.1.1 F.1.2⟫ *
            (data.omegaMinus hmesh F.1 * (uφ.facetTrace T1 F.1.2 x - c T1) +
              data.omegaPlus hmesh F.1 *
                (uφ.facetTrace T2 (hmesh.interiorPartner F.1).2 x - c T2)) ∂μHE[d - 1])| ≤
      2 * Real.sqrt (2 * C_pt) * Real.sqrt (eta0Sq data hmesh hpart p ubar) *
        Real.sqrt (brokenEnergyNormSq data hmesh uφ) := by
  intro uφ c
  have hsum_J_le := (eta0Sq_sum_bounds hd data hmesh hpart p ubar).2.1
  have hsplit : ∀ F : {q // q ∈ orientedInteriorFacets hmesh},
      (let hF := orientedInteriorFacets_subset hmesh F.2
      let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
      let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
        (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
      |∫ x in simplexFace F.1.1 F.1.2,
        ⟪data.cellK T1.1 (ubar.cellGrad T1 x) - data.cellK T2.1 (ubar.cellGrad T2 x),
          simplexOutwardNormal F.1.1 F.1.2⟫ *
          (data.omegaMinus hmesh F.1 * (uφ.facetTrace T1 F.1.2 x - c T1) +
            data.omegaPlus hmesh F.1 *
              (uφ.facetTrace T2 (hmesh.interiorPartner F.1).2 x - c T2)) ∂μHE[d - 1]|) ≤
      (let hF := orientedInteriorFacets_subset hmesh F.2
      let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
      let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
        (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
      let J_F := ∫ x in simplexFace F.1.1 F.1.2,
        ⟪data.cellK T1.1 (ubar.cellGrad T1 x) - data.cellK T2.1 (ubar.cellGrad T2 x),
          simplexOutwardNormal F.1.1 F.1.2⟫ ^ 2 ∂μHE[d - 1]
      Real.sqrt (alpha3Cell data T1.1 ^ 2 / 2 * J_F) *
        Real.sqrt (2 * (alpha3Cell data T1.1)⁻¹ ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
          (uφ.facetTrace T1 F.1.2 x - c T1) ^ 2 ∂μHE[d - 1]) +
      Real.sqrt (alpha3Cell data T2.1 ^ 2 / 2 * J_F) *
        Real.sqrt (2 * (alpha3Cell data T2.1)⁻¹ ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
          (uφ.facetTrace T2 (hmesh.interiorPartner F.1).2 x - c T2) ^ 2 ∂μHE[d - 1])) := by
    intro F
    have hF := orientedInteriorFacets_subset hmesh F.2
    let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
    let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
      (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
    have : IsFiniteMeasure ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) :=
      ⟨by simp [euclideanHausdorffMeasure_simplexFace_lt_top F.1.1 F.1.2]⟩
    let r_F := fun x ↦ ⟪data.cellK T1.1 (ubar.cellGrad T1 x) -
      data.cellK T2.1 (ubar.cellGrad T2 x), simplexOutwardNormal F.1.1 F.1.2⟫
    have hr_cont : Continuous r_F :=
      (((data.cellK T1.1).continuous.comp (dg_grad_cont ubar T1)).sub
        ((data.cellK T2.1).continuous.comp (dg_grad_cont ubar T2))).inner continuous_const
    have hr_lp : MemLp r_F 2 ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) :=
      memLp_face_continuous hr_cont
    have htr1 : MemLp (fun x ↦ uφ.facetTrace T1 F.1.2 x - c T1) 2
        ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) :=
      (uφ.memLp_facetTrace T1 F.1.2).sub (memLp_const _)
    have htr2 : MemLp (fun x ↦ uφ.facetTrace T2 (hmesh.interiorPartner F.1).2 x - c T2) 2
        ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) := by
      have h := uφ.memLp_facetTrace T2 (hmesh.interiorPartner F.1).2
      rw [← (hmesh.interiorPartner_spec hF).2.1] at h
      exact h.sub (memLp_const _)
    have hi1 : Integrable (fun x ↦ data.omegaMinus hmesh F.1 *
          (r_F x * (uφ.facetTrace T1 F.1.2 x - c T1)))
        ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) :=
      (hr_lp.integrable_mul htr1).const_mul _
    have hi2 : Integrable (fun x ↦ data.omegaPlus hmesh F.1 *
          (r_F x * (uφ.facetTrace T2 (hmesh.interiorPartner F.1).2 x - c T2)))
        ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) :=
      (hr_lp.integrable_mul htr2).const_mul _
    have hadd_eq : ∫ x in simplexFace F.1.1 F.1.2, r_F x * (data.omegaMinus hmesh F.1 *
          (uφ.facetTrace T1 F.1.2 x - c T1) + data.omegaPlus hmesh F.1 *
          (uφ.facetTrace T2 (hmesh.interiorPartner F.1).2 x - c T2)) ∂μHE[d - 1] =
        data.omegaMinus hmesh F.1 * ∫ x in simplexFace F.1.1 F.1.2,
          r_F x * (uφ.facetTrace T1 F.1.2 x - c T1) ∂μHE[d - 1] +
        data.omegaPlus hmesh F.1 * ∫ x in simplexFace F.1.1 F.1.2,
          r_F x * (uφ.facetTrace T2 (hmesh.interiorPartner F.1).2 x - c T2) ∂μHE[d - 1] := by
      have hpt_eq : (fun x ↦ r_F x * (data.omegaMinus hmesh F.1 *
            (uφ.facetTrace T1 F.1.2 x - c T1) + data.omegaPlus hmesh F.1 *
            (uφ.facetTrace T2 (hmesh.interiorPartner F.1).2 x - c T2))) =
          fun x ↦ (data.omegaMinus hmesh F.1 * (r_F x * (uφ.facetTrace T1 F.1.2 x - c T1))) +
            (data.omegaPlus hmesh F.1 *
              (r_F x * (uφ.facetTrace T2 (hmesh.interiorPartner F.1).2 x - c T2))) := by
        ext x; ring
      rw [hpt_eq, integral_add hi1 hi2, integral_const_mul, integral_const_mul]
    have hωp_nn : 0 ≤ data.omegaPlus hmesh F.1 :=
      div_nonneg (data.deltaMinus_pos hmesh hF).le
        (add_pos (data.deltaPlus_pos T1.2) (data.deltaMinus_pos hmesh hF)).le
    have hωm_nn : 0 ≤ data.omegaMinus hmesh F.1 :=
      div_nonneg (data.deltaPlus_pos T1.2).le
        (add_pos (data.deltaPlus_pos T1.2) (data.deltaMinus_pos hmesh hF)).le
    have hωp_le1 : data.omegaPlus hmesh F.1 ≤ 1 := by
      linarith [data.omegaPlus_add_omegaMinus hmesh hF]
    have hωm_le1 : data.omegaMinus hmesh F.1 ≤ 1 := by
      linarith [data.omegaPlus_add_omegaMinus hmesh hF]
    have ha3_1 := alpha3Cell_pos data T1.2
    have ha3_2 := alpha3Cell_pos data T2.2
    have hcs1 := abs_setIntegral_mul_le_sqrt' hr_lp.integrable_sq htr1.integrable_sq
      (hr_lp.integrable_mul htr1)
    have hcs2 := abs_setIntegral_mul_le_sqrt' hr_lp.integrable_sq htr2.integrable_sq
      (hr_lp.integrable_mul htr2)
    have hpair1 := sqrt_mul_half_pair (x := ∫ x in simplexFace F.1.1 F.1.2, (r_F x) ^ 2 ∂μHE[d - 1])
      (y := ∫ x in simplexFace F.1.1 F.1.2, (uφ.facetTrace T1 F.1.2 x - c T1) ^ 2 ∂μHE[d - 1])
      ha3_1
    have hpair2 := sqrt_mul_half_pair (x := ∫ x in simplexFace F.1.1 F.1.2, (r_F x) ^ 2 ∂μHE[d - 1])
      (y := ∫ x in simplexFace F.1.1 F.1.2,
        (uφ.facetTrace T2 (hmesh.interiorPartner F.1).2 x - c T2) ^ 2 ∂μHE[d - 1])
      ha3_2
    calc |∫ x in simplexFace F.1.1 F.1.2, _ ∂μHE[d - 1]|
        = |data.omegaMinus hmesh F.1 * ∫ x in simplexFace F.1.1 F.1.2,
              r_F x * (uφ.facetTrace T1 F.1.2 x - c T1) ∂μHE[d - 1] +
            data.omegaPlus hmesh F.1 * ∫ x in simplexFace F.1.1 F.1.2,
              r_F x * (uφ.facetTrace T2 (hmesh.interiorPartner F.1).2 x - c T2)
                ∂μHE[d - 1]| := by rw [hadd_eq]
      _ ≤ data.omegaMinus hmesh F.1 * |∫ x in simplexFace F.1.1 F.1.2,
              r_F x * (uφ.facetTrace T1 F.1.2 x - c T1) ∂μHE[d - 1]| +
            data.omegaPlus hmesh F.1 * |∫ x in simplexFace F.1.1 F.1.2,
              r_F x * (uφ.facetTrace T2 (hmesh.interiorPartner F.1).2 x - c T2)
                ∂μHE[d - 1]| := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_of_nonneg hωm_nn]
          · rw [abs_mul, abs_of_nonneg hωp_nn]
      _ ≤ 1 * (Real.sqrt (∫ x in simplexFace F.1.1 F.1.2, (r_F x) ^ 2 ∂μHE[d - 1]) *
              Real.sqrt (∫ x in simplexFace F.1.1 F.1.2,
                (uφ.facetTrace T1 F.1.2 x - c T1) ^ 2 ∂μHE[d - 1])) +
            1 * (Real.sqrt (∫ x in simplexFace F.1.1 F.1.2, (r_F x) ^ 2 ∂μHE[d - 1]) *
              Real.sqrt (∫ x in simplexFace F.1.1 F.1.2,
                (uφ.facetTrace T2 (hmesh.interiorPartner F.1).2 x - c T2) ^ 2
                  ∂μHE[d - 1])) := by
          refine add_le_add (mul_le_mul hωm_le1 hcs1 (abs_nonneg _) zero_le_one)
            (mul_le_mul hωp_le1 hcs2 (abs_nonneg _) zero_le_one)
      _ = _ := by rw [one_mul, one_mul, hpair1, hpair2]
  have hJ_sum : ∑ F ∈ (orientedInteriorFacets hmesh).attach,
        (let hF := orientedInteriorFacets_subset hmesh F.2
        let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
        let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
          (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
        let J_F := ∫ x in simplexFace F.1.1 F.1.2,
          ⟪data.cellK T1.1 (ubar.cellGrad T1 x) - data.cellK T2.1 (ubar.cellGrad T2 x),
            simplexOutwardNormal F.1.1 F.1.2⟫ ^ 2 ∂μHE[d - 1]
        alpha3Cell data T1.1 ^ 2 / 2 * J_F + alpha3Cell data T2.1 ^ 2 / 2 * J_F) =
      ∑ T ∈ mesh.attach, etaJCellSq data hmesh p ubar T := by
    classical
    let g : {S // S ∈ mesh} → MeshSimplex[d] × Fin (d + 1) → ℝ := fun T F ↦
      if hF : F ∈ orientedInteriorFacets hmesh then
        let hFi := orientedInteriorFacets_subset hmesh hF
        let T1 : {S // S ∈ mesh} := ⟨F.1, (mem_interiorMeshFacets_iff.mp hFi).1⟩
        let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F).1,
          (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hFi).1).1⟩
        (alpha3Cell data T.1 ^ 2 / 2) * ∫ x in simplexFace F.1 F.2,
          ⟪data.cellK T1.1 (ubar.cellGrad T1 x) - data.cellK T2.1 (ubar.cellGrad T2 x),
            simplexOutwardNormal F.1 F.2⟫ ^ 2 ∂μHE[d - 1]
      else 0
    have heq1 : ∀ F : {q // q ∈ orientedInteriorFacets hmesh},
        (let hF := orientedInteriorFacets_subset hmesh F.2
        let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
        let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
          (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
        let J_F := ∫ x in simplexFace F.1.1 F.1.2,
          ⟪data.cellK T1.1 (ubar.cellGrad T1 x) - data.cellK T2.1 (ubar.cellGrad T2 x),
            simplexOutwardNormal F.1.1 F.1.2⟫ ^ 2 ∂μHE[d - 1]
        alpha3Cell data T1.1 ^ 2 / 2 * J_F + alpha3Cell data T2.1 ^ 2 / 2 * J_F) =
        g ⟨F.1.1, (mem_interiorMeshFacets_iff.mp (orientedInteriorFacets_subset hmesh F.2)).1⟩ F.1 +
          g ⟨(hmesh.interiorPartner F.1).1, (mem_interiorMeshFacets_iff.mp
            (hmesh.interiorPartner_spec (orientedInteriorFacets_subset hmesh F.2)).1).1⟩ F.1 :=
      fun F ↦ by dsimp only [g]; rw [dite_eq_left F.2, dite_eq_left F.2]
    have heq2 : ∀ T : {S // S ∈ mesh}, etaJCellSq data hmesh p ubar T =
        ∑ F ∈ cellOrientedInteriorFacets hmesh T.1, g T F := fun T ↦ by
      rw [etaJCellSq_eq, Finset.mul_sum, ← Finset.sum_attach (cellOrientedInteriorFacets hmesh T.1)]
      refine Finset.sum_congr rfl fun F _ ↦ ?_
      have hFor := (mem_cellOrientedInteriorFacets_iff hmesh).mp F.2 |>.1
      dsimp only [g]; rw [dite_eq_left hFor]
    simp_rw [heq1, heq2]
    exact sum_orientedInteriorFacets_cell_split hmesh g
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun F _ ↦ hsplit F).trans ?_
  rw [Finset.sum_add_distrib]
  have hcs_half : ∀ (a b : {q // q ∈ orientedInteriorFacets hmesh} → ℝ),
      (∀ F, 0 ≤ a F) → (∀ F, 0 ≤ b F) →
      ∑ F ∈ (orientedInteriorFacets hmesh).attach, Real.sqrt (a F) * Real.sqrt (b F) ≤
        Real.sqrt (∑ F, a F) * Real.sqrt (∑ F, b F) := fun a b ha hb ↦ by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (orientedInteriorFacets hmesh).attach
      (fun F ↦ Real.sqrt (a F)) (fun F ↦ Real.sqrt (b F))
    simp_rw [fun F ↦ Real.sq_sqrt (ha F), fun F ↦ Real.sq_sqrt (hb F)] at h
    exact (Real.le_sqrt_of_sq_le h).trans_eq (Real.sqrt_mul (Finset.sum_nonneg fun F _ ↦ ha F) _)
  have hbd1 := hcs_half
    (fun F ↦ let hF := orientedInteriorFacets_subset hmesh F.2
      let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
      let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
        (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
      alpha3Cell data T1.1 ^ 2 / 2 * ∫ x in simplexFace F.1.1 F.1.2,
        ⟪data.cellK T1.1 (ubar.cellGrad T1 x) - data.cellK T2.1 (ubar.cellGrad T2 x),
          simplexOutwardNormal F.1.1 F.1.2⟫ ^ 2 ∂μHE[d - 1])
    (fun F ↦ let hF := orientedInteriorFacets_subset hmesh F.2
      let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
      2 * (alpha3Cell data T1.1)⁻¹ ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
        (uφ.facetTrace T1 F.1.2 x - c T1) ^ 2 ∂μHE[d - 1])
    (fun _ ↦ mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num))
      (integral_nonneg fun _ ↦ sq_nonneg _))
    (fun _ ↦ mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (integral_nonneg fun _ ↦ sq_nonneg _))
  have hbd2 := hcs_half
    (fun F ↦ let hF := orientedInteriorFacets_subset hmesh F.2
      let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
      let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
        (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
      alpha3Cell data T2.1 ^ 2 / 2 * ∫ x in simplexFace F.1.1 F.1.2,
        ⟪data.cellK T1.1 (ubar.cellGrad T1 x) - data.cellK T2.1 (ubar.cellGrad T2 x),
          simplexOutwardNormal F.1.1 F.1.2⟫ ^ 2 ∂μHE[d - 1])
    (fun F ↦ let hF := orientedInteriorFacets_subset hmesh F.2
      let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
        (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
      2 * (alpha3Cell data T2.1)⁻¹ ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
        (uφ.facetTrace T2 (hmesh.interiorPartner F.1).2 x - c T2) ^ 2 ∂μHE[d - 1])
    (fun _ ↦ mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num))
      (integral_nonneg fun _ ↦ sq_nonneg _))
    (fun _ ↦ mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (integral_nonneg fun _ ↦ sq_nonneg _))
  have hJ1 : ∑ F ∈ (orientedInteriorFacets hmesh).attach,
        (let hF := orientedInteriorFacets_subset hmesh F.2
        let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
        let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
          (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
        alpha3Cell data T1.1 ^ 2 / 2 * ∫ x in simplexFace F.1.1 F.1.2,
          ⟪data.cellK T1.1 (ubar.cellGrad T1 x) - data.cellK T2.1 (ubar.cellGrad T2 x),
            simplexOutwardNormal F.1.1 F.1.2⟫ ^ 2 ∂μHE[d - 1]) ≤
      eta0Sq data hmesh hpart p ubar := by
    refine le_trans ?_ hsum_J_le
    rw [← hJ_sum]
    refine Finset.sum_le_sum fun F _ ↦ le_add_of_nonneg_right ?_
    exact mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num))
      (integral_nonneg fun _ ↦ sq_nonneg _)
  have hJ2 : ∑ F ∈ (orientedInteriorFacets hmesh).attach,
        (let hF := orientedInteriorFacets_subset hmesh F.2
        let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
        let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
          (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
        alpha3Cell data T2.1 ^ 2 / 2 * ∫ x in simplexFace F.1.1 F.1.2,
          ⟪data.cellK T1.1 (ubar.cellGrad T1 x) - data.cellK T2.1 (ubar.cellGrad T2 x),
            simplexOutwardNormal F.1.1 F.1.2⟫ ^ 2 ∂μHE[d - 1]) ≤
      eta0Sq data hmesh hpart p ubar := by
    refine le_trans ?_ hsum_J_le
    rw [← hJ_sum]
    refine Finset.sum_le_sum fun F _ ↦ le_add_of_nonneg_left ?_
    exact mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num))
      (integral_nonneg fun _ ↦ sq_nonneg _)
  have hw1 : ∑ F ∈ (orientedInteriorFacets hmesh).attach,
        (let hF := orientedInteriorFacets_subset hmesh F.2
        let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
        2 * (alpha3Cell data T1.1)⁻¹ ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
          (uφ.facetTrace T1 F.1.2 x - c T1) ^ 2 ∂μHE[d - 1]) ≤
      2 * C_pt * brokenEnergyNormSq data hmesh uφ := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hw_face_sum
      (zero_le_two : (0 : ℝ) ≤ 2)).trans_eq (by ring))
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun F _ ↦ ?_
    have hF := orientedInteriorFacets_subset hmesh F.2
    let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
      (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
    have hnn2 : 0 ≤ (alpha3Cell data T2.1)⁻¹ ^ 2 *
        ∫ x in simplexFace F.1.1 F.1.2,
          (uφ.facetTrace T2 (hmesh.interiorPartner F.1).2 x - c T2) ^ 2 ∂μHE[d - 1] :=
      mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
    linarith
  have hw2 : ∑ F ∈ (orientedInteriorFacets hmesh).attach,
        (let hF := orientedInteriorFacets_subset hmesh F.2
        let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F.1).1,
          (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
        2 * (alpha3Cell data T2.1)⁻¹ ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
          (uφ.facetTrace T2 (hmesh.interiorPartner F.1).2 x - c T2) ^ 2 ∂μHE[d - 1]) ≤
      2 * C_pt * brokenEnergyNormSq data hmesh uφ := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hw_face_sum
      (zero_le_two : (0 : ℝ) ≤ 2)).trans_eq (by ring))
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun F _ ↦ ?_
    have hF := orientedInteriorFacets_subset hmesh F.2
    let T1 : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
    have hnn1 : 0 ≤ (alpha3Cell data T1.1)⁻¹ ^ 2 *
        ∫ x in simplexFace F.1.1 F.1.2,
          (uφ.facetTrace T1 F.1.2 x - c T1) ^ 2 ∂μHE[d - 1] :=
      mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
    linarith
  calc _ ≤ _ := add_le_add hbd1 hbd2
    _ ≤ Real.sqrt (eta0Sq data hmesh hpart p ubar) *
            Real.sqrt (2 * C_pt * brokenEnergyNormSq data hmesh uφ) +
          Real.sqrt (eta0Sq data hmesh hpart p ubar) *
            Real.sqrt (2 * C_pt * brokenEnergyNormSq data hmesh uφ) :=
        add_le_add
          (mul_le_mul (Real.sqrt_le_sqrt hJ1) (Real.sqrt_le_sqrt hw1)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (mul_le_mul (Real.sqrt_le_sqrt hJ2) (Real.sqrt_le_sqrt hw2)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ = 2 * Real.sqrt (2 * C_pt) * Real.sqrt (eta0Sq data hmesh hpart p ubar) *
          Real.sqrt (brokenEnergyNormSq data hmesh uφ) := by
        rw [Real.sqrt_mul (by positivity)]; ring

/-- Weighted Cauchy-Schwarz bound for the Neumann boundary residual term. -/
theorem abs_residual_neumann_le (hd : 2 ≤ d) (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    {p : ℕ} (ubar : BrokenDGSpace hmesh p) (φ : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)
    {C_pt : ℝ} (hCpt_pos : 0 < C_pt)
    (hpt : ∀ T : {S // S ∈ mesh},
      let uφ := w1pToBrokenH1 hmesh φ
      let cT := cellMeanValue T.1 (TauCeti.W1p.value (uφ.cell T))
      (alpha3Cell data T.1)⁻¹ ^ 2 * (∑ i : Fin (d + 1), ∫ x in simplexFace T.1 i,
        (uφ.facetTrace T i x - cT) ^ 2 ∂μHE[d - 1]) ≤ C_pt * cellEnergyLocal data uφ T) :
    let uφ := w1pToBrokenH1 hmesh φ
    let c : {S // S ∈ mesh} → ℝ := fun T ↦ cellMeanValue T.1 (TauCeti.W1p.value (uφ.cell T))
    |∑ F ∈ Γ_N.attach,
        let T1 : {S // S ∈ mesh} :=
          ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann F.2)).1⟩
        ∫ x in simplexFace F.1.1 F.1.2,
          (data.gN x - ⟪data.cellK T1.1 (ubar.cellGrad T1 x),
            simplexOutwardNormal F.1.1 F.1.2⟫) *
            (uφ.facetTrace T1 F.1.2 x - c T1) ∂μHE[d - 1]| ≤
      Real.sqrt C_pt * Real.sqrt (eta0Sq data hmesh hpart p ubar) *
        Real.sqrt (brokenEnergyNormSq data hmesh uφ) := by
  classical
  intro uφ c
  have hsum_N_le := (eta0Sq_sum_bounds hd data hmesh hpart p ubar).2.2.1
  have hterm : ∀ F ∈ Γ_N.attach,
      (let T1 : {S // S ∈ mesh} :=
        ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann F.2)).1⟩
      |∫ x in simplexFace F.1.1 F.1.2,
        (data.gN x - ⟪data.cellK T1.1 (ubar.cellGrad T1 x),
          simplexOutwardNormal F.1.1 F.1.2⟫) *
          (uφ.facetTrace T1 F.1.2 x - c T1) ∂μHE[d - 1]|) ≤
      (let T1 : {S // S ∈ mesh} :=
        ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann F.2)).1⟩
      Real.sqrt (alpha3Cell data T1.1 ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
        (data.gN x - ⟪data.cellK T1.1 (ubar.cellGrad T1 x),
          simplexOutwardNormal F.1.1 F.1.2⟫) ^ 2 ∂μHE[d - 1]) *
      Real.sqrt ((alpha3Cell data T1.1)⁻¹ ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
        (uφ.facetTrace T1 F.1.2 x - c T1) ^ 2 ∂μHE[d - 1])) := fun F _ ↦ by
    let T1 : {S // S ∈ mesh} :=
      ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann F.2)).1⟩
    have : IsFiniteMeasure ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) :=
      ⟨by simp [euclideanHausdorffMeasure_simplexFace_lt_top F.1.1 F.1.2]⟩
    have hg1 : MemLp (fun x ↦ data.gN x - ⟪data.cellK T1.1 (ubar.cellGrad T1 x),
          simplexOutwardNormal F.1.1 F.1.2⟫) 2
        ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) :=
      (data.hgN F.1 F.2).sub (memLp_face_continuous
        (((data.cellK T1.1).continuous.comp (dg_grad_cont ubar T1)).inner continuous_const))
    have hg2 : MemLp (fun x ↦ uφ.facetTrace T1 F.1.2 x - c T1) 2
        ((μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1.1 F.1.2)) :=
      (uφ.memLp_facetTrace T1 F.1.2).sub (memLp_const _)
    have ha3 := alpha3Cell_pos data T1.2
    have hcs := abs_setIntegral_mul_le_sqrt' hg1.integrable_sq hg2.integrable_sq
      (hg1.integrable_mul hg2)
    refine hcs.trans_eq ?_
    dsimp only
    exact sqrt_mul_pair ha3
  have hcs_sum : (∑ F ∈ Γ_N.attach,
        let T1 : {S // S ∈ mesh} :=
          ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann F.2)).1⟩
        Real.sqrt (alpha3Cell data T1.1 ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
          (data.gN x - ⟪data.cellK T1.1 (ubar.cellGrad T1 x),
            simplexOutwardNormal F.1.1 F.1.2⟫) ^ 2 ∂μHE[d - 1]) *
        Real.sqrt ((alpha3Cell data T1.1)⁻¹ ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
          (uφ.facetTrace T1 F.1.2 x - c T1) ^ 2 ∂μHE[d - 1])) ≤
      Real.sqrt (∑ F ∈ Γ_N.attach,
        let T1 : {S // S ∈ mesh} :=
          ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann F.2)).1⟩
        alpha3Cell data T1.1 ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
          (data.gN x - ⟪data.cellK T1.1 (ubar.cellGrad T1 x),
            simplexOutwardNormal F.1.1 F.1.2⟫) ^ 2 ∂μHE[d - 1]) *
      Real.sqrt (∑ F ∈ Γ_N.attach,
        let T1 : {S // S ∈ mesh} :=
          ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann F.2)).1⟩
        (alpha3Cell data T1.1)⁻¹ ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
          (uφ.facetTrace T1 F.1.2 x - c T1) ^ 2 ∂μHE[d - 1]) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Γ_N.attach
      (fun F ↦ let T1 : {S // S ∈ mesh} :=
          ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann F.2)).1⟩
        Real.sqrt (alpha3Cell data T1.1 ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
          (data.gN x - ⟪data.cellK T1.1 (ubar.cellGrad T1 x),
            simplexOutwardNormal F.1.1 F.1.2⟫) ^ 2 ∂μHE[d - 1]))
      (fun F ↦ let T1 : {S // S ∈ mesh} :=
          ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann F.2)).1⟩
        Real.sqrt ((alpha3Cell data T1.1)⁻¹ ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
          (uφ.facetTrace T1 F.1.2 x - c T1) ^ 2 ∂μHE[d - 1]))
    simp_rw [Real.sq_sqrt (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))] at h
    exact (Real.le_sqrt_of_sq_le h).trans_eq (Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)) _)
  have hN_eq : (∑ F ∈ Γ_N.attach,
        let T1 : {S // S ∈ mesh} :=
          ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann F.2)).1⟩
        alpha3Cell data T1.1 ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
          (data.gN x - ⟪data.cellK T1.1 (ubar.cellGrad T1 x),
            simplexOutwardNormal F.1.1 F.1.2⟫) ^ 2 ∂μHE[d - 1]) =
      ∑ T ∈ mesh.attach, etaNCellSq data hmesh hpart p ubar T := by
    let gN : MeshSimplex[d] × Fin (d + 1) → ℝ := fun F ↦
      if hF : F.1 ∈ mesh then alpha3Cell data F.1 ^ 2 *
        ∫ x in simplexFace F.1 F.2, (data.gN x - ⟪data.cellK F.1 (ubar.cellGrad ⟨F.1, hF⟩ x),
          simplexOutwardNormal F.1 F.2⟫) ^ 2 ∂μHE[d - 1] else 0
    have hL : (∑ F ∈ Γ_N.attach,
          let T1 : {S // S ∈ mesh} :=
            ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann F.2)).1⟩
          alpha3Cell data T1.1 ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
            (data.gN x - ⟪data.cellK T1.1 (ubar.cellGrad T1 x),
              simplexOutwardNormal F.1.1 F.1.2⟫) ^ 2 ∂μHE[d - 1]) = ∑ F ∈ Γ_N, gN F := by
      rw [← Finset.sum_attach Γ_N gN]
      refine Finset.sum_congr rfl fun F _ ↦ ?_
      dsimp only [gN]
      split_ifs with hF
      · rfl
      · exact absurd (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann F.2)).1 hF
    rw [hL, ← sum_cellSubset_eq hpart.subset_neumann, ← Finset.sum_attach mesh]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [etaNCellSq_eq, Finset.mul_sum]
    change ∑ p ∈ cellNeumannFacets Γ_N T.1, gN p = _
    rw [← Finset.sum_attach (cellNeumannFacets Γ_N T.1)]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    have hFT : F.1.1 = T.1 := (mem_cellNeumannFacets_iff.mp F.2).2
    have hFm := (mem_boundaryMeshFacets_iff.mp
      (hpart.subset_neumann (mem_cellNeumannFacets_iff.mp F.2).1)).1
    dsimp only [gN]; rw [dite_eq_left hFm]; simp [hFT]
  have hw_N : ∑ F ∈ Γ_N.attach,
        (let T1 : {S // S ∈ mesh} :=
          ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann F.2)).1⟩
        (alpha3Cell data T1.1)⁻¹ ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
          (uφ.facetTrace T1 F.1.2 x - c T1) ^ 2 ∂μHE[d - 1]) ≤
      C_pt * brokenEnergyNormSq data hmesh uφ := by
    have hfib : (∑ F ∈ Γ_N.attach,
          let T1 : {S // S ∈ mesh} :=
            ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann F.2)).1⟩
          (alpha3Cell data T1.1)⁻¹ ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
            (uφ.facetTrace T1 F.1.2 x - c T1) ^ 2 ∂μHE[d - 1]) =
        ∑ T ∈ mesh.attach, ∑ F ∈ Γ_N.filter (fun q ↦ q.1 = T.1),
          (alpha3Cell data T.1)⁻¹ ^ 2 * ∫ x in simplexFace T.1 F.2,
            (uφ.facetTrace T F.2 x - c T) ^ 2 ∂μHE[d - 1] := by
      let gW : MeshSimplex[d] × Fin (d + 1) → ℝ := fun F ↦
        if hF : F.1 ∈ mesh then (alpha3Cell data F.1)⁻¹ ^ 2 * ∫ x in simplexFace F.1 F.2,
          (uφ.facetTrace ⟨F.1, hF⟩ F.2 x - c ⟨F.1, hF⟩) ^ 2 ∂μHE[d - 1] else 0
      have hL : (∑ F ∈ Γ_N.attach,
            let T1 : {S // S ∈ mesh} :=
              ⟨F.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann F.2)).1⟩
            (alpha3Cell data T1.1)⁻¹ ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
              (uφ.facetTrace T1 F.1.2 x - c T1) ^ 2 ∂μHE[d - 1]) = ∑ F ∈ Γ_N, gW F := by
        rw [← Finset.sum_attach Γ_N gW]
        refine Finset.sum_congr rfl fun F _ ↦ ?_
        dsimp only [gW]
        split_ifs with hF
        · rfl
        · exact absurd (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann F.2)).1 hF
      rw [hL, ← sum_cellSubset_eq hpart.subset_neumann, ← Finset.sum_attach mesh]
      refine Finset.sum_congr rfl fun T _ ↦ Finset.sum_congr (by ext q; simp) fun F hF ↦ ?_
      have hFT : F.1 = T.1 := (mem_cellNeumannFacets_iff.mp hF).2
      have hFm := (mem_boundaryMeshFacets_iff.mp
        (hpart.subset_neumann (mem_cellNeumannFacets_iff.mp hF).1)).1
      dsimp only [gW]; rw [dite_eq_left hFm]
      simp [hFT]
    rw [hfib]
    calc ∑ T ∈ mesh.attach, ∑ F ∈ Γ_N.filter (fun q ↦ q.1 = T.1),
            (alpha3Cell data T.1)⁻¹ ^ 2 * ∫ x in simplexFace T.1 F.2,
              (uφ.facetTrace T F.2 x - c T) ^ 2 ∂μHE[d - 1]
        ≤ ∑ T ∈ mesh.attach, ∑ i : Fin (d + 1), (alpha3Cell data T.1)⁻¹ ^ 2 *
            ∫ x in simplexFace T.1 i, (uφ.facetTrace T i x - c T) ^ 2 ∂μHE[d - 1] := by
          refine Finset.sum_le_sum fun T _ ↦ cellSubset_face_sum_le
            (fun i ↦ mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)) Γ_N T _
            fun F _ ↦ le_rfl
      _ = ∑ T ∈ mesh.attach, (alpha3Cell data T.1)⁻¹ ^ 2 * ∑ i : Fin (d + 1),
            ∫ x in simplexFace T.1 i, (uφ.facetTrace T i x - c T) ^ 2 ∂μHE[d - 1] := by
          refine Finset.sum_congr rfl fun T _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ T ∈ mesh.attach, C_pt * cellEnergyLocal data uφ T :=
          Finset.sum_le_sum fun T _ ↦ hpt T
      _ = C_pt * brokenEnergyNormSq data hmesh uφ := by
          rw [← Finset.mul_sum, cellEnergyLocal_sum_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans (hcs_sum.trans ?_))
  rw [hN_eq]
  calc _ ≤ Real.sqrt (eta0Sq data hmesh hpart p ubar) *
          Real.sqrt (C_pt * brokenEnergyNormSq data hmesh uφ) :=
        mul_le_mul (Real.sqrt_le_sqrt hsum_N_le) (Real.sqrt_le_sqrt hw_N)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt C_pt * Real.sqrt (eta0Sq data hmesh hpart p ubar) *
          Real.sqrt (brokenEnergyNormSq data hmesh uφ) := by
        rw [Real.sqrt_mul hCpt_pos.le]; ring

end DualTermBounds

end Papers.arxiv_2611_13588
