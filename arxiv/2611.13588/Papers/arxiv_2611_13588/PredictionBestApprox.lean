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

public import Papers.arxiv_2611_13588.PredictionBestApproxBroken

/-!
# Best Approximation of the Prediction Step

Proves Lemma `lemma_prediction_best_approximation` (Eqs. (4.27)–(4.28)):
for `γ₀ ≥ γ_min`, `2 ≤ d`, `1 ≤ p`, and every `v_h ∈ BrokenDGSpace hmesh p`,
`‖\bar u_h - v_h‖_{dG} ≤ C(μ, K) (‖u - v_h‖_{dG} + osc(f))`, and consequently
`‖u - \bar u_h‖_{dG} ≤ C(μ, K) (inf_{v_h} ‖u - v_h‖_{dG} + osc(f))`,
with `C(μ, K) = C * χ_K * √(χ_K + (μ / K_min) diam(Ω)^2)` strictly independent of `h` and `Q`,
under standard Lean axioms.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2611_13588

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open FiniteElement NumericalAnalysis.DiscontinuousGalerkin
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

private lemma prediction_step_v_h_bound {d p : ℕ} [NeZero d] (hd : 2 ≤ d) (hp : 1 ≤ p)
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (hface : IsFaceToFaceMesh mesh)
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (γ₀ c_coer C_sc C_wt C_r C_J C_N : ℝ)
    (hc_pos : 0 < c_coer) (hCsc_pos : 0 < C_sc) (hCwt_pos : 0 < C_wt)
    (hCr_pos : 0 < C_r) (hCJ_pos : 0 < C_J) (hCN_pos : 0 < C_N)
    (hcoer_bnd : ∀ w_h : BrokenDGSpace hmesh p,
      c_coer * dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h) ≤
        dgBilinear data hmesh hpart γ₀ p w_h w_h)
    (hsc : ∀ w_h : BrokenDGSpace hmesh p,
      let w₀ := oswaldDirichletAvg hmesh hface hp Γ_D (brokenDGCellPoly hmesh w_h) 0
      let w₀_b := w1pToBrokenH1 hmesh (scalarFEToW1p hmesh w₀)
      let z_h := w_h - BrokenDGSpace.conformingToBrokenDG hmesh p w₀
      brokenEnergyNormSq data hmesh w₀_b +
          dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p z_h) ≤
        C_sc * data.chiK hmesh *
          dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h) ∧
      (∑ T ∈ mesh.attach,
          (((alpha1Cell data T.1)⁻¹ ^ 2 *
              (∫ x in T.1.closedInterior, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2)) +
            (alpha3Cell data T.1)⁻¹ ^ 2 * ∑ i : Fin (d + 1),
              ∫ x in simplexFace T.1 i, (z_h.cellPoly T : Euc[d] → ℝ) x ^ 2 ∂μHE[d - 1])) ≤
        C_sc * data.chiK hmesh *
          dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h))
    (hwt : ∀ z_h : BrokenDGSpace hmesh p,
      (∑ F ∈ (orientedInteriorFacets hmesh).attach,
          (faceDiam F.1 / data.sigmaF hmesh F.1) *
            ∫ x in simplexFace F.1.1 F.1.2, dgAvgK' data hmesh F z_h x ^ 2 ∂μHE[d - 1]) +
        (∑ F ∈ Γ_D.attach,
          (faceDiam F.1 / data.sigmaF hmesh F.1) *
            ∫ x in simplexFace F.1.1 F.1.2,
              dgFluxD' data hmesh hpart F z_h x ^ 2 ∂μHE[d - 1]) ≤
      C_wt * ∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
        ⟪data.cellK T.1 (z_h.cellGrad T x), z_h.cellGrad T x⟫)
    {u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2} (hu : IsWeakSolution data hmesh hpart u)
    (hres : ∀ (v_h : BrokenDGSpace hmesh p) (T : {S // S ∈ mesh}),
      alpha1Cell data T.1 ^ 2 * ∫ x in T.1.closedInterior, cellResidual data v_h T x ^ 2 ≤
        C_r * (data.kMaxCell T.1 / data.kMinCell T.1) *
            cellEnergyNormSq data hmesh T
              (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) +
          C_r * dataOscCellSq data hmesh p T)
    (hJ : ∀ (v_h : BrokenDGSpace hmesh p) (T : {S // S ∈ mesh}),
      etaJCellSq data hmesh p v_h T ≤
        C_J * data.chiK hmesh *
          (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
          ∑ T' ∈ cellFacePatch hmesh T,
            (cellEnergyNormSq data hmesh T'
                (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) +
              dataOscCellSq data hmesh p T'))
    (hN : ∀ (v_h : BrokenDGSpace hmesh p) (T : {S // S ∈ mesh}),
      etaNCellSq data hmesh hpart p v_h T ≤
        C_N * data.chiK hmesh *
          (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
          (cellEnergyNormSq data hmesh T
              (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) +
            dataOscCellSq data hmesh p T))
    {ubar : BrokenDGSpace hmesh p} (hubar : IsPredictionSol data hmesh hpart γ₀ p ubar)
    (v_h : BrokenDGSpace hmesh p) :
    let K0 : ℝ := ((1 + 2 * Real.sqrt C_wt) * Real.sqrt C_sc +
      (Real.sqrt (C_r * C_sc) + 2 * Real.sqrt (2 * ((d : ℝ) + 2) * C_J * C_sc) +
        Real.sqrt (C_N * C_sc) + 2 * (Real.sqrt C_wt + |γ₀|) * Real.sqrt C_sc)) / c_coer
    dgEnergyNorm data hmesh Γ_D
        (brokenDGToBrokenH1 hmesh p ubar - brokenDGToBrokenH1 hmesh p v_h) ≤
      K0 * data.chiK hmesh *
        Real.sqrt (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
        (dgEnergyNorm data hmesh Γ_D
            (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) +
          Real.sqrt (dataOscSq data hmesh p)) := by
  intro K0
  have hK0_nn : 0 ≤ K0 := by dsimp only [K0]; positivity
  let w_h := ubar - v_h
  let w₀ := oswaldDirichletAvg hmesh hface hp Γ_D (brokenDGCellPoly hmesh w_h) 0
  let w₀_dg := BrokenDGSpace.conformingToBrokenDG hmesh p w₀
  let w₀_b := w1pToBrokenH1 hmesh (scalarFEToW1p hmesh w₀)
  let z_h := w_h - w₀_dg
  let err := w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h
  let χ := data.chiK hmesh
  let M := data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2
  let W := dgEnergyNorm data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h)
  have hchi_ge1 : 1 ≤ χ := data.one_le_chiK hmesh
  have hchi_nn : 0 ≤ χ := zero_le_one.trans hchi_ge1
  have hM_ge1 : 1 ≤ M := hchi_ge1.trans (le_add_of_nonneg_right
    (mul_nonneg (div_nonneg data.hμ.le (data.kMin_pos hmesh).le) (sq_nonneg _)))
  have hM_ge : 1 ≤ Real.sqrt M := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hM_ge1
  have hW_eq : dgEnergyNorm data hmesh Γ_D
      (brokenDGToBrokenH1 hmesh p ubar - brokenDGToBrokenH1 hmesh p v_h) = W := by
    dsimp only [W, w_h]; rw [map_sub]
  rw [hW_eq]
  rcases eq_or_lt_of_le (dgEnergyNorm_nonneg data hmesh (brokenDGToBrokenH1 hmesh p w_h))
      with hW0 | hW_pos
  · dsimp only [W] at hW0 ⊢; rw [← hW0]
    exact mul_nonneg (mul_nonneg (mul_nonneg hK0_nn hchi_nn) (Real.sqrt_nonneg _))
      (add_nonneg (dgEnergyNorm_nonneg _ _ _) (Real.sqrt_nonneg _))
  have hw₀_dir : ∀ b ∈ Γ_D, EqOn (w₀ : Euc[d] → ℝ) 0 (simplexFace b.1 b.2) := fun b hb ↦
    oswaldDirichletAvg_eqOn_dirichlet hmesh hface hp hpart.subset_dirichlet
      (brokenDGCellPoly hmesh w_h) (fun b' _ ↦ ⟨0, Submodule.zero_mem _, fun _ _ ↦ rfl⟩) b hb
  obtain ⟨hsc1, hsc3⟩ := hsc w_h
  have hcoer_wh : c_coer * W ^ 2 ≤ dgBilinear data hmesh hpart γ₀ p w_h w_h := by
    have hc := hcoer_bnd w_h
    rwa [← dgEnergyNorm_sq data hmesh hpart] at hc
  have hgal : dgBilinear data hmesh hpart γ₀ p w_h w_h =
      (dgLinearForm data hmesh hpart γ₀ p w₀_dg - dgBilinear data hmesh hpart γ₀ p v_h w₀_dg) +
      (dgLinearForm data hmesh hpart γ₀ p z_h - dgBilinear data hmesh hpart γ₀ p v_h z_h) := by
    have hw_split : w_h = w₀_dg + z_h := by dsimp only [z_h]; abel
    have h1 : dgBilinear data hmesh hpart γ₀ p w_h w_h =
        dgLinearForm data hmesh hpart γ₀ p w_h - dgBilinear data hmesh hpart γ₀ p v_h w_h := by
      dsimp only [w_h]
      rw [map_sub (dgBilinear data hmesh hpart γ₀ p) ubar v_h, LinearMap.sub_apply, hubar w_h]
    rw [h1]
    conv_lhs => rw [hw_split]
    rw [map_add, map_add]; ring
  have h_w₀ : |dgLinearForm data hmesh hpart γ₀ p w₀_dg -
        dgBilinear data hmesh hpart γ₀ p v_h w₀_dg| ≤
      (1 + 2 * Real.sqrt C_wt) * Real.sqrt C_sc * χ * Real.sqrt M *
        (dgEnergyNorm data hmesh Γ_D err + Real.sqrt (dataOscSq data hmesh p)) * W := by
    have hbw0 := abs_dgLinearForm_sub_dgBilinear_conforming_le hd data hmesh hpart γ₀ hCwt_pos
      hwt hu v_h w₀ hw₀_dir
    have hbr_le : brokenEnergyNormSq data hmesh w₀_b ≤ C_sc * χ * W ^ 2 := by
      have hbr1 : brokenEnergyNormSq data hmesh w₀_b ≤
          brokenEnergyNormSq data hmesh w₀_b +
            dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p z_h) :=
        le_add_of_nonneg_right (dgEnergyNormSq_nonneg data hmesh hpart _)
      refine hbr1.trans (hsc1.trans_eq ?_)
      dsimp only [W]
      rw [← dgEnergyNorm_sq data hmesh hpart]
    have hchi_le : Real.sqrt χ ≤ χ :=
      (Real.sqrt_le_sqrt (le_mul_of_one_le_left hchi_nn hchi_ge1)).trans_eq
        (Real.sqrt_mul_self hchi_nn)
    refine hbw0.trans ?_
    have hsq_br : Real.sqrt (brokenEnergyNormSq data hmesh w₀_b) ≤
        Real.sqrt C_sc * Real.sqrt χ * W := by
      refine (Real.sqrt_le_sqrt hbr_le).trans_eq ?_
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hW_pos.le]
    have hdgn := dgEnergyNorm_nonneg data hmesh err
    have hosc := Real.sqrt_nonneg (dataOscSq data hmesh p)
    calc (1 + 2 * Real.sqrt C_wt) * dgEnergyNorm data hmesh Γ_D err *
          Real.sqrt (brokenEnergyNormSq data hmesh w₀_b)
        ≤ (1 + 2 * Real.sqrt C_wt) * dgEnergyNorm data hmesh Γ_D err *
            (Real.sqrt C_sc * Real.sqrt χ * W) :=
          mul_le_mul_of_nonneg_left hsq_br (mul_nonneg (by positivity) hdgn)
      _ = (1 + 2 * Real.sqrt C_wt) * Real.sqrt C_sc * Real.sqrt χ * 1 *
            dgEnergyNorm data hmesh Γ_D err * W := by ring
      _ ≤ (1 + 2 * Real.sqrt C_wt) * Real.sqrt C_sc * χ * Real.sqrt M *
            (dgEnergyNorm data hmesh Γ_D err + Real.sqrt (dataOscSq data hmesh p)) * W := by
          have h1 : (1 + 2 * Real.sqrt C_wt) * Real.sqrt C_sc * Real.sqrt χ * 1 ≤
              (1 + 2 * Real.sqrt C_wt) * Real.sqrt C_sc * χ * Real.sqrt M :=
            mul_le_mul (mul_le_mul_of_nonneg_left hchi_le (by positivity)) hM_ge zero_le_one
              (by positivity)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul h1 (le_add_of_nonneg_right hosc) hdgn (by positivity)) hW_pos.le
  have h_zh : |dgLinearForm data hmesh hpart γ₀ p z_h -
        dgBilinear data hmesh hpart γ₀ p v_h z_h| ≤
      (Real.sqrt (C_r * C_sc) + 2 * Real.sqrt (2 * ((d : ℝ) + 2) * C_J * C_sc) +
          Real.sqrt (C_N * C_sc) + 2 * (Real.sqrt C_wt + |γ₀|) * Real.sqrt C_sc) *
        χ * Real.sqrt M *
        (dgEnergyNorm data hmesh Γ_D err + Real.sqrt (dataOscSq data hmesh p)) * W := by
    have hz_dg : dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p z_h) ≤
        C_sc * χ * dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p w_h) :=
      (le_add_of_nonneg_left (by
        rw [brokenEnergyNormSq_def'', brokenContBilinear_def'']; exact
        Finset.sum_nonneg fun T _ ↦ integral_nonneg fun _ ↦ add_nonneg
          (mul_nonneg data.hμ.le (mul_self_nonneg _)) ((mul_nonneg (data.hkMin_pos T.1 T.2).le
            (sq_nonneg _)).trans (data.hk_bounds T.1 T.2 _).1))).trans hsc1
    have hbr := abs_dgLinearForm_sub_dgBilinear_broken_le hd data hmesh hpart γ₀
      hCr_pos hCJ_pos hCN_pos hCwt_pos hCsc_pos hu v_h z_h
      (hres v_h) (hJ v_h) (hN v_h) (hwt z_h) w_h hz_dg (by dsimp only [z_h]; exact hsc3)
    have hsq_sum : Real.sqrt (dgEnergyNormSq data hmesh Γ_D err + dataOscSq data hmesh p) ≤
        dgEnergyNorm data hmesh Γ_D err + Real.sqrt (dataOscSq data hmesh p) := by
      have hdgn := dgEnergyNorm_nonneg data hmesh err
      have hosc := Real.sqrt_nonneg (dataOscSq data hmesh p)
      refine Real.sqrt_le_iff.mpr ⟨add_nonneg hdgn hosc, ?_⟩
      have hosc_nn : 0 ≤ dataOscSq data hmesh p := by
        rw [dataOscSq_eq]; exact Finset.sum_nonneg fun T _ ↦ dataOscCellSq_nonneg data hmesh p T
      have hsq1 : dgEnergyNorm data hmesh Γ_D err ^ 2 = dgEnergyNormSq data hmesh Γ_D err :=
        dgEnergyNorm_sq data hmesh hpart err
      have hsq2 : Real.sqrt (dataOscSq data hmesh p) ^ 2 = dataOscSq data hmesh p :=
        Real.sq_sqrt hosc_nn
      calc dgEnergyNormSq data hmesh Γ_D err + dataOscSq data hmesh p
          = dgEnergyNorm data hmesh Γ_D err ^ 2 + Real.sqrt (dataOscSq data hmesh p) ^ 2 := by
              rw [hsq1, hsq2]
        _ ≤ dgEnergyNorm data hmesh Γ_D err ^ 2 + Real.sqrt (dataOscSq data hmesh p) ^ 2 +
              2 * dgEnergyNorm data hmesh Γ_D err * Real.sqrt (dataOscSq data hmesh p) :=
            le_add_of_nonneg_right (by positivity)
        _ = (dgEnergyNorm data hmesh Γ_D err + Real.sqrt (dataOscSq data hmesh p)) ^ 2 := by ring
    refine hbr.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq_sum (by positivity)) hW_pos.le)
  have htotal : c_coer * W ^ 2 ≤ K0 * c_coer * χ * Real.sqrt M *
      (dgEnergyNorm data hmesh Γ_D err + Real.sqrt (dataOscSq data hmesh p)) * W := by
    have hK0_mul : K0 * c_coer = (1 + 2 * Real.sqrt C_wt) * Real.sqrt C_sc +
        (Real.sqrt (C_r * C_sc) + 2 * Real.sqrt (2 * ((d : ℝ) + 2) * C_J * C_sc) +
          Real.sqrt (C_N * C_sc) + 2 * (Real.sqrt C_wt + |γ₀|) * Real.sqrt C_sc) := by
      dsimp only [K0]; field_simp [hc_pos.ne']
    calc c_coer * W ^ 2 ≤ dgBilinear data hmesh hpart γ₀ p w_h w_h := hcoer_wh
      _ ≤ |dgBilinear data hmesh hpart γ₀ p w_h w_h| := le_abs_self _
      _ ≤ |dgLinearForm data hmesh hpart γ₀ p w₀_dg -
            dgBilinear data hmesh hpart γ₀ p v_h w₀_dg| +
            |dgLinearForm data hmesh hpart γ₀ p z_h - dgBilinear data hmesh hpart γ₀ p v_h z_h| :=
          hgal ▸ abs_add_le _ _
      _ ≤ _ := by
          refine (add_le_add h_w₀ h_zh).trans_eq ?_
          rw [hK0_mul]; ring
  have hdiv : c_coer * W ≤ K0 * c_coer * χ * Real.sqrt M *
      (dgEnergyNorm data hmesh Γ_D err + Real.sqrt (dataOscSq data hmesh p)) :=
    le_of_mul_le_mul_right ((by ring : (c_coer * W) * W = c_coer * W ^ 2).symm ▸ htotal) hW_pos
  exact le_of_mul_le_mul_left (hdiv.trans_eq (by ring)) hc_pos

/-- **Best approximation of the prediction step** (`lemma_prediction_best_approximation`,
Eqs. (4.27)–(4.28)): for `2 ≤ d`, `1 ≤ p`, `γ₀ ≥ γ_min`, piecewise polynomial `g_D`, `g_N`,
and every `v_h ∈ BrokenDGSpace hmesh p`,
`‖\bar{u}_h - v_h‖_{dG} ≤ C * χ_K * √(χ_K + (μ / K_{min}) diam(Ω)^2) * (‖u - v_h‖_{dG} + osc(f))`,
and consequently
`‖u - \bar{u}_h‖_{dG} ≤ C * χ_K * √(χ_K + (μ / K_{min}) diam(Ω)^2) *
(inf_{v_h} ‖u - v_h‖_{dG} + osc(f))`,
with `C > 0` depending only on `(d, p, σ, γ₀)`, strictly independent of `h` and `Q`. -/
theorem lemma_prediction_best_approximation (d p : ℕ) [NeZero d] (hd : 2 ≤ d) (hp : 1 ≤ p)
    (σ : ℝ) :
    ∃ γ_min > (0 : ℝ), ∀ γ₀ ≥ γ_min, ∃ C > (0 : ℝ),
      ∀ {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {Q : ℝ}
        (hmesh : IsConformingMesh Ω mesh σ Q), IsFaceToFaceMesh mesh →
        {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))} →
        (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N) →
        (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) →
        (∀ T ∈ mesh, ∀ α : MvPolynomial.PrincipalLattice d p,
          IsFacetConnectedAt Ω mesh (T.principalNode α)) →
        (∀ b ∈ Γ_D,
          ∃ r ∈ Module.polyFunSubmodule Euc[d] p, EqOn data.gD r (simplexFace b.1 b.2)) →
        (∀ b ∈ Γ_N,
          ∃ r ∈ Module.polyFunSubmodule Euc[d] p, EqOn data.gN r (simplexFace b.1 b.2)) →
        {u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2} → IsWeakSolution data hmesh hpart u →
        {ubar : BrokenDGSpace hmesh p} → IsPredictionSol data hmesh hpart γ₀ p ubar →
        (∀ v_h : BrokenDGSpace hmesh p,
          dgEnergyNorm data hmesh Γ_D
              (brokenDGToBrokenH1 hmesh p ubar - brokenDGToBrokenH1 hmesh p v_h) ≤
            C * data.chiK hmesh *
              Real.sqrt (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
              (dgEnergyNorm data hmesh Γ_D
                  (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) +
                Real.sqrt (dataOscSq data hmesh p))) ∧
        dgEnergyNorm data hmesh Γ_D
            (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar) ≤
          C * data.chiK hmesh *
            Real.sqrt (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
            ((⨅ v_h : BrokenDGSpace hmesh p,
                dgEnergyNorm data hmesh Γ_D
                  (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h)) +
              Real.sqrt (dataOscSq data hmesh p)) := by
  obtain ⟨γ_min, hγ_pos, c_coer, hc_pos, hcoer⟩ :=
    exists_dgBilinear_coercive_bounded d p hd σ
  obtain ⟨C_sc, hCsc_pos, hsc⟩ := exists_oswald_dg_scaled_bounds d p hd hp σ
  obtain ⟨C_wt, hCwt_pos, hwt⟩ := exists_weighted_flux_trace_discrete d p hd σ
  obtain ⟨C_r, hCr_pos, hres⟩ := alpha1_cellResidual_sq_le d p σ
  obtain ⟨C_J, hCJ_pos, hJ⟩ := etaJCellSq_efficiency_arbitrary d p hd σ
  obtain ⟨C_N, hCN_pos, hN⟩ := etaNCellSq_efficiency_arbitrary d p hd σ
  refine ⟨γ_min, hγ_pos, fun γ₀ hγ₀ ↦ ?_⟩
  obtain ⟨_, _, hcoer_bnd⟩ := hcoer γ₀ hγ₀
  let K0 : ℝ := ((1 + 2 * Real.sqrt C_wt) * Real.sqrt C_sc +
    (Real.sqrt (C_r * C_sc) + 2 * Real.sqrt (2 * ((d : ℝ) + 2) * C_J * C_sc) +
      Real.sqrt (C_N * C_sc) + 2 * (Real.sqrt C_wt + |γ₀|) * Real.sqrt C_sc)) / c_coer
  have hK0_nn : 0 ≤ K0 := by dsimp only [K0]; positivity
  let C : ℝ := 1 + K0
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right hK0_nn), ?_⟩
  intro Ω mesh Q hmesh hface Γ_D Γ_N hpart data hconn hgD hgN u hu ubar hubar
  have h427 : ∀ v_h : BrokenDGSpace hmesh p,
      dgEnergyNorm data hmesh Γ_D
          (brokenDGToBrokenH1 hmesh p ubar - brokenDGToBrokenH1 hmesh p v_h) ≤
        K0 * data.chiK hmesh *
          Real.sqrt (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
          (dgEnergyNorm data hmesh Γ_D
              (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) +
            Real.sqrt (dataOscSq data hmesh p)) := fun v_h ↦
    prediction_step_v_h_bound hd hp hmesh hface hpart data γ₀ c_coer C_sc C_wt C_r
      C_J C_N hc_pos hCsc_pos hCwt_pos hCr_pos hCJ_pos hCN_pos (hcoer_bnd hmesh hpart data).1
      (fun w_h ↦ let ⟨h1, _, h3⟩ := hsc hmesh hface hpart data w_h hconn; ⟨h1, h3⟩)
      (hwt hmesh hpart data) hu (fun v_h T ↦ hres hmesh hpart data hu v_h T)
      (fun v_h T ↦ hJ hmesh hface hpart data hu v_h T)
      (fun v_h T ↦ hN hmesh hface hpart data hgN hu v_h T) hubar v_h
  have h427' : ∀ v_h : BrokenDGSpace hmesh p,
      dgEnergyNorm data hmesh Γ_D
          (brokenDGToBrokenH1 hmesh p ubar - brokenDGToBrokenH1 hmesh p v_h) ≤
        C * data.chiK hmesh *
          Real.sqrt (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
          (dgEnergyNorm data hmesh Γ_D
              (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) +
            Real.sqrt (dataOscSq data hmesh p)) := fun v_h ↦ by
    refine (h427 v_h).trans ?_
    have hC_ge : K0 ≤ C := le_add_of_nonneg_left zero_le_one
    have hchi_nn : 0 ≤ data.chiK hmesh := zero_le_one.trans (data.one_le_chiK hmesh)
    have hsum_nn : 0 ≤ dgEnergyNorm data hmesh Γ_D
          (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) +
        Real.sqrt (dataOscSq data hmesh p) :=
      add_nonneg (dgEnergyNorm_nonneg data hmesh _) (Real.sqrt_nonneg _)
    gcongr
  refine ⟨h427', ?_⟩
  have hchi_ge1 : 1 ≤ data.chiK hmesh := data.one_le_chiK hmesh
  have hM_ge1 : 1 ≤ data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2 :=
    hchi_ge1.trans (le_add_of_nonneg_right (mul_nonneg (div_nonneg data.hμ.le
      (data.kMin_pos hmesh).le) (sq_nonneg _)))
  have hM_ge :
      1 ≤ Real.sqrt (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hM_ge1
  have hpt : ∀ v_h : BrokenDGSpace hmesh p,
      dgEnergyNorm data hmesh Γ_D (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar) ≤
        C * data.chiK hmesh *
          Real.sqrt (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
          (dgEnergyNorm data hmesh Γ_D
              (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) +
            Real.sqrt (dataOscSq data hmesh p)) := fun v_h ↦ by
    have htri := dgEnergyNorm_sub_le data hmesh hpart (w1pToBrokenH1 hmesh u)
      (brokenDGToBrokenH1 hmesh p v_h) (brokenDGToBrokenH1 hmesh p ubar)
    rw [dgEnergyNorm_sub_comm data hmesh (brokenDGToBrokenH1 hmesh p v_h)] at htri
    have h1_le : 1 ≤ 1 * data.chiK hmesh *
        Real.sqrt (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) := by
      rw [one_mul]; exact one_le_mul_of_one_le_of_one_le hchi_ge1 hM_ge
    have hdgn := dgEnergyNorm_nonneg data hmesh
      (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h)
    have hosc := Real.sqrt_nonneg (dataOscSq data hmesh p)
    calc dgEnergyNorm data hmesh Γ_D (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar)
        ≤ dgEnergyNorm data hmesh Γ_D (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) +
            dgEnergyNorm data hmesh Γ_D
              (brokenDGToBrokenH1 hmesh p ubar - brokenDGToBrokenH1 hmesh p v_h) := htri
      _ ≤ 1 * data.chiK hmesh *
              Real.sqrt (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
              (dgEnergyNorm data hmesh Γ_D
                  (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) +
                Real.sqrt (dataOscSq data hmesh p)) +
            K0 * data.chiK hmesh *
              Real.sqrt (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
              (dgEnergyNorm data hmesh Γ_D
                  (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) +
                Real.sqrt (dataOscSq data hmesh p)) := by
          refine add_le_add ?_ (h427 v_h)
          calc _ ≤ 1 * (dgEnergyNorm data hmesh Γ_D
                (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) +
              Real.sqrt (dataOscSq data hmesh p)) := by
                rw [one_mul]; exact le_add_of_nonneg_right hosc
            _ ≤ _ := mul_le_mul_of_nonneg_right h1_le (add_nonneg hdgn hosc)
      _ = _ := by dsimp only [C]; ring
  have hfactor_pos : 0 < C * data.chiK hmesh *
      Real.sqrt (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) := by
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right hK0_nn)
    have hchi_pos : 0 < data.chiK hmesh := lt_of_lt_of_le zero_lt_one hchi_ge1
    have hM_pos :
        0 < Real.sqrt (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) :=
      lt_of_lt_of_le zero_lt_one hM_ge
    exact mul_pos (mul_pos hC_pos hchi_pos) hM_pos
  have hinf_le : dgEnergyNorm data hmesh Γ_D
        (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar) /
      (C * data.chiK hmesh *
        Real.sqrt (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2)) -
      Real.sqrt (dataOscSq data hmesh p) ≤
      ⨅ v_h : BrokenDGSpace hmesh p,
        dgEnergyNorm data hmesh Γ_D (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) := by
    refine le_ciInf fun v_h ↦ sub_le_iff_le_add.mpr ?_
    exact (div_le_iff₀ hfactor_pos).mpr ((hpt v_h).trans_eq (by ring))
  have hmul := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp hinf_le) hfactor_pos.le
  rwa [mul_div_cancel₀ _ hfactor_pos.ne'] at hmul

end Papers.arxiv_2611_13588
