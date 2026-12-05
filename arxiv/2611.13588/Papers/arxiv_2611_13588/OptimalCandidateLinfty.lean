module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Shen, Zuodong Wang, "Two nodally
   bound-preserving and mass-conservative discontinuous Galerkin methods for reaction-diffusion
   problems", arXiv:2611.13588 (v1), https://arxiv.org/abs/2611.13588v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialSobolevEstimate
public import TauCeti.Analysis.Sobolev.Wkp.Classical

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Sobolev.Wkp.Mollification
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Simplicial $L^2$-Projection $W^{p+1,\infty}$ Approximation Estimate

Establishes the optimal $W^{p+1,\infty}(T)$ polynomial approximation estimate for the simplicial
$L^2$ projection `simplexL2Proj T p v` when $v \in C(T) \cap W^{p+1,\infty}(\mathring{T})$, by
interior mollification on a slightly contracted simplex via `TauCeti.Wkp.smoothField` and the
smooth Taylor-remainder estimate `exists_supNormOn_sub_simplexL2Proj_le_iteratedFDeriv`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2611_13588

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open FiniteElement
open scoped ContDiff Convolution ENNReal Gradient RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

private lemma iteratedGradientChain_smoothField_eq {d : ℕ} [NeZero d]
    {Ω : Opens Euc[d]} (phi : ContDiffBump (0 : Euc[d])) :
    ∀ (k : ℕ) (uk : TauCeti.Wkp volume Ω ⊤ (k + 1)) {y₀ : Euc[d]},
      (∀ᶠ y in 𝓝 y₀, Metric.closedBall y phi.rOut ⊆ (Ω : Set Euc[d])) →
      TauCeti.iteratedGradientChain
          (TauCeti.Wkp.smoothField phi (TauCeti.Wkp.value (k + 1) uk)) k y₀ =
        TauCeti.Wkp.smoothField phi (TauCeti.Wkp.iteratedGradient k uk) y₀
  | 0, uk, y₀, hy₀ => by
    rw [TauCeti.iteratedGradientChain_zero]
    exact TauCeti.Wkp.gradient_smoothField uk phi y₀ hy₀.self_of_nhds
  | k + 1, uk, y₀, hy₀ => by
    rw [TauCeti.iteratedGradientChain_succ]
    have hev : TauCeti.iteratedGradientChain
          (TauCeti.Wkp.smoothField phi (TauCeti.Wkp.value (k + 2) uk)) k =ᶠ[𝓝 y₀]
        TauCeti.Wkp.smoothField phi
          (TauCeti.Wkp.iteratedGradient k (TauCeti.Wkp.lowerOrder (k + 1) uk)) := by
      filter_upwards [eventually_eventually_nhds.mpr hy₀] with y hy
      rw [TauCeti.Wkp.value_succ]
      exact iteratedGradientChain_smoothField_eq phi k (TauCeti.Wkp.lowerOrder (k + 1) uk) hy
    rw [hev.fderiv_eq]
    exact TauCeti.Wkp.fderiv_smoothField k uk phi y₀ hy₀.self_of_nhds

private lemma norm_smoothField_le_norm_top {d : ℕ} {Ω : Opens Euc[d]}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (phi : ContDiffBump (0 : Euc[d])) (f : Lp F ⊤ (volume.restrict (Ω : Set Euc[d])))
    (y : Euc[d]) :
    ‖TauCeti.Wkp.smoothField phi f y‖ ≤ ‖f‖ := by
  have hmem := (memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).2
    (Lp.memLp f)
  have hconv : ConvolutionExistsAt (phi.normed volume)
      ((Ω : Set Euc[d]).indicator (f : Euc[d] → F)) y
      (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    (phi.hasCompactSupport_normed (μ := volume)).convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ) phi.continuous_normed
      (hmem.locallyIntegrable Fact.out) y
  have hae_ind : ∀ᵐ z ∂volume,
      ‖(Ω : Set Euc[d]).indicator (f : Euc[d] → F) z‖ ≤ ‖f‖ := by
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).mp
      (MeasureTheory.Lp.ae_norm_le_norm_top f)] with z hz
    by_cases hzΩ : z ∈ (Ω : Set Euc[d])
    · simpa [Set.indicator_of_mem hzΩ] using hz hzΩ
    · simp [Set.indicator_of_notMem hzΩ, norm_nonneg]
  have hae_sub : ∀ᵐ t ∂volume,
      ‖(Ω : Set Euc[d]).indicator (f : Euc[d] → F) (y - t)‖ ≤ ‖f‖ :=
    (Measure.measurePreserving_sub_left volume y).quasiMeasurePreserving.ae hae_ind
  have hint_rhs : Integrable (fun t ↦ phi.normed volume t * ‖f‖) volume :=
    (phi.continuous_normed.integrable_of_hasCompactSupport
      (phi.hasCompactSupport_normed (μ := volume))).mul_const ‖f‖
  have hle_int : ∫ t, ‖(ContinuousLinearMap.lsmul ℝ ℝ) (phi.normed volume t)
      ((Ω : Set Euc[d]).indicator (f : Euc[d] → F) (y - t))‖ ≤
      ∫ t, phi.normed volume t * ‖f‖ := by
    refine integral_mono_ae hconv.norm hint_rhs ?_
    filter_upwards [hae_sub] with t ht
    rw [ContinuousLinearMap.lsmul_apply, norm_smul, Real.norm_of_nonneg (phi.nonneg_normed t)]
    exact mul_le_mul_of_nonneg_left ht (phi.nonneg_normed t)
  rw [TauCeti.Wkp.smoothField_def, convolution_def]
  calc ‖∫ t, (ContinuousLinearMap.lsmul ℝ ℝ) (phi.normed volume t)
          ((Ω : Set Euc[d]).indicator (f : Euc[d] → F) (y - t))‖
      ≤ ∫ t, ‖(ContinuousLinearMap.lsmul ℝ ℝ) (phi.normed volume t)
          ((Ω : Set Euc[d]).indicator (f : Euc[d] → F) (y - t))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t, phi.normed volume t * ‖f‖ := hle_int
    _ = (∫ t, phi.normed volume t) * ‖f‖ := integral_mul_const ‖f‖ _
    _ = ‖f‖ := by rw [phi.integral_normed, one_mul]

private lemma simplexL2Proj_sub_wkp {d : ℕ} [NeZero d] (T : MeshSimplex[d]) (p : ℕ)
    {v w : Euc[d] → ℝ} (hv : IntegrableOn v T.closedInterior volume)
    (hw : IntegrableOn w T.closedInterior volume) :
    simplexL2Proj T p v - simplexL2Proj T p w = simplexL2Proj T p (fun y ↦ v y - w y) := by
  have hcomp : IsCompact T.closedInterior := isCompact_closedInterior T
  refine simplexL2Proj_eq_of_var T p (hv.sub hw) fun z ↦ ?_
  have hz_cont : Continuous z.1 :=
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule z.2).1.continuous
  obtain ⟨Mz, hMz⟩ := hcomp.exists_bound_of_continuousOn hz_cont.continuousOn
  have hmul_int : ∀ {f : Euc[d] → ℝ}, IntegrableOn f T.closedInterior volume →
      IntegrableOn (fun y ↦ f y * z.1 y) T.closedInterior volume := fun {f} hf ↦ by
    have hmul : IntegrableOn (fun y ↦ z.1 y * f y) T.closedInterior volume :=
      hf.bdd_mul (hz_cont.continuousOn.aestronglyMeasurable
        (isClosed_closedInterior T).measurableSet) (ae_restrict_of_forall_mem
        (isClosed_closedInterior T).measurableSet fun y hy ↦ by
          simpa [Real.norm_eq_abs] using hMz y hy)
    exact hmul.congr_fun (fun y _ ↦ mul_comm _ _) (isClosed_closedInterior T).measurableSet
  have hπ_int : ∀ g : Euc[d] → ℝ,
      IntegrableOn (fun y ↦ (simplexL2Proj T p g).1 y * z.1 y) T.closedInterior volume :=
    fun g ↦ ((differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      (simplexL2Proj T p g).2).1.continuous.mul hz_cont).continuousOn.integrableOn_compact hcomp
  have hl : (fun y ↦ (simplexL2Proj T p v - simplexL2Proj T p w).1 y * z.1 y) =
      fun y ↦ (simplexL2Proj T p v).1 y * z.1 y - (simplexL2Proj T p w).1 y * z.1 y := by
    ext y; simp [sub_mul]
  have hr : (fun y ↦ (v y - w y) * z.1 y) = fun y ↦ v y * z.1 y - w y * z.1 y := by
    ext y; simp [sub_mul]
  change ∫ y in T.closedInterior, (simplexL2Proj T p v - simplexL2Proj T p w).1 y * z.1 y =
    ∫ y in T.closedInterior, (v y - w y) * z.1 y
  rw [hl, hr, integral_sub (hπ_int v) (hπ_int w), integral_sub (hmul_int hv) (hmul_int hw),
    setIntegral_simplexL2Proj_mul T p hv z, setIntegral_simplexL2Proj_mul T p hw z]

/-- **Optimal $W^{p+1,\infty}(T)$ approximation by `simplexL2Proj`** for functions in
`C(T) ∩ W^{p+1,\infty}(\mathring{T})`, with a constant depending only on `d` and `p`. -/
theorem exists_supNormOn_sub_simplexL2Proj_wkp_infty {d : ℕ} [NeZero d] (p : ℕ) :
    ∃ C > 0, ∀ (T : MeshSimplex[d]) {v : Euc[d] → ℝ},
      ContinuousOn v T.closedInterior →
      ∀ (u : TauCeti.Wkp volume (simplexOpens T) ⊤ (p + 1)),
        (TauCeti.Wkp.value (p + 1) u : Euc[d] → ℝ)
          =ᵐ[volume.restrict (simplexOpens T)] v →
        supNormOn T.closedInterior (fun x ↦ v x - (simplexL2Proj T p v).1 x) ≤
          C * (Metric.diam T.closedInterior) ^ (p + 1) *
            ‖TauCeti.Wkp.iteratedGradient p u‖ := by
  obtain ⟨C_proj, hCproj_pos, hproj⟩ := exists_supNormOn_simplexL2Proj_le (d := d) p
  obtain ⟨C₂, hC₂_pos, happrox⟩ :=
    exists_supNormOn_sub_simplexL2Proj_le_iteratedFDeriv (d := d) p
  refine ⟨C₂, hC₂_pos, fun T {v} hv_cont u hu_ae ↦ ?_⟩
  have hcomp : IsCompact T.closedInterior := isCompact_closedInterior T
  have hne : T.closedInterior.Nonempty := (nonempty_simplexOpens T).mono (by
    rw [coe_simplexOpens]; exact interior_subset)
  have hconv : Convex ℝ T.closedInterior :=
    (closedInterior_eq_closedPolyhedron T).symm ▸ TauCeti.convex_closedPolyhedron _ _
  have hud : UniqueDiffOn ℝ T.closedInterior :=
    uniqueDiffOn_convex hconv (by rw [← coe_simplexOpens]; exact nonempty_simplexOpens T)
  have hv_uc : UniformContinuousOn v T.closedInterior :=
    hcomp.uniformContinuousOn_of_continuous hv_cont
  have hv_int : IntegrableOn v T.closedInterior volume := hv_cont.integrableOn_compact hcomp
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set η : ℝ := δ / (1 + C_proj)
  have hη_pos : 0 < η := div_pos hδ (by linarith)
  obtain ⟨ρ, hρ_pos, hρ⟩ :=
    Metric.uniformContinuousOn_iff.mp hv_uc (η / 2) (half_pos hη_pos)
  let x₀ : Euc[d] := simplexIncenter T
  let R : ℝ := simplexInradius T
  let D : ℝ := Metric.diam T.closedInterior
  have hR_pos : 0 < R := simplexInradius_pos T
  have hD_pos : 0 < D := diam_closedInterior_pos T
  have h2R_le_D : 2 * R ≤ D := two_mul_simplexInradius_le_diam T
  let ε : ℝ := min (1 / 2) (ρ / (4 * D))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hρ_pos (by positivity))
  have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_lt_one : ε < 1 := lt_of_le_of_lt hε_le_half (by norm_num)
  have hεD_lt : ε * D < ρ / 2 := by
    have h1 : ε * D ≤ (ρ / (4 * D)) * D :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hD_pos.le
    have h2 : (ρ / (4 * D)) * D = ρ / 4 := by field_simp [hD_pos.ne']
    linarith
  let r : ℝ := ε * R / 2
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < ρ / 2 := by
    have h1 : r ≤ ε * D / 4 := by dsimp only [r]; nlinarith [hε_pos, h2R_le_D]
    linarith
  let shrink : Euc[d] → Euc[d] := fun x ↦ x₀ + (1 - ε) • (x - x₀)
  have hshrink_mem : ∀ x ∈ T.closedInterior, shrink x ∈ T.closedInterior := fun x hx ↦ by
    have heq : shrink x = (1 - ε) • x + ε • x₀ := by
      dsimp only [shrink]; module
    rw [heq]
    exact hconv hx (simplexIncenter_mem_closedInterior T) (by linarith) hε_pos.le (by ring)
  have hball_open : ∀ x ∈ T.closedInterior,
      ∀ y ∈ Metric.ball (shrink x) (ε * R / 4),
        Metric.closedBall y r ⊆ (simplexOpens T : Set Euc[d]) := by
    intro x hx y hy z hz
    rw [coe_simplexOpens, mem_interior]
    refine ⟨Metric.ball z (ε * R / 4), fun z' hz' ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (by positivity)⟩
    have hdist_z' : ‖z' - shrink x‖ < ε * R := by
      have h1 := norm_sub_le_norm_sub_add_norm_sub z' z (shrink x)
      have h2 := norm_sub_le_norm_sub_add_norm_sub z y (shrink x)
      have hz'1 : ‖z' - z‖ < ε * R / 4 := by simpa [dist_eq_norm] using hz'
      have hz1 : ‖z - y‖ ≤ r := by simpa [dist_eq_norm] using hz
      have hy1 : ‖y - shrink x‖ < ε * R / 4 := by simpa [dist_eq_norm] using hy
      have hrr : r = ε * R / 2 := rfl
      linarith
    let qpt : Euc[d] := x₀ + ε⁻¹ • (z' - shrink x)
    have hqpt_ball : qpt ∈ Metric.closedBall x₀ R := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsub : qpt - x₀ = ε⁻¹ • (z' - shrink x) := by dsimp only [qpt]; abel
      rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε_pos.le)]
      calc ε⁻¹ * ‖z' - shrink x‖ ≤ ε⁻¹ * (ε * R) :=
            mul_le_mul_of_nonneg_left hdist_z'.le (inv_nonneg.mpr hε_pos.le)
        _ = R := by field_simp [hε_pos.ne']
    have hqpt_mem : qpt ∈ T.closedInterior :=
      closedBall_simplexIncenter_subset_closedInterior T hqpt_ball
    have hz'_eq : z' = (1 - ε) • x + ε • qpt := by
      dsimp only [qpt, shrink]
      rw [smul_add, smul_smul, mul_inv_cancel₀ hε_pos.ne', one_smul]
      module
    rw [hz'_eq]
    exact hconv hx hqpt_mem (by linarith) hε_pos.le (by ring)
  let phi : ContDiffBump (0 : Euc[d]) := ⟨r / 2, r, half_pos hr_pos, half_lt_self hr_pos⟩
  have hphi_rOut : phi.rOut = r := rfl
  let w : Euc[d] → ℝ := TauCeti.Wkp.smoothField phi (TauCeti.Wkp.value (p + 1) u)
  have hw_cd : ContDiff ℝ (⊤ : ℕ∞) w :=
    TauCeti.Wkp.contDiff_smoothField phi (TauCeti.Wkp.value (p + 1) u)
  let w_ε : Euc[d] → ℝ := fun x ↦ w (shrink x)
  let L : Euc[d] →L[ℝ] Euc[d] := (1 - ε) • ContinuousLinearMap.id ℝ Euc[d]
  have hshrink_eq : ∀ x : Euc[d], shrink x = L x + shrink 0 := fun x ↦ by
    dsimp only [shrink, L]
    rw [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
      zero_sub, smul_sub, smul_neg]
    abel
  have hw_ε_cd : ContDiff ℝ (⊤ : ℕ∞) w_ε := by
    have hsh_cd : ContDiff ℝ (⊤ : ℕ∞) shrink := by
      have : shrink = fun x ↦ L x + shrink 0 := funext hshrink_eq
      rw [this]
      exact L.contDiff.add contDiff_const
    exact hw_cd.comp hsh_cd
  have hL_norm : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    dsimp only [L]
    rw [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, norm_smul,
      Real.norm_of_nonneg (by linarith), one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  have hderiv_wε : ∀ x ∈ T.closedInterior,
      ‖iteratedFDerivWithin ℝ (p + 1) w_ε T.closedInterior x‖ ≤
        ‖TauCeti.Wkp.iteratedGradient p u‖ := by
    intro x hx
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hud
      ((hw_ε_cd.of_le (by simp)).contDiffAt) hx]
    let w₁ : Euc[d] → ℝ := fun z ↦ w (z + shrink 0)
    have hw₁_cd : ContDiff ℝ (⊤ : ℕ∞) w₁ :=
      hw_cd.comp (contDiff_id.add contDiff_const)
    have hwε_eq : w_ε = w₁ ∘ L := by
      ext z; dsimp only [w_ε, w₁, Function.comp_apply]; rw [hshrink_eq z]
    have hcomp_deriv : iteratedFDeriv ℝ (p + 1) w_ε x =
        (iteratedFDeriv ℝ (p + 1) w (shrink x)).compContinuousLinearMap (fun _ ↦ L) := by
      rw [hwε_eq, L.iteratedFDeriv_comp_right hw₁_cd x (by simp)]
      congr 1
      simp only [w₁, iteratedFDeriv_comp_add_right, ← hshrink_eq x]
    have hnorm_comp : ‖iteratedFDeriv ℝ (p + 1) w_ε x‖ ≤
        ‖iteratedFDeriv ℝ (p + 1) w (shrink x)‖ := by
      rw [hcomp_deriv]
      refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun m ↦ ?_
      rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
      calc ‖iteratedFDeriv ℝ (p + 1) w (shrink x) (fun i ↦ L (m i))‖
          ≤ ‖iteratedFDeriv ℝ (p + 1) w (shrink x)‖ *
              ∏ i : Fin (p + 1), ‖L (m i)‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
        _ ≤ ‖iteratedFDeriv ℝ (p + 1) w (shrink x)‖ * ∏ i : Fin (p + 1), ‖m i‖ := by
            gcongr with i
            exact (L.le_opNorm (m i)).trans (mul_le_of_le_one_left (norm_nonneg _) hL_norm)
    have hnhds_ball : ∀ᶠ y in 𝓝 (shrink x),
        Metric.closedBall y phi.rOut ⊆ (simplexOpens T : Set Euc[d]) := by
      rw [hphi_rOut]
      exact Filter.eventually_of_mem (Metric.ball_mem_nhds (shrink x) (by positivity))
        (hball_open x hx)
    have hchain := iteratedGradientChain_smoothField_eq phi p u hnhds_ball
    have hnorm_w : ‖iteratedFDeriv ℝ (p + 1) w (shrink x)‖ =
        ‖TauCeti.Wkp.smoothField phi (TauCeti.Wkp.iteratedGradient p u) (shrink x)‖ := by
      rw [← TauCeti.norm_iteratedGradientChain w p (shrink x), hchain]
    exact hnorm_comp.trans (hnorm_w.symm ▸ norm_smoothField_le_norm_top phi _ (shrink x))
  have hsup_deriv : supNormOn T.closedInterior
      (fun x ↦ ‖iteratedFDerivWithin ℝ (p + 1) w_ε T.closedInterior x‖) ≤
      ‖TauCeti.Wkp.iteratedGradient p u‖ :=
    supNormOn_le_of_forall hne fun x hx ↦ by
      rw [abs_of_nonneg (norm_nonneg _)]
      exact hderiv_wε x hx
  have hwε_approx := happrox T (hw_ε_cd.of_le (by simp)).contDiffOn
  have happrox_bound :
      supNormOn T.closedInterior (fun x ↦ w_ε x - (simplexL2Proj T p w_ε).1 x) ≤
        C₂ * D ^ (p + 1) * ‖TauCeti.Wkp.iteratedGradient p u‖ :=
    hwε_approx.trans (mul_le_mul_of_nonneg_left hsup_deriv (by positivity))
  have hv_wε : ∀ x ∈ T.closedInterior, |v x - w_ε x| ≤ η := fun x hx ↦ by
    have hsx_mem : shrink x ∈ T.closedInterior := hshrink_mem x hx
    have hdist_x : dist x (shrink x) < ρ := by
      rw [dist_eq_norm]
      have hsub : x - shrink x = ε • (x - x₀) := by dsimp only [shrink]; module
      rw [hsub, norm_smul, Real.norm_of_nonneg hε_pos.le]
      have hd_le : ‖x - x₀‖ ≤ D := by
        rw [← dist_eq_norm]
        exact Metric.dist_le_diam_of_mem hcomp.isBounded hx (simplexIncenter_mem_closedInterior T)
      calc ε * ‖x - x₀‖ ≤ ε * D := mul_le_mul_of_nonneg_left hd_le hε_pos.le
        _ < ρ / 2 := hεD_lt
        _ < ρ := half_lt_self hρ_pos
    have h1 : |v x - v (shrink x)| ≤ η / 2 :=
      (le_of_lt (by simpa [Real.dist_eq] using hρ x hx (shrink x) hsx_mem hdist_x))
    have hball_sub : Metric.ball (shrink x) phi.rOut ⊆ (simplexOpens T : Set Euc[d]) :=
      Metric.ball_subset_closedBall.trans
        (hball_open x hx (shrink x) (Metric.mem_ball_self (by positivity)))
    have h2 : |v (shrink x) - w_ε x| ≤ η / 2 := by
      have hdist_sf : dist (w (shrink x)) (v (shrink x)) ≤ η / 2 := by
        refine TauCeti.Wkp.dist_smoothField_le phi hu_ae hball_sub fun y hy ↦ ?_
        have hy_T : y ∈ T.closedInterior := by
          have hy_open := hball_sub hy
          rw [coe_simplexOpens] at hy_open
          exact interior_subset hy_open
        have hdy : dist y (shrink x) < ρ := by
          have h1' : dist y (shrink x) < r := by simpa [hphi_rOut] using hy
          linarith [hr_lt, hρ_pos]
        exact (hρ y hy_T (shrink x) hsx_mem hdy).le
      simpa [Real.dist_eq, abs_sub_comm, w_ε] using hdist_sf
    calc |v x - w_ε x| ≤ |v x - v (shrink x)| + |v (shrink x) - w_ε x| := abs_sub_le _ _ _
      _ ≤ η / 2 + η / 2 := add_le_add h1 h2
      _ = η := add_halves η
  have hwε_int : IntegrableOn w_ε T.closedInterior volume :=
    hw_ε_cd.continuous.continuousOn.integrableOn_compact hcomp
  have hdiff_int : IntegrableOn (fun x ↦ v x - w_ε x) T.closedInterior volume :=
    hv_int.sub hwε_int
  have hproj_diff : supNormOn T.closedInterior
      (simplexL2Proj T p (fun y ↦ v y - w_ε y)).1 ≤ C_proj * η :=
    hproj T hη_pos.le hdiff_int hv_wε
  have hbdd_wε :
      BddAbove ((fun x ↦ |w_ε x - (simplexL2Proj T p w_ε).1 x|) '' T.closedInterior) :=
    (hcomp.image (continuous_abs.comp
      (hw_ε_cd.continuous.sub (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
        (simplexL2Proj T p w_ε).2).1.continuous))).bddAbove
  have hbdd_pd : BddAbove ((fun x ↦ |(simplexL2Proj T p (fun y ↦ v y - w_ε y)).1 x|) ''
      T.closedInterior) :=
    (hcomp.image (continuous_abs.comp
      (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
        (simplexL2Proj T p (fun y ↦ v y - w_ε y)).2).1.continuous)).bddAbove
  refine supNormOn_le_of_forall hne fun x hx ↦ ?_
  have hsub_eq : (simplexL2Proj T p v).1 x - (simplexL2Proj T p w_ε).1 x =
      (simplexL2Proj T p (fun y ↦ v y - w_ε y)).1 x :=
    congrArg (fun q : Module.polyFunSubmodule Euc[d] p ↦ q.1 x)
      (simplexL2Proj_sub_wkp T p hv_int hwε_int)
  have hid : v x - (simplexL2Proj T p v).1 x =
      (v x - w_ε x) + (w_ε x - (simplexL2Proj T p w_ε).1 x) -
        (simplexL2Proj T p (fun y ↦ v y - w_ε y)).1 x := by
    linarith
  rw [hid]
  have ht1 : |v x - w_ε x| ≤ η := hv_wε x hx
  have ht2 : |w_ε x - (simplexL2Proj T p w_ε).1 x| ≤
      C₂ * D ^ (p + 1) * ‖TauCeti.Wkp.iteratedGradient p u‖ :=
    (abs_apply_le_supNormOn hbdd_wε hx).trans happrox_bound
  have ht3 : |(simplexL2Proj T p (fun y ↦ v y - w_ε y)).1 x| ≤ C_proj * η :=
    (abs_apply_le_supNormOn hbdd_pd hx).trans hproj_diff
  have htri1 := abs_sub ((v x - w_ε x) + (w_ε x - (simplexL2Proj T p w_ε).1 x))
    ((simplexL2Proj T p (fun y ↦ v y - w_ε y)).1 x)
  have htri2 := abs_add_le (v x - w_ε x) (w_ε x - (simplexL2Proj T p w_ε).1 x)
  calc |(v x - w_ε x) + (w_ε x - (simplexL2Proj T p w_ε).1 x) -
          (simplexL2Proj T p (fun y ↦ v y - w_ε y)).1 x|
      ≤ η + C₂ * D ^ (p + 1) * ‖TauCeti.Wkp.iteratedGradient p u‖ + C_proj * η := by
        linarith
    _ = C₂ * D ^ (p + 1) * ‖TauCeti.Wkp.iteratedGradient p u‖ + (1 + C_proj) * η := by ring
    _ = C₂ * D ^ (p + 1) * ‖TauCeti.Wkp.iteratedGradient p u‖ + δ := by
        dsimp only [η]; field_simp [(by linarith : (1 + C_proj) ≠ 0)]

end Papers.arxiv_2611_13588
end
