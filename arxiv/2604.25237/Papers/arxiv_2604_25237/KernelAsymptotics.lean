module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaniv Shulman, "Generalized Local
   Polynomial Regression with Decomposed Context-Aware Kernels", arXiv:2604.25237 (v1),
   https://arxiv.org/abs/2604.25237. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Algebra.Support
public import Papers.arxiv_2604_25237.Assumptions
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact

/-!
# Generalized Context-Aware LPR: Rescaled-Kernel Asymptotics and Moment Convergence

This module proves the foundational rescaled-kernel analysis under standard Lean axioms for
`arXiv:2604.25237v1`: compact-support kernel moment integrability, the linear Haar
change-of-variables formula on `EuclideanSpace ℝ (Fin d)`, dominated-convergence limits and
polynomial remainder bounds for bandwidth-rescaled integrals, probability disintegration under
`IsDesignSmoothAt`, and convergence in `L²` and in measure of the empirical scaled moment matrix
`S_n` to `q_{x★}(z) M_0` together with asymptotic nonsingularity probability tending to `1`.

## Main declarations

- `Papers.«arxiv-2604.25237».exists_norm_bound_of_hasCompactSupport`,
  `Papers.«arxiv-2604.25237».IsEuclideanKernelRegular.integrable_norm_pow_mul`:
  compact-support radius and arbitrary-order moment integrability for `K_0` and `K_0^2`.
- `Papers.«arxiv-2604.25237».integral_rescaled_applyMatrix_inv`,
  `Papers.«arxiv-2604.25237».tendsto_integral_rescaled_of_continuousAt`,
  `Papers.«arxiv-2604.25237».eventually_abs_integral_rescaled_le_of_norm_pow_bound`:
  exact Jacobian substitution, dominated-convergence limit, and `O(‖H_n‖^k)` remainder bound.
- `Papers.«arxiv-2604.25237».IsDesignSmoothAt.integral_sample_eq`:
  identical distribution, integrability, and conditional disintegration along the i.i.d. sample.
- `Papers.«arxiv-2604.25237».sampleScaledMomentMatrix`,
  `Papers.«arxiv-2604.25237».tendsto_expect_sampleScaledMomentMatrix`,
  `Papers.«arxiv-2604.25237».isBigO_var_sampleScaledMomentMatrix`,
  `Papers.«arxiv-2604.25237».tendsto_mse_sampleScaledMomentMatrix`,
  `Papers.«arxiv-2604.25237».tendstoInMeasure_sampleScaledMomentMatrix`,
  `Papers.«arxiv-2604.25237».tendsto_prob_isUnit_sampleScaledMomentMatrix`:
  expectation convergence, `O((n |det H_n|)⁻¹)` variance rate, `L²` convergence, convergence
  in probability of `S_n` to `q_{x★}(z) M_0`, and nonsingularity probability tending to `1`.

## Source correspondence

- Section 3.2 (`gclpr.tex:196`, nonsingularity with probability tending to one)
- Section 5.1 (`gclpr.tex:331-378`, `\label{ass:data}`, `\label{ass:k0}`, `\label{ass:context}`,
  `\label{ass:positivity}`)
- Appendix A.4 (`gclpr.tex:975-978`, `S_n \xrightarrow{P} q_{x^\star}(z) M_0`)

-/

public section

namespace Papers.arxiv_2604_25237

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped BigOperators Matrix Matrix.Norms.Elementwise NNReal ENNReal

/-! ### Compact-support bounds, linear Haar change of variables, and DCT limits -/

/-- A compactly supported function vanishes outside some closed ball centered at the origin. -/
theorem exists_norm_bound_of_hasCompactSupport {E α : Type*}
    [NormedAddCommGroup E] [Zero α] {K₀ : E → α} (hSupp : HasCompactSupport K₀) :
    ∃ R ≥ 0, ∀ t : E, R < ‖t‖ → K₀ t = 0 := by
  rcases hSupp.isCompact.isBounded.subset_closedBall 0 with ⟨R', hSub⟩
  refine ⟨max R' 0, le_max_right R' 0, fun t ht ↦ ?_⟩
  have hNotMem : t ∉ Metric.closedBall (0 : E) R' := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact not_le_of_gt (lt_of_le_of_lt (le_max_left R' 0) ht)
  exact Function.notMem_support.mp fun hm ↦ hNotMem (hSub (subset_tsupport K₀ hm))

/-- Under compact support, every polynomial-norm moment of `K_0` and `K_0^2` is Lebesgue
integrable. -/
theorem IsEuclideanKernelRegular.integrable_norm_pow_mul {d p : ℕ}
    {K₀ : EuclideanSpace ℝ (Fin d) → ℝ} {H : ℕ → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsEuclideanKernelRegular p K₀ H) (hSupp : HasCompactSupport K₀) (m : ℕ) :
    Integrable (fun t ↦ ‖t‖ ^ m * K₀ t) volume ∧
      Integrable (fun t ↦ ‖t‖ ^ m * (K₀ t) ^ 2) volume := by
  rcases exists_norm_bound_of_hasCompactSupport hSupp with ⟨R, hR, hZero⟩
  have hNormPow : Measurable fun t : EuclideanSpace ℝ (Fin d) ↦ ‖t‖ ^ m :=
    (continuous_norm.pow m).measurable
  refine ⟨?_, ?_⟩
  · refine (hK.integrable_K₀.const_mul (R ^ m)).mono
      (hNormPow.mul hK.measurable_K₀).aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
    have hnn := hK.nonneg_K₀ t
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg t) m) hnn),
      Real.norm_of_nonneg (mul_nonneg (pow_nonneg hR m) hnn)]
    by_cases ht : ‖t‖ ≤ R
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg t) ht m) hnn
    · rw [hZero t (lt_of_not_ge ht), mul_zero, mul_zero]
  · refine (hK.integrable_sq_K₀.const_mul (R ^ m)).mono
      (hNormPow.mul (hK.measurable_K₀.pow_const 2)).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ ?_)
    have hnn : 0 ≤ (K₀ t) ^ 2 := sq_nonneg (K₀ t)
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg t) m) hnn),
      Real.norm_of_nonneg (mul_nonneg (pow_nonneg hR m) hnn)]
    by_cases ht : ‖t‖ ≤ R
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg t) ht m) hnn
    · rw [hZero t (lt_of_not_ge ht)]; simp

private noncomputable def applyMatrixHomeomorph {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : IsUnit H.det) : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) where
  toFun := applyMatrix H
  invFun := applyMatrix H⁻¹
  left_inv := applyMatrix_inv_cancel_left hH
  right_inv := applyMatrix_inv_cancel_right hH
  continuous_toFun := by
    simpa only [applyMatrix_def] using (Matrix.toEuclideanLin H).continuous_of_finiteDimensional
  continuous_invFun := by
    simpa only [applyMatrix_def] using (Matrix.toEuclideanLin H⁻¹).continuous_of_finiteDimensional

private lemma linearMap_det_toEuclideanLin {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) :
    LinearMap.det (Matrix.toEuclideanLin H) = H.det := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]

private lemma map_applyMatrix_volume {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : IsUnit H.det) :
    Measure.map (applyMatrix H) volume =
      ENNReal.ofReal |H.det|⁻¹ • (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hDetNe : LinearMap.det (Matrix.toEuclideanLin H) ≠ 0 := by
    rw [linearMap_det_toEuclideanLin]; exact hH.ne_zero
  have hMap := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) hDetNe
  rwa [← applyMatrix_def H, linearMap_det_toEuclideanLin, abs_inv] at hMap

private lemma quasiMeasurePreserving_add_applyMatrix {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : IsUnit H.det) (z : EuclideanSpace ℝ (Fin d)) :
    QuasiMeasurePreserving (fun t ↦ z + applyMatrix H t) volume volume := by
  have hMeasMat : Measurable (applyMatrix H) := (applyMatrixHomeomorph hH).continuous.measurable
  have hMeasAdd : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ z + v) := measurable_const_add z
  have hComp : (fun t ↦ z + applyMatrix H t) = (fun v ↦ z + v) ∘ applyMatrix H := rfl
  refine ⟨(hMeasAdd.comp hMeasMat).aemeasurable, ?_⟩
  rw [hComp, ← Measure.map_map hMeasAdd hMeasMat, map_applyMatrix_volume hH,
    Measure.map_smul _ hMeasAdd.aemeasurable, map_add_left_eq_self]
  exact Measure.smul_absolutelyContinuous

/-- Exact linear Haar change of variables `u = z + H t` for rescaled integrals on `ℝ^d`. -/
theorem integral_rescaled_applyMatrix_inv {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : IsUnit H.det) (z : EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ u, |H.det|⁻¹ * F (applyMatrix H⁻¹ (u - z)) u = ∫ t, F t (z + applyMatrix H t) := by
  have hShift :
      ∫ u, |H.det|⁻¹ * F (applyMatrix H⁻¹ (u - z)) u =
        ∫ v, |H.det|⁻¹ * F (applyMatrix H⁻¹ v) (z + v) := by
    simpa [add_sub_cancel_left] using (integral_add_left_eq_self (μ := volume)
      (fun u ↦ |H.det|⁻¹ * F (applyMatrix H⁻¹ (u - z)) u) z).symm
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
    (applyMatrixHomeomorph hH).toMeasurableEquiv
  have hMap :
      ∫ v, F (applyMatrix H⁻¹ v) (z + v) ∂(Measure.map e volume) =
        ∫ t, F t (z + applyMatrix H t) := by
    rw [integral_map_equiv]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    have he : e t = applyMatrix H t := by rfl
    dsimp only; rw [he, applyMatrix_inv_cancel_left hH]
  have hMapVol : Measure.map e volume =
      ENNReal.ofReal |H.det|⁻¹ • (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    simpa [e, applyMatrixHomeomorph] using map_applyMatrix_volume hH
  rw [hShift, ← hMap, hMapVol, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (abs_nonneg _)), smul_eq_mul, ← integral_const_mul]

/-- Dominated-convergence limit for bandwidth-rescaled compactly supported kernel integrals against
a locally bounded integrand continuous at `z`. -/
theorem tendsto_integral_rescaled_of_continuousAt {d : ℕ}
    {Ψ g : EuclideanSpace ℝ (Fin d) → ℝ} {H : ℕ → Matrix (Fin d) (Fin d) ℝ}
    {z : EuclideanSpace ℝ (Fin d)} {R B : ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hΨ_int : Integrable Ψ volume) (hΨ_supp : ∀ t, R < ‖t‖ → Ψ t = 0)
    (hH_det : ∀ n, IsUnit (H n).det)
    (hH_norm : Tendsto (fun n ↦ bandwidthOpNorm (H n)) atTop (𝓝 0))
    (hg_meas : AEStronglyMeasurable g volume) (hU_open : IsOpen U) (hzU : z ∈ U)
    (hg_bdd : ∀ u ∈ U, |g u| ≤ B) (hg_cont : ContinuousAt g z) :
    Tendsto (fun n ↦ ∫ u, |(H n).det|⁻¹ * Ψ (applyMatrix (H n)⁻¹ (u - z)) * g u)
      atTop (𝓝 (g z * ∫ t, Ψ t)) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hg_bdd z hzU)
  have hEq : ∀ n, (∫ u, |(H n).det|⁻¹ * Ψ (applyMatrix (H n)⁻¹ (u - z)) * g u) =
      ∫ t, Ψ t * g (z + applyMatrix (H n) t) := fun n ↦ by
    simpa only [mul_assoc] using
      integral_rescaled_applyMatrix_inv (hH_det n) z (fun t u ↦ Ψ t * g u)
  simp_rw [hEq]
  rcases Metric.isOpen_iff.mp hU_open z hzU with ⟨δ, hδ_pos, hBall⟩
  have hR1 : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hEv := hH_norm.eventually (gt_mem_nhds (div_pos hδ_pos hR1))
  rw [show g z * ∫ t, Ψ t = ∫ t, Ψ t * g z by rw [integral_mul_const, mul_comm]]
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ B * |Ψ t|)
    (Eventually.of_forall fun n ↦ hΨ_int.aestronglyMeasurable.mul
      (hg_meas.comp_quasiMeasurePreserving (quasiMeasurePreserving_add_applyMatrix (hH_det n) z)))
    ?_ (hΨ_int.abs.const_mul B) (Eventually.of_forall fun t ↦ ?_)
  · refine hEv.mono fun n hn ↦ Eventually.of_forall fun t ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    by_cases ht : R < ‖t‖
    · rw [hΨ_supp t ht, abs_zero, zero_mul]; exact mul_nonneg hB (by simp)
    · have hMem : z + applyMatrix (H n) t ∈ U := by
        apply hBall; rw [Metric.mem_ball, dist_self_add_left]
        have h1 := (norm_applyMatrix_le (H n) t).trans (mul_le_mul_of_nonneg_left
          ((le_of_not_gt ht).trans (le_max_left R 1)) (bandwidthOpNorm_nonneg (H n)))
        have h2 : bandwidthOpNorm (H n) * max R 1 < δ := by
          simpa [div_mul_cancel₀ δ hR1.ne'] using mul_lt_mul_of_pos_right hn hR1
        exact lt_of_le_of_lt h1 h2
      calc
        |Ψ t| * |g (z + applyMatrix (H n) t)| ≤ |Ψ t| * B :=
          mul_le_mul_of_nonneg_left (hg_bdd _ hMem) (abs_nonneg _)
        _ = B * |Ψ t| := mul_comm _ _
  · have hShift : Tendsto (fun n ↦ z + applyMatrix (H n) t) atTop (𝓝 z) := by
      have hZero : Tendsto (fun n ↦ applyMatrix (H n) t) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ norm_applyMatrix_le (H n) t) ?_
        simpa using hH_norm.mul_const ‖t‖
      simpa using tendsto_const_nhds.add hZero
    exact tendsto_const_nhds.mul (hg_cont.tendsto.comp hShift)

/-- Polynomial remainder bound `O(‖H_n‖^k)` for bandwidth-rescaled compactly supported kernel
integrals when `|g(u)| ≤ C ‖u - z‖^k` near `z`. -/
theorem eventually_abs_integral_rescaled_le_of_norm_pow_bound {d : ℕ}
    {Ψ g : EuclideanSpace ℝ (Fin d) → ℝ} {H : ℕ → Matrix (Fin d) (Fin d) ℝ}
    {z : EuclideanSpace ℝ (Fin d)} {k : ℕ} {R C : ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hΨ_int : Integrable (fun t ↦ ‖t‖ ^ k * |Ψ t|) volume)
    (hΨ_supp : ∀ t, R < ‖t‖ → Ψ t = 0)
    (hH_det : ∀ n, IsUnit (H n).det)
    (hH_norm : Tendsto (fun n ↦ bandwidthOpNorm (H n)) atTop (𝓝 0))
    (hU_open : IsOpen U) (hzU : z ∈ U)
    (hC : 0 ≤ C) (hg_bdd : ∀ u ∈ U, |g u| ≤ C * ‖u - z‖ ^ k) :
    ∀ᶠ n in atTop,
      |∫ u, |(H n).det|⁻¹ * Ψ (applyMatrix (H n)⁻¹ (u - z)) * g u| ≤
        C * (bandwidthOpNorm (H n)) ^ k * ∫ t, ‖t‖ ^ k * |Ψ t| := by
  rcases Metric.isOpen_iff.mp hU_open z hzU with ⟨δ, hδ_pos, hBall⟩
  have hR1 : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  refine (hH_norm.eventually (gt_mem_nhds (div_pos hδ_pos hR1))).mono fun n hn ↦ ?_
  have hEq : (∫ u, |(H n).det|⁻¹ * Ψ (applyMatrix (H n)⁻¹ (u - z)) * g u) =
      ∫ t, Ψ t * g (z + applyMatrix (H n) t) := by
    simpa only [mul_assoc] using
      integral_rescaled_applyMatrix_inv (hH_det n) z (fun t u ↦ Ψ t * g u)
  rw [hEq, ← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hΨ_int.const_mul (C * (bandwidthOpNorm (H n)) ^ k))
    (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  by_cases ht : R < ‖t‖
  · rw [hΨ_supp t ht, abs_zero, zero_mul]
    exact mul_nonneg (mul_nonneg hC (pow_nonneg (bandwidthOpNorm_nonneg (H n)) k))
      (mul_nonneg (pow_nonneg (norm_nonneg t) k) (by simp))
  · have hMem : z + applyMatrix (H n) t ∈ U := by
      apply hBall; rw [Metric.mem_ball, dist_self_add_left]
      have h1 := (norm_applyMatrix_le (H n) t).trans (mul_le_mul_of_nonneg_left
        ((le_of_not_gt ht).trans (le_max_left R 1)) (bandwidthOpNorm_nonneg (H n)))
      have h2 : bandwidthOpNorm (H n) * max R 1 < δ := by
        simpa [div_mul_cancel₀ δ hR1.ne'] using mul_lt_mul_of_pos_right hn hR1
      exact lt_of_le_of_lt h1 h2
    have hg_le : |g (z + applyMatrix (H n) t)| ≤ C * (bandwidthOpNorm (H n)) ^ k * ‖t‖ ^ k :=
      calc
        |g (z + applyMatrix (H n) t)| ≤ C * ‖(z + applyMatrix (H n) t) - z‖ ^ k := hg_bdd _ hMem
        _ = C * ‖applyMatrix (H n) t‖ ^ k := by rw [add_sub_cancel_left]
        _ ≤ C * (bandwidthOpNorm (H n) * ‖t‖) ^ k :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (norm_applyMatrix_le (H n) t) k) hC
        _ = C * (bandwidthOpNorm (H n)) ^ k * ‖t‖ ^ k := by rw [mul_pow, mul_assoc]
    calc
      |Ψ t| * |g (z + applyMatrix (H n) t)| ≤
          |Ψ t| * (C * (bandwidthOpNorm (H n)) ^ k * ‖t‖ ^ k) :=
        mul_le_mul_of_nonneg_left hg_le (abs_nonneg _)
      _ = C * (bandwidthOpNorm (H n)) ^ k * (‖t‖ ^ k * |Ψ t|) := by ring

/-! ### Disintegration along i.i.d. observations under `IsDesignSmoothAt` -/

/-- Under `IsDesignSmoothAt`, every sample `(Z_i, (X_i, Y_i))` shares the law of
`(Z_0, (X_0, Y_0))`, preserves integrability of measurable functionals, and disintegrates via the
conditional kernel `κ` and marginal design density `f_Z`. -/
theorem IsDesignSmoothAt.integral_sample_eq {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {d p J : ℕ} {𝒞 Η : Fin J → Type*} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → 𝒳} {Y : ℕ → Ω → ℝ} {X₀ : Ω → 𝒳} {Y₀ : Ω → ℝ}
    {𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η} {κ : Kernel (EuclideanSpace ℝ (Fin d)) (𝒳 × ℝ)}
    [IsMarkovKernel κ] {fZ : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : 𝒳}
    (hData : IsDesignSmoothAt (p := p) P X Y X₀ Y₀ 𝒟 κ fZ xStar)
    {Φ : EuclideanSpace ℝ (Fin d) → 𝒳 × ℝ → ℝ} (hΦ_meas : Measurable (Function.uncurry Φ))
    (hΦ_int : Integrable (fun ω ↦ Φ (𝒟.chart (X₀ ω)) (X₀ ω, Y₀ ω)) P) (i : ℕ) :
    IdentDistrib (fun ω ↦ (𝒟.chart (X i ω), (X i ω, Y i ω)))
      (fun ω ↦ (𝒟.chart (X₀ ω), (X₀ ω, Y₀ ω))) P P ∧
      Integrable (fun ω ↦ Φ (𝒟.chart (X i ω)) (X i ω, Y i ω)) P ∧
      ∫ ω, Φ (𝒟.chart (X i ω)) (X i ω, Y i ω) ∂P = ∫ u, (∫ xy, Φ u xy ∂(κ u)) * fZ u := by
  have hMapMeas : Measurable (fun xy : 𝒳 × ℝ ↦ (𝒟.chart xy.1, xy)) :=
    (hData.measurable_chart.comp measurable_fst).prodMk measurable_id
  have hIdent := (hData.iid_ident i).comp hMapMeas
  have hIdentΦ := hIdent.comp hΦ_meas
  let μZ : Measure (EuclideanSpace ℝ (Fin d)) := volume.withDensity fun u ↦ ENNReal.ofReal (fZ u)
  have hProbZ : IsProbabilityMeasure μZ :=
    (hData.hasLaw_Z.isProbabilityMeasure_iff).mp inferInstance
  have hLawProd := hData.hasLaw_Z.prodMk_of_hasCondDistrib hData.hasCondDistrib
  have hIntProd : Integrable (Function.uncurry Φ) (μZ ⊗ₘ κ) := by
    rw [← hLawProd.map_eq]
    exact (integrable_map_measure hΦ_meas.aestronglyMeasurable hLawProd.aemeasurable).mpr hΦ_int
  have hEq₀ : ∫ ω, Φ (𝒟.chart (X₀ ω)) (X₀ ω, Y₀ ω) ∂P = ∫ u, (∫ xy, Φ u xy ∂(κ u)) * fZ u := by
    have hCompInt := hLawProd.integral_comp hΦ_meas.aestronglyMeasurable
    change ∫ ω, Φ (𝒟.chart (X₀ ω)) (X₀ ω, Y₀ ω) ∂P =
        ∫ xy, Function.uncurry Φ xy ∂(μZ ⊗ₘ κ) at hCompInt
    rw [hCompInt, Measure.integral_compProd hIntProd]
    have hμZ : μZ = volume.withDensity fun u ↦ ((Real.toNNReal (fZ u) : ℝ≥0) : ℝ≥0∞) := rfl
    rw [hμZ, integral_withDensity_eq_integral_smul hData.measurable_fZ.real_toNNReal]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only [Function.uncurry]
    rw [NNReal.smul_def, Real.coe_toNNReal (fZ u) (hData.fZ_nonneg u), smul_eq_mul, mul_comm]
  exact ⟨hIdent, hIdentΦ.integrable_iff.mpr hΦ_int, hIdentΦ.integral_eq.trans hEq₀⟩

/-! ### Convergence of `sampleScaledMomentMatrix` and nonsingularity probability -/

/-- Sample-indexed scaled local moment matrix `S_n(x★)` built from observations
`X 0, ..., X (n - 1)`. -/
noncomputable def sampleScaledMomentMatrix {Ω 𝒳 : Type*} {d J : ℕ} {𝒞 Η : Fin J → Type*}
    (p : ℕ) (𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η) (H : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (X : ℕ → Ω → 𝒳) (xStar : 𝒳) (n : ℕ) (ω : Ω) :
    Matrix (MultiIndex d p) (MultiIndex d p) ℝ :=
  𝒟.scaledMomentMatrix p (H n) xStar (fun i : Fin n ↦ X i ω)

lemma sampleScaledMomentMatrix_def {Ω 𝒳 : Type*} {d J : ℕ} {𝒞 Η : Fin J → Type*}
    (p : ℕ) (𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η) (H : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (X : ℕ → Ω → 𝒳) (xStar : 𝒳) (n : ℕ) (ω : Ω) :
    sampleScaledMomentMatrix p 𝒟 H X xStar n ω =
      𝒟.scaledMomentMatrix p (H n) xStar (fun i : Fin n ↦ X i ω) := by rfl

@[simp]
lemma sampleScaledMomentMatrix_apply {Ω 𝒳 : Type*} {d J : ℕ} {𝒞 Η : Fin J → Type*}
    (p : ℕ) (𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η) (H : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (X : ℕ → Ω → 𝒳) (xStar : 𝒳) (n : ℕ) (ω : Ω) (α γ : MultiIndex d p) :
    sampleScaledMomentMatrix p 𝒟 H X xStar n ω α γ =
      ((n : ℝ) * |(H n).det|)⁻¹ *
        ∑ i : Fin n,
          𝒟.baseKernel (applyMatrix (H n)⁻¹ (𝒟.chart (X i ω) - 𝒟.chart xStar)) *
            𝒟.contextWeight xStar (X i ω) *
            monomialBasis d p (applyMatrix (H n)⁻¹ (𝒟.chart (X i ω) - 𝒟.chart xStar)) α *
            monomialBasis d p (applyMatrix (H n)⁻¹ (𝒟.chart (X i ω) - 𝒟.chart xStar)) γ := by
  rw [sampleScaledMomentMatrix_def, DecomposedKernel.scaledMomentMatrix_apply]

private lemma continuous_monomialBasis {d p : ℕ} (α : MultiIndex d p) :
    Continuous (fun t : EuclideanSpace ℝ (Fin d) ↦ monomialBasis d p t α) := by
  simp_rw [monomialBasis_apply]
  exact continuous_finsetProd Finset.univ fun j _ ↦ ((EuclideanSpace.proj j).continuous).pow _

private lemma continuousAt_condWeight_of_regular {𝒳 : Type*} [MeasurableSpace 𝒳]
    {d J : ℕ} {𝒞 Η : Fin J → Type*} {𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η}
    {κ : Kernel (EuclideanSpace ℝ (Fin d)) (𝒳 × ℝ)} {xStar : 𝒳}
    (hCtx : IsContextKernelRegularAt 𝒟 κ xStar) :
    ContinuousAt (𝒟.condWeight κ xStar) (𝒟.chart xStar) := by
  rcases hCtx.locally_lipschitz with ⟨L, hL, δ, hδ, hLip⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min δ (ε / (L + 1)), lt_min hδ (div_pos hε (by linarith)), fun u hu ↦ ?_⟩
  rw [Real.dist_eq]
  have h1 : ‖u - 𝒟.chart xStar‖ < δ := lt_of_lt_of_le (by rwa [← dist_eq_norm]) (min_le_left _ _)
  have h2 : ‖u - 𝒟.chart xStar‖ < ε / (L + 1) :=
    lt_of_lt_of_le (by rwa [← dist_eq_norm]) (min_le_right _ _)
  calc
    |𝒟.condWeight κ xStar u - 𝒟.condWeight κ xStar (𝒟.chart xStar)|
      ≤ L * ‖u - 𝒟.chart xStar‖ := hLip u h1
    _ ≤ (L + 1) * ‖u - 𝒟.chart xStar‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left h2 (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

private lemma condWeight_bounds {𝒳 : Type*} [MeasurableSpace 𝒳]
    {d J : ℕ} {𝒞 Η : Fin J → Type*} {𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η}
    {κ : Kernel (EuclideanSpace ℝ (Fin d)) (𝒳 × ℝ)} [IsMarkovKernel κ]
    {xStar : 𝒳} (hCtx : IsContextKernelRegularAt 𝒟 κ xStar) :
    ∃ Wbar ≥ 0, ∀ u, 0 ≤ 𝒟.condWeight κ xStar u ∧ 𝒟.condWeight κ xStar u ≤ Wbar := by
  rcases hCtx.exists_weight_bound with ⟨Wbar, hW_nonneg, hW_bdd⟩
  refine ⟨Wbar, hW_nonneg, fun u ↦ ⟨?_, ?_⟩⟩
  · rw [DecomposedKernel.condWeight_apply]; exact integral_nonneg fun xy ↦ (hW_bdd xStar xy.1).1
  · rw [DecomposedKernel.condWeight_apply]
    simpa [probReal_univ] using integral_mono_of_nonneg
      (Eventually.of_forall fun xy : 𝒳 × ℝ ↦ (hW_bdd xStar xy.1).1)
      (integrable_const (μ := κ u) Wbar)
      (Eventually.of_forall fun xy : 𝒳 × ℝ ↦ (hW_bdd xStar xy.1).2)

private lemma exists_local_fZ_bound {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {d p J : ℕ} {𝒞 Η : Fin J → Type*} {P : Measure Ω}
    {X : ℕ → Ω → 𝒳} {Y : ℕ → Ω → ℝ} {X₀ : Ω → 𝒳} {Y₀ : Ω → ℝ}
    {𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η} {κ : Kernel (EuclideanSpace ℝ (Fin d)) (𝒳 × ℝ)}
    {fZ : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : 𝒳}
    (hData : IsDesignSmoothAt (p := p) P X Y X₀ Y₀ 𝒟 κ fZ xStar) :
    ∃ r > 0, ∃ B ≥ 0, ∃ U, IsOpen U ∧ 𝒟.chart xStar ∈ U ∧
      ContinuousOn fZ U ∧ ∀ u ∈ Metric.closedBall (𝒟.chart xStar) r, fZ u ≤ B := by
  rcases hData.exists_local_smooth with ⟨U, hU_open, hzU, hfZ_cont, _, _⟩
  rcases Metric.isOpen_iff.mp hU_open (𝒟.chart xStar) hzU with ⟨δ, hδ, hBall⟩
  have hSub := (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hBall
  rcases (isCompact_closedBall (𝒟.chart xStar) (δ / 2)).bddAbove_image
      (hfZ_cont.mono hSub) with ⟨C, hC⟩
  exact ⟨δ / 2, half_pos hδ, max C 0, le_max_right C 0, U, hU_open, hzU, hfZ_cont,
    fun u hu ↦ (hC ⟨u, hu, rfl⟩).trans (le_max_left C 0)⟩

private lemma eventually_rescaled_support_subset {d : ℕ}
    {H : ℕ → Matrix (Fin d) (Fin d) ℝ} (z : EuclideanSpace ℝ (Fin d)) {R r : ℝ}
    (Ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hH_det : ∀ n, IsUnit (H n).det)
    (hH_norm : Tendsto (fun n ↦ bandwidthOpNorm (H n)) atTop (𝓝 0))
    (hSupp : ∀ t, R < ‖t‖ → Ψ t = 0) (hr : 0 < r) :
    ∀ᶠ n in atTop, ∀ u, u ∉ Metric.closedBall z r → Ψ (applyMatrix (H n)⁻¹ (u - z)) = 0 := by
  have hR1 : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  refine (hH_norm.eventually (gt_mem_nhds (div_pos hr hR1))).mono fun n hn u hu ↦ ?_
  rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hu
  set t := applyMatrix (H n)⁻¹ (u - z)
  refine hSupp t ?_
  by_contra! ht
  have h1 : ‖u - z‖ = ‖applyMatrix (H n) t‖ := by
    simp only [t, applyMatrix_inv_cancel_right (hH_det n)]
  have h2 := (norm_applyMatrix_le (H n) t).trans
    (mul_le_mul_of_nonneg_left (ht.trans (le_max_left R 1)) (bandwidthOpNorm_nonneg (H n)))
  have h3 : bandwidthOpNorm (H n) * max R 1 < r := by
    simpa [div_mul_cancel₀ r hR1.ne'] using mul_lt_mul_of_pos_right hn hR1
  linarith

private lemma integrable_rescaled_compose {d : ℕ} {Ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΨ : Integrable Ψ volume) {H : Matrix (Fin d) (Fin d) ℝ} (hH : IsUnit H.det)
    (z : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun u ↦ Ψ (applyMatrix H⁻¹ (u - z))) volume := by
  let e : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
    { toFun := fun t ↦ z + applyMatrix H t
      invFun := fun u ↦ applyMatrix H⁻¹ (u - z)
      left_inv := fun t ↦ by simp [applyMatrix_inv_cancel_left hH]
      right_inv := fun u ↦ by simp [applyMatrix_inv_cancel_right hH]
      continuous_toFun := continuous_const.add (applyMatrixHomeomorph hH).continuous
      continuous_invFun :=
        (applyMatrixHomeomorph hH).symm.continuous.comp (continuous_id.sub continuous_const) }
  have hMapVol : Measure.map e volume =
      ENNReal.ofReal |H.det|⁻¹ • (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    have hMeasMat : Measurable (applyMatrix H) := (applyMatrixHomeomorph hH).continuous.measurable
    have hMeasAdd : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ z + v) := measurable_const_add z
    have he : (e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
        (fun v ↦ z + v) ∘ applyMatrix H := rfl
    rw [he, ← Measure.map_map hMeasAdd hMeasMat, map_applyMatrix_volume hH,
      Measure.map_smul _ hMeasAdd.aemeasurable, map_add_left_eq_self]
  have hComp : (fun u ↦ Ψ (applyMatrix H⁻¹ (u - z))) ∘ e.toMeasurableEquiv = Ψ := by
    ext t; exact congrArg Ψ (e.left_inv t)
  have hMapInt : Integrable (fun u ↦ Ψ (applyMatrix H⁻¹ (u - z))) (Measure.map e volume) := by
    change Integrable (fun u ↦ Ψ (applyMatrix H⁻¹ (u - z))) (Measure.map e.toMeasurableEquiv volume)
    rw [integrable_map_equiv, hComp]; exact hΨ
  rw [hMapVol] at hMapInt
  have hPos : (0 : ℝ≥0∞) < ENNReal.ofReal |H.det|⁻¹ :=
    ENNReal.ofReal_pos.mpr (inv_pos.mpr (abs_pos.mpr hH.ne_zero))
  have hSmul := hMapInt.smul_measure (ENNReal.inv_ne_top.mpr hPos.ne')
  rwa [← smul_assoc, smul_eq_mul, ENNReal.inv_mul_cancel hPos.ne' ENNReal.ofReal_ne_top,
    one_smul] at hSmul

private lemma measurable_applyMatrix_sub {d : ℕ} (z : EuclideanSpace ℝ (Fin d))
    (H : Matrix (Fin d) (Fin d) ℝ) :
    Measurable fun u : EuclideanSpace ℝ (Fin d) ↦ applyMatrix H⁻¹ (u - z) := by
  have h1 : Continuous (applyMatrix H⁻¹) := by
    simpa only [applyMatrix_def] using (Matrix.toEuclideanLin H⁻¹).continuous_of_finiteDimensional
  exact (h1.comp (continuous_id.sub continuous_const)).measurable

private lemma measurable_prod_rescaled_kernel_mul {𝒳 : Type*} [MeasurableSpace 𝒳]
    {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (H : Matrix (Fin d) (Fin d) ℝ)
    {Ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hΨ : Measurable Ψ) {g : 𝒳 → ℝ} (hg : Measurable g) :
    Measurable (Function.uncurry fun (u : EuclideanSpace ℝ (Fin d)) (xy : 𝒳 × ℝ) ↦
      Ψ (applyMatrix H⁻¹ (u - z)) * g xy.1) :=
  (hΨ.comp ((measurable_applyMatrix_sub z H).comp measurable_fst)).mul
    (hg.comp (measurable_fst.comp measurable_snd))

private noncomputable def momentTerm {𝒳 : Type*} {d J : ℕ} {𝒞 Η : Fin J → Type*}
    (p : ℕ) (𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η) (H : Matrix (Fin d) (Fin d) ℝ)
    (xStar : 𝒳) (α γ : MultiIndex d p) (x : 𝒳) : ℝ :=
  𝒟.baseKernel (applyMatrix H⁻¹ (𝒟.chart x - 𝒟.chart xStar)) * 𝒟.contextWeight xStar x *
    monomialBasis d p (applyMatrix H⁻¹ (𝒟.chart x - 𝒟.chart xStar)) α *
    monomialBasis d p (applyMatrix H⁻¹ (𝒟.chart x - 𝒟.chart xStar)) γ

private lemma measurable_momentTerm {𝒳 : Type*} [MeasurableSpace 𝒳]
    {d p J : ℕ} {𝒞 Η : Fin J → Type*} {𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η}
    {κ : Kernel (EuclideanSpace ℝ (Fin d)) (𝒳 × ℝ)} {xStar : 𝒳}
    (hMeasChart : Measurable 𝒟.chart) (hMeasK₀ : Measurable 𝒟.baseKernel)
    (hCtx : IsContextKernelRegularAt 𝒟 κ xStar)
    (H : Matrix (Fin d) (Fin d) ℝ) (α γ : MultiIndex d p) :
    Measurable (momentTerm p 𝒟 H xStar α γ) := by
  have hLin := (measurable_applyMatrix_sub (𝒟.chart xStar) H).comp hMeasChart
  exact (((hMeasK₀.comp hLin).mul hCtx.measurable_weight).mul
    ((continuous_monomialBasis α).measurable.comp hLin)).mul
    ((continuous_monomialBasis γ).measurable.comp hLin)

private lemma integrable_sq_monomial_baseKernel {d p : ℕ}
    {K₀ : EuclideanSpace ℝ (Fin d) → ℝ} {H : ℕ → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsEuclideanKernelRegular p K₀ H) (hSupp : HasCompactSupport K₀)
    (α γ : MultiIndex d p) :
    Integrable (fun t ↦ (monomialBasis d p t α * monomialBasis d p t γ * K₀ t) ^ 2) volume := by
  have hPowInt := (hK.integrable_norm_pow_mul hSupp (2 * (α.degree + γ.degree))).2
  have hMeas : Measurable fun t : EuclideanSpace ℝ (Fin d) ↦
      (monomialBasis d p t α * monomialBasis d p t γ * K₀ t) ^ 2 :=
    (((continuous_monomialBasis α).measurable.mul
      (continuous_monomialBasis γ).measurable).mul hK.measurable_K₀).pow_const 2
  refine hPowInt.mono hMeas.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  have h1 := abs_monomialBasis_le t α
  have h2 := abs_monomialBasis_le t γ
  rw [Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg t) _) (sq_nonneg _))]
  calc
    (monomialBasis d p t α * monomialBasis d p t γ * K₀ t) ^ 2
      = (|monomialBasis d p t α| * |monomialBasis d p t γ|) ^ 2 * (K₀ t) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, sq_abs, sq_abs]
    _ ≤ (‖t‖ ^ α.degree * ‖t‖ ^ γ.degree) ^ 2 * (K₀ t) ^ 2 := by gcongr
    _ = ‖t‖ ^ (2 * (α.degree + γ.degree)) * (K₀ t) ^ 2 := by
        rw [← pow_add, ← pow_mul, mul_comm (α.degree + γ.degree) 2]

section MomentConvergence

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] {d p J : ℕ} {𝒞 Η : Fin J → Type*}
  {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → 𝒳} {Y : ℕ → Ω → ℝ} {X₀ : Ω → 𝒳}
  {Y₀ : Ω → ℝ} {𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η} {κ : Kernel (EuclideanSpace ℝ (Fin d)) (𝒳 × ℝ)}
  [IsMarkovKernel κ] {fZ : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : 𝒳}
  {H : ℕ → Matrix (Fin d) (Fin d) ℝ}

private lemma eventually_integrable_rescaled_kernel_mul
    (hData : IsDesignSmoothAt (p := p) P X Y X₀ Y₀ 𝒟 κ fZ xStar)
    (hK : IsEuclideanKernelRegular p 𝒟.baseKernel H) (hSupp : HasCompactSupport 𝒟.baseKernel)
    {Ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hΨ_meas : Measurable Ψ)
    (hΨ_int : Integrable Ψ volume) (hΨ_vanish : ∀ t, 𝒟.baseKernel t = 0 → Ψ t = 0)
    {g : 𝒳 → ℝ} (hg_meas : Measurable g) {C : ℝ} (hC : 0 ≤ C) (hg_bdd : ∀ x, |g x| ≤ C) :
    ∀ᶠ n in atTop, Integrable (fun ω ↦
      Ψ (applyMatrix (H n)⁻¹ (𝒟.chart (X₀ ω) - 𝒟.chart xStar)) * g (X₀ ω)) P := by
  rcases exists_norm_bound_of_hasCompactSupport hSupp with ⟨R, _, hZero⟩
  rcases exists_local_fZ_bound hData with ⟨r, hr_pos, B, hB, _, _, _, _, hfZ_bdd⟩
  have hEvSupp := eventually_rescaled_support_subset (𝒟.chart xStar) Ψ hK.isUnit_det_H
    hK.tendsto_opNorm_zero (fun t ht ↦ hΨ_vanish t (hZero t ht)) hr_pos
  let μZ : Measure (EuclideanSpace ℝ (Fin d)) :=
    volume.withDensity fun u ↦ ENNReal.ofReal (fZ u)
  have hProbZ : IsProbabilityMeasure μZ :=
    (hData.hasLaw_Z.isProbabilityMeasure_iff).mp inferInstance
  have hLawProd := hData.hasLaw_Z.prodMk_of_hasCondDistrib hData.hasCondDistrib
  refine hEvSupp.mono fun n hSupp_u ↦ ?_
  let Φ : EuclideanSpace ℝ (Fin d) → 𝒳 × ℝ → ℝ := fun u xy ↦
    Ψ (applyMatrix (H n)⁻¹ (u - 𝒟.chart xStar)) * g xy.1
  have hMeasProd := measurable_prod_rescaled_kernel_mul (𝒟.chart xStar) (H n) hΨ_meas hg_meas
  have hIntProd : Integrable (Function.uncurry Φ) (μZ ⊗ₘ κ) := by
    rw [Measure.integrable_compProd_iff hMeasProd.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun u ↦ ?_, ?_⟩
    · refine (integrable_const (C * |Ψ (applyMatrix (H n)⁻¹ (u - 𝒟.chart xStar))|)).mono
        (hMeasProd.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Eventually.of_forall fun xy ↦ ?_)
      dsimp only [Function.uncurry, Φ]
      rw [Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg (mul_nonneg hC (abs_nonneg _)), mul_comm C]
      exact mul_le_mul_of_nonneg_left (hg_bdd xy.1) (abs_nonneg _)
    · have hμZ : μZ = volume.withDensity fun u ↦ ((Real.toNNReal (fZ u) : ℝ≥0) : ℝ≥0∞) := rfl
      rw [hμZ, integrable_withDensity_iff_integrable_coe_smul hData.measurable_fZ.real_toNNReal]
      have hBddVol := (integrable_rescaled_compose hΨ_int.abs (hK.isUnit_det_H n)
        (𝒟.chart xStar)).const_mul (B * C)
      refine hBddVol.mono ?_ (Eventually.of_forall fun u ↦ ?_)
      · refine (hData.measurable_fZ.real_toNNReal.coe_nnreal_real.smul ?_).aestronglyMeasurable
        exact (hMeasProd.stronglyMeasurable.norm.integral_kernel_prod_right).measurable
      · rw [smul_eq_mul, Real.coe_toNNReal (fZ u) (hData.fZ_nonneg u), Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (hData.fZ_nonneg u), abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
          Real.norm_of_nonneg (mul_nonneg (mul_nonneg hB hC) (abs_nonneg _))]
        have hInner : ∫ xy, ‖Function.uncurry Φ (u, xy)‖ ∂(κ u) ≤
            C * |Ψ (applyMatrix (H n)⁻¹ (u - 𝒟.chart xStar))| := by
          have hStep := integral_mono_of_nonneg
            (Eventually.of_forall fun xy : 𝒳 × ℝ ↦ norm_nonneg (Function.uncurry Φ (u, xy)))
            (integrable_const (μ := κ u) (C * |Ψ (applyMatrix (H n)⁻¹ (u - 𝒟.chart xStar))|))
            (Eventually.of_forall fun xy : 𝒳 × ℝ ↦ ?_)
          · simpa [probReal_univ] using hStep
          · dsimp only [Function.uncurry, Φ]
            rw [Real.norm_eq_abs, abs_mul, mul_comm C]
            exact mul_le_mul_of_nonneg_left (hg_bdd xy.1) (abs_nonneg _)
        by_cases hu : u ∈ Metric.closedBall (𝒟.chart xStar) r
        · calc
            fZ u * ∫ xy, ‖_‖ ∂(κ u) ≤ B * (C * _) :=
              mul_le_mul (hfZ_bdd u hu) hInner (integral_nonneg fun _ ↦ norm_nonneg _) hB
            _ = B * C * _ := by ring
        · have hZeroInt : ∫ xy, ‖Function.uncurry Φ (u, xy)‖ ∂(κ u) = 0 := by
            dsimp only [Function.uncurry, Φ]; simp [hSupp_u u hu]
          rw [hZeroInt, mul_zero]; exact mul_nonneg (mul_nonneg hB hC) (abs_nonneg _)
  exact hLawProd.integrable_comp hIntProd

omit [IsProbabilityMeasure P] [IsMarkovKernel κ] in
private lemma measurable_sampleScaledMomentMatrix
    (hData : IsDesignSmoothAt (p := p) P X Y X₀ Y₀ 𝒟 κ fZ xStar)
    (hMeasK₀ : Measurable 𝒟.baseKernel) (hCtx : IsContextKernelRegularAt 𝒟 κ xStar) (n : ℕ) :
    Measurable (sampleScaledMomentMatrix p 𝒟 H X xStar n) := by
  rw [Matrix.measurable_iff]
  intro α γ
  simp_rw [sampleScaledMomentMatrix_apply]
  exact Measurable.const_mul (Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ ↦
    (measurable_momentTerm hData.measurable_chart hMeasK₀ hCtx (H n) α γ).comp
      (hData.measurable_X i.1)) _

private lemma eventually_memLp_sampleScaledMomentMatrix
    (hData : IsDesignSmoothAt (p := p) P X Y X₀ Y₀ 𝒟 κ fZ xStar)
    (hK : IsEuclideanKernelRegular p 𝒟.baseKernel H) (hCtx : IsContextKernelRegularAt 𝒟 κ xStar)
    (hSupp : HasCompactSupport 𝒟.baseKernel) (α γ : MultiIndex d p) :
    ∀ᶠ n in atTop, MemLp (fun ω ↦ sampleScaledMomentMatrix p 𝒟 H X xStar n ω α γ) 2 P := by
  rcases hCtx.exists_weight_bound with ⟨Wbar, _, hW_bdd⟩
  let Ψsq : EuclideanSpace ℝ (Fin d) → ℝ := fun t ↦
    (monomialBasis d p t α * monomialBasis d p t γ * 𝒟.baseKernel t) ^ 2
  have hΨ_meas : Measurable Ψsq :=
    (((continuous_monomialBasis α).measurable.mul
      (continuous_monomialBasis γ).measurable).mul hK.measurable_K₀).pow_const 2
  have hEvInt := eventually_integrable_rescaled_kernel_mul hData hK hSupp hΨ_meas
    (integrable_sq_monomial_baseKernel hK hSupp α γ)
    (fun t ht ↦ by simp only [Ψsq, ht, mul_zero, zero_pow two_ne_zero])
    (hCtx.measurable_weight.pow_const 2) (sq_nonneg Wbar) fun x ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hW_bdd xStar x).1 (hW_bdd xStar x).2 2
  refine hEvInt.mono fun n hInt₂₀ ↦ ?_
  have hΦsq_meas := measurable_prod_rescaled_kernel_mul (𝒟.chart xStar) (H n) hΨ_meas
    (hCtx.measurable_weight.pow_const 2)
  have hTermMemLp : ∀ i : Fin n, MemLp (fun ω ↦ momentTerm p 𝒟 (H n) xStar α γ (X i ω)) 2 P := by
    intro i
    have hMeasT : Measurable fun ω ↦ momentTerm p 𝒟 (H n) xStar α γ (X (↑i) ω) :=
      (measurable_momentTerm hData.measurable_chart hK.measurable_K₀ hCtx (H n) α γ).comp
        (hData.measurable_X i)
    rw [memLp_two_iff_integrable_sq hMeasT.aestronglyMeasurable]
    exact ((hData.integral_sample_eq hΦsq_meas hInt₂₀ i).2.1).congr
      (Eventually.of_forall fun ω ↦ by simp only [momentTerm, Ψsq]; ring)
  have hSum := memLp_finsetSum Finset.univ fun i _ ↦ hTermMemLp i
  have hEqS : (fun ω ↦ sampleScaledMomentMatrix p 𝒟 H X xStar n ω α γ) =
      fun ω ↦ ((n : ℝ) * |(H n).det|)⁻¹ * ∑ i : Fin n, momentTerm p 𝒟 (H n) xStar α γ (X i ω) := by
    ext ω; simp only [sampleScaledMomentMatrix_apply, momentTerm]
  rw [hEqS]; exact hSum.const_mul _

/-- Entrywise expectation convergence `𝔼[S_n] → q_{x★}(z) M_0`. -/
theorem tendsto_expect_sampleScaledMomentMatrix
    (hData : IsDesignSmoothAt (p := p) P X Y X₀ Y₀ 𝒟 κ fZ xStar)
    (hK : IsEuclideanKernelRegular p 𝒟.baseKernel H) (hCtx : IsContextKernelRegularAt 𝒟 κ xStar)
    (hSupp : HasCompactSupport 𝒟.baseKernel) (α γ : MultiIndex d p) :
    Tendsto (fun n ↦ ∫ ω, sampleScaledMomentMatrix p 𝒟 H X xStar n ω α γ ∂P) atTop
      (𝓝 (𝒟.effectiveDensity κ fZ xStar (𝒟.chart xStar) *
        kernelMomentMatrix d p 𝒟.baseKernel α γ)) := by
  rcases exists_local_fZ_bound hData with ⟨r, hr_pos, B₁, hB₁, U, hU_open, hzU, hfZ_cont, hfZ_bdd⟩
  rcases condWeight_bounds hCtx with ⟨Wbar, _, hW_bdd⟩
  rcases hCtx.exists_weight_bound with ⟨W₀, hW₀, hW₀_bdd⟩
  let Ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun t ↦
    monomialBasis d p t α * monomialBasis d p t γ * 𝒟.baseKernel t
  have hΨ_meas : Measurable Ψ :=
    (((continuous_monomialBasis α).measurable.mul (continuous_monomialBasis γ).measurable).mul
      hK.measurable_K₀)
  have hEvInt := eventually_integrable_rescaled_kernel_mul hData hK hSupp hΨ_meas
    (hK.integrable_M₀ α γ) (fun t ht ↦ by simp only [Ψ, ht, mul_zero])
    hCtx.measurable_weight hW₀ fun x ↦
      (abs_of_nonneg (hW₀_bdd xStar x).1).symm ▸ (hW₀_bdd xStar x).2
  have hEvEq : ∀ᶠ n in atTop,
      (∫ ω, sampleScaledMomentMatrix p 𝒟 H X xStar n ω α γ ∂P) =
        ∫ u, |(H n).det|⁻¹ * Ψ (applyMatrix (H n)⁻¹ (u - 𝒟.chart xStar)) *
          𝒟.effectiveDensity κ fZ xStar u := by
    refine (hEvInt.and (eventually_ge_atTop 1)).mono fun n ⟨hInt₀, hn1⟩ ↦ ?_
    let Φ : EuclideanSpace ℝ (Fin d) → 𝒳 × ℝ → ℝ := fun u xy ↦
      Ψ (applyMatrix (H n)⁻¹ (u - 𝒟.chart xStar)) * 𝒟.contextWeight xStar xy.1
    have hΦ_meas := measurable_prod_rescaled_kernel_mul (𝒟.chart xStar) (H n) hΨ_meas
      hCtx.measurable_weight
    have hSample := fun i : Fin n ↦ hData.integral_sample_eq hΦ_meas hInt₀ i
    have hPerm : ∀ ω, sampleScaledMomentMatrix p 𝒟 H X xStar n ω α γ =
        ((n : ℝ) * |(H n).det|)⁻¹ * ∑ i : Fin n, Φ (𝒟.chart (X i ω)) (X i ω, Y i ω) := fun ω ↦ by
      simp only [sampleScaledMomentMatrix_apply, Φ, Ψ]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [hPerm]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ (hSample i).2.1]
    simp_rw [fun i ↦ (hSample i).2.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hScale : ((n : ℝ) * |(H n).det|)⁻¹ * (n : ℝ) = |(H n).det|⁻¹ := by
      rw [mul_inv, mul_comm ((n : ℝ)⁻¹), mul_assoc, inv_mul_cancel₀ hn_ne, mul_one]
    rw [← mul_assoc, hScale, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [show ∫ xy, Φ u xy ∂(κ u) =
        Ψ (applyMatrix (H n)⁻¹ (u - 𝒟.chart xStar)) * 𝒟.condWeight κ xStar u by
      simp only [Φ, DecomposedKernel.condWeight_apply, integral_const_mul],
      DecomposedKernel.effectiveDensity_apply]
    ring
  refine Tendsto.congr' (hEvEq.mono fun n hn ↦ hn.symm) ?_
  rcases exists_norm_bound_of_hasCompactSupport hSupp with ⟨R, _, hZero⟩
  have hEq_q : 𝒟.effectiveDensity κ fZ xStar = fun u ↦ fZ u * 𝒟.condWeight κ xStar u := by
    ext u; rw [DecomposedKernel.effectiveDensity_apply]
  have hCont_q : ContinuousAt (𝒟.effectiveDensity κ fZ xStar) (𝒟.chart xStar) := by
    rw [hEq_q]
    exact (hfZ_cont.continuousAt (hU_open.mem_nhds hzU)).mul
      (continuousAt_condWeight_of_regular hCtx)
  have hMeas_q : AEStronglyMeasurable (𝒟.effectiveDensity κ fZ xStar) volume := by
    rw [hEq_q]
    exact (hData.measurable_fZ.mul
      (𝒟.measurable_condWeight κ hCtx.measurable_weight)).aestronglyMeasurable
  have hBdd_q : ∀ u ∈ Metric.ball (𝒟.chart xStar) r,
      |𝒟.effectiveDensity κ fZ xStar u| ≤ B₁ * Wbar := fun u hu ↦ by
    rw [DecomposedKernel.effectiveDensity_apply, abs_mul, abs_of_nonneg (hData.fZ_nonneg u),
      abs_of_nonneg (hW_bdd u).1]
    exact mul_le_mul (hfZ_bdd u (Metric.ball_subset_closedBall hu)) (hW_bdd u).2 (hW_bdd u).1 hB₁
  simpa only [kernelMomentMatrix_apply] using
    tendsto_integral_rescaled_of_continuousAt (Ψ := Ψ) (R := R) (hK.integrable_M₀ α γ)
      (fun t ht ↦ by simp only [Ψ, hZero t ht, mul_zero]) hK.isUnit_det_H hK.tendsto_opNorm_zero
      hMeas_q Metric.isOpen_ball (Metric.mem_ball_self hr_pos) hBdd_q hCont_q

/-- Variance rate `Var(S_n(α, γ)) = O((n |det H_n|)⁻¹)`. -/
theorem isBigO_var_sampleScaledMomentMatrix
    (hData : IsDesignSmoothAt (p := p) P X Y X₀ Y₀ 𝒟 κ fZ xStar)
    (hK : IsEuclideanKernelRegular p 𝒟.baseKernel H) (hCtx : IsContextKernelRegularAt 𝒟 κ xStar)
    (hSupp : HasCompactSupport 𝒟.baseKernel) (α γ : MultiIndex d p) :
    (fun n ↦ ∫ ω, (sampleScaledMomentMatrix p 𝒟 H X xStar n ω α γ -
        ∫ ω', sampleScaledMomentMatrix p 𝒟 H X xStar n ω' α γ ∂P) ^ 2 ∂P)
      =O[atTop] (fun n : ℕ ↦ ((n : ℝ) * |(H n).det|)⁻¹) := by
  rcases exists_norm_bound_of_hasCompactSupport hSupp with ⟨R, _, hZero⟩
  rcases exists_local_fZ_bound hData with ⟨r, hr_pos, B, hB, _, _, _, _, hfZ_bdd⟩
  rcases hCtx.exists_weight_bound with ⟨Wbar, _, hW_bdd⟩
  let Ψsq : EuclideanSpace ℝ (Fin d) → ℝ := fun t ↦
    (monomialBasis d p t α * monomialBasis d p t γ * 𝒟.baseKernel t) ^ 2
  have hΨ_meas : Measurable Ψsq :=
    (((continuous_monomialBasis α).measurable.mul
      (continuous_monomialBasis γ).measurable).mul hK.measurable_K₀).pow_const 2
  have hIntΨ₂ := integrable_sq_monomial_baseKernel hK hSupp α γ
  have hEvSupp := eventually_rescaled_support_subset (R := R) (𝒟.chart xStar) Ψsq
    hK.isUnit_det_H hK.tendsto_opNorm_zero
    (fun t ht ↦ by simp only [Ψsq, hZero t ht, mul_zero, zero_pow two_ne_zero]) hr_pos
  have hEvInt := eventually_integrable_rescaled_kernel_mul hData hK hSupp hΨ_meas hIntΨ₂
    (fun t ht ↦ by simp only [Ψsq, ht, mul_zero, zero_pow two_ne_zero])
    (hCtx.measurable_weight.pow_const 2) (sq_nonneg Wbar) fun x ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hW_bdd xStar x).1 (hW_bdd xStar x).2 2
  let C : ℝ := B * Wbar ^ 2 * ∫ t, Ψsq t
  rw [isBigO_iff]
  refine ⟨C, ((hEvInt.and hEvSupp).and (eventually_ge_atTop 1)).mono
    fun n ⟨⟨hInt₂₀, hSupp_u⟩, hn1⟩ ↦ ?_⟩
  have hMeasS : Measurable fun ω ↦ sampleScaledMomentMatrix p 𝒟 H X xStar n ω α γ :=
    (Matrix.measurable_iff.mp
      (measurable_sampleScaledMomentMatrix hData hK.measurable_K₀ hCtx n)) α γ
  rw [← variance_eq_integral hMeasS.aemeasurable]
  let U : Fin n → Ω → ℝ := fun i ω ↦ momentTerm p 𝒟 (H n) xStar α γ (X i ω)
  have hMeasTerm := measurable_momentTerm hData.measurable_chart hK.measurable_K₀ hCtx (H n) α γ
  have hMeasU : ∀ i : Fin n, Measurable (U i) := fun i ↦ hMeasTerm.comp (hData.measurable_X i)
  let Φsq : EuclideanSpace ℝ (Fin d) → 𝒳 × ℝ → ℝ := fun u xy ↦
    Ψsq (applyMatrix (H n)⁻¹ (u - 𝒟.chart xStar)) * (𝒟.contextWeight xStar xy.1) ^ 2
  have hΦsq_meas := measurable_prod_rescaled_kernel_mul (𝒟.chart xStar) (H n) hΨ_meas
    (hCtx.measurable_weight.pow_const 2)
  have hMemLpU : ∀ i : Fin n, MemLp (U i) 2 P := fun i ↦ by
    rw [memLp_two_iff_integrable_sq (hMeasU i).aestronglyMeasurable]
    exact ((hData.integral_sample_eq hΦsq_meas hInt₂₀ i).2.1).congr
      (Eventually.of_forall fun ω ↦ by simp only [U, momentTerm, Ψsq]; ring)
  have hVarSum :
      Var[fun ω ↦ sampleScaledMomentMatrix p 𝒟 H X xStar n ω α γ; P] =
        ((n : ℝ) * |(H n).det|)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, cov[U i, U j; P] := by
    have hEqS : (fun ω ↦ sampleScaledMomentMatrix p 𝒟 H X xStar n ω α γ) =
        fun ω ↦ ((n : ℝ) * |(H n).det|)⁻¹ * ∑ i : Fin n, U i ω := by
      ext ω; simp only [sampleScaledMomentMatrix_apply, U, momentTerm]
    rw [hEqS, variance_const_mul, variance_fun_sum hMemLpU]
  have hCovZero : ∀ i j : Fin n, i ≠ j → cov[U i, U j; P] = 0 := fun i j hij ↦ by
    have hg : Measurable (fun xy : 𝒳 × ℝ ↦ momentTerm p 𝒟 (H n) xStar α γ xy.1) :=
      hMeasTerm.comp measurable_fst
    exact ((hData.iid_indep.indepFun (Fin.val_ne_of_ne hij)).comp hg hg).covariance_eq_zero
      (hMemLpU i) (hMemLpU j)
  have hVarDiag : ∀ i : Fin n, Var[U i; P] ≤ |(H n).det| * C := fun i ↦ by
    refine (variance_le_expectation_sq (hMeasU i).aestronglyMeasurable).trans ?_
    have hEqU : (U i ^ 2 : Ω → ℝ) = fun ω ↦ Φsq (𝒟.chart (X i ω)) (X i ω, Y i ω) := by
      ext ω; simp only [Pi.pow_apply, U, momentTerm, Φsq, Ψsq]; ring
    rw [hEqU, (hData.integral_sample_eq hΦsq_meas hInt₂₀ i).2.2]
    have hBddVol := (integrable_rescaled_compose hIntΨ₂ (hK.isUnit_det_H n)
      (𝒟.chart xStar)).const_mul (B * Wbar ^ 2)
    have hMono : ∫ u, (∫ xy, Φsq u xy ∂(κ u)) * fZ u ≤
        ∫ u, B * Wbar ^ 2 * Ψsq (applyMatrix (H n)⁻¹ (u - 𝒟.chart xStar)) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun u ↦
        mul_nonneg (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
          (hData.fZ_nonneg u)) hBddVol (Eventually.of_forall fun u ↦ ?_)
      have hInner : ∫ xy, Φsq u xy ∂(κ u) ≤
          Wbar ^ 2 * Ψsq (applyMatrix (H n)⁻¹ (u - 𝒟.chart xStar)) := by
        refine (integral_mono_of_nonneg
          (Eventually.of_forall fun _ : 𝒳 × ℝ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
          (integrable_const (μ := κ u)
            (Wbar ^ 2 * Ψsq (applyMatrix (H n)⁻¹ (u - 𝒟.chart xStar))))
          (Eventually.of_forall fun xy : 𝒳 × ℝ ↦ ?_)).trans_eq (by simp [probReal_univ])
        dsimp only [Φsq]; rw [mul_comm (Ψsq _)]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (hW_bdd xStar xy.1).1 (hW_bdd xStar xy.1).2 2) (sq_nonneg _)
      dsimp only
      by_cases hu : u ∈ Metric.closedBall (𝒟.chart xStar) r
      · calc
          (∫ xy, Φsq u xy ∂(κ u)) * fZ u ≤ (Wbar ^ 2 * Ψsq _) * B :=
            mul_le_mul hInner (hfZ_bdd u hu) (hData.fZ_nonneg u)
              (mul_nonneg (sq_nonneg Wbar) (sq_nonneg _))
          _ = B * Wbar ^ 2 * Ψsq _ := by ring
      · have hZeroInt : ∫ xy, Φsq u xy ∂(κ u) = 0 := by simp [Φsq, hSupp_u u hu]
        rw [hZeroInt, zero_mul]; exact mul_nonneg (mul_nonneg hB (sq_nonneg Wbar)) (sq_nonneg _)
    have hChg := integral_rescaled_applyMatrix_inv (hK.isUnit_det_H n) (𝒟.chart xStar)
      (fun t _ ↦ Ψsq t)
    have hDetPos : 0 < |(H n).det| := abs_pos.mpr (hK.isUnit_det_H n).ne_zero
    have hΨ_eq :
        ∫ u, Ψsq (applyMatrix (H n)⁻¹ (u - 𝒟.chart xStar)) = |(H n).det| * ∫ t, Ψsq t := by
      rw [integral_const_mul] at hChg
      calc
        ∫ u, Ψsq (applyMatrix (H n)⁻¹ (u - 𝒟.chart xStar))
          = |(H n).det| *
              (|(H n).det|⁻¹ * ∫ u, Ψsq (applyMatrix (H n)⁻¹ (u - 𝒟.chart xStar))) := by
            rw [← mul_assoc, mul_inv_cancel₀ hDetPos.ne', one_mul]
        _ = |(H n).det| * ∫ t, Ψsq t := by rw [hChg]
    calc
      ∫ u, (∫ xy, Φsq u xy ∂(κ u)) * fZ u ≤
          ∫ u, B * Wbar ^ 2 * Ψsq (applyMatrix (H n)⁻¹ (u - 𝒟.chart xStar)) := hMono
      _ = B * Wbar ^ 2 * ∫ u, Ψsq (applyMatrix (H n)⁻¹ (u - 𝒟.chart xStar)) :=
          integral_const_mul _ _
      _ = |(H n).det| * C := by dsimp [C]; rw [hΨ_eq]; ring
  have hDiagSum : ∑ i : Fin n, ∑ j : Fin n, cov[U i, U j; P] = ∑ i : Fin n, Var[U i; P] :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_eq_single i (fun j _ hji ↦ hCovZero i j hji.symm)
        (fun hi ↦ absurd (Finset.mem_univ i) hi), covariance_self (hMeasU i).aemeasurable]
  have hNhPos : 0 < (n : ℝ) * |(H n).det| :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (abs_pos.mpr (hK.isUnit_det_H n).ne_zero)
  rw [Real.norm_of_nonneg (variance_nonneg _ _), Real.norm_of_nonneg (inv_nonneg.mpr hNhPos.le),
    hVarSum, hDiagSum]
  calc
    ((n : ℝ) * |(H n).det|)⁻¹ ^ 2 * ∑ i : Fin n, Var[U i; P]
      ≤ ((n : ℝ) * |(H n).det|)⁻¹ ^ 2 * ∑ _i : Fin n, |(H n).det| * C :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hVarDiag i) (sq_nonneg _)
    _ = C * ((n : ℝ) * |(H n).det|)⁻¹ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hNhPos.ne']

/-- Mean-squared error convergence `𝔼[(S_n(α, γ) - q_{x★}(z) M_0(α, γ))^2] → 0`. -/
theorem tendsto_mse_sampleScaledMomentMatrix
    (hData : IsDesignSmoothAt (p := p) P X Y X₀ Y₀ 𝒟 κ fZ xStar)
    (hK : IsEuclideanKernelRegular p 𝒟.baseKernel H) (hCtx : IsContextKernelRegularAt 𝒟 κ xStar)
    (hSupp : HasCompactSupport 𝒟.baseKernel) (α γ : MultiIndex d p) :
    Tendsto (fun n ↦ ∫ ω, (sampleScaledMomentMatrix p 𝒟 H X xStar n ω α γ -
        𝒟.effectiveDensity κ fZ xStar (𝒟.chart xStar) *
          kernelMomentMatrix d p 𝒟.baseKernel α γ) ^ 2 ∂P) atTop (𝓝 0) := by
  let μ : ℝ := 𝒟.effectiveDensity κ fZ xStar (𝒟.chart xStar) *
    kernelMomentMatrix d p 𝒟.baseKernel α γ
  have hEvDecomp : ∀ᶠ n in atTop,
      (∫ ω, (sampleScaledMomentMatrix p 𝒟 H X xStar n ω α γ - μ) ^ 2 ∂P) =
        (∫ ω, (sampleScaledMomentMatrix p 𝒟 H X xStar n ω α γ -
            ∫ ω', sampleScaledMomentMatrix p 𝒟 H X xStar n ω' α γ ∂P) ^ 2 ∂P) +
          (∫ ω', sampleScaledMomentMatrix p 𝒟 H X xStar n ω' α γ ∂P - μ) ^ 2 := by
    refine (eventually_memLp_sampleScaledMomentMatrix hData hK hCtx hSupp α γ).mono
      fun n hnMem ↦ ?_
    let Yn : Ω → ℝ := fun ω ↦ sampleScaledMomentMatrix p 𝒟 H X xStar n ω α γ
    let μn : ℝ := ∫ ω', Yn ω' ∂P
    have hCenterMem : MemLp (fun ω ↦ Yn ω - μn) 2 P := hnMem.sub (memLp_const μn)
    have hSqInt := (memLp_two_iff_integrable_sq hCenterMem.aestronglyMeasurable).mp hCenterMem
    have hLinInt := (hCenterMem.integrable one_le_two).const_mul (2 * (μn - μ))
    have hSumInt : Integrable (fun ω ↦ (Yn ω - μn) ^ 2 + 2 * (μn - μ) * (Yn ω - μn)) P :=
      hSqInt.add hLinInt
    have hConstInt : Integrable (fun _ : Ω ↦ (μn - μ) ^ 2) P := integrable_const _
    have hCrossZero : ∫ ω, 2 * (μn - μ) * (Yn ω - μn) ∂P = 0 := by
      rw [integral_const_mul, integral_sub (hnMem.integrable one_le_two) (integrable_const μn),
        integral_const, probReal_univ, one_smul, sub_self, mul_zero]
    have hExpand : ∫ ω, (Yn ω - μ) ^ 2 ∂P =
        ∫ ω, ((Yn ω - μn) ^ 2 + 2 * (μn - μ) * (Yn ω - μn)) + (μn - μ) ^ 2 ∂P :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ by ring)
    rw [hExpand, integral_add hSumInt hConstInt, integral_add hSqInt hLinInt, hCrossZero, add_zero,
      integral_const, probReal_univ, one_smul]
  refine Tendsto.congr' (hEvDecomp.mono fun n hn ↦ hn.symm) ?_
  have hVarZero := (isBigO_var_sampleScaledMomentMatrix hData hK hCtx hSupp α γ).trans_tendsto
    (tendsto_inv_atTop_zero.comp hK.tendsto_nh_top)
  have hExp : Tendsto (fun n ↦ ∫ ω', sampleScaledMomentMatrix p 𝒟 H X xStar n ω' α γ ∂P) atTop
      (𝓝 μ) := tendsto_expect_sampleScaledMomentMatrix hData hK hCtx hSupp α γ
  have hBiasZero :
      Tendsto (fun n ↦ (∫ ω', sampleScaledMomentMatrix p 𝒟 H X xStar n ω' α γ ∂P - μ) ^ 2)
        atTop (𝓝 0) := by
    simpa only [sub_self, zero_pow two_ne_zero] using
      (hExp.sub (tendsto_const_nhds (x := μ))).pow 2
  simpa only [add_zero] using hVarZero.add hBiasZero

/-- Convergence in probability `S_n → q_{x★}(z) M_0` in matrix sup-norm. -/
theorem tendstoInMeasure_sampleScaledMomentMatrix
    (hData : IsDesignSmoothAt (p := p) P X Y X₀ Y₀ 𝒟 κ fZ xStar)
    (hK : IsEuclideanKernelRegular p 𝒟.baseKernel H) (hCtx : IsContextKernelRegularAt 𝒟 κ xStar)
    (hSupp : HasCompactSupport 𝒟.baseKernel) :
    TendstoInMeasure P (sampleScaledMomentMatrix p 𝒟 H X xStar) atTop
      (fun _ ↦ 𝒟.effectiveDensity κ fZ xStar (𝒟.chart xStar) •
        kernelMomentMatrix d p 𝒟.baseKernel) := by
  let L : Matrix (MultiIndex d p) (MultiIndex d p) ℝ :=
    𝒟.effectiveDensity κ fZ xStar (𝒟.chart xStar) • kernelMomentMatrix d p 𝒟.baseKernel
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hEvMemLp : ∀ᶠ n in atTop, ∀ α γ : MultiIndex d p,
      MemLp (fun ω ↦ sampleScaledMomentMatrix p 𝒟 H X xStar n ω α γ) 2 P :=
    eventually_all.mpr fun α ↦ eventually_all.mpr fun γ ↦
      eventually_memLp_sampleScaledMomentMatrix hData hK hCtx hSupp α γ
  have hBound : ∀ᶠ n in atTop,
      P {ω | ε ≤ dist (sampleScaledMomentMatrix p 𝒟 H X xStar n ω) L} ≤
        ENNReal.ofReal (∑ α : MultiIndex d p, ∑ γ : MultiIndex d p,
          (ε ^ 2)⁻¹ * ∫ ω, (sampleScaledMomentMatrix p 𝒟 H X xStar n ω α γ - L α γ) ^ 2 ∂P) := by
    refine hEvMemLp.mono fun n hn ↦ ?_
    have hSub : {ω | ε ≤ dist (sampleScaledMomentMatrix p 𝒟 H X xStar n ω) L} ⊆
        ⋃ α : MultiIndex d p, ⋃ γ : MultiIndex d p,
          {ω | ε ^ 2 ≤ (sampleScaledMomentMatrix p 𝒟 H X xStar n ω α γ - L α γ) ^ 2} := by
      intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]; by_contra! hAll
      have hLt : dist (sampleScaledMomentMatrix p 𝒟 H X xStar n ω) L < ε := by
        rw [dist_eq_norm, Matrix.norm_lt_iff hε]
        intro α γ
        exact (abs_lt_of_sq_lt_sq' (by simpa [sq_abs] using hAll α γ) hε.le).2
      exact (not_le_of_gt hLt) hω
    have hUnion : P {ω | ε ≤ dist (sampleScaledMomentMatrix p 𝒟 H X xStar n ω) L} ≤
        ∑ α : MultiIndex d p, ∑ γ : MultiIndex d p,
          P {ω | ε ^ 2 ≤ (sampleScaledMomentMatrix p 𝒟 H X xStar n ω α γ - L α γ) ^ 2} := by
      refine (measure_mono hSub).trans ((measure_iUnion_le _).trans ?_)
      rw [tsum_fintype]
      exact Finset.sum_le_sum fun α _ ↦ (measure_iUnion_le _).trans (by rw [tsum_fintype])
    refine hUnion.trans ?_
    have hEach : ∀ α γ : MultiIndex d p,
        P {ω | ε ^ 2 ≤ (sampleScaledMomentMatrix p 𝒟 H X xStar n ω α γ - L α γ) ^ 2} ≤
          ENNReal.ofReal
            ((ε ^ 2)⁻¹ * ∫ ω, (sampleScaledMomentMatrix p 𝒟 H X xStar n ω α γ - L α γ) ^ 2 ∂P) := by
      intro α γ
      have hMemSub := (hn α γ).sub (memLp_const (L α γ))
      have hSqInt := (memLp_two_iff_integrable_sq hMemSub.aestronglyMeasurable).mp hMemSub
      have hMarkov := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
        hSqInt (ε ^ 2)
      rw [← ofReal_measureReal (measure_ne_top P _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← mul_le_mul_iff_right₀ (pow_pos hε 2)]
      calc
        ε ^ 2 * P.real {ω | ε ^ 2 ≤ (sampleScaledMomentMatrix p 𝒟 H X xStar n ω α γ - L α γ) ^ 2}
          ≤ ∫ ω, (sampleScaledMomentMatrix p 𝒟 H X xStar n ω α γ - L α γ) ^ 2 ∂P := hMarkov
        _ = ε ^ 2 *
              ((ε ^ 2)⁻¹ * ∫ ω, (sampleScaledMomentMatrix p 𝒟 H X xStar n ω α γ - L α γ) ^ 2 ∂P) :=
            by field_simp [hε.ne']
    have hNonneg : ∀ α γ : MultiIndex d p, 0 ≤
        (ε ^ 2)⁻¹ * ∫ ω, (sampleScaledMomentMatrix p 𝒟 H X xStar n ω α γ - L α γ) ^ 2 ∂P :=
      fun _ _ ↦ mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (integral_nonneg fun _ ↦ sq_nonneg _)
    calc
      ∑ α : MultiIndex d p, ∑ γ : MultiIndex d p,
          P {ω | ε ^ 2 ≤ (sampleScaledMomentMatrix p 𝒟 H X xStar n ω α γ - L α γ) ^ 2}
        ≤ ∑ α : MultiIndex d p, ∑ γ : MultiIndex d p, ENNReal.ofReal
            ((ε ^ 2)⁻¹ * ∫ ω, (sampleScaledMomentMatrix p 𝒟 H X xStar n ω α γ - L α γ) ^ 2 ∂P) :=
          Finset.sum_le_sum fun α _ ↦ Finset.sum_le_sum fun γ _ ↦ hEach α γ
      _ = ENNReal.ofReal (∑ α : MultiIndex d p, ∑ γ : MultiIndex d p,
            (ε ^ 2)⁻¹ * ∫ ω, (sampleScaledMomentMatrix p 𝒟 H X xStar n ω α γ - L α γ) ^ 2 ∂P) := by
          simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun γ _ ↦ hNonneg _ γ)]
          rw [← ENNReal.ofReal_sum_of_nonneg (fun α _ ↦ Finset.sum_nonneg fun γ _ ↦ hNonneg α γ)]
  have hLimReal : Tendsto (fun n ↦ ∑ α : MultiIndex d p, ∑ γ : MultiIndex d p,
      (ε ^ 2)⁻¹ * ∫ ω, (sampleScaledMomentMatrix p 𝒟 H X xStar n ω α γ - L α γ) ^ 2 ∂P)
      atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _α : MultiIndex d p, ∑ _γ : MultiIndex d p, (0 : ℝ) by simp]
    refine tendsto_finsetSum Finset.univ fun α _ ↦ tendsto_finsetSum Finset.univ fun γ _ ↦ ?_
    simpa [L, mul_zero] using
      (tendsto_mse_sampleScaledMomentMatrix hData hK hCtx hSupp α γ).const_mul ((ε ^ 2)⁻¹)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using ENNReal.tendsto_ofReal hLimReal) (Eventually.of_forall fun _ ↦ zero_le)
    hBound

/-- Under local positivity `0 < γ_{x★}(z)`, the probability that `S_n` is nonsingular converges
to `1`. -/
theorem tendsto_prob_isUnit_sampleScaledMomentMatrix
    (hData : IsDesignSmoothAt (p := p) P X Y X₀ Y₀ 𝒟 κ fZ xStar)
    (hK : IsEuclideanKernelRegular p 𝒟.baseKernel H) (hCtx : IsContextKernelRegularAt 𝒟 κ xStar)
    (hSupp : HasCompactSupport 𝒟.baseKernel) (hPos : IsContextWeightPositiveAt 𝒟 κ xStar) :
    Tendsto (fun n ↦ P {ω | IsUnit (sampleScaledMomentMatrix p 𝒟 H X xStar n ω).det})
      atTop (𝓝 1) := by
  let L : Matrix (MultiIndex d p) (MultiIndex d p) ℝ :=
    𝒟.effectiveDensity κ fZ xStar (𝒟.chart xStar) • kernelMomentMatrix d p 𝒟.baseKernel
  have hqPos : 0 < 𝒟.effectiveDensity κ fZ xStar (𝒟.chart xStar) := by
    rw [DecomposedKernel.effectiveDensity_apply]
    exact mul_pos hData.fZ_pos ((isContextWeightPositiveAt_iff_pos 𝒟 κ xStar).mp hPos)
  have hDetNe : L.det ≠ 0 := by
    dsimp [L]; rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hqPos.ne') hK.isUnit_det_M₀.ne_zero
  have hSetOpen : {A : Matrix (MultiIndex d p) (MultiIndex d p) ℝ | IsUnit A.det} =
      (fun A : Matrix (MultiIndex d p) (MultiIndex d p) ℝ ↦ A.det) ⁻¹' {y | y ≠ 0} := by
    ext A; exact isUnit_iff_ne_zero
  have hOpen : IsOpen {A : Matrix (MultiIndex d p) (MultiIndex d p) ℝ | IsUnit A.det} := by
    rw [hSetOpen]; exact isOpen_ne.preimage continuous_id.matrix_det
  rcases Metric.isOpen_iff.mp hOpen L (isUnit_iff_ne_zero.mpr hDetNe) with ⟨ε, hε, hBall⟩
  have hTend := (tendstoInMeasure_iff_dist.mp
    (tendstoInMeasure_sampleScaledMomentMatrix hData hK hCtx hSupp)) ε hε
  have hComplZero :
      Tendsto (fun n ↦ P {ω | ¬ IsUnit (sampleScaledMomentMatrix p 𝒟 H X xStar n ω).det})
        atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hTend
      (fun _ ↦ zero_le) (fun n ↦ measure_mono fun ω hω ↦ ?_)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra! hLt
    exact hω (hBall (Metric.mem_ball.mpr hLt))
  have hMeasSet :
      ∀ n, MeasurableSet {ω | IsUnit (sampleScaledMomentMatrix p 𝒟 H X xStar n ω).det} :=
    fun n ↦ by
      have hSetMeas : {ω | IsUnit (sampleScaledMomentMatrix p 𝒟 H X xStar n ω).det} =
          (fun A : Matrix (MultiIndex d p) (MultiIndex d p) ℝ ↦ A.det) ∘
            sampleScaledMomentMatrix p 𝒟 H X xStar n ⁻¹' {(0 : ℝ)}ᶜ := by
        ext ω; simp [isUnit_iff_ne_zero]
      rw [hSetMeas]
      exact (measurableSet_singleton (0 : ℝ)).compl.preimage
        (continuous_id.matrix_det.measurable.comp
          (measurable_sampleScaledMomentMatrix hData hK.measurable_K₀ hCtx n))
  have hEq : ∀ n,
      P {ω | IsUnit (sampleScaledMomentMatrix p 𝒟 H X xStar n ω).det} =
        1 - P {ω | ¬ IsUnit (sampleScaledMomentMatrix p 𝒟 H X xStar n ω).det} := fun n ↦ by
    simpa [Set.compl_ofPred] using prob_compl_eq_one_sub (μ := P) (hMeasSet n).compl
  simp_rw [hEq]
  simpa using ENNReal.Tendsto.sub tendsto_const_nhds hComplZero (Or.inl ENNReal.one_ne_top)

end MomentConvergence

end Papers.arxiv_2604_25237
