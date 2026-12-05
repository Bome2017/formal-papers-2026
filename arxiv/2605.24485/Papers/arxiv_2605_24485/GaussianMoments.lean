/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qin Li, Sixu Li, Eitan Tadmor, Emmanuel
   Trélat, "Optimal drift optimizer for non-convex optimization", arXiv:2605.24485,
   https://arxiv.org/abs/2605.24485v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_24485.Assumptions

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Calculus.Gradient
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.TaylorIntegral
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.Derivatives

/-!
# Multidimensional Gaussian Moments and Heat-Kernel Compact Bounds

Helper foundations for Section 3.3 (`Proposition \ref{laplace_prop}`,
`Corollary \ref{laplace_covariance}`) of Qin Li, Sixu Li, Eitan Tadmor, and Emmanuel Trélat,
*Optimal drift optimizer for non-convex optimization* (`arXiv:2605.24485`).

## Main declarations

Inside `namespace Papers.arxiv_2605_24485`:

* `integrable_norm_pow_mul_exp_neg_half_quadForm`: integrability of polynomial Gaussian moments.
* `integral_exp_neg_half_quadForm`: `∫ exp(-1/2 zᵀ H z) = (2π)^{d/2} / √(det H)`.
* `integral_coord_mul_coord_mul_exp_neg_half_quadForm`: second Gaussian moment
  `∫ z_i z_j exp(-1/2 zᵀ H z) = ((2π)^{d/2} / √(det H)) H⁻¹_{ij}`.
* `exists_diffHeatKernel_compact_bounds`, `coord_diff_mul_diffHeatKernel_bounds`: uniform `C^2`
  and global second-moment bounds for `G_{T-t}(x - y)` on compact sets `K ⊆ [0, T) × ℝ^d`.

## Source correspondence

Read against `LLTT_optimal_optimizer.tex` (`arXiv:2605.24485`):
* Supporting Gaussian integral and heat-kernel estimates for Section 3.3 (`lines 1091–1165`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_24485

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set Topology
open scoped Convolution ENNReal InnerProductSpace Matrix NNReal ProbabilityTheory
open scoped RealInnerProductSpace

/-! ### 1. Multidimensional Gaussian Integrals (Private Helpers) -/

section GaussianHelpers

variable {d : ℕ}

/-- Spectral diagonalization of `zᵀ H z` in the orthonormal eigenbasis of `H.IsHermitian`. -/
private lemma isHermitian_quadForm_eigen_sum {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) (z : EuclideanSpace ℝ (Fin d)) :
    z.ofLp ⬝ᵥ (H *ᵥ z.ofLp) =
      ∑ m : Fin d, (hH.eigenvalues m) * (hH.eigenvectorBasis.repr z m) ^ 2 := by
  classical
  set b := hH.eigenvectorBasis
  set μ := hH.eigenvalues
  have hz : z = ∑ m : Fin d, b.repr z m • b m := (b.sum_repr z).symm
  have hHz : H *ᵥ z.ofLp = ∑ m : Fin d, (b.repr z m * μ m) • (b m).ofLp := by
    conv_lhs => rw [hz]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Matrix.mulVec_sum, Matrix.mulVec_smul]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [hH.mulVec_eigenvectorBasis m, mul_smul]
  have hz_ofLp : z.ofLp = ∑ m : Fin d, b.repr z m • (b m).ofLp := by
    conv_lhs => rw [hz]; simp only [WithLp.ofLp_sum, WithLp.ofLp_smul]
  conv_lhs => arg 1; rw [hz_ofLp]
  conv_lhs => arg 2; rw [hHz]
  simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  have horth : ∀ m n : Fin d,
      ∑ i : Fin d, (b m).ofLp i * (b n).ofLp i = if m = n then 1 else 0 := fun m n ↦ by
    have hin : ⟪b m, b n⟫_ℝ = if m = n then 1 else 0 := by
      by_cases hmn : m = n
      · subst hmn; simp [b.orthonormal.1 m]
      · simp [hmn, b.orthonormal.2 hmn]
    simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] using hin
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_comm]
  have hinner : ∀ n : Fin d,
      ∑ i : Fin d, (b.repr z n * (b n).ofLp i) * ((b.repr z m * μ m) * (b m).ofLp i) =
        if n = m then b.repr z n * (b.repr z m * μ m) else 0 := fun n ↦ by
    have hprod : ∑ i : Fin d, (b.repr z n * (b n).ofLp i) * ((b.repr z m * μ m) * (b m).ofLp i) =
        (b.repr z n * (b.repr z m * μ m)) * ∑ i : Fin d, (b n).ofLp i * (b m).ofLp i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hprod, horth n m]; split_ifs <;> ring
  rw [Finset.sum_congr rfl fun n _ ↦ hinner n]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring

/-- Coercive lower bound `c * ‖z‖² ≤ zᵀ H z` for a positive definite matrix `H`. -/
theorem exists_posDef_quadForm_lower_bound {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) :
    ∃ c > 0, ∀ z : EuclideanSpace ℝ (Fin d), c * ‖z‖ ^ 2 ≤ z.ofLp ⬝ᵥ (H *ᵥ z.ofLp) := by
  classical
  set b := hH.isHermitian.eigenvectorBasis
  set μ := hH.isHermitian.eigenvalues
  by_cases hd : d = 0
  · subst hd; exact ⟨1, zero_lt_one, fun z ↦ by simp [Subsingleton.elim z 0]⟩
  · have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
      Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero hd))
    refine ⟨Finset.univ.inf' hne μ, (Finset.lt_inf'_iff hne).2 fun i _ ↦ hH.eigenvalues_pos i,
      fun z ↦ ?_⟩
    rw [isHermitian_quadForm_eigen_sum hH.isHermitian z]
    have hnorm : ‖z‖ ^ 2 = ∑ m : Fin d, (b.repr z m) ^ 2 := by
      rw [← LinearIsometryEquiv.norm_map b.repr z, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    rw [hnorm, Finset.mul_sum]
    exact Finset.sum_le_sum fun m _ ↦
      mul_le_mul_of_nonneg_right (Finset.inf'_le μ (Finset.mem_univ m)) (sq_nonneg _)

/-- Every polynomial moment `‖z‖^p * exp (-1/2 zᵀ H z)` is integrable for `H.PosDef`. -/
theorem integrable_norm_pow_mul_exp_neg_half_quadForm {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) (p : ℕ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      ‖z‖ ^ p * Real.exp (-(1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (H *ᵥ z.ofLp)))) := by
  obtain ⟨c, hc, hlow⟩ := exists_posDef_quadForm_lower_bound hH
  set t : ℝ := (2 * c)⁻¹
  obtain ⟨C, _, hC⟩ :=
    TauCeti.exists_one_add_norm_pow_mul_heatKernel_le (E := EuclideanSpace ℝ (Fin d))
      (by positivity : 0 < t) p
  set K : ℝ := (4 * π * t) ^ ((d : ℝ) / 2) * C
  have hint : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ K * TauCeti.heatKernel (2 * t) z) :=
    (TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ (Fin d)) (by positivity)).const_mul K
  have hofLp : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp) :=
    PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)
  have hcont : Continuous fun z : EuclideanSpace ℝ (Fin d) ↦
      ‖z‖ ^ p * Real.exp (-(1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (H *ᵥ z.ofLp))) :=
    (continuous_norm.pow p).mul (Real.continuous_exp.comp
      (continuous_const.mul (hofLp.dotProduct (continuous_const.matrix_mulVec hofLp))))
  refine hint.mono' hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [norm_of_nonneg (by positivity)]
  have hexp_le : Real.exp (-(1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (H *ᵥ z.ofLp))) ≤
      (4 * π * t) ^ ((d : ℝ) / 2) * TauCeti.heatKernel t z := by
    rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]
    have harg : -‖z‖ ^ 2 / (4 * t) = -(c / 2) * ‖z‖ ^ 2 := by simp only [t]; field_simp; norm_num
    have hpow : (4 * π * t) ^ ((d : ℝ) / 2) * (4 * π * t) ^ (-(d : ℝ) / 2) = 1 := by
      rw [neg_div, Real.rpow_neg (by positivity), mul_inv_cancel₀ (by positivity)]
    rw [harg, ← mul_assoc, hpow, one_mul]; exact Real.exp_le_exp.2 (by nlinarith [hlow z])
  calc ‖z‖ ^ p * Real.exp (-(1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (H *ᵥ z.ofLp)))
      ≤ (1 + ‖z‖) ^ p * ((4 * π * t) ^ ((d : ℝ) / 2) * TauCeti.heatKernel t z) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) (by linarith) p) hexp_le
          (Real.exp_pos _).le (by positivity)
    _ = (4 * π * t) ^ ((d : ℝ) / 2) * ((1 + ‖z‖) ^ p * TauCeti.heatKernel t z) := by ring
    _ ≤ (4 * π * t) ^ ((d : ℝ) / 2) * (C * TauCeti.heatKernel (2 * t) z) :=
        mul_le_mul_of_nonneg_left (hC z) (by positivity)
    _ = K * TauCeti.heatKernel (2 * t) z := by simp only [K]; ring

/-- 1D odd Gaussian moment `∫ t : ℝ, t * exp (-a * t^2) = 0`. -/
private lemma integral_mul_exp_neg_mul_sq (a : ℝ) : ∫ t : ℝ, t * Real.exp (-a * t ^ 2) = 0 := by
  let e : ℝ ≃ₗᵢ[ℝ] ℝ := LinearIsometryEquiv.neg ℝ
  have hodd := e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding
    (fun t : ℝ ↦ t * Real.exp (-a * t ^ 2))
  have hneg : (fun t : ℝ ↦ (-t) * Real.exp (-a * (-t) ^ 2)) =
      fun t : ℝ ↦ -(t * Real.exp (-a * t ^ 2)) := funext fun t ↦ by simp only [neg_sq]; ring
  rw [show (fun t ↦ e t * Real.exp (-a * (e t) ^ 2)) =
    fun t ↦ (-t) * Real.exp (-a * (-t) ^ 2) from rfl, hneg, integral_neg] at hodd
  linarith

/-- 1D second Gaussian moment `∫ t : ℝ, t^2 * exp (-a * t^2) = (2 * a)⁻¹ * √(π / a)`. -/
private lemma integral_sq_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    ∫ t : ℝ, t ^ 2 * Real.exp (-a * t ^ 2) = (2 * a)⁻¹ * Real.sqrt (π / a) := by
  have hint0 : Integrable fun t : ℝ ↦ Real.exp (-a * t ^ 2) := integrable_exp_neg_mul_sq ha
  have hint2 : Integrable fun t : ℝ ↦ t ^ 2 * Real.exp (-a * t ^ 2) :=
    (integrable_rpow_mul_exp_neg_mul_sq ha (s := 2) (by norm_num)).congr
      (ae_of_all _ fun t ↦ by norm_cast)
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s * Real.exp (-a * s ^ 2))
      (Real.exp (-a * t ^ 2) - 2 * a * (t ^ 2 * Real.exp (-a * t ^ 2))) t := fun t ↦ by
    refine ((hasDerivAt_id t).mul (((hasDerivAt_pow 2 t).const_mul (-a)).exp)).congr_deriv ?_
    dsimp only [Pi.mul_def, id_eq]; norm_num; ring
  have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have htop : Tendsto (fun t : ℝ ↦ t * Real.exp (-a * t ^ 2)) atTop (𝓝 0) :=
    ((rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg ha 1).trans_tendsto hexp_lim).congr'
      (Eventually.of_forall fun t ↦ by dsimp only; rw [Real.rpow_one])
  have hbot : Tendsto (fun t : ℝ ↦ t * Real.exp (-a * t ^ 2)) atBot (𝓝 0) := by
    rw [← neg_zero]
    exact ((htop.comp tendsto_neg_atBot_atTop).neg).congr'
      (Eventually.of_forall fun t ↦ by dsimp only [Function.comp_apply, Pi.neg_apply]; ring_nf)
  have hftc :=
    integral_of_hasDerivAt_of_tendsto hderiv (hint0.sub (hint2.const_mul (2 * a))) hbot htop
  rw [sub_self, integral_sub hint0 (hint2.const_mul (2 * a)), integral_const_mul,
    integral_gaussian] at hftc
  have hmul : (2 * a) * ∫ t : ℝ, t ^ 2 * Real.exp (-a * t ^ 2) = Real.sqrt (π / a) := by linarith
  calc ∫ t : ℝ, t ^ 2 * Real.exp (-a * t ^ 2)
      = (2 * a)⁻¹ * ((2 * a) * ∫ t : ℝ, t ^ 2 * Real.exp (-a * t ^ 2)) :=
        (inv_mul_cancel_left₀ (by positivity : 2 * a ≠ 0) _).symm
    _ = (2 * a)⁻¹ * Real.sqrt (π / a) := by rw [hmul]

/-- Product identity `∏ m, √(π / (μ m / 2)) = (2π)^{d/2} / √(det H)`. -/
private lemma prod_sqrt_pi_div_half_eigenvalues {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) :
    ∏ m : Fin d, Real.sqrt (π / (hH.isHermitian.eigenvalues m / 2)) =
      (2 * π) ^ ((d : ℝ) / 2) / Real.sqrt H.det := by
  set μ := hH.isHermitian.eigenvalues
  have hμ : ∀ m : Fin d, 0 < μ m := hH.eigenvalues_pos
  have hterm : ∀ m : Fin d, Real.sqrt (π / (μ m / 2)) = Real.sqrt (2 * π) / Real.sqrt (μ m) :=
    fun m ↦ by rw [show π / (μ m / 2) = (2 * π) / μ m by field_simp [(hμ m).ne'],
      Real.sqrt_div (by positivity)]
  simp_rw [hterm]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf
  · rw [hH.isHermitian.det_eq_prod_eigenvalues]
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      (Real.sqrt_prod (Finset.univ : Finset (Fin d)) (fun m _ ↦ (hμ m).le)).symm

/-- Change of variables into the orthonormal eigenbasis coordinates `Fin d → ℝ`. -/
private lemma integral_comp_eigenvectorBasis {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) (Φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ z : EuclideanSpace ℝ (Fin d), Φ z =
      ∫ u : Fin d → ℝ, Φ (∑ m : Fin d, u m • hH.eigenvectorBasis m) := by
  set b := hH.eigenvectorBasis
  have hmp1 := b.repr.symm.measurePreserving.integral_comp
    b.repr.symm.toHomeomorph.measurableEmbedding Φ
  have hmp2 :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin d)).symm.integral_comp
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding (fun w ↦ Φ (b.repr.symm w))
  rw [← hmp1, ← hmp2]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp]
  congr 1; rw [b.repr.symm_apply_eq]; ext m; rw [map_sum]; simp [b.repr_self, Pi.single_apply]

/-- Multidimensional Gaussian normalization integral
`∫ exp (-1/2 zᵀ H z) = (2π)^{d/2} / √(det H)`. -/
theorem integral_exp_neg_half_quadForm {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) :
    ∫ z : EuclideanSpace ℝ (Fin d), Real.exp (-(1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (H *ᵥ z.ofLp))) =
      (2 * π) ^ ((d : ℝ) / 2) / Real.sqrt H.det := by
  set b := hH.isHermitian.eigenvectorBasis
  set μ := hH.isHermitian.eigenvalues
  rw [integral_comp_eigenvectorBasis hH.isHermitian]
  have hrew : (fun u : Fin d → ℝ ↦ Real.exp (-(1 / 2 : ℝ) *
        ((∑ m : Fin d, u m • b m).ofLp ⬝ᵥ (H *ᵥ (∑ m : Fin d, u m • b m).ofLp)))) =
      fun u : Fin d → ℝ ↦ ∏ m : Fin d, Real.exp (-(μ m / 2) * (u m) ^ 2) := by
    ext u
    have hq := isHermitian_quadForm_eigen_sum hH.isHermitian (∑ m : Fin d, u m • b m)
    have hrepr : ∀ m : Fin d, hH.isHermitian.eigenvectorBasis.repr (∑ k : Fin d, u k • b k) m =
        u m := fun m ↦ by dsimp only [b]; rw [map_sum]; simp [Pi.single_apply]
    simp only [hrepr] at hq
    rw [hq, Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_congr rfl fun m _ ↦ by dsimp only [μ]; congr 1; ring
  change ∫ u : Fin d → ℝ, Real.exp (-(1 / 2 : ℝ) *
      ((∑ m : Fin d, u m • b m).ofLp ⬝ᵥ (H *ᵥ (∑ m : Fin d, u m • b m).ofLp))) = _
  rw [hrew, integral_fintype_prod_volume_eq_prod (fun m t ↦ Real.exp (-(μ m / 2) * t ^ 2))]
  simp_rw [integral_gaussian]
  exact prod_sqrt_pi_div_half_eigenvalues hH

/-- Odd-degree symmetry: `∫ z, Φ z = 0` whenever `Φ (-z) = -Φ z`. -/
theorem integral_eq_zero_of_odd (Φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hodd : ∀ z, Φ (-z) = -Φ z) : ∫ z : EuclideanSpace ℝ (Fin d), Φ z = 0 := by
  let e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := LinearIsometryEquiv.neg ℝ
  have heq : ∫ z : EuclideanSpace ℝ (Fin d), Φ (-z) = ∫ z, Φ z :=
    e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding Φ
  simp_rw [hodd, integral_neg] at heq; linarith

/-- Spectral inverse formula `H⁻¹ i j = ∑ m, (μ m)⁻¹ * (b m i) * (b m j)` for `H.PosDef`. -/
private lemma posDef_inv_apply_eq_sum_eigenvector {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) (i j : Fin d) :
    H⁻¹ i j = ∑ m : Fin d,
      (hH.isHermitian.eigenvalues m)⁻¹ * (hH.isHermitian.eigenvectorBasis m).ofLp i *
        (hH.isHermitian.eigenvectorBasis m).ofLp j := by
  set b := hH.isHermitian.eigenvectorBasis
  set μ := hH.isHermitian.eigenvalues
  set M : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun r s ↦ ∑ m : Fin d, (μ m)⁻¹ * (b m).ofLp r * (b m).ofLp s
  have hHM : H * M = 1 := by
    ext r s
    simp only [Matrix.mul_apply, M, Matrix.of_apply, Matrix.one_apply]
    have h1 : ∑ k : Fin d, H r k * ∑ m : Fin d, (μ m)⁻¹ * (b m).ofLp k * (b m).ofLp s =
        ∑ m : Fin d, (μ m)⁻¹ * (b m).ofLp s * (H *ᵥ (b m).ofLp) r := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ ↦ by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h1]
    have h2 : ∀ m : Fin d,
        (μ m)⁻¹ * (b m).ofLp s * (H *ᵥ (b m).ofLp) r = (b m).ofLp r * (b m).ofLp s := fun m ↦ by
      dsimp only [b, μ]
      rw [hH.isHermitian.mulVec_eigenvectorBasis m]; simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [(hH.eigenvalues_pos m).ne']
    simp_rw [h2]
    have hrepr : ∀ m : Fin d, b.repr (EuclideanSpace.single s (1 : ℝ)) m = (b m).ofLp s :=
      fun m ↦ by rw [b.repr_apply_apply, PiLp.inner_apply]; simp [RCLike.inner_apply, conj_trivial]
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp r)
      ((b.sum_repr (EuclideanSpace.single s (1 : ℝ))).symm)
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      hrepr, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply] at hval
    calc ∑ m : Fin d, (b m).ofLp r * (b m).ofLp s
        = ∑ m : Fin d, (b m).ofLp s * (b m).ofLp r := Finset.sum_congr rfl fun m _ ↦ by ring
      _ = if r = s then 1 else 0 := by simpa only [eq_comm] using hval.symm
  rw [Matrix.inv_eq_right_inv hHM]; rfl

private lemma integrable_finset_sum_pi {ι : Type*} (s : Finset ι)
    (g : ι → (Fin d → ℝ) → ℝ) (hg : ∀ i ∈ s, Integrable (g i)) :
    Integrable (fun u : Fin d → ℝ ↦ ∑ i ∈ s, g i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_pi {ι : Type*} (s : Finset ι)
    (g : ι → (Fin d → ℝ) → ℝ) (hg : ∀ i ∈ s, Integrable (g i)) :
    (∫ u : Fin d → ℝ, ∑ i ∈ s, g i u) = ∑ i ∈ s, ∫ u : Fin d → ℝ, g i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hg a (Finset.mem_insert_self a s))
      (integrable_finset_sum_pi s g fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

/-- Second Gaussian moment:
`∫ z, (z i * z j) * exp (-1/2 zᵀ H z) = ((2π)^{d/2} / √(det H)) * H⁻¹ i j`. -/
theorem integral_coord_mul_coord_mul_exp_neg_half_quadForm
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) (i j : Fin d) :
    ∫ z : EuclideanSpace ℝ (Fin d),
      (z i * z j) * Real.exp (-(1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (H *ᵥ z.ofLp))) =
        ((2 * π) ^ ((d : ℝ) / 2) / Real.sqrt H.det) * H⁻¹ i j := by
  classical
  set b := hH.isHermitian.eigenvectorBasis
  set μ := hH.isHermitian.eigenvalues
  have hμ : ∀ m : Fin d, 0 < μ m := hH.eigenvalues_pos
  rw [integral_comp_eigenvectorBasis hH.isHermitian]
  set E_u : (Fin d → ℝ) → ℝ := fun u ↦ ∏ k : Fin d, Real.exp (-(μ k / 2) * (u k) ^ 2)
  have hrew : (fun u : Fin d → ℝ ↦ ((∑ m : Fin d, u m • b m) i * (∑ n : Fin d, u n • b n) j) *
          Real.exp (-(1 / 2 : ℝ) *
            ((∑ m : Fin d, u m • b m).ofLp ⬝ᵥ (H *ᵥ (∑ m : Fin d, u m • b m).ofLp)))) =
      fun u : Fin d → ℝ ↦ ∑ m : Fin d, ∑ n : Fin d,
        ((b m).ofLp i * (b n).ofLp j) * (u m * u n * E_u u) := by
    ext u
    have hq := isHermitian_quadForm_eigen_sum hH.isHermitian (∑ m : Fin d, u m • b m)
    have hrepr : ∀ m : Fin d, hH.isHermitian.eigenvectorBasis.repr (∑ k : Fin d, u k • b k) m =
        u m := fun m ↦ by dsimp only [b]; rw [map_sum]; simp [Pi.single_apply]
    simp only [hrepr] at hq
    have hexp : Real.exp (-(1 / 2 : ℝ) *
          ((∑ m : Fin d, u m • b m).ofLp ⬝ᵥ (H *ᵥ (∑ m : Fin d, u m • b m).ofLp))) = E_u u := by
      rw [hq, Finset.mul_sum, Real.exp_sum]; dsimp only [E_u]
      exact Finset.prod_congr rfl fun k _ ↦ by dsimp only [μ]; congr 1; ring
    rw [hexp]; simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
  have hprod_id : ∀ (m n : Fin d) (u : Fin d → ℝ), u m * u n * E_u u = ∏ k : Fin d,
      ((if k = m then u k else 1) * (if k = n then u k else 1)) *
        Real.exp (-(μ k / 2) * (u k) ^ 2) := fun m n u ↦ by
    dsimp only [E_u]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
    simp [Finset.mem_univ]
  have hint_pair : ∀ m n : Fin d, Integrable fun u : Fin d → ℝ ↦ u m * u n * E_u u := by
    intro m n
    rw [funext (hprod_id m n)]
    refine Integrable.fintype_prod (f := fun (k : Fin d) (t : ℝ) ↦
      ((if k = m then t else 1) * (if k = n then t else 1)) * Real.exp (-(μ k / 2) * t ^ 2))
      fun k : Fin d ↦ ?_
    by_cases hkm : k = m <;> by_cases hkn : k = n
    · subst hkm; subst hkn
      simpa only [ite_true, ← sq, show ∀ t : ℝ, t ^ 2 = t ^ (2 : ℝ) by intro t; norm_cast] using
        integrable_rpow_mul_exp_neg_mul_sq (half_pos (hμ k)) (s := 2) (by norm_num)
    · subst hkm; simp only [hkn, ↓reduceIte, mul_one]
      exact integrable_mul_exp_neg_mul_sq (half_pos (hμ k))
    · subst hkn; simp only [hkm, ↓reduceIte, one_mul]
      exact integrable_mul_exp_neg_mul_sq (half_pos (hμ k))
    · simp only [hkm, hkn, ↓reduceIte, one_mul]
      exact integrable_exp_neg_mul_sq (half_pos (hμ k))
  have hint_pair_val : ∀ m n : Fin d, (∫ u : Fin d → ℝ, u m * u n * E_u u) =
      if m = n then (μ m)⁻¹ * ((2 * π) ^ ((d : ℝ) / 2) / Real.sqrt H.det) else 0 := by
    intro m n
    rw [funext (hprod_id m n), integral_fintype_prod_volume_eq_prod (fun (k : Fin d) (t : ℝ) ↦
      ((if k = m then t else 1) * (if k = n then t else 1)) * Real.exp (-(μ k / 2) * t ^ 2))]
    split_ifs with hmn
    · subst hmn
      have h1 : ∀ k : Fin d, (∫ t : ℝ, ((if k = m then t else 1) * (if k = m then t else 1)) *
            Real.exp (-(μ k / 2) * t ^ 2)) =
          (if k = m then (μ m)⁻¹ else 1) * Real.sqrt (π / (μ k / 2)) := fun k ↦ by
        split_ifs with hkm
        · subst hkm
          rw [show (fun t : ℝ ↦ (t * t) * Real.exp (-(μ k / 2) * t ^ 2)) =
            fun t ↦ t ^ 2 * Real.exp (-(μ k / 2) * t ^ 2) by ext t; ring,
            integral_sq_mul_exp_neg_mul_sq (half_pos (hμ k))]
          congr 1; field_simp [(hμ k).ne']
        · simp only [one_mul, integral_gaussian]
      rw [Finset.prod_congr rfl fun k _ ↦ h1 k, Finset.prod_mul_distrib, Finset.prod_ite_eq']
      simp only [Finset.mem_univ, ite_true]
      congr 1; exact prod_sqrt_pi_div_half_eigenvalues hH
    · refine Finset.prod_eq_zero (Finset.mem_univ m) ?_
      simp only [hmn, ↓reduceIte, mul_one, integral_mul_exp_neg_mul_sq]
  change ∫ u : Fin d → ℝ, ((∑ m : Fin d, u m • b m) i * (∑ n : Fin d, u n • b n) j) *
      Real.exp (-(1 / 2 : ℝ) *
        ((∑ m : Fin d, u m • b m).ofLp ⬝ᵥ (H *ᵥ (∑ m : Fin d, u m • b m).ofLp))) = _
  rw [hrew, integral_finset_sum_pi Finset.univ _ fun m _ ↦
    integrable_finset_sum_pi Finset.univ _ fun n _ ↦ (hint_pair m n).const_mul _]
  have hinner_int : ∀ m : Fin d,
      (∫ u : Fin d → ℝ, ∑ n : Fin d, ((b m).ofLp i * (b n).ofLp j) * (u m * u n * E_u u)) =
        ∑ n : Fin d, ((b m).ofLp i * (b n).ofLp j) * ∫ u : Fin d → ℝ, u m * u n * E_u u :=
    fun m ↦ by
      rw [integral_finset_sum_pi Finset.univ _ fun n _ ↦ (hint_pair m n).const_mul _]
      exact Finset.sum_congr rfl fun n _ ↦ integral_const_mul _ _
  rw [Finset.sum_congr rfl fun m _ ↦ hinner_int m]
  simp_rw [hint_pair_val, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [posDef_inv_apply_eq_sum_eigenvector hH i j, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

end GaussianHelpers

section HeatBounds

variable {d : ℕ}

/-- First and second spatial Fréchet derivatives of `y ↦ diffHeatKernel β r (x - y)`. -/
private lemma fderiv_diffHeatKernel_sub {β r : ℝ} (hβ : 0 < β) (hr : 0 < r)
    (x y v w : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun z ↦ diffHeatKernel β r (x - z)) y v =
      (1 / (2 * β * r)) * ⟪x - y, v⟫_ℝ * diffHeatKernel β r (x - y) ∧
    fderiv ℝ (fderiv ℝ (fun z ↦ diffHeatKernel β r (x - z))) y w v =
      (1 / (2 * β * r)) * (-⟪w, v⟫_ℝ * diffHeatKernel β r (x - y) +
        ⟪x - y, v⟫_ℝ * ((1 / (2 * β * r)) * ⟪x - y, w⟫_ℝ * diffHeatKernel β r (x - y))) := by
  have hbr : 0 < β * r := mul_pos hβ hr
  have hG_has : ∀ z, HasFDerivAt (fun u ↦ diffHeatKernel β r (x - u))
      (((1 / (2 * β * r)) * diffHeatKernel β r (x - z)) • innerSL ℝ (x - z)) z := by
    intro z
    have hsub : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d) ↦ x - u)
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) z := (hasFDerivAt_id z).const_sub x
    have hnorm : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖x - u‖ ^ 2)
        ((-2 : ℝ) • innerSL ℝ (x - z)) z := by
      refine hsub.norm_sq.congr_fderiv ?_
      ext u; simp; ring
    have harg : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d) ↦ -‖x - u‖ ^ 2 / (4 * (β * r)))
        ((1 / (2 * β * r)) • innerSL ℝ (x - z)) z := by
      refine ((hnorm.neg).mul_const ((4 * (β * r))⁻¹)).congr_fderiv ?_
      ext u; simp only [smul_apply, neg_apply, innerSL_apply_apply, smul_eq_mul]
      field_simp [hβ.ne', hr.ne']; ring
    have hexp : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d) ↦
        (4 * π * (β * r)) ^ (-(d : ℝ) / 2) * Real.exp (-‖x - u‖ ^ 2 / (4 * (β * r))))
        (((4 * π * (β * r)) ^ (-(d : ℝ) / 2) * Real.exp (-‖x - z‖ ^ 2 / (4 * (β * r))) *
          (1 / (2 * β * r))) • innerSL ℝ (x - z)) z := by
      have hcomp := ((Real.hasDerivAt_exp (-‖x - z‖ ^ 2 / (4 * (β * r)))).comp_hasFDerivAt z harg
        ).const_mul ((4 * π * (β * r)) ^ (-(d : ℝ) / 2))
      refine hcomp.congr_fderiv ?_
      ext u; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring
    have hfun : (fun u ↦ (4 * π * (β * r)) ^ (-(d : ℝ) / 2) *
        Real.exp (-‖x - u‖ ^ 2 / (4 * (β * r)))) = fun u ↦ diffHeatKernel β r (x - u) :=
      funext fun u ↦ (diffHeatKernel_apply β r (x - u)).symm
    rw [hfun, ← diffHeatKernel_apply, mul_comm _ (1 / (2 * β * r))] at hexp
    exact hexp
  have hfd1 : ∀ z, fderiv ℝ (fun u ↦ diffHeatKernel β r (x - u)) z =
      ((1 / (2 * β * r)) * diffHeatKernel β r (x - z)) • innerSL ℝ (x - z) :=
    fun z ↦ (hG_has z).fderiv
  refine ⟨?_, ?_⟩
  · rw [hfd1]; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring
  · have hfd1_eq : fderiv ℝ (fun z ↦ diffHeatKernel β r (x - z)) =
        (fun z ↦ (1 / (2 * β * r)) * diffHeatKernel β r (x - z)) •
          (fun z ↦ innerSL ℝ (x - z)) := funext hfd1
    have hsc_diff : HasFDerivAt (fun z ↦ (1 / (2 * β * r)) * diffHeatKernel β r (x - z))
        ((1 / (2 * β * r)) • (((1 / (2 * β * r)) * diffHeatKernel β r (x - y)) •
          innerSL ℝ (x - y))) y := (hG_has y).const_mul (1 / (2 * β * r))
    have hin_diff : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ innerSL ℝ (x - z))
        (-(innerSL ℝ).toContinuousLinearMap) y := by
      have hlin : (fun z : EuclideanSpace ℝ (Fin d) ↦ innerSL ℝ (x - z)) =
          fun z ↦ innerSL ℝ x - innerSL ℝ z := funext fun z ↦ map_sub (innerSL ℝ) x z
      rw [hlin]; exact ((innerSL ℝ).hasFDerivAt).const_sub (innerSL ℝ x)
    rw [hfd1_eq, (hsc_diff.smul hin_diff).fderiv]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, neg_apply,
      LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.coe_coe,
      innerSL_apply_apply, smul_eq_mul]
    ring

/-- Uniform `C^2` and global moment bounds for `G_{T-t}(x - y)` on compact `K ⊆ [0, T) × ℝ^d`. -/
theorem exists_diffHeatKernel_compact_bounds {T β : ℝ} (hβ : 0 < β)
    {K : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKne : K.Nonempty)
    (hKT : K ⊆ Iio T ×ˢ univ) (xStar : EuclideanSpace ℝ (Fin d)) :
    ∃ g_min > 0, ∃ G₀ ≥ 0, ∃ G₁ ≥ 0, ∃ G₂ ≥ 0, ∃ B₂ ≥ 0,
      (∀ p ∈ K, g_min ≤ diffHeatKernel β (T - p.1) (p.2 - xStar)) ∧
      (∀ p ∈ K, ∀ y, diffHeatKernel β (T - p.1) (p.2 - y) ≤ G₀) ∧
      (∀ p ∈ K, ∀ y ∈ Metric.ball xStar 1,
        ‖fderiv ℝ (fun z ↦ diffHeatKernel β (T - p.1) (p.2 - z)) y‖ ≤ G₁) ∧
      (∀ p ∈ K, ∀ y ∈ Metric.ball xStar 1,
        ‖fderiv ℝ (fderiv ℝ (fun z ↦ diffHeatKernel β (T - p.1) (p.2 - z))) y‖ ≤ G₂) ∧
      (∀ p ∈ K, ∀ y, ‖y - xStar‖ ^ 2 * diffHeatKernel β (T - p.1) (p.2 - y) ≤ B₂) := by
  have hT_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ T - p.1) K :=
    (continuous_const.sub continuous_fst).continuousOn
  obtain ⟨p_t0, hp_t0, hp_tmin⟩ := hK.exists_isMinOn hKne hT_cont
  obtain ⟨p_t1, _, hp_tmax⟩ := hK.exists_isMaxOn hKne hT_cont
  set δ_K : ℝ := T - p_t0.1
  set M_T : ℝ := T - p_t1.1
  have hδ_K : 0 < δ_K := sub_pos.2 (hKT hp_t0).1
  have hMT_ge : δ_K ≤ M_T := hp_tmax hp_t0
  have hMT_pos : 0 < M_T := lt_of_lt_of_le hδ_K hMT_ge
  obtain ⟨p_x, _, hp_xmax⟩ := hK.exists_isMaxOn hKne
    (continuous_norm.comp continuous_snd).continuousOn
  set R_K : ℝ := ‖p_x.2‖
  have hG0_cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ diffHeatKernel β (T - p.1) (p.2 - xStar)) K := by
    intro p hp
    have ht_pos : 0 < T - p.1 := lt_of_lt_of_le hδ_K (hp_tmin hp)
    have h4βt_ne : 4 * π * (β * (T - p.1)) ≠ 0 :=
      mul_ne_zero (by positivity) (mul_ne_zero hβ.ne' ht_pos.ne')
    have h4bt_ne : 4 * (β * (T - p.1)) ≠ 0 :=
      mul_ne_zero (by positivity) (mul_ne_zero hβ.ne' ht_pos.ne')
    have h1 : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        (4 * π * (β * (T - q.1))) ^ (-(d : ℝ) / 2) *
          Real.exp (-‖q.2 - xStar‖ ^ 2 / (4 * (β * (T - q.1))))) p :=
      (((continuous_const.mul (continuous_const.mul (continuous_const.sub continuous_fst))
        ).continuousAt.rpow_const (Or.inl h4βt_ne))).mul
        (Real.continuous_exp.continuousAt.comp
          (((continuous_snd.sub continuous_const).norm.pow 2).neg.continuousAt.div
            (continuous_const.mul (continuous_const.mul (continuous_const.sub continuous_fst))
              ).continuousAt h4bt_ne))
    have hfun : (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ diffHeatKernel β (T - q.1) (q.2 - xStar)) =
        fun q ↦ (4 * π * (β * (T - q.1))) ^ (-(d : ℝ) / 2) *
          Real.exp (-‖q.2 - xStar‖ ^ 2 / (4 * (β * (T - q.1)))) :=
      funext fun q ↦ diffHeatKernel_apply β (T - q.1) (q.2 - xStar)
    rw [hfun]; exact h1.continuousWithinAt
  obtain ⟨p_g, hp_g, hp_gmin⟩ := hK.exists_isMinOn hKne hG0_cont
  set g_min : ℝ := diffHeatKernel β (T - p_g.1) (p_g.2 - xStar)
  have hg_min : 0 < g_min := diffHeatKernel_pos hβ (lt_of_lt_of_le hδ_K (hp_tmin hp_g)) _
  set G₀ : ℝ := (4 * π * (β * δ_K)) ^ (-(d : ℝ) / 2)
  set L_r : ℝ := R_K + ‖xStar‖ + 1
  set c_δ : ℝ := 1 / (2 * β * δ_K)
  set G₁ : ℝ := c_δ * L_r * G₀
  set G₂ : ℝ := (c_δ + c_δ ^ 2 * L_r ^ 2) * G₀
  set B₂ : ℝ := 2 * G₀ * ((R_K + ‖xStar‖) ^ 2 + 4 * (β * M_T))
  have hker_le_G0 : ∀ p ∈ K, ∀ y, diffHeatKernel β (T - p.1) (p.2 - y) ≤ G₀ := fun p hp y ↦ by
    have ht_low : δ_K ≤ T - p.1 := hp_tmin hp
    exact (diffHeatKernel_le hβ (lt_of_lt_of_le hδ_K ht_low) _).trans
      (Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr)
        (by linarith [Nat.cast_nonneg (α := ℝ) d]))
  have hball_Lr : ∀ p ∈ K, ∀ y ∈ Metric.ball xStar 1, ‖p.2 - y‖ ≤ L_r := fun p hp y hy ↦ by
    have h1 : ‖p.2 - y‖ ≤ ‖p.2‖ + ‖xStar‖ + ‖y - xStar‖ := by
      have htri : ‖p.2 - y‖ ≤ ‖p.2 - xStar‖ + ‖xStar - y‖ := by
        calc ‖p.2 - y‖ = ‖(p.2 - xStar) + (xStar - y)‖ := by congr 1; abel
          _ ≤ ‖p.2 - xStar‖ + ‖xStar - y‖ := norm_add_le _ _
      rw [norm_sub_rev xStar y] at htri; linarith [norm_sub_le p.2 xStar]
    have hy1 : ‖y - xStar‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have hpx : ‖p.2‖ ≤ R_K := hp_xmax hp
    linarith
  refine ⟨g_min, hg_min, G₀, by positivity, G₁, by positivity, G₂, by positivity, B₂, by positivity,
    fun p hp ↦ by simpa [g_min] using hp_gmin hp, hker_le_G0,
    fun p hp y hy ↦ ?_, fun p hp y hy ↦ ?_, fun p hp y ↦ ?_⟩
  · have ht_low : δ_K ≤ T - p.1 := hp_tmin hp
    have ht_pos : 0 < T - p.1 := lt_of_lt_of_le hδ_K ht_low
    have hnorm_xy := hball_Lr p hp y hy
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [(fderiv_diffHeatKernel_sub hβ ht_pos p.2 y v 0).1, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (by positivity : 0 < 1 / (2 * β * (T - p.1))),
      abs_of_pos (diffHeatKernel_pos hβ ht_pos _)]
    have hc_le : 1 / (2 * β * (T - p.1)) ≤ c_δ :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    have hinner_v : |⟪p.2 - y, v⟫_ℝ| ≤ L_r * ‖v‖ :=
      (abs_real_inner_le_norm (p.2 - y) v).trans
        (mul_le_mul_of_nonneg_right hnorm_xy (norm_nonneg v))
    have hker_p := diffHeatKernel_pos hβ ht_pos (p.2 - y)
    have hker_b := hker_le_G0 p hp y
    calc (1 / (2 * β * (T - p.1))) * |⟪p.2 - y, v⟫_ℝ| * diffHeatKernel β (T - p.1) (p.2 - y)
        ≤ (c_δ * (L_r * ‖v‖)) * G₀ :=
          mul_le_mul (mul_le_mul hc_le hinner_v (abs_nonneg _) (by positivity))
            hker_b hker_p.le (by positivity)
      _ = G₁ * ‖v‖ := by simp only [G₁]; ring
  · have ht_low : δ_K ≤ T - p.1 := hp_tmin hp
    have ht_pos : 0 < T - p.1 := lt_of_lt_of_le hδ_K ht_low
    have hnorm_xy := hball_Lr p hp y hy
    have hc_le : 1 / (2 * β * (T - p.1)) ≤ c_δ :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [(fderiv_diffHeatKernel_sub hβ ht_pos p.2 y v w).2, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : 0 < 1 / (2 * β * (T - p.1)))]
    have hker_p := diffHeatKernel_pos hβ ht_pos (p.2 - y)
    have hker_b := hker_le_G0 p hp y
    have h1 : |-⟪w, v⟫_ℝ * diffHeatKernel β (T - p.1) (p.2 - y)| ≤ ‖w‖ * ‖v‖ * G₀ := by
      rw [abs_mul, abs_neg, abs_of_pos hker_p]
      exact mul_le_mul (abs_real_inner_le_norm w v) hker_b hker_p.le (by positivity)
    have h2 : |⟪p.2 - y, v⟫_ℝ * ((1 / (2 * β * (T - p.1))) * ⟪p.2 - y, w⟫_ℝ *
        diffHeatKernel β (T - p.1) (p.2 - y))| ≤ c_δ * L_r ^ 2 * G₀ * ‖w‖ * ‖v‖ := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * β * (T - p.1))),
        abs_of_pos hker_p]
      have hiv := (abs_real_inner_le_norm (p.2 - y) v).trans
        (mul_le_mul_of_nonneg_right hnorm_xy (norm_nonneg v))
      have hiw := (abs_real_inner_le_norm (p.2 - y) w).trans
        (mul_le_mul_of_nonneg_right hnorm_xy (norm_nonneg w))
      calc |⟪p.2 - y, v⟫_ℝ| * ((1 / (2 * β * (T - p.1))) * |⟪p.2 - y, w⟫_ℝ| *
              diffHeatKernel β (T - p.1) (p.2 - y))
          ≤ (L_r * ‖v‖) * ((c_δ * (L_r * ‖w‖)) * G₀) :=
            mul_le_mul hiv (mul_le_mul (mul_le_mul hc_le hiw (abs_nonneg _) (by positivity))
              hker_b hker_p.le (by positivity)) (by positivity) (by positivity)
        _ = c_δ * L_r ^ 2 * G₀ * ‖w‖ * ‖v‖ := by ring
    calc (1 / (2 * β * (T - p.1))) * |-⟪w, v⟫_ℝ * diffHeatKernel β (T - p.1) (p.2 - y) +
            ⟪p.2 - y, v⟫_ℝ * ((1 / (2 * β * (T - p.1))) * ⟪p.2 - y, w⟫_ℝ *
              diffHeatKernel β (T - p.1) (p.2 - y))|
        ≤ c_δ * (‖w‖ * ‖v‖ * G₀ + c_δ * L_r ^ 2 * G₀ * ‖w‖ * ‖v‖) :=
          mul_le_mul hc_le ((abs_add_le _ _).trans (add_le_add h1 h2))
            (abs_nonneg _) (by positivity)
      _ = G₂ * ‖w‖ * ‖v‖ := by simp only [G₂]; ring
  · have ht_low : δ_K ≤ T - p.1 := hp_tmin hp
    have ht_up : T - p.1 ≤ M_T := hp_tmax hp
    have ht_pos : 0 < T - p.1 := lt_of_lt_of_le hδ_K ht_low
    have hpx : ‖p.2‖ ≤ R_K := hp_xmax hp
    have hnorm_split : ‖y - xStar‖ ^ 2 ≤ 2 * ((R_K + ‖xStar‖) ^ 2 + ‖p.2 - y‖ ^ 2) := by
      have h1 : ‖y - xStar‖ ≤ (R_K + ‖xStar‖) + ‖p.2 - y‖ := by
        have htri : ‖y - xStar‖ ≤ ‖y - p.2‖ + ‖p.2 - xStar‖ := by
          calc ‖y - xStar‖ = ‖(y - p.2) + (p.2 - xStar)‖ := by congr 1; abel
            _ ≤ ‖y - p.2‖ + ‖p.2 - xStar‖ := norm_add_le _ _
        rw [norm_sub_rev y p.2] at htri; linarith [norm_sub_le p.2 xStar]
      nlinarith [sq_nonneg ((R_K + ‖xStar‖) - ‖p.2 - y‖), norm_nonneg (y - xStar),
        norm_nonneg (p.2 - y), norm_nonneg xStar]
    have hker_exp : diffHeatKernel β (T - p.1) (p.2 - y) ≤
        G₀ * Real.exp (-‖p.2 - y‖ ^ 2 / (4 * (β * M_T))) := by
      rw [diffHeatKernel_apply]
      refine mul_le_mul (Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr)
        (by linarith [Nat.cast_nonneg (α := ℝ) d])) (Real.exp_le_exp.2 ?_)
        (Real.exp_pos _).le (by positivity)
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by gcongr)
    have hquad_exp : ‖p.2 - y‖ ^ 2 * Real.exp (-‖p.2 - y‖ ^ 2 / (4 * (β * M_T))) ≤
        4 * (β * M_T) := by
      set u : ℝ := ‖p.2 - y‖ ^ 2 / (4 * (β * M_T))
      have hu1 : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
      have h2 : u * Real.exp (-u) ≤ 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos u)]; exact hu1
      calc ‖p.2 - y‖ ^ 2 * Real.exp (-‖p.2 - y‖ ^ 2 / (4 * (β * M_T)))
          = (4 * (β * M_T)) * (u * Real.exp (-u)) := by
            dsimp only [u, neg_div]; field_simp [hβ.ne', hMT_pos.ne']
        _ ≤ (4 * (β * M_T)) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 4 * (β * M_T) := mul_one _
    calc ‖y - xStar‖ ^ 2 * diffHeatKernel β (T - p.1) (p.2 - y)
        ≤ 2 * ((R_K + ‖xStar‖) ^ 2 + ‖p.2 - y‖ ^ 2) *
            (G₀ * Real.exp (-‖p.2 - y‖ ^ 2 / (4 * (β * M_T)))) :=
          mul_le_mul hnorm_split hker_exp (diffHeatKernel_pos hβ ht_pos _).le (by positivity)
      _ = 2 * G₀ * ((R_K + ‖xStar‖) ^ 2 * Real.exp (-‖p.2 - y‖ ^ 2 / (4 * (β * M_T))) +
            ‖p.2 - y‖ ^ 2 * Real.exp (-‖p.2 - y‖ ^ 2 / (4 * (β * M_T)))) := by ring
      _ ≤ 2 * G₀ * ((R_K + ‖xStar‖) ^ 2 * 1 + 4 * (β * M_T)) := by
          gcongr
          exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _))
            (by positivity))
      _ = B₂ := by simp only [B₂]; ring

/-- `C^2` bounds for `y ↦ (y i - xStar i) * G_{T-t}(x - y)` on `Metric.ball xStar 1`. -/
theorem coord_diff_mul_diffHeatKernel_bounds {β r G₀ G₁ G₂ : ℝ}
    (hβ : 0 < β)
    (hr : 0 < r)
    (hG₀ : 0 ≤ G₀) (hG₁ : 0 ≤ G₁) (_hG₂ : 0 ≤ G₂)
    {x xStar : EuclideanSpace ℝ (Fin d)}
    (hg_b0 : ∀ y, diffHeatKernel β r (x - y) ≤ G₀)
    (hg_b1 : ∀ y ∈ Metric.ball xStar 1,
      ‖fderiv ℝ (fun z ↦ diffHeatKernel β r (x - z)) y‖ ≤ G₁)
    (hg_b2 : ∀ y ∈ Metric.ball xStar 1,
      ‖fderiv ℝ (fderiv ℝ (fun z ↦ diffHeatKernel β r (x - z))) y‖ ≤ G₂)
    (i : Fin d) :
    let φ : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun y ↦ (y i - xStar i) * diffHeatKernel β r (x - y)
    ContDiffOn ℝ 2 φ (Metric.ball xStar 1) ∧
    (∀ y ∈ Metric.ball xStar 1, |φ y| ≤ G₀) ∧
    (∀ y ∈ Metric.ball xStar 1, ‖fderiv ℝ φ y‖ ≤ G₁ + G₀) ∧
    (∀ y ∈ Metric.ball xStar 1, ‖fderiv ℝ (fderiv ℝ φ) y‖ ≤ G₂ + 2 * G₁) := by
  set φ : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ (y i - xStar i) * diffHeatKernel β r (x - y)
  have hL_has : ∀ y, HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z i - xStar i)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i) y := fun y ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).hasFDerivAt).sub_const
      (xStar i)
  have hG_cd : ContDiff ℝ 2 (fun z ↦ diffHeatKernel β r (x - z)) :=
    (contDiff_diffHeatKernel (d := d) (k := 2) β r).comp (contDiff_const.sub contDiff_id)
  have hL_cd : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin d) ↦ z i - xStar i) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).contDiff).sub contDiff_const
  have hfd1_eq : fderiv ℝ φ = fun y ↦
      (y i - xStar i) • fderiv ℝ (fun z ↦ diffHeatKernel β r (x - z)) y +
        diffHeatKernel β r (x - y) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i) := by
    ext y
    have hprod := (hL_has y).mul
      ((hG_cd.differentiable (by norm_num) y).hasFDerivAt)
    change (fderiv ℝ ((fun z ↦ z i - xStar i) * fun z ↦ diffHeatKernel β r (x - z)) y) _ = _
    rw [hprod.fderiv]
  have hcoord_le : ∀ y ∈ Metric.ball xStar 1, |y i - xStar i| ≤ 1 := fun y hy ↦ by
    have hy1 : ‖y - xStar‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    exact (PiLp.norm_apply_le (y - xStar) i).trans hy1.le
  have hproj_norm : ‖EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      simpa using PiLp.norm_apply_le v i
  refine ⟨(hL_cd.mul hG_cd).contDiffOn, fun y hy ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · dsimp only [φ]
    rw [abs_mul, abs_of_pos (diffHeatKernel_pos hβ hr _)]
    calc |y i - xStar i| * diffHeatKernel β r (x - y)
        ≤ 1 * G₀ := mul_le_mul (hcoord_le y hy) (hg_b0 y)
          (diffHeatKernel_pos hβ hr _).le zero_le_one
      _ = G₀ := one_mul _
  · rw [hfd1_eq]
    calc ‖(y i - xStar i) • fderiv ℝ (fun z ↦ diffHeatKernel β r (x - z)) y +
            diffHeatKernel β r (x - y) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i)‖
        ≤ ‖(y i - xStar i) • fderiv ℝ (fun z ↦ diffHeatKernel β r (x - z)) y‖ +
            ‖diffHeatKernel β r (x - y) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i)‖ :=
          norm_add_le _ _
      _ ≤ 1 * G₁ + G₀ * 1 := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (diffHeatKernel_pos hβ hr _)]
          exact add_le_add (mul_le_mul (hcoord_le y hy) (hg_b1 y hy) (norm_nonneg _) zero_le_one)
            (mul_le_mul (hg_b0 y) hproj_norm (norm_nonneg _) hG₀)
      _ = G₁ + G₀ := by ring
  · rw [hfd1_eq]
    have hD2_has : HasFDerivAt (fun y ↦
          (y i - xStar i) • fderiv ℝ (fun z ↦ diffHeatKernel β r (x - z)) y +
            diffHeatKernel β r (x - y) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i))
        (((y i - xStar i) • fderiv ℝ (fderiv ℝ (fun z ↦ diffHeatKernel β r (x - z))) y +
            (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).smulRight
              (fderiv ℝ (fun z ↦ diffHeatKernel β r (x - z)) y)) +
          (fderiv ℝ (fun z ↦ diffHeatKernel β r (x - z)) y).smulRight
            (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i)) y := by
      have hG1_cd : ContDiff ℝ 1 (fderiv ℝ (fun z ↦ diffHeatKernel β r (x - z))) :=
        hG_cd.fderiv_right (m := 1) le_rfl
      have h1 := (hL_has y).smul ((hG1_cd.differentiable one_ne_zero y).hasFDerivAt)
      have h2 := ((hG_cd.differentiable (by norm_num) y).hasFDerivAt).smul_const
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i)
      exact h1.add h2
    rw [hD2_has.fderiv]
    have hn1 : ‖(y i - xStar i) • fderiv ℝ (fderiv ℝ (fun z ↦ diffHeatKernel β r (x - z))) y‖ ≤
        G₂ := by
      rw [norm_smul, Real.norm_eq_abs]
      simpa using mul_le_mul (hcoord_le y hy) (hg_b2 y hy) (norm_nonneg _) zero_le_one
    have hsmulR : ∀ (A : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
        (v : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), ‖A.smulRight v‖ ≤ ‖A‖ * ‖v‖ := fun A v ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ by
        rw [ContinuousLinearMap.smulRight_apply, norm_smul]
        calc ‖A w‖ * ‖v‖ ≤ (‖A‖ * ‖w‖) * ‖v‖ := by gcongr; exact A.le_opNorm w
          _ = ‖A‖ * ‖v‖ * ‖w‖ := by ring
    have hn2 : ‖((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i)).smulRight
        (fderiv ℝ (fun z ↦ diffHeatKernel β r (x - z)) y)‖ ≤ G₁ :=
      (hsmulR _ _).trans
        (by simpa using mul_le_mul hproj_norm (hg_b1 y hy) (norm_nonneg _) zero_le_one)
    have hn3 : ‖(fderiv ℝ (fun z ↦ diffHeatKernel β r (x - z)) y).smulRight
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i)‖ ≤ G₁ :=
      (hsmulR _ _).trans
        (by simpa using mul_le_mul (hg_b1 y hy) hproj_norm (norm_nonneg _) hG₁)
    calc ‖((y i - xStar i) • fderiv ℝ (fderiv ℝ (fun z ↦ diffHeatKernel β r (x - z))) y +
            ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i)).smulRight
              (fderiv ℝ (fun z ↦ diffHeatKernel β r (x - z)) y)) +
            (fderiv ℝ (fun z ↦ diffHeatKernel β r (x - z)) y).smulRight
              (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i)‖
        ≤ (‖(y i - xStar i) • fderiv ℝ (fderiv ℝ (fun z ↦ diffHeatKernel β r (x - z))) y‖ +
            ‖((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i)).smulRight
              (fderiv ℝ (fun z ↦ diffHeatKernel β r (x - z)) y)‖) +
            ‖(fderiv ℝ (fun z ↦ diffHeatKernel β r (x - z)) y).smulRight
              (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (G₂ + G₁) + G₁ := by linarith
      _ = G₂ + 2 * G₁ := by ring

end HeatBounds

end Papers.arxiv_2605_24485

end
