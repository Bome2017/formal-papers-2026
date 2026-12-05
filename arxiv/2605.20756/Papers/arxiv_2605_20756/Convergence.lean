module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Nayak, Julia White, Urchade
   Zaratiana, Kelton Zhang, Henrijs Princis, Dhruv Atreja, Henry Fawcett, Matthew Thomas, George
   Hurn-Maloney, Ash Lewis, "Correcting Stochastic Update Bias in Preconditioned Language Model
   Optimizers", arXiv:2605.20756 (v1), https://arxiv.org/abs/2605.20756v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20756.Defs

import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure

/-!
# Convergence Theory for Bias-Corrected Preconditioned Stochastic Optimization

Formalization of Section 5 and Appendix B.3 of `arxiv:2605.20756v1` (*Correcting Stochastic
Update Bias in Preconditioned Language Model Optimizers*, verified in Lean 4 with standard Lean
axioms):

1. Spectral operator norm bounds (`OperatorSpectralBounds.norm_le`) and Euclidean matrix bridges
   (`operatorSpectralBounds_toEuclideanCLM`, `operatorSpectralBounds_toEuclideanCLM_of_le`,
   `operatorSpectralBounds_toEuclideanCLM_inv`).
2. Step-size descent bounds (`cBias_ge_half`, `cBias_pos`), filtration/integrability lemmas, and
   conditional/unconditional one-step descent inequalities (`condExp_f_succ_ae_le`,
   `integral_f_succ_le`).
3. Theorem 2 (`nonconvex_stationarity_bound`, `nonconvex_stationarity_bound_const`),
   Theorem 3 (`pl_linear_convergence`, `pl_linear_convergence_const`), and Corollary 1
   (`bc_better_contraction`, `bc_better_neighborhood`, `bc_better_convergence`).
4. Joint non-vacuity witness (`exists_precondOptAssump_pl_nonconvex`) instantiating
   `PrecondOptAssump` and `PLCondition` on `TauCeti.plNonconvexWitness` with nonzero bias and
   variance over a Rademacher product filtration.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2605_20756

/-! ### 1. Operator Spectral Bridges -/

section SpectralBridges

/-- If `H` satisfies symmetric spectral bounds `μ_H I ⪯ H ⪯ M_H I` with `0 < μ_H ≤ M_H`, then
its operator norm satisfies `‖H‖ ≤ M_H`. -/
theorem OperatorSpectralBounds.norm_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {muH MH : ℝ} {H : E →L[ℝ] E}
    (hH : OperatorSpectralBounds muH MH H) : ‖H‖ ≤ MH := by
  rw [operatorSpectralBounds_iff] at hH
  rcases hH with ⟨hmu, hle, hsym, hquad⟩
  rw [H.norm_eq_iSup_rayleighQuotient hsym]
  refine ciSup_le fun x ↦ ?_
  by_cases hx : x = 0
  · subst hx
    rw [ContinuousLinearMap.rayleighQuotient_apply_zero, abs_zero]
    exact hmu.le.trans hle
  · have hxn : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    have hq := hquad x
    have hnonneg : 0 ≤ H.rayleighQuotient x := by
      rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
        RCLike.re_to_real, real_inner_comm]
      exact div_nonneg (le_trans (mul_nonneg hmu.le (sq_nonneg _)) hq.1) hxn.le
    have hupper : H.rayleighQuotient x ≤ MH := by
      rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
        RCLike.re_to_real, real_inner_comm, div_le_iff₀ hxn]
      exact hq.2
    rwa [abs_of_nonneg hnonneg]

/-- A real symmetric matrix `A` satisfying `μ_H (x ⬝ᵥ x) ≤ x ⬝ᵥ A *ᵥ x ≤ M_H (x ⬝ᵥ x)` lifts
to `OperatorSpectralBounds muH MH (Matrix.toEuclideanCLM (𝕜 := ℝ) A)`. -/
theorem operatorSpectralBounds_toEuclideanCLM {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℝ} (hSym : A.IsSymm) {muH MH : ℝ} (hmu : 0 < muH) (hle : muH ≤ MH)
    (hquad : ∀ x : d → ℝ, muH * (x ⬝ᵥ x) ≤ x ⬝ᵥ A *ᵥ x ∧ x ⬝ᵥ A *ᵥ x ≤ MH * (x ⬝ᵥ x)) :
    OperatorSpectralBounds muH MH (Matrix.toEuclideanCLM (𝕜 := ℝ) A) := by
  rw [operatorSpectralBounds_iff]
  refine ⟨hmu, hle, ?_, fun x ↦ ?_⟩
  · rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.isSymmetric_toEuclideanLin_iff,
      Matrix.isHermitian_iff_isSymm]
    exact hSym
  · have hinner : ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫ = x.ofLp ⬝ᵥ A *ᵥ x.ofLp :=
      Matrix.inner_toEuclideanCLM A x x
    have hnorm : ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, Real.norm_eq_abs, sq]
    rw [hinner, hnorm]
    exact hquad x.ofLp

/-- Matrix-order spectral sandwich `μ_H • 1 ≤ A ≤ M_H • 1` lifts to `OperatorSpectralBounds` for
`Matrix.toEuclideanCLM (𝕜 := ℝ) A`. -/
theorem operatorSpectralBounds_toEuclideanCLM_of_le {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℝ} {muH MH : ℝ} (hmu : 0 < muH) (hle : muH ≤ MH)
    (hlo : muH • (1 : Matrix d d ℝ) ≤ A) (hhi : A ≤ MH • (1 : Matrix d d ℝ)) :
    OperatorSpectralBounds muH MH (Matrix.toEuclideanCLM (𝕜 := ℝ) A) := by
  have hpsLo : (A - muH • (1 : Matrix d d ℝ)).PosSemidef := Matrix.le_iff.mp hlo
  have hpsHi : (MH • (1 : Matrix d d ℝ) - A).PosSemidef := Matrix.le_iff.mp hhi
  have hSym : A.IsSymm := by
    rw [← Matrix.isHermitian_iff_isSymm]
    have h1 : (muH • (1 : Matrix d d ℝ)).IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm]
      ext i j
      simp [Matrix.one_apply, eq_comm]
    simpa only [sub_add_cancel] using hpsLo.isHermitian.add h1
  refine operatorSpectralBounds_toEuclideanCLM hSym hmu hle fun x ↦ ?_
  have hqLo := hpsLo.dotProduct_mulVec_nonneg x
  have hqHi := hpsHi.dotProduct_mulVec_nonneg x
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, sub_nonneg] at hqLo hqHi
  exact ⟨hqLo, hqHi⟩

section InvSpectral

open scoped Matrix.Norms.L2Operator

/-- A positive-definite real matrix `A` satisfies `OperatorSpectralBounds` on its inverse
`Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹` with constants `‖A‖⁻¹` and
`hA.isHermitian.minEigenvalue⁻¹`. -/
theorem operatorSpectralBounds_toEuclideanCLM_inv {d : Type*} [Fintype d] [Nonempty d]
    [DecidableEq d] {A : Matrix d d ℝ} (hA : A.PosDef) :
    OperatorSpectralBounds ‖A‖⁻¹ hA.isHermitian.minEigenvalue⁻¹
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹) := by
  have hmin := hA.minEigenvalue_pos
  have hmax := hA.isHermitian.minEigenvalue_le_maxEigenvalue
  have hnorm : ‖A‖ = hA.isHermitian.maxEigenvalue := hA.posSemidef.l2_opNorm_eq_maxEigenvalue
  have hnorm_pos : 0 < ‖A‖ := by rw [hnorm]; exact hmin.trans_le hmax
  refine operatorSpectralBounds_toEuclideanCLM ?_ (inv_pos.mpr hnorm_pos) ?_
    (fun x ↦ hA.inv_dotProduct_bounds x)
  · rw [← Matrix.isHermitian_iff_isSymm]; exact hA.inv.isHermitian
  · rw [hnorm]; exact inv_anti₀ hmin hmax

end InvSpectral

end SpectralBridges

/-! ### 2. Step-Size Helpers, Measurability, and One-Step Descent -/

section OneStepDescent

/-- Under the step-size bound of Theorem 2, the effective descent constant satisfies
`(1 / 2) * η * μ_H * (1 - ρ_bias) ≤ c_bias`. -/
theorem cBias_ge_half {L muH MH rhoBias eta : ℝ} (hL : 0 < L) (hmu : 0 < muH) (hle : muH ≤ MH)
    (hrho0 : 0 ≤ rhoBias) (heta0 : 0 < eta)
    (heta : eta ≤ muH * (1 - rhoBias) / (L * (MH + rhoBias * muH) ^ 2)) :
    (1 / 2 : ℝ) * eta * muH * (1 - rhoBias) ≤ cBias L muH MH rhoBias eta := by
  rw [cBias_apply]
  have hden : 0 < L * (MH + rhoBias * muH) ^ 2 := by
    have : 0 < MH + rhoBias * muH := by nlinarith
    positivity
  have hmul : eta * (L * (MH + rhoBias * muH) ^ 2) ≤ muH * (1 - rhoBias) :=
    (le_div_iff₀ hden).mp heta
  have hquad : (L * eta ^ 2 / 2) * (MH + rhoBias * muH) ^ 2 ≤
      (1 / 2 : ℝ) * eta * muH * (1 - rhoBias) := by
    nlinarith [mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ eta / 2)]
  linarith

/-- Positivity of `cBias` under the step-size condition of Theorem 2. -/
theorem cBias_pos {L muH MH rhoBias eta : ℝ} (hL : 0 < L) (hmu : 0 < muH) (hle : muH ≤ MH)
    (hrho0 : 0 ≤ rhoBias) (hrho1 : rhoBias < 1) (heta0 : 0 < eta)
    (heta : eta ≤ muH * (1 - rhoBias) / (L * (MH + rhoBias * muH) ^ 2)) :
    0 < cBias L muH MH rhoBias eta := by
  have h1r : 0 < 1 - rhoBias := sub_pos.mpr hrho1
  exact (by positivity : 0 < (1 / 2 : ℝ) * eta * muH * (1 - rhoBias)).trans_le
    (cBias_ge_half hL hmu hle hrho0 heta0 heta)

section AssumpConsequences

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E] {ℱ : Filtration ℕ mΩ} {P : Measure[mΩ] Ω}
  {f : E → ℝ} {grad : E → E} {theta uHat : ℕ → Ω → E} {H : ℕ → Ω → (E →L[ℝ] E)}
  {L fStar muH MH rhoBias sigmaSq eta : ℝ}

private lemma muH_pos_and_le_of_assump [IsProbabilityMeasure P]
    (hA : PrecondOptAssump ℱ P f grad theta uHat H L fStar muH MH rhoBias sigmaSq eta) :
    0 < muH ∧ muH ≤ MH := by
  have hΩ : Nonempty Ω := by
    by_contra h; rw [not_nonempty_iff] at h
    have h1 : P Set.univ = 1 := measure_univ
    rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at h1; exact zero_ne_one h1
  obtain ⟨ω₀⟩ := hΩ
  have hB := operatorSpectralBounds_iff.mp (hA.spectral_bounds 0 ω₀)
  exact ⟨hB.1, hB.2.1⟩

/-- Every iterate `θ_t` is strongly `ℱ_t`-measurable. -/
theorem theta_adapted
    (hA : PrecondOptAssump ℱ P f grad theta uHat H L fStar muH MH rhoBias sigmaSq eta) :
    ∀ t : ℕ, StronglyMeasurable[ℱ t] (theta t) := fun t ↦ by
  induction t with
  | zero => exact hA.theta_zero_adapted
  | succ t ih =>
    rw [show theta (t + 1) = fun ω ↦ theta t ω - eta • uHat t ω from funext (hA.theta_step t)]
    exact (ih.mono (ℱ.mono (Nat.le_succ t))).sub ((hA.uHat_adapted t).const_smul eta)

/-- Every iterate `θ_t` belongs to `L²(P)`. -/
theorem theta_L2
    (hA : PrecondOptAssump ℱ P f grad theta uHat H L fStar muH MH rhoBias sigmaSq eta) :
    ∀ t : ℕ, MemLp (theta t) 2 P := fun t ↦ by
  induction t with
  | zero => exact hA.theta_zero_L2
  | succ t ih =>
    rw [show theta (t + 1) = fun ω ↦ theta t ω - eta • uHat t ω from funext (hA.theta_step t)]
    exact ih.sub ((hA.uHat_L2 t).const_smul eta)

/-- Every gradient evaluation `∇f(θ_t)` is strongly `ℱ_t`-measurable. -/
theorem grad_theta_adapted
    (hA : PrecondOptAssump ℱ P f grad theta uHat H L fStar muH MH rhoBias sigmaSq eta) :
    ∀ t : ℕ, StronglyMeasurable[ℱ t] (fun ω ↦ grad (theta t ω)) := fun t ↦
  hA.smooth.continuous_grad.comp_stronglyMeasurable (theta_adapted hA t)

/-- Every gradient evaluation `∇f(θ_t)` belongs to `L²(P)`. -/
theorem grad_theta_L2 [IsFiniteMeasure P]
    (hA : PrecondOptAssump ℱ P f grad theta uHat H L fStar muH MH rhoBias sigmaSq eta) :
    ∀ t : ℕ, MemLp (fun ω ↦ grad (theta t ω)) 2 P := fun t ↦ by
  refine (((theta_L2 hA t).norm.const_mul L).add (memLp_const ‖grad 0‖)).mono'
    ((grad_theta_adapted hA t).mono (ℱ.le t)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hlip := hA.smooth.lipschitz (theta t ω) 0; rw [sub_zero] at hlip
  calc ‖grad (theta t ω)‖
      = ‖(grad (theta t ω) - grad 0) + grad 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖grad (theta t ω) - grad 0‖ + ‖grad 0‖ := norm_add_le _ _
    _ ≤ L * ‖theta t ω‖ + ‖grad 0‖ := add_le_add hlip le_rfl

/-- Every objective value `f(θ_t)` is `P`-integrable. -/
theorem f_theta_integrable [IsFiniteMeasure P]
    (hA : PrecondOptAssump ℱ P f grad theta uHat H L fStar muH MH rhoBias sigmaSq eta) :
    ∀ t : ℕ, Integrable (fun ω ↦ f (theta t ω)) P := fun t ↦ by
  have hmeas : AEStronglyMeasurable (fun ω ↦ f (theta t ω)) P :=
    ((hA.smooth.continuous.comp_stronglyMeasurable (theta_adapted hA t)).mono
      (ℱ.le t)).aestronglyMeasurable
  have hbound_int : Integrable (fun ω ↦ |fStar| + |f 0| + ‖grad 0‖ * ‖theta t ω‖ +
      (L / 2) * ‖theta t ω‖ ^ 2) P :=
    (((integrable_const (|fStar| + |f 0|)).add
      (((theta_L2 hA t).integrable one_le_two).norm.const_mul _)).add
      (((theta_L2 hA t).integrable_norm_pow (by norm_num)).const_mul _))
  refine hbound_int.mono' hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hlow := hA.lower_bound (theta t ω)
  have hupp := hA.smooth.apply_le_add_inner_add_div_norm_sq 0 (theta t ω); rw [sub_zero] at hupp
  have hcs : ⟪grad 0, theta t ω⟫ ≤ ‖grad 0‖ * ‖theta t ω‖ := real_inner_le_norm _ _
  have hL0 : 0 ≤ L / 2 * ‖theta t ω‖ ^ 2 := mul_nonneg (by linarith [hA.L_pos]) (sq_nonneg _)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [neg_abs_le fStar,
      (by positivity : 0 ≤ |f 0| + ‖grad 0‖ * ‖theta t ω‖ + L / 2 * ‖theta t ω‖ ^ 2)],
    by linarith [le_abs_self (f 0), abs_nonneg fStar]⟩

/-- Almost-sure conditional inner-product descent lower bound:
`μ_H (1 - ρ_bias) ‖∇f(θ_t)‖² ≤ ⟪∇f(θ_t), E[uHat_t | ℱ_t]⟫`. -/
theorem inner_grad_condExp_uHat_ae_ge
    (hA : PrecondOptAssump ℱ P f grad theta uHat H L fStar muH MH rhoBias sigmaSq eta)
    (t : ℕ) :
    ∀ᵐ ω ∂P, muH * (1 - rhoBias) * ‖grad (theta t ω)‖ ^ 2 ≤
      ⟪grad (theta t ω), P[uHat t | ℱ t] ω⟫ := by
  filter_upwards [hA.rel_bias_le t] with ω hbias
  set g := grad (theta t ω); set uBar := P[uHat t | ℱ t] ω
  have hquad := ((operatorSpectralBounds_iff.mp (hA.spectral_bounds t ω)).2.2.2 g).1
  have h1 := (abs_le.mp (abs_real_inner_le_norm g (uBar - H t ω g))).1
  have h2 : ‖g‖ * ‖uBar - H t ω g‖ ≤ rhoBias * muH * ‖g‖ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hbias (norm_nonneg g)]
  have hdecomp : ⟪g, uBar⟫ = ⟪g, H t ω g⟫ + ⟪g, uBar - H t ω g⟫ := by
    rw [← inner_add_right, add_sub_cancel]
  nlinarith

/-- Almost-sure conditional first-moment norm bound:
`‖E[uHat_t | ℱ_t]‖ ≤ (M_H + ρ_bias μ_H) ‖∇f(θ_t)‖`. -/
theorem norm_condExp_uHat_ae_le
    (hA : PrecondOptAssump ℱ P f grad theta uHat H L fStar muH MH rhoBias sigmaSq eta)
    (t : ℕ) :
    ∀ᵐ ω ∂P, ‖P[uHat t | ℱ t] ω‖ ≤ (MH + rhoBias * muH) * ‖grad (theta t ω)‖ := by
  filter_upwards [hA.rel_bias_le t] with ω hbias
  set g := grad (theta t ω); set uBar := P[uHat t | ℱ t] ω
  have hHg : ‖H t ω g‖ ≤ MH * ‖g‖ :=
    ((H t ω).le_opNorm g).trans (mul_le_mul_of_nonneg_right
      (hA.spectral_bounds t ω).norm_le (norm_nonneg g))
  have htri : ‖uBar‖ ≤ ‖H t ω g‖ + ‖uBar - H t ω g‖ := by
    simpa only [add_sub_cancel] using norm_add_le (H t ω g) (uBar - H t ω g)
  nlinarith

/-- Almost-sure conditional second-moment bound:
`E[‖uHat_t‖² | ℱ_t] ≤ (M_H + ρ_bias μ_H)² ‖∇f(θ_t)‖² + σ²`. -/
theorem condExp_norm_uHat_sq_ae_le [IsFiniteMeasure P]
    (hA : PrecondOptAssump ℱ P f grad theta uHat H L fStar muH MH rhoBias sigmaSq eta)
    (t : ℕ) :
    P[fun ω' ↦ ‖uHat t ω'‖ ^ 2 | ℱ t] ≤ᵐ[P]
      fun ω ↦ (MH + rhoBias * muH) ^ 2 * ‖grad (theta t ω)‖ ^ 2 + sigmaSq := by
  set X : Ω → E := P[uHat t | ℱ t]
  set Y : Ω → E := fun ω ↦ uHat t ω - X ω
  have hX_meas : StronglyMeasurable[ℱ t] X := stronglyMeasurable_condExp
  have hX_L2 : MemLp X 2 P := (hA.uHat_L2 t).condExp one_le_two
  have hY_zero : P[Y | ℱ t] =ᵐ[P] 0 := by
    have hsub := condExp_sub ((hA.uHat_L2 t).integrable one_le_two)
      (hX_L2.integrable one_le_two) (ℱ t)
    have hidem := condExp_of_stronglyMeasurable (ℱ.le t) hX_meas (hX_L2.integrable one_le_two)
    filter_upwards [hsub] with ω hω
    change P[Y | ℱ t] ω = (0 : E)
    rw [show Y = uHat t - X from rfl, hω, Pi.sub_apply, hidem, sub_self]
  have hZ : uHat t =ᵐ[P] X + Y := Filter.Eventually.of_forall fun ω ↦ by
    simp only [Pi.add_apply, Y, add_sub_cancel]
  have hC : P[fun ω' ↦ ‖Y ω'‖ ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ sigmaSq := by
    filter_upwards [hA.cond_var_le t] with ω hω; simpa only [condUpdateVar_apply] using hω
  have hsq := condExp_norm_add_sq_ae_le_of_condExp_zero hX_meas hX_L2 ((hA.uHat_L2 t).sub hX_L2)
    hY_zero hZ hC
  filter_upwards [hsq, norm_condExp_uHat_ae_le hA t] with ω hω hnorm
  simp only [Pi.add_apply] at hω
  have hnsq := pow_le_pow_left₀ (norm_nonneg (X ω)) hnorm 2; rw [mul_pow] at hnsq; linarith

/-- One-step conditional descent inequality (`\label{thm:nonconvex}` recursion):
`E[f(θ_{t+1}) | ℱ_t] ≤ f(θ_t) - c_bias ‖∇f(θ_t)‖² + (L η² / 2) σ²` almost surely. -/
theorem condExp_f_succ_ae_le [IsFiniteMeasure P]
    (hA : PrecondOptAssump ℱ P f grad theta uHat H L fStar muH MH rhoBias sigmaSq eta)
    (t : ℕ) :
    P[fun ω ↦ f (theta (t + 1) ω) | ℱ t] ≤ᵐ[P]
      fun ω ↦ f (theta t ω) - cBias L muH MH rhoBias eta * ‖grad (theta t ω)‖ ^ 2 +
        (L * eta ^ 2 / 2) * sigmaSq := by
  have hpt : (fun ω ↦ f (theta (t + 1) ω)) ≤ᵐ[P]
      fun ω ↦ f (theta t ω) - eta * ⟪grad (theta t ω), uHat t ω⟫ +
        (L * eta ^ 2 / 2) * ‖uHat t ω‖ ^ 2 := Filter.Eventually.of_forall fun ω ↦ by
    have hsm := hA.smooth.apply_le_add_inner_add_div_norm_sq (theta t ω) (theta (t + 1) ω)
    rw [hA.theta_step t ω, sub_sub_cancel_left, inner_neg_right, real_inner_smul_right,
      norm_neg, norm_smul, Real.norm_of_nonneg hA.eta_pos.le] at hsm
    have hsq : L / 2 * (eta * ‖uHat t ω‖) ^ 2 = L * eta ^ 2 / 2 * ‖uHat t ω‖ ^ 2 := by ring
    dsimp only; rw [hA.theta_step t ω]; linarith
  have hf_int := f_theta_integrable hA t
  have hinner_int : Integrable (fun ω ↦ ⟪grad (theta t ω), uHat t ω⟫) P :=
    memLp_one_iff_integrable.mp
      ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).memLp_of_bilin 1 (grad_theta_L2 hA t) (hA.uHat_L2 t))
  have hsq_int : Integrable (fun ω ↦ ‖uHat t ω‖ ^ 2) P :=
    (hA.uHat_L2 t).integrable_norm_pow (by norm_num)
  have hsub_int : Integrable (fun ω ↦ f (theta t ω) - eta * ⟪grad (theta t ω), uHat t ω⟫) P :=
    hf_int.sub (hinner_int.const_mul eta)
  have hmono := condExp_mono (m := ℱ t) (f_theta_integrable hA (t + 1))
    (hsub_int.add (hsq_int.const_mul (L * eta ^ 2 / 2))) hpt
  have hadd := condExp_add hsub_int (hsq_int.const_mul (L * eta ^ 2 / 2)) (ℱ t)
  have hsub := condExp_sub hf_int (hinner_int.const_mul eta) (ℱ t)
  have hsmul1 := condExp_smul (μ := P) eta (fun ω ↦ ⟪grad (theta t ω), uHat t ω⟫) (ℱ t)
  have hsmul2 := condExp_smul (μ := P) (L * eta ^ 2 / 2) (fun ω ↦ ‖uHat t ω‖ ^ 2) (ℱ t)
  have hcf := condExp_of_stronglyMeasurable (ℱ.le t)
    (hA.smooth.continuous.comp_stronglyMeasurable (theta_adapted hA t)) hf_int
  have hbilin := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ)
    (grad_theta_adapted hA t) hinner_int ((hA.uHat_L2 t).integrable one_le_two)
  filter_upwards [hmono, hadd, hsub, hsmul1, hsmul2, hbilin,
    inner_grad_condExp_uHat_ae_ge hA t, condExp_norm_uHat_sq_ae_le hA t]
    with ω h0 h1 h2 h3 h4 h5 hlow hsec
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 h4
  rw [hcf] at h2
  have hb5 : P[fun ω' ↦ ⟪grad (theta t ω'), uHat t ω'⟫ | ℱ t] ω =
      ⟪grad (theta t ω), P[uHat t | ℱ t] ω⟫ := h5
  have hcond_eq : P[(fun ω' ↦ f (theta t ω') - eta * ⟪grad (theta t ω'), uHat t ω'⟫) +
      fun ω' ↦ (L * eta ^ 2 / 2) * ‖uHat t ω'‖ ^ 2 | ℱ t] ω =
      f (theta t ω) - eta * ⟪grad (theta t ω), P[uHat t | ℱ t] ω⟫ +
        (L * eta ^ 2 / 2) * P[fun ω' ↦ ‖uHat t ω'‖ ^ 2 | ℱ t] ω := by
    rw [h1, show (fun ω' ↦ f (theta t ω') - eta * ⟪grad (theta t ω'), uHat t ω'⟫) =
        (fun ω' ↦ f (theta t ω')) - (fun ω' ↦ eta * ⟪grad (theta t ω'), uHat t ω'⟫) from rfl,
      h2, show (fun ω' ↦ eta * ⟪grad (theta t ω'), uHat t ω'⟫) =
        eta • fun ω' ↦ ⟪grad (theta t ω'), uHat t ω'⟫ from rfl, h3,
      show (fun ω' ↦ (L * eta ^ 2 / 2) * ‖uHat t ω'‖ ^ 2) =
        (L * eta ^ 2 / 2) • fun ω' ↦ ‖uHat t ω'‖ ^ 2 from rfl, h4, hb5]
  rw [hcond_eq] at h0
  have h1' : -eta * ⟪grad (theta t ω), P[uHat t | ℱ t] ω⟫ ≤
      -eta * (muH * (1 - rhoBias) * ‖grad (theta t ω)‖ ^ 2) := by nlinarith [hA.eta_pos]
  have h2' := mul_le_mul_of_nonneg_left hsec (by positivity [hA.L_pos.le] : 0 ≤ L * eta ^ 2 / 2)
  rw [cBias_apply]; linarith

/-- One-step unconditional descent inequality:
`E[f(θ_{t+1})] ≤ E[f(θ_t)] - c_bias E[‖∇f(θ_t)‖²] + (L η² / 2) σ²`. -/
theorem integral_f_succ_le [IsProbabilityMeasure P]
    (hA : PrecondOptAssump ℱ P f grad theta uHat H L fStar muH MH rhoBias sigmaSq eta)
    (t : ℕ) :
    ∫ ω, f (theta (t + 1) ω) ∂P ≤
      ∫ ω, f (theta t ω) ∂P - cBias L muH MH rhoBias eta * (∫ ω, ‖grad (theta t ω)‖ ^ 2 ∂P) +
        (L * eta ^ 2 / 2) * sigmaSq := by
  have hf_int := f_theta_integrable hA t
  have hg_int : Integrable (fun ω ↦ ‖grad (theta t ω)‖ ^ 2) P :=
    (grad_theta_L2 hA t).integrable_norm_pow (by norm_num)
  have hsub_int : Integrable (fun ω ↦ f (theta t ω) -
      cBias L muH MH rhoBias eta * ‖grad (theta t ω)‖ ^ 2) P := hf_int.sub (hg_int.const_mul _)
  have hrhs_int : Integrable (fun ω ↦ (f (theta t ω) -
      cBias L muH MH rhoBias eta * ‖grad (theta t ω)‖ ^ 2) + (L * eta ^ 2 / 2) * sigmaSq) P :=
    hsub_int.add (integrable_const _)
  have hint := integral_mono_ae integrable_condExp hrhs_int (condExp_f_succ_ae_le hA t)
  rw [integral_condExp (ℱ.le t), integral_add hsub_int (integrable_const _),
    integral_sub hf_int (hg_int.const_mul _), integral_const_mul, integral_const] at hint
  simpa [Measure.real_def] using hint

end AssumpConsequences

end OneStepDescent

/-! ### 3. Theorem 2 (`thm:nonconvex`) -/

section NonconvexConvergence

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E] {ℱ : Filtration ℕ mΩ} {P : Measure[mΩ] Ω}
  {f : E → ℝ} {grad : E → E} {theta uHat : ℕ → Ω → E} {H : ℕ → Ω → (E →L[ℝ] E)}
  {L fStar muH MH rhoBias sigmaSq eta : ℝ}

/-- **Theorem 2 (Nonconvex stationarity bound):**
For `0 < η ≤ μ_H (1 - ρ_bias) / (L (M_H + ρ_bias μ_H)²)` and `0 < T`,
`(1/T) ∑_{t=0}^{T-1} E‖∇f(θ_t)‖² ≤ 2 E[f(θ_0) - f⋆] / (η T μ_H (1 - ρ_bias)) +
  L η σ² / (μ_H (1 - ρ_bias))`. -/
theorem nonconvex_stationarity_bound [IsProbabilityMeasure P]
    (hA : PrecondOptAssump ℱ P f grad theta uHat H L fStar muH MH rhoBias sigmaSq eta)
    {T : ℕ} (hT : 0 < T)
    (heta : eta ≤ muH * (1 - rhoBias) / (L * (MH + rhoBias * muH) ^ 2)) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖grad (theta t ω)‖ ^ 2 ∂P ≤
      2 * (∫ ω, (f (theta 0 ω) - fStar) ∂P) / (eta * (T : ℝ) * muH * (1 - rhoBias)) +
        L * eta * sigmaSq / (muH * (1 - rhoBias)) := by
  obtain ⟨hmu, hle⟩ := muH_pos_and_le_of_assump hA
  have hc_half := cBias_ge_half hA.L_pos hmu hle hA.rhoBias_nonneg hA.eta_pos heta
  set c := cBias L muH MH rhoBias eta
  have hsum_step : c * ∑ t ∈ Finset.range T, ∫ ω, ‖grad (theta t ω)‖ ^ 2 ∂P ≤
      ∫ ω, f (theta 0 ω) ∂P - ∫ ω, f (theta T ω) ∂P +
        (T : ℝ) * ((L * eta ^ 2 / 2) * sigmaSq) := by
    rw [Finset.mul_sum]
    have hle_sum : ∑ t ∈ Finset.range T, c * ∫ ω, ‖grad (theta t ω)‖ ^ 2 ∂P ≤
        ∑ t ∈ Finset.range T,
          ((∫ ω, f (theta t ω) ∂P - ∫ ω, f (theta (t + 1) ω) ∂P) +
            (L * eta ^ 2 / 2) * sigmaSq) :=
      Finset.sum_le_sum fun t _ ↦ by linarith [integral_f_succ_le hA t]
    rwa [Finset.sum_add_distrib, Finset.sum_range_sub' (fun t ↦ ∫ ω, f (theta t ω) ∂P) T,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle_sum
  have hlowT : fStar ≤ ∫ ω, f (theta T ω) ∂P := by
    simpa [Measure.real_def] using integral_mono (integrable_const fStar)
      (f_theta_integrable hA T) fun ω ↦ hA.lower_bound (theta T ω)
  have hdiff0 : ∫ ω, (f (theta 0 ω) - fStar) ∂P = ∫ ω, f (theta 0 ω) ∂P - fStar := by
    rw [integral_sub (f_theta_integrable hA 0) (integrable_const fStar), integral_const]
    simp [Measure.real_def]
  have hsum_nonneg : 0 ≤ ∑ t ∈ Finset.range T, ∫ ω, ‖grad (theta t ω)‖ ^ 2 ∂P :=
    Finset.sum_nonneg fun t _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hhalf_sum : ((1 / 2 : ℝ) * eta * muH * (1 - rhoBias)) *
      ∑ t ∈ Finset.range T, ∫ ω, ‖grad (theta t ω)‖ ^ 2 ∂P ≤
      ∫ ω, (f (theta 0 ω) - fStar) ∂P + (T : ℝ) * ((L * eta ^ 2 / 2) * sigmaSq) := by
    linarith [mul_le_mul_of_nonneg_right hc_half hsum_nonneg]
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have heta_pos := hA.eta_pos
  have h1r_pos : 0 < 1 - rhoBias := sub_pos.mpr hA.rhoBias_lt_one
  have hden_pos : 0 < (1 / 2 : ℝ) * eta * (T : ℝ) * muH * (1 - rhoBias) := by positivity
  have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
  have hdiv : ((1 / 2 : ℝ) * eta * (T : ℝ) * muH * (1 - rhoBias)) *
      ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖grad (theta t ω)‖ ^ 2 ∂P) ≤
      ∫ ω, (f (theta 0 ω) - fStar) ∂P + (T : ℝ) * ((L * eta ^ 2 / 2) * sigmaSq) := by
    rw [show ((1 / 2 : ℝ) * eta * (T : ℝ) * muH * (1 - rhoBias)) *
        ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖grad (theta t ω)‖ ^ 2 ∂P) =
        ((1 / 2 : ℝ) * eta * muH * (1 - rhoBias)) *
          ∑ t ∈ Finset.range T, ∫ ω, ‖grad (theta t ω)‖ ^ 2 ∂P by field_simp]
    exact hhalf_sum
  refine ((le_div_iff₀' hden_pos).mpr hdiv).trans_eq ?_
  have heta_ne := heta_pos.ne'; have hmu_ne := hmu.ne'; have h1r_ne := h1r_pos.ne'
  field_simp

/-- Deterministic-initialization specialization of Theorem 2 (`nonconvex_stationarity_bound`) when
`θ_0 = theta0` everywhere. -/
theorem nonconvex_stationarity_bound_const [IsProbabilityMeasure P]
    (hA : PrecondOptAssump ℱ P f grad theta uHat H L fStar muH MH rhoBias sigmaSq eta)
    {T : ℕ} (hT : 0 < T)
    (heta : eta ≤ muH * (1 - rhoBias) / (L * (MH + rhoBias * muH) ^ 2))
    {theta0 : E} (h0 : ∀ ω, theta 0 ω = theta0) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖grad (theta t ω)‖ ^ 2 ∂P ≤
      2 * (f theta0 - fStar) / (eta * (T : ℝ) * muH * (1 - rhoBias)) +
        L * eta * sigmaSq / (muH * (1 - rhoBias)) := by
  have h := nonconvex_stationarity_bound hA hT heta
  rwa [show ∫ ω, (f (theta 0 ω) - fStar) ∂P = f theta0 - fStar by
    simp [h0, Measure.real_def]] at h

end NonconvexConvergence

/-! ### 4. Theorem 3 (`thm:pl`) and Corollary 1 (`cor:bc-better`) -/

section PLAndCorollary

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E] {ℱ : Filtration ℕ mΩ} {P : Measure[mΩ] Ω}
  {f : E → ℝ} {grad : E → E} {theta uHat : ℕ → Ω → E} {H : ℕ → Ω → (E →L[ℝ] E)}
  {L fStar muH MH rhoBias sigmaSq eta muPL : ℝ}

/-- One-step conditional affine contraction under Assumption 1 (`PrecondOptAssump`) and the
Polyak–Łojasiewicz condition (`PLCondition`) whenever `0 ≤ cBias`. -/
theorem condExp_sub_fStar_succ_ae_le [IsProbabilityMeasure P]
    (hA : PrecondOptAssump ℱ P f grad theta uHat H L fStar muH MH rhoBias sigmaSq eta)
    (hPL : PLCondition muPL fStar f grad) (hc : 0 ≤ cBias L muH MH rhoBias eta) (t : ℕ) :
    P[fun ω ↦ f (theta (t + 1) ω) - fStar | ℱ t] ≤ᵐ[P]
      fun ω ↦ (1 - 2 * muPL * cBias L muH MH rhoBias eta) * (f (theta t ω) - fStar) +
        (L * eta ^ 2 / 2) * sigmaSq := by
  rw [plCondition_iff] at hPL
  have hsub := condExp_sub (f_theta_integrable hA (t + 1)) (integrable_const fStar) (ℱ t)
  have hconst := condExp_const (μ := P) (ℱ.le t) fStar
  filter_upwards [hsub, condExp_f_succ_ae_le hA t] with ω hω hdesc
  have hcmul := mul_le_mul_of_nonneg_left (hPL.two_mul_sub_le_norm_sq (theta t ω)) hc
  change P[fun ω' ↦ f (theta (t + 1) ω') - fStar | ℱ t] ω ≤ _
  have hceq : P[fun ω' ↦ f (theta (t + 1) ω') - fStar | ℱ t] ω =
      P[fun ω' ↦ f (theta (t + 1) ω') | ℱ t] ω - fStar := by
    rw [show (fun ω' ↦ f (theta (t + 1) ω') - fStar) =
        (fun ω' ↦ f (theta (t + 1) ω')) - (fun _ ↦ fStar) from rfl, hω, Pi.sub_apply, hconst]
  rw [hceq]; linarith

/-- One-step unconditional affine contraction under `PrecondOptAssump` and `PLCondition`. -/
theorem integral_sub_fStar_succ_le [IsProbabilityMeasure P]
    (hA : PrecondOptAssump ℱ P f grad theta uHat H L fStar muH MH rhoBias sigmaSq eta)
    (hPL : PLCondition muPL fStar f grad) (hc : 0 ≤ cBias L muH MH rhoBias eta) (t : ℕ) :
    ∫ ω, (f (theta (t + 1) ω) - fStar) ∂P ≤
      (1 - 2 * muPL * cBias L muH MH rhoBias eta) * ∫ ω, (f (theta t ω) - fStar) ∂P +
        (L * eta ^ 2 / 2) * sigmaSq := by
  have hint1 := (f_theta_integrable hA t).sub (integrable_const fStar)
  have hmul_int : Integrable (fun ω ↦
      (1 - 2 * muPL * cBias L muH MH rhoBias eta) * (f (theta t ω) - fStar)) P :=
    hint1.const_mul _
  have hrhs_int : Integrable (fun ω ↦
      (1 - 2 * muPL * cBias L muH MH rhoBias eta) * (f (theta t ω) - fStar) +
        (L * eta ^ 2 / 2) * sigmaSq) P := hmul_int.add (integrable_const _)
  have hmono := integral_mono_ae integrable_condExp hrhs_int
    (condExp_sub_fStar_succ_ae_le hA hPL hc t)
  rw [integral_condExp (ℱ.le t), integral_add hmul_int (integrable_const _),
    integral_const_mul, integral_const] at hmono
  simpa [Measure.real_def] using hmono

/-- Unrolled PL linear convergence bound for any `0 < c_bias` with `2 μ_PL c_bias < 1`. -/
theorem pl_linear_convergence_of_cBias_pos [IsProbabilityMeasure P]
    (hA : PrecondOptAssump ℱ P f grad theta uHat H L fStar muH MH rhoBias sigmaSq eta)
    (hPL : PLCondition muPL fStar f grad) (hc_pos : 0 < cBias L muH MH rhoBias eta)
    (hcontr : 2 * muPL * cBias L muH MH rhoBias eta < 1) (T : ℕ) :
    ∫ ω, (f (theta T ω) - fStar) ∂P ≤
      (1 - 2 * muPL * cBias L muH MH rhoBias eta) ^ T * (∫ ω, (f (theta 0 ω) - fStar) ∂P) +
        L * eta ^ 2 * sigmaSq / (4 * muPL * cBias L muH MH rhoBias eta) := by
  have hmuPL : 0 < muPL := (plCondition_iff.mp hPL).pos
  set c := cBias L muH MH rhoBias eta; set r := 1 - 2 * muPL * c
  set ν := (L * eta ^ 2 / 2) * sigmaSq
  have hr0 : 0 ≤ r := by linarith
  have h1r_pos : 0 < 1 - r := by simp only [r, sub_sub_cancel]; positivity
  have hgeom_unroll : ∀ n : ℕ, ∫ ω, (f (theta n ω) - fStar) ∂P ≤
      r ^ n * (∫ ω, (f (theta 0 ω) - fStar) ∂P) + (∑ k ∈ Finset.range n, r ^ k) * ν := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      have hstep := integral_sub_fStar_succ_le hA hPL hc_pos.le n
      have hmul := mul_le_mul_of_nonneg_left ih hr0
      have hsum_succ : r * (∑ k ∈ Finset.range n, r ^ k) + 1 =
          ∑ k ∈ Finset.range (n + 1), r ^ k := by
        rw [Finset.sum_range_succ', Finset.mul_sum]; simp_rw [← pow_succ']; rw [pow_zero]
      calc ∫ ω, (f (theta (n + 1) ω) - fStar) ∂P
          ≤ r * (∫ ω, (f (theta n ω) - fStar) ∂P) + ν := hstep
        _ ≤ r * (r ^ n * (∫ ω, (f (theta 0 ω) - fStar) ∂P) +
              (∑ k ∈ Finset.range n, r ^ k) * ν) + ν := by linarith
        _ = r ^ (n + 1) * (∫ ω, (f (theta 0 ω) - fStar) ∂P) +
              (∑ k ∈ Finset.range (n + 1), r ^ k) * ν := by rw [← hsum_succ]; ring
  have hgeom_sum : ∑ k ∈ Finset.range T, r ^ k ≤ (1 - r)⁻¹ := by
    have htel : (1 - r) * ∑ k ∈ Finset.range T, r ^ k = 1 - r ^ T := by
      rw [Finset.mul_sum]
      simp_rw [show ∀ k : ℕ, (1 - r) * r ^ k = r ^ k - r ^ (k + 1) from fun _ ↦ by ring]
      rw [Finset.sum_range_sub' (fun k ↦ r ^ k) T, pow_zero]
    exact ((le_inv_mul_iff₀ h1r_pos).mpr (by linarith [pow_nonneg hr0 T])).trans_eq (mul_one _)
  have hν_nonneg : 0 ≤ ν := by
    have := hA.L_pos.le; have := hA.sigmaSq_nonneg; positivity
  have hnoise_eq : (1 - r)⁻¹ * ν = L * eta ^ 2 * sigmaSq / (4 * muPL * c) := by
    have hc_ne := hc_pos.ne'; have hmu_ne := hmuPL.ne'
    rw [show 1 - r = 2 * muPL * c by simp [r]]; dsimp only [ν]; field_simp; ring
  exact (hgeom_unroll T).trans
    (by linarith [mul_le_mul_of_nonneg_right hgeom_sum hν_nonneg, hnoise_eq])

/-- **Theorem 3 (Linear convergence to a smaller neighborhood):**
Under `PrecondOptAssump`, `PLCondition`, the step-size bound of Theorem 2, and
`2 μ_PL c_bias < 1`,
`E[f(θ_T) - f⋆] ≤ (1 - 2 μ_PL c_bias)^T E[f(θ_0) - f⋆] + L η² σ² / (4 μ_PL c_bias)`. -/
theorem pl_linear_convergence [IsProbabilityMeasure P]
    (hA : PrecondOptAssump ℱ P f grad theta uHat H L fStar muH MH rhoBias sigmaSq eta)
    (hPL : PLCondition muPL fStar f grad)
    (heta : eta ≤ muH * (1 - rhoBias) / (L * (MH + rhoBias * muH) ^ 2))
    (hcontr : 2 * muPL * cBias L muH MH rhoBias eta < 1) (T : ℕ) :
    ∫ ω, (f (theta T ω) - fStar) ∂P ≤
      (1 - 2 * muPL * cBias L muH MH rhoBias eta) ^ T * (∫ ω, (f (theta 0 ω) - fStar) ∂P) +
        L * eta ^ 2 * sigmaSq / (4 * muPL * cBias L muH MH rhoBias eta) := by
  obtain ⟨hmu, hle⟩ := muH_pos_and_le_of_assump hA
  exact pl_linear_convergence_of_cBias_pos hA hPL
    (cBias_pos hA.L_pos hmu hle hA.rhoBias_nonneg hA.rhoBias_lt_one hA.eta_pos heta) hcontr T

/-- Deterministic-initialization specialization of Theorem 3 (`pl_linear_convergence`) when
`θ_0 = theta0` everywhere. -/
theorem pl_linear_convergence_const [IsProbabilityMeasure P]
    (hA : PrecondOptAssump ℱ P f grad theta uHat H L fStar muH MH rhoBias sigmaSq eta)
    (hPL : PLCondition muPL fStar f grad)
    (heta : eta ≤ muH * (1 - rhoBias) / (L * (MH + rhoBias * muH) ^ 2))
    (hcontr : 2 * muPL * cBias L muH MH rhoBias eta < 1) (T : ℕ)
    {theta0 : E} (h0 : ∀ ω, theta 0 ω = theta0) :
    ∫ ω, (f (theta T ω) - fStar) ∂P ≤
      (1 - 2 * muPL * cBias L muH MH rhoBias eta) ^ T * (f theta0 - fStar) +
        L * eta ^ 2 * sigmaSq / (4 * muPL * cBias L muH MH rhoBias eta) := by
  have h := pl_linear_convergence hA hPL heta hcontr T
  rwa [show ∫ ω, (f (theta 0 ω) - fStar) ∂P = f theta0 - fStar by
    simp [h0, Measure.real_def]] at h

/-- **Corollary 1, part 1:** If `c_BC > c_std` and `0 < μ_PL`, then the
PL contraction factor is strictly smaller for the bias-corrected update. -/
theorem bc_better_contraction {L muH MH eta muPL rhoStd rhoBC : ℝ} (hmuPL : 0 < muPL)
    (hc : cBias L muH MH rhoStd eta < cBias L muH MH rhoBC eta) :
    1 - 2 * muPL * cBias L muH MH rhoBC eta < 1 - 2 * muPL * cBias L muH MH rhoStd eta := by
  nlinarith

/-- **Corollary 1, part 2:** If `σ_BC² / c_BC < σ_std² / c_std` (with
`0 < L`, `0 < η`, `0 < μ_PL`), then the asymptotic suboptimality floor is strictly smaller for the
bias-corrected update. -/
theorem bc_better_neighborhood {L muH MH eta muPL rhoStd rhoBC sigmaSqStd sigmaSqBC : ℝ}
    (hL : 0 < L) (heta : 0 < eta) (hmuPL : 0 < muPL)
    (hvar : sigmaSqBC / cBias L muH MH rhoBC eta < sigmaSqStd / cBias L muH MH rhoStd eta) :
    L * eta ^ 2 * sigmaSqBC / (4 * muPL * cBias L muH MH rhoBC eta) <
      L * eta ^ 2 * sigmaSqStd / (4 * muPL * cBias L muH MH rhoStd eta) := by
  rw [show L * eta ^ 2 * sigmaSqBC / (4 * muPL * cBias L muH MH rhoBC eta) =
        (L * eta ^ 2 / (4 * muPL)) * (sigmaSqBC / cBias L muH MH rhoBC eta) by ring,
    show L * eta ^ 2 * sigmaSqStd / (4 * muPL * cBias L muH MH rhoStd eta) =
        (L * eta ^ 2 / (4 * muPL)) * (sigmaSqStd / cBias L muH MH rhoStd eta) by ring]
  exact mul_lt_mul_of_pos_left hvar (by positivity)

/-- **Corollary 1:** Combined contraction and asymptotic-neighborhood
improvement when both updates satisfy Theorem 3's PL contraction condition (`0 < 2 μ_PL c < 1`),
`c_std < c_BC`, and `σ_BC² / c_BC < σ_std² / c_std`. -/
theorem bc_better_convergence {L muH MH eta muPL rhoStd rhoBC sigmaSqStd sigmaSqBC : ℝ}
    (hL : 0 < L) (heta : 0 < eta) (hmuPL : 0 < muPL)
    (hcStd_pos : 0 < 2 * muPL * cBias L muH MH rhoStd eta)
    (hcBC_lt : 2 * muPL * cBias L muH MH rhoBC eta < 1)
    (hc : cBias L muH MH rhoStd eta < cBias L muH MH rhoBC eta)
    (hvar : sigmaSqBC / cBias L muH MH rhoBC eta < sigmaSqStd / cBias L muH MH rhoStd eta) :
    (0 < 1 - 2 * muPL * cBias L muH MH rhoBC eta ∧
      1 - 2 * muPL * cBias L muH MH rhoBC eta < 1 - 2 * muPL * cBias L muH MH rhoStd eta ∧
      1 - 2 * muPL * cBias L muH MH rhoStd eta < 1) ∧
      L * eta ^ 2 * sigmaSqBC / (4 * muPL * cBias L muH MH rhoBC eta) <
        L * eta ^ 2 * sigmaSqStd / (4 * muPL * cBias L muH MH rhoStd eta) :=
  ⟨⟨by linarith, bc_better_contraction hmuPL hc, by linarith⟩,
    bc_better_neighborhood hL heta hmuPL hvar⟩

end PLAndCorollary

/-! ### 5. Joint Non-Vacuity Witness on Nonconvex PL Objective -/

section NonVacuityWitness

private def coinMeasure : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.count

private local instance instCoinProbability : IsProbabilityMeasure coinMeasure := by
  refine ⟨?_⟩
  rw [coinMeasure, smul_apply, smul_eq_mul, Measure.count_univ]
  simpa using ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private noncomputable def rademacherMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ coinMeasure)

private local instance instRademacherProbability : IsProbabilityMeasure rademacherMeasure :=
  show IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ ↦ coinMeasure)) from inferInstance

private def rademacherFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) where
  seq t := MeasureTheory.Filtration.piFinset (X := fun _ : ℕ ↦ Bool) (Finset.range t)
  mono' _ _ hmn := MeasureTheory.Filtration.piFinset.mono (Finset.range_mono hmn)
  le' t := MeasureTheory.Filtration.piFinset.le (Finset.range t)

private def witnessGrad (x : ℝ) : ℝ := 2 * x + 3 * Real.sin (2 * x)

private lemma continuous_witnessGrad : Continuous witnessGrad :=
  show Continuous (fun x ↦ 2 * x + 3 * Real.sin (2 * x)) by fun_prop

private lemma hasLipschitzGrad_plNonconvexWitness :
    TauCeti.HasLipschitzGrad 8 TauCeti.plNonconvexWitness witnessGrad := by
  refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
  · refine (TauCeti.hasDerivAt_plNonconvexWitness x).hasFDerivAt.congr_fderiv ?_
    ext; simp [witnessGrad, innerSL_apply_apply, mul_comm]
  · have hsin := Real.abs_sin_sub_sin_le (2 * x) (2 * y)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, witnessGrad, witnessGrad,
      show 2 * x + 3 * Real.sin (2 * x) - (2 * y + 3 * Real.sin (2 * y)) =
        2 * (x - y) + 3 * (Real.sin (2 * x) - Real.sin (2 * y)) by ring]
    have h2 : |2 * (x - y)| = 2 * |x - y| := by rw [abs_mul, abs_of_pos (by norm_num)]
    have h3 : |3 * (Real.sin (2 * x) - Real.sin (2 * y))| =
        3 * |Real.sin (2 * x) - Real.sin (2 * y)| := by rw [abs_mul, abs_of_pos (by norm_num)]
    have h2xy : |2 * x - 2 * y| = 2 * |x - y| := by
      rw [show 2 * x - 2 * y = 2 * (x - y) by ring, abs_mul, abs_of_pos (by norm_num)]
    linarith [abs_add_le (2 * (x - y)) (3 * (Real.sin (2 * x) - Real.sin (2 * y)))]

private def witnessNoise (t : ℕ) (ω : ℕ → Bool) : ℝ :=
  if ω t then (1 / 10 : ℝ) else (-1 / 10 : ℝ)

private def witnessTheta : ℕ → (ℕ → Bool) → ℝ
  | 0, _ => 1
  | t + 1, ω =>
      witnessTheta t ω - (1 / 64 : ℝ) * ((7 / 4 : ℝ) * witnessGrad (witnessTheta t ω) +
        witnessNoise t ω)

private def witnessUHat (t : ℕ) (ω : ℕ → Bool) : ℝ :=
  (7 / 4 : ℝ) * witnessGrad (witnessTheta t ω) + witnessNoise t ω

private lemma measurable_coord_rademacherFiltration (t : ℕ) :
    Measurable[rademacherFiltration (t + 1)] (fun ω : ℕ → Bool ↦ ω t) :=
  show Measurable[rademacherFiltration (t + 1)]
      ((fun f : Finset.range (t + 1) → Bool ↦
        f ⟨t, Finset.mem_range.mpr (Nat.lt_succ_self t)⟩) ∘ (Finset.range (t + 1)).restrict) from
    (measurable_pi_apply _).comp (comap_measurable _)

private lemma stronglyMeasurable_witnessNoise (t : ℕ) :
    StronglyMeasurable[MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω t) inferInstance]
      (witnessNoise t) :=
  (Measurable.of_discrete (f := fun b : Bool ↦
    if b then (1 / 10 : ℝ) else (-1 / 10 : ℝ))).stronglyMeasurable.comp_measurable
    (comap_measurable _)

private lemma witnessNoise_adapted (t : ℕ) :
    StronglyMeasurable[rademacherFiltration (t + 1)] (witnessNoise t) :=
  (stronglyMeasurable_witnessNoise t).mono (measurable_coord_rademacherFiltration t).comap_le

private lemma witnessTheta_adapted (t : ℕ) :
    StronglyMeasurable[rademacherFiltration t] (witnessTheta t) := by
  induction t with
  | zero => exact stronglyMeasurable_const
  | succ t ih =>
    have h1 := ih.mono (rademacherFiltration.mono (Nat.le_succ t))
    have h2 := ((continuous_witnessGrad.comp_stronglyMeasurable ih).mono
      (rademacherFiltration.mono (Nat.le_succ t))).const_mul (7 / 4 : ℝ)
    exact h1.sub ((h2.add (witnessNoise_adapted t)).const_mul (1 / 64 : ℝ))

private lemma witnessUHat_adapted (t : ℕ) :
    StronglyMeasurable[rademacherFiltration (t + 1)] (witnessUHat t) :=
  (((continuous_witnessGrad.comp_stronglyMeasurable (witnessTheta_adapted t)).mono
    (rademacherFiltration.mono (Nat.le_succ t))).const_mul (7 / 4 : ℝ)).add
    (witnessNoise_adapted t)

private lemma witnessNoise_memLp (t : ℕ) : MemLp (witnessNoise t) 2 rademacherMeasure :=
  MemLp.of_bound
    ((witnessNoise_adapted t).mono (rademacherFiltration.le _)).aestronglyMeasurable
    (1 / 10 : ℝ) (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [witnessNoise]; cases ω t <;> norm_num)

private lemma witnessGrad_memLp {t : ℕ} {g : (ℕ → Bool) → ℝ}
    (hsm : StronglyMeasurable[rademacherFiltration t] g) (h2 : MemLp g 2 rademacherMeasure) :
    MemLp (fun ω ↦ witnessGrad (g ω)) 2 rademacherMeasure := by
  have hcont : Continuous (fun x : ℝ ↦ 3 * Real.sin (2 * x)) := by fun_prop
  have hsin : MemLp (fun ω ↦ 3 * Real.sin (2 * g ω)) 2 rademacherMeasure :=
    MemLp.of_bound ((hcont.comp_stronglyMeasurable hsm).mono
      (rademacherFiltration.le t)).aestronglyMeasurable 3
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num)]
        nlinarith [Real.abs_sin_le_one (2 * g ω)])
  change MemLp ((fun ω ↦ 2 * g ω) + fun ω ↦ 3 * Real.sin (2 * g ω)) 2 rademacherMeasure
  exact (h2.const_mul 2).add hsin

private lemma witnessTheta_and_uHat_memLp (t : ℕ) :
    MemLp (witnessTheta t) 2 rademacherMeasure ∧ MemLp (witnessUHat t) 2 rademacherMeasure := by
  induction t with
  | zero =>
    have h0 : MemLp (witnessTheta 0) 2 rademacherMeasure := memLp_const (1 : ℝ)
    exact ⟨h0, ((witnessGrad_memLp (witnessTheta_adapted 0) h0).const_mul _).add
      (witnessNoise_memLp 0)⟩
  | succ t ih =>
    have hth : MemLp (witnessTheta (t + 1)) 2 rademacherMeasure :=
      ih.1.sub (ih.2.const_smul (1 / 64 : ℝ))
    exact ⟨hth, ((witnessGrad_memLp (witnessTheta_adapted (t + 1)) hth).const_mul _).add
      (witnessNoise_memLp (t + 1))⟩

private lemma indep_coord_rademacherFiltration (t : ℕ) :
    Indep (MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω t) inferInstance)
      (rademacherFiltration t) rademacherMeasure := by
  have hi : iIndepFun (fun (i : ℕ) (ω : ℕ → Bool) ↦ ω i) rademacherMeasure :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ (b : Bool) ↦ b) (fun _ ↦ measurable_id)
  have hfin := hi.indepFun_finset {t} (Finset.range t)
    (Finset.disjoint_singleton_left.mpr Finset.notMem_range_self) (fun i ↦ measurable_pi_apply i)
  have hm : Measurable (fun x : ({t} : Finset ℕ) → Bool ↦
      x ⟨t, Finset.mem_singleton_self t⟩) :=
    @measurable_pi_apply _ (fun _ : ({t} : Finset ℕ) ↦ Bool) _ ⟨t, Finset.mem_singleton_self t⟩
  have hcomp : (fun ω : ℕ → Bool ↦ ω t) =
      (fun x : ({t} : Finset ℕ) → Bool ↦ x ⟨t, Finset.mem_singleton_self t⟩) ∘
        (fun ω (i : ({t} : Finset ℕ)) ↦ ω i) := rfl
  exact indep_of_indep_of_le_left hfin (hcomp ▸ (hm.comp (comap_measurable _)).comap_le)

private lemma integral_witnessNoise (t : ℕ) : ∫ ω, witnessNoise t ω ∂rademacherMeasure = 0 := by
  have hmap : rademacherMeasure.map (fun ω : ℕ → Bool ↦ ω t) = coinMeasure := by
    simpa only [rademacherMeasure] using
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ coinMeasure) t
  have him : ∫ b : Bool, (if b then (1 / 10 : ℝ) else (-1 / 10 : ℝ))
      ∂(rademacherMeasure.map (fun ω : ℕ → Bool ↦ ω t)) =
      ∫ ω, witnessNoise t ω ∂rademacherMeasure :=
    integral_map (measurable_pi_apply t).aemeasurable
      (Measurable.of_discrete).aestronglyMeasurable
  rw [← him, hmap, coinMeasure, integral_smul_measure, integral_count]
  simp; norm_num

private lemma condExp_witnessUHat (t : ℕ) :
    rademacherMeasure[witnessUHat t | rademacherFiltration t] =ᵐ[rademacherMeasure]
      fun ω ↦ (7 / 4 : ℝ) * witnessGrad (witnessTheta t ω) := by
  have hgrad_sm : StronglyMeasurable[rademacherFiltration t]
      (fun ω ↦ (7 / 4 : ℝ) * witnessGrad (witnessTheta t ω)) :=
    (continuous_witnessGrad.comp_stronglyMeasurable (witnessTheta_adapted t)).const_mul _
  have hgrad_int : Integrable (fun ω ↦ (7 / 4 : ℝ) * witnessGrad (witnessTheta t ω))
      rademacherMeasure := by
    rw [show (fun ω ↦ (7 / 4 : ℝ) * witnessGrad (witnessTheta t ω)) =
        witnessUHat t - witnessNoise t from funext fun ω ↦ (add_sub_cancel_right _ _).symm]
    exact ((witnessTheta_and_uHat_memLp t).2.sub (witnessNoise_memLp t)).integrable one_le_two
  have hadd := condExp_add hgrad_int ((witnessNoise_memLp t).integrable one_le_two)
    (rademacherFiltration t)
  have hcf := condExp_of_stronglyMeasurable (rademacherFiltration.le t) hgrad_sm hgrad_int
  have hind := condExp_indep_eq ((measurable_pi_apply t).comap_le)
    (rademacherFiltration.le t) (stronglyMeasurable_witnessNoise t)
    (indep_coord_rademacherFiltration t)
  filter_upwards [hadd, hind] with ω h1 h2
  change rademacherMeasure[(fun ω' ↦ (7 / 4 : ℝ) * witnessGrad (witnessTheta t ω')) +
    witnessNoise t | rademacherFiltration t] ω = _
  rw [h1, Pi.add_apply, hcf, h2, integral_witnessNoise t, add_zero]

/-- **Joint Non-Vacuity Witness:** There exists a genuine probability space, filtration,
nonconvex `PLCondition` objective (`TauCeti.plNonconvexWitness`), symmetric positive-definite
preconditioner, and biased noisy stochastic sequence satisfying all hypotheses of
`PrecondOptAssump`, Theorem 2 (`nonconvex_stationarity_bound`), and Theorem 3
(`pl_linear_convergence`) simultaneously with strictly positive `ρ_bias`, strictly positive `σ²`,
and non-minimal initialization. -/
theorem exists_precondOptAssump_pl_nonconvex :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℕ mΩ) (P : Measure[mΩ] Ω)
      (f : ℝ → ℝ) (grad : ℝ → ℝ) (theta uHat : ℕ → Ω → ℝ) (H : ℕ → Ω → (ℝ →L[ℝ] ℝ))
      (L fStar muH MH rhoBias sigmaSq eta muPL : ℝ),
      IsProbabilityMeasure P ∧ ¬ ConvexOn ℝ Set.univ f ∧
      PrecondOptAssump ℱ P f grad theta uHat H L fStar muH MH rhoBias sigmaSq eta ∧
      PLCondition muPL fStar f grad ∧ 0 < rhoBias ∧ 0 < sigmaSq ∧
      eta ≤ muH * (1 - rhoBias) / (L * (MH + rhoBias * muH) ^ 2) ∧
      0 < 2 * muPL * cBias L muH MH rhoBias eta ∧
      2 * muPL * cBias L muH MH rhoBias eta < 1 ∧
      ∃ ω : Ω, fStar < f (theta 0 ω) := by
  let wH : ℕ → (ℕ → Bool) → (ℝ →L[ℝ] ℝ) :=
    fun _ _ ↦ (3 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  refine ⟨ℕ → Bool, inferInstance, rademacherFiltration, rademacherMeasure,
    TauCeti.plNonconvexWitness, witnessGrad, witnessTheta, witnessUHat, wH,
    8, 0, 1, 2, (1 / 4 : ℝ), (1 / 100 : ℝ), (1 / 64 : ℝ), (1 / 32 : ℝ),
    instRademacherProbability, TauCeti.not_convexOn_plNonconvexWitness,
    ?_, ?_, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · refine
      { smooth := hasLipschitzGrad_plNonconvexWitness
        L_pos := by norm_num
        lower_bound := TauCeti.plNonconvexWitness_nonneg
        spectral_bounds := fun _ _ ↦ by
          rw [operatorSpectralBounds_iff]
          refine ⟨by norm_num, by norm_num, fun x y ↦ ?_, fun x ↦ ?_⟩
          · simp only [wH, ContinuousLinearMap.coe_coe, smul_apply,
              ContinuousLinearMap.id_apply, real_inner_smul_left, real_inner_smul_right]
          · simp only [wH, smul_apply, ContinuousLinearMap.coe_id', id_eq,
              real_inner_smul_right, real_inner_self_eq_norm_sq]
            constructor <;> nlinarith [sq_nonneg ‖x‖]
        rhoBias_nonneg := by norm_num
        rhoBias_lt_one := by norm_num
        sigmaSq_nonneg := by norm_num
        eta_pos := by norm_num
        theta_zero_adapted := witnessTheta_adapted 0
        theta_zero_L2 := (witnessTheta_and_uHat_memLp 0).1
        theta_step := fun _ _ ↦ rfl
        uHat_adapted := witnessUHat_adapted
        uHat_L2 := fun t ↦ (witnessTheta_and_uHat_memLp t).2
        rel_bias_le := fun t ↦ by
          filter_upwards [condExp_witnessUHat t] with ω hω
          rw [hω]
          have heq : (7 / 4 : ℝ) * witnessGrad (witnessTheta t ω) -
              wH t ω (witnessGrad (witnessTheta t ω)) =
              (1 / 4 : ℝ) * witnessGrad (witnessTheta t ω) := by
            simp only [wH, smul_apply, ContinuousLinearMap.coe_id', id_eq, smul_eq_mul]; ring
          rw [heq, norm_mul, Real.norm_of_nonneg (by norm_num)]; norm_num
        cond_var_le := fun t ↦ by
          have hdiff : (fun ω' ↦ ‖witnessUHat t ω' -
              rademacherMeasure[witnessUHat t | rademacherFiltration t] ω'‖ ^ 2)
              =ᵐ[rademacherMeasure] fun _ ↦ (1 / 100 : ℝ) := by
            filter_upwards [condExp_witnessUHat t] with ω' hω'
            rw [hω', witnessUHat, add_sub_cancel_left]
            dsimp only [witnessNoise]; cases ω' t <;> norm_num
          have hconst : rademacherMeasure[fun _ : ℕ → Bool ↦ (1 / 100 : ℝ) |
              rademacherFiltration t] = fun _ ↦ (1 / 100 : ℝ) :=
            condExp_const (rademacherFiltration.le t) (1 / 100 : ℝ)
          filter_upwards [condExp_congr_ae (m := rademacherFiltration t) hdiff] with ω hω
          rw [condUpdateVar_apply, hω, hconst] }
  · rw [plCondition_iff]; exact TauCeti.isPolyakLojasiewicz_plNonconvexWitness
  · rw [cBias_apply]; norm_num
  · rw [cBias_apply]; norm_num
  · refine ⟨fun _ ↦ true, ?_⟩
    rw [TauCeti.plNonconvexWitness_def]
    change 0 < (1 : ℝ) ^ 2 + 3 * Real.sin 1 ^ 2
    positivity

end NonVacuityWitness

end Papers.arxiv_2605_20756

end
