module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hedvig Borgen Reiersrud, Clara Bertinelli
   Salucci, Riccardo De Bin, Alessandra Rosalba Brazzale, "Likelihood-Based Confidence Curves
   for Bounded Parameters", arXiv:2610.28235 (v1), https://arxiv.org/abs/2610.28235v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Signal-Plus-Background Experiment (Section 6)

Formalizes Section 6 (`sec:application`) of `arXiv:2610.28235v1`: joint Poisson–Gaussian
models (`spbJointMeasure1D`, `spbJointMeasure`), 1D log-likelihood (`spbLogLik1D`),
derivatives, observed Fisher information `obsInfo1D` (`PosDef`), Schur inverse
`(μ + β)^2 / n + σβ^2`, global maximization at `profiledBeta1D`, multivariate log-likelihood
`spbLogLik`, block observed information `obsInfoBlock` (`PosDef`), Schur complement
`spbProfileInfo`, exact Woodbury inverse `spbProfileCov`, and `d = 2` specialization.
All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_28235

open MeasureTheory ProbabilityTheory Matrix
open scoped Real RealInnerProductSpace ENNReal NNReal

/-! ## Section 6.1: Poisson–Gaussian Joint Model -/

/-- Joint probability measure of `(N, Xβ)` in the 1D signal-plus-background model:
`N ~ Poisson(μ + β)` and `Xβ ~ N(β, σβ^2)` independently. -/
noncomputable def spbJointMeasure1D (μ β : ℝ) (hμβ : 0 ≤ μ + β) (σβ : ℝ)
    (_hσβ : 0 ≤ σβ) : Measure (ℕ × ℝ) :=
  (poissonMeasure (NNReal.mk (μ + β) hμβ)).prod
    (gaussianReal β (NNReal.mk (σβ ^ 2) (sq_nonneg σβ)))

theorem spbJointMeasure1D_def (μ β : ℝ) (hμβ : 0 ≤ μ + β) (σβ : ℝ) (hσβ : 0 ≤ σβ) :
    spbJointMeasure1D μ β hμβ σβ hσβ = (poissonMeasure (NNReal.mk (μ + β) hμβ)).prod
      (gaussianReal β (NNReal.mk (σβ ^ 2) (sq_nonneg σβ))) := by rfl

@[simp]
theorem spbJointMeasure1D_apply (μ β : ℝ) (hμβ : 0 ≤ μ + β) (σβ : ℝ) (hσβ : 0 ≤ σβ)
    (s : Set (ℕ × ℝ)) : spbJointMeasure1D μ β hμβ σβ hσβ s =
    ((poissonMeasure (NNReal.mk (μ + β) hμβ)).prod
      (gaussianReal β (NNReal.mk (σβ ^ 2) (sq_nonneg σβ)))) s := by rfl

instance instIsProbabilityMeasureSpbJointMeasure1D (μ β : ℝ) (hμβ : 0 ≤ μ + β)
    (σβ : ℝ) (hσβ : 0 ≤ σβ) : IsProbabilityMeasure (spbJointMeasure1D μ β hμβ σβ hσβ) := by
  rw [spbJointMeasure1D_def]; infer_instance

theorem spbJointMeasure1D_fst (μ β : ℝ) (hμβ : 0 ≤ μ + β) (σβ : ℝ) (hσβ : 0 ≤ σβ) :
    (spbJointMeasure1D μ β hμβ σβ hσβ).fst = poissonMeasure (NNReal.mk (μ + β) hμβ) := by
  rw [spbJointMeasure1D_def, Measure.fst_prod]

theorem spbJointMeasure1D_snd (μ β : ℝ) (hμβ : 0 ≤ μ + β) (σβ : ℝ) (hσβ : 0 ≤ σβ) :
    (spbJointMeasure1D μ β hμβ σβ hσβ).snd =
      gaussianReal β (NNReal.mk (σβ ^ 2) (sq_nonneg σβ)) := by
  rw [spbJointMeasure1D_def, Measure.snd_prod]

/-- Joint probability measure of `(N, Xβ)` in the `d`-channel signal-plus-background model:
`N i ~ Poisson(μ i + β i)` independently and `Xβ ~ N_d(β, Sigmaβ)`. -/
noncomputable def spbJointMeasure {d : ℕ} (μ β : EuclideanSpace ℝ (Fin d))
    (hμβ : ∀ i, 0 ≤ μ i + β i) (Sigmaβ : Matrix (Fin d) (Fin d) ℝ) :
    Measure ((Fin d → ℕ) × EuclideanSpace ℝ (Fin d)) :=
  (Measure.pi fun i ↦ poissonMeasure (NNReal.mk (μ i + β i) (hμβ i))).prod
    (multivariateGaussian β Sigmaβ)

theorem spbJointMeasure_def {d : ℕ} (μ β : EuclideanSpace ℝ (Fin d))
    (hμβ : ∀ i, 0 ≤ μ i + β i) (Sigmaβ : Matrix (Fin d) (Fin d) ℝ) :
    spbJointMeasure μ β hμβ Sigmaβ =
      (Measure.pi fun i ↦ poissonMeasure (NNReal.mk (μ i + β i) (hμβ i))).prod
        (multivariateGaussian β Sigmaβ) := by rfl

@[simp]
theorem spbJointMeasure_apply {d : ℕ} (μ β : EuclideanSpace ℝ (Fin d))
    (hμβ : ∀ i, 0 ≤ μ i + β i) (Sigmaβ : Matrix (Fin d) (Fin d) ℝ)
    (s : Set ((Fin d → ℕ) × EuclideanSpace ℝ (Fin d))) : spbJointMeasure μ β hμβ Sigmaβ s =
    ((Measure.pi fun i ↦ poissonMeasure (NNReal.mk (μ i + β i) (hμβ i))).prod
      (multivariateGaussian β Sigmaβ)) s := by rfl

instance instIsProbabilityMeasureSpbJointMeasure {d : ℕ} (μ β : EuclideanSpace ℝ (Fin d))
    (hμβ : ∀ i, 0 ≤ μ i + β i) (Sigmaβ : Matrix (Fin d) (Fin d) ℝ) :
    IsProbabilityMeasure (spbJointMeasure μ β hμβ Sigmaβ) := by
  rw [spbJointMeasure_def]; infer_instance

theorem spbJointMeasure_fst {d : ℕ} (μ β : EuclideanSpace ℝ (Fin d))
    (hμβ : ∀ i, 0 ≤ μ i + β i) (Sigmaβ : Matrix (Fin d) (Fin d) ℝ) :
    (spbJointMeasure μ β hμβ Sigmaβ).fst =
      Measure.pi fun i ↦ poissonMeasure (NNReal.mk (μ i + β i) (hμβ i)) := by
  rw [spbJointMeasure_def, Measure.fst_prod]

theorem spbJointMeasure_snd {d : ℕ} (μ β : EuclideanSpace ℝ (Fin d))
    (hμβ : ∀ i, 0 ≤ μ i + β i) (Sigmaβ : Matrix (Fin d) (Fin d) ℝ) :
    (spbJointMeasure μ β hμβ Sigmaβ).snd = multivariateGaussian β Sigmaβ := by
  rw [spbJointMeasure_def, Measure.snd_prod]

/-! ## Section 6.2: One Parameter of Interest -/

/-- Joint log-likelihood (up to an additive constant independent of `μ, β`) for `d = 1`. -/
noncomputable def spbLogLik1D (n : ℕ) (xβ σβ μ β : ℝ) : ℝ :=
  (n : ℝ) * Real.log (μ + β) - (μ + β) - (xβ - β) ^ 2 / (2 * σβ ^ 2)

theorem spbLogLik1D_def (n : ℕ) (xβ σβ μ : ℝ) : spbLogLik1D n xβ σβ μ = fun β ↦
    (n : ℝ) * Real.log (μ + β) - (μ + β) - (xβ - β) ^ 2 / (2 * σβ ^ 2) := by rfl

@[simp]
theorem spbLogLik1D_apply (n : ℕ) (xβ σβ μ β : ℝ) : spbLogLik1D n xβ σβ μ β =
    (n : ℝ) * Real.log (μ + β) - (μ + β) - (xβ - β) ^ 2 / (2 * σβ ^ 2) := by rfl

theorem log_jointDensity1D_eq_spbLogLik1D (n : ℕ) {xβ σβ μ β : ℝ}
    (hμβ : 0 < μ + β) (hσβ : 0 < σβ) :
    Real.log ((poissonMeasure (NNReal.mk (μ + β) hμβ.le)).real {n} *
        gaussianPDFReal β (NNReal.mk (σβ ^ 2) (sq_nonneg σβ)) xβ) =
      spbLogLik1D n xβ σβ μ β - Real.log (Nat.factorial n) -
        Real.log √(2 * Real.pi * σβ ^ 2) := by
  rw [poissonMeasure_real_singleton, gaussianPDFReal_def]; simp only [NNReal.coe_mk]
  have hpo : 0 < Real.exp (-(μ + β)) * (μ + β) ^ n / (Nat.factorial n : ℝ) := by positivity
  have hga : 0 < (√(2 * Real.pi * σβ ^ 2))⁻¹ *
      Real.exp (-(xβ - β) ^ 2 / (2 * σβ ^ 2)) := by positivity
  rw [Real.log_mul hpo.ne' hga.ne', Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (pow_ne_zero _ hμβ.ne'), Real.log_exp, Real.log_pow,
    Real.log_mul (inv_ne_zero (by positivity)) (by positivity), Real.log_inv, Real.log_exp,
    spbLogLik1D_apply]; ring

theorem continuousOn_spbLogLik1D_beta (n : ℕ) (xβ σβ μ : ℝ) :
    ContinuousOn (spbLogLik1D n xβ σβ μ) (Set.Ioi (-μ)) := by
  rw [spbLogLik1D_def]
  refine ((continuousOn_const.mul (ContinuousOn.log ?_ ?_)).sub ?_).sub ?_
  · exact (continuous_const.add continuous_id).continuousOn
  · intro β hβ; exact ne_of_gt (by linarith [Set.mem_Ioi.mp hβ])
  · exact (continuous_const.add continuous_id).continuousOn
  · exact (((continuous_const.sub continuous_id).pow 2).div_const _).continuousOn

theorem hasDerivAt_spbLogLik1D_mu (n : ℕ) (xβ σβ : ℝ) {μ β : ℝ} (hμβ : μ + β ≠ 0) :
    HasDerivAt (fun μ' ↦ spbLogLik1D n xβ σβ μ' β) ((n : ℝ) / (μ + β) - 1) μ := by
  simp_rw [spbLogLik1D_apply]
  have h1 : HasDerivAt (fun μ' : ℝ ↦ μ' + β) 1 μ := (hasDerivAt_id μ).add_const β
  have h2 : HasDerivAt (fun μ' : ℝ ↦ (n : ℝ) * Real.log (μ' + β)) ((n : ℝ) / (μ + β)) μ := by
    simpa [div_eq_mul_inv, mul_one] using (h1.log hμβ).const_mul (n : ℝ)
  exact (h2.sub h1).sub_const ((xβ - β) ^ 2 / (2 * σβ ^ 2))

theorem hasDerivAt_spbLogLik1D_beta (n : ℕ) (xβ σβ μ : ℝ) {β : ℝ} (hμβ : μ + β ≠ 0) :
    HasDerivAt (spbLogLik1D n xβ σβ μ) ((n : ℝ) / (μ + β) - 1 + (xβ - β) / σβ ^ 2) β := by
  rw [spbLogLik1D_def]
  have h1 : HasDerivAt (fun β' : ℝ ↦ μ + β') 1 β := (hasDerivAt_id β).const_add μ
  have h2 : HasDerivAt (fun β' : ℝ ↦ (n : ℝ) * Real.log (μ + β')) ((n : ℝ) / (μ + β)) β := by
    simpa [div_eq_mul_inv, mul_one] using (h1.log hμβ).const_mul (n : ℝ)
  have h3 : HasDerivAt (fun β' : ℝ ↦ (xβ - β') ^ 2 / (2 * σβ ^ 2)) (-(xβ - β) / σβ ^ 2) β := by
    convert (((hasDerivAt_id β).const_sub xβ).pow 2).div_const (2 * σβ ^ 2) using 1
    · ext x; simp
    · simp; ring
  convert (h2.sub h1).sub h3 using 1; ring

theorem hasDerivAt_score_spbLogLik1D_mu_mu (n : ℕ) {μ β : ℝ} (hμβ : μ + β ≠ 0) :
    HasDerivAt (fun μ' ↦ (n : ℝ) / (μ' + β) - 1) (-((n : ℝ) / (μ + β) ^ 2)) μ := by
  convert ((hasDerivAt_const μ (n : ℝ)).div ((hasDerivAt_id μ).add_const β) hμβ).sub_const 1
    using 1
  · ext x; simp
  · simp; ring

theorem hasDerivAt_score_spbLogLik1D_mu_beta (n : ℕ) (μ : ℝ) {β : ℝ} (hμβ : μ + β ≠ 0) :
    HasDerivAt (fun β' ↦ (n : ℝ) / (μ + β') - 1) (-((n : ℝ) / (μ + β) ^ 2)) β := by
  convert ((hasDerivAt_const β (n : ℝ)).div ((hasDerivAt_id β).const_add μ) hμβ).sub_const 1
    using 1
  · ext x; simp
  · simp; ring

theorem hasDerivAt_score_spbLogLik1D_beta_beta (n : ℕ) (xβ σβ μ : ℝ) {β : ℝ}
    (hμβ : μ + β ≠ 0) : HasDerivAt (fun β' ↦ (n : ℝ) / (μ + β') - 1 + (xβ - β') / σβ ^ 2)
      (-((n : ℝ) / (μ + β) ^ 2 + σβ⁻¹ ^ 2)) β := by
  have h2 : HasDerivAt (fun β' : ℝ ↦ (xβ - β') / σβ ^ 2) (-(σβ⁻¹ ^ 2)) β := by
    convert ((hasDerivAt_id β).const_sub xβ).div_const (σβ ^ 2) using 1
    · ext x; simp
    · simp; ring
  convert (hasDerivAt_score_spbLogLik1D_mu_beta n μ hμβ).add h2 using 1; ring

theorem neg_deriv2_spbLogLik1D_beta (n : ℕ) (xβ σβ μ : ℝ) {β : ℝ} (hμβ : 0 < μ + β) :
    -(deriv^[2] (spbLogLik1D n xβ σβ μ) β) = (n : ℝ) / (μ + β) ^ 2 + σβ⁻¹ ^ 2 := by
  have hev : deriv (spbLogLik1D n xβ σβ μ) =ᶠ[nhds β]
      fun β' ↦ (n : ℝ) / (μ + β') - 1 + (xβ - β') / σβ ^ 2 := by
    filter_upwards [Ioi_mem_nhds (show -μ < β by linarith)] with β' hβ'
    exact (hasDerivAt_spbLogLik1D_beta n xβ σβ μ (by linarith [Set.mem_Ioi.mp hβ'])).deriv
  change -(deriv (deriv (spbLogLik1D n xβ σβ μ)) β) = _
  rw [hev.deriv_eq, (hasDerivAt_score_spbLogLik1D_beta_beta n xβ σβ μ hμβ.ne').deriv]; ring

/-- Observed Fisher information matrix `I(μ, β)` for the 1D signal-plus-background model. -/
noncomputable def obsInfo1D (n : ℕ) (σβ μ β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ (n : ℝ) / (μ + β) ^ 2 + if i = 1 ∧ j = 1 then σβ⁻¹ ^ 2 else 0

theorem obsInfo1D_def (n : ℕ) (σβ μ β : ℝ) : obsInfo1D n σβ μ β = Matrix.of fun i j ↦
    (n : ℝ) / (μ + β) ^ 2 + if i = 1 ∧ j = 1 then σβ⁻¹ ^ 2 else 0 := by rfl

@[simp]
theorem obsInfo1D_apply (n : ℕ) (σβ μ β : ℝ) (i j : Fin 2) : obsInfo1D n σβ μ β i j =
    (n : ℝ) / (μ + β) ^ 2 + if i = 1 ∧ j = 1 then σβ⁻¹ ^ 2 else 0 := by rfl

theorem obsInfo1D_posDef {n : ℕ} {σβ μ β : ℝ} (hn : 0 < n) (hμβ : 0 < μ + β) (hσβ : 0 < σβ) :
    (obsInfo1D n σβ μ β).PosDef := by
  have hsym : (obsInfo1D n σβ μ β).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsym fun v hv ↦ ?_
  have hquad : star v ⬝ᵥ (obsInfo1D n σβ μ β) *ᵥ v =
      (n : ℝ) / (μ + β) ^ 2 * (v 0 + v 1) ^ 2 + σβ⁻¹ ^ 2 * (v 1) ^ 2 := by
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, obsInfo1D_apply]
    norm_num; ring
  rw [hquad]
  have hp : 0 < (n : ℝ) / (μ + β) ^ 2 := by positivity
  have hq : 0 < σβ⁻¹ ^ 2 := by positivity
  by_cases hv1 : v 1 = 0
  · have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (by ext i; fin_cases i <;> assumption)
    have hsq : 0 < (v 0 + v 1) ^ 2 := by rw [hv1, add_zero]; exact sq_pos_of_ne_zero hv0
    nlinarith [mul_pos hp hsq, sq_nonneg (v 1)]
  · nlinarith [mul_nonneg hp.le (sq_nonneg (v 0 + v 1)), mul_pos hq (sq_pos_of_ne_zero hv1)]

theorem obsInfo1D_schur_inv {n : ℕ} {σβ μ β : ℝ} (hn : 0 < n) (hμβ : 0 < μ + β)
    (hσβ : 0 < σβ) :
    (obsInfo1D n σβ μ β 0 0 - (obsInfo1D n σβ μ β 0 1) ^ 2 / obsInfo1D n σβ μ β 1 1)⁻¹ =
      (μ + β) ^ 2 / (n : ℝ) + σβ ^ 2 := by
  simp only [obsInfo1D_apply]
  norm_num
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden : (n : ℝ) / (μ + β) ^ 2 + σβ⁻¹ ^ 2 ≠ 0 := by positivity
  field_simp [hμβ.ne', hσβ.ne', hn_pos.ne', hden]; ring

/-- Closed-form profiled nuisance MLE `β̂(μ)` maximizing `β ↦ spbLogLik1D n xβ σβ μ β` over
`β > -μ`. -/
noncomputable def profiledBeta1D (n : ℕ) (xβ σβ μ : ℝ) : ℝ :=
  ((xβ - μ - σβ ^ 2) + √((xβ + μ - σβ ^ 2) ^ 2 + 4 * (n : ℝ) * σβ ^ 2)) / 2

theorem profiledBeta1D_def (n : ℕ) (xβ σβ : ℝ) : profiledBeta1D n xβ σβ = fun μ ↦
    ((xβ - μ - σβ ^ 2) + √((xβ + μ - σβ ^ 2) ^ 2 + 4 * (n : ℝ) * σβ ^ 2)) / 2 := by rfl

@[simp]
theorem profiledBeta1D_apply (n : ℕ) (xβ σβ μ : ℝ) : profiledBeta1D n xβ σβ μ =
    ((xβ - μ - σβ ^ 2) + √((xβ + μ - σβ ^ 2) ^ 2 + 4 * (n : ℝ) * σβ ^ 2)) / 2 := by rfl

theorem add_profiledBeta1D_pos {n : ℕ} {σβ : ℝ} (hn : 0 < n) (hσβ : 0 < σβ) (xβ μ : ℝ) :
    0 < μ + profiledBeta1D n xβ σβ μ := by
  rw [profiledBeta1D_apply]
  set b := xβ + μ - σβ ^ 2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdisc_gt : b ^ 2 < b ^ 2 + 4 * (n : ℝ) * σβ ^ 2 := by
    linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hn_pos) (sq_pos_of_pos hσβ)]
  have hsqrt : |b| < √(b ^ 2 + 4 * (n : ℝ) * σβ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg b) hdisc_gt
  have hneg : -b ≤ |b| := neg_le_abs b
  have hsum : μ + ((xβ - μ - σβ ^ 2) + √(b ^ 2 + 4 * (n : ℝ) * σβ ^ 2)) / 2 =
      (b + √(b ^ 2 + 4 * (n : ℝ) * σβ ^ 2)) / 2 := by simp only [b]; ring
  rw [hsum]; linarith

theorem hasDerivAt_spbLogLik1D_profiledBeta1D {n : ℕ} {σβ : ℝ} (hn : 0 < n) (hσβ : 0 < σβ)
    (xβ μ : ℝ) : HasDerivAt (spbLogLik1D n xβ σβ μ) 0 (profiledBeta1D n xβ σβ μ) := by
  have hy_pos : 0 < μ + profiledBeta1D n xβ σβ μ := add_profiledBeta1D_pos hn hσβ xβ μ
  convert hasDerivAt_spbLogLik1D_beta n xβ σβ μ hy_pos.ne' using 1
  have hdisc_nn : 0 ≤ (xβ + μ - σβ ^ 2) ^ 2 + 4 * (n : ℝ) * σβ ^ 2 := by positivity
  have hquad : ∀ y : ℝ, y = ((xβ + μ - σβ ^ 2) +
      √((xβ + μ - σβ ^ 2) ^ 2 + 4 * (n : ℝ) * σβ ^ 2)) / 2 →
      y ^ 2 - (xβ + μ - σβ ^ 2) * y - (n : ℝ) * σβ ^ 2 = 0 := fun y hy ↦ by
    rw [hy]; linear_combination (Real.sq_sqrt hdisc_nn) / 4
  have hzero : ∀ y : ℝ, y ≠ 0 → y ^ 2 - (xβ + μ - σβ ^ 2) * y - (n : ℝ) * σβ ^ 2 = 0 →
      (0 : ℝ) = (n : ℝ) / y - 1 + (xβ + μ - y) / σβ ^ 2 := fun y hy0 hq ↦ by
    field_simp [hy0, hσβ.ne']; linear_combination hq
  have hy_eq : μ + profiledBeta1D n xβ σβ μ = ((xβ + μ - σβ ^ 2) +
      √((xβ + μ - σβ ^ 2) ^ 2 + 4 * (n : ℝ) * σβ ^ 2)) / 2 := by
    simp only [profiledBeta1D_apply]; ring
  rw [show xβ - profiledBeta1D n xβ σβ μ = xβ + μ - (μ + profiledBeta1D n xβ σβ μ) by ring]
  exact hzero _ hy_pos.ne' (hquad _ hy_eq)

theorem deriv_spbLogLik1D_profiledBeta1D {n : ℕ} {σβ : ℝ} (hn : 0 < n) (hσβ : 0 < σβ)
    (xβ μ : ℝ) : deriv (spbLogLik1D n xβ σβ μ) (profiledBeta1D n xβ σβ μ) = 0 :=
  (hasDerivAt_spbLogLik1D_profiledBeta1D hn hσβ xβ μ).deriv

theorem strictConcaveOn_spbLogLik1D_beta (n : ℕ) (xβ : ℝ) {σβ : ℝ} (hσβ : 0 < σβ) (μ : ℝ) :
    StrictConcaveOn ℝ (Set.Ioi (-μ)) (spbLogLik1D n xβ σβ μ) := by
  refine strictConcaveOn_of_deriv2_neg' (convex_Ioi (-μ))
    (continuousOn_spbLogLik1D_beta n xβ σβ μ) fun β hβ ↦ ?_
  have hneg := neg_deriv2_spbLogLik1D_beta n xβ σβ μ (β := β) (by linarith [Set.mem_Ioi.mp hβ])
  have hpos : 0 < (n : ℝ) / (μ + β) ^ 2 + σβ⁻¹ ^ 2 := by positivity
  linarith

theorem spbLogLik1D_lt_profiledBeta1D {n : ℕ} {σβ : ℝ} (hn : 0 < n) (hσβ : 0 < σβ)
    (xβ : ℝ) {μ β : ℝ} (hμβ : -μ < β) (hne : β ≠ profiledBeta1D n xβ σβ μ) :
    spbLogLik1D n xβ σβ μ β < spbLogLik1D n xβ σβ μ (profiledBeta1D n xβ σβ μ) := by
  set βhat := profiledBeta1D n xβ σβ μ
  have hconc := strictConcaveOn_spbLogLik1D_beta n xβ hσβ μ
  have hmem_hat : βhat ∈ Set.Ioi (-μ) := by
    rw [Set.mem_Ioi]; linarith [add_profiledBeta1D_pos hn hσβ xβ μ]
  have hderiv := hasDerivAt_spbLogLik1D_profiledBeta1D hn hσβ xβ μ
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsl := hconc.lt_slope_of_hasDerivAt (Set.mem_Ioi.mpr hμβ) hmem_hat hlt hderiv
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hlt), zero_mul] at hsl; exact sub_pos.mp hsl
  · have hsl := hconc.slope_lt_of_hasDerivAt hmem_hat (Set.mem_Ioi.mpr hμβ) hgt hderiv
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hgt), zero_mul] at hsl; exact sub_neg.mp hsl

theorem spbLogLik1D_le_profiledBeta1D {n : ℕ} {σβ : ℝ} (hn : 0 < n) (hσβ : 0 < σβ)
    (xβ : ℝ) {μ β : ℝ} (hμβ : -μ < β) :
    spbLogLik1D n xβ σβ μ β ≤ spbLogLik1D n xβ σβ μ (profiledBeta1D n xβ σβ μ) := by
  by_cases h : β = profiledBeta1D n xβ σβ μ
  · rw [h]
  · exact (spbLogLik1D_lt_profiledBeta1D hn hσβ xβ hμβ h).le

theorem spbLogLik1D_eq_profiledBeta1D_iff {n : ℕ} {σβ : ℝ} (hn : 0 < n) (hσβ : 0 < σβ)
    (xβ : ℝ) {μ β : ℝ} (hμβ : -μ < β) :
    spbLogLik1D n xβ σβ μ β = spbLogLik1D n xβ σβ μ (profiledBeta1D n xβ σβ μ) ↔
      β = profiledBeta1D n xβ σβ μ :=
  ⟨fun heq ↦ by_contra fun hne ↦ (spbLogLik1D_lt_profiledBeta1D hn hσβ xβ hμβ hne).ne heq,
    fun h ↦ by rw [h]⟩

/-- When `n ≤ xβ`, the profiled nuisance MLE at `μ = 0` satisfies `n ≤ profiledBeta1D n xβ σβ 0`. -/
theorem nat_le_profiledBeta1D_zero {n : ℕ} {xβ σβ : ℝ} (hnx : (n : ℝ) ≤ xβ) :
    (n : ℝ) ≤ profiledBeta1D n xβ σβ 0 := by
  rw [profiledBeta1D_apply]
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hsq : (2 * (n : ℝ) - (xβ + 0 - σβ ^ 2)) ^ 2 ≤
      (xβ + 0 - σβ ^ 2) ^ 2 + 4 * (n : ℝ) * σβ ^ 2 := by nlinarith
  have hrt := Real.le_sqrt_of_sq_le hsq
  simp only [sub_zero, add_zero] at hrt ⊢
  linarith

/-- Global constrained maximization at the boundary `μ = 0` when `n ≤ xβ` (`template.tex:628`):
no `(μ, β)` with `μ ≥ 0` and `μ + β > 0` attains a higher log-likelihood than
`(0, profiledBeta1D n xβ σβ 0)`, so the constrained profiled LR statistic at `μ = 0` vanishes
(giving `cc(0) = 0.5`). -/
theorem spbLogLik1D_le_profiledBeta1D_zero_of_le {n : ℕ} {xβ σβ μ β : ℝ}
    (hn : 0 < n) (hσβ : 0 < σβ) (hnx : (n : ℝ) ≤ xβ) (hμ : 0 ≤ μ) (hμβ : -μ < β) :
    spbLogLik1D n xβ σβ μ β ≤ spbLogLik1D n xβ σβ 0 (profiledBeta1D n xβ σβ 0) := by
  set β₀ := profiledBeta1D n xβ σβ 0
  have hβ₀ : 0 < β₀ := by simpa only [zero_add] using add_profiledBeta1D_pos hn hσβ xβ 0
  have hn_le : (n : ℝ) ≤ β₀ := nat_le_profiledBeta1D_zero hnx
  have hscore : (n : ℝ) / β₀ - 1 + (xβ - β₀) / σβ ^ 2 = 0 := by
    have hd1 := hasDerivAt_spbLogLik1D_beta n xβ σβ 0 (by simpa using hβ₀.ne')
    have hd2 := hasDerivAt_spbLogLik1D_profiledBeta1D hn hσβ xβ 0
    simpa using hd1.unique hd2
  have ht : 0 < μ + β := by linarith
  have hlog : Real.log ((μ + β) / β₀) ≤ (μ + β) / β₀ - 1 :=
    Real.log_le_sub_one_of_pos (div_pos ht hβ₀)
  rw [Real.log_div ht.ne' hβ₀.ne'] at hlog
  have hnlog : (n : ℝ) * (Real.log (μ + β) - Real.log β₀) ≤ (n : ℝ) * ((μ + β) / β₀ - 1) :=
    mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n)
  have hlog_sub : (n : ℝ) * Real.log (μ + β) - (μ + β) ≤
      (n : ℝ) * Real.log β₀ - β₀ + ((n : ℝ) / β₀ - 1) * (μ + β - β₀) := by
    have hmul : (n : ℝ) * ((μ + β) / β₀ - 1) - (μ + β - β₀) =
        ((n : ℝ) / β₀ - 1) * (μ + β - β₀) := by field_simp [hβ₀.ne']
    linarith
  have hquad : -((xβ - β) ^ 2 / (2 * σβ ^ 2)) ≤
      -((xβ - β₀) ^ 2 / (2 * σβ ^ 2)) + ((xβ - β₀) / σβ ^ 2) * (β - β₀) := by
    have hsq : 0 ≤ (β - β₀) ^ 2 / (2 * σβ ^ 2) := by positivity
    have hid : -((xβ - β) ^ 2 / (2 * σβ ^ 2)) =
        -((xβ - β₀) ^ 2 / (2 * σβ ^ 2)) + ((xβ - β₀) / σβ ^ 2) * (β - β₀) -
          (β - β₀) ^ 2 / (2 * σβ ^ 2) := by ring
    linarith
  have hlin : ((n : ℝ) / β₀ - 1) * μ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((div_le_one hβ₀).mpr hn_le)) hμ
  have hcomb : ((n : ℝ) / β₀ - 1) * (μ + β - β₀) + ((xβ - β₀) / σβ ^ 2) * (β - β₀) =
      ((n : ℝ) / β₀ - 1) * μ + ((n : ℝ) / β₀ - 1 + (xβ - β₀) / σβ ^ 2) * (β - β₀) := by ring
  rw [hscore, zero_mul, add_zero] at hcomb
  rw [spbLogLik1D_apply, spbLogLik1D_apply, zero_add]
  linarith [hlog_sub, hquad, hlin, hcomb]

/-- Global unconstrained maximization of `spbLogLik1D` at `(μ̃, β̃) = (n - xβ, xβ)` for `n > 0`
and `σβ > 0`; when `n < xβ` (`μ̃ < 0`), the naive MLE lies strictly outside `[0, ∞)`. -/
theorem spbLogLik1D_le_unconstrained {n : ℕ} {xβ σβ μ β : ℝ} (hn : 0 < n) (hσβ : 0 < σβ)
    (hμβ : 0 < μ + β) :
    spbLogLik1D n xβ σβ μ β ≤ spbLogLik1D n xβ σβ ((n : ℝ) - xβ) xβ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog : Real.log ((μ + β) / (n : ℝ)) ≤ (μ + β) / (n : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hμβ hn_pos)
  rw [Real.log_div hμβ.ne' hn_pos.ne'] at hlog
  have hnlog : (n : ℝ) * (Real.log (μ + β) - Real.log n) ≤ (n : ℝ) * ((μ + β) / n - 1) :=
    mul_le_mul_of_nonneg_left hlog hn_pos.le
  rw [show (n : ℝ) * ((μ + β) / n - 1) = (μ + β) - n by field_simp [hn_pos.ne']] at hnlog
  have hsq : 0 ≤ (xβ - β) ^ 2 / (2 * σβ ^ 2) := by positivity
  rw [spbLogLik1D_apply, spbLogLik1D_apply, sub_add_cancel, sub_self, zero_pow two_ne_zero,
    zero_div, sub_zero]
  linarith

/-! ## Section 6.3: Multivariate Log-Likelihood and Schur Complement -/

/-- Joint log-likelihood (up to an additive constant independent of `μ, β`) for `d` channels. -/
noncomputable def spbLogLik {d : ℕ} (n : Fin d → ℕ)
    (xβ μ β : EuclideanSpace ℝ (Fin d)) (Sigmaβ : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (∑ i, ((n i : ℝ) * Real.log (μ i + β i) - (μ i + β i))) -
    ⟪xβ - β, Sigmaβ⁻¹.toEuclideanLin (xβ - β)⟫ / 2

theorem spbLogLik_def {d : ℕ} (n : Fin d → ℕ) (xβ μ β : EuclideanSpace ℝ (Fin d)) :
    spbLogLik n xβ μ β = fun Sigmaβ ↦
      (∑ i, ((n i : ℝ) * Real.log (μ i + β i) - (μ i + β i))) -
        ⟪xβ - β, Sigmaβ⁻¹.toEuclideanLin (xβ - β)⟫ / 2 := by rfl

@[simp]
theorem spbLogLik_apply {d : ℕ} (n : Fin d → ℕ) (xβ μ β : EuclideanSpace ℝ (Fin d))
    (Sigmaβ : Matrix (Fin d) (Fin d) ℝ) : spbLogLik n xβ μ β Sigmaβ =
    (∑ i, ((n i : ℝ) * Real.log (μ i + β i) - (μ i + β i))) -
      ⟪xβ - β, Sigmaβ⁻¹.toEuclideanLin (xβ - β)⟫ / 2 := by rfl

private theorem inner_toEuclideanLin_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ⟪x, A.toEuclideanLin y⟫ = x.ofLp ⬝ᵥ A *ᵥ y.ofLp := by
  simp [PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, mulVec, mul_comm]

theorem spbLogLik_finOne (n : Fin 1 → ℕ) (xβ μ β : EuclideanSpace ℝ (Fin 1))
    {σβ : ℝ} (hσβ : σβ ≠ 0) : spbLogLik n xβ μ β (Matrix.diagonal fun _ ↦ σβ ^ 2) =
    spbLogLik1D (n 0) (xβ 0) σβ (μ 0) (β 0) := by
  have hinv : (Matrix.diagonal fun _ : Fin 1 ↦ σβ ^ 2)⁻¹ =
      Matrix.diagonal fun _ ↦ (σβ ^ 2)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i; fin_cases j
    simp [mul_inv_cancel₀ (pow_ne_zero 2 hσβ)]
  rw [spbLogLik_apply, spbLogLik1D_apply, inner_toEuclideanLin_eq, hinv]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, dotProduct, mulVec,
    Matrix.diagonal_apply, PiLp.sub_apply, ite_true]; ring

/-- Diagonal Poisson observed information matrix `D = diag(n_i / (μ_i + β_i)^2)`. -/
noncomputable def obsInfoDiag {d : ℕ} (n : Fin d → ℕ)
    (μ β : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun i ↦ (n i : ℝ) / (μ i + β i) ^ 2

theorem obsInfoDiag_def {d : ℕ} (n : Fin d → ℕ) (μ β : EuclideanSpace ℝ (Fin d)) :
    obsInfoDiag n μ β = Matrix.diagonal fun i ↦ (n i : ℝ) / (μ i + β i) ^ 2 := by rfl

@[simp]
theorem obsInfoDiag_apply {d : ℕ} (n : Fin d → ℕ) (μ β : EuclideanSpace ℝ (Fin d))
    (i j : Fin d) : obsInfoDiag n μ β i j =
    if i = j then (n i : ℝ) / (μ i + β i) ^ 2 else 0 := by
  simp [obsInfoDiag_def, Matrix.diagonal_apply]

theorem obsInfoDiag_posDef {d : ℕ} {n : Fin d → ℕ} {μ β : EuclideanSpace ℝ (Fin d)}
    (hn : ∀ i, 0 < n i) (hμβ : ∀ i, 0 < μ i + β i) : (obsInfoDiag n μ β).PosDef := by
  rw [obsInfoDiag_def, Matrix.posDef_diagonal_iff]
  intro i; have hni : (0 : ℝ) < n i := Nat.cast_pos.mpr (hn i); have hdi := hμβ i; positivity

theorem obsInfoDiag_inv {d : ℕ} {n : Fin d → ℕ} {μ β : EuclideanSpace ℝ (Fin d)}
    (hn : ∀ i, 0 < n i) (hμβ : ∀ i, 0 < μ i + β i) :
    (obsInfoDiag n μ β)⁻¹ = Matrix.diagonal fun i ↦ (μ i + β i) ^ 2 / (n i : ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [obsInfoDiag_def, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [(Nat.cast_pos.mpr (hn i)).ne', (hμβ i).ne']
  · simp [hij]

/-- Full `2d × 2d` observed Fisher information block matrix for `(μ, β)`. -/
noncomputable def obsInfoBlock {d : ℕ} (n : Fin d → ℕ)
    (μ β : EuclideanSpace ℝ (Fin d)) (Sigmaβ : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  let D := obsInfoDiag n μ β
  Matrix.fromBlocks D D D (D + Sigmaβ⁻¹)

theorem obsInfoBlock_def {d : ℕ} (n : Fin d → ℕ) (μ β : EuclideanSpace ℝ (Fin d))
    (Sigmaβ : Matrix (Fin d) (Fin d) ℝ) : obsInfoBlock n μ β Sigmaβ =
    Matrix.fromBlocks (obsInfoDiag n μ β) (obsInfoDiag n μ β)
      (obsInfoDiag n μ β) (obsInfoDiag n μ β + Sigmaβ⁻¹) := by rfl

@[simp]
theorem obsInfoBlock_apply {d : ℕ} (n : Fin d → ℕ) (μ β : EuclideanSpace ℝ (Fin d))
    (Sigmaβ : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d ⊕ Fin d) :
    obsInfoBlock n μ β Sigmaβ i j = Matrix.fromBlocks (obsInfoDiag n μ β) (obsInfoDiag n μ β)
      (obsInfoDiag n μ β) (obsInfoDiag n μ β + Sigmaβ⁻¹) i j := by rfl

theorem obsInfoBlock_dotProduct_mulVec {d : ℕ} (n : Fin d → ℕ)
    (μ β : EuclideanSpace ℝ (Fin d)) (Sigmaβ : Matrix (Fin d) (Fin d) ℝ) (x y : Fin d → ℝ) :
    Sum.elim x y ⬝ᵥ (obsInfoBlock n μ β Sigmaβ) *ᵥ Sum.elim x y =
      (x + y) ⬝ᵥ (obsInfoDiag n μ β) *ᵥ (x + y) + y ⬝ᵥ Sigmaβ⁻¹ *ᵥ y := by
  rw [obsInfoBlock_def, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
  have hD : (obsInfoDiag n μ β).IsSymm := by
    rw [obsInfoDiag_def]
    exact Matrix.isSymm_diagonal _
  have hxy : x ⬝ᵥ (obsInfoDiag n μ β) *ᵥ y = y ⬝ᵥ (obsInfoDiag n μ β) *ᵥ x := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hD.eq, dotProduct_comm]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr,
    Matrix.add_mulVec, Matrix.mulVec_add, dotProduct_add, add_dotProduct]
  linarith

theorem obsInfoBlock_posDef {d : ℕ} {n : Fin d → ℕ} {μ β : EuclideanSpace ℝ (Fin d)}
    {Sigmaβ : Matrix (Fin d) (Fin d) ℝ} (hn : ∀ i, 0 < n i) (hμβ : ∀ i, 0 < μ i + β i)
    (hSigmaβ : Sigmaβ.PosDef) : (obsInfoBlock n μ β Sigmaβ).PosDef := by
  have hD : (obsInfoDiag n μ β).PosDef := obsInfoDiag_posDef hn hμβ
  have hSym : (obsInfoBlock n μ β Sigmaβ).IsHermitian := by
    rw [obsInfoBlock_def, Matrix.isHermitian_fromBlocks_iff]
    exact ⟨hD.isHermitian, hD.isHermitian, hD.isHermitian,
      hD.isHermitian.add hSigmaβ.inv.isHermitian⟩
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hSym fun z hz ↦ ?_
  have hz_eq : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by ext i; cases i <;> rfl
  rw [star_trivial, hz_eq, obsInfoBlock_dotProduct_mulVec]
  set x := z ∘ Sum.inl; set y := z ∘ Sum.inr
  by_cases hy : y = 0
  · have hx : x ≠ 0 := fun h0 ↦ hz (by rw [hz_eq, h0, hy]; ext i; cases i <;> rfl)
    have h1 : 0 < (x + y) ⬝ᵥ (obsInfoDiag n μ β) *ᵥ (x + y) := by
      simpa [hy, star_trivial] using hD.dotProduct_mulVec_pos hx
    have h2 : 0 ≤ y ⬝ᵥ Sigmaβ⁻¹ *ᵥ y := by
      simpa [star_trivial] using hSigmaβ.inv.posSemidef.dotProduct_mulVec_nonneg y
    linarith
  · have h1 : 0 ≤ (x + y) ⬝ᵥ (obsInfoDiag n μ β) *ᵥ (x + y) := by
      simpa [star_trivial] using hD.posSemidef.dotProduct_mulVec_nonneg (x + y)
    have h2 : 0 < y ⬝ᵥ Sigmaβ⁻¹ *ᵥ y := by
      simpa [star_trivial] using hSigmaβ.inv.dotProduct_mulVec_pos hy
    linarith

theorem hasDerivAt_spbLogLik_line {d : ℕ} (n : Fin d → ℕ)
    (xβ μ β u v : EuclideanSpace ℝ (Fin d)) {Sigmaβ : Matrix (Fin d) (Fin d) ℝ}
    (hSigmaβ : Sigmaβ.PosDef) (hμβ : ∀ i, 0 < μ i + β i) :
    HasDerivAt (fun t : ℝ ↦ spbLogLik n xβ (μ + t • u) (β + t • v) Sigmaβ)
      ((∑ i, ((n i : ℝ) / (μ i + β i) - 1) * (u i + v i)) +
        ⟪v, Sigmaβ⁻¹.toEuclideanLin (xβ - β)⟫) 0 := by
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ i : Fin d, ((n i : ℝ) * Real.log (μ i + t * u i + (β i + t * v i)) -
        (μ i + t * u i + (β i + t * v i))))
      (∑ i, ((n i : ℝ) / (μ i + β i) - 1) * (u i + v i)) 0 := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hl : HasDerivAt (fun t : ℝ ↦ μ i + t * u i + (β i + t * v i)) (u i + v i) 0 := by
      have hu : HasDerivAt (fun t : ℝ ↦ t * u i) (u i) 0 := by
        simpa using (hasDerivAt_id 0).mul_const (u i)
      have hv : HasDerivAt (fun t : ℝ ↦ t * v i) (v i) 0 := by
        simpa using (hasDerivAt_id 0).mul_const (v i)
      exact (hu.const_add (μ i)).fun_add (hv.const_add (β i))
    have hne : μ i + 0 * u i + (β i + 0 * v i) ≠ 0 := by simpa using (hμβ i).ne'
    convert ((hl.log hne).const_mul (n i : ℝ)).sub hl using 1
    simp only [zero_mul, add_zero]
    ring
  have hsym : ⟪xβ - β, Sigmaβ⁻¹.toEuclideanLin v⟫ = ⟪v, Sigmaβ⁻¹.toEuclideanLin (xβ - β)⟫ := by
    have hT : Sigmaβ⁻¹ᵀ = Sigmaβ⁻¹ := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hSigmaβ.inv.isHermitian.eq
    rw [inner_toEuclideanLin_eq, inner_toEuclideanLin_eq, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hT, dotProduct_comm]
  have hpoly : (fun t : ℝ ↦
      ⟪xβ - (β + t • v), Sigmaβ⁻¹.toEuclideanLin (xβ - (β + t • v))⟫ / 2) =
      fun t : ℝ ↦ ⟪xβ - β, Sigmaβ⁻¹.toEuclideanLin (xβ - β)⟫ / 2 -
        t * ⟪v, Sigmaβ⁻¹.toEuclideanLin (xβ - β)⟫ +
        t ^ 2 * (⟪v, Sigmaβ⁻¹.toEuclideanLin v⟫ / 2) := by
    ext t
    rw [show xβ - (β + t • v) = (xβ - β) - t • v by abel, map_sub, map_smul,
      inner_sub_left, inner_sub_right, inner_sub_right]
    simp only [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, hsym]; ring
  have hquad : HasDerivAt
      (fun t : ℝ ↦ ⟪xβ - (β + t • v), Sigmaβ⁻¹.toEuclideanLin (xβ - (β + t • v))⟫ / 2)
      (-⟪v, Sigmaβ⁻¹.toEuclideanLin (xβ - β)⟫) 0 := by
    rw [hpoly]
    have h1 : HasDerivAt (fun t : ℝ ↦ t * ⟪v, Sigmaβ⁻¹.toEuclideanLin (xβ - β)⟫)
        ⟪v, Sigmaβ⁻¹.toEuclideanLin (xβ - β)⟫ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const _
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * (⟪v, Sigmaβ⁻¹.toEuclideanLin v⟫ / 2)) 0 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).mul_const _
    convert ((hasDerivAt_const 0 _).sub h1).add h2 using 1; ring
  convert hsum.sub hquad using 1
  · ext t; simp [spbLogLik_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_comm t]
  · ring

/-- Profile Fisher information Schur complement `S = D - D * (D + Sigmaβ⁻¹)⁻¹ * D` for `μ`. -/
noncomputable def spbProfileInfo {d : ℕ} (n : Fin d → ℕ)
    (μ β : EuclideanSpace ℝ (Fin d)) (Sigmaβ : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  let D := obsInfoDiag n μ β
  D - D * (D + Sigmaβ⁻¹)⁻¹ * D

theorem spbProfileInfo_def {d : ℕ} (n : Fin d → ℕ) (μ β : EuclideanSpace ℝ (Fin d))
    (Sigmaβ : Matrix (Fin d) (Fin d) ℝ) : spbProfileInfo n μ β Sigmaβ = obsInfoDiag n μ β -
    obsInfoDiag n μ β * (obsInfoDiag n μ β + Sigmaβ⁻¹)⁻¹ * obsInfoDiag n μ β := by rfl

@[simp]
theorem spbProfileInfo_apply {d : ℕ} (n : Fin d → ℕ) (μ β : EuclideanSpace ℝ (Fin d))
    (Sigmaβ : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) : spbProfileInfo n μ β Sigmaβ i j =
    (obsInfoDiag n μ β - obsInfoDiag n μ β * (obsInfoDiag n μ β + Sigmaβ⁻¹)⁻¹ *
      obsInfoDiag n μ β) i j := by rfl

/-- Inverse profile Fisher information covariance `diag((μ_i + β_i)^2 / n_i) + Sigmaβ`. -/
noncomputable def spbProfileCov {d : ℕ} (n : Fin d → ℕ)
    (μ β : EuclideanSpace ℝ (Fin d)) (Sigmaβ : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (Matrix.diagonal fun i ↦ (μ i + β i) ^ 2 / (n i : ℝ)) + Sigmaβ

theorem spbProfileCov_def {d : ℕ} (n : Fin d → ℕ) (μ β : EuclideanSpace ℝ (Fin d))
    (Sigmaβ : Matrix (Fin d) (Fin d) ℝ) : spbProfileCov n μ β Sigmaβ =
    (Matrix.diagonal fun i ↦ (μ i + β i) ^ 2 / (n i : ℝ)) + Sigmaβ := by rfl

@[simp]
theorem spbProfileCov_apply {d : ℕ} (n : Fin d → ℕ) (μ β : EuclideanSpace ℝ (Fin d))
    (Sigmaβ : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) : spbProfileCov n μ β Sigmaβ i j =
    (if i = j then (μ i + β i) ^ 2 / (n i : ℝ) else 0) + Sigmaβ i j := by
  simp [spbProfileCov_def, Matrix.diagonal_apply]

theorem spbProfileCov_posDef {d : ℕ} {n : Fin d → ℕ} {μ β : EuclideanSpace ℝ (Fin d)}
    {Sigmaβ : Matrix (Fin d) (Fin d) ℝ} (hn : ∀ i, 0 < n i) (hμβ : ∀ i, 0 < μ i + β i)
    (hSigmaβ : Sigmaβ.PosDef) : (spbProfileCov n μ β Sigmaβ).PosDef := by
  rw [spbProfileCov_def]
  refine Matrix.PosDef.add ?_ hSigmaβ
  rw [Matrix.posDef_diagonal_iff]
  intro i
  have hni : (0 : ℝ) < n i := Nat.cast_pos.mpr (hn i)
  have hdi := hμβ i
  positivity

theorem spbProfileInfo_mul_spbProfileCov {d : ℕ} {n : Fin d → ℕ}
    {μ β : EuclideanSpace ℝ (Fin d)} {Sigmaβ : Matrix (Fin d) (Fin d) ℝ}
    (hn : ∀ i, 0 < n i) (hμβ : ∀ i, 0 < μ i + β i) (hSigmaβ : Sigmaβ.PosDef) :
    spbProfileInfo n μ β Sigmaβ * spbProfileCov n μ β Sigmaβ = 1 := by
  set D := obsInfoDiag n μ β; set M := D + Sigmaβ⁻¹
  have hD : D.PosDef := obsInfoDiag_posDef hn hμβ
  have hM : M.PosDef := hD.add hSigmaβ.inv
  let _ : Invertible D := hD.isUnit.invertible
  let _ : Invertible M := hM.isUnit.invertible
  let _ : Invertible Sigmaβ := hSigmaβ.isUnit.invertible
  have hD_inv : D⁻¹ = Matrix.diagonal fun i ↦ (μ i + β i) ^ 2 / (n i : ℝ) :=
    obsInfoDiag_inv hn hμβ
  have hD_mul : D * D⁻¹ = 1 := Matrix.mul_inv_of_invertible D
  have hM_mul : M⁻¹ * M = 1 := Matrix.inv_mul_of_invertible M
  have hS_mul : Sigmaβ⁻¹ * Sigmaβ = 1 := Matrix.inv_mul_of_invertible Sigmaβ
  have hM_sub : 1 - M⁻¹ * D = M⁻¹ * Sigmaβ⁻¹ :=
    (eq_sub_of_add_eq' (by rw [← Matrix.mul_add]; exact hM_mul)).symm
  have hS_eq : spbProfileInfo n μ β Sigmaβ = D * M⁻¹ * Sigmaβ⁻¹ := by
    rw [spbProfileInfo_def]
    calc D - D * M⁻¹ * D = D * (1 - M⁻¹ * D) := by rw [Matrix.mul_sub, Matrix.mul_one,
          Matrix.mul_assoc]
      _ = D * M⁻¹ * Sigmaβ⁻¹ := by rw [hM_sub, Matrix.mul_assoc]
  have hS_cov : Sigmaβ⁻¹ * spbProfileCov n μ β Sigmaβ = M * D⁻¹ := by
    rw [spbProfileCov_def, ← hD_inv, Matrix.mul_add, hS_mul, ← hD_mul, add_comm,
      ← Matrix.add_mul]
  calc spbProfileInfo n μ β Sigmaβ * spbProfileCov n μ β Sigmaβ
      = D * M⁻¹ * (Sigmaβ⁻¹ * spbProfileCov n μ β Sigmaβ) := by rw [hS_eq, Matrix.mul_assoc]
    _ = D * (M⁻¹ * M) * D⁻¹ := by rw [hS_cov]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hM_mul, Matrix.mul_one, hD_mul]

theorem spbProfileInfo_inv_eq_spbProfileCov {d : ℕ} {n : Fin d → ℕ}
    {μ β : EuclideanSpace ℝ (Fin d)} {Sigmaβ : Matrix (Fin d) (Fin d) ℝ}
    (hn : ∀ i, 0 < n i) (hμβ : ∀ i, 0 < μ i + β i) (hSigmaβ : Sigmaβ.PosDef) :
    (spbProfileInfo n μ β Sigmaβ)⁻¹ = spbProfileCov n μ β Sigmaβ :=
  Matrix.inv_eq_right_inv (spbProfileInfo_mul_spbProfileCov hn hμβ hSigmaβ)

theorem spbProfileInfo_posDef {d : ℕ} {n : Fin d → ℕ} {μ β : EuclideanSpace ℝ (Fin d)}
    {Sigmaβ : Matrix (Fin d) (Fin d) ℝ} (hn : ∀ i, 0 < n i) (hμβ : ∀ i, 0 < μ i + β i)
    (hSigmaβ : Sigmaβ.PosDef) : (spbProfileInfo n μ β Sigmaβ).PosDef := by
  rw [← Matrix.posDef_inv_iff, spbProfileInfo_inv_eq_spbProfileCov hn hμβ hSigmaβ]
  exact spbProfileCov_posDef hn hμβ hSigmaβ

theorem inv_obsInfoBlock_toBlocks₁₁ {d : ℕ} {n : Fin d → ℕ}
    {μ β : EuclideanSpace ℝ (Fin d)} {Sigmaβ : Matrix (Fin d) (Fin d) ℝ}
    (hn : ∀ i, 0 < n i) (hμβ : ∀ i, 0 < μ i + β i) (hSigmaβ : Sigmaβ.PosDef) :
    (obsInfoBlock n μ β Sigmaβ)⁻¹.toBlocks₁₁ = spbProfileCov n μ β Sigmaβ := by
  set D := obsInfoDiag n μ β
  have h22 : (D + Sigmaβ⁻¹).PosDef := (obsInfoDiag_posDef hn hμβ).add hSigmaβ.inv
  have hS : (D - D * (D + Sigmaβ⁻¹)⁻¹ * D).PosDef := spbProfileInfo_posDef hn hμβ hSigmaβ
  have hB : (obsInfoBlock n μ β Sigmaβ).PosDef := obsInfoBlock_posDef hn hμβ hSigmaβ
  let _ : Invertible (D + Sigmaβ⁻¹) := h22.isUnit.invertible
  have hS' : (D - D * ⅟(D + Sigmaβ⁻¹) * D).PosDef := by simpa [invOf_eq_nonsing_inv] using hS
  let _ : Invertible (D - D * ⅟(D + Sigmaβ⁻¹) * D) := hS'.isUnit.invertible
  let _ : Invertible (Matrix.fromBlocks D D D (D + Sigmaβ⁻¹)) := hB.isUnit.invertible
  rw [obsInfoBlock_def, ← invOf_eq_nonsing_inv,
    Matrix.invOf_fromBlocks₂₂_eq D D D (D + Sigmaβ⁻¹)]
  simp only [Matrix.toBlocks_fromBlocks₁₁, invOf_eq_nonsing_inv]
  exact spbProfileInfo_inv_eq_spbProfileCov hn hμβ hSigmaβ

theorem spbProfileCov_two_eq (n : Fin 2 → ℕ) (μ β : EuclideanSpace ℝ (Fin 2))
    (Sigmaβ : Matrix (Fin 2) (Fin 2) ℝ) : spbProfileCov n μ β Sigmaβ =
    Matrix.diagonal ![(μ 0 + β 0) ^ 2 / (n 0 : ℝ), (μ 1 + β 1) ^ 2 / (n 1 : ℝ)] + Sigmaβ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem spbProfileCov_one_eq (n : Fin 1 → ℕ) (μ β : EuclideanSpace ℝ (Fin 1)) (σβ : ℝ) :
    spbProfileCov n μ β (Matrix.diagonal fun _ ↦ σβ ^ 2) 0 0 =
      (μ 0 + β 0) ^ 2 / (n 0 : ℝ) + σβ ^ 2 := by simp

end Papers.arxiv_2610_28235
