module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natesh S. Pillai, "Microergodicity implies
   orthogonality of Matérn fields on bounded domains in $\mathbb{R}^4$", arXiv:2603.23959,
   https://arxiv.org/abs/2603.23959v1. Original paper copyright (c) 2026 Natesh S. Pillai,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_23959.Model
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Probability.Moments.Covariance

import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Localized Fourier Coefficients and Covariance Formulas

Formalization of Section 5 of Natesh S. Pillai, *"Microergodicity implies orthogonality of Matérn
fields on bounded domains in $\mathbb{R}^4$"* (`arXiv:2603.23959`), together with frequency lattice
embeddings and spectral ratio helpers reused in diagonal asymptotics and off-diagonal decay.

## Main declarations

* `Papers.arxiv_2603_23959.IsSmoothCutoff`,
  `Papers.arxiv_2603_23959.exists_isSmoothCutoff`,
  `Papers.arxiv_2603_23959.chiHat`, `Papers.arxiv_2603_23959.chiHat_def`,
  `Papers.arxiv_2603_23959.continuous_chiHat`,
  `Papers.arxiv_2603_23959.integrable_chiHat`,
  `Papers.arxiv_2603_23959.norm_chiHat_nat_pow_decay`,
  `Papers.arxiv_2603_23959.norm_chiHat_rapid_decay`,
  `Papers.arxiv_2603_23959.integrable_one_add_norm_rpow_mul_chiHat_sq`,
  `Papers.arxiv_2603_23959.integrable_normSq_chiHat`,
  `Papers.arxiv_2603_23959.cutoffEnergy`, `Papers.arxiv_2603_23959.cutoffEnergy_def`,
  `Papers.arxiv_2603_23959.cutoffEnergy_eq_integral`,
  `Papers.arxiv_2603_23959.cutoffEnergy_eq_setIntegral`,
  `Papers.arxiv_2603_23959.cutoffEnergy_pos`,
  `Papers.arxiv_2603_23959.plancherel_chiHat`: smooth compactly supported cutoffs `χ`,
  angular Fourier transform `χ̂`, rapid decay, and Plancherel energy identity.
* `Papers.arxiv_2603_23959.kVec`, `Papers.arxiv_2603_23959.zVec`,
  `Papers.arxiv_2603_23959.sup_le_norm_kVec`,
  `Papers.arxiv_2603_23959.norm_kVec_le_two_mul_sup`,
  `Papers.arxiv_2603_23959.compactSpace_closure_of_isBounded`,
  `Papers.arxiv_2603_23959.localizedFourierCoeff`,
  `Papers.arxiv_2603_23959.localizedFourierCoeff_def`,
  `Papers.arxiv_2603_23959.localizedFourierCLM`,
  `Papers.arxiv_2603_23959.localizedFourierCLM_apply`: integer frequency embeddings, localized
  Fourier coefficients on `C(closure D, ℝ)`, and continuous `ℝ`-linear map structure.
* `Papers.arxiv_2603_23959.continuous_maternSpectralDensity4`,
  `Papers.arxiv_2603_23959.maternFactorConst_pos`,
  `Papers.arxiv_2603_23959.maternSpectralDensity4_le_const`,
  `Papers.arxiv_2603_23959.integrable_maternSpectralDensity4_mul_chiHat_sq`,
  `Papers.arxiv_2603_23959.rpow_add_norm_sq_div_le`,
  `Papers.arxiv_2603_23959.maternSpectralDensity4_ratio_bound`: auxiliary regularity,
  integrability, and ratio estimates for `maternSpectralDensity4`.
* `Papers.arxiv_2603_23959.maternSigma`, `Papers.arxiv_2603_23959.maternSigma_def`,
  `Papers.arxiv_2603_23959.maternPi`, `Papers.arxiv_2603_23959.maternPi_def`,
  `Papers.arxiv_2603_23959.maternDiagVar`, `Papers.arxiv_2603_23959.maternDiagVar_def`,
  `Papers.arxiv_2603_23959.maternSigma_self_eq_maternDiagVar`,
  `Papers.arxiv_2603_23959.maternDiagVar_pos`,
  `Papers.arxiv_2603_23959.cov_formulas_matern`: Hermitian covariance `Σ`, pseudo-covariance `Π`,
  diagonal variance `v`, positivity, and covariance identities.

## Source correspondence

* `Maternd4.tex`: Section 5.

## Formalization Notes

None.
-/

public section

noncomputable section

open ComplexConjugate Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff FourierTransform InnerProductSpace Real SchwartzMap Topology

namespace Papers.arxiv_2603_23959

local notation "E4" => EuclideanSpace ℝ (Fin 4)

attribute [local instance] Measure.Subtype.measureSpace

/-! ### Smooth cutoffs and angular Fourier transform -/

section CutoffAndFourier

/-- A smooth compactly supported real-valued cutoff supported inside `D` and not identically 0. -/
structure IsSmoothCutoff (D : Set E4) (χ : E4 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  compactSupport : HasCompactSupport χ
  support_subset : tsupport χ ⊆ D
  exists_ne_zero : ∃ t : E4, χ t ≠ 0

/-- Continuity of a valid cutoff `χ`. -/
lemma IsSmoothCutoff.continuous {D : Set E4} {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ) :
    Continuous χ := hχ.smooth.continuous

/-- Vanishing of a valid cutoff `χ` outside `D`. -/
lemma IsSmoothCutoff.eq_zero_of_notMem {D : Set E4} {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ)
    {t : E4} (ht : t ∉ D) : χ t = 0 :=
  by_contra fun hne ↦ ht (hχ.support_subset (subset_tsupport χ (Function.mem_support.mpr hne)))

/-- Lebesgue integrability of a valid cutoff `χ` on `ℝ⁴`. -/
lemma IsSmoothCutoff.integrable {D : Set E4} {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ) :
    Integrable χ := hχ.continuous.integrable_of_hasCompactSupport hχ.compactSupport

/-- Any domain `D ⊆ ℝ⁴` with nonempty interior admits a valid smooth compactly supported cutoff. -/
theorem exists_isSmoothCutoff {D : Set E4} (hD : (interior D).Nonempty) :
    ∃ χ : E4 → ℝ, IsSmoothCutoff D χ := by
  obtain ⟨x₀, hx₀⟩ := hD
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hx₀)
  let b : ContDiffBump x₀ :=
    { rIn := r / 2, rOut := r, rIn_pos := half_pos hr, rIn_lt_rOut := half_lt_self hr }
  refine ⟨b, b.contDiff, b.hasCompactSupport, b.tsupport_eq ▸ hball.trans interior_subset, ⟨x₀, ?_⟩⟩
  rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hr).le)]; exact one_ne_zero

/-- The angular-frequency Fourier transform `χ̂(η) = ∫ t, exp (-i ⟪η, t⟫) * χ(t)`. -/
def chiHat (χ : E4 → ℝ) (η : E4) : ℂ :=
  ∫ t : E4, Complex.exp (-(⟪η, t⟫_ℝ : ℂ) * Complex.I) * (χ t : ℂ)

/-- Definitional formula for `chiHat`. -/
theorem chiHat_def (χ : E4 → ℝ) (η : E4) :
    chiHat χ η = ∫ t : E4, Complex.exp (-(⟪η, t⟫_ℝ : ℂ) * Complex.I) * (χ t : ℂ) := by rfl

private def cutoffSchwartz {D : Set E4} {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ) : 𝓢(E4, ℂ) :=
  HasCompactSupport.toSchwartzMap (HasCompactSupport.of_support_subset_isCompact hχ.compactSupport
    fun _ ht ↦ subset_tsupport χ (by simpa using ht))
    (Complex.ofRealLI.toContinuousLinearMap.contDiff.comp hχ.smooth)

private lemma chiHat_eq_fourier_cutoffSchwartz {D : Set E4} {χ : E4 → ℝ}
    (hχ : IsSmoothCutoff D χ) (η : E4) :
    chiHat χ η = (𝓕 (cutoffSchwartz hχ)) ((2 * π)⁻¹ • η) := by
  rw [chiHat_def, SchwartzMap.fourier_coe, Real.fourier_eq']
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp [cutoffSchwartz]
  rw [inner_smul_right, real_inner_comm]
  push_cast
  have hpi : (2 * (π : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  congr 2
  field_simp [hpi]

/-- For a valid cutoff `χ`, its Fourier transform `chiHat χ` is continuous. -/
theorem continuous_chiHat {D : Set E4} {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ) :
    Continuous (chiHat χ) :=
  (show chiHat χ = fun η : E4 ↦ (𝓕 (cutoffSchwartz hχ)) ((2 * π)⁻¹ • η) from
    funext (chiHat_eq_fourier_cutoffSchwartz hχ)) ▸
    (𝓕 (cutoffSchwartz hχ)).continuous.comp (continuous_id.const_smul (2 * π)⁻¹)

/-- For a valid cutoff `χ`, its Fourier transform `chiHat χ` is integrable on `ℝ⁴`. -/
theorem integrable_chiHat {D : Set E4} {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ) :
    Integrable (chiHat χ) :=
  (show chiHat χ = fun η : E4 ↦ (𝓕 (cutoffSchwartz hχ)) ((2 * π)⁻¹ • η) from
    funext (chiHat_eq_fourier_cutoffSchwartz hχ)) ▸
    (𝓕 (cutoffSchwartz hχ)).integrable.comp_smul (inv_ne_zero (by positivity))

/-- Rapid polynomial decay of `chiHat χ` for natural-number powers `(1 + ‖η‖)^M`. -/
theorem norm_chiHat_nat_pow_decay {D : Set E4} {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ) (M : ℕ) :
    ∃ C ≥ 0, ∀ η : E4, (1 + ‖η‖) ^ M * ‖chiHat χ η‖ ≤ C := by
  let ψ : 𝓢(E4, ℂ) := 𝓕 (cutoffSchwartz hχ)
  refine ⟨∑ n ∈ Finset.range (M + 1),
      (M.choose n : ℝ) * ((2 * π) ^ n * SchwartzMap.seminorm ℝ n 0 ψ),
    Finset.sum_nonneg fun n _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (by positivity) (apply_nonneg _ _)), fun η ↦ ?_⟩
  rw [add_comm 1 ‖η‖, add_pow]; simp_rw [one_pow, mul_one]; rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  rw [mul_comm (‖η‖ ^ n) (M.choose n : ℝ), mul_assoc, chiHat_eq_fourier_cutoffSchwartz hχ]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hsem := SchwartzMap.norm_pow_mul_le_seminorm ℝ ψ n ((2 * π)⁻¹ • η)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity)),
    mul_pow, inv_pow, mul_assoc] at hsem
  have h2pi : (0 : ℝ) < (2 * π) ^ n := by positivity
  calc ‖η‖ ^ n * ‖ψ ((2 * π)⁻¹ • η)‖
      = (2 * π) ^ n * (((2 * π) ^ n)⁻¹ * (‖η‖ ^ n * ‖ψ ((2 * π)⁻¹ • η)‖)) := by
          field_simp [h2pi.ne']
    _ ≤ (2 * π) ^ n * SchwartzMap.seminorm ℝ n 0 ψ := mul_le_mul_of_nonneg_left hsem h2pi.le

/-- Rapid decay of `chiHat χ`: for every `M : ℝ`, there exists `C ≥ 0` such that
`‖chiHat χ η‖ ≤ C * (1 + ‖η‖) ^ (-M)` for all `η : ℝ⁴`. -/
theorem norm_chiHat_rapid_decay {D : Set E4} {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ) (M : ℝ) :
    ∃ C ≥ 0, ∀ η : E4, ‖chiHat χ η‖ ≤ C * (1 + ‖η‖) ^ (-M) := by
  let N : ℕ := Nat.ceil (max M 0)
  obtain ⟨C, hC, hbound⟩ := norm_chiHat_nat_pow_decay hχ N
  refine ⟨C, hC, fun η ↦ ?_⟩
  have h1η : (0 : ℝ) < 1 + ‖η‖ := add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _)
  have hpowN : (0 : ℝ) < (1 + ‖η‖) ^ N := pow_pos h1η N
  have hle_div : ‖chiHat χ η‖ ≤ C * ((1 + ‖η‖) ^ N)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hpowN, mul_comm]; exact hbound η
  refine hle_div.trans (mul_le_mul_of_nonneg_left ?_ hC)
  rw [← Real.rpow_natCast (1 + ‖η‖) N, ← Real.rpow_neg h1η.le]
  exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (norm_nonneg η))
    (by linarith [(le_max_left M 0).trans (Nat.le_ceil _)])

/-- For every real exponent `q`, `(1 + ‖η‖)^q * ‖chiHat χ η‖^2` is integrable on `ℝ⁴`. -/
theorem integrable_one_add_norm_rpow_mul_chiHat_sq {D : Set E4} {χ : E4 → ℝ}
    (hχ : IsSmoothCutoff D χ) (q : ℝ) :
    Integrable (fun η : E4 ↦ (1 + ‖η‖) ^ q * ‖chiHat χ η‖ ^ 2) := by
  let M : ℕ := Nat.ceil ((max q 0 + 5) / 2)
  obtain ⟨C, _, hbound⟩ := norm_chiHat_nat_pow_decay hχ M
  have hfin : (Module.finrank ℝ E4 : ℝ) < 5 := by rw [finrank_euclideanSpace_fin]; norm_num
  refine ((integrable_one_add_norm hfin).const_mul (C ^ 2)).mono'
    (((continuous_const.add continuous_norm).rpow_const
      (fun η ↦ Or.inl (by positivity : 0 < 1 + ‖η‖).ne')).mul
      ((continuous_chiHat hχ).norm.pow 2) |>.aestronglyMeasurable) (.of_forall fun η ↦ ?_)
  have h1η : (0 : ℝ) < 1 + ‖η‖ := add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _)
  have hchi2 : ‖chiHat χ η‖ ^ 2 ≤ C ^ 2 * (1 + ‖η‖) ^ (-(2 * M : ℕ) : ℝ) := by
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (1 + ‖η‖) ^ M * ‖chiHat χ η‖) (hbound η) 2
    rw [mul_pow, ← pow_mul, mul_comm M 2] at hsq
    rw [Real.rpow_neg h1η.le, Real.rpow_natCast, ← div_eq_mul_inv,
      le_div_iff₀ (pow_pos h1η (2 * M)), mul_comm]
    exact hsq
  have hexp : q + (-(2 * M : ℕ) : ℝ) ≤ -5 := by
    have hM : (max q 0 + 5) / 2 ≤ (M : ℝ) := Nat.le_ceil _
    have hq : q ≤ max q 0 := le_max_left q 0; push_cast; linarith
  rw [Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left hchi2 (by positivity)).trans ?_
  rw [← mul_assoc, mul_comm ((1 + ‖η‖) ^ q) (C ^ 2), mul_assoc, ← Real.rpow_add h1η]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (norm_nonneg η)) hexp) (by positivity)

/-- For a valid cutoff `χ`, `‖chiHat χ ·‖^2` is integrable on `ℝ⁴`. -/
theorem integrable_normSq_chiHat {D : Set E4} {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ) :
    Integrable (fun η : E4 ↦ ‖chiHat χ η‖ ^ 2) := by
  simpa using integrable_one_add_norm_rpow_mul_chiHat_sq hχ 0

/-- The Plancherel energy `c_χ = (2π)⁻⁴ ∫ |χ̂(η)|² dη` of a cutoff function `χ`. -/
def cutoffEnergy (χ : E4 → ℝ) : ℝ := ((2 * π) ^ 4)⁻¹ * ∫ η : E4, ‖chiHat χ η‖ ^ 2

/-- Definitional formula for `cutoffEnergy`. -/
theorem cutoffEnergy_def (χ : E4 → ℝ) :
    cutoffEnergy χ = ((2 * π) ^ 4)⁻¹ * ∫ η : E4, ‖chiHat χ η‖ ^ 2 := by rfl

/-- Plancherel identity on `ℝ⁴` for `cutoffEnergy`: `cutoffEnergy χ = ∫ t, χ t ^ 2`. -/
theorem cutoffEnergy_eq_integral {D : Set E4} {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ) :
    cutoffEnergy χ = ∫ t : E4, χ t ^ 2 := by
  have hsmul := Measure.integral_comp_smul volume
    (fun w : E4 ↦ ‖(𝓕 (cutoffSchwartz hχ)) w‖ ^ 2) ((2 * π)⁻¹)
  rw [finrank_euclideanSpace_fin, smul_eq_mul,
    show |((2 * π)⁻¹ ^ 4)⁻¹| = (2 * π) ^ 4 by rw [abs_of_pos (by positivity), inv_pow, inv_inv]]
    at hsmul
  rw [cutoffEnergy_def, show (∫ η : E4, ‖chiHat χ η‖ ^ 2) = (2 * π) ^ 4 * ∫ w : E4,
      ‖(𝓕 (cutoffSchwartz hχ)) w‖ ^ 2 from by
      rw [← hsmul]
      exact integral_congr_ae (.of_forall fun η ↦ by
        dsimp only; rw [chiHat_eq_fourier_cutoffSchwartz hχ]),
    ← mul_assoc, inv_mul_cancel₀ (by positivity : (2 * π) ^ 4 ≠ 0), one_mul,
    SchwartzMap.integral_norm_sq_fourier (cutoffSchwartz hχ)]
  exact integral_congr_ae (.of_forall fun t ↦ by
    change ‖(χ t : ℂ)‖ ^ 2 = χ t ^ 2; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs])

/-- Plancherel identity on `D` for `cutoffEnergy`: `cutoffEnergy χ = ∫ t in D, χ t ^ 2`. -/
theorem cutoffEnergy_eq_setIntegral {D : Set E4} {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ) :
    cutoffEnergy χ = ∫ t in D, χ t ^ 2 := by
  rw [cutoffEnergy_eq_integral hχ]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
    rw [hχ.eq_zero_of_notMem ht, sq, mul_zero]).symm

/-- Positivity of the Plancherel energy `cutoffEnergy χ > 0` for any valid cutoff `χ`. -/
theorem cutoffEnergy_pos {D : Set E4} {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ) :
    0 < cutoffEnergy χ := by
  rw [cutoffEnergy_eq_integral hχ]; obtain ⟨t₀, ht₀⟩ := hχ.exists_ne_zero
  exact (hχ.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    hχ.compactSupport.mul_left (fun t ↦ sq_nonneg (χ t)) (pow_ne_zero 2 ht₀)

/-- Combined Plancherel theorem for `cutoffEnergy`. -/
theorem plancherel_chiHat {D : Set E4} {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ) :
    cutoffEnergy χ = ∫ t in D, χ t ^ 2 ∧
      cutoffEnergy χ = ∫ t : E4, χ t ^ 2 ∧ 0 < cutoffEnergy χ :=
  ⟨cutoffEnergy_eq_setIntegral hχ, cutoffEnergy_eq_integral hχ, cutoffEnergy_pos hχ⟩

end CutoffAndFourier

/-! ### Frequency lattice embeddings and localized Fourier coefficients -/

section LocalizedFourierAndCovariance

/-- Embeds a multi-index `k : Fin 4 → ℕ` into `EuclideanSpace ℝ (Fin 4)`. -/
def kVec (k : Fin 4 → ℕ) : E4 := WithLp.toLp 2 (fun i ↦ (k i : ℝ))

/-- Embeds an integer multi-index `q : Fin 4 → ℤ` into `EuclideanSpace ℝ (Fin 4)`. -/
def zVec (q : Fin 4 → ℤ) : E4 := WithLp.toLp 2 (fun i ↦ (q i : ℝ))

@[simp, grind =] theorem kVec_apply (k : Fin 4 → ℕ) (i : Fin 4) : kVec k i = (k i : ℝ) := by rfl
@[simp, grind =] theorem zVec_apply (q : Fin 4 → ℤ) (i : Fin 4) : zVec q i = (q i : ℝ) := by rfl

theorem kVec_injective : Function.Injective kVec := fun _ _ h ↦
  funext fun i ↦ Nat.cast_injective (congrFun (congrArg WithLp.ofLp h) i)

theorem zVec_injective : Function.Injective zVec := fun _ _ h ↦
  funext fun i ↦ Int.cast_injective (congrFun (congrArg WithLp.ofLp h) i)

/-- Lower bound on the Euclidean norm of `kVec k` by its supremum norm `Finset.univ.sup k`. -/
theorem sup_le_norm_kVec (k : Fin 4 → ℕ) : ((Finset.univ.sup k : ℕ) : ℝ) ≤ ‖kVec k‖ := by
  refine Nat.cast_le.mpr (Finset.sup_le fun i _ ↦ ?_) |>.trans (Nat.floor_le (norm_nonneg _))
  refine Nat.le_floor ?_
  rw [← Real.sqrt_sq (Nat.cast_nonneg _), EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  have hsingle : ‖kVec k i‖ ^ 2 ≤ ∑ j : Fin 4, ‖kVec k j‖ ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖kVec k j‖) (Finset.mem_univ i)
  simpa [kVec_apply, Real.norm_eq_abs, sq_abs] using hsingle

/-- Upper bound on the Euclidean norm of `kVec k` by `2 * Finset.univ.sup k`. -/
theorem norm_kVec_le_two_mul_sup (k : Fin 4 → ℕ) :
    ‖kVec k‖ ≤ 2 * ((Finset.univ.sup k : ℕ) : ℝ) := by
  rw [EuclideanSpace.norm_eq,
    ← Real.sqrt_sq (by positivity : 0 ≤ 2 * ((Finset.univ.sup k : ℕ) : ℝ))]
  refine Real.sqrt_le_sqrt ?_
  have hterm : ∀ i : Fin 4, ‖kVec k i‖ ^ 2 ≤ ((Finset.univ.sup k : ℕ) : ℝ) ^ 2 := fun i ↦ by
    rw [Real.norm_eq_abs, sq_abs, kVec_apply]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (Finset.le_sup (Finset.mem_univ i))) 2
  calc ∑ i : Fin 4, ‖kVec k i‖ ^ 2
      ≤ ∑ _i : Fin 4, ((Finset.univ.sup k : ℕ) : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (2 * ((Finset.univ.sup k : ℕ) : ℝ)) ^ 2 := by simp; ring

/-- Helper lemma turning boundedness of `D` into `CompactSpace (closure D)`. -/
theorem compactSpace_closure_of_isBounded {D : Set E4} (hD : Bornology.IsBounded D) :
    CompactSpace (closure D) := isCompact_iff_compactSpace.mp hD.isCompact_closure

private lemma isFiniteMeasure_closure {D : Set E4} (hD : Bornology.IsBounded D) :
    IsFiniteMeasure (volume : Measure (closure D)) :=
  ⟨by rw [Measure.Subtype.volume_univ isClosed_closure.measurableSet.nullMeasurableSet]
      exact hD.isCompact_closure.measure_lt_top⟩

private lemma lintegral_ofReal_abs_cutoff_lt_top {D : Set E4} (hD : Bornology.IsBounded D)
    {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ) :
    (∫⁻ t : closure D, ENNReal.ofReal |χ t.1| ∂volume) < ⊤ := by
  have := compactSpace_closure_of_isBounded hD; have := isFiniteMeasure_closure hD
  rw [show (fun t : closure D ↦ ENNReal.ofReal |χ t.1|) = fun t : closure D ↦ ‖|χ t.1|‖ₑ from
    funext fun t ↦ by rw [← eNorm_norm, Real.norm_of_nonneg (abs_nonneg _),
      Real.eNorm_of_nonneg (abs_nonneg _)]]
  exact ((continuous_abs.comp (hχ.continuous.comp
    continuous_subtype_val)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).hasFiniteIntegral

private lemma lintegral_ofReal_abs_cutoff_prod_lt_top {D : Set E4} (hD : Bornology.IsBounded D)
    {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ) :
    (∫⁻ ts : closure D × closure D, ENNReal.ofReal (|χ ts.1.1| * |χ ts.2.1|)
      ∂(volume.prod volume)) < ⊤ := by
  have := isFiniteMeasure_closure hD
  have hm : Measurable (fun t : closure D ↦ ENNReal.ofReal |χ t.1|) :=
    ENNReal.continuous_ofReal.measurable.comp
      (continuous_abs.comp (hχ.continuous.comp continuous_subtype_val)).measurable
  rw [show (fun ts : closure D × closure D ↦ ENNReal.ofReal (|χ ts.1.1| * |χ ts.2.1|)) =
      fun ts ↦ ENNReal.ofReal |χ ts.1.1| * ENNReal.ofReal |χ ts.2.1| from
      funext fun ts ↦ ENNReal.ofReal_mul (abs_nonneg _),
    lintegral_prod_mul hm.aemeasurable hm.aemeasurable]
  exact ENNReal.mul_lt_top
    (lintegral_ofReal_abs_cutoff_lt_top hD hχ) (lintegral_ofReal_abs_cutoff_lt_top hD hχ)

/-- Localized Fourier coefficient `X_k(f) = ∫ t, χ(t) exp (-i ⟪k, t⟫) f(t)` of a continuous path
`f : C(closure D, ℝ)`. -/
def localizedFourierCoeff (D : Set E4) (χ : E4 → ℝ) (k : Fin 4 → ℕ)
    (f : C(closure D, ℝ)) : ℂ :=
  ∫ t : closure D, (χ t.1 : ℂ) * Complex.exp (-(⟪kVec k, t.1⟫_ℝ : ℂ) * Complex.I) * (f t : ℂ)

/-- Definitional formula for `localizedFourierCoeff`. -/
theorem localizedFourierCoeff_def (D : Set E4) (χ : E4 → ℝ) (k : Fin 4 → ℕ)
    (f : C(closure D, ℝ)) : localizedFourierCoeff D χ k f = ∫ t : closure D,
      (χ t.1 : ℂ) * Complex.exp (-(⟪kVec k, t.1⟫_ℝ : ℂ) * Complex.I) * (f t : ℂ) := by rfl

private lemma continuous_cutoff_cexp_comp {X : Type*} [TopologicalSpace X]
    {χ : E4 → ℝ} (hχ : Continuous χ) (ε : ℝ) (η : E4) {g : X → E4} (hg : Continuous g) :
    Continuous (fun x : X ↦ (χ (g x) : ℂ) * Complex.exp (-ε * (⟪η, g x⟫_ℝ : ℂ) * Complex.I)) :=
  (Complex.continuous_ofReal.comp (hχ.comp hg)).mul (Complex.continuous_exp.comp
    ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.inner hg))).mul
      continuous_const))

private lemma norm_ofReal_mul_cexp_mul (a b θ : ℝ) :
    ‖(a : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * (b : ℂ)‖ = |a| * |b| := by
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_exp_ofReal_mul_I,
    mul_one, Real.norm_eq_abs, Real.norm_eq_abs]

private lemma integrable_cutoff_cexp_subtype {D : Set E4} (hD : Bornology.IsBounded D)
    {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ) (ε : ℝ) (η : E4) :
    Integrable (fun t : closure D ↦
      (χ t.1 : ℂ) * Complex.exp (-ε * (⟪η, t.1⟫_ℝ : ℂ) * Complex.I)) := by
  have := compactSpace_closure_of_isBounded hD
  have := isFiniteMeasure_closure hD
  exact (continuous_cutoff_cexp_comp hχ.continuous ε η
    continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integrable_localizedFourierIntegrand {D : Set E4} (hD : Bornology.IsBounded D)
    {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ) (ε : ℝ) (k : Fin 4 → ℕ) (f : C(closure D, ℝ)) :
    Integrable (fun t : closure D ↦
      (χ t.1 : ℂ) * Complex.exp (-ε * (⟪kVec k, t.1⟫_ℝ : ℂ) * Complex.I) * (f t : ℂ)) := by
  have := compactSpace_closure_of_isBounded hD
  have := isFiniteMeasure_closure hD
  exact ((continuous_cutoff_cexp_comp hχ.continuous ε (kVec k) continuous_subtype_val).mul
    (Complex.continuous_ofReal.comp f.continuous)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Localized Fourier coefficient as a continuous `ℝ`-linear map `C(closure D, ℝ) →L[ℝ] ℂ`. -/
def localizedFourierCLM (D : Set E4) [CompactSpace (closure D)]
    {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ) (k : Fin 4 → ℕ) : C(closure D, ℝ) →L[ℝ] ℂ :=
  have hD : Bornology.IsBounded D :=
    (isCompact_iff_compactSpace.mpr inferInstance).isBounded.subset subset_closure
  LinearMap.mkContinuous
    { toFun := localizedFourierCoeff D χ k
      map_add' := fun f g ↦ by
        simp only [localizedFourierCoeff_def, ContinuousMap.coe_add, Pi.add_apply,
          Complex.ofReal_add, mul_add]
        exact integral_add
          (by simpa [neg_mul] using integrable_localizedFourierIntegrand hD hχ 1 k f)
          (by simpa [neg_mul] using integrable_localizedFourierIntegrand hD hχ 1 k g)
      map_smul' := fun c f ↦ by
        simp only [localizedFourierCoeff_def, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul,
          Complex.ofReal_mul, RingHom.id_apply, Complex.real_smul, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        ring }
    (∫ t : E4, |χ t|) fun f ↦ by
      have : IsFiniteMeasure (volume : Measure (closure D)) := isFiniteMeasure_closure hD
      change ‖localizedFourierCoeff D χ k f‖ ≤ (∫ t : E4, |χ t|) * ‖f‖
      rw [localizedFourierCoeff_def]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
        (((continuous_abs.comp (hχ.continuous.comp
          continuous_subtype_val)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).mul_const ‖f‖)
        (.of_forall fun t ↦ ?_)).trans_eq ?_
      · dsimp only
        rw [show -(⟪kVec k, t.1⟫_ℝ : ℂ) * Complex.I =
              ((-⟪kVec k, t.1⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          norm_ofReal_mul_cexp_mul]
        exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm f t) (abs_nonneg _)
      · rw [integral_mul_const]
        change (∫ t : closure D, |χ t.1|) * ‖f‖ = (∫ t : E4, |χ t|) * ‖f‖
        rw [integral_subtype isClosed_closure.measurableSet (fun t : E4 ↦ |χ t|),
          setIntegral_eq_integral_of_forall_compl_eq_zero]
        exact fun t ht ↦ by
          rw [hχ.eq_zero_of_notMem fun hD' ↦ ht (subset_closure hD'), abs_zero]

@[simp, grind =]
theorem localizedFourierCLM_apply (D : Set E4) [CompactSpace (closure D)]
    {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ) (k : Fin 4 → ℕ) (f : C(closure D, ℝ)) :
    localizedFourierCLM D hχ k f = localizedFourierCoeff D χ k f := by rfl

/-! ### Auxiliary Matérn spectral density properties and ratio bounds -/

/-- Continuity of `maternSpectralDensity4 σ α ν` when `0 < α`. -/
theorem continuous_maternSpectralDensity4 (σ : ℝ) {α : ℝ} (hα : 0 < α) (ν : ℝ) :
    Continuous (maternSpectralDensity4 σ α ν) := by
  rw [funext (maternSpectralDensity4_def σ α ν)]
  exact continuous_const.mul (Real.continuous_maternSpectralDensity 4 ν hα)

/-- Positivity of the Matérn prefactor `(2π)⁴ (Γ(ν + 2) / (π² Γ(ν))) (σ² α^{2ν})`. -/
theorem maternFactorConst_pos {σ α ν : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hν : 0 < ν) :
    0 < (2 * π) ^ 4 * (Real.Gamma (ν + 2) / (π ^ 2 * Real.Gamma ν)) * (σ ^ 2 * α ^ (2 * ν)) := by
  have := Real.Gamma_pos_of_pos hν; have := Real.Gamma_pos_of_pos (by positivity : 0 < ν + 2)
  positivity

/-- Uniform upper bound on `maternSpectralDensity4 σ α ν ξ`. -/
theorem maternSpectralDensity4_le_const {σ α ν : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hν : 0 < ν)
    (ξ : E4) :
    maternSpectralDensity4 σ α ν ξ ≤ ((2 * π) ^ 4 * Real.Gamma (ν + 2) / (π ^ 2 * Real.Gamma ν)) *
      σ ^ 2 * α ^ (2 * ν) * (α ^ 2) ^ (-(ν + 2)) := by
  rw [maternSpectralDensity4_eq]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hα)
    (le_add_of_nonneg_right (sq_nonneg _)) (by linarith))
    (by have := Real.Gamma_pos_of_pos hν; have := Real.Gamma_pos_of_pos (by positivity : 0 < ν + 2)
        positivity)

/-- Integrability of `η ↦ f(k - η) * ‖χ̂(η)‖²` on `ℝ⁴`. -/
theorem integrable_maternSpectralDensity4_mul_chiHat_sq {D : Set E4} {χ : E4 → ℝ}
    (hχ : IsSmoothCutoff D χ) {σ α ν : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hν : 0 < ν) (k : Fin 4 → ℕ) :
    Integrable (fun η : E4 ↦ maternSpectralDensity4 σ α ν (kVec k - η) * ‖chiHat χ η‖ ^ 2) := by
  refine ((integrable_normSq_chiHat hχ).const_mul (((2 * π) ^ 4 * Real.Gamma (ν + 2) /
      (π ^ 2 * Real.Gamma ν)) * σ ^ 2 * α ^ (2 * ν) * (α ^ 2) ^ (-(ν + 2)))).mono'
    (((continuous_maternSpectralDensity4 σ hα ν).comp (continuous_const.sub continuous_id)).mul
      ((continuous_chiHat hχ).norm.pow 2) |>.aestronglyMeasurable) (.of_forall fun η ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (maternSpectralDensity4_pos hσ hα hν _).le (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (maternSpectralDensity4_le_const hσ hα hν _) (sq_nonneg _)

private lemma one_add_norm_sq_equiv {a : ℝ} (ha : 0 < a) (ζ : E4) :
    (min a 1 / 2) * (1 + ‖ζ‖) ^ 2 ≤ a + ‖ζ‖ ^ 2 ∧
      a + ‖ζ‖ ^ 2 ≤ max a 1 * (1 + ‖ζ‖) ^ 2 := by
  have hnorm : 0 ≤ ‖ζ‖ := norm_nonneg ζ
  have hm : 0 ≤ min a 1 := le_min ha.le zero_le_one
  refine ⟨?_, by nlinarith [le_max_left a 1, le_max_right a 1]⟩
  nlinarith [sq_nonneg (‖ζ‖ - 1), min_le_left a 1, min_le_right a 1,
    mul_le_mul_of_nonneg_left
      (by linarith [sq_nonneg (‖ζ‖ - 1)] : (1 + ‖ζ‖) ^ 2 / 2 ≤ 1 + ‖ζ‖ ^ 2) hm]

/-- Rational power comparison `(θ₂ + ‖ζ₂‖²) / (θ₁ + ‖ζ₁‖²) ^ q ≤ C (1 + ‖ζ₂ - ζ₁‖)^{2q}`. -/
theorem rpow_add_norm_sq_div_le {aMin aMax θ₁ θ₂ q : ℝ}
    (haMin : 0 < aMin) (haMax : 0 < aMax) (hθ₁ : aMin ≤ θ₁) (hθ₂_nonneg : 0 ≤ θ₂)
    (hθ₂ : θ₂ ≤ aMax) (hq : 0 ≤ q) (ζ₁ ζ₂ : E4) :
    ((θ₂ + ‖ζ₂‖ ^ 2) / (θ₁ + ‖ζ₁‖ ^ 2)) ^ q ≤
      (max aMax 1 / (min aMin 1 / 2)) ^ q * (1 + ‖ζ₂ - ζ₁‖) ^ (2 * q) := by
  have h1 : 0 < 1 + ‖ζ₁‖ := add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _)
  have hnorm : ‖ζ₂‖ ≤ ‖ζ₁‖ + ‖ζ₂ - ζ₁‖ := by simpa [add_sub_cancel] using norm_add_le ζ₁ (ζ₂ - ζ₁)
  have htri : (1 + ‖ζ₂‖) / (1 + ‖ζ₁‖) ≤ 1 + ‖ζ₂ - ζ₁‖ := by
    rw [div_le_iff₀ h1]; nlinarith [norm_nonneg ζ₁, norm_nonneg (ζ₂ - ζ₁)]
  have hfrac : (θ₂ + ‖ζ₂‖ ^ 2) / (θ₁ + ‖ζ₁‖ ^ 2) ≤
      (max aMax 1 / (min aMin 1 / 2)) * (1 + ‖ζ₂ - ζ₁‖) ^ 2 :=
    calc (θ₂ + ‖ζ₂‖ ^ 2) / (θ₁ + ‖ζ₁‖ ^ 2)
        ≤ (max aMax 1 * (1 + ‖ζ₂‖) ^ 2) / ((min aMin 1 / 2) * (1 + ‖ζ₁‖) ^ 2) :=
          div_le_div₀ (by positivity)
            ((add_le_add hθ₂ le_rfl).trans (one_add_norm_sq_equiv haMax ζ₂).2)
            (by positivity) ((one_add_norm_sq_equiv haMin ζ₁).1.trans (add_le_add hθ₁ le_rfl))
      _ = (max aMax 1 / (min aMin 1 / 2)) * ((1 + ‖ζ₂‖) / (1 + ‖ζ₁‖)) ^ 2 := by field_simp
      _ ≤ (max aMax 1 / (min aMin 1 / 2)) * (1 + ‖ζ₂ - ζ₁‖) ^ 2 := by gcongr
  refine (Real.rpow_le_rpow (div_nonneg (add_nonneg hθ₂_nonneg (sq_nonneg _))
    (add_pos_of_pos_of_nonneg (lt_of_lt_of_le haMin hθ₁) (sq_nonneg _)).le) hfrac hq).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (sq_nonneg _), ← Real.rpow_natCast (1 + ‖ζ₂ - ζ₁‖) 2,
    ← Real.rpow_mul (by positivity)]; ring_nf

/-- Spectral density shift ratio bound `f(ζ₁) / f(ζ₂) ≤ C * (1 + ‖ζ₂ - ζ₁‖) ^ (2 * (ν + 2))`. -/
theorem maternSpectralDensity4_ratio_bound {σ α ν : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hν : 0 < ν)
    (ζ₁ ζ₂ : E4) :
    maternSpectralDensity4 σ α ν ζ₁ / maternSpectralDensity4 σ α ν ζ₂ ≤
      ((max (α ^ 2) 1) / (min (α ^ 2) 1 / 2)) ^ (ν + 2) * (1 + ‖ζ₂ - ζ₁‖) ^ (2 * (ν + 2)) := by
  rw [maternSpectralDensity4_eq σ α ν ζ₁, maternSpectralDensity4_eq σ α ν ζ₂]
  have hfc : ((2 * π) ^ 4 * Real.Gamma (ν + 2) / (π ^ 2 * Real.Gamma ν)) *
      σ ^ 2 * α ^ (2 * ν) ≠ 0 := by
    have := Real.Gamma_pos_of_pos hν; have := Real.Gamma_pos_of_pos (by positivity : 0 < ν + 2)
    positivity
  rw [show ((2 * π) ^ 4 * Real.Gamma (ν + 2) / (π ^ 2 * Real.Gamma ν) * σ ^ 2 * α ^ (2 * ν) *
        (α ^ 2 + ‖ζ₁‖ ^ 2) ^ (-(ν + 2))) /
      ((2 * π) ^ 4 * Real.Gamma (ν + 2) / (π ^ 2 * Real.Gamma ν) * σ ^ 2 * α ^ (2 * ν) *
        (α ^ 2 + ‖ζ₂‖ ^ 2) ^ (-(ν + 2))) =
      ((α ^ 2 + ‖ζ₂‖ ^ 2) / (α ^ 2 + ‖ζ₁‖ ^ 2)) ^ (ν + 2) by
      rw [mul_div_mul_left _ _ hfc, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
        inv_div_inv, ← Real.div_rpow (by positivity) (by positivity)]]
  have ha2 : 0 < α ^ 2 := sq_pos_of_pos hα
  exact rpow_add_norm_sq_div_le ha2 ha2 le_rfl ha2.le le_rfl (by positivity) ζ₁ ζ₂

/-! ### Theoretical localized covariance, pseudo-covariance, and diagonal variance -/

/-- Theoretical covariance `Σ(k, ℓ) = (2π)⁻⁴ ∫ f(ξ) χ̂(k - ξ) conj(χ̂(ℓ - ξ)) dξ`. -/
def maternSigma (χ : E4 → ℝ) (σ α ν : ℝ) (k ℓ : Fin 4 → ℕ) : ℂ :=
  ((2 * π) ^ 4)⁻¹ • ∫ ξ : E4,
    (maternSpectralDensity4 σ α ν ξ : ℂ) * chiHat χ (kVec k - ξ) * star (chiHat χ (kVec ℓ - ξ))

/-- Definitional formula for `maternSigma`. -/
theorem maternSigma_def (χ : E4 → ℝ) (σ α ν : ℝ) (k ℓ : Fin 4 → ℕ) :
    maternSigma χ σ α ν k ℓ = ((2 * π) ^ 4)⁻¹ • ∫ ξ : E4,
      (maternSpectralDensity4 σ α ν ξ : ℂ) * chiHat χ (kVec k - ξ) *
        star (chiHat χ (kVec ℓ - ξ)) := by rfl

/-- Theoretical pseudo-covariance `Π(k, ℓ) = (2π)⁻⁴ ∫ f(ξ) χ̂(k - ξ) χ̂(ℓ + ξ) dξ`. -/
def maternPi (χ : E4 → ℝ) (σ α ν : ℝ) (k ℓ : Fin 4 → ℕ) : ℂ :=
  ((2 * π) ^ 4)⁻¹ • ∫ ξ : E4,
    (maternSpectralDensity4 σ α ν ξ : ℂ) * chiHat χ (kVec k - ξ) * chiHat χ (kVec ℓ + ξ)

/-- Definitional formula for `maternPi`. -/
theorem maternPi_def (χ : E4 → ℝ) (σ α ν : ℝ) (k ℓ : Fin 4 → ℕ) :
    maternPi χ σ α ν k ℓ = ((2 * π) ^ 4)⁻¹ • ∫ ξ : E4,
      (maternSpectralDensity4 σ α ν ξ : ℂ) * chiHat χ (kVec k - ξ) *
        chiHat χ (kVec ℓ + ξ) := by rfl

/-- Diagonal variance `v(k) = (2π)⁻⁴ ∫ f(k - η) |χ̂(η)|² dη`. -/
def maternDiagVar (χ : E4 → ℝ) (σ α ν : ℝ) (k : Fin 4 → ℕ) : ℝ :=
  ((2 * π) ^ 4)⁻¹ * ∫ η : E4, maternSpectralDensity4 σ α ν (kVec k - η) * ‖chiHat χ η‖ ^ 2

/-- Definitional formula for `maternDiagVar`. -/
theorem maternDiagVar_def (χ : E4 → ℝ) (σ α ν : ℝ) (k : Fin 4 → ℕ) :
    maternDiagVar χ σ α ν k =
      ((2 * π) ^ 4)⁻¹ * ∫ η : E4, maternSpectralDensity4 σ α ν (kVec k - η) *
        ‖chiHat χ η‖ ^ 2 := by rfl

/-- Diagonal identity: `Σ(k, k)` equals `(v(k) : ℂ)`. -/
theorem maternSigma_self_eq_maternDiagVar (χ : E4 → ℝ) (σ α ν : ℝ) (k : Fin 4 → ℕ) :
    maternSigma χ σ α ν k k = (maternDiagVar χ σ α ν k : ℂ) := by
  rw [maternSigma_def, maternDiagVar_def, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat,
    ← integral_sub_left_eq_self (fun ξ : E4 ↦ (maternSpectralDensity4 σ α ν ξ : ℂ) *
      chiHat χ (kVec k - ξ) * star (chiHat χ (kVec k - ξ))) volume (kVec k),
    ← integral_complex_ofReal]
  exact congrArg _ (integral_congr_ae (.of_forall fun η ↦ by
    simp only [sub_sub_cancel, Complex.ofReal_mul, mul_assoc, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]))

/-- Strict positivity of the diagonal variance `maternDiagVar χ σ α ν k > 0`. -/
theorem maternDiagVar_pos {D : Set E4} {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ)
    {σ α ν : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hν : 0 < ν) (k : Fin 4 → ℕ) :
    0 < maternDiagVar χ σ α ν k := by
  rw [maternDiagVar_def]; refine mul_pos (by positivity) ?_
  have hpos_int : 0 < ∫ η : E4, ‖chiHat χ η‖ ^ 2 :=
    pos_of_mul_pos_right (by simpa [cutoffEnergy_def] using cutoffEnergy_pos hχ) (by positivity)
  obtain ⟨η₀, hη₀⟩ : ∃ η₀ : E4, ‖chiHat χ η₀‖ ^ 2 ≠ 0 := by
    by_contra hall; push Not at hall; linarith [integral_eq_zero_of_ae (ae_of_all volume hall)]
  exact integral_pos_of_integrable_nonneg_ne_zero
    (((continuous_maternSpectralDensity4 σ hα ν).comp (continuous_const.sub continuous_id)).mul
      ((continuous_chiHat hχ).norm.pow 2))
    (integrable_maternSpectralDensity4_mul_chiHat_sq hχ hσ hα hν k)
    (fun η ↦ mul_nonneg (maternSpectralDensity4_pos hσ hα hν _).le (sq_nonneg _))
    (mul_ne_zero (maternSpectralDensity4_pos hσ hα hν _).ne' hη₀)

private lemma lintegral_eval_sq_of_cov {σ α ν : ℝ} (hσ : 0 < σ) {D : Set E4}
    (P : Measure C(closure D, ℝ)) (h_mean : ∀ t : closure D, ∫ f : C(closure D, ℝ), f t ∂P = 0)
    (h_cov : ∀ s t : closure D,
      cov[fun f : C(closure D, ℝ) ↦ f s, fun f ↦ f t; P] =
        σ ^ 2 * Real.maternCorrelation ν α (t.1 - s.1)) (t : closure D) :
    (∫⁻ f : C(closure D, ℝ), ENNReal.ofReal (f t * f t) ∂P) = ENNReal.ofReal (σ ^ 2) := by
  have hint_eq : ∫ f : C(closure D, ℝ), f t * f t ∂P = σ ^ 2 := by
    have hc := h_cov t t; rw [sub_self, Real.maternCorrelation_zero, mul_one] at hc
    rw [← hc, ProbabilityTheory.covariance]
    exact integral_congr_ae (.of_forall fun f ↦ by simp only [h_mean t, sub_zero])
  have hint : Integrable (fun f : C(closure D, ℝ) ↦ f t * f t) P := by
    by_contra hnot; rw [integral_undef hnot] at hint_eq; exact (sq_pos_of_pos hσ).ne' hint_eq.symm
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun f ↦ mul_self_nonneg (f t)),
    hint_eq]

private lemma integrable_prod_symm_of_enorm {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [SigmaFinite μ] (ν : Measure β) [SigmaFinite ν]
    {G : α × β → ℂ} (hG : Measurable G) {f : β → ℝ} (hf : Measurable f)
    (hf_nn : ∀ b, 0 ≤ f b)
    {g : α × β → ℝ} (hg : Measurable g) (hle : ∀ p : α × β, ‖G p‖ ≤ f p.2 * g p)
    (hfin : (∫⁻ b : β, ∫⁻ a : α, ENNReal.ofReal (f b) * ENNReal.ofReal (g (a, b)) ∂μ ∂ν) < ⊤) :
    Integrable G (μ.prod ν) := by
  refine ⟨hG.aestronglyMeasurable, ?_⟩; rw [hasFiniteIntegral_iff_eNorm]
  calc ∫⁻ p : α × β, ‖G p‖ₑ ∂(μ.prod ν)
      ≤ ∫⁻ p : α × β, ENNReal.ofReal (f p.2) * ENNReal.ofReal (g p) ∂(μ.prod ν) :=
        lintegral_mono fun p ↦ by
          rw [← eNorm_norm, Real.eNorm_of_nonneg (norm_nonneg _),
            ← ENNReal.ofReal_mul (hf_nn p.2)]
          exact ENNReal.ofReal_le_ofReal (hle p)
    _ = ∫⁻ b : β, ∫⁻ a : α, ENNReal.ofReal (f b) * ENNReal.ofReal (g (a, b)) ∂μ ∂ν :=
        lintegral_prod_symm _ ((ENNReal.continuous_ofReal.measurable.comp
          (hf.comp measurable_snd)).mul (ENNReal.continuous_ofReal.measurable.comp hg)).aemeasurable
    _ < ⊤ := hfin

private lemma integrable_prod_of_enorm {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SigmaFinite ν]
    {G : α × β → ℂ} (hG : Measurable G) {f : α → ℝ} (hf : Measurable f)
    (hf_nn : ∀ a, 0 ≤ f a)
    {g : β → ℝ} (hg : Measurable g) (hle : ∀ p : α × β, ‖G p‖ ≤ f p.1 * g p.2)
    (hf_fin : (∫⁻ a : α, ENNReal.ofReal (f a) ∂μ) < ⊤)
    (hg_fin : (∫⁻ b : β, ENNReal.ofReal (g b) ∂ν) < ⊤) :
    Integrable G (μ.prod ν) := by
  refine ⟨hG.aestronglyMeasurable, ?_⟩; rw [hasFiniteIntegral_iff_eNorm]
  calc ∫⁻ p : α × β, ‖G p‖ₑ ∂(μ.prod ν)
      ≤ ∫⁻ p : α × β, ENNReal.ofReal (f p.1) * ENNReal.ofReal (g p.2) ∂(μ.prod ν) :=
        lintegral_mono fun p ↦ by
          rw [← eNorm_norm, Real.eNorm_of_nonneg (norm_nonneg _),
            ← ENNReal.ofReal_mul (hf_nn p.1)]
          exact ENNReal.ofReal_le_ofReal (hle p)
    _ = (∫⁻ a : α, ENNReal.ofReal (f a) ∂μ) * (∫⁻ b : β, ENNReal.ofReal (g b) ∂ν) :=
        lintegral_prod_mul (ENNReal.continuous_ofReal.measurable.comp hf).aemeasurable
          (ENNReal.continuous_ofReal.measurable.comp hg).aemeasurable
    _ < ⊤ := ENNReal.mul_lt_top hf_fin hg_fin

private lemma lintegral_ofReal_mul_sq_add {D : Set E4} (P : Measure C(closure D, ℝ))
    {g₁ g₂ : C(closure D, ℝ) → ℝ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hn₁ : ∀ f, 0 ≤ g₁ f) (hn₂ : ∀ f, 0 ≤ g₂ f) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hi₁ : (∫⁻ f, ENNReal.ofReal (g₁ f) ∂P) = ENNReal.ofReal a)
    (hi₂ : (∫⁻ f, ENNReal.ofReal (g₂ f) ∂P) = ENNReal.ofReal b) (w : ℝ) :
    (∫⁻ f : C(closure D, ℝ), ENNReal.ofReal w * ENNReal.ofReal (g₁ f + g₂ f) ∂P) =
      ENNReal.ofReal w * ENNReal.ofReal (a + b) := by
  have hm1 : Measurable fun f : C(closure D, ℝ) ↦ ENNReal.ofReal (g₁ f) :=
    ENNReal.continuous_ofReal.measurable.comp hg₁.measurable
  have hm12 : Measurable fun f : C(closure D, ℝ) ↦ ENNReal.ofReal (g₁ f + g₂ f) :=
    ENNReal.continuous_ofReal.measurable.comp (hg₁.add hg₂).measurable
  rw [lintegral_const_mul _ hm12,
    show (fun f ↦ ENNReal.ofReal (g₁ f + g₂ f)) =
      fun f ↦ ENNReal.ofReal (g₁ f) + ENNReal.ofReal (g₂ f) from
      funext fun f ↦ ENNReal.ofReal_add (hn₁ f) (hn₂ f),
    lintegral_add_left hm1, hi₁, hi₂, ← ENNReal.ofReal_add ha hb]

private lemma integrable_localizedFourier_prod {D : Set E4} (hD : Bornology.IsBounded D)
    {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ) {σ α ν : ℝ} (hσ : 0 < σ)
    (P : Measure C(closure D, ℝ)) [IsProbabilityMeasure P]
    (h_mean : ∀ t : closure D, ∫ f : C(closure D, ℝ), f t ∂P = 0)
    (h_cov : ∀ s t : closure D,
      cov[fun f : C(closure D, ℝ) ↦ f s, fun f ↦ f t; P] =
        σ ^ 2 * Real.maternCorrelation ν α (t.1 - s.1)) (ε : ℝ) (k : Fin 4 → ℕ) :
    Integrable (Function.uncurry fun (f : C(closure D, ℝ)) (t : closure D) ↦
      (χ t.1 : ℂ) * Complex.exp (-ε * (⟪kVec k, t.1⟫_ℝ : ℂ) * Complex.I) * (f t : ℂ))
      (P.prod volume) := by
  have : CompactSpace (closure D) := compactSpace_closure_of_isBounded hD
  have : IsFiniteMeasure (volume : Measure (closure D)) := isFiniteMeasure_closure hD
  have hG_meas : Measurable (Function.uncurry fun (f : C(closure D, ℝ)) (t : closure D) ↦
      (χ t.1 : ℂ) * Complex.exp (-ε * (⟪kVec k, t.1⟫_ℝ : ℂ) * Complex.I) * (f t : ℂ)) :=
    ((continuous_cutoff_cexp_comp hχ.continuous ε (kVec k)
      (continuous_subtype_val.comp continuous_snd)).mul
      (Complex.continuous_ofReal.comp continuous_eval)).measurable
  have hf_meas : Measurable fun t : closure D ↦ |χ t.1| :=
    (continuous_abs.comp (hχ.continuous.comp continuous_subtype_val)).measurable
  have hg_meas : Measurable fun p : C(closure D, ℝ) × closure D ↦ p.1 p.2 * p.1 p.2 + 1 :=
    ((continuous_eval.mul continuous_eval).add (continuous_const (y := (1 : ℝ)))).measurable
  refine integrable_prod_symm_of_enorm P volume hG_meas hf_meas (fun _ ↦ abs_nonneg _) hg_meas
    (fun p ↦ by
      dsimp only [Function.uncurry]
      rw [show -(ε : ℂ) * (⟪kVec k, p.2.1⟫_ℝ : ℂ) * Complex.I =
          ((-ε * ⟪kVec k, p.2.1⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        norm_ofReal_mul_cexp_mul]
      exact mul_le_mul_of_nonneg_left
        (by nlinarith [sq_abs (p.1 p.2), sq_nonneg (|p.1 p.2| - 1)]) (abs_nonneg _))
    (by
      have hsub (t : closure D) :
          (∫⁻ f : C(closure D, ℝ), ENNReal.ofReal |χ t.1| *
              ENNReal.ofReal ((f t) * (f t) + 1) ∂P) =
            ENNReal.ofReal |χ t.1| * ENNReal.ofReal (σ ^ 2 + 1) :=
        lintegral_ofReal_mul_sq_add P
          ((continuous_eval_const t).mul (continuous_eval_const t)) continuous_const
          (fun f ↦ mul_self_nonneg (f t)) (fun _ ↦ zero_le_one) (sq_nonneg σ) zero_le_one
          (lintegral_eval_sq_of_cov hσ P h_mean h_cov t)
          (by rw [lintegral_const, measure_univ, mul_one]) |χ t.1|
      change (∫⁻ t : closure D, ∫⁻ f : C(closure D, ℝ),
          ENNReal.ofReal |χ t.1| * ENNReal.ofReal ((f t) * (f t) + 1) ∂P) < ⊤
      simp_rw [hsub]
      rw [lintegral_mul_const _ (show Measurable fun t : closure D ↦ ENNReal.ofReal |χ t.1| from
        ENNReal.continuous_ofReal.measurable.comp hf_meas)]
      exact ENNReal.mul_lt_top (lintegral_ofReal_abs_cutoff_lt_top hD hχ) ENNReal.ofReal_lt_top)

private lemma integrable_localizedFourier_prod2 {D : Set E4} (hD : Bornology.IsBounded D)
    {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ) {σ α ν : ℝ} (hσ : 0 < σ)
    (P : Measure C(closure D, ℝ)) [IsProbabilityMeasure P]
    (h_mean : ∀ t : closure D, ∫ f : C(closure D, ℝ), f t ∂P = 0)
    (h_cov : ∀ s t : closure D,
      cov[fun f : C(closure D, ℝ) ↦ f s, fun f ↦ f t; P] =
        σ ^ 2 * Real.maternCorrelation ν α (t.1 - s.1)) (ε : ℝ) (k ℓ : Fin 4 → ℕ) :
    Integrable (Function.uncurry fun (f : C(closure D, ℝ)) (ts : closure D × closure D) ↦
      ((χ ts.1.1 : ℂ) * Complex.exp (-(⟪kVec k, ts.1.1⟫_ℝ : ℂ) * Complex.I) * (f ts.1 : ℂ)) *
      ((χ ts.2.1 : ℂ) * Complex.exp (-ε * (⟪kVec ℓ, ts.2.1⟫_ℝ : ℂ) * Complex.I) * (f ts.2 : ℂ)))
      (P.prod (volume.prod volume)) := by
  have : CompactSpace (closure D) := compactSpace_closure_of_isBounded hD
  have : IsFiniteMeasure (volume : Measure (closure D)) := isFiniteMeasure_closure hD
  have hev1 : Continuous (fun p : C(closure D, ℝ) × (closure D × closure D) ↦ p.1 p.2.1) :=
    continuous_eval.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hev2 : Continuous (fun p : C(closure D, ℝ) × (closure D × closure D) ↦ p.1 p.2.2) :=
    continuous_eval.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have hG_meas : Measurable (Function.uncurry fun (f : C(closure D, ℝ))
      (ts : closure D × closure D) ↦
      ((χ ts.1.1 : ℂ) * Complex.exp (-(⟪kVec k, ts.1.1⟫_ℝ : ℂ) * Complex.I) * (f ts.1 : ℂ)) *
      ((χ ts.2.1 : ℂ) * Complex.exp (-ε * (⟪kVec ℓ, ts.2.1⟫_ℝ : ℂ) * Complex.I) *
        (f ts.2 : ℂ))) :=
    ((((Complex.continuous_ofReal.comp (hχ.continuous.comp
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.inner (continuous_subtype_val.comp
          (continuous_fst.comp continuous_snd)))).neg.mul continuous_const))).mul
      (Complex.continuous_ofReal.comp hev1)).mul
      ((continuous_cutoff_cexp_comp hχ.continuous ε (kVec ℓ)
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).mul
        (Complex.continuous_ofReal.comp hev2))).measurable
  have hf_meas : Measurable fun ts : closure D × closure D ↦ |χ ts.1.1| * |χ ts.2.1| :=
    ((continuous_abs.comp (hχ.continuous.comp (continuous_subtype_val.comp continuous_fst))).mul
      (continuous_abs.comp (hχ.continuous.comp
        (continuous_subtype_val.comp continuous_snd)))).measurable
  have hg_meas : Measurable fun p : C(closure D, ℝ) × (closure D × closure D) ↦
      p.1 p.2.1 * p.1 p.2.1 + p.1 p.2.2 * p.1 p.2.2 :=
    ((hev1.mul hev1).add (hev2.mul hev2)).measurable
  refine integrable_prod_symm_of_enorm P (volume.prod volume) hG_meas hf_meas
    (fun ts ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)) hg_meas
    (fun p ↦ by
      dsimp only [Function.uncurry]
      rw [norm_mul,
        show -(⟪kVec k, p.2.1.1⟫_ℝ : ℂ) * Complex.I =
          ((-⟪kVec k, p.2.1.1⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        show -(ε : ℂ) * (⟪kVec ℓ, p.2.2.1⟫_ℝ : ℂ) * Complex.I =
          ((-ε * ⟪kVec ℓ, p.2.2.1⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        norm_ofReal_mul_cexp_mul, norm_ofReal_mul_cexp_mul,
        show (|χ p.2.1.1| * |p.1 p.2.1|) * (|χ p.2.2.1| * |p.1 p.2.2|) =
          (|χ p.2.1.1| * |χ p.2.2.1|) * (|p.1 p.2.1| * |p.1 p.2.2|) by ring]
      exact mul_le_mul_of_nonneg_left
        (by nlinarith [sq_abs (p.1 p.2.1), sq_abs (p.1 p.2.2),
          sq_nonneg (|p.1 p.2.1| - |p.1 p.2.2|)]) (by positivity))
    (by
      have hsub (ts : closure D × closure D) :
          (∫⁻ f : C(closure D, ℝ), ENNReal.ofReal (|χ ts.1.1| * |χ ts.2.1|) *
              ENNReal.ofReal ((f ts.1) * (f ts.1) + (f ts.2) * (f ts.2)) ∂P) =
            ENNReal.ofReal (|χ ts.1.1| * |χ ts.2.1|) * ENNReal.ofReal (σ ^ 2 + σ ^ 2) :=
        lintegral_ofReal_mul_sq_add P
          ((continuous_eval_const ts.1).mul (continuous_eval_const ts.1))
          ((continuous_eval_const ts.2).mul (continuous_eval_const ts.2))
          (fun f ↦ mul_self_nonneg (f ts.1)) (fun f ↦ mul_self_nonneg (f ts.2))
          (sq_nonneg σ) (sq_nonneg σ) (lintegral_eval_sq_of_cov hσ P h_mean h_cov ts.1)
          (lintegral_eval_sq_of_cov hσ P h_mean h_cov ts.2) (|χ ts.1.1| * |χ ts.2.1|)
      change (∫⁻ ts : closure D × closure D, ∫⁻ f : C(closure D, ℝ),
          ENNReal.ofReal (|χ ts.1.1| * |χ ts.2.1|) *
            ENNReal.ofReal ((f ts.1) * (f ts.1) + (f ts.2) * (f ts.2)) ∂P) < ⊤
      simp_rw [hsub]
      rw [lintegral_mul_const _
        (show Measurable fun ts : closure D × closure D ↦ ENNReal.ofReal (|χ ts.1.1| * |χ ts.2.1|)
          from ENNReal.continuous_ofReal.measurable.comp hf_meas)]
      exact ENNReal.mul_lt_top
        (lintegral_ofReal_abs_cutoff_prod_lt_top hD hχ) ENNReal.ofReal_lt_top)

private lemma integrable_maternSpectralDensity4_prod {D : Set E4} (hD : Bornology.IsBounded D)
    {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ) {σ α ν : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hν : 0 < ν)
    (ε : ℝ) (k ℓ : Fin 4 → ℕ) :
    Integrable (Function.uncurry fun (ts : closure D × closure D) (ξ : E4) ↦
      (maternSpectralDensity4 σ α ν ξ : ℂ) *
        ((χ ts.1.1 : ℂ) * Complex.exp (-(⟪kVec k - ξ, ts.1.1⟫_ℝ : ℂ) * Complex.I)) *
        ((χ ts.2.1 : ℂ) * Complex.exp (-ε * (⟪kVec ℓ + ε • ξ, ts.2.1⟫_ℝ : ℂ) * Complex.I)))
      ((volume.prod volume).prod volume) := by
  have : CompactSpace (closure D) := compactSpace_closure_of_isBounded hD
  have : IsFiniteMeasure (volume : Measure (closure D)) := isFiniteMeasure_closure hD
  have heq : (fun ξ : E4 ↦ ENNReal.ofReal (maternSpectralDensity4 σ α ν ξ)) =
      fun ξ ↦ ‖maternSpectralDensity4 σ α ν ξ‖ₑ := funext fun ξ ↦ by
    rw [← eNorm_norm, Real.norm_of_nonneg (maternSpectralDensity4_pos hσ hα hν _).le,
      Real.eNorm_of_nonneg (maternSpectralDensity4_pos hσ hα hν _).le]
  have hG_meas : Measurable (Function.uncurry fun (ts : closure D × closure D) (ξ : E4) ↦
      (maternSpectralDensity4 σ α ν ξ : ℂ) *
        ((χ ts.1.1 : ℂ) * Complex.exp (-(⟪kVec k - ξ, ts.1.1⟫_ℝ : ℂ) * Complex.I)) *
        ((χ ts.2.1 : ℂ) * Complex.exp (-ε * (⟪kVec ℓ + ε • ξ, ts.2.1⟫_ℝ : ℂ) * Complex.I))) :=
    (((Complex.continuous_ofReal.comp ((continuous_maternSpectralDensity4 σ hα ν).comp
      continuous_snd)).mul ((Complex.continuous_ofReal.comp (hχ.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).comp continuous_fst))).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        ((continuous_const.sub continuous_snd).inner
          ((continuous_subtype_val.comp continuous_fst).comp continuous_fst))).neg.mul
        continuous_const)))).mul ((Complex.continuous_ofReal.comp (hχ.continuous.comp
      ((continuous_subtype_val.comp continuous_snd).comp continuous_fst))).mul
      (Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_const.add (continuous_snd.const_smul ε)).inner
          ((continuous_subtype_val.comp continuous_snd).comp continuous_fst)))).mul
        continuous_const)))).measurable
  have hf_meas : Measurable fun ts : closure D × closure D ↦ |χ ts.1.1| * |χ ts.2.1| :=
    ((continuous_abs.comp (hχ.continuous.comp (continuous_subtype_val.comp continuous_fst))).mul
      (continuous_abs.comp (hχ.continuous.comp
        (continuous_subtype_val.comp continuous_snd)))).measurable
  refine integrable_prod_of_enorm (volume.prod volume) volume hG_meas hf_meas
    (fun ts ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (continuous_maternSpectralDensity4 σ hα ν).measurable
    (fun p ↦ by
      dsimp only [Function.uncurry]
      rw [norm_mul, norm_mul, norm_mul, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (maternSpectralDensity4_pos hσ hα hν _),
        Complex.norm_real, Real.norm_eq_abs,
        show -(⟪kVec k - p.2, p.1.1.1⟫_ℝ : ℂ) * Complex.I =
          ((-⟪kVec k - p.2, p.1.1.1⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs,
        show -(ε : ℂ) * (⟪kVec ℓ + ε • p.2, p.1.2.1⟫_ℝ : ℂ) * Complex.I =
          ((-ε * ⟪kVec ℓ + ε • p.2, p.1.2.1⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact le_of_eq (by ring))
    (lintegral_ofReal_abs_cutoff_prod_lt_top hD hχ)
    (heq ▸ (integrable_maternSpectralDensity4 σ hα hν).hasFiniteIntegral)

private lemma bochner_matern_prod_eq {σ α ν : ℝ} (hα : 0 < α) (hν : 0 < ν)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (k ℓ : Fin 4 → ℕ) (χ : E4 → ℝ) (t s : E4) :
    ((χ t : ℂ) * Complex.exp (-(⟪kVec k, t⟫_ℝ : ℂ) * Complex.I)) *
      ((χ s : ℂ) * Complex.exp (-ε * (⟪kVec ℓ, s⟫_ℝ : ℂ) * Complex.I)) *
      ((σ ^ 2 * Real.maternCorrelation ν α (t - s) : ℝ) : ℂ) =
    ((2 * π) ^ 4)⁻¹ • ∫ ξ : E4, (maternSpectralDensity4 σ α ν ξ : ℂ) *
      ((χ t : ℂ) * Complex.exp (-(⟪kVec k - ξ, t⟫_ℝ : ℂ) * Complex.I)) *
      ((χ s : ℂ) * Complex.exp (-ε * (⟪kVec ℓ + ε • ξ, s⟫_ℝ : ℂ) * Complex.I)) := by
  have hbochner := (integral_cexp_inner_mul_maternSpectralDensity4 σ hα hν (t - s)).symm
  push_cast
  rw [hbochner, mul_smul_comm, ← integral_const_mul]; congr 1
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  have hεC : (ε : ℂ) * (ε : ℂ) = 1 := by
    exact_mod_cast (by rcases hε with rfl | rfl <;> norm_num : ε * ε = 1)
  have hexp1 : Complex.exp (-(⟪kVec k, t⟫_ℝ : ℂ) * Complex.I) *
      Complex.exp ((⟪ξ, t⟫_ℝ : ℂ) * Complex.I) =
      Complex.exp (-(⟪kVec k - ξ, t⟫_ℝ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, inner_sub_left]; congr 1; push_cast; ring
  have hexp2 : Complex.exp (-ε * (⟪kVec ℓ, s⟫_ℝ : ℂ) * Complex.I) *
      Complex.exp (-(⟪ξ, s⟫_ℝ : ℂ) * Complex.I) =
      Complex.exp (-ε * (⟪kVec ℓ + ε • ξ, s⟫_ℝ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, inner_add_left, inner_smul_left, RCLike.conj_to_real]; congr 1
    push_cast; linear_combination (⟪ξ, s⟫_ℝ : ℂ) * Complex.I * hεC
  have hexp_ts : Complex.exp ((⟪ξ, t - s⟫_ℝ : ℂ) * Complex.I) =
      Complex.exp ((⟪ξ, t⟫_ℝ : ℂ) * Complex.I) * Complex.exp (-(⟪ξ, s⟫_ℝ : ℂ) * Complex.I) := by
    rw [inner_sub_right, Complex.ofReal_sub, sub_mul, ← Complex.exp_add]; congr 1; ring
  calc (χ t : ℂ) * Complex.exp (-(⟪kVec k, t⟫_ℝ : ℂ) * Complex.I) *
        ((χ s : ℂ) * Complex.exp (-ε * (⟪kVec ℓ, s⟫_ℝ : ℂ) * Complex.I)) *
        (Complex.exp ((⟪ξ, t - s⟫_ℝ : ℂ) * Complex.I) * (maternSpectralDensity4 σ α ν ξ : ℂ))
      = (maternSpectralDensity4 σ α ν ξ : ℂ) * ((χ t : ℂ) *
          (Complex.exp (-(⟪kVec k, t⟫_ℝ : ℂ) * Complex.I) *
            Complex.exp ((⟪ξ, t⟫_ℝ : ℂ) * Complex.I))) * ((χ s : ℂ) *
          (Complex.exp (-ε * (⟪kVec ℓ, s⟫_ℝ : ℂ) * Complex.I) *
            Complex.exp (-(⟪ξ, s⟫_ℝ : ℂ) * Complex.I))) := by
        rw [hexp_ts]; ring
    _ = (maternSpectralDensity4 σ α ν ξ : ℂ) *
          ((χ t : ℂ) * Complex.exp (-(⟪kVec k - ξ, t⟫_ℝ : ℂ) * Complex.I)) *
          ((χ s : ℂ) * Complex.exp (-ε * (⟪kVec ℓ + ε • ξ, s⟫_ℝ : ℂ) * Complex.I)) := by
        rw [hexp1, hexp2]

private lemma integral_subtype_cutoff_cexp {D : Set E4} {χ : E4 → ℝ}
    (hχ : IsSmoothCutoff D χ) (ε : ℝ) (η : E4) :
    (∫ t : closure D, (χ t.1 : ℂ) * Complex.exp (-ε * (⟪η, t.1⟫_ℝ : ℂ) * Complex.I)) =
    ∫ t : E4, (χ t : ℂ) * Complex.exp (-ε * (⟪η, t⟫_ℝ : ℂ) * Complex.I) := by
  rw [integral_subtype isClosed_closure.measurableSet
    (fun t : E4 ↦ (χ t : ℂ) * Complex.exp (-ε * (⟪η, t⟫_ℝ : ℂ) * Complex.I)),
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro t ht; rw [hχ.eq_zero_of_notMem (fun hD' ↦ ht (subset_closure hD')),
    Complex.ofReal_zero, zero_mul]

private lemma integral_localizedFourier_pair {D : Set E4} (hD : Bornology.IsBounded D)
    {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ) {σ α ν : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hν : 0 < ν)
    (P : Measure C(closure D, ℝ)) [IsProbabilityMeasure P]
    (h_mean : ∀ t : closure D, ∫ f : C(closure D, ℝ), f t ∂P = 0)
    (h_cov : ∀ s t : closure D,
      cov[fun f : C(closure D, ℝ) ↦ f s, fun f ↦ f t; P] =
        σ ^ 2 * Real.maternCorrelation ν α (t.1 - s.1))
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (k ℓ : Fin 4 → ℕ) :
    (∫ f : C(closure D, ℝ), localizedFourierCoeff D χ k f * (∫ s : closure D,
      (χ s.1 : ℂ) * Complex.exp (-ε * (⟪kVec ℓ, s.1⟫_ℝ : ℂ) * Complex.I) * (f s : ℂ)) ∂P) =
    ((2 * π) ^ 4)⁻¹ • ∫ ξ : E4, (maternSpectralDensity4 σ α ν ξ : ℂ) * chiHat χ (kVec k - ξ) *
      (∫ s : E4, (χ s : ℂ) * Complex.exp (-ε * (⟪kVec ℓ + ε • ξ, s⟫_ℝ : ℂ) * Complex.I)) := by
  have := compactSpace_closure_of_isBounded hD; have := isFiniteMeasure_closure hD
  let F₁ : C(closure D, ℝ) → closure D → ℂ := fun f t ↦
    (χ t.1 : ℂ) * Complex.exp (-(⟪kVec k, t.1⟫_ℝ : ℂ) * Complex.I) * (f t : ℂ)
  let F₂ : C(closure D, ℝ) → closure D → ℂ := fun f s ↦
    (χ s.1 : ℂ) * Complex.exp (-ε * (⟪kVec ℓ, s.1⟫_ℝ : ℂ) * Complex.I) * (f s : ℂ)
  have hF₁ : ∀ f, Integrable (F₁ f) := fun f ↦ by
    simpa [F₁, neg_mul] using integrable_localizedFourierIntegrand hD hχ 1 k f
  have hF₂ : ∀ f, Integrable (F₂ f) := integrable_localizedFourierIntegrand hD hχ ε ℓ
  have hprod : (fun f : C(closure D, ℝ) ↦ localizedFourierCoeff D χ k f * (∫ s, F₂ f s)) =
      fun f ↦ ∫ ts : closure D × closure D, F₁ f ts.1 * F₂ f ts.2 := funext fun f ↦ by
    rw [localizedFourierCoeff_def]; exact (integral_prod_mul (F₁ f) (F₂ f)).symm
  rw [hprod]
  have hint2 := integrable_localizedFourier_prod2 hD hχ hσ P h_mean h_cov ε k ℓ
  have hswap :
      (∫ f : C(closure D, ℝ), (∫ ts : closure D × closure D, F₁ f ts.1 * F₂ f ts.2) ∂P) =
      ∫ ts : closure D × closure D, ∫ f : C(closure D, ℝ), F₁ f ts.1 * F₂ f ts.2 ∂P :=
    integral_integral_swap hint2
  rw [hswap,
    show (∫ ts : closure D × closure D, ∫ f, F₁ f ts.1 * F₂ f ts.2 ∂P) =
      ((2 * π) ^ 4)⁻¹ • ∫ ts : closure D × closure D, ∫ ξ : E4,
        (maternSpectralDensity4 σ α ν ξ : ℂ) *
          ((χ ts.1.1 : ℂ) * Complex.exp (-(⟪kVec k - ξ, ts.1.1⟫_ℝ : ℂ) * Complex.I)) *
          ((χ ts.2.1 : ℂ) * Complex.exp (-ε * (⟪kVec ℓ + ε • ξ, ts.2.1⟫_ℝ : ℂ) * Complex.I)) from by
      rw [← integral_smul]; refine integral_congr_ae (.of_forall fun ts ↦ ?_); dsimp only
      have hcov_ts : ∫ f, f ts.1 * f ts.2 ∂P =
          σ ^ 2 * Real.maternCorrelation ν α (ts.1.1 - ts.2.1) := by
        have hc := h_cov ts.1 ts.2
        rw [show ts.2.1 - ts.1.1 = -(ts.1.1 - ts.2.1) by abel, Real.maternCorrelation_neg] at hc
        rw [← hc, ProbabilityTheory.covariance]
        exact integral_congr_ae (.of_forall fun f ↦ by
          simp only [h_mean ts.1, h_mean ts.2, sub_zero])
      rw [show (fun f ↦ F₁ f ts.1 * F₂ f ts.2) = fun f ↦
            ((χ ts.1.1 : ℂ) * Complex.exp (-(⟪kVec k, ts.1.1⟫_ℝ : ℂ) * Complex.I)) *
              ((χ ts.2.1 : ℂ) * Complex.exp (-ε * (⟪kVec ℓ, ts.2.1⟫_ℝ : ℂ) * Complex.I)) *
              ((f ts.1 * f ts.2 : ℝ) : ℂ) from funext fun f ↦ by dsimp [F₁, F₂]; push_cast; ring,
        integral_const_mul, integral_complex_ofReal, hcov_ts]
      exact bochner_matern_prod_eq hα hν hε k ℓ χ ts.1.1 ts.2.1]
  congr 1
  refine (integral_integral_swap
    (integrable_maternSpectralDensity4_prod hD hχ hσ hα hν ε k ℓ)).trans
    (integral_congr_ae (.of_forall fun ξ ↦ ?_))
  dsimp only; simp_rw [mul_assoc (maternSpectralDensity4 σ α ν ξ : ℂ), integral_const_mul]; congr 1
  rw [integral_prod_mul
      (fun t : closure D ↦ (χ t.1 : ℂ) * Complex.exp (-(⟪kVec k - ξ, t.1⟫_ℝ : ℂ) * Complex.I))
      (fun s : closure D ↦
        (χ s.1 : ℂ) * Complex.exp (-ε * (⟪kVec ℓ + ε • ξ, s.1⟫_ℝ : ℂ) * Complex.I)),
    integral_subtype_cutoff_cexp hχ ε _,
    show (∫ t : closure D, (χ t.1 : ℂ) * Complex.exp (-(⟪kVec k - ξ, t.1⟫_ℝ : ℂ) * Complex.I)) =
      ∫ t : closure D, (χ t.1 : ℂ) * Complex.exp (-(1 : ℝ) * (⟪kVec k - ξ, t.1⟫_ℝ : ℂ) *
        Complex.I) from integral_congr_ae (.of_forall fun t ↦ by simp),
    integral_subtype_cutoff_cexp hχ 1 _, chiHat_def]
  congr 1; exact integral_congr_ae (.of_forall fun t ↦ by simp; ring)

/-- Expectation, covariance, pseudo-covariance, and second-moment formulas for localized Fourier
coefficients of a centered continuous-path process with Matérn covariance. -/
theorem cov_formulas_matern
    {D : Set E4} (hD : Bornology.IsBounded D) {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ)
    {σ α ν : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hν : 0 < ν)
    (P : Measure C(closure D, ℝ)) [IsProbabilityMeasure P]
    (h_mean : ∀ t : closure D, ∫ f : C(closure D, ℝ), f t ∂P = 0)
    (h_cov : ∀ s t : closure D,
      cov[fun f : C(closure D, ℝ) ↦ f s, fun f ↦ f t; P] =
        σ ^ 2 * Real.maternCorrelation ν α (t.1 - s.1)) :
    (∀ k : Fin 4 → ℕ, ∫ f : C(closure D, ℝ), localizedFourierCoeff D χ k f ∂P = 0) ∧
    (∀ k ℓ : Fin 4 → ℕ, ∫ f : C(closure D, ℝ),
      localizedFourierCoeff D χ k f * star (localizedFourierCoeff D χ ℓ f) ∂P =
      maternSigma χ σ α ν k ℓ) ∧
    (∀ k ℓ : Fin 4 → ℕ, ∫ f : C(closure D, ℝ),
      localizedFourierCoeff D χ k f * localizedFourierCoeff D χ ℓ f ∂P =
      maternPi χ σ α ν k ℓ) ∧
    (∀ k : Fin 4 → ℕ, ∫ f : C(closure D, ℝ), ‖localizedFourierCoeff D χ k f‖ ^ 2 ∂P =
      maternDiagVar χ σ α ν k) := by
  have := compactSpace_closure_of_isBounded hD; have := isFiniteMeasure_closure hD
  have hsigma : ∀ k ℓ : Fin 4 → ℕ,
      (∫ f, localizedFourierCoeff D χ k f * star (localizedFourierCoeff D χ ℓ f) ∂P) =
      maternSigma χ σ α ν k ℓ := fun k ℓ ↦ by
    simp_rw [fun f ↦ show star (localizedFourierCoeff D χ ℓ f) = ∫ s : closure D, (χ s.1 : ℂ) *
        Complex.exp (-(-1 : ℝ) * (⟪kVec ℓ, s.1⟫_ℝ : ℂ) * Complex.I) * (f s : ℂ) by
      rw [localizedFourierCoeff_def, Complex.star_def, ← integral_conj]
      exact integral_congr_ae (.of_forall fun s ↦ by
        simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, Complex.conj_I,
          Complex.ofReal_neg, Complex.ofReal_one]; ring_nf)]
    rw [integral_localizedFourier_pair hD hχ hσ hα hν P h_mean h_cov (Or.inr rfl) k ℓ,
      maternSigma_def]
    congr 2; ext ξ; congr 1; rw [chiHat_def, Complex.star_def, ← integral_conj]
    exact integral_congr_ae (.of_forall fun s ↦ by
      simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, Complex.conj_I,
        neg_one_smul, ← sub_eq_add_neg, Complex.ofReal_neg, Complex.ofReal_one]; ring_nf)
  refine ⟨fun k ↦ ?_, hsigma, fun k ℓ ↦ ?_, fun k ↦ ?_⟩
  · simp_rw [localizedFourierCoeff_def]
    rw [integral_integral_swap (by simpa [neg_mul] using
      integrable_localizedFourier_prod hD hχ hσ P h_mean h_cov 1 k)]
    refine integral_eq_zero_of_ae (.of_forall fun t ↦ ?_)
    change (∫ f, ((χ t.1 : ℂ) * Complex.exp (-(⟪kVec k, t.1⟫_ℝ : ℂ) * Complex.I)) *
      (f t : ℂ) ∂P) = 0
    rw [integral_const_mul, integral_complex_ofReal, h_mean t, Complex.ofReal_zero, mul_zero]
  · simp_rw [fun f ↦ show localizedFourierCoeff D χ ℓ f = ∫ s : closure D, (χ s.1 : ℂ) *
        Complex.exp (-(1 : ℝ) * (⟪kVec ℓ, s.1⟫_ℝ : ℂ) * Complex.I) * (f s : ℂ) by
      rw [localizedFourierCoeff_def]; exact integral_congr_ae (.of_forall fun s ↦ by
        simp only [Complex.ofReal_one]; ring_nf)]
    rw [integral_localizedFourier_pair hD hχ hσ hα hν P h_mean h_cov (Or.inl rfl) k ℓ, maternPi_def]
    congr 2; ext ξ; congr 1; rw [chiHat_def]; exact integral_congr_ae (.of_forall fun s ↦ by
      simp only [one_smul, Complex.ofReal_one]; ring_nf)
  · apply Complex.ofReal_injective; rw [← integral_complex_ofReal, show
      (fun f : C(closure D, ℝ) ↦ ((‖localizedFourierCoeff D χ k f‖ ^ 2 : ℝ) : ℂ)) =
      fun f ↦ localizedFourierCoeff D χ k f * star (localizedFourierCoeff D χ k f) from
      funext fun f ↦ by rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq],
      hsigma k k, maternSigma_self_eq_maternDiagVar]

end LocalizedFourierAndCovariance

end Papers.arxiv_2603_23959

end
