module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin Kogler, Tassilo Schwarz, Samuel
   Kittle, "Optimal Initialization in Depth: Lyapunov Initialization and Limit Theorems for Deep
   Leaky ReLU Networks", arXiv:2602.10949 (v2), https://arxiv.org/abs/2602.10949v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2602_10949.Defs
public import Papers.arxiv_2602_10949.GaussianIntegral

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Moments.Pi

/-!
# Moments and Tail Concentration of the Normalized Squared Norm Deviation

Supporting definitions, subexponential tail concentration (`chiSqDiff_tail_bound`), and moment
asymptotics (`chiSqDiff_moment_asymptotics`) for the normalized squared norm deviation
`Δ_d(Z) = (S_d(Z) - d μ_α) / (d μ_α)` under the `d`-dimensional standard Gaussian measure
(`arXiv:2602.10949v2`, supporting `\label{AsymptoticExpansion}` at `main.tex:409-423`).

- **Main declarations**: `leakyReLUSqMean`, `leakyReLUSqVar`, `leakyReLUSqSum`, `leakyReLUNormDev`,
  `chiSqDiff_tail_bound`, `chiSqDiff_moment_asymptotics`.
- **Source correspondence (`arXiv:2602.10949v2`)**: `\label{AsymptoticExpansion}`
  (`main.tex:409-423`).
-/

public section
noncomputable section
namespace Papers.arxiv_2602_10949
open MeasureTheory ProbabilityTheory Topology Set Filter Asymptotics
open scoped Nat Papers.arxiv_2602_10949

/-! ### 1. Normalized Squared Norm Deviation and Coordinate Moments -/

/-- Mean `μ_α = (1 + α^2) / 2` of `(leakyReLU α Z)^2` for `Z ~ N(0, 1)`. -/
@[expose] def leakyReLUSqMean (α : ℝ) : ℝ := (1 + α ^ 2) / 2

/-- Unfolding identity for `leakyReLUSqMean`. -/
theorem leakyReLUSqMean_def (α : ℝ) : leakyReLUSqMean α = (1 + α ^ 2) / 2 := rfl

/-- Positivity of the coordinate second moment `μ_α = (1 + α^2) / 2`. -/
theorem leakyReLUSqMean_pos (α : ℝ) : 0 < leakyReLUSqMean α := by
  rw [leakyReLUSqMean_def]; positivity

/-- Variance `τ_α^2 = (5 - 2 α^2 + 5 α^4) / 4` of `(leakyReLU α Z)^2` for `Z ~ N(0, 1)`. -/
@[expose] def leakyReLUSqVar (α : ℝ) : ℝ := (5 - 2 * α ^ 2 + 5 * α ^ 4) / 4

/-- Unfolding identity for `leakyReLUSqVar`. -/
theorem leakyReLUSqVar_def (α : ℝ) :
    leakyReLUSqVar α = (5 - 2 * α ^ 2 + 5 * α ^ 4) / 4 := rfl

/-- Positivity of the coordinate squared-norm variance `τ_α^2`. -/
theorem leakyReLUSqVar_pos (α : ℝ) : 0 < leakyReLUSqVar α := by
  rw [leakyReLUSqVar_def]
  have h : 0 < 5 - 2 * α ^ 2 + 5 * α ^ 4 := by
    nlinarith [sq_nonneg (α ^ 2 - 1), sq_nonneg α]
  linarith

/-- Ratio `τ_α^2 / μ_α^2` equals the asymptotic constant `C_α`. -/
theorem leakyReLUSqVar_div_sq_mean (α : ℝ) :
    leakyReLUSqVar α / (leakyReLUSqMean α) ^ 2 = asymptoticConst α := by
  rw [leakyReLUSqVar_def, leakyReLUSqMean_def, asymptoticConst_def]
  have hne : 1 + α ^ 2 ≠ 0 := by positivity
  field_simp [hne]
  ring

/-- Sum `S_d(Z) = ∑ i : Fin d, (leakyReLU α (Z i))^2` for `Z : Fin d → ℝ`. -/
@[expose] def leakyReLUSqSum (d : ℕ) (α : ℝ) (Z : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (leakyReLU α (Z i)) ^ 2

/-- Function-level unfolding identity for `leakyReLUSqSum`. -/
theorem leakyReLUSqSum_def (d : ℕ) (α : ℝ) :
    leakyReLUSqSum d α = fun Z : Fin d → ℝ ↦ ∑ i : Fin d, (leakyReLU α (Z i)) ^ 2 := rfl

/-- Pointwise evaluation of `leakyReLUSqSum`. -/
@[simp] theorem leakyReLUSqSum_apply (d : ℕ) (α : ℝ) (Z : Fin d → ℝ) :
    leakyReLUSqSum d α Z = ∑ i : Fin d, (leakyReLU α (Z i)) ^ 2 := rfl

/-- Nonnegativity of `S_d(Z)`. -/
theorem leakyReLUSqSum_nonneg (d : ℕ) (α : ℝ) (Z : Fin d → ℝ) :
    0 ≤ leakyReLUSqSum d α Z :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Normalized deviation `Δ_d(Z) = (S_d(Z) - d μ_α) / (d μ_α)`. -/
@[expose] def leakyReLUNormDev (d : ℕ) (α : ℝ) (Z : Fin d → ℝ) : ℝ :=
  (leakyReLUSqSum d α Z - (d : ℝ) * leakyReLUSqMean α) / ((d : ℝ) * leakyReLUSqMean α)

/-- Function-level unfolding identity for `leakyReLUNormDev`. -/
theorem leakyReLUNormDev_def (d : ℕ) (α : ℝ) : leakyReLUNormDev d α = fun Z : Fin d → ℝ ↦
    (leakyReLUSqSum d α Z - (d : ℝ) * leakyReLUSqMean α) /
      ((d : ℝ) * leakyReLUSqMean α) := rfl

/-- Pointwise evaluation of `leakyReLUNormDev`. -/
@[simp] theorem leakyReLUNormDev_apply (d : ℕ) (α : ℝ) (Z : Fin d → ℝ) :
    leakyReLUNormDev d α Z =
      (leakyReLUSqSum d α Z - (d : ℝ) * leakyReLUSqMean α) /
        ((d : ℝ) * leakyReLUSqMean α) := rfl

/-- Identity `1 + Δ_d(Z) = S_d(Z) / (d μ_α)` for `d ≥ 1`. -/
theorem one_add_leakyReLUNormDev {d : ℕ} (hd : 1 ≤ d) (α : ℝ) (Z : Fin d → ℝ) :
    1 + leakyReLUNormDev d α Z = leakyReLUSqSum d α Z / ((d : ℝ) * leakyReLUSqMean α) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hμ0 : leakyReLUSqMean α ≠ 0 := (leakyReLUSqMean_pos α).ne'
  rw [leakyReLUNormDev_apply]
  field_simp [hd0, hμ0]
  ring

private lemma measurable_leakyReLUSq (α : ℝ) : Measurable (fun z : ℝ ↦ (leakyReLU α z) ^ 2) := by
  rw [leakyReLU_eq_genLeakyReLU]
  exact ((continuous_genLeakyReLU 1 α).pow 2).measurable

private lemma measurable_leakyReLUSqSum (d : ℕ) (α : ℝ) :
    Measurable (leakyReLUSqSum d α) := by
  rw [leakyReLUSqSum_def]
  exact Finset.measurable_sum _ fun i _ ↦ (measurable_leakyReLUSq α).comp (measurable_pi_apply i)

/-- Borel measurability of the normalized squared norm deviation `Δ_d`. -/
lemma measurable_leakyReLUNormDev (d : ℕ) (α : ℝ) :
    Measurable (leakyReLUNormDev d α) := by
  rw [leakyReLUNormDev_def]
  exact ((measurable_leakyReLUSqSum d α).sub measurable_const).div_const _

private lemma integrable_pow_id_gaussianReal (n : ℕ) :
    Integrable (fun z : ℝ ↦ z ^ n) (gaussianReal 0 1) := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hmem : MemLp (id : ℝ → ℝ) (ENNReal.ofReal (n : ℝ)) (gaussianReal 0 1) := by
      simpa [ENNReal.ofReal_natCast] using memLp_id_gaussianReal (μ := 0) (v := 1) n
    have hint := hmem.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
    have hint' : Integrable (fun z : ℝ ↦ |z| ^ n) (gaussianReal 0 1) := by
      refine hint.congr (Filter.Eventually.of_forall fun z ↦ ?_)
      simp [Real.norm_eq_abs, Real.rpow_natCast]
    refine hint'.mono' ((continuous_id.pow n).measurable.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z ↦ ?_)
    simp [Real.norm_eq_abs]

private lemma integrable_pow_leakyReLUSq (α : ℝ) (m : ℕ) :
    Integrable (fun z : ℝ ↦ ((leakyReLU α z) ^ 2) ^ m) (gaussianReal 0 1) := by
  have hint_pow := integrable_pow_id_gaussianReal (2 * m)
  let C : ℝ := (max 1 |α|) ^ (2 * m)
  refine (hint_pow.const_mul C).mono' ((measurable_leakyReLUSq α).pow_const m).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sq_nonneg _) m)]
  have hb : |leakyReLU α z| ≤ max 1 |α| * |z| := by
    rw [leakyReLU_eq_genLeakyReLU]
    simpa [abs_one] using (abs_genLeakyReLU_bounds 1 α z).2
  calc ((leakyReLU α z) ^ 2) ^ m
      = |leakyReLU α z| ^ (2 * m) := by rw [← sq_abs, ← pow_mul]
    _ ≤ (max 1 |α| * |z|) ^ (2 * m) := pow_le_pow_left₀ (abs_nonneg _) hb (2 * m)
    _ = C * z ^ (2 * m) := by rw [mul_pow, pow_mul (|z|) 2 m, sq_abs, ← pow_mul]

private lemma integral_pow_leakyReLUSq_eq (α : ℝ) (m : ℕ) :
    ∫ z : ℝ, ((leakyReLU α z) ^ 2) ^ m ∂(gaussianReal 0 1) =
      ((1 + α ^ (2 * m)) / 2) * ((2 * m - 1 : ℕ)‼ : ℝ) := by
  have h1 : Integrable (fun z : ℝ ↦ ((1 : ℝ) ^ 2 * z ^ 2) ^ m) (gaussianReal 0 1) := by
    refine (integrable_pow_id_gaussianReal (2 * m)).congr (Filter.Eventually.of_forall fun z ↦ ?_)
    simp [← pow_mul]
  have h2 : Integrable (fun z : ℝ ↦ (α ^ 2 * z ^ 2) ^ m) (gaussianReal 0 1) := by
    refine ((integrable_pow_id_gaussianReal (2 * m)).const_mul (α ^ (2 * m))).congr
      (Filter.Eventually.of_forall fun z ↦ ?_)
    simp [mul_pow, ← pow_mul]
  have hneg : (gaussianReal 0 1).map (fun z : ℝ ↦ -z) = gaussianReal 0 1 := by
    simpa only [neg_zero] using (gaussianReal_map_neg (μ := 0) (v := 1))
  have heq := (integrable_and_integral_comp_sq_genLeakyReLU_of_map_neg_eq
    hneg (F := fun u : ℝ ↦ u ^ m) (measurable_id.pow_const m)
    1 α h1 h2).2
  have hmom := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 m
  simp only [sub_zero, NNReal.coe_one, one_pow, one_mul] at hmom
  have hint1 : ∫ z : ℝ, (1 ^ 2 * z ^ 2) ^ m ∂(gaussianReal 0 1) = ((2 * m - 1 : ℕ)‼ : ℝ) := by
    simpa [← pow_mul] using hmom
  have hint2 : ∫ z : ℝ, (α ^ 2 * z ^ 2) ^ m ∂(gaussianReal 0 1) =
      α ^ (2 * m) * ((2 * m - 1 : ℕ)‼ : ℝ) := by
    have hrew : (fun z : ℝ ↦ (α ^ 2 * z ^ 2) ^ m) = fun z : ℝ ↦ α ^ (2 * m) * z ^ (2 * m) := by
      ext z; rw [mul_pow, ← pow_mul, ← pow_mul]
    rw [hrew, integral_const_mul, hmom]
  have hgoal : ∫ z : ℝ, ((leakyReLU α z) ^ 2) ^ m ∂(gaussianReal 0 1) =
      (1 / 2 : ℝ) * ((∫ z : ℝ, (1 ^ 2 * z ^ 2) ^ m ∂(gaussianReal 0 1)) +
        ∫ z : ℝ, (α ^ 2 * z ^ 2) ^ m ∂(gaussianReal 0 1)) := by
    simpa [leakyReLU_eq_genLeakyReLU] using heq
  rw [hgoal, hint1, hint2]
  ring

private lemma integral_leakyReLUSq_one (α : ℝ) :
    ∫ z : ℝ, (leakyReLU α z) ^ 2 ∂(gaussianReal 0 1) = leakyReLUSqMean α := by
  have h := integral_pow_leakyReLUSq_eq α 1
  simp only [pow_one, Nat.reduceMul, Nat.add_one_sub_one] at h
  rw [h, show (1 : ℕ)‼ = 1 from rfl, leakyReLUSqMean_def]; norm_num

private lemma integral_leakyReLUSq_two (α : ℝ) :
    ∫ z : ℝ, ((leakyReLU α z) ^ 2) ^ 2 ∂(gaussianReal 0 1) = (3 / 2 : ℝ) * (1 + α ^ 4) := by
  have h := integral_pow_leakyReLUSq_eq α 2
  rw [h, show (2 * 2 - 1 : ℕ)‼ = 3 by norm_num [Nat.doubleFactorial]]; ring

private lemma integrable_centered_pow (α : ℝ) (m : ℕ) :
    Integrable (fun z : ℝ ↦ ((leakyReLU α z) ^ 2 - leakyReLUSqMean α) ^ m) (gaussianReal 0 1) := by
  have hpoly : (fun z : ℝ ↦ ((leakyReLU α z) ^ 2 - leakyReLUSqMean α) ^ m) =
      fun z : ℝ ↦ ∑ k ∈ Finset.range (m + 1),
        ((m.choose k : ℝ) * (-leakyReLUSqMean α) ^ (m - k)) * ((leakyReLU α z) ^ 2) ^ k := by
    ext z; rw [sub_eq_add_neg, add_pow]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hpoly]
  exact integrable_finsetSum (Finset.range (m + 1)) fun k _ ↦
    (integrable_pow_leakyReLUSq α k).const_mul _

private lemma integral_centered_one (α : ℝ) :
    ∫ z : ℝ, ((leakyReLU α z) ^ 2 - leakyReLUSqMean α) ^ 1 ∂(gaussianReal 0 1) = 0 := by
  simp only [pow_one]
  have h1 : Integrable (fun z : ℝ ↦ (leakyReLU α z) ^ 2) (gaussianReal 0 1) := by
    simpa using integrable_pow_leakyReLUSq α 1
  rw [integral_sub h1 (integrable_const _), integral_leakyReLUSq_one, integral_const]; simp

private lemma integral_centered_two (α : ℝ) :
    ∫ z : ℝ, ((leakyReLU α z) ^ 2 - leakyReLUSqMean α) ^ 2 ∂(gaussianReal 0 1) =
      leakyReLUSqVar α := by
  have h1 : Integrable (fun z : ℝ ↦ (leakyReLU α z) ^ 2) (gaussianReal 0 1) := by
    simpa using integrable_pow_leakyReLUSq α 1
  have h2 := integrable_pow_leakyReLUSq α 2
  have hsub_int : Integrable (fun z : ℝ ↦ ((leakyReLU α z) ^ 2) ^ 2 -
      2 * leakyReLUSqMean α * (leakyReLU α z) ^ 2) (gaussianReal 0 1) := h2.sub (h1.const_mul _)
  have hrew : (fun z : ℝ ↦ ((leakyReLU α z) ^ 2 - leakyReLUSqMean α) ^ 2) =
      fun z : ℝ ↦ (((leakyReLU α z) ^ 2) ^ 2 - 2 * leakyReLUSqMean α * (leakyReLU α z) ^ 2) +
        (leakyReLUSqMean α) ^ 2 := by ext z; ring
  rw [hrew, integral_add hsub_int (integrable_const _), integral_sub h2 (h1.const_mul _),
    integral_const_mul, integral_leakyReLUSq_two, integral_leakyReLUSq_one, integral_const]
  simp only [probReal_univ, one_smul, leakyReLUSqMean_def, leakyReLUSqVar_def]; ring

/-! ### 2. Subexponential Tail Concentration -/

private lemma hasDerivAt_mgf_leakyReLUSq_zero (α : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) *
      (1 / Real.sqrt (1 - 2 * t) + 1 / Real.sqrt (1 - 2 * α ^ 2 * t)))
      (leakyReLUSqMean α) 0 := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - 2 * t) (-2) 0 := by
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ))
      using 1 <;> [ext t; ring]
    simp
  have hd2 : HasDerivAt (fun t : ℝ ↦ 1 - 2 * α ^ 2 * t) (-2 * α ^ 2) 0 := by
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
      ((hasDerivAt_id (0 : ℝ)).const_mul (2 * α ^ 2)) using 1 <;> [ext t; ring]
    simp
  have hs1 : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 - 2 * t)) (-1) 0 := by
    convert hd1.sqrt (by norm_num) using 1; norm_num
  have hs2 : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 - 2 * α ^ 2 * t)) (-α ^ 2) 0 := by
    convert hd2.sqrt (by norm_num) using 1; norm_num; ring
  have hi1 : HasDerivAt (fun t : ℝ ↦ (Real.sqrt (1 - 2 * t))⁻¹) 1 0 := by
    convert hs1.inv (by norm_num) using 1; norm_num
  have hi2 : HasDerivAt (fun t : ℝ ↦ (Real.sqrt (1 - 2 * α ^ 2 * t))⁻¹) (α ^ 2) 0 := by
    convert hs2.inv (by norm_num) using 1; norm_num
  convert (hi1.add hi2).const_mul (1 / 2 : ℝ) using 1
  · ext t; simp [one_div]
  · rw [leakyReLUSqMean_def]; ring

private lemma exists_pos_centered_mgf_lt_exp_pos (α : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t > 0, (2 * t < 1 ∧ 2 * α ^ 2 * t < 1) ∧
      (∫ z : ℝ, Real.exp (t * (leakyReLU α z) ^ 2) ∂(gaussianReal 0 1)) *
        Real.exp (-t * (leakyReLUSqMean α + δ)) < 1 := by
  let M : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) *
    (1 / Real.sqrt (1 - 2 * t) + 1 / Real.sqrt (1 - 2 * α ^ 2 * t))
  let g : ℝ → ℝ := fun t ↦ Real.log (M t) - t * (leakyReLUSqMean α + δ)
  have hM0 : M 0 = 1 := by simp [M]; norm_num
  have hM_deriv : HasDerivAt M (leakyReLUSqMean α) 0 := hasDerivAt_mgf_leakyReLUSq_zero α
  have hg_deriv : HasDerivAt g (-δ) 0 := by
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (M t)) (leakyReLUSqMean α) 0 := by
      simpa [hM0] using hM_deriv.log (by rw [hM0]; exact one_ne_zero)
    have hlin : HasDerivAt (fun t : ℝ ↦ t * (leakyReLUSqMean α + δ)) (leakyReLUSqMean α + δ) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (leakyReLUSqMean α + δ)
    convert hlog.sub hlin using 1; ring
  have hg0 : g 0 = 0 := by simp [g, hM0]
  have hslope_lt : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ • (g (0 + t) - g 0) < 0 :=
    hg_deriv.tendsto_slope_zero_right (Iio_mem_nhds (neg_lt_zero.mpr hδ))
  have hsmall1 : ∀ᶠ t : ℝ in 𝓝[>] 0, 2 * t < 1 :=
    (continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      (Iio_mem_nhds (by norm_num))
  have hsmall2 : ∀ᶠ t : ℝ in 𝓝[>] 0, 2 * α ^ 2 * t < 1 :=
    (continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      (Iio_mem_nhds (by norm_num))
  have hpos_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht_pos, ht1, ht2, hgt⟩ :=
    (hpos_ev.and (hsmall1.and (hsmall2.and hslope_lt))).exists
  have hg_neg : g t < 0 := by
    rw [zero_add, hg0, sub_zero, smul_eq_mul, ← div_eq_inv_mul, div_lt_iff₀ ht_pos, zero_mul] at hgt
    exact hgt
  have hM_pos : 0 < M t := by
    have h1 : 0 < Real.sqrt (1 - 2 * t) := Real.sqrt_pos.mpr (by linarith)
    have h2 : 0 < Real.sqrt (1 - 2 * α ^ 2 * t) := Real.sqrt_pos.mpr (by linarith)
    dsimp [M]; positivity
  have hexp_lt : M t * Real.exp (-t * (leakyReLUSqMean α + δ)) < 1 := by
    have hlog_lt : Real.log (M t * Real.exp (-t * (leakyReLUSqMean α + δ))) < Real.log 1 := by
      rw [Real.log_mul hM_pos.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_one]
      simpa [g, sub_eq_add_neg] using hg_neg
    exact (Real.log_lt_log_iff (mul_pos hM_pos (Real.exp_pos _)) zero_lt_one).mp hlog_lt
  have hmgf := integral_exp_mul_sq_genLeakyReLU' (α₁ := 1) (α₂ := α) (t := t)
    (by simpa using ht1) ht2
  have hmgf' : ∫ z : ℝ, Real.exp (t * (leakyReLU α z) ^ 2) ∂(gaussianReal 0 1) = M t := by
    simpa [leakyReLU_eq_genLeakyReLU, M] using hmgf
  exact ⟨t, ht_pos, ⟨ht1, ht2⟩, hmgf' ▸ hexp_lt⟩

private lemma exists_pos_centered_mgf_lt_exp_neg (α : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t > 0, (∫ z : ℝ, Real.exp (-t * (leakyReLU α z) ^ 2) ∂(gaussianReal 0 1)) *
        Real.exp (t * (leakyReLUSqMean α - δ)) < 1 := by
  let M : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) *
    (1 / Real.sqrt (1 - 2 * t) + 1 / Real.sqrt (1 - 2 * α ^ 2 * t))
  let h : ℝ → ℝ := fun t ↦ Real.log (M (-t)) + t * (leakyReLUSqMean α - δ)
  have hM0 : M 0 = 1 := by simp [M]; norm_num
  have hM_deriv : HasDerivAt M (leakyReLUSqMean α) 0 := hasDerivAt_mgf_leakyReLUSq_zero α
  have hMneg_deriv : HasDerivAt (fun t : ℝ ↦ M (-t)) (-leakyReLUSqMean α) 0 := by
    have hneg : HasDerivAt (fun t : ℝ ↦ -t) (-1) 0 := (hasDerivAt_id (0 : ℝ)).neg
    have hM0' : HasDerivAt M (leakyReLUSqMean α) (-0) := by simpa using hM_deriv
    have hc : HasDerivAt (M ∘ Neg.neg) (-leakyReLUSqMean α) 0 := by
      simpa using HasDerivAt.comp (0 : ℝ) hM0' hneg
    exact hc
  have hh_deriv : HasDerivAt h (-δ) 0 := by
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (M (-t))) (-leakyReLUSqMean α) 0 := by
      simpa [hM0] using hMneg_deriv.log (by simp [hM0])
    have hlin : HasDerivAt (fun t : ℝ ↦ t * (leakyReLUSqMean α - δ)) (leakyReLUSqMean α - δ) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (leakyReLUSqMean α - δ)
    convert hlog.add hlin using 1; ring
  have hh0 : h 0 = 0 := by simp [h, hM0]
  have hslope_lt : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ • (h (0 + t) - h 0) < 0 :=
    hh_deriv.tendsto_slope_zero_right (Iio_mem_nhds (neg_lt_zero.mpr hδ))
  have hpos_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht_pos, hht⟩ := (hpos_ev.and hslope_lt).exists
  have hh_neg : h t < 0 := by
    rw [zero_add, hh0, sub_zero, smul_eq_mul, ← div_eq_inv_mul, div_lt_iff₀ ht_pos, zero_mul] at hht
    exact hht
  have hM_pos : 0 < M (-t) := by
    have h1 : 0 < Real.sqrt (1 - 2 * (-t)) := Real.sqrt_pos.mpr (by linarith)
    have h2 : 0 < Real.sqrt (1 - 2 * α ^ 2 * (-t)) :=
      Real.sqrt_pos.mpr (by nlinarith [sq_nonneg α])
    dsimp [M]; positivity
  have hexp_lt : M (-t) * Real.exp (t * (leakyReLUSqMean α - δ)) < 1 := by
    have hlog_lt : Real.log (M (-t) * Real.exp (t * (leakyReLUSqMean α - δ))) < Real.log 1 := by
      rw [Real.log_mul hM_pos.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_one]
      exact hh_neg
    exact (Real.log_lt_log_iff (mul_pos hM_pos (Real.exp_pos _)) zero_lt_one).mp hlog_lt
  have hmgf := integral_exp_mul_sq_genLeakyReLU' (α₁ := 1) (α₂ := α) (t := -t)
    (by linarith) (by nlinarith [sq_nonneg α])
  have hmgf' : ∫ z : ℝ, Real.exp (-t * (leakyReLU α z) ^ 2) ∂(gaussianReal 0 1) = M (-t) := by
    simpa [leakyReLU_eq_genLeakyReLU, M] using hmgf
  exact ⟨t, ht_pos, hmgf' ▸ hexp_lt⟩

/-- Subexponential tail concentration for `Δ_d(Z)` (supporting `\label{AsymptoticExpansion}`,
`main.tex:409-423`): for `α ≠ 0` and `δ > 0`, there exist `C₁ > 0` and `C₂ > 0` such that for all
`d ≥ 1`, `(stdGaussianVecMeasure d).real {Z | δ < |Δ_d Z|} ≤ C₁ * exp (-C₂ * d)`. -/
theorem chiSqDiff_tail_bound {α : ℝ} (hα : α ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ d : ℕ, 1 ≤ d →
      (stdGaussianVecMeasure d).real {Z : Fin d → ℝ | δ < |leakyReLUNormDev d α Z|} ≤
        C₁ * Real.exp (-C₂ * (d : ℝ)) := by
  have hμ_pos : 0 < leakyReLUSqMean α := by
    have hα_pos : 0 < α ^ 2 := sq_pos_of_ne_zero hα
    rw [leakyReLUSqMean_def]; linarith
  have hδμ_pos : 0 < δ * leakyReLUSqMean α := mul_pos hδ hμ_pos
  obtain ⟨t₁, ht₁_pos, ht₁_bnd, hmgf₁_lt⟩ := exists_pos_centered_mgf_lt_exp_pos α hδμ_pos
  obtain ⟨t₂, ht₂_pos, hmgf₂_lt⟩ := exists_pos_centered_mgf_lt_exp_neg α hδμ_pos
  let q₁ : ℝ := (∫ z : ℝ, Real.exp (t₁ * (leakyReLU α z) ^ 2) ∂(gaussianReal 0 1)) *
    Real.exp (-t₁ * (leakyReLUSqMean α + δ * leakyReLUSqMean α))
  let q₂ : ℝ := (∫ z : ℝ, Real.exp (-t₂ * (leakyReLU α z) ^ 2) ∂(gaussianReal 0 1)) *
    Real.exp (t₂ * (leakyReLUSqMean α - δ * leakyReLUSqMean α))
  have h1d_int₁ : Integrable (fun z : ℝ ↦ Real.exp (t₁ * (leakyReLU α z) ^ 2)) (gaussianReal 0 1) :=
    (integrable_exp_mul_sq_genLeakyReLU' (α₁ := 1) (α₂ := α)
      (by simpa using ht₁_bnd.1) ht₁_bnd.2).congr
      (Filter.Eventually.of_forall fun z ↦ by simp)
  have h1d_pos₁ : 0 < ∫ z : ℝ, Real.exp (t₁ * (leakyReLU α z) ^ 2) ∂(gaussianReal 0 1) := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) h1d_int₁]
    have hsupp : Function.support (fun z : ℝ ↦ Real.exp (t₁ * (leakyReLU α z) ^ 2)) = univ := by
      ext z; simp [(Real.exp_pos _).ne']
    rw [hsupp, measure_univ]; exact zero_lt_one
  have hq₁_pos : 0 < q₁ := mul_pos h1d_pos₁ (Real.exp_pos _)
  have hq₂_int_1d : Integrable (fun z : ℝ ↦ Real.exp (-t₂ * (leakyReLU α z) ^ 2))
      (gaussianReal 0 1) := by
    refine (integrable_const (1 : ℝ)).mono'
      (((measurable_leakyReLUSq α).const_mul (-t₂)).exp.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht₂_pos.le) (sq_nonneg _)
  have h1d_pos₂ : 0 < ∫ z : ℝ, Real.exp (-t₂ * (leakyReLU α z) ^ 2) ∂(gaussianReal 0 1) := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hq₂_int_1d]
    have hsupp : Function.support (fun z : ℝ ↦ Real.exp (-t₂ * (leakyReLU α z) ^ 2)) = univ := by
      ext z; simp [(Real.exp_pos _).ne']
    rw [hsupp, measure_univ]; exact zero_lt_one
  have hq₂_pos : 0 < q₂ := mul_pos h1d_pos₂ (Real.exp_pos _)
  let q : ℝ := max q₁ q₂
  have hq_pos : 0 < q := lt_max_of_lt_left hq₁_pos
  have hq_lt : q < 1 := max_lt hmgf₁_lt hmgf₂_lt
  refine ⟨2, by norm_num, -Real.log q, neg_pos.mpr (Real.log_neg hq_pos hq_lt), fun d hd ↦ ?_⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  let P := stdGaussianVecMeasure d
  let S : (Fin d → ℝ) → ℝ := leakyReLUSqSum d α
  have hint_S₁ : Integrable (fun Z : Fin d → ℝ ↦ Real.exp (t₁ * S Z)) P := by
    have hprod : (fun Z : Fin d → ℝ ↦ Real.exp (t₁ * S Z)) =
        fun Z ↦ ∏ i : Fin d, Real.exp (t₁ * (leakyReLU α (Z i)) ^ 2) := by
      ext Z; simp [S, leakyReLUSqSum_apply, Finset.mul_sum, Real.exp_sum]
    change Integrable (fun Z : Fin d → ℝ ↦ Real.exp (t₁ * S Z)) (stdGaussianVecMeasure d)
    rw [hprod, stdGaussianVecMeasure_def]
    exact Integrable.fintype_prod (f :=
      fun _ : Fin d ↦ fun z : ℝ ↦ Real.exp (t₁ * (leakyReLU α z) ^ 2))
      fun _ ↦ h1d_int₁
  have hint_S₂ : Integrable (fun Z : Fin d → ℝ ↦ Real.exp (t₂ * (-S Z))) P := by
    refine (integrable_const (1 : ℝ)).mono'
      (((measurable_leakyReLUSqSum d α).neg.const_mul t₂).exp.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun Z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos ht₂_pos.le (neg_nonpos.mpr (leakyReLUSqSum_nonneg d α Z))
  have hupper : P.real {Z : Fin d →
    ℝ | (d : ℝ) * (leakyReLUSqMean α + δ * leakyReLUSqMean α) ≤ S Z} ≤
      q ^ d := by
    have hmarkov := measure_ge_le_exp_mul_mgf (X := S) (μ := P)
      ((d : ℝ) * (leakyReLUSqMean α + δ * leakyReLUSqMean α)) ht₁_pos.le hint_S₁
    have hmgf_S : mgf S P t₁ =
        (∫ z : ℝ, Real.exp (t₁ * (leakyReLU α z) ^ 2) ∂(gaussianReal 0 1)) ^ d := by
      change mgf (fun Z : Fin d → ℝ ↦ ∑ i : Fin d, (leakyReLU α (Z i)) ^ 2)
        (stdGaussianVecMeasure d) t₁ = _
      rw [stdGaussianVecMeasure_def,
        TauCeti.mgf_sum_pi (fun _ z ↦ (leakyReLU α z) ^ 2) t₁, Finset.prod_const, Finset.card_fin]
      rfl
    have hexp_d : Real.exp (-t₁ * ((d : ℝ) * (leakyReLUSqMean α + δ * leakyReLUSqMean α))) =
        (Real.exp (-t₁ * (leakyReLUSqMean α + δ * leakyReLUSqMean α))) ^ d := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hmul_comm : Real.exp (-t₁ * (leakyReLUSqMean α + δ * leakyReLUSqMean α)) ^ d *
        (∫ z : ℝ, Real.exp (t₁ * (leakyReLU α z) ^ 2) ∂(gaussianReal 0 1)) ^ d = q₁ ^ d := by
      rw [← mul_pow, mul_comm]
    rw [hmgf_S, hexp_d, hmul_comm] at hmarkov
    exact hmarkov.trans (pow_le_pow_left₀ hq₁_pos.le (le_max_left q₁ q₂) d)
  have hlower : P.real {Z : Fin d →
    ℝ | -(d : ℝ) * (leakyReLUSqMean α - δ * leakyReLUSqMean α) ≤ -S Z} ≤
      q ^ d := by
    have hmarkov := measure_ge_le_exp_mul_mgf (X := fun Z ↦ -S Z) (μ := P)
      (-(d : ℝ) * (leakyReLUSqMean α - δ * leakyReLUSqMean α)) ht₂_pos.le hint_S₂
    have hmgf_S : mgf (fun Z ↦ -S Z) P t₂ =
        (∫ z : ℝ, Real.exp (-t₂ * (leakyReLU α z) ^ 2) ∂(gaussianReal 0 1)) ^ d := by
      have hrew : (fun Z : Fin d → ℝ ↦ -S Z) = fun Z ↦ ∑ i : Fin d, -(leakyReLU α (Z i)) ^ 2 := by
        ext Z; simp [S, leakyReLUSqSum_apply, Finset.sum_neg_distrib]
      change mgf (fun Z : Fin d → ℝ ↦ -S Z) (stdGaussianVecMeasure d) t₂ = _
      rw [hrew, stdGaussianVecMeasure_def,
        TauCeti.mgf_sum_pi (fun _ z ↦ -(leakyReLU α z) ^ 2) t₂, Finset.prod_const, Finset.card_fin]
      congr 1; simp [mgf]
    have hexp_d : Real.exp (-t₂ * (-(d : ℝ) * (leakyReLUSqMean α - δ * leakyReLUSqMean α))) =
        (Real.exp (t₂ * (leakyReLUSqMean α - δ * leakyReLUSqMean α))) ^ d := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hmul_comm : Real.exp (t₂ * (leakyReLUSqMean α - δ * leakyReLUSqMean α)) ^ d *
        (∫ z : ℝ, Real.exp (-t₂ * (leakyReLU α z) ^ 2) ∂(gaussianReal 0 1)) ^ d = q₂ ^ d := by
      rw [← mul_pow, mul_comm]
    rw [hmgf_S, hexp_d, hmul_comm] at hmarkov
    exact hmarkov.trans (pow_le_pow_left₀ hq₂_pos.le (le_max_right q₁ q₂) d)
  have hsub : {Z : Fin d → ℝ | δ < |leakyReLUNormDev d α Z|} ⊆
      {Z : Fin d → ℝ | (d : ℝ) * (leakyReLUSqMean α + δ * leakyReLUSqMean α) ≤ S Z} ∪
        {Z : Fin d → ℝ | -(d : ℝ) * (leakyReLUSqMean α - δ * leakyReLUSqMean α) ≤ -S Z} := by
    intro Z hZ
    simp only [mem_ofPred_eq, leakyReLUNormDev_apply, lt_abs] at hZ
    simp only [mem_union, mem_ofPred_eq]
    rcases hZ with hZ | hZ
    · left
      have hlt := (lt_div_iff₀ (mul_pos hd_pos hμ_pos)).mp hZ
      linarith
    · right
      have hdiv : δ < ((d : ℝ) * leakyReLUSqMean α - S Z) / ((d : ℝ) * leakyReLUSqMean α) := by
        rw [lt_div_iff₀ (mul_pos hd_pos hμ_pos)]
        have hlt := (div_lt_iff₀ (mul_pos hd_pos hμ_pos)).mp (lt_neg.mp hZ)
        linarith
      have hlt' := (lt_div_iff₀ (mul_pos hd_pos hμ_pos)).mp hdiv
      linarith
  calc P.real {Z : Fin d → ℝ | δ < |leakyReLUNormDev d α Z|}
      ≤ P.real ({Z : Fin d → ℝ | (d : ℝ) * (leakyReLUSqMean α + δ * leakyReLUSqMean α) ≤ S Z} ∪
          {Z : Fin d → ℝ | -(d : ℝ) * (leakyReLUSqMean α - δ * leakyReLUSqMean α) ≤ -S Z}) :=
        measureReal_mono hsub
    _ ≤ P.real {Z : Fin d → ℝ | (d : ℝ) * (leakyReLUSqMean α + δ * leakyReLUSqMean α) ≤ S Z} +
          P.real {Z : Fin d → ℝ | -(d : ℝ) * (leakyReLUSqMean α - δ * leakyReLUSqMean α) ≤ -S Z} :=
        measureReal_union_le _ _
    _ ≤ q ^ d + q ^ d := add_le_add hupper hlower
    _ = 2 * Real.exp (-(-Real.log q) * (d : ℝ)) := by
        rw [neg_neg, mul_comm (Real.log q) (d : ℝ), Real.exp_nat_mul, Real.exp_log hq_pos]
        ring

/-! ### 3. Moments of `Δ_d` -/

private lemma integrable_pow_centeredSum (d : ℕ) (α : ℝ) (n : ℕ) :
    Integrable (fun Z : Fin d → ℝ ↦
      (∑ i : Fin d, ((leakyReLU α (Z i)) ^ 2 - leakyReLUSqMean α)) ^ n)
      (stdGaussianVecMeasure d) := by
  let Y : ℝ → ℝ := fun z ↦ (leakyReLU α z) ^ 2 - leakyReLUSqMean α
  have hpoly : (fun Z : Fin d → ℝ ↦ (∑ i : Fin d, Y (Z i)) ^ n) =
      fun Z : Fin d → ℝ ↦ ∑ k ∈ Finset.univ.piAntidiag n,
        (Nat.multinomial Finset.univ k : ℝ) * ∏ i : Fin d, Y (Z i) ^ k i := by
    ext Z; exact Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin d)) (fun i ↦ Y (Z i)) n
  rw [hpoly, stdGaussianVecMeasure_def]
  refine integrable_finsetSum _ fun k _ ↦ Integrable.const_mul ?_ _
  exact Integrable.fintype_prod_dep (f := fun i : Fin d ↦ fun z : ℝ ↦ Y z ^ k i)
    fun i ↦ integrable_centered_pow α (k i)

/-- Integrability of `(Δ_d)^n` under the `d`-dimensional standard Gaussian measure. -/
lemma integrable_pow_leakyReLUNormDev (d : ℕ) (α : ℝ) (n : ℕ) :
    Integrable (fun Z : Fin d → ℝ ↦ (leakyReLUNormDev d α Z) ^ n) (stdGaussianVecMeasure d) := by
  have hrew : (fun Z : Fin d → ℝ ↦ (leakyReLUNormDev d α Z) ^ n) =
      fun Z : Fin d → ℝ ↦ ((d : ℝ) * leakyReLUSqMean α)⁻¹ ^ n *
        (∑ i : Fin d, ((leakyReLU α (Z i)) ^ 2 - leakyReLUSqMean α)) ^ n := by
    ext Z
    simp only [leakyReLUNormDev_apply, leakyReLUSqSum_apply, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, div_eq_inv_mul, mul_pow]
  rw [hrew]
  exact (integrable_pow_centeredSum d α n).const_mul _

private lemma integral_pow_centeredSum_eq (d : ℕ) (α : ℝ) (n : ℕ) :
    ∫ Z : Fin d → ℝ, (∑ i : Fin d, ((leakyReLU α (Z i)) ^ 2 - leakyReLUSqMean α)) ^ n
      ∂(stdGaussianVecMeasure d) =
      ∑ k ∈ (Finset.univ : Finset (Fin d)).piAntidiag n,
        (Nat.multinomial Finset.univ k : ℝ) *
          ∏ i : Fin d, ∫ z : ℝ, ((leakyReLU α z) ^ 2 -
            leakyReLUSqMean α) ^ k i ∂(gaussianReal 0 1) := by
  rw [stdGaussianVecMeasure_def]
  exact TauCeti.integral_pow_sum_pi (fun (_ : Fin d) z ↦ (leakyReLU α z) ^ 2 - leakyReLUSqMean α) n
    fun _ m _ ↦ integrable_centered_pow α m

private lemma prod_centered_zero_of_exists_one {d : ℕ} (α : ℝ) (k : Fin d → ℕ)
    (h1 : ∃ i : Fin d, k i = 1) :
    ∏ i : Fin d, ∫ z : ℝ, ((leakyReLU α z) ^ 2 - leakyReLUSqMean α) ^ k i ∂(gaussianReal 0 1) =
      0 := by
  rcases h1 with ⟨i, hi⟩
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [hi, integral_centered_one]

/-- First moment of the normalized deviation: `E[Δ_d] = 0`. -/
lemma integral_leakyReLUNormDev_one (d : ℕ) (α : ℝ) :
    ∫ Z : Fin d → ℝ, leakyReLUNormDev d α Z ∂(stdGaussianVecMeasure d) = 0 := by
  have h1 : (fun Z : Fin d → ℝ ↦ leakyReLUNormDev d α Z) =
      fun Z ↦ ((d : ℝ) * leakyReLUSqMean α)⁻¹ *
        (∑ i : Fin d, ((leakyReLU α (Z i)) ^ 2 - leakyReLUSqMean α)) ^ 1 := by
    ext Z
    simp [leakyReLUNormDev_apply, leakyReLUSqSum_apply, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, div_eq_inv_mul]
  rw [h1, integral_const_mul, integral_pow_centeredSum_eq, Finset.sum_eq_zero]
  · simp only [mul_zero]
  · intro k hk
    have hsum : ∑ i : Fin d, k i = 1 := (Finset.mem_piAntidiag.mp hk).1
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ i : Fin d, k i ≠ 0)
    have hi1 : k i = 1 := by
      have hle := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (k j)) (Finset.mem_univ i)
      omega
    rw [prod_centered_zero_of_exists_one α k ⟨i, hi1⟩, mul_zero]

/-- Second moment of the normalized deviation: `E[Δ_d^2] = C_α / d` for `d ≥ 1`. -/
lemma integral_leakyReLUNormDev_two {d : ℕ} (hd : 1 ≤ d) (α : ℝ) :
    ∫ Z : Fin d → ℝ, (leakyReLUNormDev d α Z) ^ 2 ∂(stdGaussianVecMeasure d) =
      asymptoticConst α / (d : ℝ) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hμ0 : leakyReLUSqMean α ≠ 0 := (leakyReLUSqMean_pos α).ne'
  let Y : ℝ → ℝ := fun z ↦ (leakyReLU α z) ^ 2 - leakyReLUSqMean α
  have hrew : (fun Z : Fin d → ℝ ↦ (leakyReLUNormDev d α Z) ^ 2) =
      fun Z : Fin d → ℝ ↦ ((d : ℝ) * leakyReLUSqMean α)⁻¹ ^ 2 *
        ((∑ i : Fin d, Y (Z i) ^ 2) +
          ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, Y (Z i) * Y (Z j)) := by
    ext Z
    have hsq : (∑ i : Fin d, Y (Z i)) ^ 2 =
        (∑ i : Fin d, Y (Z i) ^ 2) +
          ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, Y (Z i) * Y (Z j) := by
      rw [sq, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ (fun j ↦ Y (Z i) * Y (Z j))
        (Finset.mem_univ i), sq]
    have hlin : leakyReLUNormDev d α Z =
      ((d : ℝ) * leakyReLUSqMean α)⁻¹ * ∑ i : Fin d, Y (Z i) := by
      simp [leakyReLUNormDev_apply, leakyReLUSqSum_apply, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, div_eq_inv_mul, Y]
    rw [hlin, mul_pow, hsq]
  have hint_diag : Integrable (fun Z : Fin d → ℝ ↦ ∑ i : Fin d, Y (Z i) ^ 2)
      (stdGaussianVecMeasure d) := by
    refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
    rw [stdGaussianVecMeasure_def]
    exact (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1)
      i).integrable_comp_of_integrable (integrable_centered_pow α 2)
  have hint_off : ∀ i : Fin d, ∀ j ∈ Finset.univ.erase i,
      Integrable (fun Z : Fin d → ℝ ↦ Y (Z i) * Y (Z j)) (stdGaussianVecMeasure d) := by
    intro i j hij
    have hij_ne : i ≠ j := (Finset.mem_erase.mp hij).1.symm
    let g : Fin d → ℝ → ℝ := fun r z ↦ if r = i then Y z else if r = j then Y z else 1
    have hprod : (fun Z : Fin d → ℝ ↦ Y (Z i) * Y (Z j)) =
        fun Z ↦ ∏ r : Fin d, g r (Z r) := by
      ext Z
      rw [Finset.prod_eq_mul i j hij_ne
        (fun r _ hr ↦ by simp [g, hr.1, hr.2])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)
        (fun hj ↦ absurd (Finset.mem_univ j) hj)]
      simp [g, hij_ne.symm]
    rw [hprod, stdGaussianVecMeasure_def]
    refine Integrable.fintype_prod_dep (f := g) fun r ↦ ?_
    by_cases hri : r = i
    · subst hri; simpa [g, Y] using integrable_centered_pow α 1
    · by_cases hrj : r = j
      · subst hrj; simpa [g, hri, Y] using integrable_centered_pow α 1
      · simp [g, hri, hrj]
  have hint_off_sum : Integrable
      (fun Z : Fin d → ℝ ↦ ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, Y (Z i) * Y (Z j))
      (stdGaussianVecMeasure d) :=
    integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum _ fun j hj ↦ hint_off i j hj
  rw [hrew, integral_const_mul, integral_add hint_diag hint_off_sum]
  have hdiag_val : ∫ Z : Fin d → ℝ, ∑ i : Fin d, Y (Z i) ^ 2 ∂(stdGaussianVecMeasure d) =
      (d : ℝ) * leakyReLUSqVar α := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ by
      rw [stdGaussianVecMeasure_def]
      exact (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1)
        i).integrable_comp_of_integrable (integrable_centered_pow α 2)]
    have hcoord : ∀ i : Fin d,
        ∫ Z : Fin d → ℝ, Y (Z i) ^ 2 ∂(stdGaussianVecMeasure d) = leakyReLUSqVar α := by
      intro i
      have hmp := measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) i
      have hmeas : AEStronglyMeasurable (fun z : ℝ ↦ Y z ^ 2)
          (Measure.map (Function.eval i) (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)) := by
        rw [hmp.map_eq]; exact (integrable_centered_pow α 2).aestronglyMeasurable
      rw [stdGaussianVecMeasure_def, ← integral_map hmp.aemeasurable hmeas, hmp.map_eq]
      exact integral_centered_two α
    simp_rw [hcoord, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hoff_val : ∫ Z : Fin d → ℝ,
      ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, Y (Z i) * Y (Z j) ∂(stdGaussianVecMeasure d) = 0 := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum _ fun j hj ↦ hint_off i j hj]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j hj ↦ hint_off i j hj]
    refine Finset.sum_eq_zero fun j hij ↦ ?_
    have hij_ne : i ≠ j := (Finset.mem_erase.mp hij).1.symm
    let g : Fin d → ℝ → ℝ := fun r z ↦ if r = i then Y z else if r = j then Y z else 1
    have hprod : (fun Z : Fin d → ℝ ↦ Y (Z i) * Y (Z j)) =
        fun Z ↦ ∏ r : Fin d, g r (Z r) := by
      ext Z
      rw [Finset.prod_eq_mul i j hij_ne
        (fun r _ hr ↦ by simp [g, hr.1, hr.2])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)
        (fun hj ↦ absurd (Finset.mem_univ j) hj)]
      simp [g, hij_ne.symm]
    rw [hprod, stdGaussianVecMeasure_def, integral_fintype_prod_eq_prod g]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have h1 : ∫ z : ℝ, Y z ∂(gaussianReal 0 1) = 0 := by simpa [Y] using integral_centered_one α
    simp [g, h1]
  rw [hdiag_val, hoff_val, add_zero, ← leakyReLUSqVar_div_sq_mean]
  field_simp [hd0, hμ0]

/-- Third moment bound: `E[Δ_d^3] = O(d^{-2})` as `d → ∞`. -/
lemma integral_leakyReLUNormDev_three_isBigO (α : ℝ) :
    (fun d : ℕ ↦ ∫ Z : Fin d → ℝ, (leakyReLUNormDev d α Z) ^ 3 ∂(stdGaussianVecMeasure d)) =O[atTop]
      (fun d : ℕ ↦ ((d : ℝ) ^ 2)⁻¹) := by
  let μ := leakyReLUSqMean α
  let c₃ : ℝ := ∫ z : ℝ, ((leakyReLU α z) ^ 2 - μ) ^ 3 ∂(gaussianReal 0 1)
  have hμ0 : μ ≠ 0 := (leakyReLUSqMean_pos α).ne'
  refine Asymptotics.isBigO_iff.mpr ⟨|c₃| / μ ^ 3, eventually_atTop.mpr ⟨1, fun d hd ↦ ?_⟩⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have h1 : (fun Z : Fin d → ℝ ↦ (leakyReLUNormDev d α Z) ^ 3) =
      fun Z ↦ ((d : ℝ) * μ)⁻¹ ^ 3 *
        (∑ i : Fin d, ((leakyReLU α (Z i)) ^ 2 - μ)) ^ 3 := by
    ext Z
    simp [leakyReLUNormDev_apply, leakyReLUSqSum_apply, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, div_eq_inv_mul, mul_pow, μ]
  have hsum_eq : ∫ Z : Fin d → ℝ, (∑ i : Fin d, ((leakyReLU α (Z i)) ^ 2 - μ)) ^ 3
      ∂(stdGaussianVecMeasure d) = (d : ℝ) * c₃ := by
    rw [integral_pow_centeredSum_eq]
    have hsingle : ∀ k ∈ (Finset.univ : Finset (Fin d)).piAntidiag 3,
        k ∉ (Finset.univ : Finset (Fin d)).image (fun i ↦ Pi.single i 3) →
        (Nat.multinomial Finset.univ k : ℝ) *
          ∏ i : Fin d, ∫ z : ℝ, ((leakyReLU α z) ^ 2 - μ) ^ k i ∂(gaussianReal 0 1) = 0 := by
      intro k hk hnot
      have hsum : ∑ i : Fin d, k i = 3 := (Finset.mem_piAntidiag.mp hk).1
      have hex1 : ∃ i : Fin d, k i = 1 := by
        by_contra hno1
        push Not at hno1
        have hlt3 : ∀ i : Fin d, k i < 3 := by
          intro i
          by_contra hge3
          push Not at hge3
          have hi3 : k i = 3 := by
            have hle := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (k j)) (Finset.mem_univ i)
            omega
          have hzero : ∀ j ≠ i, k j = 0 := by
            intro j hji
            have hle := Finset.add_sum_erase (Finset.univ : Finset (Fin d)) k (Finset.mem_univ i)
            have hjmem : j ∈ (Finset.univ : Finset (Fin d)).erase i :=
              Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
            have hjle := Finset.single_le_sum (fun r _ ↦ Nat.zero_le (k r)) hjmem
            omega
          apply hnot
          refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
          ext j
          by_cases hji : j = i
          · subst hji; simp [hi3]
          · simp [hji, hzero j hji]
        have hne2 : ∀ i : Fin d, k i ≠ 2 := by
          intro i hi2
          have hsum_er : ∑ j ∈ (Finset.univ : Finset (Fin d)).erase i, k j = 1 := by
            have h := Finset.add_sum_erase (Finset.univ : Finset (Fin d)) k (Finset.mem_univ i)
            omega
          obtain ⟨j, hjmem, hj0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega :
            ∑ j ∈ (Finset.univ : Finset (Fin d)).erase i, k j ≠ 0)
          have hjle := Finset.single_le_sum (fun r _ ↦ Nat.zero_le (k r)) hjmem
          exact hno1 j (by omega)
        have h0 : ∀ i : Fin d, k i = 0 := fun i ↦ by
          have := hlt3 i; have := hno1 i; have := hne2 i; omega
        simp [h0] at hsum
      rw [prod_centered_zero_of_exists_one α k hex1, mul_zero]
    change ∑ k ∈ Finset.univ.piAntidiag 3,
      (Nat.multinomial Finset.univ k : ℝ) *
        ∏ i : Fin d, ∫ z : ℝ, ((leakyReLU α z) ^ 2 - μ) ^ k i ∂(gaussianReal 0 1) = (d : ℝ) * c₃
    rw [← Finset.sum_subset (fun k hk ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
        exact Finset.mem_piAntidiag.mpr ⟨by simp, fun j _ ↦ Finset.mem_univ j⟩) hsingle,
      Finset.sum_image (fun i₁ _ i₂ _ h ↦ by
        by_contra hne; have hval := congrArg (fun f : Fin d → ℕ ↦ f i₁) h; simp [hne] at hval)]
    have hterm : ∀ i : Fin d,
        (Nat.multinomial Finset.univ (Pi.single i 3) : ℝ) *
          ∏ j : Fin d, ∫ z : ℝ, ((leakyReLU α z) ^ 2 - μ) ^
            (Pi.single i 3 : Fin d → ℕ) j ∂(gaussianReal 0 1) = c₃ := by
      intro i
      have hmn : Nat.multinomial Finset.univ (Pi.single i 3) = 1 := by rw [Nat.multinomial_single]
      have hprod : (∏ j : Fin d, ∫ z : ℝ, ((leakyReLU α z) ^ 2 - μ) ^
          (Pi.single i 3 : Fin d → ℕ) j ∂(gaussianReal 0 1)) = c₃ := by
        rw [Finset.prod_eq_single i (fun j _ hji ↦ by simp [hji])
          (fun hi ↦ absurd (Finset.mem_univ i) hi)]
        simp [c₃]
      rw [hmn, Nat.cast_one, one_mul, hprod]
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [h1, integral_const_mul, hsum_eq, Real.norm_eq_abs, Real.norm_eq_abs]
  have heq : ((d : ℝ) * μ)⁻¹ ^ 3 * ((d : ℝ) * c₃) = (c₃ / μ ^ 3) * ((d : ℝ) ^ 2)⁻¹ := by
    field_simp [hd_pos.ne', hμ0]
  rw [heq, abs_mul, abs_div, abs_pow, abs_of_pos (leakyReLUSqMean_pos α),
    abs_of_pos (inv_pos.mpr (sq_pos_of_pos hd_pos))]

/-- Fourth moment bound: `E[Δ_d^4] = O(d^{-2})` as `d → ∞`. -/
lemma integral_leakyReLUNormDev_four_isBigO (α : ℝ) :
    (fun d : ℕ ↦ ∫ Z : Fin d → ℝ, (leakyReLUNormDev d α Z) ^ 4 ∂(stdGaussianVecMeasure d)) =O[atTop]
      (fun d : ℕ ↦ ((d : ℝ) ^ 2)⁻¹) := by
  let μ := leakyReLUSqMean α
  let Y : ℝ → ℝ := fun z ↦ (leakyReLU α z) ^ 2 - μ
  let c₄ : ℝ := ∫ z : ℝ, Y z ^ 4 ∂(gaussianReal 0 1)
  let c₂ : ℝ := ∫ z : ℝ, Y z ^ 2 ∂(gaussianReal 0 1)
  have hμ0 : μ ≠ 0 := (leakyReLUSqMean_pos α).ne'
  refine Asymptotics.isBigO_iff.mpr
    ⟨(|c₄| + 6 * |c₂| ^ 2) / μ ^ 4, eventually_atTop.mpr ⟨1, fun d hd ↦ ?_⟩⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have h1 : (fun Z : Fin d → ℝ ↦ (leakyReLUNormDev d α Z) ^ 4) =
      fun Z ↦ ((d : ℝ) * μ)⁻¹ ^ 4 * (∑ i : Fin d, Y (Z i)) ^ 4 := by
    ext Z
    simp [leakyReLUNormDev_apply, leakyReLUSqSum_apply, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, div_eq_inv_mul, mul_pow, μ, Y]
  rw [h1, integral_const_mul, integral_pow_centeredSum_eq]
  let S₁ : Finset (Fin d → ℕ) := Finset.univ.image (fun i ↦ Pi.single i 4)
  let S₂ : Finset (Fin d → ℕ) :=
    (Finset.univ.offDiag).image (fun ij ↦ Pi.single ij.1 2 + Pi.single ij.2 2)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    rintro k hk₁ hk₂
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk₁
    obtain ⟨⟨a, b⟩, hab, hEq⟩ := Finset.mem_image.mp hk₂
    have hab' : a ≠ b := (Finset.mem_offDiag.mp hab).2.2
    have hval := congrArg (fun f : Fin d → ℕ ↦ f a) hEq
    by_cases hai : a = i
    · subst hai; simp [hab'.symm] at hval
    · simp [hai, hab'.symm] at hval
  have hsub : S₁ ∪ S₂ ⊆ (Finset.univ : Finset (Fin d)).piAntidiag 4 := by
    intro k hk
    rcases Finset.mem_union.mp hk with hk | hk
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_piAntidiag.mpr ⟨by simp, fun j _ ↦ Finset.mem_univ j⟩
    · obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hk
      have hab' : a ≠ b := (Finset.mem_offDiag.mp hab).2.2
      exact Finset.mem_piAntidiag.mpr ⟨by simp [Finset.sum_add_distrib],
        fun j _ ↦ Finset.mem_univ j⟩
  have hzero_rest : ∀ k ∈ (Finset.univ : Finset (Fin d)).piAntidiag 4, k ∉ S₁ ∪ S₂ →
      (Nat.multinomial Finset.univ k : ℝ) *
        ∏ i : Fin d, ∫ z : ℝ, Y z ^ k i ∂(gaussianReal 0 1) = 0 := by
    intro k hk hnot
    have hsum : ∑ i : Fin d, k i = 4 := (Finset.mem_piAntidiag.mp hk).1
    have hex1 : ∃ i : Fin d, k i = 1 := by
      by_contra hno1
      push Not at hno1
      have hlt4 : ∀ i : Fin d, k i < 4 := by
        intro i
        by_contra hge4
        push Not at hge4
        have hi4 : k i = 4 := by
          have hle := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (k j)) (Finset.mem_univ i)
          omega
        have hzero : ∀ j ≠ i, k j = 0 := by
          intro j hji
          have hle := Finset.add_sum_erase (Finset.univ : Finset (Fin d)) k (Finset.mem_univ i)
          have hjmem : j ∈ (Finset.univ : Finset (Fin d)).erase i :=
            Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
          have hjle := Finset.single_le_sum (fun r _ ↦ Nat.zero_le (k r)) hjmem
          omega
        apply hnot
        refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩)
        ext j
        by_cases hji : j = i
        · subst hji; simp [hi4]
        · simp [hji, hzero j hji]
      have hne3 : ∀ i : Fin d, k i ≠ 3 := by
        intro i hi3
        have hsum_er : ∑ j ∈ (Finset.univ : Finset (Fin d)).erase i, k j = 1 := by
          have h := Finset.add_sum_erase (Finset.univ : Finset (Fin d)) k (Finset.mem_univ i)
          omega
        obtain ⟨j, hjmem, hj0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega :
          ∑ j ∈ (Finset.univ : Finset (Fin d)).erase i, k j ≠ 0)
        have hjle := Finset.single_le_sum (fun r _ ↦ Nat.zero_le (k r)) hjmem
        exact hno1 j (by omega)
      have hle2 : ∀ i : Fin d, k i ≤ 2 := fun i ↦ by
        have := hlt4 i; have := hne3 i; omega
      obtain ⟨a, _, ha0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ i : Fin d, k i ≠ 0)
      have ha2 : k a = 2 := by have := hle2 a; have := hno1 a; omega
      have hsum_er : ∑ j ∈ (Finset.univ : Finset (Fin d)).erase a, k j = 2 := by
        have h := Finset.add_sum_erase (Finset.univ : Finset (Fin d)) k (Finset.mem_univ a)
        omega
      obtain ⟨b, hbmem, hb0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega :
        ∑ j ∈ (Finset.univ : Finset (Fin d)).erase a, k j ≠ 0)
      have hab : a ≠ b := (Finset.mem_erase.mp hbmem).1.symm
      have hb2 : k b = 2 := by have := hle2 b; have := hno1 b; omega
      have hrest0 : ∀ j : Fin d, j ≠ a → j ≠ b → k j = 0 := by
        intro j hja hjb
        have hjmem : j ∈ ((Finset.univ : Finset (Fin d)).erase a).erase b :=
          Finset.mem_erase.mpr ⟨hjb, Finset.mem_erase.mpr ⟨hja, Finset.mem_univ j⟩⟩
        have hsum_er2 : ∑ r ∈ ((Finset.univ : Finset (Fin d)).erase a).erase b, k r = 0 := by
          have h := Finset.add_sum_erase ((Finset.univ : Finset (Fin d)).erase a) k hbmem
          omega
        have hjle := Finset.single_le_sum (fun r _ ↦ Nat.zero_le (k r)) hjmem
        omega
      apply hnot
      refine Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(a, b), Finset.mem_offDiag.mpr ⟨Finset.mem_univ a, Finset.mem_univ b,
          hab⟩, ?_⟩)
      ext j
      by_cases hja : j = a
      · subst hja; simp [ha2, hab]
      · by_cases hjb : j = b
        · subst hjb; simp [hb2, hja]
        · simp [hja, hjb, hrest0 j hja hjb]
    rw [prod_centered_zero_of_exists_one α k hex1, mul_zero]
  change ‖((d : ℝ) * μ)⁻¹ ^ 4 * ∑ k ∈ Finset.univ.piAntidiag 4,
    (Nat.multinomial Finset.univ k : ℝ) *
      ∏ i : Fin d, ∫ z : ℝ, Y z ^ k i ∂(gaussianReal 0 1)‖ ≤ _
  rw [← Finset.sum_subset hsub hzero_rest, Finset.sum_union hdisj]
  have hS₁_val : ∑ k ∈ S₁, (Nat.multinomial Finset.univ k : ℝ) *
      ∏ i : Fin d, ∫ z : ℝ, Y z ^ k i ∂(gaussianReal 0 1) = (d : ℝ) * c₄ := by
    rw [Finset.sum_image (fun i₁ _ i₂ _ h ↦ by
      by_contra hne; have hval := congrArg (fun f : Fin d → ℕ ↦ f i₁) h; simp [hne] at hval)]
    have hterm : ∀ i : Fin d,
        (Nat.multinomial Finset.univ (Pi.single i 4) : ℝ) *
          ∏ j : Fin d, ∫ z : ℝ, Y z ^ (Pi.single i 4 : Fin d → ℕ) j ∂(gaussianReal 0 1) = c₄ := by
      intro i
      rw [Nat.multinomial_single, Nat.cast_one, one_mul,
        Finset.prod_eq_single i (fun j _ hji ↦ by simp [hji])
          (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simp [c₄]
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hS₂_bound : ‖∑ k ∈ S₂, (Nat.multinomial Finset.univ k : ℝ) *
      ∏ i : Fin d, ∫ z : ℝ, Y z ^ k i ∂(gaussianReal 0 1)‖ ≤
      (d : ℝ) ^ 2 * (6 * |c₂| ^ 2) := by
    refine (norm_sum_le S₂ _).trans ?_
    have hle : ∀ k ∈ S₂,
        ‖(Nat.multinomial Finset.univ k : ℝ) *
          ∏ i : Fin d, ∫ z : ℝ, Y z ^ k i ∂(gaussianReal 0 1)‖ ≤ 6 * |c₂| ^ 2 := by
      intro k hk
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hk
      have hab' : a ≠ b := (Finset.mem_offDiag.mp hab).2.2
      have hmn_le : Nat.multinomial Finset.univ (Pi.single a 2 + Pi.single b 2) ≤ 6 := by
        have hsum_k : ∑ i : Fin d, (Pi.single a 2 + Pi.single b 2 : Fin d → ℕ) i = 4 := by
          simp [Finset.sum_add_distrib]
        have hmul := Nat.multinomial_spec (Finset.univ : Finset (Fin d)) (Pi.single a 2 +
          Pi.single b 2)
        rw [hsum_k] at hmul
        have hprod_k : (∏ i : Fin d, ((Pi.single a 2 + Pi.single b 2 : Fin d → ℕ) i)!) = 4 := by
          rw [Finset.prod_eq_mul a b hab' (fun r _ hr ↦ by simp [hr.1, hr.2])
            (fun ha ↦ absurd (Finset.mem_univ a) ha) (fun hb ↦ absurd (Finset.mem_univ b) hb)]
          simp [hab', hab'.symm]
        rw [hprod_k] at hmul
        norm_num [Nat.factorial] at hmul
        omega
      have hprod_val : (∏ i : Fin d,
          ∫ z : ℝ, Y z ^ (Pi.single a 2 + Pi.single b 2 : Fin d → ℕ) i ∂(gaussianReal 0 1)) =
          c₂ ^ 2 := by
        rw [Finset.prod_eq_mul a b hab' (fun r _ hr ↦ by simp [hr.1, hr.2])
          (fun ha ↦ absurd (Finset.mem_univ a) ha) (fun hb ↦ absurd (Finset.mem_univ b) hb)]
        simp [hab', hab'.symm, c₂, sq]
      rw [hprod_val, Real.norm_eq_abs, abs_mul, Nat.abs_cast, abs_pow]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn_le) (sq_nonneg _)
    refine (Finset.sum_le_sum hle).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (S₂.card : ℝ) ≤ (d : ℝ) ^ 2 := by
      have h1 : S₂.card ≤ (Finset.univ : Finset (Fin d)).offDiag.card := Finset.card_image_le
      have h2 : (Finset.univ : Finset (Fin d)).offDiag.card ≤ d * d := by
        rw [Finset.offDiag_card, Finset.card_fin]
        exact Nat.sub_le _ _
      exact_mod_cast (h1.trans h2).trans_eq (sq d).symm
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  rw [hS₁_val]
  have hnorm_sum : ‖(d : ℝ) * c₄ + ∑ k ∈ S₂, (Nat.multinomial Finset.univ k : ℝ) *
      ∏ i : Fin d, ∫ z : ℝ, Y z ^ k i ∂(gaussianReal 0 1)‖ ≤
      (d : ℝ) ^ 2 * (|c₄| + 6 * |c₂| ^ 2) := by
    have hd_le_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
      have h : (d : ℝ) * 1 ≤ (d : ℝ) * (d : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hd) hd_pos.le
      simpa [sq] using h
    calc ‖(d : ℝ) * c₄ + ∑ k ∈ S₂, (Nat.multinomial Finset.univ k : ℝ) *
          ∏ i : Fin d, ∫ z : ℝ, Y z ^ k i ∂(gaussianReal 0 1)‖
        ≤ ‖(d : ℝ) * c₄‖ + ‖∑ k ∈ S₂, (Nat.multinomial Finset.univ k : ℝ) *
            ∏ i : Fin d, ∫ z : ℝ, Y z ^ k i ∂(gaussianReal 0 1)‖ := norm_add_le _ _
      _ ≤ (d : ℝ) * |c₄| + (d : ℝ) ^ 2 * (6 * |c₂| ^ 2) := by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos hd_pos]
          gcongr
      _ ≤ (d : ℝ) ^ 2 * |c₄| + (d : ℝ) ^ 2 * (6 * |c₂| ^ 2) := by gcongr
      _ = (d : ℝ) ^ 2 * (|c₄| + 6 * |c₂| ^ 2) := by ring
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_inv, abs_mul, abs_of_pos hd_pos,
    abs_of_pos (leakyReLUSqMean_pos α), ← Real.norm_eq_abs]
  calc ((d : ℝ) * μ)⁻¹ ^ 4 * ‖(d : ℝ) * c₄ + ∑ k ∈ S₂, (Nat.multinomial Finset.univ k : ℝ) *
        ∏ i : Fin d, ∫ z : ℝ, Y z ^ k i ∂(gaussianReal 0 1)‖
      ≤ ((d : ℝ) * μ)⁻¹ ^ 4 * ((d : ℝ) ^ 2 * (|c₄| + 6 * |c₂| ^ 2)) :=
        mul_le_mul_of_nonneg_left hnorm_sum (by positivity)
    _ = ((|c₄| + 6 * |c₂| ^ 2) / μ ^ 4) * ((d : ℝ) ^ 2)⁻¹ := by
        field_simp [hd_pos.ne', hμ0]
    _ = ((|c₄| + 6 * |c₂| ^ 2) / μ ^ 4) * ‖((d : ℝ) ^ 2)⁻¹‖ := by
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hd_pos))]

/-- Moment asymptotics for `Δ_d(Z)` (supporting `\label{AsymptoticExpansion}`,
`main.tex:409-423`): for `α ≠ 0`:
(1) `∀ d ≥ 1, ∫ Z, Δ_d Z ∂P = 0`,
(2) `∀ d ≥ 1, ∫ Z, (Δ_d Z)^2 ∂P = τ_α^2 / (d * μ_α^2) = asymptoticConst α / d`,
(3) `(fun d : ℕ ↦ ∫ Z, (Δ_d Z)^3 ∂P) =O[atTop] (fun d : ℕ ↦ ((d : ℝ) ^ 2)⁻¹)`,
(4) `(fun d : ℕ ↦ ∫ Z, (Δ_d Z)^4 ∂P) =O[atTop] (fun d : ℕ ↦ ((d : ℝ) ^ 2)⁻¹)`. -/
theorem chiSqDiff_moment_asymptotics {α : ℝ} (hα : α ≠ 0) :
    (∀ d : ℕ, 1 ≤ d → ∫ Z : Fin d → ℝ, leakyReLUNormDev d α Z ∂(stdGaussianVecMeasure d) = 0) ∧
    (∀ d : ℕ, 1 ≤ d → ∫ Z : Fin d → ℝ, (leakyReLUNormDev d α Z) ^ 2 ∂(stdGaussianVecMeasure d) =
      leakyReLUSqVar α / ((d : ℝ) * (leakyReLUSqMean α) ^ 2)) ∧
    ((fun d : ℕ ↦ ∫ Z : Fin d →
      ℝ, (leakyReLUNormDev d α Z) ^ 3 ∂(stdGaussianVecMeasure d)) =O[atTop]
      (fun d : ℕ ↦ ((d : ℝ) ^ 2)⁻¹)) ∧
    ((fun d : ℕ ↦ ∫ Z : Fin d →
      ℝ, (leakyReLUNormDev d α Z) ^ 4 ∂(stdGaussianVecMeasure d)) =O[atTop]
      (fun d : ℕ ↦ ((d : ℝ) ^ 2)⁻¹)) := by
  refine ⟨fun d _ ↦ integral_leakyReLUNormDev_one d α, fun d hd ↦ ?_,
    integral_leakyReLUNormDev_three_isBigO α, integral_leakyReLUNormDev_four_isBigO α⟩
  have hα_pos : 0 < α ^ 2 := sq_pos_of_ne_zero hα
  have hmean_pos : 0 < leakyReLUSqMean α := by rw [leakyReLUSqMean_def]; linarith
  rw [integral_leakyReLUNormDev_two hd α, ← leakyReLUSqVar_div_sq_mean, div_div, mul_comm]

end Papers.arxiv_2602_10949
end
