module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Li, Qihang Wang, "Convergence of cyclic
   steepest descent for quadratics with two distinct eigenvalues", arXiv:2610.15335 (v2),
   https://arxiv.org/abs/2610.15335. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.ConvergenceRate
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2610_15335.SpectralBlocks

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Sharp Fixed-Cycle Phase Asymptotics and Non-Q-Superlinearity for Two-Spectrum CSD

Formalization under standard Lean axioms of the sharp fixed-cycle phase asymptotics, exact
doubly exponential per-update exponent, failure of Q-superlinear convergence, attainment and
unimprovability of the critical doubly exponential rate, per-update optimality of cycle length
`m = 2`, and four-dimensional non-diagonal multiplicity-$(2, 2)$ benchmark verification for cyclic
steepest descent (CSD) on strictly convex quadratics with two distinct eigenvalues.

## Main declarations

- **Cycle maximum-block logarithm and radial multiplier**: `csdMaxBlockLog`, `csdMaxBlockLog_def`,
  `csdMaxBlockLog_zero`, `csdRadialFactor`, `csdRadialFactor_def`, `abs_log_blockRatio_pos`,
  `abs_log_csdCycleRatio_pos`, `csdCycleRatio_ne_one`, `csdRadialFactor_bounds`,
  `abs_log_csdRadialFactor_le`, `log_max_proj_csdGrad_cycle_offset`, `csdMaxBlockLog_eq_sum`.
- **Phase-dependent logarithmic decay and doubly exponential exponent**:
  `tendsto_phase_neg_log_csdGrad_div`, `tendsto_phase_neg_log_csdGrad_div_zero`,
  `tendsto_phase_neg_log_csdGrad_div_of_pos`, `tendsto_phase_neg_log_csdError_div`,
  `tendsto_phase_neg_log_csdError_div_zero`, `tendsto_phase_neg_log_csdError_div_of_pos`,
  `eventually_neg_log_csdGrad_pos`, `eventually_neg_log_csdError_pos`,
  `eventually_norm_csdError_lt_one`, `tendsto_log_neg_log_csdGrad_div`,
  `tendsto_log_neg_log_csdError_div`.
- **Subsequence error-ratio limit, failure of Q-superlinear convergence, and packaged theorem**:
  `norm_csdError_cycle_two_div_one_sq`, `tendsto_csdCycleRatio_even_or_odd`,
  `tendsto_csdError_ratio_subseq`, `exists_parity_tendsto_csdError_ratio`,
  `not_tendsto_csdError_ratio_zero`, `not_convergesQSuperlinearlyTo_csdError`,
  `not_convergesQSuperlinearlyTo_cyclicSteepestDescent`, `prop_sharp_phase_decay`,
  `prop_sharp_phase_decay_of_eigenvalues`.
- **Attainment and unimprovability of the critical doubly exponential exponent**:
  `eventually_norm_csdGrad_cycle_le_doublyExp`, `eventually_norm_csdError_le_doublyExp`,
  `eventually_doublyExp_lt_norm_csdError`, `eventually_doublyExp_lt_norm_csdGrad_cycle`.
- **Per-update optimality of cycle length `m = 2`**: `csdPerUpdateExponent`,
  `csdPerUpdateExponent_def`, `strictAntiOn_csdPerUpdateExponent`,
  `csdPerUpdateExponent_three_lt_two`, `csdPerUpdateExponent_lt_two_of_ge_three`.
- **Four-dimensional multiplicity-$(2, 2)$ benchmark verification**: `bench4SharpInit`,
  `norm_bench4ProjLow_grad_sharpInit`, `norm_bench4ProjHigh_grad_sharpInit`,
  `blockRatio_bench4_sharpInit`, `bench4_sharp_phase_asymptotics`.

## Source correspondence

Anchored to `arXiv:2610.15335v2`, Section 4 (`sharp-rates.tex`):
- Eqs. (16)–(17): `csdMaxBlockLog`, `csdRadialFactor`, `csdRadialFactor_bounds`,
  `log_max_proj_csdGrad_cycle_offset`, and `csdMaxBlockLog_eq_sum`.
- Proposition 4.1 (Eqs. (14)–(15)): `tendsto_phase_neg_log_csdError_div`,
  `tendsto_log_neg_log_csdError_div`, `exists_parity_tendsto_csdError_ratio`,
  `not_tendsto_csdError_ratio_zero`, `not_convergesQSuperlinearlyTo_csdError`,
  `not_convergesQSuperlinearlyTo_cyclicSteepestDescent`, `prop_sharp_phase_decay`, and
  `prop_sharp_phase_decay_of_eigenvalues`.
- Remark 4.2: `eventually_norm_csdGrad_cycle_le_doublyExp`,
  `eventually_norm_csdError_le_doublyExp`, `eventually_doublyExp_lt_norm_csdError`, and
  `eventually_doublyExp_lt_norm_csdGrad_cycle`.
- Remark 4.3 (`sharp-rates.tex` lines 105–112): `csdPerUpdateExponent`,
  `strictAntiOn_csdPerUpdateExponent`, `csdPerUpdateExponent_three_lt_two`, and
  `csdPerUpdateExponent_lt_two_of_ge_three`.
-/

@[expose] public section

namespace Papers.arxiv_2610_15335

open Filter Optimization Set
open scoped Topology

section ElementaryLimitHelpers

private theorem tendsto_inv_natCast_atTop_zero :
    Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

private theorem tendsto_pow_inv_atTop_zero {ν : ℝ} (hν : 1 < ν) :
    Tendsto (fun ℓ : ℕ ↦ (ν ^ ℓ)⁻¹) atTop (𝓝 0) := by
  have hν_pos : 0 < ν := lt_trans zero_lt_one hν
  rw [show (fun ℓ : ℕ ↦ (ν ^ ℓ)⁻¹) = fun ℓ : ℕ ↦ (ν⁻¹) ^ ℓ from funext fun ℓ ↦ (inv_pow ν ℓ).symm]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hν_pos.le) (inv_lt_one_of_one_lt₀ hν)

private theorem quadratic_binomial_lower_bound {δ : ℝ} (hδ : 0 ≤ δ) (ℓ : ℕ) :
    1 + (ℓ : ℝ) * δ + (ℓ : ℝ) * ((ℓ : ℝ) - 1) / 2 * δ ^ 2 ≤ (1 + δ) ^ ℓ := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
      have hℓ_mul : 0 ≤ (ℓ : ℝ) * ((ℓ : ℝ) - 1) := by
        rcases Nat.eq_zero_or_pos ℓ with rfl | hpos
        · simp
        · exact mul_nonneg (Nat.cast_nonneg ℓ) (sub_nonneg.mpr (Nat.one_le_cast.mpr hpos))
      have hcube : 0 ≤ (ℓ : ℝ) * ((ℓ : ℝ) - 1) / 2 * δ ^ 3 :=
        mul_nonneg (div_nonneg hℓ_mul (by norm_num)) (pow_nonneg hδ 3)
      have hmul : (1 + (ℓ : ℝ) * δ + (ℓ : ℝ) * ((ℓ : ℝ) - 1) / 2 * δ ^ 2) * (1 + δ) ≤
          (1 + δ) ^ (ℓ + 1) := by rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih (by linarith)
      push_cast; linarith

private theorem tendsto_natCast_div_pow_atTop_zero {ν : ℝ} (hν : 1 < ν) :
    Tendsto (fun ℓ : ℕ ↦ (ℓ : ℝ) / ν ^ ℓ) atTop (𝓝 0) := by
  set δ := ν - 1
  have hδ : 0 < δ := sub_pos.mpr hν
  have hν_pos : 0 < ν := lt_trans zero_lt_one hν
  have hinv : Tendsto (fun ℓ : ℕ ↦ (4 / δ ^ 2) * ((ℓ : ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa using tendsto_inv_natCast_atTop_zero.const_mul (4 / δ ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
    (Eventually.of_forall fun ℓ ↦ div_nonneg (Nat.cast_nonneg ℓ) (pow_nonneg hν_pos.le ℓ)) ?_
  filter_upwards [eventually_ge_atTop 2] with ℓ hℓ
  have hℓ_cast : (2 : ℝ) ≤ (ℓ : ℝ) := Nat.ofNat_le_cast.mpr hℓ
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by linarith
  have hquad : (ℓ : ℝ) ^ 2 / 4 * δ ^ 2 ≤ ν ^ ℓ := by
    have h1 := quadratic_binomial_lower_bound hδ.le ℓ
    rw [show 1 + δ = ν from add_sub_cancel 1 ν] at h1
    have h2 : (ℓ : ℝ) ^ 2 / 4 * δ ^ 2 ≤ (ℓ : ℝ) * ((ℓ : ℝ) - 1) / 2 * δ ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg δ)
    exact le_trans h2 (le_trans (by linarith [mul_nonneg hℓ_pos.le hδ.le]) h1)
  rw [div_le_iff₀ (pow_pos hν_pos ℓ)]
  calc (ℓ : ℝ) = (4 / δ ^ 2) * (ℓ : ℝ)⁻¹ * ((ℓ : ℝ) ^ 2 / 4 * δ ^ 2) := by
          field_simp [hδ.ne', hℓ_pos.ne']
    _ ≤ (4 / δ ^ 2) * (ℓ : ℝ)⁻¹ * ν ^ ℓ := mul_le_mul_of_nonneg_left hquad
          (mul_nonneg (div_nonneg (by norm_num) (sq_nonneg δ)) (inv_nonneg.mpr hℓ_pos.le))

private theorem tendsto_div_of_abs_sub_le {f g w : ℕ → ℝ} {M L : ℝ}
    (hdiff : ∀ n, |f n - g n| ≤ M) (hw_pos : ∀ n, 0 < w n)
    (hw_inv : Tendsto (fun n ↦ (w n)⁻¹) atTop (𝓝 0))
    (hf : Tendsto (fun n ↦ f n / w n) atTop (𝓝 L)) :
    Tendsto (fun n ↦ g n / w n) atTop (𝓝 L) := by
  have hrem : Tendsto (fun n ↦ (g n - f n) / w n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) (by simpa using hw_inv.const_mul (max M 0))
    rw [Real.norm_eq_abs, abs_div, abs_sub_comm, abs_of_pos (hw_pos n), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right ((hdiff n).trans (le_max_left M 0))
      (inv_nonneg.mpr (hw_pos n).le)
  have hsum : Tendsto (fun n ↦ f n / w n + (g n - f n) / w n) atTop (𝓝 (L + 0)) := hf.add hrem
  rw [add_zero] at hsum
  exact hsum.congr fun n ↦ by rw [← add_div, add_sub_cancel]

end ElementaryLimitHelpers

section RadialIdentityAndSum

/-! ### Cycle maximum-block logarithm and radial multiplier -/

section Definitions

variable {ι : Type*} [Fintype ι]

/-- Logarithm `D_ℓ = log (max ‖P g_{mℓ}‖ ‖Q g_{mℓ}‖)` of the larger spectral-block norm at cycle
boundary `ℓ` along cyclic steepest descent. -/
noncomputable def csdMaxBlockLog (P Q A : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (m : ℕ)
    (x₀ : EuclideanSpace ℝ ι) (ℓ : ℕ) : ℝ :=
  Real.log (max ‖euclideanLin P (csdGrad A c m x₀ (m * ℓ))‖
    ‖euclideanLin Q (csdGrad A c m x₀ (m * ℓ))‖)

theorem csdMaxBlockLog_def (P Q A : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (m : ℕ)
    (x₀ : EuclideanSpace ℝ ι) (ℓ : ℕ) :
    csdMaxBlockLog P Q A c m x₀ ℓ =
      Real.log (max ‖euclideanLin P (csdGrad A c m x₀ (m * ℓ))‖
        ‖euclideanLin Q (csdGrad A c m x₀ (m * ℓ))‖) := rfl

@[simp, grind =] theorem csdMaxBlockLog_zero (P Q A : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι)
    (m : ℕ) (x₀ : EuclideanSpace ℝ ι) :
    csdMaxBlockLog P Q A c m x₀ 0 =
      Real.log (max ‖euclideanLin P (quadGrad A c x₀)‖ ‖euclideanLin Q (quadGrad A c x₀)‖) := by
  simp [csdMaxBlockLog_def]

/-- Cycle-`ℓ` dominant-block radial multiplier `t_ℓ` along cyclic steepest descent:
`(b - a) / (a + b * exp (-2 |log r_ℓ|))` when `1 < r_ℓ` and
`(b - a) / (b + a * exp (-2 |log r_ℓ|))` otherwise. -/
noncomputable def csdRadialFactor (P Q : Matrix ι ι ℝ) (a b : ℝ) (A : Matrix ι ι ℝ)
    (c : EuclideanSpace ℝ ι) (m : ℕ) (x₀ : EuclideanSpace ℝ ι) (ℓ : ℕ) : ℝ :=
  let r := csdCycleRatio P Q A c m x₀ ℓ
  let s := |Real.log r|
  if 1 < r then (b - a) / (a + b * Real.exp (-2 * s))
  else (b - a) / (b + a * Real.exp (-2 * s))

theorem csdRadialFactor_def (P Q : Matrix ι ι ℝ) (a b : ℝ) (A : Matrix ι ι ℝ)
    (c : EuclideanSpace ℝ ι) (m : ℕ) (x₀ : EuclideanSpace ℝ ι) (ℓ : ℕ) :
    csdRadialFactor P Q a b A c m x₀ ℓ =
      let r := csdCycleRatio P Q A c m x₀ ℓ
      let s := |Real.log r|
      if 1 < r then (b - a) / (a + b * Real.exp (-2 * s))
      else (b - a) / (b + a * Real.exp (-2 * s)) := rfl

/-- Strict positivity `0 < |log (blockRatio P Q g)|` whenever both spectral blocks of `g` are
nonzero and `blockRatio P Q g ≠ 1`. -/
theorem abs_log_blockRatio_pos {P Q : Matrix ι ι ℝ} {g : EuclideanSpace ℝ ι}
    (hu : euclideanLin P g ≠ 0) (hv : euclideanLin Q g ≠ 0) (hr : blockRatio P Q g ≠ 1) :
    0 < |Real.log (blockRatio P Q g)| :=
  abs_pos.mpr fun hlog ↦
    hr (Real.log_injOn_pos (blockRatio_pos hu hv) zero_lt_one (by rw [hlog, Real.log_one]))

end Definitions

section Identities

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A P Q : Matrix ι ι ℝ} {a b : ℝ} {c : EuclideanSpace ℝ ι} {m : ℕ}
  {x₀ : EuclideanSpace ℝ ι}

/-- Strict positivity `0 < |log r_ℓ|` at every cycle boundary when `1 ≤ m`, both initial spectral
blocks are nonzero, and `blockRatio P Q (quadGrad A c x₀) ≠ 1`. -/
theorem abs_log_csdCycleRatio_pos (h : IsTwoSpectrumDecomp A P Q a b) (hm : 1 ≤ m)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (hr0 : blockRatio P Q (quadGrad A c x₀) ≠ 1) (ℓ : ℕ) :
    0 < |Real.log (csdCycleRatio P Q A c m x₀ ℓ)| := by
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  rw [abs_log_csdCycleRatio_eq_pow h hm_pos hu0 hv0 ℓ, csdCycleRatio_zero]
  exact mul_pos (pow_pos (by linarith) ℓ) (abs_log_blockRatio_pos hu0 hv0 hr0)

/-- Persistence of `csdCycleRatio P Q A c m x₀ ℓ ≠ 1` across all cycles when `1 ≤ m`, both initial
spectral blocks are nonzero, and `blockRatio P Q (quadGrad A c x₀) ≠ 1`. -/
theorem csdCycleRatio_ne_one (h : IsTwoSpectrumDecomp A P Q a b) (hm : 1 ≤ m)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (hr0 : blockRatio P Q (quadGrad A c x₀) ≠ 1) (ℓ : ℕ) :
    csdCycleRatio P Q A c m x₀ ℓ ≠ 1 := fun h1 ↦ by
  have hpos := abs_log_csdCycleRatio_pos h hm hu0 hv0 hr0 ℓ
  rw [h1, Real.log_one, abs_zero] at hpos; exact lt_irrefl 0 hpos

/-- Uniform positive sandwich `(b - a) / (a + b) ≤ t_ℓ ≤ (b - a) / a` for the radial factor
`csdRadialFactor P Q a b A c m x₀ ℓ`. -/
theorem csdRadialFactor_bounds (h : IsTwoSpectrumDecomp A P Q a b)
    (c : EuclideanSpace ℝ ι) (m : ℕ) (x₀ : EuclideanSpace ℝ ι) (ℓ : ℕ) :
    0 < csdRadialFactor P Q a b A c m x₀ ℓ ∧
      (b - a) / (a + b) ≤ csdRadialFactor P Q a b A c m x₀ ℓ ∧
      csdRadialFactor P Q a b A c m x₀ ℓ ≤ (b - a) / a := by
  rw [csdRadialFactor_def]; dsimp only
  set r := csdCycleRatio P Q A c m x₀ ℓ
  set s := |Real.log r|
  have hexp_pos : 0 < Real.exp (-2 * s) := Real.exp_pos _
  have hexp_le : Real.exp (-2 * s) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [abs_nonneg (Real.log r)])
  have ha := h.ha_pos; have hb := h.hb_pos; have hba := h.hba_pos
  split_ifs with hr
  · have hden_gt : a < a + b * Real.exp (-2 * s) := by linarith [mul_pos hb hexp_pos]
    have hden_pos : 0 < a + b * Real.exp (-2 * s) := lt_trans ha hden_gt
    exact ⟨div_pos hba hden_pos, div_le_div_of_nonneg_left hba.le hden_pos (by nlinarith),
      div_le_div_of_nonneg_left hba.le ha hden_gt.le⟩
  · have hden_gt : a < b + a * Real.exp (-2 * s) := by linarith [mul_pos ha hexp_pos, h.hab]
    have hden_pos : 0 < b + a * Real.exp (-2 * s) := lt_trans ha hden_gt
    exact ⟨div_pos hba hden_pos, div_le_div_of_nonneg_left hba.le hden_pos (by nlinarith),
      div_le_div_of_nonneg_left hba.le ha hden_gt.le⟩

/-- Uniform bound on `|log (csdRadialFactor P Q a b A c m x₀ ℓ)|` across all cycles `ℓ`. -/
theorem abs_log_csdRadialFactor_le (h : IsTwoSpectrumDecomp A P Q a b)
    (c : EuclideanSpace ℝ ι) (m : ℕ) (x₀ : EuclideanSpace ℝ ι) (ℓ : ℕ) :
    |Real.log (csdRadialFactor P Q a b A c m x₀ ℓ)| ≤
      max |Real.log ((b - a) / (a + b))| |Real.log ((b - a) / a)| := by
  obtain ⟨ht_pos, ht_low, ht_high⟩ := csdRadialFactor_bounds h c m x₀ ℓ
  rw [abs_le]
  exact ⟨le_trans (le_trans (neg_le_neg (le_max_left _ _)) (neg_abs_le _))
      (Real.log_le_log (div_pos h.hba_pos (add_pos h.ha_pos h.hb_pos)) ht_low),
    le_trans (Real.log_le_log ht_pos ht_high) (le_trans (le_abs_self _) (le_max_right _ _))⟩

private theorem norm_proj_csdGrad_cycle_offset (h : IsTwoSpectrumDecomp A P Q a b) (hm : 0 < m)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    {ℓ i : ℕ} (him : i ≤ m) :
    let r := csdCycleRatio P Q A c m x₀ ℓ
    let qP := (b - a) / (a * r ^ 2 + b)
    ‖euclideanLin P (csdGrad A c m x₀ (m * ℓ + i))‖ =
        qP ^ i * ‖euclideanLin P (csdGrad A c m x₀ (m * ℓ))‖ ∧
      ‖euclideanLin Q (csdGrad A c m x₀ (m * ℓ + i))‖ =
        (qP * r ^ 2) ^ i * ‖euclideanLin Q (csdGrad A c m x₀ (m * ℓ))‖ := by
  intro r qP
  have hu := csdGrad_proj_P_ne_zero h hm hu0 hv0 (m * ℓ)
  have hv := csdGrad_proj_Q_ne_zero h hm hu0 hv0 (m * ℓ)
  have hqP_pos : 0 < qP :=
    div_pos h.hba_pos (add_pos_of_nonneg_of_pos (mul_nonneg h.ha_pos.le (sq_nonneg r)) h.hb_pos)
  have hmP_eq : (csdCycleRayleigh P Q a b A c m x₀ ℓ - a) /
      csdCycleRayleigh P Q a b A c m x₀ ℓ = qP := blockRayleigh_sub_low_div h.ha_pos h.hab hv
  have hmQ_eq : (b - csdCycleRayleigh P Q a b A c m x₀ ℓ) /
      csdCycleRayleigh P Q a b A c m x₀ ℓ = qP * r ^ 2 := by
    rw [csdCycleRayleigh_def, high_sub_blockRayleigh_div h.ha_pos h.hab hv, ← csdCycleRatio_def]
    ring
  refine ⟨?_, ?_⟩
  · rw [csdGrad_proj_P_cycle_offset h hm him hu hv, hmP_eq, norm_smul,
      Real.norm_of_nonneg (pow_nonneg hqP_pos.le i)]
  · rw [csdGrad_proj_Q_cycle_offset h hm him hu hv, hmQ_eq, norm_smul, norm_mul, norm_pow,
      norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (pow_nonneg (mul_nonneg hqP_pos.le (sq_nonneg r)) i)]

/-- Exact intra-cycle maximum-block logarithmic identity: for every cycle `ℓ` and offset
`1 ≤ i ≤ m`, `log (max ‖P g_{mℓ + i}‖ ‖Q g_{mℓ + i}‖) = D_ℓ - |log r_ℓ| + i * log t_ℓ`. -/
theorem log_max_proj_csdGrad_cycle_offset (h : IsTwoSpectrumDecomp A P Q a b)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    {ℓ i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) :
    Real.log (max ‖euclideanLin P (csdGrad A c m x₀ (m * ℓ + i))‖
        ‖euclideanLin Q (csdGrad A c m x₀ (m * ℓ + i))‖) =
      csdMaxBlockLog P Q A c m x₀ ℓ - |Real.log (csdCycleRatio P Q A c m x₀ ℓ)| +
        (i : ℝ) * Real.log (csdRadialFactor P Q a b A c m x₀ ℓ) := by
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one (le_trans hi1 him)
  obtain ⟨hnormP, hnormQ⟩ := norm_proj_csdGrad_cycle_offset h hm_pos hu0 hv0 (ℓ := ℓ) him
  set U := ‖euclideanLin P (csdGrad A c m x₀ (m * ℓ))‖
  set V := ‖euclideanLin Q (csdGrad A c m x₀ (m * ℓ))‖
  have hu_pos : 0 < U := norm_pos_iff.mpr (csdGrad_proj_P_ne_zero h hm_pos hu0 hv0 (m * ℓ))
  have hv_pos : 0 < V := norm_pos_iff.mpr (csdGrad_proj_Q_ne_zero h hm_pos hu0 hv0 (m * ℓ))
  set r := csdCycleRatio P Q A c m x₀ ℓ
  have hr_def : r = U / V := rfl
  have hr_pos : 0 < r := div_pos hu_pos hv_pos
  set s := |Real.log r| with hs_def
  set qP := (b - a) / (a * r ^ 2 + b)
  set t := csdRadialFactor P Q a b A c m x₀ ℓ
  have ht_pos : 0 < t := (csdRadialFactor_bounds h c m x₀ ℓ).1
  have hi_real : (1 : ℝ) ≤ (i : ℝ) := Nat.one_le_cast.mpr hi1
  have hexp_cmp : Real.exp (-2 * (i : ℝ) * s) ≤ Real.exp (-s) :=
    Real.exp_le_exp.mpr (by nlinarith [abs_nonneg (Real.log r)])
  have hexp_pow : (Real.exp (-2 * s)) ^ i = Real.exp (-2 * (i : ℝ) * s) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hexp_cancel : Real.exp (2 * s) * Real.exp (-2 * s) = 1 := by
    rw [← Real.exp_add, show 2 * s + -2 * s = 0 by ring, Real.exp_zero]
  rw [hnormP, hnormQ]
  by_cases hr1 : 1 < r
  · have hr_exp : r = Real.exp s := by
      rw [hs_def, abs_of_pos (Real.log_pos hr1), Real.exp_log hr_pos]
    have hr2 : r ^ 2 = Real.exp (2 * s) := by rw [hr_exp, ← Real.exp_nat_mul]; push_cast; rfl
    have hV_eq : V = Real.exp (-s) * U := by
      have hU_eq : U = Real.exp s * V := by rw [← hr_exp, hr_def, div_mul_cancel₀ _ hv_pos.ne']
      rw [hU_eq, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have hD : csdMaxBlockLog P Q A c m x₀ ℓ = Real.log U := by
      rw [csdMaxBlockLog_def, max_eq_left ((one_le_div hv_pos).mp hr1.le)]
    have ht_eq : t = (b - a) / (a + b * Real.exp (-2 * s)) := by
      change (if 1 < r then (b - a) / (a + b * Real.exp (-2 * s))
        else (b - a) / (b + a * Real.exp (-2 * s))) = _; simp only [hr1, ↓reduceIte]
    have hqQ_eq : qP * r ^ 2 = t := by
      have hden1 : a * Real.exp (2 * s) + b ≠ 0 :=
        (add_pos (mul_pos h.ha_pos (Real.exp_pos _)) h.hb_pos).ne'
      have hden2 : a + b * Real.exp (-2 * s) ≠ 0 :=
        (add_pos h.ha_pos (mul_pos h.hb_pos (Real.exp_pos _))).ne'
      change (b - a) / (a * r ^ 2 + b) * r ^ 2 = _
      rw [hr2, ht_eq, div_mul_eq_mul_div, div_eq_div_iff hden1 hden2]
      calc (b - a) * Real.exp (2 * s) * (a + b * Real.exp (-2 * s))
          = (b - a) * (a * Real.exp (2 * s) + b * (Real.exp (2 * s) * Real.exp (-2 * s))) := by ring
        _ = (b - a) * (a * Real.exp (2 * s) + b) := by rw [hexp_cancel, mul_one]
    have hqP_eq : qP = t * Real.exp (-2 * s) := by
      rw [← hqQ_eq, hr2, mul_assoc, hexp_cancel, mul_one]
    have hP_val : qP ^ i * U = t ^ i * Real.exp (-2 * (i : ℝ) * s) * U := by
      rw [hqP_eq, mul_pow, hexp_pow]
    have hQ_val : (qP * r ^ 2) ^ i * V = t ^ i * Real.exp (-s) * U := by
      rw [hqQ_eq, hV_eq, ← mul_assoc]
    have hPQ_le : qP ^ i * U ≤ (qP * r ^ 2) ^ i * V := by
      rw [hP_val, hQ_val]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp_cmp (pow_nonneg ht_pos.le i)) hu_pos.le
    rw [max_eq_right hPQ_le, hQ_val, hD,
      Real.log_mul (mul_pos (pow_pos ht_pos i) (Real.exp_pos _)).ne' hu_pos.ne',
      Real.log_mul (pow_pos ht_pos i).ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]; ring
  · have hr_le : r ≤ 1 := not_lt.mp hr1
    have hr_exp : r = Real.exp (-s) := by
      rw [hs_def, abs_of_nonpos (Real.log_nonpos hr_pos.le hr_le), neg_neg, Real.exp_log hr_pos]
    have hr2 : r ^ 2 = Real.exp (-2 * s) := by rw [hr_exp, ← Real.exp_nat_mul]; congr 1; ring
    have hU_eq : U = Real.exp (-s) * V := by rw [← hr_exp, hr_def, div_mul_cancel₀ _ hv_pos.ne']
    have hD : csdMaxBlockLog P Q A c m x₀ ℓ = Real.log V := by
      rw [csdMaxBlockLog_def, max_eq_right ((div_le_one hv_pos).mp hr_le)]
    have ht_eq : t = (b - a) / (b + a * Real.exp (-2 * s)) := by
      change (if 1 < r then (b - a) / (a + b * Real.exp (-2 * s))
        else (b - a) / (b + a * Real.exp (-2 * s))) = _; simp only [hr1, ↓reduceIte]
    have hqP_eq : qP = t := by
      change (b - a) / (a * r ^ 2 + b) = _; rw [hr2, ht_eq, add_comm]
    have hP_val : qP ^ i * U = t ^ i * Real.exp (-s) * V := by rw [hqP_eq, hU_eq, ← mul_assoc]
    have hQ_val : (qP * r ^ 2) ^ i * V = t ^ i * Real.exp (-2 * (i : ℝ) * s) * V := by
      rw [hqP_eq, hr2, mul_pow, hexp_pow]
    have hQP_le : (qP * r ^ 2) ^ i * V ≤ qP ^ i * U := by
      rw [hP_val, hQ_val]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp_cmp (pow_nonneg ht_pos.le i)) hv_pos.le
    rw [max_eq_left hQP_le, hP_val, hD,
      Real.log_mul (mul_pos (pow_pos ht_pos i) (Real.exp_pos _)).ne' hv_pos.ne',
      Real.log_mul (pow_pos ht_pos i).ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]; ring

/-- Cumulative cycle-boundary identity for `D_ℓ = csdMaxBlockLog` when `2 ≤ m`:
`D_ℓ = D_0 - s * ((ν ^ ℓ - 1) / (ν - 1)) + m * ∑ j < ℓ, log t_j` with `ν = 2m - 1`. -/
theorem csdMaxBlockLog_eq_sum (h : IsTwoSpectrumDecomp A P Q a b) (hm : 2 ≤ m)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (ℓ : ℕ) :
    csdMaxBlockLog P Q A c m x₀ ℓ =
      csdMaxBlockLog P Q A c m x₀ 0 -
        |Real.log (blockRatio P Q (quadGrad A c x₀))| *
          (((2 * (m : ℝ) - 1) ^ ℓ - 1) / ((2 * (m : ℝ) - 1) - 1)) +
        (m : ℝ) * ∑ j ∈ Finset.range ℓ, Real.log (csdRadialFactor P Q a b A c m x₀ j) := by
  set s := |Real.log (blockRatio P Q (quadGrad A c x₀))|
  set ν := 2 * (m : ℝ) - 1
  have hm1 : 1 ≤ m := le_trans (by norm_num) hm
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one hm1
  have hν_sub : ν - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
    change 2 * (m : ℝ) - 1 - 1 ≠ 0; linarith
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
      have hstep : csdMaxBlockLog P Q A c m x₀ (ℓ + 1) =
          csdMaxBlockLog P Q A c m x₀ ℓ - |Real.log (csdCycleRatio P Q A c m x₀ ℓ)| +
            (m : ℝ) * Real.log (csdRadialFactor P Q a b A c m x₀ ℓ) := by
        rw [csdMaxBlockLog_def, Nat.mul_succ]
        exact log_max_proj_csdGrad_cycle_offset h hu0 hv0 hm1 le_rfl
      have habs : |Real.log (csdCycleRatio P Q A c m x₀ ℓ)| = ν ^ ℓ * s := by
        rw [abs_log_csdCycleRatio_eq_pow h hm_pos hu0 hv0 ℓ, csdCycleRatio_zero]
      rw [hstep, ih, habs, Finset.sum_range_succ, mul_add]
      have hgeom : s * ((ν ^ ℓ - 1) / (ν - 1)) + ν ^ ℓ * s =
          s * ((ν ^ (ℓ + 1) - 1) / (ν - 1)) := by rw [pow_succ]; field_simp [hν_sub]; ring
      linarith

end Identities

end RadialIdentityAndSum

section PhaseDecayAndExponent

/-! ### Phase-dependent logarithmic decay and per-update doubly exponential exponent -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A P Q : Matrix ι ι ℝ} {a b : ℝ} {c : EuclideanSpace ℝ ι} {m : ℕ}
  {x₀ : EuclideanSpace ℝ ι}

/-- Pointwise bound `|log ‖g_k‖ - log (max ‖P g_k‖ ‖Q g_k‖)| ≤ log √2` along any mixed orbit. -/
theorem abs_log_norm_csdGrad_sub_max_proj_le (h : IsTwoSpectrumDecomp A P Q a b) (hm : 0 < m)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (k : ℕ) :
    |Real.log ‖csdGrad A c m x₀ k‖ -
        Real.log (max ‖euclideanLin P (csdGrad A c m x₀ k)‖
          ‖euclideanLin Q (csdGrad A c m x₀ k)‖)| ≤ Real.log (Real.sqrt 2) := by
  set gk := csdGrad A c m x₀ k
  set M := max ‖euclideanLin P gk‖ ‖euclideanLin Q gk‖
  have hM_pos : 0 < M :=
    lt_of_lt_of_le (norm_pos_iff.mpr (csdGrad_proj_P_ne_zero h hm hu0 hv0 k)) (le_max_left _ _)
  have hg_pos : 0 < ‖gk‖ := norm_csdGrad_pos_of_mixed h hm hu0 hv0 k
  have hlow : Real.log M ≤ Real.log ‖gk‖ := Real.log_le_log hM_pos (h.max_proj_norm_le gk)
  have hhigh : Real.log ‖gk‖ ≤ Real.log (Real.sqrt 2) + Real.log M := by
    rw [← Real.log_mul (Real.sqrt_pos.mpr (by norm_num)).ne' hM_pos.ne']
    exact Real.log_le_log hg_pos (h.norm_le_sqrt_two_mul_max_proj gk)
  rw [abs_le]; exact ⟨by linarith, by linarith⟩

/-- Pointwise bound `|log ‖e_k‖ - log ‖g_k‖| ≤ max |log a| |log b|` along any mixed orbit. -/
theorem abs_log_norm_csdError_sub_csdGrad_le (h : IsTwoSpectrumDecomp A P Q a b) (hm : 0 < m)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (k : ℕ) :
    |Real.log ‖csdError A c m x₀ k‖ - Real.log ‖csdGrad A c m x₀ k‖| ≤
      max |Real.log a| |Real.log b| := by
  have he_pos : 0 < ‖csdError A c m x₀ k‖ := norm_csdError_pos_of_mixed h hm hu0 hv0 k
  have hg_pos : 0 < ‖csdGrad A c m x₀ k‖ := norm_csdGrad_pos_of_mixed h hm hu0 hv0 k
  obtain ⟨hlow, hhigh⟩ := h.norm_csdGrad_bounds c m x₀ k
  have hlog_low : Real.log a + Real.log ‖csdError A c m x₀ k‖ ≤ Real.log ‖csdGrad A c m x₀ k‖ := by
    rw [← Real.log_mul h.ha_pos.ne' he_pos.ne']
    exact Real.log_le_log (mul_pos h.ha_pos he_pos) hlow
  have hlog_high : Real.log ‖csdGrad A c m x₀ k‖ ≤
      Real.log b + Real.log ‖csdError A c m x₀ k‖ := by
    rw [← Real.log_mul h.hb_pos.ne' he_pos.ne']; exact Real.log_le_log hg_pos hhigh
  rw [abs_le]
  exact ⟨by linarith [le_abs_self (Real.log b), le_max_right |Real.log a| |Real.log b|],
    by linarith [neg_abs_le (Real.log a), le_max_left |Real.log a| |Real.log b|]⟩

private theorem tendsto_phase_neg_log_max_proj_div (h : IsTwoSpectrumDecomp A P Q a b)
    (hm : 2 ≤ m) (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0)
    (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0) {i : ℕ} (hi : i < m) :
    let ν := 2 * (m : ℝ) - 1
    let s := |Real.log (blockRatio P Q (quadGrad A c x₀))|
    Tendsto (fun ℓ : ℕ ↦
        -Real.log (max ‖euclideanLin P (csdGrad A c m x₀ (m * ℓ + i))‖
            ‖euclideanLin Q (csdGrad A c m x₀ (m * ℓ + i))‖) / ν ^ ℓ)
      atTop (𝓝 (if i = 0 then s / (ν - 1) else ν * s / (ν - 1))) := by
  intro ν s
  have hν_gt : 1 < ν := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
    change 1 < 2 * (m : ℝ) - 1; linarith
  have hν_pos : 0 < ν := lt_trans zero_lt_one hν_gt
  have hν_sub : ν - 1 ≠ 0 := (sub_pos.mpr hν_gt).ne'
  have hpow_inv := tendsto_pow_inv_atTop_zero hν_gt
  set B := max |Real.log ((b - a) / (a + b))| |Real.log ((b - a) / a)|
  have hsum_zero : Tendsto
      (fun ℓ : ℕ ↦ (∑ j ∈ Finset.range ℓ, Real.log (csdRadialFactor P Q a b A c m x₀ j)) / ν ^ ℓ)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun ℓ ↦ ?_)
      (by simpa using (tendsto_natCast_div_pow_atTop_zero hν_gt).const_mul B)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hν_pos ℓ)]
    have hsum_le : |∑ j ∈ Finset.range ℓ, Real.log (csdRadialFactor P Q a b A c m x₀ j)| ≤
        (ℓ : ℝ) * B :=
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun j _ ↦ abs_log_csdRadialFactor_le h c m x₀ j).trans_eq
          (by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; rfl)
    exact (div_le_div_of_nonneg_right hsum_le (pow_pos hν_pos ℓ).le).trans_eq (by ring)
  have hzero_lim : Tendsto
      (fun ℓ : ℕ ↦ -csdMaxBlockLog P Q A c m x₀ ℓ / ν ^ ℓ) atTop (𝓝 (s / (ν - 1))) := by
    set D0 := csdMaxBlockLog P Q A c m x₀ 0
    have hcomb : Tendsto
        (fun ℓ : ℕ ↦ s / (ν - 1) - (D0 + s / (ν - 1)) * (ν ^ ℓ)⁻¹ -
          (m : ℝ) *
            ((∑ j ∈ Finset.range ℓ, Real.log (csdRadialFactor P Q a b A c m x₀ j)) / ν ^ ℓ))
        atTop (𝓝 (s / (ν - 1) - (D0 + s / (ν - 1)) * 0 - (m : ℝ) * 0)) :=
      (tendsto_const_nhds.sub (hpow_inv.const_mul _)).sub (hsum_zero.const_mul _)
    simp only [mul_zero, sub_zero] at hcomb
    refine hcomb.congr fun ℓ ↦ ?_
    have hνℓ_ne : ν ^ ℓ ≠ 0 := (pow_pos hν_pos ℓ).ne'
    rw [csdMaxBlockLog_eq_sum h hm hu0 hv0 ℓ]
    change _ = -(_ - s * ((ν ^ ℓ - 1) / (ν - 1)) + _) / ν ^ ℓ
    field_simp [hν_sub, hνℓ_ne]; ring
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · simpa [csdMaxBlockLog_def] using hzero_lim
  · simp only [hi_pos.ne', ↓reduceIte]
    have hm_pos : 0 < m := lt_of_lt_of_le (by norm_num) hm
    have ht_zero : Tendsto
        (fun ℓ : ℕ ↦ (i : ℝ) * Real.log (csdRadialFactor P Q a b A c m x₀ ℓ) / ν ^ ℓ)
        atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun ℓ ↦ ?_) (by simpa using hpow_inv.const_mul ((i : ℝ) * B))
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg i),
        abs_of_pos (pow_pos hν_pos ℓ), div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (abs_log_csdRadialFactor_le h c m x₀ ℓ) (Nat.cast_nonneg i))
        (inv_nonneg.mpr (pow_pos hν_pos ℓ).le)
    have hcomb : Tendsto
        (fun ℓ : ℕ ↦ -csdMaxBlockLog P Q A c m x₀ ℓ / ν ^ ℓ + s -
          (i : ℝ) * Real.log (csdRadialFactor P Q a b A c m x₀ ℓ) / ν ^ ℓ)
        atTop (𝓝 (s / (ν - 1) + s - 0)) :=
      (hzero_lim.add tendsto_const_nhds).sub ht_zero
    rw [show s / (ν - 1) + s - 0 = ν * s / (ν - 1) by field_simp [hν_sub]; ring] at hcomb
    refine hcomb.congr fun ℓ ↦ ?_
    have hνℓ_ne : ν ^ ℓ ≠ 0 := (pow_pos hν_pos ℓ).ne'
    rw [log_max_proj_csdGrad_cycle_offset h hu0 hv0 (Nat.succ_le_of_lt hi_pos) hi.le,
      abs_log_csdCycleRatio_eq_pow h hm_pos hu0 hv0 ℓ, csdCycleRatio_zero]
    change _ = -(csdMaxBlockLog P Q A c m x₀ ℓ - ν ^ ℓ * s + _) / ν ^ ℓ
    field_simp [hνℓ_ne]; ring

/-- Phase-dependent logarithmic decay of the CSD gradient sequence: for every `0 ≤ i < m`,
`-log ‖g_{mℓ + i}‖ / ν ^ ℓ` converges to `s / (ν - 1)` if `i = 0` and `ν * s / (ν - 1)` if
`1 ≤ i < m`, where `ν = 2m - 1` and `s = |log r_0|`. -/
theorem tendsto_phase_neg_log_csdGrad_div (h : IsTwoSpectrumDecomp A P Q a b) (hm : 2 ≤ m)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    {i : ℕ} (hi : i < m) :
    let ν := 2 * (m : ℝ) - 1
    let s := |Real.log (blockRatio P Q (quadGrad A c x₀))|
    Tendsto (fun ℓ : ℕ ↦ -Real.log ‖csdGrad A c m x₀ (m * ℓ + i)‖ / ν ^ ℓ)
      atTop (𝓝 (if i = 0 then s / (ν - 1) else ν * s / (ν - 1))) := by
  intro ν s
  have hν_gt : 1 < ν := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
    change 1 < 2 * (m : ℝ) - 1; linarith
  refine tendsto_div_of_abs_sub_le (M := Real.log (Real.sqrt 2))
    (fun ℓ ↦ by rw [neg_sub_neg]; exact abs_log_norm_csdGrad_sub_max_proj_le h (by omega) hu0 hv0 _)
    (fun ℓ ↦ pow_pos (lt_trans zero_lt_one hν_gt) ℓ)
    (tendsto_pow_inv_atTop_zero hν_gt) (tendsto_phase_neg_log_max_proj_div h hm hu0 hv0 hi)

/-- Cycle-boundary (`i = 0`) specialization of `tendsto_phase_neg_log_csdGrad_div`. -/
theorem tendsto_phase_neg_log_csdGrad_div_zero (h : IsTwoSpectrumDecomp A P Q a b) (hm : 2 ≤ m)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0) :
    let ν := 2 * (m : ℝ) - 1
    let s := |Real.log (blockRatio P Q (quadGrad A c x₀))|
    Tendsto (fun ℓ : ℕ ↦ -Real.log ‖csdGrad A c m x₀ (m * ℓ)‖ / ν ^ ℓ)
      atTop (𝓝 (s / (ν - 1))) := by
  simpa using tendsto_phase_neg_log_csdGrad_div h hm hu0 hv0 (i := 0) (by omega)

/-- Intra-cycle (`1 ≤ i < m`) specialization of `tendsto_phase_neg_log_csdGrad_div`. -/
theorem tendsto_phase_neg_log_csdGrad_div_of_pos (h : IsTwoSpectrumDecomp A P Q a b) (hm : 2 ≤ m)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    {i : ℕ} (hi1 : 1 ≤ i) (him : i < m) :
    let ν := 2 * (m : ℝ) - 1
    let s := |Real.log (blockRatio P Q (quadGrad A c x₀))|
    Tendsto (fun ℓ : ℕ ↦ -Real.log ‖csdGrad A c m x₀ (m * ℓ + i)‖ / ν ^ ℓ)
      atTop (𝓝 (ν * s / (ν - 1))) := by
  have hne : i ≠ 0 := by omega
  simpa [hne] using tendsto_phase_neg_log_csdGrad_div h hm hu0 hv0 him

/-- Phase-dependent logarithmic decay of the CSD error sequence: for every `0 ≤ i < m`,
`-log ‖e_{mℓ + i}‖ / ν ^ ℓ` converges to `s / (ν - 1)` if `i = 0` and `ν * s / (ν - 1)` if
`1 ≤ i < m`, where `ν = 2m - 1` and `s = |log r_0|`. -/
theorem tendsto_phase_neg_log_csdError_div (h : IsTwoSpectrumDecomp A P Q a b) (hm : 2 ≤ m)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    {i : ℕ} (hi : i < m) :
    let ν := 2 * (m : ℝ) - 1
    let s := |Real.log (blockRatio P Q (quadGrad A c x₀))|
    Tendsto (fun ℓ : ℕ ↦ -Real.log ‖csdError A c m x₀ (m * ℓ + i)‖ / ν ^ ℓ)
      atTop (𝓝 (if i = 0 then s / (ν - 1) else ν * s / (ν - 1))) := by
  intro ν s
  have hν_gt : 1 < ν := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
    change 1 < 2 * (m : ℝ) - 1; linarith
  refine tendsto_div_of_abs_sub_le (M := max |Real.log a| |Real.log b|)
    (fun ℓ ↦ by rw [neg_sub_neg]; exact abs_log_norm_csdError_sub_csdGrad_le h (by omega) hu0 hv0 _)
    (fun ℓ ↦ pow_pos (lt_trans zero_lt_one hν_gt) ℓ)
    (tendsto_pow_inv_atTop_zero hν_gt) (tendsto_phase_neg_log_csdGrad_div h hm hu0 hv0 hi)

/-- Cycle-boundary (`i = 0`) specialization of `tendsto_phase_neg_log_csdError_div`. -/
theorem tendsto_phase_neg_log_csdError_div_zero (h : IsTwoSpectrumDecomp A P Q a b) (hm : 2 ≤ m)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0) :
    let ν := 2 * (m : ℝ) - 1
    let s := |Real.log (blockRatio P Q (quadGrad A c x₀))|
    Tendsto (fun ℓ : ℕ ↦ -Real.log ‖csdError A c m x₀ (m * ℓ)‖ / ν ^ ℓ)
      atTop (𝓝 (s / (ν - 1))) := by
  simpa using tendsto_phase_neg_log_csdError_div h hm hu0 hv0 (i := 0) (by omega)

/-- Intra-cycle (`1 ≤ i < m`) specialization of `tendsto_phase_neg_log_csdError_div`. -/
theorem tendsto_phase_neg_log_csdError_div_of_pos (h : IsTwoSpectrumDecomp A P Q a b) (hm : 2 ≤ m)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    {i : ℕ} (hi1 : 1 ≤ i) (him : i < m) :
    let ν := 2 * (m : ℝ) - 1
    let s := |Real.log (blockRatio P Q (quadGrad A c x₀))|
    Tendsto (fun ℓ : ℕ ↦ -Real.log ‖csdError A c m x₀ (m * ℓ + i)‖ / ν ^ ℓ)
      atTop (𝓝 (ν * s / (ν - 1))) := by
  have hne : i ≠ 0 := by omega
  simpa [hne] using tendsto_phase_neg_log_csdError_div h hm hu0 hv0 him

private theorem eventually_pos_and_tendsto_log_neg_log_div_of_phases {u : ℕ → ℝ}
    (hm : 2 ≤ m) {s : ℝ} (hs : 0 < s)
    (hphase : ∀ i < m,
      Tendsto (fun ℓ : ℕ ↦ -Real.log (u (m * ℓ + i)) / (2 * (m : ℝ) - 1) ^ ℓ) atTop
        (𝓝 (if i = 0 then s / ((2 * (m : ℝ) - 1) - 1)
          else (2 * (m : ℝ) - 1) * s / ((2 * (m : ℝ) - 1) - 1)))) :
    (∀ᶠ k : ℕ in atTop, 0 < -Real.log (u k)) ∧
      Tendsto (fun k : ℕ ↦ Real.log (-Real.log (u k)) / (k : ℝ)) atTop
        (𝓝 (Real.log (2 * (m : ℝ) - 1) / (m : ℝ))) := by
  classical
  set ν := 2 * (m : ℝ) - 1
  have hm_pos : 0 < m := lt_of_lt_of_le (by norm_num) hm
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hν : 1 < ν := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
    change 1 < 2 * (m : ℝ) - 1; linarith
  have hν_pos : 0 < ν := lt_trans zero_lt_one hν
  let L : ℕ → ℝ := fun i ↦ if i = 0 then s / (ν - 1) else ν * s / (ν - 1)
  have hL_pos : ∀ i : ℕ, 0 < L i := fun i ↦ by
    dsimp only [L]; split_ifs
    · exact div_pos hs (sub_pos.mpr hν)
    · exact div_pos (mul_pos hν_pos hs) (sub_pos.mpr hν)
  have hev_phase : ∀ i < m, ∀ᶠ ℓ : ℕ in atTop, 0 < -Real.log (u (m * ℓ + i)) := fun i hi ↦ by
    filter_upwards [(hphase i hi).eventually (Ioi_mem_nhds (hL_pos i))] with ℓ hℓ
    exact (mul_pos hℓ (pow_pos hν_pos ℓ)).trans_eq (div_mul_cancel₀ _ (pow_pos hν_pos ℓ).ne')
  have hev_all : ∀ᶠ k : ℕ in atTop, 0 < -Real.log (u k) := by
    let idxPos : ℕ → ℕ := fun i ↦
      if hi : i < m then (eventually_atTop.mp (hev_phase i hi)).choose else 0
    let N₀ : ℕ := (Finset.range m).sup idxPos
    rw [eventually_atTop]
    refine ⟨m * N₀, fun k hk ↦ ?_⟩
    have hi : k % m < m := Nat.mod_lt k hm_pos
    have hN₀ : N₀ ≤ k / m := by rw [← Nat.mul_div_right N₀ hm_pos]; exact Nat.div_le_div_right hk
    have hi_le : idxPos (k % m) ≤ N₀ := Finset.le_sup (f := idxPos) (Finset.mem_range.mpr hi)
    have hidx_eq : idxPos (k % m) = (eventually_atTop.mp (hev_phase (k % m) hi)).choose := by
      simp only [idxPos, hi, ↓reduceDIte]
    have hpos := (eventually_atTop.mp (hev_phase (k % m) hi)).choose_spec (k / m)
      (hidx_eq ▸ le_trans hi_le hN₀)
    rwa [Nat.div_add_mod k m] at hpos
  refine ⟨hev_all, ?_⟩
  have hlog_phase : ∀ i < m,
      Tendsto (fun ℓ : ℕ ↦ Real.log (-Real.log (u (m * ℓ + i))) / ((m * ℓ + i : ℕ) : ℝ))
        atTop (𝓝 (Real.log ν / (m : ℝ))) := fun i hi ↦ by
    set y : ℕ → ℝ := fun ℓ ↦ -Real.log (u (m * ℓ + i)) / ν ^ ℓ
    have hy : Tendsto y atTop (𝓝 (L i)) := hphase i hi
    have hlog_y : Tendsto (fun ℓ ↦ Real.log (y ℓ)) atTop (𝓝 (Real.log (L i))) :=
      (Real.continuousAt_log (hL_pos i).ne').tendsto.comp hy
    have hinv_k : Tendsto (fun ℓ : ℕ ↦ (((m * ℓ + i : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        tendsto_inv_natCast_atTop_zero
        (Eventually.of_forall fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
      filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
      exact inv_anti₀ (Nat.cast_pos.mpr hℓ) (Nat.cast_le.mpr
        (le_trans (Nat.le_mul_of_pos_left ℓ hm_pos) (Nat.le_add_right _ _)))
    have hterm1 : Tendsto (fun ℓ : ℕ ↦ Real.log (y ℓ) * (((m * ℓ + i : ℕ) : ℝ))⁻¹)
        atTop (𝓝 0) := by simpa using hlog_y.mul hinv_k
    have hratio_ℓ : Tendsto (fun ℓ : ℕ ↦ (ℓ : ℝ) / ((m * ℓ + i : ℕ) : ℝ))
        atTop (𝓝 (1 / (m : ℝ))) := by
      have hrem : Tendsto
          (fun ℓ : ℕ ↦ 1 / (m : ℝ) - ((i : ℝ) / (m : ℝ)) * (((m * ℓ + i : ℕ) : ℝ))⁻¹)
          atTop (𝓝 (1 / (m : ℝ) - ((i : ℝ) / (m : ℝ)) * 0)) :=
        tendsto_const_nhds.sub (hinv_k.const_mul _)
      rw [mul_zero, sub_zero] at hrem
      refine hrem.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
      have hk_ne : ((m * ℓ + i : ℕ) : ℝ) ≠ 0 :=
        (Nat.cast_pos.mpr (Nat.add_pos_left (Nat.mul_pos hm_pos hℓ) i)).ne'
      push_cast; field_simp [hm_real_pos.ne', hk_ne]; ring
    have hcomb : Tendsto
        (fun ℓ : ℕ ↦ Real.log (y ℓ) * (((m * ℓ + i : ℕ) : ℝ))⁻¹ +
          Real.log ν * ((ℓ : ℝ) / ((m * ℓ + i : ℕ) : ℝ)))
        atTop (𝓝 (0 + Real.log ν * (1 / (m : ℝ)))) :=
      hterm1.add (hratio_ℓ.const_mul (Real.log ν))
    rw [show 0 + Real.log ν * (1 / (m : ℝ)) = Real.log ν / (m : ℝ) by ring] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [hy.eventually (Ioi_mem_nhds (hL_pos i)), eventually_ge_atTop 1] with ℓ hy_pos _
    have hνℓ_pos : 0 < ν ^ ℓ := pow_pos hν_pos ℓ
    rw [show -Real.log (u (m * ℓ + i)) = y ℓ * ν ^ ℓ from (div_mul_cancel₀ _ hνℓ_pos.ne').symm,
      Real.log_mul hy_pos.ne' hνℓ_pos.ne', Real.log_pow]; ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  let idxLim : ℕ → ℕ := fun i ↦
    if hi : i < m then (Metric.tendsto_atTop.mp (hlog_phase i hi) ε hε).choose else 0
  let N : ℕ := (Finset.range m).sup idxLim
  refine ⟨m * N, fun k hk ↦ ?_⟩
  have hi : k % m < m := Nat.mod_lt k hm_pos
  have hN : N ≤ k / m := by rw [← Nat.mul_div_right N hm_pos]; exact Nat.div_le_div_right hk
  have hi_le : idxLim (k % m) ≤ N := Finset.le_sup (f := idxLim) (Finset.mem_range.mpr hi)
  have hidx_eq : idxLim (k % m) = (Metric.tendsto_atTop.mp (hlog_phase (k % m) hi) ε hε).choose :=
    by simp only [idxLim, hi, ↓reduceDIte]
  have hdist := (Metric.tendsto_atTop.mp (hlog_phase (k % m) hi) ε hε).choose_spec (k / m)
    (hidx_eq ▸ le_trans hi_le hN)
  rwa [Nat.div_add_mod k m] at hdist

/-- Eventual strict positivity `0 < -log ‖g_k‖` along any successful mixed two-spectrum CSD orbit
with `2 ≤ m` and `blockRatio P Q (quadGrad A c x₀) ≠ 1`. -/
theorem eventually_neg_log_csdGrad_pos (h : IsTwoSpectrumDecomp A P Q a b) (hm : 2 ≤ m)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (hr0 : blockRatio P Q (quadGrad A c x₀) ≠ 1) :
    ∀ᶠ k : ℕ in atTop, 0 < -Real.log ‖csdGrad A c m x₀ k‖ :=
  (eventually_pos_and_tendsto_log_neg_log_div_of_phases hm (abs_log_blockRatio_pos hu0 hv0 hr0)
    fun _ hi ↦ tendsto_phase_neg_log_csdGrad_div h hm hu0 hv0 hi).1

/-- Eventual strict positivity `0 < -log ‖e_k‖` along any successful mixed two-spectrum CSD orbit
with `2 ≤ m` and `blockRatio P Q (quadGrad A c x₀) ≠ 1`. -/
theorem eventually_neg_log_csdError_pos (h : IsTwoSpectrumDecomp A P Q a b) (hm : 2 ≤ m)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (hr0 : blockRatio P Q (quadGrad A c x₀) ≠ 1) :
    ∀ᶠ k : ℕ in atTop, 0 < -Real.log ‖csdError A c m x₀ k‖ :=
  (eventually_pos_and_tendsto_log_neg_log_div_of_phases hm (abs_log_blockRatio_pos hu0 hv0 hr0)
    fun _ hi ↦ tendsto_phase_neg_log_csdError_div h hm hu0 hv0 hi).1

/-- Eventual strict unit-ball entry `0 < ‖e_k‖ ∧ ‖e_k‖ < 1` along any successful mixed two-spectrum
CSD orbit with `2 ≤ m` and `blockRatio P Q (quadGrad A c x₀) ≠ 1`. -/
theorem eventually_norm_csdError_lt_one (h : IsTwoSpectrumDecomp A P Q a b) (hm : 2 ≤ m)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (hr0 : blockRatio P Q (quadGrad A c x₀) ≠ 1) :
    ∀ᶠ k : ℕ in atTop, 0 < ‖csdError A c m x₀ k‖ ∧ ‖csdError A c m x₀ k‖ < 1 := by
  have hm_pos : 0 < m := by omega
  filter_upwards [eventually_neg_log_csdError_pos h hm hu0 hv0 hr0] with k hk
  have hpos := norm_csdError_pos_of_mixed h hm_pos hu0 hv0 k
  exact ⟨hpos, (Real.log_neg_iff hpos).mp (neg_pos.mp hk)⟩

/-- Exact doubly exponential per-update exponent for the CSD gradient sequence:
`log (-log ‖g_k‖) / k → log (2m - 1) / m` as `k → ∞`. -/
theorem tendsto_log_neg_log_csdGrad_div (h : IsTwoSpectrumDecomp A P Q a b) (hm : 2 ≤ m)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (hr0 : blockRatio P Q (quadGrad A c x₀) ≠ 1) :
    Tendsto (fun k : ℕ ↦ Real.log (-Real.log ‖csdGrad A c m x₀ k‖) / (k : ℝ))
      atTop (𝓝 (Real.log (2 * (m : ℝ) - 1) / (m : ℝ))) :=
  (eventually_pos_and_tendsto_log_neg_log_div_of_phases hm (abs_log_blockRatio_pos hu0 hv0 hr0)
    fun _ hi ↦ tendsto_phase_neg_log_csdGrad_div h hm hu0 hv0 hi).2

/-- Exact doubly exponential per-update exponent for the CSD error sequence:
`log (-log ‖e_k‖) / k → log (2m - 1) / m` as `k → ∞`. -/
theorem tendsto_log_neg_log_csdError_div (h : IsTwoSpectrumDecomp A P Q a b) (hm : 2 ≤ m)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (hr0 : blockRatio P Q (quadGrad A c x₀) ≠ 1) :
    Tendsto (fun k : ℕ ↦ Real.log (-Real.log ‖csdError A c m x₀ k‖) / (k : ℝ))
      atTop (𝓝 (Real.log (2 * (m : ℝ) - 1) / (m : ℝ))) :=
  (eventually_pos_and_tendsto_log_neg_log_div_of_phases hm (abs_log_blockRatio_pos hu0 hv0 hr0)
    fun _ hi ↦ tendsto_phase_neg_log_csdError_div h hm hu0 hv0 hi).2

end PhaseDecayAndExponent

section SubsequenceRatioAndNonQSuperlinear

/-! ### Subsequence error-ratio limit, failure of Q-superlinearity, and packaged theorem -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A P Q : Matrix ι ι ℝ} {a b : ℝ} {c : EuclideanSpace ℝ ι} {m : ℕ}
  {x₀ : EuclideanSpace ℝ ι}

/-- Exact rational expression for the squared intra-cycle error ratio
`‖e_{mℓ + 2}‖ ^ 2 / ‖e_{mℓ + 1}‖ ^ 2` when `2 ≤ m` and both initial spectral blocks are nonzero. -/
theorem norm_csdError_cycle_two_div_one_sq (h : IsTwoSpectrumDecomp A P Q a b) (hm : 2 ≤ m)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (ℓ : ℕ) :
    let r := csdCycleRatio P Q A c m x₀ ℓ
    ‖csdError A c m x₀ (m * ℓ + 2)‖ ^ 2 / ‖csdError A c m x₀ (m * ℓ + 1)‖ ^ 2 =
      ((b - a) / (a * r ^ 2 + b)) ^ 2 *
        ((a⁻¹ ^ 2 + b⁻¹ ^ 2 * r ^ 6) / (a⁻¹ ^ 2 + b⁻¹ ^ 2 * r ^ 2)) := by
  intro r
  have hm_pos : 0 < m := by omega
  obtain ⟨hP1, hQ1⟩ := norm_proj_csdGrad_cycle_offset h hm_pos hu0 hv0 (ℓ := ℓ) (i := 1) (by omega)
  obtain ⟨hP2, hQ2⟩ := norm_proj_csdGrad_cycle_offset h hm_pos hu0 hv0 (ℓ := ℓ) (i := 2) hm
  set U := ‖euclideanLin P (csdGrad A c m x₀ (m * ℓ))‖
  set V := ‖euclideanLin Q (csdGrad A c m x₀ (m * ℓ))‖
  have hV_ne : V ≠ 0 := norm_ne_zero_iff.mpr (csdGrad_proj_Q_ne_zero h hm_pos hu0 hv0 (m * ℓ))
  have hU_eq : U = r * V := (div_mul_cancel₀ U hV_ne).symm
  have hr_ne : r ≠ 0 := (csdCycleRatio_pos_of_mixed h hm_pos hu0 hv0 ℓ).ne'
  set qP := (b - a) / (a * r ^ 2 + b)
  have hqP_pos : 0 < qP :=
    div_pos h.hba_pos (add_pos_of_nonneg_of_pos (mul_nonneg h.ha_pos.le (sq_nonneg r)) h.hb_pos)
  have he1 : ‖csdError A c m x₀ (m * ℓ + 1)‖ ^ 2 =
      qP ^ 2 * r ^ 2 * V ^ 2 * (a⁻¹ ^ 2 + b⁻¹ ^ 2 * r ^ 2) := by
    rw [h.norm_csdError_sq_eq, hP1, hQ1, hU_eq]; ring
  have he2 : ‖csdError A c m x₀ (m * ℓ + 2)‖ ^ 2 =
      qP ^ 4 * r ^ 2 * V ^ 2 * (a⁻¹ ^ 2 + b⁻¹ ^ 2 * r ^ 6) := by
    rw [h.norm_csdError_sq_eq, hP2, hQ2, hU_eq]; ring
  have hcommon_ne : qP ^ 2 * r ^ 2 * V ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hqP_pos.ne') (pow_ne_zero 2 hr_ne))
      (pow_ne_zero 2 hV_ne)
  rw [he2, he1]
  calc qP ^ 4 * r ^ 2 * V ^ 2 * (a⁻¹ ^ 2 + b⁻¹ ^ 2 * r ^ 6) /
        (qP ^ 2 * r ^ 2 * V ^ 2 * (a⁻¹ ^ 2 + b⁻¹ ^ 2 * r ^ 2))
      = (qP ^ 2 * r ^ 2 * V ^ 2) * (qP ^ 2 * (a⁻¹ ^ 2 + b⁻¹ ^ 2 * r ^ 6)) /
          ((qP ^ 2 * r ^ 2 * V ^ 2) * (a⁻¹ ^ 2 + b⁻¹ ^ 2 * r ^ 2)) := by ring
    _ = qP ^ 2 * ((a⁻¹ ^ 2 + b⁻¹ ^ 2 * r ^ 6) / (a⁻¹ ^ 2 + b⁻¹ ^ 2 * r ^ 2)) := by
          rw [mul_div_mul_left _ _ hcommon_ne, mul_div_assoc]

/-- Along the parity offset `p = if 1 < r_0 then 0 else 1`, the cycle-boundary spectral ratio
`csdCycleRatio P Q A c m x₀ (2 * j + p)` diverges to `+∞` as `j → ∞` whenever `2 ≤ m` and
`r_0 ≠ 1`. -/
theorem tendsto_csdCycleRatio_even_or_odd (h : IsTwoSpectrumDecomp A P Q a b) (hm : 2 ≤ m)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (hr0 : blockRatio P Q (quadGrad A c x₀) ≠ 1) :
    let p : ℕ := if 1 < blockRatio P Q (quadGrad A c x₀) then 0 else 1
    Tendsto (fun j : ℕ ↦ csdCycleRatio P Q A c m x₀ (2 * j + p)) atTop atTop := by
  intro p
  have hm_pos : 0 < m := by omega
  set ν := 2 * (m : ℝ) - 1
  have hν_gt : 1 < ν := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
    change 1 < 2 * (m : ℝ) - 1; linarith
  have hpow_atTop : Tendsto (fun j : ℕ ↦ (ν ^ 2) ^ j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by nlinarith : 1 < ν ^ 2)
  set r0 := blockRatio P Q (quadGrad A c x₀)
  have hlog_atTop :
      Tendsto (fun j : ℕ ↦ Real.log (csdCycleRatio P Q A c m x₀ (2 * j + p))) atTop atTop := by
    by_cases hr_gt : 1 < r0
    · have hp : p = 0 := by change (if 1 < r0 then 0 else 1) = 0; simp only [hr_gt, ↓reduceIte]
      refine (hpow_atTop.atTop_mul_const (Real.log_pos hr_gt)).congr fun j ↦ ?_
      rw [hp, add_zero, log_csdCycleRatio_eq_pow h hm_pos hu0 hv0 (2 * j), csdCycleRatio_zero,
        pow_mul]
      dsimp only [ν, r0]; ring
    · have hp : p = 1 := by change (if 1 < r0 then 0 else 1) = 1; simp only [hr_gt, ↓reduceIte]
      have hc_pos : 0 < ν * (-Real.log r0) := mul_pos (lt_trans zero_lt_one hν_gt)
        (neg_pos.mpr (Real.log_neg (blockRatio_pos hu0 hv0) (lt_of_le_of_ne (not_lt.mp hr_gt) hr0)))
      refine (hpow_atTop.atTop_mul_const hc_pos).congr fun j ↦ ?_
      have hbase : (1 - 2 * (m : ℝ)) ^ (2 * j + 1) = -((ν ^ 2) ^ j * ν) := by
        rw [pow_succ, pow_mul]; dsimp only [ν]; ring
      rw [hp, log_csdCycleRatio_eq_pow h hm_pos hu0 hv0 (2 * j + 1), csdCycleRatio_zero, hbase]
      dsimp only [r0]; ring
  exact (Real.tendsto_exp_atTop.comp hlog_atTop).congr fun j ↦
    Real.exp_log (csdCycleRatio_pos_of_mixed h hm_pos hu0 hv0 (2 * j + p))

/-- Along the parity offset `p = if 1 < r_0 then 0 else 1`, the successive CSD error ratio
`‖e_{m(2j + p) + 2}‖ / ‖e_{m(2j + p) + 1}‖` converges to `(b - a) / a > 0` as `j → ∞`. -/
theorem tendsto_csdError_ratio_subseq (h : IsTwoSpectrumDecomp A P Q a b) (hm : 2 ≤ m)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (hr0 : blockRatio P Q (quadGrad A c x₀) ≠ 1) :
    let p : ℕ := if 1 < blockRatio P Q (quadGrad A c x₀) then 0 else 1
    Tendsto (fun j : ℕ ↦
        ‖csdError A c m x₀ (m * (2 * j + p) + 2)‖ /
          ‖csdError A c m x₀ (m * (2 * j + p) + 1)‖)
      atTop (𝓝 ((b - a) / a)) := by
  intro p
  set r : ℕ → ℝ := fun j ↦ csdCycleRatio P Q A c m x₀ (2 * j + p)
  have hrinv : Tendsto (fun j : ℕ ↦ (r j)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_csdCycleRatio_even_or_odd h hm hu0 hv0 hr0)
  have hr2_inv : Tendsto (fun j : ℕ ↦ (r j ^ 2)⁻¹) atTop (𝓝 0) := by
    rw [show (fun j : ℕ ↦ (r j ^ 2)⁻¹) = fun j : ℕ ↦ (r j)⁻¹ ^ 2 from
      funext fun j ↦ (inv_pow (r j) 2).symm]
    simpa using hrinv.pow 2
  have hr6_inv : Tendsto (fun j : ℕ ↦ (r j ^ 6)⁻¹) atTop (𝓝 0) := by
    rw [show (fun j : ℕ ↦ (r j ^ 6)⁻¹) = fun j : ℕ ↦ (r j)⁻¹ ^ 6 from
      funext fun j ↦ (inv_pow (r j) 6).symm]
    simpa using hrinv.pow 6
  have hnum : Tendsto (fun j : ℕ ↦ (b - a) ^ 2 * (a⁻¹ ^ 2 * (r j ^ 6)⁻¹ + b⁻¹ ^ 2))
      atTop (𝓝 ((b - a) ^ 2 * (a⁻¹ ^ 2 * 0 + b⁻¹ ^ 2))) :=
    ((hr6_inv.const_mul (a⁻¹ ^ 2)).add tendsto_const_nhds).const_mul ((b - a) ^ 2)
  have hden : Tendsto
      (fun j : ℕ ↦ (a + b * (r j ^ 2)⁻¹) ^ 2 * (a⁻¹ ^ 2 * (r j ^ 2)⁻¹ + b⁻¹ ^ 2))
      atTop (𝓝 ((a + b * 0) ^ 2 * (a⁻¹ ^ 2 * 0 + b⁻¹ ^ 2))) :=
    ((tendsto_const_nhds.add (hr2_inv.const_mul b)).pow 2).mul
      ((hr2_inv.const_mul (a⁻¹ ^ 2)).add tendsto_const_nhds)
  simp only [mul_zero, add_zero, zero_add] at hnum hden
  have hquot : Tendsto
      (fun j : ℕ ↦ (b - a) ^ 2 * (a⁻¹ ^ 2 * (r j ^ 6)⁻¹ + b⁻¹ ^ 2) /
          ((a + b * (r j ^ 2)⁻¹) ^ 2 * (a⁻¹ ^ 2 * (r j ^ 2)⁻¹ + b⁻¹ ^ 2)))
      atTop (𝓝 (((b - a) / a) ^ 2)) := by
    have hb_ne : b ≠ 0 := h.hb_pos.ne'
    rw [← show (b - a) ^ 2 * b⁻¹ ^ 2 / (a ^ 2 * b⁻¹ ^ 2) = ((b - a) / a) ^ 2 by
      field_simp [h.ha_pos.ne', hb_ne]]
    exact hnum.div hden
      (mul_ne_zero (pow_ne_zero 2 h.ha_pos.ne') (pow_ne_zero 2 (inv_ne_zero hb_ne)))
  have hsq : Tendsto
      (fun j : ℕ ↦ (‖csdError A c m x₀ (m * (2 * j + p) + 2)‖ /
          ‖csdError A c m x₀ (m * (2 * j + p) + 1)‖) ^ 2)
      atTop (𝓝 (((b - a) / a) ^ 2)) := by
    refine hquot.congr fun j ↦ ?_
    rw [div_pow, norm_csdError_cycle_two_div_one_sq h hm hu0 hv0 (2 * j + p)]
    have hrj_pos : 0 < r j := csdCycleRatio_pos_of_mixed h (by omega) hu0 hv0 (2 * j + p)
    have harb_ne : a * r j ^ 2 + b ≠ 0 :=
      (add_pos_of_nonneg_of_pos (mul_nonneg h.ha_pos.le (sq_nonneg _)) h.hb_pos).ne'
    have hden_r_ne : a⁻¹ ^ 2 + b⁻¹ ^ 2 * r j ^ 2 ≠ 0 :=
      (add_pos_of_pos_of_nonneg (sq_pos_of_pos (inv_pos.mpr h.ha_pos))
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))).ne'
    have hab_inv_ne : a + b * (r j ^ 2)⁻¹ ≠ 0 :=
      (add_pos h.ha_pos (mul_pos h.hb_pos (inv_pos.mpr (pow_pos hrj_pos 2)))).ne'
    have hden_inv_ne : a⁻¹ ^ 2 * (r j ^ 2)⁻¹ + b⁻¹ ^ 2 ≠ 0 :=
      (add_pos (mul_pos (sq_pos_of_pos (inv_pos.mpr h.ha_pos)) (inv_pos.mpr (pow_pos hrj_pos 2)))
        (sq_pos_of_pos (inv_pos.mpr h.hb_pos))).ne'
    change _ = ((b - a) / (a * r j ^ 2 + b)) ^ 2 *
      ((a⁻¹ ^ 2 + b⁻¹ ^ 2 * r j ^ 6) / (a⁻¹ ^ 2 + b⁻¹ ^ 2 * r j ^ 2))
    field_simp [hrj_pos.ne', harb_ne, hden_r_ne, hab_inv_ne, hden_inv_ne]
  have hsqrt := (Real.continuous_sqrt.tendsto (((b - a) / a) ^ 2)).comp hsq
  rw [Real.sqrt_sq (div_pos h.hba_pos h.ha_pos).le] at hsqrt
  exact hsqrt.congr fun j ↦ Real.sqrt_sq (div_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Existence of a parity offset `p ∈ {0, 1}` along which `csdCycleRatio` diverges to `+∞` and
`‖e_{m(2j + p) + 2}‖ / ‖e_{m(2j + p) + 1}‖` converges to `(b - a) / a`. -/
theorem exists_parity_tendsto_csdError_ratio (h : IsTwoSpectrumDecomp A P Q a b) (hm : 2 ≤ m)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (hr0 : blockRatio P Q (quadGrad A c x₀) ≠ 1) :
    ∃ p ∈ ({0, 1} : Set ℕ),
      Tendsto (fun j : ℕ ↦ csdCycleRatio P Q A c m x₀ (2 * j + p)) atTop atTop ∧
      Tendsto (fun j : ℕ ↦
        ‖csdError A c m x₀ (m * (2 * j + p) + 2)‖ /
          ‖csdError A c m x₀ (m * (2 * j + p) + 1)‖) atTop (𝓝 ((b - a) / a)) := by
  refine ⟨if 1 < blockRatio P Q (quadGrad A c x₀) then 0 else 1, ?_,
    tendsto_csdCycleRatio_even_or_odd h hm hu0 hv0 hr0,
    tendsto_csdError_ratio_subseq h hm hu0 hv0 hr0⟩
  split_ifs
  · exact Set.mem_insert 0 {1}
  · exact Set.mem_insert_of_mem 0 rfl

/-- The successive error-norm ratio `‖e_{k+1}‖ / ‖e_k‖` does not converge to `0` along any
successful mixed two-spectrum CSD orbit (`2 ≤ m`, `r_0 ≠ 1`). -/
theorem not_tendsto_csdError_ratio_zero (h : IsTwoSpectrumDecomp A P Q a b) (hm : 2 ≤ m)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (hr0 : blockRatio P Q (quadGrad A c x₀) ≠ 1) :
    ¬ Tendsto (fun k : ℕ ↦ ‖csdError A c m x₀ (k + 1)‖ / ‖csdError A c m x₀ k‖)
        atTop (𝓝 0) := by
  intro hzero
  obtain ⟨p, -, -, hsub⟩ := exists_parity_tendsto_csdError_ratio h hm hu0 hv0 hr0
  have hk_atTop : Tendsto (fun j : ℕ ↦ m * (2 * j + p) + 1) atTop atTop :=
    tendsto_atTop_mono (fun j : ℕ ↦ by change j ≤ m * (2 * j + p) + 1; nlinarith) tendsto_id
  exact (div_pos h.hba_pos h.ha_pos).ne' (tendsto_nhds_unique hsub (hzero.comp hk_atTop))

/-- Failure of Q-superlinear convergence of the CSD error sequence `csdError A c m x₀` to `0` on
every successful mixed two-spectrum orbit (`2 ≤ m`, `r_0 ≠ 1`). -/
theorem not_convergesQSuperlinearlyTo_csdError (h : IsTwoSpectrumDecomp A P Q a b) (hm : 2 ≤ m)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (hr0 : blockRatio P Q (quadGrad A c x₀) ≠ 1) :
    ¬ ConvergesQSuperlinearlyTo (csdError A c m x₀) 0 := fun hQ ↦
  not_tendsto_csdError_ratio_zero h hm hu0 hv0 hr0
    (by simpa only [dist_zero_right] using hQ.tendsto_dist_div_zero)

/-- Failure of Q-superlinear convergence of the CSD iterate sequence
`cyclicSteepestDescent A c m x₀` to `quadMinimizer A c` on every successful mixed two-spectrum
orbit (`2 ≤ m`, `r_0 ≠ 1`). -/
theorem not_convergesQSuperlinearlyTo_cyclicSteepestDescent (h : IsTwoSpectrumDecomp A P Q a b)
    (hm : 2 ≤ m) (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0)
    (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (hr0 : blockRatio P Q (quadGrad A c x₀) ≠ 1) :
    ¬ ConvergesQSuperlinearlyTo (cyclicSteepestDescent A c m x₀) (quadMinimizer A c) := by
  intro hQ
  apply not_tendsto_csdError_ratio_zero h hm hu0 hv0 hr0
  exact hQ.tendsto_dist_div_zero.congr fun k ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← quadError_def, ← quadError_def, ← csdError_def,
      ← csdError_def]

/-- Packaged sharp fixed-cycle asymptotics for two-spectrum cyclic steepest descent (`2 ≤ m`):
when both initial spectral blocks are nonzero and `blockRatio P Q (quadGrad A c x₀) ≠ 1`,
`s = |log r_0| > 0`, `‖e_k‖ > 0` for all `k` and `-log ‖e_k‖ > 0` eventually, every intra-cycle
phase `0 ≤ i < m` obeys the exact normalized logarithmic limit (`s / (ν - 1)` at `i = 0` and
`ν * s / (ν - 1)` for `1 ≤ i < m` with `ν = 2m - 1`), `log (-log ‖e_k‖) / k → log (2m - 1) / m`,
a parity subsequence of successive error ratios converges to `(b - a) / a > 0`, and Q-superlinear
convergence fails. -/
theorem prop_sharp_phase_decay (h : IsTwoSpectrumDecomp A P Q a b) (hm : 2 ≤ m)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (hr0 : blockRatio P Q (quadGrad A c x₀) ≠ 1) :
    let ν := 2 * (m : ℝ) - 1
    let s := |Real.log (blockRatio P Q (quadGrad A c x₀))|
    0 < s ∧ (∀ k : ℕ, 0 < ‖csdError A c m x₀ k‖) ∧
      (∀ᶠ k : ℕ in atTop, 0 < -Real.log ‖csdError A c m x₀ k‖) ∧
      (∀ i < m, Tendsto (fun ℓ : ℕ ↦ -Real.log ‖csdError A c m x₀ (m * ℓ + i)‖ / ν ^ ℓ)
        atTop (𝓝 (if i = 0 then s / (ν - 1) else ν * s / (ν - 1)))) ∧
      Tendsto (fun k : ℕ ↦ Real.log (-Real.log ‖csdError A c m x₀ k‖) / (k : ℝ))
        atTop (𝓝 (Real.log (2 * (m : ℝ) - 1) / (m : ℝ))) ∧
      (∃ p ∈ ({0, 1} : Set ℕ), Tendsto (fun j : ℕ ↦
        ‖csdError A c m x₀ (m * (2 * j + p) + 2)‖ /
          ‖csdError A c m x₀ (m * (2 * j + p) + 1)‖) atTop (𝓝 ((b - a) / a))) ∧
      ¬ ConvergesQSuperlinearlyTo (csdError A c m x₀) 0 ∧
      ¬ ConvergesQSuperlinearlyTo (cyclicSteepestDescent A c m x₀) (quadMinimizer A c) := by
  obtain ⟨p, hp, -, hlim⟩ := exists_parity_tendsto_csdError_ratio h hm hu0 hv0 hr0
  exact ⟨abs_log_blockRatio_pos hu0 hv0 hr0, norm_csdError_pos_of_mixed h (by omega) hu0 hv0,
    eventually_neg_log_csdError_pos h hm hu0 hv0 hr0,
    fun _ hi ↦ tendsto_phase_neg_log_csdError_div h hm hu0 hv0 hi,
    tendsto_log_neg_log_csdError_div h hm hu0 hv0 hr0, ⟨p, hp, hlim⟩,
    not_convergesQSuperlinearlyTo_csdError h hm hu0 hv0 hr0,
    not_convergesQSuperlinearlyTo_cyclicSteepestDescent h hm hu0 hv0 hr0⟩

/-- Eigenvalue-set corollary of `prop_sharp_phase_decay` for any real symmetric matrix `A` whose
set of eigenvalues on `EuclideanSpace ℝ ι` is `{a, b}` with `0 < a < b`. -/
theorem prop_sharp_phase_decay_of_eigenvalues (hSymm : A.IsSymm) (ha : 0 < a) (hab : a < b)
    (hSpec : {μ : ℝ | Module.End.HasEigenvalue (euclideanLin A) μ} = {a, b}) (hm : 2 ≤ m)
    (hu0 : euclideanLin (lagrangeProjLow A a b) (quadGrad A c x₀) ≠ 0)
    (hv0 : euclideanLin (lagrangeProjHigh A a b) (quadGrad A c x₀) ≠ 0)
    (hr0 : blockRatio (lagrangeProjLow A a b) (lagrangeProjHigh A a b) (quadGrad A c x₀) ≠ 1) :
    let ν := 2 * (m : ℝ) - 1
    let s := |Real.log
      (blockRatio (lagrangeProjLow A a b) (lagrangeProjHigh A a b) (quadGrad A c x₀))|
    0 < s ∧ (∀ k : ℕ, 0 < ‖csdError A c m x₀ k‖) ∧
      (∀ᶠ k : ℕ in atTop, 0 < -Real.log ‖csdError A c m x₀ k‖) ∧
      (∀ i < m, Tendsto (fun ℓ : ℕ ↦ -Real.log ‖csdError A c m x₀ (m * ℓ + i)‖ / ν ^ ℓ)
        atTop (𝓝 (if i = 0 then s / (ν - 1) else ν * s / (ν - 1)))) ∧
      Tendsto (fun k : ℕ ↦ Real.log (-Real.log ‖csdError A c m x₀ k‖) / (k : ℝ))
        atTop (𝓝 (Real.log (2 * (m : ℝ) - 1) / (m : ℝ))) ∧
      (∃ p ∈ ({0, 1} : Set ℕ), Tendsto (fun j : ℕ ↦
        ‖csdError A c m x₀ (m * (2 * j + p) + 2)‖ /
          ‖csdError A c m x₀ (m * (2 * j + p) + 1)‖) atTop (𝓝 ((b - a) / a))) ∧
      ¬ ConvergesQSuperlinearlyTo (csdError A c m x₀) 0 ∧
      ¬ ConvergesQSuperlinearlyTo (cyclicSteepestDescent A c m x₀) (quadMinimizer A c) :=
  prop_sharp_phase_decay (isTwoSpectrumDecomp_of_two_eigenvalues hSymm ha hab hSpec)
    hm hu0 hv0 hr0

end SubsequenceRatioAndNonQSuperlinear

section CriticalDoublyExponentialExponent

/-! ### Attainment and unimprovability of the critical doubly exponential exponent -/

section GenericDoublyExpBounds

private theorem eventually_le_doublyExp_of_tendsto_log_neg_log {u : ℕ → ℝ} {μ₀ μ C : ℝ}
    (hu_pos : ∀ k, 0 < u k) (hneg_log : ∀ᶠ k : ℕ in atTop, 0 < -Real.log (u k))
    (hlim : Tendsto (fun k : ℕ ↦ Real.log (-Real.log (u k)) / (k : ℝ)) atTop (𝓝 μ₀))
    (hμ : μ < μ₀) (hC : 0 < C) :
    ∀ᶠ k : ℕ in atTop, u k ≤ Real.exp (-C * Real.exp (μ * (k : ℝ))) := by
  set μ' := (μ + μ₀) / 2 with hμ'_def
  have hμ_lt : μ < μ' := by linarith [hμ'_def]
  have hμ'_lt : μ' < μ₀ := by linarith [hμ'_def]
  have hlin_atTop : Tendsto (fun k : ℕ ↦ (μ' - μ) * (k : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (sub_pos.mpr hμ_lt)
  filter_upwards [eventually_ge_atTop 1, hneg_log, hlim.eventually (Ioi_mem_nhds hμ'_lt),
    hlin_atTop.eventually (Ici_mem_atTop (Real.log C))] with k hk1 hnl hk_lim hk_lin
  have hlog_ge : μ' * (k : ℝ) ≤ Real.log (-Real.log (u k)) :=
    ((lt_div_iff₀ (Nat.cast_pos.mpr hk1)).mp hk_lim).le
  have hC_le : Real.log C + μ * (k : ℝ) ≤ μ' * (k : ℝ) := by
    have : Real.log C ≤ (μ' - μ) * (k : ℝ) := hk_lin; linarith
  have hexp_le : C * Real.exp (μ * (k : ℝ)) ≤ -Real.log (u k) := by
    calc C * Real.exp (μ * (k : ℝ))
        = Real.exp (Real.log C + μ * (k : ℝ)) := by rw [Real.exp_add, Real.exp_log hC]
      _ ≤ Real.exp (μ' * (k : ℝ)) := Real.exp_le_exp.mpr hC_le
      _ ≤ Real.exp (Real.log (-Real.log (u k))) := Real.exp_le_exp.mpr hlog_ge
      _ = -Real.log (u k) := Real.exp_log hnl
  exact (Real.log_le_iff_le_exp (hu_pos k)).mp (by linarith)

private theorem eventually_doublyExp_lt_of_tendsto_log_neg_log {u : ℕ → ℝ} {μ₀ μ C : ℝ}
    (hu_pos : ∀ k, 0 < u k) (hneg_log : ∀ᶠ k : ℕ in atTop, 0 < -Real.log (u k))
    (hlim : Tendsto (fun k : ℕ ↦ Real.log (-Real.log (u k)) / (k : ℝ)) atTop (𝓝 μ₀))
    (hμ : μ₀ < μ) (hC : 0 < C) :
    ∀ᶠ k : ℕ in atTop, Real.exp (-C * Real.exp (μ * (k : ℝ))) < u k := by
  set μ' := (μ₀ + μ) / 2 with hμ'_def
  have hμ₀_lt : μ₀ < μ' := by linarith [hμ'_def]
  have hμ'_lt : μ' < μ := by linarith [hμ'_def]
  have hlin_atTop : Tendsto (fun k : ℕ ↦ (μ - μ') * (k : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (sub_pos.mpr hμ'_lt)
  filter_upwards [eventually_ge_atTop 1, hneg_log, hlim.eventually (Iio_mem_nhds hμ₀_lt),
    hlin_atTop.eventually (Ioi_mem_atTop (-Real.log C))] with k hk1 hnl hk_lim hk_lin
  have hlog_lt : Real.log (-Real.log (u k)) < μ' * (k : ℝ) :=
    (div_lt_iff₀ (Nat.cast_pos.mpr hk1)).mp hk_lim
  have hC_gt : μ' * (k : ℝ) < Real.log C + μ * (k : ℝ) := by
    have : -Real.log C < (μ - μ') * (k : ℝ) := hk_lin; linarith
  have hexp_lt : -Real.log (u k) < C * Real.exp (μ * (k : ℝ)) := by
    calc -Real.log (u k) = Real.exp (Real.log (-Real.log (u k))) := (Real.exp_log hnl).symm
      _ < Real.exp (μ' * (k : ℝ)) := Real.exp_lt_exp.mpr hlog_lt
      _ < Real.exp (Real.log C + μ * (k : ℝ)) := Real.exp_lt_exp.mpr hC_gt
      _ = C * Real.exp (μ * (k : ℝ)) := by rw [Real.exp_add, Real.exp_log hC]
  exact (Real.lt_log_iff_exp_lt (hu_pos k)).mp (by linarith)

end GenericDoublyExpBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A P Q : Matrix ι ι ℝ} {a b : ℝ} {c : EuclideanSpace ℝ ι} {m : ℕ}
  {x₀ : EuclideanSpace ℝ ι}

/-- Attainment of every subcritical doubly exponential bound on cycle-boundary gradients: for every
`κ < log (2m - 1)` and `C > 0`, eventually `‖g_{mℓ}‖ ≤ exp (-C * exp (κ * ℓ))`. -/
theorem eventually_norm_csdGrad_cycle_le_doublyExp (h : IsTwoSpectrumDecomp A P Q a b) (hm : 2 ≤ m)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (hr0 : blockRatio P Q (quadGrad A c x₀) ≠ 1)
    {κ C : ℝ} (hκ : κ < Real.log (2 * (m : ℝ) - 1)) (hC : 0 < C) :
    ∀ᶠ ℓ : ℕ in atTop,
      ‖csdGrad A c m x₀ (m * ℓ)‖ ≤ Real.exp (-C * Real.exp (κ * (ℓ : ℝ))) := by
  have hm_pos : 0 < m := by omega
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hfull := eventually_le_doublyExp_of_tendsto_log_neg_log
    (norm_csdGrad_pos_of_mixed h hm_pos hu0 hv0) (eventually_neg_log_csdGrad_pos h hm hu0 hv0 hr0)
    (tendsto_log_neg_log_csdGrad_div h hm hu0 hv0 hr0) (div_lt_div_of_pos_right hκ hm_real_pos) hC
  refine ((tendsto_atTop_mono (fun ℓ ↦ Nat.le_mul_of_pos_left ℓ hm_pos) tendsto_id).eventually
    hfull).mono fun ℓ hℓ ↦ ?_
  rwa [show (κ / (m : ℝ)) * ((m * ℓ : ℕ) : ℝ) = κ * (ℓ : ℝ) by
    push_cast; field_simp [hm_real_pos.ne']] at hℓ

/-- Attainment of every subcritical doubly exponential bound on the full CSD error sequence: for
every `κ < log (2m - 1)` and `C > 0`, eventually `‖e_k‖ ≤ exp (-C * exp ((κ / m) * k))`. -/
theorem eventually_norm_csdError_le_doublyExp (h : IsTwoSpectrumDecomp A P Q a b) (hm : 2 ≤ m)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (hr0 : blockRatio P Q (quadGrad A c x₀) ≠ 1)
    {κ C : ℝ} (hκ : κ < Real.log (2 * (m : ℝ) - 1)) (hC : 0 < C) :
    ∀ᶠ k : ℕ in atTop,
      ‖csdError A c m x₀ k‖ ≤ Real.exp (-C * Real.exp ((κ / (m : ℝ)) * (k : ℝ))) := by
  have hm_pos : 0 < m := by omega
  exact eventually_le_doublyExp_of_tendsto_log_neg_log
    (norm_csdError_pos_of_mixed h hm_pos hu0 hv0) (eventually_neg_log_csdError_pos h hm hu0 hv0 hr0)
    (tendsto_log_neg_log_csdError_div h hm hu0 hv0 hr0)
    (div_lt_div_of_pos_right hκ (Nat.cast_pos.mpr hm_pos)) hC

/-- Unimprovability of the critical doubly exponential exponent on the CSD error sequence: for
every `κ > log (2m - 1)` and `C > 0`, eventually `exp (-C * exp ((κ / m) * k)) < ‖e_k‖`. -/
theorem eventually_doublyExp_lt_norm_csdError (h : IsTwoSpectrumDecomp A P Q a b) (hm : 2 ≤ m)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (hr0 : blockRatio P Q (quadGrad A c x₀) ≠ 1)
    {κ C : ℝ} (hκ : Real.log (2 * (m : ℝ) - 1) < κ) (hC : 0 < C) :
    ∀ᶠ k : ℕ in atTop,
      Real.exp (-C * Real.exp ((κ / (m : ℝ)) * (k : ℝ))) < ‖csdError A c m x₀ k‖ := by
  have hm_pos : 0 < m := by omega
  exact eventually_doublyExp_lt_of_tendsto_log_neg_log
    (norm_csdError_pos_of_mixed h hm_pos hu0 hv0) (eventually_neg_log_csdError_pos h hm hu0 hv0 hr0)
    (tendsto_log_neg_log_csdError_div h hm hu0 hv0 hr0)
    (div_lt_div_of_pos_right hκ (Nat.cast_pos.mpr hm_pos)) hC

/-- Unimprovability of the critical doubly exponential exponent on cycle-boundary gradients: for
every `κ > log (2m - 1)` and `C > 0`, eventually `exp (-C * exp (κ * ℓ)) < ‖g_{mℓ}‖`. -/
theorem eventually_doublyExp_lt_norm_csdGrad_cycle (h : IsTwoSpectrumDecomp A P Q a b)
    (hm : 2 ≤ m) (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0)
    (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (hr0 : blockRatio P Q (quadGrad A c x₀) ≠ 1)
    {κ C : ℝ} (hκ : Real.log (2 * (m : ℝ) - 1) < κ) (hC : 0 < C) :
    ∀ᶠ ℓ : ℕ in atTop,
      Real.exp (-C * Real.exp (κ * (ℓ : ℝ))) < ‖csdGrad A c m x₀ (m * ℓ)‖ := by
  have hm_pos : 0 < m := by omega
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hfull := eventually_doublyExp_lt_of_tendsto_log_neg_log
    (norm_csdGrad_pos_of_mixed h hm_pos hu0 hv0) (eventually_neg_log_csdGrad_pos h hm hu0 hv0 hr0)
    (tendsto_log_neg_log_csdGrad_div h hm hu0 hv0 hr0) (div_lt_div_of_pos_right hκ hm_real_pos) hC
  refine ((tendsto_atTop_mono (fun ℓ ↦ Nat.le_mul_of_pos_left ℓ hm_pos) tendsto_id).eventually
    hfull).mono fun ℓ hℓ ↦ ?_
  rwa [show (κ / (m : ℝ)) * ((m * ℓ : ℕ) : ℝ) = κ * (ℓ : ℝ) by
    push_cast; field_simp [hm_real_pos.ne']] at hℓ

end CriticalDoublyExponentialExponent

section PerUpdateCycleOptimality

/-! ### Optimality of cycle length `m = 2` for the per-update doubly exponential exponent -/

/-- Per-update doubly exponential exponent function `t ↦ log (2t - 1) / t`. -/
noncomputable def csdPerUpdateExponent (t : ℝ) : ℝ := Real.log (2 * t - 1) / t

theorem csdPerUpdateExponent_def (t : ℝ) :
    csdPerUpdateExponent t = Real.log (2 * t - 1) / t := rfl

private theorem six_div_five_lt_log_five : (6 / 5 : ℝ) < Real.log 5 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 5)]
  have hexp_lt_three : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpow : (Real.exp (6 / 5)) ^ 5 < (5 : ℝ) ^ 5 := by
    calc (Real.exp (6 / 5)) ^ 5 = Real.exp ((5 : ℕ) * (6 / 5 : ℝ)) := (Real.exp_nat_mul _ 5).symm
      _ = Real.exp ((6 : ℕ) * (1 : ℝ)) := by congr 1; norm_num
      _ = (Real.exp 1) ^ 6 := Real.exp_nat_mul 1 6
      _ < (3 : ℝ) ^ 6 := pow_lt_pow_left₀ hexp_lt_three (Real.exp_nonneg 1) (by norm_num)
      _ < (5 : ℝ) ^ 5 := by norm_num
  exact (pow_lt_pow_iff_left₀ (Real.exp_nonneg _) (by norm_num) (by norm_num : 5 ≠ 0)).mp hpow

private theorem hasDerivAt_csdPerUpdateExponent {t : ℝ} (ht : 3 ≤ t) :
    HasDerivAt csdPerUpdateExponent
      ((2 / (2 * t - 1) * t - Real.log (2 * t - 1)) / t ^ 2) t := by
  have ht_pos : 0 < t := by linarith
  have h2t_pos : 0 < 2 * t - 1 := by linarith
  have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x - 1) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const 1
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (2 * x - 1)) (2 / (2 * t - 1)) t := by
    have hcomp := (Real.hasDerivAt_log h2t_pos.ne').comp t hlin
    rwa [inv_mul_eq_div] at hcomp
  have hdiv := hlog.div (hasDerivAt_id t) ht_pos.ne'
  rwa [mul_one] at hdiv

/-- Strict antitonicity of `t ↦ log (2t - 1) / t` on `[3, ∞)`. -/
theorem strictAntiOn_csdPerUpdateExponent : StrictAntiOn csdPerUpdateExponent (Ici 3) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 3)
    (fun t ht ↦ (hasDerivAt_csdPerUpdateExponent ht).continuousAt.continuousWithinAt)
    fun t ht ↦ ?_
  have ht3 : (3 : ℝ) ≤ t := interior_subset ht
  rw [(hasDerivAt_csdPerUpdateExponent ht3).deriv]
  have ht_pos : 0 < t := by linarith
  have h2t_pos : 0 < 2 * t - 1 := by linarith
  have hfrac_le : 2 / (2 * t - 1) * t ≤ 6 / 5 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ h2t_pos (by norm_num : (0 : ℝ) < 5)]; linarith
  have hlog_ge : Real.log 5 ≤ Real.log (2 * t - 1) := Real.log_le_log (by norm_num) (by linarith)
  exact div_neg_of_neg_of_pos
    (sub_neg.mpr (lt_of_le_of_lt hfrac_le (lt_of_lt_of_le six_div_five_lt_log_five hlog_ge)))
    (sq_pos_of_pos ht_pos)

/-- Strict inequality `log 5 / 3 < log 3 / 2` comparing cycle lengths `m = 3` and `m = 2`. -/
theorem csdPerUpdateExponent_three_lt_two :
    csdPerUpdateExponent 3 < csdPerUpdateExponent 2 := by
  rw [csdPerUpdateExponent_def, csdPerUpdateExponent_def,
    show (2 : ℝ) * 3 - 1 = 5 by norm_num, show (2 : ℝ) * 2 - 1 = 3 by norm_num,
    div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 2),
    show Real.log 5 * 2 = Real.log ((5 : ℝ) ^ 2) by rw [Real.log_pow]; push_cast; ring,
    show Real.log 3 * 3 = Real.log ((3 : ℝ) ^ 3) by rw [Real.log_pow]; push_cast; ring]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- Among all integer cycle lengths `m ≥ 2`, the per-update doubly exponential exponent
`log (2m - 1) / m` is strictly largest at `m = 2`: for every `m ≥ 3`,
`csdPerUpdateExponent m < csdPerUpdateExponent 2`. -/
theorem csdPerUpdateExponent_lt_two_of_ge_three (m : ℕ) (hm : 3 ≤ m) :
    csdPerUpdateExponent (m : ℝ) < csdPerUpdateExponent 2 := by
  rcases eq_or_lt_of_le hm with rfl | hgt
  · exact csdPerUpdateExponent_three_lt_two
  · have hm_gt : (3 : ℝ) < (m : ℝ) := Nat.ofNat_lt_cast.mpr hgt
    exact lt_trans (strictAntiOn_csdPerUpdateExponent (le_refl (3 : ℝ)) hm_gt.le hm_gt)
      csdPerUpdateExponent_three_lt_two

end PerUpdateCycleOptimality

section BenchmarkFin4SharpRates

/-! ### Non-diagonal four-dimensional multiplicity-(2, 2) benchmark instantiation -/

/-- Non-degenerate four-dimensional initialization `(1, 1, 1, 1) ∈ EuclideanSpace ℝ (Fin 4)` for
`(bench4Hessian, bench4Rhs)` whose initial gradient `(1, 2, 2, 1)` has nonzero unequal spectral
block norms `‖P g_0‖ = 3` and `‖Q g_0‖ = 1` (`blockRatio = 3 ≠ 1`). -/
noncomputable def bench4SharpInit : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![(1 : ℝ), 1, 1, 1]

theorem bench4SharpInit_def : bench4SharpInit = WithLp.toLp 2 ![(1 : ℝ), 1, 1, 1] := rfl

/-- Exact lower-eigenspace initial gradient norm `‖bench4ProjLow g_0‖ = 3` at `bench4SharpInit`. -/
theorem norm_bench4ProjLow_grad_sharpInit :
    ‖euclideanLin bench4ProjLow (quadGrad bench4Hessian bench4Rhs bench4SharpInit)‖ = 3 := by
  set u := euclideanLin bench4ProjLow (quadGrad bench4Hessian bench4Rhs bench4SharpInit)
  have hsq : ‖u‖ ^ 2 = (3 : ℝ) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_dotProduct_ofLp]
    norm_num [u, quadGrad_def, euclideanLin_ofLp, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      bench4Hessian_def, bench4ProjHigh_def, bench4ProjLow_def, bench4Rhs_def, bench4SharpInit_def]
  exact (sq_eq_sq₀ (norm_nonneg u) (by norm_num)).mp hsq

/-- Exact upper-eigenspace initial gradient norm `‖bench4ProjHigh g_0‖ = 1` at
`bench4SharpInit`. -/
theorem norm_bench4ProjHigh_grad_sharpInit :
    ‖euclideanLin bench4ProjHigh (quadGrad bench4Hessian bench4Rhs bench4SharpInit)‖ = 1 := by
  set v := euclideanLin bench4ProjHigh (quadGrad bench4Hessian bench4Rhs bench4SharpInit)
  have hsq : ‖v‖ ^ 2 = (1 : ℝ) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_dotProduct_ofLp]
    norm_num [v, quadGrad_def, euclideanLin_ofLp, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      bench4Hessian_def, bench4ProjHigh_def, bench4ProjLow_def, bench4Rhs_def, bench4SharpInit_def]
  exact (sq_eq_sq₀ (norm_nonneg v) (by norm_num)).mp hsq

/-- Exact initial spectral block ratio `blockRatio = 3` at `bench4SharpInit`. -/
theorem blockRatio_bench4_sharpInit :
    blockRatio bench4ProjLow bench4ProjHigh
      (quadGrad bench4Hessian bench4Rhs bench4SharpInit) = 3 := by
  rw [blockRatio_def, norm_bench4ProjLow_grad_sharpInit, norm_bench4ProjHigh_grad_sharpInit,
    div_one]

/-- Non-membership in the equal-norm exceptional cone (`blockRatio ≠ 1`) at `bench4SharpInit`. -/
theorem blockRatio_bench4_sharpInit_ne_one :
    blockRatio bench4ProjLow bench4ProjHigh
      (quadGrad bench4Hessian bench4Rhs bench4SharpInit) ≠ 1 := by
  rw [blockRatio_bench4_sharpInit]; norm_num

theorem bench4_projLow_grad_sharpInit_ne_zero :
    euclideanLin bench4ProjLow (quadGrad bench4Hessian bench4Rhs bench4SharpInit) ≠ 0 := by
  refine norm_ne_zero_iff.mp ?_; rw [norm_bench4ProjLow_grad_sharpInit]; norm_num

theorem bench4_projHigh_grad_sharpInit_ne_zero :
    euclideanLin bench4ProjHigh (quadGrad bench4Hessian bench4Rhs bench4SharpInit) ≠ 0 := by
  refine norm_ne_zero_iff.mp ?_; rw [norm_bench4ProjHigh_grad_sharpInit]; norm_num

/-- Concrete instantiation of the sharp fixed-cycle asymptotics on the non-diagonal
four-dimensional multiplicity-$(2, 2)$ benchmark `(bench4Hessian, bench4Rhs, bench4SharpInit)` at
optimal cycle length `m = 2`:
- cycle-boundary errors obey `-log ‖e_{2ℓ}‖ / 3 ^ ℓ → log 3 / 2`,
- mid-cycle errors obey `-log ‖e_{2ℓ + 1}‖ / 3 ^ ℓ → 3 * log 3 / 2`,
- the per-update doubly exponential exponent is `log (-log ‖e_k‖) / k → log 3 / 2`,
- along even cycles `2j`, `‖e_{4j + 2}‖ / ‖e_{4j + 1}‖ → 3 / 2`, and
- `cyclicSteepestDescent bench4Hessian bench4Rhs 2 bench4SharpInit` does not converge
  Q-superlinearly to `quadMinimizer bench4Hessian bench4Rhs`. -/
theorem bench4_sharp_phase_asymptotics :
    Tendsto (fun ℓ : ℕ ↦
        -Real.log ‖csdError bench4Hessian bench4Rhs 2 bench4SharpInit (2 * ℓ)‖ / (3 : ℝ) ^ ℓ)
      atTop (𝓝 (Real.log 3 / 2)) ∧
    Tendsto (fun ℓ : ℕ ↦
        -Real.log ‖csdError bench4Hessian bench4Rhs 2 bench4SharpInit (2 * ℓ + 1)‖ / (3 : ℝ) ^ ℓ)
      atTop (𝓝 (3 * Real.log 3 / 2)) ∧
    Tendsto (fun k : ℕ ↦
        Real.log (-Real.log ‖csdError bench4Hessian bench4Rhs 2 bench4SharpInit k‖) / (k : ℝ))
      atTop (𝓝 (Real.log 3 / 2)) ∧
    Tendsto (fun j : ℕ ↦
        ‖csdError bench4Hessian bench4Rhs 2 bench4SharpInit (4 * j + 2)‖ /
          ‖csdError bench4Hessian bench4Rhs 2 bench4SharpInit (4 * j + 1)‖)
      atTop (𝓝 (3 / 2 : ℝ)) ∧
    ¬ ConvergesQSuperlinearlyTo
        (cyclicSteepestDescent bench4Hessian bench4Rhs 2 bench4SharpInit)
        (quadMinimizer bench4Hessian bench4Rhs) := by
  have hm : 2 ≤ (2 : ℕ) := le_rfl
  have hu0 := bench4_projLow_grad_sharpInit_ne_zero
  have hv0 := bench4_projHigh_grad_sharpInit_ne_zero
  have hr0 := blockRatio_bench4_sharpInit_ne_one
  have hν : 2 * ((2 : ℕ) : ℝ) - 1 = 3 := by norm_num
  have hs : |Real.log (blockRatio bench4ProjLow bench4ProjHigh
      (quadGrad bench4Hessian bench4Rhs bench4SharpInit))| = Real.log 3 := by
    rw [blockRatio_bench4_sharpInit, abs_of_pos (Real.log_pos (by norm_num))]
  have hp0 := tendsto_phase_neg_log_csdError_div_zero isTwoSpectrumDecomp_bench4 hm hu0 hv0
  have hp1 := tendsto_phase_neg_log_csdError_div_of_pos isTwoSpectrumDecomp_bench4 hm hu0 hv0
    (i := 1) le_rfl (by norm_num)
  have hexp := tendsto_log_neg_log_csdError_div isTwoSpectrumDecomp_bench4 hm hu0 hv0 hr0
  have hsub := tendsto_csdError_ratio_subseq isTwoSpectrumDecomp_bench4 hm hu0 hv0 hr0
  have hnotQ :=
    not_convergesQSuperlinearlyTo_cyclicSteepestDescent isTwoSpectrumDecomp_bench4 hm hu0 hv0 hr0
  dsimp only at hp0 hp1 hsub
  rw [hν, show (3 : ℝ) - 1 = 2 by norm_num, hs] at hp0 hp1
  rw [hν, Nat.cast_ofNat] at hexp
  have hr_gt : 1 < blockRatio bench4ProjLow bench4ProjHigh
      (quadGrad bench4Hessian bench4Rhs bench4SharpInit) := by
    rw [blockRatio_bench4_sharpInit]; norm_num
  simp only [hr_gt, ↓reduceIte, show ((5 : ℝ) - 2) / 2 = 3 / 2 by norm_num] at hsub
  refine ⟨hp0, hp1, hexp, hsub.congr fun j ↦ ?_, hnotQ⟩
  rw [show 2 * (2 * j + 0) = 4 * j by omega]

end BenchmarkFin4SharpRates

end Papers.arxiv_2610_15335
