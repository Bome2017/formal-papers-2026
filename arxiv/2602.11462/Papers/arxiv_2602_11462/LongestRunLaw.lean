module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ying Wai Lee, "Quantitative longest-run laws for
partial quotients", arXiv:2602.11462 (v1), https://arxiv.org/abs/2602.11462. Original paper
copyright (c) 2026 Ying Wai Lee, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2602_11462/README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2602_11462.LongestRunProcess

import Mathlib.Analysis.PSeries

/-!
# Quantitative Almost-Sure Longest-Run Laws for Mixing Symbolic Processes

This file formalizes the general quantitative longest-run theorem and its proof for measure-
preserving symbolic processes from Ying Wai Lee, *Quantitative longest-run laws for partial
quotients* (`arXiv:2602.11462v1`). Under exponential $\psi$-mixing with a gap and exponential
scaling of constant-word cylinder events with base $\rho > 1$, we establish almost-sure eventual
two-sided additive double-logarithmic error bounds around the centering scale
$b_{n, \rho} = \frac{\log n}{2 \log \rho}$ for both the fixed-symbol longest-run statistic
$L_n(\omega, m_*)$ and (under a uniform summed cylinder bound over a countable alphabet) the
maximised longest-run statistic $R_n(\omega)$, together with the resulting first-order logarithmic
ratio laws.

## Main declarations

- `Papers.arxiv_2602_11462.longestRunCenter`, `Papers.arxiv_2602_11462.longestRunCenter_def`,
  `Papers.arxiv_2602_11462.longestRunCenter_zero`,
  `Papers.arxiv_2602_11462.longestRunCenter_one`,
  `Papers.arxiv_2602_11462.rpow_neg_two_mul_longestRunCenter`: the logarithmic centering scale
  $b_{n, \rho} = \frac{\log n}{2 \log \rho}$ and the identity $\rho^{-2 b_{n, \rho}} = n^{-1}$.
- `Papers.arxiv_2602_11462.ae_eventually_abs_longestRun_sub_le_of_ge_three`,
  `Papers.arxiv_2602_11462.ae_eventually_abs_longestRun_sub_le`: almost-sure eventual two-sided
  double-logarithmic concentration bound for the fixed-symbol longest-run statistic `longestRun`.
- `Papers.arxiv_2602_11462.ae_eventually_abs_maxLongestRun_sub_le_of_ge_three`,
  `Papers.arxiv_2602_11462.ae_eventually_abs_maxLongestRun_sub_le`: almost-sure eventual
  two-sided double-logarithmic concentration bound for the maximised longest-run statistic
  `maxLongestRun`.
- `Papers.arxiv_2602_11462.ae_tendsto_longestRun_div_log`,
  `Papers.arxiv_2602_11462.ae_tendsto_maxLongestRun_div_log`: almost-sure convergence of
  $L_n(\omega, m_*) / (\log n / \log \rho)$ and $R_n(\omega) / (\log n / \log \rho)$ to $1 / 2$.

## Source correspondence

- Section 4 (line 199): `Papers.arxiv_2602_11462.longestRunCenter`,
  `Papers.arxiv_2602_11462.rpow_neg_two_mul_longestRunCenter`.
- Section 3 (`\label{thm: 1}`, lines 155–172) and Section 4 (`\label{eq: abstract-upper-L}`,
  lines 194–351):
  `Papers.arxiv_2602_11462.ae_eventually_abs_longestRun_sub_le_of_ge_three`,
  `Papers.arxiv_2602_11462.ae_eventually_abs_longestRun_sub_le`,
  `Papers.arxiv_2602_11462.ae_eventually_abs_maxLongestRun_sub_le_of_ge_three`,
  `Papers.arxiv_2602_11462.ae_eventually_abs_maxLongestRun_sub_le`.
- Section 2 (`\label{eq:first-order-L}`, `\label{eq:first-order-R}` abstract counterparts):
  `Papers.arxiv_2602_11462.ae_tendsto_longestRun_div_log`,
  `Papers.arxiv_2602_11462.ae_tendsto_maxLongestRun_div_log`.

## Formalization Notes

None.
-/

public section

open Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2602_11462

open MeasureTheory

/-! ### Logarithmic centering scale -/

section CenteringScale

/-- The logarithmic centering scale $b_{n, \rho} = \frac{\log n}{2 \log \rho}$ for longest-run
statistics with exponential cylinder base `ρ`. -/
noncomputable def longestRunCenter (n : ℕ) (ρ : ℝ) : ℝ :=
  Real.log n / (2 * Real.log ρ)

theorem longestRunCenter_def (n : ℕ) (ρ : ℝ) :
    longestRunCenter n ρ = Real.log n / (2 * Real.log ρ) := by
  rfl

@[simp, grind =]
theorem longestRunCenter_zero (ρ : ℝ) :
    longestRunCenter 0 ρ = 0 := by
  simp [longestRunCenter_def]

@[simp, grind =]
theorem longestRunCenter_one (ρ : ℝ) :
    longestRunCenter 1 ρ = 0 := by
  simp [longestRunCenter_def]

/-- For `n ≥ 1` and `ρ > 1`, raising `ρ` to `-2 * longestRunCenter n ρ` recovers `(n : ℝ)⁻¹`. -/
theorem rpow_neg_two_mul_longestRunCenter {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (hρ : 1 < ρ) :
    ρ ^ (-(2 * longestRunCenter n ρ)) = (n : ℝ)⁻¹ := by
  have hρ_pos : 0 < ρ := by linarith
  have hlogρ_ne : Real.log ρ ≠ 0 := (Real.log_pos hρ).ne'
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [longestRunCenter_def, Real.rpow_def_of_pos hρ_pos]
  have hexp : Real.log ρ * -(2 * (Real.log (n : ℝ) / (2 * Real.log ρ))) = -Real.log (n : ℝ) := by
    field_simp [hlogρ_ne]
  rw [hexp, Real.exp_neg, Real.exp_log hn_pos]

end CenteringScale

/-! ### Analytic and Borel–Cantelli helpers -/

section Helpers

private lemma ae_eventually_notMem_of_summable_measureReal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {E : ℕ → Set Ω} {g : ℕ → ℝ} (hg : Summable g)
    {J : ℕ} (hbound : ∀ j ≥ J, μ.real (E j) ≤ g j) :
    ∀ᵐ ω ∂μ, ∃ j₀ : ℕ, ∀ j ≥ j₀, ω ∉ E j := by
  have hg_shift : Summable (fun m : ℕ ↦ g (m + J)) := (summable_nat_add_iff J).mpr hg
  have hg_nonneg : ∀ m : ℕ, 0 ≤ g (m + J) := fun m ↦
    measureReal_nonneg.trans (hbound (m + J) (Nat.le_add_left J m))
  have htsum_ne_top : (∑' m : ℕ, μ (E (m + J))) ≠ ⊤ := by
    have hle : (∑' m : ℕ, μ (E (m + J))) ≤ ∑' m : ℕ, ENNReal.ofReal (g (m + J)) := by
      refine tsum_le_tsum fun m ↦ ?_
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ (E (m + J)))]
      exact ENNReal.ofReal_le_ofReal (hbound (m + J) (Nat.le_add_left J m))
    have hfin : (∑' m : ℕ, ENNReal.ofReal (g (m + J))) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hg_nonneg hg_shift]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hfin hle
  have hae : ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, ω ∉ E (m + J) := ae_eventually_notMem htsum_ne_top
  filter_upwards [hae] with ω hω
  rw [eventually_atTop] at hω
  obtain ⟨M, hM⟩ := hω
  refine ⟨M + J, fun j hj ↦ ?_⟩
  have heq : j = (j - J) + J := by omega
  rw [heq]
  exact hM (j - J) (by omega)

private lemma rpow_two_mul_div_log_eq {ρ : ℝ} (hρ : 1 < ρ) {j : ℕ} (hj : 1 ≤ j) (a : ℝ) :
    ρ ^ (2 * a * Real.log (j : ℝ) / Real.log ρ) = (j : ℝ) ^ (2 * a) := by
  have hρ_pos : 0 < ρ := by linarith
  have hlogρ_ne : Real.log ρ ≠ 0 := (Real.log_pos hρ).ne'
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.rpow_def_of_pos hρ_pos, Real.rpow_def_of_pos hj_pos]
  congr 1
  field_simp [hlogρ_ne]

private lemma summable_stretched_exp {α₀ δ : ℝ} (hα₀ : 0 < α₀) (hδ : 0 < δ) :
    Summable (fun j : ℕ ↦ Real.exp (-(α₀ * (j : ℝ) ^ δ))) := by
  let m : ℕ := ⌈2 / δ⌉₊ + 1
  have hm_ge_two : 2 ≤ δ * (m : ℝ) := by
    have hceil : 2 / δ ≤ (⌈2 / δ⌉₊ : ℝ) := Nat.le_ceil (2 / δ)
    have hm_gt : 2 / δ ≤ (m : ℝ) := by
      calc
        2 / δ ≤ (⌈2 / δ⌉₊ : ℝ) := hceil
        _ ≤ (⌈2 / δ⌉₊ : ℝ) + 1 := by linarith
        _ = (m : ℝ) := by simp [m]
    have hm_mul : 2 ≤ (m : ℝ) * δ := (div_le_iff₀ hδ).mp hm_gt
    linarith
  have hp_gt_one : 1 < δ * (m : ℝ) := by linarith
  have hbase : Summable (fun j : ℕ ↦ (((j : ℝ) ^ (δ * (m : ℝ)))⁻¹)) :=
    Real.summable_nat_rpow_inv.mpr hp_gt_one
  have hmaj : Summable (fun j : ℕ ↦ ((m.factorial : ℝ) / α₀ ^ m) * ((j : ℝ) ^ (δ * (m : ℝ)))⁻¹) :=
    hbase.mul_left _
  rw [← summable_nat_add_iff 1] at hmaj ⊢
  refine Summable.of_nonneg_of_le (fun k ↦ (Real.exp_pos _).le) (fun k ↦ ?_) hmaj
  set j : ℕ := k + 1
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  set x : ℝ := α₀ * (j : ℝ) ^ δ
  have hx_pos : 0 < x := mul_pos hα₀ (Real.rpow_pos_of_pos hj_pos δ)
  have hfact_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hpow_le : x ^ m / (m.factorial : ℝ) ≤ Real.exp x :=
    Real.pow_div_factorial_le_exp x hx_pos.le m
  have hdiv_pos : 0 < x ^ m / (m.factorial : ℝ) := div_pos (pow_pos hx_pos m) hfact_pos
  have hinv : (Real.exp x)⁻¹ ≤ (m.factorial : ℝ) / x ^ m := by
    simpa [inv_div] using inv_anti₀ hdiv_pos hpow_le
  rw [Real.exp_neg]
  calc
    (Real.exp x)⁻¹ ≤ (m.factorial : ℝ) / x ^ m := hinv
    _ = ((m.factorial : ℝ) / α₀ ^ m) * (((j : ℝ) ^ δ) ^ m)⁻¹ := by
      simp only [x, mul_pow, div_eq_mul_inv, mul_inv, mul_assoc]
    _ = ((m.factorial : ℝ) / α₀ ^ m) * ((j : ℝ) ^ (δ * (m : ℝ)))⁻¹ := by
      rw [← Real.rpow_natCast ((j : ℝ) ^ δ) m, ← Real.rpow_mul hj_pos.le δ (m : ℝ)]

private lemma nat_sq_le_two_mul_two_pow : ∀ j : ℕ, j ^ 2 ≤ 2 * 2 ^ j
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | j + 4 => by
    have ih : (j + 3) ^ 2 ≤ 2 * 2 ^ (j + 3) := nat_sq_le_two_mul_two_pow (j + 3)
    have hstep : (j + 4) ^ 2 ≤ 2 * (j + 3) ^ 2 := by
      calc
        (j + 4) ^ 2 = j * j + 8 * j + 16 := by ring
        _ ≤ 2 * (j * j + 6 * j + 9) := by omega
        _ = 2 * (j + 3) ^ 2 := by ring
    calc
      (j + 4) ^ 2 ≤ 2 * (j + 3) ^ 2 := hstep
      _ ≤ 2 * (2 * 2 ^ (j + 3)) := by omega
      _ = 2 * 2 ^ (j + 4) := by ring

end Helpers

/-! ### Dyadic upper bounds and interpolation -/

section UpperBounds

private noncomputable def upperRunThreshold (ρ c₁ : ℝ) (j : ℕ) : ℕ :=
  ⌈longestRunCenter (2 ^ j) ρ + c₁ * Real.log (j : ℝ) / Real.log ρ⌉₊

private lemma one_le_upperRunThreshold {ρ c₁ : ℝ} (hρ : 1 < ρ) (hc₁ : 0 < c₁) {j : ℕ}
    (hj : 1 ≤ j) : 1 ≤ upperRunThreshold ρ c₁ j := by
  have hlogρ : 0 < Real.log ρ := Real.log_pos hρ
  have h2 : 2 ≤ 2 ^ j := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hj)
  have hpow_gt : (1 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < 2 ^ j)
  have hcenter_pos : 0 < longestRunCenter (2 ^ j) ρ := by
    rw [longestRunCenter_def]; exact div_pos (Real.log_pos hpow_gt) (by linarith)
  have hterm_nonneg : 0 ≤ c₁ * Real.log (j : ℝ) / Real.log ρ :=
    div_nonneg (mul_nonneg hc₁.le (Real.log_nonneg (by exact_mod_cast hj))) hlogρ.le
  exact Nat.ceil_pos.mpr (by linarith)

private lemma dyadic_zpow_upperRunThreshold_le {ρ c₁ : ℝ} (hρ : 1 < ρ) {j : ℕ} (hj : 1 ≤ j) :
    ((2 ^ j : ℕ) : ℝ) * ρ ^ (-(2 * (upperRunThreshold ρ c₁ j : ℤ))) ≤
      ((j : ℝ) ^ (2 * c₁))⁻¹ := by
  have hρ_pos : 0 < ρ := by linarith
  have hk_ge :
      longestRunCenter (2 ^ j) ρ + c₁ * Real.log (j : ℝ) / Real.log ρ ≤
        (upperRunThreshold ρ c₁ j : ℝ) :=
    Nat.le_ceil _
  have hexp_le :
      -(2 * (upperRunThreshold ρ c₁ j : ℝ)) ≤
        -(2 * longestRunCenter (2 ^ j) ρ) + (2 * (-c₁) * Real.log (j : ℝ) / Real.log ρ) := by
    have hdiv_eq :
        2 * (-c₁) * Real.log (j : ℝ) / Real.log ρ =
          -(2 * (c₁ * Real.log (j : ℝ) / Real.log ρ)) := by ring
    linarith
  have hzpow :
      ρ ^ (-(2 * (upperRunThreshold ρ c₁ j : ℤ))) =
        ρ ^ (-(2 * (upperRunThreshold ρ c₁ j : ℝ))) := by
    rw [← Real.rpow_intCast]
    congr 1
    push_cast
    ring
  have hrpow_le :
      ρ ^ (-(2 * (upperRunThreshold ρ c₁ j : ℤ))) ≤
        ρ ^ (-(2 * longestRunCenter (2 ^ j) ρ)) *
          ρ ^ (2 * (-c₁) * Real.log (j : ℝ) / Real.log ρ) := by
    rw [hzpow, ← Real.rpow_add hρ_pos]
    exact Real.rpow_le_rpow_of_exponent_le hρ.le hexp_le
  have hpow_ge_one : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
  rw [rpow_neg_two_mul_longestRunCenter hpow_ge_one hρ,
    rpow_two_mul_div_log_eq hρ hj (-c₁)] at hrpow_le
  have hrpow_neg : (j : ℝ) ^ (2 * (-c₁)) = ((j : ℝ) ^ (2 * c₁))⁻¹ := by
    have heq : 2 * (-c₁) = -(2 * c₁) := by ring
    rw [heq, Real.rpow_neg (Nat.cast_nonneg j)]
  rw [hrpow_neg] at hrpow_le
  have h2j_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
  calc
    ((2 ^ j : ℕ) : ℝ) * ρ ^ (-(2 * (upperRunThreshold ρ c₁ j : ℤ)))
      ≤ ((2 ^ j : ℕ) : ℝ) * (((2 ^ j : ℕ) : ℝ)⁻¹ * ((j : ℝ) ^ (2 * c₁))⁻¹) :=
        mul_le_mul_of_nonneg_left hrpow_le h2j_pos.le
    _ = ((j : ℝ) ^ (2 * c₁))⁻¹ := by
        rw [← mul_assoc, mul_inv_cancel₀ h2j_pos.ne', one_mul]

private lemma ae_eventually_longestRun_pow_two_lt {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [MeasurableSpace α] [MeasurableSingletonClass α]
    {T : Ω → Ω} {X : Ω → α} {ρ : ℝ} {mStar : α} {c₁ : ℝ}
    (hT : MeasurePreserving T μ μ) (hX : Measurable X) (hρ : 1 < ρ)
    (hScale : HasConstCylinderScale μ T X ρ mStar) (hc₁ : 1 / 2 < c₁) :
    ∀ᵐ ω ∂μ, ∃ j₀ : ℕ, ∀ j ≥ j₀, longestRun T X (2 ^ j) mStar ω < upperRunThreshold ρ c₁ j := by
  obtain ⟨cMinus, _, cPlus, hcPlus_pos, hScale_bound⟩ := hasConstCylinderScale_iff.mp hScale
  have hc₁_pos : 0 < c₁ := by linarith
  have hsum : Summable (fun j : ℕ ↦ cPlus * ((j : ℝ) ^ (2 * c₁))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 2 * c₁)).mul_left cPlus
  have hbound : ∀ j ≥ 1,
      μ.real {ω : Ω | upperRunThreshold ρ c₁ j ≤ longestRun T X (2 ^ j) mStar ω} ≤
        cPlus * ((j : ℝ) ^ (2 * c₁))⁻¹ := by
    intro j hj
    have hk : 1 ≤ upperRunThreshold ρ c₁ j := one_le_upperRunThreshold hρ hc₁_pos hj
    have hcyl := (hScale_bound (upperRunThreshold ρ c₁ j) hk).2
    calc
      μ.real {ω : Ω | upperRunThreshold ρ c₁ j ≤ longestRun T X (2 ^ j) mStar ω}
        ≤ ((2 ^ j : ℕ) : ℝ) * μ.real (constCylinder T X (upperRunThreshold ρ c₁ j) mStar) :=
          measureReal_longestRun_ge_le hT hX (2 ^ j) mStar hk
      _ ≤ ((2 ^ j : ℕ) : ℝ) * (cPlus * ρ ^ (-(2 * (upperRunThreshold ρ c₁ j : ℤ)))) :=
          mul_le_mul_of_nonneg_left hcyl (Nat.cast_nonneg _)
      _ = cPlus * (((2 ^ j : ℕ) : ℝ) * ρ ^ (-(2 * (upperRunThreshold ρ c₁ j : ℤ)))) := by ring
      _ ≤ cPlus * ((j : ℝ) ^ (2 * c₁))⁻¹ :=
          mul_le_mul_of_nonneg_left (dyadic_zpow_upperRunThreshold_le hρ hj) hcPlus_pos.le
  filter_upwards [ae_eventually_notMem_of_summable_measureReal hsum hbound] with ω ⟨j₀, hj₀⟩
  exact ⟨j₀, fun j hj ↦ Nat.lt_of_not_ge (hj₀ j hj)⟩

private lemma ae_eventually_maxLongestRun_pow_two_lt {Ω α : Type*} [Countable α]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [MeasurableSpace α]
    [MeasurableSingletonClass α] {T : Ω → Ω} {X : Ω → α} {ρ c₁ : ℝ}
    (hT : MeasurePreserving T μ μ) (hX : Measurable X) (hρ : 1 < ρ)
    (hSum : HasSummedConstCylinderBound μ T X ρ) (hc₁ : 1 / 2 < c₁) :
    ∀ᵐ ω ∂μ, ∃ j₀ : ℕ, ∀ j ≥ j₀, maxLongestRun T X (2 ^ j) ω < upperRunThreshold ρ c₁ j := by
  obtain ⟨C₁, hC₁_pos, hSum_bound⟩ := hasSummedConstCylinderBound_iff.mp hSum
  have hc₁_pos : 0 < c₁ := by linarith
  have hsum : Summable (fun j : ℕ ↦ C₁ * ((j : ℝ) ^ (2 * c₁))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 2 * c₁)).mul_left C₁
  have hbound : ∀ j ≥ 1,
      μ.real {ω : Ω | upperRunThreshold ρ c₁ j ≤ maxLongestRun T X (2 ^ j) ω} ≤
        C₁ * ((j : ℝ) ^ (2 * c₁))⁻¹ := by
    intro j hj
    have hk : 1 ≤ upperRunThreshold ρ c₁ j := one_le_upperRunThreshold hρ hc₁_pos hj
    have hcyl := (hSum_bound (upperRunThreshold ρ c₁ j) hk).2
    calc
      μ.real {ω : Ω | upperRunThreshold ρ c₁ j ≤ maxLongestRun T X (2 ^ j) ω}
        ≤ ((2 ^ j : ℕ) : ℝ) *
            ∑' m : α, μ.real (constCylinder T X (upperRunThreshold ρ c₁ j) m) :=
          measureReal_maxLongestRun_ge_le hT hX (2 ^ j) hk
      _ ≤ ((2 ^ j : ℕ) : ℝ) * (C₁ * ρ ^ (-(2 * (upperRunThreshold ρ c₁ j : ℤ)))) :=
          mul_le_mul_of_nonneg_left hcyl (Nat.cast_nonneg _)
      _ = C₁ * (((2 ^ j : ℕ) : ℝ) * ρ ^ (-(2 * (upperRunThreshold ρ c₁ j : ℤ)))) := by ring
      _ ≤ C₁ * ((j : ℝ) ^ (2 * c₁))⁻¹ :=
          mul_le_mul_of_nonneg_left (dyadic_zpow_upperRunThreshold_le hρ hj) hC₁_pos.le
  filter_upwards [ae_eventually_notMem_of_summable_measureReal hsum hbound] with ω ⟨j₀, hj₀⟩
  exact ⟨j₀, fun j hj ↦ Nat.lt_of_not_ge (hj₀ j hj)⟩

private lemma interpolate_dyadic_upper {f : ℕ → ℕ} (hf : Monotone f) {ρ c₁ : ℝ} (hρ : 1 < ρ)
    (hc₁ : 0 < c₁) {j₀ : ℕ} (hdyadic : ∀ j ≥ j₀, f (2 ^ j) < upperRunThreshold ρ c₁ j) :
    ∃ (C_up : ℝ) (N_up : ℕ), ∀ n ≥ N_up,
      (f n : ℝ) - longestRunCenter n ρ ≤ c₁ * Real.log (Real.log (n : ℝ)) / Real.log ρ + C_up := by
  have hlogρ : 0 < Real.log ρ := Real.log_pos hρ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1 + Real.log 2 / (2 * Real.log ρ) +
      (Real.log 2 - Real.log (Real.log 2)) * c₁ / Real.log ρ,
    max 4 (2 ^ j₀), fun n hn ↦ ?_⟩
  have hn4 : 4 ≤ n := (le_max_left 4 (2 ^ j₀)).trans hn
  have hnj₀ : 2 ^ j₀ ≤ n := (le_max_right 4 (2 ^ j₀)).trans hn
  set j : ℕ := Nat.log 2 n
  have hj_ge_j₀ : j₀ ≤ j :=
    (Nat.log_pow (by decide : 1 < 2) j₀).symm.trans_le (Nat.log_mono_right hnj₀)
  have hj_ge_one : 1 ≤ j :=
    (Nat.log_pow (by decide : 1 < 2) 1).symm.trans_le (Nat.log_mono_right (by omega : 2 ^ 1 ≤ n))
  have hpow_le : 2 ^ j ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hn_lt_pow : n < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hfn_lt : f n < upperRunThreshold ρ c₁ (j + 1) :=
    (hf hn_lt_pow.le).trans_lt (hdyadic (j + 1) (by omega))
  have hfn_le_real :
      (f n : ℝ) ≤
        longestRunCenter (2 ^ (j + 1)) ρ + c₁ * Real.log ((j + 1 : ℕ) : ℝ) / Real.log ρ + 1 := by
    have hlt : (f n : ℝ) <
        longestRunCenter (2 ^ (j + 1)) ρ + c₁ * Real.log ((j + 1 : ℕ) : ℝ) / Real.log ρ :=
      Nat.lt_ceil.mp hfn_lt
    linarith
  have hjlog2_le : (j : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    simpa [Nat.cast_pow, Real.log_pow] using
      Real.log_le_log (by positivity) (by exact_mod_cast hpow_le : ((2 ^ j : ℕ) : ℝ) ≤ (n : ℝ))
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hcenter_le :
      longestRunCenter (2 ^ (j + 1)) ρ ≤ longestRunCenter n ρ + Real.log 2 / (2 * Real.log ρ) := by
    rw [longestRunCenter_def, longestRunCenter_def]
    have hlog_pow : Real.log ((2 ^ (j + 1) : ℕ) : ℝ) = ((j : ℝ) + 1) * Real.log 2 := by
      simp [Nat.cast_pow, Real.log_pow]
    rw [hlog_pow, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hlog_j1_le :
      Real.log ((j + 1 : ℕ) : ℝ) ≤
        Real.log (Real.log (n : ℝ)) + (Real.log 2 - Real.log (Real.log 2)) := by
    have hj_ge_one_real : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_ge_one
    have hj_le_div : (j : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := (le_div_iff₀ hlog2).mpr hjlog2_le
    have hj1_le : ((j + 1 : ℕ) : ℝ) ≤ (2 / Real.log 2) * Real.log (n : ℝ) := by
      push_cast
      calc
        (j : ℝ) + 1 ≤ 2 * (Real.log (n : ℝ) / Real.log 2) := by linarith
        _ = (2 / Real.log 2) * Real.log (n : ℝ) := by ring
    have hcoef_pos : 0 < 2 / Real.log 2 := div_pos (by norm_num) hlog2
    calc
      Real.log ((j + 1 : ℕ) : ℝ) ≤ Real.log ((2 / Real.log 2) * Real.log (n : ℝ)) :=
        Real.log_le_log (by positivity) hj1_le
      _ = Real.log (2 / Real.log 2) + Real.log (Real.log (n : ℝ)) :=
        Real.log_mul hcoef_pos.ne' hlogn_pos.ne'
      _ = Real.log (Real.log (n : ℝ)) + (Real.log 2 - Real.log (Real.log 2)) := by
        rw [Real.log_div (by norm_num) hlog2.ne']; ring
  have hsecond_le :
      c₁ * Real.log ((j + 1 : ℕ) : ℝ) / Real.log ρ ≤
        c₁ * Real.log (Real.log (n : ℝ)) / Real.log ρ +
          (Real.log 2 - Real.log (Real.log 2)) * c₁ / Real.log ρ := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by nlinarith) hlogρ.le
  linarith

end UpperBounds

/-! ### Separated-blocks mixing lower bounds and interpolation -/

section LowerBounds

private noncomputable def lowerRunThreshold (ρ c₁ : ℝ) (j : ℕ) : ℕ :=
  ⌊longestRunCenter (2 ^ j) ρ - c₁ * Real.log (j : ℝ) / Real.log ρ⌋₊

private noncomputable def mixGap (θ : ℝ) (j : ℕ) : ℕ :=
  ⌈-(Real.log ((2 ^ j : ℕ) : ℝ) / Real.log θ)⌉₊

private lemma measureReal_avoidBlocks_le_pow {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [MeasurableSpace α] [MeasurableSingletonClass α]
    {T : Ω → Ω} {X : Ω → α} {mStar : α} {C₀ θ : ℝ} {k g : ℕ}
    (hT : MeasurePreserving T μ μ) (hX : Measurable X) (hk : 1 ≤ k) (hg : 1 ≤ g)
    (hgap : C₀ * θ ^ g ≤ 1 / 2)
    (hMix_bound :
      ∀ R ≥ 1, ∀ g' ≥ 1, ∀ A B : Set Ω,
        MeasurableSet[headProcessSigma T X R] A →
        MeasurableSet[tailProcessSigma T X (R + g' + 1)] B →
        |μ.real (A ∩ B) - μ.real A * μ.real B| ≤ C₀ * θ ^ g' * μ.real A * μ.real B) :
    ∀ r : ℕ,
      μ.real (⋂ s ∈ Finset.range r, (T^[s * (k + g)] ⁻¹' constCylinder T X k mStar)ᶜ) ≤
        (1 - μ.real (constCylinder T X k mStar) / 2) ^ r := by
  set ℓ : ℕ := k + g
  set B : ℕ → Set Ω := fun s ↦ T^[s * ℓ] ⁻¹' constCylinder T X k mStar
  set A : ℕ → Set Ω := fun r ↦ ⋂ s ∈ Finset.range r, (B s)ᶜ
  set p : ℝ := μ.real (constCylinder T X k mStar)
  have hcyl_meas : MeasurableSet (constCylinder T X k mStar) :=
    measurableSet_constCylinder hT.measurable hX k mStar
  have hB_meas : ∀ s : ℕ, MeasurableSet (B s) := fun s ↦
    hcyl_meas.preimage (hT.measurable.iterate (s * ℓ))
  have hB_prob : ∀ s : ℕ, μ.real (B s) = p := by
    intro s
    simp only [B, p, Measure.real,
      (hT.iterate (s * ℓ)).measure_preimage hcyl_meas.nullMeasurableSet]
  have hp_nonneg : 0 ≤ p := measureReal_nonneg
  have hp_le_one : p ≤ 1 := by simp [p]
  have hbase_nonneg : 0 ≤ 1 - p / 2 := by linarith
  have hA_succ : ∀ r : ℕ, A (r + 1) = A r \ B r := by
    intro r
    ext ω
    simp only [A, Finset.mem_range, Nat.lt_succ_iff_lt_or_eq, Set.mem_iInter, Set.mem_compl_iff,
      Set.mem_sdiff]
    constructor
    · intro h
      exact ⟨fun s hs ↦ h s (Or.inl hs), h r (Or.inr rfl)⟩
    · rintro ⟨h1, h2⟩ s (hs | rfl)
      · exact h1 s hs
      · exact h2
  intro r
  induction r with
  | zero =>
    simp
  | succ r ih =>
    have hdiff_eq : μ.real (A (r + 1)) = μ.real (A r) - μ.real (A r ∩ B r) := by
      have hadd := measureReal_sdiff_add_inter (μ := μ) (s := A r) (hB_meas r)
      rw [hA_succ r]
      linarith
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · have hA0 : A 0 = Set.univ := by simp [A]
      have huniv : μ.real Set.univ = 1 := by simp
      rw [hdiff_eq, hA0, Set.univ_inter, hB_prob 0, huniv, pow_one]
      linarith
    · set R : ℕ := (r - 1) * ℓ + k
      have hR : 1 ≤ R := by omega
      have hA_head : MeasurableSet[headProcessSigma T X R] (A r) := by
        refine @Finset.measurableSet_biInter _ _ (headProcessSigma T X R) _ _ fun s hs ↦ ?_
        have hs_lt : s < r := Finset.mem_range.mp hs
        have hs_le : s ≤ r - 1 := by omega
        have hsk_le : s * ℓ + k ≤ R := by
          dsimp only [R]
          nlinarith
        exact (measurableSet_preimage_constCylinder_headProcessSigma hsk_le mStar).compl
      have hB_tail : MeasurableSet[tailProcessSigma T X (R + g + 1)] (B r) := by
        have hidx_eq : R + g + 1 = r * ℓ + 1 := by
          have hr1 : (r - 1) + 1 = r := by omega
          calc
            R + g + 1 = (r - 1) * ℓ + (k + g) + 1 := by omega
            _ = (r - 1) * ℓ + ℓ + 1 := rfl
            _ = ((r - 1) + 1) * ℓ + 1 := by ring
            _ = r * ℓ + 1 := by rw [hr1]
        exact measurableSet_preimage_constCylinder_tailProcessSigma hidx_eq.le mStar
      have hmix := hMix_bound R hR g hg (A r) (B r) hA_head hB_tail
      rw [hB_prob r] at hmix
      have hlower_abs :
          μ.real (A r) * p - μ.real (A r ∩ B r) ≤ C₀ * θ ^ g * μ.real (A r) * p := by
        have hsub :
            μ.real (A r) * p - μ.real (A r ∩ B r) ≤ |μ.real (A r ∩ B r) - μ.real (A r) * p| := by
          rw [abs_sub_comm]
          exact le_abs_self _
        exact hsub.trans hmix
      have hprod_nonneg : 0 ≤ μ.real (A r) * p := mul_nonneg measureReal_nonneg hp_nonneg
      have hgap_prod : C₀ * θ ^ g * μ.real (A r) * p ≤ (1 / 2) * (μ.real (A r) * p) := by
        have hassoc : C₀ * θ ^ g * μ.real (A r) * p = (C₀ * θ ^ g) * (μ.real (A r) * p) := by ring
        rw [hassoc]
        exact mul_le_mul_of_nonneg_right hgap hprod_nonneg
      have hinter_ge : (p / 2) * μ.real (A r) ≤ μ.real (A r ∩ B r) := by linarith
      calc
        μ.real (A (r + 1)) = μ.real (A r) - μ.real (A r ∩ B r) := hdiff_eq
        _ ≤ μ.real (A r) - (p / 2) * μ.real (A r) := by linarith
        _ = μ.real (A r) * (1 - p / 2) := by ring
        _ ≤ (1 - p / 2) ^ r * (1 - p / 2) := mul_le_mul_of_nonneg_right ih hbase_nonneg
        _ = (1 - p / 2) ^ (r + 1) := by ring

private lemma exists_mixGap_threshold {C₀ θ : ℝ} (hC₀ : 0 < C₀) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    ∃ J_g : ℕ, 1 ≤ J_g ∧ ∀ j ≥ J_g, 1 ≤ mixGap θ j ∧ C₀ * θ ^ mixGap θ j ≤ 1 / 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogθ_neg : Real.log θ < 0 := Real.log_neg hθ₀ hθ₁
  set J_g : ℕ := ⌈Real.log (2 * C₀) / Real.log 2⌉₊ + 1
  refine ⟨J_g, by omega, fun j hj_g ↦ ?_⟩
  have hj1 : 1 ≤ j := by omega
  have h2 : 2 ≤ 2 ^ j := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hj1)
  have hpow_gt : (1 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < 2 ^ j)
  have hgap_ge_one : 1 ≤ mixGap θ j :=
    Nat.ceil_pos.mpr (neg_pos.mpr (div_neg_of_pos_of_neg (Real.log_pos hpow_gt) hlogθ_neg))
  have hg_ge : -(Real.log ((2 ^ j : ℕ) : ℝ) / Real.log θ) ≤ (mixGap θ j : ℝ) := Nat.le_ceil _
  have hmul_le : Real.log θ * (mixGap θ j : ℝ) ≤ -Real.log ((2 ^ j : ℕ) : ℝ) := by
    have hdiv : Real.log ((2 ^ j : ℕ) : ℝ) / (-Real.log θ) ≤ (mixGap θ j : ℝ) := by
      simpa [div_neg, neg_neg] using hg_ge
    linarith [(div_le_iff₀ (neg_pos.mpr hlogθ_neg)).mp hdiv]
  have h2j_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
  have hθ_pow : θ ^ mixGap θ j ≤ ((2 ^ j : ℕ) : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast θ (mixGap θ j), Real.rpow_def_of_pos hθ₀,
      ← Real.exp_log h2j_pos, ← Real.exp_neg, Real.exp_le_exp]
    simpa [Real.exp_log h2j_pos] using hmul_le
  have hj_large : Real.log (2 * C₀) / Real.log 2 ≤ (j : ℝ) :=
    (Nat.le_ceil _).trans ((by simp [J_g] : (_ : ℝ) ≤ (J_g : ℝ)).trans (by exact_mod_cast hj_g))
  have hexp_le : 2 * C₀ ≤ Real.exp ((j : ℝ) * Real.log 2) := by
    rw [← Real.exp_log (by linarith : 0 < 2 * C₀)]
    exact Real.exp_le_exp.mpr ((div_le_iff₀ hlog2).mp hj_large)
  have hexp_eq : Real.exp ((j : ℝ) * Real.log 2) = ((2 ^ j : ℕ) : ℝ) := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]; norm_cast
  have hhalf : C₀ ≤ ((2 ^ j : ℕ) : ℝ) / 2 := by linarith
  refine ⟨hgap_ge_one, ?_⟩
  calc
    C₀ * θ ^ mixGap θ j ≤ C₀ * ((2 ^ j : ℕ) : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hθ_pow hC₀.le
    _ ≤ ((2 ^ j : ℕ) : ℝ) / 2 * ((2 ^ j : ℕ) : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right hhalf (inv_nonneg.mpr h2j_pos.le)
    _ = 1 / 2 := by field_simp [h2j_pos.ne']

private lemma exists_lower_block_threshold {ρ c₁ C₀ θ : ℝ} (hρ : 1 < ρ) (hc₁ : 1 / 2 < c₁)
    (hC₀ : 0 < C₀) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    ∃ B : ℝ, 0 < B ∧ ∃ J₀ : ℕ, 1 ≤ J₀ ∧
      ∀ j ≥ J₀,
        1 ≤ longestRunCenter (2 ^ j) ρ - c₁ * Real.log (j : ℝ) / Real.log ρ ∧
        1 ≤ mixGap θ j ∧
        C₀ * θ ^ mixGap θ j ≤ 1 / 2 ∧
        ((lowerRunThreshold ρ c₁ j + mixGap θ j : ℕ) : ℝ) ≤ B * (j : ℝ) ∧
        2 * (lowerRunThreshold ρ c₁ j + mixGap θ j) ≤ 2 ^ j := by
  obtain ⟨J_g, hJg1, hJg_spec⟩ := exists_mixGap_threshold hC₀ hθ₀ hθ₁
  have hlogρ : 0 < Real.log ρ := Real.log_pos hρ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogθ_neg : Real.log θ < 0 := Real.log_neg hθ₀ hθ₁
  have hc₁_pos : 0 < c₁ := by linarith
  set ε : ℝ := Real.log 2 / (4 * c₁)
  have hε_pos : 0 < ε := div_pos hlog2 (by linarith)
  set J_k : ℕ := ⌈4 * (Real.log ρ - c₁ * (1 + Real.log ε)) / Real.log 2⌉₊ + 1
  set B : ℝ := (1 / (2 * Real.log ρ) + 2 / Real.log 2 - 1 / Real.log θ) * Real.log 2
  have hB_pos : 0 < B := by
    have h1 : 0 < 1 / (2 * Real.log ρ) := div_pos zero_lt_one (by linarith)
    have h2 : 0 < 2 / Real.log 2 := div_pos (by norm_num) hlog2
    have h3 : 1 / Real.log θ < 0 := div_neg_of_pos_of_neg zero_lt_one hlogθ_neg
    exact mul_pos (by linarith) hlog2
  set J_M : ℕ := ⌈4 * B⌉₊ + 1
  refine ⟨B, hB_pos, max J_g (max J_k J_M), le_trans hJg1 (le_max_left _ _), fun j hj ↦ ?_⟩
  have hj_g : J_g ≤ j := (le_max_left J_g _).trans hj
  have hj_k : J_k ≤ j := (le_max_left J_k J_M).trans ((le_max_right J_g _).trans hj)
  have hj_M : J_M ≤ j := (le_max_right J_k J_M).trans ((le_max_right J_g _).trans hj)
  have hj1 : 1 ≤ j := hJg1.trans hj_g
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨h2_gap_ge_one, h3_gap_small⟩ := hJg_spec j hj_g
  have h1_center : 1 ≤ longestRunCenter (2 ^ j) ρ - c₁ * Real.log (j : ℝ) / Real.log ρ := by
    have hlog_bound : Real.log (j : ℝ) ≤ ε * (j : ℝ) - 1 - Real.log ε := by
      have hle := Real.log_le_sub_one_of_pos (mul_pos hε_pos hj_pos)
      rw [Real.log_mul hε_pos.ne' hj_pos.ne'] at hle; linarith
    have heq : c₁ * ε = Real.log 2 / 4 := by dsimp only [ε]; field_simp [hc₁_pos.ne']
    have hc₁_mul : c₁ * Real.log (j : ℝ) ≤ (Real.log 2 / 4) * (j : ℝ) - c₁ * (1 + Real.log ε) := by
      nlinarith
    have hj_large : 4 * (Real.log ρ - c₁ * (1 + Real.log ε)) / Real.log 2 ≤ (j : ℝ) :=
      (Nat.le_ceil _).trans ((by simp [J_k] : (_ : ℝ) ≤ (J_k : ℝ)).trans (by exact_mod_cast hj_k))
    have hj_mul := (div_le_iff₀ hlog2).mp hj_large
    have hlog_pow : Real.log ((2 ^ j : ℕ) : ℝ) = (j : ℝ) * Real.log 2 := by
      simp [Nat.cast_pow, Real.log_pow]
    rw [longestRunCenter_def, hlog_pow]
    have hrew : (j : ℝ) * Real.log 2 / (2 * Real.log ρ) - c₁ * Real.log (j : ℝ) / Real.log ρ =
        ((j : ℝ) * Real.log 2 / 2 - c₁ * Real.log (j : ℝ)) / Real.log ρ := by ring
    rw [hrew, one_le_div hlogρ]; linarith
  have hsum_le_Bj : ((lowerRunThreshold ρ c₁ j + mixGap θ j : ℕ) : ℝ) ≤ B * (j : ℝ) := by
    have hk_le : (lowerRunThreshold ρ c₁ j : ℝ) ≤ (j : ℝ) * Real.log 2 / (2 * Real.log ρ) := by
      have hfloor_le : (lowerRunThreshold ρ c₁ j : ℝ) ≤
          longestRunCenter (2 ^ j) ρ - c₁ * Real.log (j : ℝ) / Real.log ρ :=
        Nat.floor_le (by linarith)
      have hterm_nonneg : 0 ≤ c₁ * Real.log (j : ℝ) / Real.log ρ :=
        div_nonneg (mul_nonneg hc₁_pos.le (Real.log_nonneg (by exact_mod_cast hj1))) hlogρ.le
      have hcenter_eq : longestRunCenter (2 ^ j) ρ = (j : ℝ) * Real.log 2 / (2 * Real.log ρ) := by
        simp [longestRunCenter_def, Nat.cast_pow, Real.log_pow]
      linarith
    have hpow_ge_one : (1 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_pow j 2 (by decide)
    have hnonneg : 0 ≤ -(Real.log ((2 ^ j : ℕ) : ℝ) / Real.log θ) :=
      neg_nonneg.mpr (div_nonpos_of_nonneg_of_nonpos (Real.log_nonneg hpow_ge_one) hlogθ_neg.le)
    have hg_le : (mixGap θ j : ℝ) ≤ -(Real.log ((2 ^ j : ℕ) : ℝ) / Real.log θ) + 1 :=
      (Nat.ceil_lt_add_one hnonneg).le
    have hrhs :
        -(Real.log ((2 ^ j : ℕ) : ℝ) / Real.log θ) = -((j : ℝ) * Real.log 2 / Real.log θ) := by
      simp [Nat.cast_pow, Real.log_pow]
    have hj_ge_one_real : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    push_cast
    have hB_expand : B * (j : ℝ) = (j : ℝ) * Real.log 2 / (2 * Real.log ρ) + 2 * (j : ℝ) -
        (j : ℝ) * Real.log 2 / Real.log θ := by
      dsimp only [B]; field_simp [hlog2.ne', hlogρ.ne', hlogθ_neg.ne]
    linarith
  have h4_stride_le : 2 * (lowerRunThreshold ρ c₁ j + mixGap θ j) ≤ 2 ^ j := by
    have hj_ge_4B : 4 * B ≤ (j : ℝ) :=
      (Nat.le_ceil _).trans ((by simp [J_M] : (_ : ℝ) ≤ (J_M : ℝ)).trans (by exact_mod_cast hj_M))
    have hsq : (j : ℝ) ^ 2 ≤ 2 * ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast nat_sq_le_two_mul_two_pow j
    have hmul : (4 * B) * (j : ℝ) ≤ (j : ℝ) * (j : ℝ) :=
      mul_le_mul_of_nonneg_right hj_ge_4B hj_pos.le
    have hreal_bound :
        (2 * (lowerRunThreshold ρ c₁ j + mixGap θ j : ℕ) : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by
      calc
        (2 * (lowerRunThreshold ρ c₁ j + mixGap θ j : ℕ) : ℝ)
          ≤ 2 * (B * (j : ℝ)) := by linarith
        _ = (4 * B) * (j : ℝ) / 2 := by ring
        _ ≤ (j : ℝ) * (j : ℝ) / 2 := by linarith
        _ = (j : ℝ) ^ 2 / 2 := by ring
        _ ≤ ((2 ^ j : ℕ) : ℝ) := by linarith
    exact_mod_cast hreal_bound
  exact ⟨h1_center, h2_gap_ge_one, h3_gap_small, hsum_le_Bj, h4_stride_le⟩

private lemma ae_eventually_lowerRunThreshold_le_longestRun {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [MeasurableSpace α] [MeasurableSingletonClass α]
    {T : Ω → Ω} {X : Ω → α} {ρ : ℝ} {mStar : α} {c₁ : ℝ}
    (hT : MeasurePreserving T μ μ) (hX : Measurable X) (hρ : 1 < ρ)
    (hMix : IsExpPsiMixing μ T X) (hScale : HasConstCylinderScale μ T X ρ mStar)
    (hc₁ : 1 / 2 < c₁) :
    ∀ᵐ ω ∂μ, ∃ j₀ : ℕ, 1 ≤ j₀ ∧ ∀ j ≥ j₀,
      1 ≤ longestRunCenter (2 ^ j) ρ - c₁ * Real.log (j : ℝ) / Real.log ρ ∧
        lowerRunThreshold ρ c₁ j ≤ longestRun T X (2 ^ j) mStar ω := by
  obtain ⟨C₀, hC₀_pos, θ, ⟨hθ₀, hθ₁⟩, hMix_bound⟩ := isExpPsiMixing_iff.mp hMix
  obtain ⟨cMinus, hcMinus_pos, _, _, hScale_bound⟩ := hasConstCylinderScale_iff.mp hScale
  obtain ⟨B_const, hB_pos, J₀, hJ₀_ge_one, hJ₀_spec⟩ :=
    exists_lower_block_threshold hρ hc₁ hC₀_pos hθ₀ hθ₁
  set α₀ : ℝ := cMinus / (4 * B_const)
  have hα₀_pos : 0 < α₀ := div_pos hcMinus_pos (by linarith)
  set δ : ℝ := 2 * c₁ - 1
  have hδ_pos : 0 < δ := by linarith
  let E : ℕ → Set Ω := fun j ↦
    let k := lowerRunThreshold ρ c₁ j
    let ℓ := k + mixGap θ j
    let M := 2 ^ j / ℓ
    ⋂ s ∈ Finset.range M, (T^[s * ℓ] ⁻¹' constCylinder T X k mStar)ᶜ
  have hsum : Summable (fun j : ℕ ↦ Real.exp (-(α₀ * (j : ℝ) ^ δ))) :=
    summable_stretched_exp hα₀_pos hδ_pos
  have hbound : ∀ j ≥ J₀, μ.real (E j) ≤ Real.exp (-(α₀ * (j : ℝ) ^ δ)) := by
    intro j hj
    obtain ⟨hcenter_ge_one, hg_ge_one, hgap_half, hℓ_le_Bj, hstride_le⟩ := hJ₀_spec j hj
    have hj1 : 1 ≤ j := hJ₀_ge_one.trans hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    set k : ℕ := lowerRunThreshold ρ c₁ j
    set g : ℕ := mixGap θ j
    set ℓ : ℕ := k + g
    set M : ℕ := 2 ^ j / ℓ
    set p : ℝ := μ.real (constCylinder T X k mStar)
    have hk_ge_one : 1 ≤ k := Nat.le_floor (by exact_mod_cast hcenter_ge_one)
    have hp_le_one : p ≤ 1 := by simp [p]
    have havoid : μ.real (E j) ≤ (1 - p / 2) ^ M :=
      measureReal_avoidBlocks_le_pow hT hX hk_ge_one hg_ge_one hgap_half hMix_bound M
    have hexp_step : (1 - p / 2) ^ M ≤ Real.exp (-((M : ℝ) * p / 2)) := by
      have hbase_nonneg : 0 ≤ 1 - p / 2 := by linarith
      have h1 : 1 - p / 2 ≤ Real.exp (-(p / 2)) := by
        simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(p / 2))
      calc
        (1 - p / 2) ^ M ≤ (Real.exp (-(p / 2))) ^ M := pow_le_pow_left₀ hbase_nonneg h1 M
        _ = Real.exp ((M : ℝ) * (-(p / 2))) := (Real.exp_nat_mul (-(p / 2)) M).symm
        _ = Real.exp (-((M : ℝ) * p / 2)) := by ring_nf
    have hp_lower : cMinus * ((2 ^ j : ℕ) : ℝ)⁻¹ * (j : ℝ) ^ (2 * c₁) ≤ p := by
      have hk_le_real :
          (k : ℝ) ≤ longestRunCenter (2 ^ j) ρ - c₁ * Real.log (j : ℝ) / Real.log ρ :=
        Nat.floor_le (by linarith)
      have hexp_ge :
          -(2 * longestRunCenter (2 ^ j) ρ) + (2 * c₁ * Real.log (j : ℝ) / Real.log ρ) ≤
            -(2 * (k : ℝ)) := by
        have hdiv_eq : 2 * c₁ * Real.log (j : ℝ) / Real.log ρ =
            2 * (c₁ * Real.log (j : ℝ) / Real.log ρ) := by ring
        linarith
      have hρ_pos : 0 < ρ := by linarith
      have hzpow : ρ ^ (-(2 * (k : ℤ))) = ρ ^ (-(2 * (k : ℝ))) := by
        rw [← Real.rpow_intCast]; congr 1; push_cast; ring
      have hrpow_ge : ((2 ^ j : ℕ) : ℝ)⁻¹ * (j : ℝ) ^ (2 * c₁) ≤ ρ ^ (-(2 * (k : ℤ))) := by
        have hpow_ge_one : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
        rw [hzpow, ← rpow_neg_two_mul_longestRunCenter hpow_ge_one hρ,
          ← rpow_two_mul_div_log_eq hρ hj1 c₁, ← Real.rpow_add hρ_pos]
        exact Real.rpow_le_rpow_of_exponent_le hρ.le hexp_ge
      calc
        cMinus * ((2 ^ j : ℕ) : ℝ)⁻¹ * (j : ℝ) ^ (2 * c₁)
          = cMinus * (((2 ^ j : ℕ) : ℝ)⁻¹ * (j : ℝ) ^ (2 * c₁)) := by ring
        _ ≤ cMinus * ρ ^ (-(2 * (k : ℤ))) := mul_le_mul_of_nonneg_left hrpow_ge hcMinus_pos.le
        _ ≤ p := (hScale_bound k hk_ge_one).1
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hM_lower : ((2 ^ j : ℕ) : ℝ) / (2 * B_const * (j : ℝ)) ≤ (M : ℝ) := by
      have hdiv_lt : 2 ^ j < (M + 1) * ℓ := by
        have hmod : 2 ^ j % ℓ < ℓ := Nat.mod_lt (2 ^ j) (by omega)
        have hdecomp : ℓ * M + 2 ^ j % ℓ = 2 ^ j := Nat.div_add_mod (2 ^ j) ℓ
        nlinarith
      have hdiv_real : ((2 ^ j : ℕ) : ℝ) ≤ ((M : ℝ) + 1) * (ℓ : ℝ) := by exact_mod_cast hdiv_lt.le
      have h2ℓ_le : 2 * (ℓ : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast hstride_le
      have hM_ge_half : ((2 ^ j : ℕ) : ℝ) / (2 * (ℓ : ℝ)) ≤ (M : ℝ) := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) (by linarith)).trans
        hM_ge_half
    have hMp_lower : α₀ * (j : ℝ) ^ δ ≤ (M : ℝ) * p / 2 := by
      have h2j_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
      have hrpow_div : (j : ℝ) ^ (2 * c₁) / (j : ℝ) = (j : ℝ) ^ δ := by
        dsimp only [δ]; rw [Real.rpow_sub hj_pos, Real.rpow_one]
      have hprod := mul_le_mul hM_lower hp_lower (by positivity) (Nat.cast_nonneg M)
      have hlhs_eq :
          (((2 ^ j : ℕ) : ℝ) / (2 * B_const * (j : ℝ))) *
              (cMinus * ((2 ^ j : ℕ) : ℝ)⁻¹ * (j : ℝ) ^ (2 * c₁)) / 2 =
            α₀ * (j : ℝ) ^ δ := by
        rw [← hrpow_div]; dsimp only [α₀]; field_simp [h2j_pos.ne', hB_pos.ne', hj_pos.ne']; ring
      linarith
    exact havoid.trans (hexp_step.trans (Real.exp_le_exp.mpr (by linarith)))
  filter_upwards [ae_eventually_notMem_of_summable_measureReal hsum hbound] with ω ⟨j₁, hj₁⟩
  refine ⟨max J₀ j₁, le_trans hJ₀_ge_one (le_max_left J₀ j₁), fun j hj ↦ ?_⟩
  obtain ⟨hcenter_ge_one, _, _, _, _⟩ := hJ₀_spec j ((le_max_left J₀ j₁).trans hj)
  refine ⟨hcenter_ge_one, ?_⟩
  have hnotMem : ω ∉ E j := hj₁ j ((le_max_right J₀ j₁).trans hj)
  simp only [E, Set.mem_iInter, Set.mem_compl_iff, not_forall, Classical.not_not] at hnotMem
  obtain ⟨s, hs_range, hs_mem⟩ := hnotMem
  have hs_lt : s < 2 ^ j / (lowerRunThreshold ρ c₁ j + mixGap θ j) := Finset.mem_range.mp hs_range
  have hk_ge_one : 1 ≤ lowerRunThreshold ρ c₁ j := Nat.le_floor (by exact_mod_cast hcenter_ge_one)
  have hfit : (s + 1) * (lowerRunThreshold ρ c₁ j + mixGap θ j) ≤ 2 ^ j :=
    (Nat.mul_le_mul_right _ hs_lt).trans
      (Nat.div_mul_le_self (2 ^ j) (lowerRunThreshold ρ c₁ j + mixGap θ j))
  have hexp : (s + 1) * (lowerRunThreshold ρ c₁ j + mixGap θ j) =
      s * (lowerRunThreshold ρ c₁ j + mixGap θ j) + lowerRunThreshold ρ c₁ j + mixGap θ j := by ring
  rw [le_longestRun_iff_exists_mem_constCylinder hk_ge_one]
  exact ⟨by omega, s * (lowerRunThreshold ρ c₁ j + mixGap θ j), by omega, hs_mem⟩

private lemma interpolate_dyadic_lower {Ω α : Type*} {T : Ω → Ω} {X : Ω → α} {ρ : ℝ} {mStar : α}
    {c₁ : ℝ} {ω : Ω} (hρ : 1 < ρ) (hc₁ : 0 < c₁) {j₀ : ℕ} (hj₀ : 1 ≤ j₀)
    (hdyadic : ∀ j ≥ j₀,
      1 ≤ longestRunCenter (2 ^ j) ρ - c₁ * Real.log (j : ℝ) / Real.log ρ ∧
        lowerRunThreshold ρ c₁ j ≤ longestRun T X (2 ^ j) mStar ω) :
    ∃ (C_lo : ℝ) (N_lo : ℕ), ∀ n ≥ N_lo,
      longestRunCenter n ρ - (longestRun T X n mStar ω : ℝ) ≤
        c₁ * Real.log (Real.log (n : ℝ)) / Real.log ρ + C_lo := by
  have hlogρ : 0 < Real.log ρ := Real.log_pos hρ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1 + Real.log 2 / (2 * Real.log ρ) - c₁ * Real.log (Real.log 2) / Real.log ρ,
    max 4 (2 ^ j₀), fun n hn ↦ ?_⟩
  have hn4 : 4 ≤ n := (le_max_left 4 (2 ^ j₀)).trans hn
  have hnj₀ : 2 ^ j₀ ≤ n := (le_max_right 4 (2 ^ j₀)).trans hn
  set j : ℕ := Nat.log 2 n
  have hj_ge_j₀ : j₀ ≤ j :=
    (Nat.log_pow (by decide : 1 < 2) j₀).symm.trans_le (Nat.log_mono_right hnj₀)
  have hj_ge_one : 1 ≤ j := hj₀.trans hj_ge_j₀
  obtain ⟨hcenter_ge_one, hk_le_run⟩ := hdyadic j hj_ge_j₀
  have hpow_le : 2 ^ j ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hn_lt_pow : n < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hrun_ge : lowerRunThreshold ρ c₁ j ≤ longestRun T X n mStar ω :=
    hk_le_run.trans (longestRun_mono hpow_le)
  have hfloor_gt :
      longestRunCenter (2 ^ j) ρ - c₁ * Real.log (j : ℝ) / Real.log ρ - 1 ≤
        (lowerRunThreshold ρ c₁ j : ℝ) := by
    dsimp only [lowerRunThreshold]
    linarith [Nat.lt_floor_add_one
      (longestRunCenter (2 ^ j) ρ - c₁ * Real.log (j : ℝ) / Real.log ρ)]
  have hrun_real_ge :
      longestRunCenter (2 ^ j) ρ - c₁ * Real.log (j : ℝ) / Real.log ρ - 1 ≤
        (longestRun T X n mStar ω : ℝ) :=
    hfloor_gt.trans (by exact_mod_cast hrun_ge)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcenter_ge :
      longestRunCenter n ρ - Real.log 2 / (2 * Real.log ρ) ≤ longestRunCenter (2 ^ j) ρ := by
    have hlt : n ≤ 2 * 2 ^ j := by simpa [Nat.pow_succ, mul_comm] using hn_lt_pow.le
    have hn_le_two_pow : (n : ℝ) ≤ 2 * ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast hlt
    have h2j_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
    have hlog_le : Real.log (n : ℝ) ≤ Real.log 2 + Real.log ((2 ^ j : ℕ) : ℝ) :=
      (Real.log_le_log hn_pos hn_le_two_pow).trans_eq (Real.log_mul two_ne_zero h2j_pos.ne')
    rw [longestRunCenter_def, longestRunCenter_def, ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hlogj_le :
      c₁ * Real.log (j : ℝ) / Real.log ρ ≤
        c₁ * Real.log (Real.log (n : ℝ)) / Real.log ρ -
          c₁ * Real.log (Real.log 2) / Real.log ρ := by
    have hjlog2_le : (j : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
      simpa [Nat.cast_pow, Real.log_pow] using
        Real.log_le_log (by positivity) (by exact_mod_cast hpow_le : ((2 ^ j : ℕ) : ℝ) ≤ (n : ℝ))
    have hj_le_div : (j : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := (le_div_iff₀ hlog2).mpr hjlog2_le
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlog_le : Real.log (j : ℝ) ≤ Real.log (Real.log (n : ℝ)) - Real.log (Real.log 2) :=
      (Real.log_le_log hj_pos hj_le_div).trans_eq (Real.log_div hlogn_pos.ne' hlog2.ne')
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by nlinarith) hlogρ.le
  linarith

end LowerBounds

/-! ### Main quantitative longest-run laws and first-order ratio corollaries -/

section MainTheorems

private lemma eventually_abs_sub_le_of_two_sided {f : ℕ → ℕ} {ρ c₁ c : ℝ} (hρ : 1 < ρ)
    (hc₁_lt : c₁ < c)
    {C_up : ℝ} {N_up : ℕ}
    (hup : ∀ n ≥ N_up,
      (f n : ℝ) - longestRunCenter n ρ ≤ c₁ * Real.log (Real.log (n : ℝ)) / Real.log ρ + C_up)
    {C_lo : ℝ} {N_lo : ℕ}
    (hlo : ∀ n ≥ N_lo,
      longestRunCenter n ρ - (f n : ℝ) ≤ c₁ * Real.log (Real.log (n : ℝ)) / Real.log ρ + C_lo) :
    ∃ n₀ ≥ 3, ∀ n ≥ n₀,
      |(f n : ℝ) - Real.log (n : ℝ) / (2 * Real.log ρ)| ≤
        c * Real.log (Real.log (n : ℝ)) / Real.log ρ := by
  have hlogρ : 0 < Real.log ρ := Real.log_pos hρ
  have hdiff_pos : 0 < c - c₁ := by linarith
  set C_max : ℝ := max 1 (max C_up C_lo)
  have hCup_le : C_up ≤ C_max := (le_max_left C_up C_lo).trans (le_max_right 1 _)
  have hClo_le : C_lo ≤ C_max := (le_max_right C_up C_lo).trans (le_max_right 1 _)
  set K : ℝ := C_max * Real.log ρ / (c - c₁)
  set n₀ : ℕ := max 3 (max (max N_up N_lo) ⌈Real.exp (Real.exp K)⌉₊)
  refine ⟨n₀, le_max_left 3 _, fun n hn ↦ ?_⟩
  have hn_rest : max (max N_up N_lo) ⌈Real.exp (Real.exp K)⌉₊ ≤ n := (le_max_right 3 _).trans hn
  have hn_up : N_up ≤ n := (le_max_left N_up N_lo).trans ((le_max_left _ _).trans hn_rest)
  have hn_lo : N_lo ≤ n := (le_max_right N_up N_lo).trans ((le_max_left _ _).trans hn_rest)
  have hn_real_ge : Real.exp (Real.exp K) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn_rest)
  have hlogn_ge : Real.exp K ≤ Real.log (n : ℝ) :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hn_real_ge)
  have hloglogn_ge : K ≤ Real.log (Real.log (n : ℝ)) :=
    (Real.log_exp K).symm.trans_le (Real.log_le_log (Real.exp_pos K) hlogn_ge)
  have hC_absorb : C_max ≤ (c - c₁) * Real.log (Real.log (n : ℝ)) / Real.log ρ := by
    refine (le_div_iff₀ hlogρ).mpr ?_
    linarith [(div_le_iff₀ hdiff_pos).mp hloglogn_ge]
  have habs_c₁ :
      |(f n : ℝ) - longestRunCenter n ρ| ≤
        c₁ * Real.log (Real.log (n : ℝ)) / Real.log ρ + C_max :=
    abs_sub_le_iff.mpr ⟨(hup n hn_up).trans (by linarith), (hlo n hn_lo).trans (by linarith)⟩
  have hsum_c :
      c₁ * Real.log (Real.log (n : ℝ)) / Real.log ρ +
        (c - c₁) * Real.log (Real.log (n : ℝ)) / Real.log ρ =
          c * Real.log (Real.log (n : ℝ)) / Real.log ρ := by ring
  rw [← longestRunCenter_def n ρ]
  linarith [habs_c₁, hC_absorb, hsum_c]

private lemma tendsto_div_log_of_eventually_abs_sub_le {f : ℕ → ℕ} {ρ : ℝ} (hρ : 1 < ρ)
    (hbound : ∃ n₀ ≥ 3, ∀ n ≥ n₀,
      |(f n : ℝ) - Real.log (n : ℝ) / (2 * Real.log ρ)| ≤
        (1 : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log ρ) :
    Tendsto (fun n : ℕ ↦ (f n : ℝ) / (Real.log (n : ℝ) / Real.log ρ)) atTop (nhds (1 / 2)) := by
  obtain ⟨n₀, hn₀_ge, hn₀⟩ := hbound
  have hlogρ : 0 < Real.log ρ := Real.log_pos hρ
  have hlog_over_id : Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hupper_zero :
      Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (nhds 0) :=
    hlog_over_id.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun m ↦ norm_nonneg _)
    (eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩) hupper_zero
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hdenom_pos : 0 < Real.log (n : ℝ) / Real.log ρ := div_pos hlogn_pos hlogρ
  have hdiv_sub :
      (f n : ℝ) / (Real.log (n : ℝ) / Real.log ρ) - 1 / 2 =
        ((f n : ℝ) - Real.log (n : ℝ) / (2 * Real.log ρ)) / (Real.log (n : ℝ) / Real.log ρ) := by
    field_simp [hlogn_pos.ne', hlogρ.ne']
  rw [Real.norm_eq_abs, hdiv_sub, abs_div, abs_of_pos hdenom_pos]
  refine (div_le_div_of_nonneg_right (hn₀ n hn) hdenom_pos.le).trans_eq ?_
  field_simp [hlogn_pos.ne', hlogρ.ne']

variable {Ω α : Type*}

/-- For a measure-preserving probability system `(Ω, μ, T)` with measurable observable `X : Ω → α`
satisfying exponential `ψ`-mixing and two-sided exponential scaling with base `ρ > 1` for
constant-word cylinders of `mStar`, for every `c > 1 / 2` and `μ`-almost every `ω`, eventually for
all `n ≥ n₀` (with `n₀ ≥ 3`) the fixed-symbol longest-run statistic `longestRun T X n mStar ω`
concentrates around `Real.log n / (2 * Real.log ρ)` within `c * Real.log (Real.log n) / Real.log ρ`.
-/
theorem ae_eventually_abs_longestRun_sub_le_of_ge_three [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [MeasurableSpace α] [MeasurableSingletonClass α]
    {T : Ω → Ω} {X : Ω → α} {ρ : ℝ} {mStar : α} {c : ℝ}
    (hT : MeasurePreserving T μ μ) (hX : Measurable X) (hρ : 1 < ρ)
    (hMix : IsExpPsiMixing μ T X) (hScale : HasConstCylinderScale μ T X ρ mStar)
    (hc : 1 / 2 < c) :
    ∀ᵐ ω ∂μ, ∃ n₀ ≥ 3, ∀ n ≥ n₀,
      |(longestRun T X n mStar ω : ℝ) - Real.log n / (2 * Real.log ρ)| ≤
        c * Real.log (Real.log n) / Real.log ρ := by
  let c₁ : ℝ := (1 / 2 + c) / 2
  have hc₁_gt : 1 / 2 < c₁ := by dsimp only [c₁]; linarith
  have hc₁_lt : c₁ < c := by dsimp only [c₁]; linarith
  have hc₁_pos : 0 < c₁ := by linarith
  filter_upwards [ae_eventually_longestRun_pow_two_lt hT hX hρ hScale hc₁_gt,
    ae_eventually_lowerRunThreshold_le_longestRun hT hX hρ hMix hScale hc₁_gt] with
    ω ⟨j_up, hj_up⟩ ⟨j_lo, hj_lo_ge, hj_lo⟩
  obtain ⟨C_up, N_up, hup⟩ := interpolate_dyadic_upper
    (fun n₁ n₂ hle ↦ longestRun_mono hle) hρ hc₁_pos hj_up
  obtain ⟨C_lo, N_lo, hlo⟩ := interpolate_dyadic_lower hρ hc₁_pos hj_lo_ge hj_lo
  exact eventually_abs_sub_le_of_two_sided hρ hc₁_lt hup hlo

/-- For a measure-preserving probability system `(Ω, μ, T)` with measurable observable `X : Ω → α`
satisfying exponential `ψ`-mixing and two-sided exponential scaling with base `ρ > 1` for
constant-word cylinders of `mStar`, for every `c > 1 / 2` and `μ`-almost every `ω`, there exists
`n₀ ≥ 1` such that for all `n ≥ n₀`, `longestRun T X n mStar ω` lies within
`c * Real.log (Real.log n) / Real.log ρ` of `Real.log n / (2 * Real.log ρ)`. -/
theorem ae_eventually_abs_longestRun_sub_le [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [MeasurableSpace α] [MeasurableSingletonClass α]
    {T : Ω → Ω} {X : Ω → α} {ρ : ℝ} {mStar : α} {c : ℝ}
    (hT : MeasurePreserving T μ μ) (hX : Measurable X) (hρ : 1 < ρ)
    (hMix : IsExpPsiMixing μ T X) (hScale : HasConstCylinderScale μ T X ρ mStar)
    (hc : 1 / 2 < c) :
    ∀ᵐ ω ∂μ, ∃ n₀ ≥ 1, ∀ n ≥ n₀,
      |(longestRun T X n mStar ω : ℝ) - Real.log n / (2 * Real.log ρ)| ≤
        c * Real.log (Real.log n) / Real.log ρ := by
  filter_upwards [ae_eventually_abs_longestRun_sub_le_of_ge_three hT hX hρ hMix hScale hc] with
    ω ⟨n₀, hn₀, hbound⟩
  exact ⟨n₀, by omega, hbound⟩

/-- Over a countable alphabet `α`, for a measure-preserving probability system `(Ω, μ, T)` with
measurable observable `X : Ω → α` satisfying exponential `ψ`-mixing, two-sided exponential cylinder
scaling at `mStar` with base `ρ > 1`, and a uniform summed constant-word cylinder bound with base
`ρ`, for every `c > 1 / 2` and `μ`-almost every `ω`, eventually for all `n ≥ n₀` (with `n₀ ≥ 3`)
the maximised longest-run statistic `maxLongestRun T X n ω` concentrates around
`Real.log n / (2 * Real.log ρ)` within `c * Real.log (Real.log n) / Real.log ρ`. -/
theorem ae_eventually_abs_maxLongestRun_sub_le_of_ge_three [Countable α] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [MeasurableSpace α]
    [MeasurableSingletonClass α] {T : Ω → Ω} {X : Ω → α} {ρ : ℝ} {mStar : α} {c : ℝ}
    (hT : MeasurePreserving T μ μ) (hX : Measurable X) (hρ : 1 < ρ)
    (hMix : IsExpPsiMixing μ T X) (hScale : HasConstCylinderScale μ T X ρ mStar)
    (hSum : HasSummedConstCylinderBound μ T X ρ) (hc : 1 / 2 < c) :
    ∀ᵐ ω ∂μ, ∃ n₀ ≥ 3, ∀ n ≥ n₀,
      |(maxLongestRun T X n ω : ℝ) - Real.log n / (2 * Real.log ρ)| ≤
        c * Real.log (Real.log n) / Real.log ρ := by
  let c₁ : ℝ := (1 / 2 + c) / 2
  have hc₁_gt : 1 / 2 < c₁ := by dsimp only [c₁]; linarith
  have hc₁_lt : c₁ < c := by dsimp only [c₁]; linarith
  have hc₁_pos : 0 < c₁ := by linarith
  filter_upwards [ae_eventually_maxLongestRun_pow_two_lt hT hX hρ hSum hc₁_gt,
    ae_eventually_lowerRunThreshold_le_longestRun hT hX hρ hMix hScale hc₁_gt] with
    ω ⟨j_up, hj_up⟩ ⟨j_lo, hj_lo_ge, hj_lo⟩
  obtain ⟨C_up, N_up, hup⟩ := interpolate_dyadic_upper
    (fun n₁ n₂ hle ↦ maxLongestRun_mono hle ω) hρ hc₁_pos hj_up
  obtain ⟨C_lo, N_lo, hlo_fixed⟩ := interpolate_dyadic_lower hρ hc₁_pos hj_lo_ge hj_lo
  have hlo : ∀ n ≥ N_lo,
      longestRunCenter n ρ - (maxLongestRun T X n ω : ℝ) ≤
        c₁ * Real.log (Real.log (n : ℝ)) / Real.log ρ + C_lo := by
    intro n hn
    have hle : (longestRun T X n mStar ω : ℝ) ≤ (maxLongestRun T X n ω : ℝ) := by
      exact_mod_cast longestRun_le_maxLongestRun mStar ω
    linarith [hlo_fixed n hn]
  exact eventually_abs_sub_le_of_two_sided hρ hc₁_lt hup hlo

/-- Over a countable alphabet `α`, for a measure-preserving probability system `(Ω, μ, T)` with
measurable observable `X : Ω → α` satisfying exponential `ψ`-mixing, two-sided exponential cylinder
scaling at `mStar` with base `ρ > 1`, and a uniform summed constant-word cylinder bound with base
`ρ`, for every `c > 1 / 2` and `μ`-almost every `ω`, there exists `n₀ ≥ 1` such that for all
`n ≥ n₀`, `maxLongestRun T X n ω` lies within `c * Real.log (Real.log n) / Real.log ρ` of
`Real.log n / (2 * Real.log ρ)`. -/
theorem ae_eventually_abs_maxLongestRun_sub_le [Countable α] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [MeasurableSpace α]
    [MeasurableSingletonClass α] {T : Ω → Ω} {X : Ω → α} {ρ : ℝ} {mStar : α} {c : ℝ}
    (hT : MeasurePreserving T μ μ) (hX : Measurable X) (hρ : 1 < ρ)
    (hMix : IsExpPsiMixing μ T X) (hScale : HasConstCylinderScale μ T X ρ mStar)
    (hSum : HasSummedConstCylinderBound μ T X ρ) (hc : 1 / 2 < c) :
    ∀ᵐ ω ∂μ, ∃ n₀ ≥ 1, ∀ n ≥ n₀,
      |(maxLongestRun T X n ω : ℝ) - Real.log n / (2 * Real.log ρ)| ≤
        c * Real.log (Real.log n) / Real.log ρ := by
  filter_upwards [ae_eventually_abs_maxLongestRun_sub_le_of_ge_three hT hX hρ hMix hScale hSum hc]
    with ω ⟨n₀, hn₀, hbound⟩
  exact ⟨n₀, by omega, hbound⟩

/-- Under exponential `ψ`-mixing and two-sided exponential scaling of constant-word cylinders for
`mStar` with base `ρ > 1`, the ratio `(longestRun T X n mStar ω : ℝ) / (Real.log n / Real.log ρ)`
converges `μ`-almost surely to `1 / 2` as `n → ∞`. -/
theorem ae_tendsto_longestRun_div_log [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [MeasurableSpace α] [MeasurableSingletonClass α]
    {T : Ω → Ω} {X : Ω → α} {ρ : ℝ} {mStar : α}
    (hT : MeasurePreserving T μ μ) (hX : Measurable X) (hρ : 1 < ρ)
    (hMix : IsExpPsiMixing μ T X) (hScale : HasConstCylinderScale μ T X ρ mStar) :
    ∀ᵐ ω ∂μ, Filter.Tendsto
      (fun n : ℕ ↦ (longestRun T X n mStar ω : ℝ) / (Real.log n / Real.log ρ))
      Filter.atTop (nhds (1 / 2)) := by
  have hc : (1 : ℝ) / 2 < 1 := by norm_num
  filter_upwards [ae_eventually_abs_longestRun_sub_le_of_ge_three hT hX hρ hMix hScale hc] with
    ω hω
  exact tendsto_div_log_of_eventually_abs_sub_le hρ hω

/-- Over a countable alphabet `α`, under exponential `ψ`-mixing, two-sided exponential scaling of
constant-word cylinders at `mStar` with base `ρ > 1`, and a uniform summed constant-word cylinder
bound with base `ρ`, the ratio `(maxLongestRun T X n ω : ℝ) / (Real.log n / Real.log ρ)` converges
`μ`-almost surely to `1 / 2` as `n → ∞`. -/
theorem ae_tendsto_maxLongestRun_div_log [Countable α] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [MeasurableSpace α]
    [MeasurableSingletonClass α] {T : Ω → Ω} {X : Ω → α} {ρ : ℝ} {mStar : α}
    (hT : MeasurePreserving T μ μ) (hX : Measurable X) (hρ : 1 < ρ)
    (hMix : IsExpPsiMixing μ T X) (hScale : HasConstCylinderScale μ T X ρ mStar)
    (hSum : HasSummedConstCylinderBound μ T X ρ) :
    ∀ᵐ ω ∂μ, Filter.Tendsto
      (fun n : ℕ ↦ (maxLongestRun T X n ω : ℝ) / (Real.log n / Real.log ρ))
      Filter.atTop (nhds (1 / 2)) := by
  have hc : (1 : ℝ) / 2 < 1 := by norm_num
  filter_upwards [ae_eventually_abs_maxLongestRun_sub_le_of_ge_three hT hX hρ hMix hScale hSum hc]
    with ω hω
  exact tendsto_div_log_of_eventually_abs_sub_le hρ hω

end MainTheorems

end Papers.arxiv_2602_11462

end
