module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan A. Judd, Amedeo Roberto Esposito,
   "On the Impossibility of Estimating the Average Mixing Time", arXiv:2610.10860,
   https://arxiv.org/abs/2610.10860. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_10860.CheckerboardProfile
public import Papers.arxiv_2610_10860.MomentMatching

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Moments.SubGaussian

/-!
# Varying-Coefficient Rare-Refresh Checkerboard Prior, Calibration, and Concentration

Formalization of `asm:2`, `eq:rr-size-parameters`, `eq:loc-translated-prior`,
`lem:loc-hidden-coefficient-support`, `eq:loc-exact-hinge`, `eq:loc-control-calibration`,
`lem:coefficient-validity-check`, and `lem:loc-profile-concentration` from Section 4.2.4 of
`arXiv:2610.10860`.
-/

public section

open scoped BigOperators NNReal ENNReal
open Filter Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2610_10860

/-! ### 1. Size parameters, Assumption 2, and non-vacuity witness -/

section ParametersAndAssumption2

/-- Hidden-block count $M := D^2 / 32$ (`eq:rr-size-parameters`). -/
abbrev rrM (D : ℕ) : ℕ := D ^ 2 / 32

/-- Moment-matching degree $\ell := 2 \lceil 2 \log(40M) \rceil$ (`eq:rr-size-parameters`). -/
noncomputable def rrEll (D : ℕ) : ℕ :=
  2 * Nat.ceil (2 * Real.log (40 * (rrM D : ℝ)))

lemma rrEll_def (D : ℕ) : rrEll D = 2 * Nat.ceil (2 * Real.log (40 * (rrM D : ℝ))) := by
  rw [rrEll]

lemma rrM_cast {D : ℕ} (hD : 8 ∣ D) : ((rrM D : ℕ) : ℝ) = (D : ℝ) ^ 2 / 32 := by
  rw [Nat.cast_div (thirtyTwo_dvd_sq hD) (by norm_num)]
  push_cast
  rfl

lemma one_le_rrM {R D : ℕ} (h : Assumption1 R D) : 1 ≤ rrM D := by
  have hD := h.sixtyFour_le_D
  have hD2 : 64 * 64 ≤ D ^ 2 := by nlinarith
  rw [rrM]
  omega

lemma even_rrEll (D : ℕ) : Even (rrEll D) := by
  rw [rrEll_def]
  exact even_two_mul _

lemma two_le_rrEll {R D : ℕ} (h : Assumption1 R D) : 2 ≤ rrEll D := by
  have hM1 : (1 : ℝ) ≤ (rrM D : ℝ) := by exact_mod_cast one_le_rrM h
  have hlog : 0 < 2 * Real.log (40 * (rrM D : ℝ)) := by
    have : (1 : ℝ) < 40 * (rrM D : ℝ) := by linarith
    exact mul_pos (by norm_num) (Real.log_pos this)
  have hceil : 1 ≤ Nat.ceil (2 * Real.log (40 * (rrM D : ℝ))) := Nat.ceil_pos.mpr hlog
  rw [rrEll_def]
  omega

lemma one_le_rrEll {R D : ℕ} (h : Assumption1 R D) : 1 ≤ rrEll D :=
  le_trans (by decide) (two_le_rrEll h)

lemma rrEll_lt_five_log_mul_D_sq {R D : ℕ} (h : Assumption1 R D) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    (rrEll D : ℝ) < 5 * Real.log ((D : ℝ) ^ 2 * (1 - xiZero * (1 - ε)) ^ 2) := by
  have hD : (64 : ℝ) ≤ D := h.D_ge_sixtyFour_real
  have hDpos : (0 : ℝ) < D := h.D_pos_real
  have hDsq : (4096 : ℝ) ≤ (D : ℝ) ^ 2 := by nlinarith
  have hxi : (19 / 20 : ℝ) ≤ 1 - xiZero * (1 - ε) := by
    rw [xiZero_def]
    nlinarith
  have hxi1 : 1 - xiZero * (1 - ε) ≤ 1 := by
    rw [xiZero_def]
    nlinarith
  have hM_cast : 40 * (rrM D : ℝ) = (5 / 4 : ℝ) * (D : ℝ) ^ 2 := by
    rw [rrM_cast h.eight_dvd_D]
    ring
  have hceil_lt : (Nat.ceil (2 * Real.log (40 * (rrM D : ℝ))) : ℝ) <
      2 * Real.log (40 * (rrM D : ℝ)) + 1 := by
    refine Nat.ceil_lt_add_one ?_
    rw [hM_cast]
    have h1 : (1 : ℝ) < (5 / 4 : ℝ) * (D : ℝ) ^ 2 := by nlinarith
    exact mul_nonneg (by norm_num) (Real.log_pos h1).le
  have hlog_M : Real.log (40 * (rrM D : ℝ)) =
      Real.log (5 / 4 : ℝ) + Real.log ((D : ℝ) ^ 2) := by
    rw [hM_cast, Real.log_mul (by norm_num) (pow_ne_zero 2 hDpos.ne')]
  have hℓ_lt : (rrEll D : ℝ) <
      4 * Real.log ((D : ℝ) ^ 2) + 4 * Real.log (5 / 4 : ℝ) + 2 := by
    rw [rrEll_def]
    push_cast
    rw [hlog_M] at hceil_lt ⊢
    linarith
  have hexp2_lt : Real.exp 2 < 9 := by
    have h1 : Real.exp 1 < 3 := Real.exp_one_lt_three
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    nlinarith [Real.exp_pos 1]
  have hpow_lt : ((5 / 4 : ℝ) ^ 4) * ((20 / 19 : ℝ) ^ 10) * Real.exp 2 < (D : ℝ) ^ 2 := by
    have hc1 : ((5 / 4 : ℝ) ^ 4) * ((20 / 19 : ℝ) ^ 10) < 5 := by norm_num
    nlinarith [Real.exp_pos 2]
  have hlog_pow := Real.log_lt_log (by positivity) hpow_lt
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_exp] at hlog_pow
  push_cast at hlog_pow
  have hlog_mono : 5 * Real.log ((D : ℝ) ^ 2 * (19 / 20 : ℝ) ^ 2) ≤
      5 * Real.log ((D : ℝ) ^ 2 * (1 - xiZero * (1 - ε)) ^ 2) := by
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by norm_num)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hxi 2) (by positivity)
  have hlog_eq : Real.log ((D : ℝ) ^ 2 * (19 / 20 : ℝ) ^ 2) =
      Real.log ((D : ℝ) ^ 2) - 2 * Real.log (20 / 19 : ℝ) := by
    rw [Real.log_mul (pow_ne_zero 2 hDpos.ne') (by norm_num), Real.log_pow, Real.log_pow,
      show (19 / 20 : ℝ) = (20 / 19 : ℝ)⁻¹ by norm_num, Real.log_inv]
    push_cast
    ring
  rw [hlog_eq] at hlog_mono
  linarith

lemma rrEll_lt_five_log_D_sq {R D : ℕ} (h : Assumption1 R D) :
    (rrEll D : ℝ) < 5 * Real.log ((D : ℝ) ^ 2) := by
  have h1 := rrEll_lt_five_log_mul_D_sq h le_rfl (by norm_num : (0 : ℝ) < 1)
  have hDpos : (0 : ℝ) < D := h.D_pos_real
  have hle : (D : ℝ) ^ 2 * (1 - xiZero * (1 - (0 : ℝ))) ^ 2 ≤ (D : ℝ) ^ 2 := by
    rw [xiZero_def]
    nlinarith [pow_nonneg hDpos.le 2]
  have hlog : Real.log ((D : ℝ) ^ 2 * (1 - xiZero * (1 - (0 : ℝ))) ^ 2) ≤
      Real.log ((D : ℝ) ^ 2) :=
    Real.log_le_log (by rw [xiZero_def]; positivity) hle
  linarith

/-- Lower integer threshold $R_0 = 100$ in `asm:2`. -/
def rrR0 : ℕ := 100

lemma rrR0_def : rrR0 = 100 := by rw [rrR0]

/-- Lower integer threshold $D_0 = 64$ in `asm:2`. -/
def rrD0 : ℕ := 64

lemma rrD0_def : rrD0 = 64 := by rw [rrD0]

/-- Varying-coefficient checkerboard conditions (`asm:2`):
`Assumption1 R D`, `rrR0 ≤ R`, `rrD0 ≤ D`, `cSize * (rrEll D)^2 ≤ rrM D`, and
`0 < ε ≤ 1/4` with `ε ≤ 20 * cAcc / rrEll D`. -/
def Assumption2 (R D : ℕ) (ε : ℝ) : Prop :=
  Assumption1 R D ∧ rrR0 ≤ R ∧ rrD0 ≤ D ∧
    cSize * (rrEll D : ℝ) ^ 2 ≤ (rrM D : ℝ) ∧
    0 < ε ∧ ε ≤ 1 / 4 ∧ ε ≤ 20 * cAcc / (rrEll D : ℝ)

lemma assumption2_def (R D : ℕ) (ε : ℝ) :
    Assumption2 R D ε = (Assumption1 R D ∧ rrR0 ≤ R ∧ rrD0 ≤ D ∧
      cSize * (rrEll D : ℝ) ^ 2 ≤ (rrM D : ℝ) ∧
      0 < ε ∧ ε ≤ 1 / 4 ∧ ε ≤ 20 * cAcc / (rrEll D : ℝ)) := by
  rw [Assumption2]

lemma Assumption2.assumption1 {R D : ℕ} {ε : ℝ} (h : Assumption2 R D ε) :
    Assumption1 R D := h.1

lemma Assumption2.R_ge_rrR0 {R D : ℕ} {ε : ℝ} (h : Assumption2 R D ε) :
    rrR0 ≤ R := h.2.1

lemma Assumption2.D_ge_rrD0 {R D : ℕ} {ε : ℝ} (h : Assumption2 R D ε) :
    rrD0 ≤ D := h.2.2.1

lemma Assumption2.size_le {R D : ℕ} {ε : ℝ} (h : Assumption2 R D ε) :
    cSize * (rrEll D : ℝ) ^ 2 ≤ (rrM D : ℝ) := h.2.2.2.1

lemma Assumption2.eps_pos {R D : ℕ} {ε : ℝ} (h : Assumption2 R D ε) : 0 < ε :=
  h.2.2.2.2.1

lemma Assumption2.eps_le_quarter {R D : ℕ} {ε : ℝ} (h : Assumption2 R D ε) : ε ≤ 1 / 4 :=
  h.2.2.2.2.2.1

lemma Assumption2.eps_le_acc {R D : ℕ} {ε : ℝ} (h : Assumption2 R D ε) :
    ε ≤ 20 * cAcc / (rrEll D : ℝ) := h.2.2.2.2.2.2

/-- Non-vacuity witness showing `Assumption2` is jointly inhabited (`R = 100`, `D = 65536`). -/
theorem assumption2_witness : Assumption2 100 65536 (cAcc / 100) := by
  have h1 : Assumption1 100 65536 := by
    rw [assumption1_iff]
    refine ⟨by omega, by decide, by omega, by decide⟩
  have hM_eq : rrM 65536 = 134217728 := by norm_num [rrM]
  have h40M : (40 * (rrM 65536 : ℝ)) < Real.exp 33 := by
    rw [hM_eq]
    have hexp2 : (2 : ℝ) ^ 33 < Real.exp 33 := by
      calc (2 : ℝ) ^ 33 < (Real.exp 1) ^ 33 := pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num)
            (by norm_num)
        _ = Real.exp ((33 : ℕ) : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
        _ = Real.exp 33 := by norm_num
    have hnum : (40 * (134217728 : ℝ)) < (2 : ℝ) ^ 33 := by norm_num
    exact hnum.trans hexp2
  have hlog40M : Real.log (40 * (rrM 65536 : ℝ)) < 33 := by
    have hpos : 0 < 40 * (rrM 65536 : ℝ) := by rw [hM_eq]; norm_num
    have hl := Real.log_lt_log hpos h40M
    rwa [Real.log_exp] at hl
  have hceil_le : Nat.ceil (2 * Real.log (40 * (rrM 65536 : ℝ))) ≤ 66 := by
    have h66 : 2 * Real.log (40 * (rrM 65536 : ℝ)) ≤ ((66 : ℕ) : ℝ) := by
      have hreal : (66 : ℝ) = ((66 : ℕ) : ℝ) := by norm_num
      linarith [hlog40M]
    exact Nat.ceil_le.mpr h66
  have hℓ_le : rrEll 65536 ≤ 132 := by
    rw [rrEll_def]
    omega
  have hlog80 : Real.log 80 < 7 := by
    have hexp7 : (80 : ℝ) < Real.exp 7 := by
      have h27 : (2 : ℝ) ^ 7 < Real.exp 7 := by
        calc (2 : ℝ) ^ 7 < (Real.exp 1) ^ 7 := pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num)
              (by norm_num)
          _ = Real.exp ((7 : ℕ) : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
          _ = Real.exp 7 := by norm_num
      linarith [show (80 : ℝ) < (2 : ℝ) ^ 7 by norm_num]
    have hl := Real.log_lt_log (by norm_num) hexp7
    rwa [Real.log_exp] at hl
  have hsqrt2_lt : √2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have ha_ge : (1 / 10 : ℝ) < bernsteinAbsConst := by
    have h10 : (1 / 10 : ℝ) < 1 / (4 * (1 + √2)) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      linarith
    exact h10.trans_le one_div_four_one_add_sqrt_two_le_bernsteinAbsConst
  have hcSize_lt : cSize < 5600 := by
    rw [cSize_def, div_lt_iff₀ (sq_pos_of_pos bernsteinAbsConst_pos)]
    have ha_sq : (1 / 100 : ℝ) < bernsteinAbsConst ^ 2 := by nlinarith
    nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 80)]
  have hℓ_real_le : (rrEll 65536 : ℝ) ≤ 132 := by exact_mod_cast hℓ_le
  have hsize : cSize * (rrEll 65536 : ℝ) ^ 2 ≤ (rrM 65536 : ℝ) := by
    have hℓ_sq : (rrEll 65536 : ℝ) ^ 2 ≤ 132 ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hℓ_real_le 2
    have hm_cast : (rrM 65536 : ℝ) = 134217728 := by rw [hM_eq]; norm_num
    rw [hm_cast]
    nlinarith [cSize_pos]
  have hcAcc_pos := cAcc_pos
  have hcAcc_le : cAcc ≤ 1 / 512 := by
    rw [cAcc_def]
    have hexp_le : Real.exp (-320 / 49) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have ha_le := bernsteinAbsConst_le_one_fourth
    nlinarith
  have hacc : cAcc / 100 ≤ 20 * cAcc / (rrEll 65536 : ℝ) := by
    have hℓ_pos : (0 : ℝ) < (rrEll 65536 : ℝ) := by exact_mod_cast one_le_rrEll h1
    rw [le_div_iff₀ hℓ_pos]
    nlinarith
  exact ⟨h1, by decide, by decide, hsize, by positivity, by linarith, hacc⟩

end ParametersAndAssumption2

/-! ### 2. Translated prior, support inclusion, and coefficient validity -/

section VaryingPrior

/-- Target lag $s_{0,2} = 16 R / 5$. -/
def rrLocS (R : ℕ) : ℕ := 16 * R / 5

lemma rrLocS_def (R : ℕ) : rrLocS R = 16 * R / 5 := by rw [rrLocS]

lemma one_le_rrLocS {R D : ℕ} (h : Assumption1 R D) : 1 ≤ rrLocS R := by
  have hR := h.hundred_le_R
  rw [rrLocS_def]
  omega

/-- Hinge threshold shift $\tau := p_{s_{0,2}} / (2 w_{s_{0,2}})$. -/
noncomputable def rrLocTau (R : ℕ) : ℝ :=
  rrP R (rrLocS R) / (2 * rrW R (rrLocS R))

lemma rrLocTau_def (R : ℕ) : rrLocTau R = rrP R (rrLocS R) / (2 * rrW R (rrLocS R)) := by
  rw [rrLocTau]

/-- Positive-part separation gap $\gamma_\ell = \mathrm{absApproxError}(\ell)$. -/
noncomputable def rrLocGamma (D : ℕ) : ℝ := absApproxError (rrEll D)

lemma rrLocGamma_def (D : ℕ) : rrLocGamma D = absApproxError (rrEll D) := by rw [rrLocGamma]

/-- Scaled accuracy parameter $\eta := \xi_0 \varepsilon$. -/
noncomputable def rrLocEta (ε : ℝ) : ℝ := xiZero * ε

lemma rrLocEta_def (ε : ℝ) : rrLocEta ε = xiZero * ε := by rw [rrLocEta]

/-- Scaling amplitude $h := 32 \eta / (w \gamma_\ell)$ (`eq:loc-translated-prior`). -/
noncomputable def rrLocH (R D : ℕ) (ε : ℝ) : ℝ :=
  32 * rrLocEta ε / (rrW R (rrLocS R) * rrLocGamma D)

lemma rrLocH_def (R D : ℕ) (ε : ℝ) :
    rrLocH R D ε = 32 * rrLocEta ε / (rrW R (rrLocS R) * rrLocGamma D) := by
  rw [rrLocH]

/-- Affine translation $z \mapsto \tau + h z$. -/
noncomputable def rrLocAffine (R D : ℕ) (ε z : ℝ) : ℝ :=
  rrLocTau R + rrLocH R D ε * z

lemma rrLocAffine_def (R D : ℕ) (ε z : ℝ) :
    rrLocAffine R D ε z = rrLocTau R + rrLocH R D ε * z := by
  rw [rrLocAffine]

/-- Hidden-block prior $\mu_0$ on $\mathbb{R}$, the pushforward of $\nu_0$ under
$z \mapsto \tau + h z$. -/
noncomputable def rrLocMu0 (R D : ℕ) (ε : ℝ) : Measure ℝ :=
  (momentMatchMeasure₀ (rrEll D)).map (rrLocAffine R D ε)

lemma rrLocMu0_def (R D : ℕ) (ε : ℝ) :
    rrLocMu0 R D ε = (momentMatchMeasure₀ (rrEll D)).map (rrLocAffine R D ε) := by
  rw [rrLocMu0]

/-- Hidden-block prior $\mu_1$ on $\mathbb{R}$, the pushforward of $\nu_1$ under
$z \mapsto \tau + h z$. -/
noncomputable def rrLocMu1 (R D : ℕ) (ε : ℝ) : Measure ℝ :=
  (momentMatchMeasure₁ (rrEll D)).map (rrLocAffine R D ε)

lemma rrLocMu1_def (R D : ℕ) (ε : ℝ) :
    rrLocMu1 R D ε = (momentMatchMeasure₁ (rrEll D)).map (rrLocAffine R D ε) := by
  rw [rrLocMu1]

private lemma measurable_rrLocAffine (R D : ℕ) (ε : ℝ) : Measurable (rrLocAffine R D ε) := by
  rw [show rrLocAffine R D ε = fun z ↦ rrLocTau R + rrLocH R D ε * z from
    funext (rrLocAffine_def R D ε)]
  fun_prop

private lemma continuous_rrLocAffine (R D : ℕ) (ε : ℝ) : Continuous (rrLocAffine R D ε) := by
  rw [show rrLocAffine R D ε = fun z ↦ rrLocTau R + rrLocH R D ε * z from
    funext (rrLocAffine_def R D ε)]
  fun_prop

instance instIsProbabilityMeasureRrLocMu0 (R D : ℕ) (ε : ℝ) :
    IsProbabilityMeasure (rrLocMu0 R D ε) := by
  rw [rrLocMu0_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_rrLocAffine R D ε).aemeasurable).mpr
    inferInstance

instance instIsProbabilityMeasureRrLocMu1 (R D : ℕ) (ε : ℝ) :
    IsProbabilityMeasure (rrLocMu1 R D ε) := by
  rw [rrLocMu1_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_rrLocAffine R D ε).aemeasurable).mpr
    inferInstance

/-- Atomic support set $\mathrm{supp}(\mu_0) := \{x : \mu_0(\{x\}) \ne 0\}$. -/
def rrLocSupp0 (R D : ℕ) (ε : ℝ) : Set ℝ := {x : ℝ | rrLocMu0 R D ε {x} ≠ 0}

lemma rrLocSupp0_def (R D : ℕ) (ε : ℝ) :
    rrLocSupp0 R D ε = {x : ℝ | rrLocMu0 R D ε {x} ≠ 0} := by
  rw [rrLocSupp0]

lemma mem_rrLocSupp0_iff (R D : ℕ) (ε x : ℝ) :
    x ∈ rrLocSupp0 R D ε ↔ rrLocMu0 R D ε {x} ≠ 0 := by
  rw [rrLocSupp0_def, Set.mem_ofPred_eq]

/-- Atomic support set $\mathrm{supp}(\mu_1) := \{x : \mu_1(\{x\}) \ne 0\}$. -/
def rrLocSupp1 (R D : ℕ) (ε : ℝ) : Set ℝ := {x : ℝ | rrLocMu1 R D ε {x} ≠ 0}

lemma rrLocSupp1_def (R D : ℕ) (ε : ℝ) :
    rrLocSupp1 R D ε = {x : ℝ | rrLocMu1 R D ε {x} ≠ 0} := by
  rw [rrLocSupp1]

lemma mem_rrLocSupp1_iff (R D : ℕ) (ε x : ℝ) :
    x ∈ rrLocSupp1 R D ε ↔ rrLocMu1 R D ε {x} ≠ 0 := by
  rw [rrLocSupp1_def, Set.mem_ofPred_eq]

private lemma finite_map_support (ν : Measure ℝ) (R D : ℕ) (ε : ℝ)
    (hsupp : ∃ S : Finset ℝ,
      (∀ z ∈ S, z ∈ Set.Icc (-1 : ℝ) 1) ∧ ν (S : Set ℝ)ᶜ = 0) :
    {x : ℝ | (ν.map (rrLocAffine R D ε)) {x} ≠ 0}.Finite := by
  obtain ⟨S, _, hS0⟩ := hsupp
  let T : Finset ℝ := S.image (rrLocAffine R D ε)
  have hT0 : (ν.map (rrLocAffine R D ε)) (T : Set ℝ)ᶜ = 0 := by
    rw [Measure.map_apply (measurable_rrLocAffine R D ε) (MeasurableSet.compl T.measurableSet)]
    refine measure_mono_null (fun z hz ↦ ?_) hS0
    intro hzS
    exact hz (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hzS))
  refine T.finite_toSet.subset ?_
  intro x hx
  by_contra hnot
  exact hx (measure_mono_null (Set.singleton_subset_iff.mpr hnot) hT0)

lemma finite_rrLocSupp0 (R D : ℕ) (ε : ℝ) : (rrLocSupp0 R D ε).Finite := by
  rw [rrLocSupp0, rrLocMu0_def]
  exact finite_map_support _ R D ε (exists_finset_support_momentMatchMeasure₀ (rrEll D))

lemma finite_rrLocSupp1 (R D : ℕ) (ε : ℝ) : (rrLocSupp1 R D ε).Finite := by
  rw [rrLocSupp1, rrLocMu1_def]
  exact finite_map_support _ R D ε (exists_finset_support_momentMatchMeasure₁ (rrEll D))

lemma rrLocGamma_ge {R D : ℕ} (h : Assumption1 R D) :
    bernsteinAbsConst / (rrEll D : ℝ) ≤ rrLocGamma D := by
  rw [rrLocGamma_def]
  exact bernsteinAbsConst_div_le_absApproxError (one_le_rrEll h)

lemma rrLocGamma_pos {R D : ℕ} (h : Assumption1 R D) : 0 < rrLocGamma D := by
  have hℓ : (0 : ℝ) < (rrEll D : ℝ) := by exact_mod_cast one_le_rrEll h
  exact lt_of_lt_of_le (div_pos bernsteinAbsConst_pos hℓ) (rrLocGamma_ge h)

lemma rrLocH_pos {R D : ℕ} {ε : ℝ} (h : Assumption2 R D ε) : 0 < rrLocH R D ε := by
  have hw := rrW_pos h.assumption1 (one_le_rrLocS h.assumption1)
  have hγ := rrLocGamma_pos h.assumption1
  have hη : 0 < rrLocEta ε := by rw [rrLocEta_def]; exact mul_pos xiZero_pos h.eps_pos
  rw [rrLocH_def]
  positivity

lemma rrLocH_le_half_tau {R D : ℕ} {ε : ℝ} (h : Assumption2 R D ε) :
    rrLocH R D ε ≤ rrLocTau R / 2 := by
  obtain ⟨_, ⟨hp_lo, _⟩, _, _, _⟩ := lem_rr_localised_lag_bounds h.assumption1
  have hw := rrW_pos h.assumption1 (one_le_rrLocS h.assumption1)
  have hγ := rrLocGamma_pos h.assumption1
  have hη_le : rrLocEta ε ≤ cAcc / (rrEll D : ℝ) := by
    rw [rrLocEta_def, xiZero_def]
    calc (1 / 20 : ℝ) * ε ≤ (1 / 20 : ℝ) * (20 * cAcc / (rrEll D : ℝ)) :=
          mul_le_mul_of_nonneg_left h.eps_le_acc (by norm_num)
      _ = cAcc / (rrEll D : ℝ) := by ring
  have hcAcc : cAcc / (rrEll D : ℝ) ≤ rrP R (rrLocS R) * rrLocGamma D / 128 := by
    rw [cAcc_def]
    have hγ_ge := rrLocGamma_ge h.assumption1
    have hℓ_pos : (0 : ℝ) < (rrEll D : ℝ) := by exact_mod_cast one_le_rrEll h.assumption1
    calc Real.exp (-320 / 49) * bernsteinAbsConst / 128 / (rrEll D : ℝ)
        = (Real.exp (-320 / 49) * (bernsteinAbsConst / (rrEll D : ℝ))) / 128 := by ring
      _ ≤ (rrP R (rrLocS R) * rrLocGamma D) / 128 := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul hp_lo hγ_ge (div_nonneg bernsteinAbsConst_pos.le hℓ_pos.le)
              (rrP_nonneg h.assumption1 _)) (by norm_num)
  have hηp : rrLocEta ε ≤ rrP R (rrLocS R) * rrLocGamma D / 128 := hη_le.trans hcAcc
  rw [rrLocH_def, rrLocTau_def]
  rw [div_le_div_iff₀ (mul_pos hw hγ) (by positivity)]
  have hwne := hw.ne'
  have h2 : (rrP R (rrLocS R) / (2 * rrW R (rrLocS R))) * (rrW R (rrLocS R) * rrLocGamma D) =
      rrP R (rrLocS R) * rrLocGamma D / 2 := by
    field_simp
  calc 32 * rrLocEta ε * 2
      = 64 * rrLocEta ε := by ring
    _ ≤ 64 * (rrP R (rrLocS R) * rrLocGamma D / 128) := by gcongr
    _ = rrP R (rrLocS R) * rrLocGamma D / 2 := by ring
    _ = (rrP R (rrLocS R) / (2 * rrW R (rrLocS R))) *
          (rrW R (rrLocS R) * rrLocGamma D) := h2.symm

/-- Hidden-coefficient support inclusion (`lem:loc-hidden-coefficient-support`):
for both $i \in \{0, 1\}$, $\mu_i$ is finitely supported inside
$[\tau / 2, 3\tau / 2] \subset (0, 3 / 200)$. -/
theorem lem_loc_hidden_coefficient_support {R D : ℕ} {ε : ℝ} (h : Assumption2 R D ε) :
    ((rrLocMu0 R D ε) (Set.Icc (rrLocTau R / 2) (3 * rrLocTau R / 2))ᶜ = 0 ∧
      rrLocSupp0 R D ε ⊆ Set.Icc (rrLocTau R / 2) (3 * rrLocTau R / 2)) ∧
    ((rrLocMu1 R D ε) (Set.Icc (rrLocTau R / 2) (3 * rrLocTau R / 2))ᶜ = 0 ∧
      rrLocSupp1 R D ε ⊆ Set.Icc (rrLocTau R / 2) (3 * rrLocTau R / 2)) ∧
    (rrLocMu0 R D ε (rrLocSupp0 R D ε)ᶜ = 0 ∧
      rrLocMu1 R D ε (rrLocSupp1 R D ε)ᶜ = 0) ∧
    (0 < rrLocTau R / 2 ∧ 3 * rrLocTau R / 2 < 3 / 200) := by
  obtain ⟨_, _, _, ⟨htau_pos, htau_lt, _⟩, _⟩ := lem_rr_localised_lag_bounds h.assumption1
  change 0 < rrLocTau R at htau_pos
  change rrLocTau R < 0.00658 at htau_lt
  have hh0 := rrLocH_pos h
  have hh_le := rrLocH_le_half_tau h
  have himg_mem : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      rrLocAffine R D ε z ∈ Set.Icc (rrLocTau R / 2) (3 * rrLocTau R / 2) := fun z hz ↦ by
    rw [rrLocAffine_def]
    refine ⟨?_, ?_⟩ <;> nlinarith [hz.1, hz.2]
  have haux (ν : Measure ℝ) (hsupp : ∃ S : Finset ℝ,
      (∀ z ∈ S, z ∈ Set.Icc (-1 : ℝ) 1) ∧ ν (S : Set ℝ)ᶜ = 0) :
      (ν.map (rrLocAffine R D ε)) (Set.Icc (rrLocTau R / 2) (3 * rrLocTau R / 2))ᶜ = 0 ∧
      {x : ℝ | (ν.map (rrLocAffine R D ε)) {x} ≠ 0} ⊆
        Set.Icc (rrLocTau R / 2) (3 * rrLocTau R / 2) ∧
      (ν.map (rrLocAffine R D ε)) {x : ℝ | (ν.map (rrLocAffine R D ε)) {x} ≠ 0}ᶜ = 0 := by
    obtain ⟨S, hS_sub, hS0⟩ := hsupp
    let T : Finset ℝ := S.image (rrLocAffine R D ε)
    have hT_sub : (T : Set ℝ) ⊆ Set.Icc (rrLocTau R / 2) (3 * rrLocTau R / 2) := by
      intro x hx
      rw [Finset.mem_coe, Finset.mem_image] at hx
      rcases hx with ⟨z, hz, rfl⟩
      exact himg_mem z (hS_sub z hz)
    have hT0 : (ν.map (rrLocAffine R D ε)) (T : Set ℝ)ᶜ = 0 := by
      rw [Measure.map_apply (measurable_rrLocAffine R D ε) (MeasurableSet.compl T.measurableSet)]
      refine measure_mono_null (fun z hz ↦ ?_) hS0
      intro hzS
      exact hz (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hzS))
    have hIcc0 : (ν.map (rrLocAffine R D ε)) (Set.Icc (rrLocTau R / 2) (3 * rrLocTau R / 2))ᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.mpr hT_sub) hT0
    have hsupp_T : {x : ℝ | (ν.map (rrLocAffine R D ε)) {x} ≠ 0} ⊆ (T : Set ℝ) := by
      intro x hx
      by_contra hnot
      exact hx (measure_mono_null (Set.singleton_subset_iff.mpr hnot) hT0)
    have hsupp0 :
        (ν.map (rrLocAffine R D ε)) {x : ℝ | (ν.map (rrLocAffine R D ε)) {x} ≠ 0}ᶜ = 0 := by
      let Z : Finset ℝ := T.filter fun x ↦ (ν.map (rrLocAffine R D ε)) {x} = 0
      have hsub : {x : ℝ | (ν.map (rrLocAffine R D ε)) {x} ≠ 0}ᶜ ⊆
          (T : Set ℝ)ᶜ ∪ (Z : Set ℝ) := fun x hx ↦ by
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hx
        by_cases hxT : x ∈ T
        · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hxT, hx⟩))
        · exact Or.inl hxT
      have hZ0 : (ν.map (rrLocAffine R D ε)) (Z : Set ℝ) = 0 := by
        rw [← MeasureTheory.sum_measure_singleton (μ := ν.map (rrLocAffine R D ε)) (s := Z)]
        exact Finset.sum_eq_zero fun x hx ↦ (Finset.mem_filter.mp hx).2
      exact measure_mono_null hsub (measure_union_null hT0 hZ0)
    exact ⟨hIcc0, hsupp_T.trans hT_sub, hsupp0⟩
  obtain ⟨h0a, h0b, h0c⟩ := haux _ (exists_finset_support_momentMatchMeasure₀ (rrEll D))
  obtain ⟨h1a, h1b, h1c⟩ := haux _ (exists_finset_support_momentMatchMeasure₁ (rrEll D))
  rw [rrLocMu0_def, rrLocMu1_def, rrLocSupp0, rrLocSupp1, rrLocMu0_def, rrLocMu1_def]
  exact ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩, ⟨h0c, h1c⟩, ⟨by linarith, by linarith⟩⟩

/-- Expected hidden-block hinge $\bar{g}_0 := \mathbb{E}_{\mu_0}[g_{s_{0,2}}(U)]$. -/
noncomputable def rrLocGBar0 (R D : ℕ) (ε : ℝ) : ℝ :=
  ∫ u, rrHinge R (rrLocS R) u ∂(rrLocMu0 R D ε)

/-- Expected hidden-block hinge $\bar{g}_1 := \mathbb{E}_{\mu_1}[g_{s_{0,2}}(U)]$. -/
noncomputable def rrLocGBar1 (R D : ℕ) (ε : ℝ) : ℝ :=
  ∫ u, rrHinge R (rrLocS R) u ∂(rrLocMu1 R D ε)

lemma rrLocGBar0_def (R D : ℕ) (ε : ℝ) :
    rrLocGBar0 R D ε = ∫ u, rrHinge R (rrLocS R) u ∂(rrLocMu0 R D ε) := by rw [rrLocGBar0]

lemma rrLocGBar1_def (R D : ℕ) (ε : ℝ) :
    rrLocGBar1 R D ε = ∫ u, rrHinge R (rrLocS R) u ∂(rrLocMu1 R D ε) := by rw [rrLocGBar1]

private lemma rrHinge_loc_linear {R D : ℕ} {ε : ℝ} (h : Assumption2 R D ε) {z : ℝ}
    (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    rrHinge R (rrLocS R) (rrLocAffine R D ε z) =
      rrW R (rrLocS R) * rrLocH R D ε * max z 0 := by
  have hw := rrW_pos h.assumption1 (one_le_rrLocS h.assumption1)
  have hτ_pos : 0 < rrLocTau R := by
    have := rrLocH_pos h
    linarith [rrLocH_le_half_tau h]
  have hu_pos : 0 ≤ rrLocAffine R D ε z := by
    rw [rrLocAffine_def]
    nlinarith [hz.1, hz.2, rrLocH_pos h, rrLocH_le_half_tau h]
  rw [rrHinge_apply, abs_of_nonneg hu_pos, rrLocAffine_def, rrLocTau_def]
  have hid : rrW R (rrLocS R) * (rrP R (rrLocS R) / (2 * rrW R (rrLocS R)) +
      rrLocH R D ε * z) - rrP R (rrLocS R) / 2 =
      rrW R (rrLocS R) * rrLocH R D ε * z := by
    have hwne : rrW R (rrLocS R) ≠ 0 := hw.ne'
    field_simp
    ring
  rw [hid, show (0 : ℝ) = rrW R (rrLocS R) * rrLocH R D ε * 0 by ring,
    ← mul_max_of_nonneg _ _ (mul_pos hw (rrLocH_pos h)).le]
  simp

private lemma rrLocGBar_eq_mul_posPart {R D : ℕ} {ε : ℝ} (h : Assumption2 R D ε)
    (ν : Measure ℝ) (hν : ν (Set.Icc (-1 : ℝ) 1)ᶜ = 0) :
    ∫ u, rrHinge R (rrLocS R) u ∂(ν.map (rrLocAffine R D ε)) =
      rrW R (rrLocS R) * rrLocH R D ε * ∫ z, max z 0 ∂ν := by
  have hcont_hinge : Continuous (fun u : ℝ ↦ rrHinge R (rrLocS R) u) := by
    rw [show (fun u : ℝ ↦ rrHinge R (rrLocS R) u) =
      fun u : ℝ ↦ max (rrW R (rrLocS R) * |u| - rrP R (rrLocS R) / 2) 0 from
      funext (rrHinge_apply R (rrLocS R))]
    fun_prop
  rw [integral_map (measurable_rrLocAffine R D ε).aemeasurable hcont_hinge.aestronglyMeasurable]
  have hae : (fun z ↦ rrHinge R (rrLocS R) (rrLocAffine R D ε z)) =ᵐ[ν]
      (fun z ↦ rrW R (rrLocS R) * rrLocH R D ε * max z 0) := by
    filter_upwards [ae_iff.mpr hν] with z hz
    exact rrHinge_loc_linear h hz
  rw [integral_congr_ae hae, integral_const_mul]

/-- Exact hinge-mean separation (`eq:loc-exact-hinge`): $\bar{g}_1 - \bar{g}_0 = 32\eta$. -/
theorem rrLocGBar1_sub_rrLocGBar0 {R D : ℕ} {ε : ℝ} (h : Assumption2 R D ε) :
    rrLocGBar1 R D ε - rrLocGBar0 R D ε = 32 * rrLocEta ε := by
  rw [rrLocGBar1_def, rrLocGBar0_def, rrLocMu1_def, rrLocMu0_def,
    rrLocGBar_eq_mul_posPart h _ (momentMatchMeasure₁_compl_Icc_eq_zero _),
    rrLocGBar_eq_mul_posPart h _ (momentMatchMeasure₀_compl_Icc_eq_zero _),
    ← mul_sub, integral_posPart_momentMatchMeasure₁_sub_momentMatchMeasure₀, ← rrLocGamma_def]
  have hw := (rrW_pos h.assumption1 (one_le_rrLocS h.assumption1)).ne'
  have hγ := (rrLocGamma_pos h.assumption1).ne'
  rw [rrLocH_def]
  field_simp

lemma rrLocGBar_nonneg_and_le {R D : ℕ} {ε : ℝ} (h : Assumption2 R D ε) :
    0 ≤ rrLocGBar0 R D ε ∧ rrLocGBar0 R D ε ≤ rrW R (rrLocS R) * rrLocH R D ε ∧
    0 ≤ rrLocGBar1 R D ε ∧ rrLocGBar1 R D ε ≤ rrW R (rrLocS R) * rrLocH R D ε ∧
    0 ≤ (rrLocGBar0 R D ε + rrLocGBar1 R D ε) / 2 ∧
    (rrLocGBar0 R D ε + rrLocGBar1 R D ε) / 2 ≤ rrP R (rrLocS R) / 4 := by
  have hw := rrW_pos h.assumption1 (one_le_rrLocS h.assumption1)
  have hh := rrLocH_pos h
  have hh_le := rrLocH_le_half_tau h
  have hwh_le : rrW R (rrLocS R) * rrLocH R D ε ≤ rrP R (rrLocS R) / 4 := by
    have hmul := mul_le_mul_of_nonneg_left hh_le hw.le
    rw [rrLocTau_def] at hmul
    have hwne := hw.ne'
    calc rrW R (rrLocS R) * rrLocH R D ε
        ≤ rrW R (rrLocS R) * (rrP R (rrLocS R) / (2 * rrW R (rrLocS R)) / 2) := hmul
      _ = rrP R (rrLocS R) / 4 := by field_simp; ring
  have hint_bounds (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
      (hint : Integrable (fun z : ℝ ↦ max z 0) ν) :
      0 ≤ ∫ z, max z 0 ∂ν ∧ ∫ z, max z 0 ∂ν ≤ 1 := by
    refine ⟨integral_nonneg fun z ↦ le_max_right z 0, ?_⟩
    have hae : (fun z : ℝ ↦ max z 0) ≤ᵐ[ν] (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [ae_iff.mpr hν] with z hz
      exact max_le hz.2 (by norm_num)
    exact (integral_mono_ae hint (integrable_const (1 : ℝ)) hae).trans_eq (by simp)
  obtain ⟨h00, h01⟩ := hint_bounds (momentMatchMeasure₀ (rrEll D))
    (momentMatchMeasure₀_compl_Icc_eq_zero _) (integrable_of_momentMatchMeasure₀ _ _)
  obtain ⟨h10, h11⟩ := hint_bounds (momentMatchMeasure₁ (rrEll D))
    (momentMatchMeasure₁_compl_Icc_eq_zero _) (integrable_of_momentMatchMeasure₁ _ _)
  rw [rrLocGBar0_def, rrLocGBar1_def, rrLocMu0_def, rrLocMu1_def,
    rrLocGBar_eq_mul_posPart h _ (momentMatchMeasure₀_compl_Icc_eq_zero _),
    rrLocGBar_eq_mul_posPart h _ (momentMatchMeasure₁_compl_Icc_eq_zero _)]
  have hwh_nn : 0 ≤ rrW R (rrLocS R) * rrLocH R D ε := mul_nonneg hw.le hh.le
  refine ⟨mul_nonneg hwh_nn h00, mul_le_of_le_one_right hwh_nn h01,
    mul_nonneg hwh_nn h10, mul_le_of_le_one_right hwh_nn h11, ?_, ?_⟩
  · nlinarith [mul_nonneg hwh_nn h00, mul_nonneg hwh_nn h10]
  · nlinarith [mul_le_of_le_one_right hwh_nn h01, mul_le_of_le_one_right hwh_nn h11]

/-- Calibrated control coefficient $c$ satisfying `eq:loc-control-calibration`:
$g_{s_{0,2}}(c) = 8(\xi_0 - b) - \frac{\bar{g}_0 + \bar{g}_1}{2}$. -/
noncomputable def rrLocC (R D : ℕ) (ε : ℝ) : ℝ :=
  (8 * (xiZero - rrB R D (rrLocS R)) - (rrLocGBar0 R D ε + rrLocGBar1 R D ε) / 2 +
    rrP R (rrLocS R) / 2) / rrW R (rrLocS R)

lemma rrLocC_def (R D : ℕ) (ε : ℝ) :
    rrLocC R D ε =
      (8 * (xiZero - rrB R D (rrLocS R)) - (rrLocGBar0 R D ε + rrLocGBar1 R D ε) / 2 +
        rrP R (rrLocS R) / 2) / rrW R (rrLocS R) := by
  rw [rrLocC]

private lemma exp_neg_320_99_gt : (0.03946 : ℝ) < Real.exp (-320 / 99) := by
  have h1 : Real.exp (320 / 99 : ℝ) < (0.03946 : ℝ)⁻¹ := by
    have hexp_lt : Real.exp 1 < 2.7183 := by linarith [Real.exp_one_lt_d9]
    have hexp16 : (Real.exp 1) ^ 16 < (8887062 : ℝ) :=
      lt_trans (pow_lt_pow_left₀ hexp_lt (Real.exp_pos 1).le (by decide)) (by norm_num)
    have hpow20 : (Real.exp 1) ^ 320 < (8887062 : ℝ) ^ 20 := by
      rw [show (320 : ℕ) = 16 * 20 by decide, pow_mul]
      exact pow_lt_pow_left₀ hexp16 (by positivity) (by decide)
    have hx5 : (10452365 : ℝ) ≤ ((0.03946 : ℝ)⁻¹) ^ 5 := by norm_num
    have hpow_hi : (8887062 : ℝ) ^ 20 < (10452365 : ℝ) ^ 19 * ((0.03946 : ℝ)⁻¹) ^ 4 := by
      norm_num
    have hpow_end : (10452365 : ℝ) ^ 19 * ((0.03946 : ℝ)⁻¹) ^ 4 ≤ ((0.03946 : ℝ)⁻¹) ^ 99 := by
      calc (10452365 : ℝ) ^ 19 * ((0.03946 : ℝ)⁻¹) ^ 4
          ≤ (((0.03946 : ℝ)⁻¹) ^ 5) ^ 19 * ((0.03946 : ℝ)⁻¹) ^ 4 := by gcongr
        _ = ((0.03946 : ℝ)⁻¹) ^ 99 := by ring
    have hpow99 : (Real.exp (320 / 99 : ℝ)) ^ 99 < ((0.03946 : ℝ)⁻¹) ^ 99 := by
      rw [← Real.exp_nat_mul, show ((99 : ℕ) : ℝ) * (320 / 99 : ℝ) = ((320 : ℕ) : ℝ) * (1 : ℝ) by
        norm_num, Real.exp_nat_mul]
      exact hpow20.trans (hpow_hi.trans_le hpow_end)
    exact lt_of_pow_lt_pow_left₀ 99 (by positivity) hpow99
  rw [show (-320 / 99 : ℝ) = -(320 / 99 : ℝ) by ring, Real.exp_neg]
  simpa using inv_strictAnti₀ (Real.exp_pos (320 / 99 : ℝ)) h1

private lemma exp_neg_16_5_lt : Real.exp (-16 / 5) < (0.04077 : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg (x := (16 / 5 : ℝ)) (by norm_num) 13
  have hnum : (0.04077 : ℝ)⁻¹ < ∑ i ∈ range 13, (16 / 5 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]
    norm_num
  rw [show (-16 / 5 : ℝ) = -(16 / 5 : ℝ) by ring, Real.exp_neg]
  exact inv_lt_of_inv_lt₀ (by norm_num) (hnum.trans_le hsum)

private lemma exp_neg_32_5_lt : Real.exp (-32 / 5) < (0.001662 : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg (x := (32 / 5 : ℝ)) (by norm_num) 21
  have hnum : (0.001662 : ℝ)⁻¹ < ∑ i ∈ range 21, (32 / 5 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]
    norm_num
  rw [show (-32 / 5 : ℝ) = -(32 / 5 : ℝ) by ring, Real.exp_neg]
  exact inv_lt_of_inv_lt₀ (by norm_num) (hnum.trans_le hsum)

private lemma exp_neg_319_100_lt : Real.exp (-319 / 100) < (0.04118 : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg (x := (319 / 100 : ℝ)) (by norm_num) 13
  have hnum : (0.04118 : ℝ)⁻¹ <
      ∑ i ∈ range 13, (319 / 100 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]
    norm_num
  rw [show (-319 / 100 : ℝ) = -(319 / 100 : ℝ) by ring, Real.exp_neg]
  exact inv_lt_of_inv_lt₀ (by norm_num) (hnum.trans_le hsum)

/-- Control-coefficient validity (`lem:coefficient-validity-check`): $0.556 < c < 0.753$, so
$c \in (-1, 1)$ and $g_{s_{0,2}}(c)$ satisfies `eq:loc-control-calibration`. -/
theorem lem_coefficient_validity_check {R D : ℕ} {ε : ℝ} (h : Assumption2 R D ε) :
    (0.556 < rrLocC R D ε ∧ rrLocC R D ε < 0.753) ∧
    |rrLocC R D ε| < 1 ∧
    rrHinge R (rrLocS R) (rrLocC R D ε) =
      8 * (xiZero - rrB R D (rrLocS R)) - (rrLocGBar0 R D ε + rrLocGBar1 R D ε) / 2 := by
  obtain ⟨_, ⟨hp_lo, hp_hi⟩, ⟨hw_lo, hw_hi⟩, _, ⟨hb_lo, hb_hi⟩⟩ :=
    lem_rr_localised_lag_bounds h.assumption1
  have hb_lo' : (31 / 32 : ℝ) * 0.03946 < rrB R D (rrLocS R) :=
    lt_of_lt_of_le (by nlinarith [exp_neg_320_99_gt]) hb_lo
  have hb_hi' : rrB R D (rrLocS R) < 0.04077 + 0.001662 / 64 :=
    lt_of_le_of_lt hb_hi (by linarith [exp_neg_16_5_lt, exp_neg_32_5_lt])
  have hw_lo' : (16 / 5 : ℝ) * 0.03946 < rrW R (rrLocS R) :=
    lt_of_lt_of_le (by linarith [exp_neg_320_99_gt]) hw_lo
  have hw_hi' : rrW R (rrLocS R) < (16 / 5 : ℝ) * 0.04118 :=
    lt_of_le_of_lt hw_hi (by linarith [exp_neg_319_100_lt])
  have hp_hi' : rrP R (rrLocS R) < 0.001662 := hp_hi.trans_lt exp_neg_32_5_lt
  have hp_pos : 0 < rrP R (rrLocS R) := rrP_pos h.assumption1 (rrLocS R)
  have hw_pos : 0 < rrW R (rrLocS R) := rrW_pos h.assumption1 (one_le_rrLocS h.assumption1)
  have hg_bounds := rrLocGBar_nonneg_and_le h
  have hnum_lo : 8 * (xiZero - rrB R D (rrLocS R)) + rrP R (rrLocS R) / 4 ≤
      8 * (xiZero - rrB R D (rrLocS R)) - (rrLocGBar0 R D ε + rrLocGBar1 R D ε) / 2 +
        rrP R (rrLocS R) / 2 := by linarith [hg_bounds.2.2.2.2.2]
  have hc_lo : 0.556 < rrLocC R D ε := by
    rw [rrLocC_def, lt_div_iff₀ hw_pos, xiZero_def]
    nlinarith [hb_hi', hw_hi', hp_pos]
  have hc_hi : rrLocC R D ε < 0.753 := by
    rw [rrLocC_def, div_lt_iff₀ hw_pos, xiZero_def]
    nlinarith [hb_lo', hw_lo', hp_hi', hg_bounds.2.2.2.2.1]
  have hc_abs : |rrLocC R D ε| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hbranch : rrP R (rrLocS R) / 2 ≤ rrW R (rrLocS R) * |rrLocC R D ε| := by
    rw [abs_of_pos (by linarith)]
    nlinarith [hw_lo', hp_hi']
  have hhinge : rrHinge R (rrLocS R) (rrLocC R D ε) =
      8 * (xiZero - rrB R D (rrLocS R)) - (rrLocGBar0 R D ε + rrLocGBar1 R D ε) / 2 := by
    rw [rrHinge_eq_sub_of_le hbranch, abs_of_pos (by linarith), rrLocC_def,
      mul_div_cancel₀ _ hw_pos.ne']
    ring
  exact ⟨⟨hc_lo, hc_hi⟩, hc_abs, hhinge⟩

end VaryingPrior

/-! ### 3. Separating events $\mathcal{U}_0, \mathcal{U}_1$, concentration, and hard classes -/

section ConcentrationAndClasses

/-- Lower-tail separating subset $\mathcal{U}_0 \subseteq \mathrm{supp}(\mu_0)^M$. -/
def rrLocU0 (R D : ℕ) (ε : ℝ) : Set (Fin (rrM D) → ℝ) :=
  {u | (∀ e, u e ∈ rrLocSupp0 R D ε) ∧
    (1 / (rrM D : ℝ)) * ∑ e : Fin (rrM D), rrHinge R (rrLocS R) (u e) ≤
      rrLocGBar0 R D ε + 8 * rrLocEta ε}

lemma rrLocU0_def (R D : ℕ) (ε : ℝ) :
    rrLocU0 R D ε = {u | (∀ e, u e ∈ rrLocSupp0 R D ε) ∧
      (1 / (rrM D : ℝ)) * ∑ e : Fin (rrM D), rrHinge R (rrLocS R) (u e) ≤
        rrLocGBar0 R D ε + 8 * rrLocEta ε} := by
  rw [rrLocU0]

lemma mem_rrLocU0_iff (R D : ℕ) (ε : ℝ) (u : Fin (rrM D) → ℝ) :
    u ∈ rrLocU0 R D ε ↔ (∀ e, u e ∈ rrLocSupp0 R D ε) ∧
      (1 / (rrM D : ℝ)) * ∑ e : Fin (rrM D), rrHinge R (rrLocS R) (u e) ≤
        rrLocGBar0 R D ε + 8 * rrLocEta ε := by
  rw [rrLocU0_def, Set.mem_ofPred_eq]

/-- Upper-tail separating subset $\mathcal{U}_1 \subseteq \mathrm{supp}(\mu_1)^M$. -/
def rrLocU1 (R D : ℕ) (ε : ℝ) : Set (Fin (rrM D) → ℝ) :=
  {u | (∀ e, u e ∈ rrLocSupp1 R D ε) ∧
    rrLocGBar1 R D ε - 8 * rrLocEta ε <
      (1 / (rrM D : ℝ)) * ∑ e : Fin (rrM D), rrHinge R (rrLocS R) (u e)}

lemma rrLocU1_def (R D : ℕ) (ε : ℝ) :
    rrLocU1 R D ε = {u | (∀ e, u e ∈ rrLocSupp1 R D ε) ∧
      rrLocGBar1 R D ε - 8 * rrLocEta ε <
        (1 / (rrM D : ℝ)) * ∑ e : Fin (rrM D), rrHinge R (rrLocS R) (u e)} := by
  rw [rrLocU1]

lemma mem_rrLocU1_iff (R D : ℕ) (ε : ℝ) (u : Fin (rrM D) → ℝ) :
    u ∈ rrLocU1 R D ε ↔ (∀ e, u e ∈ rrLocSupp1 R D ε) ∧
      rrLocGBar1 R D ε - 8 * rrLocEta ε <
        (1 / (rrM D : ℝ)) * ∑ e : Fin (rrM D), rrHinge R (rrLocS R) (u e) := by
  rw [rrLocU1_def, Set.mem_ofPred_eq]

lemma measurableSet_rrLocU0 (R D : ℕ) (ε : ℝ) : MeasurableSet (rrLocU0 R D ε) := by
  have hs0 : MeasurableSet (rrLocSupp0 R D ε) := (finite_rrLocSupp0 R D ε).measurableSet
  have h1 : MeasurableSet {u : Fin (rrM D) → ℝ | ∀ e, u e ∈ rrLocSupp0 R D ε} := by
    rw [show {u : Fin (rrM D) → ℝ | ∀ e, u e ∈ rrLocSupp0 R D ε} =
        ⋂ e : Fin (rrM D), Function.eval e ⁻¹' rrLocSupp0 R D ε by ext; simp]
    exact MeasurableSet.iInter fun e ↦ hs0.preimage (measurable_pi_apply e)
  have hcont_hinge : Continuous (fun u : ℝ ↦ rrHinge R (rrLocS R) u) := by
    rw [show (fun u : ℝ ↦ rrHinge R (rrLocS R) u) =
      fun u : ℝ ↦ max (rrW R (rrLocS R) * |u| - rrP R (rrLocS R) / 2) 0 from
      funext (rrHinge_apply R (rrLocS R))]
    fun_prop
  have hm : Measurable (fun u : Fin (rrM D) → ℝ ↦
      (1 / (rrM D : ℝ)) * ∑ e : Fin (rrM D), rrHinge R (rrLocS R) (u e)) :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun e _ ↦
      hcont_hinge.measurable.comp (measurable_pi_apply e))
  exact h1.inter (measurableSet_le hm measurable_const)

lemma measurableSet_rrLocU1 (R D : ℕ) (ε : ℝ) : MeasurableSet (rrLocU1 R D ε) := by
  have hs1 : MeasurableSet (rrLocSupp1 R D ε) := (finite_rrLocSupp1 R D ε).measurableSet
  have h1 : MeasurableSet {u : Fin (rrM D) → ℝ | ∀ e, u e ∈ rrLocSupp1 R D ε} := by
    rw [show {u : Fin (rrM D) → ℝ | ∀ e, u e ∈ rrLocSupp1 R D ε} =
        ⋂ e : Fin (rrM D), Function.eval e ⁻¹' rrLocSupp1 R D ε by ext; simp]
    exact MeasurableSet.iInter fun e ↦ hs1.preimage (measurable_pi_apply e)
  have hcont_hinge : Continuous (fun u : ℝ ↦ rrHinge R (rrLocS R) u) := by
    rw [show (fun u : ℝ ↦ rrHinge R (rrLocS R) u) =
      fun u : ℝ ↦ max (rrW R (rrLocS R) * |u| - rrP R (rrLocS R) / 2) 0 from
      funext (rrHinge_apply R (rrLocS R))]
    fun_prop
  have hm : Measurable (fun u : Fin (rrM D) → ℝ ↦
      (1 / (rrM D : ℝ)) * ∑ e : Fin (rrM D), rrHinge R (rrLocS R) (u e)) :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun e _ ↦
      hcont_hinge.measurable.comp (measurable_pi_apply e))
  exact h1.inter (measurableSet_lt measurable_const hm)

/-- Checkerboard matrix $P_{(c, u)}$ parameterized by hidden-block vector $u \in \mathbb{R}^M$. -/
noncomputable def rrLocMatrix {R D : ℕ} (h : Assumption1 R D) (ε : ℝ) (u : Fin (rrM D) → ℝ) :
    Matrix (CheckerboardState D) (CheckerboardState D) ℝ :=
  rareRefreshMatrix R D (splitTheta D h.eight_dvd_D (rrLocC R D ε) u)

lemma rrLocMatrix_def {R D : ℕ} (h : Assumption1 R D) (ε : ℝ) (u : Fin (rrM D) → ℝ) :
    rrLocMatrix h ε u = rareRefreshMatrix R D (splitTheta D h.eight_dvd_D (rrLocC R D ε) u) := by
  rw [rrLocMatrix]

/-- Varying-coefficient hard subclass $\mathcal{P}_0 := \{P_{(c, u)} : u \in \mathcal{U}_0\}$. -/
noncomputable def rrLocP0 {R D : ℕ} (h : Assumption1 R D) (ε : ℝ) :
    Set (Matrix (CheckerboardState D) (CheckerboardState D) ℝ) :=
  rrLocMatrix h ε '' rrLocU0 R D ε

lemma rrLocP0_def {R D : ℕ} (h : Assumption1 R D) (ε : ℝ) :
    rrLocP0 h ε = rrLocMatrix h ε '' rrLocU0 R D ε := by
  rw [rrLocP0]

lemma mem_rrLocP0_iff {R D : ℕ} (h : Assumption1 R D) (ε : ℝ)
    (P : Matrix (CheckerboardState D) (CheckerboardState D) ℝ) :
    P ∈ rrLocP0 h ε ↔ ∃ u ∈ rrLocU0 R D ε, rrLocMatrix h ε u = P := by
  rw [rrLocP0_def, Set.mem_image]

/-- Varying-coefficient hard subclass $\mathcal{P}_1 := \{P_{(c, u)} : u \in \mathcal{U}_1\}$. -/
noncomputable def rrLocP1 {R D : ℕ} (h : Assumption1 R D) (ε : ℝ) :
    Set (Matrix (CheckerboardState D) (CheckerboardState D) ℝ) :=
  rrLocMatrix h ε '' rrLocU1 R D ε

lemma rrLocP1_def {R D : ℕ} (h : Assumption1 R D) (ε : ℝ) :
    rrLocP1 h ε = rrLocMatrix h ε '' rrLocU1 R D ε := by
  rw [rrLocP1]

lemma mem_rrLocP1_iff {R D : ℕ} (h : Assumption1 R D) (ε : ℝ)
    (P : Matrix (CheckerboardState D) (CheckerboardState D) ℝ) :
    P ∈ rrLocP1 h ε ↔ ∃ u ∈ rrLocU1 R D ε, rrLocMatrix h ε u = P := by
  rw [rrLocP1_def, Set.mem_image]

private lemma hoop_exp_le_one_eightieth {R D : ℕ} {ε : ℝ} (h : Assumption2 R D ε) :
    Real.exp (-((rrM D : ℝ) * (8 * rrLocEta ε)) ^ 2 /
      (2 * (rrM D : ℝ) * ((rrW R (rrLocS R) * rrLocH R D ε) ^ 2 / 4))) ≤ 1 / 80 := by
  have hw_pos := rrW_pos h.assumption1 (one_le_rrLocS h.assumption1)
  have hh_pos := rrLocH_pos h
  have hγ_pos := rrLocGamma_pos h.assumption1
  have hη_pos : 0 < rrLocEta ε := by rw [rrLocEta_def]; exact mul_pos xiZero_pos h.eps_pos
  have hM_pos : (0 : ℝ) < (rrM D : ℝ) := by exact_mod_cast one_le_rrM h.assumption1
  have hℓ_pos : (0 : ℝ) < (rrEll D : ℝ) := by exact_mod_cast one_le_rrEll h.assumption1
  have hexp_eq :
      -((rrM D : ℝ) * (8 * rrLocEta ε)) ^ 2 /
        (2 * (rrM D : ℝ) * ((rrW R (rrLocS R) * rrLocH R D ε) ^ 2 / 4)) =
      -(rrM D : ℝ) * rrLocGamma D ^ 2 / 8 := by
    rw [rrLocH_def]
    have hwne := hw_pos.ne'
    have hγne := hγ_pos.ne'
    have hηne := hη_pos.ne'
    have hMne := hM_pos.ne'
    field_simp
    ring
  have hγ_sq : bernsteinAbsConst ^ 2 / (rrEll D : ℝ) ^ 2 ≤ rrLocGamma D ^ 2 := by
    rw [← div_pow]
    exact pow_le_pow_left₀ (div_nonneg bernsteinAbsConst_pos.le hℓ_pos.le)
      (rrLocGamma_ge h.assumption1) 2
  have hlog80_le : Real.log 80 ≤ (rrM D : ℝ) * rrLocGamma D ^ 2 / 8 := by
    have h1 : Real.log 80 = (cSize * (rrEll D : ℝ) ^ 2) *
        (bernsteinAbsConst ^ 2 / (rrEll D : ℝ) ^ 2) / 8 := by
      rw [cSize_def]
      have ha_ne := bernsteinAbsConst_pos.ne'
      have hℓ_ne := hℓ_pos.ne'
      field_simp
    calc Real.log 80
        = (cSize * (rrEll D : ℝ) ^ 2) * (bernsteinAbsConst ^ 2 / (rrEll D : ℝ) ^ 2) / 8 := h1
      _ ≤ (rrM D : ℝ) * rrLocGamma D ^ 2 / 8 := by
          gcongr
          exact h.size_le
  rw [hexp_eq]
  have hneg : -(rrM D : ℝ) * rrLocGamma D ^ 2 / 8 ≤ -Real.log 80 := by linarith
  exact (Real.exp_le_exp.mpr hneg).trans_eq (by rw [Real.exp_neg, Real.exp_log (by norm_num),
    one_div])

private lemma rrLocAffine_map_compl_Icc_h_eq_zero {R D : ℕ} {ε : ℝ} (h : Assumption2 R D ε)
    (ν : Measure ℝ) (hν : ν (Set.Icc (-1 : ℝ) 1)ᶜ = 0) :
    (ν.map (rrLocAffine R D ε))
      (Set.Icc (rrLocTau R - rrLocH R D ε) (rrLocTau R + rrLocH R D ε))ᶜ = 0 := by
  have hh0 := rrLocH_pos h
  rw [Measure.map_apply (measurable_rrLocAffine R D ε) (MeasurableSet.compl measurableSet_Icc)]
  refine measure_mono_null (fun z hz ↦ ?_) hν
  intro hz1
  apply hz
  rw [rrLocAffine_def, Set.mem_Icc]
  exact ⟨by nlinarith [hz1.1], by nlinarith [hz1.2]⟩

private lemma hoeffding_hinge_tail {R D : ℕ} {ε : ℝ} (h : Assumption2 R D ε)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc (rrLocTau R - rrLocH R D ε) (rrLocTau R + rrLocH R D ε))ᶜ = 0)
    (gbar : ℝ) (hgbar : gbar = ∫ x, rrHinge R (rrLocS R) x ∂μ)
    (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    (Measure.pi fun _ : Fin (rrM D) ↦ μ).real
      {u : Fin (rrM D) → ℝ | (rrM D : ℝ) * (8 * rrLocEta ε) ≤
        ∑ e : Fin (rrM D), (sgn * rrHinge R (rrLocS R) (u e) - sgn * gbar)} ≤ 1 / 80 := by
  let prodMu := Measure.pi fun _ : Fin (rrM D) ↦ μ
  let X : Fin (rrM D) → (Fin (rrM D) → ℝ) → ℝ :=
    fun e u ↦ sgn * rrHinge R (rrLocS R) (u e) - sgn * gbar
  have hw_pos := rrW_pos h.assumption1 (one_le_rrLocS h.assumption1)
  have hh_pos := rrLocH_pos h
  have hh_le := rrLocH_le_half_tau h
  have hcont_hinge : Continuous (fun x : ℝ ↦ rrHinge R (rrLocS R) x) := by
    rw [show (fun x : ℝ ↦ rrHinge R (rrLocS R) x) =
      fun x : ℝ ↦ max (rrW R (rrLocS R) * |x| - rrP R (rrLocS R) / 2) 0 from
      funext (rrHinge_apply R (rrLocS R))]
    fun_prop
  have hτ_pos : 0 < rrLocTau R := by linarith
  have hhinge_range : ∀ x ∈ Set.Icc (rrLocTau R - rrLocH R D ε) (rrLocTau R + rrLocH R D ε),
      rrHinge R (rrLocS R) x ∈ Set.Icc 0 (rrW R (rrLocS R) * rrLocH R D ε) := by
    intro x hx
    have hx_nn : 0 ≤ x := by linarith [hx.1, hh_le]
    rw [rrHinge_apply, abs_of_nonneg hx_nn, Set.mem_Icc]
    refine ⟨le_max_right _ _, max_le ?_ (mul_nonneg hw_pos.le hh_pos.le)⟩
    have hwτ : rrW R (rrLocS R) * rrLocTau R = rrP R (rrLocS R) / 2 := by
      rw [rrLocTau_def]
      field_simp [hw_pos.ne']
    nlinarith [hx.2, hwτ]
  have hmean (e : Fin (rrM D)) :
      prodMu[fun u : Fin (rrM D) → ℝ ↦ sgn * rrHinge R (rrLocS R) (u e)] = sgn * gbar := by
    have hcoord := (measurePreserving_eval (fun _ : Fin (rrM D) ↦ μ) e).hasLaw
    have hmap : prodMu[fun u : Fin (rrM D) → ℝ ↦ sgn * rrHinge R (rrLocS R) (u e)] =
        ∫ x : ℝ, sgn * rrHinge R (rrLocS R) x ∂μ :=
      hcoord.integral_comp (f := fun x : ℝ ↦ sgn * rrHinge R (rrLocS R) x)
        (continuous_const.mul hcont_hinge).aestronglyMeasurable
    rw [hmap, integral_const_mul, ← hgbar]
  let c : ℝ≥0 := (‖rrW R (rrLocS R) * rrLocH R D ε - 0‖₊ / 2) ^ 2
  have hc_coe : (c : ℝ) = (rrW R (rrLocS R) * rrLocH R D ε) ^ 2 / 4 := by
    have hnn : 0 ≤ rrW R (rrLocS R) * rrLocH R D ε := mul_nonneg hw_pos.le hh_pos.le
    simp only [c, sub_zero, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm,
      Real.norm_of_nonneg hnn]
    ring
  have hind : iIndepFun X prodMu := by
    refine (iIndepFun_pi (μ := fun _ : Fin (rrM D) ↦ μ) (fun _ ↦ aemeasurable_id)).comp
      (fun _ x ↦ sgn * rrHinge R (rrLocS R) x - sgn * gbar)
      (fun _ ↦ (continuous_const.mul hcont_hinge).measurable.sub measurable_const)
  have hsubG (e : Fin (rrM D)) : HasSubgaussianMGF (X e) c prodMu := by
    have hmeas : AEMeasurable
        (fun u : Fin (rrM D) → ℝ ↦ sgn * rrHinge R (rrLocS R) (u e)) prodMu :=
      ((continuous_const.mul hcont_hinge).measurable.comp (measurable_pi_apply e)).aemeasurable
    have hae_coord : ∀ᵐ u : Fin (rrM D) → ℝ ∂prodMu,
        u e ∈ Set.Icc (rrLocTau R - rrLocH R D ε) (rrLocTau R + rrLocH R D ε) := by
      have hnull : prodMu {u : Fin (rrM D) → ℝ |
          u e ∉ Set.Icc (rrLocTau R - rrLocH R D ε) (rrLocTau R + rrLocH R D ε)} = 0 := by
        rw [show {u : Fin (rrM D) → ℝ |
              u e ∉ Set.Icc (rrLocTau R - rrLocH R D ε) (rrLocTau R + rrLocH R D ε)} =
            Function.eval e ⁻¹'
              (Set.Icc (rrLocTau R - rrLocH R D ε) (rrLocTau R + rrLocH R D ε))ᶜ from rfl,
          ← Measure.map_apply (measurable_pi_apply e) (MeasurableSet.compl measurableSet_Icc),
          (measurePreserving_eval (fun _ : Fin (rrM D) ↦ μ) e).map_eq, hsupp]
      exact ae_iff.mpr hnull
    have hae_Icc : ∀ᵐ u : Fin (rrM D) → ℝ ∂prodMu,
        sgn * rrHinge R (rrLocS R) (u e) ∈
          Set.Icc (if sgn = 1 then 0 else -(rrW R (rrLocS R) * rrLocH R D ε))
            (if sgn = 1 then rrW R (rrLocS R) * rrLocH R D ε else 0) := by
      filter_upwards [hae_coord] with u hu
      have hr := hhinge_range (u e) hu
      rcases hsgn with rfl | rfl
      · simpa using hr
      · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, neg_one_mul, Set.mem_Icc]
        exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have hc_eq : c =
        (‖(if sgn = 1 then rrW R (rrLocS R) * rrLocH R D ε else 0) -
          (if sgn = 1 then 0 else -(rrW R (rrLocS R) * rrLocH R D ε))‖₊ / 2) ^ 2 := by
      rcases hsgn with rfl | rfl
      · simp [c]
      · simp only [c, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, zero_sub, sub_zero, nnNorm_neg]
    have hsg := hasSubgaussianMGF_of_mem_Icc hmeas hae_Icc
    rw [← hc_eq] at hsg
    convert hsg using 2 with u
    simp only [X]
    rw [hmean e]
  have hdev : 0 ≤ (rrM D : ℝ) * (8 * rrLocEta ε) := by
    rw [rrLocEta_def]
    have := xiZero_pos
    have := h.eps_pos
    positivity
  have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun (s := Finset.univ) hind
    (fun e _ ↦ hsubG e) hdev
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul,
    NNReal.coe_natCast, hc_coe] at hhoeff
  rw [← mul_assoc (2 : ℝ) (rrM D : ℝ)] at hhoeff
  exact hhoeff.trans (hoop_exp_le_one_eightieth h)

/-- Prior concentration and $\beta$-mixing separation (`lem:loc-profile-concentration`). -/
theorem lem_loc_profile_concentration {R D : ℕ} {ε : ℝ} (h : Assumption2 R D ε) :
    ((79 / 80 : ℝ) ≤ (Measure.pi fun _ : Fin (rrM D) ↦ rrLocMu0 R D ε).real (rrLocU0 R D ε) ∧
      (79 / 80 : ℝ) ≤
        (Measure.pi fun _ : Fin (rrM D) ↦ rrLocMu1 R D ε).real (rrLocU1 R D ε)) ∧
    (∀ P ∈ rrLocP0 h.assumption1 ε,
      betaMixingCoeff P (uniformCheckerboard D) (rrLocS R) ≤ (1 - ε) / 20) ∧
    (∀ P ∈ rrLocP1 h.assumption1 ε,
      (1 + ε) / 20 < betaMixingCoeff P (uniformCheckerboard D) (rrLocS R)) := by
  have hsupp := lem_loc_hidden_coefficient_support h
  have hM_pos : (0 : ℝ) < (rrM D : ℝ) := by exact_mod_cast one_le_rrM h.assumption1
  have hcompl_pi (μ : Measure ℝ) [IsProbabilityMeasure μ] {S : Set ℝ}
      (hS : MeasurableSet S) (hS0 : μ Sᶜ = 0) :
      (Measure.pi fun _ : Fin (rrM D) ↦ μ) {u : Fin (rrM D) → ℝ | ∀ e, u e ∈ S}ᶜ = 0 := by
    have hsub : {u : Fin (rrM D) → ℝ | ∀ e, u e ∈ S}ᶜ ⊆
        ⋃ e : Fin (rrM D), Function.eval e ⁻¹' Sᶜ := fun u hu ↦ by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hu
      rcases hu with ⟨e, he⟩
      exact Set.mem_iUnion.mpr ⟨e, he⟩
    refine measure_mono_null hsub (measure_iUnion_null fun e ↦ ?_)
    rw [← Measure.map_apply (measurable_pi_apply e) hS.compl,
      (measurePreserving_eval (fun _ : Fin (rrM D) ↦ μ) e).map_eq, hS0]
  have hp0 : (79 / 80 : ℝ) ≤
      (Measure.pi fun _ : Fin (rrM D) ↦ rrLocMu0 R D ε).real (rrLocU0 R D ε) := by
    let prodMu0 := Measure.pi fun _ : Fin (rrM D) ↦ rrLocMu0 R D ε
    have hbad_le : prodMu0.real (rrLocU0 R D ε)ᶜ ≤ 1 / 80 := by
      let B := {u : Fin (rrM D) → ℝ | (rrM D : ℝ) * (8 * rrLocEta ε) ≤
        ∑ e : Fin (rrM D), ((1 : ℝ) * rrHinge R (rrLocS R) (u e) - 1 * rrLocGBar0 R D ε)}
      have hsub : (rrLocU0 R D ε)ᶜ ⊆
          {u : Fin (rrM D) → ℝ | ∀ e, u e ∈ rrLocSupp0 R D ε}ᶜ ∪ B := by
        intro u hu
        simp only [rrLocU0, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_le] at hu
        by_cases hsupp_u : ∀ e, u e ∈ rrLocSupp0 R D ε
        · right
          have hlt := hu hsupp_u
          simp only [B, Set.mem_ofPred_eq, one_mul, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hm1 : 1 / (rrM D : ℝ) * ∑ e : Fin (rrM D), rrHinge R (rrLocS R) (u e) -
              rrLocGBar0 R D ε > 8 * rrLocEta ε := by linarith
          have hmul := mul_le_mul_of_nonneg_left hm1.le hM_pos.le
          have hMne := hM_pos.ne'
          calc (rrM D : ℝ) * (8 * rrLocEta ε)
              ≤ (rrM D : ℝ) * (1 / (rrM D : ℝ) *
                  ∑ e : Fin (rrM D), rrHinge R (rrLocS R) (u e) - rrLocGBar0 R D ε) := hmul
            _ = ∑ e : Fin (rrM D), rrHinge R (rrLocS R) (u e) -
                  (rrM D : ℝ) * rrLocGBar0 R D ε := by field_simp
        · exact Or.inl hsupp_u
      have hnull : prodMu0.real {u : Fin (rrM D) → ℝ | ∀ e, u e ∈ rrLocSupp0 R D ε}ᶜ = 0 := by
        rw [Measure.real,
          hcompl_pi _ (finite_rrLocSupp0 R D ε).measurableSet hsupp.2.2.1.1,
          ENNReal.toReal_zero]
      have hsupp0_h : rrLocMu0 R D ε
          (Set.Icc (rrLocTau R - rrLocH R D ε) (rrLocTau R + rrLocH R D ε))ᶜ = 0 := by
        rw [rrLocMu0_def]
        exact rrLocAffine_map_compl_Icc_h_eq_zero h _ (momentMatchMeasure₀_compl_Icc_eq_zero _)
      have hB := hoeffding_hinge_tail h (rrLocMu0 R D ε) hsupp0_h (rrLocGBar0 R D ε) rfl
        1 (Or.inl rfl)
      have hle_sum : prodMu0.real (rrLocU0 R D ε)ᶜ ≤
          prodMu0.real {u : Fin (rrM D) → ℝ | ∀ e, u e ∈ rrLocSupp0 R D ε}ᶜ + prodMu0.real B :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
      linarith
    have hsum1 : prodMu0.real (rrLocU0 R D ε) + prodMu0.real (rrLocU0 R D ε)ᶜ = 1 := by
      simp only [Measure.real,
        ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        measure_add_measure_compl (measurableSet_rrLocU0 R D ε), measure_univ, ENNReal.toReal_one]
    linarith
  have hp1 : (79 / 80 : ℝ) ≤
      (Measure.pi fun _ : Fin (rrM D) ↦ rrLocMu1 R D ε).real (rrLocU1 R D ε) := by
    let prodMu1 := Measure.pi fun _ : Fin (rrM D) ↦ rrLocMu1 R D ε
    have hbad_le : prodMu1.real (rrLocU1 R D ε)ᶜ ≤ 1 / 80 := by
      let B := {u : Fin (rrM D) → ℝ | (rrM D : ℝ) * (8 * rrLocEta ε) ≤
        ∑ e : Fin (rrM D), ((-1 : ℝ) * rrHinge R (rrLocS R) (u e) - (-1) * rrLocGBar1 R D ε)}
      have hsub : (rrLocU1 R D ε)ᶜ ⊆
          {u : Fin (rrM D) → ℝ | ∀ e, u e ∈ rrLocSupp1 R D ε}ᶜ ∪ B := by
        intro u hu
        simp only [rrLocU1, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_lt] at hu
        by_cases hsupp_u : ∀ e, u e ∈ rrLocSupp1 R D ε
        · right
          have hle := hu hsupp_u
          simp only [B, Set.mem_ofPred_eq, neg_mul, one_mul, sub_neg_eq_add,
            Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          have hm1 : 8 * rrLocEta ε ≤ rrLocGBar1 R D ε -
              1 / (rrM D : ℝ) * ∑ e : Fin (rrM D), rrHinge R (rrLocS R) (u e) := by linarith
          have hmul := mul_le_mul_of_nonneg_left hm1 hM_pos.le
          have hMne := hM_pos.ne'
          calc (rrM D : ℝ) * (8 * rrLocEta ε)
              ≤ (rrM D : ℝ) * (rrLocGBar1 R D ε - 1 / (rrM D : ℝ) *
                  ∑ e : Fin (rrM D), rrHinge R (rrLocS R) (u e)) := hmul
            _ = -∑ e : Fin (rrM D), rrHinge R (rrLocS R) (u e) +
                  (rrM D : ℝ) * rrLocGBar1 R D ε := by field_simp; ring
        · exact Or.inl hsupp_u
      have hnull : prodMu1.real {u : Fin (rrM D) → ℝ | ∀ e, u e ∈ rrLocSupp1 R D ε}ᶜ = 0 := by
        rw [Measure.real,
          hcompl_pi _ (finite_rrLocSupp1 R D ε).measurableSet hsupp.2.2.1.2,
          ENNReal.toReal_zero]
      have hsupp1_h : rrLocMu1 R D ε
          (Set.Icc (rrLocTau R - rrLocH R D ε) (rrLocTau R + rrLocH R D ε))ᶜ = 0 := by
        rw [rrLocMu1_def]
        exact rrLocAffine_map_compl_Icc_h_eq_zero h _ (momentMatchMeasure₁_compl_Icc_eq_zero _)
      have hB := hoeffding_hinge_tail h (rrLocMu1 R D ε) hsupp1_h (rrLocGBar1 R D ε) rfl
        (-1) (Or.inr rfl)
      have hle_sum : prodMu1.real (rrLocU1 R D ε)ᶜ ≤
          prodMu1.real {u : Fin (rrM D) → ℝ | ∀ e, u e ∈ rrLocSupp1 R D ε}ᶜ + prodMu1.real B :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
      linarith
    have hsum1 : prodMu1.real (rrLocU1 R D ε) + prodMu1.real (rrLocU1 R D ε)ᶜ = 1 := by
      simp only [Measure.real,
        ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        measure_add_measure_compl (measurableSet_rrLocU1 R D ε), measure_univ, ENNReal.toReal_one]
    linarith
  have hc := (lem_coefficient_validity_check h).2.2
  have hdiff := rrLocGBar1_sub_rrLocGBar0 h
  have hprof (u : Fin (rrM D) → ℝ) :
      betaMixingCoeff (rrLocMatrix h.assumption1 ε u) (uniformCheckerboard D) (rrLocS R) =
        xiZero - (rrLocGBar0 R D ε + rrLocGBar1 R D ε) / 16 +
          (1 / 8 : ℝ) * ((1 / (rrM D : ℝ)) * ∑ e : Fin (rrM D), rrHinge R (rrLocS R) (u e)) := by
    rw [rrLocMatrix_def, betaMixingCoeff_rareRefreshMatrix_splitTheta h.assumption1 (rrLocC R D ε)
      u (one_le_rrLocS h.assumption1), hc]
    ring
  refine ⟨⟨hp0, hp1⟩, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    rw [hprof u]
    have havg : (1 / (rrM D : ℝ)) * ∑ e : Fin (rrM D), rrHinge R (rrLocS R) (u e) ≤
        rrLocGBar0 R D ε + 8 * rrLocEta ε := hu.2
    have hle : xiZero - (rrLocGBar0 R D ε + rrLocGBar1 R D ε) / 16 +
        (1 / 8 : ℝ) * (rrLocGBar0 R D ε + 8 * rrLocEta ε) = (1 - ε) / 20 := by
      rw [show rrLocGBar1 R D ε = rrLocGBar0 R D ε + 32 * rrLocEta ε by linarith,
        rrLocEta_def, xiZero_def]
      ring
    linarith
  · rintro _ ⟨u, hu, rfl⟩
    rw [hprof u]
    have havg : rrLocGBar1 R D ε - 8 * rrLocEta ε <
        (1 / (rrM D : ℝ)) * ∑ e : Fin (rrM D), rrHinge R (rrLocS R) (u e) := hu.2
    have hgt : (1 + ε) / 20 = xiZero - (rrLocGBar0 R D ε + rrLocGBar1 R D ε) / 16 +
        (1 / 8 : ℝ) * (rrLocGBar1 R D ε - 8 * rrLocEta ε) := by
      rw [show rrLocGBar0 R D ε = rrLocGBar1 R D ε - 32 * rrLocEta ε by linarith,
        rrLocEta_def, xiZero_def]
      ring
    linarith

lemma abs_splitTheta_loc_lt_one {R D : ℕ} {ε : ℝ} (h : Assumption2 R D ε)
    {u : Fin (rrM D) → ℝ} (hu : ∀ e, u e ∈ Set.Icc (rrLocTau R / 2) (3 * rrLocTau R / 2))
    (b : BlockIdx D) :
    |splitTheta D h.assumption1.eight_dvd_D (rrLocC R D ε) u b| < 1 := by
  have hc := (lem_coefficient_validity_check h).2.1
  have hsupp := lem_loc_hidden_coefficient_support h
  refine abs_splitTheta_lt_one h.assumption1.eight_dvd_D hc (fun e ↦ abs_lt.mpr ?_) b
  exact ⟨by linarith [(hu e).1, hsupp.2.2.2.1], by linarith [(hu e).2, hsupp.2.2.2.2]⟩

end ConcentrationAndClasses

end Papers.arxiv_2610_10860
