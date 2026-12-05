module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gilles Germain, "The general regularisation
   scheme applied to conditional density estimation", arXiv:2605.09717,
   https://arxiv.org/abs/2605.09717. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.InnerProductSpace.PowerPerturbation
public import Papers.arxiv_2605_09717.Concentration
public import Papers.arxiv_2605_09717.Regularisation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov

/-!
# Asymptotic Convergence Rates for the General Regularisation Scheme

Formalization of Section 2.3 (Theorem 2.4 / `theo main`, Remark 2.5) and Appendix B (lines
1430–1525) of Gilles Germain, *The general regularisation scheme applied to conditional density
estimation* (`arXiv:2605.09717v1`, `paper_CDE.tex`), under
standard Lean axioms:

1. **Deterministic (`grs_convergence_rate_deterministic`)**: `n, m, η`-independent constants
   `rpowDiffConst`, `rateConstH`, `rateConstL2` for `H` (`r ≤ rBar`) and `L²(μZ)`
   (`r ≤ rBar - 1 / 2`), covering both `r ≤ 1` and `1 < r`.
2. **Theorem 2.4 (`grs_convergence_rates_S1`, `grs_convergence_rates_S2`)**: simultaneous
   `≥ 1 - η` bounds under `(S1)` and `(S2)`, plus `_of_one_le_kappa` discharging `lam < κ ^ 2`.
3. **Remark 2.5 (`remark_equal_sample_rates_S1`, `remark_equal_sample_rates_S2`)**: equal-sample
   `m = n` rates `n ^ (-r / (2 * r + 2))` (`H`) and `n ^ (-(2 * r + 1) / (4 * r + 4))` (`L²`).
4. **Joint non-vacuity (`exists_infiniteDim_asymptotics_witness`)**: `(S1)`, `κ = 1`, `r = 1 / 2`,
   `rBar = 1`, `n = m = 2 ^ 38`, `η = 1 / 2` on the separable Kronecker RKHS over `ℕ`.

## Main declarations

* `Papers.arxiv_2605_09717.rpowDiffConst`, `Papers.arxiv_2605_09717.rateConstH`,
  `Papers.arxiv_2605_09717.rateConstL2`,
  `Papers.arxiv_2605_09717.grs_convergence_rate_deterministic`,
  `Papers.arxiv_2605_09717.grs_convergence_rate_deterministic_of_isMinOn`.
* `Papers.arxiv_2605_09717.grs_convergence_rates_S1`,
  `Papers.arxiv_2605_09717.grs_convergence_rates_S2`,
  `Papers.arxiv_2605_09717.grs_convergence_rates_S1_of_one_le_kappa`,
  `Papers.arxiv_2605_09717.grs_convergence_rates_S2_of_one_le_kappa`.
* `Papers.arxiv_2605_09717.remark_equal_sample_rates_S1`,
  `Papers.arxiv_2605_09717.remark_equal_sample_rates_S2`,
  `Papers.arxiv_2605_09717.exists_infiniteDim_asymptotics_witness`.

## Source correspondence & errata

* `paper_CDE.tex` (`arXiv:2605.09717v1`), Section 2.3 (`\label{theo main}`, lines 723–761) and
  Appendix B (`\label{sec proof}`, lines 1430–1525). Errata: None (`1 ≤ κ` implies `lam < κ ^ 2`).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_09717

open ContinuousLinearMap InnerProductSpace MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal InnerProductSpace lp NNReal

universe uΩ

/-! ### 1. Explicit Rate Constants and Deterministic Convergence Rate Decomposition -/

section DeterministicRate

/-- Explicit operator-power perturbation constant `c_r` in `‖L_H^r - L̂^r‖ ≤ c_r * λ^r * log(4/η)`
independent of `n`, `m`, and `η`: equals `rpowHolderConst r` for `r ≤ 1` and
`(⌊r⌋ + 1) * (κ ^ 2) ^ (r - 1) * (12 * κ ^ 2)` for `1 < r`. -/
def rpowDiffConst (κ r : ℝ) : ℝ :=
  if r ≤ 1 then ContinuousLinearMap.rpowHolderConst r
  else ((Nat.floor r : ℝ) + 1) * (κ ^ 2) ^ (r - 1) * (12 * κ ^ 2)

/-- Unfolding formula for `rpowDiffConst`. -/
theorem rpowDiffConst_def (κ r : ℝ) :
    rpowDiffConst κ r =
      if r ≤ 1 then ContinuousLinearMap.rpowHolderConst r
      else ((Nat.floor r : ℝ) + 1) * (κ ^ 2) ^ (r - 1) * (12 * κ ^ 2) := by rfl

/-- Nonnegativity of `rpowDiffConst` for `0 < r`. -/
theorem rpowDiffConst_nonneg {κ r : ℝ} (hr : 0 < r) : 0 ≤ rpowDiffConst κ r := by
  rw [rpowDiffConst_def]
  split_ifs with hr1
  · exact (ContinuousLinearMap.rpowHolderConst_pos hr hr1).le
  · positivity

/-- Explicit `H`-norm convergence-rate constant `C₁` depending only on
`κ, C, B, γ, r, rBar, γBar, ‖fH‖, ‖u‖` (independent of `n, m, η`). -/
def rateConstH (κ C B γ r rBar γBar normFH normU : ℝ) : ℝ :=
  6 * B * C + 6 * B * κ ^ 2 * normFH +
    (γ ^ (1 - r / rBar) * γBar ^ (r / rBar) + γ * rpowDiffConst κ r) * normU

/-- Unfolding formula for `rateConstH`. -/
theorem rateConstH_def (κ C B γ r rBar γBar normFH normU : ℝ) :
    rateConstH κ C B γ r rBar γBar normFH normU =
      6 * B * C + 6 * B * κ ^ 2 * normFH +
        (γ ^ (1 - r / rBar) * γBar ^ (r / rBar) + γ * rpowDiffConst κ r) * normU := by rfl

/-- Nonnegativity of `rateConstH`. -/
theorem rateConstH_nonneg {κ C B γ r rBar γBar normFH normU : ℝ}
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hγ : 0 ≤ γ) (hr : 0 < r)
    (hγBar : 0 ≤ γBar) (hFH : 0 ≤ normFH) (hU : 0 ≤ normU) :
    0 ≤ rateConstH κ C B γ r rBar γBar normFH normU := by
  rw [rateConstH_def]
  have hdiff := rpowDiffConst_nonneg (κ := κ) hr
  positivity

/-- Explicit `L²(μZ)`-norm convergence-rate constant `C₂` depending only on
`κ, C, B, D, γ, r, rBar, γBar, ‖fH‖, ‖u‖` (independent of `n, m, η`). -/
def rateConstL2 (κ C B D γ r rBar γBar normFH normU : ℝ) : ℝ :=
  6 * (C + κ ^ 2 * normFH) * (Real.sqrt (D * B) + 2 * B) +
    (2 * (γ ^ (1 - r / rBar) * γBar ^ (r / rBar) + γ * rpowDiffConst κ r) +
      γ ^ (1 - (r + 1 / 2) / rBar) * γBar ^ ((r + 1 / 2) / rBar) +
      γ ^ (1 - (1 / 2 : ℝ) / rBar) * γBar ^ ((1 / 2 : ℝ) / rBar) * rpowDiffConst κ r) *
      normU

/-- Unfolding formula for `rateConstL2`. -/
theorem rateConstL2_def (κ C B D γ r rBar γBar normFH normU : ℝ) :
    rateConstL2 κ C B D γ r rBar γBar normFH normU =
      6 * (C + κ ^ 2 * normFH) * (Real.sqrt (D * B) + 2 * B) +
        (2 * (γ ^ (1 - r / rBar) * γBar ^ (r / rBar) + γ * rpowDiffConst κ r) +
          γ ^ (1 - (r + 1 / 2) / rBar) * γBar ^ ((r + 1 / 2) / rBar) +
          γ ^ (1 - (1 / 2 : ℝ) / rBar) * γBar ^ ((1 / 2 : ℝ) / rBar) *
            rpowDiffConst κ r) * normU := by rfl

/-- Nonnegativity of `rateConstL2`. -/
theorem rateConstL2_nonneg {κ C B D γ r rBar γBar normFH normU : ℝ}
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hγ : 0 ≤ γ) (hr : 0 < r)
    (hγBar : 0 ≤ γBar) (hFH : 0 ≤ normFH) (hU : 0 ≤ normU) :
    0 ≤ rateConstL2 κ C B D γ r rBar γBar normFH normU := by
  rw [rateConstL2_def]
  have hdiff := rpowDiffConst_nonneg (κ := κ) hr
  positivity

private lemma one_lt_log_four_div {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) :
    1 < Real.log (4 / η) := by
  have h4 : (4 : ℝ) < 4 / η := (lt_div_iff₀ hη₀).mpr (by linarith)
  have hexp : Real.exp 1 < 4 / η := lt_trans (by linarith [Real.exp_one_lt_d9]) h4
  simpa using Real.log_lt_log (Real.exp_pos 1) hexp

private lemma inv_sqrt_eq_rpow_neg_half {n : ℕ} (hn : 0 < n) :
    (n : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [Real.sqrt_eq_rpow, Real.rpow_neg hn_pos.le, one_div, one_div]

private lemma cfcSqrt_eq_rpow_half {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {A : E →L[ℝ] E} (hAc : IsCompactOperator A) (hA : 0 ≤ A) :
    CFC.sqrt A = A ^ (1 / 2 : ℝ) := by
  have hbd1 : ∃ C : ℝ, ∀ μ : ℝ, Module.End.HasEigenvalue (A : Module.End ℝ E) μ →
      |Real.sqrt μ| ≤ C :=
    exists_bound_on_eigenvalues_of_nonneg hA le_rfl (C := Real.sqrt ‖A‖) fun σ hσ ↦ by
      rw [abs_of_nonneg (Real.sqrt_nonneg σ)]; exact Real.sqrt_le_sqrt hσ.2
  have hbd2 : ∃ C : ℝ, ∀ μ : ℝ, Module.End.HasEigenvalue (A : Module.End ℝ E) μ →
      |μ ^ (1 / 2 : ℝ)| ≤ C :=
    exists_bound_on_eigenvalues_of_nonneg hA le_rfl (C := ‖A‖ ^ (1 / 2 : ℝ)) fun σ hσ ↦ by
      rw [abs_of_nonneg (Real.rpow_nonneg hσ.1 _)]
      exact Real.rpow_le_rpow hσ.1 hσ.2 (by norm_num)
  rw [← compactFunCalc_sqrt hAc hA hbd1, ← compactFunCalc_rpow hAc hA (by norm_num) hbd2]
  exact compactFunCalc_congr hAc hA.isSelfAdjoint hbd1 hbd2 fun μ _ ↦ Real.sqrt_eq_rpow μ

private lemma rpow_comp_rpow_compact {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {A : E →L[ℝ] E} (hAc : IsCompactOperator A) (hA : 0 ≤ A)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (A ^ x).comp (A ^ y) = A ^ (x + y) := by
  have hbd (z : ℝ) (hz : 0 < z) : ∃ C : ℝ, ∀ μ : ℝ,
      Module.End.HasEigenvalue (A : Module.End ℝ E) μ → |μ ^ z| ≤ C :=
    exists_bound_on_eigenvalues_of_nonneg hA le_rfl (C := ‖A‖ ^ z) fun σ hσ ↦ by
      rw [abs_of_nonneg (Real.rpow_nonneg hσ.1 _)]; exact Real.rpow_le_rpow hσ.1 hσ.2 hz.le
  rw [← compactFunCalc_rpow hAc hA hx (hbd x hx), ← compactFunCalc_rpow hAc hA hy (hbd y hy),
    ← compactFunCalc_rpow hAc hA (add_pos hx hy) (hbd (x + y) (add_pos hx hy)),
    compactFunCalc_comp hAc hA.isSelfAdjoint]
  refine compactFunCalc_congr hAc hA.isSelfAdjoint _ _ fun μ hμ ↦ ?_
  exact (Real.rpow_add' (mem_Icc_of_hasEigenvalue_of_nonneg hA le_rfl hμ).1
    (add_pos hx hy).ne').symm

private lemma norm_rpow_sub_rpow_cov_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L LHat : E →L[ℝ] E} (hL : 0 ≤ L) (hLhat : 0 ≤ LHat)
    {κ r : ℝ} (hr0 : 0 < r) (hLM : ‖L‖ ≤ κ ^ 2) (hLhatM : ‖LHat‖ ≤ κ ^ 2)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1)
    (hlam_cond : 6 * κ ^ 2 * Real.log (4 / η) <
      (((n : ℝ) ^ (-(1 / 2 : ℝ)) + (m : ℝ) ^ (-(1 / 2 : ℝ))) ^ (1 / (r + 1))) ^ (-r))
    (hL_conc : ‖LHat - L‖ ≤
      (6 * κ ^ 2 / Real.sqrt n + 6 * κ ^ 2 / Real.sqrt m) * Real.log (4 / η)) :
    let lam := ((n : ℝ) ^ (-(1 / 2 : ℝ)) + (m : ℝ) ^ (-(1 / 2 : ℝ))) ^ (1 / (r + 1))
    ‖L - LHat‖ ≤ lam ∧ ‖L ^ r - LHat ^ r‖ ≤ rpowDiffConst κ r * lam ^ r * Real.log (4 / η) := by
  intro lam
  set δnm : ℝ := 1 / Real.sqrt n + 1 / Real.sqrt m
  have hδ_eq : (n : ℝ) ^ (-(1 / 2 : ℝ)) + (m : ℝ) ^ (-(1 / 2 : ℝ)) = δnm := by
    rw [inv_sqrt_eq_rpow_neg_half hn, inv_sqrt_eq_rpow_neg_half hm]
  have hδ_pos : 0 < δnm := by positivity
  have hδ_le_two : δnm ≤ 2 := by
    have hsn : 1 ≤ Real.sqrt n := by simpa using Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hn)
    have hsm : 1 ≤ Real.sqrt m := by simpa using Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hm)
    linarith [div_le_one_of_le₀ hsn (by positivity), div_le_one_of_le₀ hsm (by positivity)]
  have hlam_eq : lam = δnm ^ (1 / (r + 1)) := by rw [← hδ_eq]
  have hlam_pos : 0 < lam := hlam_eq ▸ Real.rpow_pos_of_pos hδ_pos _
  have hlam_rpow1 : lam ^ (r + 1) = δnm := by
    rw [hlam_eq, ← Real.rpow_mul hδ_pos.le, one_div_mul_cancel (by linarith), Real.rpow_one]
  have hlam_mul : lam * lam ^ r = δnm := by
    nth_rw 1 [← Real.rpow_one lam]; rw [← Real.rpow_add hlam_pos, add_comm 1 r, hlam_rpow1]
  have hdiff_le_conc : ‖L - LHat‖ ≤ (6 * κ ^ 2 * Real.log (4 / η)) * δnm := by
    rw [norm_sub_rev]; exact hL_conc.trans_eq (by dsimp only [δnm]; ring)
  have hdiff_lt_lam : ‖L - LHat‖ < lam := by
    have hprod : lam ^ (-r) * δnm = lam := by
      rw [← hlam_rpow1, ← Real.rpow_add hlam_pos, show -r + (r + 1) = 1 by ring, Real.rpow_one]
    exact hdiff_le_conc.trans_lt ((mul_lt_mul_of_pos_right hlam_cond hδ_pos).trans_eq hprod)
  refine ⟨hdiff_lt_lam.le, ?_⟩
  have hlog_ge : 1 ≤ Real.log (4 / η) := (one_lt_log_four_div hη₀ hη₁).le
  rw [rpowDiffConst_def]
  split_ifs with hr1
  · have hhold := ContinuousLinearMap.norm_rpow_sub_rpow_le_of_le_one hr0 hr1 hL hLhat
    have hrpow_le : ‖L - LHat‖ ^ r ≤ lam ^ r :=
      Real.rpow_le_rpow (norm_nonneg _) hdiff_lt_lam.le hr0.le
    have hc_nn : 0 ≤ ContinuousLinearMap.rpowHolderConst r :=
      (ContinuousLinearMap.rpowHolderConst_pos hr0 hr1).le
    calc ‖L ^ r - LHat ^ r‖
        ≤ ContinuousLinearMap.rpowHolderConst r * ‖L - LHat‖ ^ r := hhold
      _ ≤ ContinuousLinearMap.rpowHolderConst r * lam ^ r * 1 := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hrpow_le hc_nn
      _ ≤ ContinuousLinearMap.rpowHolderConst r * lam ^ r * Real.log (4 / η) :=
          mul_le_mul_of_nonneg_left hlog_ge (mul_nonneg hc_nn (Real.rpow_nonneg hlam_pos.le r))
  · push Not at hr1
    have hlam_le_two : lam ≤ 2 := by
      have h1 : δnm ^ (1 / (r + 1)) ≤ (2 : ℝ) ^ (1 / (r + 1)) :=
        Real.rpow_le_rpow hδ_pos.le hδ_le_two (div_nonneg zero_le_one (by linarith))
      have h2 : (2 : ℝ) ^ (1 / (r + 1)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          ((div_le_one (by linarith)).mpr (by linarith))
      exact hlam_eq ▸ h1.trans (h2.trans_eq (Real.rpow_one 2))
    have hδ_le_two_rpow : δnm ≤ 2 * lam ^ r :=
      hlam_mul ▸ mul_le_mul_of_nonneg_right hlam_le_two (Real.rpow_nonneg hlam_pos.le r)
    have hlog_pos : 0 < Real.log (4 / η) := lt_of_lt_of_le zero_lt_one hlog_ge
    have hdiff_bound : ‖L - LHat‖ ≤ 12 * κ ^ 2 * lam ^ r * Real.log (4 / η) :=
      hdiff_le_conc.trans ((mul_le_mul_of_nonneg_left hδ_le_two_rpow (by positivity)).trans_eq
        (by ring))
    have hcoeff_nn : 0 ≤ ((Nat.floor r : ℝ) + 1) * (κ ^ 2) ^ (r - 1) := by positivity
    calc ‖L ^ r - LHat ^ r‖
        ≤ ((Nat.floor r : ℝ) + 1) * (κ ^ 2) ^ (r - 1) * ‖L - LHat‖ :=
          ContinuousLinearMap.norm_rpow_sub_rpow_le_of_one_le hr1.le (sq_nonneg κ) hL hLhat
            hLM hLhatM
      _ ≤ ((Nat.floor r : ℝ) + 1) * (κ ^ 2) ^ (r - 1) *
            (12 * κ ^ 2 * lam ^ r * Real.log (4 / η)) :=
          mul_le_mul_of_nonneg_left hdiff_bound hcoeff_nn
      _ = ((Nat.floor r : ℝ) + 1) * (κ ^ 2) ^ (r - 1) * (12 * κ ^ 2) * lam ^ r *
            Real.log (4 / η) := by ring

/-- **Deterministic convergence-rate decomposition (Section 2.3 / Appendix B)**: given
concentration inequalities for `‖b̂ - b‖` and `‖L̂ - L_H‖`, proves both the `H`-norm rate
(`r ≤ rBar`) and the `L²(μZ)`-norm rate (`r ≤ rBar - 1 / 2`) with explicit `n, m, η`-independent
constants `rateConstH` and `rateConstL2`. -/
theorem grs_convergence_rate_deterministic {𝒵 H : Type*} [MeasurableSpace 𝒵]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H 𝒵 ℝ]
    {μZ : Measure 𝒵} [IsProbabilityMeasure μZ]
    {κ C : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C)
    (hbound : ∀ z : 𝒵, RKHS.scalarKernel H z z ≤ κ ^ 2)
    (hmeas : ∀ f : H, AEStronglyMeasurable (fun z : 𝒵 ↦ f z) μZ)
    {fH b bHat : H} (hb : RKHS.integralOpH H μZ hκ.le hbound hmeas fH = b)
    {r : ℝ} (hr0 : 0 < r) {u : H}
    (hu : fH = ((RKHS.integralOpH H μZ hκ.le hbound hmeas) ^ r) u)
    {g : ℝ → ℝ → ℝ} {B D γ rBar γBar : ℝ}
    (hreg : IsRegulariser κ g B D γ) (hqual : HasQualification κ g rBar γBar)
    {n m nZ : ℕ} (hn : 0 < n) (hm : 0 < m) (zSample : Fin nZ → 𝒵)
    {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1)
    (hlam_lt : ((n : ℝ) ^ (-(1 / 2 : ℝ)) + (m : ℝ) ^ (-(1 / 2 : ℝ))) ^ (1 / (r + 1)) < κ ^ 2)
    (hlam_cond : 6 * κ ^ 2 * Real.log (4 / η) <
      (((n : ℝ) ^ (-(1 / 2 : ℝ)) + (m : ℝ) ^ (-(1 / 2 : ℝ))) ^ (1 / (r + 1))) ^ (-r))
    (hb_conc : ‖bHat - b‖ ≤ (6 * C / Real.sqrt n) * Real.log (4 / η))
    (hL_conc : ‖RKHS.empiricalCovOp H zSample - RKHS.integralOpH H μZ hκ.le hbound hmeas‖ ≤
      (6 * κ ^ 2 / Real.sqrt n + 6 * κ ^ 2 / Real.sqrt m) * Real.log (4 / η))
    (hbd : ∃ C₀ : ℝ, ∀ μ : ℝ,
        Module.End.HasEigenvalue (RKHS.empiricalCovOp H zSample : Module.End ℝ H) μ →
          |g (((n : ℝ) ^ (-(1 / 2 : ℝ)) + (m : ℝ) ^ (-(1 / 2 : ℝ))) ^ (1 / (r + 1))) μ| ≤ C₀) :
    let lam := ((n : ℝ) ^ (-(1 / 2 : ℝ)) + (m : ℝ) ^ (-(1 / 2 : ℝ))) ^ (1 / (r + 1))
    let fHat := compactFunCalc (RKHS.empiricalCovOp H zSample)
      (RKHS.isCompactOperator_empiricalCovOp H zSample)
      (RKHS.isSelfAdjoint_empiricalCovOp H zSample) (g lam) hbd bHat
    (r ≤ rBar →
      ‖fHat - fH‖ ≤
        rateConstH κ C B γ r rBar γBar ‖fH‖ ‖u‖ *
          (1 / Real.sqrt n + 1 / Real.sqrt m) ^ (r / (r + 1)) * Real.log (4 / η)) ∧
    (r ≤ rBar - 1 / 2 →
      ‖RKHS.inclusionL2 H μZ hκ.le hbound hmeas (fHat - fH)‖ ≤
        rateConstL2 κ C B D γ r rBar γBar ‖fH‖ ‖u‖ *
          (1 / Real.sqrt n + 1 / Real.sqrt m) ^ ((2 * r + 1) / (2 * r + 2)) *
            Real.log (4 / η)) := by
  intro lam fHat
  set L_H := RKHS.integralOpH H μZ hκ.le hbound hmeas
  set LHat := RKHS.empiricalCovOp H zSample
  have hL_nn : 0 ≤ L_H := RKHS.nonneg_integralOpH hκ.le hbound hmeas
  have hLhat_nn : 0 ≤ LHat := RKHS.nonneg_empiricalCovOp H zSample
  have hL_le : ‖L_H‖ ≤ κ ^ 2 := RKHS.opNorm_integralOpH_le hκ.le hbound hmeas
  have hLhat_le : ‖LHat‖ ≤ κ ^ 2 := RKHS.opNorm_empiricalCovOp_le zSample hbound
  have hLhat_c : IsCompactOperator LHat := RKHS.isCompactOperator_empiricalCovOp H zSample
  have hLhat_s : IsSelfAdjoint LHat := RKHS.isSelfAdjoint_empiricalCovOp H zSample
  set G : H →L[ℝ] H := compactFunCalc LHat hLhat_c hLhat_s (g lam) hbd
  set R : H →L[ℝ] H := (1 : H →L[ℝ] H) - LHat.comp G
  set δnm : ℝ := 1 / Real.sqrt n + 1 / Real.sqrt m
  have hδ_eq : (n : ℝ) ^ (-(1 / 2 : ℝ)) + (m : ℝ) ^ (-(1 / 2 : ℝ)) = δnm := by
    rw [inv_sqrt_eq_rpow_neg_half hn, inv_sqrt_eq_rpow_neg_half hm]
  have hδ_pos : 0 < δnm := by positivity
  have hlam_eq : lam = δnm ^ (1 / (r + 1)) := by rw [← hδ_eq]
  have hlam_pos : 0 < lam := hlam_eq ▸ Real.rpow_pos_of_pos hδ_pos _
  have hlam_Ioo : lam ∈ Set.Ioo 0 (κ ^ 2) := ⟨hlam_pos, hlam_lt⟩
  have hlam_Ioc : lam ∈ Set.Ioc 0 (κ ^ 2) := ⟨hlam_pos, hlam_lt.le⟩
  rcases (isRegulariser_iff _ _ _ _ _).mp hreg with ⟨hB_pos, hD_pos, hγ_pos, _⟩
  have hγBar_nn : 0 ≤ γBar := ((hasQualification_iff _ _ _ _).mp hqual).2.1.le
  have hlog_ge : 1 ≤ Real.log (4 / η) := (one_lt_log_four_div hη₀ hη₁).le
  have hlog_pos : 0 < Real.log (4 / η) := lt_trans zero_lt_one (one_lt_log_four_div hη₀ hη₁)
  have hlam_rpow1 : lam ^ (r + 1) = δnm := by
    rw [hlam_eq, ← Real.rpow_mul hδ_pos.le, one_div_mul_cancel (by linarith), Real.rpow_one]
  have hlam_mul : lam * lam ^ r = δnm := by
    calc lam * lam ^ r = lam ^ (1 : ℝ) * lam ^ r := by rw [Real.rpow_one]
      _ = lam ^ (1 + r) := (Real.rpow_add hlam_pos 1 r).symm
      _ = δnm := by rw [add_comm, hlam_rpow1]
  have hlam_r : lam ^ r = δnm ^ (r / (r + 1)) := by
    rw [hlam_eq, ← Real.rpow_mul hδ_pos.le, one_div_mul_eq_div]
  have hlam_r_half : lam ^ (r + 1 / 2) = δnm ^ ((2 * r + 1) / (2 * r + 2)) := by
    rw [hlam_eq, ← Real.rpow_mul hδ_pos.le]; congr 1; field_simp
  have hG_norm : ‖G‖ ≤ B / lam :=
    hreg.opNorm_compactFunCalc_le hLhat_c hLhat_nn hLhat_le hlam_Ioc hbd
  have hR_norm : ‖R‖ ≤ γ :=
    hreg.opNorm_one_sub_comp_compactFunCalc_le hLhat_c hLhat_nn hLhat_le hlam_Ioc hbd
  have hSG_norm : ‖(CFC.sqrt LHat).comp G‖ ≤ Real.sqrt (D * B / lam) :=
    hreg.opNorm_cfcSqrt_comp_compactFunCalc_le hLhat_c hLhat_nn hLhat_le hlam_Ioc hbd
  have hcomm_GL : G.comp LHat = LHat.comp G := by
    have hid : LHat = compactFunCalc LHat hLhat_c hLhat_s id
        (ContinuousLinearMap.exists_bound_on_eigenvalues_of_continuous LHat continuous_id) :=
      (ContinuousLinearMap.compactFunCalc_id hLhat_c hLhat_s _).symm
    conv_lhs => rhs; rw [hid]
    conv_rhs => lhs; rw [hid]
    exact (ContinuousLinearMap.compactFunCalc_comm hLhat_c hLhat_s hbd _).eq
  have hsplit : fHat - fH = G (bHat - b) + G ((L_H - LHat) fH) - R fH := by
    have hGLH : G (L_H fH) = G ((L_H - LHat) fH) + LHat (G fH) := by
      calc G (L_H fH) = G ((L_H - LHat) fH + LHat fH) := by rw [← add_apply, sub_add_cancel]
        _ = G ((L_H - LHat) fH) + (G.comp LHat) fH := by rw [map_add, comp_apply]
        _ = G ((L_H - LHat) fH) + LHat (G fH) := by rw [hcomm_GL]; rfl
    change G bHat - fH = G (bHat - b) + G ((L_H - LHat) fH) - (fH - LHat (G fH))
    rw [map_sub, ← hb, hGLH]
    abel
  obtain ⟨hdiff_le_lam, hrpow_diff⟩ :=
    norm_rpow_sub_rpow_cov_le hL_nn hLhat_nn hr0 hL_le hLhat_le hn hm hη₀ hη₁ hlam_cond hL_conc
  have hb_delta : ‖bHat - b‖ ≤ (6 * C) * δnm * Real.log (4 / η) := by
    have hle : 1 / Real.sqrt n ≤ δnm := le_add_of_nonneg_right (by positivity)
    exact hb_conc.trans (le_trans (by ring_nf; rfl)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity)) hlog_pos.le))
  have hL_delta : ‖(L_H - LHat) fH‖ ≤ (6 * κ ^ 2 * ‖fH‖) * δnm * Real.log (4 / η) := by
    have h1 : ‖L_H - LHat‖ ≤ 6 * κ ^ 2 * δnm * Real.log (4 / η) := by
      rw [norm_sub_rev]
      exact hL_conc.trans_eq (by dsimp only [δnm]; ring)
    exact (le_opNorm _ fH).trans ((mul_le_mul_of_nonneg_right h1 (norm_nonneg fH)).trans_eq
      (by ring))
  have hG_step (y : H) {c : ℝ} (hc : 0 ≤ c) (hy : ‖y‖ ≤ c * δnm * Real.log (4 / η)) :
      ‖G y‖ ≤ B * c * lam ^ r * Real.log (4 / η) := by
    calc ‖G y‖ ≤ ‖G‖ * ‖y‖ := le_opNorm G y
      _ ≤ (B / lam) * (c * δnm * Real.log (4 / η)) :=
          mul_le_mul hG_norm hy (norm_nonneg y) (div_nonneg hB_pos.le hlam_pos.le)
      _ = B * c * (lam⁻¹ * δnm) * Real.log (4 / η) := by ring
      _ = B * c * lam ^ r * Real.log (4 / η) := by
          rw [← hlam_mul, inv_mul_cancel_left₀ hlam_pos.ne']
  have hR_bound (hr_bar : r ≤ rBar) :
      ‖R fH‖ ≤
        (γ ^ (1 - r / rBar) * γBar ^ (r / rBar) + γ * rpowDiffConst κ r) *
          ‖u‖ * lam ^ r * Real.log (4 / η) := by
    have hres_rpow : ‖R.comp (LHat ^ r)‖ ≤
        (γ ^ (1 - r / rBar) * γBar ^ (r / rBar)) * lam ^ r :=
      (hqual.mono_exponent hreg hr0 hr_bar).opNorm_one_sub_comp_rpow_le hLhat_c hLhat_nn hLhat_le
        hlam_Ioo hbd
    have hsplit_u : R fH = (R.comp (LHat ^ r)) u + R ((L_H ^ r - LHat ^ r) u) := by
      rw [hu, comp_apply, ← map_add, ← add_apply, add_sub_cancel]
    have h1 : ‖(R.comp (LHat ^ r)) u‖ ≤
        γ ^ (1 - r / rBar) * γBar ^ (r / rBar) * ‖u‖ * lam ^ r * Real.log (4 / η) := by
      have h10 := (le_opNorm _ u).trans (mul_le_mul_of_nonneg_right hres_rpow (norm_nonneg u))
      calc ‖(R.comp (LHat ^ r)) u‖
          ≤ γ ^ (1 - r / rBar) * γBar ^ (r / rBar) * ‖u‖ * lam ^ r * 1 := by
            rw [mul_one]; exact h10.trans_eq (by ring)
        _ ≤ _ := mul_le_mul_of_nonneg_left hlog_ge (by positivity)
    have h2 : ‖R ((L_H ^ r - LHat ^ r) u)‖ ≤
        γ * rpowDiffConst κ r * ‖u‖ * lam ^ r * Real.log (4 / η) :=
      (le_opNorm R _).trans ((mul_le_mul hR_norm
        ((le_opNorm _ u).trans (mul_le_mul_of_nonneg_right hrpow_diff (norm_nonneg u)))
        (norm_nonneg _) hγ_pos.le).trans_eq (by ring))
    calc ‖R fH‖ = ‖(R.comp (LHat ^ r)) u + R ((L_H ^ r - LHat ^ r) u)‖ := by rw [hsplit_u]
      _ ≤ ‖(R.comp (LHat ^ r)) u‖ + ‖R ((L_H ^ r - LHat ^ r) u)‖ := norm_add_le _ _
      _ ≤ _ := (add_le_add h1 h2).trans_eq (by ring)
  constructor
  · intro hr_bar
    have hGb := hG_step (bHat - b) (by positivity) hb_delta
    have hGL := hG_step ((L_H - LHat) fH) (by positivity) hL_delta
    have htri : ‖G (bHat - b) + G ((L_H - LHat) fH) - R fH‖ ≤
        (‖G (bHat - b)‖ + ‖G ((L_H - LHat) fH)‖) + ‖R fH‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    calc ‖fHat - fH‖
        = ‖G (bHat - b) + G ((L_H - LHat) fH) - R fH‖ := by rw [hsplit]
      _ ≤ (‖G (bHat - b)‖ + ‖G ((L_H - LHat) fH)‖) + ‖R fH‖ := htri
      _ ≤ _ := add_le_add (add_le_add hGb hGL) (hR_bound hr_bar)
      _ = rateConstH κ C B γ r rBar γBar ‖fH‖ ‖u‖ * δnm ^ (r / (r + 1)) * Real.log (4 / η) := by
          rw [rateConstH_def, hlam_r]; ring
  · intro hr_L2
    have hr_bar : r ≤ rBar := by linarith
    have h_half_bar : (1 / 2 : ℝ) ≤ rBar := by linarith
    have hr_half_bar : r + 1 / 2 ≤ rBar := by linarith
    rw [← RKHS.norm_cfcSqrt_integralOpH_apply]
    change ‖CFC.sqrt L_H (fHat - fH)‖ ≤ _
    have hsqrt_diff : ‖CFC.sqrt L_H - CFC.sqrt LHat‖ ≤ 2 * lam ^ (1 / 2 : ℝ) := by
      calc ‖CFC.sqrt L_H - CFC.sqrt LHat‖
          ≤ 2 * Real.sqrt ‖L_H - LHat‖ :=
            ContinuousLinearMap.norm_cfcSqrt_sub_le_of_nonneg hL_nn hLhat_nn
        _ ≤ 2 * Real.sqrt lam :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiff_le_lam) zero_le_two
        _ = 2 * lam ^ (1 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow]
    have hsqrt_split (x : H) :
        ‖CFC.sqrt L_H x‖ ≤ ‖CFC.sqrt LHat x‖ + ‖CFC.sqrt L_H - CFC.sqrt LHat‖ * ‖x‖ := by
      have hx : CFC.sqrt L_H x = CFC.sqrt LHat x + (CFC.sqrt L_H - CFC.sqrt LHat) x := by
        rw [sub_apply]; abel
      exact hx ▸ (norm_add_le _ _).trans (add_le_add le_rfl (le_opNorm _ x))
    have hSG_rpow : Real.sqrt (D * B / lam) = Real.sqrt (D * B) * lam ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_div (mul_nonneg hD_pos.le hB_pos.le), div_eq_mul_inv, Real.sqrt_eq_rpow lam,
        ← Real.rpow_neg hlam_pos.le]
    have hlam_mhalf_delta : lam ^ (-(1 / 2 : ℝ)) * δnm = lam ^ (r + 1 / 2) := by
      rw [← hlam_rpow1, ← Real.rpow_add hlam_pos]; congr 1; ring
    have hlam_half_m1_delta : lam ^ (1 / 2 : ℝ) * lam⁻¹ * δnm = lam ^ (r + 1 / 2) := by
      rw [← hlam_rpow1, ← Real.rpow_neg_one lam, ← Real.rpow_add hlam_pos,
        ← Real.rpow_add hlam_pos]; congr 1; ring
    have hlam_half_r : lam ^ (1 / 2 : ℝ) * lam ^ r = lam ^ (r + 1 / 2) := by
      rw [← Real.rpow_add hlam_pos, add_comm (1 / 2 : ℝ) r]
    have hL2_G (y : H) {c : ℝ} (hc : 0 ≤ c) (hy : ‖y‖ ≤ c * δnm * Real.log (4 / η)) :
        ‖CFC.sqrt L_H (G y)‖ ≤
          c * (Real.sqrt (D * B) + 2 * B) * lam ^ (r + 1 / 2) * Real.log (4 / η) := by
      have h1 : ‖CFC.sqrt LHat (G y)‖ ≤
          c * Real.sqrt (D * B) * lam ^ (r + 1 / 2) * Real.log (4 / η) := by
        calc ‖CFC.sqrt LHat (G y)‖ = ‖((CFC.sqrt LHat).comp G) y‖ := rfl
          _ ≤ ‖(CFC.sqrt LHat).comp G‖ * ‖y‖ := le_opNorm _ y
          _ ≤ (Real.sqrt (D * B) * lam ^ (-(1 / 2 : ℝ))) * (c * δnm * Real.log (4 / η)) :=
              mul_le_mul (hSG_norm.trans_eq hSG_rpow) hy (norm_nonneg y) (by positivity)
          _ = c * Real.sqrt (D * B) * (lam ^ (-(1 / 2 : ℝ)) * δnm) * Real.log (4 / η) := by ring
          _ = _ := by rw [hlam_mhalf_delta]
      have hGy : ‖G y‖ ≤ B * c * lam⁻¹ * δnm * Real.log (4 / η) := by
        calc ‖G y‖ ≤ ‖G‖ * ‖y‖ := le_opNorm G y
          _ ≤ (B / lam) * (c * δnm * Real.log (4 / η)) :=
              mul_le_mul hG_norm hy (norm_nonneg y) (div_nonneg hB_pos.le hlam_pos.le)
          _ = _ := by ring
      have h2 : ‖CFC.sqrt L_H - CFC.sqrt LHat‖ * ‖G y‖ ≤
          2 * B * c * lam ^ (r + 1 / 2) * Real.log (4 / η) := by
        calc ‖CFC.sqrt L_H - CFC.sqrt LHat‖ * ‖G y‖
            ≤ (2 * lam ^ (1 / 2 : ℝ)) * (B * c * lam⁻¹ * δnm * Real.log (4 / η)) :=
              mul_le_mul hsqrt_diff hGy (norm_nonneg _) (by positivity)
          _ = 2 * B * c * (lam ^ (1 / 2 : ℝ) * lam⁻¹ * δnm) * Real.log (4 / η) := by ring
          _ = _ := by rw [hlam_half_m1_delta]
      exact (hsqrt_split (G y)).trans ((add_le_add h1 h2).trans_eq (by ring))
    have hL2_R :
        ‖CFC.sqrt L_H (R fH)‖ ≤
          (2 * (γ ^ (1 - r / rBar) * γBar ^ (r / rBar) + γ * rpowDiffConst κ r) +
            γ ^ (1 - (r + 1 / 2) / rBar) * γBar ^ ((r + 1 / 2) / rBar) +
            γ ^ (1 - (1 / 2 : ℝ) / rBar) * γBar ^ ((1 / 2 : ℝ) / rBar) * rpowDiffConst κ r) *
            ‖u‖ * lam ^ (r + 1 / 2) * Real.log (4 / η) := by
      have hcomm_SR : (CFC.sqrt LHat).comp R = R.comp (LHat ^ (1 / 2 : ℝ)) := by
        have hbd_R := hreg.residual_bound_on_eigenvalues hLhat_nn hLhat_le hlam_Ioc
        have hR_eq : R = compactFunCalc LHat hLhat_c hLhat_s (fun σ ↦ 1 - σ * g lam σ) hbd_R := by
          have h1 := compactFunCalc_one hLhat_c hLhat_s
          have hid := compactFunCalc_id hLhat_c hLhat_s
          calc R = _ - ContinuousLinearMap.comp _ G :=
                congrArg₂ (· - ·) h1.symm (congrArg (·.comp G) hid.symm)
            _ = _ := by
                rw [compactFunCalc_comp hLhat_c hLhat_s, compactFunCalc_sub hLhat_c hLhat_s]
                exact compactFunCalc_congr hLhat_c hLhat_s _ hbd_R fun _ _ ↦ by simp
        rw [cfcSqrt_eq_rpow_half hLhat_c hLhat_nn, ← compactFunCalc_rpow hLhat_c hLhat_nn
          (by norm_num), hR_eq]
        exact (compactFunCalc_comm hLhat_c hLhat_s _ hbd_R).eq
      have hR_split :
          CFC.sqrt LHat (R fH) =
            (R.comp (LHat ^ (r + 1 / 2))) u +
              (R.comp (LHat ^ (1 / 2 : ℝ))) ((L_H ^ r - LHat ^ r) u) := by
        have hpow_mul : (LHat ^ (1 / 2 : ℝ)).comp (LHat ^ r) = LHat ^ (r + 1 / 2) := by
          rw [rpow_comp_rpow_compact hLhat_c hLhat_nn (by norm_num) hr0, add_comm (1 / 2 : ℝ) r]
        calc CFC.sqrt LHat (R fH)
            = ((CFC.sqrt LHat).comp R) ((L_H ^ r) u) := by rw [hu, comp_apply]
          _ = (R.comp (LHat ^ (1 / 2 : ℝ))) ((LHat ^ r) u + (L_H ^ r - LHat ^ r) u) := by
              rw [hcomm_SR]; congr 1; rw [← add_apply, add_sub_cancel]
          _ = (R.comp (LHat ^ (r + 1 / 2))) u +
                (R.comp (LHat ^ (1 / 2 : ℝ))) ((L_H ^ r - LHat ^ r) u) := by
              rw [map_add]; congr 1; rw [← comp_apply, comp_assoc, hpow_mul]
      have hnorm_rh := (hqual.mono_exponent hreg (by positivity)
        hr_half_bar).opNorm_one_sub_comp_rpow_le hLhat_c hLhat_nn hLhat_le hlam_Ioo hbd
      have hnorm_h := (hqual.mono_exponent hreg (by norm_num)
        h_half_bar).opNorm_one_sub_comp_rpow_le hLhat_c hLhat_nn hLhat_le hlam_Ioo hbd
      have ha : ‖(R.comp (LHat ^ (r + 1 / 2))) u‖ ≤
          γ ^ (1 - (r + 1 / 2) / rBar) * γBar ^ ((r + 1 / 2) / rBar) *
            ‖u‖ * lam ^ (r + 1 / 2) * Real.log (4 / η) := by
        have ha0 := (le_opNorm _ u).trans (mul_le_mul_of_nonneg_right hnorm_rh (norm_nonneg u))
        calc ‖(R.comp (LHat ^ (r + 1 / 2))) u‖
            ≤ γ ^ (1 - (r + 1 / 2) / rBar) * γBar ^ ((r + 1 / 2) / rBar) *
                ‖u‖ * lam ^ (r + 1 / 2) * 1 := by rw [mul_one]; exact ha0.trans_eq (by ring)
          _ ≤ _ := mul_le_mul_of_nonneg_left hlog_ge (by positivity)
      have hb' : ‖(R.comp (LHat ^ (1 / 2 : ℝ))) ((L_H ^ r - LHat ^ r) u)‖ ≤
          γ ^ (1 - (1 / 2 : ℝ) / rBar) * γBar ^ ((1 / 2 : ℝ) / rBar) *
            rpowDiffConst κ r * ‖u‖ * lam ^ (r + 1 / 2) * Real.log (4 / η) := by
        have hb0 := (le_opNorm _ _).trans (mul_le_mul hnorm_h
          ((le_opNorm _ u).trans (mul_le_mul_of_nonneg_right hrpow_diff (norm_nonneg u)))
          (norm_nonneg _) (by positivity))
        exact hb0.trans_eq (by rw [← hlam_half_r]; ring)
      have h1 : ‖CFC.sqrt LHat (R fH)‖ ≤
          (γ ^ (1 - (r + 1 / 2) / rBar) * γBar ^ ((r + 1 / 2) / rBar) +
            γ ^ (1 - (1 / 2 : ℝ) / rBar) * γBar ^ ((1 / 2 : ℝ) / rBar) * rpowDiffConst κ r) *
            ‖u‖ * lam ^ (r + 1 / 2) * Real.log (4 / η) := by
        rw [hR_split]
        exact (norm_add_le _ _).trans ((add_le_add ha hb').trans_eq (by ring))
      have h2 : ‖CFC.sqrt L_H - CFC.sqrt LHat‖ * ‖R fH‖ ≤
          2 * (γ ^ (1 - r / rBar) * γBar ^ (r / rBar) + γ * rpowDiffConst κ r) *
            ‖u‖ * lam ^ (r + 1 / 2) * Real.log (4 / η) :=
        (mul_le_mul hsqrt_diff (hR_bound hr_bar) (norm_nonneg _) (by positivity)).trans_eq
          (by rw [← hlam_half_r]; ring)
      exact (hsqrt_split (R fH)).trans ((add_le_add h1 h2).trans_eq (by ring))
    have hGb_L2 := hL2_G (bHat - b) (by positivity) hb_delta
    have hGL_L2 := hL2_G ((L_H - LHat) fH) (by positivity) hL_delta
    calc ‖CFC.sqrt L_H (fHat - fH)‖
        = ‖CFC.sqrt L_H (G (bHat - b)) + CFC.sqrt L_H (G ((L_H - LHat) fH)) -
            CFC.sqrt L_H (R fH)‖ := by rw [hsplit, map_sub, map_add]
      _ ≤ (‖CFC.sqrt L_H (G (bHat - b))‖ + ‖CFC.sqrt L_H (G ((L_H - LHat) fH))‖) +
            ‖CFC.sqrt L_H (R fH)‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ _ := add_le_add (add_le_add hGb_L2 hGL_L2) hL2_R
      _ = rateConstL2 κ C B D γ r rBar γBar ‖fH‖ ‖u‖ *
            δnm ^ ((2 * r + 1) / (2 * r + 2)) * Real.log (4 / η) := by
          rw [rateConstL2_def, hlam_r_half]; ring

/-- Specialized deterministic rate decomposition taking the best-approximation property `hmin`
and Assumptions `(A3)` and `(A4)` directly (`L_H fH = popRHS ℓ μV`). -/
theorem grs_convergence_rate_deterministic_of_isMinOn {𝒱 𝒵 H : Type*} [MeasurableSpace 𝒱]
    [MeasurableSpace 𝒵] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H 𝒵 ℝ] {μZ : Measure 𝒵} {μV : Measure 𝒱}
    [IsProbabilityMeasure μZ] [IsProbabilityMeasure μV]
    {κ C : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C)
    (hbound : ∀ z : 𝒵, RKHS.scalarKernel H z z ≤ κ ^ 2)
    (hmeas : ∀ f : H, AEStronglyMeasurable (fun z : 𝒵 ↦ f z) μZ)
    (fStarL2 : Lp ℝ 2 μZ) (Op : Lp ℝ 2 μZ →ₗ[ℝ] Lp ℝ 1 μV)
    (hA3 : ∀ g : Lp ℝ 2 μZ, ⟪g, fStarL2⟫_ℝ = ∫ v, Op g v ∂μV)
    (ℓ : 𝒱 → H) (hℓ_meas : AEStronglyMeasurable ℓ μV) (hℓ_bound : ∀ v : 𝒱, ‖ℓ v‖ ≤ C)
    (hT2 : ∀ z : 𝒵, (fun v ↦ ℓ v z) =ᵐ[μV]
      Op (RKHS.inclusionL2 H μZ hκ.le hbound hmeas (RKHS.scalarKerVec H z)))
    {fH : H} (hmin : ∀ f : H,
      discrepancyZ (RKHS.inclusionL2 H μZ hκ.le hbound hmeas) fStarL2 fH ≤
        discrepancyZ (RKHS.inclusionL2 H μZ hκ.le hbound hmeas) fStarL2 f)
    {r : ℝ} (hr0 : 0 < r) {u : H}
    (hu : fH = ((RKHS.integralOpH H μZ hκ.le hbound hmeas) ^ r) u)
    {g : ℝ → ℝ → ℝ} {B D γ rBar γBar : ℝ}
    (hreg : IsRegulariser κ g B D γ) (hqual : HasQualification κ g rBar γBar)
    {n m nZ : ℕ} (hn : 0 < n) (hm : 0 < m)
    (zSample : Fin nZ → 𝒵) (vSample : Fin n → 𝒱)
    {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1)
    (hlam_lt : ((n : ℝ) ^ (-(1 / 2 : ℝ)) + (m : ℝ) ^ (-(1 / 2 : ℝ))) ^ (1 / (r + 1)) < κ ^ 2)
    (hlam_cond : 6 * κ ^ 2 * Real.log (4 / η) <
      (((n : ℝ) ^ (-(1 / 2 : ℝ)) + (m : ℝ) ^ (-(1 / 2 : ℝ))) ^ (1 / (r + 1))) ^ (-r))
    (hb_conc : ‖empRHS ℓ vSample - popRHS ℓ μV‖ ≤ (6 * C / Real.sqrt n) * Real.log (4 / η))
    (hL_conc : ‖RKHS.empiricalCovOp H zSample - RKHS.integralOpH H μZ hκ.le hbound hmeas‖ ≤
      (6 * κ ^ 2 / Real.sqrt n + 6 * κ ^ 2 / Real.sqrt m) * Real.log (4 / η))
    (hbd : ∃ C₀ : ℝ, ∀ μ : ℝ,
        Module.End.HasEigenvalue (RKHS.empiricalCovOp H zSample : Module.End ℝ H) μ →
          |g (((n : ℝ) ^ (-(1 / 2 : ℝ)) + (m : ℝ) ^ (-(1 / 2 : ℝ))) ^ (1 / (r + 1))) μ| ≤ C₀) :
    let lam := ((n : ℝ) ^ (-(1 / 2 : ℝ)) + (m : ℝ) ^ (-(1 / 2 : ℝ))) ^ (1 / (r + 1))
    let fHat := grsEstimator H g lam ℓ zSample vSample hbd
    (r ≤ rBar →
      ‖fHat - fH‖ ≤
        rateConstH κ C B γ r rBar γBar ‖fH‖ ‖u‖ *
          (1 / Real.sqrt n + 1 / Real.sqrt m) ^ (r / (r + 1)) * Real.log (4 / η)) ∧
    (r ≤ rBar - 1 / 2 →
      ‖RKHS.inclusionL2 H μZ hκ.le hbound hmeas (fHat - fH)‖ ≤
        rateConstL2 κ C B D γ r rBar γBar ‖fH‖ ‖u‖ *
          (1 / Real.sqrt n + 1 / Real.sqrt m) ^ ((2 * r + 1) / (2 * r + 2)) *
            Real.log (4 / η)) := by
  have hb : RKHS.integralOpH H μZ hκ.le hbound hmeas fH = popRHS ℓ μV :=
    integralOpH_eq_popRHS_of_isMinOn hκ.le hbound hmeas fStarL2 Op hA3 ℓ hℓ_meas hℓ_bound hT2 hmin
  simpa only [grsEstimator_def] using
    grs_convergence_rate_deterministic hκ hC hbound hmeas hb hr0 hu hreg hqual hn hm zSample
      hη₀ hη₁ hlam_lt hlam_cond hb_conc hL_conc hbd

end DeterministicRate

/-! ### 2. High-Probability Convergence Rates (Section 2.3, Theorem 2.4) -/

section Theorem24

private lemma measureReal_inter_ge_one_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E₁ E₂ : Set Ω} (hE₁_m : MeasurableSet E₁)
    (hE₂_m : MeasurableSet E₂) {η : ℝ} (hE₁ : 1 - η / 2 ≤ P.real E₁)
    (hE₂ : 1 - η / 2 ≤ P.real E₂) :
    1 - η ≤ P.real (E₁ ∩ E₂) := by
  have hc1 : P.real E₁ᶜ ≤ η / 2 := by rw [probReal_compl_eq_one_sub hE₁_m]; linarith
  have hc2 : P.real E₂ᶜ ≤ η / 2 := by rw [probReal_compl_eq_one_sub hE₂_m]; linarith
  have hu : P.real (E₁ ∩ E₂)ᶜ ≤ η := by
    rw [Set.compl_inter]
    calc P.real (E₁ᶜ ∪ E₂ᶜ) ≤ P.real E₁ᶜ + P.real E₂ᶜ := measureReal_union_le E₁ᶜ E₂ᶜ
      _ ≤ η / 2 + η / 2 := add_le_add hc1 hc2
      _ = η := by ring
  rw [probReal_compl_eq_one_sub (hE₁_m.inter hE₂_m)] at hu
  linarith

private lemma measurableSet_empRHS_event {Ω 𝒱 H : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒱]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {ℓ : 𝒱 → H} (hℓ_meas : Measurable ℓ) {n : ℕ}
    {V : Fin n → Ω → 𝒱} (hV_meas : ∀ i, Measurable (V i)) (b : H) (R : ℝ) :
    MeasurableSet {ω : Ω | ‖empRHS ℓ (fun i ↦ V i ω) - b‖ ≤ R} := by
  simp_rw [empRHS_def]
  have havg : Measurable (fun ω : Ω ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, ℓ (V i ω)) :=
    (Finset.measurable_sum Finset.univ fun i _ ↦ hℓ_meas.comp (hV_meas i)).const_smul (n : ℝ)⁻¹
  exact measurableSet_le (havg.sub measurable_const).norm measurable_const

private lemma exists_measurable_cov_event_S1 {Ω 𝒵 H : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [MeasurableSpace 𝒵] {μZ : Measure 𝒵}
    [IsProbabilityMeasure μZ] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H 𝒵 ℝ] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {κ : ℝ} (hκ : 0 ≤ κ) (hbound : ∀ z : 𝒵, RKHS.scalarKernel H z z ≤ κ ^ 2)
    (hker : Measurable (RKHS.scalarKerVec H))
    (hmeas : ∀ f : H, AEStronglyMeasurable (fun z : 𝒵 ↦ f z) μZ)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {Z : Fin m → Ω → 𝒵} (hZ_meas : ∀ j, Measurable (Z j))
    (hZ_indep : iIndepFun Z P) (hZ_law : ∀ j, P.map (Z j) = μZ)
    {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - η / 2 ≤ P.real E ∧
      ∀ ω ∈ E, ‖RKHS.empiricalCovOp H (fun j ↦ Z j ω) -
          RKHS.integralOpH H μZ hκ hbound hmeas‖ ≤
        (6 * κ ^ 2 / Real.sqrt n + 6 * κ ^ 2 / Real.sqrt m) * Real.log (4 / η) := by
  obtain ⟨ι, _, b, _, _, _, _, _, _⟩ :=
    RKHS.exists_separable_hilbertBasis_column_repr hκ hbound hker.aemeasurable hmeas
  have hcol_meas : Measurable (RKHS.rankOneKerCols b) := by
    have heq : RKHS.rankOneKerCols b = (RKHS.rankOneCols b) ∘ (RKHS.scalarKerVec H) :=
      funext fun z ↦ RKHS.rankOneKerCols_def b z
    rw [heq]; exact (RKHS.continuous_rankOneCols b).measurable.comp hker
  let ξ : Fin m → Ω → ℓ²(ι, H) := fun j ω ↦ RKHS.rankOneKerCols b (Z j ω)
  have hξ_meas_m : ∀ j, Measurable (ξ j) := fun j ↦ hcol_meas.comp (hZ_meas j)
  have hξ_mean : ∀ j, ∫ ω, ξ j ω ∂P = ∫ z, RKHS.rankOneKerCols b z ∂μZ := fun j ↦ by
    have hmap := integral_map (hZ_meas j).aemeasurable hcol_meas.aestronglyMeasurable (μ := P)
    rw [hZ_law j] at hmap; exact hmap.symm
  have hconc := (hZ_indep.comp (fun _ ↦ RKHS.rankOneKerCols b)
    (fun _ ↦ hcol_meas)).measureReal_norm_average_sub_mean_le_log_four_ge hm
    (fun j ↦ (hξ_meas_m j).aemeasurable) hξ_mean (sq_nonneg κ)
    (fun j ↦ Filter.Eventually.of_forall fun ω ↦ RKHS.norm_rankOneKerCols_le b hbound (Z j ω))
    hη₀ hη₁
  let E : Set Ω := {ω |
    ‖(m : ℝ)⁻¹ • ∑ j : Fin m, ξ j ω - ∫ z, RKHS.rankOneKerCols b z ∂μZ‖ ≤
      (6 * κ ^ 2 / Real.sqrt m) * Real.log (4 / η)}
  have hE_m : MeasurableSet E := measurableSet_le
    (((Finset.measurable_sum Finset.univ fun j _ ↦ hξ_meas_m j).const_smul
      (m : ℝ)⁻¹).sub measurable_const).norm measurable_const
  have hlog_nn : 0 ≤ Real.log (4 / η) := (one_lt_log_four_div hη₀ hη₁).le.trans' zero_le_one
  have hn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  refine ⟨E, hE_m, hconc, fun ω hω ↦ ?_⟩
  have h1 := (RKHS.opNorm_empiricalCovOp_sub_integralOpH_le b hκ hbound hker.aemeasurable hmeas
    (fun j ↦ Z j ω)).trans hω
  exact h1.trans ((le_add_of_nonneg_left
    (by positivity : 0 ≤ (6 * κ ^ 2 / Real.sqrt n) * Real.log (4 / η))).trans_eq (by ring))

private lemma exists_measurable_cov_event_S2 {Ω 𝒳 𝒰 H : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace 𝒳] {μX : Measure 𝒳}
    [IsProbabilityMeasure μX] [MeasurableSpace 𝒰] {μU : Measure 𝒰} [IsProbabilityMeasure μU]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (𝒳 × 𝒰) ℝ]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {κ : ℝ} (hκ : 0 ≤ κ) (hbound : ∀ z : 𝒳 × 𝒰, RKHS.scalarKernel H z z ≤ κ ^ 2)
    (hker : Measurable (RKHS.scalarKerVec H))
    (hmeas : ∀ f : H, AEStronglyMeasurable (fun z : 𝒳 × 𝒰 ↦ f z) (μX.prod μU))
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {X : Fin n → Ω → 𝒳} {U : Fin m → Ω → 𝒰}
    (hX_meas : ∀ i, Measurable (X i)) (hU_meas : ∀ j, Measurable (U j))
    (hX_indep : iIndepFun X P) (hX_law : ∀ i, P.map (X i) = μX)
    (hU_indep : iIndepFun U P) (hU_law : ∀ j, P.map (U j) = μU)
    (hXU_indep : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ U j ω) P)
    {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - η / 2 ≤ P.real E ∧
      ∀ ω ∈ E, ‖RKHS.empiricalCovOp H (productGridSample (fun i ↦ X i ω) (fun j ↦ U j ω)) -
          RKHS.integralOpH H (μX.prod μU) hκ hbound hmeas‖ ≤
        (6 * κ ^ 2 / Real.sqrt n + 6 * κ ^ 2 / Real.sqrt m) * Real.log (4 / η) := by
  obtain ⟨ι, _, b, _, _, _, _, _, hcol_repr⟩ :=
    RKHS.exists_separable_hilbertBasis_column_repr hκ hbound hker.aemeasurable hmeas
  let Φ : 𝒳 → 𝒰 → ℓ²(ι, H) := fun x u ↦ RKHS.rankOneKerCols b (x, u)
  have hΦ_meas : Measurable (Function.uncurry Φ) := by
    have heq : Function.uncurry Φ = (RKHS.rankOneCols b) ∘ (RKHS.scalarKerVec H) := by
      funext ⟨x, u⟩; exact RKHS.rankOneKerCols_def b (x, u)
    rw [heq]; exact (RKHS.continuous_rankOneCols b).measurable.comp hker
  have hconc := measureReal_norm_productGridAverage_sub_mean_le_ge_half hΦ_meas (sq_nonneg κ)
    (fun x u ↦ RKHS.norm_rankOneKerCols_le b hbound (x, u))
    hn hm hX_meas hU_meas hX_indep hX_law hU_indep hU_law hXU_indep hη₀ hη₁
  let E : Set Ω := {ω |
    ‖(((n * m : ℕ) : ℝ)⁻¹ • ∑ i : Fin n, ∑ j : Fin m, Φ (X i ω) (U j ω)) -
        ∫ p : 𝒳 × 𝒰, Φ p.1 p.2 ∂(μX.prod μU)‖ ≤
      (6 * κ ^ 2 / Real.sqrt n + 6 * κ ^ 2 / Real.sqrt m) * Real.log (4 / η)}
  have hE_m : MeasurableSet E := by
    have hsum : Measurable (fun ω : Ω ↦ ∑ i : Fin n, ∑ j : Fin m, Φ (X i ω) (U j ω)) :=
      Finset.measurable_sum Finset.univ fun i _ ↦
        Finset.measurable_sum Finset.univ fun j _ ↦
          hΦ_meas.comp ((hX_meas i).prodMk (hU_meas j))
    exact measurableSet_le ((hsum.const_smul ((n * m : ℕ) : ℝ)⁻¹).sub
      measurable_const).norm measurable_const
  refine ⟨E, hE_m, hconc, fun ω hω ↦ ?_⟩
  have h_emp :
      RKHS.empiricalCovOp H (productGridSample (fun i ↦ X i ω) (fun j ↦ U j ω)) =
        b.columnOperator (((n * m : ℕ) : ℝ)⁻¹ •
          ∑ i : Fin n, ∑ j : Fin m, Φ (X i ω) (U j ω)) := by
    rw [empiricalCovOp_productGridSample, Nat.cast_mul, map_smul, map_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦
      (RKHS.columnOperator_rankOneKerCols b (X i ω, U j ω)).symm
  have h_le :
      ‖RKHS.empiricalCovOp H (productGridSample (fun i ↦ X i ω) (fun j ↦ U j ω)) -
        RKHS.integralOpH H (μX.prod μU) hκ hbound hmeas‖ ≤
        ‖(((n * m : ℕ) : ℝ)⁻¹ • ∑ i : Fin n, ∑ j : Fin m, Φ (X i ω) (U j ω)) -
          ∫ p : 𝒳 × 𝒰, Φ p.1 p.2 ∂(μX.prod μU)‖ := by
    rw [h_emp, ← hcol_repr, ← map_sub]; exact b.norm_columnOperator_apply_le _
  exact h_le.trans hω

/-- **Theorem 2.4 (`theo main`), Setting `(S1)` (`n_z = m`)**: under Assumptions `(A1)`–`(A5)`,
for a regulariser `g` with qualification `rBar`, there exist constants `C1, C2 ≥ 0` independent of
`Ω, P, n, m, Z, V, η` such that whenever `0 < n`, `0 < m`, `η ∈ (0, 1)`, `lam < κ ^ 2`, and
`6 * κ ^ 2 * log (4 / η) < lam ^ (-r)`, both the `H`-norm rate (if `r ≤ rBar`) and the
`L²(μZ)` rate (if `r ≤ rBar - 1 / 2`) hold simultaneously with probability at least `1 - η`. -/
theorem grs_convergence_rates_S1 {𝒱 𝒵 H : Type*} [MeasurableSpace 𝒱] {μV : Measure 𝒱}
    [IsProbabilityMeasure μV] [MeasurableSpace 𝒵] {μZ : Measure 𝒵} [IsProbabilityMeasure μZ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H 𝒵 ℝ]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {κ C : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C)
    (hbound : ∀ z : 𝒵, RKHS.scalarKernel H z z ≤ κ ^ 2)
    (hker : Measurable (RKHS.scalarKerVec H))
    (hmeas : ∀ f : H, AEStronglyMeasurable (fun z : 𝒵 ↦ f z) μZ)
    (fStarL2 : Lp ℝ 2 μZ) (Op : Lp ℝ 2 μZ →ₗ[ℝ] Lp ℝ 1 μV)
    (hA3 : ∀ g : Lp ℝ 2 μZ, ⟪g, fStarL2⟫_ℝ = ∫ v, Op g v ∂μV)
    (ℓ : 𝒱 → H) (hℓ_meas : Measurable ℓ) (hℓ_bound : ∀ v : 𝒱, ‖ℓ v‖ ≤ C)
    (hT2 : ∀ z : 𝒵, (fun v ↦ ℓ v z) =ᵐ[μV]
      Op (RKHS.inclusionL2 H μZ hκ.le hbound hmeas (RKHS.scalarKerVec H z)))
    {fH : H} (hmin : ∀ f : H,
      discrepancyZ (RKHS.inclusionL2 H μZ hκ.le hbound hmeas) fStarL2 fH ≤
        discrepancyZ (RKHS.inclusionL2 H μZ hκ.le hbound hmeas) fStarL2 f)
    {r : ℝ} (hsrc : HasHolderSourceCond (RKHS.integralOpH H μZ hκ.le hbound hmeas) r fH)
    {g : ℝ → ℝ → ℝ} {B D γ rBar γBar : ℝ}
    (hreg : IsRegulariser κ g B D γ) (hqual : HasQualification κ g rBar γBar) :
    ∃ C1 C2 : ℝ, 0 ≤ C1 ∧ 0 ≤ C2 ∧
      ∀ {Ω : Type uΩ} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {n m : ℕ}, 0 < n → 0 < m →
        ∀ {Z : Fin m → Ω → 𝒵}, (∀ j, Measurable (Z j)) → iIndepFun Z P →
          (∀ j, P.map (Z j) = μZ) →
        ∀ {V : Fin n → Ω → 𝒱}, (∀ i, Measurable (V i)) → iIndepFun V P →
          (∀ i, P.map (V i) = μV) →
        ∀ {η : ℝ}, 0 < η → η < 1 →
        let lam : ℝ := ((n : ℝ) ^ (-(1 / 2 : ℝ)) + (m : ℝ) ^ (-(1 / 2 : ℝ))) ^ (1 / (r + 1))
        lam < κ ^ 2 →
        6 * κ ^ 2 * Real.log (4 / η) < lam ^ (-r) →
        1 - η ≤ P.real {ω |
          (r ≤ rBar →
            ∀ hbd, ‖grsEstimator H g lam ℓ (fun j ↦ Z j ω) (fun i ↦ V i ω) hbd - fH‖ ≤
              C1 * (1 / Real.sqrt n + 1 / Real.sqrt m) ^ (r / (r + 1)) * Real.log (4 / η)) ∧
          (r ≤ rBar - 1 / 2 →
            ∀ hbd, ‖RKHS.inclusionL2 H μZ hκ.le hbound hmeas
                (grsEstimator H g lam ℓ (fun j ↦ Z j ω) (fun i ↦ V i ω) hbd - fH)‖ ≤
              C2 * (1 / Real.sqrt n + 1 / Real.sqrt m) ^ ((2 * r + 1) / (2 * r + 2)) *
                Real.log (4 / η))} := by
  rcases (hasHolderSourceCond_iff _ _ _).mp hsrc with ⟨hr0, u, hu⟩
  rcases (isRegulariser_iff _ _ _ _ _).mp hreg with ⟨hB, _, hγ, _⟩
  rcases (hasQualification_iff _ _ _ _).mp hqual with ⟨_, hγBar, _⟩
  refine ⟨rateConstH κ C B γ r rBar γBar ‖fH‖ ‖u‖,
    rateConstL2 κ C B D γ r rBar γBar ‖fH‖ ‖u‖,
    rateConstH_nonneg hC hB.le hγ.le hr0 hγBar.le (norm_nonneg _) (norm_nonneg _),
    rateConstL2_nonneg hC hB.le hγ.le hr0 hγBar.le (norm_nonneg _) (norm_nonneg _), ?_⟩
  intro Ω _ P _ n m hn hm Z hZ_meas hZ_indep hZ_law V hV_meas hV_indep hV_law η hη₀ hη₁
    lam hlam_lt hlam_cond
  have hE1_p := empRHS_concentration_half hℓ_meas hC hℓ_bound hn hV_meas hV_indep hV_law hη₀ hη₁
  have hE1_m : MeasurableSet
      {ω | ‖empRHS ℓ (fun i ↦ V i ω) - popRHS ℓ μV‖ ≤
        (6 * C / Real.sqrt n) * Real.log (4 / η)} :=
    measurableSet_empRHS_event hℓ_meas hV_meas (popRHS ℓ μV) _
  obtain ⟨E2, hE2_m, hE2_p, hE2_bd⟩ := exists_measurable_cov_event_S1 hκ.le hbound hker hmeas
    hn hm hZ_meas hZ_indep hZ_law hη₀ hη₁
  refine (measureReal_inter_ge_one_sub hE1_m hE2_m hE1_p hE2_p).trans (measureReal_mono ?_)
  rintro ω ⟨h1, h2⟩
  have hdet := grs_convergence_rate_deterministic_of_isMinOn hκ hC hbound hmeas fStarL2 Op hA3 ℓ
    hℓ_meas.aestronglyMeasurable hℓ_bound hT2 hmin hr0 hu hreg hqual hn hm
    (fun j ↦ Z j ω) (fun i ↦ V i ω) hη₀ hη₁ hlam_lt hlam_cond h1 (hE2_bd ω h2)
  exact ⟨fun hr_bar hbd ↦ (hdet hbd).1 hr_bar, fun hr_L2 hbd ↦ (hdet hbd).2 hr_L2⟩

/-- **Theorem 2.4 (`theo main`), Setting `(S2)` (`n_u = m`, `𝒵 = 𝒳 × 𝒰`, `μZ = μX.prod μU`)**:
there exist constants `C1, C2 ≥ 0` independent of `Ω, P, n, m, X, U, V, η` such that under the
product-grid sampling setting `(S2)` both the `H`-norm rate (if `r ≤ rBar`) and the `L²(μX × μU)`
rate (if `r ≤ rBar - 1 / 2`) hold simultaneously with probability at least `1 - η`. -/
theorem grs_convergence_rates_S2 {𝒱 𝒳 𝒰 H : Type*} [MeasurableSpace 𝒱] {μV : Measure 𝒱}
    [IsProbabilityMeasure μV] [MeasurableSpace 𝒳] {μX : Measure 𝒳} [IsProbabilityMeasure μX]
    [MeasurableSpace 𝒰] {μU : Measure 𝒰} [IsProbabilityMeasure μU]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (𝒳 × 𝒰) ℝ]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {κ C : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C)
    (hbound : ∀ z : 𝒳 × 𝒰, RKHS.scalarKernel H z z ≤ κ ^ 2)
    (hker : Measurable (RKHS.scalarKerVec H))
    (hmeas : ∀ f : H, AEStronglyMeasurable (fun z : 𝒳 × 𝒰 ↦ f z) (μX.prod μU))
    (fStarL2 : Lp ℝ 2 (μX.prod μU)) (Op : Lp ℝ 2 (μX.prod μU) →ₗ[ℝ] Lp ℝ 1 μV)
    (hA3 : ∀ g : Lp ℝ 2 (μX.prod μU), ⟪g, fStarL2⟫_ℝ = ∫ v, Op g v ∂μV)
    (ℓ : 𝒱 → H) (hℓ_meas : Measurable ℓ) (hℓ_bound : ∀ v : 𝒱, ‖ℓ v‖ ≤ C)
    (hT2 : ∀ z : 𝒳 × 𝒰, (fun v ↦ ℓ v z) =ᵐ[μV]
      Op (RKHS.inclusionL2 H (μX.prod μU) hκ.le hbound hmeas (RKHS.scalarKerVec H z)))
    {fH : H} (hmin : ∀ f : H,
      discrepancyZ (RKHS.inclusionL2 H (μX.prod μU) hκ.le hbound hmeas) fStarL2 fH ≤
        discrepancyZ (RKHS.inclusionL2 H (μX.prod μU) hκ.le hbound hmeas) fStarL2 f)
    {r : ℝ} (hsrc : HasHolderSourceCond (RKHS.integralOpH H (μX.prod μU) hκ.le hbound hmeas) r fH)
    {g : ℝ → ℝ → ℝ} {B D γ rBar γBar : ℝ}
    (hreg : IsRegulariser κ g B D γ) (hqual : HasQualification κ g rBar γBar) :
    ∃ C1 C2 : ℝ, 0 ≤ C1 ∧ 0 ≤ C2 ∧
      ∀ {Ω : Type uΩ} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {n m : ℕ}, 0 < n → 0 < m →
        ∀ {X : Fin n → Ω → 𝒳} {U : Fin m → Ω → 𝒰}, (∀ i, Measurable (X i)) →
          (∀ j, Measurable (U j)) → iIndepFun X P → (∀ i, P.map (X i) = μX) →
          iIndepFun U P → (∀ j, P.map (U j) = μU) →
          IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ U j ω) P →
        ∀ {V : Fin n → Ω → 𝒱}, (∀ i, Measurable (V i)) → iIndepFun V P →
          (∀ i, P.map (V i) = μV) →
        ∀ {η : ℝ}, 0 < η → η < 1 →
        let lam : ℝ := ((n : ℝ) ^ (-(1 / 2 : ℝ)) + (m : ℝ) ^ (-(1 / 2 : ℝ))) ^ (1 / (r + 1))
        lam < κ ^ 2 →
        6 * κ ^ 2 * Real.log (4 / η) < lam ^ (-r) →
        1 - η ≤ P.real {ω |
          (r ≤ rBar →
            ∀ hbd, ‖grsEstimator H g lam ℓ
                (productGridSample (fun i ↦ X i ω) (fun j ↦ U j ω))
                (fun i ↦ V i ω) hbd - fH‖ ≤
              C1 * (1 / Real.sqrt n + 1 / Real.sqrt m) ^ (r / (r + 1)) * Real.log (4 / η)) ∧
          (r ≤ rBar - 1 / 2 →
            ∀ hbd, ‖RKHS.inclusionL2 H (μX.prod μU) hκ.le hbound hmeas
                (grsEstimator H g lam ℓ
                  (productGridSample (fun i ↦ X i ω) (fun j ↦ U j ω))
                  (fun i ↦ V i ω) hbd - fH)‖ ≤
              C2 * (1 / Real.sqrt n + 1 / Real.sqrt m) ^ ((2 * r + 1) / (2 * r + 2)) *
                Real.log (4 / η))} := by
  rcases (hasHolderSourceCond_iff _ _ _).mp hsrc with ⟨hr0, u, hu⟩
  rcases (isRegulariser_iff _ _ _ _ _).mp hreg with ⟨hB, _, hγ, _⟩
  rcases (hasQualification_iff _ _ _ _).mp hqual with ⟨_, hγBar, _⟩
  refine ⟨rateConstH κ C B γ r rBar γBar ‖fH‖ ‖u‖,
    rateConstL2 κ C B D γ r rBar γBar ‖fH‖ ‖u‖,
    rateConstH_nonneg hC hB.le hγ.le hr0 hγBar.le (norm_nonneg _) (norm_nonneg _),
    rateConstL2_nonneg hC hB.le hγ.le hr0 hγBar.le (norm_nonneg _) (norm_nonneg _), ?_⟩
  intro Ω _ P _ n m hn hm X U hX_meas hU_meas hX_indep hX_law hU_indep hU_law hXU_indep
    V hV_meas hV_indep hV_law η hη₀ hη₁ lam hlam_lt hlam_cond
  have hE1_p := empRHS_concentration_half hℓ_meas hC hℓ_bound hn hV_meas hV_indep hV_law hη₀ hη₁
  have hE1_m : MeasurableSet
      {ω | ‖empRHS ℓ (fun i ↦ V i ω) - popRHS ℓ μV‖ ≤
        (6 * C / Real.sqrt n) * Real.log (4 / η)} :=
    measurableSet_empRHS_event hℓ_meas hV_meas (popRHS ℓ μV) _
  obtain ⟨E2, hE2_m, hE2_p, hE2_bd⟩ := exists_measurable_cov_event_S2 hκ.le hbound hker hmeas
    hn hm hX_meas hU_meas hX_indep hX_law hU_indep hU_law hXU_indep hη₀ hη₁
  refine (measureReal_inter_ge_one_sub hE1_m hE2_m hE1_p hE2_p).trans (measureReal_mono ?_)
  rintro ω ⟨h1, h2⟩
  have hdet := grs_convergence_rate_deterministic_of_isMinOn hκ hC hbound hmeas fStarL2 Op hA3 ℓ
    hℓ_meas.aestronglyMeasurable hℓ_bound hT2 hmin hr0 hu hreg hqual hn hm
    (productGridSample (fun i ↦ X i ω) (fun j ↦ U j ω)) (fun i ↦ V i ω) hη₀ hη₁
    hlam_lt hlam_cond h1 (hE2_bd ω h2)
  exact ⟨fun hr_bar hbd ↦ (hdet hbd).1 hr_bar, fun hr_L2 hbd ↦ (hdet hbd).2 hr_L2⟩

private lemma lam_lt_sq_of_one_le_kappa {κ r η lam : ℝ} (hκ : 1 ≤ κ) (hr : 0 < r)
    (hlam_pos : 0 < lam) (hη₀ : 0 < η) (hη₁ : η < 1)
    (hlam_cond : 6 * κ ^ 2 * Real.log (4 / η) < lam ^ (-r)) :
    lam < κ ^ 2 := by
  have hlog : 1 < Real.log (4 / η) := one_lt_log_four_div hη₀ hη₁
  have hκ2 : 1 ≤ κ ^ 2 := one_le_pow₀ hκ
  have hgt1 : 1 < lam ^ (-r) := by nlinarith
  have hlam_lt1 : lam < 1 := by
    by_contra hge
    push Not at hge
    rw [Real.rpow_neg hlam_pos.le] at hgt1
    have hinv : (lam ^ r)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_rpow hge hr.le)
    linarith
  exact hlam_lt1.trans_le hκ2

/-- **Theorem 2.4 (`S1`) under `1 ≤ κ`**: derives `lam < κ ^ 2` automatically from
`6 * κ ^ 2 * log (4 / η) < lam ^ (-r)`. -/
theorem grs_convergence_rates_S1_of_one_le_kappa {𝒱 𝒵 H : Type*} [MeasurableSpace 𝒱]
    {μV : Measure 𝒱} [IsProbabilityMeasure μV] [MeasurableSpace 𝒵] {μZ : Measure 𝒵}
    [IsProbabilityMeasure μZ] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H 𝒵 ℝ] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {κ C : ℝ} (hκ : 1 ≤ κ) (hC : 0 ≤ C)
    (hbound : ∀ z : 𝒵, RKHS.scalarKernel H z z ≤ κ ^ 2)
    (hker : Measurable (RKHS.scalarKerVec H))
    (hmeas : ∀ f : H, AEStronglyMeasurable (fun z : 𝒵 ↦ f z) μZ)
    (fStarL2 : Lp ℝ 2 μZ) (Op : Lp ℝ 2 μZ →ₗ[ℝ] Lp ℝ 1 μV)
    (hA3 : ∀ g : Lp ℝ 2 μZ, ⟪g, fStarL2⟫_ℝ = ∫ v, Op g v ∂μV)
    (ℓ : 𝒱 → H) (hℓ_meas : Measurable ℓ) (hℓ_bound : ∀ v : 𝒱, ‖ℓ v‖ ≤ C)
    (hT2 : ∀ z : 𝒵, (fun v ↦ ℓ v z) =ᵐ[μV] Op
      (RKHS.inclusionL2 H μZ (zero_lt_one.trans_le hκ).le hbound hmeas (RKHS.scalarKerVec H z)))
    {fH : H} (hmin : ∀ f : H,
      discrepancyZ (RKHS.inclusionL2 H μZ (zero_lt_one.trans_le hκ).le hbound hmeas) fStarL2 fH ≤
        discrepancyZ (RKHS.inclusionL2 H μZ (zero_lt_one.trans_le hκ).le hbound hmeas) fStarL2 f)
    {r : ℝ} (hsrc : HasHolderSourceCond
      (RKHS.integralOpH H μZ (zero_lt_one.trans_le hκ).le hbound hmeas) r fH)
    {g : ℝ → ℝ → ℝ} {B D γ rBar γBar : ℝ}
    (hreg : IsRegulariser κ g B D γ) (hqual : HasQualification κ g rBar γBar) :
    ∃ C1 C2 : ℝ, 0 ≤ C1 ∧ 0 ≤ C2 ∧
      ∀ {Ω : Type uΩ} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {n m : ℕ}, 0 < n → 0 < m →
        ∀ {Z : Fin m → Ω → 𝒵}, (∀ j, Measurable (Z j)) → iIndepFun Z P →
          (∀ j, P.map (Z j) = μZ) →
        ∀ {V : Fin n → Ω → 𝒱}, (∀ i, Measurable (V i)) → iIndepFun V P →
          (∀ i, P.map (V i) = μV) →
        ∀ {η : ℝ}, 0 < η → η < 1 →
        let lam : ℝ := ((n : ℝ) ^ (-(1 / 2 : ℝ)) + (m : ℝ) ^ (-(1 / 2 : ℝ))) ^ (1 / (r + 1))
        6 * κ ^ 2 * Real.log (4 / η) < lam ^ (-r) →
        1 - η ≤ P.real {ω |
          (r ≤ rBar →
            ∀ hbd, ‖grsEstimator H g lam ℓ (fun j ↦ Z j ω) (fun i ↦ V i ω) hbd - fH‖ ≤
              C1 * (1 / Real.sqrt n + 1 / Real.sqrt m) ^ (r / (r + 1)) * Real.log (4 / η)) ∧
          (r ≤ rBar - 1 / 2 →
            ∀ hbd, ‖RKHS.inclusionL2 H μZ (zero_lt_one.trans_le hκ).le hbound hmeas
                (grsEstimator H g lam ℓ (fun j ↦ Z j ω) (fun i ↦ V i ω) hbd - fH)‖ ≤
              C2 * (1 / Real.sqrt n + 1 / Real.sqrt m) ^ ((2 * r + 1) / (2 * r + 2)) *
                Real.log (4 / η))} := by
  have hr0 : 0 < r := ((hasHolderSourceCond_iff _ _ _).mp hsrc).1
  obtain ⟨C1, C2, hC1, hC2, hmain⟩ := grs_convergence_rates_S1 (zero_lt_one.trans_le hκ) hC
    hbound hker hmeas fStarL2 Op hA3 ℓ hℓ_meas hℓ_bound hT2 hmin hsrc hreg hqual
  refine ⟨C1, C2, hC1, hC2, ?_⟩
  intro Ω _ P _ n m hn hm Z hZ_meas hZ_indep hZ_law V hV_meas hV_indep hV_law η hη₀ hη₁
    lam hlam_cond
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos (add_pos
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) _)) _
  exact hmain hn hm hZ_meas hZ_indep hZ_law hV_meas hV_indep hV_law hη₀ hη₁
    (lam_lt_sq_of_one_le_kappa hκ hr0 hlam_pos hη₀ hη₁ hlam_cond) hlam_cond

/-- **Theorem 2.4 (`S2`) under `1 ≤ κ`**: derives `lam < κ ^ 2` automatically from
`6 * κ ^ 2 * log (4 / η) < lam ^ (-r)`. -/
theorem grs_convergence_rates_S2_of_one_le_kappa {𝒱 𝒳 𝒰 H : Type*} [MeasurableSpace 𝒱]
    {μV : Measure 𝒱} [IsProbabilityMeasure μV] [MeasurableSpace 𝒳] {μX : Measure 𝒳}
    [IsProbabilityMeasure μX] [MeasurableSpace 𝒰] {μU : Measure 𝒰} [IsProbabilityMeasure μU]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (𝒳 × 𝒰) ℝ]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {κ C : ℝ} (hκ : 1 ≤ κ) (hC : 0 ≤ C)
    (hbound : ∀ z : 𝒳 × 𝒰, RKHS.scalarKernel H z z ≤ κ ^ 2)
    (hker : Measurable (RKHS.scalarKerVec H))
    (hmeas : ∀ f : H, AEStronglyMeasurable (fun z : 𝒳 × 𝒰 ↦ f z) (μX.prod μU))
    (fStarL2 : Lp ℝ 2 (μX.prod μU)) (Op : Lp ℝ 2 (μX.prod μU) →ₗ[ℝ] Lp ℝ 1 μV)
    (hA3 : ∀ g : Lp ℝ 2 (μX.prod μU), ⟪g, fStarL2⟫_ℝ = ∫ v, Op g v ∂μV)
    (ℓ : 𝒱 → H) (hℓ_meas : Measurable ℓ) (hℓ_bound : ∀ v : 𝒱, ‖ℓ v‖ ≤ C)
    (hT2 : ∀ z : 𝒳 × 𝒰, (fun v ↦ ℓ v z) =ᵐ[μV]
      Op (RKHS.inclusionL2 H (μX.prod μU) (zero_lt_one.trans_le hκ).le hbound hmeas
        (RKHS.scalarKerVec H z)))
    {fH : H} (hmin : ∀ f : H,
      discrepancyZ (RKHS.inclusionL2 H (μX.prod μU) (zero_lt_one.trans_le hκ).le hbound hmeas)
          fStarL2 fH ≤
        discrepancyZ (RKHS.inclusionL2 H (μX.prod μU) (zero_lt_one.trans_le hκ).le hbound hmeas)
          fStarL2 f)
    {r : ℝ} (hsrc : HasHolderSourceCond
      (RKHS.integralOpH H (μX.prod μU) (zero_lt_one.trans_le hκ).le hbound hmeas) r fH)
    {g : ℝ → ℝ → ℝ} {B D γ rBar γBar : ℝ}
    (hreg : IsRegulariser κ g B D γ) (hqual : HasQualification κ g rBar γBar) :
    ∃ C1 C2 : ℝ, 0 ≤ C1 ∧ 0 ≤ C2 ∧
      ∀ {Ω : Type uΩ} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {n m : ℕ}, 0 < n → 0 < m →
        ∀ {X : Fin n → Ω → 𝒳} {U : Fin m → Ω → 𝒰}, (∀ i, Measurable (X i)) →
          (∀ j, Measurable (U j)) → iIndepFun X P → (∀ i, P.map (X i) = μX) →
          iIndepFun U P → (∀ j, P.map (U j) = μU) →
          IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ U j ω) P →
        ∀ {V : Fin n → Ω → 𝒱}, (∀ i, Measurable (V i)) → iIndepFun V P →
          (∀ i, P.map (V i) = μV) →
        ∀ {η : ℝ}, 0 < η → η < 1 →
        let lam : ℝ := ((n : ℝ) ^ (-(1 / 2 : ℝ)) + (m : ℝ) ^ (-(1 / 2 : ℝ))) ^ (1 / (r + 1))
        6 * κ ^ 2 * Real.log (4 / η) < lam ^ (-r) →
        1 - η ≤ P.real {ω |
          (r ≤ rBar →
            ∀ hbd, ‖grsEstimator H g lam ℓ
                (productGridSample (fun i ↦ X i ω) (fun j ↦ U j ω))
                (fun i ↦ V i ω) hbd - fH‖ ≤
              C1 * (1 / Real.sqrt n + 1 / Real.sqrt m) ^ (r / (r + 1)) * Real.log (4 / η)) ∧
          (r ≤ rBar - 1 / 2 →
            ∀ hbd, ‖RKHS.inclusionL2 H (μX.prod μU) (zero_lt_one.trans_le hκ).le hbound hmeas
                (grsEstimator H g lam ℓ
                  (productGridSample (fun i ↦ X i ω) (fun j ↦ U j ω))
                  (fun i ↦ V i ω) hbd - fH)‖ ≤
              C2 * (1 / Real.sqrt n + 1 / Real.sqrt m) ^ ((2 * r + 1) / (2 * r + 2)) *
                Real.log (4 / η))} := by
  have hr0 : 0 < r := ((hasHolderSourceCond_iff _ _ _).mp hsrc).1
  obtain ⟨C1, C2, hC1, hC2, hmain⟩ := grs_convergence_rates_S2 (zero_lt_one.trans_le hκ) hC
    hbound hker hmeas fStarL2 Op hA3 ℓ hℓ_meas hℓ_bound hT2 hmin hsrc hreg hqual
  refine ⟨C1, C2, hC1, hC2, ?_⟩
  intro Ω _ P _ n m hn hm X U hX_meas hU_meas hX_indep hX_law hU_indep hU_law hXU_indep
    V hV_meas hV_indep hV_law η hη₀ hη₁ lam hlam_cond
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos (add_pos
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) _)) _
  exact hmain hn hm hX_meas hU_meas hX_indep hX_law hU_indep hU_law hXU_indep hV_meas hV_indep
    hV_law hη₀ hη₁ (lam_lt_sq_of_one_le_kappa hκ hr0 hlam_pos hη₀ hη₁ hlam_cond) hlam_cond

end Theorem24

/-! ### 3. Equal-Sample Rates (Section 2.3, Remark 2.5) -/

section Remark25

private lemma equal_sample_rate_simpl {n : ℕ} (hn : 0 < n) (p : ℝ) :
    (1 / Real.sqrt n + 1 / Real.sqrt n) ^ p = 2 ^ p * (n : ℝ) ^ (-p / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : 1 / Real.sqrt n + 1 / Real.sqrt n = 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← inv_sqrt_eq_rpow_neg_half hn]; ring
  rw [h1, Real.mul_rpow zero_le_two (Real.rpow_nonneg hn_pos.le _), ← Real.rpow_mul hn_pos.le]
  congr 2; ring

private lemma equal_sample_rate_simpl_H {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) :
    (1 / Real.sqrt n + 1 / Real.sqrt n) ^ (r / (r + 1)) =
      2 ^ (r / (r + 1)) * (n : ℝ) ^ (-r / (2 * r + 2)) := by
  rw [equal_sample_rate_simpl hn]; congr 2; field_simp

private lemma equal_sample_rate_simpl_L2 {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) :
    (1 / Real.sqrt n + 1 / Real.sqrt n) ^ ((2 * r + 1) / (2 * r + 2)) =
      2 ^ ((2 * r + 1) / (2 * r + 2)) * (n : ℝ) ^ (-(2 * r + 1) / (4 * r + 4)) := by
  rw [equal_sample_rate_simpl hn]; congr 2; field_simp; norm_num

/-- **Remark 2.5 (`m = n`), Setting `(S1)`**: setting `m = n` in Theorem 2.4 yields rates
`n ^ (-r / (2 * r + 2))` in `H` and `n ^ (-(2 * r + 1) / (4 * r + 4))` in `L²(μZ)`. -/
theorem remark_equal_sample_rates_S1 {𝒱 𝒵 H : Type*} [MeasurableSpace 𝒱] {μV : Measure 𝒱}
    [IsProbabilityMeasure μV] [MeasurableSpace 𝒵] {μZ : Measure 𝒵} [IsProbabilityMeasure μZ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H 𝒵 ℝ]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {κ C : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C)
    (hbound : ∀ z : 𝒵, RKHS.scalarKernel H z z ≤ κ ^ 2)
    (hker : Measurable (RKHS.scalarKerVec H))
    (hmeas : ∀ f : H, AEStronglyMeasurable (fun z : 𝒵 ↦ f z) μZ)
    (fStarL2 : Lp ℝ 2 μZ) (Op : Lp ℝ 2 μZ →ₗ[ℝ] Lp ℝ 1 μV)
    (hA3 : ∀ g : Lp ℝ 2 μZ, ⟪g, fStarL2⟫_ℝ = ∫ v, Op g v ∂μV)
    (ℓ : 𝒱 → H) (hℓ_meas : Measurable ℓ) (hℓ_bound : ∀ v : 𝒱, ‖ℓ v‖ ≤ C)
    (hT2 : ∀ z : 𝒵, (fun v ↦ ℓ v z) =ᵐ[μV]
      Op (RKHS.inclusionL2 H μZ hκ.le hbound hmeas (RKHS.scalarKerVec H z)))
    {fH : H} (hmin : ∀ f : H,
      discrepancyZ (RKHS.inclusionL2 H μZ hκ.le hbound hmeas) fStarL2 fH ≤
        discrepancyZ (RKHS.inclusionL2 H μZ hκ.le hbound hmeas) fStarL2 f)
    {r : ℝ} (hsrc : HasHolderSourceCond (RKHS.integralOpH H μZ hκ.le hbound hmeas) r fH)
    {g : ℝ → ℝ → ℝ} {B D γ rBar γBar : ℝ}
    (hreg : IsRegulariser κ g B D γ) (hqual : HasQualification κ g rBar γBar) :
    ∃ C1 C2 : ℝ, 0 ≤ C1 ∧ 0 ≤ C2 ∧
      ∀ {Ω : Type uΩ} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {n : ℕ}, 0 < n →
        ∀ {Z : Fin n → Ω → 𝒵}, (∀ j, Measurable (Z j)) → iIndepFun Z P →
          (∀ j, P.map (Z j) = μZ) →
        ∀ {V : Fin n → Ω → 𝒱}, (∀ i, Measurable (V i)) → iIndepFun V P →
          (∀ i, P.map (V i) = μV) →
        ∀ {η : ℝ}, 0 < η → η < 1 →
        let lam : ℝ := ((n : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ))) ^ (1 / (r + 1))
        lam < κ ^ 2 →
        6 * κ ^ 2 * Real.log (4 / η) < lam ^ (-r) →
        1 - η ≤ P.real {ω |
          (r ≤ rBar →
            ∀ hbd, ‖grsEstimator H g lam ℓ (fun j ↦ Z j ω) (fun i ↦ V i ω) hbd - fH‖ ≤
              C1 * (2 ^ (r / (r + 1)) * (n : ℝ) ^ (-r / (2 * r + 2))) * Real.log (4 / η)) ∧
          (r ≤ rBar - 1 / 2 →
            ∀ hbd, ‖RKHS.inclusionL2 H μZ hκ.le hbound hmeas
                (grsEstimator H g lam ℓ (fun j ↦ Z j ω) (fun i ↦ V i ω) hbd - fH)‖ ≤
              C2 * (2 ^ ((2 * r + 1) / (2 * r + 2)) * (n : ℝ) ^ (-(2 * r + 1) / (4 * r + 4))) *
                Real.log (4 / η))} := by
  have hr0 : 0 < r := ((hasHolderSourceCond_iff _ _ _).mp hsrc).1
  obtain ⟨C1, C2, hC1, hC2, hmain⟩ := grs_convergence_rates_S1 hκ hC hbound hker hmeas fStarL2
    Op hA3 ℓ hℓ_meas hℓ_bound hT2 hmin hsrc hreg hqual
  refine ⟨C1, C2, hC1, hC2, ?_⟩
  intro Ω _ P _ n hn Z hZ_meas hZ_indep hZ_law V hV_meas hV_indep hV_law η hη₀ hη₁
    lam hlam_lt hlam_cond
  simpa only [equal_sample_rate_simpl_H hn hr0, equal_sample_rate_simpl_L2 hn hr0] using
    hmain hn hn hZ_meas hZ_indep hZ_law hV_meas hV_indep hV_law hη₀ hη₁ hlam_lt hlam_cond

/-- **Remark 2.5 (`m = n`), Setting `(S2)`**: setting `m = n` (`n_u = n`) in Theorem 2.4 yields
rates `n ^ (-r / (2 * r + 2))` in `H` and `n ^ (-(2 * r + 1) / (4 * r + 4))` in `L²(μX × μU)`.
-/
theorem remark_equal_sample_rates_S2 {𝒱 𝒳 𝒰 H : Type*} [MeasurableSpace 𝒱] {μV : Measure 𝒱}
    [IsProbabilityMeasure μV] [MeasurableSpace 𝒳] {μX : Measure 𝒳} [IsProbabilityMeasure μX]
    [MeasurableSpace 𝒰] {μU : Measure 𝒰} [IsProbabilityMeasure μU]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (𝒳 × 𝒰) ℝ]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {κ C : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C)
    (hbound : ∀ z : 𝒳 × 𝒰, RKHS.scalarKernel H z z ≤ κ ^ 2)
    (hker : Measurable (RKHS.scalarKerVec H))
    (hmeas : ∀ f : H, AEStronglyMeasurable (fun z : 𝒳 × 𝒰 ↦ f z) (μX.prod μU))
    (fStarL2 : Lp ℝ 2 (μX.prod μU)) (Op : Lp ℝ 2 (μX.prod μU) →ₗ[ℝ] Lp ℝ 1 μV)
    (hA3 : ∀ g : Lp ℝ 2 (μX.prod μU), ⟪g, fStarL2⟫_ℝ = ∫ v, Op g v ∂μV)
    (ℓ : 𝒱 → H) (hℓ_meas : Measurable ℓ) (hℓ_bound : ∀ v : 𝒱, ‖ℓ v‖ ≤ C)
    (hT2 : ∀ z : 𝒳 × 𝒰, (fun v ↦ ℓ v z) =ᵐ[μV]
      Op (RKHS.inclusionL2 H (μX.prod μU) hκ.le hbound hmeas (RKHS.scalarKerVec H z)))
    {fH : H} (hmin : ∀ f : H,
      discrepancyZ (RKHS.inclusionL2 H (μX.prod μU) hκ.le hbound hmeas) fStarL2 fH ≤
        discrepancyZ (RKHS.inclusionL2 H (μX.prod μU) hκ.le hbound hmeas) fStarL2 f)
    {r : ℝ} (hsrc : HasHolderSourceCond (RKHS.integralOpH H (μX.prod μU) hκ.le hbound hmeas) r fH)
    {g : ℝ → ℝ → ℝ} {B D γ rBar γBar : ℝ}
    (hreg : IsRegulariser κ g B D γ) (hqual : HasQualification κ g rBar γBar) :
    ∃ C1 C2 : ℝ, 0 ≤ C1 ∧ 0 ≤ C2 ∧
      ∀ {Ω : Type uΩ} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {n : ℕ}, 0 < n →
        ∀ {X : Fin n → Ω → 𝒳} {U : Fin n → Ω → 𝒰}, (∀ i, Measurable (X i)) →
          (∀ j, Measurable (U j)) → iIndepFun X P → (∀ i, P.map (X i) = μX) →
          iIndepFun U P → (∀ j, P.map (U j) = μU) →
          IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ U j ω) P →
        ∀ {V : Fin n → Ω → 𝒱}, (∀ i, Measurable (V i)) → iIndepFun V P →
          (∀ i, P.map (V i) = μV) →
        ∀ {η : ℝ}, 0 < η → η < 1 →
        let lam : ℝ := ((n : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ))) ^ (1 / (r + 1))
        lam < κ ^ 2 → 6 * κ ^ 2 * Real.log (4 / η) < lam ^ (-r) →
        1 - η ≤ P.real {ω |
          (r ≤ rBar → ∀ hbd,
            ‖grsEstimator H g lam ℓ (productGridSample (fun i ↦ X i ω) (fun j ↦ U j ω))
              (fun i ↦ V i ω) hbd - fH‖ ≤
              C1 * (2 ^ (r / (r + 1)) * (n : ℝ) ^ (-r / (2 * r + 2))) * Real.log (4 / η)) ∧
          (r ≤ rBar - 1 / 2 → ∀ hbd,
            ‖RKHS.inclusionL2 H (μX.prod μU) hκ.le hbound hmeas
              (grsEstimator H g lam ℓ (productGridSample (fun i ↦ X i ω) (fun j ↦ U j ω))
                (fun i ↦ V i ω) hbd - fH)‖ ≤
              C2 * (2 ^ ((2 * r + 1) / (2 * r + 2)) * (n : ℝ) ^ (-(2 * r + 1) / (4 * r + 4))) *
                Real.log (4 / η))} := by
  have hr0 : 0 < r := ((hasHolderSourceCond_iff _ _ _).mp hsrc).1
  obtain ⟨C1, C2, hC1, hC2, hmain⟩ := grs_convergence_rates_S2 hκ hC hbound hker hmeas fStarL2
    Op hA3 ℓ hℓ_meas hℓ_bound hT2 hmin hsrc hreg hqual
  refine ⟨C1, C2, hC1, hC2, ?_⟩
  intro Ω _ P _ n hn X U hX_meas hU_meas hX_indep hX_law hU_indep hU_law hXU_indep
    V hV_meas hV_indep hV_law η hη₀ hη₁ lam hlam_lt hlam_cond
  simpa only [equal_sample_rate_simpl_H hn hr0, equal_sample_rate_simpl_L2 hn hr0] using
    hmain hn hn hX_meas hU_meas hX_indep hX_law hU_indep hU_law hXU_indep hV_meas hV_indep hV_law
      hη₀ hη₁ hlam_lt hlam_cond

end Remark25

/-! ### 4. Infinite-Dimensional Joint Non-Vacuity Witness -/

section Witness

private lemma kronecker_psd :
    Matrix.PosSemidef (fun i j : ℕ ↦ if i = j then (1 : ℝ) else 0) := by
  change Matrix.PosSemidef (Matrix.of (fun i j : ℕ ↦ if i = j then (1 : ℝ) else 0))
  rw [show Matrix.of (fun i j : ℕ ↦ if i = j then (1 : ℝ) else 0) = (1 : Matrix ℕ ℕ ℝ) from by
    ext i j; simp [Matrix.one_apply]]
  exact Matrix.PosSemidef.one

private lemma kronecker_separableSpace :
    let K : ℕ → ℕ → ℝ := fun i j ↦ if i = j then 1 else 0
    let : Fact (TauCeti.positiveDefiniteKernelOperator K).PosSemidef :=
      ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator kronecker_psd⟩
    TopologicalSpace.SeparableSpace
      (RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator K)) := by
  intro K _
  let H := RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator K)
  have hker (i j : ℕ) : RKHS.scalarKernel H i j = if i = j then (1 : ℝ) else 0 := by
    rw [RKHS.scalarKernel_def, RKHS.OfKernel.kernel_ofKernel,
      TauCeti.positiveDefiniteKernelOperator_apply]
    simp [K]
  let e : ℕ → H := RKHS.scalarKerVec H
  have he_norm (n : ℕ) : ‖e n‖ = 1 := by simp [e, RKHS.norm_scalarKerVec, hker]
  let S : Set H := Set.range fun p : (k : ℕ) × (Fin k → ℚ) ↦ ∑ i : Fin p.1, (p.2 i : ℝ) • e i.1
  have hspan_sub : (Submodule.span ℝ (Set.range e) : Set H) ⊆ closure S := by
    intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
    set k : ℕ := c.support.sup id + 1
    have hk_pos : 0 < k := Nat.succ_pos _
    have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk_pos
    have hk_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    set δ : ℝ := ε / (2 * (k : ℝ))
    have hδ : 0 < δ := by positivity
    have hq : ∀ i : Fin k, ∃ q : ℚ, |c i.1 - (q : ℝ)| < δ := fun i ↦ by
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show c i.1 - δ < c i.1 + δ by linarith)
      exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    choose q hq_bd using hq
    let y : H := ∑ i : Fin k, (q i : ℝ) • e i.1
    have hx_eq : x = ∑ i : Fin k, c i.1 • e i.1 := by
      rw [← hc, Finsupp.sum]
      rw [Finset.sum_subset (Finset.subset_range.mpr fun i hi ↦
            Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
          (fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp hi]),
        ← Fin.sum_univ_eq_sum_range (fun i ↦ c i • e i) k]
    have hdist : dist x y < ε := by
      rw [dist_eq_norm, hx_eq, ← Finset.sum_sub_distrib]
      calc ‖∑ i : Fin k, (c i.1 • e i.1 - (q i : ℝ) • e i.1)‖
          ≤ ∑ i : Fin k, ‖c i.1 • e i.1 - (q i : ℝ) • e i.1‖ := norm_sum_le Finset.univ _
        _ = ∑ i : Fin k, |c i.1 - (q i : ℝ)| := Finset.sum_congr rfl fun i _ ↦ by
            rw [← sub_smul, norm_smul, Real.norm_eq_abs, he_norm i.1, mul_one]
        _ < ∑ _i : Fin k, δ :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hq_bd i
        _ = ε / 2 := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; dsimp only [δ]
            field_simp [hk_real.ne']
        _ < ε := by linarith
    exact ⟨y, ⟨⟨k, q⟩, rfl⟩, hdist⟩
  have hdense_span : Submodule.topologicalClosure (Submodule.span ℝ (Set.range e)) = ⊤ := by
    have hle : Submodule.span ℝ {x : H | ∃ (i : ℕ) (v : ℝ), RKHS.kerFun H i v = x} ≤
        Submodule.span ℝ (Set.range e) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, v, rfl⟩
      rw [RKHS.kerFun_apply_eq_smul_scalarKerVec]
      exact Submodule.smul_mem _ v (Submodule.subset_span ⟨i, rfl⟩)
    exact top_le_iff.mp (RKHS.kerFun_dense H ▸ Submodule.topologicalClosure_mono hle)
  refine ⟨⟨S, Set.countable_range _, dense_iff_closure_eq.mpr (Set.eq_univ_of_univ_subset ?_)⟩⟩
  have h1 :
      (Submodule.topologicalClosure (Submodule.span ℝ (Set.range e)) : Set H) = Set.univ := by
    rw [hdense_span]; rfl
  rw [← h1, Submodule.topologicalClosure_coe]
  exact closure_minimal hspan_sub isClosed_closure

/-- **Infinite-dimensional joint non-vacuity witness**: on the infinite-dimensional separable
Borel Kronecker-delta RKHS `H` over `ℕ` (`κ = 1`) with geometric probability measure `μZ`,
Tikhonov regulariser (`B = D = γ = rBar = γBar = 1`), `fH = e₀ ≠ 0`, source exponent `r = 1 / 2`,
and `n = m = 2 ^ 38`, `η = 1 / 2`, all hypotheses of Theorem 2.4 (`grs_convergence_rates_S1`) hold
simultaneously and yield nontrivial `≥ 1 / 2` convergence rates in both `H` and `L²(μZ)`. -/
theorem exists_infiniteDim_asymptotics_witness :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H ℕ ℝ) (_ : MeasurableSpace H) (_ : BorelSpace H)
      (_ : SecondCountableTopology H) (μZ : Measure ℕ) (_ : IsProbabilityMeasure μZ)
      (hbound : ∀ z : ℕ, RKHS.scalarKernel H z z ≤ (1 : ℝ) ^ 2)
      (hmeas : ∀ f : H, AEStronglyMeasurable (fun z : ℕ ↦ f z) μZ)
      (fStarL2 : Lp ℝ 2 μZ) (Op : Lp ℝ 2 μZ →ₗ[ℝ] Lp ℝ 1 μZ) (ℓ : ℕ → H) (fH : H)
      (C1 C2 : ℝ),
      ¬ FiniteDimensional ℝ H ∧
      fH ≠ 0 ∧
      RKHS.integralOpH H μZ zero_le_one hbound hmeas ≠ 0 ∧
      0 ≤ C1 ∧ 0 ≤ C2 ∧
      let n : ℕ := 2 ^ 38
      let η : ℝ := 1 / 2
      let lam : ℝ :=
        ((n : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ))) ^ (1 / ((1 / 2 : ℝ) + 1))
      let Ω := Fin n → ℕ
      let P : Measure Ω := Measure.pi (fun _ : Fin n ↦ μZ)
      (∀ g : Lp ℝ 2 μZ, ⟪g, fStarL2⟫_ℝ = ∫ v, Op g v ∂μZ) ∧
      Measurable ℓ ∧ (∀ v : ℕ, ‖ℓ v‖ ≤ (1 : ℝ)) ∧
      (∀ z : ℕ, (fun v ↦ ℓ v z) =ᵐ[μZ]
        Op (RKHS.inclusionL2 H μZ zero_le_one hbound hmeas (RKHS.scalarKerVec H z))) ∧
      (∀ f : H, discrepancyZ (RKHS.inclusionL2 H μZ zero_le_one hbound hmeas) fStarL2 fH ≤
        discrepancyZ (RKHS.inclusionL2 H μZ zero_le_one hbound hmeas) fStarL2 f) ∧
      HasHolderSourceCond (RKHS.integralOpH H μZ zero_le_one hbound hmeas) (1 / 2) fH ∧
      IsRegulariser 1 tikhonovFilter 1 1 1 ∧
      HasQualification 1 tikhonovFilter 1 1 ∧
      6 * (1 : ℝ) ^ 2 * Real.log (4 / η) < lam ^ (-(1 / 2 : ℝ)) ∧
      1 - η ≤ P.real {ω : Ω |
        (∀ hbd, ‖grsEstimator H tikhonovFilter lam ℓ (fun j ↦ ω j) (fun i ↦ ω i) hbd - fH‖ ≤
          C1 * (1 / Real.sqrt n + 1 / Real.sqrt n) ^ ((1 / 2 : ℝ) / ((1 / 2 : ℝ) + 1)) *
            Real.log (4 / η)) ∧
        (∀ hbd, ‖RKHS.inclusionL2 H μZ zero_le_one hbound hmeas
            (grsEstimator H tikhonovFilter lam ℓ (fun j ↦ ω j) (fun i ↦ ω i) hbd - fH)‖ ≤
          C2 * (1 / Real.sqrt n + 1 / Real.sqrt n) ^
              ((2 * (1 / 2 : ℝ) + 1) / (2 * (1 / 2 : ℝ) + 2)) *
            Real.log (4 / η))} := by
  let K : ℕ → ℕ → ℝ := fun i j ↦ if i = j then 1 else 0
  let : Fact (TauCeti.positiveDefiniteKernelOperator K).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator kronecker_psd⟩
  let H := RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator K)
  have hsep : TopologicalSpace.SeparableSpace H := kronecker_separableSpace
  let _ : MeasurableSpace H := borel H
  have hborel : BorelSpace H := ⟨rfl⟩
  have hsec : SecondCountableTopology H := inferInstance
  have hker_eq (i j : ℕ) : RKHS.scalarKernel H i j = if i = j then (1 : ℝ) else 0 := by
    rw [RKHS.scalarKernel_def, RKHS.OfKernel.kernel_ofKernel,
      TauCeti.positiveDefiniteKernelOperator_apply]
    simp [K]
  let e : ℕ → H := RKHS.scalarKerVec H
  have he_ortho : Orthonormal ℝ e := ⟨fun n ↦ by simp [e, RKHS.norm_scalarKerVec, hker_eq],
    fun i j hij ↦ by simp [e, hker_eq, Ne.symm hij]⟩
  have hnotfin : ¬ FiniteDimensional ℝ H := fun _ ↦ by
    have : Finite ℕ := he_ortho.linearIndependent.finite; exact not_finite ℕ
  let μZ : Measure ℕ := Measure.sum fun n : ℕ ↦ ((2 : ℝ≥0∞) ^ (n + 1))⁻¹ • Measure.dirac n
  have hprob : IsProbabilityMeasure μZ := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    have hterm (n : ℕ) :
        (((2 : ℝ≥0∞) ^ (n + 1))⁻¹ • Measure.dirac n) Set.univ = (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by
      simp [ENNReal.inv_pow]
    simp_rw [hterm, ENNReal.tsum_geometric_add_one]
    have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
      rw [← ENNReal.inv_two_add_inv_two, ENNReal.add_sub_cancel_left (by norm_num)]
    rw [hsub]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)⟩
  have hbound : ∀ z : ℕ, RKHS.scalarKernel H z z ≤ (1 : ℝ) ^ 2 := fun z ↦ by simp [hker_eq z z]
  have hker_meas : Measurable (RKHS.scalarKerVec H) := measurable_of_countable _
  have hmeas : ∀ f : H, AEStronglyMeasurable (fun z : ℕ ↦ f z) μZ :=
    fun f ↦ (measurable_of_countable _).aestronglyMeasurable
  let I_k := RKHS.inclusionL2 H μZ zero_le_one hbound hmeas
  let L_H := RKHS.integralOpH H μZ zero_le_one hbound hmeas
  let fH : H := e 0
  have he0_norm : ‖fH‖ = 1 := he_ortho.1 0
  have hfH_ne : fH ≠ 0 := fun h0 ↦ by simp [h0] at he0_norm
  have hreal_sing (n : ℕ) : μZ.real {n} = ((2 : ℝ) ^ (n + 1))⁻¹ := by
    rw [Measure.real_def, Measure.sum_smul_dirac_singleton, ENNReal.toReal_inv,
      ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  have hL_e0 : L_H fH = (1 / 2 : ℝ) • fH := by
    refine ext_inner_right ℝ fun g ↦ ?_
    rw [RKHS.inner_integralOpH]
    have hfun : (fun m : ℕ ↦ fH m * g m) = Set.indicator {0} (fun _ ↦ g 0) := by
      ext m; by_cases hm : m = 0
      · subst hm; simp [fH, e, RKHS.scalarKerVec_apply, hker_eq]
      · simp [fH, e, RKHS.scalarKerVec_apply, hker_eq, hm]
    rw [hfun, integral_indicator_const (g 0) (measurableSet_singleton 0), hreal_sing,
      smul_eq_mul, real_inner_smul_left, RKHS.inner_scalarKerVec_left]
    norm_num
  have hL_ne : L_H ≠ 0 := fun h0 ↦ hfH_ne <| by
    have h := hL_e0; rw [h0, zero_apply] at h
    exact (smul_eq_zero.mp h.symm).resolve_left (by norm_num)
  let fStarL2 : Lp ℝ 2 μZ := I_k fH
  have hmin : ∀ f : H, discrepancyZ I_k fStarL2 fH ≤ discrepancyZ I_k fStarL2 f :=
    fun f ↦ by simp [discrepancyZ_apply, fStarL2]
  have hmem_Op (g : Lp ℝ 2 μZ) : MemLp (fun v : ℕ ↦ fH v * g v) 1 μZ := by
    have hg1 := memLp_one_iff_integrable.mp ((Lp.memLp g).mono_exponent one_le_two)
    refine memLp_one_iff_integrable.mpr (hg1.bdd_mul (c := (1 : ℝ)) (hmeas fH)
      (Filter.Eventually.of_forall fun v ↦ ?_))
    rw [Real.norm_eq_abs]
    exact (RKHS.abs_apply_le_of_scalarKernel_le zero_le_one hbound fH v).trans_eq
      (by rw [one_mul, he0_norm])
  let Op : Lp ℝ 2 μZ →ₗ[ℝ] Lp ℝ 1 μZ :=
    { toFun := fun g ↦ (hmem_Op g).toLp (fun v : ℕ ↦ fH v * g v)
      map_add' := fun g₁ g₂ ↦ Lp.ext <| by
        filter_upwards [(hmem_Op (g₁ + g₂)).coeFn_toLp, (hmem_Op g₁).coeFn_toLp,
          (hmem_Op g₂).coeFn_toLp, Lp.coeFn_add g₁ g₂,
          Lp.coeFn_add ((hmem_Op g₁).toLp (fun v ↦ fH v * g₁ v))
            ((hmem_Op g₂).toLp (fun v ↦ fH v * g₂ v))] with v hv h1 h2 hadd1 hadd2
        rw [hv, hadd2, Pi.add_apply, h1, h2, hadd1, Pi.add_apply, mul_add]
      map_smul' := fun c g ↦ Lp.ext <| by
        filter_upwards [(hmem_Op (c • g)).coeFn_toLp, (hmem_Op g).coeFn_toLp, Lp.coeFn_smul c g,
          Lp.coeFn_smul c ((hmem_Op g).toLp (fun v ↦ fH v * g v))] with v hv h1 hsm1 hsm2
        simp only [RingHom.id_apply]
        rw [hv, hsm2, Pi.smul_apply, smul_eq_mul, h1, hsm1, Pi.smul_apply, smul_eq_mul]; ring }
  have hOp_ae (g : Lp ℝ 2 μZ) : (Op g : ℕ → ℝ) =ᵐ[μZ] fun v ↦ fH v * g v :=
    (hmem_Op g).coeFn_toLp
  have hA3 : ∀ g : Lp ℝ 2 μZ, ⟪g, fStarL2⟫_ℝ = ∫ v, Op g v ∂μZ := fun g ↦ by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hOp_ae g, RKHS.inclusionL2_coeFn zero_le_one hbound hmeas fH]
      with v hv hf
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hv, hf]
  let ℓ : ℕ → H := fun v ↦ fH v • fH
  have hℓ_meas : Measurable ℓ := measurable_of_countable _
  have hℓ_bound : ∀ v : ℕ, ‖ℓ v‖ ≤ (1 : ℝ) := fun v ↦ by
    rw [norm_smul, Real.norm_eq_abs, he0_norm, mul_one]
    exact (RKHS.abs_apply_le_of_scalarKernel_le zero_le_one hbound fH v).trans_eq
      (by rw [one_mul, he0_norm])
  have hT2 : ∀ z : ℕ, (fun v ↦ ℓ v z) =ᵐ[μZ]
      Op (RKHS.inclusionL2 H μZ zero_le_one hbound hmeas (RKHS.scalarKerVec H z)) := fun z ↦ by
    filter_upwards [hOp_ae (I_k (e z)),
      RKHS.inclusionL2_coeFn zero_le_one hbound hmeas (e z)] with v hv hez
    change (fH v • fH) z = (Op (I_k (e z))) v
    rw [hv, hez, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul]
    simp only [fH, e, RKHS.scalarKerVec_apply, hker_eq]
    split_ifs <;> simp_all
  have hsrc : HasHolderSourceCond L_H (1 / 2) fH := by
    rw [hasHolderSourceCond_iff]
    refine ⟨by norm_num, Real.sqrt 2 • fH, ?_⟩
    have hL_nn : 0 ≤ L_H := RKHS.nonneg_integralOpH zero_le_one hbound hmeas
    have hL_c : IsCompactOperator L_H :=
      RKHS.isCompactOperator_integralOpH zero_le_one hbound hker_meas.aemeasurable hmeas
    have hrpow_eq := ContinuousLinearMap.compactFunCalc_rpow hL_c hL_nn (r := 1 / 2) (by norm_num)
    have hrpow_e0 : (L_H ^ (1 / 2 : ℝ)) fH = ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) • fH := by
      rw [← hrpow_eq]
      exact ContinuousLinearMap.compactFunCalc_apply_of_apply_eq_smul hL_c hL_nn.isSelfAdjoint
        _ _ hL_e0
    rw [map_smul, hrpow_e0, ← Real.sqrt_eq_rpow, smul_smul, ← Real.sqrt_mul (by norm_num),
      mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), Real.sqrt_one, one_smul]
  have hreg : IsRegulariser 1 tikhonovFilter 1 1 1 := isRegulariser_tikhonov 1
  have hqual : HasQualification 1 tikhonovFilter 1 1 :=
    hasQualification_tikhonov 1 zero_lt_one le_rfl
  obtain ⟨C1, C2, hC1, hC2, hmain⟩ :=
    grs_convergence_rates_S1_of_one_le_kappa (le_refl 1) zero_le_one hbound hker_meas hmeas
      fStarL2 Op hA3 ℓ hℓ_meas hℓ_bound hT2 hmin hsrc hreg hqual
  let n : ℕ := 2 ^ 38
  let η : ℝ := 1 / 2
  let lam : ℝ := ((n : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ))) ^ (1 / ((1 / 2 : ℝ) + 1))
  let Ω := Fin n → ℕ
  let P : Measure Ω := Measure.pi (fun _ : Fin n ↦ μZ)
  have hlam_val : lam = (2 : ℝ) ^ (-12 : ℤ) := by
    have hhalf : (n : ℝ) ^ (-(1 / 2 : ℝ)) = (2 : ℝ) ^ (-19 : ℤ) := by
      rw [show (n : ℝ) = (2 : ℝ) ^ (38 : ℤ) by dsimp only [n]; push_cast; norm_num,
        ← Real.rpow_intCast 2 38, ← Real.rpow_mul (by norm_num)]
      norm_num [← Real.rpow_intCast]
    dsimp only [lam]
    rw [show (n : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ)) = (2 : ℝ) ^ (-18 : ℤ) by
        rw [hhalf]; norm_num,
      ← Real.rpow_intCast 2 (-18), ← Real.rpow_mul (by norm_num)]
    norm_num [← Real.rpow_intCast]
  have hlam_cond : 6 * (1 : ℝ) ^ 2 * Real.log (4 / η) < lam ^ (-(1 / 2 : ℝ)) := by
    have hrhs : lam ^ (-(1 / 2 : ℝ)) = 64 := by
      rw [hlam_val, ← Real.rpow_intCast (2 : ℝ) (-12), ← Real.rpow_mul (by norm_num)]; norm_num
    have hlog2 : Real.log 2 < 1 :=
      (Real.log_lt_log (by norm_num) (by linarith [Real.exp_one_gt_d9])).trans_eq (Real.log_exp 1)
    have hlog8 : Real.log (4 / η) = 3 * Real.log 2 := by
      rw [show (4 / η : ℝ) = (2 : ℝ) ^ (3 : ℕ) by dsimp only [η]; norm_num, Real.log_pow]
      norm_num
    rw [hrhs, hlog8]; linarith
  have hconc := hmain (Ω := Ω) (P := P) (n := n) (m := n) (by positivity) (by positivity)
    (Z := fun j ω ↦ ω j) (fun j ↦ measurable_pi_apply j)
    (iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable))
    (fun j ↦ (measurePreserving_eval (fun _ : Fin n ↦ μZ) j).map_eq)
    (V := fun i ω ↦ ω i) (fun i ↦ measurable_pi_apply i)
    (iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable))
    (fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ μZ) i).map_eq)
    (η := η) (by norm_num) (by norm_num) hlam_cond
  refine ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, borel H, hborel, hsec,
    μZ, hprob, hbound, hmeas, fStarL2, Op, ℓ, fH, C1, C2,
    hnotfin, hfH_ne, hL_ne, hC1, hC2, hA3, hℓ_meas, hℓ_bound, hT2, hmin, hsrc, hreg, hqual,
    hlam_cond, ?_⟩
  exact hconc.trans (measureReal_mono fun ω ⟨h1, h2⟩ ↦ ⟨h1 (by norm_num), h2 (by norm_num)⟩)

end Witness

end Papers.arxiv_2605_09717
