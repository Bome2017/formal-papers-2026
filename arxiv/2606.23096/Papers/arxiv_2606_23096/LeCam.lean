module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raghav Bongole, Amirreza Zamani, Tobias J.
   Oechtering, Mikael Skoglund, "Minimax Quantile Lower Bounds for Interactive Statistical
   Decision Making with Privacy", arXiv:2606.23096 (v1), https://arxiv.org/abs/2606.23096.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Papers.arxiv_2606_23096.Defs
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# High-Probability Interactive Le Cam's Method in ISDM

This module formalizes Section IV.C of Raghav Bongole, Amirreza Zamani,
Tobias J. Oechtering, and Mikael Skoglund, *"Minimax Quantile Lower Bounds for Interactive
Statistical Decision Making with Privacy"* (`arXiv:2606.23096v1`):

1. **Normalized total variation and Bretagnolle–Huber inequality**:
   - Normalized total variation distance `tvNorm μ ν := tvDist μ ν / 2` (`\mathrm{TV}(\mu, \nu)` in
     `[0, 1]`).
   - Testing sum lower bound `one_sub_tvNorm_le_measureReal_add_compl` and normalized
     Bretagnolle–Huber inequality `tvNorm_le_sqrt_one_sub_exp_neg_klDiv`.
2. **High-probability interactive Le Cam converse**:
   - Logarithmic Le Cam KL threshold `lecamLogBound δ := \log(1 / (4 \delta (1 - \delta)))`
     (`\Lambda_\delta`).
   - High-probability interactive Le Cam under total variation (`hp_interactive_lecam_tv` and
     `hp_interactive_lecam_tv_iSup`), under KL divergence (`hp_interactive_lecam_kl`), and the
     bundled theorem `hp_interactive_lecam`.

## Main declarations

- `Papers.arxiv_2606_23096.tvNorm`: normalized total variation distance
  `\mathrm{TV}(\mu, \nu) \in [0, 1]`.
- `Papers.arxiv_2606_23096.one_sub_tvNorm_le_measureReal_add_compl`: binary testing sum bound
  `1 - tvNorm μ ν ≤ μ.real s + ν.real sᶜ`.
- `Papers.arxiv_2606_23096.tvNorm_le_sqrt_one_sub_exp_neg_klDiv`: Bretagnolle–Huber inequality
  for `tvNorm`.
- `Papers.arxiv_2606_23096.lecamLogBound`: logarithmic Le Cam KL threshold `\Lambda_\delta`.
- `Papers.arxiv_2606_23096.hp_interactive_lecam_tv`: high-probability interactive Le Cam method,
  margin total-variation form.
- `Papers.arxiv_2606_23096.hp_interactive_lecam_tv_iSup`: high-probability interactive Le Cam
  method, supremum total-variation form (`\label{thm:hp-lecam}`(a)).
- `Papers.arxiv_2606_23096.hp_interactive_lecam_kl`: high-probability interactive Le Cam method,
  KL form (`\label{thm:hp-lecam}`(b)).
- `Papers.arxiv_2606_23096.hp_interactive_lecam`: bundled high-probability interactive Le Cam
  theorem.

## Source correspondence

- `\label{thm:hp-lecam}` → `Papers.arxiv_2606_23096.hp_interactive_lecam`,
  `Papers.arxiv_2606_23096.hp_interactive_lecam_tv`,
  `Papers.arxiv_2606_23096.hp_interactive_lecam_tv_iSup`,
  `Papers.arxiv_2606_23096.hp_interactive_lecam_kl`,
  `Papers.arxiv_2606_23096.tvNorm`,
  `Papers.arxiv_2606_23096.tvNorm_le_sqrt_one_sub_exp_neg_klDiv`,
  `Papers.arxiv_2606_23096.lecamLogBound`

## Formalization Notes

None.
-/

public section

open InformationTheory MeasureTheory Real Set
open scoped ENNReal

namespace Papers.arxiv_2606_23096

variable {𝓜 𝓓 𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### Normalized total variation and Bretagnolle–Huber inequality -/

/-- The normalized total variation distance
`\mathrm{TV}(\mu, \nu) := \mathrm{tvDist}(\mu, \nu) / 2`,
taking values in `[0, 1]` for probability measures. -/
noncomputable def tvNorm (μ ν : Measure 𝒳) : ℝ :=
  tvDist μ ν / 2

theorem tvNorm_def (μ ν : Measure 𝒳) :
    tvNorm μ ν = tvDist μ ν / 2 := by
  rfl

/-- Normalized total variation distance is always nonnegative. -/
theorem tvNorm_nonneg (μ ν : Measure 𝒳) :
    0 ≤ tvNorm μ ν :=
  div_nonneg tvDist_nonneg zero_le_two

/-- Symmetry of normalized total variation distance. -/
theorem tvNorm_symm (μ ν : Measure 𝒳) :
    tvNorm μ ν = tvNorm ν μ := by
  rw [tvNorm_def, tvNorm_def, tvDist_comm]

@[simp, grind =]
theorem tvNorm_self (μ : Measure 𝒳) :
    tvNorm μ μ = 0 := by
  simp [tvNorm_def]

/-- For probability measures `μ` and `ν`, `tvNorm μ ν ≤ 1`. -/
theorem tvNorm_le_one (μ ν : Measure 𝒳) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvNorm μ ν ≤ 1 := by
  have hsq : tvDist μ ν ^ 2 ≤ 2 ^ 2 := by
    calc
      tvDist μ ν ^ 2 ≤ 4 * (1 - hellingerAffinity μ ν ^ 2) :=
        tvDist_sq_le_four_mul_one_sub_sq_hellingerAffinity μ ν
      _ ≤ 2 ^ 2 := by nlinarith [sq_nonneg (hellingerAffinity μ ν)]
  have hle : tvDist μ ν ≤ 2 := le_of_sq_le_sq hsq zero_le_two
  rw [tvNorm_def]
  linarith

/-- Testing sum lower bound in terms of `tvNorm`: for probability measures `μ` and `ν` and any
measurable event `s`, `1 - tvNorm μ ν ≤ μ.real s + ν.real sᶜ`. -/
theorem one_sub_tvNorm_le_measureReal_add_compl (μ ν : Measure 𝒳)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s : Set 𝒳} (hs : MeasurableSet s) :
    1 - tvNorm μ ν ≤ μ.real s + ν.real sᶜ := by
  have htv_event : μ sᶜ ≤ ν sᶜ + etvDist μ ν / 2 := by
    refine (etvDist_le_two_mul_iff (μ := μ) (ν := ν) (by simp)).mp ?_ sᶜ hs.compl
    rw [ENNReal.mul_div_cancel (by norm_num) (by simp)]
  have hdiv_ne : etvDist μ ν / 2 ≠ ∞ := ENNReal.div_ne_top (etvDist_ne_top μ ν) (by norm_num)
  have htv_real : μ.real sᶜ ≤ ν.real sᶜ + tvDist μ ν / 2 := by
    have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν sᶜ, hdiv_ne⟩) htv_event
    rwa [ENNReal.toReal_add (measure_ne_top ν sᶜ) hdiv_ne, ENNReal.toReal_div,
      ENNReal.toReal_ofNat] at hr
  rw [tvNorm_def]
  linarith [probReal_compl_eq_one_sub (μ := μ) hs]

/-- Bretagnolle–Huber inequality in the `[0, 1]`-normalized total variation convention:
for probability measures `μ` and `ν` with `klDiv μ ν ≠ ∞`,
`\mathrm{TV}(\mu, \nu) \le \sqrt{1 - \exp(-\mathrm{KL}(\mu \Vert \nu))}`. -/
theorem tvNorm_le_sqrt_one_sub_exp_neg_klDiv (μ ν : Measure 𝒳)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hfin : klDiv μ ν ≠ ∞) :
    tvNorm μ ν ≤ √(1 - Real.exp (-(klDiv μ ν).toReal)) := by
  have hsub_nonneg : 0 ≤ 1 - Real.exp (-(klDiv μ ν).toReal) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg))
  have hsq : tvDist μ ν ^ 2 ≤ (2 * √(1 - Real.exp (-(klDiv μ ν).toReal))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hsub_nonneg, show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact tvDist_sq_le_four_mul_one_sub_exp_neg_toReal_klDiv hfin
  have htv_le : tvDist μ ν ≤ 2 * √(1 - Real.exp (-(klDiv μ ν).toReal)) :=
    le_of_sq_le_sq hsq (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  rw [tvNorm_def]
  linarith

/-! ### High-probability interactive Le Cam converse -/

/-- The logarithmic Le Cam KL threshold
`\Lambda_\delta := \log(1 / (4 \delta (1 - \delta)))`. -/
noncomputable def lecamLogBound (δ : ℝ) : ℝ :=
  Real.log (1 / (4 * δ * (1 - δ)))

theorem lecamLogBound_def (δ : ℝ) :
    lecamLogBound δ = Real.log (1 / (4 * δ * (1 - δ))) := by
  rfl

/-- For `\delta \in (0, 1 / 2)`, `0 < 4 * \delta * (1 - \delta) < 1`. -/
theorem four_mul_mul_one_sub_lt_one_of_mem_Ioo {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) :
    0 < 4 * δ * (1 - δ) ∧ 4 * δ * (1 - δ) < 1 := by
  refine ⟨by nlinarith [hδ.1, hδ.2], ?_⟩
  have hsq : 0 < (1 - 2 * δ) ^ 2 := sq_pos_of_pos (by linarith [hδ.2])
  nlinarith

/-- For `\delta \in (0, 1 / 2)`, the Le Cam logarithmic KL threshold `lecamLogBound δ` is
strictly positive. -/
theorem lecamLogBound_pos {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) :
    0 < lecamLogBound δ := by
  obtain ⟨hpos, hlt1⟩ := four_mul_mul_one_sub_lt_one_of_mem_Ioo hδ
  rw [lecamLogBound_def]
  exact Real.log_pos ((one_lt_div hpos).mpr hlt1)

/-- High-probability interactive Le Cam's method, margin total-variation form: if
`L(M₁, x) + L(M₂, x) \ge 2 \Delta` for all `x` and there exists `c < 1 - 2 \delta` such that
`\mathrm{TV}(P^{M₁, \mathrm{ALG}}, P^{M₂, \mathrm{ALG}}) \le c` for all `alg : 𝓓`, then
`\mathfrak{M}_{-}(\delta) \ge \Delta` and `\mathfrak{M}(\delta) \ge \Delta`. -/
theorem hp_interactive_lecam_tv (P : 𝓜 → 𝓓 → Measure 𝒳)
    [∀ M alg, IsProbabilityMeasure (P M alg)]
    {L : 𝓜 → 𝒳 → ℝ≥0∞} (hL : ∀ M, Measurable (L M))
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) {M₁ M₂ : 𝓜} {Δ : ℝ}
    (hsep : ∀ x : 𝒳, ENNReal.ofReal (2 * Δ) ≤ L M₁ x + L M₂ x)
    (htv : ∃ c < 1 - 2 * δ, ∀ alg : 𝓓, tvNorm (P M₁ alg) (P M₂ alg) ≤ c) :
    ENNReal.ofReal Δ ≤ lowerMinimaxQuantile P L δ ∧
      ENNReal.ofReal Δ ≤ strictMinimaxQuantile P L δ := by
  have h_lower : ENNReal.ofReal Δ ≤ lowerMinimaxQuantile P L δ := by
    rcases le_or_gt Δ 0 with hΔ0 | hΔ_pos
    · rw [ENNReal.ofReal_of_nonpos hΔ0]
      exact zero_le
    obtain ⟨c, hc_lt, htv_c⟩ := htv
    refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
    have hr_ne_top : r ≠ ⊤ := ne_top_of_lt hr
    have hr_toReal_lt : r.toReal < Δ := by
      have h_lt := (ENNReal.toReal_lt_toReal hr_ne_top ENNReal.ofReal_ne_top).mpr hr
      rwa [ENNReal.toReal_ofReal hΔ_pos.le] at h_lt
    have h_iInf : ENNReal.ofReal δ < ⨅ alg : 𝓓, ⨆ M : 𝓜, P M alg {x | r < L M x} := by
      have h_mid : ENNReal.ofReal δ < ENNReal.ofReal ((1 - c) / 2) := by
        rw [ENNReal.ofReal_lt_ofReal_iff (by linarith [hδ.1, hc_lt])]
        linarith
      refine lt_of_lt_of_le h_mid (le_iInf fun alg ↦ ?_)
      set S₁ : Set 𝒳 := {x : 𝒳 | r < L M₁ x}
      set S₂ : Set 𝒳 := {x : 𝒳 | r < L M₂ x}
      have hS₁_meas : MeasurableSet S₁ := measurableSet_lt measurable_const (hL M₁)
      have h_compl_sub : S₁ᶜ ⊆ S₂ := by
        intro x hx
        simp only [S₁, mem_compl_iff, mem_ofPred_eq, not_lt] at hx
        simp only [S₂, mem_ofPred_eq]
        by_contra! hx₂
        have h_add : L M₁ x + L M₂ x ≤ ENNReal.ofReal (2 * r.toReal) := by
          calc
            L M₁ x + L M₂ x ≤ r + r := add_le_add hx hx₂
            _ = ENNReal.ofReal r.toReal + ENNReal.ofReal r.toReal := by
                rw [ENNReal.ofReal_toReal hr_ne_top]
            _ = ENNReal.ofReal (2 * r.toReal) := by
                rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
                ring_nf
        have h_le := le_trans (hsep x) h_add
        have h_lt_ofReal : ENNReal.ofReal (2 * r.toReal) < ENNReal.ofReal (2 * Δ) := by
          rw [ENNReal.ofReal_lt_ofReal_iff (by linarith)]
          linarith
        exact h_lt_ofReal.not_ge h_le
      have h_sum : 1 - c ≤ (P M₁ alg).real S₁ + (P M₂ alg).real S₂ := by
        calc
          1 - c ≤ 1 - tvNorm (P M₁ alg) (P M₂ alg) := sub_le_sub_left (htv_c alg) 1
          _ ≤ (P M₁ alg).real S₁ + (P M₂ alg).real S₁ᶜ :=
              one_sub_tvNorm_le_measureReal_add_compl (P M₁ alg) (P M₂ alg) hS₁_meas
          _ ≤ (P M₁ alg).real S₁ + (P M₂ alg).real S₂ :=
              add_le_add_right (measureReal_mono h_compl_sub) _
      rcases le_total ((P M₁ alg).real S₁) ((P M₂ alg).real S₂) with h12 | h21
      · have h_le₂ : (1 - c) / 2 ≤ (P M₂ alg).real S₂ := by linarith
        calc
          ENNReal.ofReal ((1 - c) / 2) ≤ ENNReal.ofReal ((P M₂ alg).real S₂) :=
            ENNReal.ofReal_le_ofReal h_le₂
          _ = P M₂ alg S₂ := ofReal_measureReal
          _ ≤ ⨆ M : 𝓜, P M alg {x | r < L M x} :=
            le_iSup (fun M ↦ P M alg {x | r < L M x}) M₂
      · have h_le₁ : (1 - c) / 2 ≤ (P M₁ alg).real S₁ := by linarith
        calc
          ENNReal.ofReal ((1 - c) / 2) ≤ ENNReal.ofReal ((P M₁ alg).real S₁) :=
            ENNReal.ofReal_le_ofReal h_le₁
          _ = P M₁ alg S₁ := ofReal_measureReal
          _ ≤ ⨆ M : 𝓜, P M alg {x | r < L M x} :=
            le_iSup (fun M ↦ P M alg {x | r < L M x}) M₁
    exact le_lowerMinimaxQuantile_of_lt_iInf_iSup h_iInf
  exact ⟨h_lower, le_trans h_lower (lowerMinimaxQuantile_le_strictMinimaxQuantile P L δ)⟩

/-- High-probability interactive Le Cam's method, supremum total-variation form: if
`L(M₁, x) + L(M₂, x) \ge 2 \Delta` for all `x` and
`\sup_{\mathrm{ALG}} \mathrm{TV}(P^{M₁, \mathrm{ALG}}, P^{M₂, \mathrm{ALG}}) < 1 - 2 \delta`,
then `\mathfrak{M}_{-}(\delta) \ge \Delta` and `\mathfrak{M}(\delta) \ge \Delta`. -/
theorem hp_interactive_lecam_tv_iSup (P : 𝓜 → 𝓓 → Measure 𝒳)
    [∀ M alg, IsProbabilityMeasure (P M alg)]
    {L : 𝓜 → 𝒳 → ℝ≥0∞} (hL : ∀ M, Measurable (L M))
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) {M₁ M₂ : 𝓜} {Δ : ℝ}
    (hsep : ∀ x : 𝒳, ENNReal.ofReal (2 * Δ) ≤ L M₁ x + L M₂ x)
    (htv : (⨆ alg : 𝓓, ENNReal.ofReal (tvNorm (P M₁ alg) (P M₂ alg))) <
      ENNReal.ofReal (1 - 2 * δ)) :
    ENNReal.ofReal Δ ≤ lowerMinimaxQuantile P L δ ∧
      ENNReal.ofReal Δ ≤ strictMinimaxQuantile P L δ := by
  set B := ⨆ alg : 𝓓, ENNReal.ofReal (tvNorm (P M₁ alg) (P M₂ alg))
  have hB_ne_top : B ≠ ⊤ := ne_top_of_lt htv
  have hB_lt : B.toReal < 1 - 2 * δ := by
    have h := (ENNReal.toReal_lt_toReal hB_ne_top ENNReal.ofReal_ne_top).mpr htv
    rwa [ENNReal.toReal_ofReal (by linarith [hδ.2])] at h
  refine hp_interactive_lecam_tv P hL hδ hsep ⟨B.toReal, hB_lt, fun alg ↦ ?_⟩
  have h_le : ENNReal.ofReal (tvNorm (P M₁ alg) (P M₂ alg)) ≤ B :=
    le_iSup (fun alg' ↦ ENNReal.ofReal (tvNorm (P M₁ alg') (P M₂ alg'))) alg
  have h_toReal := ENNReal.toReal_mono hB_ne_top h_le
  rwa [ENNReal.toReal_ofReal (tvNorm_nonneg _ _)] at h_toReal

/-- High-probability interactive Le Cam's method, KL divergence form: if
`L(M₁, x) + L(M₂, x) \ge 2 \Delta` for all `x` and
`\sup_{\mathrm{ALG}} \mathrm{KL}(P^{M₁, \mathrm{ALG}} \Vert P^{M₂, \mathrm{ALG}}) <`
`\log(1 / (4 \delta (1 - \delta)))`,
then `\mathfrak{M}_{-}(\delta) \ge \Delta` and `\mathfrak{M}(\delta) \ge \Delta`. -/
theorem hp_interactive_lecam_kl (P : 𝓜 → 𝓓 → Measure 𝒳)
    [∀ M alg, IsProbabilityMeasure (P M alg)]
    {L : 𝓜 → 𝒳 → ℝ≥0∞} (hL : ∀ M, Measurable (L M))
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) {M₁ M₂ : 𝓜} {Δ : ℝ}
    (hsep : ∀ x : 𝒳, ENNReal.ofReal (2 * Δ) ≤ L M₁ x + L M₂ x)
    (hkl : (⨆ alg : 𝓓, klDiv (P M₁ alg) (P M₂ alg)) < ENNReal.ofReal (lecamLogBound δ)) :
    ENNReal.ofReal Δ ≤ lowerMinimaxQuantile P L δ ∧
      ENNReal.ofReal Δ ≤ strictMinimaxQuantile P L δ := by
  set B := ⨆ alg : 𝓓, klDiv (P M₁ alg) (P M₂ alg)
  have hB_ne_top : B ≠ ⊤ := ne_top_of_lt hkl
  have hB_lt : B.toReal < lecamLogBound δ := by
    have h := (ENNReal.toReal_lt_toReal hB_ne_top ENNReal.ofReal_ne_top).mpr hkl
    rwa [ENNReal.toReal_ofReal (lecamLogBound_pos hδ).le] at h
  obtain ⟨h4_pos, _⟩ := four_mul_mul_one_sub_lt_one_of_mem_Ioo hδ
  have h_exp : 4 * δ * (1 - δ) < Real.exp (-B.toReal) := by
    have h_neg : -lecamLogBound δ < -B.toReal := neg_lt_neg hB_lt
    have h_log : -lecamLogBound δ = Real.log (4 * δ * (1 - δ)) := by
      rw [lecamLogBound_def, one_div, Real.log_inv, neg_neg]
    rw [h_log] at h_neg
    exact (Real.log_lt_iff_lt_exp h4_pos).mp h_neg
  have h_sq_lt : 1 - Real.exp (-B.toReal) < (1 - 2 * δ) ^ 2 := by
    nlinarith
  have h_sqrt_lt : √(1 - Real.exp (-B.toReal)) < 1 - 2 * δ := by
    have h1 : √(1 - Real.exp (-B.toReal)) < √((1 - 2 * δ) ^ 2) :=
      Real.sqrt_lt_sqrt (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr ENNReal.toReal_nonneg))) h_sq_lt
    rwa [Real.sqrt_sq (by linarith [hδ.2])] at h1
  refine hp_interactive_lecam_tv P hL hδ hsep
    ⟨√(1 - Real.exp (-B.toReal)), h_sqrt_lt, fun alg ↦ ?_⟩
  have halg_le : klDiv (P M₁ alg) (P M₂ alg) ≤ B :=
    le_iSup (fun alg' ↦ klDiv (P M₁ alg') (P M₂ alg')) alg
  have halg_ne_top : klDiv (P M₁ alg) (P M₂ alg) ≠ ⊤ := ne_top_of_le_ne_top hB_ne_top halg_le
  have halg_toReal : (klDiv (P M₁ alg) (P M₂ alg)).toReal ≤ B.toReal :=
    ENNReal.toReal_mono hB_ne_top halg_le
  calc
    tvNorm (P M₁ alg) (P M₂ alg) ≤ √(1 - Real.exp (-(klDiv (P M₁ alg) (P M₂ alg)).toReal)) :=
      tvNorm_le_sqrt_one_sub_exp_neg_klDiv (P M₁ alg) (P M₂ alg) halg_ne_top
    _ ≤ √(1 - Real.exp (-B.toReal)) := by
      refine Real.sqrt_le_sqrt (sub_le_sub_left ?_ 1)
      exact Real.exp_le_exp.mpr (neg_le_neg halg_toReal)

/-- High-probability interactive Le Cam's method: under the uniform two-point
separation condition `L(M₁, x) + L(M₂, x) \ge 2 \Delta` and `\delta \in (0, 1 / 2)`, both
(a) the total-variation indistinguishability condition
`\sup_{\mathrm{ALG}} \mathrm{TV}(P^{M₁, \mathrm{ALG}}, P^{M₂, \mathrm{ALG}}) < 1 - 2 \delta` and
(b) the KL indistinguishability condition
`\sup_{\mathrm{ALG}} \mathrm{KL}(P^{M₁, \mathrm{ALG}} \Vert P^{M₂, \mathrm{ALG}}) <`
`\log(1 / (4 \delta (1 - \delta)))`
imply `\mathfrak{M}_{-}(\delta) \ge \Delta` and `\mathfrak{M}(\delta) \ge \Delta`. -/
theorem hp_interactive_lecam (P : 𝓜 → 𝓓 → Measure 𝒳)
    [∀ M alg, IsProbabilityMeasure (P M alg)]
    {L : 𝓜 → 𝒳 → ℝ≥0∞} (hL : ∀ M, Measurable (L M))
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) {M₁ M₂ : 𝓜} {Δ : ℝ}
    (hsep : ∀ x : 𝒳, ENNReal.ofReal (2 * Δ) ≤ L M₁ x + L M₂ x) :
    (((⨆ alg : 𝓓, ENNReal.ofReal (tvNorm (P M₁ alg) (P M₂ alg))) <
        ENNReal.ofReal (1 - 2 * δ)) →
      ENNReal.ofReal Δ ≤ lowerMinimaxQuantile P L δ ∧
        ENNReal.ofReal Δ ≤ strictMinimaxQuantile P L δ) ∧
    (((⨆ alg : 𝓓, klDiv (P M₁ alg) (P M₂ alg)) < ENNReal.ofReal (lecamLogBound δ)) →
      ENNReal.ofReal Δ ≤ lowerMinimaxQuantile P L δ ∧
        ENNReal.ofReal Δ ≤ strictMinimaxQuantile P L δ) :=
  ⟨hp_interactive_lecam_tv_iSup P hL hδ hsep, hp_interactive_lecam_kl P hL hδ hsep⟩

end Papers.arxiv_2606_23096
