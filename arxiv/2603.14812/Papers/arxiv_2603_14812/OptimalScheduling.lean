module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueshan Lin, Wei Feng, Yunfei Chen, Yongxu
   Zhu, Ning Ge, Shi Jin, "Latency-Constrained Resource Synergization for Mission-Oriented 6G
   Non-Terrestrial Networks", arXiv:2603.14812 (v1), https://arxiv.org/abs/2603.14812v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_14812.SystemModel

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal Data Scheduling Ratio (Theorem 1 and Table II)

Formalizes the closed-form optimal data-splitting ratio `η_u^opt(B_u, R_u^S, F_u)` and the
resulting optimized upload latency `T_u^{η-opt}` and minimum storage `V_u^{η-opt}` across all
six operating regimes of Table II, together with the simultaneous global optimality proof over
`0 ≤ η_u ≤ 1`.

## Main declarations

- `optEta`, `optUploadLatency`, `optMinStorage`: closed-form expressions from Table II.
- `optEta_mem_Icc`: verification that `0 ≤ optEta ≤ 1` across all regimes.
- `uploadLatency_optEta_eq`, `minStorage_optEta_eq`: evaluation of `uploadLatency` and
  `minStorage` at `η = optEta`.
- `uploadLatency_optEta_le`, `minStorage_optEta_le`, `optimal_data_scheduling`: Theorem 1
  establishing simultaneous minimization of upload latency and storage over `0 ≤ η ≤ 1`.

## Source correspondence

- `Manuscript.tex` (`arXiv:2603.14812v1`), Section IV-B:
  Theorem `theo 0`, Equations `(8)`–`(9)`, Table `T_u V_u eta_opt`, Appendix A, and Figure 8.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_14812

open scoped ENNReal
open Set

/-! ### Closed-Form Optimal Scheduling Ratio and Optimized Functions (Table II) -/

/-- Closed-form optimal data scheduling ratio `η_u^opt(R_u, R_u^S, F_u)` from Table II. -/
noncomputable def optEta (ρ ζ Ru RSu Fu : ℝ) : ℝ := by
  classical
  exact if Ru < RSu then
    0
  else if Ru < RSu / ζ then
    if Fu / ρ < (Ru - RSu) / (1 - ζ) then
      Fu / (Fu * (1 - ζ) + ρ * RSu)
    else
      (Ru - RSu) / ((1 - ζ) * Ru)
  else if Fu / ρ < RSu / ζ then
    Fu / (Fu * (1 - ζ) + ρ * RSu)
  else
    1

/-- Closed-form optimized upload latency `T_u^{η-opt}` from Table II (in `ℝ≥0∞`). -/
noncomputable def optUploadLatency (D ρ ζ Ru RSu Fu : ℝ) : ℝ≥0∞ := by
  classical
  exact if Ru < RSu then
    ENNReal.ofReal D / ENNReal.ofReal Ru
  else if Ru < RSu / ζ then
    if Fu / ρ < (Ru - RSu) / (1 - ζ) then
      ENNReal.ofReal (D * ρ) / ENNReal.ofReal (Fu * (1 - ζ) + ρ * RSu)
    else
      ENNReal.ofReal D / ENNReal.ofReal Ru
  else if Fu / ρ < RSu / ζ then
    ENNReal.ofReal (D * ρ) / ENNReal.ofReal (Fu * (1 - ζ) + ρ * RSu)
  else
    ENNReal.ofReal (ζ * D) / ENNReal.ofReal RSu

/-- Closed-form optimized minimum storage `V_u^{η-opt}` from Table II. -/
noncomputable def optMinStorage (D ρ ζ Ru RSu Fu : ℝ) : ℝ := by
  classical
  exact if Ru < RSu then
    0
  else if Ru < RSu / ζ then
    if Fu / ρ < (Ru - RSu) / (1 - ζ) then
      D * (Ru - RSu - (1 - ζ) * (Fu / ρ)) / Ru
    else
      0
  else if Fu / ρ < RSu / ζ then
    D * (Ru - RSu - (1 - ζ) * (Fu / ρ)) / Ru
  else if Fu / ρ < Ru then
    D * (Ru - RSu - (1 - ζ) * (Fu / ρ)) / Ru
  else
    D * (ζ * Ru - RSu) / Ru

/-! ### Row-by-Row Evaluation Lemmas for Table II -/

/-- Row 1 of Table II (`R_u < R_u^S`): `optEta = 0`. -/
theorem optEta_row1 {ρ ζ Ru RSu Fu : ℝ} (h : Ru < RSu) :
    optEta ρ ζ Ru RSu Fu = 0 := by
  classical
  simp [optEta, h]

/-- Row 2 of Table II (`R_u^S ≤ R_u < R_u^S / ζ_u`, `F_u / ρ_u < (R_u - R_u^S) / (1 - ζ_u)`). -/
theorem optEta_row2 {ρ ζ Ru RSu Fu : ℝ}
    (h1 : RSu ≤ Ru) (h2 : Ru < RSu / ζ) (h3 : Fu / ρ < (Ru - RSu) / (1 - ζ)) :
    optEta ρ ζ Ru RSu Fu = Fu / (Fu * (1 - ζ) + ρ * RSu) := by
  classical
  simp [optEta, not_lt_of_ge h1, h2, h3]

/-- Row 3 of Table II (`R_u^S ≤ R_u < R_u^S / ζ_u`, `F_u / ρ_u ≥ (R_u - R_u^S) / (1 - ζ_u)`). -/
theorem optEta_row3 {ρ ζ Ru RSu Fu : ℝ}
    (h1 : RSu ≤ Ru) (h2 : Ru < RSu / ζ) (h3 : (Ru - RSu) / (1 - ζ) ≤ Fu / ρ) :
    optEta ρ ζ Ru RSu Fu = (Ru - RSu) / ((1 - ζ) * Ru) := by
  classical
  simp [optEta, not_lt_of_ge h1, h2, not_lt_of_ge h3]

/-- Row 4 of Table II (`R_u ≥ R_u^S / ζ_u`, `F_u / ρ_u < R_u^S / ζ_u`). -/
theorem optEta_row4 {ρ ζ Ru RSu Fu : ℝ}
    (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hRSu : 0 < RSu)
    (h1 : RSu / ζ ≤ Ru) (h2 : Fu / ρ < RSu / ζ) :
    optEta ρ ζ Ru RSu Fu = Fu / (Fu * (1 - ζ) + ρ * RSu) := by
  classical
  have h1' : RSu ≤ Ru := le_trans ((le_div_iff₀ hζ0).mpr (by nlinarith)) h1
  simp [optEta, not_lt_of_ge h1', not_lt_of_ge h1, h2]

/-- Rows 5–6 of Table II (`R_u ≥ R_u^S / ζ_u`, `F_u / ρ_u ≥ R_u^S / ζ_u`). -/
theorem optEta_row56 {ρ ζ Ru RSu Fu : ℝ}
    (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hRSu : 0 < RSu)
    (h1 : RSu / ζ ≤ Ru) (h2 : RSu / ζ ≤ Fu / ρ) :
    optEta ρ ζ Ru RSu Fu = 1 := by
  classical
  have h1' : RSu ≤ Ru := le_trans ((le_div_iff₀ hζ0).mpr (by nlinarith)) h1
  simp [optEta, not_lt_of_ge h1', not_lt_of_ge h1, not_lt_of_ge h2]

/-- Row 1 of Table II: `optUploadLatency = D_u / R_u`. -/
theorem optUploadLatency_row1 {D ρ ζ Ru RSu Fu : ℝ} (h : Ru < RSu) :
    optUploadLatency D ρ ζ Ru RSu Fu = ENNReal.ofReal D / ENNReal.ofReal Ru := by
  classical
  simp [optUploadLatency, h]

/-- Row 2 of Table II: `optUploadLatency = D_u ρ_u / (F_u (1 - ζ_u) + ρ_u R_u^S)`. -/
theorem optUploadLatency_row2 {D ρ ζ Ru RSu Fu : ℝ}
    (h1 : RSu ≤ Ru) (h2 : Ru < RSu / ζ) (h3 : Fu / ρ < (Ru - RSu) / (1 - ζ)) :
    optUploadLatency D ρ ζ Ru RSu Fu =
      ENNReal.ofReal (D * ρ) / ENNReal.ofReal (Fu * (1 - ζ) + ρ * RSu) := by
  classical
  simp [optUploadLatency, not_lt_of_ge h1, h2, h3]

/-- Row 3 of Table II: `optUploadLatency = D_u / R_u`. -/
theorem optUploadLatency_row3 {D ρ ζ Ru RSu Fu : ℝ}
    (h1 : RSu ≤ Ru) (h2 : Ru < RSu / ζ) (h3 : (Ru - RSu) / (1 - ζ) ≤ Fu / ρ) :
    optUploadLatency D ρ ζ Ru RSu Fu = ENNReal.ofReal D / ENNReal.ofReal Ru := by
  classical
  simp [optUploadLatency, not_lt_of_ge h1, h2, not_lt_of_ge h3]

/-- Row 4 of Table II: `optUploadLatency = D_u ρ_u / (F_u (1 - ζ_u) + ρ_u R_u^S)`. -/
theorem optUploadLatency_row4 {D ρ ζ Ru RSu Fu : ℝ}
    (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hRSu : 0 < RSu)
    (h1 : RSu / ζ ≤ Ru) (h2 : Fu / ρ < RSu / ζ) :
    optUploadLatency D ρ ζ Ru RSu Fu =
      ENNReal.ofReal (D * ρ) / ENNReal.ofReal (Fu * (1 - ζ) + ρ * RSu) := by
  classical
  have h1' : RSu ≤ Ru := le_trans ((le_div_iff₀ hζ0).mpr (by nlinarith)) h1
  simp [optUploadLatency, not_lt_of_ge h1', not_lt_of_ge h1, h2]

/-- Rows 5–6 of Table II: `optUploadLatency = ζ_u D_u / R_u^S`. -/
theorem optUploadLatency_row56 {D ρ ζ Ru RSu Fu : ℝ}
    (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hRSu : 0 < RSu)
    (h1 : RSu / ζ ≤ Ru) (h2 : RSu / ζ ≤ Fu / ρ) :
    optUploadLatency D ρ ζ Ru RSu Fu = ENNReal.ofReal (ζ * D) / ENNReal.ofReal RSu := by
  classical
  have h1' : RSu ≤ Ru := le_trans ((le_div_iff₀ hζ0).mpr (by nlinarith)) h1
  simp [optUploadLatency, not_lt_of_ge h1', not_lt_of_ge h1, not_lt_of_ge h2]

/-- Row 1 of Table II: `optMinStorage = 0`. -/
theorem optMinStorage_row1 {D ρ ζ Ru RSu Fu : ℝ} (h : Ru < RSu) :
    optMinStorage D ρ ζ Ru RSu Fu = 0 := by
  classical
  simp [optMinStorage, h]

/-- Row 2 of Table II: `optMinStorage = D_u (R_u - R_u^S - (1 - ζ_u) F_u / ρ_u) / R_u`. -/
theorem optMinStorage_row2 {D ρ ζ Ru RSu Fu : ℝ}
    (h1 : RSu ≤ Ru) (h2 : Ru < RSu / ζ) (h3 : Fu / ρ < (Ru - RSu) / (1 - ζ)) :
    optMinStorage D ρ ζ Ru RSu Fu = D * (Ru - RSu - (1 - ζ) * (Fu / ρ)) / Ru := by
  classical
  simp [optMinStorage, not_lt_of_ge h1, h2, h3]

/-- Row 3 of Table II: `optMinStorage = 0`. -/
theorem optMinStorage_row3 {D ρ ζ Ru RSu Fu : ℝ}
    (h1 : RSu ≤ Ru) (h2 : Ru < RSu / ζ) (h3 : (Ru - RSu) / (1 - ζ) ≤ Fu / ρ) :
    optMinStorage D ρ ζ Ru RSu Fu = 0 := by
  classical
  simp [optMinStorage, not_lt_of_ge h1, h2, not_lt_of_ge h3]

/-- Row 4 of Table II: `optMinStorage = D_u (R_u - R_u^S - (1 - ζ_u) F_u / ρ_u) / R_u`. -/
theorem optMinStorage_row4 {D ρ ζ Ru RSu Fu : ℝ}
    (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hRSu : 0 < RSu)
    (h1 : RSu / ζ ≤ Ru) (h2 : Fu / ρ < RSu / ζ) :
    optMinStorage D ρ ζ Ru RSu Fu = D * (Ru - RSu - (1 - ζ) * (Fu / ρ)) / Ru := by
  classical
  have h1' : RSu ≤ Ru := le_trans ((le_div_iff₀ hζ0).mpr (by nlinarith)) h1
  simp [optMinStorage, not_lt_of_ge h1', not_lt_of_ge h1, h2]

/-- Row 5 of Table II: `optMinStorage = D_u (R_u - R_u^S - (1 - ζ_u) F_u / ρ_u) / R_u`. -/
theorem optMinStorage_row5 {D ρ ζ Ru RSu Fu : ℝ}
    (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hRSu : 0 < RSu)
    (h1 : RSu / ζ ≤ Ru) (h2 : RSu / ζ ≤ Fu / ρ) (h3 : Fu / ρ < Ru) :
    optMinStorage D ρ ζ Ru RSu Fu = D * (Ru - RSu - (1 - ζ) * (Fu / ρ)) / Ru := by
  classical
  have h1' : RSu ≤ Ru := le_trans ((le_div_iff₀ hζ0).mpr (by nlinarith)) h1
  simp [optMinStorage, not_lt_of_ge h1', not_lt_of_ge h1, not_lt_of_ge h2, h3]

/-- Row 6 of Table II: `optMinStorage = D_u (ζ_u R_u - R_u^S) / R_u`. -/
theorem optMinStorage_row6 {D ρ ζ Ru RSu Fu : ℝ}
    (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hRSu : 0 < RSu)
    (h1 : RSu / ζ ≤ Ru) (h2 : RSu / ζ ≤ Fu / ρ) (h3 : Ru ≤ Fu / ρ) :
    optMinStorage D ρ ζ Ru RSu Fu = D * (ζ * Ru - RSu) / Ru := by
  classical
  have h1' : RSu ≤ Ru := le_trans ((le_div_iff₀ hζ0).mpr (by nlinarith)) h1
  simp [optMinStorage, not_lt_of_ge h1', not_lt_of_ge h1, not_lt_of_ge h2, not_lt_of_ge h3]

/-! ### Feasibility of `optEta` in `[0, 1]` -/

/-- The optimal scheduling ratio `optEta` always lies in `[0, 1]`. -/
theorem optEta_mem_Icc {ρ ζ Ru RSu Fu : ℝ}
    (hρ : 0 < ρ) (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hRu : 0 < Ru) (hRSu : 0 < RSu) (hFu : 0 ≤ Fu) :
    optEta ρ ζ Ru RSu Fu ∈ Icc (0 : ℝ) 1 := by
  have h1ζ : 0 < 1 - ζ := sub_pos.mpr hζ1
  have hden : 0 < Fu * (1 - ζ) + ρ * RSu := by positivity
  by_cases h1 : Ru < RSu
  · rw [optEta_row1 h1]
    exact ⟨le_rfl, zero_le_one⟩
  · push Not at h1
    by_cases h2 : Ru < RSu / ζ
    · by_cases h3 : Fu / ρ < (Ru - RSu) / (1 - ζ)
      · rw [optEta_row2 h1 h2 h3]
        have hlt : (Ru - RSu) / (1 - ζ) < RSu / ζ := by
          rw [div_lt_div_iff₀ h1ζ hζ0]
          have := (lt_div_iff₀ hζ0).mp h2
          nlinarith
        have hFuζ : Fu * ζ ≤ ρ * RSu := by
          have := (div_lt_div_iff₀ hρ hζ0).mp (lt_trans h3 hlt)
          linarith
        have hFu_le : Fu ≤ Fu * (1 - ζ) + ρ * RSu := by nlinarith
        exact ⟨div_nonneg hFu hden.le, (div_le_one hden).mpr hFu_le⟩
      · push Not at h3
        rw [optEta_row3 h1 h2 h3]
        have hden2 : 0 < (1 - ζ) * Ru := mul_pos h1ζ hRu
        refine ⟨div_nonneg (sub_nonneg.mpr h1) hden2.le, (div_le_one hden2).mpr ?_⟩
        have h2' : Ru * ζ < RSu := (lt_div_iff₀ hζ0).mp h2
        nlinarith
    · push Not at h2
      by_cases h3 : Fu / ρ < RSu / ζ
      · rw [optEta_row4 hζ0 hζ1 hRSu h2 h3]
        have hFuζ : Fu * ζ ≤ ρ * RSu := by
          have := (div_lt_div_iff₀ hρ hζ0).mp h3
          linarith
        have hFu_le : Fu ≤ Fu * (1 - ζ) + ρ * RSu := by nlinarith
        exact ⟨div_nonneg hFu hden.le, (div_le_one hden).mpr hFu_le⟩
      · push Not at h3
        rw [optEta_row56 hζ0 hζ1 hRSu h2 h3]
        exact ⟨zero_le_one, le_rfl⟩

/-! ### Private Algebraic Helpers for Table I / Table II Evaluation and Theorem 1 -/

private lemma alpha_pos {ζ η : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hη1 : η ≤ 1) :
    0 < ζ * η + 1 - η := by
  nlinarith

private lemma alpha_ge_zeta {ζ η : ℝ} (hζ1 : ζ < 1) (hη1 : η ≤ 1) :
    ζ ≤ ζ * η + 1 - η := by
  nlinarith

private lemma alpha_le_one {ζ η : ℝ} (hζ1 : ζ < 1) (hη0 : 0 ≤ η) :
    ζ * η + 1 - η ≤ 1 := by
  nlinarith

private lemma ofReal_div_ofReal {a b : ℝ} (hb : 0 < b) :
    ENNReal.ofReal a / ENNReal.ofReal b = ENNReal.ofReal (a / b) :=
  (ENNReal.ofReal_div_of_pos hb).symm

private lemma ofReal_div_le_ofReal_div {a b c d : ℝ}
    (hb : 0 < b) (hc : 0 ≤ c) (hd : 0 < d) (h : a * d ≤ c * b) :
    ENNReal.ofReal a / ENNReal.ofReal b ≤ ENNReal.ofReal c / ENNReal.ofReal d := by
  rw [ofReal_div_ofReal hb, ofReal_div_ofReal hd,
    ENNReal.ofReal_le_ofReal_iff (div_nonneg hc hd.le)]
  exact (div_le_div_iff₀ hb hd).mpr h

private lemma interior_eval_aux {D ρ ζ Ru RSu Fu : ℝ}
    (hD : 0 < D) (hρ : 0 < ρ) (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hRSu : 0 < RSu) (hFu_pos : 0 < Fu)
    (h2 : Fu / ρ < (Ru - RSu) / (1 - ζ)) (h3 : Fu / ρ < RSu / ζ) :
    let η := Fu / (Fu * (1 - ζ) + ρ * RSu)
    uploadLatency D ρ ζ Ru RSu Fu η =
      ENNReal.ofReal (D * ρ) / ENNReal.ofReal (Fu * (1 - ζ) + ρ * RSu) ∧
    minStorage D ρ ζ Ru RSu Fu η =
      D * (Ru - RSu - (1 - ζ) * (Fu / ρ)) / Ru := by
  intro η
  have hFu : 0 ≤ Fu := hFu_pos.le
  have h1ζ : 0 < 1 - ζ := sub_pos.mpr hζ1
  have hden : 0 < Fu * (1 - ζ) + ρ * RSu := by positivity
  have h2' : Fu * (1 - ζ) < ρ * (Ru - RSu) := by
    have := (div_lt_div_iff₀ hρ h1ζ).mp h2
    linarith
  have h3' : Fu * ζ < ρ * RSu := by
    have := (div_lt_div_iff₀ hρ hζ0).mp h3
    linarith
  have hα : ζ * η + 1 - η = ρ * RSu / (Fu * (1 - ζ) + ρ * RSu) := by
    dsimp [η]
    field_simp [hden.ne']
    ring
  have hαpos : 0 < ζ * η + 1 - η := by
    rw [hα]
    positivity
  have hc1 : FlowCond1 ρ ζ Ru RSu Fu η := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [div_le_iff₀ hρ]
      dsimp [η]
      have hmul : Fu * (Fu * (1 - ζ) + ρ * RSu) ≤ Fu * Ru * ρ := by
        nlinarith [mul_pos hρ hRSu]
      calc
        Fu = Fu * (Fu * (1 - ζ) + ρ * RSu) / (Fu * (1 - ζ) + ρ * RSu) :=
            (mul_div_cancel_right₀ Fu hden.ne').symm
        _ ≤ Fu * Ru * ρ / (Fu * (1 - ζ) + ρ * RSu) :=
            div_le_div_of_nonneg_right hmul hden.le
        _ = Fu / (Fu * (1 - ζ) + ρ * RSu) * Ru * ρ := by ring
    · rw [div_le_div_iff₀ (by positivity) hρ]
      have hmul : η * RSu * ρ = Fu * (ζ * η + 1 - η) := by
        rw [hα]
        dsimp [η]
        field_simp [hden.ne']
      linarith
    · have hsub : ζ * (Fu / ρ) + (1 - η) * Ru - RSu =
          ((ρ * RSu - Fu * ζ) * (ρ * (Ru - RSu) - Fu * (1 - ζ))) /
            (ρ * (Fu * (1 - ζ) + ρ * RSu)) := by
        dsimp [η]
        field_simp [hρ.ne', hden.ne']
        ring
      have hrhs : 0 ≤ ((ρ * RSu - Fu * ζ) * (ρ * (Ru - RSu) - Fu * (1 - ζ))) /
          (ρ * (Fu * (1 - ζ) + ρ * RSu)) := by
        have ha : 0 < ρ * RSu - Fu * ζ := sub_pos.mpr h3'
        have hb : 0 < ρ * (Ru - RSu) - Fu * (1 - ζ) := sub_pos.mpr h2'
        positivity
      linarith
    · dsimp [η]
      exact div_pos hFu_pos hden
  refine ⟨?_, minStorage_of_cond1 hc1⟩
  rw [uploadLatency_of_cond1 hc1, hα, ofReal_div_ofReal hRSu, ofReal_div_ofReal hden]
  congr 1
  field_simp [hRSu.ne', hden.ne']

/-! ### Evaluation of `uploadLatency` and `minStorage` at `optEta` -/

/-- Evaluating `uploadLatency` at `η = optEta` recovers `optUploadLatency` when `R_u^S ≤ R_u` and
`0 ≤ F_u`. -/
theorem uploadLatency_optEta_eq_of_le {D ρ ζ Ru RSu Fu : ℝ}
    (hD : 0 < D) (hρ : 0 < ρ) (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hRu : 0 < Ru) (hRSu : 0 < RSu) (hRSu_le : RSu ≤ Ru) (hFu : 0 ≤ Fu) :
    uploadLatency D ρ ζ Ru RSu Fu (optEta ρ ζ Ru RSu Fu) =
      optUploadLatency D ρ ζ Ru RSu Fu := by
  have h1ζ : 0 < 1 - ζ := sub_pos.mpr hζ1
  by_cases h2 : Ru < RSu / ζ
  · by_cases h3 : Fu / ρ < (Ru - RSu) / (1 - ζ)
    · rw [optEta_row2 hRSu_le h2 h3, optUploadLatency_row2 hRSu_le h2 h3]
      by_cases hFu0 : Fu = 0
      · subst hFu0
        have hc4 : FlowCond4 ρ ζ Ru RSu 0 0 := ⟨Or.inr rfl, by simpa using hRSu_le⟩
        have hlt : (0 : ℝ) < (Ru - RSu) / (1 - ζ) := by simpa [zero_div] using h3
        have hden_pos : 0 < Ru - RSu := by
          have := (lt_div_iff₀ h1ζ).mp hlt
          linarith
        rw [zero_div, uploadLatency_of_cond4 hc4]
        simp [mul_zero, zero_add, sub_zero, mul_one,
          ofReal_div_ofReal (mul_pos hρ hRSu), ofReal_div_ofReal hRSu]
        congr 1
        field_simp [hρ.ne']
      · have hFu_pos : 0 < Fu := lt_of_le_of_ne hFu (Ne.symm hFu0)
        have hlt : (Ru - RSu) / (1 - ζ) < RSu / ζ := by
          rw [div_lt_div_iff₀ h1ζ hζ0]
          have := (lt_div_iff₀ hζ0).mp h2
          nlinarith
        exact (interior_eval_aux hD hρ hζ0 hζ1 hRSu hFu_pos h3 (lt_trans h3 hlt)).1
    · push Not at h3
      rw [optEta_row3 hRSu_le h2 h3, optUploadLatency_row3 hRSu_le h2 h3]
      have hα : ζ * ((Ru - RSu) / ((1 - ζ) * Ru)) + 1 - (Ru - RSu) / ((1 - ζ) * Ru) =
          RSu / Ru := by
        field_simp [h1ζ.ne', hRu.ne']
        ring
      by_cases hRuEq : Ru = RSu
      · have hc4 : FlowCond4 ρ ζ Ru RSu Fu 0 := ⟨Or.inr rfl, by simp [hRuEq]⟩
        have h0 : (Ru - RSu) / ((1 - ζ) * Ru) = 0 := by simp [hRuEq]
        rw [h0, uploadLatency_of_cond4 hc4, hRuEq]
        simp
      · have hRuGt : RSu < Ru := lt_of_le_of_ne hRSu_le (Ne.symm hRuEq)
        have hηpos : 0 < (Ru - RSu) / ((1 - ζ) * Ru) :=
          div_pos (sub_pos.mpr hRuGt) (mul_pos h1ζ hRu)
        by_cases h3eq : (Ru - RSu) / (1 - ζ) = Fu / ρ
        · have hc1 : FlowCond1 ρ ζ Ru RSu Fu ((Ru - RSu) / ((1 - ζ) * Ru)) := by
            refine ⟨?_, ?_, ?_, hηpos⟩
            · have : (Ru - RSu) / ((1 - ζ) * Ru) * Ru = (Ru - RSu) / (1 - ζ) := by
                field_simp [h1ζ.ne', hRu.ne']
              linarith
            · rw [hα]
              have hquot : ((Ru - RSu) / ((1 - ζ) * Ru)) * RSu / (RSu / Ru) =
                  (Ru - RSu) / (1 - ζ) := by
                field_simp [h1ζ.ne', hRu.ne', hRSu.ne']
              linarith
            · rw [← h3eq]
              have heq : ζ * ((Ru - RSu) / (1 - ζ)) +
                  (1 - (Ru - RSu) / ((1 - ζ) * Ru)) * Ru = RSu := by
                field_simp [h1ζ.ne', hRu.ne']
                ring
              linarith
          rw [uploadLatency_of_cond1 hc1, hα, ofReal_div_ofReal hRSu, ofReal_div_ofReal hRu]
          congr 1
          field_simp [hRu.ne', hRSu.ne']
        · have h3lt : (Ru - RSu) / (1 - ζ) < Fu / ρ := lt_of_le_of_ne h3 h3eq
          have hc4 : FlowCond4 ρ ζ Ru RSu Fu ((Ru - RSu) / ((1 - ζ) * Ru)) := by
            refine ⟨Or.inl ?_, ?_⟩
            · have : (Ru - RSu) / ((1 - ζ) * Ru) * Ru = (Ru - RSu) / (1 - ζ) := by
                field_simp [h1ζ.ne', hRu.ne']
              linarith
            · rw [hα, div_mul_cancel₀ _ hRu.ne']
          rw [uploadLatency_of_cond4 hc4, hα, ofReal_div_ofReal hRSu, ofReal_div_ofReal hRu]
          congr 1
          field_simp [hRu.ne', hRSu.ne']
  · push Not at h2
    by_cases h3 : Fu / ρ < RSu / ζ
    · rw [optEta_row4 hζ0 hζ1 hRSu h2 h3, optUploadLatency_row4 hζ0 hζ1 hRSu h2 h3]
      by_cases hFu0 : Fu = 0
      · subst hFu0
        have hc4 : FlowCond4 ρ ζ Ru RSu 0 0 := ⟨Or.inr rfl, by simpa using hRSu_le⟩
        rw [zero_div, uploadLatency_of_cond4 hc4]
        simp [mul_zero, zero_add, sub_zero, mul_one,
          ofReal_div_ofReal (mul_pos hρ hRSu), ofReal_div_ofReal hRSu]
        congr 1
        field_simp [hρ.ne']
      · have hFu_pos : 0 < Fu := lt_of_le_of_ne hFu (Ne.symm hFu0)
        have hle : RSu / ζ ≤ (Ru - RSu) / (1 - ζ) := by
          rw [div_le_div_iff₀ hζ0 h1ζ]
          have := (div_le_iff₀ hζ0).mp h2
          nlinarith
        exact (interior_eval_aux hD hρ hζ0 hζ1 hRSu hFu_pos (lt_of_lt_of_le h3 hle) h3).1
    · push Not at h3
      rw [optEta_row56 hζ0 hζ1 hRSu h2 h3, optUploadLatency_row56 hζ0 hζ1 hRSu h2 h3]
      by_cases h4 : Fu / ρ ≤ Ru
      · have hc1 : FlowCond1 ρ ζ Ru RSu Fu 1 := by
          refine ⟨?_, ?_, ?_, zero_lt_one⟩
          · simpa using h4
          · have hα1 : ζ * 1 + 1 - 1 = ζ := by ring
            rw [one_mul, hα1]
            exact h3
          · simp only [sub_self, zero_mul, add_zero]
            have := (div_le_iff₀ hζ0).mp h3
            linarith
        rw [uploadLatency_of_cond1 hc1]
        simp [mul_comm]
      · push Not at h4
        have hc4 : FlowCond4 ρ ζ Ru RSu Fu 1 := by
          refine ⟨Or.inl ?_, ?_⟩
          · simpa using h4
          · have hα1 : ζ * 1 + 1 - 1 = ζ := by ring
            rw [hα1]
            have := (div_le_iff₀ hζ0).mp h2
            linarith
        rw [uploadLatency_of_cond4 hc4]
        simp [mul_comm]

/-- Evaluating `uploadLatency` at `η = optEta` recovers `optUploadLatency` (Table II). -/
theorem uploadLatency_optEta_eq {D ρ ζ Ru RSu Fu : ℝ}
    (hD : 0 < D) (hρ : 0 < ρ) (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hRu : 0 < Ru) (hRSu : 0 < RSu) (hFu : 0 ≤ Fu) :
    uploadLatency D ρ ζ Ru RSu Fu (optEta ρ ζ Ru RSu Fu) =
      optUploadLatency D ρ ζ Ru RSu Fu := by
  by_cases h1 : Ru < RSu
  · rw [optEta_row1 h1, optUploadLatency_row1 h1]
    apply uploadLatency_of_cond5
    refine ⟨Or.inr rfl, ?_⟩
    simpa using h1
  · push Not at h1
    exact uploadLatency_optEta_eq_of_le hD hρ hζ0 hζ1 hRu hRSu h1 hFu

/-- The optimized minimum storage `optMinStorage` is always non-negative when `0 < D`, `0 < ρ`,
`0 < ζ < 1`, `0 < R_u`, `0 < R_u^S`, and `0 ≤ F_u`. -/
theorem optMinStorage_nonneg {D ρ ζ Ru RSu Fu : ℝ}
    (hD : 0 < D) (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hRu : 0 < Ru) (hRSu : 0 < RSu) :
    0 ≤ optMinStorage D ρ ζ Ru RSu Fu := by
  have h1ζ : 0 < 1 - ζ := sub_pos.mpr hζ1
  by_cases h1 : Ru < RSu
  · rw [optMinStorage_row1 h1]
  · push Not at h1
    by_cases h2 : Ru < RSu / ζ
    · by_cases h3 : Fu / ρ < (Ru - RSu) / (1 - ζ)
      · rw [optMinStorage_row2 h1 h2 h3]
        have hsub : (1 - ζ) * (Fu / ρ) < Ru - RSu := by
          have := (lt_div_iff₀ h1ζ).mp h3
          linarith
        exact div_nonneg (mul_nonneg hD.le (by linarith)) hRu.le
      · push Not at h3
        rw [optMinStorage_row3 h1 h2 h3]
    · push Not at h2
      have hRSu_le : RSu ≤ ζ * Ru := by
        have := (div_le_iff₀ hζ0).mp h2
        linarith
      by_cases h3 : Fu / ρ < RSu / ζ
      · rw [optMinStorage_row4 hζ0 hζ1 hRSu h2 h3]
        have hFu_lt : Fu / ρ < Ru := lt_of_lt_of_le h3 h2
        have hsub : (1 - ζ) * (Fu / ρ) ≤ (1 - ζ) * Ru :=
          mul_le_mul_of_nonneg_left hFu_lt.le h1ζ.le
        exact div_nonneg (mul_nonneg hD.le (by linarith)) hRu.le
      · push Not at h3
        by_cases h4 : Fu / ρ < Ru
        · rw [optMinStorage_row5 hζ0 hζ1 hRSu h2 h3 h4]
          have hsub : (1 - ζ) * (Fu / ρ) ≤ (1 - ζ) * Ru :=
            mul_le_mul_of_nonneg_left h4.le h1ζ.le
          exact div_nonneg (mul_nonneg hD.le (by linarith)) hRu.le
        · push Not at h4
          rw [optMinStorage_row6 hζ0 hζ1 hRSu h2 h3 h4]
          exact div_nonneg (mul_nonneg hD.le (sub_nonneg.mpr hRSu_le)) hRu.le

/-- Evaluating `minStorage` at `η = optEta` recovers `optMinStorage` (Table II). -/
theorem minStorage_optEta_eq {D ρ ζ Ru RSu Fu : ℝ}
    (hD : 0 < D) (hρ : 0 < ρ) (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hRu : 0 < Ru) (hRSu : 0 < RSu) (hFu : 0 ≤ Fu) :
    minStorage D ρ ζ Ru RSu Fu (optEta ρ ζ Ru RSu Fu) =
      optMinStorage D ρ ζ Ru RSu Fu := by
  have h1ζ : 0 < 1 - ζ := sub_pos.mpr hζ1
  by_cases h1 : Ru < RSu
  · rw [optEta_row1 h1, optMinStorage_row1 h1]
    exact minStorage_of_cond5 ⟨Or.inr rfl, by simpa using h1⟩
  · push Not at h1
    by_cases h2 : Ru < RSu / ζ
    · by_cases h3 : Fu / ρ < (Ru - RSu) / (1 - ζ)
      · rw [optEta_row2 h1 h2 h3, optMinStorage_row2 h1 h2 h3]
        by_cases hFu0 : Fu = 0
        · subst hFu0
          have hc4 : FlowCond4 ρ ζ Ru RSu 0 0 := ⟨Or.inr rfl, by simpa using h1⟩
          rw [zero_div, minStorage_of_cond4 hc4]
          simp [zero_div, mul_zero, zero_add, sub_zero, one_mul]
        · have hFu_pos : 0 < Fu := lt_of_le_of_ne hFu (Ne.symm hFu0)
          have hlt : (Ru - RSu) / (1 - ζ) < RSu / ζ := by
            rw [div_lt_div_iff₀ h1ζ hζ0]
            have := (lt_div_iff₀ hζ0).mp h2
            nlinarith
          exact (interior_eval_aux hD hρ hζ0 hζ1 hRSu hFu_pos h3 (lt_trans h3 hlt)).2
      · push Not at h3
        rw [optEta_row3 h1 h2 h3, optMinStorage_row3 h1 h2 h3]
        have hα : ζ * ((Ru - RSu) / ((1 - ζ) * Ru)) + 1 - (Ru - RSu) / ((1 - ζ) * Ru) =
            RSu / Ru := by
          field_simp [h1ζ.ne', hRu.ne']
          ring
        by_cases hRuEq : Ru = RSu
        · have hc4 : FlowCond4 ρ ζ Ru RSu Fu 0 := ⟨Or.inr rfl, by simp [hRuEq]⟩
          have h0 : (Ru - RSu) / ((1 - ζ) * Ru) = 0 := by simp [hRuEq]
          rw [h0, minStorage_of_cond4 hc4, hRuEq]
          simp
        · have hRuGt : RSu < Ru := lt_of_le_of_ne h1 (Ne.symm hRuEq)
          have hηpos : 0 < (Ru - RSu) / ((1 - ζ) * Ru) :=
            div_pos (sub_pos.mpr hRuGt) (mul_pos h1ζ hRu)
          by_cases h3eq : (Ru - RSu) / (1 - ζ) = Fu / ρ
          · have hc1 : FlowCond1 ρ ζ Ru RSu Fu ((Ru - RSu) / ((1 - ζ) * Ru)) := by
              refine ⟨?_, ?_, ?_, hηpos⟩
              · have : (Ru - RSu) / ((1 - ζ) * Ru) * Ru = (Ru - RSu) / (1 - ζ) := by
                  field_simp [h1ζ.ne', hRu.ne']
                linarith
              · rw [hα]
                have hquot : ((Ru - RSu) / ((1 - ζ) * Ru)) * RSu / (RSu / Ru) =
                    (Ru - RSu) / (1 - ζ) := by
                  field_simp [h1ζ.ne', hRu.ne', hRSu.ne']
                linarith
              · rw [← h3eq]
                have heq : ζ * ((Ru - RSu) / (1 - ζ)) +
                    (1 - (Ru - RSu) / ((1 - ζ) * Ru)) * Ru = RSu := by
                  field_simp [h1ζ.ne', hRu.ne']
                  ring
                linarith
            rw [minStorage_of_cond1 hc1, ← h3eq]
            field_simp [h1ζ.ne', hRu.ne']
            ring
          · have h3lt : (Ru - RSu) / (1 - ζ) < Fu / ρ := lt_of_le_of_ne h3 h3eq
            have hc4 : FlowCond4 ρ ζ Ru RSu Fu ((Ru - RSu) / ((1 - ζ) * Ru)) := by
              refine ⟨Or.inl ?_, ?_⟩
              · have : (Ru - RSu) / ((1 - ζ) * Ru) * Ru = (Ru - RSu) / (1 - ζ) := by
                  field_simp [h1ζ.ne', hRu.ne']
                linarith
              · rw [hα, div_mul_cancel₀ _ hRu.ne']
            rw [minStorage_of_cond4 hc4, hα, div_mul_cancel₀ _ hRu.ne']
            simp
    · push Not at h2
      by_cases h3 : Fu / ρ < RSu / ζ
      · rw [optEta_row4 hζ0 hζ1 hRSu h2 h3, optMinStorage_row4 hζ0 hζ1 hRSu h2 h3]
        by_cases hFu0 : Fu = 0
        · subst hFu0
          have hc4 : FlowCond4 ρ ζ Ru RSu 0 0 := ⟨Or.inr rfl, by simpa using h1⟩
          rw [zero_div, minStorage_of_cond4 hc4]
          simp [zero_div, mul_zero, zero_add, sub_zero, one_mul]
        · have hFu_pos : 0 < Fu := lt_of_le_of_ne hFu (Ne.symm hFu0)
          have hle : RSu / ζ ≤ (Ru - RSu) / (1 - ζ) := by
            rw [div_le_div_iff₀ hζ0 h1ζ]
            have := (div_le_iff₀ hζ0).mp h2
            nlinarith
          exact (interior_eval_aux hD hρ hζ0 hζ1 hRSu hFu_pos (lt_of_lt_of_le h3 hle) h3).2
      · push Not at h3
        by_cases h4 : Fu / ρ < Ru
        · rw [optEta_row56 hζ0 hζ1 hRSu h2 h3, optMinStorage_row5 hζ0 hζ1 hRSu h2 h3 h4]
          have hc1 : FlowCond1 ρ ζ Ru RSu Fu 1 := by
            refine ⟨?_, ?_, ?_, zero_lt_one⟩
            · simpa using h4.le
            · have hα1 : ζ * 1 + 1 - 1 = ζ := by ring
              rw [one_mul, hα1]
              exact h3
            · simp only [sub_self, zero_mul, add_zero]
              have := (div_le_iff₀ hζ0).mp h3
              linarith
          exact minStorage_of_cond1 hc1
        · push Not at h4
          rw [optEta_row56 hζ0 hζ1 hRSu h2 h3, optMinStorage_row6 hζ0 hζ1 hRSu h2 h3 h4]
          by_cases h4eq : Fu / ρ = Ru
          · have hc1 : FlowCond1 ρ ζ Ru RSu Fu 1 := by
              refine ⟨?_, ?_, ?_, zero_lt_one⟩
              · simp [h4eq]
              · have hα1 : ζ * 1 + 1 - 1 = ζ := by ring
                rw [one_mul, hα1]
                exact h3
              · simp only [sub_self, zero_mul, add_zero]
                have := (div_le_iff₀ hζ0).mp h3
                linarith
            rw [minStorage_of_cond1 hc1, h4eq]
            ring
          · have h4lt : Ru < Fu / ρ := lt_of_le_of_ne h4 (Ne.symm h4eq)
            have hc4 : FlowCond4 ρ ζ Ru RSu Fu 1 := by
              refine ⟨Or.inl ?_, ?_⟩
              · simpa using h4lt
              · have hα1 : ζ * 1 + 1 - 1 = ζ := by ring
                rw [hα1]
                have := (div_le_iff₀ hζ0).mp h2
                linarith
            rw [minStorage_of_cond4 hc4]
            simp

/-! ### Global Optimality of `optEta` (Theorem 1 / Appendix A) -/

/-- Auxiliary lower bound for `D_u / (R_u^S + (1 - ζ_u) F_u / ρ_u)` vs `uploadLatency`. -/
private lemma interior_latency_le {D ρ ζ Ru RSu Fu η : ℝ}
    (hD : 0 < D) (hρ : 0 < ρ) (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hRu : 0 < Ru) (hRSu : 0 < RSu) (hFu : 0 ≤ Fu)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hsub : Fu / ρ < (Ru - RSu) / (1 - ζ)) :
    ENNReal.ofReal (D * ρ) / ENNReal.ofReal (Fu * (1 - ζ) + ρ * RSu) ≤
      uploadLatency D ρ ζ Ru RSu Fu η := by
  have h1ζ : 0 < 1 - ζ := sub_pos.mpr hζ1
  have hden : 0 < Fu * (1 - ζ) + ρ * RSu := by positivity
  have hsub' : Fu * (1 - ζ) < ρ * (Ru - RSu) := by
    have := (div_lt_div_iff₀ hρ h1ζ).mp hsub
    linarith
  have hαpos : 0 < ζ * η + 1 - η := alpha_pos hζ0 hζ1 hη1
  rcases flowCond_exhaustive ρ ζ Ru RSu Fu η hη0 with hc1 | hc2 | hc3 | hc4 | hc5
  · rw [uploadLatency_of_cond1 hc1]
    apply ofReal_div_le_ofReal_div hden (by positivity) hRSu
    have h1 := (div_le_iff₀ hαpos).mp hc1.2.1
    have h1' : η * RSu * ρ ≤ Fu * (ζ * η + 1 - η) := by
      have := mul_le_mul_of_nonneg_right h1 hρ.le
      have hdiv : Fu / ρ * (ζ * η + 1 - η) * ρ = Fu * (ζ * η + 1 - η) := by
        field_simp [hρ.ne']
      linarith
    have h2 : ρ * RSu ≤ (ζ * η + 1 - η) * (Fu * (1 - ζ) + ρ * RSu) := by
      nlinarith [mul_pos hρ hRSu, mul_nonneg hFu h1ζ.le]
    calc
      D * ρ * RSu = D * (ρ * RSu) := by ring
      _ ≤ D * ((ζ * η + 1 - η) * (Fu * (1 - ζ) + ρ * RSu)) :=
          mul_le_mul_of_nonneg_left h2 hD.le
      _ = D * (ζ * η + 1 - η) * (Fu * (1 - ζ) + ρ * RSu) := by ring
  · rw [uploadLatency_of_cond2 hc2]
    by_cases hFu0 : Fu = 0
    · subst hFu0
      rw [ENNReal.ofReal_zero, ENNReal.div_zero]
      · exact le_top
      · exact (ENNReal.ofReal_pos.mpr (mul_pos (mul_pos hc2.2.2.2 hD) hρ)).ne'
    · have hFu_pos : 0 < Fu := lt_of_le_of_ne hFu (Ne.symm hFu0)
      apply ofReal_div_le_ofReal_div hden (by positivity) hFu_pos
      have h1 := (lt_div_iff₀ hαpos).mp hc2.2.1
      have h1' : Fu * (ζ * η + 1 - η) < η * RSu * ρ := by
        have := mul_lt_mul_of_pos_right h1 hρ
        have hdiv : Fu / ρ * (ζ * η + 1 - η) * ρ = Fu * (ζ * η + 1 - η) := by
          field_simp [hρ.ne']
        linarith
      have h2 : ρ * Fu ≤ η * ρ * (Fu * (1 - ζ) + ρ * RSu) := by
        nlinarith [mul_pos hρ hRSu, mul_pos hFu_pos h1ζ]
      calc
        D * ρ * Fu = D * (ρ * Fu) := by ring
        _ ≤ D * (η * ρ * (Fu * (1 - ζ) + ρ * RSu)) :=
            mul_le_mul_of_nonneg_left h2 hD.le
        _ = η * D * ρ * (Fu * (1 - ζ) + ρ * RSu) := by ring
  · rw [uploadLatency_of_cond3 hc3]
    by_cases hFu0 : Fu = 0
    · subst hFu0
      rw [ENNReal.ofReal_zero, ENNReal.div_zero]
      · exact le_top
      · exact (ENNReal.ofReal_pos.mpr (mul_pos (mul_pos hc3.2.2 hD) hρ)).ne'
    · have hFu_pos : 0 < Fu := lt_of_le_of_ne hFu (Ne.symm hFu0)
      apply ofReal_div_le_ofReal_div hden (by positivity) hFu_pos
      have h1' : Fu ≤ η * Ru * ρ := (div_le_iff₀ hρ).mp hc3.1
      have h3' : ζ * Fu + (1 - η) * ρ * Ru ≤ ρ * RSu := by
        have := mul_le_mul_of_nonneg_left hc3.2.1.le hρ.le
        have hdiv : ρ * (ζ * (Fu / ρ)) = ζ * Fu := by field_simp [hρ.ne']
        linarith
      have h2 : ρ * Fu ≤ η * ρ * (Fu * (1 - ζ) + ρ * RSu) :=
        sub_nonneg.mp (by
          calc
            η * ρ * (Fu * (1 - ζ) + ρ * RSu) - ρ * Fu =
                η * ρ * (ρ * RSu - (ζ * Fu + (1 - η) * ρ * Ru)) +
                  (1 - η) * ρ * (η * Ru * ρ - Fu) := by ring
            _ ≥ 0 := by
                have ha : 0 ≤ ρ * RSu - (ζ * Fu + (1 - η) * ρ * Ru) := sub_nonneg.mpr h3'
                have hb : 0 ≤ η * Ru * ρ - Fu := sub_nonneg.mpr h1'
                have hc : 0 ≤ 1 - η := sub_nonneg.mpr hη1
                nlinarith [mul_nonneg hη0 hρ.le, mul_nonneg hc hρ.le])
      calc
        D * ρ * Fu = D * (ρ * Fu) := by ring
        _ ≤ D * (η * ρ * (Fu * (1 - ζ) + ρ * RSu)) :=
            mul_le_mul_of_nonneg_left h2 hD.le
        _ = η * D * ρ * (Fu * (1 - ζ) + ρ * RSu) := by ring
  · rw [uploadLatency_of_cond4 hc4]
    apply ofReal_div_le_ofReal_div hden (by positivity) hRSu
    have h4' : η * ρ * Ru ≤ Fu := by
      rcases hc4.1 with hlt | heq
      · have := mul_le_mul_of_nonneg_left hlt.le hρ.le
        have hdiv : ρ * (Fu / ρ) = Fu := by field_simp [hρ.ne']
        linarith
      · rw [heq, zero_mul, zero_mul]
        exact hFu
    have h4'' : ρ * RSu ≤ (ζ * η + 1 - η) * ρ * Ru := by
      have := mul_le_mul_of_nonneg_left hc4.2 hρ.le
      linarith
    have h2 : ρ * RSu ≤ (ζ * η + 1 - η) * (Fu * (1 - ζ) + ρ * RSu) :=
      sub_nonneg.mp (by
        calc
          (ζ * η + 1 - η) * (Fu * (1 - ζ) + ρ * RSu) - ρ * RSu =
              (ζ * η + 1 - η) * (1 - ζ) * (Fu - η * ρ * Ru) +
                (1 - ζ) * η * ((ζ * η + 1 - η) * ρ * Ru - ρ * RSu) := by ring
          _ ≥ 0 := by
              have ha : 0 ≤ Fu - η * ρ * Ru := sub_nonneg.mpr h4'
              have hb : 0 ≤ (ζ * η + 1 - η) * ρ * Ru - ρ * RSu := sub_nonneg.mpr h4''
              nlinarith [mul_pos hαpos h1ζ, mul_nonneg h1ζ.le hη0])
    calc
      D * ρ * RSu = D * (ρ * RSu) := by ring
      _ ≤ D * ((ζ * η + 1 - η) * (Fu * (1 - ζ) + ρ * RSu)) :=
          mul_le_mul_of_nonneg_left h2 hD.le
      _ = D * (ζ * η + 1 - η) * (Fu * (1 - ζ) + ρ * RSu) := by ring
  · rw [uploadLatency_of_cond5 hc5]
    apply ofReal_div_le_ofReal_div hden (by positivity) hRu
    have h5' : η * ρ * Ru ≤ Fu := by
      rcases hc5.1 with hlt | heq
      · have := mul_le_mul_of_nonneg_left hlt.le hρ.le
        have hdiv : ρ * (Fu / ρ) = Fu := by field_simp [hρ.ne']
        linarith
      · rw [heq, zero_mul, zero_mul]
        exact hFu
    have h5'' : (ζ * η + 1 - η) * ρ * Ru ≤ ρ * RSu := by
      have := mul_le_mul_of_nonneg_left hc5.2.le hρ.le
      linarith
    have h2 : ρ * Ru ≤ Fu * (1 - ζ) + ρ * RSu :=
      sub_nonneg.mp (by
        calc
          Fu * (1 - ζ) + ρ * RSu - ρ * Ru =
              (1 - ζ) * (Fu - η * ρ * Ru) + (ρ * RSu - (ζ * η + 1 - η) * ρ * Ru) := by ring
          _ ≥ 0 := by
              have ha : 0 ≤ Fu - η * ρ * Ru := sub_nonneg.mpr h5'
              have hb : 0 ≤ ρ * RSu - (ζ * η + 1 - η) * ρ * Ru := sub_nonneg.mpr h5''
              nlinarith [h1ζ])
    calc
      D * ρ * Ru = D * (ρ * Ru) := by ring
      _ ≤ D * (Fu * (1 - ζ) + ρ * RSu) := mul_le_mul_of_nonneg_left h2 hD.le

/-- Auxiliary lower bound for `D_u (R_u - R_u^S - (1 - ζ_u) F_u / ρ_u) / R_u` vs `minStorage`. -/
private lemma interior_storage_le {D ρ ζ Ru RSu Fu η : ℝ}
    (hD : 0 < D) (hζ1 : ζ < 1) (hRu : 0 < Ru) (hFu : 0 ≤ Fu) (hρ : 0 < ρ) (hη0 : 0 ≤ η)
    (hsub : Fu / ρ < (Ru - RSu) / (1 - ζ)) :
    D * (Ru - RSu - (1 - ζ) * (Fu / ρ)) / Ru ≤ minStorage D ρ ζ Ru RSu Fu η := by
  have h1ζ : 0 < 1 - ζ := sub_pos.mpr hζ1
  have hsub' : (1 - ζ) * (Fu / ρ) < Ru - RSu := by
    have := (lt_div_iff₀ h1ζ).mp hsub
    linarith
  rcases flowCond_exhaustive ρ ζ Ru RSu Fu η hη0 with hc1 | hc2 | hc3 | hc4 | hc5
  · rw [minStorage_of_cond1 hc1]
  · rw [minStorage_of_cond2 hc2]
  · rw [minStorage_of_cond3 hc3]
    apply div_le_div_of_nonneg_right _ hRu.le
    apply mul_le_mul_of_nonneg_left _ hD.le
    have h3 : ζ * (Fu / ρ) + (1 - η) * Ru < RSu := hc3.2.1
    linarith
  · rw [minStorage_of_cond4 hc4]
    apply div_le_div_of_nonneg_right _ hRu.le
    apply mul_le_mul_of_nonneg_left _ hD.le
    have h4 : η * Ru ≤ Fu / ρ := by
      rcases hc4.1 with hlt | heq
      · exact hlt.le
      · rw [heq, zero_mul]
        exact div_nonneg hFu hρ.le
    nlinarith
  · rw [minStorage_of_cond5 hc5]
    have h4 : η * Ru ≤ Fu / ρ := by
      rcases hc5.1 with hlt | heq
      · exact hlt.le
      · rw [heq, zero_mul]
        exact div_nonneg hFu hρ.le
    have h5 : (ζ * η + 1 - η) * Ru < RSu := hc5.2
    have hcontra : Ru - RSu - (1 - ζ) * (Fu / ρ) < 0 := by nlinarith
    have hnum : D * (Ru - RSu - (1 - ζ) * (Fu / ρ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hD.le hcontra.le
    exact div_nonpos_of_nonpos_of_nonneg hnum hRu.le

/-- Theorem 1 (first inequality, Eq. `(8)`): `optEta` minimizes overall upload latency over
`0 ≤ η ≤ 1`. -/
theorem uploadLatency_optEta_le {D ρ ζ Ru RSu Fu η : ℝ}
    (hD : 0 < D) (hρ : 0 < ρ) (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hRu : 0 < Ru) (hRSu : 0 < RSu) (hFu : 0 ≤ Fu)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    optUploadLatency D ρ ζ Ru RSu Fu ≤ uploadLatency D ρ ζ Ru RSu Fu η := by
  have h1ζ : 0 < 1 - ζ := sub_pos.mpr hζ1
  have hαpos : 0 < ζ * η + 1 - η := alpha_pos hζ0 hζ1 hη1
  have hαge : ζ ≤ ζ * η + 1 - η := alpha_ge_zeta hζ1 hη1
  have hαle : ζ * η + 1 - η ≤ 1 := alpha_le_one hζ1 hη0
  by_cases h1 : Ru < RSu
  · rw [optUploadLatency_row1 h1]
    rcases flowCond_exhaustive ρ ζ Ru RSu Fu η hη0 with hc1 | hc2 | hc3 | hc4 | hc5
    · exfalso
      have hηpos : 0 < η := hc1.2.2.2
      have h1' := (div_le_iff₀ hαpos).mp hc1.2.1
      have h3' : Fu / ρ * (ζ * η + 1 - η) ≤ η * Ru * 1 :=
        mul_le_mul hc1.1 hαle hαpos.le (mul_nonneg hη0 hRu.le)
      nlinarith
    · exfalso
      have h3' : ζ * (Fu / ρ) ≤ 1 * (η * Ru) :=
        mul_le_mul hζ1.le hc2.1 (div_nonneg hFu hρ.le) zero_le_one
      nlinarith [hc2.2.2.1]
    · rw [uploadLatency_of_cond3 hc3]
      by_cases hFu0 : Fu = 0
      · subst hFu0
        rw [ENNReal.ofReal_zero, ENNReal.div_zero]
        · exact le_top
        · exact (ENNReal.ofReal_pos.mpr (mul_pos (mul_pos hc3.2.2 hD) hρ)).ne'
      · have hFu_pos : 0 < Fu := lt_of_le_of_ne hFu (Ne.symm hFu0)
        apply ofReal_div_le_ofReal_div hRu (by positivity) hFu_pos
        have h1' := (div_le_iff₀ hρ).mp hc3.1
        have h2' : Fu ≤ η * ρ * Ru := by linarith
        calc
          D * Fu = D * Fu := rfl
          _ ≤ D * (η * ρ * Ru) := mul_le_mul_of_nonneg_left h2' hD.le
          _ = η * D * ρ * Ru := by ring
    · exfalso
      have h3' : (ζ * η + 1 - η) * Ru ≤ 1 * Ru := mul_le_mul_of_nonneg_right hαle hRu.le
      nlinarith [hc4.2]
    · rw [uploadLatency_of_cond5 hc5]
  · push Not at h1
    by_cases h2 : Ru < RSu / ζ
    · by_cases h3 : Fu / ρ < (Ru - RSu) / (1 - ζ)
      · rw [optUploadLatency_row2 h1 h2 h3]
        exact interior_latency_le hD hρ hζ0 hζ1 hRu hRSu hFu hη0 hη1 h3
      · push Not at h3
        rw [optUploadLatency_row3 h1 h2 h3]
        rcases flowCond_exhaustive ρ ζ Ru RSu Fu η hη0 with hc1 | hc2 | hc3 | hc4 | hc5
        · rw [uploadLatency_of_cond1 hc1]
          apply ofReal_div_le_ofReal_div hRu (by positivity) hRSu
          have h2' : RSu ≤ (ζ * η + 1 - η) * Ru := by
            have := mul_le_mul_of_nonneg_left hc1.1 hζ0.le
            nlinarith [hc1.2.2.1]
          calc
            D * RSu ≤ D * ((ζ * η + 1 - η) * Ru) := mul_le_mul_of_nonneg_left h2' hD.le
            _ = D * (ζ * η + 1 - η) * Ru := by ring
        · rw [uploadLatency_of_cond2 hc2]
          by_cases hFu0 : Fu = 0
          · subst hFu0
            rw [ENNReal.ofReal_zero, ENNReal.div_zero]
            · exact le_top
            · exact (ENNReal.ofReal_pos.mpr (mul_pos (mul_pos hc2.2.2.2 hD) hρ)).ne'
          · have hFu_pos : 0 < Fu := lt_of_le_of_ne hFu (Ne.symm hFu0)
            apply ofReal_div_le_ofReal_div hRu (by positivity) hFu_pos
            have h1' := (div_le_iff₀ hρ).mp hc2.1
            have h2' : Fu ≤ η * ρ * Ru := by linarith
            calc
              D * Fu ≤ D * (η * ρ * Ru) := mul_le_mul_of_nonneg_left h2' hD.le
              _ = η * D * ρ * Ru := by ring
        · rw [uploadLatency_of_cond3 hc3]
          by_cases hFu0 : Fu = 0
          · subst hFu0
            rw [ENNReal.ofReal_zero, ENNReal.div_zero]
            · exact le_top
            · exact (ENNReal.ofReal_pos.mpr (mul_pos (mul_pos hc3.2.2 hD) hρ)).ne'
          · have hFu_pos : 0 < Fu := lt_of_le_of_ne hFu (Ne.symm hFu0)
            apply ofReal_div_le_ofReal_div hRu (by positivity) hFu_pos
            have h1' := (div_le_iff₀ hρ).mp hc3.1
            have h2' : Fu ≤ η * ρ * Ru := by linarith
            calc
              D * Fu ≤ D * (η * ρ * Ru) := mul_le_mul_of_nonneg_left h2' hD.le
              _ = η * D * ρ * Ru := by ring
        · rw [uploadLatency_of_cond4 hc4]
          apply ofReal_div_le_ofReal_div hRu (by positivity) hRSu
          calc
            D * RSu ≤ D * ((ζ * η + 1 - η) * Ru) := mul_le_mul_of_nonneg_left hc4.2 hD.le
            _ = D * (ζ * η + 1 - η) * Ru := by ring
        · rw [uploadLatency_of_cond5 hc5]
    · push Not at h2
      by_cases h3 : Fu / ρ < RSu / ζ
      · rw [optUploadLatency_row4 hζ0 hζ1 hRSu h2 h3]
        have hle : RSu / ζ ≤ (Ru - RSu) / (1 - ζ) := by
          rw [div_le_div_iff₀ hζ0 h1ζ]
          have := (div_le_iff₀ hζ0).mp h2
          nlinarith
        exact interior_latency_le hD hρ hζ0 hζ1 hRu hRSu hFu hη0 hη1 (lt_of_lt_of_le h3 hle)
      · push Not at h3
        rw [optUploadLatency_row56 hζ0 hζ1 hRSu h2 h3]
        have hRSu_le_zetaRu : RSu ≤ ζ * Ru := by
          have := (div_le_iff₀ hζ0).mp h2
          linarith
        have hRSu_le_zetaFu : RSu ≤ ζ * (Fu / ρ) := by
          have := (div_le_iff₀ hζ0).mp h3
          linarith
        have hFu_pos : 0 < Fu := by
          have h1' : 0 < RSu / ζ := div_pos hRSu hζ0
          have h2' : 0 < Fu / ρ := lt_of_lt_of_le h1' h3
          exact (div_pos_iff.mp h2').elim (fun h ↦ h.1)
            (fun h ↦ False.elim (not_lt_of_ge hρ.le h.2))
        rcases flowCond_exhaustive ρ ζ Ru RSu Fu η hη0 with hc1 | hc2 | hc3 | hc4 | hc5
        · rw [uploadLatency_of_cond1 hc1]
          apply ofReal_div_le_ofReal_div hRSu (by positivity) hRSu
          have h2' : ζ * RSu ≤ (ζ * η + 1 - η) * RSu :=
            mul_le_mul_of_nonneg_right hαge hRSu.le
          calc
            ζ * D * RSu = D * (ζ * RSu) := by ring
            _ ≤ D * ((ζ * η + 1 - η) * RSu) := mul_le_mul_of_nonneg_left h2' hD.le
            _ = D * (ζ * η + 1 - η) * RSu := by ring
        · rw [uploadLatency_of_cond2 hc2]
          apply ofReal_div_le_ofReal_div hRSu (by positivity) hFu_pos
          have h1'' := (lt_div_iff₀ hαpos).mp hc2.2.1
          have h4' : Fu / ρ * ζ ≤ Fu / ρ * (ζ * η + 1 - η) :=
            mul_le_mul_of_nonneg_left hαge (div_nonneg hFu hρ.le)
          have h5' : Fu * ζ ≤ Fu / ρ * ζ * ρ := by
            field_simp [hρ.ne']
            linarith
          have h2' : ζ * Fu ≤ η * ρ * RSu := by nlinarith
          calc
            ζ * D * Fu = D * (ζ * Fu) := by ring
            _ ≤ D * (η * ρ * RSu) := mul_le_mul_of_nonneg_left h2' hD.le
            _ = η * D * ρ * RSu := by ring
        · rw [uploadLatency_of_cond3 hc3]
          exfalso
          nlinarith [hc3.2.1]
        · rw [uploadLatency_of_cond4 hc4]
          apply ofReal_div_le_ofReal_div hRSu (by positivity) hRSu
          have h2' : ζ * RSu ≤ (ζ * η + 1 - η) * RSu :=
            mul_le_mul_of_nonneg_right hαge hRSu.le
          calc
            ζ * D * RSu = D * (ζ * RSu) := by ring
            _ ≤ D * ((ζ * η + 1 - η) * RSu) := mul_le_mul_of_nonneg_left h2' hD.le
            _ = D * (ζ * η + 1 - η) * RSu := by ring
        · rw [uploadLatency_of_cond5 hc5]
          exfalso
          nlinarith [hc5.2]

/-- Theorem 1 (second inequality, Eq. `(9)`): `optEta` minimizes minimum required EIH storage
over `0 ≤ η ≤ 1`. -/
theorem minStorage_optEta_le {D ρ ζ Ru RSu Fu η : ℝ}
    (hD : 0 < D) (hρ : 0 < ρ) (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hRu : 0 < Ru) (hRSu : 0 < RSu) (hFu : 0 ≤ Fu)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    optMinStorage D ρ ζ Ru RSu Fu ≤ minStorage D ρ ζ Ru RSu Fu η := by
  have h1ζ : 0 < 1 - ζ := sub_pos.mpr hζ1
  have hαge : ζ ≤ ζ * η + 1 - η := alpha_ge_zeta hζ1 hη1
  by_cases h1 : Ru < RSu
  · rw [optMinStorage_row1 h1]
    rcases flowCond_exhaustive ρ ζ Ru RSu Fu η hη0 with hc1 | hc2 | hc3 | hc4 | hc5
    · rw [minStorage_of_cond1 hc1]
      apply div_nonneg _ hRu.le
      apply mul_nonneg hD.le
      have h3' : ζ * (Fu / ρ) ≤ 1 * (η * Ru) :=
        mul_le_mul hζ1.le hc1.1 (div_nonneg hFu hρ.le) zero_le_one
      linarith [hc1.2.2.1]
    · rw [minStorage_of_cond2 hc2]
      apply div_nonneg _ hRu.le
      apply mul_nonneg hD.le
      have h3' : ζ * (Fu / ρ) ≤ 1 * (η * Ru) :=
        mul_le_mul hζ1.le hc2.1 (div_nonneg hFu hρ.le) zero_le_one
      linarith [hc2.2.2.1]
    · rw [minStorage_of_cond3 hc3]
      exact div_nonneg (mul_nonneg hD.le (sub_nonneg.mpr hc3.1)) hRu.le
    · rw [minStorage_of_cond4 hc4]
      exact div_nonneg (mul_nonneg hD.le (sub_nonneg.mpr hc4.2)) hRu.le
    · rw [minStorage_of_cond5 hc5]
  · push Not at h1
    by_cases h2 : Ru < RSu / ζ
    · by_cases h3 : Fu / ρ < (Ru - RSu) / (1 - ζ)
      · rw [optMinStorage_row2 h1 h2 h3]
        exact interior_storage_le hD hζ1 hRu hFu hρ hη0 h3
      · push Not at h3
        rw [optMinStorage_row3 h1 h2 h3]
        rcases flowCond_exhaustive ρ ζ Ru RSu Fu η hη0 with hc1 | hc2 | hc3 | hc4 | hc5
        · rw [minStorage_of_cond1 hc1]
          apply div_nonneg _ hRu.le
          apply mul_nonneg hD.le
          have h1' : (Ru - RSu) / (1 - ζ) ≤ η * Ru := le_trans h3 hc1.1
          have h1'' : Ru - RSu ≤ η * Ru * (1 - ζ) := (div_le_iff₀ h1ζ).mp h1'
          have hzero : (ζ * (Fu / ρ) + (1 - η) * Ru - RSu) +
              (η * Ru * (1 - ζ) - (Ru - RSu)) + ζ * (η * Ru - Fu / ρ) = 0 := by ring
          have hp1 : 0 ≤ ζ * (Fu / ρ) + (1 - η) * Ru - RSu := sub_nonneg.mpr hc1.2.2.1
          have hp2 : 0 ≤ η * Ru * (1 - ζ) - (Ru - RSu) := sub_nonneg.mpr h1''
          have hp3 : 0 ≤ ζ * (η * Ru - Fu / ρ) :=
            mul_nonneg hζ0.le (sub_nonneg.mpr hc1.1)
          have hA0 : η * Ru - Fu / ρ = 0 := by nlinarith
          have hC0 : η * Ru * (1 - ζ) - (Ru - RSu) = 0 := by linarith
          exact le_of_eq (by
            calc
              (0 : ℝ) = (1 - ζ) * (η * Ru - Fu / ρ) - (η * Ru * (1 - ζ) - (Ru - RSu)) := by
                rw [hA0, hC0]
                ring
              _ = Ru - RSu - (1 - ζ) * (Fu / ρ) := by ring)
        · rw [minStorage_of_cond2 hc2]
          apply div_nonneg _ hRu.le
          apply mul_nonneg hD.le
          have h1' : (Ru - RSu) / (1 - ζ) ≤ η * Ru := le_trans h3 hc2.1
          have h1'' : Ru - RSu ≤ η * Ru * (1 - ζ) := (div_le_iff₀ h1ζ).mp h1'
          have hzero : (ζ * (Fu / ρ) + (1 - η) * Ru - RSu) +
              (η * Ru * (1 - ζ) - (Ru - RSu)) + ζ * (η * Ru - Fu / ρ) = 0 := by ring
          have hp1 : 0 ≤ ζ * (Fu / ρ) + (1 - η) * Ru - RSu := sub_nonneg.mpr hc2.2.2.1
          have hp2 : 0 ≤ η * Ru * (1 - ζ) - (Ru - RSu) := sub_nonneg.mpr h1''
          have hp3 : 0 ≤ ζ * (η * Ru - Fu / ρ) :=
            mul_nonneg hζ0.le (sub_nonneg.mpr hc2.1)
          have hA0 : η * Ru - Fu / ρ = 0 := by nlinarith
          have hC0 : η * Ru * (1 - ζ) - (Ru - RSu) = 0 := by linarith
          exact le_of_eq (by
            calc
              (0 : ℝ) = (1 - ζ) * (η * Ru - Fu / ρ) - (η * Ru * (1 - ζ) - (Ru - RSu)) := by
                rw [hA0, hC0]
                ring
              _ = Ru - RSu - (1 - ζ) * (Fu / ρ) := by ring)
        · rw [minStorage_of_cond3 hc3]
          exact div_nonneg (mul_nonneg hD.le (sub_nonneg.mpr hc3.1)) hRu.le
        · rw [minStorage_of_cond4 hc4]
          exact div_nonneg (mul_nonneg hD.le (sub_nonneg.mpr hc4.2)) hRu.le
        · rw [minStorage_of_cond5 hc5]
    · push Not at h2
      by_cases h3 : Fu / ρ < RSu / ζ
      · rw [optMinStorage_row4 hζ0 hζ1 hRSu h2 h3]
        have hle : RSu / ζ ≤ (Ru - RSu) / (1 - ζ) := by
          rw [div_le_div_iff₀ hζ0 h1ζ]
          have := (div_le_iff₀ hζ0).mp h2
          nlinarith
        exact interior_storage_le hD hζ1 hRu hFu hρ hη0 (lt_of_lt_of_le h3 hle)
      · push Not at h3
        have hRSu_le_zetaRu : RSu ≤ ζ * Ru := by
          have := (div_le_iff₀ hζ0).mp h2
          linarith
        have hRSu_le_zetaFu : RSu ≤ ζ * (Fu / ρ) := by
          have := (div_le_iff₀ hζ0).mp h3
          linarith
        by_cases h4 : Fu / ρ < Ru
        · rw [optMinStorage_row5 hζ0 hζ1 hRSu h2 h3 h4]
          rcases flowCond_exhaustive ρ ζ Ru RSu Fu η hη0 with hc1 | hc2 | hc3 | hc4 | hc5
          · rw [minStorage_of_cond1 hc1]
          · rw [minStorage_of_cond2 hc2]
          · rw [minStorage_of_cond3 hc3]
            apply div_le_div_of_nonneg_right _ hRu.le
            apply mul_le_mul_of_nonneg_left _ hD.le
            nlinarith [hc3.2.1]
          · rw [minStorage_of_cond4 hc4]
            apply div_le_div_of_nonneg_right _ hRu.le
            apply mul_le_mul_of_nonneg_left _ hD.le
            rcases hc4.1 with hlt | heq
            · nlinarith
            · rw [heq]
              have : 0 ≤ (1 - ζ) * (Fu / ρ) :=
                mul_nonneg h1ζ.le (div_nonneg hFu hρ.le)
              nlinarith
          · rw [minStorage_of_cond5 hc5]
            exfalso
            nlinarith [hc5.2]
        · push Not at h4
          rw [optMinStorage_row6 hζ0 hζ1 hRSu h2 h3 h4]
          rcases flowCond_exhaustive ρ ζ Ru RSu Fu η hη0 with hc1 | hc2 | hc3 | hc4 | hc5
          · rw [minStorage_of_cond1 hc1]
            apply div_le_div_of_nonneg_right _ hRu.le
            apply mul_le_mul_of_nonneg_left _ hD.le
            have hle1 : Fu / ρ ≤ Ru := le_trans hc1.1 (mul_le_of_le_one_left hRu.le hη1)
            have heq : Fu / ρ = Ru := le_antisymm hle1 h4
            rw [heq]
            linarith
          · rw [minStorage_of_cond2 hc2]
            apply div_le_div_of_nonneg_right _ hRu.le
            apply mul_le_mul_of_nonneg_left _ hD.le
            have hle1 : Fu / ρ ≤ Ru := le_trans hc2.1 (mul_le_of_le_one_left hRu.le hη1)
            have heq : Fu / ρ = Ru := le_antisymm hle1 h4
            rw [heq]
            linarith
          · rw [minStorage_of_cond3 hc3]
            exfalso
            nlinarith [hc3.2.1]
          · rw [minStorage_of_cond4 hc4]
            apply div_le_div_of_nonneg_right _ hRu.le
            apply mul_le_mul_of_nonneg_left _ hD.le
            nlinarith
          · rw [minStorage_of_cond5 hc5]
            exfalso
            nlinarith [hc5.2]

/-- **Theorem 1** (`\label{theo 0}`, Eqs. `(8)`–`(9)`): for given `(R_u, R_u^S, F_u)`,
`η_u^opt = optEta` lies in `[0, 1]` and simultaneously minimizes both overall uploading latency
`T_u` and minimum required storage `V_u` over all `0 ≤ η_u ≤ 1`. -/
theorem optimal_data_scheduling {D ρ ζ Ru RSu Fu : ℝ}
    (hD : 0 < D) (hρ : 0 < ρ) (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hRu : 0 < Ru) (hRSu : 0 < RSu) (hFu : 0 ≤ Fu) :
    optEta ρ ζ Ru RSu Fu ∈ Icc (0 : ℝ) 1 ∧
      (∀ η : ℝ, 0 ≤ η → η ≤ 1 →
        uploadLatency D ρ ζ Ru RSu Fu (optEta ρ ζ Ru RSu Fu) ≤
          uploadLatency D ρ ζ Ru RSu Fu η ∧
        minStorage D ρ ζ Ru RSu Fu (optEta ρ ζ Ru RSu Fu) ≤
          minStorage D ρ ζ Ru RSu Fu η) := by
  refine ⟨optEta_mem_Icc hρ hζ0 hζ1 hRu hRSu hFu, fun η hη0 hη1 ↦ ?_⟩
  rw [uploadLatency_optEta_eq hD hρ hζ0 hζ1 hRu hRSu hFu,
    minStorage_optEta_eq hD hρ hζ0 hζ1 hRu hRSu hFu]
  exact ⟨uploadLatency_optEta_le hD hρ hζ0 hζ1 hRu hRSu hFu hη0 hη1,
    minStorage_optEta_le hD hρ hζ0 hζ1 hRu hRSu hFu hη0 hη1⟩

end Papers.arxiv_2603_14812
