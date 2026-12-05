module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Nir, David Peleg, "Diameter-Free
   Distributed Frequency Control for Graph Coloring in the CONGEST Model", arXiv:2608.02920,
   https://arxiv.org/abs/2608.02920. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02920.Defs
public import CslibFrontier.Probability.MarkovChain.Basic
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Procedure `Slack_Greedy`: Algorithm 2, Progress, and Termination (Sections 4.1–4.2)

This module formalizes Algorithm 2 (`Slack_Greedy`) from Section 4 of `arXiv:2608.02920`, its
faithful `2T`-round synchronous `CONGEST` implementation (with `≤ Nat.clog 2 χ + 1` bits per edge
message), **Lemma 4.1** (`lem:slack-greedy-progress`), and **Corollary 4.2**
(`cor:slack-greedy-termination`).

**Lemma 4.3** (`lem:slack-greedy-frequency`) and **Remark 4.4** (`rem:budget`) live in
`Papers.arxiv_2608_02920.SlackGreedyFrequency`; **Remark 4.6**, **Theorem 4.5**,
**Corollaries 4.7–4.9**, and **Theorem B** live in
`Papers.arxiv_2608_02920.SlackGreedyResults`.

## Main definitions

* `Papers.arxiv_2608_02920.paletteSlack`, `Papers.arxiv_2608_02920.slackP`,
  `Papers.arxiv_2608_02920.slackTheta`, `Papers.arxiv_2608_02920.slackT`,
  `Papers.arxiv_2608_02920.slackMu`, `Papers.arxiv_2608_02920.slackRprop`,
  `Papers.arxiv_2608_02920.slackPsi`: parameters of Algorithm 2 (Eqs. 14, 15, 19, 20).
* `Papers.arxiv_2608_02920.partialAllowedColors`, `Papers.arxiv_2608_02920.uncoloredDeg`,
  `Papers.arxiv_2608_02920.slackVertexProp`, `Papers.arxiv_2608_02920.slackGreedyAccept`,
  `Papers.arxiv_2608_02920.slackGreedyChain`: one iteration of Algorithm 2.
* `Papers.arxiv_2608_02920.SlackLocalState`, `Papers.arxiv_2608_02920.slackGreedyProtocol`:
  faithful `2T`-round `CONGEST` implementation of Algorithm 2 with `Nat.clog 2 χ + 1`-bit messages.

## Main results

* `Papers.arxiv_2608_02920.slackGreedyProtocol_hasBandwidthLe`,
  `Papers.arxiv_2608_02920.slackGreedyProtocol_run_eq`: exact bit complexity and transition
  equivalence of the `2T`-round `CONGEST` protocol.
* `Papers.arxiv_2608_02920.isProperPartialColoring_slackGreedyAccept`,
  `Papers.arxiv_2608_02920.slack_greedy_progress`: **Lemma 4.1** (`lem:slack-greedy-progress`).
* `Papers.arxiv_2608_02920.slack_greedy_uncolored_prob_le`,
  `Papers.arxiv_2608_02920.slack_greedy_termination`: **Corollary 4.2**
  (`cor:slack-greedy-termination`).
-/

public section

namespace Papers.arxiv_2608_02920

open scoped ENNReal
open Cslib.Probability Cslib.Probability.PMF Cslib.Probability.MarkovChain

/-! ### Algorithm 2 Parameters (Sections 4.1 and 4.3) -/

/-- Palette slack `s = χ - Δ` (Section 4.1). -/
def paletteSlack (Δ χ : ℕ) : ℕ :=
  χ - Δ

/-- Activation probability `p = min {1, χ / (2 Δ)}` (Eq. `eq:slack-parameters`). -/
noncomputable def slackP (Δ χ : ℕ) : ℝ :=
  min 1 ((χ : ℝ) / (2 * (Δ : ℝ)))

/-- One-iteration remaining-uncolored bound `θ = 1 - p + p² Δ / χ` (Eq. `eq:slack-parameters`). -/
noncomputable def slackTheta (Δ χ : ℕ) : ℝ :=
  1 - slackP Δ χ + (slackP Δ χ) ^ 2 * (Δ : ℝ) / (χ : ℝ)

/-- Predetermined iteration count `T = ⌈(λ + 3) ln n / ln(1 / θ)⌉₊`
(Eq. `eq:slack-iteration-count`). -/
noncomputable def slackT (n Δ χ : ℕ) (lam : ℝ) : ℕ :=
  ⌈(lam + 3) * Real.log (n : ℝ) / Real.log (1 / slackTheta Δ χ)⌉₊

/-- Deterministic proposal budget `μ_{p, χ} = p n T / (χ - Δ)` (Eq. `eq:slack-cap-parameters`). -/
noncomputable def slackMu (n Δ χ : ℕ) (lam : ℝ) : ℝ :=
  slackP Δ χ * (n : ℝ) * (slackT n Δ χ lam : ℝ) / ((χ : ℝ) - (Δ : ℝ))

/-- Proposal-tail exponent `R_prop = (λ + 3) ln n + ln χ` (Eq. `eq:slack-cap-parameters`). -/
noncomputable def slackRprop (n χ : ℕ) (lam : ℝ) : ℝ :=
  (lam + 3) * Real.log (n : ℝ) + Real.log (χ : ℝ)

/-- Explicit frequency cap
`Ψ_{p, χ} = min {n, ⌈μ_{p,χ} + √(2 μ_{p,χ} R_prop) + 2 R_prop / 3⌉₊}`
(Eq. `eq:slack-frequency-cap`). -/
noncomputable def slackPsi (n Δ χ : ℕ) (lam : ℝ) : ℕ :=
  min n ⌈slackMu n Δ χ lam +
    Real.sqrt (2 * slackMu n Δ χ lam * slackRprop n χ lam) +
    2 * slackRprop n χ lam / 3⌉₊

/-- Formula for `paletteSlack Δ χ`. -/
theorem paletteSlack_eq (Δ χ : ℕ) : paletteSlack Δ χ = χ - Δ := by
  rw [paletteSlack]

/-- Formula for `slackT n Δ χ lam`. -/
theorem slackT_eq (n Δ χ : ℕ) (lam : ℝ) :
    slackT n Δ χ lam =
      ⌈(lam + 3) * Real.log (n : ℝ) / Real.log (1 / slackTheta Δ χ)⌉₊ := by
  rw [slackT]

/-- Formula for `slackMu n Δ χ lam`. -/
theorem slackMu_eq (n Δ χ : ℕ) (lam : ℝ) :
    slackMu n Δ χ lam =
      slackP Δ χ * (n : ℝ) * (slackT n Δ χ lam : ℝ) / ((χ : ℝ) - (Δ : ℝ)) := by
  rw [slackMu]

/-- Formula for `slackRprop n χ lam`. -/
theorem slackRprop_eq (n χ : ℕ) (lam : ℝ) :
    slackRprop n χ lam = (lam + 3) * Real.log (n : ℝ) + Real.log (χ : ℝ) := by
  rw [slackRprop]

/-- Formula for `slackPsi n Δ χ lam`. -/
theorem slackPsi_eq (n Δ χ : ℕ) (lam : ℝ) :
    slackPsi n Δ χ lam =
      min n ⌈slackMu n Δ χ lam +
        Real.sqrt (2 * slackMu n Δ χ lam * slackRprop n χ lam) +
        2 * slackRprop n χ lam / 3⌉₊ := by
  rw [slackPsi]

/-- Positivity `0 < slackP Δ χ` for `1 ≤ Δ < χ`. -/
theorem slackP_pos {Δ χ : ℕ} (hΔ : 1 ≤ Δ) (hχ : Δ < χ) : 0 < slackP Δ χ := by
  rw [slackP]
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ
  have hχpos : (0 : ℝ) < (χ : ℝ) := by exact_mod_cast (by omega : 0 < χ)
  exact lt_min zero_lt_one (by positivity)

/-- Nonnegativity `0 ≤ slackP Δ χ` for `1 ≤ Δ < χ`. -/
theorem slackP_nonneg {Δ χ : ℕ} (hΔ : 1 ≤ Δ) (hχ : Δ < χ) : 0 ≤ slackP Δ χ :=
  (slackP_pos hΔ hχ).le

/-- Nonnegativity of `slackMu n Δ χ lam` for `1 ≤ Δ < χ`. -/
theorem slackMu_nonneg {n Δ χ : ℕ} {lam : ℝ} (hΔ : 1 ≤ Δ) (hχ : Δ < χ) :
    0 ≤ slackMu n Δ χ lam := by
  rw [slackMu]
  have hp0 : 0 ≤ slackP Δ χ := slackP_nonneg hΔ hχ
  have hs : 0 < (χ : ℝ) - (Δ : ℝ) := by
    have : (Δ : ℝ) < (χ : ℝ) := by exact_mod_cast hχ
    linarith
  positivity

/-- Nonnegativity of `slackRprop n χ lam` for `1 ≤ n`, `1 ≤ χ`, and `1 ≤ lam`. -/
theorem slackRprop_nonneg {n χ : ℕ} {lam : ℝ} (hn : 1 ≤ n) (hχ : 1 ≤ χ) (hlam : 1 ≤ lam) :
    0 ≤ slackRprop n χ lam := by
  rw [slackRprop]
  have h1 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have h2 : 0 ≤ Real.log (χ : ℝ) := Real.log_nonneg (by exact_mod_cast hχ)
  nlinarith

/-- Upper bound `slackPsi n Δ χ lam ≤ n`. -/
theorem slackPsi_le_left (n Δ χ : ℕ) (lam : ℝ) : slackPsi n Δ χ lam ≤ n := by
  rw [slackPsi]
  exact min_le_left _ _

/-- Upper bound `slackPsi n Δ χ lam ≤ 2 μ + (7 / 6) R_prop + 1` using
`√(2 μ R) ≤ μ + R / 2`. -/
theorem slackPsi_le_linear {n Δ χ : ℕ} {lam : ℝ} (hn : 1 ≤ n) (hΔ : 1 ≤ Δ) (hχ : Δ < χ)
    (hlam : 1 ≤ lam) :
    (slackPsi n Δ χ lam : ℝ) ≤
      2 * slackMu n Δ χ lam + 7 * slackRprop n χ lam / 6 + 1 := by
  have hμ0 : 0 ≤ slackMu n Δ χ lam := slackMu_nonneg hΔ hχ
  have hR0 : 0 ≤ slackRprop n χ lam := slackRprop_nonneg hn (by omega) hlam
  have hsqrt : Real.sqrt (2 * slackMu n Δ χ lam * slackRprop n χ lam) ≤
      slackMu n Δ χ lam + slackRprop n χ lam / 2 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith [sq_nonneg (slackMu n Δ χ lam - slackRprop n χ lam / 2)]
  let A := slackMu n Δ χ lam +
    Real.sqrt (2 * slackMu n Δ χ lam * slackRprop n χ lam) +
    2 * slackRprop n χ lam / 3
  have hA0 : 0 ≤ A := by positivity
  have hle_ceil : (slackPsi n Δ χ lam : ℝ) ≤ (⌈A⌉₊ : ℝ) := by
    exact_mod_cast (show slackPsi n Δ χ lam ≤ ⌈A⌉₊ by rw [slackPsi]; exact min_le_right _ _)
  have hceil : (⌈A⌉₊ : ℝ) ≤ A + 1 := (Nat.ceil_lt_add_one hA0).le
  dsimp only [A] at hceil
  linarith

/-- Upper bound `slackP Δ χ ≤ 1`. -/
theorem slackP_le_one (Δ χ : ℕ) : slackP Δ χ ≤ 1 := by
  rw [slackP]
  exact min_le_left _ _

/-- Upper bound `slackP Δ χ ≤ χ / (2 Δ)`. -/
theorem slackP_le_ratio (Δ χ : ℕ) : slackP Δ χ ≤ (χ : ℝ) / (2 * (Δ : ℝ)) := by
  rw [slackP]
  exact min_le_right _ _

/-- Exact piecewise formula for `slackTheta Δ χ` when `1 ≤ Δ < χ`:
if `χ < 2 Δ` then `θ = 1 - χ / (4 Δ)`, else `θ = Δ / χ`. -/
theorem slackTheta_cases {Δ χ : ℕ} (hΔ : 1 ≤ Δ) (hχ : Δ < χ) :
    (χ < 2 * Δ → slackTheta Δ χ = 1 - (χ : ℝ) / (4 * (Δ : ℝ))) ∧
      (2 * Δ ≤ χ → slackTheta Δ χ = (Δ : ℝ) / (χ : ℝ)) := by
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ
  have hχpos : (0 : ℝ) < (χ : ℝ) := by exact_mod_cast (by omega : 0 < χ)
  constructor
  · intro hlt
    have hle : (χ : ℝ) / (2 * (Δ : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast hlt.le
    rw [slackTheta, slackP, min_eq_right hle]
    field_simp
    ring
  · intro hge
    have hle : 1 ≤ (χ : ℝ) / (2 * (Δ : ℝ)) := by
      rw [one_le_div (by positivity)]
      exact_mod_cast hge
    rw [slackTheta, slackP, min_eq_left hle]
    ring

/-- Strict range `0 < slackTheta Δ χ < 3 / 4` whenever `1 ≤ Δ < χ` (Section 4.1). -/
theorem slackTheta_bounds {Δ χ : ℕ} (hΔ : 1 ≤ Δ) (hχ : Δ < χ) :
    0 < slackTheta Δ χ ∧ slackTheta Δ χ < 3 / 4 := by
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ
  have hχpos : (0 : ℝ) < (χ : ℝ) := by exact_mod_cast (by omega : 0 < χ)
  obtain ⟨hlt_eq, hge_eq⟩ := slackTheta_cases hΔ hχ
  by_cases hlt : χ < 2 * Δ
  · rw [hlt_eq hlt]
    have h1 : (Δ : ℝ) < (χ : ℝ) := by exact_mod_cast hχ
    have h2 : (χ : ℝ) < 2 * (Δ : ℝ) := by exact_mod_cast hlt
    constructor
    · have : (χ : ℝ) / (4 * (Δ : ℝ)) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    · have : 1 / 4 < (χ : ℝ) / (4 * (Δ : ℝ)) := by
        rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
      linarith
  · push Not at hlt
    rw [hge_eq hlt]
    have h2 : 2 * (Δ : ℝ) ≤ (χ : ℝ) := by exact_mod_cast hlt
    refine ⟨by positivity, ?_⟩
    rw [div_lt_div_iff₀ hχpos (by norm_num)]
    linarith

/-- Lower bound `1 - slackTheta Δ χ ≥ slackP Δ χ / 2` (used in Remark 4.4). -/
theorem one_sub_slackTheta_ge_half_p {Δ χ : ℕ} (hΔ : 1 ≤ Δ) (hχ : Δ < χ) :
    slackP Δ χ / 2 ≤ 1 - slackTheta Δ χ := by
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ
  have hχpos : (0 : ℝ) < (χ : ℝ) := by exact_mod_cast (by omega : 0 < χ)
  have hp0 : 0 ≤ slackP Δ χ := slackP_nonneg hΔ hχ
  have hpr : slackP Δ χ * (Δ : ℝ) / (χ : ℝ) ≤ 1 / 2 := by
    have h1 : slackP Δ χ ≤ (χ : ℝ) / (2 * (Δ : ℝ)) := slackP_le_ratio Δ χ
    rw [div_le_iff₀ hχpos]
    have h2 : slackP Δ χ * (2 * (Δ : ℝ)) ≤ (χ : ℝ) := (le_div_iff₀ (by positivity)).mp h1
    linarith
  rw [slackTheta]
  have hrew : 1 - (1 - slackP Δ χ + (slackP Δ χ) ^ 2 * (Δ : ℝ) / (χ : ℝ)) =
      slackP Δ χ * (1 - slackP Δ χ * (Δ : ℝ) / (χ : ℝ)) := by ring
  rw [hrew]
  nlinarith

/-- Decay bound `θ ^ T ≤ n^{-(λ + 3)}` for `n ≥ 2`, `1 ≤ Δ < χ`, and `λ ≥ 1`. -/
theorem slackTheta_pow_slackT_le {n Δ χ : ℕ} {lam : ℝ} (hn : 2 ≤ n) (hΔ : 1 ≤ Δ)
    (hχ : Δ < χ) (_hlam : 1 ≤ lam) :
    slackTheta Δ χ ^ slackT n Δ χ lam ≤ (n : ℝ) ^ (-(lam + 3)) := by
  obtain ⟨hθ0, hθ34⟩ := slackTheta_bounds hΔ hχ
  have hθ1 : slackTheta Δ χ < 1 := hθ34.trans (by norm_num)
  have hinv_gt1 : 1 < 1 / slackTheta Δ χ := by rw [one_lt_div hθ0]; exact hθ1
  have hlog_pos : 0 < Real.log (1 / slackTheta Δ χ) := Real.log_pos hinv_gt1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hceil : (lam + 3) * Real.log (n : ℝ) / Real.log (1 / slackTheta Δ χ) ≤
      (slackT n Δ χ lam : ℝ) := Nat.le_ceil _
  have hmul : (lam + 3) * Real.log (n : ℝ) ≤
      (slackT n Δ χ lam : ℝ) * Real.log (1 / slackTheta Δ χ) :=
    (div_le_iff₀ hlog_pos).mp hceil
  have hlog_inv : Real.log (1 / slackTheta Δ χ) = -Real.log (slackTheta Δ χ) := by
    rw [one_div, Real.log_inv]
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hθ0, Real.rpow_def_of_pos hn_pos]
  apply Real.exp_le_exp.mpr
  rw [hlog_inv] at hmul
  nlinarith

/-- Uniform logarithmic bound on `slackT` (Eq. `eq:slack-T-asymptotic`):
`T ≤ C_T * (λ + 1) * lg n` for every `n ≥ 2`, `1 ≤ Δ < χ`, and `λ ≥ 1`, with absolute constant
`C_T = 2 * ln 2 / ln (4 / 3) + 1`. -/
theorem slackT_le_asymptotic {n Δ χ : ℕ} {lam : ℝ} (hn : 2 ≤ n) (hΔ : 1 ≤ Δ)
    (hχ : Δ < χ) (hlam : 1 ≤ lam) :
    (slackT n Δ χ lam : ℝ) ≤
      (2 * Real.log 2 / Real.log (4 / 3) + 1) * ((lam + 1) * lg (n : ℝ)) := by
  obtain ⟨hθ0, hθ34⟩ := slackTheta_bounds hΔ hχ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog43 : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have hinv_ge : (4 / 3 : ℝ) ≤ 1 / slackTheta Δ χ := by
    rw [le_div_iff₀ hθ0]; linarith
  have hlog_ge : Real.log (4 / 3) ≤ Real.log (1 / slackTheta Δ χ) :=
    Real.log_le_log (by norm_num) hinv_ge
  have hlog_pos : 0 < Real.log (1 / slackTheta Δ χ) := lt_of_lt_of_le hlog43 hlog_ge
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
  have hlg_ge : 1 ≤ lg (n : ℝ) := one_le_lg_of_two_le hn
  have hlog_eq : Real.log (n : ℝ) = Real.log 2 * lg (n : ℝ) := by
    rw [lg_eq_log_div, mul_div_cancel₀ _ hlog2.ne']
  have hceil : (slackT n Δ χ lam : ℝ) ≤
      (lam + 3) * Real.log (n : ℝ) / Real.log (1 / slackTheta Δ χ) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hdiv_le : (lam + 3) * Real.log (n : ℝ) / Real.log (1 / slackTheta Δ χ) ≤
      (lam + 3) * Real.log (n : ℝ) / Real.log (4 / 3) :=
    div_le_div_of_nonneg_left (by positivity) hlog43 hlog_ge
  have hlam3 : lam + 3 ≤ 2 * (lam + 1) := by linarith
  have h1le : (1 : ℝ) ≤ (lam + 1) * lg (n : ℝ) := by nlinarith
  calc (slackT n Δ χ lam : ℝ)
      ≤ (lam + 3) * Real.log (n : ℝ) / Real.log (4 / 3) + 1 := by linarith
    _ ≤ (2 * (lam + 1)) * (Real.log 2 * lg (n : ℝ)) / Real.log (4 / 3) +
          (lam + 1) * lg (n : ℝ) := by
        rw [hlog_eq]
        have hstep : (lam + 3) * (Real.log 2 * lg (n : ℝ)) / Real.log (4 / 3) ≤
            2 * (lam + 1) * (Real.log 2 * lg (n : ℝ)) / Real.log (4 / 3) := by
          rw [div_le_div_iff_of_pos_right hlog43]
          have hnn : 0 ≤ Real.log 2 * lg (n : ℝ) := by positivity
          nlinarith
        linarith
    _ = (2 * Real.log 2 / Real.log (4 / 3) + 1) * ((lam + 1) * lg (n : ℝ)) := by ring

/-! ### One Iteration of Algorithm 2 (`Slack_Greedy`) -/

/-- Locally available palette `P_t(v) = [χ] \ {φ(u) | u ∈ N(v) \ U}` for vertex `v` under a
partial coloring `φ` (Algorithm 2). -/
def partialAllowedColors {V : Type*} [Fintype V] {χ : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : V → Option (Fin χ)) (v : V) : Finset (Fin χ) :=
  Finset.univ.filter fun c => ∀ u : V, G.Adj v u → φ u ≠ some c

/-- Membership characterization of `partialAllowedColors`. -/
theorem mem_partialAllowedColors {V : Type*} [Fintype V] {χ : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] {φ : V → Option (Fin χ)} {v : V} {c : Fin χ} :
    c ∈ partialAllowedColors G φ v ↔ ∀ u : V, G.Adj v u → φ u ≠ some c := by
  simp [partialAllowedColors]

/-- Uncolored degree `deg_U(v) = |N(v) ∩ U|` of vertex `v` under partial coloring `φ`. -/
def uncoloredDeg {V : Type*} [Fintype V] {χ : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : V → Option (Fin χ)) (v : V) : ℕ :=
  ((G.neighborFinset v).filter fun u => φ u = none).card

/-- Bound `uncoloredDeg G φ v ≤ G.maxDegree`. -/
theorem uncoloredDeg_le_maxDegree {V : Type*} [Fintype V] {χ : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (φ : V → Option (Fin χ)) (v : V) :
    uncoloredDeg G φ v ≤ G.maxDegree :=
  (Finset.card_filter_le _ _).trans
    ((G.card_neighborFinset_eq_degree v).le.trans (G.degree_le_maxDegree v))

/-- Available palette lower bound (Eq. `eq:slack-available`):
`a_v = |P_t(v)| ≥ s + deg_U(v)` where `s = χ - Δ` (for `Δ ≤ χ`). -/
theorem card_partialAllowedColors_ge {V : Type*} [Fintype V] {χ : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (hχ : G.maxDegree ≤ χ) (φ : V → Option (Fin χ)) (v : V) :
    paletteSlack G.maxDegree χ + uncoloredDeg G φ v ≤ (partialAllowedColors G φ v).card := by
  classical
  set Ncol := (G.neighborFinset v).filter fun u => (φ u).isSome
  set Nuncol := (G.neighborFinset v).filter fun u => φ u = none
  have hpart : Ncol.card + Nuncol.card = G.degree v := by
    have hdisj : Disjoint Ncol Nuncol := by
      rw [Finset.disjoint_left]
      intro u h1 h2
      have ha := (Finset.mem_filter.mp h1).2
      have hb := (Finset.mem_filter.mp h2).2
      simp [hb] at ha
    have hunion : Ncol ∪ Nuncol = G.neighborFinset v := by
      ext u
      simp only [Ncol, Nuncol, Finset.mem_union, Finset.mem_filter]
      cases φ u <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, G.card_neighborFinset_eq_degree v]
  -- Every excluded color is realized by some colored neighbor `u ∈ Ncol`.
  set excl : Finset (Fin χ) := Finset.univ \ partialAllowedColors G φ v
  have hexcl_le : excl.card ≤ Ncol.card := by
    have hsub : excl ⊆ Ncol.biUnion fun u => (φ u).toFinset := by
      intro c hc
      rw [Finset.mem_sdiff, mem_partialAllowedColors] at hc
      have hnot := hc.2
      push Not at hnot
      obtain ⟨u, hvu, hu_eq⟩ := hnot
      refine Finset.mem_biUnion.mpr ⟨u, ?_, by simp [hu_eq]⟩
      exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hvu, by simp [hu_eq]⟩
    calc excl.card ≤ (Ncol.biUnion fun u => (φ u).toFinset).card := Finset.card_le_card hsub
      _ ≤ ∑ u ∈ Ncol, (φ u).toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ Ncol, 1 := Finset.sum_le_sum fun u _ => by cases φ u <;> simp
      _ = Ncol.card := by simp
  have hcard_add : (partialAllowedColors G φ v).card + excl.card = χ := by
    have hsub : partialAllowedColors G φ v ⊆ Finset.univ := Finset.subset_univ _
    have h := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at h
    change excl.card + (partialAllowedColors G φ v).card = χ at h
    omega
  have hdeg_le : G.degree v ≤ G.maxDegree := G.degree_le_maxDegree v
  rw [paletteSlack, uncoloredDeg]
  change χ - G.maxDegree + Nuncol.card ≤ (partialAllowedColors G φ v).card
  omega

/-- Nonemptiness of `partialAllowedColors G φ v` whenever `Δ < χ`. -/
theorem partialAllowedColors_nonempty {V : Type*} [Fintype V] {χ : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (hχ : G.maxDegree < χ) (φ : V → Option (Fin χ)) (v : V) :
    (partialAllowedColors G φ v).Nonempty := by
  rw [← Finset.card_pos]
  have h := card_partialAllowedColors_ge G hχ.le φ v
  rw [paletteSlack] at h
  omega

/-- Single-vertex proposal distribution in one iteration of Algorithm 2:
- already colored vertices (`(φ v).isSome`) emit `none` with probability `1`;
- uncolored vertices (`φ v = none`) emit `none` with probability `1 - p` and emit `some c` with
  probability `p / |P_t(v)|` for each `c ∈ P_t(v)`. -/
noncomputable def slackVertexProp {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (χ : ℕ) (hχ : G.maxDegree < χ)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (φ : V → Option (Fin χ)) (v : V) :
    PMF (Option (Fin χ)) :=
  PMF.ofFintype
    (fun o : Option (Fin χ) =>
      match o with
      | none => if (φ v).isSome then 1 else ENNReal.ofReal (1 - p)
      | some c =>
        if φ v = none ∧ c ∈ partialAllowedColors G φ v then
          ENNReal.ofReal p * ((partialAllowedColors G φ v).card : ℝ≥0∞)⁻¹
        else 0)
    (by
      rw [Fintype.sum_option]
      cases hφ : φ v with
      | some c₀ =>
        simp only [Option.isSome_some, ↓reduceIte, reduceCtorEq, false_and, Finset.sum_const_zero,
          add_zero]
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, true_and,
          ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hfilt : (Finset.univ.filter fun c => c ∈ partialAllowedColors G φ v) =
            partialAllowedColors G φ v := by ext c; simp
        rw [hfilt]
        have hne : ((partialAllowedColors G φ v).card : ℝ≥0∞) ≠ 0 :=
          Nat.cast_ne_zero.mpr (partialAllowedColors_nonempty G hχ φ v).card_pos.ne'
        have htop : ((partialAllowedColors G φ v).card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
        rw [← mul_assoc, mul_comm ((partialAllowedColors G φ v).card : ℝ≥0∞) (ENNReal.ofReal p),
          mul_assoc, ENNReal.mul_inv_cancel hne htop, mul_one,
          ← ENNReal.ofReal_add (by linarith) hp0, sub_add_cancel, ENNReal.ofReal_one])

/-- Mass of `slackVertexProp` at `some c`. -/
theorem slackVertexProp_some {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (χ : ℕ) (hχ : G.maxDegree < χ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (φ : V → Option (Fin χ)) (v : V) (c : Fin χ) :
    slackVertexProp G χ hχ p hp0 hp1 φ v (some c) =
      if φ v = none ∧ c ∈ partialAllowedColors G φ v then
        ENNReal.ofReal p * ((partialAllowedColors G φ v).card : ℝ≥0∞)⁻¹
      else 0 := by
  rw [slackVertexProp]
  rfl

/-- Mass of `slackVertexProp` at `none`. -/
theorem slackVertexProp_none {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (χ : ℕ) (hχ : G.maxDegree < χ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (φ : V → Option (Fin χ)) (v : V) :
    slackVertexProp G χ hχ p hp0 hp1 φ v none =
      if (φ v).isSome then 1 else ENNReal.ofReal (1 - p) := by
  rw [slackVertexProp]
  rfl

/-- Real-valued probability that vertex `v` proposes color `c` under `slackVertexProp` is at most
`p / (χ - Δ)`. -/
theorem slackVertexProp_some_toReal_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {χ : ℕ} (hχ : G.maxDegree < χ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (φ : V → Option (Fin χ)) (v : V) (c : Fin χ) :
    (slackVertexProp G χ hχ p hp0 hp1 φ v (some c)).toReal ≤
      p / ((χ : ℝ) - (G.maxDegree : ℝ)) := by
  rw [slackVertexProp_some]
  have hs_pos : 0 < (χ : ℝ) - (G.maxDegree : ℝ) := by
    have : (G.maxDegree : ℝ) < (χ : ℝ) := by exact_mod_cast hχ
    linarith
  split_ifs with h
  · rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp0, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ← div_eq_mul_inv]
    have hge : (χ : ℝ) - (G.maxDegree : ℝ) ≤ ((partialAllowedColors G φ v).card : ℝ) := by
      have hnat := card_partialAllowedColors_ge G hχ.le φ v
      rw [paletteSlack] at hnat
      have hcast : ((χ - G.maxDegree : ℕ) : ℝ) = (χ : ℝ) - (G.maxDegree : ℝ) :=
        Nat.cast_sub hχ.le
      have h1 : ((χ - G.maxDegree : ℕ) : ℝ) ≤ ((partialAllowedColors G φ v).card : ℝ) := by
        exact_mod_cast (by omega : χ - G.maxDegree ≤ (partialAllowedColors G φ v).card)
      linarith
    exact div_le_div_of_nonneg_left hp0 hs_pos hge
  · rw [ENNReal.toReal_zero]
    positivity

/-- Deterministic simultaneous acceptance rule for one iteration of Algorithm 2: already colored
vertices keep their color; an uncolored vertex `v` proposing `some c` adopts `some c` iff no
neighbor proposes `some c` (colored neighbors have `prop u = none`). -/
def slackGreedyAccept {V : Type*} [Fintype V] {χ : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : V → Option (Fin χ)) (prop : V → Option (Fin χ)) (v : V) : Option (Fin χ) :=
  match φ v with
  | some c => some c
  | none =>
    match prop v with
    | none => none
    | some c => if ∀ u : V, G.Adj v u → prop u ≠ some c then some c else none

/-- One-iteration Markov chain of Algorithm 2 on partial colorings `V → Option (Fin χ)`. -/
noncomputable def slackGreedyChain {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (χ : ℕ) (hχ : G.maxDegree < χ)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : MarkovChain (V → Option (Fin χ)) where
  step φ := (pi fun v : V => slackVertexProp G χ hχ p hp0 hp1 φ v).map (slackGreedyAccept G φ)

/-- Step formula for `slackGreedyChain`. -/
theorem slackGreedyChain_step_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (χ : ℕ) (hχ : G.maxDegree < χ)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (φ : V → Option (Fin χ)) :
    (slackGreedyChain G χ hχ p hp0 hp1).step φ =
      (pi fun v : V => slackVertexProp G χ hχ p hp0 hp1 φ v).map (slackGreedyAccept G φ) := by
  rw [slackGreedyChain]

/-- Monotonicity of coloring: once a vertex is colored `some c`, `slackGreedyAccept` keeps it
colored `some c`. -/
theorem slackGreedyAccept_of_some {V : Type*} [Fintype V] {χ : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] {φ prop : V → Option (Fin χ)} {v : V} {c : Fin χ} (h : φ v = some c) :
    slackGreedyAccept G φ prop v = some c := by
  simp [slackGreedyAccept, h]

/-- Acceptance rule at an uncolored vertex `v` (`φ v = none`). -/
theorem slackGreedyAccept_of_none {V : Type*} [Fintype V] {χ : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] {φ prop : V → Option (Fin χ)} {v : V} (h : φ v = none) :
    slackGreedyAccept G φ prop v =
      match prop v with
      | none => none
      | some c => if ∀ u : V, G.Adj v u → prop u ≠ some c then some c else none := by
  rw [slackGreedyAccept, h]
  rfl

/-! ### Faithful `2T`-Round `CONGEST` Implementation of Algorithm 2 -/

/-- Persistent local vertex state in the `2T`-round `CONGEST` implementation of Algorithm 2:
- `color`: the vertex's current color (`none` while uncolored);
- `pending`: color newly adopted in the proposal round (broadcast in the announcement round);
- `nbrColors`: colors learned from colored neighbors via prior announcement rounds. -/
@[ext]
structure SlackLocalState (χ : ℕ) where
  /-- Current color of the vertex (`none` if uncolored). -/
  color : Option (Fin χ)
  /-- Newly accepted color to announce in the second round of the iteration. -/
  pending : Option (Fin χ)
  /-- Set of colors known to be held by already-colored neighbors. -/
  nbrColors : Finset (Fin χ)
  deriving DecidableEq

/-- Initial local state for Algorithm 2: every vertex is uncolored with no known neighbor colors. -/
def slackInitState {V : Type*} (χ : ℕ) : V → SlackLocalState χ :=
  fun _ => ⟨none, none, ∅⟩

/-- Local per-vertex proposal distribution computed solely from `SlackLocalState`: if uncolored
and `Finset.univ \ st.nbrColors` is nonempty, propose uniformly from it with probability `p`,
else emit `none`. -/
private noncomputable def slackLocalRand {χ : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (st : SlackLocalState χ) : PMF (Option (Fin χ)) :=
  if h : st.color = none ∧ (Finset.univ \ st.nbrColors).Nonempty then
    let Pset := Finset.univ \ st.nbrColors
    PMF.ofFintype
      (fun o : Option (Fin χ) =>
        match o with
        | none => ENNReal.ofReal (1 - p)
        | some c => if c ∈ Pset then ENNReal.ofReal p * (Pset.card : ℝ≥0∞)⁻¹ else 0)
      (by
        rw [Fintype.sum_option]
        simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hfilt : (Finset.univ.filter fun c => c ∈ Pset) = Pset := by ext c; simp
        rw [hfilt]
        have hne : (Pset.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr h.2.card_pos.ne'
        have htop : (Pset.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
        rw [← mul_assoc, mul_comm (Pset.card : ℝ≥0∞) (ENNReal.ofReal p), mul_assoc,
          ENNReal.mul_inv_cancel hne htop, mul_one, ← ENNReal.ofReal_add (by linarith) hp0,
          sub_add_cancel, ENNReal.ofReal_one])
  else PMF.pure none

/-- Round 1 of an Algorithm 2 iteration (proposal and local conflict test). -/
private noncomputable def slackProposalRound {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (χ : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    CongestRound G (SlackLocalState χ) (Option (Fin χ)) (Option (Fin χ)) where
  randDist := slackLocalRand p hp0 hp1
  send _ r := r
  encode := encodeOptionFin
  encode_injective := encodeOptionFin_injective χ
  update v st r recv :=
    match st.color with
    | some c => ⟨some c, none, st.nbrColors⟩
    | none =>
      match r with
      | none => ⟨none, none, st.nbrColors⟩
      | some c =>
        if ∀ u : V, G.Adj v u → recv u ≠ some c then
          ⟨some c, some c, st.nbrColors⟩
        else ⟨none, none, st.nbrColors⟩
  update_local v st r m₁ m₂ hloc := by
    cases st.color with
    | some c => rfl
    | none =>
      cases r with
      | none => rfl
      | some c =>
        have hiff : (∀ u : V, G.Adj v u → m₁ u ≠ some c) ↔
            (∀ u : V, G.Adj v u → m₂ u ≠ some c) :=
          forall_congr' fun u => imp_congr_right fun hu => by rw [hloc u hu]
        simp only [hiff]

/-- Round 2 of an Algorithm 2 iteration (acceptance announcement and local neighbor-palette
update). -/
private noncomputable def slackAnnounceRound {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (χ : ℕ) :
    CongestRound G (SlackLocalState χ) (Option (Fin χ)) (Option (Fin χ)) where
  randDist _ := PMF.pure none
  send st _ := st.pending
  encode := encodeOptionFin
  encode_injective := encodeOptionFin_injective χ
  update v st _ recv :=
    ⟨st.color, none,
      st.nbrColors ∪ (G.neighborFinset v).biUnion fun u => (recv u).toFinset⟩
  update_local v st _ m₁ m₂ hloc := by
    congr 2
    refine Finset.biUnion_congr rfl fun u hu => ?_
    rw [hloc u ((SimpleGraph.mem_neighborFinset G _ _).mp hu)]

/-- **Algorithm 2 (`Slack_Greedy`)** as a synchronous randomized `CONGEST` protocol running for
`2 * T` rounds (`T = slackT n Δ χ lam`) with at most `Nat.clog 2 χ + 1` bits per edge message. -/
noncomputable def slackGreedyProtocol {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (χ : ℕ) (hΔ : 1 ≤ G.maxDegree) (hχ : G.maxDegree < χ) (lam : ℝ) :
    CongestProtocol G (SlackLocalState χ) (Option (Fin χ)) (Option (Fin χ)) (Option (Fin χ)) where
  rounds := 2 * slackT (Fintype.card V) G.maxDegree χ lam
  round t :=
    if t.val % 2 = 0 then
      slackProposalRound G χ (slackP G.maxDegree χ)
        (slackP_nonneg hΔ hχ) (slackP_le_one G.maxDegree χ)
    else
      slackAnnounceRound G χ
  output st := st.color

/-- Exact round count of `slackGreedyProtocol`: `2 * slackT n Δ χ lam`. -/
theorem slackGreedyProtocol_rounds {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (χ : ℕ) (hΔ : 1 ≤ G.maxDegree) (hχ : G.maxDegree < χ) (lam : ℝ) :
    (slackGreedyProtocol G χ hΔ hχ lam).rounds =
      2 * slackT (Fintype.card V) G.maxDegree χ lam := by
  rw [slackGreedyProtocol]

/-- Bandwidth bound of `slackGreedyProtocol`: every edge message uses at most `Nat.clog 2 χ + 1`
bits. -/
theorem slackGreedyProtocol_hasBandwidthLe {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (χ : ℕ) (hΔ : 1 ≤ G.maxDegree) (hχ : G.maxDegree < χ) (lam : ℝ) :
    (slackGreedyProtocol G χ hΔ hχ lam).HasBandwidthLe (Nat.clog 2 χ + 1) := by
  rw [CongestProtocol.hasBandwidthLe_iff]
  intro t
  rw [CongestRound.hasMsgBitsLe_iff]
  intro st r
  dsimp only [slackGreedyProtocol]
  split_ifs <;> exact length_encodeOptionFin_le _

/-- Canonical synced `SlackLocalState` configuration determined by a partial coloring `φ`. -/
private def syncLocalState {V : Type*} [Fintype V] {χ : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (φ : V → Option (Fin χ)) (v : V) : SlackLocalState χ :=
  ⟨φ v, none, (G.neighborFinset v).biUnion fun u => (φ u).toFinset⟩

/-- Exact transition equivalence: running `slackGreedyProtocol` for `2 * T` rounds produces the
identical output distribution as `T` iterations of `slackGreedyChain`. -/
theorem slackGreedyProtocol_run_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (χ : ℕ) (hΔ : 1 ≤ G.maxDegree) (hχ : G.maxDegree < χ) (lam : ℝ) :
    let p := slackP G.maxDegree χ
    let C := slackGreedyChain G χ hχ p (slackP_nonneg hΔ hχ) (slackP_le_one G.maxDegree χ)
    (slackGreedyProtocol G χ hΔ hχ lam).run (slackInitState χ) =
      ((C ^ slackT (Fintype.card V) G.maxDegree χ lam) (fun _ => none)) := by
  classical
  intro p C
  set T := slackT (Fintype.card V) G.maxDegree χ lam
  set proto := slackGreedyProtocol G χ hΔ hχ lam
  have hp0 : 0 ≤ p := slackP_nonneg hΔ hχ
  have hp1 : p ≤ 1 := slackP_le_one G.maxDegree χ
  -- Helper: on a synced state `syncLocalState G φ`, `slackLocalRand` equals `slackVertexProp`.
  have hrand_eq : ∀ (φ : V → Option (Fin χ)) (v : V),
      slackLocalRand p hp0 hp1 (syncLocalState G φ v) = slackVertexProp G χ hχ p hp0 hp1 φ v := by
    intro φ v
    have hpset : Finset.univ \ (syncLocalState G φ v).nbrColors = partialAllowedColors G φ v := by
      ext c
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, syncLocalState, Finset.mem_biUnion,
        SimpleGraph.mem_neighborFinset, Option.mem_toFinset, Option.mem_def, not_exists, not_and,
        mem_partialAllowedColors]
    ext o
    dsimp only [slackLocalRand]
    cases hφ : φ v with
    | some c₀ =>
      have hnot : ¬ ((syncLocalState G φ v).color = none ∧
          (Finset.univ \ (syncLocalState G φ v).nbrColors).Nonempty) := by
        simp [syncLocalState, hφ]
      rw [dite_eq_right hnot]
      cases o with
      | none => rw [PMF.pure_apply_self, slackVertexProp_none]; simp [hφ]
      | some c => rw [PMF.pure_apply_of_ne _ _ (by simp), slackVertexProp_some]; simp [hφ]
    | none =>
      have hcond : (syncLocalState G φ v).color = none ∧
          (Finset.univ \ (syncLocalState G φ v).nbrColors).Nonempty := by
        refine ⟨by simp [syncLocalState, hφ], ?_⟩
        rw [hpset]
        exact partialAllowedColors_nonempty G hχ φ v
      rw [dite_eq_left hcond]
      cases o with
      | none =>
        rw [slackVertexProp_none]; simp [hφ]
      | some c =>
        rw [slackVertexProp_some]
        change (if c ∈ Finset.univ \ (syncLocalState G φ v).nbrColors then
            ENNReal.ofReal p * ((Finset.univ \ (syncLocalState G φ v).nbrColors).card : ℝ≥0∞)⁻¹
          else 0) = _
        simp only [hpset, hφ, true_and]
  -- Two consecutive rounds (proposal + announcement) map `syncLocalState G φ` to
  -- `(C.step φ).map (syncLocalState G)`.
  have htwo_rounds : ∀ (φ : V → Option (Fin χ)),
      ((slackProposalRound G χ p hp0 hp1).step (syncLocalState G φ)).bind
        (slackAnnounceRound G χ).step =
      (C.step φ).map (syncLocalState G) := by
    intro φ
    rw [CongestRound.step_eq, PMF.bind_map, slackGreedyChain_step_eq, PMF.map_comp]
    have hpi : (pi fun v : V => (slackProposalRound G χ p hp0 hp1).randDist
          (syncLocalState G φ v)) =
        pi fun v : V => slackVertexProp G χ hχ p hp0 hp1 φ v := by
      congr 1; funext v; exact hrand_eq φ v
    rw [hpi]
    change (pi fun v : V => slackVertexProp G χ hχ p hp0 hp1 φ v).bind (fun r =>
        (slackAnnounceRound G χ).step _) =
      (pi fun v : V => slackVertexProp G χ hχ p hp0 hp1 φ v).bind (fun r =>
        PMF.pure (syncLocalState G (slackGreedyAccept G φ r)))
    congr 1
    funext r
    rw [CongestRound.step_eq]
    have hconst : (fun _ : V → Option (Fin χ) => fun v : V =>
        (slackAnnounceRound G χ).update v
          ((slackProposalRound G χ p hp0 hp1).update v (syncLocalState G φ v) (r v)
            fun u => (slackProposalRound G χ p hp0 hp1).send (syncLocalState G φ u) (r u))
          none
          fun u => (slackAnnounceRound G χ).send
            ((slackProposalRound G χ p hp0 hp1).update u (syncLocalState G φ u) (r u)
              fun w => (slackProposalRound G χ p hp0 hp1).send (syncLocalState G φ w) (r w))
            none) =
        fun _ => syncLocalState G (slackGreedyAccept G φ r) := by
      funext _ v
      apply SlackLocalState.ext
      · simp only [slackAnnounceRound, slackProposalRound, syncLocalState, slackGreedyAccept]
        cases φ v with
        | some c => rfl
        | none =>
          cases r v with
          | none => rfl
          | some c => dsimp only; split_ifs <;> rfl
      · rfl
      · simp only [slackAnnounceRound, slackProposalRound, syncLocalState, slackGreedyAccept]
        have hcol_eq : ∀ u : V,
            (match φ u with
              | some c => (⟨some c, none, (G.neighborFinset u).biUnion fun w => (φ w).toFinset⟩ :
                  SlackLocalState χ)
              | none =>
                match r u with
                | none => ⟨none, none, (G.neighborFinset u).biUnion fun w => (φ w).toFinset⟩
                | some c =>
                  if ∀ w : V, G.Adj u w → r w ≠ some c then
                    ⟨some c, some c, (G.neighborFinset u).biUnion fun w => (φ w).toFinset⟩
                  else
                    ⟨none, none,
                      (G.neighborFinset u).biUnion fun w => (φ w).toFinset⟩).pending.toFinset ∪
              (φ u).toFinset =
            (match φ u with
              | some c => some c
              | none =>
                match r u with
                | none => none
                | some c =>
                  if ∀ w : V, G.Adj u w → r w ≠ some c then some c else none).toFinset := by
          intro u
          cases φ u with
          | some c => simp
          | none =>
            cases r u with
            | none => simp
            | some c => dsimp only; split_ifs <;> simp
        ext c
        simp only [Finset.mem_union, Finset.mem_biUnion]
        have hlhs : (match φ v with
            | some c₀ => (⟨some c₀, none, (G.neighborFinset v).biUnion fun u => (φ u).toFinset⟩ :
                SlackLocalState χ)
            | none =>
              match r v with
              | none => ⟨none, none, (G.neighborFinset v).biUnion fun u => (φ u).toFinset⟩
              | some c₀ =>
                if ∀ u : V, G.Adj v u → r u ≠ some c₀ then
                  ⟨some c₀, some c₀, (G.neighborFinset v).biUnion fun u => (φ u).toFinset⟩
                else ⟨none, none, (G.neighborFinset v).biUnion fun u => (φ u).toFinset⟩).nbrColors =
            (G.neighborFinset v).biUnion fun u => (φ u).toFinset := by
          cases φ v with
          | some c₀ => rfl
          | none => cases r v with | none => rfl | some c₀ => dsimp only; split_ifs <;> rfl
        rw [hlhs, Finset.mem_biUnion]
        constructor
        · rintro (⟨u, hu, hc⟩ | ⟨u, hu, hc⟩)
          · refine ⟨u, hu, ?_⟩
            rw [← hcol_eq u]; exact Finset.mem_union_right _ hc
          · refine ⟨u, hu, ?_⟩
            rw [← hcol_eq u]; exact Finset.mem_union_left _ hc
        · rintro ⟨u, hu, hc⟩
          rw [← hcol_eq u, Finset.mem_union] at hc
          rcases hc with h1 | h2
          · exact Or.inr ⟨u, hu, h1⟩
          · exact Or.inl ⟨u, hu, h2⟩
    have hmap_eq : ((pi fun _ : V => (PMF.pure (none : Option (Fin χ)))).map fun q v =>
        (slackAnnounceRound G χ).update v
          ((slackProposalRound G χ p hp0 hp1).update v (syncLocalState G φ v) (r v)
            fun u => (slackProposalRound G χ p hp0 hp1).send (syncLocalState G φ u) (r u))
          (q v)
          fun u => (slackAnnounceRound G χ).send
            ((slackProposalRound G χ p hp0 hp1).update u (syncLocalState G φ u) (r u)
              fun w => (slackProposalRound G χ p hp0 hp1).send (syncLocalState G φ w) (r w))
            (q u)) = PMF.pure (syncLocalState G (slackGreedyAccept G φ r)) := by
      have hsupp : ∀ q ∈ (pi fun _ : V => PMF.pure (none : Option (Fin χ))).support,
          (fun v : V =>
            (slackAnnounceRound G χ).update v
              ((slackProposalRound G χ p hp0 hp1).update v (syncLocalState G φ v) (r v)
                fun u => (slackProposalRound G χ p hp0 hp1).send (syncLocalState G φ u) (r u))
              (q v)
              fun u => (slackAnnounceRound G χ).send
                ((slackProposalRound G χ p hp0 hp1).update u (syncLocalState G φ u) (r u)
                  fun w => (slackProposalRound G χ p hp0 hp1).send (syncLocalState G φ w) (r w))
                (q u)) = syncLocalState G (slackGreedyAccept G φ r) := by
        intro q hq
        have hq_none : ∀ u, q u = none := fun u => by
          simpa using (mem_support_pi_iff _ _).mp hq u
        simpa only [hq_none] using congrFun hconst q
      rw [map_congr_on_support _ _ _ hsupp]
      exact PMF.map_const _ _
    exact hmap_eq
  -- Induct over `k ≤ T` iterations (`2 * k` CONGEST rounds).
  have hprefix : ∀ k : ℕ, (hk : k ≤ T) →
      proto.runPrefix (slackInitState χ) (2 * k)
        (show 2 * k ≤ proto.rounds by dsimp only [proto, slackGreedyProtocol]; omega) =
        ((C ^ k) (fun _ => none)).map (syncLocalState G) := by
    intro k
    induction k with
    | zero =>
      intro _
      change proto.runPrefix (slackInitState χ) 0 (Nat.zero_le _) =
        ((C ^ 0) (fun _ => none)).map (syncLocalState G)
      rw [CongestProtocol.runPrefix_zero, pow_zero]
      have hinit : slackInitState χ = syncLocalState G (fun _ : V => (none : Option (Fin χ))) := by
        funext v
        apply SlackLocalState.ext
        · rfl
        · rfl
        · ext c; simp [slackInitState, syncLocalState]
      rw [hinit]
      change PMF.pure _ = (PMF.pure _).map (syncLocalState G)
      rw [PMF.pure_map]
    | succ k ih =>
      intro hk
      have hk1 : 2 * k + 1 ≤ proto.rounds := by
        dsimp only [proto, slackGreedyProtocol]; omega
      have hk2 : 2 * k + 2 ≤ proto.rounds := by
        dsimp only [proto, slackGreedyProtocol]; omega
      have hstep : proto.runPrefix (slackInitState χ) (2 * (k + 1)) hk2 =
          ((proto.runPrefix (slackInitState χ) (2 * k) (Nat.le_of_succ_le hk1)).bind
            (proto.round ⟨2 * k, hk1⟩).step).bind
            (proto.round ⟨2 * k + 1, hk2⟩).step := by
        have h1 := CongestProtocol.runPrefix_succ proto (slackInitState χ) (2 * k + 1) hk2
        have h2 := CongestProtocol.runPrefix_succ proto (slackInitState χ) (2 * k) hk1
        exact h1.trans (by rw [h2])
      rw [hstep, ih (Nat.le_of_succ_le hk), PMF.bind_bind, PMF.bind_map, pow_succ_apply,
        PMF.map_bind]
      have hr0 : proto.round ⟨2 * k, hk1⟩ = slackProposalRound G χ p hp0 hp1 := by
        dsimp only [proto, slackGreedyProtocol]
        exact ite_eq_left (by omega)
      have hr1 : proto.round ⟨2 * k + 1, hk2⟩ = slackAnnounceRound G χ := by
        dsimp only [proto, slackGreedyProtocol]
        exact ite_eq_right (by omega)
      rw [hr0, hr1]
      congr 1
      funext φ
      exact htwo_rounds φ
  rw [CongestProtocol.run_eq]
  have hrun := hprefix T le_rfl
  change (proto.runPrefix (slackInitState χ) (2 * T) le_rfl).map (fun st v => proto.output (st v)) =
    (C ^ T) (fun _ => none)
  rw [hrun, PMF.map_comp]
  have hid : ((fun st v => proto.output (st v)) ∘ syncLocalState G) = id := by
    funext φ v; rfl
  rw [hid, PMF.map_id]

/-! ### Lemma 4.1 (Progress & Properness) and Corollary 4.2 (Termination) -/

/-- **Lemma 4.1, properness invariant (`lem:slack-greedy-progress`)**: If `φ` is a proper partial
coloring and every active uncolored vertex proposes a color from `P_t(v)` (while colored vertices
propose `none`), then `slackGreedyAccept G φ prop` is a proper partial coloring. -/
theorem isProperPartialColoring_slackGreedyAccept {V : Type*} [Fintype V] {χ : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] {φ prop : V → Option (Fin χ)}
    (hφ : IsProperPartialColoring G φ)
    (hvalid : ∀ v c, prop v = some c → φ v = none ∧ c ∈ partialAllowedColors G φ v) :
    IsProperPartialColoring G (slackGreedyAccept G φ prop) := by
  rw [isProperPartialColoring_iff] at hφ ⊢
  intro u v huv c hu hv
  simp only [slackGreedyAccept] at hu hv
  cases hφu : φ u with
  | some cu =>
    rw [hφu] at hu
    have hcu : cu = c := Option.some.inj hu
    rw [hcu] at hφu
    cases hφv : φ v with
    | some cv =>
      rw [hφv] at hv
      have hcv : cv = c := Option.some.inj hv
      rw [hcv] at hφv
      exact hφ u v huv c hφu hφv
    | none =>
      rw [hφv] at hv
      cases hpv : prop v with
      | none => rw [hpv] at hv; cases hv
      | some cv =>
        rw [hpv] at hv
        dsimp only at hv
        by_cases hok : ∀ w : V, G.Adj v w → prop w ≠ some cv
        · rw [ite_eq_left hok] at hv
          have hcv : cv = c := Option.some.inj hv
          rw [hcv] at hpv
          have hall := (hvalid v c hpv).2
          exact (mem_partialAllowedColors.mp hall) u huv.symm hφu
        · rw [ite_eq_right hok] at hv; cases hv
  | none =>
    rw [hφu] at hu
    cases hpu : prop u with
    | none => rw [hpu] at hu; cases hu
    | some cu =>
      rw [hpu] at hu
      dsimp only at hu
      by_cases hoku : ∀ w : V, G.Adj u w → prop w ≠ some cu
      · rw [ite_eq_left hoku] at hu
        have hcu : cu = c := Option.some.inj hu
        rw [hcu] at hpu hoku
        cases hφv : φ v with
        | some cv =>
          rw [hφv] at hv
          have hcv : cv = c := Option.some.inj hv
          rw [hcv] at hφv
          have hall := (hvalid u c hpu).2
          exact (mem_partialAllowedColors.mp hall) v huv hφv
        | none =>
          rw [hφv] at hv
          cases hpv : prop v with
          | none => rw [hpv] at hv; cases hv
          | some cv =>
            rw [hpv] at hv
            dsimp only at hv
            by_cases hokv : ∀ w : V, G.Adj v w → prop w ≠ some cv
            · rw [ite_eq_left hokv] at hv
              have hcv : cv = c := Option.some.inj hv
              rw [hcv] at hpv
              exact hoku v huv hpv
            · rw [ite_eq_right hokv] at hv; cases hv
      · rw [ite_eq_right hoku] at hu; cases hu

/-- Properness holds on the entire support of `(slackGreedyChain ... ^ t) (fun _ => none)`. -/
theorem isProperPartialColoring_of_mem_support_pow {V : Type*} [Fintype V] {χ : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (hχ : G.maxDegree < χ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℕ) {φ : V → Option (Fin χ)}
    (hmem : φ ∈ ((slackGreedyChain G χ hχ p hp0 hp1 ^ t) (fun _ => none)).support) :
    IsProperPartialColoring G φ := by
  induction t generalizing φ with
  | zero =>
    rw [pow_zero] at hmem
    have hEq : φ = fun _ => none := by simpa using hmem
    rw [hEq]
    exact isProperPartialColoring_none G
  | succ t ih =>
    rw [pow_succ_apply, PMF.mem_support_bind_iff] at hmem
    obtain ⟨ψ, hψ, hstep⟩ := hmem
    rw [slackGreedyChain_step_eq, PMF.mem_support_map_iff] at hstep
    obtain ⟨prop, hprop, rfl⟩ := hstep
    refine isProperPartialColoring_slackGreedyAccept (ih hψ) fun v c hvc => ?_
    have hv := (mem_support_pi_iff _ _).mp hprop v
    rw [PMF.mem_support_iff, hvc, slackVertexProp_some] at hv
    by_contra hnot
    exact hv (ite_eq_right hnot)

/-- **Lemma 4.1, one-iteration progress (`lem:slack-greedy-progress`)**: For any partial coloring
`φ` and any vertex `v` with `φ v = none`, the probability that `v` remains uncolored after one
iteration of `slackGreedyChain` is at most `1 - p + p² Δ / χ` (which equals `θ` when
`p = slackP Δ χ`). -/
theorem slack_greedy_progress {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {χ : ℕ} (hχ : G.maxDegree < χ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (φ : V → Option (Fin χ)) {v : V} (hv : φ v = none) :
    (((slackGreedyChain G χ hχ p hp0 hp1).step φ).toOuterMeasure
        {ψ : V → Option (Fin χ) | ψ v = none}).toReal ≤
      1 - p + p ^ 2 * (G.maxDegree : ℝ) / (χ : ℝ) := by
  classical
  set q := fun u : V => slackVertexProp G χ hχ p hp0 hp1 φ u
  set Pv := partialAllowedColors G φ v
  have hPv_ne : Pv.Nonempty := partialAllowedColors_nonempty G hχ φ v
  have hPv_pos : (0 : ℝ) < (Pv.card : ℝ) := by exact_mod_cast hPv_ne.card_pos
  have hχ_pos : (0 : ℝ) < (χ : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hχ
  -- Express the probability as an expectation over `prop ~ pi q`.
  have hprob_eq : (((slackGreedyChain G χ hχ p hp0 hp1).step φ).toOuterMeasure
        {ψ : V → Option (Fin χ) | ψ v = none}).toReal =
      ∑ prop : V → Option (Fin χ), (pi q prop).toReal *
        (if slackGreedyAccept G φ prop v = none then (1 : ℝ) else 0) := by
    rw [slackGreedyChain_step_eq, toOuterMeasure_toReal_eq_sum_ite, sum_map_mul]
    rfl
  rw [hprob_eq]
  -- Split off vertex `v`'s draw via `pi_bind_update`.
  rw [← pi_bind_update q v, sum_bind_mul]
  -- Bound the conditional probability of remaining uncolored given `prop v = o`.
  set Nuncol := (G.neighborFinset v).filter fun u => φ u = none
  have hcond : ∀ o : Option (Fin χ),
      ∑ prop : V → Option (Fin χ),
          (pi (Function.update q v (PMF.pure o)) prop).toReal *
            (if slackGreedyAccept G φ prop v = none then (1 : ℝ) else 0) ≤
        match o with
        | none => 1
        | some c => ∑ u ∈ Nuncol, (q u (some c)).toReal := by
    intro o
    set μo := pi (Function.update q v (PMF.pure o))
    cases o with
    | none =>
      calc ∑ prop : V → Option (Fin χ), (μo prop).toReal *
              (if slackGreedyAccept G φ prop v = none then (1 : ℝ) else 0)
          ≤ ∑ prop : V → Option (Fin χ), (μo prop).toReal * 1 :=
            Finset.sum_le_sum fun _ _ =>
              mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) ENNReal.toReal_nonneg
        _ = 1 := by simp [sum_toReal]
    | some c =>
      have hbad : ∀ prop ∈ μo.support, slackGreedyAccept G φ prop v = none →
          ∃ u ∈ Nuncol, prop u = some c := by
        intro prop hprop hnone
        have hrv : prop v = some c := by
          have := (mem_support_pi_iff _ _).mp hprop v
          simpa [Function.update_self] using this
        simp only [slackGreedyAccept, hv, hrv] at hnone
        by_contra hno
        push Not at hno
        have hok : ∀ u : V, G.Adj v u → prop u ≠ some c := by
          intro u hvu hpu
          have hu_supp := (mem_support_pi_iff _ _).mp hprop u
          have huv : u ≠ v := (G.ne_of_adj hvu).symm
          rw [Function.update_of_ne huv, PMF.mem_support_iff, hpu, slackVertexProp_some] at hu_supp
          have hφu : φ u = none := by
            by_contra hne
            exact hu_supp (ite_eq_right fun h => hne h.1)
          exact hno u (Finset.mem_filter.mpr
            ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hvu, hφu⟩) hpu
        rw [ite_eq_left hok] at hnone
        cases hnone
      calc ∑ prop : V → Option (Fin χ), (μo prop).toReal *
              (if slackGreedyAccept G φ prop v = none then (1 : ℝ) else 0)
          ≤ ∑ prop : V → Option (Fin χ), (μo prop).toReal *
              ∑ u ∈ Nuncol, (if prop u = some c then (1 : ℝ) else 0) := by
            refine Finset.sum_le_sum fun prop _ => ?_
            by_cases hprop : prop ∈ μo.support
            · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              split_ifs with h1
              · obtain ⟨u, hu, hpu⟩ := hbad prop hprop h1
                have hge := Finset.single_le_sum
                  (f := fun u' => if prop u' = some c then (1 : ℝ) else 0)
                  (fun _ _ => by split_ifs <;> norm_num) hu
                rwa [ite_eq_left hpu] at hge
              · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
            · rw [(PMF.apply_eq_zero_iff _ _).mpr hprop]; simp
        _ = ∑ u ∈ Nuncol, ∑ prop : V → Option (Fin χ), (μo prop).toReal *
              (if prop u = some c then (1 : ℝ) else 0) := by
            simp_rw [Finset.mul_sum]; exact Finset.sum_comm
        _ = ∑ u ∈ Nuncol, (q u (some c)).toReal := by
            refine Finset.sum_congr rfl fun u hu => ?_
            have huv : u ≠ v :=
              (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G _ _).mp
                (Finset.mem_filter.mp hu).1)).symm
            rw [sum_pi_mul_eval (Function.update q v (PMF.pure (some c))) u
              (fun a : Option (Fin χ) => if a = some c then (1 : ℝ) else 0),
              Function.update_of_ne huv]
            rw [Finset.sum_eq_single (some c)]
            · simp
            · intro b _ hb; simp [hb]
            · intro h; exact absurd (Finset.mem_univ _) h
  -- Average over `o ~ q v`.
  have hqv_none : (q v none).toReal = 1 - p := by
    dsimp only [q]
    rw [slackVertexProp_none, hv, Option.isSome_none, ite_eq_right (by decide),
      ENNReal.toReal_ofReal (by linarith)]
  have hqv_some_le : ∀ c : Fin χ, (q v (some c)).toReal ≤ p / (Pv.card : ℝ) := by
    intro c
    dsimp only [q]
    rw [slackVertexProp_some]
    split_ifs
    · rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp0, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, ← div_eq_mul_inv]
    · rw [ENNReal.toReal_zero]; positivity
  have hqu_sum_some : ∀ u ∈ Nuncol, ∑ c : Fin χ, (q u (some c)).toReal = p := by
    intro u hu
    have hφu : φ u = none := (Finset.mem_filter.mp hu).2
    have htot := sum_toReal (q u)
    rw [Fintype.sum_option] at htot
    have hnone : (q u none).toReal = 1 - p := by
      dsimp only [q]
      rw [slackVertexProp_none, hφu, Option.isSome_none, ite_eq_right (by decide),
        ENNReal.toReal_ofReal (by linarith)]
    linarith
  have havg : ∑ o : Option (Fin χ), (q v o).toReal *
        ∑ prop : V → Option (Fin χ), (pi (Function.update q v (PMF.pure o)) prop).toReal *
          (if slackGreedyAccept G φ prop v = none then (1 : ℝ) else 0) ≤
      1 - p + p ^ 2 * (Nuncol.card : ℝ) / (Pv.card : ℝ) := by
    calc _ ≤ ∑ o : Option (Fin χ), (q v o).toReal *
            (match o with | none => (1 : ℝ) | some c => ∑ u ∈ Nuncol, (q u (some c)).toReal) :=
          Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (hcond o) ENNReal.toReal_nonneg
      _ = (q v none).toReal * 1 +
            ∑ c : Fin χ, (q v (some c)).toReal * ∑ u ∈ Nuncol, (q u (some c)).toReal := by
          rw [Fintype.sum_option]
      _ = (1 - p) + ∑ u ∈ Nuncol, ∑ c : Fin χ, (q v (some c)).toReal * (q u (some c)).toReal := by
          rw [hqv_none, mul_one]
          congr 1
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ (1 - p) + ∑ u ∈ Nuncol, ∑ c : Fin χ, (p / (Pv.card : ℝ)) * (q u (some c)).toReal := by
          gcongr with u _ c _
          exact hqv_some_le c
      _ = (1 - p) + ∑ u ∈ Nuncol, (p / (Pv.card : ℝ)) * p := by
          congr 1
          refine Finset.sum_congr rfl fun u hu => ?_
          rw [← Finset.mul_sum, hqu_sum_some u hu]
      _ = 1 - p + p ^ 2 * (Nuncol.card : ℝ) / (Pv.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  refine havg.trans ?_
  -- Monotonicity of `x ↦ x / (s + x)` gives `deg_U(v) / a_v ≤ Δ / χ`.
  have hPv_ge : (paletteSlack G.maxDegree χ : ℝ) + (Nuncol.card : ℝ) ≤ (Pv.card : ℝ) := by
    exact_mod_cast card_partialAllowedColors_ge G hχ.le φ v
  have hs_pos : (0 : ℝ) < (paletteSlack G.maxDegree χ : ℝ) := by
    rw [paletteSlack]; exact_mod_cast (by omega : 0 < χ - G.maxDegree)
  have hs_add_Δ : (paletteSlack G.maxDegree χ : ℝ) + (G.maxDegree : ℝ) = (χ : ℝ) := by
    rw [paletteSlack]; exact_mod_cast Nat.sub_add_cancel hχ.le
  have hNuncol_le : (Nuncol.card : ℝ) ≤ (G.maxDegree : ℝ) := by
    exact_mod_cast uncoloredDeg_le_maxDegree G φ v
  have hfrac : (Nuncol.card : ℝ) / (Pv.card : ℝ) ≤ (G.maxDegree : ℝ) / (χ : ℝ) := by
    rw [div_le_div_iff₀ hPv_pos hχ_pos]
    have h1 : (Nuncol.card : ℝ) * (χ : ℝ) ≤
        (G.maxDegree : ℝ) * ((paletteSlack G.maxDegree χ : ℝ) + (Nuncol.card : ℝ)) := by
      rw [← hs_add_Δ]; nlinarith
    have h2 : (G.maxDegree : ℝ) * ((paletteSlack G.maxDegree χ : ℝ) + (Nuncol.card : ℝ)) ≤
        (G.maxDegree : ℝ) * (Pv.card : ℝ) :=
      mul_le_mul_of_nonneg_left hPv_ge (Nat.cast_nonneg _)
    linarith
  have hmul := mul_le_mul_of_nonneg_left hfrac (sq_nonneg p)
  have hrew1 : p ^ 2 * ((Nuncol.card : ℝ) / (Pv.card : ℝ)) =
      p ^ 2 * (Nuncol.card : ℝ) / (Pv.card : ℝ) := by ring
  have hrew2 : p ^ 2 * ((G.maxDegree : ℝ) / (χ : ℝ)) =
      p ^ 2 * (G.maxDegree : ℝ) / (χ : ℝ) := by ring
  linarith

/-- Multi-iteration geometric decay: after `t` iterations of Algorithm 2, any fixed vertex `v`
remains uncolored with probability at most `θ ^ t`. -/
theorem slack_greedy_uncolored_prob_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {χ : ℕ} (hΔ : 1 ≤ G.maxDegree) (hχ : G.maxDegree < χ)
    (t : ℕ) (v : V) :
    let p := slackP G.maxDegree χ
    let C := slackGreedyChain G χ hχ p (slackP_nonneg hΔ hχ) (slackP_le_one G.maxDegree χ)
    (((C ^ t) (fun _ => none)).toOuterMeasure {φ | φ v = none}).toReal ≤
      slackTheta G.maxDegree χ ^ t := by
  classical
  intro p C
  set θ := slackTheta G.maxDegree χ
  have hθ0 : 0 ≤ θ := (slackTheta_bounds hΔ hχ).1.le
  induction t with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by rw [ENNReal.ofReal_one]; exact toOuterMeasure_le_one _ _)
  | succ k ih =>
    rw [pow_succ_apply, pow_succ]
    have hexpand : ((((C ^ k) (fun _ => none)).bind C.step).toOuterMeasure
          {φ | φ v = none}).toReal =
        ∑ ψ : V → Option (Fin χ), (((C ^ k) (fun _ => none)) ψ).toReal *
          ((C.step ψ).toOuterMeasure {φ | φ v = none}).toReal := by
      rw [toOuterMeasure_toReal_eq_sum_ite, sum_bind_mul]
      refine Finset.sum_congr rfl fun ψ _ => ?_
      rw [toOuterMeasure_toReal_eq_sum_ite]
    rw [hexpand]
    have hstep_le : ∀ ψ : V → Option (Fin χ),
        ((C.step ψ).toOuterMeasure {φ | φ v = none}).toReal ≤
          if ψ v = none then θ else 0 := by
      intro ψ
      by_cases hψ : ψ v = none
      · rw [ite_eq_left hψ]
        exact slack_greedy_progress G hχ (slackP_nonneg hΔ hχ) (slackP_le_one G.maxDegree χ) ψ hψ
      · rw [ite_eq_right hψ]
        cases hψc : ψ v with
        | none => exact absurd hψc hψ
        | some c =>
          rw [toOuterMeasure_toReal_eq_sum_ite, slackGreedyChain_step_eq, sum_map_mul]
          have hzero : ∀ prop : V → Option (Fin χ),
              (if slackGreedyAccept G ψ prop ∈ {φ | φ v = none} then (1 : ℝ) else 0) = 0 :=
            fun prop => by
              simp only [Set.mem_ofPred_eq, slackGreedyAccept_of_some hψc, reduceCtorEq, ↓reduceIte]
          simp_rw [hzero, mul_zero, Finset.sum_const_zero]
          exact le_rfl
    calc ∑ ψ : V → Option (Fin χ), (((C ^ k) (fun _ => none)) ψ).toReal *
            ((C.step ψ).toOuterMeasure {φ | φ v = none}).toReal
        ≤ ∑ ψ : V → Option (Fin χ), (((C ^ k) (fun _ => none)) ψ).toReal *
            (if ψ v = none then θ else 0) :=
          Finset.sum_le_sum fun ψ _ =>
            mul_le_mul_of_nonneg_left (hstep_le ψ) ENNReal.toReal_nonneg
      _ = (∑ ψ : V → Option (Fin χ), (((C ^ k) (fun _ => none)) ψ).toReal *
            (if ψ v = none then (1 : ℝ) else 0)) * θ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ψ _ => ?_
          split_ifs <;> ring
      _ = (((C ^ k) (fun _ => none)).toOuterMeasure {φ | φ v = none}).toReal * θ := by
          rw [toOuterMeasure_toReal_eq_sum_ite]
          congr 1
      _ ≤ θ ^ k * θ := mul_le_mul_of_nonneg_right ih hθ0

/-- **Corollary 4.2 (`cor:slack-greedy-termination`)**: After `T = slackT n Δ χ lam` iterations,
Algorithm 2 colors every vertex (producing a full proper `χ`-coloring) with probability at least
`1 - n^{-(λ + 2)}`. -/
theorem slack_greedy_termination {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {χ : ℕ} {lam : ℝ} (hΔ : 1 ≤ G.maxDegree) (hχ : G.maxDegree < χ) (hlam : 1 ≤ lam) :
    let outPMF := (slackGreedyProtocol G χ hΔ hχ lam).run (slackInitState χ)
    1 - (Fintype.card V : ℝ) ^ (-(lam + 2)) ≤
      (outPMF.toOuterMeasure
        {φ : V → Option (Fin χ) |
          IsProperPartialColoring G φ ∧ ∀ v : V, (φ v).isSome}).toReal := by
  classical
  intro outPMF
  set n := Fintype.card V
  set p := slackP G.maxDegree χ
  set C := slackGreedyChain G χ hχ p (slackP_nonneg hΔ hχ) (slackP_le_one G.maxDegree χ)
  set T := slackT n G.maxDegree χ lam
  have hout : outPMF = (C ^ T) (fun _ => none) := slackGreedyProtocol_run_eq G χ hΔ hχ lam
  rw [hout]
  have hn2 : 2 ≤ n := card_verts_ge_two_of_maxDegree_pos G hΔ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set ν := (C ^ T) (fun _ => none)
  set E_good : Set (V → Option (Fin χ)) :=
    {φ | IsProperPartialColoring G φ ∧ ∀ v : V, (φ v).isSome}
  have hcomp_sum : (ν.toOuterMeasure E_good).toReal + (ν.toOuterMeasure E_goodᶜ).toReal = 1 := by
    have h1 : ν.toOuterMeasure E_good + ν.toOuterMeasure E_goodᶜ = 1 := by
      simp only [PMF.toOuterMeasure_apply, tsum_fintype, ← Finset.sum_add_distrib]
      have hpt : ∀ φ, E_good.indicator (⇑ν) φ + E_goodᶜ.indicator (⇑ν) φ = ν φ := fun φ => by
        by_cases h : φ ∈ E_good
        · rw [Set.indicator_of_mem h, Set.indicator_of_notMem (by simpa using h), add_zero]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_mem h, zero_add]
      simp_rw [hpt]
      have htsum := ν.tsum_coe
      rwa [tsum_fintype] at htsum
    have h2 := congrArg ENNReal.toReal h1
    rwa [ENNReal.toReal_add (toOuterMeasure_ne_top ν _) (toOuterMeasure_ne_top ν _),
      ENNReal.toReal_one] at h2
  have hbad_le : (ν.toOuterMeasure E_goodᶜ).toReal ≤ (n : ℝ) ^ (-(lam + 2)) := by
    have h1 : (ν.toOuterMeasure E_goodᶜ).toReal ≤
        ∑ v : V, (ν.toOuterMeasure {φ | φ v = none}).toReal := by
      rw [toOuterMeasure_toReal_eq_sum_ite]
      simp_rw [toOuterMeasure_toReal_eq_sum_ite]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun φ _ => ?_
      rw [← Finset.mul_sum]
      by_cases hsupp : φ ∈ ν.support
      · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        by_cases hc : φ ∈ E_goodᶜ
        · rw [ite_eq_left hc]
          have hprop : IsProperPartialColoring G φ :=
            isProperPartialColoring_of_mem_support_pow G hχ (slackP_nonneg hΔ hχ)
              (slackP_le_one G.maxDegree χ) T hsupp
          have hnot_all : ¬ ∀ v : V, (φ v).isSome := fun hall => hc ⟨hprop, hall⟩
          push Not at hnot_all
          obtain ⟨v, hv⟩ := hnot_all
          have hv_none : φ v = none := by cases h : φ v <;> simp [h] at hv ⊢
          have hge := Finset.single_le_sum
            (f := fun w : V => if φ w = none then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ v)
          rwa [ite_eq_left hv_none] at hge
        · rw [ite_eq_right hc]
          exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      · rw [(PMF.apply_eq_zero_iff _ _).mpr hsupp]; simp
    calc (ν.toOuterMeasure E_goodᶜ).toReal
        ≤ ∑ v : V, (ν.toOuterMeasure {φ | φ v = none}).toReal := h1
      _ ≤ ∑ _v : V, slackTheta G.maxDegree χ ^ T :=
          Finset.sum_le_sum fun v _ => slack_greedy_uncolored_prob_le G hΔ hχ T v
      _ = (n : ℝ) * slackTheta G.maxDegree χ ^ T := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (n : ℝ) ^ (-(lam + 3)) :=
          mul_le_mul_of_nonneg_left (slackTheta_pow_slackT_le hn2 hΔ hχ hlam) hn_pos.le
      _ = (n : ℝ) ^ (-(lam + 2)) := by
          conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hn_pos]
          congr 1; ring
  linarith

end Papers.arxiv_2608_02920
