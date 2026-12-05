module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Bienkowski, Julien Dallot, Dominik
   Danelski, Maciej Pacut, Stefan Schmid, "Competitive Transaction Admission in PCNs: Online
   Knapsack with Positive and Negative Items", arXiv:2604.08205,
   https://arxiv.org/abs/2604.08205. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_08205.Model
public import Papers.arxiv_2604_08205.SeriesBound

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The `Exp` Online Algorithm, Correctness, and `O(log B)`-Competitiveness (Section 5)

This module formalizes Section 5 (`\label{sec:det}`, `main.tex:385-657`) of `arXiv:2604.08205`:
Algorithm 1, Theorem 2 (`\label{thm:correctness}` — both a concrete
counterexample showing capacity violation at `B = 4.01` and the sharp repaired theorem under
`B * ln(ln B) ≥ ln B` / `B ≥ 4.1`), Lemma 2, and Theorem 3
(`\label{thm:det-logB}`: `Exp` is `16 * ln B`-competitive).

## Main definitions

* `Papers.arxiv_2604_08205.scaleParam`: `b = B / ln B`.
* `Papers.arxiv_2604_08205.expThreshold`: `f(s) = b * exp(-|s| / b)`.
* `Papers.arxiv_2604_08205.expRule`, `expAlgOfCondition`, `expAlg`: Algorithm 1 (`Exp`).
* `Papers.arxiv_2604_08205.optDist`, `expPotential`: potential function `Φ(s, s*) = d / f(s)`.

## Main results

* `Papers.arxiv_2604_08205.expRule_violates_capacity_at_4_01` and
  `Papers.arxiv_2604_08205.expRule_violates_capacity_at_4_01_from_shat`: counterexamples to
  Theorem 2 at the stated threshold `B = 4.01` (`main.tex:405-408`).
* `Papers.arxiv_2604_08205.expRule_maintains_bounds` and
  `expRule_maintains_bounds_of_ge_4_1`: repaired Theorem 2 for all `B > e` with `ln B ≤ B *
  ln(ln B)` (in particular `B ≥ 4.1`).
* `Papers.arxiv_2604_08205.lem_minimum_profit`: Lemma 2.
* `Papers.arxiv_2604_08205.expPotential_step`, `thm_det_logB_explicit`, `thm_det_logB`, and
  `thm_det_logB_zero_init`: Theorem 3 (`\label{thm:det-logB}`, `16 * ln B`-competitiveness).
-/

public section

namespace Papers.arxiv_2604_08205

/-! ### Algorithm 1 (`Exp`) definition and basic properties -/

/-- The scale parameter `b = B / ln B` from Section 3 (`main.tex:307`). -/
@[expose] noncomputable def scaleParam (B : ℝ) : ℝ :=
  B / Real.log B

/-- The acceptance threshold curve `f(s) = b * exp(-|s| / b)` of Algorithm 1 (`main.tex:393`). -/
@[expose] noncomputable def expThreshold (B s : ℝ) : ℝ :=
  scaleParam B * Real.exp (-|s| / scaleParam B)

/-- Algorithm 1 (`Exp`, `main.tex:391-397`): accept `x` at state `s`
if `x` and `s` have opposite signs (`s * x < 0`), or otherwise iff `|x| ≤ f(s)`. -/
noncomputable def expRule (B s x : ℝ) : Bool := by
  classical exact decide (s * x < 0 ∨ |x| ≤ expThreshold B s)

theorem expRule_eq_true_iff {B s x : ℝ} :
    expRule B s x = true ↔ s * x < 0 ∨ |x| ≤ expThreshold B s := by
  classical
  simp [expRule]

theorem expRule_eq_false_iff {B s x : ℝ} :
    expRule B s x = false ↔ 0 ≤ s * x ∧ expThreshold B s < |x| := by
  classical
  simp [expRule]

theorem scaleParam_pos {B : ℝ} (hB : 1 < B) : 0 < scaleParam B :=
  div_pos (by linarith) (Real.log_pos hB)

theorem scaleParam_lt {B : ℝ} (hB : Real.exp 1 < B) : scaleParam B < B := by
  have hBpos : 0 < B := lt_trans (Real.exp_pos 1) hB
  have hlog : 1 < Real.log B := (Real.lt_log_iff_exp_lt hBpos).mpr hB
  exact (div_lt_iff₀ (by linarith)).mpr (by nlinarith)

theorem log_scaleParam {B : ℝ} (hB : 1 < B) :
    Real.log (scaleParam B) = Real.log B - Real.log (Real.log B) :=
  Real.log_div (by linarith) (Real.log_pos hB).ne'

theorem le_scaleParam_iff {B m : ℝ} (hB : 1 < B) :
    m ≤ scaleParam B ↔ m * Real.log B ≤ B :=
  le_div_iff₀ (Real.log_pos hB)

theorem expThreshold_neg (B s : ℝ) : expThreshold B (-s) = expThreshold B s := by
  simp [expThreshold, abs_neg]

theorem expThreshold_zero (B : ℝ) : expThreshold B 0 = scaleParam B := by
  simp [expThreshold]

theorem expThreshold_pos {B : ℝ} (hB : 1 < B) (s : ℝ) : 0 < expThreshold B s :=
  mul_pos (scaleParam_pos hB) (Real.exp_pos _)

theorem expRule_neg (B s x : ℝ) : expRule B (-s) (-x) = expRule B s x := by
  classical
  simp [expRule, expThreshold_neg, abs_neg]

/-- The map `x ↦ x + b * exp (-x / b)` is nondecreasing on `[0, ∞)` for any `b > 0`. -/
private theorem add_expThreshold_mono {b x y : ℝ} (hb : 0 < b) (hx : 0 ≤ x) (hxy : x ≤ y) :
    x + b * Real.exp (-x / b) ≤ y + b * Real.exp (-y / b) := by
  have h1 : 1 + -(y - x) / b ≤ Real.exp (-(y - x) / b) := by
    linarith [Real.add_one_le_exp (-(y - x) / b)]
  have h2 : Real.exp (-x / b) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le
  have h3 : 0 ≤ Real.exp (-x / b) := (Real.exp_pos _).le
  have hsplit : Real.exp (-y / b) = Real.exp (-x / b) * Real.exp (-(y - x) / b) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  have h4 : Real.exp (-x / b) * (1 - Real.exp (-(y - x) / b)) ≤ (y - x) / b := by
    have hdiff : 1 - Real.exp (-(y - x) / b) ≤ (y - x) / b := by
      have hneg : -(y - x) / b = -((y - x) / b) := neg_div _ _
      linarith
    have hnn : 0 ≤ 1 - Real.exp (-(y - x) / b) := by
      have : Real.exp (-(y - x) / b) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le)
      linarith
    calc Real.exp (-x / b) * (1 - Real.exp (-(y - x) / b))
        ≤ 1 * (1 - Real.exp (-(y - x) / b)) := mul_le_mul_of_nonneg_right h2 hnn
      _ = 1 - Real.exp (-(y - x) / b) := one_mul _
      _ ≤ (y - x) / b := hdiff
  have h5 : b * (Real.exp (-x / b) - Real.exp (-y / b)) ≤ y - x := by
    have heq : Real.exp (-x / b) - Real.exp (-y / b) =
        Real.exp (-x / b) * (1 - Real.exp (-(y - x) / b)) := by
      rw [hsplit]; ring
    rw [heq]
    calc b * (Real.exp (-x / b) * (1 - Real.exp (-(y - x) / b)))
        ≤ b * ((y - x) / b) := mul_le_mul_of_nonneg_left h4 hb.le
      _ = y - x := by field_simp
  linarith

/-! ### Theorem 2: Counterexample at `B = 4.01` & sharp repair -/

/-- **Counterexample to Theorem 2 at `B = 4.01` (`main.tex:405-408`) starting from `s₀ = 0`**:
with capacity `B = 4.01` and maximum item size `m = 2.02 ≤ b = 4.01 / ln 4.01`, the valid
3-item sequence `[2.02, 1, 1]` is accepted in full by Algorithm 1 (`Exp`), pushing the state
to `4.02 > 4.01`. -/
theorem expRule_violates_capacity_at_4_01 :
    (1 : ℝ) ≤ 2.02 ∧ (2.02 : ℝ) ≤ scaleParam 4.01 ∧
      ValidState 4.01 0 ∧ ValidSeq 2.02 [2.02, 1, 1] ∧
      DetAlg.memorylessState (expRule 4.01) 0 [2.02, 1, 1] = 4.02 ∧
      ¬ ValidState 4.01 (DetAlg.memorylessState (expRule 4.01) 0 [2.02, 1, 1]) := by
  have ⟨hlo, hhi⟩ := log_4_01_bounds
  have hlog_pos : 0 < Real.log 4.01 := by linarith
  have hb_ge : (2.8848 : ℝ) ≤ scaleParam 4.01 := by
    rw [scaleParam, le_div_iff₀ hlog_pos]
    linarith
  have hb_pos : 0 < scaleParam 4.01 := by linarith
  have hvalid0 : ValidState 4.01 0 := validState_zero (by norm_num)
  have hseq : ValidSeq 2.02 [2.02, 1, 1] := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> constructor <;> norm_num
  -- Verify acceptance at s = 0, s = 2.02, and s = 3.02
  have hacc1 : expRule 4.01 0 2.02 = true := by
    rw [expRule_eq_true_iff]
    right
    rw [expThreshold_zero, abs_of_pos (by norm_num)]
    linarith
  have hthresh3 : (1 : ℝ) ≤ expThreshold 4.01 3.02 := by
    rw [expThreshold, abs_of_pos (by norm_num), neg_div, Real.exp_neg]
    have hexp_pos : 0 < Real.exp (3.02 / scaleParam 4.01) := Real.exp_pos _
    rw [← div_eq_mul_inv, one_le_div hexp_pos]
    have harg : 3.02 / scaleParam 4.01 ≤ (1.047 : ℝ) := by
      rw [div_le_iff₀ hb_pos]
      linarith
    have hexp_mono : Real.exp (3.02 / scaleParam 4.01) ≤ Real.exp 1.047 :=
      Real.exp_le_exp.mpr harg
    have hsplit : Real.exp (1.047 : ℝ) = Real.exp 1 * Real.exp 0.047 := by
      rw [← Real.exp_add]; norm_num
    have hub := Real.exp_bound' (x := (0.047 : ℝ)) (by norm_num) (by norm_num) (n := 3)
      (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, pow_zero, pow_one, div_one] at hub
    have he1 : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
    have hnum : (1 : ℝ) + 0.047 + 0.047 ^ 2 / 2 + 0.047 ^ 3 * (3 + 1) / (3 * 2 * 1 * 3) ≤
        1.0482 := by norm_num
    have he047 : Real.exp 0.047 ≤ 1.0482 := by linarith
    have he047_nn : 0 ≤ Real.exp 0.047 := (Real.exp_pos _).le
    rw [hsplit] at hexp_mono
    nlinarith
  have hthresh2 : (1 : ℝ) ≤ expThreshold 4.01 2.02 := by
    refine hthresh3.trans ?_
    rw [expThreshold, expThreshold, abs_of_pos (by norm_num), abs_of_pos (by norm_num)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hb_pos.le
    exact div_le_div_of_nonneg_right (by norm_num) hb_pos.le
  have hacc2 : expRule 4.01 2.02 1 = true :=
    expRule_eq_true_iff.mpr (Or.inr (by rw [abs_of_pos (by norm_num)]; exact hthresh2))
  have hacc3 : expRule 4.01 3.02 1 = true :=
    expRule_eq_true_iff.mpr (Or.inr (by rw [abs_of_pos (by norm_num)]; exact hthresh3))
  have hstate : DetAlg.memorylessState (expRule 4.01) 0 [2.02, 1, 1] = 4.02 := by
    simp only [DetAlg.memorylessState_cons, DetAlg.memorylessState_nil, hacc1, stepState_true,
      zero_add, hacc2]
    have h302 : (2.02 : ℝ) + 1 = 3.02 := by norm_num
    rw [h302, hacc3, stepState_true]
    norm_num
  refine ⟨by norm_num, by linarith, hvalid0, hseq, hstate, ?_⟩
  rw [hstate, validState_iff]
  norm_num

/-- **Counterexample to Theorem 2 at `B = 4.01` for EVERY `m ∈ [1, b]`**: starting from the
valid state `ŝ = 4.01 * (1 - ln(ln 4.01) / ln 4.01) ∈ [-4.01, 4.01]`, Algorithm 1 accepts the
single unit item `[1]` and exits `[-4.01, 4.01]`. -/
theorem expRule_violates_capacity_at_4_01_from_shat {m : ℝ} (hm1 : 1 ≤ m) :
    let sHat := (4.01 : ℝ) * (1 - Real.log (Real.log 4.01) / Real.log 4.01)
    ValidState 4.01 sHat ∧ ValidSeq m [1] ∧
      ¬ ValidState 4.01 (DetAlg.memorylessState (expRule 4.01) sHat [1]) := by
  intro sHat
  have ⟨hlo, hhi⟩ := log_4_01_bounds
  have hlog_pos : 0 < Real.log 4.01 := by linarith
  have hlog_gt1 : 1 < Real.log 4.01 := by linarith
  have hloglog_pos : 0 < Real.log (Real.log 4.01) := Real.log_pos hlog_gt1
  have hlt := mul_log_log_lt_log_4_01
  have hb_pos : 0 < scaleParam 4.01 := scaleParam_pos (by norm_num)
  have hb_gt1 : 1 < scaleParam 4.01 := by
    rw [scaleParam, one_lt_div hlog_pos]
    linarith
  have hsHat_eq : sHat = scaleParam 4.01 * Real.log (scaleParam 4.01) := by
    have hlog_b : Real.log (scaleParam 4.01) = Real.log 4.01 - Real.log (Real.log 4.01) :=
      Real.log_div (by norm_num) hlog_pos.ne'
    dsimp [sHat]
    rw [hlog_b, scaleParam]
    field_simp
  have hsHat_pos : 0 < sHat := by
    rw [hsHat_eq]
    exact mul_pos hb_pos (Real.log_pos hb_gt1)
  have hsHat_le : sHat ≤ 4.01 := by
    dsimp [sHat]
    have : 0 < Real.log (Real.log 4.01) / Real.log 4.01 := div_pos hloglog_pos hlog_pos
    nlinarith
  have hthresh : expThreshold 4.01 sHat = 1 := by
    rw [expThreshold, abs_of_pos hsHat_pos, hsHat_eq, neg_div,
      mul_div_cancel_left₀ _ hb_pos.ne', Real.exp_neg, Real.exp_log hb_pos]
    exact mul_inv_cancel₀ hb_pos.ne'
  have hacc : expRule 4.01 sHat 1 = true := by
    rw [expRule_eq_true_iff]
    right
    rw [abs_of_pos (by norm_num), hthresh]
  have hgt : 4.01 < sHat + 1 := by
    dsimp [sHat]
    have : 4.01 * Real.log (Real.log 4.01) / Real.log 4.01 < 1 :=
      (div_lt_one hlog_pos).mpr hlt
    have heq : 4.01 * (1 - Real.log (Real.log 4.01) / Real.log 4.01) =
        4.01 - 4.01 * Real.log (Real.log 4.01) / Real.log 4.01 := by ring
    linarith
  refine ⟨abs_le.mpr ⟨by linarith, hsHat_le⟩,
    validSeq_cons.mpr ⟨⟨by norm_num, by simpa using hm1⟩, validSeq_nil m⟩, ?_⟩
  simp only [DetAlg.memorylessState_cons, DetAlg.memorylessState_nil, hacc, stepState_true,
    validState_iff]
  intro h
  linarith [h.2]

/-- **Theorem 2 (`\label{thm:correctness}`, sharp repaired version)**: Algorithm 1 (`Exp`)
maintains the knapsack state in `[-B, B]` on every single step whenever `B > e`,
`ln B ≤ B * ln (ln B)`, and `m ≤ B / ln B`. -/
theorem expRule_maintains_bounds {B m s x : ℝ}
    (hBe : Real.exp 1 < B) (hBcond : Real.log B ≤ B * Real.log (Real.log B))
    (hm : m ≤ scaleParam B) (hs : ValidState B s) (hx : ValidItem m x) :
    ValidState B (stepState s x (expRule B s x)) := by
  have hBpos : 0 < B := lt_trans (Real.exp_pos 1) hBe
  have hB1 : 1 < B := lt_trans (by linarith [Real.exp_one_gt_d9]) hBe
  have hb_pos : 0 < scaleParam B := scaleParam_pos hB1
  have hb_lt : scaleParam B < B := scaleParam_lt hBe
  have hlog_gt1 : 1 < Real.log B := (Real.lt_log_iff_exp_lt hBpos).mpr hBe
  have hlog_pos : 0 < Real.log B := by linarith
  -- Symmetry reduction to 0 ≤ s
  suffices hnonneg : ∀ {s x : ℝ}, ValidState B s → ValidItem m x → 0 ≤ s →
      ValidState B (stepState s x (expRule B s x)) by
    by_cases hs0 : 0 ≤ s
    · exact hnonneg hs hx hs0
    · push Not at hs0
      have hs' : ValidState B (-s) := validState_neg_iff.mpr hs
      have hx' : ValidItem m (-x) := validItem_neg hx
      have hres := hnonneg hs' hx' (by linarith)
      rw [expRule_neg, stepState_neg, validState_neg_iff] at hres
      exact hres
  intro s x hs hx hs0
  rw [validState_iff] at hs
  rcases hx with ⟨hx1, hxm⟩
  cases hacc : expRule B s x
  · simp only [stepState_false]
    exact abs_le.mpr hs
  · simp only [stepState_true]
    rw [expRule_eq_true_iff] at hacc
    by_cases hx0 : x ≤ 0
    · -- Negative item from non-negative state: |x| ≤ m ≤ b < B
      have hx_neg_ge : -B ≤ x := by
        have : -x ≤ m := by rwa [abs_of_nonpos hx0] at hxm
        linarith
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · -- Positive item from non-negative state: 1 ≤ x ≤ f(s)
      push Not at hx0
      have hnot_opp : ¬ (s * x < 0) := not_lt.mpr (mul_nonneg hs0 hx0.le)
      have hx_le_f : x ≤ expThreshold B s := by
        have h := hacc.resolve_left hnot_opp
        rwa [abs_of_pos hx0] at h
      have hx_ge1 : 1 ≤ x := by rwa [abs_of_pos hx0] at hx1
      have hf_ge1 : 1 ≤ expThreshold B s := hx_ge1.trans hx_le_f
      -- Deduce s ≤ ŝ = b * ln b
      let sHat := scaleParam B * Real.log (scaleParam B)
      have hs_le_sHat : s ≤ sHat := by
        rw [expThreshold, abs_of_nonneg hs0] at hf_ge1
        have h1 : Real.exp (s / scaleParam B) ≤ scaleParam B := by
          rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, one_le_div (Real.exp_pos _)] at hf_ge1
          exact hf_ge1
        have h2 : s / scaleParam B ≤ Real.log (scaleParam B) :=
          (Real.le_log_iff_exp_le hb_pos).mpr h1
        exact (div_le_iff₀' hb_pos).mp h2
      have hmono := add_expThreshold_mono hb_pos hs0 hs_le_sHat
      have hf_sHat : scaleParam B * Real.exp (-sHat / scaleParam B) = 1 := by
        dsimp [sHat]
        rw [neg_div, mul_div_cancel_left₀ _ hb_pos.ne', Real.exp_neg, Real.exp_log hb_pos]
        exact mul_inv_cancel₀ hb_pos.ne'
      have hsHat_val : sHat = B - B * Real.log (Real.log B) / Real.log B := by
        have hlog_b : Real.log (scaleParam B) = Real.log B - Real.log (Real.log B) :=
          Real.log_div hBpos.ne' hlog_pos.ne'
        dsimp [sHat]
        rw [hlog_b, scaleParam]
        field_simp
      have hcond_div : 1 ≤ B * Real.log (Real.log B) / Real.log B :=
        (one_le_div hlog_pos).mpr hBcond
      have hfs : expThreshold B s = scaleParam B * Real.exp (-s / scaleParam B) := by
        rw [expThreshold, abs_of_nonneg hs0]
      exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Theorem 2 (`\label{thm:correctness}`, numeric threshold `B ≥ 4.1`)**: Algorithm 1 (`Exp`)
maintains the knapsack state in `[-B, B]` for all `B ≥ 4.1` and `m ≤ B / ln B`. -/
theorem expRule_maintains_bounds_of_ge_4_1 {B m s x : ℝ}
    (hB : 4.1 ≤ B) (hm : m ≤ scaleParam B) (hs : ValidState B s) (hx : ValidItem m x) :
    ValidState B (stepState s x (expRule B s x)) :=
  expRule_maintains_bounds (by linarith [Real.exp_one_lt_d9])
    (log_le_mul_log_log_of_ge_4_1 hB) hm hs hx

/-- Algorithm 1 (`Exp`) packaged as a verified `DetAlg B m` under the exact condition
`B > e ∧ ln B ≤ B * ln (ln B)`. -/
noncomputable def expAlgOfCondition {B m : ℝ}
    (hBe : Real.exp 1 < B) (hBcond : Real.log B ≤ B * Real.log (Real.log B))
    (hm : m ≤ scaleParam B) : DetAlg B m :=
  DetAlg.ofMemoryless (expRule B)
    (fun _ _ hs hx => expRule_maintains_bounds hBe hBcond hm hs hx)

/-- Algorithm 1 (`Exp`) packaged as a verified `DetAlg B m` for `B ≥ 4.1` and `m ≤ B / ln B`. -/
noncomputable def expAlg {B m : ℝ} (hB : 4.1 ≤ B) (hm : m ≤ scaleParam B) : DetAlg B m :=
  expAlgOfCondition (by linarith [Real.exp_one_lt_d9]) (log_le_mul_log_log_of_ge_4_1 hB) hm

/-! ### Lemma 2 (`\label{lem:minimum_profit}`, `main.tex:513-537`) -/

private theorem lem_minimum_profit_pos {B : ℝ} (hB : 1 < B) (σ : List ℝ)
    (hpos : ∀ x ∈ σ, 0 < x)
    (hacc : DetAlg.memorylessChoices (expRule B) 0 σ = List.replicate σ.length true) :
    ∀ i ≤ σ.length,
      0 ≤ DetAlg.memorylessState (expRule B) 0 (σ.take i) ∧
      DetAlg.memorylessState (expRule B) 0 (σ.take i) ≤ scaleParam B * Real.log (expSeries i) := by
  have hb_pos : 0 < scaleParam B := scaleParam_pos hB
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    have hi_lt : i < σ.length := Nat.lt_of_succ_le hi
    have ⟨hsi_nn, hsi_le⟩ := ih (Nat.le_of_succ_le hi)
    let s_i := DetAlg.memorylessState (expRule B) 0 (σ.take i)
    let x_i := σ[i]'hi_lt
    have hx_mem : x_i ∈ σ := List.getElem_mem hi_lt
    have hx_pos : 0 < x_i := hpos x_i hx_mem
    have htake : σ.take (i + 1) = σ.take i ++ [x_i] := List.take_succ_eq_append_getElem hi_lt
    -- Extract that step i was accepted from hacc
    have hstep_acc : expRule B s_i x_i = true := by
      have hsplit : σ = σ.take i ++ (x_i :: σ.drop (i + 1)) := by
        have h1 := (List.take_append_drop i σ).symm
        have h2 : σ.drop i = x_i :: σ.drop (i + 1) :=
          (List.cons_getElem_drop_succ (h := hi_lt)).symm
        rwa [h2] at h1
      have hc := congrArg (fun l => l[i]?) hacc
      have hlen_i : (DetAlg.memorylessChoices (expRule B) 0 (σ.take i)).length = i := by
        rw [DetAlg.length_memorylessChoices, List.length_take_of_le hi_lt.le]
      have hlhs : (DetAlg.memorylessChoices (expRule B) 0 σ)[i]? = some (expRule B s_i x_i) := by
        conv_lhs => rw [hsplit]
        rw [DetAlg.memorylessChoices_append, DetAlg.memorylessChoices_cons,
          List.getElem?_append_right (by omega), hlen_i, Nat.sub_self]
        rfl
      have hrhs : (List.replicate σ.length true)[i]? = some true := by
        simp [hi_lt]
      rw [hlhs, hrhs] at hc
      exact Option.some.inj hc
    have hnext_eq : DetAlg.memorylessState (expRule B) 0 (σ.take (i + 1)) = s_i + x_i := by
      rw [htake, DetAlg.memorylessState_append, DetAlg.memorylessState_cons,
        DetAlg.memorylessState_nil]
      change stepState s_i x_i (expRule B s_i x_i) = s_i + x_i
      rw [hstep_acc, stepState_true]
    rw [hnext_eq]
    refine ⟨by linarith, ?_⟩
    rw [expRule_eq_true_iff] at hstep_acc
    have hx_le : x_i ≤ expThreshold B s_i := by
      have hnot : ¬ (s_i * x_i < 0) := not_lt.mpr (mul_nonneg hsi_nn hx_pos.le)
      have h := hstep_acc.resolve_left hnot
      rwa [abs_of_pos hx_pos] at h
    have hUi_pos : 0 < expSeries i := expSeries_pos i
    have hmono := add_expThreshold_mono hb_pos hsi_nn hsi_le
    have hf_si : expThreshold B s_i = scaleParam B * Real.exp (-s_i / scaleParam B) := by
      rw [expThreshold, abs_of_nonneg hsi_nn]
    have hcalc : scaleParam B * Real.log (expSeries i) +
        scaleParam B * Real.exp (-(scaleParam B * Real.log (expSeries i)) / scaleParam B) =
        scaleParam B * Real.log (expSeries (i + 1)) := by
      rw [neg_div, mul_div_cancel_left₀ _ hb_pos.ne', Real.exp_neg, Real.exp_log hUi_pos,
        expSeries_succ, Real.log_mul hUi_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
    linarith

/-- **Lemma 2 (`\label{lem:minimum_profit}`, `main.tex:513-521`)**: if Algorithm 1 (`Exp`)
starts at state `0` and accepts a sequence `σ` of all-positive (or all-negative) items, then
for every `i ≤ σ.length`, the `i`-th state `s_i` satisfies `|s_i| ≤ b * ln U_i`. -/
theorem lem_minimum_profit {B : ℝ} (hB : 1 < B) (σ : List ℝ)
    (hsign : (∀ x ∈ σ, 0 < x) ∨ (∀ x ∈ σ, x < 0))
    (hacc : DetAlg.memorylessChoices (expRule B) 0 σ = List.replicate σ.length true) :
    ∀ i ≤ σ.length,
      |DetAlg.memorylessState (expRule B) 0 (σ.take i)| ≤
        scaleParam B * Real.log (expSeries i) := by
  rcases hsign with hpos | hneg
  · intro i hi
    have ⟨hnn, hle⟩ := lem_minimum_profit_pos hB σ hpos hacc i hi
    rwa [abs_of_nonneg hnn]
  · -- Reduce all-negative to all-positive by sign symmetry of expRule
    have hsym : ∀ (s : ℝ) (l : List ℝ),
        DetAlg.memorylessState (expRule B) (-s) (l.map Neg.neg) =
          -(DetAlg.memorylessState (expRule B) s l) ∧
        DetAlg.memorylessChoices (expRule B) (-s) (l.map Neg.neg) =
          DetAlg.memorylessChoices (expRule B) s l := by
      intro s l
      induction l generalizing s with
      | nil => simp
      | cons x l ih =>
        have hr := expRule_neg B s x
        have hst : stepState (-s) (-x) (expRule B s x) = -(stepState s x (expRule B s x)) :=
          stepState_neg s x (expRule B s x)
        simp only [List.map_cons, DetAlg.memorylessState_cons, DetAlg.memorylessChoices_cons,
          hr, hst]
        exact ⟨(ih _).1, congrArg _ (ih _).2⟩
    have hpos' : ∀ y ∈ σ.map Neg.neg, 0 < y := by
      intro y hy
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      linarith [hneg x hx]
    have hacc' : DetAlg.memorylessChoices (expRule B) 0 (σ.map Neg.neg) =
        List.replicate (σ.map Neg.neg).length true := by
      have h := (hsym 0 σ).2
      rw [neg_zero] at h
      rw [h, hacc, List.length_map]
    intro i hi
    have hi' : i ≤ (σ.map Neg.neg).length := by simpa using hi
    have ⟨hnn, hle⟩ := lem_minimum_profit_pos hB (σ.map Neg.neg) hpos' hacc' i hi'
    have htake_map : (σ.map Neg.neg).take i = (σ.take i).map Neg.neg := (List.map_take).symm
    have hst := (hsym 0 (σ.take i)).1
    rw [neg_zero] at hst
    rw [htake_map, hst] at hnn hle
    rw [← abs_neg, abs_of_nonneg hnn]
    exact hle

/-! ### Theorem 3: Potential function & `16 ln B`-competitiveness -/

/-- Distance parameter `d(s, s*)` from `main.tex:550`: `2B - s*` if `s ≥ 0`, else `2B + s*`. -/
@[expose] noncomputable def optDist (B s sOpt : ℝ) : ℝ :=
  if 0 ≤ s then 2 * B - sOpt else 2 * B + sOpt

/-- Potential function `Φ(s, s*) = d(s, s*) / f(s)` from `main.tex:553`. -/
@[expose] noncomputable def expPotential (B s sOpt : ℝ) : ℝ :=
  optDist B s sOpt / expThreshold B s

theorem optDist_bounds {B s sOpt : ℝ} (hsOpt : ValidState B sOpt) :
    B ≤ optDist B s sOpt ∧ optDist B s sOpt ≤ 3 * B := by
  rw [validState_iff] at hsOpt
  unfold optDist
  split_ifs <;> constructor <;> linarith

theorem expPotential_nonneg {B s sOpt : ℝ} (hB : 1 < B) (hsOpt : ValidState B sOpt) :
    0 ≤ expPotential B s sOpt := by
  have hb := optDist_bounds (s := s) hsOpt
  have hBpos : 0 < B := by linarith
  exact div_nonneg (by linarith) (expThreshold_pos hB s).le

theorem expPotential_le {B s sOpt : ℝ} (hB : 1 < B) (hs : ValidState B s)
    (hsOpt : ValidState B sOpt) :
    expPotential B s sOpt ≤ 3 * B * Real.log B := by
  have hBpos : 0 < B := by linarith
  have hlog_pos : 0 < Real.log B := Real.log_pos hB
  have hb_pos : 0 < scaleParam B := scaleParam_pos hB
  have hd := optDist_bounds (s := s) hsOpt
  have habs_div : |s| / scaleParam B ≤ Real.log B := by
    rw [scaleParam, div_div_eq_mul_div, div_le_iff₀ hBpos]
    have : |s| ≤ B := hs
    nlinarith
  have hexp_le : Real.exp (|s| / scaleParam B) ≤ B := by
    calc Real.exp (|s| / scaleParam B) ≤ Real.exp (Real.log B) := Real.exp_le_exp.mpr habs_div
      _ = B := Real.exp_log hBpos
  rw [expPotential, expThreshold, neg_div, Real.exp_neg, ← div_eq_mul_inv,
    div_div_eq_mul_div, scaleParam, div_div_eq_mul_div]
  have h1 : optDist B s sOpt * Real.exp (|s| / (B / Real.log B)) ≤ 3 * B * B := by
    have : Real.exp (|s| / (B / Real.log B)) ≤ B := hexp_le
    nlinarith [Real.exp_pos (|s| / (B / Real.log B))]
  have h2 : optDist B s sOpt * Real.exp (|s| / (B / Real.log B)) * Real.log B / B ≤
      3 * B * B * Real.log B / B := by
    refine div_le_div_of_nonneg_right ?_ hBpos.le
    exact mul_le_mul_of_nonneg_right h1 hlog_pos.le
  have h3 : 3 * B * B * Real.log B / B = 3 * B * Real.log B := by field_simp
  have h4 : optDist B s sOpt * (Real.exp (|s| / (B / Real.log B)) * Real.log B) / B =
      optDist B s sOpt * Real.exp (|s| / (B / Real.log B)) * Real.log B / B := by ring
  linarith

private theorem exp_sub_one_le_two_mul {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    Real.exp t - 1 ≤ 2 * t := by
  have hb := Real.exp_bound' h0 h1 (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, pow_zero, pow_one, div_one] at hb
  have ht2 : t ^ 2 ≤ t := by nlinarith
  linarith

/-- Core potential step inequality (`main.tex:559`) for `0 ≤ s`. -/
private theorem expPotential_step_nonneg {B m s sOpt x : ℝ} {opt : Bool}
    (hBe : Real.exp 1 < B) (hm : m ≤ scaleParam B)
    (hsOpt : ValidState B sOpt) (hx : ValidItem m x)
    (hopt : ValidState B (stepState sOpt x opt)) (hs0 : 0 ≤ s) :
    (if opt then (1 : ℝ) else 0) +
      expPotential B (stepState s x (expRule B s x)) (stepState sOpt x opt) -
      expPotential B s sOpt ≤
      16 * Real.log B * (if expRule B s x then 1 else 0) := by
  have hBpos : 0 < B := lt_trans (Real.exp_pos 1) hBe
  have hB1 : 1 < B := lt_trans (by linarith [Real.exp_one_gt_d9]) hBe
  have hlog_gt1 : 1 < Real.log B := (Real.lt_log_iff_exp_lt hBpos).mpr hBe
  have hlog_pos : 0 < Real.log B := by linarith
  have hb_pos : 0 < scaleParam B := scaleParam_pos hB1
  have hb_eq : B / scaleParam B = Real.log B := by
    rw [scaleParam, div_div_eq_mul_div, mul_div_cancel_left₀ _ hBpos.ne']
  have hd_bounds := optDist_bounds (s := s) hsOpt
  have hd'_bounds := optDist_bounds (s := stepState s x (expRule B s x)) hopt
  have hphi_nn : 0 ≤ expPotential B s sOpt := expPotential_nonneg hB1 hsOpt
  cases hacc : expRule B s x
  · -- Exp rejects x
    simp only [stepState_false, Bool.false_eq_true, ↓reduceIte, mul_zero]
    cases opt
    · simp
    · -- Case 1: Exp rejects, OPT accepts
      simp only [stepState_true, ↓reduceIte]
      rw [expRule_eq_false_iff] at hacc
      have hx_pos : 0 < x := by
        by_contra hle
        push Not at hle
        rcases eq_or_lt_of_le hs0 with rfl | hs_pos
        · have h1 : |x| ≤ scaleParam B := hx.2.trans hm
          rw [expThreshold_zero] at hacc
          linarith [hacc.2]
        · have hx_neg : x < 0 := lt_of_le_of_ne hle (by
            rintro rfl; have := hx.1; norm_num at this)
          have : s * x < 0 := mul_neg_of_pos_of_neg hs_pos hx_neg
          linarith [hacc.1]
      have hx_gt : expThreshold B s < x := by
        have := hacc.2; rwa [abs_of_pos hx_pos] at this
      have hdiff : expPotential B s (sOpt + x) - expPotential B s sOpt =
          -x / expThreshold B s := by
        simp only [expPotential, optDist, hs0, ↓reduceIte]
        rw [← sub_div]
        congr 1
        ring
      have hf_pos : 0 < expThreshold B s := expThreshold_pos hB1 s
      have h1 : 1 ≤ x / expThreshold B s := (one_le_div hf_pos).mpr hx_gt.le
      have hneg : -x / expThreshold B s = -(x / expThreshold B s) := neg_div _ _
      linarith [hdiff, h1, hneg]
  · -- Exp accepts x
    simp only [stepState_true, ↓reduceIte, mul_one]
    have hopt_le1 : (if opt then (1 : ℝ) else 0) ≤ 1 := by cases opt <;> norm_num
    by_cases hx_pos : 0 < x
    · -- Cases 2(a) and 3(a): x > 0
      have hs'_nn : 0 ≤ s + x := by linarith
      rw [expRule_eq_true_iff] at hacc
      have hx_le_f : x ≤ expThreshold B s := by
        have hnot : ¬ (s * x < 0) := not_lt.mpr (mul_nonneg hs0 hx_pos.le)
        have h := hacc.resolve_left hnot
        rwa [abs_of_pos hx_pos] at h
      have hd_le : optDist B (s + x) (stepState sOpt x opt) ≤ optDist B s sOpt := by
        simp only [optDist, hs0, hs'_nn, ↓reduceIte]
        cases opt <;> simp only [stepState_false, stepState_true] <;> linarith
      -- Bound 1/f(s+x) - 1/f(s) ≤ 2/b
      set t : ℝ := Real.exp (-s / scaleParam B)
      have ht_pos : 0 < t := Real.exp_pos _
      have ht_le1 : t ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hb_pos.le)
      have hxb_le : x / scaleParam B ≤ t := by
        rw [expThreshold, abs_of_nonneg hs0] at hx_le_f
        exact (div_le_iff₀ hb_pos).mpr (by linarith)
      have hxb_nn : 0 ≤ x / scaleParam B := div_nonneg hx_pos.le hb_pos.le
      have hinv_diff : 1 / expThreshold B (s + x) - 1 / expThreshold B s ≤ 2 / scaleParam B := by
        have hf1 : 1 / expThreshold B s = Real.exp (s / scaleParam B) / scaleParam B := by
          rw [expThreshold, abs_of_nonneg hs0, neg_div, Real.exp_neg, ← div_eq_mul_inv,
            one_div_div]
        have hf2 : 1 / expThreshold B (s + x) =
            Real.exp ((s + x) / scaleParam B) / scaleParam B := by
          rw [expThreshold, abs_of_nonneg hs'_nn, neg_div, Real.exp_neg, ← div_eq_mul_inv,
            one_div_div]
        rw [hf1, hf2, ← sub_div]
        refine div_le_div_of_nonneg_right ?_ hb_pos.le
        have hsplit : Real.exp ((s + x) / scaleParam B) =
            Real.exp (s / scaleParam B) * Real.exp (x / scaleParam B) := by
          rw [← Real.exp_add, add_div]
        have hexp_sub : Real.exp (x / scaleParam B) - 1 ≤ 2 * t := by
          calc Real.exp (x / scaleParam B) - 1 ≤ 2 * (x / scaleParam B) :=
                exp_sub_one_le_two_mul hxb_nn (hxb_le.trans ht_le1)
            _ ≤ 2 * t := by linarith
        have hmul_inv : Real.exp (s / scaleParam B) * t = 1 := by
          dsimp [t]
          rw [← Real.exp_add]
          have : s / scaleParam B + -s / scaleParam B = 0 := by ring
          rw [this, Real.exp_zero]
        have hpos_e : 0 ≤ Real.exp (s / scaleParam B) := (Real.exp_pos _).le
        calc Real.exp ((s + x) / scaleParam B) - Real.exp (s / scaleParam B)
            = Real.exp (s / scaleParam B) * (Real.exp (x / scaleParam B) - 1) := by
              rw [hsplit]; ring
          _ ≤ Real.exp (s / scaleParam B) * (2 * t) :=
              mul_le_mul_of_nonneg_left hexp_sub hpos_e
          _ = 2 * (Real.exp (s / scaleParam B) * t) := by ring
          _ = 2 := by rw [hmul_inv, mul_one]
      have hphi_diff : expPotential B (s + x) (stepState sOpt x opt) - expPotential B s sOpt ≤
          6 * Real.log B := by
        have h1 : expPotential B (s + x) (stepState sOpt x opt) - expPotential B s sOpt ≤
            optDist B s sOpt * (1 / expThreshold B (s + x) - 1 / expThreshold B s) := by
          have hf'_pos : 0 < expThreshold B (s + x) := expThreshold_pos hB1 (s + x)
          have : optDist B (s + x) (stepState sOpt x opt) / expThreshold B (s + x) ≤
              optDist B s sOpt / expThreshold B (s + x) :=
            div_le_div_of_nonneg_right hd_le hf'_pos.le
          rw [expPotential, expPotential]
          have heq : optDist B s sOpt / expThreshold B (s + x) -
              optDist B s sOpt / expThreshold B s =
              optDist B s sOpt * (1 / expThreshold B (s + x) - 1 / expThreshold B s) := by ring
          linarith
        have h2 : optDist B s sOpt * (1 / expThreshold B (s + x) - 1 / expThreshold B s) ≤
            (3 * B) * (2 / scaleParam B) := by
          have hd_nn : 0 ≤ optDist B s sOpt := by linarith
          calc optDist B s sOpt * (1 / expThreshold B (s + x) - 1 / expThreshold B s)
              ≤ optDist B s sOpt * (2 / scaleParam B) :=
                mul_le_mul_of_nonneg_left hinv_diff hd_nn
            _ ≤ (3 * B) * (2 / scaleParam B) :=
                mul_le_mul_of_nonneg_right hd_bounds.2 (by positivity)
        have h3 : (3 * B) * (2 / scaleParam B) = 6 * Real.log B := by
          calc (3 * B) * (2 / scaleParam B) = 6 * (B / scaleParam B) := by ring
            _ = 6 * Real.log B := by rw [hb_eq]
        linarith
      linarith
    · -- x ≤ 0 (hence x < 0 since |x| ≥ 1)
      push Not at hx_pos
      have hx_neg : x < 0 := lt_of_le_of_ne hx_pos (by
        rintro rfl; have := hx.1; norm_num at this)
      by_cases hs'_nn : 0 ≤ s + x
      · -- Cases 2(b) and 3(b): x < 0 and state stays ≥ 0
        have hphi_le0 :
            expPotential B (s + x) (stepState sOpt x opt) - expPotential B s sOpt ≤ 0 := by
          cases opt
          · -- Case 2(b): OPT rejects, d unchanged, f(s+x) ≥ f(s)
            simp only [stepState_false, expPotential, optDist, hs0, hs'_nn, ↓reduceIte]
            have hf_le : expThreshold B s ≤ expThreshold B (s + x) := by
              rw [expThreshold, expThreshold, abs_of_nonneg hs0, abs_of_nonneg hs'_nn]
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hb_pos.le
              exact div_le_div_of_nonneg_right (by linarith) hb_pos.le
            have hd_nn : 0 ≤ 2 * B - sOpt := by
              have := hd_bounds.1; simp only [optDist, hs0, ↓reduceIte] at this; linarith
            have hdiv := div_le_div_of_nonneg_left hd_nn (expThreshold_pos hB1 s) hf_le
            linarith
          · -- Case 3(b): OPT accepts, (d + a) * e^{-a/b} ≤ d
            simp only [stepState_true, expPotential, optDist, hs0, hs'_nn, ↓reduceIte]
            set a : ℝ := -x
            have ha_pos : 0 < a := by dsimp [a]; linarith
            set d : ℝ := 2 * B - sOpt
            have hd_geB : B ≤ d := by
              have := hd_bounds.1; simp only [optDist, hs0, ↓reduceIte] at this; exact this
            have hf_ratio : expThreshold B (s + x) =
                expThreshold B s * Real.exp (a / scaleParam B) := by
              rw [expThreshold, expThreshold, abs_of_nonneg hs0, abs_of_nonneg hs'_nn, mul_assoc,
                ← Real.exp_add]
              congr 2
              dsimp [a]; ring
            have he_ge : 1 + a / scaleParam B ≤ Real.exp (a / scaleParam B) := by
              linarith [Real.add_one_le_exp (a / scaleParam B)]
            have hda_le : d + a ≤ d * Real.exp (a / scaleParam B) := by
              have h1 : a ≤ d * (a / scaleParam B) := by
                have h2 : a * Real.log B ≤ d * (a / scaleParam B) := by
                  have : d * (a / scaleParam B) = (d / B) * (a * (B / scaleParam B)) := by
                    field_simp
                  rw [this, hb_eq]
                  have hdB : 1 ≤ d / B := (one_le_div hBpos).mpr hd_geB
                  nlinarith [mul_pos ha_pos hlog_pos]
                nlinarith
              nlinarith
            have hf_pos : 0 < expThreshold B s := expThreshold_pos hB1 s
            have he_pos : 0 < Real.exp (a / scaleParam B) := Real.exp_pos _
            have hnum : 2 * B - (sOpt + x) = d + a := by dsimp [d, a]; ring
            rw [hnum, hf_ratio]
            have hle : (d + a) / (expThreshold B s * Real.exp (a / scaleParam B)) ≤
                d / expThreshold B s := by
              rw [div_le_div_iff₀ (mul_pos hf_pos he_pos) hf_pos]
              nlinarith
            linarith
        linarith
      · -- Cases 2(c) and 3(c): x < 0 and state changes sign (s + x < 0)
        push Not at hs'_nn
        have habs_le_b : |s + x| ≤ scaleParam B := by
          rw [abs_of_neg hs'_nn]
          have hxm : -x ≤ scaleParam B := by
            have := hx.2.trans hm
            rwa [abs_of_neg hx_neg] at this
          linarith
        have hexp_le3 : Real.exp (|s + x| / scaleParam B) ≤ 3 := by
          calc Real.exp (|s + x| / scaleParam B) ≤ Real.exp 1 :=
                Real.exp_le_exp.mpr ((div_le_one hb_pos).mpr habs_le_b)
            _ ≤ 3 := Real.exp_one_lt_three.le
        have hphi'_le : expPotential B (s + x) (stepState sOpt x opt) ≤ 9 * Real.log B := by
          rw [expPotential, expThreshold, neg_div, Real.exp_neg, ← div_eq_mul_inv,
            div_div_eq_mul_div]
          have h1 : optDist B (s + x) (stepState sOpt x opt) *
              Real.exp (|s + x| / scaleParam B) ≤ 3 * B * 3 := by
            have hd'_hi : optDist B (s + x) (stepState sOpt x opt) ≤ 3 * B := by
              simpa [hacc, stepState_true] using hd'_bounds.2
            have hd'_nn : 0 ≤ optDist B (s + x) (stepState sOpt x opt) := by
              have := hd'_bounds.1; simp only [hacc, stepState_true] at this; linarith
            nlinarith [Real.exp_pos (|s + x| / scaleParam B)]
          calc optDist B (s + x) (stepState sOpt x opt) * Real.exp (|s + x| / scaleParam B) /
                scaleParam B
              ≤ (3 * B * 3) / scaleParam B := div_le_div_of_nonneg_right h1 hb_pos.le
            _ = 9 * (B / scaleParam B) := by ring
            _ = 9 * Real.log B := by rw [hb_eq]
        linarith

/-- **Step potential inequality (`main.tex:559`)**: for every valid step of Algorithm 1 (`Exp`)
and any valid offline choice `opt`, `OPT(i) + Φ(i) - Φ(i-1) ≤ 16 * ln B * Exp(i)`. -/
theorem expPotential_step {B m s sOpt x : ℝ} {opt : Bool}
    (hBe : Real.exp 1 < B) (hm : m ≤ scaleParam B)
    (hsOpt : ValidState B sOpt) (hx : ValidItem m x)
    (hopt : ValidState B (stepState sOpt x opt)) :
    (if opt then (1 : ℝ) else 0) +
      expPotential B (stepState s x (expRule B s x)) (stepState sOpt x opt) -
      expPotential B s sOpt ≤
      16 * Real.log B * (if expRule B s x then 1 else 0) := by
  by_cases hs0 : 0 ≤ s
  · exact expPotential_step_nonneg hBe hm hsOpt hx hopt hs0
  · push Not at hs0
    have hBpos : 0 < B := lt_trans (Real.exp_pos 1) hBe
    have hB1 : 1 < B := lt_trans (by linarith [Real.exp_one_gt_d9]) hBe
    have hlog_gt1 : 1 < Real.log B := (Real.lt_log_iff_exp_lt hBpos).mpr hBe
    have hb_eq : B / scaleParam B = Real.log B := by
      rw [scaleParam, div_div_eq_mul_div, mul_div_cancel_left₀ _ hBpos.ne']
    by_cases hs'0 : stepState s x (expRule B s x) = 0
    · -- Boundary case: s < 0 and s' = 0, so Exp must have accepted x
      have hacc : expRule B s x = true := by
        cases h : expRule B s x
        · rw [h, stepState_false] at hs'0; linarith
        · rfl
      have hphi_nn : 0 ≤ expPotential B s sOpt := expPotential_nonneg hB1 hsOpt
      have hd'_hi : optDist B 0 (stepState sOpt x opt) ≤ 3 * B :=
        (optDist_bounds (s := 0) hopt).2
      have hphi'_le : expPotential B 0 (stepState sOpt x opt) ≤ 3 * Real.log B := by
        rw [expPotential, expThreshold_zero]
        calc optDist B 0 (stepState sOpt x opt) / scaleParam B
            ≤ 3 * B / scaleParam B :=
              div_le_div_of_nonneg_right hd'_hi (scaleParam_pos hB1).le
          _ = 3 * (B / scaleParam B) := by ring
          _ = 3 * Real.log B := by rw [hb_eq]
      have hopt_le1 : (if opt then (1 : ℝ) else 0) ≤ 1 := by cases opt <;> norm_num
      rw [hs'0, hacc]
      simp only [↓reduceIte, mul_one]
      linarith
    · -- General symmetry reduction: s < 0 and s' ≠ 0
      have hstep_neg : stepState (-s) (-x) (expRule B (-s) (-x)) =
          -(stepState s x (expRule B s x)) := by
        rw [expRule_neg, stepState_neg]
      have hopt_neg : stepState (-sOpt) (-x) opt = -(stepState sOpt x opt) :=
        stepState_neg sOpt x opt
      have hsOpt' : ValidState B (-sOpt) := validState_neg_iff.mpr hsOpt
      have hx' : ValidItem m (-x) := validItem_neg hx
      have hopt' : ValidState B (stepState (-sOpt) (-x) opt) := by
        rw [hopt_neg]; exact validState_neg_iff.mpr hopt
      have hmain := expPotential_step_nonneg hBe hm hsOpt' hx' hopt' (by linarith : 0 ≤ -s)
      have hphi_sym1 : expPotential B (-s) (-sOpt) = expPotential B s sOpt := by
        have hns : 0 ≤ -s := by linarith
        have hns' : ¬ (0 ≤ s) := by linarith
        simp only [expPotential, expThreshold_neg, optDist, hns, hns', ↓reduceIte]
        congr 1; ring
      have hphi_sym2 : expPotential B (-(stepState s x (expRule B s x)))
          (-(stepState sOpt x opt)) =
          expPotential B (stepState s x (expRule B s x)) (stepState sOpt x opt) := by
        rcases lt_or_gt_of_ne hs'0 with hlt | hgt
        · have h1 : 0 ≤ -(stepState s x (expRule B s x)) := by linarith
          have h2 : ¬ (0 ≤ stepState s x (expRule B s x)) := by linarith
          simp only [expPotential, expThreshold_neg, optDist, h1, h2, ↓reduceIte]
          congr 1; ring
        · have h1 : ¬ (0 ≤ -(stepState s x (expRule B s x))) := by linarith
          have h2 : 0 ≤ stepState s x (expRule B s x) := by linarith
          simp only [expPotential, expThreshold_neg, optDist, h1, h2, ↓reduceIte]
          congr 1
      rw [hstep_neg, hopt_neg, hphi_sym1, hphi_sym2, expRule_neg] at hmain
      exact hmain

private theorem expPotential_telescope {B m s sOpt : ℝ} {σ : List ℝ} {cs : List Bool}
    (hBe : Real.exp 1 < B) (hm : m ≤ scaleParam B)
    (hσ : ValidSeq m σ) (hcs : ValidSchedule B sOpt σ cs) :
    (scheduleGain cs : ℝ) +
      expPotential B (DetAlg.memorylessState (expRule B) s σ) (scheduleState sOpt σ cs) -
      expPotential B s sOpt ≤
      16 * Real.log B * (scheduleGain (DetAlg.memorylessChoices (expRule B) s σ) : ℝ) := by
  induction σ generalizing s sOpt cs with
  | nil =>
    cases cs with
    | nil => simp
    | cons _ _ => exact False.elim hcs
  | cons x σ ih =>
    cases cs with
    | nil => exact False.elim hcs
    | cons c cs =>
      rw [validSeq_cons] at hσ
      rw [validSchedule_cons_iff] at hcs
      have hstep := expPotential_step hBe hm hcs.1 hσ.1 hcs.2.init_valid (s := s) (opt := c)
      have hrest := ih hσ.2 hcs.2 (s := stepState s x (expRule B s x))
      simp only [DetAlg.memorylessState_cons, scheduleState_cons, scheduleGain_cons,
        DetAlg.memorylessChoices_cons, Nat.cast_add]
      cases c <;> cases hgr : expRule B s x
      all_goals
        simp only [hgr, Bool.false_eq_true, ↓reduceIte,
          Nat.cast_one, Nat.cast_zero] at hstep hrest ⊢
        linarith

/-- **Theorem 3 (`\label{thm:det-logB}`, explicit uniform bound)**: for all `B ≥ 4.1`,
`m ≤ B / ln B`, any valid initial state `s₀ ∈ [-B, B]`, and any valid sequence `σ`,
`16 * ln B * Exp(σ) ≥ OPT(σ) - 3 * B * ln B`. -/
theorem thm_det_logB_explicit {B m s₀ : ℝ}
    (hB : 4.1 ≤ B) (hm : m ≤ scaleParam B) (hs₀ : ValidState B s₀)
    {σ : List ℝ} (hσ : ValidSeq m σ) :
    (optGain B s₀ σ : ℝ) - 3 * B * Real.log B ≤
      16 * Real.log B * ((expAlg hB hm).gain s₀ σ : ℝ) := by
  have hBe : Real.exp 1 < B := by linarith [Real.exp_one_lt_d9]
  have hB1 : 1 < B := by linarith
  obtain ⟨cs, hcs, hgain⟩ := exists_validSchedule_optGain hs₀ σ
  have htel := expPotential_telescope hBe hm hσ hcs (s := s₀)
  have hphi0 : expPotential B s₀ s₀ ≤ 3 * B * Real.log B := expPotential_le hB1 hs₀ hs₀
  have hphi1 : 0 ≤ expPotential B (DetAlg.memorylessState (expRule B) s₀ σ)
      (scheduleState s₀ σ cs) := expPotential_nonneg hB1 hcs.final_valid
  rw [← hgain, expAlg, expAlgOfCondition, DetAlg.gain_ofMemoryless]
  linarith

/-- **Theorem 3 (`\label{thm:det-logB}`, `main.tex:540-543`)**: Algorithm 1 (`Exp`) is
`(16 * ln B)`-competitive (hence `O(log B)`-competitive) uniformly over all valid initial states
whenever `B ≥ 4.1` and `m ≤ B / ln B`. -/
theorem thm_det_logB {B m : ℝ} (hB : 4.1 ≤ B) (hm : m ≤ scaleParam B) :
    (expAlg hB hm).IsCompetitive (16 * Real.log B) :=
  ⟨3 * B * Real.log B, fun _ hs₀ _ hσ => thm_det_logB_explicit hB hm hs₀ hσ⟩

/-- **Theorem 3 (`main.tex:654`, `s₀ = 0` specialization)**: when starting from `s₀ = 0`, the
additive constant satisfies `Φ(0) = 2 * ln B ≤ 4 * B`. -/
theorem thm_det_logB_zero_init {B m : ℝ} (hB : 4.1 ≤ B) (hm : m ≤ scaleParam B)
    {σ : List ℝ} (hσ : ValidSeq m σ) :
    (optGain B 0 σ : ℝ) - 4 * B ≤ 16 * Real.log B * ((expAlg hB hm).gain 0 σ : ℝ) := by
  have hBe : Real.exp 1 < B := by linarith [Real.exp_one_lt_d9]
  have hB1 : 1 < B := by linarith
  have hBpos : 0 < B := by linarith
  have hs₀ : ValidState B 0 := validState_zero hBpos.le
  obtain ⟨cs, hcs, hgain⟩ := exists_validSchedule_optGain hs₀ σ
  have htel := expPotential_telescope hBe hm hσ hcs (s := 0)
  have hphi1 : 0 ≤ expPotential B (DetAlg.memorylessState (expRule B) 0 σ)
      (scheduleState 0 σ cs) := expPotential_nonneg hB1 hcs.final_valid
  have hphi0 : expPotential B 0 0 ≤ 4 * B := by
    have hlog_le : Real.log B ≤ B := by linarith [Real.log_le_sub_one_of_pos hBpos]
    have heq : expPotential B 0 0 = 2 * Real.log B := by
      simp only [expPotential, optDist, le_refl, ↓reduceIte, sub_zero, expThreshold_zero,
        scaleParam]
      field_simp
    linarith
  rw [← hgain, expAlg, expAlgOfCondition, DetAlg.gain_ofMemoryless]
  linarith

/-- Non-vacuity witness for Algorithm 1 and Theorems 2–3: at `B = 10`, `m = 2`, `s₀ = 0`, all
hypotheses hold simultaneously (`4.1 ≤ B`, `1 ≤ m ≤ B / ln B`, `ValidState B s₀`) and `expAlg`
is `(16 * ln 10)`-competitive while achieving gain `3` on `[2, -2, 2]`. -/
theorem expAlg_nonvacuous :
    ∃ (hB : (4.1 : ℝ) ≤ 10) (hm : (2 : ℝ) ≤ scaleParam 10),
      ValidState 10 0 ∧ ValidSeq 2 [2, -2, 2] ∧
        (expAlg hB hm).IsCompetitive (16 * Real.log 10) ∧
        (expAlg hB hm).gain 0 [2, -2, 2] = 3 := by
  have hB : (4.1 : ℝ) ≤ 10 := by norm_num
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hlog10_le5 : Real.log 10 ≤ 5 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : (2 : ℝ) ^ 5 ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) he 5
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow
    linarith
  have hm : (2 : ℝ) ≤ scaleParam 10 := by
    rw [scaleParam, le_div_iff₀ hlog10_pos]
    linarith
  refine ⟨hB, hm, validState_zero (by norm_num), ?_, thm_det_logB hB hm, ?_⟩
  · exact validSeq_cons.mpr ⟨validItem_of_pos (by norm_num) (by norm_num),
      validSeq_cons.mpr ⟨validItem_of_neg (by norm_num) (by norm_num),
        validSeq_cons.mpr ⟨validItem_of_pos (by norm_num) (by norm_num), validSeq_nil 2⟩⟩⟩
  · rw [expAlg, expAlgOfCondition, DetAlg.gain_ofMemoryless]
    have h0 : expRule 10 0 2 = true := by
      rw [expRule_eq_true_iff]
      right
      rw [expThreshold_zero]
      simpa using hm
    have h1 : expRule 10 2 (-2) = true := by
      rw [expRule_eq_true_iff]
      left
      norm_num
    simp [h0, h1]

end Papers.arxiv_2604_08205
