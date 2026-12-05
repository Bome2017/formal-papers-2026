module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haishan Ye, "High-Probability Last-Iterate Guarantees for Two-Point Gaussian Zeroth-Order
Stochastic Gradient Descent", arXiv:2605.26547v2, https://arxiv.org/abs/2605.26547. Original paper
copyright (c) 2026 Haishan Ye, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2605_26547/README.md. -/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Harmonic Sums and Deterministic Scales

Harmonic-sum integral comparisons on shifted integer intervals `Finset.Ico k K` with offset `T₀`
and the deterministic algorithmic scales, logarithmic factors, and suffix weights used in the
high-probability last-iterate convergence analysis of two-point Gaussian zeroth-order SGD.

## Main declarations

* `Papers.arxiv_2605_26547.log_div_le_sum_Ico_inv_add`,
  `Papers.arxiv_2605_26547.sum_Ico_succ_inv_add_le_log_div`,
  `Papers.arxiv_2605_26547.sum_Ico_inv_add_le_one_add_log_div`,
  `Papers.arxiv_2605_26547.one_add_log_div_le_one_add_log`,
  `Papers.arxiv_2605_26547.sum_Ico_inv_add_sq_le_two_div`: harmonic sum bounds
  (`\label{lem:T_sum}` and auxiliary inequalities).
* `Papers.arxiv_2605_26547.zoStochT0`, `Papers.arxiv_2605_26547.zoStochAlpha`,
  `Papers.arxiv_2605_26547.zoTk`, `Papers.arxiv_2605_26547.zoLambda`,
  `Papers.arxiv_2605_26547.zoJT`, `Papers.arxiv_2605_26547.zoSParam`,
  `Papers.arxiv_2605_26547.zoGamma`, `Papers.arxiv_2605_26547.zoCDelta`,
  `Papers.arxiv_2605_26547.zoTheta`, `Papers.arxiv_2605_26547.zoCRho`,
  `Papers.arxiv_2605_26547.zoRho`, `Papers.arxiv_2605_26547.zoRhoSuffix`,
  `Papers.arxiv_2605_26547.zoCalC`, `Papers.arxiv_2605_26547.zoABar`: deterministic scales.
* `Papers.arxiv_2605_26547.zoRho_le`, `Papers.arxiv_2605_26547.zoRhoSuffix_le`,
  `Papers.arxiv_2605_26547.le_zoRhoSuffix`,
  `Papers.arxiv_2605_26547.zoRhoSuffix_le_exp_one_mul_zoRhoSuffix`: deterministic suffix-weight
  bounds (`\label{lem:c_rho}` and terminal suffix comparison).

## Source correspondence

* `\label{lem:T_sum}`, `\eqref{eq:T_sum}`, `\eqref{eq:T_sum_1}`:
  `Papers.arxiv_2605_26547.log_div_le_sum_Ico_inv_add`,
  `Papers.arxiv_2605_26547.sum_Ico_inv_add_le_one_add_log_div`,
  `Papers.arxiv_2605_26547.one_add_log_div_le_one_add_log`,
  `Papers.arxiv_2605_26547.sum_Ico_inv_add_sq_le_two_div`.
* `\label{alg:SA_1}`, Section 3, `\eqref{eq:rho_k}`, `\eqref{eq:rho_kk}`,
  `\eqref{eq:cC}`, `\eqref{eq:Abar_product_linear}`:
  `Papers.arxiv_2605_26547.zoStochT0`, `Papers.arxiv_2605_26547.zoStochAlpha`,
  `Papers.arxiv_2605_26547.zoTk`, `Papers.arxiv_2605_26547.zoLambda`,
  `Papers.arxiv_2605_26547.zoJT`, `Papers.arxiv_2605_26547.zoSParam`,
  `Papers.arxiv_2605_26547.zoGamma`, `Papers.arxiv_2605_26547.zoCDelta`,
  `Papers.arxiv_2605_26547.zoTheta`, `Papers.arxiv_2605_26547.zoCRho`,
  `Papers.arxiv_2605_26547.zoRho`, `Papers.arxiv_2605_26547.zoRhoSuffix`,
  `Papers.arxiv_2605_26547.zoCalC`, `Papers.arxiv_2605_26547.zoABar`.
* `\label{lem:c_rho}`, `\eqref{eq:c_rho}`, `\eqref{eq:c_rho_lower}`, `\eqref{eq:c-rho}`,
  `\eqref{eq:terminal_suffix_compare}`:
  `Papers.arxiv_2605_26547.zoRho_le`, `Papers.arxiv_2605_26547.zoRhoSuffix_le`,
  `Papers.arxiv_2605_26547.le_zoRhoSuffix`,
  `Papers.arxiv_2605_26547.zoRhoSuffix_le_exp_one_mul_zoRhoSuffix`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_26547

open Real

/-! ### 1. Harmonic sum comparisons -/

section HarmonicSums

private lemma log_add_one_div_le {x : ℝ} (hx : 0 < x) :
    Real.log ((x + 1) / x) ≤ 1 / x := by
  have hpos : 0 < (x + 1) / x := by positivity
  have h := Real.log_le_sub_one_of_pos hpos
  have heq : (x + 1) / x - 1 = 1 / x := by field_simp [hx.ne']; ring
  linarith

private lemma one_div_add_one_le_log {x : ℝ} (hx : 0 < x) :
    1 / (x + 1) ≤ Real.log ((x + 1) / x) := by
  have hpos : 0 < (x + 1) / x := by positivity
  have h := Real.one_sub_inv_le_log_of_pos hpos
  have heq : 1 - ((x + 1) / x)⁻¹ = 1 / (x + 1) := by field_simp [hx.ne']; ring
  linarith

private lemma sum_Ico_sub_eq {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℝ) :
    ∑ t ∈ Finset.Ico a b, (f (t + 1) - f t) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ih]
    ring

private lemma sum_Ico_succ_eq {k K : ℕ} (hkK : k + 1 ≤ K) (g : ℕ → ℝ) :
    ∑ t ∈ Finset.Ico (k + 1) K, g t = ∑ s ∈ Finset.Ico k (K - 1), g (s + 1) := by
  induction K, hkK using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have h1 : k ≤ m - 1 := by omega
    have h2 : m - 1 + 1 = m := by omega
    rw [Finset.sum_Ico_succ_top hm, ih, Nat.add_sub_cancel]
    conv_rhs => rw [← h2, Finset.sum_Ico_succ_top h1, h2]

private lemma sum_Ico_log_ratio_eq {a b : ℕ} (hab : a ≤ b) {T₀ : ℝ} (hT₀ : 0 < T₀) :
    ∑ t ∈ Finset.Ico a b, Real.log (((t : ℝ) + 1 + T₀) / ((t : ℝ) + T₀)) =
      Real.log (((b : ℝ) + T₀) / ((a : ℝ) + T₀)) := by
  have ha : 0 < (a : ℝ) + T₀ := by positivity
  have hb : 0 < (b : ℝ) + T₀ := by positivity
  have hterm : ∀ t : ℕ,
      Real.log (((t : ℝ) + 1 + T₀) / ((t : ℝ) + T₀)) =
        Real.log (((t + 1 : ℕ) : ℝ) + T₀) - Real.log ((t : ℝ) + T₀) := fun t ↦ by
    have ht0 : 0 < (t : ℝ) + T₀ := by positivity
    have ht1 : 0 < (t : ℝ) + 1 + T₀ := by positivity
    rw [Real.log_div ht1.ne' ht0.ne']
    push_cast
    ring_nf
  simp_rw [hterm]
  rw [sum_Ico_sub_eq hab (fun t ↦ Real.log ((t : ℝ) + T₀)), Real.log_div hb.ne' ha.ne']

/-- Harmonic sum lower bound: for `k ≤ K` and `0 < T₀`,
`Real.log (((K : ℝ) + T₀) / ((k : ℝ) + T₀)) ≤ ∑ t ∈ Finset.Ico k K, 1 / ((t : ℝ) + T₀)`. -/
theorem log_div_le_sum_Ico_inv_add {k K : ℕ} (hkK : k ≤ K) {T₀ : ℝ} (hT₀ : 0 < T₀) :
    Real.log (((K : ℝ) + T₀) / ((k : ℝ) + T₀)) ≤
      ∑ t ∈ Finset.Ico k K, 1 / ((t : ℝ) + T₀) := by
  rw [← sum_Ico_log_ratio_eq hkK hT₀]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  have ht : 0 < (t : ℝ) + T₀ := by positivity
  simpa only [add_right_comm] using log_add_one_div_le ht

/-- Auxiliary shifted harmonic sum upper bound: for `k + 1 ≤ K` and `0 < T₀`,
`∑ t ∈ Finset.Ico (k + 1) K, 1 / ((t : ℝ) + T₀) ≤ Real.log (((K : ℝ) + T₀) / ((k : ℝ) + T₀))`. -/
theorem sum_Ico_succ_inv_add_le_log_div {k K : ℕ} (hkK : k + 1 ≤ K) {T₀ : ℝ} (hT₀ : 0 < T₀) :
    ∑ t ∈ Finset.Ico (k + 1) K, 1 / ((t : ℝ) + T₀) ≤
      Real.log (((K : ℝ) + T₀) / ((k : ℝ) + T₀)) := by
  have hkK_sub : k ≤ K - 1 := by omega
  calc ∑ t ∈ Finset.Ico (k + 1) K, 1 / ((t : ℝ) + T₀)
      = ∑ s ∈ Finset.Ico k (K - 1), 1 / (((s + 1 : ℕ) : ℝ) + T₀) :=
        sum_Ico_succ_eq hkK (fun t ↦ 1 / ((t : ℝ) + T₀))
    _ ≤ ∑ s ∈ Finset.Ico k (K - 1), Real.log (((s : ℝ) + 1 + T₀) / ((s : ℝ) + T₀)) := by
        refine Finset.sum_le_sum fun s _ ↦ ?_
        have hs : 0 < (s : ℝ) + T₀ := by positivity
        push_cast
        simpa only [add_right_comm] using one_div_add_one_le_log hs
    _ = Real.log ((((K - 1 : ℕ) : ℝ) + T₀) / ((k : ℝ) + T₀)) :=
        sum_Ico_log_ratio_eq hkK_sub hT₀
    _ ≤ Real.log (((K : ℝ) + T₀) / ((k : ℝ) + T₀)) := by
        have hk0 : 0 < (k : ℝ) + T₀ := by positivity
        have hKm0 : 0 < ((K - 1 : ℕ) : ℝ) + T₀ := by positivity
        refine Real.log_le_log (div_pos hKm0 hk0) ?_
        refine div_le_div_of_nonneg_right ?_ hk0.le
        have hle : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (Nat.sub_le K 1)
        linarith

/-- Harmonic sum upper bound: for `k ≤ K` and `1 ≤ T₀`,
`∑ t ∈ Finset.Ico k K, 1 / ((t : ℝ) + T₀) ≤ 1 + Real.log (((K : ℝ) + T₀) / ((k : ℝ) + T₀))`. -/
theorem sum_Ico_inv_add_le_one_add_log_div {k K : ℕ} (hkK : k ≤ K) {T₀ : ℝ} (hT₀ : 1 ≤ T₀) :
    ∑ t ∈ Finset.Ico k K, 1 / ((t : ℝ) + T₀) ≤
      1 + Real.log (((K : ℝ) + T₀) / ((k : ℝ) + T₀)) := by
  have hT₀_pos : 0 < T₀ := by linarith
  rcases eq_or_lt_of_le hkK with rfl | hlt
  · simp
  · have hsucc : k + 1 ≤ K := hlt
    rw [Finset.sum_eq_sum_Ico_succ_bot hlt]
    have hfirst : 1 / ((k : ℝ) + T₀) ≤ 1 := by
      have hk1 : 1 ≤ (k : ℝ) + T₀ := by linarith [Nat.cast_nonneg (α := ℝ) k]
      exact div_le_one_of_le₀ hk1 (by linarith)
    linarith [sum_Ico_succ_inv_add_le_log_div hsucc hT₀_pos]

/-- Dropping the denominator `(k : ℝ) + T₀ ≥ 1` in the logarithmic upper bound:
for `1 ≤ T₀`,
`1 + Real.log (((K : ℝ) + T₀) / ((k : ℝ) + T₀)) ≤ 1 + Real.log ((K : ℝ) + T₀)`. -/
theorem one_add_log_div_le_one_add_log (k K : ℕ) {T₀ : ℝ} (hT₀ : 1 ≤ T₀) :
    1 + Real.log (((K : ℝ) + T₀) / ((k : ℝ) + T₀)) ≤ 1 + Real.log ((K : ℝ) + T₀) := by
  have hk1 : 1 ≤ (k : ℝ) + T₀ := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hK0 : 0 < (K : ℝ) + T₀ := by linarith [Nat.cast_nonneg (α := ℝ) K]
  have hdiv : ((K : ℝ) + T₀) / ((k : ℝ) + T₀) ≤ (K : ℝ) + T₀ :=
    div_le_self hK0.le hk1
  have hpos : 0 < ((K : ℝ) + T₀) / ((k : ℝ) + T₀) := div_pos hK0 (by linarith)
  linarith [Real.log_le_log hpos hdiv]

/-- Squared harmonic sum upper bound: for `k ≤ K` and `1 ≤ T₀`,
`∑ t ∈ Finset.Ico k K, 1 / ((t : ℝ) + T₀) ^ 2 ≤ 2 / ((k : ℝ) + T₀)`. -/
theorem sum_Ico_inv_add_sq_le_two_div {k K : ℕ} (hkK : k ≤ K) {T₀ : ℝ} (hT₀ : 1 ≤ T₀) :
    ∑ t ∈ Finset.Ico k K, 1 / ((t : ℝ) + T₀) ^ 2 ≤ 2 / ((k : ℝ) + T₀) := by
  have hk1 : 1 ≤ (k : ℝ) + T₀ := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hk0 : 0 < (k : ℝ) + T₀ := by linarith
  rcases eq_or_lt_of_le hkK with rfl | hlt
  · rw [Finset.Ico_self, Finset.sum_empty]
    positivity
  · have hsucc : k + 1 ≤ K := hlt
    have hkK_sub : k ≤ K - 1 := by omega
    rw [Finset.sum_eq_sum_Ico_succ_bot hlt]
    have hfirst : 1 / ((k : ℝ) + T₀) ^ 2 ≤ 1 / ((k : ℝ) + T₀) := by
      have hsq : (k : ℝ) + T₀ ≤ ((k : ℝ) + T₀) ^ 2 := le_self_pow₀ hk1 (by norm_num)
      exact one_div_le_one_div_of_le hk0 hsq
    have htail :
        ∑ t ∈ Finset.Ico (k + 1) K, 1 / ((t : ℝ) + T₀) ^ 2 ≤ 1 / ((k : ℝ) + T₀) := by
      calc ∑ t ∈ Finset.Ico (k + 1) K, 1 / ((t : ℝ) + T₀) ^ 2
          = ∑ s ∈ Finset.Ico k (K - 1), 1 / (((s + 1 : ℕ) : ℝ) + T₀) ^ 2 :=
            sum_Ico_succ_eq hsucc (fun t ↦ 1 / ((t : ℝ) + T₀) ^ 2)
        _ ≤ ∑ s ∈ Finset.Ico k (K - 1),
              (1 / ((s : ℝ) + T₀) - 1 / (((s + 1 : ℕ) : ℝ) + T₀)) := by
            refine Finset.sum_le_sum fun s _ ↦ ?_
            have hs0 : 0 < (s : ℝ) + T₀ := by linarith [Nat.cast_nonneg (α := ℝ) s]
            have hs1 : 0 < ((s + 1 : ℕ) : ℝ) + T₀ := by positivity
            have hle : ((s : ℝ) + T₀) * (((s + 1 : ℕ) : ℝ) + T₀) ≤
                (((s + 1 : ℕ) : ℝ) + T₀) ^ 2 := by
              have hs_le : (s : ℝ) + T₀ ≤ ((s + 1 : ℕ) : ℝ) + T₀ := by push_cast; linarith
              rw [sq]
              exact mul_le_mul_of_nonneg_right hs_le hs1.le
            have hdiff :
                1 / ((s : ℝ) + T₀) - 1 / (((s + 1 : ℕ) : ℝ) + T₀) =
                  1 / (((s : ℝ) + T₀) * (((s + 1 : ℕ) : ℝ) + T₀)) := by
              push_cast
              field_simp [hs0.ne']
              ring
            rw [hdiff]
            exact one_div_le_one_div_of_le (mul_pos hs0 hs1) hle
        _ = 1 / ((k : ℝ) + T₀) - 1 / (((K - 1 : ℕ) : ℝ) + T₀) := by
            have hneg :
                ∑ s ∈ Finset.Ico k (K - 1),
                  (1 / ((s : ℝ) + T₀) - 1 / (((s + 1 : ℕ) : ℝ) + T₀)) =
                -(∑ s ∈ Finset.Ico k (K - 1),
                  (1 / (((s + 1 : ℕ) : ℝ) + T₀) - 1 / ((s : ℝ) + T₀))) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun s _ ↦ by ring
            rw [hneg, sum_Ico_sub_eq hkK_sub (fun s ↦ 1 / ((s : ℝ) + T₀))]
            ring
        _ ≤ 1 / ((k : ℝ) + T₀) := by
            have hKm : 0 ≤ 1 / (((K - 1 : ℕ) : ℝ) + T₀) := by positivity
            linarith
    calc 1 / ((k : ℝ) + T₀) ^ 2 + ∑ t ∈ Finset.Ico (k + 1) K, 1 / ((t : ℝ) + T₀) ^ 2
        ≤ 1 / ((k : ℝ) + T₀) + 1 / ((k : ℝ) + T₀) := add_le_add hfirst htail
      _ = 2 / ((k : ℝ) + T₀) := by ring

/-- Combined form of `\label{lem:T_sum}` for `k < K` and `1 < T₀`. -/
theorem lem_T_sum {k K : ℕ} (hkK : k < K) {T₀ : ℝ} (hT₀ : 1 < T₀) :
    Real.log (((K : ℝ) + T₀) / ((k : ℝ) + T₀)) ≤ ∑ t ∈ Finset.Ico k K, 1 / ((t : ℝ) + T₀) ∧
      ∑ t ∈ Finset.Ico k K, 1 / ((t : ℝ) + T₀) ≤
        1 + Real.log (((K : ℝ) + T₀) / ((k : ℝ) + T₀)) ∧
      1 + Real.log (((K : ℝ) + T₀) / ((k : ℝ) + T₀)) ≤ 1 + Real.log ((K : ℝ) + T₀) ∧
      ∑ t ∈ Finset.Ico k K, 1 / ((t : ℝ) + T₀) ^ 2 ≤ 2 / ((k : ℝ) + T₀) :=
  ⟨log_div_le_sum_Ico_inv_add hkK.le (by linarith),
   sum_Ico_inv_add_le_one_add_log_div hkK.le hT₀.le,
   one_add_log_div_le_one_add_log k K hT₀.le,
   sum_Ico_inv_add_sq_le_two_div hkK.le hT₀.le⟩

end HarmonicSums

/-! ### 2. Deterministic scales and suffix weights -/

section DeterministicScales

/-- Initial time-shift scale `T₀ = 32 * d * L / μ`. -/
def zoStochT0 (d : ℕ) (L μ : ℝ) : ℝ :=
  32 * (d : ℝ) * L / μ

/-- Defining formula for `Papers.arxiv_2605_26547.zoStochT0`. -/
theorem zoStochT0_def (d : ℕ) (L μ : ℝ) :
    zoStochT0 d L μ = 32 * (d : ℝ) * L / μ := by
  rfl

/-- Finite-difference smoothing radius `α = 1 / sqrt (d * (T + T₀))`. -/
def zoStochAlpha (d T : ℕ) (T₀ : ℝ) : ℝ :=
  1 / Real.sqrt ((d : ℝ) * ((T : ℝ) + T₀))

/-- Defining formula for `Papers.arxiv_2605_26547.zoStochAlpha`. -/
theorem zoStochAlpha_def (d T : ℕ) (T₀ : ℝ) :
    zoStochAlpha d T T₀ = 1 / Real.sqrt ((d : ℝ) * ((T : ℝ) + T₀)) := by
  rfl

/-- Shifted time index `T_k = k + T₀`. -/
def zoTk (k : ℕ) (T₀ : ℝ) : ℝ :=
  (k : ℝ) + T₀

/-- Defining formula for `Papers.arxiv_2605_26547.zoTk`. -/
theorem zoTk_def (k : ℕ) (T₀ : ℝ) :
    zoTk k T₀ = (k : ℝ) + T₀ := by
  rfl

/-- Logarithmic horizon factor `Λ = log (T + T₀)`. -/
def zoLambda (T : ℕ) (T₀ : ℝ) : ℝ :=
  Real.log ((T : ℝ) + T₀)

/-- Defining formula for `Papers.arxiv_2605_26547.zoLambda`. -/
theorem zoLambda_def (T : ℕ) (T₀ : ℝ) :
    zoLambda T T₀ = Real.log ((T : ℝ) + T₀) := by
  rfl

/-- Dyadic-scale count `J_T = 1 + ⌈log₂ (T * (T + T₀) / T₀)⌉`. -/
def zoJT (T : ℕ) (T₀ : ℝ) : ℕ :=
  1 + Nat.ceil (Real.log ((T : ℝ) * ((T : ℝ) + T₀) / T₀) / Real.log 2)

/-- Defining formula for `Papers.arxiv_2605_26547.zoJT`. -/
theorem zoJT_def (T : ℕ) (T₀ : ℝ) :
    zoJT T T₀ = 1 + Nat.ceil (Real.log ((T : ℝ) * ((T : ℝ) + T₀) / T₀) / Real.log 2) := by
  rfl

/-- Problem-scale parameter `S = e + T₀ + d + Δ₀ + L + μ⁻¹ + σ²`. -/
def zoSParam (T₀ : ℝ) (d : ℕ) (Δ₀ L μ σ : ℝ) : ℝ :=
  Real.exp 1 + T₀ + (d : ℝ) + Δ₀ + L + μ⁻¹ + σ ^ 2

/-- Defining formula for `Papers.arxiv_2605_26547.zoSParam`. -/
theorem zoSParam_def (T₀ : ℝ) (d : ℕ) (Δ₀ L μ σ : ℝ) :
    zoSParam T₀ d Δ₀ L μ σ = Real.exp 1 + T₀ + (d : ℝ) + Δ₀ + L + μ⁻¹ + σ ^ 2 := by
  rfl

/-- Stitched confidence factor
`Γ_T(δ) = 1 + log (1 / δ) + log J_T + log (e + T₀) + log (log (e + S))`. -/
def zoGamma (T : ℕ) (T₀ : ℝ) (d : ℕ) (Δ₀ L μ σ δ : ℝ) : ℝ :=
  1 + Real.log (1 / δ) + Real.log (zoJT T T₀) + Real.log (Real.exp 1 + T₀) +
    Real.log (Real.log (Real.exp 1 + zoSParam T₀ d Δ₀ L μ σ))

/-- Defining formula for `Papers.arxiv_2605_26547.zoGamma`. -/
theorem zoGamma_def (T : ℕ) (T₀ : ℝ) (d : ℕ) (Δ₀ L μ σ δ : ℝ) :
    zoGamma T T₀ d Δ₀ L μ σ δ =
      1 + Real.log (1 / δ) + Real.log (zoJT T T₀) + Real.log (Real.exp 1 + T₀) +
        Real.log (Real.log (Real.exp 1 + zoSParam T₀ d Δ₀ L μ σ)) := by
  rfl

/-- Logarithmic confidence ratio `c_δ = Γ / Λ`. -/
def zoCDelta (T : ℕ) (T₀ Γ : ℝ) : ℝ :=
  Γ / zoLambda T T₀

/-- Defining formula for `Papers.arxiv_2605_26547.zoCDelta`. -/
theorem zoCDelta_def (T : ℕ) (T₀ Γ : ℝ) :
    zoCDelta T T₀ Γ = Γ / zoLambda T T₀ := by
  rfl

/-- Induction scale `Θ_T = Λ * Γ`. -/
def zoTheta (T : ℕ) (T₀ Γ : ℝ) : ℝ :=
  zoLambda T T₀ * Γ

/-- Defining formula for `Papers.arxiv_2605_26547.zoTheta`. -/
theorem zoTheta_def (T : ℕ) (T₀ Γ : ℝ) :
    zoTheta T T₀ Γ = zoLambda T T₀ * Γ := by
  rfl

/-- Suffix comparison constant `c_ρ = 2 * exp (2 * C / T₀ * Γ)`. -/
def zoCRho (C T₀ Γ : ℝ) : ℝ :=
  2 * Real.exp (2 * C / T₀ * Γ)

/-- Defining formula for `Papers.arxiv_2605_26547.zoCRho`. -/
theorem zoCRho_def (C T₀ Γ : ℝ) :
    zoCRho C T₀ Γ = 2 * Real.exp (2 * C / T₀ * Γ) := by
  rfl

/-- Initial exponential weight `ρ_K = exp (-∑_{t=0}^{K-1} 1 / T_t + (2 * C / T₀) * Γ)`. -/
def zoRho (C T₀ Γ : ℝ) (K : ℕ) : ℝ :=
  Real.exp (-∑ t ∈ Finset.range K, 1 / zoTk t T₀ + 2 * C / T₀ * Γ)

/-- Defining formula for `Papers.arxiv_2605_26547.zoRho`. -/
theorem zoRho_def (C T₀ Γ : ℝ) (K : ℕ) :
    zoRho C T₀ Γ K = Real.exp (-∑ t ∈ Finset.range K, 1 / zoTk t T₀ + 2 * C / T₀ * Γ) := by
  rfl

/-- Suffix exponential weight
`ρ_{K,k} = exp (-∑_{t=k+1}^{K-1} 1 / T_t + (2 * C / T₀) * Γ)`. -/
def zoRhoSuffix (C T₀ Γ : ℝ) (K k : ℕ) : ℝ :=
  Real.exp (-∑ t ∈ Finset.Ico (k + 1) K, 1 / zoTk t T₀ + 2 * C / T₀ * Γ)

/-- Defining formula for `Papers.arxiv_2605_26547.zoRhoSuffix`. -/
theorem zoRhoSuffix_def (C T₀ Γ : ℝ) (K k : ℕ) :
    zoRhoSuffix C T₀ Γ K k =
      Real.exp (-∑ t ∈ Finset.Ico (k + 1) K, 1 / zoTk t T₀ + 2 * C / T₀ * Γ) := by
  rfl

/-- Induction constant `𝒞` from `Eq.~\eqref{eq:cC}`. -/
def zoCalC (C_abs C : ℝ) (T d : ℕ) (T₀ Δ₀ L μ σ Γ : ℝ) : ℝ :=
  let cρ := zoCRho C T₀ Γ
  let cδ := zoCDelta T T₀ Γ
  let Θ := zoTheta T T₀ Γ
  max (Δ₀ * T₀ / ((d : ℝ) * Θ))
    (max (8 * cρ * T₀ * Δ₀ / ((d : ℝ) * Θ))
      (max (C_abs * L * σ ^ 2 * cρ ^ 2 / μ ^ 2 * (1 + cδ / T₀))
        (max (C_abs * L * cρ * σ ^ 2 / (μ ^ 2 * Γ) * (1 + (d : ℝ) * cδ / T₀))
          (C_abs * cρ * (1 + cδ) / Γ * (1 + L ^ 2 / μ + L ^ 3 / μ ^ 2)))))

/-- Defining formula for `Papers.arxiv_2605_26547.zoCalC`. -/
theorem zoCalC_def (C_abs C : ℝ) (T d : ℕ) (T₀ Δ₀ L μ σ Γ : ℝ) :
    zoCalC C_abs C T d T₀ Δ₀ L μ σ Γ =
      let cρ := zoCRho C T₀ Γ
      let cδ := zoCDelta T T₀ Γ
      let Θ := zoTheta T T₀ Γ
      max (Δ₀ * T₀ / ((d : ℝ) * Θ))
        (max (8 * cρ * T₀ * Δ₀ / ((d : ℝ) * Θ))
          (max (C_abs * L * σ ^ 2 * cρ ^ 2 / μ ^ 2 * (1 + cδ / T₀))
            (max (C_abs * L * cρ * σ ^ 2 / (μ ^ 2 * Γ) * (1 + (d : ℝ) * cδ / T₀))
              (C_abs * cρ * (1 + cδ) / Γ * (1 + L ^ 2 / μ + L ^ 3 / μ ^ 2))))) := by
  rfl

/-- Deterministic variance envelope `\bar A_K` from `Eq.~\eqref{eq:Abar_product_linear}`. -/
def zoABar (C_A C_abs C : ℝ) (T d : ℕ) (T₀ Δ₀ L μ σ Γ : ℝ) (K : ℕ) : ℝ :=
  C_A * (L * zoCalC C_abs C T d T₀ Δ₀ L μ σ Γ * (zoCRho C T₀ Γ) ^ 2 *
    zoTheta T T₀ Γ * zoLambda T T₀ / (zoTk K T₀) ^ 2) * (1 + zoCDelta T T₀ Γ / T₀)

/-- Defining formula for `Papers.arxiv_2605_26547.zoABar`. -/
theorem zoABar_def (C_A C_abs C : ℝ) (T d : ℕ) (T₀ Δ₀ L μ σ Γ : ℝ) (K : ℕ) :
    zoABar C_A C_abs C T d T₀ Δ₀ L μ σ Γ K =
      C_A * (L * zoCalC C_abs C T d T₀ Δ₀ L μ σ Γ * (zoCRho C T₀ Γ) ^ 2 *
        zoTheta T T₀ Γ * zoLambda T T₀ / (zoTk K T₀) ^ 2) * (1 + zoCDelta T T₀ Γ / T₀) := by
  rfl

/-! ### 3. Elementary positivity and scale properties -/

theorem zoStochT0_pos {d : ℕ} (hd : 1 ≤ d) {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ) :
    0 < zoStochT0 d L μ := by
  have _hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [zoStochT0_def]
  positivity

theorem one_lt_zoStochT0 {d : ℕ} (hd : 1 ≤ d) {L μ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) :
    1 < zoStochT0 d L μ := by
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have h1 : 1 ≤ L / μ := (one_le_div hμ).mpr hμL
  rw [zoStochT0_def, mul_div_assoc]
  nlinarith

theorem zoStochAlpha_pos {d T : ℕ} (hd : 1 ≤ d) {T₀ : ℝ} (hT₀ : 0 < T₀) :
    0 < zoStochAlpha d T T₀ := by
  have _hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hden : 0 < (d : ℝ) * ((T : ℝ) + T₀) := by positivity
  rw [zoStochAlpha_def]
  exact one_div_pos.mpr (Real.sqrt_pos.mpr hden)

theorem zoTk_pos (k : ℕ) {T₀ : ℝ} (hT₀ : 0 < T₀) : 0 < zoTk k T₀ := by
  rw [zoTk_def]
  positivity

theorem one_lt_zoTk (k : ℕ) {T₀ : ℝ} (hT₀ : 1 < T₀) : 1 < zoTk k T₀ := by
  rw [zoTk_def]
  linarith [Nat.cast_nonneg (α := ℝ) k]

theorem zoLambda_pos {T : ℕ} {T₀ : ℝ} (hT₀ : 1 < T₀) : 0 < zoLambda T T₀ := by
  rw [zoLambda_def]
  exact Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) T])

theorem one_le_zoJT (T : ℕ) (T₀ : ℝ) : 1 ≤ zoJT T T₀ := by
  rw [zoJT_def]
  omega

theorem exp_one_lt_zoSParam {T₀ : ℝ} (hT₀ : 0 < T₀) (d : ℕ) {Δ₀ L μ σ : ℝ}
    (hΔ₀ : 0 ≤ Δ₀) (hL : 0 ≤ L) (hμ : 0 ≤ μ) :
    Real.exp 1 < zoSParam T₀ d Δ₀ L μ σ := by
  rw [zoSParam_def]
  have _hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hμi : 0 ≤ μ⁻¹ := inv_nonneg.mpr hμ
  have hσ : 0 ≤ σ ^ 2 := sq_nonneg σ
  linarith

theorem one_le_zoGamma {T : ℕ} {T₀ : ℝ} (hT₀ : 0 < T₀) (d : ℕ) {Δ₀ L μ σ δ : ℝ}
    (hΔ₀ : 0 ≤ Δ₀) (hL : 0 ≤ L) (hμ : 0 ≤ μ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 ≤ zoGamma T T₀ d Δ₀ L μ σ δ := by
  rw [zoGamma_def]
  have hlog_delta : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  have hlog_J : 0 ≤ Real.log (zoJT T T₀) :=
    Real.log_nonneg (Nat.one_le_cast.mpr (one_le_zoJT T T₀))
  have hlog_T0 : 0 ≤ Real.log (Real.exp 1 + T₀) := by
    refine Real.log_nonneg ?_
    have h1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    linarith
  have hS : Real.exp 1 < zoSParam T₀ d Δ₀ L μ σ := exp_one_lt_zoSParam hT₀ d hΔ₀ hL hμ
  have hlog_S : 1 < Real.log (Real.exp 1 + zoSParam T₀ d Δ₀ L μ σ) := by
    have h1 : Real.exp 1 < Real.exp 1 + zoSParam T₀ d Δ₀ L μ σ := by
      linarith [Real.exp_pos 1]
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h1
  have hlog_log_S : 0 ≤ Real.log (Real.log (Real.exp 1 + zoSParam T₀ d Δ₀ L μ σ)) :=
    Real.log_nonneg hlog_S.le
  linarith

theorem zoCRho_pos (C T₀ Γ : ℝ) : 0 < zoCRho C T₀ Γ := by
  rw [zoCRho_def]
  positivity

theorem zoRho_pos (C T₀ Γ : ℝ) (K : ℕ) : 0 < zoRho C T₀ Γ K := by
  rw [zoRho_def]
  exact Real.exp_pos _

theorem zoRhoSuffix_pos (C T₀ Γ : ℝ) (K k : ℕ) : 0 < zoRhoSuffix C T₀ Γ K k := by
  rw [zoRhoSuffix_def]
  exact Real.exp_pos _

/-! ### 4. Deterministic bounds on `ρ_K` and `ρ_{K,k}` -/

/-- Upper bound on the initial exponential weight (`\label{lem:c_rho}`, Eq.~\eqref{eq:c_rho}):
for `0 < T₀`, `zoRho C T₀ Γ K ≤ zoCRho C T₀ Γ * T₀ / zoTk K T₀`. -/
theorem zoRho_le (C : ℝ) {T₀ : ℝ} (hT₀ : 0 < T₀) (Γ : ℝ) (K : ℕ) :
    zoRho C T₀ Γ K ≤ zoCRho C T₀ Γ * T₀ / zoTk K T₀ := by
  have hlog := log_div_le_sum_Ico_inv_add (Nat.zero_le K) hT₀
  rw [Nat.Ico_zero_eq_range, Nat.cast_zero, zero_add] at hlog
  have hsum_neg : -∑ t ∈ Finset.range K, 1 / zoTk t T₀ ≤ Real.log (T₀ / zoTk K T₀) := by
    have hinv : Real.log (T₀ / ((K : ℝ) + T₀)) = -Real.log (((K : ℝ) + T₀) / T₀) := by
      rw [← Real.log_inv, inv_div]
    simp only [zoTk_def] at hinv ⊢
    linarith
  have hexp_le :
      zoRho C T₀ Γ K ≤ Real.exp (2 * C / T₀ * Γ) * (T₀ / zoTk K T₀) := by
    rw [zoRho_def, Real.exp_add, mul_comm (Real.exp (-∑ t ∈ Finset.range K, 1 / zoTk t T₀))]
    have hmul :
        Real.exp (-∑ t ∈ Finset.range K, 1 / zoTk t T₀) ≤ T₀ / zoTk K T₀ := by
      calc Real.exp (-∑ t ∈ Finset.range K, 1 / zoTk t T₀)
          ≤ Real.exp (Real.log (T₀ / zoTk K T₀)) := Real.exp_le_exp.mpr hsum_neg
        _ = T₀ / zoTk K T₀ := Real.exp_log (div_pos hT₀ (zoTk_pos K hT₀))
    exact mul_le_mul_of_nonneg_left hmul (Real.exp_nonneg _)
  have h2 :
      Real.exp (2 * C / T₀ * Γ) * (T₀ / zoTk K T₀) ≤ zoCRho C T₀ Γ * T₀ / zoTk K T₀ := by
    have hratio : 0 ≤ T₀ / zoTk K T₀ := div_nonneg hT₀.le (zoTk_pos K hT₀).le
    have hle : Real.exp (2 * C / T₀ * Γ) ≤ 2 * Real.exp (2 * C / T₀ * Γ) := by
      linarith [Real.exp_pos (2 * C / T₀ * Γ)]
    calc Real.exp (2 * C / T₀ * Γ) * (T₀ / zoTk K T₀)
        ≤ (2 * Real.exp (2 * C / T₀ * Γ)) * (T₀ / zoTk K T₀) :=
          mul_le_mul_of_nonneg_right hle hratio
      _ = zoCRho C T₀ Γ * T₀ / zoTk K T₀ := by
          rw [zoCRho_def]
          ring
  exact hexp_le.trans h2

/-- Upper bound on the suffix exponential weight (`\label{lem:c_rho}`, Eq.~\eqref{eq:c_rho}):
for `1 ≤ T₀` and `k < K`,
`zoRhoSuffix C T₀ Γ K k ≤ zoCRho C T₀ Γ * zoTk k T₀ / zoTk K T₀`. -/
theorem zoRhoSuffix_le (C : ℝ) {T₀ : ℝ} (hT₀ : 1 ≤ T₀) (Γ : ℝ) {K k : ℕ} (hkK : k < K) :
    zoRhoSuffix C T₀ Γ K k ≤ zoCRho C T₀ Γ * zoTk k T₀ / zoTk K T₀ := by
  have hT₀_pos : 0 < T₀ := by linarith
  have hlog := log_div_le_sum_Ico_inv_add hkK hT₀_pos
  have hsum_neg :
      -∑ t ∈ Finset.Ico (k + 1) K, 1 / zoTk t T₀ ≤
        Real.log (zoTk (k + 1) T₀ / zoTk K T₀) := by
    have hinv :
        Real.log ((((k + 1 : ℕ) : ℝ) + T₀) / ((K : ℝ) + T₀)) =
          -Real.log (((K : ℝ) + T₀) / (((k + 1 : ℕ) : ℝ) + T₀)) := by
      rw [← Real.log_inv, inv_div]
    simp only [zoTk_def] at hinv ⊢
    linarith
  have hexp_le :
      zoRhoSuffix C T₀ Γ K k ≤ Real.exp (2 * C / T₀ * Γ) * (zoTk (k + 1) T₀ / zoTk K T₀) := by
    rw [zoRhoSuffix_def, Real.exp_add,
      mul_comm (Real.exp (-∑ t ∈ Finset.Ico (k + 1) K, 1 / zoTk t T₀))]
    have hmul :
        Real.exp (-∑ t ∈ Finset.Ico (k + 1) K, 1 / zoTk t T₀) ≤
          zoTk (k + 1) T₀ / zoTk K T₀ := by
      calc Real.exp (-∑ t ∈ Finset.Ico (k + 1) K, 1 / zoTk t T₀)
          ≤ Real.exp (Real.log (zoTk (k + 1) T₀ / zoTk K T₀)) := Real.exp_le_exp.mpr hsum_neg
        _ = zoTk (k + 1) T₀ / zoTk K T₀ :=
            Real.exp_log (div_pos (zoTk_pos (k + 1) hT₀_pos) (zoTk_pos K hT₀_pos))
    exact mul_le_mul_of_nonneg_left hmul (Real.exp_nonneg _)
  have hTk1 : zoTk (k + 1) T₀ ≤ 2 * zoTk k T₀ := by
    simp only [zoTk_def]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) k]
  calc zoRhoSuffix C T₀ Γ K k
      ≤ Real.exp (2 * C / T₀ * Γ) * (zoTk (k + 1) T₀ / zoTk K T₀) := hexp_le
    _ ≤ Real.exp (2 * C / T₀ * Γ) * ((2 * zoTk k T₀) / zoTk K T₀) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
        exact div_le_div_of_nonneg_right hTk1 (zoTk_pos K hT₀_pos).le
    _ = zoCRho C T₀ Γ * zoTk k T₀ / zoTk K T₀ := by
        rw [zoCRho_def]
        ring

/-- Lower bound on the suffix exponential weight (`\label{lem:c_rho}`, Eq.~\eqref{eq:c_rho_lower}):
for `0 < T₀` and `k < K`,
`(zoCRho C T₀ Γ / 2) * zoTk k T₀ / zoTk K T₀ ≤ zoRhoSuffix C T₀ Γ K k`. -/
theorem le_zoRhoSuffix (C : ℝ) {T₀ : ℝ} (hT₀ : 0 < T₀) (Γ : ℝ) {K k : ℕ} (hkK : k < K) :
    (zoCRho C T₀ Γ / 2) * zoTk k T₀ / zoTk K T₀ ≤ zoRhoSuffix C T₀ Γ K k := by
  have hlog := sum_Ico_succ_inv_add_le_log_div hkK hT₀
  have hlog_le :
      Real.log (zoTk k T₀ / zoTk K T₀) ≤ -∑ t ∈ Finset.Ico (k + 1) K, 1 / zoTk t T₀ := by
    have hinv :
        Real.log (((k : ℝ) + T₀) / ((K : ℝ) + T₀)) =
          -Real.log (((K : ℝ) + T₀) / ((k : ℝ) + T₀)) := by
      rw [← Real.log_inv, inv_div]
    simp only [zoTk_def] at hinv ⊢
    linarith
  have hmul :
      zoTk k T₀ / zoTk K T₀ ≤
        Real.exp (-∑ t ∈ Finset.Ico (k + 1) K, 1 / zoTk t T₀) := by
    calc zoTk k T₀ / zoTk K T₀
        = Real.exp (Real.log (zoTk k T₀ / zoTk K T₀)) :=
          (Real.exp_log (div_pos (zoTk_pos k hT₀) (zoTk_pos K hT₀))).symm
      _ ≤ Real.exp (-∑ t ∈ Finset.Ico (k + 1) K, 1 / zoTk t T₀) :=
          Real.exp_le_exp.mpr hlog_le
  calc (zoCRho C T₀ Γ / 2) * zoTk k T₀ / zoTk K T₀
      = Real.exp (2 * C / T₀ * Γ) * (zoTk k T₀ / zoTk K T₀) := by
        rw [zoCRho_def]
        ring
    _ ≤ Real.exp (2 * C / T₀ * Γ) *
          Real.exp (-∑ t ∈ Finset.Ico (k + 1) K, 1 / zoTk t T₀) :=
        mul_le_mul_of_nonneg_left hmul (Real.exp_nonneg _)
    _ = zoRhoSuffix C T₀ Γ K k := by
        rw [zoRhoSuffix_def, Real.exp_add, mul_comm]

/-- Terminal comparison for suffix exponential weights (Eq.~\eqref{eq:terminal_suffix_compare}):
for `1 ≤ T₀` and `k < K ≤ T`,
`zoRhoSuffix C T₀ Γ K k ≤ Real.exp 1 * (zoTk T T₀ / zoTk K T₀) * zoRhoSuffix C T₀ Γ T k`. -/
theorem zoRhoSuffix_le_exp_one_mul_zoRhoSuffix (C : ℝ) {T₀ : ℝ} (hT₀ : 1 ≤ T₀) (Γ : ℝ)
    {T K k : ℕ} (hkK : k < K) (hKT : K ≤ T) :
    zoRhoSuffix C T₀ Γ K k ≤
      Real.exp 1 * (zoTk T T₀ / zoTk K T₀) * zoRhoSuffix C T₀ Γ T k := by
  have hT₀_pos : 0 < T₀ := by linarith
  have hk1_K : k + 1 ≤ K := hkK
  have hsplit :
      ∑ t ∈ Finset.Ico (k + 1) T, 1 / zoTk t T₀ =
        ∑ t ∈ Finset.Ico (k + 1) K, 1 / zoTk t T₀ +
          ∑ t ∈ Finset.Ico K T, 1 / zoTk t T₀ :=
    (Finset.sum_Ico_consecutive (fun t ↦ 1 / zoTk t T₀) hk1_K hKT).symm
  have hratio :
      zoRhoSuffix C T₀ Γ K k =
        Real.exp (∑ t ∈ Finset.Ico K T, 1 / zoTk t T₀) * zoRhoSuffix C T₀ Γ T k := by
    rw [zoRhoSuffix_def, zoRhoSuffix_def, hsplit, ← Real.exp_add]
    congr 1
    ring
  have hsum_le :
      ∑ t ∈ Finset.Ico K T, 1 / zoTk t T₀ ≤ 1 + Real.log (zoTk T T₀ / zoTk K T₀) := by
    simpa only [zoTk_def] using sum_Ico_inv_add_le_one_add_log_div hKT hT₀
  have hexp_le :
      Real.exp (∑ t ∈ Finset.Ico K T, 1 / zoTk t T₀) ≤
        Real.exp 1 * (zoTk T T₀ / zoTk K T₀) := by
    calc Real.exp (∑ t ∈ Finset.Ico K T, 1 / zoTk t T₀)
        ≤ Real.exp (1 + Real.log (zoTk T T₀ / zoTk K T₀)) := Real.exp_le_exp.mpr hsum_le
      _ = Real.exp 1 * Real.exp (Real.log (zoTk T T₀ / zoTk K T₀)) := Real.exp_add _ _
      _ = Real.exp 1 * (zoTk T T₀ / zoTk K T₀) := by
          rw [Real.exp_log (div_pos (zoTk_pos T hT₀_pos) (zoTk_pos K hT₀_pos))]
  rw [hratio]
  exact mul_le_mul_of_nonneg_right hexp_le (zoRhoSuffix_pos C T₀ Γ T k).le

end DeterministicScales

end Papers.arxiv_2605_26547

end
