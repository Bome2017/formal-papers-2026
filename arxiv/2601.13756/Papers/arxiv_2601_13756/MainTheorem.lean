module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adam Kaminer, Thomas Kriecherbauer, Lars Grüne, and Michael Margaliot, "A turnpike property in an
eigenvalue optimization problem", arXiv:2601.13756 (v1), https://arxiv.org/abs/2601.13756.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2601_13756.UniversalRecursion

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Main Eigenvalue Bounds, Asymptotic Limits, and Turnpike Properties

Establishes the main quantitative bounds on the minimal Perron root `σ̄(n)` and optimal transition
rates `λ̄(n)` for the ribosome flow model eigenvalue optimization problem, together with the three
asymptotic and turnpike consequences: convergence `σ̄(n) → 2` and `R̄(n) → 1 / 4`, the uniform
optimal-control-style turnpike property around `λ* = 1`, and the non-exponential rate of
convergence of the midpoint rate `λ̄_{⌊n/2⌋}` to `1`.

## Main declarations

- **Linearized optimal-rate lower bounds and midpoint estimates**: `optLambda_gt_linear_logQ`,
  `optLambda_gt_linear_log2`, `optLambda_interior_bounds`, `optLambda_even_mid_gt_linear`,
  `optLambda_even_mid_bounds`, `optLambda_odd_mid_gt_linear`, `optLambda_odd_mid_eq_succ`,
  `optLambda_odd_mid_bounds`.
- **Minimal Perron-root bounds and quantitative `n ≥ 36` turnpike estimate**:
  `sq_optSigma_div_four_gt`, `optSigma_bounds`, `four_div_sq_optSigma_sub_optLambda_lt_of_ge36`,
  `two_pow_mul_four_div_sq_optSigma_sub_optLambda_bounds_of_ge36`,
  `four_div_sq_optSigma_sub_optLambda_lt_min_of_ge36`, `turnpike_main_theorem`.
- **Asymptotic limits (`n → ∞`)**: `tendsto_optSigma_atTop`, `tendsto_optRate_atTop`,
  `tendsto_four_div_sq_optSigma_atTop`.
- **Uniform turnpike property around `λ* = 1`**: `abs_optLambda_sub_one_lt_of_interior`,
  `hasUniformTurnpike_optLambda_at_one`, `hasUniformTurnpike_optLambda`,
  `eq_one_of_uniformTurnpike_optLambda`.
- **Non-exponential turnpike rate at `λ* = 1`**: `one_lt_optLambda_mid`,
  `four_div_sq_optSigma_gt_one_add_inv`, `optLambda_mid_gt_one_add_inv_mul`,
  `optLambda_mid_lower_bound_nonexp`, `not_exponential_turnpike_mid_half_at_one`,
  `not_exponential_turnpike_mid_at_one`, `not_exponential_turnpike_at_one`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2601.13756v1`):
- `\label{thm:mainj}`, and
  `\label{eq:rotp}`: `optLambda_gt_linear_logQ`, `optLambda_gt_linear_log2`,
  `optLambda_interior_bounds`, `optLambda_even_mid_gt_linear`, `optLambda_even_mid_bounds`,
  `optLambda_odd_mid_gt_linear`, `optLambda_odd_mid_eq_succ`, `optLambda_odd_mid_bounds`,
  `sq_optSigma_div_four_gt`, `optSigma_bounds`, `four_div_sq_optSigma_sub_optLambda_lt_of_ge36`,
  `two_pow_mul_four_div_sq_optSigma_sub_optLambda_bounds_of_ge36`,
  `four_div_sq_optSigma_sub_optLambda_lt_min_of_ge36`, and `turnpike_main_theorem`.
- Section 3, first implication (`lim_{n → ∞} σ̄(n) = 2` and `lim_{n → ∞} R̄(n) = 1 / 4`):
  `tendsto_optSigma_atTop`, `tendsto_optRate_atTop`, and `tendsto_four_div_sq_optSigma_atTop`.
- Section 3, second implication and `\label{eq:turnpike}`:
  `abs_optLambda_sub_one_lt_of_interior`, `hasUniformTurnpike_optLambda_at_one`,
  `hasUniformTurnpike_optLambda`, and `eq_one_of_uniformTurnpike_optLambda`.
- Section 3, third implication (`4 / σ̄^2 > 1 + 1 / n` and refutation of exponential turnpike
  convergence to `λ* = 1`): `one_lt_optLambda_mid`, `four_div_sq_optSigma_gt_one_add_inv`,
  `optLambda_mid_gt_one_add_inv_mul`, `optLambda_mid_lower_bound_nonexp`,
  `not_exponential_turnpike_mid_half_at_one`, `not_exponential_turnpike_mid_at_one`, and
  `not_exponential_turnpike_at_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_13756

open scoped BigOperators Topology

/-! ### 1. Main Eigenvalue and Optimal-Rate Bounds -/

section MainBounds

private lemma one_lt_optQ {n : ℕ} (hn : 1 ≤ n) : 1 < optQ n := by
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    have hsq : (1 : ℝ) ^ 2 < (Real.sqrt 2) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  exact h1.trans (sqrt_two_lt_optQ hn)

private lemma log_optQ_pos {n : ℕ} (hn : 1 ≤ n) : 0 < Real.log (optQ n) :=
  Real.log_pos (one_lt_optQ hn)

private lemma log_optQ_lt {n : ℕ} (hn : 2 ≤ n) :
    Real.log (optQ n) < (2 / 3 : ℝ) * Real.log 2 := by
  calc Real.log (optQ n) < Real.log ((2 : ℝ) ^ ((2 : ℝ) / 3)) :=
        Real.log_lt_log (optQ_pos n) (optQ_lt_twoPowTwoThirds hn)
    _ = (2 / 3 : ℝ) * Real.log 2 := Real.log_rpow (by norm_num) _

private lemma one_sub_mul_log_lt_rpow_neg {q c d : ℝ} (hq : 1 < q) (hc : 0 < c) (hd : 0 < d) :
    1 - c * Real.log q / d < q ^ (-c / d) := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hx_pos : 0 < c * Real.log q / d := div_pos (mul_pos hc (Real.log_pos hq)) hd
  have hexp : 1 - c * Real.log q / d < Real.exp (-(c * Real.log q / d)) := by
    have h := Real.add_one_lt_exp (neg_ne_zero.mpr hx_pos.ne')
    linarith
  have hrpow : q ^ (-c / d) = Real.exp (-(c * Real.log q / d)) := by
    rw [Real.rpow_def_of_pos hq_pos]
    congr 1
    ring
  rwa [hrpow]

private lemma four_div_sq_optSigma_pos (n : ℕ) : 0 < 4 / (optSigma n) ^ 2 :=
  div_pos (by norm_num) (sq_pos_of_pos (optSigma_pos n))

/-- Linearized lower bound `(4 / optSigma n ^ 2) * (1 - 3 * log (optQ n) / 2 ^ (i + 1)) <
optLambda n i` for `2 ≤ n` and `i < n / 2`. -/
theorem optLambda_gt_linear_logQ {n : ℕ} (hn : 2 ≤ n) {i : Fin (n + 1)} (hi : i.1 < n / 2) :
    (4 / (optSigma n) ^ 2) * (1 - 3 * Real.log (optQ n) / 2 ^ (i.1 + 1)) < optLambda n i := by
  have hlin : 1 - 3 * Real.log (optQ n) / 2 ^ (i.1 + 1) <
      (optQ n) ^ (-(3 : ℝ) / 2 ^ (i.1 + 1)) :=
    one_sub_mul_log_lt_rpow_neg (one_lt_optQ (by omega)) (by norm_num) (by positivity)
  exact (mul_lt_mul_of_pos_left hlin (four_div_sq_optSigma_pos n)).trans
    (optLambda_gt_interior hn hi)

/-- Explicit `log 2` lower bound `(4 / optSigma n ^ 2) * (1 - log 2 / 2 ^ i) < optLambda n i`
for `2 ≤ n` and `i < n / 2`. -/
theorem optLambda_gt_linear_log2 {n : ℕ} (hn : 2 ≤ n) {i : Fin (n + 1)} (hi : i.1 < n / 2) :
    (4 / (optSigma n) ^ 2) * (1 - Real.log 2 / 2 ^ i.1) < optLambda n i := by
  have hlog := log_optQ_lt hn
  have h2i_pos : (0 : ℝ) < (2 : ℝ) ^ i.1 := by positivity
  have hfrac : 3 * Real.log (optQ n) / (2 : ℝ) ^ (i.1 + 1) < Real.log 2 / (2 : ℝ) ^ i.1 := by
    rw [pow_succ]
    calc 3 * Real.log (optQ n) / ((2 : ℝ) ^ i.1 * 2)
        < 3 * ((2 / 3 : ℝ) * Real.log 2) / ((2 : ℝ) ^ i.1 * 2) := by
          exact div_lt_div_of_pos_right (by linarith) (by positivity)
      _ = Real.log 2 / (2 : ℝ) ^ i.1 := by field_simp [h2i_pos.ne']
  have hsub : 1 - Real.log 2 / (2 : ℝ) ^ i.1 <
      1 - 3 * Real.log (optQ n) / (2 : ℝ) ^ (i.1 + 1) := by linarith
  exact (mul_lt_mul_of_pos_left hsub (four_div_sq_optSigma_pos n)).trans
    (optLambda_gt_linear_logQ hn hi)

/-- Two-sided optimal-rate bounds `(4 / optSigma n ^ 2) * (1 - log 2 / 2 ^ i) < optLambda n i <
4 / optSigma n ^ 2` for `2 ≤ n` and `i < n / 2`. -/
theorem optLambda_interior_bounds {n : ℕ} (hn : 2 ≤ n) {i : Fin (n + 1)} (hi : i.1 < n / 2) :
    (4 / (optSigma n) ^ 2) * (1 - Real.log 2 / 2 ^ i.1) < optLambda n i ∧
      optLambda n i < 4 / (optSigma n) ^ 2 :=
  ⟨optLambda_gt_linear_log2 hn hi, optLambda_lt_four_div_sq_sigma n i⟩

private lemma optLambda_even_mid_gt_linear_logQ {n : ℕ} (hn : 2 ≤ n) (heven : n % 2 = 0) :
    (4 / (optSigma n) ^ 2) * (1 - 4 * Real.log (optQ n) / 2 ^ (n / 2 + 1)) <
      optLambda n ⟨n / 2, by omega⟩ := by
  have hlin : 1 - 4 * Real.log (optQ n) / 2 ^ (n / 2 + 1) <
      (optQ n) ^ (-(4 : ℝ) / 2 ^ (n / 2 + 1)) :=
    one_sub_mul_log_lt_rpow_neg (one_lt_optQ (by omega)) (by norm_num) (by positivity)
  exact (mul_lt_mul_of_pos_left hlin (four_div_sq_optSigma_pos n)).trans
    (optLambda_gt_even_mid hn heven)

/-- Even-midpoint lower bound
`(4 / optSigma n ^ 2) * (1 - (4 / 3) * log 2 / 2 ^ (n / 2)) < optLambda n ⟨n / 2, _⟩`
for even `2 ≤ n`. -/
theorem optLambda_even_mid_gt_linear {n : ℕ} (hn : 2 ≤ n) (heven : n % 2 = 0) :
    (4 / (optSigma n) ^ 2) * (1 - (4 / 3 : ℝ) * Real.log 2 / 2 ^ (n / 2)) <
      optLambda n ⟨n / 2, by omega⟩ := by
  have hlog := log_optQ_lt hn
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ (n / 2) := by positivity
  have hfrac : 4 * Real.log (optQ n) / (2 : ℝ) ^ (n / 2 + 1) <
      (4 / 3 : ℝ) * Real.log 2 / (2 : ℝ) ^ (n / 2) := by
    rw [pow_succ]
    calc 4 * Real.log (optQ n) / ((2 : ℝ) ^ (n / 2) * 2)
        < 4 * ((2 / 3 : ℝ) * Real.log 2) / ((2 : ℝ) ^ (n / 2) * 2) :=
          div_lt_div_of_pos_right (by linarith) (by positivity)
      _ = (4 / 3 : ℝ) * Real.log 2 / (2 : ℝ) ^ (n / 2) := by field_simp [h2m_pos.ne']
  have hsub : 1 - (4 / 3 : ℝ) * Real.log 2 / (2 : ℝ) ^ (n / 2) <
      1 - 4 * Real.log (optQ n) / (2 : ℝ) ^ (n / 2 + 1) := by linarith
  exact (mul_lt_mul_of_pos_left hsub (four_div_sq_optSigma_pos n)).trans
    (optLambda_even_mid_gt_linear_logQ hn heven)

/-- Two-sided midpoint bounds for even `2 ≤ n`:
`(4 / optSigma n ^ 2) * (1 - (4 / 3) * log 2 / 2 ^ (n / 2)) < optLambda n ⟨n / 2, _⟩ <
4 / optSigma n ^ 2`. -/
theorem optLambda_even_mid_bounds {n : ℕ} (hn : 2 ≤ n) (heven : n % 2 = 0) :
    (4 / (optSigma n) ^ 2) * (1 - (4 / 3 : ℝ) * Real.log 2 / 2 ^ (n / 2)) <
        optLambda n ⟨n / 2, by omega⟩ ∧
      optLambda n ⟨n / 2, by omega⟩ < 4 / (optSigma n) ^ 2 :=
  ⟨optLambda_even_mid_gt_linear hn heven, optLambda_lt_four_div_sq_sigma n _⟩

private lemma optLambda_odd_mid_gt_linear_logQ {n : ℕ} (hn : 2 ≤ n) (hodd : n % 2 = 1) :
    (4 / (optSigma n) ^ 2) * (1 - 3 * Real.log (optQ n) / 2 ^ (n / 2 + 1)) <
      optLambda n ⟨n / 2, by omega⟩ := by
  have hlin : 1 - 3 * Real.log (optQ n) / 2 ^ (n / 2 + 1) <
      (optQ n) ^ (-(3 : ℝ) / 2 ^ (n / 2 + 1)) :=
    one_sub_mul_log_lt_rpow_neg (one_lt_optQ (by omega)) (by norm_num) (by positivity)
  exact (mul_lt_mul_of_pos_left hlin (four_div_sq_optSigma_pos n)).trans
    (optLambda_gt_odd_mid hn hodd)

/-- Odd-midpoint lower bound
`(4 / optSigma n ^ 2) * (1 - log 2 / 2 ^ (n / 2)) < optLambda n ⟨n / 2, _⟩` for odd `2 ≤ n`. -/
theorem optLambda_odd_mid_gt_linear {n : ℕ} (hn : 2 ≤ n) (hodd : n % 2 = 1) :
    (4 / (optSigma n) ^ 2) * (1 - Real.log 2 / 2 ^ (n / 2)) <
      optLambda n ⟨n / 2, by omega⟩ := by
  have hlog := log_optQ_lt hn
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ (n / 2) := by positivity
  have hfrac : 3 * Real.log (optQ n) / (2 : ℝ) ^ (n / 2 + 1) <
      Real.log 2 / (2 : ℝ) ^ (n / 2) := by
    rw [pow_succ]
    calc 3 * Real.log (optQ n) / ((2 : ℝ) ^ (n / 2) * 2)
        < 3 * ((2 / 3 : ℝ) * Real.log 2) / ((2 : ℝ) ^ (n / 2) * 2) :=
          div_lt_div_of_pos_right (by linarith) (by positivity)
      _ = Real.log 2 / (2 : ℝ) ^ (n / 2) := by field_simp [h2m_pos.ne']
  have hsub : 1 - Real.log 2 / (2 : ℝ) ^ (n / 2) <
      1 - 3 * Real.log (optQ n) / (2 : ℝ) ^ (n / 2 + 1) := by linarith
  exact (mul_lt_mul_of_pos_left hsub (four_div_sq_optSigma_pos n)).trans
    (optLambda_odd_mid_gt_linear_logQ hn hodd)

/-- Midpoint reflection equality `optLambda n ⟨n / 2, _⟩ = optLambda n ⟨n / 2 + 1, _⟩` for odd
`n`. -/
theorem optLambda_odd_mid_eq_succ {n : ℕ} (hodd : n % 2 = 1) :
    optLambda n ⟨n / 2, by omega⟩ = optLambda n ⟨n / 2 + 1, by omega⟩ := by
  have h := optLambda_sub n ⟨n / 2, by omega⟩
  rw [show (⟨n - (⟨n / 2, by omega⟩ : Fin (n + 1)).1, by omega⟩ : Fin (n + 1)) =
    ⟨n / 2 + 1, by omega⟩ from Fin.ext (by dsimp; omega)] at h
  exact h.symm

/-- Two-sided midpoint bounds and equality for odd `2 ≤ n`:
`(4 / optSigma n ^ 2) * (1 - log 2 / 2 ^ (n / 2)) < optLambda n ⟨n / 2, _⟩ =
optLambda n ⟨n / 2 + 1, _⟩ < 4 / optSigma n ^ 2`. -/
theorem optLambda_odd_mid_bounds {n : ℕ} (hn : 2 ≤ n) (hodd : n % 2 = 1) :
    (4 / (optSigma n) ^ 2) * (1 - Real.log 2 / 2 ^ (n / 2)) <
        optLambda n ⟨n / 2, by omega⟩ ∧
      optLambda n ⟨n / 2, by omega⟩ = optLambda n ⟨n / 2 + 1, by omega⟩ ∧
      optLambda n ⟨n / 2 + 1, by omega⟩ < 4 / (optSigma n) ^ 2 :=
  ⟨optLambda_odd_mid_gt_linear hn hodd, optLambda_odd_mid_eq_succ hodd,
    optLambda_lt_four_div_sq_sigma n _⟩

private lemma sum_inv_two_pow_succ (m : ℕ) :
    ∑ k : Fin m, (1 / (2 : ℝ) ^ (k.1 + 1)) = 1 - 1 / (2 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, pow_succ, one_div, one_div, mul_inv]
    ring

private lemma sum_symm_odd {n : ℕ} (hodd : n % 2 = 1) (f : Fin (n + 1) → ℝ)
    (hsym : ∀ i : Fin (n + 1), f ⟨n - i.1, by omega⟩ = f i) :
    ∑ i : Fin (n + 1), f i = 2 * ∑ k : Fin (n / 2 + 1), f ⟨k.1, by omega⟩ := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (n + 1) ↦ i.1 ≤ n / 2)]
  let embL : Fin (n / 2 + 1) → Fin (n + 1) := fun k ↦ ⟨k.1, by omega⟩
  let embR : Fin (n / 2 + 1) → Fin (n + 1) := fun k ↦ ⟨n - k.1, by omega⟩
  have hsetL : Finset.univ.filter (fun i : Fin (n + 1) ↦ i.1 ≤ n / 2) =
      Finset.univ.image embL := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, embL]
    exact ⟨fun hi ↦ ⟨⟨i.1, by omega⟩, rfl⟩, fun ⟨k, hk⟩ ↦ by rw [← hk]; dsimp; omega⟩
  have hsetR : Finset.univ.filter (fun i : Fin (n + 1) ↦ ¬ i.1 ≤ n / 2) =
      Finset.univ.image embR := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, embR]
    refine ⟨fun hi ↦ ⟨⟨n - i.1, by omega⟩, Fin.ext (by dsimp; omega)⟩, fun ⟨k, hk⟩ ↦ ?_⟩
    rw [← hk]; dsimp; omega
  have hinjL : ∀ a ∈ (Finset.univ : Finset (Fin (n / 2 + 1))),
      ∀ b ∈ (Finset.univ : Finset (Fin (n / 2 + 1))), embL a = embL b → a = b :=
    fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (n + 1) → ℕ) h)
  have hinjR : ∀ a ∈ (Finset.univ : Finset (Fin (n / 2 + 1))),
      ∀ b ∈ (Finset.univ : Finset (Fin (n / 2 + 1))), embR a = embR b → a = b :=
    fun a _ b _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp [embR] at hv; omega)
  rw [hsetL, Finset.sum_image hinjL, hsetR, Finset.sum_image hinjR]
  have heqR : ∑ k : Fin (n / 2 + 1), f (embR k) = ∑ k : Fin (n / 2 + 1), f (embL k) :=
    Finset.sum_congr rfl fun k _ ↦ hsym (embL k)
  rw [heqR, two_mul]

private lemma sum_symm_even {n : ℕ} (heven : n % 2 = 0) (f : Fin (n + 1) → ℝ)
    (hsym : ∀ i : Fin (n + 1), f ⟨n - i.1, by omega⟩ = f i) :
    ∑ i : Fin (n + 1), f i =
      2 * (∑ k : Fin (n / 2), f ⟨k.1, by omega⟩) + f ⟨n / 2, by omega⟩ := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (n + 1) ↦ i.1 < n / 2)]
  let embL : Fin (n / 2) → Fin (n + 1) := fun k ↦ ⟨k.1, by omega⟩
  let embR : Fin (n / 2) → Fin (n + 1) := fun k ↦ ⟨n - k.1, by omega⟩
  have hsetL : Finset.univ.filter (fun i : Fin (n + 1) ↦ i.1 < n / 2) =
      Finset.univ.image embL := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, embL]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨k, hk⟩ ↦ by rw [← hk]; exact k.2⟩
  let rest := Finset.univ.filter (fun i : Fin (n + 1) ↦ ¬ i.1 < n / 2)
  have hmid_mem : (⟨n / 2, by omega⟩ : Fin (n + 1)) ∈ rest := by simp [rest]
  have hrest_split : ∑ i ∈ rest, f i =
      f ⟨n / 2, by omega⟩ + ∑ i ∈ rest.erase ⟨n / 2, by omega⟩, f i :=
    (Finset.add_sum_erase rest f hmid_mem).symm
  have hsetR : rest.erase ⟨n / 2, by omega⟩ = Finset.univ.image embR := by
    ext i
    simp only [Finset.mem_erase, rest, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, embR]
    refine ⟨fun ⟨hne, hge⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
    · have hgt : n / 2 < i.1 := lt_of_le_of_ne (Nat.not_lt.mp hge)
        (fun h ↦ hne (Fin.ext h.symm))
      exact ⟨⟨n - i.1, by omega⟩, Fin.ext (by dsimp; omega)⟩
    · rw [← hk]
      refine ⟨fun h ↦ ?_, by dsimp; omega⟩
      have hv := congrArg Fin.val h; dsimp at hv; omega
  have hinjL : ∀ a ∈ (Finset.univ : Finset (Fin (n / 2))),
      ∀ b ∈ (Finset.univ : Finset (Fin (n / 2))), embL a = embL b → a = b :=
    fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (n + 1) → ℕ) h)
  have hinjR : ∀ a ∈ (Finset.univ : Finset (Fin (n / 2))),
      ∀ b ∈ (Finset.univ : Finset (Fin (n / 2))), embR a = embR b → a = b :=
    fun a _ b _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp [embR] at hv; omega)
  rw [hsetL, Finset.sum_image hinjL, hrest_split, hsetR, Finset.sum_image hinjR]
  have heqR : ∑ k : Fin (n / 2), f (embR k) = ∑ k : Fin (n / 2), f (embL k) :=
    Finset.sum_congr rfl fun k _ ↦ hsym (embL k)
  rw [heqR]
  ring

/-- Lower bound `1 - 6 * log (optQ n) / (n + 1) < optSigma n ^ 2 / 4` for `2 ≤ n`, obtained by
summing the linearized lower bounds on `optLambda n` across symmetric halves in both odd and even
chain lengths. -/
theorem sq_optSigma_div_four_gt {n : ℕ} (hn : 2 ≤ n) :
    1 - 6 * Real.log (optQ n) / (n + 1 : ℝ) < (optSigma n) ^ 2 / 4 := by
  have hsum_lam : ∑ i : Fin (n + 1), optLambda n i = (n : ℝ) + 1 := sum_optLambda_eq n
  have hlog_pos : 0 < Real.log (optQ n) := log_optQ_pos (by omega)
  have h4σ_pos : 0 < 4 / (optSigma n) ^ 2 := four_div_sq_optSigma_pos n
  have htotal_gt : (4 / (optSigma n) ^ 2) * ((n : ℝ) + 1 - 6 * Real.log (optQ n)) <
      (n : ℝ) + 1 := by
    by_cases heven : n % 2 = 0
    · conv_rhs => rw [← hsum_lam, sum_symm_even heven (optLambda n) (optLambda_sub n)]
      have hne_half : (Finset.univ : Finset (Fin (n / 2))).Nonempty := by
        rw [Finset.univ_nonempty_iff]; exact ⟨⟨0, by omega⟩⟩
      have hhalf_lt : ∑ k : Fin (n / 2),
            (4 / (optSigma n) ^ 2) * (1 - 3 * Real.log (optQ n) / (2 : ℝ) ^ (k.1 + 1)) <
          ∑ k : Fin (n / 2), optLambda n ⟨k.1, by omega⟩ :=
        Finset.sum_lt_sum_of_nonempty hne_half fun k _ ↦
          optLambda_gt_linear_logQ hn (i := ⟨k.1, by omega⟩) k.2
      have hmid_lt := optLambda_even_mid_gt_linear_logQ hn heven
      have hsum_eval : ∑ k : Fin (n / 2),
            (1 - 3 * Real.log (optQ n) / (2 : ℝ) ^ (k.1 + 1)) =
          ((n / 2 : ℕ) : ℝ) - 3 * Real.log (optQ n) * (1 - 1 / (2 : ℝ) ^ (n / 2)) := by
        simp_rw [div_eq_mul_one_div (3 * Real.log (optQ n)), Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum,
          sum_inv_two_pow_succ]
      have hn_cast : 2 * ((n / 2 : ℕ) : ℝ) + 1 = (n : ℝ) + 1 := by
        have hm : 2 * (n / 2) = n := by omega
        exact_mod_cast congrArg (· + 1) hm
      have hpow_pos : (0 : ℝ) < 1 / (2 : ℝ) ^ (n / 2) := by positivity
      have hrem_pos : 0 < 4 * Real.log (optQ n) * (1 / (2 : ℝ) ^ (n / 2)) :=
        mul_pos (by linarith) hpow_pos
      have hmid_eq : 4 * Real.log (optQ n) / (2 : ℝ) ^ (n / 2 + 1) =
          2 * Real.log (optQ n) * (1 / (2 : ℝ) ^ (n / 2)) := by
        rw [pow_succ]; field_simp; norm_num
      have hlhs_lt : (4 / (optSigma n) ^ 2) * ((n : ℝ) + 1 - 6 * Real.log (optQ n)) <
          2 * (∑ k : Fin (n / 2),
            (4 / (optSigma n) ^ 2) * (1 - 3 * Real.log (optQ n) / (2 : ℝ) ^ (k.1 + 1))) +
            (4 / (optSigma n) ^ 2) * (1 - 4 * Real.log (optQ n) / (2 : ℝ) ^ (n / 2 + 1)) := by
        rw [← Finset.mul_sum, hsum_eval, hmid_eq]
        have hbracket : (n : ℝ) + 1 - 6 * Real.log (optQ n) <
            2 * (((n / 2 : ℕ) : ℝ) - 3 * Real.log (optQ n) * (1 - 1 / (2 : ℝ) ^ (n / 2))) +
              (1 - 2 * Real.log (optQ n) * (1 / (2 : ℝ) ^ (n / 2))) := by
          linarith [hn_cast, hrem_pos]
        have hrhs_eq : 2 * ((4 / (optSigma n) ^ 2) *
              (((n / 2 : ℕ) : ℝ) - 3 * Real.log (optQ n) * (1 - 1 / (2 : ℝ) ^ (n / 2)))) +
              (4 / (optSigma n) ^ 2) * (1 - 2 * Real.log (optQ n) * (1 / (2 : ℝ) ^ (n / 2))) =
            (4 / (optSigma n) ^ 2) *
              (2 * (((n / 2 : ℕ) : ℝ) - 3 * Real.log (optQ n) * (1 - 1 / (2 : ℝ) ^ (n / 2))) +
                (1 - 2 * Real.log (optQ n) * (1 / (2 : ℝ) ^ (n / 2)))) := by ring
        rw [hrhs_eq]
        exact mul_lt_mul_of_pos_left hbracket h4σ_pos
      linarith
    · have hodd : n % 2 = 1 := by omega
      conv_rhs => rw [← hsum_lam, sum_symm_odd hodd (optLambda n) (optLambda_sub n)]
      have hne_half : (Finset.univ : Finset (Fin (n / 2 + 1))).Nonempty := by
        rw [Finset.univ_nonempty_iff]; exact ⟨⟨0, by omega⟩⟩
      have hhalf_lt : ∑ k : Fin (n / 2 + 1),
            (4 / (optSigma n) ^ 2) * (1 - 3 * Real.log (optQ n) / (2 : ℝ) ^ (k.1 + 1)) <
          ∑ k : Fin (n / 2 + 1), optLambda n ⟨k.1, by omega⟩ := by
        refine Finset.sum_lt_sum_of_nonempty hne_half fun k _ ↦ ?_
        by_cases hk : k.1 < n / 2
        · exact optLambda_gt_linear_logQ hn (i := ⟨k.1, by omega⟩) hk
        · have hkeq : k.1 = n / 2 := by omega
          simpa [hkeq] using optLambda_odd_mid_gt_linear_logQ hn hodd
      have hsum_eval : ∑ k : Fin (n / 2 + 1),
            (1 - 3 * Real.log (optQ n) / (2 : ℝ) ^ (k.1 + 1)) =
          ((n / 2 + 1 : ℕ) : ℝ) - 3 * Real.log (optQ n) * (1 - 1 / (2 : ℝ) ^ (n / 2 + 1)) := by
        simp_rw [div_eq_mul_one_div (3 * Real.log (optQ n)), Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum,
          sum_inv_two_pow_succ]
      have hn_cast : 2 * ((n / 2 + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by
        have hm : 2 * (n / 2 + 1) = n + 1 := by omega
        exact_mod_cast hm
      have hpow_pos : (0 : ℝ) < 1 / (2 : ℝ) ^ (n / 2 + 1) := by positivity
      have hrem_pos : 0 < 6 * Real.log (optQ n) * (1 / (2 : ℝ) ^ (n / 2 + 1)) :=
        mul_pos (by linarith) hpow_pos
      have hlhs_lt : (4 / (optSigma n) ^ 2) * ((n : ℝ) + 1 - 6 * Real.log (optQ n)) <
          2 * ∑ k : Fin (n / 2 + 1),
            (4 / (optSigma n) ^ 2) * (1 - 3 * Real.log (optQ n) / (2 : ℝ) ^ (k.1 + 1)) := by
        rw [← Finset.mul_sum, hsum_eval]
        have hbracket : (n : ℝ) + 1 - 6 * Real.log (optQ n) <
            2 * (((n / 2 + 1 : ℕ) : ℝ) -
              3 * Real.log (optQ n) * (1 - 1 / (2 : ℝ) ^ (n / 2 + 1))) := by
          linarith [hn_cast, hrem_pos]
        have hrhs_eq : 2 * ((4 / (optSigma n) ^ 2) *
              (((n / 2 + 1 : ℕ) : ℝ) -
                3 * Real.log (optQ n) * (1 - 1 / (2 : ℝ) ^ (n / 2 + 1)))) =
            (4 / (optSigma n) ^ 2) *
              (2 * (((n / 2 + 1 : ℕ) : ℝ) -
                3 * Real.log (optQ n) * (1 - 1 / (2 : ℝ) ^ (n / 2 + 1)))) := by ring
        rw [hrhs_eq]
        exact mul_lt_mul_of_pos_left hbracket h4σ_pos
      linarith
  have hσ0_ne : optSigma n ≠ 0 := (optSigma_pos n).ne'
  have hnp_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hmul := mul_lt_mul_of_pos_left htotal_gt
    (div_pos (div_pos (sq_pos_of_pos (optSigma_pos n)) (by norm_num : (0 : ℝ) < 4)) hnp_pos)
  have hlhs_simp : ((optSigma n) ^ 2 / 4 / ((n : ℝ) + 1)) *
      (4 / (optSigma n) ^ 2 * ((n : ℝ) + 1 - 6 * Real.log (optQ n))) =
      1 - 6 * Real.log (optQ n) / ((n : ℝ) + 1) := by
    field_simp [hσ0_ne, hnp_pos.ne']
  have hrhs_simp : ((optSigma n) ^ 2 / 4 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) =
      (optSigma n) ^ 2 / 4 := by
    field_simp [hnp_pos.ne']
  rwa [hlhs_simp, hrhs_simp] at hmul

private lemma four_mul_log_two_lt_three : 4 * Real.log 2 < 3 := by
  have h := Real.log_two_lt_d9
  linarith

private lemma sub_four_log_two_div_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < 1 - 4 * Real.log 2 / (n + 1 : ℝ) := by
  have hnp : (3 : ℝ) ≤ (n : ℝ) + 1 := by
    have hn_r : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hlt : 4 * Real.log 2 / ((n : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]
    exact four_mul_log_two_lt_three.trans_le hnp
  linarith

private lemma one_sub_four_log_two_div_lt_sq_optSigma_div_four {n : ℕ} (hn : 2 ≤ n) :
    1 - 4 * Real.log 2 / (n + 1 : ℝ) < (optSigma n) ^ 2 / 4 := by
  have hlog := log_optQ_lt hn
  have hdiv : 6 * Real.log (optQ n) / ((n : ℝ) + 1) < 4 * Real.log 2 / ((n : ℝ) + 1) :=
    div_lt_div_of_pos_right (by linarith) (by positivity)
  linarith [sq_optSigma_div_four_gt hn]

/-- Two-sided minimal Perron-root bounds
`2 * √(1 - 4 * log 2 / (n + 1)) < optSigma n < 2 * √(1 - 1 / (n + 1))` for `2 ≤ n`. -/
theorem optSigma_bounds {n : ℕ} (hn : 2 ≤ n) :
    2 * Real.sqrt (1 - 4 * Real.log 2 / (n + 1 : ℝ)) < optSigma n ∧
      optSigma n < 2 * Real.sqrt (1 - 1 / (n + 1 : ℝ)) := by
  refine ⟨?_, ?_⟩
  · have hrad_pos := sub_four_log_two_div_pos hn
    have hsq_div := one_sub_four_log_two_div_lt_sq_optSigma_div_four hn
    have hsq : (2 * Real.sqrt (1 - 4 * Real.log 2 / (n + 1 : ℝ))) ^ 2 < (optSigma n) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hrad_pos.le]
      linarith
    nlinarith [optSigma_pos n, Real.sqrt_nonneg (1 - 4 * Real.log 2 / (n + 1 : ℝ))]
  · have htilde := optSigma_lt_tildeSigma hn
    have heq : ((n : ℝ) / ((n : ℝ) + 1)) = 1 - 1 / ((n : ℝ) + 1) := by
      have hnp : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    rwa [heq] at htilde

private lemma optLambda_gt_four_thirds_log2_of_le_half {n : ℕ} (hn : 2 ≤ n) {i : Fin (n + 1)}
    (hi : i.1 ≤ n / 2) :
    (4 / (optSigma n) ^ 2) * (1 - (4 / 3 : ℝ) * Real.log 2 / 2 ^ i.1) < optLambda n i := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases eq_or_lt_of_le hi with heq | hlt
  · have hi_eq : i = ⟨n / 2, by omega⟩ := Fin.ext heq
    rw [hi_eq]
    dsimp
    by_cases heven : n % 2 = 0
    · exact optLambda_even_mid_gt_linear hn heven
    · have hodd : n % 2 = 1 := by omega
      have hmid := optLambda_odd_mid_gt_linear hn hodd
      have hdiv_pos : 0 < Real.log 2 / (2 : ℝ) ^ (n / 2) := div_pos hlog2_pos (by positivity)
      have hsub : 1 - (4 / 3 : ℝ) * Real.log 2 / (2 : ℝ) ^ (n / 2) <
          1 - Real.log 2 / (2 : ℝ) ^ (n / 2) := by
        rw [mul_div_assoc]; linarith
      exact (mul_lt_mul_of_pos_left hsub (four_div_sq_optSigma_pos n)).trans hmid
  · have hint := optLambda_gt_linear_log2 hn hlt
    have hdiv_pos : 0 < Real.log 2 / (2 : ℝ) ^ i.1 := div_pos hlog2_pos (by positivity)
    have hsub : 1 - (4 / 3 : ℝ) * Real.log 2 / (2 : ℝ) ^ i.1 <
        1 - Real.log 2 / (2 : ℝ) ^ i.1 := by
      rw [mul_div_assoc]; linarith
    exact (mul_lt_mul_of_pos_left hsub (four_div_sq_optSigma_pos n)).trans hint

/-- Quantitative exponential-decay bound `0 < 4 / optSigma n ^ 2 - optLambda n i < 1 / 2 ^ i`
for `36 ≤ n` and `i ≤ n / 2`. -/
theorem four_div_sq_optSigma_sub_optLambda_lt_of_ge36 {n : ℕ} (hn : 36 ≤ n) {i : Fin (n + 1)}
    (hi : i.1 ≤ n / 2) :
    0 < 4 / (optSigma n) ^ 2 - optLambda n i ∧
      4 / (optSigma n) ^ 2 - optLambda n i < 1 / 2 ^ i.1 := by
  refine ⟨sub_pos.mpr (optLambda_lt_four_div_sq_sigma n i), ?_⟩
  have hn2 : 2 ≤ n := by omega
  have hlam_gt := optLambda_gt_four_thirds_log2_of_le_half hn2 hi
  have hdiff_lt : 4 / (optSigma n) ^ 2 - optLambda n i <
      (4 / (optSigma n) ^ 2) * ((4 / 3 : ℝ) * Real.log 2 / (2 : ℝ) ^ i.1) := by linarith
  have hrad_pos : 0 < 1 - 4 * Real.log 2 / ((n : ℝ) + 1) := sub_four_log_two_div_pos hn2
  have hsq_gt : 1 - 4 * Real.log 2 / ((n : ℝ) + 1) < (optSigma n) ^ 2 / 4 :=
    one_sub_four_log_two_div_lt_sq_optSigma_div_four hn2
  have hnp_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hden_pos : 0 < (n : ℝ) + 1 - 4 * Real.log 2 := by
    have h := mul_pos hrad_pos hnp_pos
    have heq : (1 - 4 * Real.log 2 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) =
        (n : ℝ) + 1 - 4 * Real.log 2 := by field_simp [hnp_pos.ne']
    rwa [heq] at h
  have h4σ_lt : 4 / (optSigma n) ^ 2 < ((n : ℝ) + 1) / ((n : ℝ) + 1 - 4 * Real.log 2) := by
    have hinv := inv_strictAnti₀ hrad_pos hsq_gt
    have hl : ((optSigma n) ^ 2 / 4)⁻¹ = 4 / (optSigma n) ^ 2 := by field_simp
    have hr : (1 - 4 * Real.log 2 / ((n : ℝ) + 1))⁻¹ =
        ((n : ℝ) + 1) / ((n : ℝ) + 1 - 4 * Real.log 2) := by
      field_simp [hnp_pos.ne', hden_pos.ne']
    rwa [hl, hr] at hinv
  have hg_lt_one : ((n : ℝ) + 1) / ((n : ℝ) + 1 - 4 * Real.log 2) *
      ((4 / 3 : ℝ) * Real.log 2) < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one hden_pos]
    have hlog2 := Real.log_two_lt_d9
    have hn37 : (37 : ℝ) ≤ (n : ℝ) + 1 := by
      have hn_r : (36 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hgap_pos : 0 < 3 - 4 * Real.log 2 := by linarith
    have h37 : 37 * (3 - 4 * Real.log 2) ≤ ((n : ℝ) + 1) * (3 - 4 * Real.log 2) :=
      mul_le_mul_of_nonneg_right hn37 hgap_pos.le
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2i_pos : (0 : ℝ) < (2 : ℝ) ^ i.1 := by positivity
  calc 4 / (optSigma n) ^ 2 - optLambda n i
      < (4 / (optSigma n) ^ 2) * ((4 / 3 : ℝ) * Real.log 2 / (2 : ℝ) ^ i.1) := hdiff_lt
    _ < (((n : ℝ) + 1) / ((n : ℝ) + 1 - 4 * Real.log 2)) *
          ((4 / 3 : ℝ) * Real.log 2 / (2 : ℝ) ^ i.1) :=
        mul_lt_mul_of_pos_right h4σ_lt (by positivity)
    _ = (((n : ℝ) + 1) / ((n : ℝ) + 1 - 4 * Real.log 2) * ((4 / 3 : ℝ) * Real.log 2)) *
          (1 / (2 : ℝ) ^ i.1) := by ring
    _ < 1 * (1 / (2 : ℝ) ^ i.1) := mul_lt_mul_of_pos_right hg_lt_one (by positivity)
    _ = 1 / (2 : ℝ) ^ i.1 := one_mul _

/-- Rescaled form `0 < 2 ^ i * (4 / optSigma n ^ 2 - optLambda n i) < 1` for `36 ≤ n` and
`i ≤ n / 2`. -/
theorem two_pow_mul_four_div_sq_optSigma_sub_optLambda_bounds_of_ge36 {n : ℕ} (hn : 36 ≤ n)
    {i : Fin (n + 1)} (hi : i.1 ≤ n / 2) :
    0 < (2 : ℝ) ^ i.1 * (4 / (optSigma n) ^ 2 - optLambda n i) ∧
      (2 : ℝ) ^ i.1 * (4 / (optSigma n) ^ 2 - optLambda n i) < 1 := by
  obtain ⟨hpos, hlt⟩ := four_div_sq_optSigma_sub_optLambda_lt_of_ge36 hn hi
  have h2i_pos : (0 : ℝ) < (2 : ℝ) ^ i.1 := by positivity
  refine ⟨mul_pos h2i_pos hpos, ?_⟩
  calc (2 : ℝ) ^ i.1 * (4 / (optSigma n) ^ 2 - optLambda n i)
      < (2 : ℝ) ^ i.1 * (1 / (2 : ℝ) ^ i.1) := mul_lt_mul_of_pos_left hlt h2i_pos
    _ = 1 := mul_one_div_cancel h2i_pos.ne'

/-- Symmetric full-chain turnpike bound for `36 ≤ n` and all `i : Fin (n + 1)`:
`0 < 4 / optSigma n ^ 2 - optLambda n i < 1 / 2 ^ min i (n - i)`. -/
theorem four_div_sq_optSigma_sub_optLambda_lt_min_of_ge36 {n : ℕ} (hn : 36 ≤ n)
    (i : Fin (n + 1)) :
    0 < 4 / (optSigma n) ^ 2 - optLambda n i ∧
      4 / (optSigma n) ^ 2 - optLambda n i < 1 / 2 ^ min i.1 (n - i.1) := by
  by_cases hi : i.1 ≤ n / 2
  · rw [Nat.min_eq_left (by omega : i.1 ≤ n - i.1)]
    exact four_div_sq_optSigma_sub_optLambda_lt_of_ge36 hn hi
  · rw [Nat.min_eq_right (by omega : n - i.1 ≤ i.1), ← optLambda_sub n i]
    exact four_div_sq_optSigma_sub_optLambda_lt_of_ge36 hn
      (i := ⟨n - i.1, by omega⟩) (by dsimp; omega)

/-- Complete main theorem for the RFM eigenvalue optimization problem for `2 ≤ n`:
two-sided `O(1 / n)` bounds on the minimal Perron root `optSigma n`, exponential lower and
uniform upper bounds on `optLambda n i` for `i < n / 2` and at the even and odd midpoints, and
the explicit `1 / 2 ^ i` turnpike bound for `36 ≤ n`. -/
theorem turnpike_main_theorem {n : ℕ} (hn : 2 ≤ n) :
    (2 * Real.sqrt (1 - 4 * Real.log 2 / (n + 1 : ℝ)) < optSigma n ∧
        optSigma n < 2 * Real.sqrt (1 - 1 / (n + 1 : ℝ))) ∧
      (∀ i : Fin (n + 1), i.1 < n / 2 →
        (4 / (optSigma n) ^ 2) * (1 - Real.log 2 / 2 ^ i.1) < optLambda n i ∧
          optLambda n i < 4 / (optSigma n) ^ 2) ∧
      (n % 2 = 0 →
        (4 / (optSigma n) ^ 2) * (1 - (4 / 3 : ℝ) * Real.log 2 / 2 ^ (n / 2)) <
            optLambda n ⟨n / 2, by omega⟩ ∧
          optLambda n ⟨n / 2, by omega⟩ < 4 / (optSigma n) ^ 2) ∧
      ((hodd : n % 2 = 1) →
        (4 / (optSigma n) ^ 2) * (1 - Real.log 2 / 2 ^ (n / 2)) <
            optLambda n ⟨n / 2, by omega⟩ ∧
          optLambda n ⟨n / 2, by omega⟩ = optLambda n ⟨n / 2 + 1, by omega⟩ ∧
          optLambda n ⟨n / 2 + 1, by omega⟩ < 4 / (optSigma n) ^ 2) ∧
      (36 ≤ n → ∀ i : Fin (n + 1), i.1 ≤ n / 2 →
        0 < 4 / (optSigma n) ^ 2 - optLambda n i ∧
          4 / (optSigma n) ^ 2 - optLambda n i < 1 / 2 ^ i.1) :=
  ⟨optSigma_bounds hn,
    fun _ hi ↦ optLambda_interior_bounds hn hi,
    fun heven ↦ optLambda_even_mid_bounds hn heven,
    fun hodd ↦ optLambda_odd_mid_bounds hn hodd,
    fun hn36 _ hi ↦ four_div_sq_optSigma_sub_optLambda_lt_of_ge36 hn36 hi⟩

end MainBounds

/-! ### 2. Asymptotic Limits of `σ̄(n)`, `R̄(n)`, and `4 / σ̄(n)^2` -/

section AsymptoticLimits

private lemma tendsto_two_mul_sqrt_one_sub_div_succ (c : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ 2 * Real.sqrt (1 - c / ((n : ℝ) + 1)))
      Filter.atTop (𝓝 2) := by
  have hnp : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hdiv : Filter.Tendsto (fun n : ℕ ↦ c / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hnp
  have hsub : Filter.Tendsto (fun n : ℕ ↦ 1 - c / ((n : ℝ) + 1)) Filter.atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hdiv
  have hsqrt : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (1 - c / ((n : ℝ) + 1)))
      Filter.atTop (𝓝 1) := by
    have h := (Real.continuous_sqrt.continuousAt (x := 1)).tendsto.comp hsub
    rwa [Real.sqrt_one] at h
  simpa using tendsto_const_nhds.mul hsqrt

/-- The minimal Perron root `optSigma n` converges to `2` as `n → ∞`. -/
theorem tendsto_optSigma_atTop : Filter.Tendsto optSigma Filter.atTop (𝓝 2) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_two_mul_sqrt_one_sub_div_succ (4 * Real.log 2))
    (tendsto_two_mul_sqrt_one_sub_div_succ 1) ?_ ?_
  · exact Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ (optSigma_bounds hn).1.le⟩
  · exact Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ (optSigma_bounds hn).2.le⟩

/-- The optimal steady-state production rate `rfmRate n (optLambda n)` converges to `1 / 4` as
`n → ∞`. -/
theorem tendsto_optRate_atTop :
    Filter.Tendsto (fun n ↦ rfmRate n (optLambda n)) Filter.atTop (𝓝 (1 / 4 : ℝ)) := by
  have heq : (fun n ↦ rfmRate n (optLambda n)) = fun n ↦ ((optSigma n) ^ 2)⁻¹ := by
    ext n
    rw [rfmRate_def, ← optSigma_def, _root_.zpow_neg, zpow_two, ← sq]
  rw [heq, show (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ by norm_num]
  exact (tendsto_optSigma_atTop.pow 2).inv₀ (by norm_num)

/-- The bulk turnpike level `4 / optSigma n ^ 2` converges to `1` as `n → ∞`. -/
theorem tendsto_four_div_sq_optSigma_atTop :
    Filter.Tendsto (fun n ↦ 4 / (optSigma n) ^ 2) Filter.atTop (𝓝 1) := by
  rw [show (1 : ℝ) = 4 / (2 : ℝ) ^ 2 by norm_num]
  exact tendsto_const_nhds.div (tendsto_optSigma_atTop.pow 2) (by norm_num)

end AsymptoticLimits

/-! ### 3. Uniform Optimal-Control-Style Turnpike Property -/

section UniformTurnpike

/-- Explicit bulk-window turnpike property around `1`: for every `ε > 0`, there exists `N > 0`
such that for all `n ≥ N` and all bulk indices `N / 2 ≤ i ≤ n - N / 2`,
`|optLambda n i - 1| < ε`. -/
theorem abs_optLambda_sub_one_lt_of_interior :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      ∀ i : Fin (n + 1), N / 2 ≤ i.1 → i.1 ≤ n - N / 2 → |optLambda n i - 1| < ε := by
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hconv := (Metric.tendsto_atTop.mp tendsto_four_div_sq_optSigma_atTop) (ε / 2) hε2
  obtain ⟨N₁, hN₁⟩ := hconv
  have hpow0 : Filter.Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hpow0) (ε / 2) hε2
  let N : ℕ := max 36 (max N₁ (2 * K + 2))
  have hN_pos : 0 < N := by dsimp [N]; omega
  refine ⟨N, hN_pos, fun n hn i hi_lo hi_hi ↦ ?_⟩
  have hn36 : 36 ≤ n := le_trans (le_max_left _ _) hn
  have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hKN : 2 * K + 2 ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
  have hK_min : K ≤ min i.1 (n - i.1) := by omega
  obtain ⟨hdiff_pos, hdiff_lt⟩ := four_div_sq_optSigma_sub_optLambda_lt_min_of_ge36 hn36 i
  have hpow_le : (1 : ℝ) / (2 : ℝ) ^ min i.1 (n - i.1) ≤ (1 / 2 : ℝ) ^ K := by
    rw [← one_div_pow]
    exact pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num) hK_min
  have hK_lt : (1 / 2 : ℝ) ^ K < ε / 2 := by
    have hd := hK K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hd
    exact hd
  have habs1 : |optLambda n i - 4 / (optSigma n) ^ 2| < ε / 2 := by
    rw [abs_sub_comm, abs_of_pos hdiff_pos]
    exact hdiff_lt.trans_le hpow_le |>.trans hK_lt
  have habs2 : |4 / (optSigma n) ^ 2 - 1| < ε / 2 := by
    simpa [Real.dist_eq] using hN₁ n hnN₁
  calc |optLambda n i - 1|
      = |(optLambda n i - 4 / (optSigma n) ^ 2) + (4 / (optSigma n) ^ 2 - 1)| := by ring_nf
    _ ≤ |optLambda n i - 4 / (optSigma n) ^ 2| + |4 / (optSigma n) ^ 2 - 1| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add habs1 habs2
    _ = ε := add_halves ε

/-- Uniform turnpike property with explicit turnpike value `1`: for every `ε > 0`, there exists
`N > 0` such that for every `n : ℕ`, `|optLambda n i - 1| < ε` holds for all `i : Fin (n + 1)`
outside an exceptional index set `E` of cardinality at most `N`. -/
theorem hasUniformTurnpike_optLambda_at_one :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ,
      ∃ E : Finset (Fin (n + 1)), E.card ≤ N ∧
        ∀ i : Fin (n + 1), i ∉ E → |optLambda n i - 1| < ε := by
  intro ε hε
  obtain ⟨N₀, hN₀_pos, hN₀⟩ := abs_optLambda_sub_one_lt_of_interior ε hε
  let M : ℕ := N₀ / 2 + 1
  let N : ℕ := 2 * M
  refine ⟨N, by dsimp [N, M]; omega, fun n ↦ ?_⟩
  by_cases hn : n < N
  · refine ⟨Finset.univ, ?_, fun i hi ↦ False.elim (hi (Finset.mem_univ i))⟩
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  · push Not at hn
    let E₁ : Finset (Fin (n + 1)) := Finset.univ.filter (fun i : Fin (n + 1) ↦ i.1 < M)
    let E₂ : Finset (Fin (n + 1)) := Finset.univ.filter (fun i : Fin (n + 1) ↦ n - M < i.1)
    refine ⟨E₁ ∪ E₂, ?_, fun i hi ↦ ?_⟩
    · have hcard₁ : E₁.card ≤ M := by
        have hsub₁ : E₁ ⊆ (Finset.univ : Finset (Fin M)).image
            (fun k : Fin M ↦ (⟨k.1, by omega⟩ : Fin (n + 1))) := by
          intro i hi
          simp only [E₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_image.mpr ⟨⟨i.1, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩
        exact (Finset.card_le_card hsub₁).trans (Finset.card_image_le.trans (by simp))
      have hcard₂ : E₂.card ≤ M := by
        have hsub₂ : E₂ ⊆ (Finset.univ : Finset (Fin M)).image
            (fun k : Fin M ↦ (⟨n - k.1, by omega⟩ : Fin (n + 1))) := by
          intro i hi
          simp only [E₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_image.mpr
            ⟨⟨n - i.1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
        exact (Finset.card_le_card hsub₂).trans (Finset.card_image_le.trans (by simp))
      exact (Finset.card_union_le E₁ E₂).trans (by dsimp [N]; omega)
    · simp only [Finset.mem_union, E₁, E₂, Finset.mem_filter, Finset.mem_univ, true_and,
        not_or, not_lt] at hi
      exact hN₀ n (by dsimp [N, M] at hn; omega) i (by dsimp [M] at hi; omega)
        (by dsimp [M] at hi; omega)

/-- Uniform optimal-control-style turnpike property: there exists a strictly positive scalar
`lamStar` independent of `n` such that for every `ε > 0`, there is a positive integer `N` for
which, for every `n : ℕ`, `|optLambda n i - lamStar| < ε` holds for all but at most `N` indices
`i : Fin (n + 1)`. -/
theorem hasUniformTurnpike_optLambda :
    ∃ lamStar : ℝ, 0 < lamStar ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧
      ∀ n : ℕ, ∃ E : Finset (Fin (n + 1)), E.card ≤ N ∧
        ∀ i : Fin (n + 1), i ∉ E → |optLambda n i - lamStar| < ε :=
  ⟨1, zero_lt_one, hasUniformTurnpike_optLambda_at_one⟩

/-- Uniqueness of the uniform turnpike scalar: any scalar `lamStar` satisfying the uniform
turnpike property for `optLambda` must equal `1`. -/
theorem eq_one_of_uniformTurnpike_optLambda {lamStar : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ,
      ∃ E : Finset (Fin (n + 1)), E.card ≤ N ∧
        ∀ i : Fin (n + 1), i ∉ E → |optLambda n i - lamStar| < ε) :
    lamStar = 1 := by
  by_contra hne
  have hpos : 0 < |lamStar - 1| / 2 := half_pos (abs_sub_pos.mpr hne)
  obtain ⟨N₁, _, h₁⟩ := h (|lamStar - 1| / 2) hpos
  obtain ⟨N₂, _, h₂⟩ := hasUniformTurnpike_optLambda_at_one (|lamStar - 1| / 2) hpos
  let n : ℕ := N₁ + N₂
  obtain ⟨E₁, hE₁_card, hE₁⟩ := h₁ n
  obtain ⟨E₂, hE₂_card, hE₂⟩ := h₂ n
  have hlt_univ : (E₁ ∪ E₂).card < (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact (Finset.card_union_le E₁ E₂).trans_lt (by dsimp [n]; omega)
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
  rw [Finset.mem_union, not_or] at hi
  have ha := hE₁ i hi.1
  have hb := hE₂ i hi.2
  have htri : |lamStar - 1| ≤ |optLambda n i - lamStar| + |optLambda n i - 1| := by
    calc |lamStar - 1| = |(optLambda n i - 1) - (optLambda n i - lamStar)| := by ring_nf
      _ ≤ |optLambda n i - 1| + |optLambda n i - lamStar| := abs_sub _ _
      _ = |optLambda n i - lamStar| + |optLambda n i - 1| := add_comm _ _
  linarith

end UniformTurnpike

/-! ### 4. Non-Exponential Turnpike Rate at `λ* = 1` -/

section NonExponentialTurnpike

/-- For every `2 ≤ n`, the maximal optimal transition rate `optLambda n ⟨n / 2, _⟩` strictly
exceeds `1`. -/
theorem one_lt_optLambda_mid {n : ℕ} (hn : 2 ≤ n) :
    1 < optLambda n ⟨n / 2, by omega⟩ := by
  by_contra hnot
  have hmid_le : optLambda n ⟨n / 2, by omega⟩ ≤ 1 := le_of_not_gt hnot
  have hall_le : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))), optLambda n i ≤ 1 := fun i _ ↦
    (optLambda_le_mid n i).trans hmid_le
  have h0_lt : optLambda n 0 < 1 := optLambda_zero_lt_one hn
  have hsum_lt : ∑ i : Fin (n + 1), optLambda n i < ∑ _i : Fin (n + 1), (1 : ℝ) :=
    Finset.sum_lt_sum hall_le ⟨0, Finset.mem_univ 0, h0_lt⟩
  rw [sum_optLambda_eq n, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at hsum_lt
  push_cast at hsum_lt
  linarith

/-- Strict lower bound `1 + 1 / n < 4 / optSigma n ^ 2` for `2 ≤ n`. -/
theorem four_div_sq_optSigma_gt_one_add_inv {n : ℕ} (hn : 2 ≤ n) :
    1 + 1 / (n : ℝ) < 4 / (optSigma n) ^ 2 := by
  have hrate := tildeRate_lt_optRate hn
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hlhs : 4 * (((n : ℝ) + 1) / (4 * n)) = 1 + 1 / (n : ℝ) := by field_simp [hn_ne]
  have hrhs : 4 * rfmRate n (optLambda n) = 4 / (optSigma n) ^ 2 := by
    rw [rfmRate_def, ← optSigma_def, _root_.zpow_neg, zpow_two, ← sq, div_eq_mul_inv]
  have hmul := mul_lt_mul_of_pos_left hrate (by norm_num : (0 : ℝ) < 4)
  rwa [hlhs, hrhs] at hmul

/-- Explicit algebraic-deviation lower bound at the midpoint for `2 ≤ n`:
`(1 + 1 / n) * (1 - (4 / 3) * log 2 / 2 ^ (n / 2)) < optLambda n ⟨n / 2, _⟩`. -/
theorem optLambda_mid_gt_one_add_inv_mul {n : ℕ} (hn : 2 ≤ n) :
    (1 + 1 / (n : ℝ)) * (1 - (4 / 3 : ℝ) * Real.log 2 / 2 ^ (n / 2)) <
      optLambda n ⟨n / 2, by omega⟩ := by
  have hmid := optLambda_gt_four_thirds_log2_of_le_half hn
    (i := ⟨n / 2, by omega⟩) le_rfl
  have h4σ := four_div_sq_optSigma_gt_one_add_inv hn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (n / 2) := one_le_pow₀ (by norm_num)
  have hdiv_le : (4 / 3 : ℝ) * Real.log 2 / (2 : ℝ) ^ (n / 2) ≤ (4 / 3 : ℝ) * Real.log 2 :=
    div_le_self (by positivity) hpow_ge
  have hc_lt_one : (4 / 3 : ℝ) * Real.log 2 < 1 := by linarith [four_mul_log_two_lt_three]
  have hfactor_pos : 0 < 1 - (4 / 3 : ℝ) * Real.log 2 / (2 : ℝ) ^ (n / 2) := by linarith
  exact (mul_lt_mul_of_pos_right h4σ hfactor_pos).trans hmid

/-- Existential midpoint lower bound (`(1 + 1 / n) * (1 - c / 2 ^ (n / 2)) < optLambda n ⟨n / 2, _⟩`
for `2 ≤ n` with a universal constant `c > 0`), showing that `optLambda n ⟨n / 2, _⟩ - 1` is at
least of order `1 / n`. -/
theorem optLambda_mid_lower_bound_nonexp :
    ∃ c > 0, ∀ n : ℕ, 2 ≤ n →
      (1 + 1 / (n : ℝ)) * (1 - c / 2 ^ (n / 2)) < optLambda n ⟨n / 2, by omega⟩ := by
  refine ⟨(4 / 3 : ℝ) * Real.log 2, ?_, fun n hn ↦ optLambda_mid_gt_one_add_inv_mul hn⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

private lemma one_add_quad_le_pow {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    1 + (k : ℝ) * δ + (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2 ≤ (1 + δ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (1 + δ) k]
    have hmul : (1 + (k : ℝ) * δ + (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2) * (1 + δ) ≤
        (1 + δ) ^ k * (1 + δ) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hexp : (1 + (k : ℝ) * δ + (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2) * (1 + δ) =
        1 + ((k : ℝ) + 1) * δ + ((k : ℝ) + 1) * (k : ℝ) / 2 * δ ^ 2 +
          (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 3 := by ring
    have hcubic : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 3 := by
      rcases k with _ | m
      · simp
      · push_cast; rw [add_sub_cancel_right]; positivity
    rw [Nat.cast_succ, add_sub_cancel_right]
    linarith

/-- The midpoint optimal rate `optLambda n ⟨n / 2, _⟩` does not converge to `1` at any exponential
rate `C * ρ ^ (n / 2)` (`0 < ρ < 1`). -/
theorem not_exponential_turnpike_mid_half_at_one :
    ¬ ∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∃ n₀ : ℕ,
      ∀ n : ℕ, n₀ ≤ n → |optLambda n ⟨n / 2, by omega⟩ - 1| ≤ C * ρ ^ (n / 2) := by
  rintro ⟨C, hC, ρ, ⟨hρ_pos, hρ_lt⟩, n₀, hbound⟩
  let c : ℝ := (4 / 3 : ℝ) * Real.log 2
  have hc_pos : 0 < c := by dsimp [c]; exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
  let r : ℝ := max (1 / 2 : ℝ) ρ
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr_lt : r < 1 := max_lt (by norm_num) hρ_lt
  let δ : ℝ := r⁻¹ - 1
  have hδ_pos : 0 < δ := sub_pos.mpr (one_lt_inv₀ hr_pos |>.mpr hr_lt)
  let M : ℝ := 2 * c + C
  have hM_pos : 0 < M := by positivity
  obtain ⟨k₁, hk₁⟩ := exists_nat_gt (4 * M / δ ^ 2 + 1)
  let k : ℕ := max k₁ (max 2 n₀)
  have hk_ge2 : 2 ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
  have hk_n₀ : n₀ ≤ 2 * k := by
    have : n₀ ≤ k := le_trans (le_max_right _ _) (le_max_right _ _)
    omega
  have hk_gt : 4 * M / δ ^ 2 + 1 < (k : ℝ) :=
    hk₁.trans_le (by exact_mod_cast le_max_left k₁ (max 2 n₀))
  have hmid_lb := optLambda_mid_gt_one_add_inv_mul (n := 2 * k) (by omega)
  have hmid_ub := hbound (2 * k) hk_n₀
  have hdiv_eq : 2 * k / 2 = k := by omega
  have hfin_eq : (⟨2 * k / 2, by omega⟩ : Fin (2 * k + 1)) = ⟨k, by omega⟩ := Fin.ext hdiv_eq
  rw [hfin_eq, hdiv_eq] at hmid_lb hmid_ub
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hcast_2k : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
  rw [hcast_2k] at hmid_lb
  have h1_le_2k : 1 + 1 / (2 * (k : ℝ)) ≤ 2 := by
    have : (1 : ℝ) ≤ 2 * (k : ℝ) := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk_ge2
      linarith
    have hdiv : 1 / (2 * (k : ℝ)) ≤ 1 := div_le_one (by positivity) |>.mpr this
    linarith
  have hstep1 : 1 / (2 * (k : ℝ)) - 2 * c * (1 / 2 : ℝ) ^ k <
      optLambda (2 * k) ⟨k, by omega⟩ - 1 := by
    have hpow_eq : c / (2 : ℝ) ^ k = c * (1 / 2 : ℝ) ^ k := by
      rw [one_div, inv_pow, div_eq_mul_inv]
    rw [hpow_eq] at hmid_lb
    have hexp_le : (1 + 1 / (2 * (k : ℝ))) * (c * (1 / 2 : ℝ) ^ k) ≤
        2 * c * (1 / 2 : ℝ) ^ k := by
      have hc2_pos : 0 ≤ c * (1 / 2 : ℝ) ^ k := by positivity
      nlinarith
    linarith
  have hstep2 : optLambda (2 * k) ⟨k, by omega⟩ - 1 ≤ C * ρ ^ k :=
    (le_abs_self _).trans hmid_ub
  have hhalf_lt : 1 / (2 : ℝ) < (k : ℝ) * (M * r ^ k) := by
    have hle1 : (1 / 2 : ℝ) ^ k ≤ r ^ k :=
      pow_le_pow_left₀ (by norm_num) (le_max_left _ _) k
    have hle2 : ρ ^ k ≤ r ^ k :=
      pow_le_pow_left₀ hρ_pos.le (le_max_right _ _) k
    have hsum_le : 2 * c * (1 / 2 : ℝ) ^ k + C * ρ ^ k ≤ M * r ^ k := by
      dsimp [M]; nlinarith
    have hlt_div : 1 / (2 * (k : ℝ)) < M * r ^ k := by linarith
    have hmul := mul_lt_mul_of_pos_left hlt_div hk_pos
    have hl : (k : ℝ) * (1 / (2 * (k : ℝ))) = 1 / 2 := by field_simp [hk_pos.ne']
    rwa [hl] at hmul
  have hquad := one_add_quad_le_pow hδ_pos.le k
  have hk_sub_pos : 0 < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk_ge2
    linarith
  have hquad_pos : 0 < (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2 := by positivity
  have hpow_gt : (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2 < (1 + δ) ^ k := by
    have : 0 < 1 + (k : ℝ) * δ := by positivity
    linarith
  have hr_pow_eq : r ^ k = ((1 + δ) ^ k)⁻¹ := by
    have hr_inv : 1 + δ = r⁻¹ := by dsimp [δ]; ring
    rw [hr_inv, inv_pow, inv_inv]
  have hkr_lt : (k : ℝ) * r ^ k < 2 / (((k : ℝ) - 1) * δ ^ 2) := by
    rw [hr_pow_eq, ← div_eq_mul_inv, div_lt_div_iff₀ (by positivity) (by positivity)]
    have heq : (k : ℝ) * (((k : ℝ) - 1) * δ ^ 2) =
        2 * ((k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2) := by ring
    linarith
  have hMkr_lt : M * ((k : ℝ) * r ^ k) < 1 / 2 := by
    calc M * ((k : ℝ) * r ^ k)
        < M * (2 / (((k : ℝ) - 1) * δ ^ 2)) := mul_lt_mul_of_pos_left hkr_lt hM_pos
      _ = (2 * M) / (((k : ℝ) - 1) * δ ^ 2) := by ring
      _ < 1 / 2 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          have h1 : 4 * M / δ ^ 2 < (k : ℝ) - 1 := by linarith
          have h2 := mul_lt_mul_of_pos_right h1 (sq_pos_of_pos hδ_pos)
          rw [div_mul_cancel₀ _ (sq_pos_of_pos hδ_pos).ne'] at h2
          linarith
  linarith [show (k : ℝ) * (M * r ^ k) = M * ((k : ℝ) * r ^ k) by ring]

/-- The midpoint optimal rate `optLambda n ⟨n / 2, _⟩` does not converge to `1` at any exponential
rate `C * ρ ^ n` (`0 < ρ < 1`). -/
theorem not_exponential_turnpike_mid_at_one :
    ¬ ∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∃ n₀ : ℕ,
      ∀ n : ℕ, n₀ ≤ n → |optLambda n ⟨n / 2, by omega⟩ - 1| ≤ C * ρ ^ n := by
  rintro ⟨C, hC, ρ, hρ, n₀, hbound⟩
  refine not_exponential_turnpike_mid_half_at_one ⟨C, hC, ρ, hρ, n₀, fun n hn ↦ ?_⟩
  exact (hbound n hn).trans <| mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hρ.1.le hρ.2.le (Nat.div_le_self n 2)) hC.le

/-- Refutation of an exponential boundary-layer turnpike property around `λ* = 1`: there do not
exist `C > 0`, `ρ ∈ (0, 1)`, and `n₀ : ℕ` such that
`|optLambda n i - 1| ≤ C * (ρ ^ i + ρ ^ (n - i))` for all `n ≥ n₀` and all `i : Fin (n + 1)`. -/
theorem not_exponential_turnpike_at_one :
    ¬ ∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∃ n₀ : ℕ,
      ∀ n : ℕ, n₀ ≤ n → ∀ i : Fin (n + 1),
        |optLambda n i - 1| ≤ C * (ρ ^ i.1 + ρ ^ (n - i.1)) := by
  rintro ⟨C, hC, ρ, hρ, n₀, hbound⟩
  refine not_exponential_turnpike_mid_half_at_one ⟨2 * C, by linarith, ρ, hρ, n₀, fun n hn ↦ ?_⟩
  have hmid := hbound n hn ⟨n / 2, by omega⟩
  dsimp at hmid
  have hpow_le : ρ ^ (n - n / 2) ≤ ρ ^ (n / 2) :=
    pow_le_pow_of_le_one hρ.1.le hρ.2.le (by omega)
  calc |optLambda n ⟨n / 2, by omega⟩ - 1|
      ≤ C * (ρ ^ (n / 2) + ρ ^ (n - n / 2)) := hmid
    _ ≤ C * (ρ ^ (n / 2) + ρ ^ (n / 2)) := mul_le_mul_of_nonneg_left (by linarith) hC.le
    _ = (2 * C) * ρ ^ (n / 2) := by ring

end NonExponentialTurnpike

end Papers.arxiv_2601_13756
