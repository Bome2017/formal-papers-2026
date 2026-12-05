module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meisam Mohammady, "A Nonlinear Deficiency
   Identity for the Riemann Zeta Function with Optimal Approximation Rates", arXiv:2604.16530
   (v3), https://arxiv.org/abs/2604.16530. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_16530.Asymptotics
public import Papers.arxiv_2604_16530.ExactIdentity

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Optimal Base Region and Spectral Zeta Extensions

This module characterizes the optimal base exponent region `p ≥ (q + 1) / 2` and balancing
threshold `p_* = (q + 1) / 2` for fixed `q > 2` (including the odd-integer choice `p = q - 1 = 2m`),
and extends the nonlinear deficiency identity, bias-corrected convergence rate law, and balancing
threshold `p_* = (α q + 1) / (2 α)` to spectral zeta functions `ζ_L(s) = ∑' k : ℕ, λ_k^{-s}`
associated with positive sequences `λ_k`.

## Main declarations

- `Papers.«arxiv-2604.16530».optimal_base_region`: characterization of the maximal exponent
  `q - 1`, optimal region `p ≥ (q + 1) / 2`, and balancing threshold `p_* = (q + 1) / 2`
  for `2 < q`.
- `Papers.«arxiv-2604.16530».optimal_choice_sub_one`: optimality of `p = q - 1` for `3 ≤ q`.
- `Papers.«arxiv-2604.16530».odd_target_even_base_optimal`: optimal rate `2m` at `p = 2m` for
  odd targets `q = 2m + 1` (`1 ≤ m`).
- `Papers.«arxiv-2604.16530».spectralZeta`: spectral zeta series `ζ_L(s) = ∑' k : ℕ, (lam k)^(-s)`.
- `Papers.«arxiv-2604.16530».spectralFiniteDeficiency`: finite spectral deficiency
  `D_n^{(p,q)}(λ) = (S_n^{(p)}(λ))^{q/p} - S_n^{(q)}(λ)`.
- `Papers.«arxiv-2604.16530».spectralInfDeficiency`: asymptotic spectral deficiency
  `D_∞^{(p,q)}(λ) = lim_{n → ∞} D_n^{(p,q)}(λ)`.
- `Papers.«arxiv-2604.16530».spectralCorrectedEstimator`: bias-corrected spectral estimator
  `B_n^{(p,q)}(λ)`.
- `Papers.«arxiv-2604.16530».spectral_exact_deficiency_identity`: exact spectral deficiency
  identity `ζ_L(q) = ζ_L(p)^{q/p} - D_∞^{(p,q)}(λ)`.
- `Papers.«arxiv-2604.16530».spectralCorrectedEstimator_isBigO`: spectral convergence law
  `B_n^{(p,q)}(λ) - ζ_L(q) = O(n^{-min(2(α p - 1), α q - 1)})` for `λ_k ~ (k + 1)^α`.
- `Papers.«arxiv-2604.16530».spectralBalancingExponent`: spectral balancing threshold
  `p_* = (α q + 1) / (2 α)`.
- `Papers.«arxiv-2604.16530».spectral_extension_conditions`: validity of the spectral deficiency
  framework (summability, exact identity, and estimator rate) for `λ_k ~ (k + 1)^α` under
  `p α / 2 > 1` and `q α / 2 > 1`.

## Source correspondence (`main.tex`, `arXiv:2604.16530v3`)

- Section 3.2 (`\label{thm:optimal}`) and Appendix C (`\label{prop:optimal}`):
  `deficiencyRateExponent_le`, `deficiencyRateExponent_eq_of_ge`,
  `deficiencyRateExponent_lt_of_lt`, `deficiencyRateExponent_iff_ge`, `optimal_base_region`,
  `optimal_choice_sub_one`, `odd_target_even_base_optimal`.
- Section 3.3, Section 4.6 (`experiments.tex`), and Appendix E (`\label{prop:spectral}`):
  `spectralZeta`, `spectralPartialSum`, `spectralTail`, `spectralFiniteDeficiency`,
  `spectralInfDeficiency`, `spectralCorrectedEstimator`, `spectralBalancingExponent`,
  `tendsto_spectralFiniteDeficiency_infDeficiency`, `spectral_exact_deficiency_identity`,
  `spectralTail_isBigO`, `spectralCorrectedEstimator_isBigO`, `spectral_balancing_threshold_eq`,
  `spectral_extension_conditions`, `poly_spectrum_exact_identity`, `poly_spectrum_rate`.
-/

public section

namespace Papers.arxiv_2604_16530

open Asymptotics Filter Topology

/-! ### Optimal Base Region -/

/-- Upper bound `r(p) ≤ q - 1`. -/
theorem deficiencyRateExponent_le (p q : ℝ) :
    deficiencyRateExponent p q ≤ q - 1 := by
  rw [deficiencyRateExponent_def]
  exact min_le_right _ _

/-- For `(q + 1) / 2 ≤ p`, the convergence rate exponent attains `q - 1`. -/
theorem deficiencyRateExponent_eq_of_ge {p q : ℝ} (hp : (q + 1) / 2 ≤ p) :
    deficiencyRateExponent p q = q - 1 := by
  rw [deficiencyRateExponent_def]
  exact min_eq_right (by linarith)

/-- For `p < (q + 1) / 2`, the convergence rate exponent is strictly less than `q - 1`. -/
theorem deficiencyRateExponent_lt_of_lt {p q : ℝ} (hp : p < (q + 1) / 2) :
    deficiencyRateExponent p q < q - 1 := by
  rw [deficiencyRateExponent_def]
  exact (min_le_left _ _).trans_lt (by linarith)

/-- Characterization `r(p) = q - 1 ↔ (q + 1) / 2 ≤ p`. -/
theorem deficiencyRateExponent_iff_ge (p q : ℝ) :
    deficiencyRateExponent p q = q - 1 ↔ (q + 1) / 2 ≤ p := by
  constructor
  · intro h
    by_contra hlt
    exact (deficiencyRateExponent_lt_of_lt (not_le.mp hlt)).ne h
  · exact deficiencyRateExponent_eq_of_ge

/-- For `2 < q`, the balancing threshold `p_* = (q + 1) / 2` lies strictly in `(1, q)`. -/
theorem balancingBaseExponent_mem_Ioo {q : ℝ} (hq : 2 < q) :
    1 < balancingBaseExponent q ∧ balancingBaseExponent q < q := by
  rw [balancingBaseExponent_def]
  constructor <;> linarith

/-- **Optimal Base Region**: for fixed `2 < q`,
(1) the maximal achievable exponent is `q - 1`, attained inside `(1, q)`;
(2) every `p ≥ (q + 1) / 2` attains `q - 1`;
(3) the balancing threshold `p_* = (q + 1) / 2` satisfies `2 p_* - 2 = q - 1` and characterizes
`r(p) = q - 1 ↔ p_* ≤ p`. -/
theorem optimal_base_region {q : ℝ} (hq : 2 < q) :
    ((∀ p : ℝ, deficiencyRateExponent p q ≤ q - 1) ∧
      ∃ p : ℝ, 1 < p ∧ p < q ∧ deficiencyRateExponent p q = q - 1) ∧
    (∀ p : ℝ, (q + 1) / 2 ≤ p → deficiencyRateExponent p q = q - 1) ∧
    ((∀ p : ℝ, deficiencyRateExponent p q = q - 1 ↔ balancingBaseExponent q ≤ p) ∧
      deficiencyRateExponent (balancingBaseExponent q) q = q - 1 ∧
      2 * balancingBaseExponent q - 2 = q - 1) := by
  have hpstar := balancingBaseExponent_mem_Ioo hq
  have hpstar_rate : deficiencyRateExponent (balancingBaseExponent q) q = q - 1 :=
    deficiencyRateExponent_eq_of_ge (by rw [balancingBaseExponent_def])
  refine ⟨⟨fun p ↦ deficiencyRateExponent_le p q,
      ⟨balancingBaseExponent q, hpstar.1, hpstar.2, hpstar_rate⟩⟩,
    fun p hp ↦ deficiencyRateExponent_eq_of_ge hp,
    ⟨fun p ↦ by rw [balancingBaseExponent_def]; exact deficiencyRateExponent_iff_ge p q,
      hpstar_rate, ?_⟩⟩
  rw [balancingBaseExponent_def]
  ring

/-- **Optimal Choice `p = q - 1`**: for fixed `3 ≤ q`, `p = q - 1` lies in `(1, q)` and maximizes
`min(2p - 2, q - 1)` at `q - 1`. -/
theorem optimal_choice_sub_one {q : ℝ} (hq : 3 ≤ q) :
    1 < q - 1 ∧ q - 1 < q ∧ deficiencyRateExponent (q - 1) q = q - 1 ∧
      ∀ p : ℝ, deficiencyRateExponent p q ≤ deficiencyRateExponent (q - 1) q := by
  have hopt : deficiencyRateExponent (q - 1) q = q - 1 :=
    deficiencyRateExponent_eq_of_ge (by linarith)
  refine ⟨by linarith, by linarith, hopt, fun p ↦ ?_⟩
  rw [hopt]
  exact deficiencyRateExponent_le p q

/-- For odd integer targets `q = 2m + 1` (`1 ≤ m`), the even base `p = q - 1 = 2m` lies in
`(1, q)` and achieves the maximal rate exponent `2m`. -/
theorem odd_target_even_base_optimal {m : ℕ} (hm : 1 ≤ m) :
    1 < (2 * m : ℝ) ∧ (2 * m : ℝ) < 2 * m + 1 ∧
      deficiencyRateExponent (2 * m : ℝ) (2 * m + 1 : ℝ) = 2 * m := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hrate : deficiencyRateExponent (2 * m : ℝ) (2 * m + 1 : ℝ) = 2 * m := by
    have h := deficiencyRateExponent_eq_of_ge
      (p := (2 * m : ℝ)) (q := (2 * m + 1 : ℝ)) (by linarith)
    linarith
  exact ⟨by linarith, by linarith, hrate⟩

/-! ### Spectral Zeta Extensions -/

/-- Spectral zeta function `ζ_L(s) = ∑' k : ℕ, λ_k^{-s}` associated with a sequence `lam`. -/
noncomputable def spectralZeta (lam : ℕ → ℝ) (s : ℝ) : ℝ :=
  ∑' k : ℕ, (lam k) ^ (-s)

/-- Definitional unfolding of `spectralZeta`. -/
theorem spectralZeta_def (lam : ℕ → ℝ) (s : ℝ) :
    spectralZeta lam s = ∑' k : ℕ, (lam k) ^ (-s) := by
  rfl

/-- Spectral partial sum `S_n^{(p)}(λ) = ∑_{k=0}^{n-1} λ_k^{-p}`. -/
noncomputable def spectralPartialSum (lam : ℕ → ℝ) (p : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, (lam k) ^ (-p)

/-- Definitional unfolding of `spectralPartialSum`. -/
theorem spectralPartialSum_def (lam : ℕ → ℝ) (p : ℝ) (n : ℕ) :
    spectralPartialSum lam p n = ∑ k ∈ Finset.range n, (lam k) ^ (-p) := by
  rfl

/-- Spectral series tail `t_n^{(p)}(λ) = ζ_L(p) - S_n^{(p)}(λ)`. -/
noncomputable def spectralTail (lam : ℕ → ℝ) (p : ℝ) (n : ℕ) : ℝ :=
  spectralZeta lam p - spectralPartialSum lam p n

/-- Definitional unfolding of `spectralTail`. -/
theorem spectralTail_def (lam : ℕ → ℝ) (p : ℝ) (n : ℕ) :
    spectralTail lam p n = spectralZeta lam p - spectralPartialSum lam p n := by
  rfl

/-- Spectral finite deficiency `D_n^{(p,q)}(λ) = (S_n^{(p)}(λ))^{q/p} - S_n^{(q)}(λ)`. -/
noncomputable def spectralFiniteDeficiency (lam : ℕ → ℝ) (p q : ℝ) (n : ℕ) : ℝ :=
  (spectralPartialSum lam p n) ^ (q / p) - spectralPartialSum lam q n

/-- Definitional unfolding of `spectralFiniteDeficiency`. -/
theorem spectralFiniteDeficiency_def (lam : ℕ → ℝ) (p q : ℝ) (n : ℕ) :
    spectralFiniteDeficiency lam p q n =
      (spectralPartialSum lam p n) ^ (q / p) - spectralPartialSum lam q n := by
  rfl

/-- Spectral asymptotic deficiency `D_∞^{(p,q)}(λ) = lim_{n → ∞} D_n^{(p,q)}(λ)`. -/
noncomputable def spectralInfDeficiency (lam : ℕ → ℝ) (p q : ℝ) : ℝ :=
  limUnder atTop (spectralFiniteDeficiency lam p q)

/-- Definitional unfolding of `spectralInfDeficiency`. -/
theorem spectralInfDeficiency_def (lam : ℕ → ℝ) (p q : ℝ) :
    spectralInfDeficiency lam p q = limUnder atTop (spectralFiniteDeficiency lam p q) := by
  rfl

/-- Bias-corrected spectral deficiency estimator
`B_n^{(p,q)}(λ) = ζ_L(p)^{q/p} - D_n^{(p,q)}(λ) - (q / p) ζ_L(p)^{q/p - 1} t_n^{(p)}(λ)`. -/
noncomputable def spectralCorrectedEstimator (lam : ℕ → ℝ) (p q : ℝ) (n : ℕ) : ℝ :=
  (spectralZeta lam p) ^ (q / p) - spectralFiniteDeficiency lam p q n -
    (q / p) * (spectralZeta lam p) ^ (q / p - 1) * spectralTail lam p n

/-- Definitional unfolding of `spectralCorrectedEstimator`. -/
theorem spectralCorrectedEstimator_def (lam : ℕ → ℝ) (p q : ℝ) (n : ℕ) :
    spectralCorrectedEstimator lam p q n =
      (spectralZeta lam p) ^ (q / p) - spectralFiniteDeficiency lam p q n -
        (q / p) * (spectralZeta lam p) ^ (q / p - 1) * spectralTail lam p n := by
  rfl

/-- Spectral balancing threshold `p_* = (α q + 1) / (2 α)` for polynomial growth `λ_k ~ k^α`. -/
noncomputable def spectralBalancingExponent (alpha q : ℝ) : ℝ :=
  (alpha * q + 1) / (2 * alpha)

/-- Definitional unfolding of `spectralBalancingExponent`. -/
theorem spectralBalancingExponent_def (alpha q : ℝ) :
    spectralBalancingExponent alpha q = (alpha * q + 1) / (2 * alpha) := by
  rfl

/-- Bridge to classical Riemann zeta for `λ_k = k + 1` and `1 < s`. -/
theorem spectralZeta_nat_add_one {s : ℝ} (hs : 1 < s) :
    spectralZeta (fun k : ℕ ↦ (k + 1 : ℝ)) s = zetaReal s := by
  rw [spectralZeta_def]
  exact (zetaReal_eq_tsum_nat_add_one hs).symm

/-- Bridge to classical `zetaPartialSum` for `λ_k = k + 1`. -/
theorem spectralPartialSum_nat_add_one (p : ℝ) (n : ℕ) :
    spectralPartialSum (fun k : ℕ ↦ (k + 1 : ℝ)) p n = zetaPartialSum p n := by
  rw [spectralPartialSum_def]
  exact (zetaPartialSum_eq_sum_range p n).symm

/-- Bridge to classical `finiteDeficiency` for `λ_k = k + 1`. -/
theorem spectralFiniteDeficiency_nat_add_one (p q : ℝ) (n : ℕ) :
    spectralFiniteDeficiency (fun k : ℕ ↦ (k + 1 : ℝ)) p q n = finiteDeficiency p q n := by
  rw [spectralFiniteDeficiency_def, finiteDeficiency_def, spectralPartialSum_nat_add_one,
    spectralPartialSum_nat_add_one]

/-- Nonnegativity of `spectralPartialSum` for positive sequences. -/
theorem spectralPartialSum_nonneg {lam : ℕ → ℝ} (hlam : ∀ k, 0 < lam k) (p : ℝ) (n : ℕ) :
    0 ≤ spectralPartialSum lam p n := by
  rw [spectralPartialSum_def]
  exact Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hlam k).le (-p)

/-- Strict positivity `0 < ζ_L(s)` when `0 < lam k` and `∑ λ_k^{-s}` is summable. -/
theorem spectralZeta_pos {lam : ℕ → ℝ} (hlam : ∀ k, 0 < lam k) {s : ℝ}
    (hsum : Summable (fun k ↦ (lam k) ^ (-s))) :
    0 < spectralZeta lam s := by
  rw [spectralZeta_def]
  have h0 : 0 < (lam 0) ^ (-s) := Real.rpow_pos_of_pos (hlam 0) (-s)
  have hle : (lam 0) ^ (-s) ≤ ∑' k : ℕ, (lam k) ^ (-s) := by
    simpa using hsum.sum_le_tsum ({0} : Finset ℕ) fun k _ ↦ Real.rpow_nonneg (hlam k).le (-s)
  exact h0.trans_le hle

/-- Convergence `spectralPartialSum lam p n → spectralZeta lam p` when `k ↦ (lam k) ^ (-p)` is
summable. -/
theorem tendsto_spectralPartialSum {lam : ℕ → ℝ} {p : ℝ}
    (hsum : Summable (fun k ↦ (lam k) ^ (-p))) :
    Tendsto (spectralPartialSum lam p) atTop (𝓝 (spectralZeta lam p)) :=
  hsum.hasSum.tendsto_sum_nat

/-- Shifted series representation `t_n^{(s)}(λ) = ∑' m : ℕ, λ_{m+n}^{-s}` when summable. -/
theorem spectralTail_eq_tsum {lam : ℕ → ℝ} {s : ℝ}
    (hsum : Summable (fun k ↦ (lam k) ^ (-s))) (n : ℕ) :
    spectralTail lam s n = ∑' m : ℕ, (lam (m + n)) ^ (-s) := by
  rw [spectralTail_def, spectralZeta_def, spectralPartialSum_def, sub_eq_iff_eq_add, add_comm,
    ← hsum.sum_add_tsum_nat_add n]

/-- Nonnegativity `0 ≤ t_n^{(s)}(λ)` when `0 < lam k` and `∑ λ_k^{-s}` is summable. -/
theorem spectralTail_nonneg {lam : ℕ → ℝ} (hlam : ∀ k, 0 < lam k) {s : ℝ}
    (hsum : Summable (fun k ↦ (lam k) ^ (-s))) (n : ℕ) :
    0 ≤ spectralTail lam s n := by
  rw [spectralTail_eq_tsum hsum]
  exact tsum_nonneg fun m ↦ Real.rpow_nonneg (hlam (m + n)).le (-s)

/-- Decay `t_n^{(s)}(λ) → 0` as `n → ∞` when `∑ λ_k^{-s}` is summable. -/
theorem tendsto_spectralTail {lam : ℕ → ℝ} {s : ℝ}
    (hsum : Summable (fun k ↦ (lam k) ^ (-s))) :
    Tendsto (spectralTail lam s) atTop (𝓝 0) := by
  have h : Tendsto (spectralTail lam s) atTop (𝓝 (spectralZeta lam s - spectralZeta lam s)) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ spectralZeta lam s) atTop
      (𝓝 (spectralZeta lam s))).sub (tendsto_spectralPartialSum hsum)
  rwa [sub_self] at h

/-- Summability comparison: if `0 < lam k`, `0 < p ≤ q`, and `∑ (lam k)^{-p}` converges, then
`∑ (lam k)^{-q}` also converges. -/
theorem summable_spectral_of_le {lam : ℕ → ℝ} (hlam : ∀ k, 0 < lam k) {p q : ℝ} (hp : 0 < p)
    (hq : p ≤ q) (hsum_p : Summable (fun k ↦ (lam k) ^ (-p))) :
    Summable (fun k ↦ (lam k) ^ (-q)) := by
  have htend : Tendsto (fun k ↦ (lam k) ^ (-p)) atTop (𝓝 0) := hsum_p.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp htend).2 1 zero_lt_one)
  rw [← _root_.summable_nat_add_iff N]
  refine ((_root_.summable_nat_add_iff N).mpr hsum_p).of_nonneg_of_le
    (fun k ↦ Real.rpow_nonneg (hlam (k + N)).le (-q)) (fun k ↦ ?_)
  have hk : (lam (k + N)) ^ (-p) ≤ 1 := (hN (k + N) (Nat.le_add_left N k)).le
  have h1_le : 1 ≤ lam (k + N) := by
    by_contra hlt
    have hlt' : lam (k + N) < 1 := not_le.mp hlt
    have hgt : 1 < (lam (k + N)) ^ (-p) := by
      have hpow : (lam (k + N)) ^ p < 1 := Real.rpow_lt_one (hlam (k + N)).le hlt' hp
      rw [Real.rpow_neg (hlam (k + N)).le]
      exact (one_lt_inv₀ (Real.rpow_pos_of_pos (hlam (k + N)) p)).mpr hpow
    linarith
  exact Real.rpow_le_rpow_of_exponent_le h1_le (by linarith)

/-- Superadditivity `S_n^{(q)}(λ) ≤ (S_n^{(p)}(λ))^{q/p}` for `0 < p ≤ q` and `0 < lam k`. -/
theorem spectralPartialSum_rpow_ge {lam : ℕ → ℝ} (hlam : ∀ k, 0 < lam k) {p q : ℝ} (hp : 0 < p)
    (hq : p ≤ q) (n : ℕ) :
    spectralPartialSum lam q n ≤ (spectralPartialSum lam p n) ^ (q / p) := by
  rw [spectralPartialSum_def, spectralPartialSum_def]
  have hα : 1 ≤ q / p := (one_le_div hp).mpr hq
  have hterm : ∑ k ∈ Finset.range n, (lam k) ^ (-q) =
      ∑ k ∈ Finset.range n, ((lam k) ^ (-p)) ^ (q / p) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Real.rpow_mul (hlam k).le]
    congr 1
    field_simp [hp.ne']
  rw [hterm]
  exact sum_rpow_le_rpow_sum (Finset.range n) (fun k _ ↦ Real.rpow_nonneg (hlam k).le (-p)) hα

/-- Nonnegativity `0 ≤ D_n^{(p,q)}(λ)` for `0 < p ≤ q` and `0 < lam k`. -/
theorem spectralFiniteDeficiency_nonneg {lam : ℕ → ℝ} (hlam : ∀ k, 0 < lam k) {p q : ℝ}
    (hp : 0 < p) (hq : p ≤ q) (n : ℕ) :
    0 ≤ spectralFiniteDeficiency lam p q n :=
  sub_nonneg.mpr (spectralPartialSum_rpow_ge hlam hp hq n)

/-- Monotonicity of `n ↦ D_n^{(p,q)}(λ)` for `0 < p ≤ q` and `0 < lam k`. -/
theorem monotone_spectralFiniteDeficiency {lam : ℕ → ℝ} (hlam : ∀ k, 0 < lam k) {p q : ℝ}
    (hp : 0 < p) (hq : p ≤ q) :
    Monotone (spectralFiniteDeficiency lam p q) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  have hα : 1 ≤ q / p := (one_le_div hp).mpr hq
  have hpow : ((lam n) ^ (-p)) ^ (q / p) = (lam n) ^ (-q) := by
    rw [← Real.rpow_mul (hlam n).le]
    congr 1
    field_simp [hp.ne']
  have hadd := rpow_add_ge_add_rpow hα (spectralPartialSum_nonneg hlam p n)
    (Real.rpow_nonneg (hlam n).le (-p))
  have hsucc : spectralPartialSum lam p (n + 1) = spectralPartialSum lam p n + (lam n) ^ (-p) := by
    simp [spectralPartialSum, Finset.sum_range_succ]
  have hsucc_q : spectralPartialSum lam q (n + 1) =
      spectralPartialSum lam q n + (lam n) ^ (-q) := by
    simp [spectralPartialSum, Finset.sum_range_succ]
  rw [← hsucc, hpow] at hadd
  rw [spectralFiniteDeficiency_def, spectralFiniteDeficiency_def, hsucc_q]
  linarith

/-- Convergence `D_n^{(p,q)}(λ) → ζ_L(p)^{q/p} - ζ_L(q)` as `n → ∞`. -/
theorem tendsto_spectralFiniteDeficiency {lam : ℕ → ℝ} (hlam : ∀ k, 0 < lam k) {p q : ℝ}
    (hp : 0 < p) (hq : p ≤ q) (hsum_p : Summable (fun k ↦ (lam k) ^ (-p))) :
    Tendsto (spectralFiniteDeficiency lam p q) atTop
      (𝓝 ((spectralZeta lam p) ^ (q / p) - spectralZeta lam q)) := by
  have hsum_q := summable_spectral_of_le hlam hp hq hsum_p
  have hqp0 : 0 ≤ q / p := div_nonneg (hp.trans_le hq).le hp.le
  have hpow : Tendsto (fun n ↦ (spectralPartialSum lam p n) ^ (q / p)) atTop
      (𝓝 ((spectralZeta lam p) ^ (q / p))) :=
    (tendsto_spectralPartialSum hsum_p).rpow_const (Or.inr hqp0)
  exact hpow.sub (tendsto_spectralPartialSum hsum_q)

/-- Convergence `D_n^{(p,q)}(λ) → D_∞^{(p,q)}(λ)` as `n → ∞`. -/
theorem tendsto_spectralFiniteDeficiency_infDeficiency {lam : ℕ → ℝ} (hlam : ∀ k, 0 < lam k)
    {p q : ℝ} (hp : 0 < p) (hq : p ≤ q) (hsum_p : Summable (fun k ↦ (lam k) ^ (-p))) :
    Tendsto (spectralFiniteDeficiency lam p q) atTop
      (𝓝 (spectralInfDeficiency lam p q)) := by
  have ht := tendsto_spectralFiniteDeficiency hlam hp hq hsum_p
  rw [spectralInfDeficiency_def, ht.limUnder_eq]
  exact ht

/-- **Exact Spectral Deficiency Identity**: for `0 < lam k`, `0 < p ≤ q`, and summable
`∑ (lam k)^{-p}`, `ζ_L(q) = ζ_L(p)^{q/p} - D_∞^{(p,q)}(λ)`. -/
theorem spectral_exact_deficiency_identity {lam : ℕ → ℝ} (hlam : ∀ k, 0 < lam k) {p q : ℝ}
    (hp : 0 < p) (hq : p ≤ q) (hsum_p : Summable (fun k ↦ (lam k) ^ (-p))) :
    spectralZeta lam q = (spectralZeta lam p) ^ (q / p) - spectralInfDeficiency lam p q := by
  rw [spectralInfDeficiency_def, (tendsto_spectralFiniteDeficiency hlam hp hq hsum_p).limUnder_eq]
  ring

private lemma summable_and_tail_le_of_asymp {lam : ℕ → ℝ} (hlam : ∀ k, 0 < lam k)
    {alpha s : ℝ} (halpha : 0 < alpha) (hs : 1 < alpha * s)
    (heq : lam ~[atTop] (fun k : ℕ ↦ ((k + 1 : ℝ)) ^ alpha)) :
    Summable (fun k : ℕ ↦ (lam k) ^ (-s)) ∧
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        spectralTail lam s n ≤ (1 / 2 : ℝ) ^ (-s) * zetaTail (alpha * s) n := by
  have hs_pos : 0 < s := pos_of_mul_pos_right (zero_lt_one.trans hs) halpha.le
  have hlower : ∀ᶠ k : ℕ in atTop, (1 / 2 : ℝ) * ((k + 1 : ℝ)) ^ alpha ≤ lam k := by
    filter_upwards [heq.bound (by norm_num : (0 : ℝ) < 1 / 2)] with k hk
    have hg_pos : 0 < ((k + 1 : ℝ)) ^ alpha := by positivity
    rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hg_pos] at hk
    linarith [(abs_le.mp hk).1]
  obtain ⟨N, hN⟩ := eventually_atTop.mp hlower
  have hpoint : ∀ k : ℕ, N ≤ k →
      (lam k) ^ (-s) ≤ (1 / 2 : ℝ) ^ (-s) * ((k + 1 : ℝ)) ^ (-(alpha * s)) := by
    intro k hk
    have hlow_k := hN k hk
    have hpos_k : 0 < (1 / 2 : ℝ) * ((k + 1 : ℝ)) ^ alpha := by positivity
    calc (lam k) ^ (-s)
        ≤ ((1 / 2 : ℝ) * ((k + 1 : ℝ)) ^ alpha) ^ (-s) :=
          Real.rpow_le_rpow_of_nonpos hpos_k hlow_k (by linarith)
      _ = (1 / 2 : ℝ) ^ (-s) * (((k + 1 : ℝ)) ^ alpha) ^ (-s) :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ = (1 / 2 : ℝ) ^ (-s) * ((k + 1 : ℝ)) ^ (-(alpha * s)) := by
          rw [← Real.rpow_mul (by positivity)]
          congr 2
          ring
  have hsum : Summable (fun k : ℕ ↦ (lam k) ^ (-s)) := by
    have hbase : Summable (fun k : ℕ ↦
        (1 / 2 : ℝ) ^ (-s) * (((k + N : ℕ) + 1 : ℝ)) ^ (-(alpha * s))) := by
      have hs_shift : Summable (fun k : ℕ ↦ (((k + N : ℕ) + 1 : ℝ)) ^ (-(alpha * s))) :=
        (summable_nat_add_one_rpow_neg hs).comp_injective
          (fun (a b : ℕ) (h : a + N = b + N) ↦ by omega)
      exact hs_shift.mul_left _
    rw [← _root_.summable_nat_add_iff N]
    exact hbase.of_nonneg_of_le (fun k ↦ Real.rpow_nonneg (hlam (k + N)).le _)
      (fun k ↦ hpoint (k + N) (Nat.le_add_left N k))
  refine ⟨hsum, N, fun n hn ↦ ?_⟩
  have hsum_tail_lam : Summable (fun m : ℕ ↦ (lam (m + n)) ^ (-s)) :=
    (_root_.summable_nat_add_iff n).mpr hsum
  have hsum_tail_zeta : Summable (fun m : ℕ ↦ ((m + n + 1 : ℝ)) ^ (-(alpha * s))) :=
    ((summable_nat_add_one_rpow_neg hs).comp_injective
      (fun (a b : ℕ) (h : a + n = b + n) ↦ by omega)).congr fun m ↦ by
        simp only [Function.comp_apply, Nat.cast_add]
  rw [spectralTail_eq_tsum hsum n, zetaTail_eq_tsum hs n, ← tsum_mul_left]
  refine hsum_tail_lam.tsum_le_tsum (fun m ↦ ?_) (hsum_tail_zeta.mul_left _)
  convert hpoint (m + n) (hn.trans (Nat.le_add_left n m)) using 2
  push_cast
  ring

/-- Spectral tail asymptotic bound `t_n^{(s)}(λ) = O(n^{-(α s - 1)})` when `0 < lam k`,
`0 < α`, `1 < α s`, and `lam k ~ (k + 1)^α`. -/
theorem spectralTail_isBigO {lam : ℕ → ℝ} (hlam : ∀ k, 0 < lam k) {alpha s : ℝ}
    (halpha : 0 < alpha) (hs : 1 < alpha * s)
    (heq : lam ~[atTop] (fun k : ℕ ↦ ((k + 1 : ℝ)) ^ alpha)) :
    (spectralTail lam s) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(alpha * s - 1))) := by
  obtain ⟨hsum, N, hN⟩ := summable_and_tail_le_of_asymp hlam halpha hs heq
  have hbig : (spectralTail lam s) =O[atTop] (zetaTail (alpha * s)) := by
    refine IsBigO.of_bound ((1 / 2 : ℝ) ^ (-s)) ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (spectralTail_nonneg hlam hsum n),
      abs_of_pos (zetaTail_pos hs n)]
    exact hN n hn
  exact hbig.trans (zetaTail_isBigO hs)

/-- **Spectral Estimator Convergence Law**: if `0 < lam k`, `0 < α`, `1 < α p`, `p < q`, and
`lam k ~ (k + 1)^α`, then `B_n^{(p,q)}(λ) - ζ_L(q) = O(n^{-min(2(α p - 1), α q - 1)})`. -/
theorem spectralCorrectedEstimator_isBigO {lam : ℕ → ℝ} (hlam : ∀ k, 0 < lam k)
    {alpha p q : ℝ} (halpha : 0 < alpha) (hp : 1 < alpha * p) (hq : p < q)
    (heq : lam ~[atTop] (fun k : ℕ ↦ ((k + 1 : ℝ)) ^ alpha)) :
    (fun n : ℕ ↦ spectralCorrectedEstimator lam p q n - spectralZeta lam q) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-min (2 * (alpha * p - 1)) (alpha * q - 1))) := by
  have hp_pos : 0 < p := pos_of_mul_pos_right (zero_lt_one.trans hp) halpha.le
  have hq_alpha : 1 < alpha * q := hp.trans (mul_lt_mul_of_pos_left hq halpha)
  have hsum_p := (summable_and_tail_le_of_asymp hlam halpha hp heq).1
  have hc_pos : 0 < spectralZeta lam p := spectralZeta_pos hlam hsum_p
  have htay := (rpow_sub_taylor (a := q / p) hc_pos (tendsto_spectralTail hsum_p)).neg_left
  have hexp : (fun n : ℕ ↦ spectralCorrectedEstimator lam p q n - spectralZeta lam q -
      (-(q * (q - p) / (2 * p ^ 2)) * (spectralZeta lam p) ^ (q / p - 2) *
        (spectralTail lam p n) ^ 2 - spectralTail lam q n)) =O[atTop]
      (fun n : ℕ ↦ (spectralTail lam p n) ^ 3) := by
    refine htay.congr' ?_ EventuallyEq.rfl
    filter_upwards with n
    have hS : spectralPartialSum lam p n = spectralZeta lam p - spectralTail lam p n := by
      rw [spectralTail_def]
      ring
    have hcoeff : (q / p) * (q / p - 1) / 2 = q * (q - p) / (2 * p ^ 2) := by
      field_simp [hp_pos.ne']
    rw [spectralCorrectedEstimator_def, spectralFiniteDeficiency_def, spectralTail_def lam q n,
      hS, hcoeff]
    ring
  set r : ℝ := min (2 * (alpha * p - 1)) (alpha * q - 1)
  have hr_p : r ≤ 2 * (alpha * p - 1) := min_le_left _ _
  have hr_q : r ≤ alpha * q - 1 := min_le_right _ _
  have htail_p := spectralTail_isBigO hlam halpha hp heq
  have htail_q := spectralTail_isBigO hlam halpha hq_alpha heq
  have h_quad_n : (fun n : ℕ ↦ (spectralTail lam p n) ^ 2) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-r)) := by
    have h2 : (fun n : ℕ ↦ (spectralTail lam p n) ^ 2) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (-(2 * (alpha * p - 1)))) := by
      refine (htail_p.pow 2).congr' EventuallyEq.rfl ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [← Real.rpow_natCast ((n : ℝ) ^ (-(alpha * p - 1))) 2, ← Real.rpow_mul hn_pos.le]
      congr 1; push_cast; ring
    refine h2.trans (IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity),
      one_mul]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have h_cube_n : (fun n : ℕ ↦ (spectralTail lam p n) ^ 3) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-r)) := by
    have h3 : (fun n : ℕ ↦ (spectralTail lam p n) ^ 3) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (-(3 * (alpha * p - 1)))) := by
      refine (htail_p.pow 3).congr' EventuallyEq.rfl ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [← Real.rpow_natCast ((n : ℝ) ^ (-(alpha * p - 1))) 3, ← Real.rpow_mul hn_pos.le]
      congr 1; push_cast; ring
    refine h3.trans (IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity),
      one_mul]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have h_target_n : (spectralTail lam q) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-r)) := by
    refine htail_q.trans (IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity),
      one_mul]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hrem := hexp.trans h_cube_n
  have hlead : (fun n : ℕ ↦ -(q * (q - p) / (2 * p ^ 2)) *
      (spectralZeta lam p) ^ (q / p - 2) * (spectralTail lam p n) ^ 2 - spectralTail lam q n)
      =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-r)) :=
    (h_quad_n.const_mul_left _).sub h_target_n
  simpa using hrem.add hlead

/-- Spectral balancing threshold identity `2(α p_* - 1) = α q - 1` and characterization of the
optimal spectral region `min(2(α p - 1), α q - 1) = α q - 1 ↔ p_* ≤ p` for `0 < α`. -/
theorem spectral_balancing_threshold_eq {alpha p q : ℝ} (halpha : 0 < alpha) :
    2 * (alpha * spectralBalancingExponent alpha q - 1) = alpha * q - 1 ∧
      (min (2 * (alpha * p - 1)) (alpha * q - 1) = alpha * q - 1 ↔
        spectralBalancingExponent alpha q ≤ p) := by
  rw [spectralBalancingExponent_def]
  have hbal : 2 * (alpha * ((alpha * q + 1) / (2 * alpha)) - 1) = alpha * q - 1 := by
    field_simp [halpha.ne']
    ring
  refine ⟨hbal, ?_⟩
  constructor
  · intro hmin
    have hle : alpha * q - 1 ≤ 2 * (alpha * p - 1) := min_eq_right_iff.mp hmin
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · intro hp
    rw [div_le_iff₀ (by positivity)] at hp
    exact min_eq_right (by nlinarith)

/-- **Spectral Extension Conditions**: if `0 < lam k` and `lam k ~ (k + 1)^α` with `0 < α`,
`p < q`, `1 < p α / 2`, and `1 < q α / 2`, then `∑ λ_k^{-p/2}`, `∑ λ_k^{-q/2}`, `∑ λ_k^{-p}`,
and `∑ λ_k^{-q}` all converge, the exact spectral deficiency identity
`ζ_L(q) = ζ_L(p)^{q/p} - D_∞^{(p,q)}(λ)` holds, and the corrected spectral estimator achieves
`B_n^{(p,q)}(λ) - ζ_L(q) = O(n^{-min(2(α p - 1), α q - 1)})`. -/
theorem spectral_extension_conditions {lam : ℕ → ℝ} (hlam : ∀ k, 0 < lam k)
    {alpha p q : ℝ} (halpha : 0 < alpha) (hq : p < q)
    (heq : lam ~[atTop] (fun k : ℕ ↦ ((k + 1 : ℝ)) ^ alpha))
    (hp2 : 1 < p * alpha / 2) (hq2 : 1 < q * alpha / 2) :
    Summable (fun k : ℕ ↦ (lam k) ^ (-(p / 2))) ∧
      Summable (fun k : ℕ ↦ (lam k) ^ (-(q / 2))) ∧
      Summable (fun k : ℕ ↦ (lam k) ^ (-p)) ∧
      Summable (fun k : ℕ ↦ (lam k) ^ (-q)) ∧
      spectralZeta lam q = (spectralZeta lam p) ^ (q / p) - spectralInfDeficiency lam p q ∧
      (fun n : ℕ ↦ spectralCorrectedEstimator lam p q n - spectralZeta lam q) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (-min (2 * (alpha * p - 1)) (alpha * q - 1))) := by
  have hp_pos : 0 < p := pos_of_mul_pos_left (by linarith : 0 < p * alpha) halpha.le
  have hp_half : Summable (fun k : ℕ ↦ (lam k) ^ (-(p / 2))) :=
    (summable_and_tail_le_of_asymp hlam halpha (by linarith : 1 < alpha * (p / 2)) heq).1
  have hq_half : Summable (fun k : ℕ ↦ (lam k) ^ (-(q / 2))) :=
    (summable_and_tail_le_of_asymp hlam halpha (by linarith : 1 < alpha * (q / 2)) heq).1
  have hsum_p : Summable (fun k : ℕ ↦ (lam k) ^ (-p)) :=
    summable_spectral_of_le hlam (half_pos hp_pos) (by linarith) hp_half
  have hsum_q : Summable (fun k : ℕ ↦ (lam k) ^ (-q)) :=
    summable_spectral_of_le hlam hp_pos hq.le hsum_p
  exact ⟨hp_half, hq_half, hsum_p, hsum_q,
    spectral_exact_deficiency_identity hlam hp_pos hq.le hsum_p,
    spectralCorrectedEstimator_isBigO hlam halpha (by linarith : 1 < alpha * p) hq heq⟩

/-- Polynomial spectrum specialization `λ_k = (k + 1)^α` (`0 < p ≤ q`, `1 < p α`):
the exact spectral deficiency identity holds. -/
theorem poly_spectrum_exact_identity {alpha p q : ℝ} (hp : 0 < p) (hq : p ≤ q)
    (hpa : 1 < p * alpha) :
    spectralZeta (fun k : ℕ ↦ ((k + 1 : ℝ)) ^ alpha) q =
      (spectralZeta (fun k : ℕ ↦ ((k + 1 : ℝ)) ^ alpha) p) ^ (q / p) -
        spectralInfDeficiency (fun k : ℕ ↦ ((k + 1 : ℝ)) ^ alpha) p q := by
  have hsum_p : Summable (fun k : ℕ ↦ (((k + 1 : ℝ)) ^ alpha) ^ (-p)) := by
    refine (summable_nat_add_one_rpow_neg hpa).congr fun k ↦ ?_
    rw [← Real.rpow_mul (by positivity)]
    congr 1
    ring
  exact spectral_exact_deficiency_identity (fun _ ↦ by positivity) hp hq hsum_p

/-- Polynomial spectrum rate specialization `λ_k = (k + 1)^α` (`0 < α`, `1 < α p`, `p < q`):
`B_n^{(p,q)}(λ) - ζ_L(q) = O(n^{-min(2(α p - 1), α q - 1)})`. -/
theorem poly_spectrum_rate {alpha p q : ℝ} (halpha : 0 < alpha) (hp : 1 < alpha * p)
    (hq : p < q) :
    (fun n : ℕ ↦ spectralCorrectedEstimator (fun k : ℕ ↦ ((k + 1 : ℝ)) ^ alpha) p q n -
        spectralZeta (fun k : ℕ ↦ ((k + 1 : ℝ)) ^ alpha) q) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-min (2 * (alpha * p - 1)) (alpha * q - 1))) :=
  spectralCorrectedEstimator_isBigO (fun _ ↦ by positivity) halpha hp hq IsEquivalent.refl

end Papers.arxiv_2604_16530
