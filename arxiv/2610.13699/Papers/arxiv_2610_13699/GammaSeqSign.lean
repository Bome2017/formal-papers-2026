module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen-Hang Yang, Jing-Feng Tian, "The second
   type of power mean bounds for the hypergeometric mean", arXiv:2610.13699,
   https://arxiv.org/abs/2610.13699. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13699.Defs

/-!
# Sign Patterns and Cutoff Structure of the Quadratic Sequence $\gamma_n(p)$

This module establishes the finite-difference calculus, discrete Taylor expansion, monotone sign
preservation, single-sign-change cutoff theorems, boundary counterexample, and first-order
endpoint factorization for the quadratic residual sequence $\gamma_n(p)$ (`coeffGamma`), proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_13699.coeffGamma_diff`, `Papers.arxiv_2610_13699.coeffGamma_diff_one`,
  `Papers.arxiv_2610_13699.coeffGamma_second_diff`,
  `Papers.arxiv_2610_13699.coeffGamma_diff_eq_deltaGammaOne`,
  `Papers.arxiv_2610_13699.coeffGamma_eq_taylor_one`: forward differences and exact discrete
  Taylor polynomial expansion of $\gamma_n(p)$ around $n = 1$.
* `Papers.arxiv_2610_13699.coeffGamma_nonneg_of_signs`,
  `Papers.arxiv_2610_13699.coeffGamma_pos_of_signs`,
  `Papers.arxiv_2610_13699.coeffGamma_nonpos_of_signs`,
  `Papers.arxiv_2610_13699.coeffGamma_neg_of_signs`: nonnegativity, nonpositivity, and strict
  sign preservation of $\gamma_n(p)$ when $\delta(p)$, $\Delta\gamma_1(p)$, and $\gamma_1(p)$
  share a common sign.
* `Papers.arxiv_2610_13699.exists_cutoff_coeffGamma_nonpos_pos`,
  `Papers.arxiv_2610_13699.exists_cutoff_coeffGamma_nonneg_neg`,
  `Papers.arxiv_2610_13699.exists_cutoff_coeffGamma_nonpos_pos_of_mem_Ioo`,
  `Papers.arxiv_2610_13699.exists_cutoff_coeffGamma_nonneg_neg_of_mem_Ioo`: sharp single-cutoff
  sign-change theorems separating $\gamma_n(p) \le 0$ for $1 \le n \le n_1$ from $\gamma_n(p) > 0$
  for $n \ge n_1 + 1$ (and dual $\ge 0$ / $< 0$).
* `Papers.arxiv_2610_13699.exists_cutoff_coeffGamma_neg_pos_of_gammaOne_neg`,
  `Papers.arxiv_2610_13699.exists_cutoff_coeffGamma_pos_neg_of_gammaOne_pos`: strict-prefix
  cutoff theorems under $\gamma_1(p) < 0$ (resp. $\gamma_1(p) > 0$).
* `Papers.arxiv_2610_13699.counterexample_lemma6_part2_boundary`: explicit rational parameter
  tuple $(a, b, c, p) = (1/4, 2/7, 4/5, 3/4)$ satisfying all standing and local assumptions of
  the $\gamma_1(p) \le 0$ branch while $\gamma_1(p) = \gamma_2(p) = 0$ precludes a strict prefix
  $\gamma_n(p) < 0$ on $1 \le n \le n_1 - 1$ paired with $\gamma_n(p) > 0$ on $n \ge n_1 + 1$.
* `Papers.arxiv_2610_13699.coeffGamma_hypergeomFirstOrder`,
  `Papers.arxiv_2610_13699.exists_cutoff_sub_one_mul_add_nonpos_pos`,
  `Papers.arxiv_2610_13699.exists_cutoff_sub_one_mul_add_nonneg_neg`,
  `Papers.arxiv_2610_13699.coeffGamma_hypergeomFirstOrder_nonneg`,
  `Papers.arxiv_2610_13699.coeffGamma_hypergeomFirstOrder_nonpos`,
  `Papers.arxiv_2610_13699.exists_cutoff_coeffGamma_hypergeomFirstOrder_nonpos_pos`,
  `Papers.arxiv_2610_13699.exists_cutoff_coeffGamma_hypergeomFirstOrder_nonneg_neg`: exact
  factorization and sign/cutoff rules at the first-order power-mean parameter
  $p_0 = (a + c) / (1 + c)$.

## Source correspondence

* Main source file `The_second_type_of_power_mean_bounds_for_the_hypergeometric_mean.tex`
  in `arXiv:2610.13699`:
  - Section 3.3 ("The signs of $\gamma_n(p)$"), `\label{L-sgngn-p}` and proof equations
    (lines 1070–1140), together with invocations in Sections 4 and 5 (lines 1358–1378,
    1574–1594).
  - Specialization $\gamma_n(p_0)$ at $p_0 = (a + c) / (1 + c)$ used for `\label{T-YT}`
    (lines 203–220).

## Formalization Notes

* In `\label{L-sgngn-p}` part (ii) (`arXiv:2610.13699`, lines 1084–1090), the hypothesis allows
  $\delta(p) > 0$ and $\gamma_1(p) \le 0$ (or dually $\delta(p) < 0$ and $\gamma_1(p) \ge 0$)
  while asserting strict inequality $\gamma_n(p) < 0$ for $1 \le n \le n_1 - 1$ and
  $\gamma_n(p) > 0$ for $n \ge n_1 + 1$; the proof (line 1115) assumes strict $\gamma_1(p) < 0$.
  At $(a, b, c, p) = (1/4, 2/7, 4/5, 3/4)$, one has $a < 1$, $0 < b$, $\max(b, b - a) < c$,
  $p \in (0, 1)$, $\delta(p) = 1/70 > 0$, and $\gamma_1(p) = \gamma_2(p) = 0$, so no integer
  $n_1 \ge 1$ satisfies the strict-prefix conclusion (`counterexample_lemma6_part2_boundary`).
  Replacing strict $< 0$ on $1 \le n \le n_1 - 1$ by $\gamma_n(p) \le 0$ for $1 \le n \le n_1$
  (matching how `\label{L-sgngn-p}`(ii) is invoked on lines 1360 and 1375) holds without
  restriction (`exists_cutoff_coeffGamma_nonpos_pos`), and the strict-prefix statement holds under
  $\gamma_1(p) < 0$ (`exists_cutoff_coeffGamma_neg_pos_of_gammaOne_neg`).
-/

public section

namespace Papers.arxiv_2610_13699

open Real Set

/-! ### 1. Finite Differences and Discrete Taylor Formula for $\gamma_n(p)$ -/

/-- Forward difference identity
$\gamma_{n + 1}(p) - \gamma_n(p) = 2 n p \delta(p) - (c + 1) p^2 + 2(c + a - b + ab)p - a(a + c)$.
-/
theorem coeffGamma_diff (a b c p : ℝ) (n : ℕ) :
    coeffGamma a b c p (n + 1) - coeffGamma a b c p n =
      2 * (n : ℝ) * p * deltaParam a b c p - (c + 1) * p ^ 2 +
        2 * (c + a - b + a * b) * p - a * (a + c) := by
  simp only [coeffGamma_apply, deltaParam_apply, Nat.cast_add, Nat.cast_one]
  ring

/-- Initial forward difference $\gamma_2(p) - \gamma_1(p) = \Delta\gamma_1(p)$. -/
theorem coeffGamma_diff_one (a b c p : ℝ) :
    coeffGamma a b c p 2 - coeffGamma a b c p 1 = deltaGammaOne a b c p := by
  simp only [coeffGamma_apply, deltaGammaOne_apply, Nat.cast_ofNat, Nat.cast_one]
  ring

/-- Constant second forward difference
$(\gamma_{n + 2}(p) - \gamma_{n + 1}(p)) - (\gamma_{n + 1}(p) - \gamma_n(p)) = 2 p \delta(p)$. -/
theorem coeffGamma_second_diff (a b c p : ℝ) (n : ℕ) :
    (coeffGamma a b c p (n + 2) - coeffGamma a b c p (n + 1)) -
      (coeffGamma a b c p (n + 1) - coeffGamma a b c p n) =
        2 * p * deltaParam a b c p := by
  simp only [coeffGamma_apply, deltaParam_apply, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  ring

/-- Forward difference expressed around $n = 1$:
$\gamma_{n + 1}(p) - \gamma_n(p) = \Delta\gamma_1(p) + 2(n - 1) p \delta(p)$. -/
theorem coeffGamma_diff_eq_deltaGammaOne (a b c p : ℝ) (n : ℕ) :
    coeffGamma a b c p (n + 1) - coeffGamma a b c p n =
      deltaGammaOne a b c p + 2 * ((n : ℝ) - 1) * p * deltaParam a b c p := by
  simp only [coeffGamma_apply, deltaGammaOne_apply, deltaParam_apply, Nat.cast_add, Nat.cast_one]
  ring

/-- Exact discrete Taylor expansion around $n = 1$:
$\gamma_n(p) = \gamma_1(p) + (n - 1)\Delta\gamma_1(p) + (n - 1)(n - 2) p \delta(p)$ for every
$n \in \mathbb{N}$. -/
theorem coeffGamma_eq_taylor_one (a b c p : ℝ) (n : ℕ) :
    coeffGamma a b c p n =
      gammaOne a b c p + ((n : ℝ) - 1) * deltaGammaOne a b c p +
        ((n : ℝ) - 1) * ((n : ℝ) - 2) * p * deltaParam a b c p := by
  simp only [coeffGamma_apply, gammaOne_apply, deltaGammaOne_apply, deltaParam_apply]
  ring

/-! ### 2. Monotone Sign Preservation of $\gamma_n(p)$ -/

private lemma sub_one_nonneg_of_one_le {n : ℕ} (hn : 1 ≤ n) : 0 ≤ (n : ℝ) - 1 := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

private lemma mul_sub_one_sub_two_nonneg_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · norm_num
  · have hn2' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    exact mul_nonneg (by linarith) (by linarith)

private lemma sub_one_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : 0 < (n : ℝ) - 1 := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

private lemma mul_sub_one_sub_two_pos_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    0 < ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
  have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact mul_pos (by linarith) (by linarith)

/-- If $p \ge 0$, $\delta(p) \ge 0$, $\Delta\gamma_1(p) \ge 0$, and $\gamma_1(p) \ge 0$, then
$\gamma_n(p) \ge 0$ for every $n \ge 1$. -/
theorem coeffGamma_nonneg_of_signs {a b c p : ℝ} (hp : 0 ≤ p)
    (hd : 0 ≤ deltaParam a b c p) (hdg : 0 ≤ deltaGammaOne a b c p)
    (hg1 : 0 ≤ gammaOne a b c p) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ coeffGamma a b c p n := by
  rw [coeffGamma_eq_taylor_one]
  have h1 : 0 ≤ ((n : ℝ) - 1) * deltaGammaOne a b c p :=
    mul_nonneg (sub_one_nonneg_of_one_le hn) hdg
  have h2 : 0 ≤ ((n : ℝ) - 1) * ((n : ℝ) - 2) * p * deltaParam a b c p :=
    mul_nonneg (mul_nonneg (mul_sub_one_sub_two_nonneg_of_one_le hn) hp) hd
  linarith

/-- Strict positivity of $\gamma_n(p)$ when $p > 0$, $\delta(p) \ge 0$, $\Delta\gamma_1(p) \ge 0$,
and $\gamma_1(p) \ge 0$, provided either $\gamma_1(p) > 0$ and $n \ge 1$, or
$\Delta\gamma_1(p) > 0$ and $n \ge 2$, or $\delta(p) > 0$ and $n \ge 3$. -/
theorem coeffGamma_pos_of_signs {a b c p : ℝ} (hp : 0 < p)
    (hd : 0 ≤ deltaParam a b c p) (hdg : 0 ≤ deltaGammaOne a b c p)
    (hg1 : 0 ≤ gammaOne a b c p) {n : ℕ}
    (hstrict : (0 < gammaOne a b c p ∧ 1 ≤ n) ∨
      (0 < deltaGammaOne a b c p ∧ 2 ≤ n) ∨
      (0 < deltaParam a b c p ∧ 3 ≤ n)) :
    0 < coeffGamma a b c p n := by
  rw [coeffGamma_eq_taylor_one]
  rcases hstrict with ⟨hg1_pos, hn⟩ | ⟨hdg_pos, hn⟩ | ⟨hd_pos, hn⟩
  · have h1 : 0 ≤ ((n : ℝ) - 1) * deltaGammaOne a b c p :=
      mul_nonneg (sub_one_nonneg_of_one_le hn) hdg
    have h2 : 0 ≤ ((n : ℝ) - 1) * ((n : ℝ) - 2) * p * deltaParam a b c p :=
      mul_nonneg (mul_nonneg (mul_sub_one_sub_two_nonneg_of_one_le hn) hp.le) hd
    linarith
  · have h1 : 0 < ((n : ℝ) - 1) * deltaGammaOne a b c p :=
      mul_pos (sub_one_pos_of_two_le hn) hdg_pos
    have h2 : 0 ≤ ((n : ℝ) - 1) * ((n : ℝ) - 2) * p * deltaParam a b c p :=
      mul_nonneg (mul_nonneg (mul_sub_one_sub_two_nonneg_of_one_le (by omega)) hp.le) hd
    linarith
  · have h1 : 0 ≤ ((n : ℝ) - 1) * deltaGammaOne a b c p :=
      mul_nonneg (sub_one_nonneg_of_one_le (by omega)) hdg
    have h2 : 0 < ((n : ℝ) - 1) * ((n : ℝ) - 2) * p * deltaParam a b c p :=
      mul_pos (mul_pos (mul_sub_one_sub_two_pos_of_three_le hn) hp) hd_pos
    linarith

/-- If $p \ge 0$, $\delta(p) \le 0$, $\Delta\gamma_1(p) \le 0$, and $\gamma_1(p) \le 0$, then
$\gamma_n(p) \le 0$ for every $n \ge 1$. -/
theorem coeffGamma_nonpos_of_signs {a b c p : ℝ} (hp : 0 ≤ p)
    (hd : deltaParam a b c p ≤ 0) (hdg : deltaGammaOne a b c p ≤ 0)
    (hg1 : gammaOne a b c p ≤ 0) {n : ℕ} (hn : 1 ≤ n) :
    coeffGamma a b c p n ≤ 0 := by
  rw [coeffGamma_eq_taylor_one]
  have h1 : ((n : ℝ) - 1) * deltaGammaOne a b c p ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_one_nonneg_of_one_le hn) hdg
  have h2 : ((n : ℝ) - 1) * ((n : ℝ) - 2) * p * deltaParam a b c p ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_sub_one_sub_two_nonneg_of_one_le hn) hp) hd
  linarith

/-- Strict negativity of $\gamma_n(p)$ when $p > 0$, $\delta(p) \le 0$, $\Delta\gamma_1(p) \le 0$,
and $\gamma_1(p) \le 0$, provided either $\gamma_1(p) < 0$ and $n \ge 1$, or
$\Delta\gamma_1(p) < 0$ and $n \ge 2$, or $\delta(p) < 0$ and $n \ge 3$. -/
theorem coeffGamma_neg_of_signs {a b c p : ℝ} (hp : 0 < p)
    (hd : deltaParam a b c p ≤ 0) (hdg : deltaGammaOne a b c p ≤ 0)
    (hg1 : gammaOne a b c p ≤ 0) {n : ℕ}
    (hstrict : (gammaOne a b c p < 0 ∧ 1 ≤ n) ∨
      (deltaGammaOne a b c p < 0 ∧ 2 ≤ n) ∨
      (deltaParam a b c p < 0 ∧ 3 ≤ n)) :
    coeffGamma a b c p n < 0 := by
  rw [coeffGamma_eq_taylor_one]
  rcases hstrict with ⟨hg1_neg, hn⟩ | ⟨hdg_neg, hn⟩ | ⟨hd_neg, hn⟩
  · have h1 : ((n : ℝ) - 1) * deltaGammaOne a b c p ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_one_nonneg_of_one_le hn) hdg
    have h2 : ((n : ℝ) - 1) * ((n : ℝ) - 2) * p * deltaParam a b c p ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (mul_sub_one_sub_two_nonneg_of_one_le hn) hp.le) hd
    linarith
  · have h1 : ((n : ℝ) - 1) * deltaGammaOne a b c p < 0 :=
      mul_neg_of_pos_of_neg (sub_one_pos_of_two_le hn) hdg_neg
    have h2 : ((n : ℝ) - 1) * ((n : ℝ) - 2) * p * deltaParam a b c p ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (mul_sub_one_sub_two_nonneg_of_one_le (by omega)) hp.le) hd
    linarith
  · have h1 : ((n : ℝ) - 1) * deltaGammaOne a b c p ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_one_nonneg_of_one_le (by omega)) hdg
    have h2 : ((n : ℝ) - 1) * ((n : ℝ) - 2) * p * deltaParam a b c p < 0 :=
      mul_neg_of_pos_of_neg
        (mul_pos (mul_sub_one_sub_two_pos_of_three_le hn) hp) hd_neg
    linarith

/-! ### 3. Single-Cutoff Sign Changes and Boundary Counterexample -/

private lemma exists_cutoff_of_quad_decomp {g0 g1 d : ℝ} (hg0 : g0 ≤ 0) (hd : 0 ≤ d)
    (hgrow : 0 < d ∨ (d = 0 ∧ 0 < g1)) :
    let g := fun n : ℕ ↦ g0 + ((n : ℝ) - 1) * g1 + ((n : ℝ) - 1) * ((n : ℝ) - 2) * d
    ∃ n₁ : ℕ, 1 ≤ n₁ ∧
      (∀ n, 1 ≤ n → n ≤ n₁ → g n ≤ 0) ∧
      (∀ n, n₁ + 1 ≤ n → 0 < g n) ∧
      (g0 < 0 → ∀ n, 1 ≤ n → n ≤ n₁ - 1 → g n < 0) := by
  classical
  set g : ℕ → ℝ := fun n ↦ g0 + ((n : ℝ) - 1) * g1 + ((n : ℝ) - 1) * ((n : ℝ) - 2) * d
  have hex : ∃ k : ℕ, 1 ≤ k ∧ 0 < g k := by
    rcases hgrow with hd_pos | ⟨rfl, hg1_pos⟩
    · obtain ⟨N, hN⟩ := exists_nat_gt (max 3 (2 + (-g1 - g0 + 1) / d))
      have hN3 : (3 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
      have hN_ge : 1 ≤ N := by
        have : 3 < N := by exact_mod_cast hN3
        omega
      have hdiv : (-g1 - g0 + 1) / d < (N : ℝ) - 2 := by
        linarith [lt_of_le_of_lt (le_max_right 3 (2 + (-g1 - g0 + 1) / d)) hN]
      have hmul : -g1 - g0 + 1 < ((N : ℝ) - 2) * d := (div_lt_iff₀ hd_pos).mp hdiv
      refine ⟨N, hN_ge, ?_⟩
      dsimp only [g]
      nlinarith
    · obtain ⟨N, hN⟩ := exists_nat_gt (max 2 (1 + (-g0 + 1) / g1))
      have hN2 : (2 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
      have hN_ge : 1 ≤ N := by
        have : 2 < N := by exact_mod_cast hN2
        omega
      have hdiv : (-g0 + 1) / g1 < (N : ℝ) - 1 := by
        linarith [lt_of_le_of_lt (le_max_right 2 (1 + (-g0 + 1) / g1)) hN]
      have hmul : -g0 + 1 < ((N : ℝ) - 1) * g1 := (div_lt_iff₀ hg1_pos).mp hdiv
      refine ⟨N, hN_ge, ?_⟩
      dsimp only [g]
      linarith
  obtain ⟨hm_ge, hm_pos⟩ := Nat.find_spec hex
  set m := Nat.find hex
  have hm2 : 2 ≤ m := by
    by_contra hm_lt
    have hm1 : m = 1 := by omega
    rw [hm1] at hm_pos
    dsimp only [g] at hm_pos
    norm_num at hm_pos
    linarith
  refine ⟨m - 1, by omega, ?_, ?_, ?_⟩
  · intro n hn_ge hn_le
    have hmin := Nat.find_min hex (show n < m by omega)
    exact not_lt.mp fun hpos ↦ hmin ⟨hn_ge, hpos⟩
  · have hm_eq : m - 1 + 1 = m := by omega
    have hprev_nonpos : g (m - 1) ≤ 0 := by
      have hmin := Nat.find_min hex (show m - 1 < m by omega)
      exact not_lt.mp fun hpos ↦ hmin ⟨by omega, hpos⟩
    intro n hn
    rw [hm_eq] at hn
    have hid : g n = g m + ((n : ℝ) - (m : ℝ)) * (g m - g (m - 1)) +
        ((n : ℝ) - ((m - 1 : ℕ) : ℝ)) * ((n : ℝ) - (m : ℝ)) * d := by
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      dsimp only [g]
      rw [hcast]
      ring
    have hsub_m : 0 ≤ (n : ℝ) - (m : ℝ) := by
      have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hsub_m1 : 0 ≤ (n : ℝ) - ((m - 1 : ℕ) : ℝ) := by
      have : ((m - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show m - 1 ≤ n by omega)
      linarith
    have hterm1 : 0 ≤ ((n : ℝ) - (m : ℝ)) * (g m - g (m - 1)) :=
      mul_nonneg hsub_m (by linarith)
    have hterm2 : 0 ≤ ((n : ℝ) - ((m - 1 : ℕ) : ℝ)) * ((n : ℝ) - (m : ℝ)) * d :=
      mul_nonneg (mul_nonneg hsub_m1 hsub_m) hd
    linarith
  · intro hg0_lt n hn_ge hn_le
    set n₁ := m - 1
    have hgn₁ : g n₁ ≤ 0 := by
      have hmin := Nat.find_min hex (show n₁ < m by omega)
      exact not_lt.mp fun hpos ↦ hmin ⟨by omega, hpos⟩
    have hn₁_ge2 : 2 ≤ n₁ := by omega
    have hn_lt_n₁ : n < n₁ := by omega
    have hsec : ((n₁ : ℝ) - 1) * g n =
        ((n₁ : ℝ) - (n : ℝ)) * g0 + ((n : ℝ) - 1) * g n₁ -
          ((n : ℝ) - 1) * ((n₁ : ℝ) - 1) * ((n₁ : ℝ) - (n : ℝ)) * d := by
      dsimp only [g]
      ring
    have hn₁_sub1 : 0 < (n₁ : ℝ) - 1 := sub_one_pos_of_two_le hn₁_ge2
    have hn₁_sub_n : 0 < (n₁ : ℝ) - (n : ℝ) := by
      have : (n : ℝ) < (n₁ : ℝ) := by exact_mod_cast hn_lt_n₁
      linarith
    have hn_sub1 : 0 ≤ (n : ℝ) - 1 := sub_one_nonneg_of_one_le hn_ge
    have ht1 : ((n₁ : ℝ) - (n : ℝ)) * g0 < 0 := mul_neg_of_pos_of_neg hn₁_sub_n hg0_lt
    have ht2 : ((n : ℝ) - 1) * g n₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn_sub1 hgn₁
    have ht3 : 0 ≤ ((n : ℝ) - 1) * ((n₁ : ℝ) - 1) * ((n₁ : ℝ) - (n : ℝ)) * d :=
      mul_nonneg (mul_nonneg (mul_nonneg hn_sub1 hn₁_sub1.le) hn₁_sub_n.le) hd
    have hmul_neg : ((n₁ : ℝ) - 1) * g n < 0 := by linarith
    nlinarith

/-- Sharp single-cutoff sign change from nonpositive to strictly positive: for $p > 0$, if either
$\delta(p) > 0$ and $\gamma_1(p) \le 0$, or $\delta(p) = 0$, $\Delta\gamma_1(p) > 0$, and
$\gamma_1(p) < 0$, then there exists $n_1 \ge 1$ such that $\gamma_n(p) \le 0$ for all
$1 \le n \le n_1$ and $\gamma_n(p) > 0$ for all $n \ge n_1 + 1$. -/
theorem exists_cutoff_coeffGamma_nonpos_pos {a b c p : ℝ} (hp : 0 < p)
    (h : (0 < deltaParam a b c p ∧ gammaOne a b c p ≤ 0) ∨
      (deltaParam a b c p = 0 ∧ 0 < deltaGammaOne a b c p ∧ gammaOne a b c p < 0)) :
    ∃ n₁ : ℕ, 1 ≤ n₁ ∧
      (∀ n, 1 ≤ n → n ≤ n₁ → coeffGamma a b c p n ≤ 0) ∧
      (∀ n, n₁ + 1 ≤ n → 0 < coeffGamma a b c p n) := by
  have hsetup : gammaOne a b c p ≤ 0 ∧ 0 ≤ p * deltaParam a b c p ∧
      (0 < p * deltaParam a b c p ∨
        (p * deltaParam a b c p = 0 ∧ 0 < deltaGammaOne a b c p)) := by
    rcases h with ⟨hd, hg1⟩ | ⟨hd0, hdg, hg1⟩
    · exact ⟨hg1, (mul_pos hp hd).le, Or.inl (mul_pos hp hd)⟩
    · rw [hd0, mul_zero]
      exact ⟨hg1.le, le_rfl, Or.inr ⟨rfl, hdg⟩⟩
  obtain ⟨n₁, hn₁, hle, hgt, -⟩ :=
    exists_cutoff_of_quad_decomp hsetup.1 hsetup.2.1 hsetup.2.2
  refine ⟨n₁, hn₁, fun n h1 h2 ↦ ?_, fun n h1 ↦ ?_⟩
  · rw [coeffGamma_eq_taylor_one]
    simpa [mul_assoc] using hle n h1 h2
  · rw [coeffGamma_eq_taylor_one]
    simpa [mul_assoc] using hgt n h1

/-- Sharp single-cutoff sign change from nonnegative to strictly negative: for $p > 0$, if either
$\delta(p) < 0$ and $\gamma_1(p) \ge 0$, or $\delta(p) = 0$, $\Delta\gamma_1(p) < 0$, and
$\gamma_1(p) > 0$, then there exists $n_1 \ge 1$ such that $\gamma_n(p) \ge 0$ for all
$1 \le n \le n_1$ and $\gamma_n(p) < 0$ for all $n \ge n_1 + 1$. -/
theorem exists_cutoff_coeffGamma_nonneg_neg {a b c p : ℝ} (hp : 0 < p)
    (h : (deltaParam a b c p < 0 ∧ 0 ≤ gammaOne a b c p) ∨
      (deltaParam a b c p = 0 ∧ deltaGammaOne a b c p < 0 ∧ 0 < gammaOne a b c p)) :
    ∃ n₁ : ℕ, 1 ≤ n₁ ∧
      (∀ n, 1 ≤ n → n ≤ n₁ → 0 ≤ coeffGamma a b c p n) ∧
      (∀ n, n₁ + 1 ≤ n → coeffGamma a b c p n < 0) := by
  have hsetup : -gammaOne a b c p ≤ 0 ∧ 0 ≤ -(p * deltaParam a b c p) ∧
      (0 < -(p * deltaParam a b c p) ∨
        (-(p * deltaParam a b c p) = 0 ∧ 0 < -deltaGammaOne a b c p)) := by
    rcases h with ⟨hd, hg1⟩ | ⟨hd0, hdg, hg1⟩
    · have hpd : p * deltaParam a b c p < 0 := mul_neg_of_pos_of_neg hp hd
      exact ⟨neg_nonpos.mpr hg1, by linarith, Or.inl (by linarith)⟩
    · rw [hd0, mul_zero, neg_zero]
      exact ⟨by linarith, le_rfl, Or.inr ⟨rfl, by linarith⟩⟩
  obtain ⟨n₁, hn₁, hle, hgt, -⟩ :=
    exists_cutoff_of_quad_decomp hsetup.1 hsetup.2.1 hsetup.2.2
  refine ⟨n₁, hn₁, fun n h1 h2 ↦ ?_, fun n h1 ↦ ?_⟩
  · have hn_le := hle n h1 h2
    have heq : -coeffGamma a b c p n = -gammaOne a b c p + ((n : ℝ) - 1) * (-deltaGammaOne a b c p)
        + ((n : ℝ) - 1) * ((n : ℝ) - 2) * -(p * deltaParam a b c p) := by
      rw [coeffGamma_eq_taylor_one]; ring
    linarith
  · have hn_gt := hgt n h1
    have heq : -coeffGamma a b c p n = -gammaOne a b c p + ((n : ℝ) - 1) * (-deltaGammaOne a b c p)
        + ((n : ℝ) - 1) * ((n : ℝ) - 2) * -(p * deltaParam a b c p) := by
      rw [coeffGamma_eq_taylor_one]; ring
    linarith

/-- Specialization of `exists_cutoff_coeffGamma_nonpos_pos` to $p \in (0, 1)$. -/
theorem exists_cutoff_coeffGamma_nonpos_pos_of_mem_Ioo {a b c p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (h : (0 < deltaParam a b c p ∧ gammaOne a b c p ≤ 0) ∨
      (deltaParam a b c p = 0 ∧ 0 < deltaGammaOne a b c p ∧ gammaOne a b c p < 0)) :
    ∃ n₁ : ℕ, 1 ≤ n₁ ∧
      (∀ n, 1 ≤ n → n ≤ n₁ → coeffGamma a b c p n ≤ 0) ∧
      (∀ n, n₁ + 1 ≤ n → 0 < coeffGamma a b c p n) :=
  exists_cutoff_coeffGamma_nonpos_pos hp.1 h

/-- Specialization of `exists_cutoff_coeffGamma_nonneg_neg` to $p \in (0, 1)$. -/
theorem exists_cutoff_coeffGamma_nonneg_neg_of_mem_Ioo {a b c p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (h : (deltaParam a b c p < 0 ∧ 0 ≤ gammaOne a b c p) ∨
      (deltaParam a b c p = 0 ∧ deltaGammaOne a b c p < 0 ∧ 0 < gammaOne a b c p)) :
    ∃ n₁ : ℕ, 1 ≤ n₁ ∧
      (∀ n, 1 ≤ n → n ≤ n₁ → 0 ≤ coeffGamma a b c p n) ∧
      (∀ n, n₁ + 1 ≤ n → coeffGamma a b c p n < 0) :=
  exists_cutoff_coeffGamma_nonneg_neg hp.1 h

/-- Strict-prefix single-cutoff sign change when $\gamma_1(p) < 0$: for $p > 0$, if either
$\delta(p) > 0$ and $\gamma_1(p) < 0$, or $\delta(p) = 0$, $\Delta\gamma_1(p) > 0$, and
$\gamma_1(p) < 0$, then there exists $n_1 \ge 1$ such that $\gamma_n(p) < 0$ for all
$1 \le n \le n_1 - 1$ and $\gamma_n(p) > 0$ for all $n \ge n_1 + 1$. -/
theorem exists_cutoff_coeffGamma_neg_pos_of_gammaOne_neg {a b c p : ℝ} (hp : 0 < p)
    (h : (0 < deltaParam a b c p ∧ gammaOne a b c p < 0) ∨
      (deltaParam a b c p = 0 ∧ 0 < deltaGammaOne a b c p ∧ gammaOne a b c p < 0)) :
    ∃ n₁ : ℕ, 1 ≤ n₁ ∧
      (∀ n, 1 ≤ n → n ≤ n₁ - 1 → coeffGamma a b c p n < 0) ∧
      (∀ n, n₁ + 1 ≤ n → 0 < coeffGamma a b c p n) := by
  have hg1 : gammaOne a b c p < 0 := h.elim And.right fun h2 ↦ h2.2.2
  have hsetup : 0 ≤ p * deltaParam a b c p ∧
      (0 < p * deltaParam a b c p ∨
        (p * deltaParam a b c p = 0 ∧ 0 < deltaGammaOne a b c p)) := by
    rcases h with ⟨hd, -⟩ | ⟨hd0, hdg, -⟩
    · exact ⟨(mul_pos hp hd).le, Or.inl (mul_pos hp hd)⟩
    · rw [hd0, mul_zero]
      exact ⟨le_rfl, Or.inr ⟨rfl, hdg⟩⟩
  obtain ⟨n₁, hn₁, -, hgt, hlt⟩ :=
    exists_cutoff_of_quad_decomp hg1.le hsetup.1 hsetup.2
  refine ⟨n₁, hn₁, fun n h1 h2 ↦ ?_, fun n h1 ↦ ?_⟩
  · rw [coeffGamma_eq_taylor_one]
    simpa [mul_assoc] using hlt hg1 n h1 h2
  · rw [coeffGamma_eq_taylor_one]
    simpa [mul_assoc] using hgt n h1

/-- Strict-prefix single-cutoff sign change when $\gamma_1(p) > 0$: for $p > 0$, if either
$\delta(p) < 0$ and $\gamma_1(p) > 0$, or $\delta(p) = 0$, $\Delta\gamma_1(p) < 0$, and
$\gamma_1(p) > 0$, then there exists $n_1 \ge 1$ such that $\gamma_n(p) > 0$ for all
$1 \le n \le n_1 - 1$ and $\gamma_n(p) < 0$ for all $n \ge n_1 + 1$. -/
theorem exists_cutoff_coeffGamma_pos_neg_of_gammaOne_pos {a b c p : ℝ} (hp : 0 < p)
    (h : (deltaParam a b c p < 0 ∧ 0 < gammaOne a b c p) ∨
      (deltaParam a b c p = 0 ∧ deltaGammaOne a b c p < 0 ∧ 0 < gammaOne a b c p)) :
    ∃ n₁ : ℕ, 1 ≤ n₁ ∧
      (∀ n, 1 ≤ n → n ≤ n₁ - 1 → 0 < coeffGamma a b c p n) ∧
      (∀ n, n₁ + 1 ≤ n → coeffGamma a b c p n < 0) := by
  have hg1 : 0 < gammaOne a b c p := h.elim And.right fun h2 ↦ h2.2.2
  have hsetup : 0 ≤ -(p * deltaParam a b c p) ∧
      (0 < -(p * deltaParam a b c p) ∨
        (-(p * deltaParam a b c p) = 0 ∧ 0 < -deltaGammaOne a b c p)) := by
    rcases h with ⟨hd, -⟩ | ⟨hd0, hdg, -⟩
    · have hpd : p * deltaParam a b c p < 0 := mul_neg_of_pos_of_neg hp hd
      exact ⟨by linarith, Or.inl (by linarith)⟩
    · rw [hd0, mul_zero, neg_zero]
      exact ⟨le_rfl, Or.inr ⟨rfl, by linarith⟩⟩
  obtain ⟨n₁, hn₁, -, hgt, hlt⟩ :=
    exists_cutoff_of_quad_decomp (neg_nonpos.mpr hg1.le) hsetup.1 hsetup.2
  refine ⟨n₁, hn₁, fun n h1 h2 ↦ ?_, fun n h1 ↦ ?_⟩
  · have hn_lt := hlt (neg_neg_of_pos hg1) n h1 h2
    have heq : -coeffGamma a b c p n = -gammaOne a b c p + ((n : ℝ) - 1) * (-deltaGammaOne a b c p)
        + ((n : ℝ) - 1) * ((n : ℝ) - 2) * -(p * deltaParam a b c p) := by
      rw [coeffGamma_eq_taylor_one]; ring
    linarith
  · have hn_gt := hgt n h1
    have heq : -coeffGamma a b c p n = -gammaOne a b c p + ((n : ℝ) - 1) * (-deltaGammaOne a b c p)
        + ((n : ℝ) - 1) * ((n : ℝ) - 2) * -(p * deltaParam a b c p) := by
      rw [coeffGamma_eq_taylor_one]; ring
    linarith

/-- Boundary counterexample at $(a, b, c, p) = (1/4, 2/7, 4/5, 3/4)$: all standing domain bounds
$a < 1$, $0 < b$, $\max(b, b - a) < c$, and $p \in (0, 1)$ hold together with $\delta(p) > 0$ and
$\gamma_1(p) \le 0$, yet $\gamma_1(p) = \gamma_2(p) = 0$, so no integer $n_1 \ge 1$ satisfies
$\gamma_n(p) < 0$ for $1 \le n \le n_1 - 1$ and $\gamma_n(p) > 0$ for $n \ge n_1 + 1$. -/
theorem counterexample_lemma6_part2_boundary :
    let a : ℝ := 1 / 4
    let b : ℝ := 2 / 7
    let c : ℝ := 4 / 5
    let p : ℝ := 3 / 4
    a < 1 ∧ 0 < b ∧ max b (b - a) < c ∧ p ∈ Set.Ioo 0 1 ∧
      0 < deltaParam a b c p ∧ gammaOne a b c p ≤ 0 ∧
      ¬ ∃ n₁ : ℕ, 1 ≤ n₁ ∧
        (∀ n, 1 ≤ n → n ≤ n₁ - 1 → coeffGamma a b c p n < 0) ∧
        (∀ n, n₁ + 1 ≤ n → 0 < coeffGamma a b c p n) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, ?_, ⟨by norm_num, by norm_num⟩, ?_, ?_, ?_⟩
  · rw [max_lt_iff]
    constructor <;> norm_num
  · rw [deltaParam_apply]
    norm_num
  · rw [gammaOne_apply]
    norm_num
  · rintro ⟨n₁, hn₁, hneg, hpos⟩
    have hg1 : coeffGamma (1 / 4) (2 / 7) (4 / 5) (3 / 4) 1 = 0 := by
      rw [coeffGamma_apply]
      norm_num
    have hg2 : coeffGamma (1 / 4) (2 / 7) (4 / 5) (3 / 4) 2 = 0 := by
      rw [coeffGamma_apply]
      norm_num
    rcases eq_or_lt_of_le hn₁ with rfl | hn₁_gt
    · have h2 := hpos 2 (by omega)
      linarith
    · have h1 := hneg 1 le_rfl (by omega)
      linarith

/-! ### 4. First-Order Endpoint Factorization and Affine Cutoff Rules -/

/-- Exact factorization of $\gamma_n(p_0)$ at $p_0 = \mathrm{hypergeomFirstOrder}(a, c) =
(a + c) / (1 + c)$ for $1 + c \ne 0$:
$\gamma_n(p_0) = n p_0 \bigl((n - 1)\delta(p_0) + (1 - a)(c - 2b)\bigr)$. -/
theorem coeffGamma_hypergeomFirstOrder (a b : ℝ) {c : ℝ} (hc : 1 + c ≠ 0) (n : ℕ) :
    coeffGamma a b c (hypergeomFirstOrder a c) n =
      (n : ℝ) * hypergeomFirstOrder a c *
        (((n : ℝ) - 1) * deltaParam a b c (hypergeomFirstOrder a c) +
          (1 - a) * (c - 2 * b)) := by
  rw [coeffGamma_apply, deltaParam_apply, hypergeomFirstOrder_apply]
  field_simp [hc]
  ring

/-- Cutoff index for an increasing affine sequence $(n - 1) d + s$ with $d > 0$ and $s \le 0$:
there exists $n_1 \ge 1$ such that $(n - 1) d + s \le 0$ for $1 \le n \le n_1$,
$(n - 1) d + s < 0$ for $1 \le n \le n_1 - 1$, and $(n - 1) d + s > 0$ for $n \ge n_1 + 1$. -/
theorem exists_cutoff_sub_one_mul_add_nonpos_pos {d s : ℝ} (hd : 0 < d) (hs : s ≤ 0) :
    ∃ n₁ : ℕ, 1 ≤ n₁ ∧
      (∀ n : ℕ, 1 ≤ n → n ≤ n₁ → ((n : ℝ) - 1) * d + s ≤ 0) ∧
      (∀ n : ℕ, 1 ≤ n → n ≤ n₁ - 1 → ((n : ℝ) - 1) * d + s < 0) ∧
      (∀ n : ℕ, n₁ + 1 ≤ n → 0 < ((n : ℝ) - 1) * d + s) := by
  let k := ⌊-s / d⌋₊
  have hx_nonneg : 0 ≤ -s / d := div_nonneg (neg_nonneg.mpr hs) hd.le
  have hk_le : (k : ℝ) ≤ -s / d := Nat.floor_le hx_nonneg
  have hlt_succ : -s / d < (k : ℝ) + 1 := Nat.lt_floor_add_one (-s / d)
  refine ⟨k + 1, by omega, ?_, ?_, ?_⟩
  · intro n _ hn_le
    have hnk : (n : ℝ) - 1 ≤ (k : ℝ) := by
      have : n ≤ k + 1 := hn_le
      have hcast : (n : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast this
      linarith
    have hmul : ((n : ℝ) - 1) * d ≤ -s := by
      have := mul_le_mul_of_nonneg_right (hnk.trans hk_le) hd.le
      rwa [div_mul_cancel₀ _ hd.ne'] at this
    linarith
  · intro n _ hn_le
    have hnk : (n : ℝ) - 1 < (k : ℝ) := by
      have : n ≤ k := by omega
      have hcast : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
      linarith
    have hmul : ((n : ℝ) - 1) * d < -s := by
      have := mul_lt_mul_of_pos_right (hnk.trans_le hk_le) hd
      rwa [div_mul_cancel₀ _ hd.ne'] at this
    linarith
  · intro n hn_ge
    have hnk : (k : ℝ) + 1 ≤ (n : ℝ) - 1 := by
      have hcast : (k : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hn_ge
      linarith
    have hmul : -s < ((n : ℝ) - 1) * d := by
      have := mul_lt_mul_of_pos_right (hlt_succ.trans_le hnk) hd
      rwa [div_mul_cancel₀ _ hd.ne'] at this
    linarith

/-- Cutoff index for a decreasing affine sequence $(n - 1) d + s$ with $d < 0$ and $s \ge 0$:
there exists $n_1 \ge 1$ such that $(n - 1) d + s \ge 0$ for $1 \le n \le n_1$,
$(n - 1) d + s > 0$ for $1 \le n \le n_1 - 1$, and $(n - 1) d + s < 0$ for $n \ge n_1 + 1$. -/
theorem exists_cutoff_sub_one_mul_add_nonneg_neg {d s : ℝ} (hd : d < 0) (hs : 0 ≤ s) :
    ∃ n₁ : ℕ, 1 ≤ n₁ ∧
      (∀ n : ℕ, 1 ≤ n → n ≤ n₁ → 0 ≤ ((n : ℝ) - 1) * d + s) ∧
      (∀ n : ℕ, 1 ≤ n → n ≤ n₁ - 1 → 0 < ((n : ℝ) - 1) * d + s) ∧
      (∀ n : ℕ, n₁ + 1 ≤ n → ((n : ℝ) - 1) * d + s < 0) := by
  obtain ⟨n₁, hn₁, hle, hlt, hgt⟩ :=
    exists_cutoff_sub_one_mul_add_nonpos_pos (neg_pos.mpr hd) (neg_nonpos.mpr hs)
  exact ⟨n₁, hn₁, fun n h1 h2 ↦ by linarith [hle n h1 h2],
    fun n h1 h2 ↦ by linarith [hlt n h1 h2],
    fun n h1 ↦ by linarith [hgt n h1]⟩

/-- Nonnegativity of $\gamma_n(p_0)$ at $p_0 = \mathrm{hypergeomFirstOrder}(a, c)$ when
$1 + c \ne 0$, $p_0 \ge 0$, $\delta(p_0) \ge 0$, $a \le 1$, and $2b \le c$. -/
theorem coeffGamma_hypergeomFirstOrder_nonneg {a b c : ℝ} (hc : 1 + c ≠ 0)
    (hp0 : 0 ≤ hypergeomFirstOrder a c)
    (hd : 0 ≤ deltaParam a b c (hypergeomFirstOrder a c))
    (ha : a ≤ 1) (hbc : 2 * b ≤ c) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ coeffGamma a b c (hypergeomFirstOrder a c) n := by
  rw [coeffGamma_hypergeomFirstOrder a b hc n]
  have h1 : 0 ≤ ((n : ℝ) - 1) * deltaParam a b c (hypergeomFirstOrder a c) +
      (1 - a) * (c - 2 * b) :=
    add_nonneg (mul_nonneg (sub_one_nonneg_of_one_le hn) hd)
      (mul_nonneg (by linarith) (by linarith))
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hp0) h1

/-- Nonpositivity of $\gamma_n(p_0)$ at $p_0 = \mathrm{hypergeomFirstOrder}(a, c)$ when
$1 + c \ne 0$, $p_0 \ge 0$, $\delta(p_0) \le 0$, $a \le 1$, and $c \le 2b$. -/
theorem coeffGamma_hypergeomFirstOrder_nonpos {a b c : ℝ} (hc : 1 + c ≠ 0)
    (hp0 : 0 ≤ hypergeomFirstOrder a c)
    (hd : deltaParam a b c (hypergeomFirstOrder a c) ≤ 0)
    (ha : a ≤ 1) (hbc : c ≤ 2 * b) {n : ℕ} (hn : 1 ≤ n) :
    coeffGamma a b c (hypergeomFirstOrder a c) n ≤ 0 := by
  rw [coeffGamma_hypergeomFirstOrder a b hc n]
  have h1 : ((n : ℝ) - 1) * deltaParam a b c (hypergeomFirstOrder a c) +
      (1 - a) * (c - 2 * b) ≤ 0 :=
    add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_one_nonneg_of_one_le hn) hd)
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Nat.cast_nonneg n) hp0) h1

/-- Single-cutoff sign change of $\gamma_n(p_0)$ at $p_0 = \mathrm{hypergeomFirstOrder}(a, c)$
when $1 + c \ne 0$, $p_0 > 0$, $\delta(p_0) > 0$, $a \le 1$, and $c \le 2b$. -/
theorem exists_cutoff_coeffGamma_hypergeomFirstOrder_nonpos_pos {a b c : ℝ} (hc : 1 + c ≠ 0)
    (hp0 : 0 < hypergeomFirstOrder a c)
    (hd : 0 < deltaParam a b c (hypergeomFirstOrder a c))
    (ha : a ≤ 1) (hbc : c ≤ 2 * b) :
    ∃ n₁ : ℕ, 1 ≤ n₁ ∧
      (∀ n, 1 ≤ n → n ≤ n₁ → coeffGamma a b c (hypergeomFirstOrder a c) n ≤ 0) ∧
      (∀ n, 1 ≤ n → n ≤ n₁ - 1 → coeffGamma a b c (hypergeomFirstOrder a c) n < 0) ∧
      (∀ n, n₁ + 1 ≤ n → 0 < coeffGamma a b c (hypergeomFirstOrder a c) n) := by
  have hs : (1 - a) * (c - 2 * b) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  obtain ⟨n₁, hn₁, hle, hlt, hgt⟩ := exists_cutoff_sub_one_mul_add_nonpos_pos hd hs
  refine ⟨n₁, hn₁, fun n h1 h2 ↦ ?_, fun n h1 h2 ↦ ?_, fun n h1 ↦ ?_⟩
  · rw [coeffGamma_hypergeomFirstOrder a b hc n]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Nat.cast_nonneg n) hp0.le) (hle n h1 h2)
  · rw [coeffGamma_hypergeomFirstOrder a b hc n]
    have hn_pos : 0 < (n : ℝ) := by exact_mod_cast h1
    exact mul_neg_of_pos_of_neg (mul_pos hn_pos hp0) (hlt n h1 h2)
  · rw [coeffGamma_hypergeomFirstOrder a b hc n]
    have hn_pos : 0 < (n : ℝ) := by
      have : 0 < n := by omega
      exact_mod_cast this
    exact mul_pos (mul_pos hn_pos hp0) (hgt n h1)

/-- Single-cutoff sign change of $\gamma_n(p_0)$ at $p_0 = \mathrm{hypergeomFirstOrder}(a, c)$
when $1 + c \ne 0$, $p_0 > 0$, $\delta(p_0) < 0$, $a \le 1$, and $2b \le c$. -/
theorem exists_cutoff_coeffGamma_hypergeomFirstOrder_nonneg_neg {a b c : ℝ} (hc : 1 + c ≠ 0)
    (hp0 : 0 < hypergeomFirstOrder a c)
    (hd : deltaParam a b c (hypergeomFirstOrder a c) < 0)
    (ha : a ≤ 1) (hbc : 2 * b ≤ c) :
    ∃ n₁ : ℕ, 1 ≤ n₁ ∧
      (∀ n, 1 ≤ n → n ≤ n₁ → 0 ≤ coeffGamma a b c (hypergeomFirstOrder a c) n) ∧
      (∀ n, 1 ≤ n → n ≤ n₁ - 1 → 0 < coeffGamma a b c (hypergeomFirstOrder a c) n) ∧
      (∀ n, n₁ + 1 ≤ n → coeffGamma a b c (hypergeomFirstOrder a c) n < 0) := by
  have hs : 0 ≤ (1 - a) * (c - 2 * b) := mul_nonneg (by linarith) (by linarith)
  obtain ⟨n₁, hn₁, hge, hgt, hlt⟩ := exists_cutoff_sub_one_mul_add_nonneg_neg hd hs
  refine ⟨n₁, hn₁, fun n h1 h2 ↦ ?_, fun n h1 h2 ↦ ?_, fun n h1 ↦ ?_⟩
  · rw [coeffGamma_hypergeomFirstOrder a b hc n]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hp0.le) (hge n h1 h2)
  · rw [coeffGamma_hypergeomFirstOrder a b hc n]
    have hn_pos : 0 < (n : ℝ) := by exact_mod_cast h1
    exact mul_pos (mul_pos hn_pos hp0) (hgt n h1 h2)
  · rw [coeffGamma_hypergeomFirstOrder a b hc n]
    have hn_pos : 0 < (n : ℝ) := by
      have : 0 < n := by omega
      exact_mod_cast this
    exact mul_neg_of_pos_of_neg (mul_pos hn_pos hp0) (hlt n h1)

end Papers.arxiv_2610_13699

end
