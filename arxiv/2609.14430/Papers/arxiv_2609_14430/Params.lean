module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Osekowski, "On the weighted weak-type
   constant for the dyadic square function", arXiv:2609.14430, https://arxiv.org/abs/2609.14430.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Auxiliary Parameters and Sequences for Osękowski's Building Block

This module defines and analyzes the auxiliary parameters $\alpha, \beta, \gamma$ and the two
sequences $(x_n)_{0 \le n \le N}$ and $(y_n)_{0 \le n \le N}$ introduced in Section 2.1 of Adam
Osękowski (`arXiv:2609.14430`).

## Main declarations

* `Papers.arxiv_2609_14430.alphaPoly`, `Papers.arxiv_2609_14430.existsUnique_alphaParam`,
  `Papers.arxiv_2609_14430.alphaParam`: the defining equation for $\alpha$, existence and
  uniqueness on $(0, \infty)$ for $N \ge 2$, and the bounds
  $1/2 < \alpha < \min(1, 1/2 + 3 \cdot 2^{-N})$.
* `Papers.arxiv_2609_14430.betaParam`, `Papers.arxiv_2609_14430.gammaParam`: the scaling
  parameters $\beta = (1 + 2^{-N}\alpha)^{-1/2}$ and $\gamma = (1 + 2^{-N}\alpha^{-1})^{-1/2}$,
  together with the cancellation identities
  $(1 \pm \beta)\alpha^{-1}(2^N + \alpha)(1 \mp \beta) = 1$ and
  $(1 - \gamma^2)(2^N + \alpha^{-1}) = \alpha^{-1}$.
* `Papers.arxiv_2609_14430.seqX`, `Papers.arxiv_2609_14430.seqY`: the sequences $x_n$ and
  $y_n$, their recurrences, the boundary identity $x_0(1 + \alpha) = (2^N + \alpha^{-1})\alpha$,
  the invariant bound $x_n(2^n + \alpha) < 6 \cdot 2^N$, and increment bounds on $y_n$.

## Source correspondence

* `weak_square_example.tex`, Section 2.1, `\eqref{defalpha}` (lines 160–164):
  `alphaPoly`, `existsUnique_alphaParam`, `alphaParam`, `half_lt_alphaParam`,
  `alphaParam_lt_one`, `alphaParam_lt_half_add`.
* `weak_square_example.tex`, Section 2.1, `\eqref{defbeta}` (lines 165–168):
  `betaParam`, `gammaParam`, `one_add_betaParam_mul_one_sub`,
  `one_sub_betaParam_mul_one_add`, `one_sub_gammaParam_sq_mul`.
* `weak_square_example.tex`, Section 2.1, Lemma 2.1 (`\eqref{recurrences}`, `\eqref{defalfa}`,
  `\eqref{char}`, lines 169–193):
  `seqX`, `seqY`, `seqX_self`, `seqY_zero`, `seqX_rec`, `seqY_rec`, `seqX_zero_mul`,
  `seqX_mul_lt`, `seqY_le_three_halves_two_pow`, `two_pow_pred_le_seqY_sub`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Real Set
open scoped Topology

namespace Papers.arxiv_2609_14430

/-! ### Defining Equation and Bounds for $\alpha$ -/

/-- The left-hand side
$H_N(t) = t(\frac{2}{3} 2^N + \frac{1}{3} 2^{-N}) - t^{-1} - \frac{1}{3}(2^N - 2^{-N})$
defining the parameter $\alpha$ in Section 2.1. -/
noncomputable def alphaPoly (N : ℕ) (t : ℝ) : ℝ :=
  t * ((2 / 3 : ℝ) * (2 : ℝ) ^ N + (1 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ N) - t⁻¹ -
    (1 / 3 : ℝ) * ((2 : ℝ) ^ N - (2 : ℝ)⁻¹ ^ N)

lemma alphaPoly_def (N : ℕ) (t : ℝ) :
    alphaPoly N t =
      t * ((2 / 3 : ℝ) * (2 : ℝ) ^ N + (1 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ N) - t⁻¹ -
        (1 / 3 : ℝ) * ((2 : ℝ) ^ N - (2 : ℝ)⁻¹ ^ N) := rfl

/-- `alphaPoly N` is strictly increasing on $(0, \infty)$. -/
theorem alphaPoly_strictMonoOn (N : ℕ) : StrictMonoOn (alphaPoly N) (Set.Ioi 0) := by
  intro a ha b _ hab
  rw [alphaPoly_def, alphaPoly_def]
  have hc : 0 < (2 / 3 : ℝ) * (2 : ℝ) ^ N + (1 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ N := by positivity
  have h1 : a * ((2 / 3 : ℝ) * (2 : ℝ) ^ N + (1 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ N) <
      b * ((2 / 3 : ℝ) * (2 : ℝ) ^ N + (1 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ N) :=
    mul_lt_mul_of_pos_right hab hc
  have h2 := inv_strictAnti₀ ha hab
  linarith

/-- `alphaPoly N` is continuous on $(0, \infty)$. -/
theorem alphaPoly_continuousOn (N : ℕ) : ContinuousOn (alphaPoly N) (Set.Ioi 0) := by
  unfold alphaPoly
  refine ((continuousOn_id.mul continuousOn_const).sub
    (continuousOn_id.inv₀ fun _ hx ↦ ne_of_gt hx)).sub continuousOn_const

/-- At $t = 1/2$, $H_N(1/2) = \frac{1}{2} 2^{-N} - 2 < 0$ for all $N \ge 2$. -/
theorem alphaPoly_half_neg {N : ℕ} (hN : 2 ≤ N) : alphaPoly N (1 / 2) < 0 := by
  rw [alphaPoly_def]
  have hinv : (2 : ℝ)⁻¹ ^ N ≤ (2 : ℝ)⁻¹ ^ 2 :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) hN
  have heval : (1 / 2 : ℝ) * ((2 / 3 : ℝ) * (2 : ℝ) ^ N + (1 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ N) -
      (1 / 2 : ℝ)⁻¹ - (1 / 3 : ℝ) * ((2 : ℝ) ^ N - (2 : ℝ)⁻¹ ^ N) =
      (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ N - 2 := by ring
  rw [heval]
  norm_num at hinv
  linarith

/-- At $t = 1$, $H_N(1) > 0$ for all $N \ge 2$. -/
theorem alphaPoly_one_pos {N : ℕ} (hN : 2 ≤ N) : 0 < alphaPoly N 1 := by
  rw [alphaPoly_def]
  have hpow : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hN
  have hpos : 0 < (2 : ℝ)⁻¹ ^ N := by positivity
  have heval : (1 : ℝ) * ((2 / 3 : ℝ) * (2 : ℝ) ^ N + (1 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ N) -
      (1 : ℝ)⁻¹ - (1 / 3 : ℝ) * ((2 : ℝ) ^ N - (2 : ℝ)⁻¹ ^ N) =
      (1 / 3 : ℝ) * (2 : ℝ) ^ N + (2 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ N - 1 := by ring
  rw [heval]
  norm_num at hpow
  linarith

/-- At $t = 1/2 + 3 \cdot 2^{-N}$, $H_N(1/2 + 3 \cdot 2^{-N}) > 0$ for all $N \in \mathbb{N}$. -/
theorem alphaPoly_half_add_three_mul_pos (N : ℕ) :
    0 < alphaPoly N (1 / 2 + 3 * (2 : ℝ)⁻¹ ^ N) := by
  rw [alphaPoly_def]
  have hpos : 0 < (2 : ℝ)⁻¹ ^ N := by positivity
  have hgt : (1 / 2 : ℝ) < 1 / 2 + 3 * (2 : ℝ)⁻¹ ^ N := by linarith
  have hinv_lt : (1 / 2 + 3 * (2 : ℝ)⁻¹ ^ N)⁻¹ < 2 := by
    have h := inv_strictAnti₀ (by positivity) hgt
    have hhalf : ((1 / 2 : ℝ))⁻¹ = 2 := by norm_num
    linarith
  have h2mul : (2 : ℝ)⁻¹ ^ N * (2 : ℝ) ^ N = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
  have h2N_pos : 0 < (2 : ℝ) ^ N := by positivity
  have h1 : (1 / 2 + 3 * (2 : ℝ)⁻¹ ^ N) * ((2 / 3 : ℝ) * (2 : ℝ) ^ N) =
      (1 / 3 : ℝ) * (2 : ℝ) ^ N + 2 := by
    calc (1 / 2 + 3 * (2 : ℝ)⁻¹ ^ N) * ((2 / 3 : ℝ) * (2 : ℝ) ^ N)
        = (1 / 3 : ℝ) * (2 : ℝ) ^ N + 2 * ((2 : ℝ)⁻¹ ^ N * (2 : ℝ) ^ N) := by ring
      _ = (1 / 3 : ℝ) * (2 : ℝ) ^ N + 2 := by rw [h2mul, mul_one]
  have h2 : 0 < (1 / 2 + 3 * (2 : ℝ)⁻¹ ^ N) * ((1 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ N) := by positivity
  have h3 : (1 / 3 : ℝ) * ((2 : ℝ) ^ N - (2 : ℝ)⁻¹ ^ N) < (1 / 3 : ℝ) * (2 : ℝ) ^ N := by linarith
  linarith

/-- For every $N \ge 2$, there exists a unique positive solution $\alpha$ to $H_N(\alpha) = 0$. -/
theorem existsUnique_alphaParam {N : ℕ} (hN : 2 ≤ N) :
    ∃! a : ℝ, 0 < a ∧ alphaPoly N a = 0 := by
  have hivt : (0 : ℝ) ∈ Set.Icc (alphaPoly N (1 / 2)) (alphaPoly N 1) :=
    ⟨(alphaPoly_half_neg hN).le, (alphaPoly_one_pos hN).le⟩
  obtain ⟨a, haIcc, ha0⟩ := intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1)
    ((alphaPoly_continuousOn N).mono fun x hx ↦ lt_of_lt_of_le (by norm_num) hx.1) hivt
  have hapos : 0 < a := lt_of_lt_of_le (by norm_num) haIcc.1
  refine ⟨a, ⟨hapos, ha0⟩, fun b ⟨hbpos, hb0⟩ ↦ ?_⟩
  exact (alphaPoly_strictMonoOn N).injOn hbpos hapos (hb0.trans ha0.symm)

/-- The unique positive root $\alpha_N$ of \eqref{defalpha} for $N \ge 2$ (defaulting to $3/4$ for
$N < 2$). -/
noncomputable def alphaParam (N : ℕ) : ℝ :=
  if hN : 2 ≤ N then Classical.choose (existsUnique_alphaParam hN).exists else 3 / 4

/-- Defining equation $H_N(\alpha_N) = 0$ for $N \ge 2$. -/
theorem alphaPoly_alphaParam {N : ℕ} (hN : 2 ≤ N) : alphaPoly N (alphaParam N) = 0 := by
  simp only [alphaParam, dite_eq_left hN]
  exact (Classical.choose_spec (existsUnique_alphaParam hN).exists).2

/-- Positivity $\alpha_N > 0$ for all $N \in \mathbb{N}$. -/
theorem alphaParam_pos (N : ℕ) : 0 < alphaParam N := by
  by_cases hN : 2 ≤ N
  · simp only [alphaParam, dite_eq_left hN]
    exact (Classical.choose_spec (existsUnique_alphaParam hN).exists).1
  · simp only [alphaParam, dite_eq_right hN]
    norm_num

/-- Lower bound $1/2 < \alpha_N$ for $N \ge 2$. -/
theorem half_lt_alphaParam {N : ℕ} (hN : 2 ≤ N) : 1 / 2 < alphaParam N := by
  by_contra hle
  push Not at hle
  have hmono := (alphaPoly_strictMonoOn N).monotoneOn (alphaParam_pos N) (by norm_num) hle
  rw [alphaPoly_alphaParam hN] at hmono
  linarith [alphaPoly_half_neg hN]

/-- Upper bound $\alpha_N < 1$ for $N \ge 2$. -/
theorem alphaParam_lt_one {N : ℕ} (hN : 2 ≤ N) : alphaParam N < 1 := by
  by_contra hle
  push Not at hle
  have hmono := (alphaPoly_strictMonoOn N).monotoneOn (by norm_num) (alphaParam_pos N) hle
  rw [alphaPoly_alphaParam hN] at hmono
  linarith [alphaPoly_one_pos hN]

/-- Asymptotic upper bound $\alpha_N < 1/2 + 3 \cdot 2^{-N}$ for $N \ge 2$. -/
theorem alphaParam_lt_half_add {N : ℕ} (hN : 2 ≤ N) :
    alphaParam N < 1 / 2 + 3 * (2 : ℝ)⁻¹ ^ N := by
  by_contra hle
  push Not at hle
  have hmono := (alphaPoly_strictMonoOn N).monotoneOn
    (by positivity : 0 < 1 / 2 + 3 * (2 : ℝ)⁻¹ ^ N) (alphaParam_pos N) hle
  rw [alphaPoly_alphaParam hN] at hmono
  linarith [alphaPoly_half_add_three_mul_pos N]

/-! ### Scaling Parameters $\beta$ and $\gamma$ -/

/-- The parameter $\beta_N = (1 + 2^{-N}\alpha_N)^{-1/2}$ from \eqref{defbeta}. -/
noncomputable def betaParam (N : ℕ) : ℝ :=
  Real.sqrt ((1 + (2 : ℝ)⁻¹ ^ N * alphaParam N)⁻¹)

/-- The parameter $\gamma_N = (1 + 2^{-N}\alpha_N^{-1})^{-1/2}$ from \eqref{defbeta}. -/
noncomputable def gammaParam (N : ℕ) : ℝ :=
  Real.sqrt ((1 + (2 : ℝ)⁻¹ ^ N * (alphaParam N)⁻¹)⁻¹)

lemma betaParam_def (N : ℕ) :
    betaParam N = Real.sqrt ((1 + (2 : ℝ)⁻¹ ^ N * alphaParam N)⁻¹) := rfl

lemma gammaParam_def (N : ℕ) :
    gammaParam N = Real.sqrt ((1 + (2 : ℝ)⁻¹ ^ N * (alphaParam N)⁻¹)⁻¹) := rfl

theorem betaParam_pos (N : ℕ) : 0 < betaParam N := by
  rw [betaParam_def]
  have ha := alphaParam_pos N
  exact Real.sqrt_pos.mpr (by positivity)

theorem betaParam_lt_one (N : ℕ) : betaParam N < 1 := by
  rw [betaParam_def, Real.sqrt_lt' zero_lt_one, one_pow]
  have ha := alphaParam_pos N
  have hgt : (1 : ℝ) < 1 + (2 : ℝ)⁻¹ ^ N * alphaParam N := by
    have : 0 < (2 : ℝ)⁻¹ ^ N * alphaParam N := by positivity
    linarith
  exact inv_lt_one_of_one_lt₀ hgt

theorem gammaParam_pos (N : ℕ) : 0 < gammaParam N := by
  rw [gammaParam_def]
  have ha := alphaParam_pos N
  exact Real.sqrt_pos.mpr (by positivity)

theorem gammaParam_lt_one (N : ℕ) : gammaParam N < 1 := by
  rw [gammaParam_def, Real.sqrt_lt' zero_lt_one, one_pow]
  have ha := alphaParam_pos N
  have hgt : (1 : ℝ) < 1 + (2 : ℝ)⁻¹ ^ N * (alphaParam N)⁻¹ := by
    have : 0 < (2 : ℝ)⁻¹ ^ N * (alphaParam N)⁻¹ := by positivity
    linarith
  exact inv_lt_one_of_one_lt₀ hgt

theorem betaParam_sq (N : ℕ) :
    (betaParam N) ^ 2 = (1 + (2 : ℝ)⁻¹ ^ N * alphaParam N)⁻¹ := by
  rw [betaParam_def]
  have ha := alphaParam_pos N
  exact Real.sq_sqrt (by positivity)

theorem gammaParam_sq (N : ℕ) :
    (gammaParam N) ^ 2 = (1 + (2 : ℝ)⁻¹ ^ N * (alphaParam N)⁻¹)⁻¹ := by
  rw [gammaParam_def]
  have ha := alphaParam_pos N
  exact Real.sq_sqrt (by positivity)

/-- Identity $1 - \beta_N^2 = (2^N \alpha_N^{-1} + 1)^{-1}$. -/
theorem one_sub_betaParam_sq (N : ℕ) :
    1 - (betaParam N) ^ 2 = ((2 : ℝ) ^ N * (alphaParam N)⁻¹ + 1)⁻¹ := by
  rw [betaParam_sq, inv_pow]
  set p : ℝ := (2 : ℝ) ^ N
  set a : ℝ := alphaParam N
  have ha : 0 < a := alphaParam_pos N
  have hp : 0 < p := by positivity
  have hden1 : 1 + p⁻¹ * a ≠ 0 := by positivity
  have hden2 : p * a⁻¹ + 1 ≠ 0 := by positivity
  have hpa : p + a ≠ 0 := by positivity
  field_simp
  ring

/-- Bound $1 - \beta_N^2 \le 2^{-N}$ for $N \ge 2$. -/
theorem one_sub_betaParam_sq_le {N : ℕ} (hN : 2 ≤ N) :
    1 - (betaParam N) ^ 2 ≤ (2 : ℝ)⁻¹ ^ N := by
  rw [one_sub_betaParam_sq, inv_pow]
  have hlt1 : alphaParam N < 1 := alphaParam_lt_one hN
  have hpos := alphaParam_pos N
  have hinv_gt : 1 < (alphaParam N)⁻¹ := (one_lt_inv₀ hpos).mpr hlt1
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hle : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ N * (alphaParam N)⁻¹ + 1 := by nlinarith
  exact inv_anti₀ h2pos hle

/-- Terminal Phase-I product identity
$(1 + \beta_N)\alpha_N^{-1} \cdot (2^N + \alpha_N)(1 - \beta_N) = 1$. -/
theorem one_add_betaParam_mul_one_sub (N : ℕ) :
    ((1 + betaParam N) * (alphaParam N)⁻¹) * (((2 : ℝ) ^ N + alphaParam N) * (1 - betaParam N)) =
      1 := by
  have ha := (alphaParam_pos N).ne'
  have hden : (2 : ℝ) ^ N * (alphaParam N)⁻¹ + 1 ≠ 0 := by
    have := alphaParam_pos N; positivity
  calc ((1 + betaParam N) * (alphaParam N)⁻¹) * (((2 : ℝ) ^ N + alphaParam N) * (1 - betaParam N))
      = (1 - (betaParam N) ^ 2) * ((2 : ℝ) ^ N * (alphaParam N)⁻¹ + 1) := by
          field_simp [ha]
          ring
    _ = ((2 : ℝ) ^ N * (alphaParam N)⁻¹ + 1)⁻¹ * ((2 : ℝ) ^ N * (alphaParam N)⁻¹ + 1) := by
          rw [one_sub_betaParam_sq]
    _ = 1 := inv_mul_cancel₀ hden

/-- Terminal Phase-I product identity
$(1 - \beta_N)\alpha_N^{-1} \cdot (2^N + \alpha_N)(1 + \beta_N) = 1$. -/
theorem one_sub_betaParam_mul_one_add (N : ℕ) :
    ((1 - betaParam N) * (alphaParam N)⁻¹) * (((2 : ℝ) ^ N + alphaParam N) * (1 + betaParam N)) =
      1 := by
  calc ((1 - betaParam N) * (alphaParam N)⁻¹) * (((2 : ℝ) ^ N + alphaParam N) * (1 + betaParam N))
      = ((1 + betaParam N) * (alphaParam N)⁻¹) *
          (((2 : ℝ) ^ N + alphaParam N) * (1 - betaParam N)) := by ring
    _ = 1 := one_add_betaParam_mul_one_sub N

/-- Step-4 variance identity $(1 - \gamma_N^2)(2^N + \alpha_N^{-1}) = \alpha_N^{-1}$. -/
theorem one_sub_gammaParam_sq_mul (N : ℕ) :
    (1 - (gammaParam N) ^ 2) * ((2 : ℝ) ^ N + (alphaParam N)⁻¹) = (alphaParam N)⁻¹ := by
  rw [gammaParam_sq, inv_pow]
  set p : ℝ := (2 : ℝ) ^ N
  set a : ℝ := alphaParam N
  have ha : 0 < a := alphaParam_pos N
  have hp : 0 < p := by positivity
  have hden : 1 + p⁻¹ * a⁻¹ ≠ 0 := by positivity
  have hpa1 : 1 + a * p ≠ 0 := by positivity
  field_simp
  ring

/-! ### Sequences $(x_n)$ and $(y_n)$ (Lemma 2.1) -/

/-- The sequence $x_n = \frac{1}{3} 2^{N - n} - \frac{1}{3} 2^{n - N} + \alpha_N^{-1}$. -/
noncomputable def seqX (N n : ℕ) : ℝ :=
  (1 / 3 : ℝ) * (2 : ℝ) ^ ((N : ℤ) - n) - (1 / 3 : ℝ) * (2 : ℝ) ^ ((n : ℤ) - N) +
    (alphaParam N)⁻¹

/-- The sequence $y_n = \frac{4}{3} 2^n + \frac{2}{3} 2^{-n}$. -/
noncomputable def seqY (n : ℕ) : ℝ :=
  (4 / 3 : ℝ) * (2 : ℝ) ^ n + (2 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ n

lemma seqX_def (N n : ℕ) :
    seqX N n = (1 / 3 : ℝ) * (2 : ℝ) ^ ((N : ℤ) - n) - (1 / 3 : ℝ) * (2 : ℝ) ^ ((n : ℤ) - N) +
      (alphaParam N)⁻¹ := rfl

lemma seqY_def (n : ℕ) :
    seqY n = (4 / 3 : ℝ) * (2 : ℝ) ^ n + (2 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ n := rfl

/-- Lemma 2.1(i): $x_N = \alpha_N^{-1}$. -/
@[simp] theorem seqX_self (N : ℕ) : seqX N N = (alphaParam N)⁻¹ := by
  simp [seqX_def]

/-- Lemma 2.1(i): $y_0 = 2$. -/
@[simp] theorem seqY_zero : seqY 0 = 2 := by
  rw [seqY_def]
  norm_num

/-- Lemma 2.1(i): $x_n = \frac{1}{2}(x_{n+1} + 2^{N - n - 1} + \alpha_N^{-1})$. -/
theorem seqX_rec (N n : ℕ) :
    seqX N n = (seqX N (n + 1) + (2 : ℝ) ^ ((N : ℤ) - (n + 1)) + (alphaParam N)⁻¹) / 2 := by
  rw [seqX_def, seqX_def]
  have h1 : (2 : ℝ) ^ ((N : ℤ) - n) = 2 * (2 : ℝ) ^ ((N : ℤ) - (n + 1)) := by
    have heq : (N : ℤ) - n = 1 + ((N : ℤ) - (n + 1)) := by ring
    rw [heq, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  have h2 : (2 : ℝ) ^ ((n : ℤ) + 1 - N) = 2 * (2 : ℝ) ^ ((n : ℤ) - N) := by
    have heq : (n : ℤ) + 1 - N = 1 + ((n : ℤ) - N) := by ring
    rw [heq, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  push_cast
  rw [h1, h2]
  ring

/-- Lemma 2.1(i): $y_n = \frac{1}{2}(y_{n+1} + 2^{-n})$. -/
theorem seqY_rec (n : ℕ) : seqY n = (seqY (n + 1) + (2 : ℝ)⁻¹ ^ n) / 2 := by
  rw [seqY_def, seqY_def, pow_succ (2 : ℝ) n, pow_succ (2 : ℝ)⁻¹ n]
  ring

/-- Lemma 2.1(ii) (`\eqref{defalfa}`): $x_0 (1 + \alpha_N) = (2^N + \alpha_N^{-1})\alpha_N$. -/
theorem seqX_zero_mul {N : ℕ} (hN : 2 ≤ N) :
    seqX N 0 * (1 + alphaParam N) = ((2 : ℝ) ^ N + (alphaParam N)⁻¹) * alphaParam N := by
  have hpoly := alphaPoly_alphaParam hN
  rw [alphaPoly_def, inv_pow] at hpoly
  rw [seqX_def]
  have h0 : (2 : ℝ) ^ ((N : ℤ) - (0 : ℕ)) = (2 : ℝ) ^ N := by simp
  have h0' : (2 : ℝ) ^ (((0 : ℕ) : ℤ) - N) = ((2 : ℝ) ^ N)⁻¹ := by
    simp [zpow_neg]
  rw [h0, h0']
  set p : ℝ := (2 : ℝ) ^ N
  set a : ℝ := alphaParam N
  apply sub_eq_zero.mp
  calc ((1 / 3 : ℝ) * p - (1 / 3 : ℝ) * p⁻¹ + a⁻¹) * (1 + a) - (p + a⁻¹) * a
      = -(a * ((2 / 3 : ℝ) * p + (1 / 3 : ℝ) * p⁻¹) - a⁻¹ - (1 / 3 : ℝ) * (p - p⁻¹)) := by ring
    _ = 0 := by rw [hpoly, neg_zero]

/-- Positivity $x_n > 0$ for all $n \le N$. -/
theorem seqX_pos {N n : ℕ} (hn : n ≤ N) : 0 < seqX N n := by
  rw [seqX_def]
  have ha := alphaParam_pos N
  have hle : (2 : ℝ) ^ ((n : ℤ) - N) ≤ (2 : ℝ) ^ ((N : ℤ) - n) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  linarith [show (0 : ℝ) < (alphaParam N)⁻¹ from inv_pos.mpr ha]

/-- Lemma 2.1(iii) (`\eqref{char}`): $x_n (2^n + \alpha_N) < 6 \cdot 2^N$ for $0 \le n \le N$. -/
theorem seqX_mul_lt {N n : ℕ} (hN : 2 ≤ N) (hn : n ≤ N) :
    seqX N n * ((2 : ℝ) ^ n + alphaParam N) < 6 * (2 : ℝ) ^ N := by
  have ha_lo : 1 / 2 < alphaParam N := half_lt_alphaParam hN
  have ha_hi : alphaParam N < 1 := alphaParam_lt_one hN
  have hainv_lt : (alphaParam N)⁻¹ < 2 := by
    have h := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 1 / 2) ha_lo
    have hhalf : ((1 / 2 : ℝ))⁻¹ = 2 := by norm_num
    linarith
  have h1_le_2Nn : (1 : ℝ) ≤ (2 : ℝ) ^ ((N : ℤ) - n) := by
    rw [← zpow_zero (2 : ℝ)]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h2nN_pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℤ) - N) := zpow_pos (by norm_num) _
  have hx_lt : seqX N n < 3 * (2 : ℝ) ^ ((N : ℤ) - n) := by
    rw [seqX_def]
    linarith
  have h1_le_2n : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hv_lt : (2 : ℝ) ^ n + alphaParam N < 2 * (2 : ℝ) ^ n := by linarith
  have hx_pos := seqX_pos hn
  calc seqX N n * ((2 : ℝ) ^ n + alphaParam N)
      < (3 * (2 : ℝ) ^ ((N : ℤ) - n)) * (2 * (2 : ℝ) ^ n) :=
        mul_lt_mul'' hx_lt hv_lt hx_pos.le (by positivity)
    _ = 6 * ((2 : ℝ) ^ ((N : ℤ) - n) * (2 : ℝ) ^ (n : ℤ)) := by
        rw [zpow_natCast]
        ring
    _ = 6 * (2 : ℝ) ^ N := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), sub_add_cancel, zpow_natCast]

/-- Phase-II lower invariant bound $1 \le \alpha_N (2^k + \alpha_N^{-1})$. -/
theorem one_le_alphaParam_mul_two_pow_add (N k : ℕ) :
    1 ≤ alphaParam N * ((2 : ℝ) ^ k + (alphaParam N)⁻¹) := by
  have ha := alphaParam_pos N
  have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
  calc (1 : ℝ) = alphaParam N * (alphaParam N)⁻¹ := (mul_inv_cancel₀ ha.ne').symm
    _ ≤ alphaParam N * ((2 : ℝ) ^ k + (alphaParam N)⁻¹) := by nlinarith

/-- Phase-II upper invariant bound $\alpha_N (2^k + \alpha_N^{-1}) < 6 \cdot 2^N$ for $k \le N$. -/
theorem alphaParam_mul_two_pow_add_lt {N k : ℕ} (hN : 2 ≤ N) (hk : k ≤ N) :
    alphaParam N * ((2 : ℝ) ^ k + (alphaParam N)⁻¹) < 6 * (2 : ℝ) ^ N := by
  have ha := alphaParam_pos N
  have h2le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hk
  calc alphaParam N * ((2 : ℝ) ^ k + (alphaParam N)⁻¹)
      ≤ alphaParam N * ((2 : ℝ) ^ N + (alphaParam N)⁻¹) := by nlinarith
    _ = seqX N 0 * (1 + alphaParam N) := by rw [seqX_zero_mul hN, mul_comm]
    _ = seqX N 0 * ((2 : ℝ) ^ 0 + alphaParam N) := by norm_num
    _ < 6 * (2 : ℝ) ^ N := seqX_mul_lt hN (Nat.zero_le N)

/-- Bound $y_N \le \frac{3}{2} 2^N$ for $N \ge 2$ (needed for the $J_0$ energy bound). -/
theorem seqY_le_three_halves_two_pow {N : ℕ} (hN : 2 ≤ N) :
    seqY N ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ N := by
  rw [seqY_def]
  have h2N : (4 : ℝ) ≤ (2 : ℝ) ^ N := by
    have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hN
    norm_num at this
    exact this
  have hinv : (2 : ℝ)⁻¹ ^ N ≤ (1 / 4 : ℝ) :=
    (pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num) hN).trans
      (by norm_num)
  linarith

/-- Lower bound $y_n - y_{n-1} \ge 2^{n-1}$ for all $n \ge 1$. -/
theorem two_pow_pred_le_seqY_sub {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ (n - 1) ≤ seqY n - seqY (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.succ_sub_one, seqY_rec m]
  have hrec : seqY (m + 1) - (seqY (m + 1) + (2 : ℝ)⁻¹ ^ m) / 2 =
      (seqY (m + 1) - (2 : ℝ)⁻¹ ^ m) / 2 := by ring
  rw [hrec, seqY_def, pow_succ (2 : ℝ) m, pow_succ (2 : ℝ)⁻¹ m]
  have hle1 : (2 : ℝ)⁻¹ ^ m ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have h1le2 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  linarith

end Papers.arxiv_2609_14430
