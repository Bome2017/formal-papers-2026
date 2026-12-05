module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zamina E. Guliyeva, Narmin N. Aliyeva,
   Yagub N. Aliyev, "Optimal bounds for the ratio of differences of quadratic, arithmetic, and
   harmonic means", arXiv:2607.24123, https://arxiv.org/abs/2607.24123. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_24123.MeansAndLimit
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Analysis.Calculus.MonotoneRatio.LHopital
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Order.Field

/-!
# One-Dimensional Extremal Profile and Monotone L'Hôpital Analysis

This module formalizes the one-dimensional two-value extremal profile `(x, …, x, 1 - (n - 1) x)`
on `[0, 1 / (n - 1)]` for `n ≥ 3`, evaluates its arithmetic, quadratic, and harmonic means and
mean difference ratio, computes the first and second derivatives of the quadratic-mean profile
`q(x)` and harmonic-mean profile `h(x)`, proves that `q'(x) / h'(x)` extends smoothly with
strictly positive derivative across `(0, 1 / (n - 1))`, and applies the monotone l'Hôpital rule to
establish strict monotonicity and sharp endpoint bounds for `(q(x) - 1 / n) / (h(x) - 1 / n)` and
the resulting mean difference ratio. All results are proved under standard Lean axioms.

## Main declarations

* `tupleProfile`, `profileQuad`, `profileHarm`, `profileAuxRatio`, `paperHarmSecondDerivExpr`:
  two-value simplex profile `(x, …, x, 1 - (n - 1) x)`, quadratic-mean function `q(x)`,
  harmonic-mean function `h(x)`, auxiliary ratio `(q(x) - 1 / n) / (h(x) - 1 / n)` extended by
  `-1 / 2` at `x = 1 / n`, and the misprinted `h''(x)` expression from the source preprint,
  together with unfolding lemmas `*_def`.
* `arithmeticMean_tupleProfile`, `quadraticMean_tupleProfile`, `harmonicMean_tupleProfile`,
  `meanDiffRatio_tupleProfile`: exact evaluation of `A_n`, `Q_n`, `H_n`, and
  `(A_n - H_n) / (Q_n - H_n)` on `tupleProfile n x`.
* `profileQuad_zero`, `profileQuad_inv`, `profileQuad_inv_sub_one`, `profileHarm_zero`,
  `profileHarm_inv`, `profileHarm_inv_sub_one`, `profileAuxRatio_zero`, `profileAuxRatio_inv`,
  `profileAuxRatio_inv_sub_one`: exact evaluations at `0`, `1 / n`, and `1 / (n - 1)`.
* `deriv_profileQuad`, `deriv_profileHarm`, `secondDeriv_profileQuad`, `secondDeriv_profileHarm`,
  `secondDeriv_profileHarm_three_one_third_ne_paper`: first and second derivative formulas for
  `profileQuad n` and `profileHarm n` on `(0, 1 / (n - 1))`, plus counterexample showing the
  typographical discrepancy in the preprint's displayed `h''(x)` formula.
* `deriv_profileQuad_div_deriv_profileHarm_eq`, `strictMonoOn_deriv_profileQuad_div_left`,
  `strictMonoOn_deriv_profileQuad_div_right`: closed-form formula for `q'(x) / h'(x)` away from
  `x = 1 / n` and strict monotonicity on `(0, 1 / n)` and `(1 / n, 1 / (n - 1))`.
* `strictMonoOn_profileAuxRatio`, `profileAuxRatio_bounds`,
  `one_div_one_sub_profileAuxRatio_bounds`, `meanDiffRatio_tupleProfile_bounds`: strict
  monotonicity of `profileAuxRatio n` on `[0, 1 / (n - 1)]` via the monotone l'Hôpital rule and
  the resulting sharp bounds `1 / √n < (A_n - H_n) / (Q_n - H_n) < √((n - 1) / n)` on interior
  non-constant profiles.

## Source correspondence

* `sn-article.tex`:
  * Section 2, Lemma 2.3: monotone l'Hôpital rule applied to `profileAuxRatio n`
  * Section 3, case `x_1 > 0`: `tupleProfile`, `profileQuad`, `profileHarm`, `profileAuxRatio`,
    `deriv_profileQuad`, `deriv_profileHarm`, `secondDeriv_profileQuad`, `secondDeriv_profileHarm`,
    `strictMonoOn_profileAuxRatio`, `meanDiffRatio_tupleProfile_bounds`

## Formalization Notes

* In `sn-article.tex`, Section 3 displays
  `h''(x) = -2 h(x) / (x (n - 1 - (n - 2) x)^2 (1 - (n - 1) x))`, omitting the factor `n - 1`
  in the numerator and the factor `n` multiplying `(n - 2) x` in the denominator. The true second
  derivative is `-2 (n - 1) h(x) / (x (n - 1 - n (n - 2) x)^2 (1 - (n - 1) x))`
  (`secondDeriv_profileHarm`), which remains strictly negative on `(0, 1 / (n - 1))`.
-/

@[expose] public section

namespace Papers.arxiv_2607_24123

/-! ### Definitions of the two-value profile and 1D auxiliary functions -/

/-- The two-value `n`-tuple `(x, …, x, 1 - (n - 1) x)` on the unit simplex for
`x ∈ [0, 1 / (n - 1)]`. -/
noncomputable def tupleProfile (n : ℕ) (x : ℝ) (i : Fin n) : ℝ :=
  if i.val + 1 < n then x else 1 - (n - 1 : ℝ) * x

/-- The quadratic mean `q(x) = √(((n - 1) x^2 + (1 - (n - 1) x)^2) / n)` of `tupleProfile n x`. -/
noncomputable def profileQuad (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (((n - 1 : ℝ) * x ^ 2 + (1 - (n - 1 : ℝ) * x) ^ 2) / n)

/-- The harmonic mean `h(x)` of `tupleProfile n x` for `x ∈ [0, 1 / (n - 1)]`, vanishing at the
endpoints `x = 0` and `x = 1 / (n - 1)` and equal to
`n x (1 - (n - 1) x) / ((n - 1) - n (n - 2) x)` in the interior. -/
noncomputable def profileHarm (n : ℕ) (x : ℝ) : ℝ :=
  if x = 0 ∨ x = 1 / (n - 1 : ℝ) then 0
  else (n : ℝ) * x * (1 - (n - 1 : ℝ) * x) / ((n - 1 : ℝ) - n * (n - 2 : ℝ) * x)

/-- The auxiliary monotone l'Hôpital ratio `(q(x) - 1 / n) / (h(x) - 1 / n)` extended
continuously at `x = 1 / n` by its limit `-1 / 2`. -/
noncomputable def profileAuxRatio (n : ℕ) (x : ℝ) : ℝ :=
  if x = 1 / (n : ℝ) then -(1 / 2 : ℝ)
  else (profileQuad n x - 1 / (n : ℝ)) / (profileHarm n x - 1 / (n : ℝ))

/-- The misprinted expression for `h''(x)` displayed in Section 3 of the source preprint,
recorded for discrepancy verification. -/
noncomputable def paperHarmSecondDerivExpr (n : ℕ) (x : ℝ) : ℝ :=
  -2 * profileHarm n x / (x * ((n - 1 : ℝ) - (n - 2 : ℝ) * x) ^ 2 * (1 - (n - 1 : ℝ) * x))

/-- Unfolding lemma for `tupleProfile`. -/
theorem tupleProfile_def (n : ℕ) (x : ℝ) (i : Fin n) :
    tupleProfile n x i = if i.val + 1 < n then x else 1 - (n - 1 : ℝ) * x :=
  rfl

/-- Unfolding lemma for `profileQuad`. -/
theorem profileQuad_def (n : ℕ) (x : ℝ) :
    profileQuad n x = Real.sqrt (((n - 1 : ℝ) * x ^ 2 + (1 - (n - 1 : ℝ) * x) ^ 2) / n) :=
  rfl

/-- Unfolding lemma for `profileHarm`. -/
theorem profileHarm_def (n : ℕ) (x : ℝ) :
    profileHarm n x =
      if x = 0 ∨ x = 1 / (n - 1 : ℝ) then 0
      else (n : ℝ) * x * (1 - (n - 1 : ℝ) * x) / ((n - 1 : ℝ) - n * (n - 2 : ℝ) * x) :=
  rfl

/-- Unfolding lemma for `profileAuxRatio`. -/
theorem profileAuxRatio_def (n : ℕ) (x : ℝ) :
    profileAuxRatio n x =
      if x = 1 / (n : ℝ) then -(1 / 2 : ℝ)
      else (profileQuad n x - 1 / (n : ℝ)) / (profileHarm n x - 1 / (n : ℝ)) :=
  rfl

/-- Unfolding lemma for `paperHarmSecondDerivExpr`. -/
theorem paperHarmSecondDerivExpr_def (n : ℕ) (x : ℝ) :
    paperHarmSecondDerivExpr n x =
      -2 * profileHarm n x / (x * ((n - 1 : ℝ) - (n - 2 : ℝ) * x) ^ 2 * (1 - (n - 1 : ℝ) * x)) :=
  rfl

/-! ### Positivity and algebraic helpers for `3 ≤ n` -/

private lemma three_le_cast {n : ℕ} (hn : 3 ≤ n) : (3 : ℝ) ≤ (n : ℝ) := by
  exact_mod_cast hn

private lemma quadSum_pos {n : ℕ} (hn : 3 ≤ n) (x : ℝ) :
    0 < (n - 1 : ℝ) * x ^ 2 + (1 - (n - 1 : ℝ) * x) ^ 2 := by
  have hn3 : (3 : ℝ) ≤ n := three_le_cast hn
  have h1 : 0 ≤ (n - 1 : ℝ) * x ^ 2 := mul_nonneg (by linarith) (sq_nonneg x)
  have h2 : 0 ≤ (1 - (n - 1 : ℝ) * x) ^ 2 := sq_nonneg _
  by_cases hx : x = 0
  · subst hx; norm_num
  · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (sq_pos_of_ne_zero hx)) h2

private lemma profileQuad_pos {n : ℕ} (hn : 3 ≤ n) (x : ℝ) : 0 < profileQuad n x := by
  have hn3 : (3 : ℝ) ≤ n := three_le_cast hn
  rw [profileQuad_def]
  exact Real.sqrt_pos.mpr (div_pos (quadSum_pos hn x) (by linarith))

private lemma harmDen_pos {n : ℕ} (hn : 3 ≤ n) {x : ℝ}
    (hx : x ≤ 1 / (n - 1 : ℝ)) : 0 < (n - 1 : ℝ) - n * (n - 2 : ℝ) * x := by
  have hn3 : (3 : ℝ) ≤ n := three_le_cast hn
  have hn1 : (0 : ℝ) < n - 1 := by linarith
  have hn2 : (0 : ℝ) < n * (n - 2 : ℝ) := by nlinarith
  have hmul : (n : ℝ) * (n - 2 : ℝ) * x ≤ (n : ℝ) * (n - 2 : ℝ) * (1 / (n - 1 : ℝ)) :=
    mul_le_mul_of_nonneg_left hx hn2.le
  have hdiff : (n : ℝ) * (n - 2 : ℝ) * (1 / (n - 1 : ℝ)) < (n - 1 : ℝ) := by
    rw [mul_one_div, div_lt_iff₀ hn1]
    nlinarith
  linarith

private lemma one_sub_n_sub_two_pos {n : ℕ} (hn : 3 ≤ n) {x : ℝ}
    (hx : x ≤ 1 / (n - 1 : ℝ)) : 0 < 1 - (n - 2 : ℝ) * x := by
  have hn3 : (3 : ℝ) ≤ n := three_le_cast hn
  have hn1 : (0 : ℝ) < n - 1 := by linarith
  have hn2 : (0 : ℝ) < n - 2 := by linarith
  have hmul : (n - 2 : ℝ) * x ≤ (n - 2 : ℝ) * (1 / (n - 1 : ℝ)) :=
    mul_le_mul_of_nonneg_left hx hn2.le
  have hlt : (n - 2 : ℝ) * (1 / (n - 1 : ℝ)) < 1 := by
    rw [mul_one_div, div_lt_one hn1]
    linarith
  linarith

private lemma one_sub_n_sub_one_pos {n : ℕ} (hn : 3 ≤ n) {x : ℝ}
    (hx : x < 1 / (n - 1 : ℝ)) : 0 < 1 - (n - 1 : ℝ) * x := by
  have hn3 : (3 : ℝ) ≤ n := three_le_cast hn
  have hn1 : (0 : ℝ) < n - 1 := by linarith
  have hmul : (n - 1 : ℝ) * x < (n - 1 : ℝ) * (1 / (n - 1 : ℝ)) :=
    mul_lt_mul_of_pos_left hx hn1
  rw [mul_one_div_cancel hn1.ne'] at hmul
  linarith

private lemma profileHarm_eq_div {n : ℕ} (x : ℝ) :
    profileHarm n x =
      (n : ℝ) * x * (1 - (n - 1 : ℝ) * x) / ((n - 1 : ℝ) - n * (n - 2 : ℝ) * x) := by
  rw [profileHarm_def]
  split_ifs with h
  · rcases h with rfl | rfl
    · simp
    · by_cases hn1 : (n - 1 : ℝ) = 0
      · simp [hn1]
      · field_simp [hn1]
        simp
  · rfl

private lemma profileHarm_pos {n : ℕ} (hn : 3 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 (1 / (n - 1 : ℝ))) : 0 < profileHarm n x := by
  have hn3 : (3 : ℝ) ≤ n := three_le_cast hn
  rw [profileHarm_eq_div]
  exact div_pos (mul_pos (mul_pos (by linarith) hx.1) (one_sub_n_sub_one_pos hn hx.2))
    (harmDen_pos hn hx.2.le)

private lemma interval_bounds {n : ℕ} (hn : 3 ≤ n) :
    (0 : ℝ) < 1 / (n : ℝ) ∧ 1 / (n : ℝ) < 1 / (n - 1 : ℝ) := by
  have hn3 : (3 : ℝ) ≤ n := three_le_cast hn
  refine ⟨div_pos zero_lt_one (by linarith), ?_⟩
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-! ### Evaluation of means and boundary values on `tupleProfile` -/

private lemma sum_tupleProfile_comp {n : ℕ} (hn : 3 ≤ n) (x : ℝ) (g : ℝ → ℝ) :
    ∑ i : Fin n, g (tupleProfile n x i) =
      (n - 1 : ℝ) * g x + g (1 - (n - 1 : ℝ) * x) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
  rw [Fin.sum_univ_castSucc]
  have hcast : ∀ i : Fin m, tupleProfile (m + 1) x i.castSucc = x := by
    intro i
    rw [tupleProfile_def]
    split_ifs with h
    · rfl
    · exact absurd (Nat.succ_lt_succ i.isLt) h
  have hlast : tupleProfile (m + 1) x (Fin.last m) = 1 - ((m + 1 : ℕ) - 1 : ℝ) * x := by
    rw [tupleProfile_def]
    split_ifs with h
    · simp at h
    · rfl
  simp only [hcast, hlast, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

/-- The arithmetic mean of `tupleProfile n x` equals `1 / n` for `n ≥ 3`. -/
theorem arithmeticMean_tupleProfile {n : ℕ} (hn : 3 ≤ n) (x : ℝ) :
    arithmeticMean (tupleProfile n x) = 1 / (n : ℝ) := by
  rw [arithmeticMean_def, sum_tupleProfile_comp hn x (fun t ↦ t)]
  ring

/-- The quadratic mean of `tupleProfile n x` equals `profileQuad n x` for `n ≥ 3`. -/
theorem quadraticMean_tupleProfile {n : ℕ} (hn : 3 ≤ n) (x : ℝ) :
    quadraticMean (tupleProfile n x) = profileQuad n x := by
  rw [quadraticMean_def, profileQuad_def, sum_tupleProfile_comp hn x (fun t ↦ t ^ 2)]

/-- The harmonic mean of `tupleProfile n x` equals `profileHarm n x` for `n ≥ 3` and
`x ∈ [0, 1 / (n - 1)]`. -/
theorem harmonicMean_tupleProfile {n : ℕ} (hn : 3 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc 0 (1 / (n - 1 : ℝ))) :
    harmonicMean (tupleProfile n x) = profileHarm n x := by
  have hn3 : (3 : ℝ) ≤ n := three_le_cast hn
  rcases hx.1.eq_or_lt with rfl | hx_pos
  · have h0 : tupleProfile n 0 ⟨0, by omega⟩ = 0 := by
      rw [tupleProfile_def]
      split_ifs with h
      · rfl
      · simp at h
        omega
    rw [harmonicMean_of_exists_zero ⟨⟨0, by omega⟩, h0⟩, profileHarm_def]
    simp
  · rcases hx.2.eq_or_lt with rfl | hx_lt
    · have hn1 : (n - 1 : ℝ) ≠ 0 := by linarith
      have hlast : tupleProfile n (1 / (n - 1 : ℝ)) ⟨n - 1, by omega⟩ = 0 := by
        rw [tupleProfile_def]
        split_ifs with h
        · simp at h
          omega
        · rw [mul_one_div_cancel hn1, sub_self]
      rw [harmonicMean_of_exists_zero ⟨⟨n - 1, by omega⟩, hlast⟩, profileHarm_def]
      simp
    · have hy_pos : 0 < 1 - (n - 1 : ℝ) * x := one_sub_n_sub_one_pos hn hx_lt
      have hall : ∀ i : Fin n, 0 < tupleProfile n x i := by
        intro i
        rw [tupleProfile_def]
        split_ifs
        · exact hx_pos
        · exact hy_pos
      rw [harmonicMean_of_forall_pos hall, sum_tupleProfile_comp hn x (fun t ↦ t⁻¹),
        profileHarm_eq_div]
      have hden : (n - 1 : ℝ) - n * (n - 2 : ℝ) * x ≠ 0 := (harmDen_pos hn hx_lt.le).ne'
      have hsum : (n - 1 : ℝ) * x⁻¹ + (1 - (n - 1 : ℝ) * x)⁻¹ ≠ 0 :=
        (add_pos (mul_pos (by linarith) (inv_pos.mpr hx_pos)) (inv_pos.mpr hy_pos)).ne'
      field_simp [hx_pos.ne', hy_pos.ne', hden, hsum]
      ring

/-- Boundary value `q(0) = 1 / √n` for `n ≥ 3`. -/
@[simp]
theorem profileQuad_zero {n : ℕ} (hn : 3 ≤ n) : profileQuad n 0 = 1 / Real.sqrt n := by
  have hn3 : (3 : ℝ) ≤ n := three_le_cast hn
  simp [profileQuad_def]

/-- Diagonal value `q(1 / n) = 1 / n` for `n ≥ 3`. -/
theorem profileQuad_inv {n : ℕ} (hn : 3 ≤ n) : profileQuad n (1 / (n : ℝ)) = 1 / (n : ℝ) := by
  have hn3 : (3 : ℝ) ≤ n := three_le_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hsq : ((n - 1 : ℝ) * (1 / (n : ℝ)) ^ 2 + (1 - (n - 1 : ℝ) * (1 / (n : ℝ))) ^ 2) / n =
      (1 / (n : ℝ)) ^ 2 := by
    field_simp [hn0]
    ring
  rw [profileQuad_def, hsq, Real.sqrt_sq (by positivity)]

/-- Right-endpoint value `q(1 / (n - 1)) = 1 / √(n (n - 1))` for `n ≥ 3`. -/
theorem profileQuad_inv_sub_one {n : ℕ} (hn : 3 ≤ n) :
    profileQuad n (1 / (n - 1 : ℝ)) = 1 / Real.sqrt (n * (n - 1 : ℝ)) := by
  have hn3 : (3 : ℝ) ≤ n := three_le_cast hn
  have hn1 : (n - 1 : ℝ) ≠ 0 := by linarith
  have harg : ((n - 1 : ℝ) * (1 / (n - 1 : ℝ)) ^ 2 +
      (1 - (n - 1 : ℝ) * (1 / (n - 1 : ℝ))) ^ 2) / n = 1 / ((n : ℝ) * (n - 1 : ℝ)) := by
    field_simp [hn1]
    ring
  rw [profileQuad_def, harg, Real.sqrt_div zero_le_one, Real.sqrt_one]

/-- Left-endpoint value `h(0) = 0`. -/
@[simp]
theorem profileHarm_zero (n : ℕ) : profileHarm n 0 = 0 := by
  simp [profileHarm_def]

/-- Diagonal value `h(1 / n) = 1 / n` for `n ≥ 3`. -/
theorem profileHarm_inv {n : ℕ} (hn : 3 ≤ n) : profileHarm n (1 / (n : ℝ)) = 1 / (n : ℝ) := by
  have hn3 : (3 : ℝ) ≤ n := three_le_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hden : (n - 1 : ℝ) - n * (n - 2 : ℝ) * (1 / (n : ℝ)) = 1 := by
    field_simp [hn0]
    ring
  rw [profileHarm_eq_div, hden, div_one]
  field_simp [hn0]
  ring

/-- Right-endpoint value `h(1 / (n - 1)) = 0`. -/
theorem profileHarm_inv_sub_one (n : ℕ) : profileHarm n (1 / (n - 1 : ℝ)) = 0 := by
  simp [profileHarm_def]

/-- Left-endpoint value `f(0) = 1 - √n` for `n ≥ 3`. -/
@[simp]
theorem profileAuxRatio_zero {n : ℕ} (hn : 3 ≤ n) : profileAuxRatio n 0 = 1 - Real.sqrt n := by
  have hn3 : (3 : ℝ) ≤ n := three_le_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have h0_ne : (0 : ℝ) ≠ 1 / (n : ℝ) := (div_pos zero_lt_one hn_pos).ne
  simp only [profileAuxRatio_def, h0_ne, ↓reduceIte, profileQuad_zero hn, profileHarm_zero,
    zero_sub]
  have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
  nlinarith

/-- Diagonal value `f(1 / n) = -1 / 2`. -/
theorem profileAuxRatio_inv (n : ℕ) : profileAuxRatio n (1 / (n : ℝ)) = -(1 / 2 : ℝ) := by
  simp [profileAuxRatio_def]

/-- Right-endpoint value `f(1 / (n - 1)) = 1 - √(n / (n - 1))` for `n ≥ 3`. -/
theorem profileAuxRatio_inv_sub_one {n : ℕ} (hn : 3 ≤ n) :
    profileAuxRatio n (1 / (n - 1 : ℝ)) = 1 - Real.sqrt ((n : ℝ) / (n - 1 : ℝ)) := by
  have hn3 : (3 : ℝ) ≤ n := three_le_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn1_pos : (0 : ℝ) < n - 1 := by linarith
  have hb_ne : 1 / (n - 1 : ℝ) ≠ 1 / (n : ℝ) := (interval_bounds hn).2.ne'
  simp only [profileAuxRatio_def, hb_ne, ↓reduceIte, profileQuad_inv_sub_one hn,
    profileHarm_inv_sub_one, zero_sub, Real.sqrt_div hn_pos.le, Real.sqrt_mul hn_pos.le]
  have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  field_simp [hn_pos.ne', hn1_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne',
    (Real.sqrt_pos.mpr hn1_pos).ne']
  nlinarith

private lemma profileHarm_lt_inv_of_ne {n : ℕ} (hn : 3 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc 0 (1 / (n - 1 : ℝ))) (hx_ne : x ≠ 1 / (n : ℝ)) :
    profileHarm n x < 1 / (n : ℝ) := by
  have hn3 : (3 : ℝ) ≤ n := three_le_cast hn
  rw [← harmonicMean_tupleProfile hn hx, ← arithmeticMean_tupleProfile hn x]
  refine harmonicMean_lt_arithmeticMean_of_ne ?_ ?_
  · intro i
    rw [tupleProfile_def]
    split_ifs with hi
    · exact hx.1
    · rcases hx.2.eq_or_lt with rfl | hlt
      · have hn1 : (n - 1 : ℝ) ≠ 0 := by linarith
        rw [mul_one_div_cancel hn1, sub_self]
      · exact (one_sub_n_sub_one_pos hn hlt).le
  · refine ⟨⟨0, by omega⟩, ⟨n - 1, by omega⟩, ?_⟩
    have h0 : tupleProfile n x ⟨0, by omega⟩ = x := by
      rw [tupleProfile_def]
      split_ifs with h
      · rfl
      · simp at h
        omega
    have hlast : tupleProfile n x ⟨n - 1, by omega⟩ = 1 - (n - 1 : ℝ) * x := by
      rw [tupleProfile_def]
      split_ifs with h
      · simp at h
        omega
      · rfl
    rw [h0, hlast]
    intro heq
    apply hx_ne
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    field_simp [hn0]
    linarith

private lemma inv_lt_profileQuad_of_ne {n : ℕ} (hn : 3 ≤ n) (x : ℝ) (hx_ne : x ≠ 1 / (n : ℝ)) :
    1 / (n : ℝ) < profileQuad n x := by
  have hn3 : (3 : ℝ) ≤ n := three_le_cast hn
  rw [← arithmeticMean_tupleProfile hn x, ← quadraticMean_tupleProfile hn x]
  refine arithmeticMean_lt_quadraticMean_of_ne ⟨⟨0, by omega⟩, ⟨n - 1, by omega⟩, ?_⟩
  have h0 : tupleProfile n x ⟨0, by omega⟩ = x := by
    rw [tupleProfile_def]
    split_ifs with h
    · rfl
    · simp at h
      omega
  have hlast : tupleProfile n x ⟨n - 1, by omega⟩ = 1 - (n - 1 : ℝ) * x := by
    rw [tupleProfile_def]
    split_ifs with h
    · simp at h
      omega
    · rfl
  rw [h0, hlast]
  intro heq
  apply hx_ne
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  field_simp [hn0]
  linarith

/-- Relationship `(A_n - H_n) / (Q_n - H_n) = 1 / (1 - f(x))` along `tupleProfile n x` for
`x ∈ [0, 1 / (n - 1)]` with `x ≠ 1 / n`. -/
theorem meanDiffRatio_tupleProfile {n : ℕ} (hn : 3 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc 0 (1 / (n - 1 : ℝ))) (hx_ne : x ≠ 1 / (n : ℝ)) :
    meanDiffRatio (tupleProfile n x) = 1 / (1 - profileAuxRatio n x) := by
  have hH_lt : profileHarm n x < 1 / (n : ℝ) := profileHarm_lt_inv_of_ne hn hx hx_ne
  have hH_ne : profileHarm n x - 1 / (n : ℝ) ≠ 0 := by linarith
  have h1 : 1 - profileAuxRatio n x =
      (profileHarm n x - profileQuad n x) / (profileHarm n x - 1 / (n : ℝ)) := by
    simp only [profileAuxRatio_def, hx_ne, ↓reduceIte]
    rw [one_sub_div hH_ne]
    ring
  rw [meanDiffRatio_def, arithmeticMean_tupleProfile hn x, quadraticMean_tupleProfile hn x,
    harmonicMean_tupleProfile hn hx, h1, one_div_div,
    ← neg_div_neg_eq (1 / (n : ℝ) - profileHarm n x) (profileQuad n x - profileHarm n x),
    neg_sub, neg_sub]

/-! ### Derivatives of `profileQuad` and `profileHarm` -/

private lemma hasDerivAt_quadSum {n : ℕ} (x : ℝ) :
    HasDerivAt (fun t ↦ (n - 1 : ℝ) * t ^ 2 + (1 - (n - 1 : ℝ) * t) ^ 2)
      (2 * (n - 1 : ℝ) * (n * x - 1)) x := by
  have h1 : HasDerivAt (fun t ↦ (n - 1 : ℝ) * t ^ 2) ((n - 1 : ℝ) * (2 * x ^ 1)) x :=
    (hasDerivAt_pow 2 x).const_mul (n - 1 : ℝ)
  have h2_in : HasDerivAt (fun t ↦ 1 - (n - 1 : ℝ) * t) (-(n - 1 : ℝ)) x := by
    simpa using ((hasDerivAt_id x).const_mul (n - 1 : ℝ)).const_sub 1
  have h2 : HasDerivAt (fun t ↦ (1 - (n - 1 : ℝ) * t) ^ 2)
      ((2 : ℕ) * (1 - (n - 1 : ℝ) * x) ^ (2 - 1) * (-(n - 1 : ℝ))) x :=
    h2_in.pow 2
  convert h1.add h2 using 1
  ring

/-- `HasDerivAt` for `profileQuad n` at every `x : ℝ` when `n ≥ 3`. -/
theorem hasDerivAt_profileQuad {n : ℕ} (hn : 3 ≤ n) (x : ℝ) :
    HasDerivAt (profileQuad n)
      (((n - 1 : ℝ) * (n * x - 1)) / ((n - 1 : ℝ) * x ^ 2 + (1 - (n - 1 : ℝ) * x) ^ 2) *
        profileQuad n x) x := by
  have hn3 : (3 : ℝ) ≤ n := three_le_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hS_pos : 0 < (n - 1 : ℝ) * x ^ 2 + (1 - (n - 1 : ℝ) * x) ^ 2 := quadSum_pos hn x
  have harg : ((n - 1 : ℝ) * x ^ 2 + (1 - (n - 1 : ℝ) * x) ^ 2) / n ≠ 0 :=
    (div_pos hS_pos (by linarith)).ne'
  have hdiv : HasDerivAt (fun t ↦ ((n - 1 : ℝ) * t ^ 2 + (1 - (n - 1 : ℝ) * t) ^ 2) / n)
      (2 * (n - 1 : ℝ) * (n * x - 1) / n) x :=
    (hasDerivAt_quadSum x).div_const (n : ℝ)
  have hfn : profileQuad n = fun t ↦
      (((n - 1 : ℝ) * t ^ 2 + (1 - (n - 1 : ℝ) * t) ^ 2) / n) ^ (1 / (2 : ℝ)) := by
    ext t
    rw [profileQuad_def, Real.sqrt_eq_rpow]
  rw [hfn]
  convert hdiv.rpow_const (Or.inl harg) using 1
  have hq_ne : profileQuad n x ≠ 0 := (profileQuad_pos hn x).ne'
  have hq_sq : profileQuad n x ^ 2 =
      ((n - 1 : ℝ) * x ^ 2 + (1 - (n - 1 : ℝ) * x) ^ 2) / n := by
    rw [profileQuad_def, Real.sq_sqrt (div_nonneg hS_pos.le (by linarith))]
  have hrpow_inv : (((n - 1 : ℝ) * x ^ 2 + (1 - (n - 1 : ℝ) * x) ^ 2) / n) ^ (1 / (2 : ℝ) - 1) =
      (profileQuad n x)⁻¹ := by
    have hexp : (1 / (2 : ℝ) - 1) = -(1 / (2 : ℝ)) := by norm_num
    rw [hexp, Real.rpow_neg (div_nonneg hS_pos.le (by linarith)), ← Real.sqrt_eq_rpow,
      ← profileQuad_def]
  rw [hrpow_inv]
  field_simp [hn0, hS_pos.ne', hq_ne]
  rw [← Real.sqrt_eq_rpow, ← profileQuad_def, mul_assoc, ← sq, hq_sq]
  field_simp [hn0, hS_pos.ne']

/-- First derivative formula for `profileQuad n` when `n ≥ 3`. -/
theorem deriv_profileQuad {n : ℕ} (hn : 3 ≤ n) (x : ℝ) :
    deriv (profileQuad n) x =
      ((n - 1 : ℝ) * (n * x - 1)) / ((n - 1 : ℝ) * x ^ 2 + (1 - (n - 1 : ℝ) * x) ^ 2) *
        profileQuad n x :=
  (hasDerivAt_profileQuad hn x).deriv

/-- Second derivative formula for `profileQuad n` when `n ≥ 3`. -/
theorem secondDeriv_profileQuad {n : ℕ} (hn : 3 ≤ n) (x : ℝ) :
    deriv (deriv (profileQuad n)) x =
      ((n - 1 : ℝ) / ((n - 1 : ℝ) * x ^ 2 + (1 - (n - 1 : ℝ) * x) ^ 2) ^ 2) *
        profileQuad n x := by
  have hn3 : (3 : ℝ) ≤ n := three_le_cast hn
  have hS_pos : 0 < (n - 1 : ℝ) * x ^ 2 + (1 - (n - 1 : ℝ) * x) ^ 2 := quadSum_pos hn x
  have hfn : deriv (profileQuad n) = fun t ↦
      ((n - 1 : ℝ) * (n * t - 1)) / ((n - 1 : ℝ) * t ^ 2 + (1 - (n - 1 : ℝ) * t) ^ 2) *
        profileQuad n t := funext (deriv_profileQuad hn)
  rw [hfn]
  have hnum : HasDerivAt (fun t ↦ (n - 1 : ℝ) * (n * t - 1)) ((n - 1 : ℝ) * n) x := by
    simpa using (((hasDerivAt_id x).const_mul (n : ℝ)).sub_const 1).const_mul (n - 1 : ℝ)
  have hquot : HasDerivAt
      (fun t ↦ ((n - 1 : ℝ) * (n * t - 1)) /
        ((n - 1 : ℝ) * t ^ 2 + (1 - (n - 1 : ℝ) * t) ^ 2))
      (((n - 1 : ℝ) * n * ((n - 1 : ℝ) * x ^ 2 + (1 - (n - 1 : ℝ) * x) ^ 2) -
        (n - 1 : ℝ) * (n * x - 1) * (2 * (n - 1 : ℝ) * (n * x - 1))) /
        ((n - 1 : ℝ) * x ^ 2 + (1 - (n - 1 : ℝ) * x) ^ 2) ^ 2) x :=
    hnum.div (hasDerivAt_quadSum x) hS_pos.ne'
  refine (hquot.mul (hasDerivAt_profileQuad hn x)).deriv.trans ?_
  field_simp [hS_pos.ne']
  ring

private lemma hasDerivAt_profileHarm_aux {n : ℕ} (hn : 3 ≤ n) {x : ℝ}
    (hx : x ≤ 1 / (n - 1 : ℝ)) :
    HasDerivAt (profileHarm n)
      ((n : ℝ) * (n - 1 : ℝ) * (1 - (n - 2 : ℝ) * x) * (1 - n * x) /
        ((n - 1 : ℝ) - n * (n - 2 : ℝ) * x) ^ 2) x := by
  have hfn : profileHarm n = fun t ↦
      (n : ℝ) * t * (1 - (n - 1 : ℝ) * t) / ((n - 1 : ℝ) - n * (n - 2 : ℝ) * t) :=
    funext profileHarm_eq_div
  rw [hfn]
  have hnum1 : HasDerivAt (fun t ↦ (n : ℝ) * t) (n : ℝ) x := by
    simpa using (hasDerivAt_id x).const_mul (n : ℝ)
  have hnum2 : HasDerivAt (fun t ↦ 1 - (n - 1 : ℝ) * t) (-(n - 1 : ℝ)) x := by
    simpa using ((hasDerivAt_id x).const_mul (n - 1 : ℝ)).const_sub 1
  have hnum : HasDerivAt (fun t ↦ (n : ℝ) * t * (1 - (n - 1 : ℝ) * t))
      ((n : ℝ) * (1 - (n - 1 : ℝ) * x) + (n : ℝ) * x * (-(n - 1 : ℝ))) x :=
    hnum1.mul hnum2
  have hden : HasDerivAt (fun t ↦ (n - 1 : ℝ) - n * (n - 2 : ℝ) * t)
      (-((n : ℝ) * (n - 2 : ℝ))) x := by
    simpa using ((hasDerivAt_id x).const_mul ((n : ℝ) * (n - 2 : ℝ))).const_sub (n - 1 : ℝ)
  have hD_ne : (n - 1 : ℝ) - n * (n - 2 : ℝ) * x ≠ 0 := (harmDen_pos hn hx).ne'
  convert hnum.div hden hD_ne using 1
  field_simp [hD_ne]
  ring

private lemma deriv_profileHarm_eq {n : ℕ} (hn : 3 ≤ n) {x : ℝ}
    (hx : x ≤ 1 / (n - 1 : ℝ)) :
    deriv (profileHarm n) x =
      (n : ℝ) * (n - 1 : ℝ) * (1 - (n - 2 : ℝ) * x) * (1 - n * x) /
        ((n - 1 : ℝ) - n * (n - 2 : ℝ) * x) ^ 2 :=
  (hasDerivAt_profileHarm_aux hn hx).deriv

/-- First derivative formula for `profileHarm n` on `(0, 1 / (n - 1))` when `n ≥ 3`. -/
theorem deriv_profileHarm {n : ℕ} (hn : 3 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 (1 / (n - 1 : ℝ))) :
    deriv (profileHarm n) x =
      ((n - 1 : ℝ) * (1 - (n - 2 : ℝ) * x) * (1 - n * x)) /
        (x * ((n - 1 : ℝ) - n * (n - 2 : ℝ) * x) * (1 - (n - 1 : ℝ) * x)) *
        profileHarm n x := by
  have hy_pos : 0 < 1 - (n - 1 : ℝ) * x := one_sub_n_sub_one_pos hn hx.2
  have hD_pos : 0 < (n - 1 : ℝ) - n * (n - 2 : ℝ) * x := harmDen_pos hn hx.2.le
  rw [deriv_profileHarm_eq hn hx.2.le, profileHarm_eq_div]
  field_simp [hx.1.ne', hy_pos.ne', hD_pos.ne']

private lemma secondDeriv_profileHarm_eq {n : ℕ} (hn : 3 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 (1 / (n - 1 : ℝ))) :
    deriv (deriv (profileHarm n)) x =
      -2 * (n : ℝ) * (n - 1 : ℝ) / ((n - 1 : ℝ) - n * (n - 2 : ℝ) * x) ^ 3 := by
  have hD_pos : 0 < (n - 1 : ℝ) - n * (n - 2 : ℝ) * x := harmDen_pos hn hx.2.le
  have hev : deriv (profileHarm n) =ᶠ[nhds x] fun t ↦
      (n : ℝ) * (n - 1 : ℝ) * (1 - (n - 2 : ℝ) * t) * (1 - n * t) /
        ((n - 1 : ℝ) - n * (n - 2 : ℝ) * t) ^ 2 := by
    filter_upwards [Iio_mem_nhds hx.2] with t ht
    exact deriv_profileHarm_eq hn ht.le
  rw [hev.deriv_eq]
  have h1 : HasDerivAt (fun t ↦ 1 - (n - 2 : ℝ) * t) (-(n - 2 : ℝ)) x := by
    simpa using ((hasDerivAt_id x).const_mul (n - 2 : ℝ)).const_sub 1
  have h2 : HasDerivAt (fun t ↦ 1 - (n : ℝ) * t) (-(n : ℝ)) x := by
    simpa using ((hasDerivAt_id x).const_mul (n : ℝ)).const_sub 1
  have hnum : HasDerivAt
      (fun t ↦ (n : ℝ) * (n - 1 : ℝ) * (1 - (n - 2 : ℝ) * t) * (1 - n * t))
      ((n : ℝ) * (n - 1 : ℝ) * (-(n - 2 : ℝ) * (1 - n * x) +
        (1 - (n - 2 : ℝ) * x) * (-(n : ℝ)))) x := by
    simpa [mul_assoc] using (h1.mul h2).const_mul ((n : ℝ) * (n - 1 : ℝ))
  have hden_in : HasDerivAt (fun t ↦ (n - 1 : ℝ) - n * (n - 2 : ℝ) * t)
      (-((n : ℝ) * (n - 2 : ℝ))) x := by
    simpa using ((hasDerivAt_id x).const_mul ((n : ℝ) * (n - 2 : ℝ))).const_sub (n - 1 : ℝ)
  have hden : HasDerivAt (fun t ↦ ((n - 1 : ℝ) - n * (n - 2 : ℝ) * t) ^ 2)
      ((2 : ℕ) * ((n - 1 : ℝ) - n * (n - 2 : ℝ) * x) ^ (2 - 1) * (-((n : ℝ) * (n - 2 : ℝ)))) x :=
    hden_in.pow 2
  refine (hnum.div hden (pow_ne_zero 2 hD_pos.ne')).deriv.trans ?_
  field_simp [hD_pos.ne']
  ring

/-- Second derivative formula for `profileHarm n` on `(0, 1 / (n - 1))` when `n ≥ 3`. -/
theorem secondDeriv_profileHarm {n : ℕ} (hn : 3 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 (1 / (n - 1 : ℝ))) :
    deriv (deriv (profileHarm n)) x =
      -2 * (n - 1 : ℝ) * profileHarm n x /
        (x * ((n - 1 : ℝ) - n * (n - 2 : ℝ) * x) ^ 2 * (1 - (n - 1 : ℝ) * x)) := by
  have hy_pos : 0 < 1 - (n - 1 : ℝ) * x := one_sub_n_sub_one_pos hn hx.2
  have hD_pos : 0 < (n - 1 : ℝ) - n * (n - 2 : ℝ) * x := harmDen_pos hn hx.2.le
  rw [secondDeriv_profileHarm_eq hn hx, profileHarm_eq_div]
  field_simp [hx.1.ne', hy_pos.ne', hD_pos.ne']

/-- Counterexample at `n = 3`, `x = 1 / 3` showing that
`paperHarmSecondDerivExpr 3 (1 / 3) = -54 / 25` differs from the true second derivative
`deriv (deriv (profileHarm 3)) (1 / 3) = -12`. -/
theorem secondDeriv_profileHarm_three_one_third_ne_paper :
    deriv (deriv (profileHarm 3)) (1 / 3) = -12 ∧
      paperHarmSecondDerivExpr 3 (1 / 3) = -54 / 25 ∧
      deriv (deriv (profileHarm 3)) (1 / 3) ≠ paperHarmSecondDerivExpr 3 (1 / 3) := by
  have hx : (1 / 3 : ℝ) ∈ Set.Ioo 0 (1 / ((3 : ℕ) - 1 : ℝ)) := by norm_num
  have h3 : (1 / 3 : ℝ) = 1 / ((3 : ℕ) : ℝ) := by norm_num
  have htrue : deriv (deriv (profileHarm 3)) (1 / 3) = -12 := by
    rw [secondDeriv_profileHarm (by decide) hx, h3, profileHarm_inv (by decide)]
    norm_num
  have hpaper : paperHarmSecondDerivExpr 3 (1 / 3) = -54 / 25 := by
    rw [paperHarmSecondDerivExpr_def, h3, profileHarm_inv (by decide)]
    norm_num
  refine ⟨htrue, hpaper, ?_⟩
  rw [htrue, hpaper]
  norm_num

/-! ### Smooth extension and strict monotonicity of `q' / h'` -/

private noncomputable def derivRatioSmooth (n : ℕ) (x : ℝ) : ℝ :=
  -(((n - 1 : ℝ) - n * (n - 2 : ℝ) * x) ^ 2 * profileQuad n x) /
    ((n : ℝ) * ((n - 1 : ℝ) * x ^ 2 + (1 - (n - 1 : ℝ) * x) ^ 2) * (1 - (n - 2 : ℝ) * x))

private lemma derivRatioSmooth_inv {n : ℕ} (hn : 3 ≤ n) :
    derivRatioSmooth n (1 / (n : ℝ)) = -(1 / 2 : ℝ) := by
  have hn3 : (3 : ℝ) ≤ n := three_le_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hq : profileQuad n (1 / (n : ℝ)) = 1 / (n : ℝ) := profileQuad_inv hn
  have hS : (n - 1 : ℝ) * (1 / (n : ℝ)) ^ 2 + (1 - (n - 1 : ℝ) * (1 / (n : ℝ))) ^ 2 =
      1 / (n : ℝ) := by
    field_simp [hn0]
    ring
  have hD : (n - 1 : ℝ) - n * (n - 2 : ℝ) * (1 / (n : ℝ)) = 1 := by
    field_simp [hn0]
    ring
  have h2 : 1 - (n - 2 : ℝ) * (1 / (n : ℝ)) = 2 / (n : ℝ) := by
    field_simp [hn0]
    ring
  rw [derivRatioSmooth, hq, hS, hD, h2]
  field_simp [hn0]

/-- Closed-form expression for `deriv (profileQuad n) x / deriv (profileHarm n) x` on
`(0, 1 / (n - 1)) \ {1 / n}` when `n ≥ 3`. -/
theorem deriv_profileQuad_div_deriv_profileHarm_eq {n : ℕ} (hn : 3 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 (1 / (n - 1 : ℝ))) (hx_ne : x ≠ 1 / (n : ℝ)) :
    deriv (profileQuad n) x / deriv (profileHarm n) x =
      -(((n - 1 : ℝ) - n * (n - 2 : ℝ) * x) ^ 2 * profileQuad n x) /
        ((n : ℝ) * ((n - 1 : ℝ) * x ^ 2 + (1 - (n - 1 : ℝ) * x) ^ 2) * (1 - (n - 2 : ℝ) * x)) := by
  have hn3 : (3 : ℝ) ≤ n := three_le_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1_ne : (n - 1 : ℝ) ≠ 0 := by linarith
  have hS_ne : (n - 1 : ℝ) * x ^ 2 + (1 - (n - 1 : ℝ) * x) ^ 2 ≠ 0 := (quadSum_pos hn x).ne'
  have hD_ne : (n - 1 : ℝ) - n * (n - 2 : ℝ) * x ≠ 0 := (harmDen_pos hn hx.2.le).ne'
  have h2_ne : 1 - (n - 2 : ℝ) * x ≠ 0 := (one_sub_n_sub_two_pos hn hx.2.le).ne'
  have hnx_ne : 1 - (n : ℝ) * x ≠ 0 := by
    intro h
    apply hx_ne
    field_simp [hn0]
    linarith
  rw [deriv_profileQuad hn x, deriv_profileHarm_eq hn hx.2.le]
  field_simp [hn0, hn1_ne, hS_ne, hD_ne, h2_ne, hnx_ne]
  ring

private lemma continuousOn_profileQuad (n : ℕ) : ContinuousOn (profileQuad n) Set.univ := by
  have hcont : Continuous (profileQuad n) := by
    unfold profileQuad
    fun_prop
  exact hcont.continuousOn

private lemma continuousOn_derivRatioSmooth {n : ℕ} (hn : 3 ≤ n) :
    ContinuousOn (derivRatioSmooth n) (Set.Icc 0 (1 / (n - 1 : ℝ))) := by
  have hn3 : (3 : ℝ) ≤ n := three_le_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  unfold derivRatioSmooth
  refine ContinuousOn.div ?_ ?_ ?_
  · refine (Continuous.continuousOn ?_).neg
    unfold profileQuad
    fun_prop
  · refine Continuous.continuousOn ?_
    fun_prop
  · intro x hx
    exact mul_ne_zero (mul_ne_zero hn0 (quadSum_pos hn x).ne')
      (one_sub_n_sub_two_pos hn hx.2).ne'

private lemma hasDerivAt_derivRatioSmooth {n : ℕ} (hn : 3 ≤ n) {x : ℝ}
    (hx : x ≤ 1 / (n - 1 : ℝ)) :
    HasDerivAt (derivRatioSmooth n)
      ((((n - 1 : ℝ) - n * (n - 2 : ℝ) * x) *
        ((n - 3 : ℝ) - (n ^ 2 - 6 * n + 6 : ℝ) * x) * profileQuad n x) /
        ((n : ℝ) * ((n - 1 : ℝ) * x ^ 2 + (1 - (n - 1 : ℝ) * x) ^ 2) ^ 2 *
          (1 - (n - 2 : ℝ) * x) ^ 2)) x := by
  have hn3 : (3 : ℝ) ≤ n := three_le_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hS_ne : (n - 1 : ℝ) * x ^ 2 + (1 - (n - 1 : ℝ) * x) ^ 2 ≠ 0 := (quadSum_pos hn x).ne'
  have h2_ne : 1 - (n - 2 : ℝ) * x ≠ 0 := (one_sub_n_sub_two_pos hn hx).ne'
  have hq_ne : profileQuad n x ≠ 0 := (profileQuad_pos hn x).ne'
  have hD_in : HasDerivAt (fun t ↦ (n - 1 : ℝ) - n * (n - 2 : ℝ) * t)
      (-((n : ℝ) * (n - 2 : ℝ))) x := by
    simpa using ((hasDerivAt_id x).const_mul ((n : ℝ) * (n - 2 : ℝ))).const_sub (n - 1 : ℝ)
  have hD2 : HasDerivAt (fun t ↦ ((n - 1 : ℝ) - n * (n - 2 : ℝ) * t) ^ 2)
      ((2 : ℕ) * ((n - 1 : ℝ) - n * (n - 2 : ℝ) * x) ^ (2 - 1) * (-((n : ℝ) * (n - 2 : ℝ)))) x :=
    hD_in.pow 2
  have hnum : HasDerivAt
      (fun t ↦ -(((n - 1 : ℝ) - n * (n - 2 : ℝ) * t) ^ 2 * profileQuad n t))
      (-(((2 : ℕ) * ((n - 1 : ℝ) - n * (n - 2 : ℝ) * x) ^ (2 - 1) * (-((n : ℝ) * (n - 2 : ℝ)))) *
        profileQuad n x + ((n - 1 : ℝ) - n * (n - 2 : ℝ) * x) ^ 2 *
        (((n - 1 : ℝ) * (n * x - 1)) / ((n - 1 : ℝ) * x ^ 2 + (1 - (n - 1 : ℝ) * x) ^ 2) *
          profileQuad n x))) x :=
    (hD2.mul (hasDerivAt_profileQuad hn x)).neg
  have h2_in : HasDerivAt (fun t ↦ 1 - (n - 2 : ℝ) * t) (-(n - 2 : ℝ)) x := by
    simpa using ((hasDerivAt_id x).const_mul (n - 2 : ℝ)).const_sub 1
  have hden : HasDerivAt
      (fun t ↦ (n : ℝ) * ((n - 1 : ℝ) * t ^ 2 + (1 - (n - 1 : ℝ) * t) ^ 2) *
        (1 - (n - 2 : ℝ) * t))
      (((n : ℝ) * (2 * (n - 1 : ℝ) * (n * x - 1))) * (1 - (n - 2 : ℝ) * x) +
        (n : ℝ) * ((n - 1 : ℝ) * x ^ 2 + (1 - (n - 1 : ℝ) * x) ^ 2) * (-(n - 2 : ℝ))) x :=
    ((hasDerivAt_quadSum x).const_mul (n : ℝ)).mul h2_in
  have hden_ne : (n : ℝ) * ((n - 1 : ℝ) * x ^ 2 + (1 - (n - 1 : ℝ) * x) ^ 2) *
      (1 - (n - 2 : ℝ) * x) ≠ 0 := mul_ne_zero (mul_ne_zero hn0 hS_ne) h2_ne
  unfold derivRatioSmooth
  convert hnum.div hden hden_ne using 1
  field_simp [hn0, hS_ne, h2_ne, hq_ne]
  ring

private lemma strictMonoOn_derivRatioSmooth {n : ℕ} (hn : 3 ≤ n) :
    StrictMonoOn (derivRatioSmooth n) (Set.Icc 0 (1 / (n - 1 : ℝ))) := by
  have hn3 : (3 : ℝ) ≤ n := three_le_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1_pos : (0 : ℝ) < n - 1 := by linarith
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / (n - 1 : ℝ)))
    (continuousOn_derivRatioSmooth hn) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_derivRatioSmooth hn hx.2.le).deriv]
  have hD_pos : 0 < (n - 1 : ℝ) - n * (n - 2 : ℝ) * x := harmDen_pos hn hx.2.le
  have hq_pos : 0 < profileQuad n x := profileQuad_pos hn x
  have hS_pos : 0 < (n - 1 : ℝ) * x ^ 2 + (1 - (n - 1 : ℝ) * x) ^ 2 := quadSum_pos hn x
  have h2_pos : 0 < 1 - (n - 2 : ℝ) * x := one_sub_n_sub_two_pos hn hx.2.le
  have hquad_pos : 0 < (n - 3 : ℝ) - (n ^ 2 - 6 * n + 6 : ℝ) * x := by
    by_cases hcoeff : (n ^ 2 - 6 * n + 6 : ℝ) ≤ 0
    · nlinarith [hx.1]
    · push Not at hcoeff
      have hmul : (n ^ 2 - 6 * n + 6 : ℝ) * x <
          (n ^ 2 - 6 * n + 6 : ℝ) * (1 / (n - 1 : ℝ)) :=
        mul_lt_mul_of_pos_left hx.2 hcoeff
      have hbound : (n ^ 2 - 6 * n + 6 : ℝ) * (1 / (n - 1 : ℝ)) < (n - 3 : ℝ) := by
        rw [mul_one_div, div_lt_iff₀ hn1_pos]
        nlinarith
      linarith
  exact div_pos (mul_pos (mul_pos hD_pos hquad_pos) hq_pos)
    (mul_pos (mul_pos hn0 (sq_pos_of_pos hS_pos)) (sq_pos_of_pos h2_pos))

/-- Strict monotonicity of `q'(x) / h'(x)` on `(0, 1 / n)` when `n ≥ 3`. -/
theorem strictMonoOn_deriv_profileQuad_div_left {n : ℕ} (hn : 3 ≤ n) :
    StrictMonoOn (fun x ↦ deriv (profileQuad n) x / deriv (profileHarm n) x)
      (Set.Ioo 0 (1 / (n : ℝ))) := by
  have hb := interval_bounds hn
  intro x hx y hy hxy
  have hx_oo : x ∈ Set.Ioo 0 (1 / (n - 1 : ℝ)) := ⟨hx.1, hx.2.trans hb.2⟩
  have hy_oo : y ∈ Set.Ioo 0 (1 / (n - 1 : ℝ)) := ⟨hy.1, hy.2.trans hb.2⟩
  dsimp only
  rw [deriv_profileQuad_div_deriv_profileHarm_eq hn hx_oo hx.2.ne,
    deriv_profileQuad_div_deriv_profileHarm_eq hn hy_oo hy.2.ne]
  exact strictMonoOn_derivRatioSmooth hn (Set.Ioo_subset_Icc_self hx_oo)
    (Set.Ioo_subset_Icc_self hy_oo) hxy

/-- Strict monotonicity of `q'(x) / h'(x)` on `(1 / n, 1 / (n - 1))` when `n ≥ 3`. -/
theorem strictMonoOn_deriv_profileQuad_div_right {n : ℕ} (hn : 3 ≤ n) :
    StrictMonoOn (fun x ↦ deriv (profileQuad n) x / deriv (profileHarm n) x)
      (Set.Ioo (1 / (n : ℝ)) (1 / (n - 1 : ℝ))) := by
  have hb := interval_bounds hn
  intro x hx y hy hxy
  have hx_oo : x ∈ Set.Ioo 0 (1 / (n - 1 : ℝ)) := ⟨hb.1.trans hx.1, hx.2⟩
  have hy_oo : y ∈ Set.Ioo 0 (1 / (n - 1 : ℝ)) := ⟨hb.1.trans hy.1, hy.2⟩
  dsimp only
  rw [deriv_profileQuad_div_deriv_profileHarm_eq hn hx_oo hx.1.ne',
    deriv_profileQuad_div_deriv_profileHarm_eq hn hy_oo hy.1.ne']
  exact strictMonoOn_derivRatioSmooth hn (Set.Ioo_subset_Icc_self hx_oo)
    (Set.Ioo_subset_Icc_self hy_oo) hxy

/-! ### Monotone l'Hôpital rule and sharp bounds for `profileAuxRatio` -/

private lemma continuousOn_profileHarm {n : ℕ} (hn : 3 ≤ n) :
    ContinuousOn (profileHarm n) (Set.Icc 0 (1 / (n - 1 : ℝ))) := by
  have hfn : profileHarm n = fun t ↦
      (n : ℝ) * t * (1 - (n - 1 : ℝ) * t) / ((n - 1 : ℝ) - n * (n - 2 : ℝ) * t) :=
    funext profileHarm_eq_div
  rw [hfn]
  refine ContinuousOn.div (Continuous.continuousOn (by fun_prop))
    (Continuous.continuousOn (by fun_prop)) fun x hx ↦ (harmDen_pos hn hx.2).ne'

private lemma continuousOn_profileAuxRatio {n : ℕ} (hn : 3 ≤ n) :
    ContinuousOn (profileAuxRatio n) (Set.Icc 0 (1 / (n - 1 : ℝ))) := by
  have hb := interval_bounds hn
  have hfc : ContinuousOn (fun t ↦ profileQuad n t - 1 / (n : ℝ))
      (Set.Icc 0 (1 / (n - 1 : ℝ))) :=
    ((continuousOn_profileQuad n).mono (Set.subset_univ _)).sub continuousOn_const
  have hgc : ContinuousOn (fun t ↦ profileHarm n t - 1 / (n : ℝ))
      (Set.Icc 0 (1 / (n - 1 : ℝ))) :=
    (continuousOn_profileHarm hn).sub continuousOn_const
  have hfd : DifferentiableOn ℝ (fun t ↦ profileQuad n t - 1 / (n : ℝ))
      (Set.Ioo 0 (1 / (n - 1 : ℝ))) := fun t _ ↦
    ((hasDerivAt_profileQuad hn t).sub_const _).differentiableAt.differentiableWithinAt
  have hgd : DifferentiableOn ℝ (fun t ↦ profileHarm n t - 1 / (n : ℝ))
      (Set.Ioo 0 (1 / (n - 1 : ℝ))) := fun t ht ↦
    ((hasDerivAt_profileHarm_aux hn ht.2.le).sub_const _).differentiableAt.differentiableWithinAt
  intro x hx
  by_cases hxm : x = 1 / (n : ℝ)
  · subst hxm
    have hm_mem : 1 / (n : ℝ) ∈ Set.Ioo 0 (1 / (n - 1 : ℝ)) := ⟨hb.1, hb.2⟩
    have hm_cc : 1 / (n : ℝ) ∈ Set.Icc 0 (1 / (n - 1 : ℝ)) := Set.Ioo_subset_Icc_self hm_mem
    have hcont_R : ContinuousWithinAt (derivRatioSmooth n) (Set.Icc 0 (1 / (n - 1 : ℝ)))
        (1 / (n : ℝ)) := continuousOn_derivRatioSmooth hn _ hm_cc
    rw [Metric.continuousWithinAt_iff] at hcont_R ⊢
    intro ε hε
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hcont_R ε hε
    set δ := min δ₁ (min (1 / (n : ℝ)) (1 / (n - 1 : ℝ) - 1 / (n : ℝ)))
    have hδ_pos : 0 < δ := lt_min hδ₁_pos (lt_min hb.1 (by linarith [hb.2]))
    refine ⟨δ, hδ_pos, fun y hy hydist ↦ ?_⟩
    by_cases hym : y = 1 / (n : ℝ)
    · simp [hym, hε]
    · have hy_oo : y ∈ Set.Ioo 0 (1 / (n - 1 : ℝ)) := by
        rw [Real.dist_eq, abs_lt] at hydist
        have hd1 : δ ≤ 1 / (n : ℝ) :=
          (min_le_right _ _).trans (min_le_left (1 / (n : ℝ)) _)
        have hd2 : δ ≤ 1 / (n - 1 : ℝ) - 1 / (n : ℝ) :=
          (min_le_right _ _).trans (min_le_right (1 / (n : ℝ)) _)
        exact ⟨by linarith, by linarith⟩
      have hfm : profileQuad n (1 / (n : ℝ)) - 1 / (n : ℝ) = 0 := by
        rw [profileQuad_inv hn, sub_self]
      have hgm : profileHarm n (1 / (n : ℝ)) - 1 / (n : ℝ) = 0 := by
        rw [profileHarm_inv hn, sub_self]
      have hgy_ne : profileHarm n y - 1 / (n : ℝ) ≠ 0 :=
        (sub_neg.mpr (profileHarm_lt_inv_of_ne hn hy hym)).ne
      have hcmvt : ∃ ξ ∈ Set.Ioo 0 (1 / (n - 1 : ℝ)),
          dist ξ (1 / (n : ℝ)) < δ₁ ∧
          profileAuxRatio n y = derivRatioSmooth n ξ := by
        rcases lt_or_gt_of_ne hym with hlt | hgt
        · obtain ⟨ξ, hξ, hratio⟩ := exists_ratio_deriv_eq_ratio_slope
            (fun t ↦ profileQuad n t - 1 / (n : ℝ)) hlt
            (hfc.mono (Set.Icc_subset_Icc hy.1 hb.2.le))
            (hfd.mono (Set.Ioo_subset_Ioo hy.1 hb.2.le))
            (fun t ↦ profileHarm n t - 1 / (n : ℝ))
            (hgc.mono (Set.Icc_subset_Icc hy.1 hb.2.le))
            (hgd.mono (Set.Ioo_subset_Ioo hy.1 hb.2.le))
          have hξ_oo : ξ ∈ Set.Ioo 0 (1 / (n - 1 : ℝ)) := ⟨hy.1.trans_lt hξ.1, hξ.2.trans hb.2⟩
          have hg'_ne : deriv (fun t ↦ profileHarm n t - 1 / (n : ℝ)) ξ ≠ 0 := by
            rw [deriv_sub_const, deriv_profileHarm_eq hn hξ_oo.2.le]
            have hn3 : (3 : ℝ) ≤ n := three_le_cast hn
            have hnx_pos : 0 < 1 - (n : ℝ) * ξ := by
              have hmul : (n : ℝ) * ξ < (n : ℝ) * (1 / (n : ℝ)) :=
                mul_lt_mul_of_pos_left hξ.2 (by linarith)
              rw [mul_one_div_cancel (by linarith : (n : ℝ) ≠ 0)] at hmul
              linarith
            exact (div_pos (mul_pos (mul_pos (mul_pos (by linarith) (by linarith))
              (one_sub_n_sub_two_pos hn hξ_oo.2.le)) hnx_pos)
              (sq_pos_of_pos (harmDen_pos hn hξ_oo.2.le))).ne'
          refine ⟨ξ, hξ_oo, ?_, ?_⟩
          · rw [Real.dist_eq, abs_lt] at hydist ⊢
            have hd1 : δ ≤ δ₁ := min_le_left _ _
            exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
          · simp only [profileAuxRatio_def, hym, ↓reduceIte]
            rw [hfm, hgm, zero_sub, zero_sub, neg_mul, neg_mul, neg_inj] at hratio
            have h1 : (profileQuad n y - 1 / (n : ℝ)) / (profileHarm n y - 1 / (n : ℝ)) =
                deriv (fun t ↦ profileQuad n t - 1 / (n : ℝ)) ξ /
                  deriv (fun t ↦ profileHarm n t - 1 / (n : ℝ)) ξ := by
              rw [div_eq_div_iff hgy_ne hg'_ne]
              exact hratio.symm.trans (mul_comm _ _)
            rw [h1, deriv_sub_const, deriv_sub_const,
              deriv_profileQuad_div_deriv_profileHarm_eq hn hξ_oo hξ.2.ne, derivRatioSmooth]
        · obtain ⟨ξ, hξ, hratio⟩ := exists_ratio_deriv_eq_ratio_slope
            (fun t ↦ profileQuad n t - 1 / (n : ℝ)) hgt
            (hfc.mono (Set.Icc_subset_Icc hb.1.le hy.2))
            (hfd.mono (Set.Ioo_subset_Ioo hb.1.le hy.2))
            (fun t ↦ profileHarm n t - 1 / (n : ℝ))
            (hgc.mono (Set.Icc_subset_Icc hb.1.le hy.2))
            (hgd.mono (Set.Ioo_subset_Ioo hb.1.le hy.2))
          have hξ_oo : ξ ∈ Set.Ioo 0 (1 / (n - 1 : ℝ)) := ⟨hb.1.trans hξ.1, hξ.2.trans_le hy.2⟩
          have hg'_ne : deriv (fun t ↦ profileHarm n t - 1 / (n : ℝ)) ξ ≠ 0 := by
            rw [deriv_sub_const, deriv_profileHarm_eq hn hξ_oo.2.le]
            have hn3 : (3 : ℝ) ≤ n := three_le_cast hn
            have hnx_neg : 1 - (n : ℝ) * ξ < 0 := by
              have hmul : (n : ℝ) * (1 / (n : ℝ)) < (n : ℝ) * ξ :=
                mul_lt_mul_of_pos_left hξ.1 (by linarith)
              rw [mul_one_div_cancel (by linarith : (n : ℝ) ≠ 0)] at hmul
              linarith
            exact (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos (mul_pos (by linarith)
              (by linarith)) (one_sub_n_sub_two_pos hn hξ_oo.2.le)) hnx_neg)
              (sq_pos_of_pos (harmDen_pos hn hξ_oo.2.le))).ne
          refine ⟨ξ, hξ_oo, ?_, ?_⟩
          · rw [Real.dist_eq, abs_lt] at hydist ⊢
            have hd1 : δ ≤ δ₁ := min_le_left _ _
            exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
          · simp only [profileAuxRatio_def, hym, ↓reduceIte]
            rw [hfm, hgm, sub_zero, sub_zero] at hratio
            have h1 : (profileQuad n y - 1 / (n : ℝ)) / (profileHarm n y - 1 / (n : ℝ)) =
                deriv (fun t ↦ profileQuad n t - 1 / (n : ℝ)) ξ /
                  deriv (fun t ↦ profileHarm n t - 1 / (n : ℝ)) ξ := by
              rw [div_eq_div_iff hgy_ne hg'_ne]
              exact hratio.symm.trans (mul_comm _ _)
            rw [h1, deriv_sub_const, deriv_sub_const,
              deriv_profileQuad_div_deriv_profileHarm_eq hn hξ_oo hξ.1.ne', derivRatioSmooth]
      obtain ⟨ξ, hξ_oo, hξ_dist, hval⟩ := hcmvt
      rw [hval, profileAuxRatio_inv n, ← derivRatioSmooth_inv hn]
      exact hδ₁ (Set.Ioo_subset_Icc_self hξ_oo) hξ_dist
  · have hgx_ne : profileHarm n x - 1 / (n : ℝ) ≠ 0 :=
      (sub_neg.mpr (profileHarm_lt_inv_of_ne hn hx hxm)).ne
    have hcont_div : ContinuousWithinAt
        (fun t ↦ (profileQuad n t - 1 / (n : ℝ)) / (profileHarm n t - 1 / (n : ℝ)))
        (Set.Icc 0 (1 / (n - 1 : ℝ))) x :=
      (hfc x hx).div (hgc x hx) hgx_ne
    refine hcont_div.congr_of_eventuallyEq ?_
      (by simp only [profileAuxRatio_def, hxm, ↓reduceIte])
    filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hxm)] with t ht
    simp only [profileAuxRatio_def, ht, ↓reduceIte]

/-- **Strict monotonicity of the auxiliary profile ratio (Lemma 2.3)**: for `n ≥ 3`,
`profileAuxRatio n` is strictly increasing on `[0, 1 / (n - 1)]`. -/
theorem strictMonoOn_profileAuxRatio {n : ℕ} (hn : 3 ≤ n) :
    StrictMonoOn (profileAuxRatio n) (Set.Icc 0 (1 / (n - 1 : ℝ))) := by
  have hn3 : (3 : ℝ) ≤ n := three_le_cast hn
  have hb := interval_bounds hn
  let f : ℝ → ℝ := fun t ↦ profileQuad n t - 1 / (n : ℝ)
  let g : ℝ → ℝ := fun t ↦ profileHarm n t - 1 / (n : ℝ)
  have hfc : ContinuousOn f (Set.Icc 0 (1 / (n - 1 : ℝ))) :=
    ((continuousOn_profileQuad n).mono (Set.subset_univ _)).sub continuousOn_const
  have hgc : ContinuousOn g (Set.Icc 0 (1 / (n - 1 : ℝ))) :=
    (continuousOn_profileHarm hn).sub continuousOn_const
  have hfd : DifferentiableOn ℝ f (Set.Ioo 0 (1 / (n - 1 : ℝ))) := fun t _ ↦
    ((hasDerivAt_profileQuad hn t).sub_const _).differentiableAt.differentiableWithinAt
  have hgd : DifferentiableOn ℝ g (Set.Ioo 0 (1 / (n - 1 : ℝ))) := fun t ht ↦
    ((hasDerivAt_profileHarm_aux hn ht.2.le).sub_const _).differentiableAt.differentiableWithinAt
  have hfm : f (1 / (n : ℝ)) = 0 := by
    change profileQuad n (1 / (n : ℝ)) - 1 / (n : ℝ) = 0
    rw [profileQuad_inv hn, sub_self]
  have hgm : g (1 / (n : ℝ)) = 0 := by
    change profileHarm n (1 / (n : ℝ)) - 1 / (n : ℝ) = 0
    rw [profileHarm_inv hn, sub_self]
  have hg'_left : ∀ t ∈ Set.Ioo 0 (1 / (n : ℝ)), deriv g t ≠ 0 := by
    intro t ht
    have ht_le : t ≤ 1 / (n - 1 : ℝ) := ht.2.le.trans hb.2.le
    rw [show deriv g t = deriv (profileHarm n) t from deriv_sub_const (1 / (n : ℝ)),
      deriv_profileHarm_eq hn ht_le]
    have hnx_pos : 0 < 1 - (n : ℝ) * t := by
      have hmul : (n : ℝ) * t < (n : ℝ) * (1 / (n : ℝ)) :=
        mul_lt_mul_of_pos_left ht.2 (by linarith)
      rw [mul_one_div_cancel (by linarith : (n : ℝ) ≠ 0)] at hmul
      linarith
    exact (div_pos (mul_pos (mul_pos (mul_pos (by linarith) (by linarith))
      (one_sub_n_sub_two_pos hn ht_le)) hnx_pos)
      (sq_pos_of_pos (harmDen_pos hn ht_le))).ne'
  have hg'_right : ∀ t ∈ Set.Ioo (1 / (n : ℝ)) (1 / (n - 1 : ℝ)), deriv g t ≠ 0 := by
    intro t ht
    rw [show deriv g t = deriv (profileHarm n) t from deriv_sub_const (1 / (n : ℝ)),
      deriv_profileHarm_eq hn ht.2.le]
    have hnx_neg : 1 - (n : ℝ) * t < 0 := by
      have hmul : (n : ℝ) * (1 / (n : ℝ)) < (n : ℝ) * t :=
        mul_lt_mul_of_pos_left ht.1 (by linarith)
      rw [mul_one_div_cancel (by linarith : (n : ℝ) ≠ 0)] at hmul
      linarith
    exact (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos (mul_pos (by linarith)
      (by linarith)) (one_sub_n_sub_two_pos hn ht.2.le)) hnx_neg)
      (sq_pos_of_pos (harmDen_pos hn ht.2.le))).ne
  have hmono_left_oo : StrictMonoOn (profileAuxRatio n) (Set.Ioo 0 (1 / (n : ℝ))) := by
    have hdiv := PaperLib.Real.strictMonoOn_div_of_deriv_div_right
      (hfc.mono (Set.Icc_subset_Icc_right hb.2.le))
      (hgc.mono (Set.Icc_subset_Icc_right hb.2.le))
      (hfd.mono (Set.Ioo_subset_Ioo_right hb.2.le))
      (hgd.mono (Set.Ioo_subset_Ioo_right hb.2.le))
      hg'_left hfm hgm (by simpa [f, g, deriv_sub_const] using
        strictMonoOn_deriv_profileQuad_div_left hn)
    intro x hx y hy hxy
    simp only [profileAuxRatio_def, hx.2.ne, hy.2.ne, ↓reduceIte]
    exact hdiv hx hy hxy
  have hmono_right_oo : StrictMonoOn (profileAuxRatio n)
      (Set.Ioo (1 / (n : ℝ)) (1 / (n - 1 : ℝ))) := by
    have hdiv := PaperLib.Real.strictMonoOn_div_of_deriv_div
      (hfc.mono (Set.Icc_subset_Icc_left hb.1.le))
      (hgc.mono (Set.Icc_subset_Icc_left hb.1.le))
      (hfd.mono (Set.Ioo_subset_Ioo_left hb.1.le))
      (hgd.mono (Set.Ioo_subset_Ioo_left hb.1.le))
      hg'_right hfm hgm (by simpa [f, g, deriv_sub_const] using
        strictMonoOn_deriv_profileQuad_div_right hn)
    intro x hx y hy hxy
    simp only [profileAuxRatio_def, hx.1.ne', hy.1.ne', ↓reduceIte]
    exact hdiv hx hy hxy
  have hcont := continuousOn_profileAuxRatio hn
  have hmono_left_cc : StrictMonoOn (profileAuxRatio n) (Set.Icc 0 (1 / (n : ℝ))) :=
    PaperLib.Real.strictMonoOn_Icc_of_strictMonoOn_Ioo hmono_left_oo
      (hcont.mono (Set.Icc_subset_Icc_right hb.2.le) _ (Set.left_mem_Icc.mpr hb.1.le))
      (hcont.mono (Set.Icc_subset_Icc_right hb.2.le) _ (Set.right_mem_Icc.mpr hb.1.le))
  have hmono_right_cc : StrictMonoOn (profileAuxRatio n)
      (Set.Icc (1 / (n : ℝ)) (1 / (n - 1 : ℝ))) :=
    PaperLib.Real.strictMonoOn_Icc_of_strictMonoOn_Ioo hmono_right_oo
      (hcont.mono (Set.Icc_subset_Icc_left hb.1.le) _ (Set.left_mem_Icc.mpr hb.2.le))
      (hcont.mono (Set.Icc_subset_Icc_left hb.1.le) _ (Set.right_mem_Icc.mpr hb.2.le))
  intro x hx y hy hxy
  rcases le_total x (1 / (n : ℝ)) with hxm | hmx
  · rcases le_total y (1 / (n : ℝ)) with hym | hmy
    · exact hmono_left_cc ⟨hx.1, hxm⟩ ⟨hy.1, hym⟩ hxy
    · rcases hxm.eq_or_lt with rfl | hx_lt
      · exact hmono_right_cc (Set.left_mem_Icc.mpr hb.2.le) ⟨hmy, hy.2⟩ hxy
      · exact (hmono_left_cc ⟨hx.1, hxm⟩ (Set.right_mem_Icc.mpr hb.1.le) hx_lt).trans_le
          (hmono_right_cc.monotoneOn (Set.left_mem_Icc.mpr hb.2.le) ⟨hmy, hy.2⟩ hmy)
  · exact hmono_right_cc ⟨hmx, hx.2⟩ ⟨hmx.trans hxy.le, hy.2⟩ hxy

/-- Sharp endpoint bounds `1 - √n ≤ profileAuxRatio n x ≤ 1 - √(n / (n - 1))` on
`x ∈ [0, 1 / (n - 1)]` for `n ≥ 3`. -/
theorem profileAuxRatio_bounds {n : ℕ} (hn : 3 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc 0 (1 / (n - 1 : ℝ))) :
    1 - Real.sqrt n ≤ profileAuxRatio n x ∧
      profileAuxRatio n x ≤ 1 - Real.sqrt ((n : ℝ) / (n - 1 : ℝ)) := by
  have hb := interval_bounds hn
  have h0b : (0 : ℝ) ≤ 1 / (n - 1 : ℝ) := hb.1.le.trans hb.2.le
  have hmono := strictMonoOn_profileAuxRatio hn
  rw [← profileAuxRatio_zero hn, ← profileAuxRatio_inv_sub_one hn]
  exact ⟨hmono.monotoneOn (Set.left_mem_Icc.mpr h0b) hx hx.1,
    hmono.monotoneOn hx (Set.right_mem_Icc.mpr h0b) hx.2⟩

/-- Strict interior bounds `1 / √n < 1 / (1 - profileAuxRatio n x) < √((n - 1) / n)` for
`x ∈ (0, 1 / (n - 1))` and `n ≥ 3`. -/
theorem one_div_one_sub_profileAuxRatio_bounds {n : ℕ} (hn : 3 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 (1 / (n - 1 : ℝ))) :
    1 / Real.sqrt n < 1 / (1 - profileAuxRatio n x) ∧
      1 / (1 - profileAuxRatio n x) < Real.sqrt ((n - 1 : ℝ) / n) := by
  have hn3 : (3 : ℝ) ≤ n := three_le_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn1_pos : (0 : ℝ) < n - 1 := by linarith
  have hb := interval_bounds hn
  have h0b : (0 : ℝ) ≤ 1 / (n - 1 : ℝ) := hb.1.le.trans hb.2.le
  have hmono := strictMonoOn_profileAuxRatio hn
  have hlow : 1 - Real.sqrt n < profileAuxRatio n x := by
    rw [← profileAuxRatio_zero hn]
    exact hmono (Set.left_mem_Icc.mpr h0b) (Set.Ioo_subset_Icc_self hx) hx.1
  have hhigh : profileAuxRatio n x < 1 - Real.sqrt ((n : ℝ) / (n - 1 : ℝ)) := by
    rw [← profileAuxRatio_inv_sub_one hn]
    exact hmono (Set.Ioo_subset_Icc_self hx) (Set.right_mem_Icc.mpr h0b) hx.2
  have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) / (n - 1 : ℝ)) :=
    Real.sqrt_pos.mpr (div_pos hn_pos hn1_pos)
  have hden_pos : 0 < 1 - profileAuxRatio n x := by linarith
  refine ⟨?_, ?_⟩
  · exact one_div_lt_one_div_of_lt hden_pos (by linarith)
  · have h1 : 1 / (1 - profileAuxRatio n x) < 1 / Real.sqrt ((n : ℝ) / (n - 1 : ℝ)) :=
      one_div_lt_one_div_of_lt hsqrt_pos (by linarith)
    have hinv : 1 / Real.sqrt ((n : ℝ) / (n - 1 : ℝ)) = Real.sqrt ((n - 1 : ℝ) / n) := by
      rw [Real.sqrt_div hn_pos.le, Real.sqrt_div hn1_pos.le]
      field_simp [(Real.sqrt_pos.mpr hn_pos).ne', (Real.sqrt_pos.mpr hn1_pos).ne']
    rwa [hinv] at h1

/-- Strict interior bounds `1 / √n < meanDiffRatio (tupleProfile n x) < √((n - 1) / n)` on any
non-constant interior profile `x ∈ (0, 1 / (n - 1))` (`x ≠ 1 / n`) for `n ≥ 3`. -/
theorem meanDiffRatio_tupleProfile_bounds {n : ℕ} (hn : 3 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 (1 / (n - 1 : ℝ))) (hx_ne : x ≠ 1 / (n : ℝ)) :
    1 / Real.sqrt n < meanDiffRatio (tupleProfile n x) ∧
      meanDiffRatio (tupleProfile n x) < Real.sqrt ((n - 1 : ℝ) / n) := by
  rw [meanDiffRatio_tupleProfile hn (Set.Ioo_subset_Icc_self hx) hx_ne]
  exact one_div_one_sub_profileAuxRatio_bounds hn hx

end Papers.arxiv_2607_24123
