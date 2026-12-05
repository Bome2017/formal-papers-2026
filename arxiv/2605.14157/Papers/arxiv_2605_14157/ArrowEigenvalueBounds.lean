module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Bradley, Chen Greif,
   "Classification of Double Saddle-Point Systems", arXiv:2605.14157 (v2),
   https://arxiv.org/abs/2605.14157. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14157.InertiaAndRMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Block-Arrow Characteristic Cubics, Theorem 5, and Remark 2

Characteristic cubics, root localization, eigenvalue inclusion intervals (Theorem 5), and singular
intersections (Remark 2) for symmetric block-arrow double saddle-point matrices $\mathcal{A}$ from
Susanne Bradley and Chen Greif (`arXiv:2605.14157v2`, Section 4.3.2), built on
`Papers.«arxiv-2605.14157».InertiaAndRMatrix` under standard Lean axioms.

## Main declarations

- **Characteristic cubics**: `charpoly_arrowReducedUpper_eq_arrowUpperCubic`,
  `charpoly_arrowReducedLower_eq_arrowLowerCubic`, `arrowLowerCubic_eq_arrowUpperCubic`,
  `eval_arrowUpperCubic_eq`, `eval_arrowLowerCubic_eq`, `arrowUpperCubic_monic`,
  `arrowUpperCubic_natDegree`, `arrowLowerCubic_monic`, `arrowLowerCubic_natDegree`.
- **Root localization**: `arrowUpperCubic_has_unique_pos_root`,
  `maxEigenvalue_arrowReducedUpper_eq_posRoot`, `arrowLowerCubic_minRoot_eq_minEigenvalue`,
  `arrowLowerCubic_roots_of_pos`.
- **Theorem 5 & Remark 2**: `eigenvalues_arrowMatrix_mem_Icc_union`,
  `minRowSingularValue_fromRows_eq_min_of_mul_transpose_eq_zero`,
  `minRowSingularValue_fromRows_eq_zero_of_range_inter_ne_bot`,
  `upperNegBound_fromRows_eq_zero_of_range_inter_ne_bot`.

## References

- `bg_arxiv_R.tex` (`arXiv:2605.14157v2`), Section 4.3.2
  (`\label{eq:p}`, `\label{eq:q}`, `\label{eq:U}`, `\label{eq:L}`, Theorem 5 `\label{thm:sa_eig}`,
  and Remark 2, lines 1344–1436).
- This module proves the tighter exact-$\sigma_{\min}(\mathcal{B})$ version of Theorem 5
  (`eigenvalues_arrowMatrix_mem_Icc_union`) and Remark 2
  (`minRowSingularValue_fromRows_eq_min_of_mul_transpose_eq_zero`,
  `minRowSingularValue_fromRows_eq_zero_of_range_inter_ne_bot`,
  `upperNegBound_fromRows_eq_zero_of_range_inter_ne_bot`), while
  `Papers.«arxiv-2605.14157».ArrowPrincipalAngle` proves Lemma 4, the principal-angle form of
  Theorem 5, and Corollary 1.
-/

public section

namespace Papers.arxiv_2605_14157

open Matrix Polynomial
open scoped BigOperators Finset

/-! ### Section 4.3.2: Characteristic Cubics and Root Localization -/

section ArrowCubics

/-- Characteristic polynomial identity $\det(\lambda I - R_U) = p(\lambda)$
(`\label{eq:p}`, `\label{eq:U}`). -/
theorem charpoly_arrowReducedUpper_eq_arrowUpperCubic (μ₁max μ₂min μ₃min σ₁max σ₂max : ℝ) :
    (arrowReducedUpper μ₁max μ₂min μ₃min σ₁max σ₂max).charpoly =
      arrowUpperCubic μ₁max μ₂min μ₃min σ₁max σ₂max := by
  apply Polynomial.funext; intro x
  rw [Matrix.eval_charpoly, arrowReducedUpper_def, arrowUpperCubic_def, Matrix.det_fin_three]
  simp only [Matrix.scalar_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, diagonal_apply, eval_sub, eval_mul, eval_pow,
    eval_X, eval_C]
  norm_num; ring

/-- Characteristic polynomial identity $\det(\lambda I - R_L) = q(\lambda)$
(`\label{eq:q}`, `\label{eq:L}`). -/
theorem charpoly_arrowReducedLower_eq_arrowLowerCubic (μ₁min μ₂max μ₃max σ₁max σ₂max : ℝ) :
    (arrowReducedLower μ₁min μ₂max μ₃max σ₁max σ₂max).charpoly =
      arrowLowerCubic μ₁min μ₂max μ₃max σ₁max σ₂max := by
  apply Polynomial.funext; intro x
  rw [Matrix.eval_charpoly, arrowReducedLower_def, arrowLowerCubic_def, Matrix.det_fin_three]
  simp only [Matrix.scalar_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, diagonal_apply, eval_sub, eval_mul, eval_pow,
    eval_X, eval_C]
  norm_num; ring

theorem arrowLowerCubic_eq_arrowUpperCubic (μ₁ μ₂ μ₃ σ₁ σ₂ : ℝ) :
    arrowLowerCubic μ₁ μ₂ μ₃ σ₁ σ₂ = arrowUpperCubic μ₁ μ₂ μ₃ σ₁ σ₂ := by
  rw [arrowLowerCubic_def, arrowUpperCubic_def]

/-- Factored evaluation of `arrowUpperCubic` (`\label{eq:p}`). -/
theorem eval_arrowUpperCubic_eq (μ₁max μ₂min μ₃min σ₁max σ₂max x : ℝ) :
    (arrowUpperCubic μ₁max μ₂min μ₃min σ₁max σ₂max).eval x =
      (x - μ₁max) * (x + μ₂min) * (x + μ₃min) -
        σ₁max ^ 2 * (x + μ₃min) - σ₂max ^ 2 * (x + μ₂min) := by
  rw [arrowUpperCubic_def]
  simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C]
  ring

/-- Factored evaluation of `arrowLowerCubic` (`\label{eq:q}`). -/
theorem eval_arrowLowerCubic_eq (μ₁min μ₂max μ₃max σ₁max σ₂max x : ℝ) :
    (arrowLowerCubic μ₁min μ₂max μ₃max σ₁max σ₂max).eval x =
      (x - μ₁min) * (x + μ₂max) * (x + μ₃max) -
        σ₁max ^ 2 * (x + μ₃max) - σ₂max ^ 2 * (x + μ₂max) := by
  rw [arrowLowerCubic_eq_arrowUpperCubic]
  exact eval_arrowUpperCubic_eq μ₁min μ₂max μ₃max σ₁max σ₂max x

theorem arrowUpperCubic_monic (μ₁max μ₂min μ₃min σ₁max σ₂max : ℝ) :
    (arrowUpperCubic μ₁max μ₂min μ₃min σ₁max σ₂max).Monic := by
  rw [← charpoly_arrowReducedUpper_eq_arrowUpperCubic]
  exact Matrix.charpoly_monic _

theorem arrowUpperCubic_natDegree (μ₁max μ₂min μ₃min σ₁max σ₂max : ℝ) :
    (arrowUpperCubic μ₁max μ₂min μ₃min σ₁max σ₂max).natDegree = 3 := by
  rw [← charpoly_arrowReducedUpper_eq_arrowUpperCubic, Matrix.charpoly_natDegree_eq_dim,
    Fintype.card_fin]

theorem arrowLowerCubic_monic (μ₁min μ₂max μ₃max σ₁max σ₂max : ℝ) :
    (arrowLowerCubic μ₁min μ₂max μ₃max σ₁max σ₂max).Monic := by
  rw [arrowLowerCubic_eq_arrowUpperCubic]
  exact arrowUpperCubic_monic _ _ _ _ _

theorem arrowLowerCubic_natDegree (μ₁min μ₂max μ₃max σ₁max σ₂max : ℝ) :
    (arrowLowerCubic μ₁min μ₂max μ₃max σ₁max σ₂max).natDegree = 3 := by
  rw [arrowLowerCubic_eq_arrowUpperCubic]
  exact arrowUpperCubic_natDegree _ _ _ _ _

/-- Unique positive root $p^+ > \mu_1^{\max}$ of `arrowUpperCubic` (`\label{eq:p}`) for all
$\mu_1^{\max} > 0$, $\mu_2^{\min}, \mu_3^{\min} \ge 0$, $\sigma_1^{\max}, \sigma_2^{\max} > 0$,
including $\mu_2^{\min} = \mu_3^{\min} = 0$. -/
theorem arrowUpperCubic_has_unique_pos_root {μ₁max μ₂min μ₃min σ₁max σ₂max : ℝ}
    (hμ₁ : 0 < μ₁max) (hμ₂ : 0 ≤ μ₂min) (hμ₃ : 0 ≤ μ₃min)
    (hσ₁ : 0 < σ₁max) (hσ₂ : 0 < σ₂max) :
    ∃ pPlus : ℝ, 0 < pPlus ∧ μ₁max < pPlus ∧
      (arrowUpperCubic μ₁max μ₂min μ₃min σ₁max σ₂max).eval pPlus = 0 ∧
      ∀ r : ℝ, 0 < r →
        (arrowUpperCubic μ₁max μ₂min μ₃min σ₁max σ₂max).eval r = 0 → r = pPlus := by
  set p := arrowUpperCubic μ₁max μ₂min μ₃min σ₁max σ₂max
  have hp_mu : p.eval μ₁max < 0 := by
    rw [show p = arrowUpperCubic μ₁max μ₂min μ₃min σ₁max σ₂max from rfl, eval_arrowUpperCubic_eq]
    have h1 : 0 < σ₁max ^ 2 * (μ₁max + μ₃min) := mul_pos (sq_pos_of_pos hσ₁) (by linarith)
    have h2 : 0 < σ₂max ^ 2 * (μ₁max + μ₂min) := mul_pos (sq_pos_of_pos hσ₂) (by linarith)
    linarith
  set a := -(μ₁max - μ₂min - μ₃min)
  set b := -(μ₁max * (μ₂min + μ₃min) - μ₂min * μ₃min + σ₁max ^ 2 + σ₂max ^ 2)
  set c := -(μ₁max * μ₂min * μ₃min + σ₁max ^ 2 * μ₃min + σ₂max ^ 2 * μ₂min)
  set M : ℝ := 1 + |a| + |b| + |c| + μ₁max
  have hμM : μ₁max ≤ M := by
    have := abs_nonneg a; have := abs_nonneg b; have := abs_nonneg c
    dsimp [M]; linarith
  have hp_M : 0 < p.eval M := by
    have hev : p.eval M = M ^ 3 + a * M ^ 2 + b * M + c := by
      dsimp [p, a, b, c]; rw [arrowUpperCubic_def]
      simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C]; ring
    rw [hev]; exact cubic_pos_of_ge a b c M (by dsimp [M]; linarith)
  obtain ⟨pPlus, hpIcc, hp0⟩ := polynomial_exists_root_Icc_of_mul_nonpos p hμM
    (mul_nonpos_of_nonpos_of_nonneg hp_mu.le hp_M.le)
  have hp_gt : μ₁max < pPlus :=
    lt_of_le_of_ne hpIcc.1 (fun heq ↦ by rw [← heq] at hp0; linarith)
  have hp_pos : 0 < pPlus := hμ₁.trans hp_gt
  have huniq : ∀ r : ℝ, 0 < r → p.eval r = 0 → r = pPlus := by
    intro r hr_pos hr0
    have hdiv : ∀ x : ℝ, 0 < x → p.eval x = 0 →
        x - μ₁max = σ₁max ^ 2 / (x + μ₂min) + σ₂max ^ 2 / (x + μ₃min) := fun x hx hx0 ↦ by
      have hx2 : 0 < x + μ₂min := by linarith
      have hx3 : 0 < x + μ₃min := by linarith
      rw [show p = arrowUpperCubic μ₁max μ₂min μ₃min σ₁max σ₂max from rfl,
        eval_arrowUpperCubic_eq] at hx0
      field_simp [hx2.ne', hx3.ne']; linarith
    have hr_eq := hdiv r hr_pos hr0
    have hp_eq := hdiv pPlus hp_pos hp0
    rcases lt_trichotomy r pPlus with hlt | rfl | hgt
    · have h1 := div_lt_div_of_pos_left (sq_pos_of_pos hσ₁) (by linarith : 0 < r + μ₂min)
        (by linarith : r + μ₂min < pPlus + μ₂min)
      have h2 := div_lt_div_of_pos_left (sq_pos_of_pos hσ₂) (by linarith : 0 < r + μ₃min)
        (by linarith : r + μ₃min < pPlus + μ₃min)
      linarith
    · rfl
    · have h1 := div_lt_div_of_pos_left (sq_pos_of_pos hσ₁) (by linarith : 0 < pPlus + μ₂min)
        (by linarith : pPlus + μ₂min < r + μ₂min)
      have h2 := div_lt_div_of_pos_left (sq_pos_of_pos hσ₂) (by linarith : 0 < pPlus + μ₃min)
        (by linarith : pPlus + μ₃min < r + μ₃min)
      linarith
  exact ⟨pPlus, hp_pos, hp_gt, hp0, huniq⟩

/-- The largest eigenvalue of $R_U$ coincides with the unique positive root $p^+ > \mu_1^{\max}$
of `arrowUpperCubic` for all $\mu_2^{\min}, \mu_3^{\min} \ge 0$. -/
theorem maxEigenvalue_arrowReducedUpper_eq_posRoot {μ₁max μ₂min μ₃min σ₁max σ₂max : ℝ}
    (hμ₁ : 0 < μ₁max) (hμ₂ : 0 ≤ μ₂min) (hμ₃ : 0 ≤ μ₃min)
    (hσ₁ : 0 < σ₁max) (hσ₂ : 0 < σ₂max)
    (hRU : (arrowReducedUpper μ₁max μ₂min μ₃min σ₁max σ₂max).IsHermitian :=
      isSymm_arrowReducedUpper _ _ _ _ _) :
    0 < hRU.maxEigenvalue ∧ μ₁max < hRU.maxEigenvalue ∧
      (arrowUpperCubic μ₁max μ₂min μ₃min σ₁max σ₂max).eval hRU.maxEigenvalue = 0 ∧
      ∀ r : ℝ, 0 < r →
        (arrowUpperCubic μ₁max μ₂min μ₃min σ₁max σ₂max).eval r = 0 →
        r = hRU.maxEigenvalue := by
  obtain ⟨pPlus, hp_pos, hp_gt, hp_eval, hp_uniq⟩ :=
    arrowUpperCubic_has_unique_pos_root hμ₁ hμ₂ hμ₃ hσ₁ hσ₂
  have hchar : (arrowUpperCubic μ₁max μ₂min μ₃min σ₁max σ₂max).roots =
      Multiset.map hRU.eigenvalues Finset.univ.val := by
    rw [← charpoly_arrowReducedUpper_eq_arrowUpperCubic]
    simpa [RCLike.ofReal_real_eq_id, Function.comp_def] using hRU.roots_charpoly_eq_eigenvalues
  have hmem : pPlus ∈ (arrowUpperCubic μ₁max μ₂min μ₃min σ₁max σ₂max).roots := by
    rw [Polynomial.mem_roots (arrowUpperCubic_monic _ _ _ _ _).ne_zero]; exact hp_eval
  rw [hchar, Multiset.mem_map] at hmem
  obtain ⟨k, _, hk⟩ := hmem
  have hmax_ge : pPlus ≤ hRU.maxEigenvalue := hk ▸ hRU.eigenvalues_le_maxEigenvalue k
  obtain ⟨kmax, hkmax⟩ := hRU.isGreatest_range_eigenvalues_maxEigenvalue.1
  have hmax_eval :
      (arrowUpperCubic μ₁max μ₂min μ₃min σ₁max σ₂max).eval hRU.maxEigenvalue = 0 := by
    have hmem_max : hRU.maxEigenvalue ∈
        (arrowUpperCubic μ₁max μ₂min μ₃min σ₁max σ₂max).roots := by
      rw [hchar, Multiset.mem_map]; exact ⟨kmax, Finset.mem_univ kmax, hkmax⟩
    exact (Polynomial.mem_roots (arrowUpperCubic_monic _ _ _ _ _).ne_zero).mp hmem_max
  rw [hp_uniq hRU.maxEigenvalue (lt_of_lt_of_le hp_pos hmax_ge) hmax_eval]
  exact ⟨hp_pos, hp_gt, hp_eval, hp_uniq⟩

/-- The smallest eigenvalue of $R_L$ is strictly negative and equals the smallest root
$q_{\min}^-$ of `arrowLowerCubic` (`\label{eq:q}`) for all $\mu_2^{\max}, \mu_3^{\max} \ge 0$. -/
theorem arrowLowerCubic_minRoot_eq_minEigenvalue {μ₁min μ₂max μ₃max σ₁max σ₂max : ℝ}
    (hμ₁ : 0 < μ₁min) (hμ₂ : 0 ≤ μ₂max) (hμ₃ : 0 ≤ μ₃max)
    (hσ₁ : 0 < σ₁max) (hσ₂ : 0 < σ₂max)
    (hRL : (arrowReducedLower μ₁min μ₂max μ₃max σ₁max σ₂max).IsHermitian :=
      isSymm_arrowReducedLower _ _ _ _ _) :
    (arrowLowerCubic μ₁min μ₂max μ₃max σ₁max σ₂max).eval hRL.minEigenvalue = 0 ∧
      hRL.minEigenvalue < 0 ∧
      ∀ r : ℝ, (arrowLowerCubic μ₁min μ₂max μ₃max σ₁max σ₂max).eval r = 0 →
        hRL.minEigenvalue ≤ r := by
  have hchar : (arrowLowerCubic μ₁min μ₂max μ₃max σ₁max σ₂max).roots =
      Multiset.map hRL.eigenvalues Finset.univ.val := by
    rw [← charpoly_arrowReducedLower_eq_arrowLowerCubic]
    simpa [RCLike.ofReal_real_eq_id, Function.comp_def] using hRL.roots_charpoly_eq_eigenvalues
  have hne0 : arrowLowerCubic μ₁min μ₂max μ₃max σ₁max σ₂max ≠ 0 :=
    (arrowLowerCubic_monic _ _ _ _ _).ne_zero
  have heval : (arrowLowerCubic μ₁min μ₂max μ₃max σ₁max σ₂max).eval hRL.minEigenvalue = 0 := by
    obtain ⟨kmin, hkmin⟩ := hRL.isLeast_range_eigenvalues_minEigenvalue.1
    have hmem : hRL.minEigenvalue ∈
        (arrowLowerCubic μ₁min μ₂max μ₃max σ₁max σ₂max).roots := by
      rw [hchar, Multiset.mem_map]; exact ⟨kmin, Finset.mem_univ kmin, hkmin⟩
    exact (Polynomial.mem_roots hne0).mp hmem
  have hneg : hRL.minEigenvalue < 0 := by
    set v : Fin 3 → ℝ := ![(σ₁max + σ₂max) / μ₁min, 1, 1]
    have hv_pos : 0 < v ⬝ᵥ v := by
      rw [dotProduct, Fin.sum_univ_three]
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      positivity
    have hv_neg : v ⬝ᵥ (arrowReducedLower μ₁min μ₂max μ₃max σ₁max σ₂max *ᵥ v) < 0 := by
      dsimp [v]; rw [dotProduct_arrowReducedLower_vec]
      have hdiv_pos : 0 < (σ₁max + σ₂max) ^ 2 / μ₁min :=
        div_pos (sq_pos_of_pos (add_pos hσ₁ hσ₂)) hμ₁
      have hsimp : μ₁min * ((σ₁max + σ₂max) / μ₁min) ^ 2 -
          2 * σ₁max * ((σ₁max + σ₂max) / μ₁min) * 1 -
          2 * σ₂max * ((σ₁max + σ₂max) / μ₁min) * 1 - μ₂max * 1 ^ 2 - μ₃max * 1 ^ 2 =
          -((σ₁max + σ₂max) ^ 2 / μ₁min) - μ₂max - μ₃max := by
        field_simp [hμ₁.ne']; ring
      rw [hsimp]; linarith
    have hray := hRL.minEigenvalue_mul_dotProduct_le v
    nlinarith
  have hmin : ∀ r : ℝ, (arrowLowerCubic μ₁min μ₂max μ₃max σ₁max σ₂max).eval r = 0 →
      hRL.minEigenvalue ≤ r := by
    intro r hr
    have hmem : r ∈ (arrowLowerCubic μ₁min μ₂max μ₃max σ₁max σ₂max).roots :=
      (Polynomial.mem_roots hne0).mpr hr
    rw [hchar, Multiset.mem_map] at hmem
    obtain ⟨k, _, hk⟩ := hmem
    exact hk ▸ hRL.minEigenvalue_le_eigenvalues k
  exact ⟨heval, hneg, hmin⟩

private lemma arrowLowerCubic_swap (μ₁ μ₂ μ₃ σ₁ σ₂ : ℝ) :
    arrowLowerCubic μ₁ μ₂ μ₃ σ₁ σ₂ = arrowLowerCubic μ₁ μ₃ μ₂ σ₂ σ₁ := by
  apply Polynomial.funext; intro x
  rw [eval_arrowLowerCubic_eq, eval_arrowLowerCubic_eq]; ring

private lemma arrowLowerCubic_exists_neg_roots_of_lt {μ u v s₁ s₂ : ℝ}
    (hu : 0 ≤ u) (huv : u < v) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    ∃ q₁ q₂ : ℝ, q₁ < q₂ ∧ q₂ < 0 ∧
      (arrowLowerCubic μ u v s₁ s₂).eval q₁ = 0 ∧
      (arrowLowerCubic μ u v s₁ s₂).eval q₂ = 0 := by
  set q := arrowLowerCubic μ u v s₁ s₂
  have hqv : 0 < q.eval (-v) := by
    rw [show q = arrowLowerCubic μ u v s₁ s₂ from rfl, eval_arrowLowerCubic_eq]
    have hlin : (-v - μ) * (-v + u) * (-v + v) - s₁ ^ 2 * (-v + v) - s₂ ^ 2 * (-v + u) =
        s₂ ^ 2 * (v - u) := by ring
    rw [hlin]; exact mul_pos (sq_pos_of_pos hs₂) (sub_pos.mpr huv)
  have hqu : q.eval (-u) < 0 := by
    rw [show q = arrowLowerCubic μ u v s₁ s₂ from rfl, eval_arrowLowerCubic_eq]
    have hlin : (-u - μ) * (-u + u) * (-u + v) - s₁ ^ 2 * (-u + v) - s₂ ^ 2 * (-u + u) =
        -(s₁ ^ 2 * (v - u)) := by ring
    rw [hlin]; exact neg_lt_zero.mpr (mul_pos (sq_pos_of_pos hs₁) (sub_pos.mpr huv))
  set a := -(μ - u - v)
  set b := -(μ * (u + v) - u * v + s₁ ^ 2 + s₂ ^ 2)
  set c := -(μ * u * v + s₁ ^ 2 * v + s₂ ^ 2 * u)
  set M : ℝ := 1 + |a| + |b| + |c| + v
  have hM_ge : v ≤ M := by
    have := abs_nonneg a; have := abs_nonneg b; have := abs_nonneg c; dsimp [M]; linarith
  have hqM : q.eval (-M) < 0 := by
    have hpoly : q.eval (-M) = (-M) ^ 3 + a * (-M) ^ 2 + b * (-M) + c := by
      dsimp [q, a, b, c]; rw [arrowLowerCubic_def]
      simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C]; ring
    rw [hpoly]; exact cubic_neg_of_le a b c (-M) (by dsimp [M]; linarith)
  obtain ⟨q₁, hq₁_Icc, hq₁_e⟩ := polynomial_exists_root_Icc_of_mul_nonpos q
    (neg_le_neg hM_ge) (mul_nonpos_of_nonpos_of_nonneg hqM.le hqv.le)
  obtain ⟨q₂, hq₂_Icc, hq₂_e⟩ := polynomial_exists_root_Icc_of_mul_nonpos q
    (neg_le_neg huv.le) (mul_nonpos_of_nonneg_of_nonpos hqv.le hqu.le)
  have hq₁_lt : q₁ < -v := lt_of_le_of_ne hq₁_Icc.2 (fun heq ↦ by rw [heq] at hq₁_e; linarith)
  have hq₂_gt : -v < q₂ := lt_of_le_of_ne hq₂_Icc.1 (fun heq ↦ by rw [← heq] at hq₂_e; linarith)
  have hq₂_lt : q₂ < -u := lt_of_le_of_ne hq₂_Icc.2 (fun heq ↦ by rw [heq] at hq₂_e; linarith)
  exact ⟨q₁, q₂, hq₁_lt.trans hq₂_gt, lt_of_lt_of_le hq₂_lt (neg_nonpos.mpr hu), hq₁_e, hq₂_e⟩

/-- When $\mu_2^{\max} > 0 \lor \mu_3^{\max} > 0$, $R_L$ is invertible and `inertia_arrowMatrix`
yields two strictly negative roots and one strictly positive root for `arrowLowerCubic`
(`\label{eq:q}`). -/
theorem arrowLowerCubic_roots_of_pos {μ₁min μ₂max μ₃max σ₁max σ₂max : ℝ}
    (hμ₁ : 0 < μ₁min) (hμ₂ : 0 ≤ μ₂max) (hμ₃ : 0 ≤ μ₃max)
    (hμ₂₃ : 0 < μ₂max ∨ 0 < μ₃max) (hσ₁ : 0 < σ₁max) (hσ₂ : 0 < σ₂max) :
    let q := arrowLowerCubic μ₁min μ₂max μ₃max σ₁max σ₂max
    q.roots.countP (· < 0) = 2 ∧ q.roots.countP (0 < ·) = 1 ∧
      (∀ r : ℝ, q.eval r = 0 → r ≠ 0) ∧
      ∃ q₁ q₂ q₃ : ℝ, q₁ < q₂ ∧ q₂ < 0 ∧ μ₁min < q₃ ∧
        q.eval q₁ = 0 ∧ q.eval q₂ = 0 ∧ q.eval q₃ = 0 ∧ q.roots = {q₁, q₂, q₃} := by
  dsimp only
  set q := arrowLowerCubic μ₁min μ₂max μ₃max σ₁max σ₂max
  let A₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![μ₁min]]
  let A₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![μ₂max]]
  let A₃ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![μ₃max]]
  let B₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![-σ₁max]]
  let B₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![-σ₂max]]
  let e : (Fin 1 ⊕ Fin 1) ⊕ Fin 1 ≃ Fin 3 :=
    { toFun := Sum.elim (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) (fun _ ↦ 2)
      invFun := ![Sum.inl (Sum.inl 0), Sum.inl (Sum.inr 0), Sum.inr 0]
      left_inv := fun r ↦ by
        rcases r with (i | j) | k <;> [fin_cases i; fin_cases j; fin_cases k] <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hreidx : Matrix.reindex e e (arrowMatrix A₁ A₂ A₃ B₁ B₂) =
      arrowReducedLower μ₁min μ₂max μ₃max σ₁max σ₂max := by
    rw [arrowMatrix_def, arrowReducedLower_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp [e, A₁, A₂, A₃, B₁, B₂]
  have hdet_pos : 0 < (arrowReducedLower μ₁min μ₂max μ₃max σ₁max σ₂max).det := by
    have hdet_eq : (arrowReducedLower μ₁min μ₂max μ₃max σ₁max σ₂max).det =
        μ₁min * μ₂max * μ₃max + σ₁max ^ 2 * μ₃max + σ₂max ^ 2 * μ₂max := by
      have h0 : (arrowReducedLower μ₁min μ₂max μ₃max σ₁max σ₂max).charpoly.eval 0 =
          -(arrowReducedLower μ₁min μ₂max μ₃max σ₁max σ₂max).det := by
        rw [Matrix.eval_charpoly, map_zero, zero_sub, Matrix.det_neg, Fintype.card_fin]; ring
      rw [charpoly_arrowReducedLower_eq_arrowLowerCubic, arrowLowerCubic_def] at h0
      simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C] at h0
      linarith
    rw [hdet_eq]
    have h1 : 0 ≤ μ₁min * μ₂max * μ₃max := mul_nonneg (mul_nonneg hμ₁.le hμ₂) hμ₃
    rcases hμ₂₃ with h2 | h3
    · have ha : 0 < σ₂max ^ 2 * μ₂max := mul_pos (sq_pos_of_pos hσ₂) h2
      have hb : 0 ≤ σ₁max ^ 2 * μ₃max := mul_nonneg (sq_nonneg σ₁max) hμ₃
      linarith
    · have ha : 0 < σ₁max ^ 2 * μ₃max := mul_pos (sq_pos_of_pos hσ₁) h3
      have hb : 0 ≤ σ₂max ^ 2 * μ₂max := mul_nonneg (sq_nonneg σ₂max) hμ₂
      linarith
  have hUnit : IsUnit (arrowMatrix A₁ A₂ A₃ B₁ B₂) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← Matrix.det_reindex_self e, hreidx]
    exact Ne.isUnit hdet_pos.ne'
  have hA₁ : A₁.PosSemidef := posSemidef_fin_one hμ₁.le
  have hA₂ : A₂.PosSemidef := posSemidef_fin_one hμ₂
  have hA₃ : A₃.PosSemidef := posSemidef_fin_one hμ₃
  have hM := isHermitian_arrowMatrix hA₁.isHermitian hA₂.isHermitian hA₃.isHermitian B₁ B₂
  obtain ⟨hne, hpos_card, hneg_card⟩ := inertia_arrowMatrix B₁ B₂ hA₁ hA₂ hA₃ hUnit hM
  have hchar : q = (arrowMatrix A₁ A₂ A₃ B₁ B₂).charpoly := by
    rw [show q = arrowLowerCubic μ₁min μ₂max μ₃max σ₁max σ₂max from rfl,
      ← charpoly_arrowReducedLower_eq_arrowLowerCubic, ← hreidx, Matrix.charpoly_reindex e]
  have hroots : q.roots = Multiset.map hM.eigenvalues Finset.univ.val := by
    rw [hchar]
    simpa [RCLike.ofReal_real_eq_id, Function.comp_def] using hM.roots_charpoly_eq_eigenvalues
  have hcnt_neg : q.roots.countP (· < 0) = 2 := by
    rw [hroots, Multiset.countP_map]
    simpa [Function.comp_def, Finset.card_def, Finset.filter_val] using hneg_card
  have hcnt_pos : q.roots.countP (0 < ·) = 1 := by
    rw [hroots, Multiset.countP_map]
    simpa [Function.comp_def, Finset.card_def, Finset.filter_val] using hpos_card
  have hroot_ne0 : ∀ r : ℝ, q.eval r = 0 → r ≠ 0 := fun r hr ↦ by
    have hmem : r ∈ q.roots :=
      (Polynomial.mem_roots (arrowLowerCubic_monic _ _ _ _ _).ne_zero).mpr hr
    rw [hroots, Multiset.mem_map] at hmem
    obtain ⟨k, _, hk⟩ := hmem
    exact hk ▸ hne k
  obtain ⟨q₃, _, hq₃_gt, hq₃_eval, _⟩ := by
    simpa only [← arrowLowerCubic_eq_arrowUpperCubic] using
      arrowUpperCubic_has_unique_pos_root hμ₁ hμ₂ hμ₃ hσ₁ hσ₂
  have hneg_pair : ∃ q₁ q₂ : ℝ, q₁ < q₂ ∧ q₂ < 0 ∧ q.eval q₁ = 0 ∧ q.eval q₂ = 0 := by
    rcases lt_trichotomy μ₂max μ₃max with h23 | h23 | h32
    · exact arrowLowerCubic_exists_neg_roots_of_lt hμ₂ h23 hσ₁ hσ₂
    · subst h23
      have hμ₂_pos : 0 < μ₂max := hμ₂₃.elim id id
      have hfac : ∀ x : ℝ, q.eval x =
          (x + μ₂max) * ((x - μ₁min) * (x + μ₂max) - (σ₁max ^ 2 + σ₂max ^ 2)) := fun x ↦ by
        rw [show q = arrowLowerCubic μ₁min μ₂max μ₂max σ₁max σ₂max from rfl,
          eval_arrowLowerCubic_eq]; ring
      set Q : ℝ[X] := (X - C μ₁min) * (X + C μ₂max) - C (σ₁max ^ 2 + σ₂max ^ 2)
      have hQ_eq : ∀ x : ℝ, Q.eval x =
          (x - μ₁min) * (x + μ₂max) - (σ₁max ^ 2 + σ₂max ^ 2) := fun x ↦ by simp [Q]
      have hQ_neg : Q.eval (-μ₂max) < 0 := by
        rw [hQ_eq]; linarith [add_pos (sq_pos_of_pos hσ₁) (sq_pos_of_pos hσ₂)]
      set N : ℝ := 1 + μ₁min + μ₂max + σ₁max ^ 2 + σ₂max ^ 2
      have hN_gt : μ₂max ≤ N := by
        have := sq_nonneg σ₁max; have := sq_nonneg σ₂max; dsimp [N]; linarith
      have hQ_pos : 0 < Q.eval (-N) := by
        rw [hQ_eq]
        have h1 : 1 ≤ N + μ₁min := by
          have := sq_nonneg σ₁max; have := sq_nonneg σ₂max; dsimp [N]; linarith
        have h2 : 1 + σ₁max ^ 2 + σ₂max ^ 2 ≤ N - μ₂max := by dsimp [N]; linarith
        nlinarith
      obtain ⟨q₁, hq₁_Icc, hq₁_Q⟩ := polynomial_exists_root_Icc_of_mul_nonpos Q
        (neg_le_neg hN_gt) (mul_nonpos_of_nonneg_of_nonpos hQ_pos.le hQ_neg.le)
      have hq₁_lt : q₁ < -μ₂max :=
        lt_of_le_of_ne hq₁_Icc.2 (fun heq ↦ by rw [heq] at hq₁_Q; linarith)
      exact ⟨q₁, -μ₂max, hq₁_lt, neg_lt_zero.mpr hμ₂_pos,
        by rw [hfac, ← hQ_eq, hq₁_Q, mul_zero], by rw [hfac, neg_add_cancel, zero_mul]⟩
    · rw [show q = arrowLowerCubic μ₁min μ₂max μ₃max σ₁max σ₂max from rfl, arrowLowerCubic_swap]
      exact arrowLowerCubic_exists_neg_roots_of_lt hμ₃ h32 hσ₂ hσ₁
  obtain ⟨q₁, q₂, h12, hq₂_neg, hq₁_e, hq₂_e⟩ := hneg_pair
  have h23 : q₂ < q₃ := hq₂_neg.trans (hμ₁.trans hq₃_gt)
  refine ⟨hcnt_neg, hcnt_pos, hroot_ne0, q₁, q₂, q₃, h12, hq₂_neg, hq₃_gt, hq₁_e, hq₂_e,
    hq₃_eval, roots_eq_of_three_distinct_lt (arrowLowerCubic_natDegree _ _ _ _ _)
      (arrowLowerCubic_monic _ _ _ _ _).ne_zero h12 h23 hq₁_e hq₂_e hq₃_eval⟩

end ArrowCubics

/-! ### Theorem 5 and Remark 2: Block-Arrow Eigenvalue Inclusion and Singular Intersections -/

section Theorem5AndRemark2

private lemma mem_range_eigenvalues_of_reindex {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    {M : Matrix α α ℝ} {N : Matrix β β ℝ} (heq : Matrix.reindex e e M = N)
    (hM : M.IsHermitian) (hN : N.IsHermitian) (k : α) :
    ∃ k' : β, hM.eigenvalues k = hN.eigenvalues k' := by
  let eα : Fin (Fintype.card α) ≃ α := Fintype.equivOfCardEq (Fintype.card_fin _)
  let eβ : Fin (Fintype.card β) ≃ β := Fintype.equivOfCardEq (Fintype.card_fin _)
  let j : Fin (Fintype.card α) := (eα.symm k).rev
  let j' : Fin (Fintype.card β) := Fin.cast (Fintype.card_congr e) j
  refine ⟨eβ j'.rev, ?_⟩
  have hk_inc : hM.eigenvalues k = hM.eigenvaluesInc j := by
    simp [j, eα, Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvalues]
  have hk'_inc : hN.eigenvalues (eβ j'.rev) = hN.eigenvaluesInc j' := by
    simp [eβ, Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvalues]
  have heigInc : (hM.reindex e).eigenvaluesInc = hN.eigenvaluesInc :=
    Matrix.IsHermitian.eigenvaluesInc_congr heq (hM.reindex e) hN
  rw [hk_inc, hk'_inc, ← heigInc, Matrix.IsHermitian.eigenvaluesInc_reindex]
  rfl

/-- **Theorem 5 (`\label{thm:sa_eig}`, exact-$\sigma_{\min}(\mathcal{B})$ form)**: under nonempty
blocks, $A_1 \succ 0$, $A_2, A_3 \succeq 0$, full row rank of $B_1, B_2$, and
$\mathrm{range}(B_1^T) \cap \mathrm{range}(B_2^T) = \{0\}$, let
$\sigma_{\min} = \sigma^{\min}([B_1^T\ B_2^T]^T)$, $q_{\min}^- = \lambda_{\min}(R_L)$, and
$p^+ = \lambda_{\max}(R_U)$. Then $0 < \sigma_{\min}$ and every eigenvalue of $\mathcal{A}$
lies in $[q_{\min}^-, (\mu_1^{\max} - \sqrt{(\mu_1^{\max})^2 + 4\sigma_{\min}^2})/2] \cup
[\mu_1^{\min}, p^+]$. -/
theorem eigenvalues_arrowMatrix_mem_Icc_union
    {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃] [Nonempty n₁] [Nonempty n₂] [Nonempty n₃]
    {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ} {A₃ : Matrix n₃ n₃ ℝ}
    {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₁ ℝ}
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosSemidef) (hA₃ : A₃.PosSemidef)
    (hB₁ : B₁.HasFullRowRank) (hB₂ : B₂.HasFullRowRank)
    (hdisj : LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin = ⊥)
    (hM : (arrowMatrix A₁ A₂ A₃ B₁ B₂).IsHermitian :=
      isHermitian_arrowMatrix hA₁.isHermitian hA₂.isHermitian hA₃.isHermitian B₁ B₂)
    (hRU : (arrowReducedUpper (maxEig hA₁.isHermitian) (minEig hA₂.isHermitian)
      (minEig hA₃.isHermitian) (maxRowSingularValue B₁) (maxRowSingularValue B₂)).IsHermitian :=
      isSymm_arrowReducedUpper _ _ _ _ _)
    (hRL : (arrowReducedLower (minEig hA₁.isHermitian) (maxEig hA₂.isHermitian)
      (maxEig hA₃.isHermitian) (maxRowSingularValue B₁) (maxRowSingularValue B₂)).IsHermitian :=
      isSymm_arrowReducedLower _ _ _ _ _) :
    let μ₁min := minEig hA₁.isHermitian
    let μ₁max := maxEig hA₁.isHermitian
    let σmin := minRowSingularValue (Matrix.fromRows B₁ B₂)
    let qMin := hRL.minEigenvalue
    let pPlus := hRU.maxEigenvalue
    0 < σmin ∧ ∀ k : (n₁ ⊕ n₂) ⊕ n₃,
      hM.eigenvalues k ∈
        Set.Icc qMin ((μ₁max - Real.sqrt (μ₁max ^ 2 + 4 * σmin ^ 2)) / 2) ∪
          Set.Icc μ₁min pPlus := by
  dsimp only
  let B : Matrix (n₂ ⊕ n₃) n₁ ℝ := Matrix.fromRows B₁ B₂
  let C : Matrix (n₂ ⊕ n₃) (n₂ ⊕ n₃) ℝ := Matrix.fromBlocks A₂ 0 0 A₃
  have hB : B.HasFullRowRank := hasFullRowRank_of_disjoint_range hB₁ hB₂ hdisj
  refine ⟨minRowSingularValue_pos_of_hasFullRowRank hB, fun k ↦ ?_⟩
  let e : (n₁ ⊕ n₂) ⊕ n₃ ≃ n₁ ⊕ (n₂ ⊕ n₃) := Equiv.sumAssoc n₁ n₂ n₃
  have heq : Matrix.reindex e e (arrowMatrix A₁ A₂ A₃ B₁ B₂) =
      Matrix.fromBlocks A₁ Bᵀ B (-C) := by
    rw [arrowMatrix_def, Matrix.fromBlocks3_def]
    ext r c
    rcases r with i | (j | l) <;> rcases c with i' | (j' | l') <;> simp [e, B, C]
  have hC : C.PosSemidef := posSemidef_fromBlocks_diag hA₂ hA₃
  have hS : (Matrix.fromBlocks A₁ Bᵀ B (-C)).IsHermitian :=
    Matrix.isHermitian_fromBlocks_saddle B hA₁.isHermitian hC.isHermitian
  obtain ⟨k', hk'⟩ := mem_range_eigenvalues_of_reindex e heq hM hS k
  have hsp := eigenvalues_classicalSaddlePoint_mem_Icc_union hA₁ hC hB hS k'
  rw [← hk'] at hsp
  have hlo := minEigenvalue_arrowReducedLower_le_eigenvalues_arrowMatrix
    (minEig_mul_dotProduct_le hA₁.isHermitian) (dotProduct_le_maxEig_mul hA₂.isHermitian)
    (dotProduct_le_maxEig_mul hA₃.isHermitian) (maxRowSingularValue_nonneg B₁)
    (dotProduct_transpose_mulVec_le_sq_maxRowSingularValue B₁) (maxRowSingularValue_nonneg B₂)
    (dotProduct_transpose_mulVec_le_sq_maxRowSingularValue B₂) hM hRL k
  have hhi := eigenvalues_arrowMatrix_le_maxEigenvalue_arrowReducedUpper
    (dotProduct_le_maxEig_mul hA₁.isHermitian) (minEig_mul_dotProduct_le hA₂.isHermitian)
    (minEig_mul_dotProduct_le hA₃.isHermitian) (maxRowSingularValue_nonneg B₁)
    (dotProduct_transpose_mulVec_le_sq_maxRowSingularValue B₁) (maxRowSingularValue_nonneg B₂)
    (dotProduct_transpose_mulVec_le_sq_maxRowSingularValue B₂) hM hRU k
  rcases hsp with ⟨_, hsp_neg⟩ | ⟨hsp_pos, _⟩
  · exact Or.inl ⟨hlo, hsp_neg⟩
  · exact Or.inr ⟨hsp_pos, hhi⟩

private lemma exists_unit_minRowSingularValue_vec {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [Nonempty m] (B : Matrix m n ℝ) :
    ∃ y : m → ℝ, y ⬝ᵥ y = 1 ∧ (Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ y) = minRowSingularValue B ^ 2 := by
  have hpsd := Matrix.posSemidef_transpose_mul_self Bᵀ
  obtain ⟨k, hk⟩ := hpsd.isHermitian.isLeast_range_eigenvalues_minEigenvalue.1
  set y : m → ℝ := (hpsd.isHermitian.eigenvectorBasis k).ofLp
  have hy_norm : y ⬝ᵥ y = 1 := by
    have hsq : ‖hpsd.isHermitian.eigenvectorBasis k‖ ^ 2 = 1 := by
      rw [hpsd.isHermitian.eigenvectorBasis.orthonormal.1 k, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [y, dotProduct, Real.norm_eq_abs, sq] using hsq
  have hy_quad : (Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ y) = minRowSingularValue B ^ 2 := by
    have heig : (Bᵀᵀ * Bᵀ) *ᵥ y = hpsd.isHermitian.eigenvalues k • y :=
      hpsd.isHermitian.mulVec_eigenvectorBasis k
    have hquad : (Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ y) = y ⬝ᵥ ((Bᵀᵀ * Bᵀ) *ᵥ y) := by
      rw [transpose_transpose, ← mulVec_mulVec, ← dotProduct_transpose_mulVec_comm B]
    rw [hquad, heig, dotProduct_smul, smul_eq_mul, hy_norm, mul_one, hk,
      ← minEig_eq_minEigenvalue, minRowSingularValue_def,
      Real.sq_sqrt (minEig_nonneg_of_posSemidef hpsd)]
  exact ⟨y, hy_norm, hy_quad⟩

private lemma transpose_fromRows_mulVec_sumElim {n₁ n₂ n₃ : Type*} [Fintype n₂] [Fintype n₃]
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₁ ℝ) (y₁ : n₂ → ℝ) (y₂ : n₃ → ℝ) :
    (Matrix.fromRows B₁ B₂)ᵀ *ᵥ Sum.elim y₁ y₂ = B₁ᵀ *ᵥ y₁ + B₂ᵀ *ᵥ y₂ := by
  simp only [Matrix.transpose_fromRows, Matrix.fromCols_mulVec,
    Sum.elim_comp_inl, Sum.elim_comp_inr]

/-- **Remark 2 (orthogonal blocks)**: when $B_1 B_2^T = 0$, the smallest row singular value of
`Matrix.fromRows B₁ B₂` equals `min (minRowSingularValue B₁) (minRowSingularValue B₂)`. -/
theorem minRowSingularValue_fromRows_eq_min_of_mul_transpose_eq_zero
    {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₂] [DecidableEq n₃] [Nonempty n₂] [Nonempty n₃]
    {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₁ ℝ} (hB₁₂ : B₁ * B₂ᵀ = 0) :
    minRowSingularValue (Matrix.fromRows B₁ B₂) =
      min (minRowSingularValue B₁) (minRowSingularValue B₂) := by
  set B := Matrix.fromRows B₁ B₂
  set σ := minRowSingularValue B
  set σ₁ := minRowSingularValue B₁; set σ₂ := minRowSingularValue B₂
  have hσ_nn : 0 ≤ σ := minRowSingularValue_nonneg B
  have hσ₁_nn : 0 ≤ σ₁ := minRowSingularValue_nonneg B₁
  have hσ₂_nn : 0 ≤ σ₂ := minRowSingularValue_nonneg B₂
  have hle₁ : σ ≤ σ₁ := by
    obtain ⟨y₁, hy₁_norm, hy₁_quad⟩ := exists_unit_minRowSingularValue_vec B₁
    have hsum : Sum.elim y₁ (0 : n₃ → ℝ) ⬝ᵥ Sum.elim y₁ (0 : n₃ → ℝ) = 1 := by
      simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
        mul_zero, Finset.sum_const_zero, add_zero]; exact hy₁_norm
    have hquad : (Bᵀ *ᵥ Sum.elim y₁ (0 : n₃ → ℝ)) ⬝ᵥ (Bᵀ *ᵥ Sum.elim y₁ (0 : n₃ → ℝ)) =
        σ₁ ^ 2 := by
      rw [show B = Matrix.fromRows B₁ B₂ from rfl, transpose_fromRows_mulVec_sumElim,
        mulVec_zero, add_zero]; exact hy₁_quad
    have hbound := sq_minRowSingularValue_mul_dotProduct_le_transpose B (Sum.elim y₁ 0)
    rw [hsum, mul_one, hquad] at hbound; nlinarith
  have hle₂ : σ ≤ σ₂ := by
    obtain ⟨y₂, hy₂_norm, hy₂_quad⟩ := exists_unit_minRowSingularValue_vec B₂
    have hsum : Sum.elim (0 : n₂ → ℝ) y₂ ⬝ᵥ Sum.elim (0 : n₂ → ℝ) y₂ = 1 := by
      simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
        mul_zero, Finset.sum_const_zero, zero_add]; exact hy₂_norm
    have hquad : (Bᵀ *ᵥ Sum.elim (0 : n₂ → ℝ) y₂) ⬝ᵥ (Bᵀ *ᵥ Sum.elim (0 : n₂ → ℝ) y₂) =
        σ₂ ^ 2 := by
      rw [show B = Matrix.fromRows B₁ B₂ from rfl, transpose_fromRows_mulVec_sumElim,
        mulVec_zero, zero_add]; exact hy₂_quad
    have hbound := sq_minRowSingularValue_mul_dotProduct_le_transpose B (Sum.elim 0 y₂)
    rw [hsum, mul_one, hquad] at hbound; nlinarith
  have hge : min σ₁ σ₂ ≤ σ := by
    obtain ⟨y, hy_norm, hy_quad⟩ := exists_unit_minRowSingularValue_vec B
    let y₁ : n₂ → ℝ := y ∘ Sum.inl; let y₂ : n₃ → ℝ := y ∘ Sum.inr
    have hy_eq : Sum.elim y₁ y₂ = y := by ext (i | j) <;> rfl
    have hnorm_sum : y₁ ⬝ᵥ y₁ + y₂ ⬝ᵥ y₂ = 1 := by
      have h1 : Sum.elim y₁ y₂ ⬝ᵥ Sum.elim y₁ y₂ = y₁ ⬝ᵥ y₁ + y₂ ⬝ᵥ y₂ := by
        simp [dotProduct, Fintype.sum_sum_type]
      rw [← h1, hy_eq, hy_norm]
    have horth : (B₁ᵀ *ᵥ y₁) ⬝ᵥ (B₂ᵀ *ᵥ y₂) = 0 := by
      rw [dotProduct_comm, dotProduct_transpose_mulVec_comm B₁, mulVec_mulVec, hB₁₂,
        zero_mulVec, dotProduct_zero]
    have horth' : (B₂ᵀ *ᵥ y₂) ⬝ᵥ (B₁ᵀ *ᵥ y₁) = 0 := by rw [dotProduct_comm, horth]
    have hBy : (Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ y) =
        (B₁ᵀ *ᵥ y₁) ⬝ᵥ (B₁ᵀ *ᵥ y₁) + (B₂ᵀ *ᵥ y₂) ⬝ᵥ (B₂ᵀ *ᵥ y₂) := by
      rw [← hy_eq, show B = Matrix.fromRows B₁ B₂ from rfl, transpose_fromRows_mulVec_sumElim,
        add_dotProduct, dotProduct_add, dotProduct_add, horth, horth', add_zero, zero_add]
    have hb₁ := sq_minRowSingularValue_mul_dotProduct_le_transpose B₁ y₁
    have hb₂ := sq_minRowSingularValue_mul_dotProduct_le_transpose B₂ y₂
    have hm_nn : 0 ≤ min σ₁ σ₂ := le_min hσ₁_nn hσ₂_nn
    have hm₁ := pow_le_pow_left₀ hm_nn (min_le_left σ₁ σ₂) 2
    have hm₂ := pow_le_pow_left₀ hm_nn (min_le_right σ₁ σ₂) 2
    have hsq1 := (mul_le_mul_of_nonneg_right hm₁ (dotProduct_self_nonneg_real y₁)).trans hb₁
    have hsq2 := (mul_le_mul_of_nonneg_right hm₂ (dotProduct_self_nonneg_real y₂)).trans hb₂
    have hsq_le : (min σ₁ σ₂) ^ 2 ≤ σ ^ 2 := by nlinarith
    nlinarith
  exact le_antisymm (le_min hle₁ hle₂) hge

/-- **Remark 2 (nontrivial range intersection)**: when
$\mathrm{range}(B_1^T) \cap \mathrm{range}(B_2^T) \ne \{0\}$, the smallest row singular
value of `Matrix.fromRows B₁ B₂` is `0`, collapsing Lemma 3's upper negative bound to `0`. -/
theorem minRowSingularValue_fromRows_eq_zero_of_range_inter_ne_bot
    {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₂] [DecidableEq n₃] [Nonempty (n₂ ⊕ n₃)]
    {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₁ ℝ}
    (hinter : LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin ≠ ⊥) :
    minRowSingularValue (Matrix.fromRows B₁ B₂) = 0 := by
  obtain ⟨z, ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩, hz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinter
  change B₁ᵀ *ᵥ y₁ = z at hy₁; change B₂ᵀ *ᵥ y₂ = z at hy₂
  let y : n₂ ⊕ n₃ → ℝ := Sum.elim y₁ (-y₂)
  have hy_ne : y ≠ 0 := by
    intro hy0
    have hy₁0 : y₁ = 0 := funext fun i ↦ congr_fun hy0 (Sum.inl i)
    rw [hy₁0, mulVec_zero] at hy₁; exact hz hy₁.symm
  have hy_pos : 0 < y ⬝ᵥ y := dotProduct_self_pos hy_ne
  have hBy : (Matrix.fromRows B₁ B₂)ᵀ *ᵥ y = 0 := by
    dsimp [y]; rw [transpose_fromRows_mulVec_sumElim, mulVec_neg, hy₁, hy₂, add_neg_cancel]
  have hbound := sq_minRowSingularValue_mul_dotProduct_le_transpose (Matrix.fromRows B₁ B₂) y
  rw [hBy, dotProduct_zero] at hbound
  have hsq_le : minRowSingularValue (Matrix.fromRows B₁ B₂) ^ 2 ≤ 0 := by nlinarith
  exact sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))

/-- Remark 2 corollary: when $\mathrm{range}(B_1^T) \cap \mathrm{range}(B_2^T) \ne \{0\}$,
Lemma 3's upper negative eigenvalue bound reduces to `0`. -/
theorem upperNegBound_fromRows_eq_zero_of_range_inter_ne_bot
    {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₂] [DecidableEq n₃] [Nonempty (n₂ ⊕ n₃)]
    {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₁ ℝ}
    (hinter : LinearMap.range B₁ᵀ.mulVecLin ⊓ LinearMap.range B₂ᵀ.mulVecLin ≠ ⊥)
    {μ₁max : ℝ} (hμ₁ : 0 ≤ μ₁max) :
    (μ₁max - Real.sqrt (μ₁max ^ 2 + 4 * minRowSingularValue (Matrix.fromRows B₁ B₂) ^ 2)) / 2 =
      0 := by
  rw [minRowSingularValue_fromRows_eq_zero_of_range_inter_ne_bot hinter]
  simp [Real.sqrt_sq hμ₁]

end Theorem5AndRemark2

end Papers.arxiv_2605_14157
