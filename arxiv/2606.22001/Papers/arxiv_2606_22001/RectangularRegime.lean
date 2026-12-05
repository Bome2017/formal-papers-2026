module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Buescu, Saber N. Elaydi, and
   Henrique M. Oliveira, "Evolutionary Entropy Shapes Reproductive Lifespan in Age-Structured
   Populations", arXiv:2606.22001 (v1), https://arxiv.org/abs/2606.22001. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Papers.arxiv_2606_22001.ExponentialSurvivorship
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Entropy Maximization in the Rectangular Survivorship Limit

This module formalizes Remark 4.5 and Section 4.2 of Buescu, Elaydi, and Oliveira
(`arXiv:2606.22001v1`): the continuous natural extension
$F(x) = \frac{\log(x - A + 1)}{(A + x) / 2}$ of the rectangular-limit evolutionary entropy
functional, its derivative and transcendental critical-point equation, the closed-form unique
continuous global maximizer $D^\ast = A - 1 + \exp(1 + W((2A - 1)/e))$ in terms of the principal
branch of the Lambert $W$ function, and localization of the discrete integer maximizer to the
adjacent integers $\{\lfloor D^\ast \rfloor, \lceil D^\ast \rceil\}$.

## Main declarations

* `Papers.arxiv_2606_22001.rectEntropyExt`,
  `Papers.arxiv_2606_22001.intervalEvolEntropy_eq_rectEntropyExt_of_const`: continuous natural
  extension $F(x)$ and agreement with the discrete uniform-survivorship evolutionary entropy at
  integer endpoints $D \ge A$.
* `Papers.arxiv_2606_22001.hasDerivAt_rectEntropyExt`,
  `Papers.arxiv_2606_22001.deriv_rectEntropyExt`,
  `Papers.arxiv_2606_22001.deriv_rectEntropyExt_eq_zero_iff`,
  `Papers.arxiv_2606_22001.rectCritical_iff_mul_log_sub`: derivative formula and critical-point
  equation $(A + x)/(x - A + 1) = \log(x - A + 1)$, equivalently $u \log u - u = 2A - 1$.
* `Papers.arxiv_2606_22001.rectMaximizer`, `Papers.arxiv_2606_22001.lt_rectMaximizer`,
  `Papers.arxiv_2606_22001.deriv_rectEntropyExt_eq_zero_iff_eq_rectMaximizer`,
  `Papers.arxiv_2606_22001.rectEntropyExt_lt_rectMaximizer`,
  `Papers.arxiv_2606_22001.isMaxOn_rectEntropyExt_rectMaximizer`: closed-form Lambert $W$
  maximizer $D^\ast$, critical-point uniqueness, and strict global optimality on $[A, \infty)$.
* `Papers.arxiv_2606_22001.exists_mem_adjacent_isMaxOn_rectEntropyExt`,
  `Papers.arxiv_2606_22001.exists_mem_adjacent_clamped_isMaxOn_rectEntropyExt`: discrete global
  maximum over integers $D \ge A$ lies in $\{\lfloor D^\ast \rfloor, \lceil D^\ast \rceil\}$, and
  over $\{A, \dots, \omega\}$ lies in
  $\{\min(\lfloor D^\ast \rfloor, \omega), \min(\lceil D^\ast \rceil, \omega)\}$.
* `Papers.arxiv_2606_22001.rectMaximizer_469_not_nearest_optimizer`: counterexample at $A = 469$
  showing that the integer nearest to $D^\ast$ ($682$) is strictly suboptimal compared to $683$.

## Source correspondence

* Remark 4.5: `rectEntropyExt_natCast`,
  `intervalEvolEntropy_eq_rectEntropyExt_of_const`, `exists_mem_adjacent_isMaxOn_rectEntropyExt`,
  `exists_mem_adjacent_clamped_isMaxOn_rectEntropyExt`.
* Section 4.2:
  `rectEntropyExt` through `isMaxOn_rectEntropyExt_rectMaximizer`,
  `rectMaximizer_469_not_nearest_optimizer`.

## Formalization Notes

* Nearest-integer claim in the rectangular regime (`evolutionary_entropy.tex:2453-2457`,
  `arXiv:2606.22001v1`): the source states that the discrete optimizer is "the integer nearest to
  $D^\ast$ in $\{A, \dots, \omega\}$." Because $F(x)$ is asymmetric around $D^\ast$, the nearest
  integer need not maximize $F$: at $A = 469$, $D^\ast \in (682, 682.5)$ so $682$ is strictly
  nearer to $D^\ast$ than $683$, yet $F(469, 682) < F(469, 683)$
  (`rectMaximizer_469_not_nearest_optimizer`). The sharp characterization is that the maximizer on
  $\{A, \dots, \omega\}$ belongs to
  $\{\min(\lfloor D^\ast \rfloor, \omega), \min(\lceil D^\ast \rceil, \omega)\}$
  (`exists_mem_adjacent_clamped_isMaxOn_rectEntropyExt`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2606_22001

noncomputable section

/-! ### Continuous natural extension and Lambert $W$ optimization -/

/-- Natural real-variable extension $F(x) = \frac{\log(x - A + 1)}{(A + x) / 2}$ of the
rectangular-limit evolutionary entropy functional. -/
def rectEntropyExt (A x : ℝ) : ℝ := Real.log (x - A + 1) / ((A + x) / 2)

theorem rectEntropyExt_def (A x : ℝ) :
    rectEntropyExt A x = Real.log (x - A + 1) / ((A + x) / 2) := by rfl

/-- At integer endpoints $D \ge A$, `rectEntropyExt (A : ℝ) (D : ℝ) = log n / μ`. -/
theorem rectEntropyExt_natCast {A D : ℕ} (hAD : A ≤ D) :
    rectEntropyExt (A : ℝ) (D : ℝ) = Real.log (windowLen A D : ℝ) / windowMidpoint A D := by
  rw [rectEntropyExt_def, cast_windowLen hAD, windowMidpoint_def]

/-- For constant positive survivorship weights $\ell_j = c > 0$ on $[A, D]$ ($A \le D$),
the discrete evolutionary entropy `intervalEvolEntropy ell A D` agrees with
`rectEntropyExt (A : ℝ) (D : ℝ)`. -/
theorem intervalEvolEntropy_eq_rectEntropyExt_of_const {ell : ℕ → ℝ} {A D : ℕ} {c : ℝ}
    (hAD : A ≤ D) (hc : 0 < c) (hconst : ∀ j ∈ Finset.Icc A D, ell j = c) :
    intervalEvolEntropy ell A D = rectEntropyExt (A : ℝ) (D : ℝ) := by
  rw [intervalEvolEntropy_of_const hAD hc hconst, rectEntropyExt_natCast hAD]

@[simp, grind =] theorem rectEntropyExt_self (A : ℝ) : rectEntropyExt A A = 0 := by
  rw [rectEntropyExt_def]; simp

/-- Derivative of `rectEntropyExt A` for $0 < A \le x$:
$F'(x) = \frac{2 ((A + x) / (x - A + 1) - \log(x - A + 1))}{(A + x)^2}$. -/
theorem hasDerivAt_rectEntropyExt {A x : ℝ} (hA : 0 < A) (hx : A ≤ x) :
    HasDerivAt (rectEntropyExt A)
      (2 * ((A + x) / (x - A + 1) - Real.log (x - A + 1)) / (A + x) ^ 2) x := by
  have hu_pos : 0 < x - A + 1 := by linarith
  have hAx_pos : 0 < A + x := by linarith
  have h1 : HasDerivAt (fun t : ℝ ↦ t - A + 1) 1 x := by
    simpa using ((hasDerivAt_id x).sub_const A).add_const (1 : ℝ)
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (t - A + 1)) (1 / (x - A + 1)) x := by
    simpa [one_div] using h1.log (ne_of_gt hu_pos)
  have hden : HasDerivAt (fun t : ℝ ↦ (A + t) / 2) (1 / 2) x := by
    simpa using ((hasDerivAt_id x).const_add A).div_const (2 : ℝ)
  have hdiv := hlog.div hden (ne_of_gt (half_pos hAx_pos))
  rw [show rectEntropyExt A = fun t : ℝ ↦ Real.log (t - A + 1) / ((A + t) / 2) from
    funext (rectEntropyExt_def A)]
  convert hdiv using 1; field_simp [ne_of_gt hu_pos, ne_of_gt hAx_pos]

/-- Value of `deriv (rectEntropyExt A) x` for $0 < A \le x$. -/
theorem deriv_rectEntropyExt {A x : ℝ} (hA : 0 < A) (hx : A ≤ x) :
    deriv (rectEntropyExt A) x =
      2 * ((A + x) / (x - A + 1) - Real.log (x - A + 1)) / (A + x) ^ 2 :=
  (hasDerivAt_rectEntropyExt hA hx).deriv

/-- Critical-point equation of `rectEntropyExt A`: for $0 < A \le x$,
$F'(x) = 0 \iff \frac{A + x}{x - A + 1} = \log(x - A + 1)$. -/
theorem deriv_rectEntropyExt_eq_zero_iff {A x : ℝ} (hA : 0 < A) (hx : A ≤ x) :
    deriv (rectEntropyExt A) x = 0 ↔ (A + x) / (x - A + 1) = Real.log (x - A + 1) := by
  have hAx_ne : (A + x) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
  rw [deriv_rectEntropyExt hA hx, div_eq_zero_iff, or_iff_left hAx_ne,
    mul_eq_zero, or_iff_right (by norm_num : (2 : ℝ) ≠ 0), sub_eq_zero]

/-- In terms of $u = x - A + 1$, $(A + x) / u = \log u \iff u \log u - u = 2 A - 1$. -/
theorem rectCritical_iff_mul_log_sub {A x : ℝ} (hx : A ≤ x) :
    (A + x) / (x - A + 1) = Real.log (x - A + 1) ↔
      (x - A + 1) * Real.log (x - A + 1) - (x - A + 1) = 2 * A - 1 := by
  rw [div_eq_iff (by linarith : x - A + 1 ≠ 0)]; constructor <;> intro h <;> linarith

/-- The continuous rectangular-limit evolutionary entropy maximizer
$D^\ast = A - 1 + \exp(1 + W((2 A - 1) / e))$. -/
def rectMaximizer (A : ℝ) : ℝ :=
  A - 1 + Real.exp (1 + Real.lambertW ((2 * A - 1) / Real.exp 1))

theorem rectMaximizer_def (A : ℝ) :
    rectMaximizer A = A - 1 + Real.exp (1 + Real.lambertW ((2 * A - 1) / Real.exp 1)) := by rfl

/-- For $A \ge 1 / 2$, `A < rectMaximizer A`. -/
theorem lt_rectMaximizer {A : ℝ} (hA : 1 / 2 ≤ A) : A < rectMaximizer A := by
  have hW : 0 ≤ Real.lambertW ((2 * A - 1) / Real.exp 1) :=
    Real.lambertW_nonneg (div_nonneg (by linarith) (le_of_lt (Real.exp_pos 1)))
  have hexp : 1 < Real.exp (1 + Real.lambertW ((2 * A - 1) / Real.exp 1)) :=
    Real.one_lt_exp_iff.mpr (by linarith)
  rw [rectMaximizer_def]; linarith

private lemma mul_log_sub_eq_exp_one_mul {u : ℝ} (hu : 0 < u) :
    u * Real.log u - u = Real.exp 1 * ((Real.log u - 1) * Real.exp (Real.log u - 1)) := by
  rw [Real.exp_sub, Real.exp_log hu]; field_simp [ne_of_gt (Real.exp_pos 1)]

private lemma neg_exp_neg_one_le_rectArg {A : ℝ} (hA : 1 / 2 ≤ A) :
    -Real.exp (-1) ≤ (2 * A - 1) / Real.exp 1 := by
  have h0 : 0 ≤ (2 * A - 1) / Real.exp 1 := div_nonneg (by linarith) (le_of_lt (Real.exp_pos 1))
  linarith [Real.exp_pos (-1)]

/-- `rectMaximizer A` ($A \ge 1 / 2$) satisfies the critical-point equation
$(A + D^\ast) / (D^\ast - A + 1) = \log(D^\ast - A + 1)$. -/
theorem rectCritical_rectMaximizer {A : ℝ} (hA : 1 / 2 ≤ A) :
    (A + rectMaximizer A) / (rectMaximizer A - A + 1) =
      Real.log (rectMaximizer A - A + 1) := by
  rw [rectCritical_iff_mul_log_sub (le_of_lt (lt_rectMaximizer hA))]
  have hu : rectMaximizer A - A + 1 =
      Real.exp (1 + Real.lambertW ((2 * A - 1) / Real.exp 1)) := by rw [rectMaximizer_def]; ring
  rw [hu, mul_log_sub_eq_exp_one_mul (Real.exp_pos _), Real.log_exp, add_sub_cancel_left,
    Real.lambertW_mul_exp (neg_exp_neg_one_le_rectArg hA),
    mul_div_cancel₀ _ (ne_of_gt (Real.exp_pos 1))]

/-- At $x = \text{rectMaximizer } A$ ($A \ge 1 / 2$), `deriv (rectEntropyExt A) x = 0`. -/
theorem deriv_rectEntropyExt_rectMaximizer {A : ℝ} (hA : 1 / 2 ≤ A) :
    deriv (rectEntropyExt A) (rectMaximizer A) = 0 :=
  (deriv_rectEntropyExt_eq_zero_iff (by linarith) (le_of_lt (lt_rectMaximizer hA))).mpr
    (rectCritical_rectMaximizer hA)

private lemma rectSub_le_iff {A x : ℝ} (hA : 1 / 2 ≤ A) (hx : A ≤ x) :
    ((x - A + 1) * Real.log (x - A + 1) - (x - A + 1) ≤ 2 * A - 1 ↔ x ≤ rectMaximizer A) ∧
      (2 * A - 1 ≤ (x - A + 1) * Real.log (x - A + 1) - (x - A + 1) ↔ rectMaximizer A ≤ x) := by
  have hu_pos : 0 < x - A + 1 := by linarith
  have hw_ge : -1 ≤ Real.log (x - A + 1) - 1 := by
    linarith [Real.log_nonneg (by linarith : 1 ≤ x - A + 1)]
  have harg := neg_exp_neg_one_le_rectArg hA
  have h1 : (x - A + 1) * Real.log (x - A + 1) - (x - A + 1) ≤ 2 * A - 1 ↔
      (Real.log (x - A + 1) - 1) * Real.exp (Real.log (x - A + 1) - 1) ≤
        (2 * A - 1) / Real.exp 1 := by
    rw [mul_log_sub_eq_exp_one_mul hu_pos, le_div_iff₀ (Real.exp_pos 1), mul_comm (Real.exp 1)]
  have h2 : 2 * A - 1 ≤ (x - A + 1) * Real.log (x - A + 1) - (x - A + 1) ↔
      (2 * A - 1) / Real.exp 1 ≤
        (Real.log (x - A + 1) - 1) * Real.exp (Real.log (x - A + 1) - 1) := by
    rw [mul_log_sub_eq_exp_one_mul hu_pos, div_le_iff₀ (Real.exp_pos 1), mul_comm (Real.exp 1)]
  rw [h1, ← Real.le_lambertW_iff harg hw_ge, h2, ← Real.lambertW_le_iff harg hw_ge]
  have hlog_le : Real.log (x - A + 1) - 1 ≤ Real.lambertW ((2 * A - 1) / Real.exp 1) ↔
      x ≤ rectMaximizer A := by
    rw [sub_le_iff_le_add', Real.log_le_iff_le_exp hu_pos, rectMaximizer_def]
    constructor <;> intro h <;> linarith
  have hle_log : Real.lambertW ((2 * A - 1) / Real.exp 1) ≤ Real.log (x - A + 1) - 1 ↔
      rectMaximizer A ≤ x := by
    rw [le_sub_iff_add_le', Real.le_log_iff_exp_le hu_pos, rectMaximizer_def]
    constructor <;> intro h <;> linarith
  exact ⟨hlog_le, hle_log⟩

/-- Uniqueness of the critical point on $[A, \infty)$ ($A \ge 1 / 2$): for $x \ge A$,
`deriv (rectEntropyExt A) x = 0 ↔ x = rectMaximizer A`. -/
theorem deriv_rectEntropyExt_eq_zero_iff_eq_rectMaximizer {A x : ℝ}
    (hA : 1 / 2 ≤ A) (hx : A ≤ x) :
    deriv (rectEntropyExt A) x = 0 ↔ x = rectMaximizer A := by
  rw [deriv_rectEntropyExt_eq_zero_iff (by linarith) hx, rectCritical_iff_mul_log_sub hx,
    le_antisymm_iff, (rectSub_le_iff hA hx).1, (rectSub_le_iff hA hx).2, ← le_antisymm_iff]

private lemma deriv_rectEntropyExt_pos_of_lt {A x : ℝ} (hA : 1 / 2 ≤ A)
    (hxA : A ≤ x) (hx : x < rectMaximizer A) : 0 < deriv (rectEntropyExt A) x := by
  have hu_pos : 0 < x - A + 1 := by linarith
  have hsub_lt : (x - A + 1) * Real.log (x - A + 1) - (x - A + 1) < 2 * A - 1 := by
    simpa only [not_le] using (rectSub_le_iff hA hxA).2.not.mpr (not_le_of_gt hx)
  have hnum_pos : 0 < (A + x) / (x - A + 1) - Real.log (x - A + 1) := by
    rw [sub_pos, lt_div_iff₀ hu_pos]; linarith
  rw [deriv_rectEntropyExt (by linarith) hxA]
  have hAx_pos : 0 < (A + x) ^ 2 := sq_pos_of_pos (by linarith)
  positivity

private lemma deriv_rectEntropyExt_neg_of_gt {A x : ℝ} (hA : 1 / 2 ≤ A)
    (hx : rectMaximizer A < x) : deriv (rectEntropyExt A) x < 0 := by
  have hxA : A ≤ x := le_of_lt ((lt_rectMaximizer hA).trans hx)
  have hu_pos : 0 < x - A + 1 := by linarith
  have hsub_gt : 2 * A - 1 < (x - A + 1) * Real.log (x - A + 1) - (x - A + 1) := by
    simpa only [not_le] using (rectSub_le_iff hA hxA).1.not.mpr (not_le_of_gt hx)
  have hnum_neg : (A + x) / (x - A + 1) - Real.log (x - A + 1) < 0 := by
    rw [sub_neg, div_lt_iff₀ hu_pos]; linarith
  rw [deriv_rectEntropyExt (by linarith) hxA]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg zero_lt_two hnum_neg)
    (sq_pos_of_pos (by linarith))

private lemma continuousOn_rectEntropyExt {A : ℝ} (hA : 0 < A) :
    ContinuousOn (rectEntropyExt A) (Set.Ici A) :=
  fun _ hx ↦ (hasDerivAt_rectEntropyExt hA hx).continuousAt.continuousWithinAt

/-- `rectEntropyExt A` ($A \ge 1 / 2$) is strictly increasing on $[A, D^\ast]$. -/
theorem strictMonoOn_rectEntropyExt_Icc {A : ℝ} (hA : 1 / 2 ≤ A) :
    StrictMonoOn (rectEntropyExt A) (Set.Icc A (rectMaximizer A)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc A (rectMaximizer A))
    ((continuousOn_rectEntropyExt (by linarith)).mono Set.Icc_subset_Ici_self) fun y hy ↦ ?_
  rw [interior_Icc] at hy
  exact deriv_rectEntropyExt_pos_of_lt hA (le_of_lt hy.1) hy.2

/-- `rectEntropyExt A` ($A \ge 1 / 2$) is strictly decreasing on $[D^\ast, \infty)$. -/
theorem strictAntiOn_rectEntropyExt_Ici {A : ℝ} (hA : 1 / 2 ≤ A) :
    StrictAntiOn (rectEntropyExt A) (Set.Ici (rectMaximizer A)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici (rectMaximizer A))
    ((continuousOn_rectEntropyExt (by linarith)).mono
      (Set.Ici_subset_Ici.mpr (le_of_lt (lt_rectMaximizer hA)))) fun y hy ↦ ?_
  rw [interior_Ici] at hy
  exact deriv_rectEntropyExt_neg_of_gt hA hy

/-- Strict global optimality of `rectMaximizer A` on $[A, \infty)$ ($A \ge 1 / 2$): for every
$x \ge A$ with $x \ne \text{rectMaximizer } A$,
`rectEntropyExt A x < rectEntropyExt A (rectMaximizer A)`. -/
theorem rectEntropyExt_lt_rectMaximizer {A x : ℝ} (hA : 1 / 2 ≤ A)
    (hx : x ∈ Set.Ici A) (hne : x ≠ rectMaximizer A) :
    rectEntropyExt A x < rectEntropyExt A (rectMaximizer A) := by
  have hxA : A ≤ x := hx
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact strictMonoOn_rectEntropyExt_Icc hA
      ⟨hxA, le_of_lt hlt⟩ ⟨le_of_lt (lt_rectMaximizer hA), le_rfl⟩ hlt
  · exact strictAntiOn_rectEntropyExt_Ici hA Set.self_mem_Ici (le_of_lt hgt) hgt

/-- `rectMaximizer A` is a global maximizer of `rectEntropyExt A` on $[A, \infty)$ for all
$A \ge 1 / 2$. -/
theorem isMaxOn_rectEntropyExt_rectMaximizer {A : ℝ} (hA : 1 / 2 ≤ A) :
    IsMaxOn (rectEntropyExt A) (Set.Ici A) (rectMaximizer A) := by
  intro x hx
  rcases eq_or_ne x (rectMaximizer A) with rfl | hne
  · exact le_rfl
  · exact le_of_lt (rectEntropyExt_lt_rectMaximizer hA hx hne)

/-- For integer maturity age $A \ge 1$, the discrete rectangular-limit evolutionary entropy over
all integer endpoints $D \ge A$ attains its global maximum at one of the two integers
$\lfloor D^\ast \rfloor$ or $\lceil D^\ast \rceil$ bracketing `rectMaximizer (A : ℝ)`. -/
theorem exists_mem_adjacent_isMaxOn_rectEntropyExt {A : ℕ} (hA : 1 ≤ A) :
    ∃ D_opt : ℕ, (D_opt = ⌊rectMaximizer (A : ℝ)⌋₊ ∨ D_opt = ⌈rectMaximizer (A : ℝ)⌉₊) ∧
      A ≤ D_opt ∧
      ∀ D ≥ A, rectEntropyExt (A : ℝ) (D : ℝ) ≤ rectEntropyExt (A : ℝ) (D_opt : ℝ) := by
  have hA_half : (1 / 2 : ℝ) ≤ (A : ℝ) := by
    have : (1 : ℝ) ≤ (A : ℝ) := Nat.one_le_cast.mpr hA
    linarith
  set x_star := rectMaximizer (A : ℝ)
  have hx_gt : (A : ℝ) < x_star := lt_rectMaximizer hA_half
  have hx_pos : 0 ≤ x_star := by linarith
  have hfloor_ge : A ≤ ⌊x_star⌋₊ := Nat.le_floor hx_gt.le
  have hceil_ge : A ≤ ⌈x_star⌉₊ := hfloor_ge.trans (Nat.floor_le_ceil x_star)
  have hfloor_le : (⌊x_star⌋₊ : ℝ) ≤ x_star := Nat.floor_le hx_pos
  have hle_ceil : x_star ≤ (⌈x_star⌉₊ : ℝ) := Nat.le_ceil x_star
  have hbound : ∀ D ≥ A, rectEntropyExt (A : ℝ) (D : ℝ) ≤
      max (rectEntropyExt (A : ℝ) (⌊x_star⌋₊ : ℝ))
        (rectEntropyExt (A : ℝ) (⌈x_star⌉₊ : ℝ)) := by
    intro D hD
    by_cases hD_le : D ≤ ⌊x_star⌋₊
    · refine le_trans ?_ (le_max_left _ _)
      exact (strictMonoOn_rectEntropyExt_Icc hA_half).monotoneOn
        ⟨Nat.cast_le.mpr hD, (Nat.cast_le.mpr hD_le).trans hfloor_le⟩
        ⟨Nat.cast_le.mpr hfloor_ge, hfloor_le⟩ (Nat.cast_le.mpr hD_le)
    · push Not at hD_le
      have hx_lt_D : x_star < (D : ℝ) :=
        lt_of_lt_of_le (Nat.lt_succ_floor x_star) (Nat.cast_le.mpr hD_le)
      have hceil_le_D : ⌈x_star⌉₊ ≤ D := Nat.ceil_le.mpr hx_lt_D.le
      refine le_trans ?_ (le_max_right _ _)
      exact (strictAntiOn_rectEntropyExt_Ici hA_half).antitoneOn
        hle_ceil hx_lt_D.le (Nat.cast_le.mpr hceil_le_D)
  by_cases hcmp : rectEntropyExt (A : ℝ) (⌈x_star⌉₊ : ℝ) ≤
      rectEntropyExt (A : ℝ) (⌊x_star⌋₊ : ℝ)
  · refine ⟨⌊x_star⌋₊, Or.inl rfl, hfloor_ge, fun D hD ↦ ?_⟩
    simpa [max_eq_left hcmp] using hbound D hD
  · push Not at hcmp
    refine ⟨⌈x_star⌉₊, Or.inr rfl, hceil_ge, fun D hD ↦ ?_⟩
    simpa [max_eq_right hcmp.le] using hbound D hD

/-- Sharp discrete optimizer localization on a finite admissible window $\{A, \dots, \omega\}$
($1 \le A \le \omega$): the global maximum of `rectEntropyExt (A : ℝ)` over `Finset.Icc A ω` is
attained at $\min(\lfloor D^\ast \rfloor, \omega)$ or $\min(\lceil D^\ast \rceil, \omega)$. -/
theorem exists_mem_adjacent_clamped_isMaxOn_rectEntropyExt {A ω : ℕ}
    (hA : 1 ≤ A) (hAω : A ≤ ω) :
    ∃ D_opt ∈ Finset.Icc A ω,
      (D_opt = min ⌊rectMaximizer (A : ℝ)⌋₊ ω ∨ D_opt = min ⌈rectMaximizer (A : ℝ)⌉₊ ω) ∧
      ∀ D ∈ Finset.Icc A ω,
        rectEntropyExt (A : ℝ) (D : ℝ) ≤ rectEntropyExt (A : ℝ) (D_opt : ℝ) := by
  have hA_half : (1 / 2 : ℝ) ≤ (A : ℝ) := by
    have : (1 : ℝ) ≤ (A : ℝ) := Nat.one_le_cast.mpr hA
    linarith
  set x_star := rectMaximizer (A : ℝ)
  have hx_gt : (A : ℝ) < x_star := lt_rectMaximizer hA_half
  have hx_pos : 0 ≤ x_star := by linarith
  have hfloor_ge : A ≤ ⌊x_star⌋₊ := Nat.le_floor hx_gt.le
  have hceil_ge : A ≤ ⌈x_star⌉₊ := hfloor_ge.trans (Nat.floor_le_ceil x_star)
  by_cases hω_le : (ω : ℝ) ≤ x_star
  · have hω_fl : ω ≤ ⌊x_star⌋₊ := Nat.le_floor hω_le
    refine ⟨ω, Finset.mem_Icc.mpr ⟨hAω, le_rfl⟩, Or.inl (min_eq_right hω_fl).symm, ?_⟩
    intro D hD
    rw [Finset.mem_Icc] at hD
    exact (strictMonoOn_rectEntropyExt_Icc hA_half).monotoneOn
      ⟨Nat.cast_le.mpr hD.1, (Nat.cast_le.mpr hD.2).trans hω_le⟩
      ⟨Nat.cast_le.mpr hAω, hω_le⟩ (Nat.cast_le.mpr hD.2)
  · push Not at hω_le
    have hceil_le : ⌈x_star⌉₊ ≤ ω := Nat.ceil_le.mpr hω_le.le
    have hfl_le : ⌊x_star⌋₊ ≤ ω := (Nat.floor_le_ceil x_star).trans hceil_le
    obtain ⟨D_opt, hD_adj, hD_ge, hD_max⟩ := exists_mem_adjacent_isMaxOn_rectEntropyExt hA
    rcases hD_adj with rfl | rfl
    · refine ⟨⌊x_star⌋₊, Finset.mem_Icc.mpr ⟨hD_ge, hfl_le⟩,
        Or.inl (min_eq_left hfl_le).symm, fun D hD ↦ hD_max D (Finset.mem_Icc.mp hD).1⟩
    · refine ⟨⌈x_star⌉₊, Finset.mem_Icc.mpr ⟨hD_ge, hceil_le⟩,
        Or.inr (min_eq_left hceil_le).symm, fun D hD ↦ hD_max D (Finset.mem_Icc.mp hD).1⟩

/-! ### Source-erratum counterexample to the nearest-integer claim -/

private lemma hasDerivAt_log_ratio_one_add_sub {t : ℝ} (ht0 : -1 < t) (ht1 : t < 1) :
    HasDerivAt (fun s : ℝ ↦ Real.log ((1 + s) / (1 - s))) (2 / (1 - t ^ 2)) t := by
  have h1 : 0 < 1 + t := by linarith
  have h2 : 0 < 1 - t := by linarith
  have hq : HasDerivAt (fun s : ℝ ↦ (1 + s) / (1 - s))
      ((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2) t :=
    ((hasDerivAt_id t).const_add 1).div ((hasDerivAt_id t).const_sub 1) h2.ne'
  have hlog := hq.log (div_pos h1 h2).ne'
  convert hlog using 1
  field_simp [h1.ne', h2.ne', (show 1 - t ^ 2 ≠ 0 by nlinarith)]
  ring

private lemma poly_le_log_ratio {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5) ≤ Real.log ((1 + t) / (1 - t)) := by
  set g : ℝ → ℝ := fun s ↦ Real.log ((1 + s) / (1 - s)) - 2 * (s + s ^ 3 / 3 + s ^ 5 / 5)
  have hg_deriv : ∀ s ∈ Set.Icc 0 t,
      HasDerivAt g (2 * s ^ 6 / (1 - s ^ 2)) s := by
    intro s hs
    have hs1 : s < 1 := lt_of_le_of_lt hs.2 ht1
    have hlog := hasDerivAt_log_ratio_one_add_sub (by linarith [hs.1]) hs1
    have hpoly : HasDerivAt (fun u : ℝ ↦ 2 * (u + u ^ 3 / 3 + u ^ 5 / 5))
        (2 * (1 + s ^ 2 + s ^ 4)) s := by
      have h3 : HasDerivAt (fun u : ℝ ↦ u ^ 3 / 3) (s ^ 2) s := by
        convert (hasDerivAt_pow 3 s).div_const (3 : ℝ) using 1; ring
      have h5 : HasDerivAt (fun u : ℝ ↦ u ^ 5 / 5) (s ^ 4) s := by
        convert (hasDerivAt_pow 5 s).div_const (5 : ℝ) using 1; ring
      exact (((hasDerivAt_id s).add h3).add h5).const_mul 2
    convert hlog.sub hpoly using 1
    have hden : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs1]
    field_simp [hden]; ring
  have hmono : MonotoneOn g (Set.Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    have hs' := interior_subset hs
    rw [(hg_deriv s hs').deriv]
    have hden : 0 < 1 - s ^ 2 := by nlinarith [hs'.1, lt_of_le_of_lt hs'.2 ht1]
    positivity
  have h0t := hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at h0t; dsimp only [g] at h0t; linarith

private lemma log_ratio_le_poly {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 3) :
    Real.log ((1 + t) / (1 - t)) ≤ 2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 6) := by
  set h : ℝ → ℝ := fun s ↦
    2 * (s + s ^ 3 / 3 + s ^ 5 / 5 + s ^ 7 / 6) - Real.log ((1 + s) / (1 - s))
  have hh_deriv : ∀ s ∈ Set.Icc 0 t,
      HasDerivAt h (s ^ 6 * (1 - 7 * s ^ 2) / (3 * (1 - s ^ 2))) s := by
    intro s hs
    have hs1 : s < 1 := by linarith [hs.2]
    have hlog := hasDerivAt_log_ratio_one_add_sub (by linarith [hs.1]) hs1
    have hpoly : HasDerivAt (fun u : ℝ ↦ 2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 6))
        (2 * (1 + s ^ 2 + s ^ 4 + 7 * s ^ 6 / 6)) s := by
      have h3 : HasDerivAt (fun u : ℝ ↦ u ^ 3 / 3) (s ^ 2) s := by
        convert (hasDerivAt_pow 3 s).div_const (3 : ℝ) using 1; ring
      have h5 : HasDerivAt (fun u : ℝ ↦ u ^ 5 / 5) (s ^ 4) s := by
        convert (hasDerivAt_pow 5 s).div_const (5 : ℝ) using 1; ring
      have h7 : HasDerivAt (fun u : ℝ ↦ u ^ 7 / 6) (7 * s ^ 6 / 6) s := by
        simpa using (hasDerivAt_pow 7 s).div_const (6 : ℝ)
      exact ((((hasDerivAt_id s).add h3).add h5).add h7).const_mul 2
    convert hpoly.sub hlog using 1
    have hden : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs1]
    field_simp [hden]; ring
  have hmono : MonotoneOn h (Set.Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun s hs ↦ (hh_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hh_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    have hs' := interior_subset hs
    rw [(hh_deriv s hs').deriv]
    have hden : 0 < 1 - s ^ 2 := by nlinarith [hs'.1, hs'.2]
    have hnum : 0 ≤ 1 - 7 * s ^ 2 := by nlinarith [hs'.1, hs'.2]
    positivity
  have h0t := hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  have hh0 : h 0 = 0 := by simp [h]
  rw [hh0] at h0t; dsimp only [h] at h0t; linarith

/-- Source-erratum counterexample (`evolutionary_entropy.tex:2453-2457`, `arXiv:2606.22001v1`):
the source states that the discrete optimizer over $\{A, \dots, \omega\}$ is the integer nearest
to $D^\ast = \mathrm{rectMaximizer}\ A$. At $A = 469$, $D^\ast \in (682, 682.5)$ so $682$ is
strictly nearer to $D^\ast$ than $683$, yet $F(469, 682) < F(469, 683)$ and the uniform discrete
evolutionary entropy at $D = 682$ is strictly smaller than at $D = 683$. -/
theorem rectMaximizer_469_not_nearest_optimizer :
    (682 : ℝ) < rectMaximizer 469 ∧
      rectMaximizer 469 < (682 : ℝ) + 1 / 2 ∧
      rectEntropyExt 469 682 < rectEntropyExt 469 683 ∧
      intervalEvolEntropy (fun _ ↦ 1) 469 682 < intervalEvolEntropy (fun _ ↦ 1) 469 683 := by
  have hlog_54_lo : 2 * ((1 / 9 : ℝ) + (1 / 9) ^ 3 / 3 + (1 / 9) ^ 5 / 5) ≤ Real.log (5 / 4) := by
    have h := poly_le_log_ratio (t := 1 / 9) (by norm_num) (by norm_num)
    have hr : (1 + (1 / 9 : ℝ)) / (1 - 1 / 9) = 5 / 4 := by norm_num
    rwa [hr] at h
  have hlog_54_hi : Real.log (5 / 4) ≤
      2 * ((1 / 9 : ℝ) + (1 / 9) ^ 3 / 3 + (1 / 9) ^ 5 / 5 + (1 / 9) ^ 7 / 6) := by
    have h := log_ratio_le_poly (t := 1 / 9) (by norm_num) (by norm_num)
    have hr : (1 + (1 / 9 : ℝ)) / (1 - 1 / 9) = 5 / 4 := by norm_num
    rwa [hr] at h
  have hlog_214_hi : Real.log 214 ≤
      24 * (2 * ((1 / 9 : ℝ) + (1 / 9) ^ 3 / 3 + (1 / 9) ^ 5 / 5 + (1 / 9) ^ 7 / 6)) +
        2 * ((26327 / 5000000 : ℝ) + (26327 / 5000000) ^ 3 / 3 +
          (26327 / 5000000) ^ 5 / 5 + (26327 / 5000000) ^ 7 / 6) := by
    set t0 : ℝ := 26327 / 5000000
    have h214_le : (214 : ℝ) ≤ (5 / 4 : ℝ) ^ 24 * ((1 + t0) / (1 - t0)) := by norm_num [t0]
    have hle1 := Real.log_le_log (by norm_num) h214_le
    rw [Real.log_mul (by positivity) (by norm_num [t0]), Real.log_pow] at hle1
    have ht0 := log_ratio_le_poly (t := t0) (by norm_num [t0]) (by norm_num [t0])
    push_cast at hle1
    linarith
  have hlog_214_5_lo :
      24 * (2 * ((1 / 9 : ℝ) + (1 / 9) ^ 3 / 3 + (1 / 9) ^ 5 / 5)) +
        2 * ((643 / 100000 : ℝ) + (643 / 100000) ^ 3 / 3 + (643 / 100000) ^ 5 / 5) ≤
        Real.log (429 / 2) := by
    set t2 : ℝ := 643 / 100000
    have hle2 : (5 / 4 : ℝ) ^ 24 * ((1 + t2) / (1 - t2)) ≤ 429 / 2 := by norm_num [t2]
    have hlog2 := Real.log_le_log (by norm_num [t2]) hle2
    rw [Real.log_mul (by positivity) (by norm_num [t2]), Real.log_pow] at hlog2
    have ht2 := poly_le_log_ratio (t := t2) (by norm_num [t2]) (by norm_num [t2])
    push_cast at hlog2
    linarith
  have hlog_ratio_lo :
      2 * ((1 / 429 : ℝ) + (1 / 429) ^ 3 / 3 + (1 / 429) ^ 5 / 5) ≤ Real.log (215 / 214) := by
    have h := poly_le_log_ratio (t := 1 / 429) (by norm_num) (by norm_num)
    have hr : (1 + (1 / 429 : ℝ)) / (1 - 1 / 429) = 215 / 214 := by norm_num
    rwa [hr] at h
  have hlt1 : (682 : ℝ) < rectMaximizer 469 := by
    by_contra hle; push Not at hle
    have hcrit := (rectSub_le_iff (A := 469) (x := 682) (by norm_num) (by norm_num)).2.mpr hle
    have hnum : 214 * Real.log 214 - 214 < 937 := by
      have : Real.log 214 < 1151 / 214 := by linarith [hlog_214_hi]
      linarith
    norm_num at hcrit; linarith
  have hlt2 : rectMaximizer 469 < (682 : ℝ) + 1 / 2 := by
    by_contra hle; push Not at hle
    have hcrit := (rectSub_le_iff (A := 469) (x := 682 + 1 / 2) (by norm_num) (by norm_num)).1.mpr
      hle
    have hnum : 937 < (429 / 2) * Real.log (429 / 2) - 429 / 2 := by
      have : 2303 / 429 < Real.log (429 / 2) := by linarith [hlog_214_5_lo]
      linarith
    have hrew : (682 : ℝ) + 1 / 2 - 469 + 1 = 429 / 2 := by norm_num
    rw [hrew] at hcrit; linarith
  have hlt3 : rectEntropyExt 469 682 < rectEntropyExt 469 683 := by
    rw [rectEntropyExt_def, rectEntropyExt_def]
    have h1 : (682 : ℝ) - 469 + 1 = 214 := by norm_num
    have h2 : (683 : ℝ) - 469 + 1 = 215 := by norm_num
    have h3 : ((469 : ℝ) + 682) / 2 = 1151 / 2 := by norm_num
    have h4 : ((469 : ℝ) + 683) / 2 = 576 := by norm_num
    rw [h1, h2, h3, h4]
    have hlog_sub : Real.log (215 / 214) = Real.log 215 - Real.log 214 :=
      Real.log_div (by norm_num) (by norm_num)
    have hcmp : Real.log 214 < 1151 * Real.log (215 / 214) := by
      linarith [hlog_214_hi, hlog_ratio_lo]
    rw [hlog_sub] at hcmp
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]
    linarith
  have hlt4 :
      intervalEvolEntropy (fun _ ↦ 1) 469 682 < intervalEvolEntropy (fun _ ↦ 1) 469 683 := by
    have heq1 := intervalEvolEntropy_eq_rectEntropyExt_of_const (ell := fun _ ↦ 1) (A := 469)
      (D := 682) (c := 1) (by omega) zero_lt_one (fun _ _ ↦ rfl)
    have heq2 := intervalEvolEntropy_eq_rectEntropyExt_of_const (ell := fun _ ↦ 1) (A := 469)
      (D := 683) (c := 1) (by omega) zero_lt_one (fun _ _ ↦ rfl)
    simpa [heq1, heq2] using hlt3
  exact ⟨hlt1, hlt2, hlt3, hlt4⟩

end

end Papers.arxiv_2606_22001
