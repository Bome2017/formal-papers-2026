module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cetin Hakimoglu-Brown, "Collapsing Fifty
   Dilogarithm Arguments to Five Terms over $\mathbb{Q}\bigl(u,\sqrt{4-3u^{2}}\bigr)$",
   arXiv:2608.23792 (v1), https://arxiv.org/abs/2608.23792. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2608_23792.RogersDilogarithm

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Main Five-Term Identity, Fifty-Argument Collapse, and Six-Term Equation

This module formalizes the main five-term real Rogers dilogarithm identity over
$\mathbb{Q}\bigl(u, \sqrt{4 - 3u^2}\bigr)$, its accessible ten-instance Rogers five-term array
collapsing fifty arguments into eighteen anharmonic classes (thirteen cancelling in pairs and five
surviving), the Bloch wedge rank-four uniqueness analysis, and the six-term duplication corollary in
Lean under standard Lean axioms:
* rational conic parametrization $u = -4t / (3 + t^2)$, $r = (6 - 2t^2) / (3 + t^2)$ of
  $r^2 = 4 - 3u^2$, bijection between $t \in (-\sqrt{3}, 0)$ and $u \in (0, 2 / \sqrt{3})$, the
  five rationalized arguments $(f_1, f_2, A, B, w)$, multiplicative relation $AB = -w$, and explicit
  complement factorizations $1 - f$;
* the ten Rogers five-term instances $\mathcal{A}_1, \dots, \mathcal{A}_{10}$, the thirteen
  cancelling auxiliary classes $g_1, \dots, g_{13}$, and the congruence
  $2\mathcal{T}(t) \equiv \sum c_j \mathcal{A}_j(t) \equiv 0 \pmod{\pi^2\mathbb{Q}}$ outside
  $\{0, \pm 1, \pm 3\}$;
* continuity and constancy of $\mathcal{T}(t) = 5\pi^2 / 12$ on $(-\sqrt{3}, 0)$, the main five-term
  identity over $u \in (0, 2 / \sqrt{3})$, and non-constancy of the imaginary part under the
  principal complex branch $L$;
* Bloch wedge matrix construction over $\mathrm{RatFunc}\,\mathbb{Q}$ on the six active generators
  $(t, t - 1, t + 1, t - 3, t + 3, 2)$, proving rank $4$, one-dimensional kernel spanned by
  $(1, 1, -3, -3, -1)$, and absence of shorter relations on any proper subset;
* three-term identity $[f_1] + [f_2] = [-A] + [-B] - [-w]$, the six-term equation over
  $(0, 2 / \sqrt{3})$, and its reciprocal conjugation symmetry.

## Main declarations

* `Papers.arxiv_2608_23792.conicU`, `Papers.arxiv_2608_23792.conicR`,
  `Papers.arxiv_2608_23792.conicInvT`, `Papers.arxiv_2608_23792.argF1`,
  `Papers.arxiv_2608_23792.argF2`, `Papers.arxiv_2608_23792.argA`,
  `Papers.arxiv_2608_23792.argB`, `Papers.arxiv_2608_23792.argW`,
  `Papers.arxiv_2608_23792.argA_mul_argB_eq_neg_argW`
* `Papers.arxiv_2608_23792.mainT`, `Papers.arxiv_2608_23792.arrayInstance`,
  `Papers.arxiv_2608_23792.rogersArraySum`, `Papers.arxiv_2608_23792.auxClassG`,
  `Papers.arxiv_2608_23792.modPiSqRat_two_mul_mainT_rogersArraySum`,
  `Papers.arxiv_2608_23792.modPiSqRat_mainT_zero`,
  `Papers.arxiv_2608_23792.mainT_eq_five_pi_sq_div_twelve`
* `Papers.arxiv_2608_23792.main_identity`, `Papers.arxiv_2608_23792.mainComplexLHS`,
  `Papers.arxiv_2608_23792.im_mainComplexLHS_one_ne_zero`,
  `Papers.arxiv_2608_23792.im_mainComplexLHS_not_const`
* `Papers.arxiv_2608_23792.blochWedgeMatrix`, `Papers.arxiv_2608_23792.rank_blochWedgeMatrix`,
  `Papers.arxiv_2608_23792.finrank_ker_blochWedgeMatrix`,
  `Papers.arxiv_2608_23792.mulVec_blochWedgeMatrix_eq_zero_iff`,
  `Papers.arxiv_2608_23792.blochWedgeMatrix_kernel_support`
* `Papers.arxiv_2608_23792.rogersDilog_argF1_add_argF2`,
  `Papers.arxiv_2608_23792.six_term_identity`, `Papers.arxiv_2608_23792.six_term_arg_inv`

## Source correspondence

Corresponds to Sections 1, 3, 4, and Appendix A
(, Table 3 ) of `main.tex`
(`arXiv:2608.23792`, lines 141--198, 258--380, and 1150--1224):
* Theorem , `\eqref{eq:main}`, complex-branch remark (lines 141--155):
  `main_identity`, `mainComplexLHS`, `re_mainComplexLHS`, `im_mainComplexLHS_one_ne_zero`,
  `im_mainComplexLHS_not_const`
* Equations `\eqref{eq:array}`, `\eqref{eq:instances}`, Table :
  `arrayPair`, `arrayInstance`, `rogersArraySum`, `auxClassG`,
  `modPiSqRat_two_mul_mainT_rogersArraySum`, `modPiSqRat_mainT_zero`
* Equations `\eqref{eq:args}`--`\eqref{eq:atomtable}` and Steps 2--4 (lines 258--332):
  `conicU`, `conicR`, `conicInvT`, `argF1`, `argF2`, `argA`, `argB`, `argW`, `mainT`,
  `mainT_eq_five_pi_sq_div_twelve`
* Remark  (lines 334--341): `blochAtom`, `argExpVec`, `oneSubArgExpVec`,
  `evalBlochExp_argExpVec`, `evalBlochExp_oneSubArgExpVec`, `blochWedgeMatrix`,
  `mulVec_blochWedgeMatrix_eq_zero_iff`, `finrank_ker_blochWedgeMatrix`, `rank_blochWedgeMatrix`,
  `blochWedgeMatrix_kernel_support`
* Corollary , `\eqref{eq:six}`, reciprocal identity (lines 355--380):
  `rogersDilog_argF1_add_argF2`, `six_term_identity`, `six_term_arg_inv`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_23792

open Set

/-! ### 1. Conic Parametrization and Rationalized Arguments -/

/-- Rational parameter $u(t) = -4t / (3 + t^2)$ on the conic $r^2 = 4 - 3u^2$. -/
noncomputable def conicU (t : ℝ) : ℝ := -4 * t / (3 + t ^ 2)

/-- Rational radical coordinate $r(t) = (6 - 2t^2) / (3 + t^2)$ on the conic $r^2 = 4 - 3u^2$. -/
noncomputable def conicR (t : ℝ) : ℝ := (6 - 2 * t ^ 2) / (3 + t ^ 2)

/-- Inverse conic parameter $t(u) = (-2 + \sqrt{4 - 3u^2}) / u$ for $u \in (0, 2 / \sqrt{3})$. -/
noncomputable def conicInvT (u : ℝ) : ℝ := (-2 + Real.sqrt (4 - 3 * u ^ 2)) / u

theorem conicU_def (t : ℝ) : conicU t = -4 * t / (3 + t ^ 2) := by rfl
theorem conicR_def (t : ℝ) : conicR t = (6 - 2 * t ^ 2) / (3 + t ^ 2) := by rfl
theorem conicInvT_def (u : ℝ) : conicInvT u = (-2 + Real.sqrt (4 - 3 * u ^ 2)) / u := by rfl

/-- The pair `(conicU t, conicR t)` satisfies `(conicR t) ^ 2 = 4 - 3 * (conicU t) ^ 2` for all
real `t`. -/
theorem conicR_sq_eq (t : ℝ) : (conicR t) ^ 2 = 4 - 3 * (conicU t) ^ 2 := by
  have hden : (3 : ℝ) + t ^ 2 ≠ 0 := by positivity
  rw [conicR_def, conicU_def]; field_simp [hden]; ring

/-- For `t ∈ (-√3, 0)`, `conicU t` lies in `(0, 2 / √3)` and
`√(4 - 3 * (conicU t) ^ 2) = conicR t`. -/
theorem conicU_mem_Ioo_and_sqrt_eq {t : ℝ} (ht : t ∈ Ioo (-Real.sqrt 3) 0) :
    conicU t ∈ Ioo 0 (2 / Real.sqrt 3) ∧ Real.sqrt (4 - 3 * (conicU t) ^ 2) = conicR t := by
  rcases ht with ⟨ht_lo, ht_hi⟩
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have ht2 : t ^ 2 < 3 := by nlinarith
  have hden : 0 < 3 + t ^ 2 := by positivity
  have hR_pos : 0 < conicR t := div_pos (by linarith) hden
  have hU_pos : 0 < conicU t := div_pos (by linarith) hden
  have hsqrt : Real.sqrt (4 - 3 * (conicU t) ^ 2) = conicR t := by
    rw [← conicR_sq_eq, Real.sqrt_sq hR_pos.le]
  have hU_lt : conicU t < 2 / Real.sqrt 3 := by
    rw [lt_div_iff₀ hrt3_pos]
    have h4 : (conicU t * Real.sqrt 3) ^ 2 < 2 ^ 2 := by
      calc (conicU t * Real.sqrt 3) ^ 2 = 3 * (conicU t) ^ 2 := by rw [mul_pow, hsq3]; ring
        _ = 4 - (conicR t) ^ 2 := by linarith [conicR_sq_eq t]
        _ < 2 ^ 2 := by nlinarith [sq_pos_of_pos hR_pos]
    nlinarith [mul_pos hU_pos hrt3_pos]
  exact ⟨⟨hU_pos, hU_lt⟩, hsqrt⟩

/-- For `u ∈ (0, 2 / √3)`, `t = conicInvT u` lies in `(-√3, 0)` and recovers `conicU t = u` and
`conicR t = √(4 - 3 * u ^ 2)`. -/
theorem conicInvT_mem_Ioo_and_rightInv {u : ℝ} (hu0 : 0 < u) (hu1 : u < 2 / Real.sqrt 3) :
    conicInvT u ∈ Ioo (-Real.sqrt 3) 0 ∧
      conicU (conicInvT u) = u ∧ conicR (conicInvT u) = Real.sqrt (4 - 3 * u ^ 2) := by
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hu_sq : 3 * u ^ 2 < 4 := by
    have h1 : u * Real.sqrt 3 < 2 := (lt_div_iff₀ hrt3_pos).mp hu1
    calc 3 * u ^ 2 = (u * Real.sqrt 3) ^ 2 := by rw [mul_pow, hsq3]; ring
      _ < 2 ^ 2 := by nlinarith [mul_pos hu0 hrt3_pos]
      _ = 4 := by norm_num
  set r := Real.sqrt (4 - 3 * u ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr_sq : r ^ 2 = 4 - 3 * u ^ 2 := Real.sq_sqrt (by linarith)
  have hr_lt2 : r < 2 := by nlinarith [sq_pos_of_pos hu0]
  set t := conicInvT u
  have hut : u * t = -2 + r := mul_div_cancel₀ (-2 + r) hu0.ne'
  have ht_neg : t < 0 := div_neg_of_neg_of_pos (by linarith) hu0
  have hu2_3mt2 : u ^ 2 * (3 - t ^ 2) = 2 * r * (2 - r) := by
    calc u ^ 2 * (3 - t ^ 2) = 3 * u ^ 2 - (u * t) ^ 2 := by ring
      _ = 3 * u ^ 2 - (-2 + r) ^ 2 := by rw [hut]
      _ = 2 * r * (2 - r) := by linear_combination hr_sq
  have ht2_lt3 : t ^ 2 < 3 := by
    have hpos : 0 < u ^ 2 * (3 - t ^ 2) := by rw [hu2_3mt2]; positivity
    nlinarith [sq_pos_of_pos hu0]
  have ht_gt : -Real.sqrt 3 < t := by nlinarith
  have hmem : t ∈ Ioo (-Real.sqrt 3) 0 := ⟨ht_gt, ht_neg⟩
  have hu2_3pt2 : u ^ 2 * (3 + t ^ 2) = 4 * (2 - r) := by
    calc u ^ 2 * (3 + t ^ 2) = 3 * u ^ 2 + (u * t) ^ 2 := by ring
      _ = 3 * u ^ 2 + (-2 + r) ^ 2 := by rw [hut]
      _ = 4 * (2 - r) := by linear_combination hr_sq
  have hden : 3 + t ^ 2 ≠ 0 := by positivity
  have hU : conicU t = u := by
    rw [conicU_def, div_eq_iff hden]
    refine mul_left_cancel₀ hu0.ne' ?_
    calc u * (-4 * t) = -4 * (u * t) := by ring
      _ = 4 * (2 - r) := by rw [hut]; ring
      _ = u ^ 2 * (3 + t ^ 2) := hu2_3pt2.symm
      _ = u * (u * (3 + t ^ 2)) := by ring
  have hR : conicR t = r := by
    have h := (conicU_mem_Ioo_and_sqrt_eq hmem).2
    rwa [hU, eq_comm] at h
  exact ⟨hmem, hU, hR⟩

/-- First rationalized argument $f_1(t) = (t + 1) / 2$. -/
noncomputable def argF1 (t : ℝ) : ℝ := (t + 1) / 2

/-- Second rationalized argument $f_2(t) = (t + 3) / (2t)$. -/
noncomputable def argF2 (t : ℝ) : ℝ := (t + 3) / (2 * t)

/-- Third rationalized argument $A(t) = -t(t + 1) / (t - 3)$. -/
noncomputable def argA (t : ℝ) : ℝ := -t * (t + 1) / (t - 3)

/-- Fourth rationalized argument $B(t) = (t + 3) / (t(t - 1))$. -/
noncomputable def argB (t : ℝ) : ℝ := (t + 3) / (t * (t - 1))

/-- Fifth rationalized argument $w(t) = (t + 1)(t + 3) / ((t - 3)(t - 1))$. -/
noncomputable def argW (t : ℝ) : ℝ := (t + 1) * (t + 3) / ((t - 3) * (t - 1))

theorem argF1_def (t : ℝ) : argF1 t = (t + 1) / 2 := by rfl
theorem argF2_def (t : ℝ) : argF2 t = (t + 3) / (2 * t) := by rfl
theorem argA_def (t : ℝ) : argA t = -t * (t + 1) / (t - 3) := by rfl
theorem argB_def (t : ℝ) : argB t = (t + 3) / (t * (t - 1)) := by rfl
theorem argW_def (t : ℝ) : argW t = (t + 1) * (t + 3) / ((t - 3) * (t - 1)) := by rfl

/-- Multiplicative symmetry relation `argA t * argB t = -argW t` for `t ≠ 0`. -/
theorem argA_mul_argB_eq_neg_argW {t : ℝ} (ht0 : t ≠ 0) :
    argA t * argB t = -argW t := by
  by_cases ht1 : t = 1
  · subst ht1; simp [argA, argB, argW]
  by_cases ht3 : t = 3
  · subst ht3; simp [argA, argB, argW]
  rw [argA_def, argB_def, argW_def]
  field_simp [ht0, sub_ne_zero.mpr ht1, sub_ne_zero.mpr ht3]

/-- Substitution identity `(u - 2 + r) / (2u) = f_1(t)` under `u = conicU t`, `r = conicR t`. -/
theorem conic_sub_argF1 {t : ℝ} (ht0 : t ≠ 0) :
    (conicU t - 2 + conicR t) / (2 * conicU t) = argF1 t := by
  have hden : (3 : ℝ) + t ^ 2 ≠ 0 := by positivity
  have hu0 : conicU t ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) ht0) hden
  rw [div_eq_iff (mul_ne_zero two_ne_zero hu0), conicU_def, conicR_def, argF1_def]
  field_simp [hden]; ring

/-- Substitution identity `(u - 2 - r) / (2u) = f_2(t)` under `u = conicU t`, `r = conicR t`. -/
theorem conic_sub_argF2 {t : ℝ} (ht0 : t ≠ 0) :
    (conicU t - 2 - conicR t) / (2 * conicU t) = argF2 t := by
  have hden : (3 : ℝ) + t ^ 2 ≠ 0 := by positivity
  have hu0 : conicU t ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) ht0) hden
  rw [div_eq_iff (mul_ne_zero two_ne_zero hu0), conicU_def, conicR_def, argF2_def]
  field_simp [hden, ht0]; ring

private lemma conicU_add_one_eq (t : ℝ) :
    conicU t + 1 = (t - 1) * (t - 3) / (3 + t ^ 2) := by
  have hden : (3 : ℝ) + t ^ 2 ≠ 0 := by positivity
  rw [conicU_def]; field_simp [hden]; ring

/-- Substitution identity `(u ^ 2 - 2 + r) / (-u * (u + 1)) = A(t)` under `u = conicU t`,
`r = conicR t` away from `t ∈ {0, 1, 3}`. -/
theorem conic_sub_argA {t : ℝ} (ht0 : t ≠ 0) (ht1 : t ≠ 1) (ht3 : t ≠ 3) :
    ((conicU t) ^ 2 - 2 + conicR t) / (-conicU t * (conicU t + 1)) = argA t := by
  have hden : (3 : ℝ) + t ^ 2 ≠ 0 := by positivity
  have ht1' : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
  have ht3' : t - 3 ≠ 0 := sub_ne_zero.mpr ht3
  have hu0 : -conicU t ≠ 0 := neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (by norm_num) ht0) hden)
  have hu1 : conicU t + 1 ≠ 0 := by
    rw [conicU_add_one_eq]; exact div_ne_zero (mul_ne_zero ht1' ht3') hden
  rw [div_eq_iff (mul_ne_zero hu0 hu1), conicU_def, conicR_def, argA_def]
  field_simp [hden, ht3']; ring

/-- Substitution identity `(u ^ 2 - 2 - r) / (-u * (u + 1)) = B(t)` under `u = conicU t`,
`r = conicR t` away from `t ∈ {0, 1, 3}`. -/
theorem conic_sub_argB {t : ℝ} (ht0 : t ≠ 0) (ht1 : t ≠ 1) (ht3 : t ≠ 3) :
    ((conicU t) ^ 2 - 2 - conicR t) / (-conicU t * (conicU t + 1)) = argB t := by
  have hden : (3 : ℝ) + t ^ 2 ≠ 0 := by positivity
  have ht1' : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
  have ht3' : t - 3 ≠ 0 := sub_ne_zero.mpr ht3
  have hu0 : -conicU t ≠ 0 := neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (by norm_num) ht0) hden)
  have hu1 : conicU t + 1 ≠ 0 := by
    rw [conicU_add_one_eq]; exact div_ne_zero (mul_ne_zero ht1' ht3') hden
  rw [div_eq_iff (mul_ne_zero hu0 hu1), conicU_def, conicR_def, argB_def]
  field_simp [hden, ht0, ht1']; ring

/-- Substitution identity `(1 - u) / (1 + u) = w(t)` under `u = conicU t` away from
`t ∈ {1, 3}`. -/
theorem conic_sub_argW {t : ℝ} (ht1 : t ≠ 1) (ht3 : t ≠ 3) :
    (1 - conicU t) / (1 + conicU t) = argW t := by
  have hden : (3 : ℝ) + t ^ 2 ≠ 0 := by positivity
  have ht1' : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
  have ht3' : t - 3 ≠ 0 := sub_ne_zero.mpr ht3
  have hu1 : 1 + conicU t ≠ 0 := by
    rw [add_comm, conicU_add_one_eq]; exact div_ne_zero (mul_ne_zero ht1' ht3') hden
  rw [div_eq_iff hu1, conicU_def, argW_def]; field_simp [hden, ht1', ht3']; ring

/-- Explicit complement factorizations for the five surviving rationalized arguments
`argA`, `argB`, `argF1`, `argF2`, and `argW`. -/
theorem one_sub_rationalized_args {t : ℝ} (ht0 : t ≠ 0) (ht1 : t ≠ 1) (ht3 : t ≠ 3) :
    1 - argA t = (t - 1) * (t + 3) / (t - 3) ∧
    1 - argB t = (t - 3) * (t + 1) / (t * (t - 1)) ∧
    1 - argF1 t = -(t - 1) / 2 ∧
    1 - argF2 t = (t - 3) / (2 * t) ∧
    1 - argW t = -8 * t / ((t - 3) * (t - 1)) := by
  have ht1' : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
  have ht3' : t - 3 ≠ 0 := sub_ne_zero.mpr ht3
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [argA_def]; field_simp [ht3']; ring
  · rw [argB_def]; field_simp [ht0, ht1']; ring
  · rw [argF1_def]; ring
  · rw [argF2_def]; field_simp [ht0]; ring
  · rw [argW_def]; field_simp [ht1', ht3']; ring

/-! ### 2. Ten-Instance Rogers Array and Fifty-Argument Cancellation -/

/-- The rationalized five-term combination
$\mathcal{T}(t) = L_{\mathbb{R}}(A(t)) + L_{\mathbb{R}}(B(t)) - 3L_{\mathbb{R}}(f_1(t)) -
3L_{\mathbb{R}}(f_2(t)) - L_{\mathbb{R}}(w(t))$. -/
noncomputable def mainT (t : ℝ) : ℝ :=
  Real.rogersDilog (argA t) + Real.rogersDilog (argB t) - 3 * Real.rogersDilog (argF1 t) -
    3 * Real.rogersDilog (argF2 t) - Real.rogersDilog (argW t)

theorem mainT_def (t : ℝ) :
    mainT t = Real.rogersDilog (argA t) + Real.rogersDilog (argB t) -
      3 * Real.rogersDilog (argF1 t) - 3 * Real.rogersDilog (argF2 t) -
      Real.rogersDilog (argW t) := by rfl

/-- The ten argument pairs `(x_j(t), y_j(t))` (`j : Fin 10`) entering the accessible five-term
array. -/
noncomputable def arrayPair (j : Fin 10) (t : ℝ) : ℝ × ℝ :=
  match j with
  | 0 => ((t + 3) / (t * (t - 1)), -(t - 1) / (t + 3))
  | 1 => ((t + 3) / (t * (t - 1)), 4 * t / ((t - 1) * (t + 3)))
  | 2 => (-(t - 3) / (t * (t + 1)), -(t + 1) / (t - 3))
  | 3 => (-(t - 3) / (t * (t + 1)), -4 * t / ((t - 3) * (t + 1)))
  | 4 => ((t + 3) / (2 * t), 4 * t / ((t - 1) * (t + 3)))
  | 5 => ((t + 3) / (2 * t), 8 * t / ((t + 1) * (t + 3)))
  | 6 => ((t + 1) / (2 * t), 4 * t / (t + 1) ^ 2)
  | 7 => ((t + 1) * (t + 3) / (8 * t), 2 * (t + 1) / (t + 3))
  | 8 => (4 / (t - 1) ^ 2, -(t - 1) / 2)
  | 9 => (-4 / ((t - 1) * (t + 3)), (t + 3) / 2)

/-- The `j`-th Rogers five-term instance $\mathcal{A}(x_j(t), y_j(t))$ (`j : Fin 10`). -/
noncomputable def arrayInstance (j : Fin 10) (t : ℝ) : ℝ :=
  rogersFiveTerm (arrayPair j t).1 (arrayPair j t).2

/-- The weighted ten-instance five-term combination
$\mathcal{A}_1 + \mathcal{A}_2 - \mathcal{A}_3 - \mathcal{A}_4 - 3\mathcal{A}_5 -
\mathcal{A}_6 - \mathcal{A}_7 + \mathcal{A}_8 + \mathcal{A}_9 + \mathcal{A}_{10}$. -/
noncomputable def rogersArraySum (t : ℝ) : ℝ :=
  arrayInstance 0 t + arrayInstance 1 t - arrayInstance 2 t - arrayInstance 3 t -
    3 * arrayInstance 4 t - arrayInstance 5 t - arrayInstance 6 t +
    arrayInstance 7 t + arrayInstance 8 t + arrayInstance 9 t

/-- The thirteen auxiliary anharmonic orbit representatives `g_1(t), ..., g_{13}(t)` (`k : Fin 13`)
that cancel pairwise across the ten five-term instances. -/
noncomputable def auxClassG (k : Fin 13) (t : ℝ) : ℝ :=
  match k with
  | 0 => -(t + 3) / (t - 1)
  | 1 => -1 / t
  | 2 => -(t - 3) / 2
  | 3 => -(t - 3) * (t + 1) / (4 * t)
  | 4 => -(t - 3) * (t + 1) / 4
  | 5 => -1 / (t - 1)
  | 6 => -(t - 1) / 4
  | 7 => -(t - 3) / (t + 1)
  | 8 => -(t + 1) / 2
  | 9 => -(t - 1) * (t + 3) / 4
  | 10 => -(t - 3) / 4
  | 11 => -(t + 1) / (t - 1)
  | 12 => -(t - 1) ^ 2 / (4 * t)

private lemma orb_id {z g : ℝ} (hz : z = g) :
    ModPiSqRat (Real.rogersDilog z) (1 * Real.rogersDilog g) := by
  rw [hz, one_mul]; exact ModPiSqRat.refl _

private lemma orb_inv {z g : ℝ} (hg0 : g ≠ 0) (hz : z * g = 1) :
    ModPiSqRat (Real.rogersDilog z) (-1 * Real.rogersDilog g) := by
  rw [(eq_div_iff hg0).mpr hz, neg_one_mul]; exact modPiSqRat_rogersDilog_one_div hg0

private lemma orb_sub1 {z g : ℝ} (hz : z = 1 - g) :
    ModPiSqRat (Real.rogersDilog z) (-1 * Real.rogersDilog g) := by
  rw [modPiSqRat_iff]
  exact ⟨1 / 6, by rw [hz]; push_cast; linarith [rogersDilog_add_one_sub_univ g]⟩

private lemma orb_inv_sub1 {z g : ℝ} (hg1 : 1 - g ≠ 0) (hz : z * (1 - g) = 1) :
    ModPiSqRat (Real.rogersDilog z) (1 * Real.rogersDilog g) := by
  rw [(eq_div_iff hg1).mpr hz, one_mul]
  exact modPiSqRat_rogersDilog_one_div_one_sub (fun h ↦ hg1 (by rw [h, sub_self]))

private lemma orb_sub1_div {z g : ℝ} (hg0 : g ≠ 0) (hz : z * g = g - 1) :
    ModPiSqRat (Real.rogersDilog z) (1 * Real.rogersDilog g) := by
  rw [(eq_div_iff hg0).mpr hz, one_mul]; exact modPiSqRat_rogersDilog_sub_one_div hg0

private lemma orb_div_sub1 {z g : ℝ} (hg1 : 1 - g ≠ 0) (hz : z * (g - 1) = g) :
    ModPiSqRat (Real.rogersDilog z) (-1 * Real.rogersDilog g) := by
  have hg1' : g - 1 ≠ 0 := fun h ↦ hg1 (by linarith)
  rw [(eq_div_iff hg1').mpr hz, neg_one_mul]
  exact modPiSqRat_rogersDilog_div_sub_one (fun h ↦ hg1 (by rw [h, sub_self]))

private lemma ft_congr {x y c1 g1 c2 g2 c3 g3 c4 g4 c5 g5 : ℝ}
    (h1 : ModPiSqRat (Real.rogersDilog x) (c1 * Real.rogersDilog g1))
    (h2 : ModPiSqRat (Real.rogersDilog y) (c2 * Real.rogersDilog g2))
    (h3 : ModPiSqRat (Real.rogersDilog (x * y)) (c3 * Real.rogersDilog g3))
    (h4 : ModPiSqRat (Real.rogersDilog (x * (1 - y) / (1 - x * y))) (c4 * Real.rogersDilog g4))
    (h5 : ModPiSqRat (Real.rogersDilog (y * (1 - x) / (1 - x * y))) (c5 * Real.rogersDilog g5)) :
    ModPiSqRat (rogersFiveTerm x y)
      (c1 * Real.rogersDilog g1 + c2 * Real.rogersDilog g2 - c3 * Real.rogersDilog g3 -
        c4 * Real.rogersDilog g4 - c5 * Real.rogersDilog g5) := by
  rw [rogersFiveTerm_def]
  exact (((h1.add h2).sub h3).sub h4).sub h5

private lemma poles_ne_zero {t : ℝ} (ht : t ∉ ({0, 1, -1, 3, -3} : Finset ℝ)) :
    t ≠ 0 ∧ t - 1 ≠ 0 ∧ t + 1 ≠ 0 ∧ t - 3 ≠ 0 ∧ t + 3 ≠ 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  rcases ht with ⟨h0, h1, hm1, h3, hm3⟩
  exact ⟨h0, sub_ne_zero.mpr h1, fun h ↦ hm1 (by linarith), sub_ne_zero.mpr h3,
    fun h ↦ hm3 (by linarith)⟩

/-- All ten Rogers five-term instances are non-degenerate (`1 - x_j(t) * y_j(t) ≠ 0`) for every
real `t ∉ {0, 1, -1, 3, -3}`. -/
theorem one_sub_mul_arrayPair_ne_zero {t : ℝ} (ht : t ∉ ({0, 1, -1, 3, -3} : Finset ℝ))
    (j : Fin 10) : 1 - (arrayPair j t).1 * (arrayPair j t).2 ≠ 0 := by
  obtain ⟨ht0, ht1, htp1, ht3, htp3⟩ := poles_ne_zero ht
  fin_cases j <;> dsimp only [arrayPair]
  · rw [show 1 - (t + 3) / (t * (t - 1)) * (-(t - 1) / (t + 3)) =
        (t + 1) / t by field_simp [ht0, ht1, htp3]; ring]
    exact div_ne_zero htp1 ht0
  · rw [show 1 - (t + 3) / (t * (t - 1)) * (4 * t / ((t - 1) * (t + 3))) =
        (t - 3) * (t + 1) / (t - 1) ^ 2 by field_simp [ht0, ht1, htp3]; ring]
    exact div_ne_zero (mul_ne_zero ht3 htp1) (pow_ne_zero 2 ht1)
  · rw [show 1 - -(t - 3) / (t * (t + 1)) * (-(t + 1) / (t - 3)) =
        (t - 1) / t by field_simp [ht0, htp1, ht3]]
    exact div_ne_zero ht1 ht0
  · rw [show 1 - -(t - 3) / (t * (t + 1)) * (-4 * t / ((t - 3) * (t + 1))) =
        (t - 1) * (t + 3) / (t + 1) ^ 2 by field_simp [ht0, htp1, ht3]; ring]
    exact div_ne_zero (mul_ne_zero ht1 htp3) (pow_ne_zero 2 htp1)
  · rw [show 1 - (t + 3) / (2 * t) * (4 * t / ((t - 1) * (t + 3))) =
        (t - 3) / (t - 1) by field_simp [ht0, ht1, htp3]; ring]
    exact div_ne_zero ht3 ht1
  · rw [show 1 - (t + 3) / (2 * t) * (8 * t / ((t + 1) * (t + 3))) =
        (t - 3) / (t + 1) by field_simp [ht0, htp1, htp3]; ring]
    exact div_ne_zero ht3 htp1
  · rw [show 1 - (t + 1) / (2 * t) * (4 * t / (t + 1) ^ 2) =
        (t - 1) / (t + 1) by field_simp [ht0, htp1]; ring]
    exact div_ne_zero ht1 htp1
  · rw [show 1 - (t + 1) * (t + 3) / (8 * t) * (2 * (t + 1) / (t + 3)) =
        -(t - 1) ^ 2 / (4 * t) by field_simp [ht0, htp3]; ring]
    exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 ht1)) (mul_ne_zero (by norm_num) ht0)
  · rw [show 1 - 4 / (t - 1) ^ 2 * (-(t - 1) / 2) =
        (t + 1) / (t - 1) by field_simp [ht1]; ring]
    exact div_ne_zero htp1 ht1
  · rw [show 1 - -4 / ((t - 1) * (t + 3)) * ((t + 3) / 2) =
        (t + 1) / (t - 1) by field_simp [ht1, htp3]; ring]
    exact div_ne_zero htp1 ht1

private lemma classes_nz_and_one_sub_nz {t : ℝ} (ht : t ∉ ({0, 1, -1, 3, -3} : Finset ℝ)) :
    argA t ≠ 0 ∧ argF1 t ≠ 0 ∧ argF2 t ≠ 0 ∧ argW t ≠ 0 ∧ 1 - argW t ≠ 0 ∧
    auxClassG 0 t ≠ 0 ∧ 1 - auxClassG 2 t ≠ 0 ∧ auxClassG 3 t ≠ 0 ∧ 1 - auxClassG 3 t ≠ 0 ∧
    1 - auxClassG 4 t ≠ 0 ∧ 1 - auxClassG 5 t ≠ 0 ∧ 1 - auxClassG 6 t ≠ 0 ∧
    auxClassG 7 t ≠ 0 ∧ 1 - auxClassG 7 t ≠ 0 ∧ auxClassG 8 t ≠ 0 ∧ 1 - auxClassG 8 t ≠ 0 ∧
    auxClassG 9 t ≠ 0 ∧ 1 - auxClassG 9 t ≠ 0 ∧ auxClassG 10 t ≠ 0 ∧ 1 - auxClassG 10 t ≠ 0 ∧
    1 - auxClassG 11 t ≠ 0 ∧ 1 - auxClassG 12 t ≠ 0 := by
  obtain ⟨ht0, ht1, htp1, ht3, htp3⟩ := poles_ne_zero ht
  have h4 : (4 : ℝ) ≠ 0 := by norm_num
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  refine ⟨div_ne_zero (mul_ne_zero (neg_ne_zero.mpr ht0) htp1) ht3, div_ne_zero htp1 h2,
    div_ne_zero htp3 (mul_ne_zero h2 ht0),
    div_ne_zero (mul_ne_zero htp1 htp3) (mul_ne_zero ht3 ht1), ?_,
    div_ne_zero (neg_ne_zero.mpr htp3) ht1, ?_,
    div_ne_zero (mul_ne_zero (neg_ne_zero.mpr ht3) htp1) (mul_ne_zero h4 ht0), ?_,
    ?_, ?_, ?_, div_ne_zero (neg_ne_zero.mpr ht3) htp1, ?_,
    div_ne_zero (neg_ne_zero.mpr htp1) h2, ?_,
    div_ne_zero (mul_ne_zero (neg_ne_zero.mpr ht1) htp3) h4, ?_,
    div_ne_zero (neg_ne_zero.mpr ht3) h4, ?_, ?_, ?_⟩
  · rw [show 1 - argW t = -8 * t / ((t - 3) * (t - 1)) by
      rw [argW_def]; field_simp [ht1, ht3]; ring]
    exact div_ne_zero (mul_ne_zero (by norm_num) ht0) (mul_ne_zero ht3 ht1)
  · rw [show 1 - auxClassG 2 t = (t - 1) / 2 by dsimp [auxClassG]; ring]
    exact div_ne_zero ht1 h2
  · rw [show 1 - auxClassG 3 t = (t - 1) * (t + 3) / (4 * t) by
      dsimp [auxClassG]; field_simp [ht0]; ring]
    exact div_ne_zero (mul_ne_zero ht1 htp3) (mul_ne_zero h4 ht0)
  · rw [show 1 - auxClassG 4 t = (t - 1) ^ 2 / 4 by dsimp [auxClassG]; ring]
    exact div_ne_zero (pow_ne_zero 2 ht1) h4
  · rw [show 1 - auxClassG 5 t = t / (t - 1) by dsimp [auxClassG]; field_simp [ht1]; ring]
    exact div_ne_zero ht0 ht1
  · rw [show 1 - auxClassG 6 t = (t + 3) / 4 by dsimp [auxClassG]; ring]
    exact div_ne_zero htp3 h4
  · rw [show 1 - auxClassG 7 t = 2 * (t - 1) / (t + 1) by
      dsimp [auxClassG]; field_simp [htp1]; ring]
    exact div_ne_zero (mul_ne_zero h2 ht1) htp1
  · rw [show 1 - auxClassG 8 t = (t + 3) / 2 by dsimp [auxClassG]; ring]
    exact div_ne_zero htp3 h2
  · rw [show 1 - auxClassG 9 t = (t + 1) ^ 2 / 4 by dsimp [auxClassG]; ring]
    exact div_ne_zero (pow_ne_zero 2 htp1) h4
  · rw [show 1 - auxClassG 10 t = (t + 1) / 4 by dsimp [auxClassG]; ring]
    exact div_ne_zero htp1 h4
  · rw [show 1 - auxClassG 11 t = 2 * t / (t - 1) by dsimp [auxClassG]; field_simp [ht1]; ring]
    exact div_ne_zero (mul_ne_zero h2 ht0) ht1
  · rw [show 1 - auxClassG 12 t = (t + 1) ^ 2 / (4 * t) by
      dsimp [auxClassG]; field_simp [ht0]; ring]
    exact div_ne_zero (pow_ne_zero 2 htp1) (mul_ne_zero h4 ht0)

/-- Congruence `2 * mainT t ≡ rogersArraySum t (mod π² ℚ)` outside `{0, 1, -1, 3, -3}`: the fifty
arguments of the ten five-term instances collapse modulo the six-fold anharmonic orbit congruences
into thirteen cancelling pairs `auxClassG 0..12` and `2 * mainT t`. -/
theorem modPiSqRat_two_mul_mainT_rogersArraySum {t : ℝ}
    (ht : t ∉ ({0, 1, -1, 3, -3} : Finset ℝ)) :
    ModPiSqRat (2 * mainT t) (rogersArraySum t) := by
  obtain ⟨ht0, ht1, htp1, ht3, htp3⟩ := poles_ne_zero ht
  obtain ⟨hA0, hf10, hf20, hw0, hw1, hg00, hg21, hg30, hg31, hg41, hg51, hg61, hg70, hg71,
    hg80, hg81, hg90, hg91, hg100, hg101, hg111, hg121⟩ := classes_nz_and_one_sub_nz ht
  have hi0 : ModPiSqRat (arrayInstance 0 t)
      (1 * Real.rogersDilog (argB t) + (-1) * Real.rogersDilog (auxClassG 0 t) -
        1 * Real.rogersDilog (auxClassG 1 t) - 1 * Real.rogersDilog (auxClassG 2 t) -
        1 * Real.rogersDilog (argF2 t)) :=
    ft_congr (orb_id rfl)
      (orb_inv hg00 (by dsimp only [arrayPair, auxClassG]; field_simp))
      (orb_id (by dsimp only [arrayPair, auxClassG]; field_simp))
      (orb_inv_sub1 hg21 (by
        rw [div_mul_eq_mul_div, div_eq_iff (one_sub_mul_arrayPair_ne_zero ht 0)]
        dsimp only [arrayPair, auxClassG]; field_simp; ring))
      (orb_sub1_div hf20 (by
        rw [div_mul_eq_mul_div, div_eq_iff (one_sub_mul_arrayPair_ne_zero ht 0)]
        dsimp only [arrayPair, argF2]; field_simp; ring))
  have hi1 : ModPiSqRat (arrayInstance 1 t)
      (1 * Real.rogersDilog (argB t) + 1 * Real.rogersDilog (auxClassG 3 t) -
        1 * Real.rogersDilog (auxClassG 4 t) - (-1) * Real.rogersDilog (auxClassG 5 t) -
        1 * Real.rogersDilog (auxClassG 6 t)) :=
    ft_congr (orb_id rfl)
      (orb_inv_sub1 hg31 (by dsimp only [arrayPair, auxClassG]; field_simp; ring))
      (orb_inv_sub1 hg41 (by dsimp only [arrayPair, auxClassG]; field_simp; ring))
      (orb_div_sub1 hg51 (by
        rw [div_mul_eq_mul_div, div_eq_iff (one_sub_mul_arrayPair_ne_zero ht 1)]
        dsimp only [arrayPair, auxClassG]; field_simp; ring))
      (orb_inv_sub1 hg61 (by
        rw [div_mul_eq_mul_div, div_eq_iff (one_sub_mul_arrayPair_ne_zero ht 1)]
        dsimp only [arrayPair, auxClassG]; field_simp; ring))
  have hi2 : ModPiSqRat (arrayInstance 2 t)
      ((-1) * Real.rogersDilog (argA t) + (-1) * Real.rogersDilog (auxClassG 7 t) -
        (-1) * Real.rogersDilog (auxClassG 5 t) - (-1) * Real.rogersDilog (auxClassG 8 t) -
        (-1) * Real.rogersDilog (argF2 t)) :=
    ft_congr
      (orb_inv hA0 (by dsimp only [arrayPair, argA]; field_simp))
      (orb_inv hg70 (by dsimp only [arrayPair, auxClassG]; field_simp))
      (orb_div_sub1 hg51 (by dsimp only [arrayPair, auxClassG]; field_simp; ring))
      (orb_inv hg80 (by
        rw [div_mul_eq_mul_div, div_eq_iff (one_sub_mul_arrayPair_ne_zero ht 2)]
        dsimp only [arrayPair, auxClassG]; field_simp; ring))
      (orb_div_sub1 (by
        rw [show 1 - argF2 t = (t - 3) / (2 * t) by dsimp only [argF2]; field_simp; ring]
        exact div_ne_zero ht3 (mul_ne_zero two_ne_zero ht0)) (by
        rw [div_mul_eq_mul_div, div_eq_iff (one_sub_mul_arrayPair_ne_zero ht 2)]
        dsimp only [arrayPair, argF2]; field_simp; ring))
  have hi3 : ModPiSqRat (arrayInstance 3 t)
      ((-1) * Real.rogersDilog (argA t) + (-1) * Real.rogersDilog (auxClassG 3 t) -
        1 * Real.rogersDilog (auxClassG 9 t) - 1 * Real.rogersDilog (auxClassG 1 t) -
        (-1) * Real.rogersDilog (auxClassG 10 t)) :=
    ft_congr
      (orb_inv hA0 (by dsimp only [arrayPair, argA]; field_simp))
      (orb_inv hg30 (by dsimp only [arrayPair, auxClassG]; field_simp))
      (orb_inv_sub1 hg91 (by dsimp only [arrayPair, auxClassG]; field_simp; ring))
      (orb_id (by
        rw [div_eq_iff (one_sub_mul_arrayPair_ne_zero ht 3)]
        dsimp only [arrayPair, auxClassG]; field_simp; ring))
      (orb_inv hg100 (by
        rw [div_mul_eq_mul_div, div_eq_iff (one_sub_mul_arrayPair_ne_zero ht 3)]
        dsimp only [arrayPair, auxClassG]; field_simp; ring))
  have hi4 : ModPiSqRat (arrayInstance 4 t)
      (1 * Real.rogersDilog (argF2 t) + 1 * Real.rogersDilog (auxClassG 3 t) -
        1 * Real.rogersDilog (auxClassG 2 t) - (-1) * Real.rogersDilog (auxClassG 11 t) -
        1 * Real.rogersDilog (auxClassG 8 t)) :=
    ft_congr (orb_id rfl)
      (orb_inv_sub1 hg31 (by dsimp only [arrayPair, auxClassG]; field_simp; ring))
      (orb_inv_sub1 hg21 (by dsimp only [arrayPair, auxClassG]; field_simp; ring))
      (orb_div_sub1 hg111 (by
        rw [div_mul_eq_mul_div, div_eq_iff (one_sub_mul_arrayPair_ne_zero ht 4)]
        dsimp only [arrayPair, auxClassG]; field_simp; ring))
      (orb_inv_sub1 hg81 (by
        rw [div_mul_eq_mul_div, div_eq_iff (one_sub_mul_arrayPair_ne_zero ht 4)]
        dsimp only [arrayPair, auxClassG]; field_simp; ring))
  have hi5 : ModPiSqRat (arrayInstance 5 t)
      (1 * Real.rogersDilog (argF2 t) + 1 * Real.rogersDilog (argW t) -
        1 * Real.rogersDilog (auxClassG 10 t) - 1 * Real.rogersDilog (auxClassG 11 t) -
        1 * Real.rogersDilog (auxClassG 6 t)) :=
    ft_congr (orb_id rfl)
      (orb_sub1_div hw0 (by dsimp only [arrayPair, argW]; field_simp; ring))
      (orb_inv_sub1 hg101 (by dsimp only [arrayPair, auxClassG]; field_simp; ring))
      (orb_inv_sub1 hg111 (by
        rw [div_mul_eq_mul_div, div_eq_iff (one_sub_mul_arrayPair_ne_zero ht 5)]
        dsimp only [arrayPair, auxClassG]; field_simp; ring))
      (orb_inv_sub1 hg61 (by
        rw [div_mul_eq_mul_div, div_eq_iff (one_sub_mul_arrayPair_ne_zero ht 5)]
        dsimp only [arrayPair, auxClassG]; field_simp; ring))
  have hi6 : ModPiSqRat (arrayInstance 6 t)
      ((-1) * Real.rogersDilog (auxClassG 11 t) + 1 * Real.rogersDilog (auxClassG 12 t) -
        (-1) * Real.rogersDilog (argF1 t) - 1 * Real.rogersDilog (auxClassG 11 t) -
        (-1) * Real.rogersDilog (argF1 t)) :=
    ft_congr
      (orb_div_sub1 hg111 (by dsimp only [arrayPair, auxClassG]; field_simp; ring))
      (orb_inv_sub1 hg121 (by dsimp only [arrayPair, auxClassG]; field_simp; ring))
      (orb_inv hf10 (by dsimp only [arrayPair, argF1]; field_simp; ring))
      (orb_inv_sub1 hg111 (by
        rw [div_mul_eq_mul_div, div_eq_iff (one_sub_mul_arrayPair_ne_zero ht 6)]
        dsimp only [arrayPair, auxClassG]; field_simp; ring))
      (orb_inv hf10 (by
        rw [div_mul_eq_mul_div, div_eq_iff (one_sub_mul_arrayPair_ne_zero ht 6)]
        dsimp only [arrayPair, argF1]; field_simp; ring))
  have hi7 : ModPiSqRat (arrayInstance 7 t)
      ((-1) * Real.rogersDilog (argW t) + 1 * Real.rogersDilog (auxClassG 0 t) -
        (-1) * Real.rogersDilog (auxClassG 12 t) - 1 * Real.rogersDilog (auxClassG 7 t) -
        (-1) * Real.rogersDilog (auxClassG 3 t)) :=
    ft_congr
      (orb_div_sub1 hw1 (by dsimp only [arrayPair, argW]; field_simp; ring))
      (orb_sub1_div hg00 (by dsimp only [arrayPair, auxClassG]; field_simp; ring))
      (orb_sub1 (by dsimp only [arrayPair, auxClassG]; field_simp; ring))
      (orb_inv_sub1 hg71 (by
        rw [div_mul_eq_mul_div, div_eq_iff (one_sub_mul_arrayPair_ne_zero ht 7)]
        dsimp only [arrayPair, auxClassG]; field_simp; ring))
      (orb_div_sub1 hg31 (by
        rw [div_mul_eq_mul_div, div_eq_iff (one_sub_mul_arrayPair_ne_zero ht 7)]
        dsimp only [arrayPair, auxClassG]; field_simp; ring))
  have hi8 : ModPiSqRat (arrayInstance 8 t)
      (1 * Real.rogersDilog (auxClassG 4 t) + (-1) * Real.rogersDilog (argF1 t) -
        1 * Real.rogersDilog (argF1 t) - 1 * Real.rogersDilog (auxClassG 2 t) -
        1 * Real.rogersDilog (auxClassG 2 t)) :=
    ft_congr
      (orb_inv_sub1 hg41 (by dsimp only [arrayPair, auxClassG]; field_simp; ring))
      (orb_sub1 (by dsimp only [arrayPair, argF1]; field_simp; ring))
      (orb_inv_sub1 (by
        rw [show 1 - argF1 t = -(t - 1) / 2 by dsimp only [argF1]; ring]
        exact div_ne_zero (neg_ne_zero.mpr ht1) two_ne_zero)
        (by dsimp only [arrayPair, argF1]; field_simp; ring))
      (orb_inv_sub1 hg21 (by
        rw [div_mul_eq_mul_div, div_eq_iff (one_sub_mul_arrayPair_ne_zero ht 8)]
        dsimp only [arrayPair, auxClassG]; field_simp; ring))
      (orb_id (by
        rw [div_eq_iff (one_sub_mul_arrayPair_ne_zero ht 8)]
        dsimp only [arrayPair, auxClassG]; field_simp; ring))
  have hi9 : ModPiSqRat (arrayInstance 9 t)
      ((-1) * Real.rogersDilog (auxClassG 9 t) + (-1) * Real.rogersDilog (auxClassG 8 t) -
        1 * Real.rogersDilog (argF1 t) - 1 * Real.rogersDilog (auxClassG 8 t) -
        1 * Real.rogersDilog (argF1 t)) :=
    ft_congr
      (orb_inv hg90 (by dsimp only [arrayPair, auxClassG]; field_simp))
      (orb_sub1 (by dsimp only [arrayPair, argF1, auxClassG]; field_simp; ring))
      (orb_inv_sub1 (by
        rw [show 1 - argF1 t = -(t - 1) / 2 by dsimp only [argF1]; ring]
        exact div_ne_zero (neg_ne_zero.mpr ht1) two_ne_zero)
        (by dsimp only [arrayPair, argF1]; field_simp; ring))
      (orb_inv_sub1 hg81 (by
        rw [div_mul_eq_mul_div, div_eq_iff (one_sub_mul_arrayPair_ne_zero ht 9)]
        dsimp only [arrayPair, auxClassG]; field_simp; ring))
      (orb_id (by
        rw [div_eq_iff (one_sub_mul_arrayPair_ne_zero ht 9)]
        dsimp only [arrayPair, argF1]; field_simp; ring))
  have hi4_3 := hi4.ratCast_mul 3
  norm_num only [Rat.cast_ofNat] at hi4_3
  have hsum := ((((((((hi0.add hi1).sub hi2).sub hi3).sub hi4_3).sub hi5).sub hi6).add hi7).add
    hi8).add hi9
  change ModPiSqRat (rogersArraySum t) _ at hsum
  refine (modPiSqRat_iff.mpr ⟨0, ?_⟩).trans hsum.symm
  rw [mainT_def]; push_cast; ring

/-- Outside `{0, 1, -1, 3, -3}`, `mainT t` lies in `π² ℚ` (`ModPiSqRat (mainT t) 0`). -/
theorem modPiSqRat_mainT_zero {t : ℝ} (ht : t ∉ ({0, 1, -1, 3, -3} : Finset ℝ)) :
    ModPiSqRat (mainT t) 0 := by
  have hft : ∀ j : Fin 10, ModPiSqRat (arrayInstance j t) 0 := fun j ↦
    modPiSqRat_rogersFiveTerm (one_sub_mul_arrayPair_ne_zero ht j)
  have h4 : ModPiSqRat (3 * arrayInstance 4 t) 0 := by
    simpa using (hft 4).ratCast_mul 3
  have harr0 : ModPiSqRat (rogersArraySum t) 0 := by
    simpa [rogersArraySum] using (((((((((hft 0).add (hft 1)).sub (hft 2)).sub (hft 3)).sub
      h4).sub (hft 5)).sub (hft 6)).add (hft 7)).add (hft 8)).add (hft 9)
  have h2 := (modPiSqRat_two_mul_mainT_rogersArraySum ht).trans harr0
  simpa using h2.ratCast_mul (1 / 2 : ℚ)

/-! ### 3. Constancy, Proof of the Main Five-Term Identity, and Complex-Branch Remark -/

private lemma continuousOn_mainT : ContinuousOn mainT (Ioo (-Real.sqrt 3) 0) := by
  let S := Ioo (-Real.sqrt 3) 0
  have ht0 : ∀ t ∈ S, t ≠ 0 := fun _ ht ↦ ht.2.ne
  have ht20 : ∀ t ∈ S, 2 * t ≠ 0 := fun _ ht ↦ mul_ne_zero two_ne_zero ht.2.ne
  have ht1 : ∀ t ∈ S, t - 1 ≠ 0 := fun _ ht ↦ by linarith [ht.2]
  have ht3 : ∀ t ∈ S, t - 3 ≠ 0 := fun _ ht ↦ by linarith [ht.2]
  have cid := continuousOn_id (s := S)
  have hcA : ContinuousOn argA S :=
    (cid.neg.mul (cid.add continuousOn_const)).div (cid.sub continuousOn_const) ht3
  have hcB : ContinuousOn argB S :=
    (cid.add continuousOn_const).div (cid.mul (cid.sub continuousOn_const))
      fun t ht ↦ mul_ne_zero (ht0 t ht) (ht1 t ht)
  have hcF1 : ContinuousOn argF1 S := (cid.add continuousOn_const).div_const 2
  have hcF2 : ContinuousOn argF2 S :=
    (cid.add continuousOn_const).div (continuousOn_const.mul cid) ht20
  have hcW : ContinuousOn argW S :=
    ((cid.add continuousOn_const).mul (cid.add continuousOn_const)).div
      ((cid.sub continuousOn_const).mul (cid.sub continuousOn_const))
      fun t ht ↦ mul_ne_zero (ht3 t ht) (ht1 t ht)
  exact ((((continuous_rogersDilog.comp_continuousOn hcA).add
    (continuous_rogersDilog.comp_continuousOn hcB)).sub
      (continuousOn_const.mul (continuous_rogersDilog.comp_continuousOn hcF1))).sub
      (continuousOn_const.mul (continuous_rogersDilog.comp_continuousOn hcF2))).sub
      (continuous_rogersDilog.comp_continuousOn hcW)

private lemma eq_of_continuousOn_modPiSqRat_zero {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (uIcc a b)) (hmod : ∀ t ∈ uIcc a b, ModPiSqRat (f t) 0) :
    f a = f b := by
  by_contra hne
  have hpi2 : (Real.pi ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  let g : ℝ → ℝ := fun t ↦ f t / Real.pi ^ 2
  have hg_cont : ContinuousOn g (uIcc a b) := hf.div_const (Real.pi ^ 2)
  have hg_ne : g a ≠ g b := fun h ↦ hne ((div_left_inj₀ hpi2).mp h)
  have ⟨r, hirr, hr_mem⟩ : ∃ r, Irrational r ∧ r ∈ uIcc (g a) (g b) := by
    rcases lt_or_gt_of_ne hg_ne with hlt | hgt
    · obtain ⟨r, hirr, har, hrb⟩ := exists_irrational_btwn hlt
      exact ⟨r, hirr, mem_uIcc.mpr (Or.inl ⟨har.le, hrb.le⟩)⟩
    · obtain ⟨r, hirr, hbr, hra⟩ := exists_irrational_btwn hgt
      exact ⟨r, hirr, mem_uIcc.mpr (Or.inr ⟨hbr.le, hra.le⟩)⟩
  obtain ⟨t, ht_mem, hgt_eq⟩ := intermediate_value_uIcc hg_cont hr_mem
  obtain ⟨q, hq⟩ := modPiSqRat_iff.mp (hmod t ht_mem)
  rw [sub_zero] at hq
  have hrq : (q : ℝ) = r := by rw [← hgt_eq]; dsimp [g]; rw [hq, mul_div_cancel_right₀ _ hpi2]
  exact hirr ⟨q, hrq⟩

private lemma mainT_neg_one : mainT (-1) = 5 * Real.pi ^ 2 / 12 := by
  have hA : argA (-1) = 0 := by norm_num [argA]
  have hB : argB (-1) = 1 := by norm_num [argB]
  have hF1 : argF1 (-1) = 0 := by norm_num [argF1]
  have hF2 : argF2 (-1) = -1 := by norm_num [argF2]
  have hW : argW (-1) = 0 := by norm_num [argW]
  rw [mainT_def, hA, hB, hF1, hF2, hW, Real.rogersDilog_zero, Real.rogersDilog_one,
    Real.rogersDilog_neg_one]
  ring

/-- On the entire interval `(-√3, 0)`, `mainT t` equals `5 * π² / 12`. -/
theorem mainT_eq_five_pi_sq_div_twelve {t : ℝ} (ht : t ∈ Ioo (-Real.sqrt 3) 0) :
    mainT t = 5 * Real.pi ^ 2 / 12 := by
  have hrt3_gt1 : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hrt3_lt3 : Real.sqrt 3 < 3 := by
    have h9 : (3 : ℝ) = Real.sqrt 9 := by norm_num
    rw [h9]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hm1_mem : (-1 : ℝ) ∈ Ioo (-Real.sqrt 3) 0 := ⟨by linarith, by norm_num⟩
  have hnot_poles : ∀ s ∈ Ioo (-Real.sqrt 3) 0, s ≠ -1 →
      s ∉ ({0, 1, -1, 3, -3} : Finset ℝ) := by
    intro s hs hne1
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hs.2.ne, by linarith [hs.2], hne1, by linarith [hs.2], by linarith [hs.1]⟩
  rcases lt_trichotomy t (-1) with hlt | rfl | hgt
  · have hlim : Filter.Tendsto mainT (nhdsWithin (-1) (Iio (-1))) (nhds (mainT (-1))) :=
      (continuousOn_mainT.continuousAt (Ioo_mem_nhds hm1_mem.1 hm1_mem.2)).continuousWithinAt
    have hev : ∀ᶠ s in nhdsWithin (-1) (Iio (-1)), mainT s = mainT t := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Ioo_mem_nhds hm1_mem.1 hm1_mem.2)] with s hs_lt hs_Ioo
      have hsub : uIcc s t ⊆ Ioo (-Real.sqrt 3) 0 := fun z hz ↦ by
        rcases mem_uIcc.mp hz with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact ⟨by linarith [hs_Ioo.1, ht.1], by linarith [hs_Ioo.2, ht.2]⟩
      exact eq_of_continuousOn_modPiSqRat_zero (continuousOn_mainT.mono hsub) fun z hz ↦
        modPiSqRat_mainT_zero (hnot_poles z (hsub hz) (by
          rcases mem_uIcc.mp hz with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith [show s < -1 from hs_lt]))
    rw [← mainT_neg_one]
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)) hlim
  · exact mainT_neg_one
  · have hlim : Filter.Tendsto mainT (nhdsWithin (-1) (Ioi (-1))) (nhds (mainT (-1))) :=
      (continuousOn_mainT.continuousAt (Ioo_mem_nhds hm1_mem.1 hm1_mem.2)).continuousWithinAt
    have hev : ∀ᶠ s in nhdsWithin (-1) (Ioi (-1)), mainT s = mainT t := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Ioo_mem_nhds hm1_mem.1 hm1_mem.2)] with s hs_gt hs_Ioo
      have hsub : uIcc s t ⊆ Ioo (-Real.sqrt 3) 0 := fun z hz ↦ by
        rcases mem_uIcc.mp hz with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact ⟨by linarith [hs_Ioo.1, ht.1], by linarith [hs_Ioo.2, ht.2]⟩
      exact eq_of_continuousOn_modPiSqRat_zero (continuousOn_mainT.mono hsub) fun z hz ↦
        modPiSqRat_mainT_zero (hnot_poles z (hsub hz) (by
          rcases mem_uIcc.mp hz with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith [show -1 < s from hs_gt]))
    rw [← mainT_neg_one]
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)) hlim

/-- Main five-term dilogarithm identity over $\mathbb{Q}\bigl(u, \sqrt{4 - 3u^2}\bigr)$: for every
$0 < u < 2 / \sqrt{3}$ and $r = \sqrt{4 - 3u^2}$,
$-3 L_{\mathbb{R}}\!\left(\frac{u - 2 + r}{2u}\right) -
3 L_{\mathbb{R}}\!\left(\frac{u - 2 - r}{2u}\right) +
L_{\mathbb{R}}\!\left(\frac{u^2 - 2 + r}{-u(u + 1)}\right) +
L_{\mathbb{R}}\!\left(\frac{u^2 - 2 - r}{-u(u + 1)}\right) -
L_{\mathbb{R}}\!\left(\frac{1 - u}{1 + u}\right) = \frac{5\pi^2}{12}$. -/
theorem main_identity {u : ℝ} (hu0 : 0 < u) (hu1 : u < 2 / Real.sqrt 3) :
    -3 * Real.rogersDilog ((u - 2 + Real.sqrt (4 - 3 * u ^ 2)) / (2 * u)) -
      3 * Real.rogersDilog ((u - 2 - Real.sqrt (4 - 3 * u ^ 2)) / (2 * u)) +
      Real.rogersDilog ((u ^ 2 - 2 + Real.sqrt (4 - 3 * u ^ 2)) / (-u * (u + 1))) +
      Real.rogersDilog ((u ^ 2 - 2 - Real.sqrt (4 - 3 * u ^ 2)) / (-u * (u + 1))) -
      Real.rogersDilog ((1 - u) / (1 + u)) = 5 * Real.pi ^ 2 / 12 := by
  obtain ⟨ht_mem, hU, hR⟩ := conicInvT_mem_Ioo_and_rightInv hu0 hu1
  set t := conicInvT u
  have ht0 : t ≠ 0 := ht_mem.2.ne
  have ht1 : t ≠ 1 := by linarith [ht_mem.2]
  have ht3 : t ≠ 3 := by linarith [ht_mem.2]
  rw [← hR, ← hU, conic_sub_argF1 ht0, conic_sub_argF2 ht0, conic_sub_argA ht0 ht1 ht3,
    conic_sub_argB ht0 ht1 ht3, conic_sub_argW ht1 ht3]
  linarith [mainT_eq_five_pi_sq_div_twelve ht_mem, mainT_def t]

/-- Left-hand side of the five-term expression evaluated with the principal complex Rogers
dilogarithm `rogersL`. -/
noncomputable def mainComplexLHS (u : ℝ) : ℂ :=
  let r := Real.sqrt (4 - 3 * u ^ 2);
  (-3 : ℂ) * rogersL (((u - 2 + r) / (2 * u) : ℝ) : ℂ) -
    (3 : ℂ) * rogersL (((u - 2 - r) / (2 * u) : ℝ) : ℂ) +
    rogersL (((u ^ 2 - 2 + r) / (-u * (u + 1)) : ℝ) : ℂ) +
    rogersL (((u ^ 2 - 2 - r) / (-u * (u + 1)) : ℝ) : ℂ) -
    rogersL (((1 - u) / (1 + u) : ℝ) : ℂ)

/-- The real part of `mainComplexLHS u` is the constant `5 * π² / 12` on `(0, 2 / √3)`. -/
theorem re_mainComplexLHS {u : ℝ} (hu0 : 0 < u) (hu1 : u < 2 / Real.sqrt 3) :
    (mainComplexLHS u).re = 5 * Real.pi ^ 2 / 12 := by
  have h3re (z : ℂ) : ((-3 : ℂ) * z).re = -3 * z.re := by simp [Complex.mul_re]
  have h3re' (z : ℂ) : ((3 : ℂ) * z).re = 3 * z.re := by simp [Complex.mul_re]
  simp only [mainComplexLHS, Complex.sub_re, Complex.add_re, h3re, h3re',
    ← rogersDilog_eq_re_rogersL]
  exact main_identity hu0 hu1

private lemma im_rogersL_ofReal_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) :
    (rogersL (x : ℂ)).im = if x < 0 then (1 / 2 : ℝ) * Real.pi * Real.log (1 - x) else 0 := by
  have hpoly : TauCeti.Polylog.polylog 2 (x : ℂ) = (MultipleZeta.polylog 2 x : ℂ) :=
    (ofReal_multipleZeta_polylog_two_eq hx).symm
  split_ifs with hx_neg
  · have h1x : 0 < 1 - x := by linarith
    have hlog_im : (Complex.log (x : ℂ)).im = Real.pi := by
      rw [Complex.log_im, Complex.arg_ofReal_of_neg hx_neg]
    rw [rogersL_def, hpoly, show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log h1x.le]
    simp [Complex.mul_im, Complex.mul_re, hlog_im]
  · push Not at hx_neg
    rcases eq_or_lt_of_le hx_neg with rfl | hx_pos
    · rw [rogersL_def, hpoly]; simp
    · rcases eq_or_lt_of_le (abs_le.mp hx).2 with rfl | hx_lt1
      · rw [rogersL_def, hpoly]; simp
      · rw [rogersL_ofReal_eq_rogersDilog hx_pos hx_lt1, Complex.ofReal_im]

private lemma im_rogersL_eq_of_ofReal (x : ℝ) (y : ℂ) (hy : (x : ℂ) = y) (hx : |x| ≤ 1) :
    (rogersL y).im = if x < 0 then (1 / 2 : ℝ) * Real.pi * Real.log (1 - x) else 0 := by
  rw [← hy, im_rogersL_ofReal_of_abs_le_one hx]

/-- At `u = 1 ∈ (0, 2 / √3)`, the principal-branch complex combination `mainComplexLHS 1` has
nonzero imaginary part `-(3 / 2) * π * log 2`. -/
theorem im_mainComplexLHS_one_ne_zero :
    (1 : ℝ) ∈ Ioo 0 (2 / Real.sqrt 3) ∧
      (mainComplexLHS 1).im = -(3 / 2 : ℝ) * Real.pi * Real.log 2 ∧
      (mainComplexLHS 1).im ≠ 0 := by
  have hmem : (1 : ℝ) ∈ Ioo 0 (2 / Real.sqrt 3) := by
    refine ⟨zero_lt_one, (lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr ?_⟩
    have h34 : Real.sqrt 3 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h4 : Real.sqrt 4 = 2 := by norm_num
    linarith
  have h3im (z : ℂ) : ((-3 : ℂ) * z).im = -3 * z.im := by simp [Complex.mul_im]
  have h3im' (z : ℂ) : ((3 : ℂ) * z).im = 3 * z.im := by simp [Complex.mul_im]
  have hr1 : Real.sqrt (4 - 3 * (1 : ℝ) ^ 2) = 1 := by norm_num
  have him : (mainComplexLHS 1).im = -(3 / 2 : ℝ) * Real.pi * Real.log 2 := by
    dsimp only [mainComplexLHS]; rw [hr1]
    simp only [Complex.sub_im, Complex.add_im, h3im, h3im']
    norm_num
    rw [im_rogersL_eq_of_ofReal 0 0 (by norm_num) (by norm_num),
      im_rogersL_eq_of_ofReal (-1) (-1) (by norm_num) (by norm_num),
      im_rogersL_eq_of_ofReal 1 1 (by norm_num) (by norm_num)]
    norm_num; ring
  refine ⟨hmem, him, ?_⟩
  rw [him]
  exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'

/-- Under the principal complex branch `rogersL`, the imaginary part of `mainComplexLHS u` varies
with `u ∈ (0, 2 / √3)` (witnessed explicitly at `u = 1` and `u = 8 / 7`). -/
theorem im_mainComplexLHS_not_const :
    (8 / 7 : ℝ) ∈ Ioo 0 (2 / Real.sqrt 3) ∧
      (mainComplexLHS (8 / 7)).im ≠ (mainComplexLHS 1).im := by
  have hmem87 : (8 / 7 : ℝ) ∈ Ioo 0 (2 / Real.sqrt 3) := by
    have h := (conicU_mem_Ioo_and_sqrt_eq (t := -3 / 2) ⟨by
      have h94 : Real.sqrt (9 / 4 : ℝ) < Real.sqrt 3 :=
        Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have h32 : Real.sqrt (9 / 4 : ℝ) = 3 / 2 := by norm_num
      linarith, by norm_num⟩).1
    rwa [show conicU (-3 / 2) = 8 / 7 by norm_num [conicU]] at h
  refine ⟨hmem87, ?_⟩
  have h3im (z : ℂ) : ((-3 : ℂ) * z).im = -3 * z.im := by simp [Complex.mul_im]
  have h3im' (z : ℂ) : ((3 : ℂ) * z).im = 3 * z.im := by simp [Complex.mul_im]
  have hr87 : Real.sqrt (4 - 3 * (8 / 7 : ℝ) ^ 2) = 2 / 7 := by
    rw [show (4 : ℝ) - 3 * (8 / 7) ^ 2 = (2 / 7) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have him87 : (mainComplexLHS (8 / 7)).im =
      -(1 / 2 : ℝ) * Real.pi *
        (3 * Real.log (5 / 4) + 3 * Real.log (3 / 2) + Real.log (16 / 15)) := by
    dsimp only [mainComplexLHS]; rw [hr87]
    simp only [Complex.sub_im, Complex.add_im, h3im, h3im']
    norm_num
    rw [im_rogersL_eq_of_ofReal (-1 / 4) (-(1 / 4)) (by norm_num) (by norm_num),
      im_rogersL_eq_of_ofReal (-1 / 2) (-(1 / 2)) (by norm_num) (by norm_num),
      im_rogersL_eq_of_ofReal (1 / 6) (1 / 6) (by norm_num) (by norm_num),
      im_rogersL_eq_of_ofReal (2 / 5) (2 / 5) (by norm_num) (by norm_num),
      im_rogersL_eq_of_ofReal (-1 / 15) (-(1 / 15)) (by norm_num) (by norm_num)]
    norm_num; ring
  rw [him87, im_mainComplexLHS_one_ne_zero.2.1]
  intro heq
  have hlog_eq : 3 * Real.log (5 / 4) + 3 * Real.log (3 / 2) + Real.log (16 / 15) =
      3 * Real.log 2 := by
    have hpi : (-(1 / 2 : ℝ) * Real.pi) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
    have heq' : (-(1 / 2 : ℝ) * Real.pi) *
        (3 * Real.log (5 / 4) + 3 * Real.log (3 / 2) + Real.log (16 / 15)) =
        (-(1 / 2 : ℝ) * Real.pi) * (3 * Real.log 2) := by linarith
    exact mul_left_cancel₀ hpi heq'
  have hlhs : 3 * Real.log (5 / 4) + 3 * Real.log (3 / 2) + Real.log (16 / 15) =
      Real.log (225 / 32) := by
    rw [show (3 : ℝ) * Real.log (5 / 4) = Real.log ((5 / 4 : ℝ) ^ 3) by
          rw [Real.log_pow]; norm_num,
        show (3 : ℝ) * Real.log (3 / 2) = Real.log ((3 / 2 : ℝ) ^ 3) by
          rw [Real.log_pow]; norm_num,
        ← Real.log_mul (by positivity) (by positivity),
        ← Real.log_mul (by positivity) (by positivity)]
    norm_num
  have hrhs : (3 : ℝ) * Real.log 2 = Real.log 8 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  rw [hlhs, hrhs] at hlog_eq
  have hinj := Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity : (0 : ℝ) < 225 / 32))
    (Set.mem_Ioi.mpr (by positivity : (0 : ℝ) < 8)) hlog_eq
  norm_num at hinj

/-! ### 4. Bloch Wedge Rank-Four Kernel Uniqueness -/

/-- The six active multiplicative generators `(t, t - 1, t + 1, t - 3, t + 3, 2)` in
`RatFunc ℚ` (`t = RatFunc.X`). -/
noncomputable def blochAtom : Fin 6 → RatFunc ℚ
  | 0 => RatFunc.X
  | 1 => RatFunc.X - 1
  | 2 => RatFunc.X + 1
  | 3 => RatFunc.X - 3
  | 4 => RatFunc.X + 3
  | 5 => 2

/-- The five surviving rationalized arguments `(A, B, f_1, f_2, w)` as elements of `RatFunc ℚ`. -/
noncomputable def ratMainArg : Fin 5 → RatFunc ℚ
  | 0 => -RatFunc.X * (RatFunc.X + 1) / (RatFunc.X - 3)
  | 1 => (RatFunc.X + 3) / (RatFunc.X * (RatFunc.X - 1))
  | 2 => (RatFunc.X + 1) / 2
  | 3 => (RatFunc.X + 3) / (2 * RatFunc.X)
  | 4 => (RatFunc.X + 1) * (RatFunc.X + 3) / ((RatFunc.X - 3) * (RatFunc.X - 1))

/-- Exponent vectors of `(|A|, |B|, |f_1|, |f_2|, |w|)` on `blochAtom`. -/
def argExpVec : Fin 5 → Fin 6 → ℤ
  | 0 => ![1, 0, 1, -1, 0, 0]
  | 1 => ![-1, -1, 0, 0, 1, 0]
  | 2 => ![0, 0, 1, 0, 0, -1]
  | 3 => ![-1, 0, 0, 0, 1, -1]
  | 4 => ![0, -1, 1, -1, 1, 0]

/-- Exponent vectors of `(|1 - A|, |1 - B|, |1 - f_1|, |1 - f_2|, |1 - w|)` on `blochAtom`. -/
def oneSubArgExpVec : Fin 5 → Fin 6 → ℤ
  | 0 => ![0, 1, 0, -1, 1, 0]
  | 1 => ![-1, -1, 1, 1, 0, 0]
  | 2 => ![0, 1, 0, 0, 0, -1]
  | 3 => ![-1, 0, 0, 1, 0, -1]
  | 4 => ![1, -1, 0, -1, 0, 3]

/-- Multiplicative evaluation $\prod_{i=0}^{5} \mathrm{blochAtom}(i)^{e_i}$ in `RatFunc ℚ`. -/
noncomputable def evalBlochExp (e : Fin 6 → ℤ) : RatFunc ℚ :=
  ∏ i : Fin 6, blochAtom i ^ e i

private lemma blochAtom_ne_zero :
    RatFunc.X ≠ (0 : RatFunc ℚ) ∧ (RatFunc.X - 1 : RatFunc ℚ) ≠ 0 ∧
      (RatFunc.X + 1 : RatFunc ℚ) ≠ 0 ∧ (RatFunc.X - 3 : RatFunc ℚ) ≠ 0 ∧
      (RatFunc.X + 3 : RatFunc ℚ) ≠ 0 := by
  have hsub (q : ℚ) : (RatFunc.X - (q : RatFunc ℚ)) ≠ 0 := by
    have hmap : algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X - Polynomial.C q) =
        RatFunc.X - (q : RatFunc ℚ) := by simp [RatFunc.algebraMap_X]
    rw [← hmap]
    exact (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℚ)).mpr (Polynomial.X_sub_C_ne_zero q)
  refine ⟨RatFunc.X_ne_zero, by simpa using hsub 1, ?_, by simpa using hsub 3, ?_⟩
  · simpa [sub_neg_eq_add] using hsub (-1)
  · simpa [sub_neg_eq_add] using hsub (-3)

/-- Every `argExpVec k` reconstructs `ratMainArg k` in `RatFunc ℚ` up to a sign `±1`. -/
theorem evalBlochExp_argExpVec (k : Fin 5) :
    evalBlochExp (argExpVec k) = (if k = 0 then -1 else 1) * ratMainArg k := by
  obtain ⟨hx0, hx1, hxp1, hx3, hxp3⟩ := blochAtom_ne_zero
  have h2 : (2 : RatFunc ℚ) ≠ 0 := two_ne_zero
  fin_cases k <;>
    simp [evalBlochExp, Fin.prod_univ_six, blochAtom, argExpVec, ratMainArg, Fin.ext_iff] <;>
    field_simp [hx0, hx1, hxp1, hx3, hxp3, h2]

/-- Every `oneSubArgExpVec k` reconstructs `1 - ratMainArg k` in `RatFunc ℚ` up to a sign `±1`. -/
theorem evalBlochExp_oneSubArgExpVec (k : Fin 5) :
    evalBlochExp (oneSubArgExpVec k) =
      (if k = 2 ∨ k = 4 then -1 else 1) * (1 - ratMainArg k) := by
  obtain ⟨hx0, hx1, hxp1, hx3, hxp3⟩ := blochAtom_ne_zero
  have h2 : (2 : RatFunc ℚ) ≠ 0 := two_ne_zero
  fin_cases k <;>
    simp [evalBlochExp, Fin.prod_univ_six, blochAtom, oneSubArgExpVec, ratMainArg, Fin.ext_iff,
      show (2 : RatFunc ℚ) ^ (3 : ℤ) = 8 by norm_num] <;>
    field_simp [hx0, hx1, hxp1, hx3, hxp3, h2] <;> ring

/-- Enumeration of the `15` ordered pairs `(i, j)` (`0 ≤ i < j < 6`) indexing
$\bigwedge^2 \mathbb{Q}^6$. -/
def blochWedgePair : Fin 15 → Fin 6 × Fin 6
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (0, 4) | 4 => (0, 5)
  | 5 => (1, 2) | 6 => (1, 3) | 7 => (1, 4) | 8 => (1, 5)
  | 9 => (2, 3) | 10 => (2, 4) | 11 => (2, 5)
  | 12 => (3, 4) | 13 => (3, 5)
  | 14 => (4, 5)

/-- The `15 × 5` rational Bloch wedge matrix representing
$f \wedge (1 - f) \in \bigwedge^2 \mathbb{Q}^6$ for `(A, B, f_1, f_2, w)`. -/
def blochWedgeMatrix : Matrix (Fin 15) (Fin 5) ℚ :=
  Matrix.of fun r k ↦
    let p := blochWedgePair r
    ((argExpVec k p.1 * oneSubArgExpVec k p.2 - argExpVec k p.2 * oneSubArgExpVec k p.1 : ℤ) : ℚ)

/-- A rational vector `c : Fin 5 → ℚ` lies in the kernel of `blochWedgeMatrix` if and only if `c`
is a rational multiple of `(1, 1, -3, -3, -1)`. -/
theorem mulVec_blochWedgeMatrix_eq_zero_iff (c : Fin 5 → ℚ) :
    blochWedgeMatrix.mulVec c = 0 ↔ ∃ q : ℚ, c = q • ![1, 1, -3, -3, -1] := by
  refine ⟨fun hc ↦ ⟨-c 4, ?_⟩, ?_⟩
  · have hr0 : c 0 + c 4 = 0 := by
      simpa [blochWedgeMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_five, blochWedgePair,
        argExpVec, oneSubArgExpVec] using congr_fun hc 0
    have hr1 : -c 1 + -c 4 = 0 := by
      simpa [blochWedgeMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_five, blochWedgePair,
        argExpVec, oneSubArgExpVec] using congr_fun hc 1
    have hr8 : c 2 + -(3 * c 4) = 0 := by
      simpa [blochWedgeMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_five, blochWedgePair,
        argExpVec, oneSubArgExpVec] using congr_fun hc 8
    have hr13 : c 3 + -(3 * c 4) = 0 := by
      simpa [blochWedgeMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_five, blochWedgePair,
        argExpVec, oneSubArgExpVec] using congr_fun hc 13
    ext i; fin_cases i <;> simp <;> linarith
  · rintro ⟨q, rfl⟩
    have hbase : blochWedgeMatrix.mulVec (![1, 1, -3, -3, -1] : Fin 5 → ℚ) = 0 := by
      ext r; fin_cases r <;>
        norm_num [blochWedgeMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_five, blochWedgePair,
          argExpVec, oneSubArgExpVec]
    rw [Matrix.mulVec_smul, hbase, smul_zero]

/-- The kernel of `blochWedgeMatrix.mulVecLin` has dimension `1` over `ℚ`. -/
theorem finrank_ker_blochWedgeMatrix :
    Module.finrank ℚ (LinearMap.ker blochWedgeMatrix.mulVecLin) = 1 := by
  let v : Fin 5 → ℚ := ![1, 1, -3, -3, -1]
  have hv0 : v ≠ 0 := fun h ↦ by have := congr_fun h 0; simp [v] at this
  have hker : LinearMap.ker blochWedgeMatrix.mulVecLin = Submodule.span ℚ {v} := by
    ext c
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, mulVec_blochWedgeMatrix_eq_zero_iff,
      Submodule.mem_span_singleton]
    exact ⟨fun ⟨q, hq⟩ ↦ ⟨q, hq.symm⟩, fun ⟨q, hq⟩ ↦ ⟨q, hq.symm⟩⟩
  rw [hker, finrank_span_singleton hv0]

/-- The `15 × 5` Bloch wedge matrix `blochWedgeMatrix` has rank `4` over `ℚ`. -/
theorem rank_blochWedgeMatrix : blochWedgeMatrix.rank = 4 := by
  have hrn := blochWedgeMatrix.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, finrank_ker_blochWedgeMatrix] at hrn
  change Module.finrank ℚ (LinearMap.range blochWedgeMatrix.mulVecLin) = 4
  omega

/-- Every nonzero relation `c` in the kernel of `blochWedgeMatrix` has full five-element support
(`∀ i : Fin 5, c i ≠ 0`), so no proper subset of `(A, B, f_1, f_2, w)` satisfies a Bloch wedge
relation. -/
theorem blochWedgeMatrix_kernel_support {c : Fin 5 → ℚ} (hc0 : c ≠ 0)
    (hker : blochWedgeMatrix.mulVec c = 0) (i : Fin 5) : c i ≠ 0 := by
  obtain ⟨q, rfl⟩ := (mulVec_blochWedgeMatrix_eq_zero_iff c).mp hker
  have hq0 : q ≠ 0 := fun h ↦ hc0 (by simp [h])
  fin_cases i <;> simp [hq0]

/-! ### 5. Six-Term Equation and Reciprocal Symmetry -/

/-- Three-term consequence of Rogers' five-term relation on `t < 1`, `t ≠ 0`:
`L_ℝ(f_1(t)) + L_ℝ(f_2(t)) = L_ℝ(-A(t)) + L_ℝ(-B(t)) - L_ℝ(-w(t))`. -/
theorem rogersDilog_argF1_add_argF2 {t : ℝ} (ht0 : t ≠ 0) (ht1 : t < 1) :
    Real.rogersDilog (argF1 t) + Real.rogersDilog (argF2 t) =
      Real.rogersDilog (-argA t) + Real.rogersDilog (-argB t) - Real.rogersDilog (-argW t) := by
  have ht1_ne : t - 1 ≠ 0 := by linarith
  have ht3_ne : t - 3 ≠ 0 := by linarith
  have hd_pos : 0 < (t - 3) * (t - 1) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have hprod : (-argA t) * (-argB t) = -argW t := by rw [neg_mul_neg, argA_mul_argB_eq_neg_argW ht0]
  have h1xy : 1 - (-argA t) * (-argB t) = 2 * (t ^ 2 + 3) / ((t - 3) * (t - 1)) := by
    rw [hprod, argW_def]; field_simp [ht1_ne, ht3_ne]; ring
  have h1xy_pos : 0 < 1 - (-argA t) * (-argB t) := by rw [h1xy]; positivity
  have hu4 : (-argA t) * (1 - (-argB t)) / (1 - (-argA t) * (-argB t)) = argF1 t := by
    have h2t2 : t ^ 2 + 3 ≠ 0 := by positivity
    rw [h1xy, argA_def, argB_def, argF1_def]; field_simp [ht0, ht1_ne, ht3_ne, h2t2]; ring
  have hu5 : (-argB t) * (1 - (-argA t)) / (1 - (-argA t) * (-argB t)) = argF2 t := by
    have h2t2 : t ^ 2 + 3 ≠ 0 := by positivity
    rw [h1xy, argA_def, argB_def, argF2_def]; field_simp [ht0, ht1_ne, ht3_ne, h2t2]; ring
  have hft : rogersFiveTerm (-argA t) (-argB t) = 0 := by
    rw [rogersFiveTerm_eq h1xy_pos.ne', ite_eq_right_iff]
    rintro ⟨_, _, hgt1⟩; linarith
  rw [rogersFiveTerm_def, hu4, hu5, hprod] at hft
  linarith

/-- Six-term duplication corollary over $\mathbb{Q}\bigl(u, \sqrt{4 - 3u^2}\bigr)$: for every
$0 < u < 2 / \sqrt{3}$ and $r = \sqrt{4 - 3u^2}$,
$L_{\mathbb{R}}\!\left(\frac{u^2 + r - 2}{-u(u + 1)}\right) -
3 L_{\mathbb{R}}\!\left(\frac{u^2 + r - 2}{u(u + 1)}\right) -
4 L_{\mathbb{R}}\!\left(\frac{1 - u}{u + 1}\right) +
L_{\mathbb{R}}\!\left(\frac{u^2 - r - 2}{-u(u + 1)}\right) -
3 L_{\mathbb{R}}\!\left(\frac{u^2 - r - 2}{u(u + 1)}\right) +
\frac{3}{2} L_{\mathbb{R}}\!\left(\left(\frac{1 - u}{u + 1}\right)^2\right) = \frac{5\pi^2}{12}$. -/
theorem six_term_identity {u : ℝ} (hu0 : 0 < u) (hu1 : u < 2 / Real.sqrt 3) :
    Real.rogersDilog ((u ^ 2 + Real.sqrt (4 - 3 * u ^ 2) - 2) / (-u * (u + 1))) -
      3 * Real.rogersDilog ((u ^ 2 + Real.sqrt (4 - 3 * u ^ 2) - 2) / (u * (u + 1))) -
      4 * Real.rogersDilog ((1 - u) / (u + 1)) +
      Real.rogersDilog ((u ^ 2 - Real.sqrt (4 - 3 * u ^ 2) - 2) / (-u * (u + 1))) -
      3 * Real.rogersDilog ((u ^ 2 - Real.sqrt (4 - 3 * u ^ 2) - 2) / (u * (u + 1))) +
      (3 / 2 : ℝ) * Real.rogersDilog (((1 - u) / (u + 1)) ^ 2) = 5 * Real.pi ^ 2 / 12 := by
  obtain ⟨ht_mem, hU, hR⟩ := conicInvT_mem_Ioo_and_rightInv hu0 hu1
  set t := conicInvT u
  set r := Real.sqrt (4 - 3 * u ^ 2)
  have ht0 : t ≠ 0 := ht_mem.2.ne
  have ht1 : t < 1 := by linarith [ht_mem.2]
  have ht1_ne : t ≠ 1 := ht1.ne
  have ht3_ne : t ≠ 3 := by linarith [ht_mem.2]
  have hA : (u ^ 2 + r - 2) / (-u * (u + 1)) = argA t := by
    rw [show u ^ 2 + r - 2 = u ^ 2 - 2 + r by ring, ← hR, ← hU]
    exact conic_sub_argA ht0 ht1_ne ht3_ne
  have hmA : (u ^ 2 + r - 2) / (u * (u + 1)) = -argA t := by
    rw [← hA]; field_simp [hu0.ne', (by positivity : u + 1 ≠ 0)]
  have hB : (u ^ 2 - r - 2) / (-u * (u + 1)) = argB t := by
    rw [show u ^ 2 - r - 2 = u ^ 2 - 2 - r by ring, ← hR, ← hU]
    exact conic_sub_argB ht0 ht1_ne ht3_ne
  have hmB : (u ^ 2 - r - 2) / (u * (u + 1)) = -argB t := by
    rw [← hB]; field_simp [hu0.ne', (by positivity : u + 1 ≠ 0)]
  have hW : (1 - u) / (u + 1) = argW t := by
    rw [add_comm u 1, ← hU]; exact conic_sub_argW ht1_ne ht3_ne
  rw [hA, hmA, hW, hB, hmB]
  linarith [mainT_eq_five_pi_sq_div_twelve ht_mem, mainT_def t,
    rogersDilog_argF1_add_argF2 ht0 ht1, rogersDilog_add_neg_univ (argW t)]

/-- Reciprocal conjugation symmetry of the six-term arguments: for `0 < u < 2 / √3` with `u ≠ 1`,
`((u ^ 2 - √(4 - 3u ^ 2) - 2) / (u * (u + 1)))⁻¹ =`
`(u ^ 2 + √(4 - 3u ^ 2) - 2) / (u * (u - 1))`. -/
theorem six_term_arg_inv {u : ℝ} (hu0 : 0 < u) (hu1 : u < 2 / Real.sqrt 3) (hu_ne : u ≠ 1) :
    ((u ^ 2 - Real.sqrt (4 - 3 * u ^ 2) - 2) / (u * (u + 1)))⁻¹ =
      (u ^ 2 + Real.sqrt (4 - 3 * u ^ 2) - 2) / (u * (u - 1)) := by
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hu_sq : 3 * u ^ 2 < 4 := by
    have h1 : u * Real.sqrt 3 < 2 := (lt_div_iff₀ hrt3_pos).mp hu1
    calc 3 * u ^ 2 = (u * Real.sqrt 3) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
      _ < 4 := by nlinarith [mul_pos hu0 hrt3_pos]
  set r := Real.sqrt (4 - 3 * u ^ 2)
  have hr_sq : r ^ 2 = 4 - 3 * u ^ 2 := Real.sq_sqrt (by linarith)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hnum_neg : u ^ 2 - r - 2 < 0 := by nlinarith
  have hu1_pos : 0 < u + 1 := by linarith
  have hum1 : u - 1 ≠ 0 := sub_ne_zero.mpr hu_ne
  rw [inv_div, div_eq_div_iff hnum_neg.ne (mul_ne_zero hu0.ne' hum1)]
  linear_combination hr_sq

end Papers.arxiv_2608_23792
