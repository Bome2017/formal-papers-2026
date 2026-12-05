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

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2608_23792.MainIdentity

import Mathlib.Tactic

/-!
# Clean Specializations over $\mathbb{Q}(\sqrt{33})$ and $\mathbb{Q}(\sqrt{17})$

This module formalizes the two specialization mechanisms producing clean real Rogers dilogarithm
relations over real quadratic number fields from the main five-term identity, together with the
arithmetic proof that $\mathbb{Q}(\sqrt{17})$ is unreachable by rational parameter choices, in Lean
under standard Lean axioms:
* characterization of admissible parameters $u \in (0, 2 / \sqrt{3})$ for which the rational
  argument $w = (1 - u) / (1 + u)$ lands in $\{0, 1/2, 1\}$, isolating $u = 1 / 3$ ($w = 1 / 2$)
  as the unique non-degenerate clean rational choice, and deriving the four-term identity over
  $\mathbb{Q}(\sqrt{33})$ whose arguments all lie in $(0, 1)$ and are irrational;
* the vanishing-numerator duplication lemma for conjugate pairs
  $f_\pm(u) = (N(u) \pm \sqrt{d(u)}) / D(u)$ at roots $N(u_0) = 0$, showing
  $f_-(u_0) = -f_+(u_0)$,
  $L_{\mathbb{R}}(f_+) + L_{\mathbb{R}}(f_-) = \frac{1}{2} L_{\mathbb{R}}(f_+^2)$, and
  $f_+^2 = d(u_0) / D(u_0)^2 \in \mathbb{Q}(u_0)$ even when $\sqrt{d(u_0)} \notin \mathbb{Q}(u_0)$;
* the seven-term dilogarithm identity over $u \in (0, 2 / \sqrt{3})$ in which both radical-bearing
  conjugate pairs share the numerator $2u^2 + u - 2$;
* specialization at the positive root $u_0 = (\sqrt{17} - 1) / 4$, proof that the quartic radical
  $\sqrt{4 - 3u_0^2}$ does not lie in $\mathbb{Q}(u_0) = \mathbb{Q}(\sqrt{17})$, the five-term
  reduction over $\mathbb{Q}(\sqrt{17})$, and both two-base four-term identities in
  $a = (\sqrt{17} - 3) / 4$ and $b = \sqrt{17} - 4$, together with interval membership in $(0, 1)$,
  irrationality, and the non-ladder multiplicative relation $b = a(5 - \sqrt{17}) / 2$ ($b \ne a^n$
  for all $n \in \mathbb{Z}$);
* modulo-$3$ descent on $4q^2 - 3p^2 = 17s^2$, proving that no rational $u, s \in \mathbb{Q}$
  satisfy $4 - 3u^2 = 17s^2$ and hence no rational parameter $u$ reaches $\mathbb{Q}(\sqrt{17})$.

## Main declarations

* `Papers.arxiv_2608_23792.one_sub_div_one_add_mem_clean_iff`,
  `Papers.arxiv_2608_23792.one_sub_div_one_add_eq_one_half_iff`,
  `Papers.arxiv_2608_23792.qSqrt33_four_term_identity`,
  `Papers.arxiv_2608_23792.qSqrt33_args_mem_Ioo`,
  `Papers.arxiv_2608_23792.qSqrt33_args_irrational`
* `Papers.arxiv_2608_23792.vanishing_numerator_conjugate_pair`,
  `Papers.arxiv_2608_23792.vanishing_numerator_sq_mem_adjoin`,
  `Papers.arxiv_2608_23792.seven_term_identity`
* `Papers.arxiv_2608_23792.q17ParamU0`, `Papers.arxiv_2608_23792.q17BaseA`,
  `Papers.arxiv_2608_23792.q17BaseB`, `Papers.arxiv_2608_23792.qSqrt17_five_term_reduction`,
  `Papers.arxiv_2608_23792.qSqrt17_identity_a`, `Papers.arxiv_2608_23792.qSqrt17_identity_b`,
  `Papers.arxiv_2608_23792.q17Base_args_mem_Ioo`,
  `Papers.arxiv_2608_23792.q17Base_args_irrational`,
  `Papers.arxiv_2608_23792.q17BaseB_eq_mul_and_ne_zpow`,
  `Papers.arxiv_2608_23792.sqrt_discriminant_q17ParamU0_not_mem_adjoin`
* `Papers.arxiv_2608_23792.four_mul_sq_sub_three_mul_sq_eq_seventeen_mul_sq`,
  `Papers.arxiv_2608_23792.forall_rat_four_sub_three_sq_ne_seventeen_mul_sq`,
  `Papers.arxiv_2608_23792.not_exists_rat_four_sub_three_sq_eq_seventeen_mul_sq`,
  `Papers.arxiv_2608_23792.forall_rat_sqrt_discriminant_ne_rat_add_mul_sqrt17`

## Source correspondence

Corresponds to Section 6 of `main.tex`
(`arXiv:2608.23792`, lines 704--819):
* Subsection 6.1, rational-$u$ criterion (lines 714--720):
  `rat_one_sub_div_one_add`, `one_sub_div_one_add_mem_clean_iff`,
  `one_sub_div_one_add_eq_one_half_iff`, `one_third_mem_Ioo_and_sqrt`
* Corollary , `\eqref{eq:q33}` (lines 721--733):
  `qSqrt33_four_term_identity`, `qSqrt33_args_mem_Ioo`, `qSqrt33_args_irrational`
* Lemma  (lines 742--750):
  `vanishing_numerator_conjugate_pair`, `vanishing_numerator_sq_mem_adjoin`,
  `vanishing_numerator_sq_mem_range_ratCast`
* Proposition , `\eqref{eq:seven}` (lines 758--769):
  `seven_term_identity`
* Specialization at $u_0 = (\sqrt{17} - 1) / 4$ and `\eqref{eq:17red}` (lines 771--786):
  `q17ParamU0`, `q17BaseA`, `q17BaseB`, `q17ParamU0_mem_Ioo`, `q17ParamU0_quadratic`,
  `pos_quadratic_root_iff_eq_q17ParamU0`, `q17ParamU0_specialization_relations`,
  `mem_adjoin_q17ParamU0_iff`, `sqrt_discriminant_q17ParamU0_not_mem_adjoin`,
  `qSqrt17_five_term_reduction`
* Corollary , `\eqref{eq:q17a}`, `\eqref{eq:q17b}`, and two-base remarks
  (lines 788--800): `qSqrt17_identity_a`, `qSqrt17_identity_b`, `q17Base_args_mem_Ioo`,
  `q17Base_args_irrational`, `q17BaseB_eq_mul_and_ne_zpow`
* Modulo-$3$ unreachability of $\mathbb{Q}(\sqrt{17})$ for rational $u$ (lines 802--807):
  `dvd_three_of_four_mul_sq_sub_three_mul_sq_eq_seventeen_mul_sq`,
  `not_four_mul_sq_sub_three_mul_sq_eq_seventeen_mul_sq_of_isCoprime`,
  `four_mul_sq_sub_three_mul_sq_eq_seventeen_mul_sq`,
  `forall_rat_four_sub_three_sq_ne_seventeen_mul_sq`,
  `not_exists_rat_four_sub_three_sq_eq_seventeen_mul_sq`,
  `forall_rat_sqrt_discriminant_ne_rat_add_mul_sqrt17`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_23792

open Set

/-! ### 1. Anharmonic Involution and the Identity over $\mathbb{Q}(\sqrt{33})$ -/

private lemma irrational_rat_add_mul {s : ℝ} (hs : Irrational s) (p q : ℚ) (hq : q ≠ 0) :
    Irrational ((p : ℝ) + (q : ℝ) * s) := by
  rintro ⟨r, hr⟩
  apply hs
  refine ⟨(r - p) / q, ?_⟩
  have hqR : (q : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq
  push_cast
  rw [div_eq_iff hqR]
  linarith

/-- If $u = q \in \mathbb{Q}$ is rational, then $w = (1 - u) / (1 + u)$ is the rational number
$(1 - q) / (1 + q)$. -/
theorem rat_one_sub_div_one_add (q : ℚ) :
    (1 - (q : ℝ)) / (1 + (q : ℝ)) = (((1 - q) / (1 + q) : ℚ) : ℝ) := by
  push_cast; rfl

/-- For an admissible parameter $u \in (0, 2 / \sqrt{3})$, the argument $w = (1 - u) / (1 + u)$
belongs to $\{0, 1/2, 1\}$ if and only if $u = 1$ (where $w = 0$) or $u = 1 / 3$
(where $w = 1 / 2$). -/
theorem one_sub_div_one_add_mem_clean_iff {u : ℝ} (hu : u ∈ Ioo 0 (2 / Real.sqrt 3)) :
    (1 - u) / (1 + u) ∈ ({0, 1 / 2, 1} : Set ℝ) ↔ u = 1 ∨ u = 1 / 3 := by
  have hu0 : 0 < u := hu.1
  have hu1_ne : 1 + u ≠ 0 := by linarith
  simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro (h0 | hhalf | h1)
    · left; rw [div_eq_zero_iff] at h0
      rcases h0 with h0 | h0 <;> linarith
    · right; rw [div_eq_iff hu1_ne] at hhalf; linarith
    · exfalso; rw [div_eq_iff hu1_ne] at h1; linarith
  · rintro (rfl | rfl)
    · left; norm_num
    · right; left; norm_num

/-- Among all $u \in \mathbb{R}$ with $1 + u \ne 0$, $(1 - u) / (1 + u) = 1 / 2$ holds if and only
if $u = 1 / 3$. -/
theorem one_sub_div_one_add_eq_one_half_iff {u : ℝ} (hu : 1 + u ≠ 0) :
    (1 - u) / (1 + u) = 1 / 2 ↔ u = 1 / 3 := by
  rw [div_eq_iff hu]
  constructor <;> intro h <;> linarith

/-- The parameter $u = 1 / 3$ lies in the admissible interval $(0, 2 / \sqrt{3})$, satisfies
$(1 - u) / (1 + u) = 1 / 2$, and yields $\sqrt{4 - 3u^2} = \sqrt{33} / 3$. -/
theorem one_third_mem_Ioo_and_sqrt :
    (1 / 3 : ℝ) ∈ Ioo 0 (2 / Real.sqrt 3) ∧
      Real.sqrt (4 - 3 * (1 / 3 : ℝ) ^ 2) = Real.sqrt 33 / 3 ∧
      (1 - (1 / 3 : ℝ)) / (1 + 1 / 3) = 1 / 2 := by
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hrt3_lt2 : Real.sqrt 3 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨⟨by norm_num, (lt_div_iff₀ hrt3_pos).mpr (by linarith)⟩, ?_, by norm_num⟩
  have hsq : 4 - 3 * (1 / 3 : ℝ) ^ 2 = (Real.sqrt 33 / 3) ^ 2 := by
    conv_rhs => rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- All four arguments appearing in the $\mathbb{Q}(\sqrt{33})$ specialization lie strictly in
$(0, 1)$. -/
theorem qSqrt33_args_mem_Ioo :
    (19 - 3 * Real.sqrt 33) / 2 ∈ Ioo 0 1 ∧
      (19 - 3 * Real.sqrt 33) / 32 ∈ Ioo 0 1 ∧
      (7 - Real.sqrt 33) / 8 ∈ Ioo 0 1 ∧
      (7 - Real.sqrt 33) / 2 ∈ Ioo 0 1 := by
  have h33_gt5 : 5 < Real.sqrt 33 := by
    rw [show (5 : ℝ) = Real.sqrt 25 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h33_lt : 3 * Real.sqrt 33 < 19 := by
    have h1 : 3 * Real.sqrt 33 = Real.sqrt 297 := by
      rw [show (297 : ℝ) = 3 ^ 2 * 33 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [h1, show (19 : ℝ) = Real.sqrt 361 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h33_gt17 : 17 < 3 * Real.sqrt 33 := by
    have h1 : 3 * Real.sqrt 33 = Real.sqrt 297 := by
      rw [show (297 : ℝ) = 3 ^ 2 * 33 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [h1, show (17 : ℝ) = Real.sqrt 289 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- All four arguments appearing in the $\mathbb{Q}(\sqrt{33})$ specialization are irrational. -/
theorem qSqrt33_args_irrational :
    Irrational ((19 - 3 * Real.sqrt 33) / 2) ∧
      Irrational ((19 - 3 * Real.sqrt 33) / 32) ∧
      Irrational ((7 - Real.sqrt 33) / 8) ∧
      Irrational ((7 - Real.sqrt 33) / 2) := by
  have hirr33 : Irrational (Real.sqrt 33) := by
    have hnot : ¬ IsSquare (33 : ℕ) := by
      rintro ⟨k, hk⟩
      by_cases hk5 : k ≤ 5
      · nlinarith
      · push Not at hk5; nlinarith
    simpa using irrational_sqrt_natCast_iff.mpr hnot
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [show (19 - 3 * Real.sqrt 33) / 2 =
      ((19 / 2 : ℚ) : ℝ) + ((-3 / 2 : ℚ) : ℝ) * Real.sqrt 33 by push_cast; ring] using
      irrational_rat_add_mul hirr33 (19 / 2) (-3 / 2) (by norm_num)
  · simpa [show (19 - 3 * Real.sqrt 33) / 32 =
      ((19 / 32 : ℚ) : ℝ) + ((-3 / 32 : ℚ) : ℝ) * Real.sqrt 33 by push_cast; ring] using
      irrational_rat_add_mul hirr33 (19 / 32) (-3 / 32) (by norm_num)
  · simpa [show (7 - Real.sqrt 33) / 8 =
      ((7 / 8 : ℚ) : ℝ) + ((-1 / 8 : ℚ) : ℝ) * Real.sqrt 33 by push_cast; ring] using
      irrational_rat_add_mul hirr33 (7 / 8) (-1 / 8) (by norm_num)
  · simpa [show (7 - Real.sqrt 33) / 2 =
      ((7 / 2 : ℚ) : ℝ) + ((-1 / 2 : ℚ) : ℝ) * Real.sqrt 33 by push_cast; ring] using
      irrational_rat_add_mul hirr33 (7 / 2) (-1 / 2) (by norm_num)

/-- Four-term real Rogers dilogarithm identity over $\mathbb{Q}(\sqrt{33})$ obtained by setting
$u = 1 / 3$ in the main five-term identity, absorbing $L_{\mathbb{R}}(1 / 2) = \pi^2 / 12$, and
bringing all four irrational arguments into $(0, 1)$:
$-L_{\mathbb{R}}\!\left(\frac{19 - 3\sqrt{33}}{2}\right) +
L_{\mathbb{R}}\!\left(\frac{19 - 3\sqrt{33}}{32}\right) +
3 L_{\mathbb{R}}\!\left(\frac{7 - \sqrt{33}}{8}\right) -
3 L_{\mathbb{R}}\!\left(\frac{7 - \sqrt{33}}{2}\right) = -\frac{\pi^2}{3}$. -/
theorem qSqrt33_four_term_identity :
    -Real.rogersDilog ((19 - 3 * Real.sqrt 33) / 2) +
      Real.rogersDilog ((19 - 3 * Real.sqrt 33) / 32) +
      3 * Real.rogersDilog ((7 - Real.sqrt 33) / 8) -
      3 * Real.rogersDilog ((7 - Real.sqrt 33) / 2) = -(Real.pi ^ 2 / 3) := by
  obtain ⟨hmem, hsqrt, hw⟩ := one_third_mem_Ioo_and_sqrt
  obtain ⟨_, _, hc_mem, _⟩ := qSqrt33_args_mem_Ioo
  have hmain := main_identity hmem.1 hmem.2
  rw [hsqrt, hw, Real.rogersDilog_one_half] at hmain
  set s := Real.sqrt 33
  have hs_sq : s ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have h17_lt : 17 < 3 * s := by nlinarith
  have hf1 : (1 / 3 - 2 + s / 3) / (2 * (1 / 3)) = 1 - (7 - s) / 2 := by ring
  have hf2 : (1 / 3 - 2 - s / 3) / (2 * (1 / 3)) = (-5 - s) / 2 := by ring
  have hA : ((1 / 3) ^ 2 - 2 + s / 3) / (-(1 / 3) * (1 / 3 + 1)) = (17 - 3 * s) / 4 := by ring
  have hB : ((1 / 3) ^ 2 - 2 - s / 3) / (-(1 / 3) * (1 / 3 + 1)) = (17 + 3 * s) / 4 := by ring
  rw [hf1, hf2, hA, hB] at hmain
  have hLR_f1 :
      Real.rogersDilog (1 - (7 - s) / 2) = Real.pi ^ 2 / 6 - Real.rogersDilog ((7 - s) / 2) := by
    linarith [rogersDilog_add_one_sub_univ ((7 - s) / 2)]
  have hinv_c : ((7 - s) / 8)⁻¹ = 1 - (-5 - s) / 2 :=
    inv_eq_of_mul_eq_one_right (by linear_combination -hs_sq / 16)
  have hLR_f2 :
      Real.rogersDilog ((-5 - s) / 2) = Real.rogersDilog ((7 - s) / 8) - Real.pi ^ 2 / 6 := by
    have hpos := rogersDilog_add_inv_of_pos hc_mem.1
    rw [hinv_c] at hpos
    linarith [rogersDilog_add_one_sub_univ ((-5 - s) / 2)]
  have hA_lt1 : (17 - 3 * s) / 4 < 1 := by linarith
  have hA_orb : ((17 - 3 * s) / 4) / ((17 - 3 * s) / 4 - 1) = (19 - 3 * s) / 32 := by
    have hden : (17 - 3 * s) / 4 - 1 ≠ 0 := by linarith
    rw [div_eq_iff hden]
    linear_combination -(9 / 128 : ℝ) * hs_sq
  have hLR_A : Real.rogersDilog ((17 - 3 * s) / 4) = -Real.rogersDilog ((19 - 3 * s) / 32) := by
    linarith [Real.rogersDilog_div_sub_one hA_lt1, congrArg Real.rogersDilog hA_orb]
  have hB_pos : 0 < (17 + 3 * s) / 4 := by positivity
  have hB_inv : ((17 + 3 * s) / 4)⁻¹ = (-17 + 3 * s) / 2 := by
    refine inv_eq_of_mul_eq_one_right ?_
    linear_combination (9 / 8 : ℝ) * hs_sq
  have hLR_B : Real.rogersDilog ((17 + 3 * s) / 4) =
      Real.pi ^ 2 / 6 + Real.rogersDilog ((19 - 3 * s) / 2) := by
    have hpos := rogersDilog_add_inv_of_pos hB_pos
    rw [hB_inv] at hpos
    have href := rogersDilog_add_one_sub_univ ((-17 + 3 * s) / 2)
    rw [show 1 - (-17 + 3 * s) / 2 = (19 - 3 * s) / 2 by ring] at href
    linarith
  linarith

/-! ### 2. Vanishing-Numerator Conjugate Pairs and the Seven-Term Identity -/

/-- Vanishing-numerator duplication lemma: if $f_\pm(u) = (N(u) \pm \sqrt{d(u)}) / D(u)$ and
$N(u_0) = 0$ with $d(u_0) \ge 0$, then at $u_0$ one has $f_-(u_0) = -f_+(u_0)$,
$L_{\mathbb{R}}(f_+(u_0)) + L_{\mathbb{R}}(f_-(u_0)) = \frac{1}{2} L_{\mathbb{R}}(f_+(u_0)^2)$,
and $f_+(u_0)^2 = d(u_0) / D(u_0)^2$. -/
theorem vanishing_numerator_conjugate_pair {N d D : ℝ → ℝ} {u₀ : ℝ}
    (hN : N u₀ = 0) (hd : 0 ≤ d u₀) :
    (N u₀ - Real.sqrt (d u₀)) / D u₀ = -((N u₀ + Real.sqrt (d u₀)) / D u₀) ∧
      Real.rogersDilog ((N u₀ + Real.sqrt (d u₀)) / D u₀) +
        Real.rogersDilog ((N u₀ - Real.sqrt (d u₀)) / D u₀) =
        (1 / 2 : ℝ) * Real.rogersDilog (((N u₀ + Real.sqrt (d u₀)) / D u₀) ^ 2) ∧
      ((N u₀ + Real.sqrt (d u₀)) / D u₀) ^ 2 = d u₀ / (D u₀) ^ 2 := by
  have hneg : (N u₀ - Real.sqrt (d u₀)) / D u₀ = -((N u₀ + Real.sqrt (d u₀)) / D u₀) := by
    rw [hN]; ring
  refine ⟨hneg, ?_, ?_⟩
  · rw [hneg]; exact rogersDilog_add_neg_univ _
  · rw [hN, zero_add, div_pow, Real.sq_sqrt hd]

/-- Field-membership corollary of the vanishing-numerator duplication lemma: when $N(u_0) = 0$,
$d(u_0) \ge 0$, and $d(u_0), D(u_0) \in \mathbb{Q}(u_0)$, the duplicated argument
$f_+(u_0)^2 = ((N(u_0) + \sqrt{d(u_0)}) / D(u_0))^2$ belongs to the intermediate field
$\mathbb{Q}(u_0)$ inside $\mathbb{R}$ even when $\sqrt{d(u_0)}$ does not. -/
theorem vanishing_numerator_sq_mem_adjoin {N d D : ℝ → ℝ} {u₀ : ℝ}
    (hN : N u₀ = 0) (hd : 0 ≤ d u₀)
    (hd_mem : d u₀ ∈ IntermediateField.adjoin ℚ ({u₀} : Set ℝ))
    (hD_mem : D u₀ ∈ IntermediateField.adjoin ℚ ({u₀} : Set ℝ)) :
    ((N u₀ + Real.sqrt (d u₀)) / D u₀) ^ 2 ∈ IntermediateField.adjoin ℚ ({u₀} : Set ℝ) := by
  rw [(vanishing_numerator_conjugate_pair hN hd).2.2]
  exact div_mem hd_mem (pow_mem hD_mem 2)

/-- Rationality specialization of the vanishing-numerator duplication lemma: when $N(u_0) = 0$,
$d(u_0) \ge 0$, and $d(u_0), D(u_0)$ are rational, $f_+(u_0)^2$ is rational. -/
theorem vanishing_numerator_sq_mem_range_ratCast {N d D : ℝ → ℝ} {u₀ : ℝ}
    (hN : N u₀ = 0) (hd : 0 ≤ d u₀)
    (hd_rat : d u₀ ∈ Set.range ((↑) : ℚ → ℝ))
    (hD_rat : D u₀ ∈ Set.range ((↑) : ℚ → ℝ)) :
    ((N u₀ + Real.sqrt (d u₀)) / D u₀) ^ 2 ∈ Set.range ((↑) : ℚ → ℝ) := by
  rcases hd_rat with ⟨qd, hqd⟩
  rcases hD_rat with ⟨qD, hqD⟩
  rw [(vanishing_numerator_conjugate_pair hN hd).2.2, ← hqd, ← hqD]
  exact ⟨qd / qD ^ 2, by push_cast; rfl⟩

/-- Seven-term dilogarithm identity with shared conjugate-pair numerator $2u^2 + u - 2$: for every
$0 < u < 2 / \sqrt{3}$ and $r = \sqrt{4 - 3u^2}$,
$-3 L_{\mathbb{R}}(u) - 3 L_{\mathbb{R}}(u^2 - 1) - L_{\mathbb{R}}\!\left(\frac{1 - u}{1 + u}\right)
- L_{\mathbb{R}}\!\left(\frac{2u^2 + u - 2 + r}{u(u + 1)}\right)
- L_{\mathbb{R}}\!\left(\frac{2u^2 + u - 2 - r}{u(u + 1)}\right)
- 3 L_{\mathbb{R}}\!\left(\frac{2u^2 + u - 2 + r}{2u^2 - 4}\right)
- 3 L_{\mathbb{R}}\!\left(\frac{2u^2 + u - 2 - r}{2u^2 - 4}\right) = -\frac{5\pi^2}{12}$. -/
theorem seven_term_identity {u : ℝ} (hu0 : 0 < u) (hu1 : u < 2 / Real.sqrt 3) :
    -3 * Real.rogersDilog u - 3 * Real.rogersDilog (u ^ 2 - 1) -
      Real.rogersDilog ((1 - u) / (1 + u)) -
      Real.rogersDilog ((2 * u ^ 2 + u - 2 + Real.sqrt (4 - 3 * u ^ 2)) / (u * (u + 1))) -
      Real.rogersDilog ((2 * u ^ 2 + u - 2 - Real.sqrt (4 - 3 * u ^ 2)) / (u * (u + 1))) -
      3 * Real.rogersDilog ((2 * u ^ 2 + u - 2 + Real.sqrt (4 - 3 * u ^ 2)) / (2 * u ^ 2 - 4)) -
      3 * Real.rogersDilog ((2 * u ^ 2 + u - 2 - Real.sqrt (4 - 3 * u ^ 2)) / (2 * u ^ 2 - 4)) =
      -(5 * Real.pi ^ 2 / 12) := by
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hu_sq : 3 * u ^ 2 < 4 := by
    have h1 : u * Real.sqrt 3 < 2 := (lt_div_iff₀ hrt3_pos).mp hu1
    calc 3 * u ^ 2 = (u * Real.sqrt 3) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
      _ < 4 := by nlinarith [mul_pos hu0 hrt3_pos]
  set r := Real.sqrt (4 - 3 * u ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr_sq : r ^ 2 = 4 - 3 * u ^ 2 := Real.sq_sqrt (by linarith)
  have hu_ne : u ≠ 0 := hu0.ne'
  have hu1_pos : 0 < u + 1 := by linarith
  have hden6 : 2 * u ^ 2 - 4 ≠ 0 := by linarith
  have hmain := main_identity hu0 hu1
  -- (i) Reflection on the third and fourth terms of `main_identity`.
  have hrefA : 1 - (u ^ 2 - 2 + r) / (-u * (u + 1)) = (2 * u ^ 2 + u - 2 + r) / (u * (u + 1)) := by
    field_simp [hu_ne, hu1_pos.ne']; ring
  have hrefB : 1 - (u ^ 2 - 2 - r) / (-u * (u + 1)) = (2 * u ^ 2 + u - 2 - r) / (u * (u + 1)) := by
    field_simp [hu_ne, hu1_pos.ne']; ring
  have hA_sum := rogersDilog_add_one_sub_univ ((u ^ 2 - 2 + r) / (-u * (u + 1)))
  have hB_sum := rogersDilog_add_one_sub_univ ((u ^ 2 - 2 - r) / (-u * (u + 1)))
  rw [hrefA] at hA_sum
  rw [hrefB] at hB_sum
  -- (ii) Five-term relation on `x = (-u - r) / 2` and `y = (-u + r) / 2`.
  set x := (-u - r) / 2
  set y := (-u + r) / 2
  have hxy : x * y = u ^ 2 - 1 := by
    dsimp only [x, y]; linear_combination -hr_sq / 4
  have h1xy_pos : 0 < 1 - x * y := by rw [hxy]; linarith
  have hxy_lt1 : x * y < 1 := by linarith
  have hft_xy : rogersFiveTerm x y = 0 := by
    rw [rogersFiveTerm_eq h1xy_pos.ne', ite_eq_right_iff]
    rintro ⟨_, _, hgt⟩; linarith
  have hu4_xy : x * (1 - y) / (1 - x * y) = (2 * u ^ 2 + u - 2 + r) / (2 * u ^ 2 - 4) := by
    rw [hxy, div_eq_div_iff (by linarith : 1 - (u ^ 2 - 1) ≠ 0) hden6]
    dsimp only [x, y]; linear_combination ((2 * u ^ 2 - 4) / 4) * hr_sq
  have hu5_xy : y * (1 - x) / (1 - x * y) = (2 * u ^ 2 + u - 2 - r) / (2 * u ^ 2 - 4) := by
    rw [hxy, div_eq_div_iff (by linarith : 1 - (u ^ 2 - 1) ≠ 0) hden6]
    dsimp only [x, y]; linear_combination ((2 * u ^ 2 - 4) / 4) * hr_sq
  rw [rogersFiveTerm_def, hu4_xy, hu5_xy, hxy] at hft_xy
  -- (iii) Five-term relation connecting `u`, `f₁`, `f₂`, `x`, and `y`.
  have hbridge : Real.rogersDilog u - Real.rogersDilog ((u - 2 + r) / (2 * u)) -
      Real.rogersDilog ((u - 2 - r) / (2 * u)) + Real.rogersDilog x + Real.rogersDilog y =
      Real.pi ^ 2 / 6 := by
    by_cases hu_one : u = 1
    · have hr1 : r = 1 := by dsimp only [r]; rw [hu_one]; norm_num
      have hx1 : x = -1 := by dsimp only [x]; rw [hu_one, hr1]; norm_num
      have hy1 : y = 0 := by dsimp only [y]; rw [hu_one, hr1]; norm_num
      rw [hx1, hy1, hu_one, hr1]
      norm_num [Real.rogersDilog_one, Real.rogersDilog_zero]
    · set f₁ := (u - 2 + r) / (2 * u)
      set f₂ := (u - 2 - r) / (2 * u)
      have hy_ne : y ≠ 0 := by
        intro hy0
        have hr_eq : r = u := by dsimp only [y] at hy0; linarith
        have hr_u2 : r ^ 2 = u ^ 2 := by rw [hr_eq]
        have hu2 : 4 * (1 - u) * (1 + u) = 0 := by
          linear_combination -hr_sq + hr_u2
        rcases mul_eq_zero.mp hu2 with hleft | hright
        · rcases mul_eq_zero.mp hleft with h4 | h1mu
          · norm_num at h4
          · exact hu_one (by linarith)
        · linarith
      have hu_prod : u * (1 - f₁) = 1 - y := by
        dsimp only [f₁, y]; field_simp [hu_ne]; ring
      have h1prod : 1 - u * (1 - f₁) = y := by linarith
      have hft_u : rogersFiveTerm u (1 - f₁) = 0 := by
        rw [rogersFiveTerm_eq (by rw [h1prod]; exact hy_ne), ite_eq_right_iff]
        rintro ⟨hneg, _, _⟩; linarith
      have h1f2_pos : 0 < 1 - f₂ := by
        rw [show 1 - f₂ = (u + 2 + r) / (2 * u) by dsimp only [f₂]; field_simp [hu_ne]; ring]
        positivity
      have hu4_u : u * (1 - (1 - f₁)) / (1 - u * (1 - f₁)) = (1 - f₂)⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        rw [h1prod, div_mul_eq_mul_div, div_eq_iff hy_ne]
        dsimp only [f₁, f₂, y]
        field_simp [hu_ne]
        linear_combination hr_sq
      have hx_lt1 : x < 1 := by dsimp only [x]; linarith
      have hu5_u : (1 - f₁) * (1 - u) / (1 - u * (1 - f₁)) = x / (x - 1) := by
        rw [h1prod, div_eq_div_iff hy_ne (sub_ne_zero.mpr hx_lt1.ne)]
        dsimp only [f₁, x, y]
        field_simp [hu_ne]
        linear_combination hr_sq
      rw [rogersFiveTerm_def, hu4_u, hu5_u, hu_prod, Real.rogersDilog_div_sub_one hx_lt1] at hft_u
      linarith [rogersDilog_add_one_sub_univ f₁, rogersDilog_add_one_sub_univ y,
        rogersDilog_add_inv_of_pos h1f2_pos, rogersDilog_add_one_sub_univ f₂]
  linarith

/-! ### 3. Vanishing-Numerator Specialization over $\mathbb{Q}(\sqrt{17})$ -/

/-- The positive root $u_0 = (\sqrt{17} - 1) / 4$ of the shared numerator $2u^2 + u - 2$. -/
noncomputable def q17ParamU0 : ℝ := (Real.sqrt 17 - 1) / 4

/-- First base element $a = (\sqrt{17} - 3) / 4$ of the $\mathbb{Q}(\sqrt{17})$ identities. -/
noncomputable def q17BaseA : ℝ := (Real.sqrt 17 - 3) / 4

/-- Second base element $b = \sqrt{17} - 4$ of the $\mathbb{Q}(\sqrt{17})$ identities. -/
noncomputable def q17BaseB : ℝ := Real.sqrt 17 - 4

/-- Definitional unfolding of `q17ParamU0`. -/
theorem q17ParamU0_def : q17ParamU0 = (Real.sqrt 17 - 1) / 4 := by rfl

/-- Definitional unfolding of `q17BaseA`. -/
theorem q17BaseA_def : q17BaseA = (Real.sqrt 17 - 3) / 4 := by rfl

/-- Definitional unfolding of `q17BaseB`. -/
theorem q17BaseB_def : q17BaseB = Real.sqrt 17 - 4 := by rfl

private lemma sqrt17_bounds : 41 / 10 < Real.sqrt 17 ∧ Real.sqrt 17 < 33 / 8 := by
  constructor
  · rw [show (41 / 10 : ℝ) = Real.sqrt (1681 / 100) by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show (33 / 8 : ℝ) = Real.sqrt (1089 / 64) by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma irrational_sqrt17 : Irrational (Real.sqrt 17) := by
  have hnot : ¬ IsSquare (17 : ℕ) := by
    rintro ⟨k, hk⟩
    by_cases hk4 : k ≤ 4
    · nlinarith
    · push Not at hk4; nlinarith
  simpa using irrational_sqrt_natCast_iff.mpr hnot

/-- The specialization parameter `q17ParamU0` lies in the admissible interval `(0, 2 / √3)`. -/
theorem q17ParamU0_mem_Ioo : q17ParamU0 ∈ Ioo 0 (2 / Real.sqrt 3) := by
  obtain ⟨hlo, hhi⟩ := sqrt17_bounds
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hrt3_lt : Real.sqrt 3 < 7 / 4 := by
    rw [show (7 / 4 : ℝ) = Real.sqrt (49 / 16) by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [q17ParamU0_def]
  refine ⟨by linarith, (lt_div_iff₀ hrt3_pos).mpr ?_⟩
  nlinarith

/-- The parameter `q17ParamU0` satisfies $2 u_0^2 + u_0 - 2 = 0$. -/
theorem q17ParamU0_quadratic : 2 * q17ParamU0 ^ 2 + q17ParamU0 - 2 = 0 := by
  rw [q17ParamU0_def]
  linear_combination (1 / 8 : ℝ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17)

/-- Among positive real numbers, `q17ParamU0` is the unique root of $2u^2 + u - 2 = 0$. -/
theorem pos_quadratic_root_iff_eq_q17ParamU0 {u : ℝ} (hu : 0 < u) :
    2 * u ^ 2 + u - 2 = 0 ↔ u = q17ParamU0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ q17ParamU0_quadratic⟩
  have hdiff : (u - q17ParamU0) * (2 * u + 2 * q17ParamU0 + 1) = 0 := by
    linear_combination h - q17ParamU0_quadratic
  have hpos : 0 < 2 * u + 2 * q17ParamU0 + 1 := by linarith [q17ParamU0_mem_Ioo.1]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hpos.ne')

/-- Algebraic specialization identities at $u_0 = (\sqrt{17} - 1) / 4$:
$u_0^2 - 1 = -u_0 / 2$, $(1 - u_0) / (1 + u_0) = b$, and the squares of the two conjugate pairs
equal $4a = \sqrt{17} - 3$ and $a = (\sqrt{17} - 3) / 4$. -/
theorem q17ParamU0_specialization_relations :
    q17ParamU0 ^ 2 - 1 = -q17ParamU0 / 2 ∧
      (1 - q17ParamU0) / (1 + q17ParamU0) = q17BaseB ∧
      (4 - 3 * q17ParamU0 ^ 2) / (q17ParamU0 * (q17ParamU0 + 1)) ^ 2 = 4 * q17BaseA ∧
      (4 - 3 * q17ParamU0 ^ 2) / (2 * q17ParamU0 ^ 2 - 4) ^ 2 = q17BaseA := by
  have h17 : (Real.sqrt 17) ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hu0_pos : 0 < q17ParamU0 := q17ParamU0_mem_Ioo.1
  have h1pu0 : 1 + q17ParamU0 ≠ 0 := by linarith
  have hden1 : (q17ParamU0 * (q17ParamU0 + 1)) ^ 2 ≠ 0 := pow_ne_zero 2 (by positivity)
  have hden2 : (2 * q17ParamU0 ^ 2 - 4) ^ 2 ≠ 0 := by
    apply pow_ne_zero 2
    linarith [q17ParamU0_quadratic]
  have ha_eq : q17BaseA = q17ParamU0 - 1 / 2 := by
    rw [q17BaseA_def, q17ParamU0_def]; ring
  refine ⟨by linarith [q17ParamU0_quadratic], ?_, ?_, ?_⟩
  · rw [div_eq_iff h1pu0, q17ParamU0_def, q17BaseB_def]
    linear_combination -(1 / 4 : ℝ) * h17
  · rw [div_eq_iff hden1, ha_eq]
    linear_combination
      -(2 * q17ParamU0 ^ 3 + 2 * q17ParamU0 ^ 2 + q17ParamU0 + 2) * q17ParamU0_quadratic
  · rw [div_eq_iff hden2, ha_eq]
    linear_combination
      -(2 * q17ParamU0 ^ 3 - 2 * q17ParamU0 ^ 2 - 5 * q17ParamU0 + 6) * q17ParamU0_quadratic

/-- Explicit characterization of the intermediate field $\mathbb{Q}(u_0)$ inside $\mathbb{R}$: an
element $x \in \mathbb{R}$ belongs to $\mathbb{Q}(u_0)$ if and only if $x = p + q\sqrt{17}$ for some
$p, q \in \mathbb{Q}$. -/
theorem mem_adjoin_q17ParamU0_iff (x : ℝ) :
    x ∈ IntermediateField.adjoin ℚ ({q17ParamU0} : Set ℝ) ↔
      ∃ p q : ℚ, x = (p : ℝ) + (q : ℝ) * Real.sqrt 17 := by
  have h17 : (Real.sqrt 17) ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  constructor
  · intro hx
    let K : IntermediateField ℚ ℝ :=
      { carrier := { z : ℝ | ∃ p q : ℚ, z = (p : ℝ) + (q : ℝ) * Real.sqrt 17 }
        add_mem' := by
          rintro _ _ ⟨p₁, q₁, rfl⟩ ⟨p₂, q₂, rfl⟩
          exact ⟨p₁ + p₂, q₁ + q₂, by push_cast; ring⟩
        zero_mem' := ⟨0, 0, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨p₁, q₁, rfl⟩ ⟨p₂, q₂, rfl⟩
          refine ⟨p₁ * p₂ + 17 * q₁ * q₂, p₁ * q₂ + q₁ * p₂, ?_⟩
          push_cast; linear_combination (q₁ : ℝ) * (q₂ : ℝ) * h17
        one_mem' := ⟨1, 0, by simp⟩
        algebraMap_mem' := fun r ↦ ⟨r, 0, by simp⟩
        inv_mem' := by
          rintro _ ⟨p, q, rfl⟩
          by_cases hq : q = 0
          · subst hq; simp only [Rat.cast_zero, zero_mul, add_zero]
            exact ⟨p⁻¹, 0, by push_cast; ring⟩
          · have hnorm_rat : p ^ 2 - 17 * q ^ 2 ≠ 0 := by
              intro h0
              apply irrational_sqrt17
              refine ⟨p / q, ?_⟩
              have hqR : (q : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq
              have hsq : ((p / q : ℚ) : ℝ) ^ 2 = (Real.sqrt 17) ^ 2 := by
                rw [h17]; push_cast; field_simp [hqR]
                rw [mul_comm]; exact_mod_cast sub_eq_zero.mp h0
              rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | hneg
              · exact heq
              · exfalso
                have : ((p / q : ℚ) : ℝ) = -Real.sqrt 17 := hneg
                exact irrational_rat_add_mul irrational_sqrt17 0 (-1) (by norm_num)
                  ⟨p / q, by simp [this]⟩
            have hnorm_R : (p : ℝ) ^ 2 - 17 * (q : ℝ) ^ 2 ≠ 0 := by
              exact_mod_cast hnorm_rat
            refine ⟨p / (p ^ 2 - 17 * q ^ 2), -q / (p ^ 2 - 17 * q ^ 2), ?_⟩
            apply inv_eq_of_mul_eq_one_right
            push_cast
            rw [div_mul_eq_mul_div, ← add_div, mul_div_assoc', div_eq_one_iff_eq hnorm_R]
            linear_combination -(q : ℝ) ^ 2 * h17 }
    have hle : IntermediateField.adjoin ℚ ({q17ParamU0} : Set ℝ) ≤ K := by
      rw [IntermediateField.adjoin_le_iff]
      rintro z rfl
      exact ⟨-1 / 4, 1 / 4, by rw [q17ParamU0_def]; push_cast; ring⟩
    exact hle hx
  · rintro ⟨p, q, rfl⟩
    let L := IntermediateField.adjoin ℚ ({q17ParamU0} : Set ℝ)
    have hu0_mem : q17ParamU0 ∈ L := IntermediateField.mem_adjoin_simple_self ℚ q17ParamU0
    have hrt17_mem : Real.sqrt 17 ∈ L := by
      rw [show Real.sqrt 17 = (4 : ℝ) * q17ParamU0 + 1 by rw [q17ParamU0_def]; ring]
      exact add_mem (mul_mem (L.algebraMap_mem 4) hu0_mem) L.one_mem
    exact add_mem (L.algebraMap_mem p) (mul_mem (L.algebraMap_mem q) hrt17_mem)

/-- The quartic radical $\sqrt{4 - 3u_0^2}$ at $u_0 = (\sqrt{17} - 1) / 4$ does not belong to
$\mathbb{Q}(u_0) = \mathbb{Q}(\sqrt{17})$, witnessing that vanishing-numerator duplication strictly
lowers the field of the identity from a quartic extension to $\mathbb{Q}(\sqrt{17})$. -/
theorem sqrt_discriminant_q17ParamU0_not_mem_adjoin :
    Real.sqrt (4 - 3 * q17ParamU0 ^ 2) ∉ IntermediateField.adjoin ℚ ({q17ParamU0} : Set ℝ) := by
  rw [mem_adjoin_q17ParamU0_iff]
  rintro ⟨p, q, hpq⟩
  have h17 : (Real.sqrt 17) ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hd_pos : 0 ≤ 4 - 3 * q17ParamU0 ^ 2 := by
    obtain ⟨_, hhi⟩ := sqrt17_bounds
    rw [q17ParamU0_def]; nlinarith
  have hsq : 4 - 3 * q17ParamU0 ^ 2 = ((p : ℝ) + (q : ℝ) * Real.sqrt 17) ^ 2 := by
    rw [← hpq, Real.sq_sqrt hd_pos]
  have hval : 4 - 3 * q17ParamU0 ^ 2 = (5 : ℝ) / 8 + (3 : ℝ) / 8 * Real.sqrt 17 := by
    rw [q17ParamU0_def]; linear_combination -(3 / 16 : ℝ) * h17
  have hlin : ((p ^ 2 + 17 * q ^ 2 - 5 / 8 : ℚ) : ℝ) +
      ((2 * p * q - 3 / 8 : ℚ) : ℝ) * Real.sqrt 17 = 0 := by
    push_cast
    linear_combination -hsq + hval - (q : ℝ) ^ 2 * h17
  have h2pq : 2 * p * q - 3 / 8 = 0 := by
    by_contra hne
    apply irrational_rat_add_mul irrational_sqrt17 (p ^ 2 + 17 * q ^ 2 - 5 / 8)
      (2 * p * q - 3 / 8) hne
    exact ⟨0, by rw [Rat.cast_zero]; exact hlin.symm⟩
  have hp2q2 : p ^ 2 + 17 * q ^ 2 - 5 / 8 = 0 := by
    rw [h2pq, Rat.cast_zero, zero_mul, add_zero] at hlin
    exact Rat.cast_eq_zero.mp hlin
  have hneg_sq : (p ^ 2 - 17 * q ^ 2) ^ 2 = -2 := by
    calc (p ^ 2 - 17 * q ^ 2) ^ 2
        = (p ^ 2 + 17 * q ^ 2) ^ 2 - 17 * (2 * p * q) ^ 2 := by ring
      _ = (5 / 8) ^ 2 - 17 * (3 / 8) ^ 2 := by
          rw [show p ^ 2 + 17 * q ^ 2 = 5 / 8 by linarith, show 2 * p * q = 3 / 8 by linarith]
      _ = -2 := by norm_num
  nlinarith [sq_nonneg (p ^ 2 - 17 * q ^ 2)]

/-- Five-term reduction over $\mathbb{Q}(\sqrt{17})$ obtained by evaluating the seven-term identity
at $u_0 = (\sqrt{17} - 1) / 4$ and applying the vanishing-numerator duplication lemma to both
conjugate pairs:
$-3 L_{\mathbb{R}}(u_0) - 3 L_{\mathbb{R}}(-u_0 / 2) - L_{\mathbb{R}}(b) -
\frac{1}{2} L_{\mathbb{R}}(\sqrt{17} - 3) - \frac{3}{2} L_{\mathbb{R}}(a) = -\frac{5\pi^2}{12}$. -/
theorem qSqrt17_five_term_reduction :
    -3 * Real.rogersDilog q17ParamU0 - 3 * Real.rogersDilog (-q17ParamU0 / 2) -
      Real.rogersDilog q17BaseB - (1 / 2 : ℝ) * Real.rogersDilog (Real.sqrt 17 - 3) -
      (3 / 2 : ℝ) * Real.rogersDilog q17BaseA = -(5 * Real.pi ^ 2 / 12) := by
  obtain ⟨hu0_lo, hu0_hi⟩ := q17ParamU0_mem_Ioo
  obtain ⟨hu2, hw, hsq1, hsq2⟩ := q17ParamU0_specialization_relations
  have hseven := seven_term_identity hu0_lo hu0_hi
  let N : ℝ → ℝ := fun u ↦ 2 * u ^ 2 + u - 2
  let d : ℝ → ℝ := fun u ↦ 4 - 3 * u ^ 2
  let D₁ : ℝ → ℝ := fun u ↦ u * (u + 1)
  let D₂ : ℝ → ℝ := fun u ↦ 2 * u ^ 2 - 4
  have hN0 : N q17ParamU0 = 0 := q17ParamU0_quadratic
  have hd0 : 0 ≤ d q17ParamU0 := by
    obtain ⟨_, hhi⟩ := sqrt17_bounds
    dsimp only [d]; rw [q17ParamU0_def]; nlinarith
  obtain ⟨_, hsum1, hf1_sq⟩ := vanishing_numerator_conjugate_pair (D := D₁) hN0 hd0
  obtain ⟨_, hsum2, hf2_sq⟩ := vanishing_numerator_conjugate_pair (D := D₂) hN0 hd0
  dsimp only [N, d, D₁] at hsum1 hf1_sq
  dsimp only [N, d, D₂] at hsum2 hf2_sq
  rw [hf1_sq, hsq1, show 4 * q17BaseA = Real.sqrt 17 - 3 by rw [q17BaseA_def]; ring] at hsum1
  rw [hf2_sq, hsq2] at hsum2
  rw [hu2, hw] at hseven
  linarith

/-- Interval bounds: the four arguments $a$, $a^2$, $b$, and $b^2$ of the first
$\mathbb{Q}(\sqrt{17})$ identity all lie strictly in $(0, 1)$. -/
theorem q17Base_args_mem_Ioo :
    q17BaseA ∈ Ioo 0 1 ∧ q17BaseA ^ 2 ∈ Ioo 0 1 ∧
      q17BaseB ∈ Ioo 0 1 ∧ q17BaseB ^ 2 ∈ Ioo 0 1 := by
  obtain ⟨hlo, hhi⟩ := sqrt17_bounds
  have ha0 : 0 < q17BaseA := by rw [q17BaseA_def]; linarith
  have ha1 : q17BaseA < 1 := by rw [q17BaseA_def]; linarith
  have hb0 : 0 < q17BaseB := by rw [q17BaseB_def]; linarith
  have hb1 : q17BaseB < 1 := by rw [q17BaseB_def]; linarith
  exact ⟨⟨ha0, ha1⟩, ⟨sq_pos_of_pos ha0, by nlinarith⟩,
    ⟨hb0, hb1⟩, ⟨sq_pos_of_pos hb0, by nlinarith⟩⟩

/-- Irrationality of the four arguments $a$, $a^2$, $b$, and $b^2$ of the first
$\mathbb{Q}(\sqrt{17})$ identity. -/
theorem q17Base_args_irrational :
    Irrational q17BaseA ∧ Irrational (q17BaseA ^ 2) ∧
      Irrational q17BaseB ∧ Irrational (q17BaseB ^ 2) := by
  have h17 : (Real.sqrt 17) ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [q17BaseA_def, show (Real.sqrt 17 - 3) / 4 =
      ((-3 / 4 : ℚ) : ℝ) + ((1 / 4 : ℚ) : ℝ) * Real.sqrt 17 by push_cast; ring] using
      irrational_rat_add_mul irrational_sqrt17 (-3 / 4) (1 / 4) (by norm_num)
  · have hsq : q17BaseA ^ 2 = ((13 / 8 : ℚ) : ℝ) + ((-3 / 8 : ℚ) : ℝ) * Real.sqrt 17 := by
      rw [q17BaseA_def]; push_cast; linear_combination (1 / 16 : ℝ) * h17
    simpa [hsq] using irrational_rat_add_mul irrational_sqrt17 (13 / 8) (-3 / 8) (by norm_num)
  · simpa [q17BaseB_def, show Real.sqrt 17 - 4 =
      ((-4 : ℚ) : ℝ) + ((1 : ℚ) : ℝ) * Real.sqrt 17 by push_cast; ring] using
      irrational_rat_add_mul irrational_sqrt17 (-4) 1 (by norm_num)
  · have hsq : q17BaseB ^ 2 = ((33 : ℚ) : ℝ) + ((-8 : ℚ) : ℝ) * Real.sqrt 17 := by
      rw [q17BaseB_def]; push_cast; linear_combination h17
    simpa [hsq] using irrational_rat_add_mul irrational_sqrt17 33 (-8) (by norm_num)

/-- Two-base structure over $\mathbb{Q}(\sqrt{17})$: $b = a \cdot (5 - \sqrt{17}) / 2$, and $b$ is
not an integer power of $a$ ($b \ne a^n$ for all $n \in \mathbb{Z}$). -/
theorem q17BaseB_eq_mul_and_ne_zpow :
    q17BaseB = q17BaseA * ((5 - Real.sqrt 17) / 2) ∧ ∀ n : ℤ, q17BaseB ≠ q17BaseA ^ n := by
  have h17 : (Real.sqrt 17) ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  refine ⟨by rw [q17BaseA_def, q17BaseB_def]; linear_combination (1 / 8 : ℝ) * h17, fun n ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := sqrt17_bounds
  have ha_pos : 0 < q17BaseA := by rw [q17BaseA_def]; linarith
  have ha_lt_9_32 : q17BaseA < 9 / 32 := by rw [q17BaseA_def]; linarith
  have ha_gt_11_40 : 11 / 40 < q17BaseA := by rw [q17BaseA_def]; linarith
  have hb_gt : 1 / 10 < q17BaseB := by rw [q17BaseB_def]; linarith
  have hb_lt : q17BaseB < 1 / 8 := by rw [q17BaseB_def]; linarith
  have ha2_lt_b : q17BaseA ^ 2 < q17BaseB := by nlinarith
  have ha_lt1 : q17BaseA < 1 := by linarith
  rcases lt_trichotomy n 1 with hn_lt | rfl | hn_gt
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) := ⟨(-n).toNat, by omega⟩
    rw [zpow_neg, zpow_natCast]
    have hge1 : 1 ≤ (q17BaseA ^ k)⁻¹ :=
      (one_le_inv₀ (pow_pos ha_pos k)).mpr (pow_le_one₀ ha_pos.le ha_lt1.le)
    linarith
  · rw [zpow_one]; linarith
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k + 2 : ℕ) := ⟨(n - 2).toNat, by omega⟩
    rw [zpow_natCast, pow_add]
    have hpow_le1 : q17BaseA ^ k ≤ 1 := pow_le_one₀ ha_pos.le ha_lt1.le
    nlinarith [sq_pos_of_pos ha_pos]

/-- First two-base four-term identity over $\mathbb{Q}(\sqrt{17})$, with $a = (\sqrt{17} - 3) / 4$
and $b = \sqrt{17} - 4$:
$18 L_{\mathbb{R}}(a) - 6 L_{\mathbb{R}}(a^2) - 6 L_{\mathbb{R}}(b) + L_{\mathbb{R}}(b^2) =
\frac{2\pi^2}{3}$. -/
theorem qSqrt17_identity_a :
    18 * Real.rogersDilog q17BaseA - 6 * Real.rogersDilog (q17BaseA ^ 2) -
      6 * Real.rogersDilog q17BaseB + Real.rogersDilog (q17BaseB ^ 2) = 2 * Real.pi ^ 2 / 3 := by
  have h17 : (Real.sqrt 17) ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  obtain ⟨⟨ha0, ha1⟩, ⟨_, ha2_lt1⟩, _⟩ := q17Base_args_mem_Ioo
  have hred := qSqrt17_five_term_reduction
  -- `-u₀ / 2 = a / (a - 1)` gives `[-u₀ / 2] = -[a]`.
  have hnu0_div2 : -q17ParamU0 / 2 = q17BaseA / (q17BaseA - 1) := by
    rw [eq_div_iff (sub_ne_zero.mpr ha1.ne), q17ParamU0_def, q17BaseA_def]
    linear_combination -(1 / 32 : ℝ) * h17
  have hLR_nu0_div2 : Real.rogersDilog (-q17ParamU0 / 2) = -Real.rogersDilog q17BaseA := by
    rw [hnu0_div2, Real.rogersDilog_div_sub_one ha1]
  -- `√17 - 3 = 1 - (-b)` gives `[√17 - 3] = π²/6 + [b] - (1/2)[b²]`.
  have hLR_rt17m3 : Real.rogersDilog (Real.sqrt 17 - 3) =
      Real.pi ^ 2 / 6 + Real.rogersDilog q17BaseB -
        (1 / 2 : ℝ) * Real.rogersDilog (q17BaseB ^ 2) := by
    have href := rogersDilog_add_one_sub_univ (-q17BaseB)
    rw [show 1 - -q17BaseB = Real.sqrt 17 - 3 by rw [q17BaseB_def]; ring] at href
    linarith [rogersDilog_add_neg_univ q17BaseB]
  -- Diagonal five-term `rogersFiveTerm a a = 0` gives `[u₀] = π²/6 - [a] + (1/2)[a²]`.
  have h1a2 : 1 - q17BaseA * q17BaseA ≠ 0 := by rw [← sq]; linarith
  have hft_aa : rogersFiveTerm q17BaseA q17BaseA = 0 := by
    rw [rogersFiveTerm_eq h1a2, ite_eq_right_iff]
    rintro ⟨hneg, _, _⟩; linarith
  have hu4_aa : q17BaseA * (1 - q17BaseA) / (1 - q17BaseA * q17BaseA) = 1 - q17ParamU0 := by
    rw [div_eq_iff h1a2, q17BaseA_def, q17ParamU0_def]
    have h3 : (Real.sqrt 17) ^ 3 = 17 * Real.sqrt 17 := by linear_combination Real.sqrt 17 * h17
    linear_combination -(1 / 64 : ℝ) * h3 + (7 / 64 : ℝ) * h17
  rw [rogersFiveTerm_def, hu4_aa, ← sq] at hft_aa
  have hLR_u0 : Real.rogersDilog q17ParamU0 =
      Real.pi ^ 2 / 6 - Real.rogersDilog q17BaseA +
        (1 / 2 : ℝ) * Real.rogersDilog (q17BaseA ^ 2) := by
    linarith [rogersDilog_add_one_sub_univ q17ParamU0]
  linarith

/-- Second two-base four-term identity over $\mathbb{Q}(\sqrt{17})$, with $a = (\sqrt{17} - 3) / 4$
and $b = \sqrt{17} - 4$:
$18 L_{\mathbb{R}}(2a) - 3 L_{\mathbb{R}}(4a^2) - 6 L_{\mathbb{R}}(b) + 2 L_{\mathbb{R}}(b^2) =
\frac{4\pi^2}{3}$. -/
theorem qSqrt17_identity_b :
    18 * Real.rogersDilog (2 * q17BaseA) - 3 * Real.rogersDilog (4 * q17BaseA ^ 2) -
      6 * Real.rogersDilog q17BaseB + 2 * Real.rogersDilog (q17BaseB ^ 2) =
        4 * Real.pi ^ 2 / 3 := by
  have h17 : (Real.sqrt 17) ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  obtain ⟨⟨ha0, ha1⟩, ⟨_, ha2_lt1⟩, ⟨hb0, hb1⟩, _⟩ := q17Base_args_mem_Ioo
  have hu0_pos : 0 < q17ParamU0 := q17ParamU0_mem_Ioo.1
  have hnu0_div2 : -q17ParamU0 / 2 = q17BaseA / (q17BaseA - 1) := by
    rw [eq_div_iff (sub_ne_zero.mpr ha1.ne), q17ParamU0_def, q17BaseA_def]
    linear_combination -(1 / 32 : ℝ) * h17
  have hLR_nu0_div2 : Real.rogersDilog (-q17ParamU0 / 2) = -Real.rogersDilog q17BaseA := by
    rw [hnu0_div2, Real.rogersDilog_div_sub_one ha1]
  have h1a2 : 1 - q17BaseA * q17BaseA ≠ 0 := by rw [← sq]; linarith
  have hft_aa : rogersFiveTerm q17BaseA q17BaseA = 0 := by
    rw [rogersFiveTerm_eq h1a2, ite_eq_right_iff]; rintro ⟨hneg, _, _⟩; linarith
  have hu4_aa : q17BaseA * (1 - q17BaseA) / (1 - q17BaseA * q17BaseA) = 1 - q17ParamU0 := by
    rw [div_eq_iff h1a2, q17BaseA_def, q17ParamU0_def]
    have h3 : (Real.sqrt 17) ^ 3 = 17 * Real.sqrt 17 := by linear_combination Real.sqrt 17 * h17
    linear_combination -(1 / 64 : ℝ) * h3 + (7 / 64 : ℝ) * h17
  rw [rogersFiveTerm_def, hu4_aa, ← sq] at hft_aa
  have hLR_u0 : Real.rogersDilog q17ParamU0 =
      Real.pi ^ 2 / 6 - Real.rogersDilog q17BaseA +
        (1 / 2 : ℝ) * Real.rogersDilog (q17BaseA ^ 2) := by
    linarith [rogersDilog_add_one_sub_univ q17ParamU0]
  have hnu0_lt1 : -q17ParamU0 < 1 := by linarith
  have h1m2a : (-q17ParamU0) / (-q17ParamU0 - 1) = 1 - 2 * q17BaseA := by
    rw [div_eq_iff (sub_ne_zero.mpr hnu0_lt1.ne), q17ParamU0_def, q17BaseA_def]
    linear_combination -(1 / 8 : ℝ) * h17
  have hLR_nu0 : Real.rogersDilog (-q17ParamU0) =
      Real.rogersDilog (2 * q17BaseA) - Real.pi ^ 2 / 6 := by
    have h := Real.rogersDilog_div_sub_one hnu0_lt1
    rw [h1m2a] at h
    linarith [rogersDilog_add_one_sub_univ (2 * q17BaseA)]
  -- Five-term relation 1: `rogersFiveTerm (-2a) (-u₀ / 2) = 0`.
  have hprod1 : (-2 * q17BaseA) * (-q17ParamU0 / 2) = 1 - q17ParamU0 := by
    rw [q17BaseA_def, q17ParamU0_def]; linear_combination (1 / 16 : ℝ) * h17
  have h1prod1 : 1 - (-2 * q17BaseA) * (-q17ParamU0 / 2) = q17ParamU0 := by linarith
  have hft1 : rogersFiveTerm (-2 * q17BaseA) (-q17ParamU0 / 2) = 0 := by
    rw [rogersFiveTerm_eq (by rw [h1prod1]; exact hu0_pos.ne'), ite_eq_right_iff]
    rintro ⟨_, _, hgt⟩; linarith
  have hu4_1 : (-2 * q17BaseA) * (1 - (-q17ParamU0 / 2)) /
      (1 - (-2 * q17BaseA) * (-q17ParamU0 / 2)) = -1 := by
    rw [h1prod1, div_eq_iff hu0_pos.ne', q17BaseA_def, q17ParamU0_def]
    linear_combination -(1 / 16 : ℝ) * h17
  have hu5_1 : (-q17ParamU0 / 2) * (1 - (-2 * q17BaseA)) /
      (1 - (-2 * q17BaseA) * (-q17ParamU0 / 2)) = -q17ParamU0 := by
    rw [h1prod1, div_eq_iff hu0_pos.ne', q17BaseA_def, q17ParamU0_def]; ring
  rw [rogersFiveTerm_def, hu4_1, hu5_1, hprod1, Real.rogersDilog_neg_one] at hft1
  have hdup2a := rogersDilog_add_neg_univ (2 * q17BaseA)
  rw [show -(2 * q17BaseA) = -2 * q17BaseA by ring,
    show (2 * q17BaseA) ^ 2 = 4 * q17BaseA ^ 2 by ring] at hdup2a
  have hid1 : -2 * Real.rogersDilog q17BaseA + (1 / 2 : ℝ) * Real.rogersDilog (q17BaseA ^ 2) -
      2 * Real.rogersDilog (2 * q17BaseA) + (1 / 2 : ℝ) * Real.rogersDilog (4 * q17BaseA ^ 2) =
      -(Real.pi ^ 2 / 4) := by
    linarith [rogersDilog_add_one_sub_univ q17ParamU0]
  -- Five-term relation 2: `rogersFiveTerm (-a) (1 - 2a) = 0`.
  have hprod2 : (-q17BaseA) * (1 - 2 * q17BaseA) = -q17BaseB := by
    rw [q17BaseA_def, q17BaseB_def]; linear_combination (1 / 8 : ℝ) * h17
  have h1prod2 : 1 - (-q17BaseA) * (1 - 2 * q17BaseA) = 4 * q17BaseA := by
    rw [hprod2, q17BaseA_def, q17BaseB_def]; ring
  have h4a_ne : 4 * q17BaseA ≠ 0 := by positivity
  have hft2 : rogersFiveTerm (-q17BaseA) (1 - 2 * q17BaseA) = 0 := by
    rw [rogersFiveTerm_eq (by rw [h1prod2]; exact h4a_ne), ite_eq_right_iff]
    rintro ⟨_, _, hgt⟩; rw [hprod2] at hgt; linarith
  have hu4_2 : (-q17BaseA) * (1 - (1 - 2 * q17BaseA)) /
      (1 - (-q17BaseA) * (1 - 2 * q17BaseA)) = q17BaseB / (q17BaseB - 1) := by
    rw [h1prod2, div_eq_div_iff h4a_ne (sub_ne_zero.mpr hb1.ne), q17BaseA_def, q17BaseB_def]
    linear_combination ((3 - Real.sqrt 17) / 8) * h17
  have hu5_2 : (1 - 2 * q17BaseA) * (1 - (-q17BaseA)) /
      (1 - (-q17BaseA) * (1 - 2 * q17BaseA)) = 1 / 2 := by
    rw [h1prod2, div_eq_iff h4a_ne, q17BaseA_def]
    linear_combination -(1 / 8 : ℝ) * h17
  rw [rogersFiveTerm_def, hu4_2, hu5_2, hprod2, Real.rogersDilog_div_sub_one hb1,
    Real.rogersDilog_one_half] at hft2
  have hid2 : -Real.rogersDilog q17BaseA + (1 / 2 : ℝ) * Real.rogersDilog (q17BaseA ^ 2) -
      Real.rogersDilog (2 * q17BaseA) + 2 * Real.rogersDilog q17BaseB -
      (1 / 2 : ℝ) * Real.rogersDilog (q17BaseB ^ 2) = -(Real.pi ^ 2 / 12) := by
    linarith [rogersDilog_add_neg_univ q17BaseA, rogersDilog_add_one_sub_univ (2 * q17BaseA),
      rogersDilog_add_neg_univ q17BaseB]
  linarith [qSqrt17_identity_a]

/-! ### 4. Modulo-$3$ Unreachability of $\mathbb{Q}(\sqrt{17})$ by Rational $u$ -/

private lemma int_sq_emod_three (x : ℤ) : x ^ 2 % 3 = 0 ∧ (3 : ℤ) ∣ x ∨ x ^ 2 % 3 = 1 := by
  have hx0 : 0 ≤ x % 3 := Int.emod_nonneg x (by norm_num)
  have hx3 : x % 3 < 3 := Int.emod_lt_of_pos x (by norm_num)
  have hdiv : x = 3 * (x / 3) + x % 3 := (Int.mul_ediv_add_emod x 3).symm
  rcases (by omega : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2) with hr | hr | hr
  · left
    refine ⟨?_, ⟨x / 3, by omega⟩⟩
    have hsq : x ^ 2 = 3 * (3 * (x / 3) ^ 2) := by
      conv_lhs => rw [hdiv, hr]
      ring
    omega
  · right
    have hsq : x ^ 2 = 3 * (3 * (x / 3) ^ 2 + 2 * (x / 3)) + 1 := by
      conv_lhs => rw [hdiv, hr]
      ring
    omega
  · right
    have hsq : x ^ 2 = 3 * (3 * (x / 3) ^ 2 + 4 * (x / 3) + 1) + 1 := by
      conv_lhs => rw [hdiv, hr]
      ring
    omega

/-- Modulo-$3$ divisibility step: every integer solution to $4q^2 - 3p^2 = 17s^2$ satisfies
$3 \mid p$, $3 \mid q$, and $3 \mid s$, because $q^2 \equiv 2s^2 \pmod{3}$ forces $3 \mid q$ and
$3 \mid s$, whence $9 \mid 4q^2 - 17s^2 = 3p^2$ forces $3 \mid p$. -/
theorem dvd_three_of_four_mul_sq_sub_three_mul_sq_eq_seventeen_mul_sq {p q s : ℤ}
    (h : 4 * q ^ 2 - 3 * p ^ 2 = 17 * s ^ 2) :
    (3 : ℤ) ∣ p ∧ (3 : ℤ) ∣ q ∧ (3 : ℤ) ∣ s := by
  have hq_s : (3 : ℤ) ∣ q ∧ (3 : ℤ) ∣ s := by
    rcases int_sq_emod_three q with ⟨hq0, hqd⟩ | hq1 <;>
      rcases int_sq_emod_three s with ⟨hs0, hsd⟩ | hs1
    · exact ⟨hqd, hsd⟩
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  obtain ⟨⟨q', rfl⟩, ⟨s', rfl⟩⟩ := hq_s
  have hp2 : p ^ 2 = 3 * (4 * q' ^ 2 - 17 * s' ^ 2) := by linarith
  rcases int_sq_emod_three p with ⟨_, hpd⟩ | hp1
  · exact ⟨hpd, ⟨q', rfl⟩, ⟨s', rfl⟩⟩
  · exfalso; omega

/-- No coprime integer pair $(p, q)$ satisfies $4q^2 - 3p^2 = 17s^2$ for any $s \in \mathbb{Z}$. -/
theorem not_four_mul_sq_sub_three_mul_sq_eq_seventeen_mul_sq_of_isCoprime {p q s : ℤ}
    (hcop : IsCoprime p q) : 4 * q ^ 2 - 3 * p ^ 2 ≠ 17 * s ^ 2 := by
  intro h
  obtain ⟨hp, hq, _⟩ := dvd_three_of_four_mul_sq_sub_three_mul_sq_eq_seventeen_mul_sq h
  have hunit : IsUnit (3 : ℤ) := hcop.isUnit_of_dvd' hp hq
  rcases Int.isUnit_iff.mp hunit with h3 | h3 <;> omega

private lemma four_sq_descent_aux :
    ∀ n : ℕ, ∀ {p q s : ℤ}, p.natAbs + q.natAbs + s.natAbs ≤ n →
      4 * q ^ 2 - 3 * p ^ 2 = 17 * s ^ 2 → p = 0 ∧ q = 0 ∧ s = 0
  | 0, p, q, s, hn, _ => by omega
  | n + 1, p, q, s, hn, h => by
      by_cases hall : p = 0 ∧ q = 0 ∧ s = 0
      · exact hall
      · obtain ⟨⟨p', rfl⟩, ⟨q', rfl⟩, ⟨s', rfl⟩⟩ :=
          dvd_three_of_four_mul_sq_sub_three_mul_sq_eq_seventeen_mul_sq h
        have h' : 4 * q' ^ 2 - 3 * p' ^ 2 = 17 * s' ^ 2 := by linarith
        have hsum_pos : 0 < p'.natAbs + q'.natAbs + s'.natAbs := by omega
        have hlt : p'.natAbs + q'.natAbs + s'.natAbs ≤ n := by
          have hp_abs : (3 * p').natAbs = 3 * p'.natAbs := Int.natAbs_mul 3 p'
          have hq_abs : (3 * q').natAbs = 3 * q'.natAbs := Int.natAbs_mul 3 q'
          have hs_abs : (3 * s').natAbs = 3 * s'.natAbs := Int.natAbs_mul 3 s'
          omega
        obtain ⟨rfl, rfl, rfl⟩ := four_sq_descent_aux n hlt h'
        simp

/-- Homogeneous integer descent: the only integer solution to $4q^2 - 3p^2 = 17s^2$ is
$p = q = s = 0$. -/
theorem four_mul_sq_sub_three_mul_sq_eq_seventeen_mul_sq {p q s : ℤ}
    (h : 4 * q ^ 2 - 3 * p ^ 2 = 17 * s ^ 2) :
    p = 0 ∧ q = 0 ∧ s = 0 :=
  four_sq_descent_aux (p.natAbs + q.natAbs + s.natAbs) le_rfl h

/-- Unconditional rational unreachability: for all $u, s \in \mathbb{Q}$,
$4 - 3u^2 \ne 17s^2$. -/
theorem forall_rat_four_sub_three_sq_ne_seventeen_mul_sq (u s : ℚ) :
    4 - 3 * u ^ 2 ≠ 17 * s ^ 2 := by
  intro h
  let p : ℤ := u.num * (s.den : ℤ)
  let q : ℤ := (u.den : ℤ) * (s.den : ℤ)
  let t : ℤ := s.num * (u.den : ℤ)
  have hqQ : (q : ℚ) ≠ 0 := by dsimp [q]; positivity
  have hu_eq : (p : ℚ) = u * (q : ℚ) := by
    dsimp [p, q]; push_cast
    rw [← Rat.mul_den_eq_num u]; ring
  have hs_eq : (t : ℚ) = s * (q : ℚ) := by
    dsimp [t, q]; push_cast
    rw [← Rat.mul_den_eq_num s]; ring
  have hintQ : ((4 * q ^ 2 - 3 * p ^ 2 : ℤ) : ℚ) = ((17 * t ^ 2 : ℤ) : ℚ) := by
    push_cast
    rw [hu_eq, hs_eq]
    linear_combination (q : ℚ) ^ 2 * h
  have hint : 4 * q ^ 2 - 3 * p ^ 2 = 17 * t ^ 2 := Int.cast_injective hintQ
  have hq0 : q = 0 := (four_mul_sq_sub_three_mul_sq_eq_seventeen_mul_sq hint).2.1
  exact hqQ (by exact_mod_cast hq0)

/-- Existential form of rational unreachability: there do not exist $u, s \in \mathbb{Q}$ with
$s \ne 0$ and $4 - 3u^2 = 17s^2$. -/
theorem not_exists_rat_four_sub_three_sq_eq_seventeen_mul_sq :
    ¬ ∃ u s : ℚ, s ≠ 0 ∧ 4 - 3 * u ^ 2 = 17 * s ^ 2 := by
  rintro ⟨u, s, _, h⟩
  exact forall_rat_four_sub_three_sq_ne_seventeen_mul_sq u s h

/-- For every rational parameter $u \in \mathbb{Q}$ and all $p, s \in \mathbb{Q}$ with $s \ne 0$,
the radical $\sqrt{4 - 3u^2}$ cannot equal $p + s\sqrt{17}$, so no rational specialization of $u$
generates the quadratic field $\mathbb{Q}(\sqrt{17})$. -/
theorem forall_rat_sqrt_discriminant_ne_rat_add_mul_sqrt17 (u p s : ℚ) (hs : s ≠ 0) :
    Real.sqrt (4 - 3 * (u : ℝ) ^ 2) ≠ (p : ℝ) + (s : ℝ) * Real.sqrt 17 := by
  intro heq
  have h17 : (Real.sqrt 17) ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  by_cases hd : 0 ≤ 4 - 3 * (u : ℝ) ^ 2
  · have hsq : 4 - 3 * (u : ℝ) ^ 2 = ((p : ℝ) + (s : ℝ) * Real.sqrt 17) ^ 2 := by
      rw [← heq, Real.sq_sqrt hd]
    have hlin : ((p ^ 2 + 17 * s ^ 2 - (4 - 3 * u ^ 2) : ℚ) : ℝ) +
        ((2 * p * s : ℚ) : ℝ) * Real.sqrt 17 = 0 := by
      push_cast
      linear_combination -hsq - (s : ℝ) ^ 2 * h17
    have h2ps : 2 * p * s = 0 := by
      by_contra hne
      apply irrational_rat_add_mul irrational_sqrt17 (p ^ 2 + 17 * s ^ 2 - (4 - 3 * u ^ 2))
        (2 * p * s) hne
      exact ⟨0, by rw [Rat.cast_zero]; exact hlin.symm⟩
    have hp0 : p = 0 := by
      rcases mul_eq_zero.mp h2ps with h2p | hs0
      · rcases mul_eq_zero.mp h2p with h2 | hp0
        · norm_num at h2
        · exact hp0
      · exact absurd hs0 hs
    rw [h2ps, hp0, Rat.cast_zero, zero_mul, add_zero, zero_pow (by norm_num : 2 ≠ 0),
      zero_add] at hlin
    have hrat : 17 * s ^ 2 - (4 - 3 * u ^ 2) = 0 := Rat.cast_eq_zero.mp hlin
    exact forall_rat_four_sub_three_sq_ne_seventeen_mul_sq u s (by linarith)
  · push Not at hd
    rw [Real.sqrt_eq_zero_of_nonpos hd.le] at heq
    apply irrational_rat_add_mul irrational_sqrt17 p s hs
    exact ⟨0, by rw [Rat.cast_zero]; exact heq⟩

end Papers.arxiv_2608_23792

