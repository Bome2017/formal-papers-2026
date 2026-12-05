module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cetin Hakimoglu-Brown, "On a conjecture due
   to Kanade related to Nahm sums", arXiv:2603.00836, https://arxiv.org/abs/2603.00836. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00836.RogersDilog

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix A: Explicit Five-Term Proof of the Weight-$19$ Identity (`arXiv:2603.00836v3`)

This module formalizes Appendix A (`\label{app:m19}`, `main.tex:577-760`) of Cetin Hakimoglu-Brown,
*On a conjecture due to Kanade related to Nahm sums* (`arXiv:2603.00836v3`,
`main.tex`), proved under standard Lean axioms:

* the elementary trigonometric and cubic identities for $j = \frac{1}{2}\sec(2\pi/9) =
  1 - 2\sin(\pi/18)$, $\eta = 1 - j$, $\lambda = 2 - j^{-1}$, and $\alpha = j^2 \eta^3$,
  together with the interval enclosure $0.6527 < j < 0.6528$ (`\eqref{eq:xylambda}`–
  `\eqref{eq:alphaXY}`);
* strict interval bounds placing all $13$ left-hand inputs of $F_1,\dots,F_{11}$ inside
  $(0.051, 0.968)$ and all $24$ Appendix A arguments inside $(0, 1)$;
* Lemma 9: all eleven five-term and duplication relations
  $F_1,\dots,F_{11}$;
* Lemma 10: the nine algebraic difference identities
  $\Delta_1,\dots,\Delta_9$ and the complementary Euler reflection table $R_1,\dots,R_9$
  (`\eqref{eq:Ri}`);
* the explicit linear cancellations $\Sigma_F = 0$ (`\eqref{eq:m19SigmaF}`), $\Sigma_R = 0$
  (`\eqref{eq:m19SigmaR}`), $\Sigma_F + \Sigma_R = 0$ (`\eqref{eq:m19finalcancel}`), and the
  resulting weight-$19$ identity $19\,\mathrm{L}(j) + \mathrm{L}(\alpha) = 2\pi^2$.

## Main declarations

* `Papers.arxiv_2603_00836.sin_pi_div_eighteen_bounds`
* `Papers.arxiv_2603_00836.kanadeJ_eq_one_sub_two_sin`
* `Papers.arxiv_2603_00836.kanadeJ_bounds`
* `Papers.arxiv_2603_00836.kanadeJ_cubic_app`
* `Papers.arxiv_2603_00836.m19_j_inv_eq`
* `Papers.arxiv_2603_00836.m19_alpha_eq`
* `Papers.arxiv_2603_00836.m19_fiveTerm_inputs_bounds`
* `Papers.arxiv_2603_00836.m19_all_args_mem_Ioo`
* `Papers.arxiv_2603_00836.m19_F1` .. `Papers.arxiv_2603_00836.m19_F11`
* `Papers.arxiv_2603_00836.m19_five_term_array`
* `Papers.arxiv_2603_00836.m19_delta_identities`
* `Papers.arxiv_2603_00836.m19_R1` .. `Papers.arxiv_2603_00836.m19_R9`
* `Papers.arxiv_2603_00836.m19_complementary_pair_table`
* `Papers.arxiv_2603_00836.m19_sigmaF`, `Papers.arxiv_2603_00836.m19_sigmaR`,
  `Papers.arxiv_2603_00836.m19_sigmaF_add_sigmaR`,
  `Papers.arxiv_2603_00836.m19_appendix_identity`
-/

public section

namespace Papers.arxiv_2603_00836

open Real

/-! ### Interval Bounds and Algebraic Identities (`\eqref{eq:xylambda}`–`\eqref{eq:alphaXY}`) -/

/-- Elementary interval enclosure $0.1736 < \sin(\pi / 18) < 0.17365$ obtained from the
triple-angle cubic $8\sin^3(\pi / 18) - 6\sin(\pi / 18) + 1 = 0$. -/
theorem sin_pi_div_eighteen_bounds :
    (0.1736 : ℝ) < Real.sin (Real.pi / 18) ∧ Real.sin (Real.pi / 18) < 0.17365 := by
  set s : ℝ := Real.sin (Real.pi / 18)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hs0 : 0 < s := by
    rw [← Real.sin_zero]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hs_half : s < 1 / 2 := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hsin3 : Real.sin (3 * (Real.pi / 18)) = 1 / 2 := by
    rw [show (3 : ℝ) * (Real.pi / 18) = Real.pi / 6 by ring, Real.sin_pi_div_six]
  have hcub : 8 * s ^ 3 - 6 * s + 1 = 0 := by
    have hmul : Real.sin (3 * (Real.pi / 18)) = 3 * s - 4 * s ^ 3 := by
      simpa only [s] using Real.sin_three_mul (Real.pi / 18)
    linarith
  have hs_sq : s ^ 2 < 1 / 4 := by nlinarith
  have hlo : (0.1736 : ℝ) < s := by
    have hfac : (0.1736 - s) * (8 * (0.1736 ^ 2 + 0.1736 * s + s ^ 2) - 6) > 0 := by
      have hpoly : 8 * (0.1736 : ℝ) ^ 3 - 6 * 0.1736 + 1 > 0 := by norm_num
      linarith [show (0.1736 - s) * (8 * (0.1736 ^ 2 + 0.1736 * s + s ^ 2) - 6) =
        (8 * 0.1736 ^ 3 - 6 * 0.1736 + 1) - (8 * s ^ 3 - 6 * s + 1) by ring]
    have hneg : 8 * ((0.1736 : ℝ) ^ 2 + 0.1736 * s + s ^ 2) - 6 < 0 := by nlinarith
    nlinarith
  have hhi : s < 0.17365 := by
    have hfac : (s - 0.17365) * (8 * (s ^ 2 + 0.17365 * s + 0.17365 ^ 2) - 6) > 0 := by
      have hpoly : 8 * (0.17365 : ℝ) ^ 3 - 6 * 0.17365 + 1 < 0 := by norm_num
      linarith [show (s - 0.17365) * (8 * (s ^ 2 + 0.17365 * s + 0.17365 ^ 2) - 6) =
        (8 * s ^ 3 - 6 * s + 1) - (8 * 0.17365 ^ 3 - 6 * 0.17365 + 1) by ring]
    have hneg : 8 * (s ^ 2 + 0.17365 * s + (0.17365 : ℝ) ^ 2) - 6 < 0 := by nlinarith
    nlinarith
  exact ⟨hlo, hhi⟩

/-- Trigonometric identity $j = \frac{1}{2}\sec(2\pi/9) = 1 - 2\sin(\pi / 18)$. -/
theorem kanadeJ_eq_one_sub_two_sin : kanadeJ = 1 - 2 * Real.sin (Real.pi / 18) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos_pos : 0 < Real.cos (2 * Real.pi / 9) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hprod : 2 * Real.sin (Real.pi / 18) * Real.cos (2 * Real.pi / 9) =
      Real.cos (2 * Real.pi / 9) - 1 / 2 := by
    rw [Real.two_mul_sin_mul_cos,
      show Real.pi / 18 - 2 * Real.pi / 9 = -(Real.pi / 6) by ring,
      show Real.pi / 18 + 2 * Real.pi / 9 = Real.pi / 2 - 2 * Real.pi / 9 by ring,
      Real.sin_neg, Real.sin_pi_div_six, Real.sin_pi_div_two_sub]
    ring
  rw [kanadeJ_def]
  field_simp [hcos_pos.ne']
  linarith

/-- Interval bounds $0.6527 < j < 0.6528$ (`main.tex:596`). -/
theorem kanadeJ_bounds : (0.6527 : ℝ) < kanadeJ ∧ kanadeJ < 0.6528 := by
  obtain ⟨hlo, hhi⟩ := sin_pi_div_eighteen_bounds
  rw [kanadeJ_eq_one_sub_two_sin]
  exact ⟨by linarith, by linarith⟩

/-- Cubic equation $j^3 - 3j^2 + 1 = 0$ satisfied by $j = \frac{1}{2}\sec(2\pi / 9)$. -/
theorem kanadeJ_cubic_app : kanadeJ ^ 3 - 3 * kanadeJ ^ 2 + 1 = 0 := by
  set s : ℝ := Real.sin (Real.pi / 18)
  have hsin3 : Real.sin (3 * (Real.pi / 18)) = 1 / 2 := by
    rw [show (3 : ℝ) * (Real.pi / 18) = Real.pi / 6 by ring, Real.sin_pi_div_six]
  have hcub : 8 * s ^ 3 - 6 * s + 1 = 0 := by
    have hmul : Real.sin (3 * (Real.pi / 18)) = 3 * s - 4 * s ^ 3 := by
      simpa only [s] using Real.sin_three_mul (Real.pi / 18)
    linarith
  rw [kanadeJ_eq_one_sub_two_sin]
  change (1 - 2 * s) ^ 3 - 3 * (1 - 2 * s) ^ 2 + 1 = 0
  linear_combination -hcub

/-- Reciprocal identity $j^{-1} = 3j - j^2$ (`\eqref{eq:xinverse}`). -/
theorem m19_j_inv_eq : kanadeJ⁻¹ = 3 * kanadeJ - kanadeJ ^ 2 := by
  have hj0 : kanadeJ ≠ 0 := by linarith [kanadeJ_bounds.1]
  field_simp
  linear_combination kanadeJ_cubic_app

/-- Relation $\alpha = j^2 \eta^3$ (`\eqref{eq:alphaXY}`). -/
theorem m19_alpha_eq : kanadeAlpha = kanadeJ ^ 2 * m19Eta ^ 3 := by
  rw [kanadeAlpha_def, m19Eta_def]

/-! ### Input and Argument Bounds (`main.tex:597-603`) -/

private lemma m19_j_ne : kanadeJ ≠ 0 := by linarith [kanadeJ_bounds.1]
private lemma m19_eta_ne : m19Eta ≠ 0 := by
  rw [m19Eta_def]
  linarith [kanadeJ_bounds.2]
private lemma m19_two_j_sub_one_ne : 2 * kanadeJ - 1 ≠ 0 := by linarith [kanadeJ_bounds.1]

private lemma m19_lam_eq : m19Lambda = (2 * kanadeJ - 1) / kanadeJ := by
  rw [m19Lambda_def]
  have hj0 : kanadeJ ≠ 0 := m19_j_ne
  field_simp

private lemma m19_lam_poly : m19Lambda = (1 - kanadeJ) * (2 - kanadeJ) := by
  rw [m19Lambda_def, m19_j_inv_eq]
  ring

private lemma m19_lam_ne : m19Lambda ≠ 0 := by
  rw [m19_lam_eq]
  exact div_ne_zero m19_two_j_sub_one_ne m19_j_ne

private lemma m19_eta_bounds : (0.3472 : ℝ) < m19Eta ∧ m19Eta < 0.3473 := by
  obtain ⟨hlo, hhi⟩ := kanadeJ_bounds
  rw [m19Eta_def]
  exact ⟨by linarith, by linarith⟩

private lemma m19_lam_bounds : (0.4679 : ℝ) < m19Lambda ∧ m19Lambda < 0.46792 := by
  obtain ⟨hj_lo, hj_hi⟩ := kanadeJ_bounds
  have hj_pos : 0 < kanadeJ := by linarith
  have hlo : (0.4679 : ℝ) < m19Lambda := by
    rw [m19_lam_eq, lt_div_iff₀ hj_pos]
    linarith
  have hhi : m19Lambda < 0.46792 := by
    rw [m19_lam_poly]
    nlinarith
  exact ⟨hlo, hhi⟩

/-- Interval bounds showing all $13$ distinct left-hand inputs of $F_1,\dots,F_{11}$ lie strictly
between $0.051$ and $0.968$ (`main.tex:597-598`). -/
theorem m19_fiveTerm_inputs_bounds :
    m19Lambda / kanadeJ ∈ Set.Ioo (0.051 : ℝ) 0.968 ∧
      kanadeJ ∈ Set.Ioo (0.051 : ℝ) 0.968 ∧
      m19Eta / kanadeJ ∈ Set.Ioo (0.051 : ℝ) 0.968 ∧
      kanadeJ * m19Eta ∈ Set.Ioo (0.051 : ℝ) 0.968 ∧
      m19Eta / m19Lambda ∈ Set.Ioo (0.051 : ℝ) 0.968 ∧
      m19Eta ∈ Set.Ioo (0.051 : ℝ) 0.968 ∧
      m19Eta / kanadeJ ^ 2 ∈ Set.Ioo (0.051 : ℝ) 0.968 ∧
      kanadeJ ^ 3 / m19Eta ∈ Set.Ioo (0.051 : ℝ) 0.968 ∧
      kanadeJ ^ 2 / m19Lambda ∈ Set.Ioo (0.051 : ℝ) 0.968 ∧
      m19Eta ^ 2 / (kanadeJ * m19Lambda) ∈ Set.Ioo (0.051 : ℝ) 0.968 ∧
      m19Lambda ∈ Set.Ioo (0.051 : ℝ) 0.968 ∧
      m19Lambda ^ 2 / (kanadeJ * m19Eta) ∈ Set.Ioo (0.051 : ℝ) 0.968 ∧
      kanadeJ ^ 2 * m19Eta ^ 2 ∈ Set.Ioo (0.051 : ℝ) 0.968 := by
  obtain ⟨hj0, hj1⟩ := kanadeJ_bounds
  obtain ⟨he0, he1⟩ := m19_eta_bounds
  obtain ⟨hl0, hl1⟩ := m19_lam_bounds
  have hj_pos : 0 < kanadeJ := by linarith
  have he_pos : 0 < m19Eta := by linarith
  have hl_pos : 0 < m19Lambda := by linarith
  have hj2_lo : (0.426017 : ℝ) < kanadeJ ^ 2 := by nlinarith
  have hj2_hi : kanadeJ ^ 2 < 0.426148 := by nlinarith
  have hj3_lo : (0.27806 : ℝ) < kanadeJ ^ 3 := by nlinarith
  have hj3_hi : kanadeJ ^ 3 < 0.27819 := by nlinarith
  have he2_lo : (0.12054 : ℝ) < m19Eta ^ 2 := by nlinarith
  have he2_hi : m19Eta ^ 2 < 0.12062 := by nlinarith
  have hl2_lo : (0.21893 : ℝ) < m19Lambda ^ 2 := by nlinarith
  have hl2_hi : m19Lambda ^ 2 < 0.21895 := by nlinarith
  refine ⟨⟨?_, ?_⟩, ⟨by linarith, by linarith⟩, ⟨?_, ?_⟩, ⟨by nlinarith, by nlinarith⟩,
    ⟨?_, ?_⟩, ⟨by linarith, by linarith⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨by linarith, by linarith⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [lt_div_iff₀ hj_pos]; nlinarith
  · rw [div_lt_iff₀ hj_pos]; nlinarith
  · rw [lt_div_iff₀ hj_pos]; nlinarith
  · rw [div_lt_iff₀ hj_pos]; nlinarith
  · rw [lt_div_iff₀ hl_pos]; nlinarith
  · rw [div_lt_iff₀ hl_pos]; nlinarith
  · rw [lt_div_iff₀ (sq_pos_of_pos hj_pos)]; nlinarith
  · rw [div_lt_iff₀ (sq_pos_of_pos hj_pos)]; nlinarith
  · rw [lt_div_iff₀ he_pos]; nlinarith
  · rw [div_lt_iff₀ he_pos]; nlinarith
  · rw [lt_div_iff₀ hl_pos]; nlinarith
  · rw [div_lt_iff₀ hl_pos]; nlinarith
  · rw [lt_div_iff₀ (mul_pos hj_pos hl_pos)]; nlinarith
  · rw [div_lt_iff₀ (mul_pos hj_pos hl_pos)]; nlinarith
  · rw [lt_div_iff₀ (mul_pos hj_pos he_pos)]; nlinarith
  · rw [div_lt_iff₀ (mul_pos hj_pos he_pos)]; nlinarith
  · nlinarith
  · nlinarith

/-- Membership in $(0, 1)$ for all $24$ dilogarithm arguments occurring in Appendix A
(`main.tex:597-603`). -/
theorem m19_all_args_mem_Ioo :
    m19Lambda / kanadeJ ∈ Set.Ioo (0 : ℝ) 1 ∧
      kanadeJ ∈ Set.Ioo (0 : ℝ) 1 ∧
      m19Eta / kanadeJ ∈ Set.Ioo (0 : ℝ) 1 ∧
      kanadeJ * m19Eta ∈ Set.Ioo (0 : ℝ) 1 ∧
      m19Eta / m19Lambda ∈ Set.Ioo (0 : ℝ) 1 ∧
      m19Eta ∈ Set.Ioo (0 : ℝ) 1 ∧
      m19Eta / kanadeJ ^ 2 ∈ Set.Ioo (0 : ℝ) 1 ∧
      kanadeJ ^ 3 / m19Eta ∈ Set.Ioo (0 : ℝ) 1 ∧
      kanadeJ ^ 2 / m19Lambda ∈ Set.Ioo (0 : ℝ) 1 ∧
      m19Eta ^ 2 / (kanadeJ * m19Lambda) ∈ Set.Ioo (0 : ℝ) 1 ∧
      m19Lambda ∈ Set.Ioo (0 : ℝ) 1 ∧
      m19Lambda ^ 2 / (kanadeJ * m19Eta) ∈ Set.Ioo (0 : ℝ) 1 ∧
      kanadeJ ^ 2 * m19Eta ^ 2 ∈ Set.Ioo (0 : ℝ) 1 ∧
      m19Eta ^ 2 ∈ Set.Ioo (0 : ℝ) 1 ∧
      m19Eta ^ 2 / m19Lambda ∈ Set.Ioo (0 : ℝ) 1 ∧
      kanadeJ ^ 2 ∈ Set.Ioo (0 : ℝ) 1 ∧
      m19Eta ^ 2 / kanadeJ ∈ Set.Ioo (0 : ℝ) 1 ∧
      m19Lambda ^ 2 / kanadeJ ∈ Set.Ioo (0 : ℝ) 1 ∧
      kanadeJ ^ 2 * m19Lambda / m19Eta ∈ Set.Ioo (0 : ℝ) 1 ∧
      kanadeJ ^ 2 * m19Lambda ∈ Set.Ioo (0 : ℝ) 1 ∧
      kanadeJ * m19Lambda / m19Eta ∈ Set.Ioo (0 : ℝ) 1 ∧
      m19Eta ^ 3 / m19Lambda ∈ Set.Ioo (0 : ℝ) 1 ∧
      kanadeAlpha ∈ Set.Ioo (0 : ℝ) 1 ∧
      m19Eta ^ 4 / kanadeJ ^ 2 ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := m19_fiveTerm_inputs_bounds
  have sub : ∀ {x : ℝ}, x ∈ Set.Ioo (0.051 : ℝ) 0.968 → x ∈ Set.Ioo (0 : ℝ) 1 :=
    fun hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨hj0, hj1⟩ := kanadeJ_bounds
  obtain ⟨he0, he1⟩ := m19_eta_bounds
  obtain ⟨hl0, hl1⟩ := m19_lam_bounds
  have hj_pos : 0 < kanadeJ := by linarith
  have he_pos : 0 < m19Eta := by linarith
  have hl_pos : 0 < m19Lambda := by linarith
  have hj2_pos : 0 < kanadeJ ^ 2 := sq_pos_of_pos hj_pos
  have hj2_lt : kanadeJ ^ 2 < 1 := by nlinarith
  have he2_pos : 0 < m19Eta ^ 2 := sq_pos_of_pos he_pos
  have he2_lt : m19Eta ^ 2 < 1 := by nlinarith
  have he3_pos : 0 < m19Eta ^ 3 := pow_pos he_pos 3
  have he3_lt : m19Eta ^ 3 < 0.042 := by nlinarith
  have he4_pos : 0 < m19Eta ^ 4 := pow_pos he_pos 4
  have he4_lt : m19Eta ^ 4 < 0.015 := by nlinarith
  refine ⟨sub h1, sub h2, sub h3, sub h4, sub h5, sub h6, sub h7, sub h8, sub h9, sub h10,
    sub h11, sub h12, sub h13, ⟨he2_pos, he2_lt⟩, ⟨?_, ?_⟩, ⟨hj2_pos, hj2_lt⟩, ⟨?_, ?_⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · positivity
  · rw [div_lt_iff₀ hl_pos]; nlinarith
  · positivity
  · rw [div_lt_iff₀ hj_pos]; nlinarith
  · positivity
  · rw [div_lt_iff₀ hj_pos]; nlinarith
  · positivity
  · rw [div_lt_iff₀ he_pos]; nlinarith
  · positivity
  · nlinarith
  · positivity
  · rw [div_lt_iff₀ he_pos]; nlinarith
  · positivity
  · rw [div_lt_iff₀ hl_pos]; nlinarith
  · rw [m19_alpha_eq]; positivity
  · rw [m19_alpha_eq]; nlinarith
  · positivity
  · rw [div_lt_iff₀ hj2_pos]; nlinarith

/-! ### Lemma 9: The $m = 19$ Five-Term Array (`\label{lem:m19array}`, `main.tex:605-651`) -/

private lemma m19_prod_lt_one {a b : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) : a * b < 1 :=
  (mul_le_of_le_one_right ha.1.le hb.2.le).trans_lt ha.2

/-- Five-term identity $F_1$:
$\mathrm{L}(\lambda / j) + \mathrm{L}(j) = 2\,\mathrm{L}(\lambda) + \mathrm{L}(\eta)$. -/
theorem m19_F1 :
    rogersDilog (m19Lambda / kanadeJ) + rogersDilog kanadeJ =
      2 * rogersDilog m19Lambda + rogersDilog m19Eta := by
  obtain ⟨h1, h2, _⟩ := m19_all_args_mem_Ioo
  have hj := m19_j_ne
  have hft : rogersDilog (m19Lambda / kanadeJ) + rogersDilog kanadeJ =
      rogersDilog m19Lambda + rogersDilog m19Lambda + rogersDilog m19Eta := by
    refine rogersDilog_five_term_of_eq h1.1.le h1.2.le h2.1.le h2.2.le
      (m19_prod_lt_one h1 h2) ?_ ?_ ?_
    · field_simp
    · rw [m19_lam_eq]; field_simp; ring
    · rw [m19Eta_def, m19_lam_eq]; field_simp; ring
  linarith

/-- Five-term identity $F_2$:
$\mathrm{L}(\eta / j) + \mathrm{L}(j\eta) = \mathrm{L}(\lambda) + 2\,\mathrm{L}(\eta^2)$. -/
theorem m19_F2 :
    rogersDilog (m19Eta / kanadeJ) + rogersDilog (kanadeJ * m19Eta) =
      rogersDilog m19Lambda + 2 * rogersDilog (m19Eta ^ 2) := by
  obtain ⟨_, _, h3, h4, _⟩ := m19_all_args_mem_Ioo
  have hj := m19_j_ne
  have hcub := kanadeJ_cubic_app
  have hft : rogersDilog (m19Eta / kanadeJ) + rogersDilog (kanadeJ * m19Eta) =
      rogersDilog (m19Eta ^ 2) + rogersDilog m19Lambda + rogersDilog (m19Eta ^ 2) := by
    refine rogersDilog_five_term_of_eq h3.1.le h3.2.le h4.1.le h4.2.le
      (m19_prod_lt_one h3 h4) ?_ ?_ ?_
    · field_simp
    · field_simp; rw [m19Eta_def, m19_lam_poly]
      linear_combination (kanadeJ ^ 2 - 2 * kanadeJ + 1) * hcub
    · field_simp; rw [m19Eta_def]; linear_combination (kanadeJ - 1) * hcub
  linarith

/-- Five-term identity $F_3$:
$\mathrm{L}(\eta / \lambda) + \mathrm{L}(\eta) =
\mathrm{L}(\eta^2 / \lambda) + \mathrm{L}(j) + \mathrm{L}(\eta^2)$. -/
theorem m19_F3 :
    rogersDilog (m19Eta / m19Lambda) + rogersDilog m19Eta =
      rogersDilog (m19Eta ^ 2 / m19Lambda) + rogersDilog kanadeJ + rogersDilog (m19Eta ^ 2) := by
  obtain ⟨_, _, _, _, h5, h6, _⟩ := m19_all_args_mem_Ioo
  have hl := m19_lam_ne
  refine rogersDilog_five_term_of_eq h5.1.le h5.2.le h6.1.le h6.2.le
    (m19_prod_lt_one h5 h6) ?_ ?_ ?_
  · field_simp
  · field_simp; rw [m19Eta_def, m19_lam_poly]; ring
  · field_simp; rw [m19Eta_def, m19_lam_poly]; ring

/-- Five-term identity $F_4$:
$\mathrm{L}(\eta / j^2) + \mathrm{L}(j^3 / \eta) =
\mathrm{L}(j) + \mathrm{L}(\lambda) + \mathrm{L}(j^2)$. -/
theorem m19_F4 :
    rogersDilog (m19Eta / kanadeJ ^ 2) + rogersDilog (kanadeJ ^ 3 / m19Eta) =
      rogersDilog kanadeJ + rogersDilog m19Lambda + rogersDilog (kanadeJ ^ 2) := by
  obtain ⟨_, _, _, _, _, _, h7, h8, _⟩ := m19_all_args_mem_Ioo
  have hj := m19_j_ne
  have he := m19_eta_ne
  have hcub := kanadeJ_cubic_app
  refine rogersDilog_five_term_of_eq h7.1.le h7.2.le h8.1.le h8.2.le
    (m19_prod_lt_one h7 h8) ?_ ?_ ?_
  · field_simp
  · field_simp; rw [m19Eta_def, m19_lam_poly]
    linear_combination (kanadeJ ^ 2 - kanadeJ + 1) * hcub
  · field_simp; rw [m19Eta_def]; linear_combination -hcub

/-- Five-term identity $F_5$:
$\mathrm{L}(\lambda / j) + \mathrm{L}(j^2 / \lambda) =
\mathrm{L}(j) + \mathrm{L}(\eta^2 / j) + \mathrm{L}(\eta / \lambda)$. -/
theorem m19_F5 :
    rogersDilog (m19Lambda / kanadeJ) + rogersDilog (kanadeJ ^ 2 / m19Lambda) =
      rogersDilog kanadeJ + rogersDilog (m19Eta ^ 2 / kanadeJ) +
        rogersDilog (m19Eta / m19Lambda) := by
  obtain ⟨h1, _, _, _, _, _, _, _, h9, _⟩ := m19_all_args_mem_Ioo
  have hj := m19_j_ne
  have hl := m19_lam_ne
  have hcub := kanadeJ_cubic_app
  refine rogersDilog_five_term_of_eq h1.1.le h1.2.le h9.1.le h9.2.le
    (m19_prod_lt_one h1 h9) ?_ ?_ ?_
  · field_simp
  · field_simp; rw [m19Eta_def, m19_lam_poly]; linear_combination hcub
  · field_simp; rw [m19Eta_def, m19_lam_poly]; linear_combination -hcub

/-- Five-term identity $F_6$:
$\mathrm{L}(\eta^2 / (j\lambda)) + \mathrm{L}(\lambda) =
\mathrm{L}(\eta^2 / j) + \mathrm{L}(\eta^2 / \lambda) + \mathrm{L}(\eta)$. -/
theorem m19_F6 :
    rogersDilog (m19Eta ^ 2 / (kanadeJ * m19Lambda)) + rogersDilog m19Lambda =
      rogersDilog (m19Eta ^ 2 / kanadeJ) + rogersDilog (m19Eta ^ 2 / m19Lambda) +
        rogersDilog m19Eta := by
  obtain ⟨_, _, _, _, _, _, _, _, _, h10, h11, _⟩ := m19_all_args_mem_Ioo
  have hj := m19_j_ne
  have hl := m19_lam_ne
  refine rogersDilog_five_term_of_eq h10.1.le h10.2.le h11.1.le h11.2.le
    (m19_prod_lt_one h10 h11) ?_ ?_ ?_
  · field_simp
  · field_simp; rw [m19Eta_def, m19_lam_poly]; ring
  · field_simp; rw [m19Eta_def, m19_lam_poly]; ring

/-- Duplication identity $F_7$:
$2\,\mathrm{L}(j) = \mathrm{L}(j^2) + 2\,\mathrm{L}(\eta^2 / (j\lambda))$. -/
theorem m19_F7 :
    2 * rogersDilog kanadeJ =
      rogersDilog (kanadeJ ^ 2) + 2 * rogersDilog (m19Eta ^ 2 / (kanadeJ * m19Lambda)) := by
  obtain ⟨_, h2, _⟩ := m19_all_args_mem_Ioo
  have hj := m19_j_ne
  have hl := m19_lam_ne
  have hcub := kanadeJ_cubic_app
  have hdup := rogersDilog_sq_of_eq (t₂ := m19Eta ^ 2 / (kanadeJ * m19Lambda))
    h2.1.le h2.2.le rfl (by
      field_simp; rw [m19Eta_def, m19_lam_poly]; linear_combination (kanadeJ - 1) * hcub)
  linarith

/-- Five-term identity $F_8$:
$\mathrm{L}(\lambda / j) + \mathrm{L}(\lambda) =
\mathrm{L}(\lambda^2 / j) + \mathrm{L}(j^2 \lambda / \eta) + \mathrm{L}(j^2 \lambda)$. -/
theorem m19_F8 :
    rogersDilog (m19Lambda / kanadeJ) + rogersDilog m19Lambda =
      rogersDilog (m19Lambda ^ 2 / kanadeJ) + rogersDilog (kanadeJ ^ 2 * m19Lambda / m19Eta) +
        rogersDilog (kanadeJ ^ 2 * m19Lambda) := by
  obtain ⟨h1, _, _, _, _, _, _, _, _, _, h11, _⟩ := m19_all_args_mem_Ioo
  have hj := m19_j_ne
  have he := m19_eta_ne
  have hcub := kanadeJ_cubic_app
  refine rogersDilog_five_term_of_eq h1.1.le h1.2.le h11.1.le h11.2.le
    (m19_prod_lt_one h1 h11) ?_ ?_ ?_
  · field_simp
  · field_simp; rw [m19Eta_def, m19_lam_poly]
    linear_combination (kanadeJ ^ 5 - 6 * kanadeJ ^ 4 + 15 * kanadeJ ^ 3 - 19 * kanadeJ ^ 2 +
      11 * kanadeJ - 2) * hcub
  · field_simp; rw [m19_lam_poly]
    linear_combination (kanadeJ ^ 5 - 6 * kanadeJ ^ 4 + 15 * kanadeJ ^ 3 - 20 * kanadeJ ^ 2 +
      14 * kanadeJ - 4) * hcub

/-- Duplication identity $F_9$:
$2\,\mathrm{L}(j\eta) = \mathrm{L}(j^2 \eta^2) + 2\,\mathrm{L}(\eta^2 / j)$. -/
theorem m19_F9 :
    2 * rogersDilog (kanadeJ * m19Eta) =
      rogersDilog (kanadeJ ^ 2 * m19Eta ^ 2) + 2 * rogersDilog (m19Eta ^ 2 / kanadeJ) := by
  obtain ⟨_, _, _, h4, _⟩ := m19_all_args_mem_Ioo
  have hj := m19_j_ne
  have hcub := kanadeJ_cubic_app
  have hdup := rogersDilog_sq_of_eq (t₁ := kanadeJ ^ 2 * m19Eta ^ 2)
    (t₂ := m19Eta ^ 2 / kanadeJ) h4.1.le h4.2.le (by ring) (by
      field_simp; rw [m19Eta_def]; linear_combination (kanadeJ - 1) * hcub)
  linarith

/-- Five-term identity $F_{10}$:
$\mathrm{L}(\lambda^2 / (j\eta)) + \mathrm{L}(\eta / \lambda) =
\mathrm{L}(\lambda / j) + \mathrm{L}(j\lambda / \eta) + \mathrm{L}(\eta^3 / \lambda)$. -/
theorem m19_F10 :
    rogersDilog (m19Lambda ^ 2 / (kanadeJ * m19Eta)) + rogersDilog (m19Eta / m19Lambda) =
      rogersDilog (m19Lambda / kanadeJ) + rogersDilog (kanadeJ * m19Lambda / m19Eta) +
        rogersDilog (m19Eta ^ 3 / m19Lambda) := by
  obtain ⟨_, _, _, _, h5, _, _, _, _, _, _, h12, _⟩ := m19_all_args_mem_Ioo
  have hj := m19_j_ne
  have he := m19_eta_ne
  have hl := m19_lam_ne
  have hcub := kanadeJ_cubic_app
  refine rogersDilog_five_term_of_eq h12.1.le h12.2.le h5.1.le h5.2.le
    (m19_prod_lt_one h12 h5) ?_ ?_ ?_
  · field_simp
  · field_simp; rw [m19Eta_def, m19_lam_poly]; linear_combination hcub
  · field_simp; rw [m19Eta_def, m19_lam_poly]
    linear_combination (-kanadeJ ^ 2 + 3 * kanadeJ - 2) * hcub

/-- Five-term identity $F_{11}$:
$\mathrm{L}(\eta) + \mathrm{L}(j^2 \eta^2) =
\mathrm{L}(\alpha) + \mathrm{L}(\lambda^2 / j) + \mathrm{L}(\eta^4 / j^2)$. -/
theorem m19_F11 :
    rogersDilog m19Eta + rogersDilog (kanadeJ ^ 2 * m19Eta ^ 2) =
      rogersDilog kanadeAlpha + rogersDilog (m19Lambda ^ 2 / kanadeJ) +
        rogersDilog (m19Eta ^ 4 / kanadeJ ^ 2) := by
  obtain ⟨_, _, _, _, _, h6, _, _, _, _, _, _, h13, _⟩ := m19_all_args_mem_Ioo
  have hj := m19_j_ne
  have hcub := kanadeJ_cubic_app
  refine rogersDilog_five_term_of_eq h6.1.le h6.2.le h13.1.le h13.2.le
    (m19_prod_lt_one h6 h13) ?_ ?_ ?_
  · rw [m19_alpha_eq]; ring
  · field_simp; rw [m19_alpha_eq, m19Eta_def, m19_lam_poly]
    linear_combination (-kanadeJ ^ 6 + 6 * kanadeJ ^ 5 - 16 * kanadeJ ^ 4 + 24 * kanadeJ ^ 3 -
      22 * kanadeJ ^ 2 + 13 * kanadeJ - 4) * hcub
  · field_simp; rw [m19_alpha_eq, m19Eta_def]
    linear_combination (-kanadeJ ^ 6 + 4 * kanadeJ ^ 5 - 8 * kanadeJ ^ 4 + 10 * kanadeJ ^ 3 -
      8 * kanadeJ ^ 2 + 4 * kanadeJ - 1) * hcub

/-- Bundled statement of Lemma 9: the eleven five-term and duplication
identities $F_1,\dots,F_{11}$. -/
theorem m19_five_term_array :
    (rogersDilog (m19Lambda / kanadeJ) + rogersDilog kanadeJ =
      2 * rogersDilog m19Lambda + rogersDilog m19Eta) ∧
    (rogersDilog (m19Eta / kanadeJ) + rogersDilog (kanadeJ * m19Eta) =
      rogersDilog m19Lambda + 2 * rogersDilog (m19Eta ^ 2)) ∧
    (rogersDilog (m19Eta / m19Lambda) + rogersDilog m19Eta =
      rogersDilog (m19Eta ^ 2 / m19Lambda) + rogersDilog kanadeJ + rogersDilog (m19Eta ^ 2)) ∧
    (rogersDilog (m19Eta / kanadeJ ^ 2) + rogersDilog (kanadeJ ^ 3 / m19Eta) =
      rogersDilog kanadeJ + rogersDilog m19Lambda + rogersDilog (kanadeJ ^ 2)) ∧
    (rogersDilog (m19Lambda / kanadeJ) + rogersDilog (kanadeJ ^ 2 / m19Lambda) =
      rogersDilog kanadeJ + rogersDilog (m19Eta ^ 2 / kanadeJ) +
        rogersDilog (m19Eta / m19Lambda)) ∧
    (rogersDilog (m19Eta ^ 2 / (kanadeJ * m19Lambda)) + rogersDilog m19Lambda =
      rogersDilog (m19Eta ^ 2 / kanadeJ) + rogersDilog (m19Eta ^ 2 / m19Lambda) +
        rogersDilog m19Eta) ∧
    (2 * rogersDilog kanadeJ =
      rogersDilog (kanadeJ ^ 2) + 2 * rogersDilog (m19Eta ^ 2 / (kanadeJ * m19Lambda))) ∧
    (rogersDilog (m19Lambda / kanadeJ) + rogersDilog m19Lambda =
      rogersDilog (m19Lambda ^ 2 / kanadeJ) + rogersDilog (kanadeJ ^ 2 * m19Lambda / m19Eta) +
        rogersDilog (kanadeJ ^ 2 * m19Lambda)) ∧
    (2 * rogersDilog (kanadeJ * m19Eta) =
      rogersDilog (kanadeJ ^ 2 * m19Eta ^ 2) + 2 * rogersDilog (m19Eta ^ 2 / kanadeJ)) ∧
    (rogersDilog (m19Lambda ^ 2 / (kanadeJ * m19Eta)) + rogersDilog (m19Eta / m19Lambda) =
      rogersDilog (m19Lambda / kanadeJ) + rogersDilog (kanadeJ * m19Lambda / m19Eta) +
        rogersDilog (m19Eta ^ 3 / m19Lambda)) ∧
    (rogersDilog m19Eta + rogersDilog (kanadeJ ^ 2 * m19Eta ^ 2) =
      rogersDilog kanadeAlpha + rogersDilog (m19Lambda ^ 2 / kanadeJ) +
        rogersDilog (m19Eta ^ 4 / kanadeJ ^ 2)) :=
  ⟨m19_F1, m19_F2, m19_F3, m19_F4, m19_F5, m19_F6, m19_F7, m19_F8, m19_F9, m19_F10, m19_F11⟩

/-! ### Lemma 10: Complementary Pair Table (`\label{lem:m19pairs}`, `main.tex:656-716`) -/

/-- Exact rational algebraic difference formulas $\Delta_1,\dots,\Delta_9$ for the nine
complementary rows of Lemma 10 (`main.tex:702-713`). -/
theorem m19_delta_identities {t : ℝ} (ht0 : t ≠ 0) (ht1 : t - 1 ≠ 0) (ht2 : 2 * t - 1 ≠ 0) :
    ((1 - t) / t ^ 2 + (1 - t) ^ 2 / t - 1 = (t ^ 3 - 3 * t ^ 2 + 1) / t ^ 2) ∧
      ((1 - t) ^ 4 / t ^ 2 + (2 - t⁻¹) ^ 2 / (t * (1 - t)) - 1 =
        (t ^ 3 - 3 * t ^ 2 + 1) * (t ^ 3 - 2 * t ^ 2 + 3 * t - 1) / (t ^ 3 * (t - 1))) ∧
      ((1 - t) / t + (2 - t⁻¹) - 1 = 0) ∧
      ((1 - t) / (2 - t⁻¹) + (1 - t) ^ 2 / (2 - t⁻¹) - 1 = (t ^ 3 - 3 * t ^ 2 + 1) / (2 * t - 1)) ∧
      ((1 - t) + t - 1 = 0) ∧
      ((1 - t) ^ 2 + t * (2 - t⁻¹) / (1 - t) - 1 = (t ^ 3 - 3 * t ^ 2 + 1) / (t - 1)) ∧
      ((1 - t) ^ 3 / (2 - t⁻¹) + t ^ 2 / (2 - t⁻¹) - 1 =
        -((t - 1) * (t ^ 3 - 3 * t ^ 2 + 1) / (2 * t - 1))) ∧
      (t ^ 2 * (2 - t⁻¹) / (1 - t) + t ^ 2 - 1 = (t ^ 3 - 3 * t ^ 2 + 1) / (t - 1)) ∧
      (t ^ 2 * (2 - t⁻¹) + t ^ 3 / (1 - t) - 1 = (t ^ 3 - 3 * t ^ 2 + 1) / (t - 1)) := by
  have ht1' : 1 - t ≠ 0 := by intro h; apply ht1; linarith
  have ht2' : t * 2 - 1 ≠ 0 := by intro h; apply ht2; linarith
  have hlam_eq : 2 - t⁻¹ = (2 * t - 1) / t := by field_simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · (try simp only [hlam_eq]); field_simp; ring

private lemma m19_reflection_of_sum_eq_one {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hsum : u + v - 1 = 0) :
    rogersDilog u + rogersDilog v - rogersDilog 1 = 0 := by
  have hv : v = 1 - u := by linarith
  rw [hv]
  linarith [rogersDilog_reflection hu0 hu1]

private lemma m19_j_sub_one_ne : kanadeJ - 1 ≠ 0 := by linarith [kanadeJ_bounds.2]

/-- Complementary reflection identity $R_1$ (`\eqref{eq:Ri}`):
$\mathrm{L}(\eta / j^2) + \mathrm{L}(\eta^2 / j) - \mathrm{L}(1) = 0$. -/
theorem m19_R1 :
    rogersDilog (m19Eta / kanadeJ ^ 2) + rogersDilog (m19Eta ^ 2 / kanadeJ) -
      rogersDilog 1 = 0 := by
  obtain ⟨_, _, _, _, _, _, h7, _⟩ := m19_all_args_mem_Ioo
  have hδ := (m19_delta_identities m19_j_ne m19_j_sub_one_ne m19_two_j_sub_one_ne).1
  rw [kanadeJ_cubic_app, zero_div] at hδ
  exact m19_reflection_of_sum_eq_one h7.1.le h7.2.le (by simpa only [m19Eta_def] using hδ)

/-- Complementary reflection identity $R_2$ (`\eqref{eq:Ri}`):
$\mathrm{L}(\eta^4 / j^2) + \mathrm{L}(\lambda^2 / (j\eta)) - \mathrm{L}(1) = 0$. -/
theorem m19_R2 :
    rogersDilog (m19Eta ^ 4 / kanadeJ ^ 2) + rogersDilog (m19Lambda ^ 2 / (kanadeJ * m19Eta)) -
      rogersDilog 1 = 0 := by
  have harg := m19_all_args_mem_Ioo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hδ := (m19_delta_identities m19_j_ne m19_j_sub_one_ne m19_two_j_sub_one_ne).2.1
  rw [kanadeJ_cubic_app, zero_mul, zero_div] at hδ
  exact m19_reflection_of_sum_eq_one harg.1.le harg.2.le
    (by simpa only [m19Eta_def, m19Lambda_def] using hδ)

/-- Complementary reflection identity $R_3$ (`\eqref{eq:Ri}`):
$\mathrm{L}(\eta / j) + \mathrm{L}(\lambda) - \mathrm{L}(1) = 0$. -/
theorem m19_R3 :
    rogersDilog (m19Eta / kanadeJ) + rogersDilog m19Lambda - rogersDilog 1 = 0 := by
  obtain ⟨_, _, h3, _⟩ := m19_all_args_mem_Ioo
  have hδ := (m19_delta_identities m19_j_ne m19_j_sub_one_ne m19_two_j_sub_one_ne).2.2.1
  exact m19_reflection_of_sum_eq_one h3.1.le h3.2.le
    (by simpa only [m19Eta_def, m19Lambda_def] using hδ)

/-- Complementary reflection identity $R_4$ (`\eqref{eq:Ri}`):
$\mathrm{L}(\eta / \lambda) + \mathrm{L}(\eta^2 / \lambda) - \mathrm{L}(1) = 0$. -/
theorem m19_R4 :
    rogersDilog (m19Eta / m19Lambda) + rogersDilog (m19Eta ^ 2 / m19Lambda) -
      rogersDilog 1 = 0 := by
  obtain ⟨_, _, _, _, h5, _⟩ := m19_all_args_mem_Ioo
  have hδ := (m19_delta_identities m19_j_ne m19_j_sub_one_ne m19_two_j_sub_one_ne).2.2.2.1
  rw [kanadeJ_cubic_app, zero_div] at hδ
  exact m19_reflection_of_sum_eq_one h5.1.le h5.2.le
    (by simpa only [m19Eta_def, m19Lambda_def] using hδ)

/-- Complementary reflection identity $R_5$ (`\eqref{eq:Ri}`):
$\mathrm{L}(\eta) + \mathrm{L}(j) - \mathrm{L}(1) = 0$. -/
theorem m19_R5 :
    rogersDilog m19Eta + rogersDilog kanadeJ - rogersDilog 1 = 0 := by
  obtain ⟨_, _, _, _, _, h6, _⟩ := m19_all_args_mem_Ioo
  have hδ := (m19_delta_identities m19_j_ne m19_j_sub_one_ne m19_two_j_sub_one_ne).2.2.2.2.1
  exact m19_reflection_of_sum_eq_one h6.1.le h6.2.le (by simpa only [m19Eta_def] using hδ)

/-- Complementary reflection identity $R_6$ (`\eqref{eq:Ri}`):
$\mathrm{L}(\eta^2) + \mathrm{L}(j\lambda / \eta) - \mathrm{L}(1) = 0$. -/
theorem m19_R6 :
    rogersDilog (m19Eta ^ 2) + rogersDilog (kanadeJ * m19Lambda / m19Eta) - rogersDilog 1 = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h14, _⟩ := m19_all_args_mem_Ioo
  have hδ := (m19_delta_identities m19_j_ne m19_j_sub_one_ne m19_two_j_sub_one_ne).2.2.2.2.2.1
  rw [kanadeJ_cubic_app, zero_div] at hδ
  exact m19_reflection_of_sum_eq_one h14.1.le h14.2.le
    (by simpa only [m19Eta_def, m19Lambda_def] using hδ)

/-- Complementary reflection identity $R_7$ (`\eqref{eq:Ri}`):
$\mathrm{L}(\eta^3 / \lambda) + \mathrm{L}(j^2 / \lambda) - \mathrm{L}(1) = 0$. -/
theorem m19_R7 :
    rogersDilog (m19Eta ^ 3 / m19Lambda) + rogersDilog (kanadeJ ^ 2 / m19Lambda) -
      rogersDilog 1 = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h22, _⟩ :=
    m19_all_args_mem_Ioo
  have hδ :=
    (m19_delta_identities m19_j_ne m19_j_sub_one_ne m19_two_j_sub_one_ne).2.2.2.2.2.2.1
  rw [kanadeJ_cubic_app, mul_zero, zero_div, neg_zero] at hδ
  exact m19_reflection_of_sum_eq_one h22.1.le h22.2.le
    (by simpa only [m19Eta_def, m19Lambda_def] using hδ)

/-- Complementary reflection identity $R_8$ (`\eqref{eq:Ri}`):
$\mathrm{L}(j^2 \lambda / \eta) + \mathrm{L}(j^2) - \mathrm{L}(1) = 0$. -/
theorem m19_R8 :
    rogersDilog (kanadeJ ^ 2 * m19Lambda / m19Eta) + rogersDilog (kanadeJ ^ 2) -
      rogersDilog 1 = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h19, _⟩ := m19_all_args_mem_Ioo
  have hδ :=
    (m19_delta_identities m19_j_ne m19_j_sub_one_ne m19_two_j_sub_one_ne).2.2.2.2.2.2.2.1
  rw [kanadeJ_cubic_app, zero_div] at hδ
  exact m19_reflection_of_sum_eq_one h19.1.le h19.2.le
    (by simpa only [m19Eta_def, m19Lambda_def] using hδ)

/-- Complementary reflection identity $R_9$ (`\eqref{eq:Ri}`):
$\mathrm{L}(j^2 \lambda) + \mathrm{L}(j^3 / \eta) - \mathrm{L}(1) = 0$. -/
theorem m19_R9 :
    rogersDilog (kanadeJ ^ 2 * m19Lambda) + rogersDilog (kanadeJ ^ 3 / m19Eta) -
      rogersDilog 1 = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h20, _⟩ := m19_all_args_mem_Ioo
  have hδ :=
    (m19_delta_identities m19_j_ne m19_j_sub_one_ne m19_two_j_sub_one_ne).2.2.2.2.2.2.2.2
  rw [kanadeJ_cubic_app, zero_div] at hδ
  exact m19_reflection_of_sum_eq_one h20.1.le h20.2.le
    (by simpa only [m19Eta_def, m19Lambda_def] using hδ)

/-- Bundled statement of Lemma 10: the nine complementary reflection
identities $R_1,\dots,R_9$ (`\eqref{eq:Ri}`). -/
theorem m19_complementary_pair_table :
    (rogersDilog (m19Eta / kanadeJ ^ 2) + rogersDilog (m19Eta ^ 2 / kanadeJ) -
      rogersDilog 1 = 0) ∧
    (rogersDilog (m19Eta ^ 4 / kanadeJ ^ 2) + rogersDilog (m19Lambda ^ 2 / (kanadeJ * m19Eta)) -
      rogersDilog 1 = 0) ∧
    (rogersDilog (m19Eta / kanadeJ) + rogersDilog m19Lambda - rogersDilog 1 = 0) ∧
    (rogersDilog (m19Eta / m19Lambda) + rogersDilog (m19Eta ^ 2 / m19Lambda) -
      rogersDilog 1 = 0) ∧
    (rogersDilog m19Eta + rogersDilog kanadeJ - rogersDilog 1 = 0) ∧
    (rogersDilog (m19Eta ^ 2) + rogersDilog (kanadeJ * m19Lambda / m19Eta) - rogersDilog 1 = 0) ∧
    (rogersDilog (m19Eta ^ 3 / m19Lambda) + rogersDilog (kanadeJ ^ 2 / m19Lambda) -
      rogersDilog 1 = 0) ∧
    (rogersDilog (kanadeJ ^ 2 * m19Lambda / m19Eta) + rogersDilog (kanadeJ ^ 2) -
      rogersDilog 1 = 0) ∧
    (rogersDilog (kanadeJ ^ 2 * m19Lambda) + rogersDilog (kanadeJ ^ 3 / m19Eta) -
      rogersDilog 1 = 0) :=
  ⟨m19_R1, m19_R2, m19_R3, m19_R4, m19_R5, m19_R6, m19_R7, m19_R8, m19_R9⟩

/-! ### Cancellation Combination (`main.tex:718-759`) -/

/-- First vanishing linear combination $\Sigma_F = 0$ (`\eqref{eq:m19SigmaF}`). -/
theorem m19_sigmaF :
    10 * rogersDilog kanadeJ + 2 * rogersDilog m19Lambda - 9 * rogersDilog m19Eta +
      2 * rogersDilog (m19Eta / kanadeJ) - rogersDilog (m19Eta ^ 2) -
      rogersDilog (m19Eta / m19Lambda) - rogersDilog (m19Eta ^ 2 / m19Lambda) -
      rogersDilog (m19Eta / kanadeJ ^ 2) - rogersDilog (kanadeJ ^ 3 / m19Eta) -
      rogersDilog (kanadeJ ^ 2) - rogersDilog (kanadeJ ^ 2 / m19Lambda) -
      rogersDilog (m19Eta ^ 2 / kanadeJ) -
      rogersDilog (kanadeJ ^ 2 * m19Lambda / m19Eta) -
      rogersDilog (kanadeJ ^ 2 * m19Lambda) +
      rogersDilog (m19Lambda ^ 2 / (kanadeJ * m19Eta)) -
      rogersDilog (kanadeJ * m19Lambda / m19Eta) -
      rogersDilog (m19Eta ^ 3 / m19Lambda) +
      rogersDilog kanadeAlpha + rogersDilog (m19Eta ^ 4 / kanadeJ ^ 2) = 0 := by
  linear_combination m19_F1 + 2 * m19_F2 - 3 * m19_F3 - m19_F4 - m19_F5 + 4 * m19_F6 +
    2 * m19_F7 + m19_F8 - m19_F9 + m19_F10 - m19_F11

/-- Second vanishing linear combination $\Sigma_R = 0$ (`\eqref{eq:m19SigmaR}`). -/
theorem m19_sigmaR :
    rogersDilog (m19Eta / kanadeJ ^ 2) + rogersDilog (m19Eta ^ 2 / kanadeJ) -
      rogersDilog (m19Eta ^ 4 / kanadeJ ^ 2) -
      rogersDilog (m19Lambda ^ 2 / (kanadeJ * m19Eta)) -
      2 * rogersDilog (m19Eta / kanadeJ) - 2 * rogersDilog m19Lambda +
      rogersDilog (m19Eta / m19Lambda) + rogersDilog (m19Eta ^ 2 / m19Lambda) +
      9 * rogersDilog m19Eta + 9 * rogersDilog kanadeJ + rogersDilog (m19Eta ^ 2) +
      rogersDilog (kanadeJ * m19Lambda / m19Eta) + rogersDilog (m19Eta ^ 3 / m19Lambda) +
      rogersDilog (kanadeJ ^ 2 / m19Lambda) +
      rogersDilog (kanadeJ ^ 2 * m19Lambda / m19Eta) + rogersDilog (kanadeJ ^ 2) +
      rogersDilog (kanadeJ ^ 2 * m19Lambda) + rogersDilog (kanadeJ ^ 3 / m19Eta) -
      12 * rogersDilog 1 = 0 := by
  linear_combination m19_R1 - m19_R2 - 2 * m19_R3 + m19_R4 + 9 * m19_R5 + m19_R6 + m19_R7 +
    m19_R8 + m19_R9

/-- Final cancellation identity $\Sigma_F + \Sigma_R =
19\,\mathrm{L}(j) + \mathrm{L}(\alpha) - 12\,\mathrm{L}(1) = 0$ (`\eqref{eq:m19finalcancel}`). -/
theorem m19_sigmaF_add_sigmaR :
    19 * rogersDilog kanadeJ + rogersDilog kanadeAlpha - 12 * rogersDilog 1 = 0 := by
  linear_combination m19_sigmaF + m19_sigmaR

/-- Weight-$19$ Rogers dilogarithm identity proved via the Appendix A five-term certificate:
$19\,\mathrm{L}(j) + \mathrm{L}(\alpha) =
  2\pi^2$ (`main.tex:757`, proving Theorem `\ref{thm:m19}`). -/
theorem m19_appendix_identity :
    19 * rogersDilog kanadeJ + rogersDilog kanadeAlpha = 2 * Real.pi ^ 2 := by
  have h := m19_sigmaF_add_sigmaR
  rw [rogersDilog_one] at h
  linarith

end Papers.arxiv_2603_00836
