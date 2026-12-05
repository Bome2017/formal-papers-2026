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

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of Kanade's Conjecture (`arXiv:2603.00836v3`, Sections 1–2)

This module formalizes Sections 1–2 of Cetin Hakimoglu-Brown, *On a conjecture due to Kanade
related to Nahm sums* (`arXiv:2603.00836v3`, `main.tex`), proved
under standard Lean axioms:

* the algebraic and trigonometric setup (`\eqref{eq:xyz}`, `\eqref{eq:aux}`, `\eqref{eq:Qdef}`,
  `\eqref{eq:jbeta}`, `\eqref{eq:jcubic}`) for $x = \frac{1}{2}\sec(\pi/9)$,
  $y = j = \frac{1}{1+x} = \frac{1}{2}\sec(2\pi/9)$, $z = \frac{x}{1+x} = 1 - y$,
  $a = \frac{1}{x+2}$, $b = \beta = \frac{x^2}{1+x}$, $c = \frac{1}{x(x+2)}$,
  $h = \frac{x}{1+2x}$, $Q_1 = y$, and $Q_2^3 = 1 - b$;
* Kirillov's seven-equation five-term and duplication array (`\eqref{eq:k12}`–`\eqref{eq:k18}`)
  and the explicit elimination of $a, a^2, c, c^2, h$ yielding `\eqref{eq:reduced1}` and
  `\eqref{eq:reduced2}`;
* an unconditional proof of Loxton's $\pi/9$ identity (`\eqref{eq:loxton}`)
  $\mathrm{L}(x^3) - 3\mathrm{L}(x^2) - 3\mathrm{L}(x) = -\frac{7}{3}\mathrm{L}(1) =
  -\frac{7\pi^2}{18}$;
* the proof of Kanade's conjecture (`\eqref{eq:kanade}`):
  $$\mathrm{L}(Q_1) + \frac{1}{3}\,\mathrm{L}(Q_2^3) = \frac{4\pi^2}{27},$$
  and its equivalent $(j, \beta)$ form $3\mathrm{L}(j) - \mathrm{L}(\beta) = \frac{5\pi^2}{18}$
  (`\eqref{eq:jbetaid}`).

## Main declarations

* `Papers.arxiv_2603_00836.kanadeX_mem_Ioo`, `Papers.arxiv_2603_00836.kanadeX_cubic`,
  `Papers.arxiv_2603_00836.kanadeY_eq_half_sec`, `Papers.arxiv_2603_00836.kanadeJ_eq_kanadeY`,
  `Papers.arxiv_2603_00836.kanadeJ_cubic`, `Papers.arxiv_2603_00836.kanadeJ_unique_Ioo`,
  `Papers.arxiv_2603_00836.kanadeParams_mem_Ioo`
* `Papers.arxiv_2603_00836.kanadeQ₁_eq_kanadeY`,
  `Papers.arxiv_2603_00836.kanadeQ₂_cube_eq_quad`,
  `Papers.arxiv_2603_00836.kanadeQ₂_cube_eq_one_sub_kanadeB`,
  `Papers.arxiv_2603_00836.kanadeQ₂_mem_Ioo`,
  `Papers.arxiv_2603_00836.existsUnique_kanadeQ₂`
* `Papers.arxiv_2603_00836.kanade_rel_k12`–`Papers.arxiv_2603_00836.kanade_rel_k18`,
  `Papers.arxiv_2603_00836.kirillov_five_term_array`
* `Papers.arxiv_2603_00836.kanade_reduced_eq1`,
  `Papers.arxiv_2603_00836.kanade_reduced_eq2`,
  `Papers.arxiv_2603_00836.loxton_pi_div_nine`,
  `Papers.arxiv_2603_00836.loxton_pi_div_nine_pi`
* `Papers.arxiv_2603_00836.kanade_diff_sq`, `Papers.arxiv_2603_00836.kanade_intermediate`,
  `Papers.arxiv_2603_00836.kanade_key_relation`, `Papers.arxiv_2603_00836.kanade_finish`,
  `Papers.arxiv_2603_00836.kanade_conjecture`,
  `Papers.arxiv_2603_00836.kanade_conjecture_pow`,
  `Papers.arxiv_2603_00836.kanade_conjecture_of_cube`,
  `Papers.arxiv_2603_00836.kanadeBeta_eq_kanadeB`,
  `Papers.arxiv_2603_00836.kanadeJ_kanadeBeta_relation`
-/

public section

namespace Papers.arxiv_2603_00836

open Real

/-! ### Algebraic Setup (`\eqref{eq:xyz}`, `\eqref{eq:aux}`, `\eqref{eq:Qdef}`) -/

/-- Bounds $\frac{1}{2} < \cos(\pi / 9) < 1$. -/
theorem cos_pi_div_nine_mem_Ioo : Real.cos (Real.pi / 9) ∈ Set.Ioo (1 / 2 : ℝ) 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨?_, ?_⟩
  · rw [← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  · rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by linarith)

/-- Bounds $\frac{1}{2} < x < 1$ for $x = \frac{1}{2}\sec(\pi / 9)$ (`\eqref{eq:xyz}`). -/
theorem kanadeX_mem_Ioo : kanadeX ∈ Set.Ioo (1 / 2 : ℝ) 1 := by
  obtain ⟨hc_gt, hc_lt⟩ := cos_pi_div_nine_mem_Ioo
  have hc_pos : 0 < Real.cos (Real.pi / 9) := by linarith
  have hinv_gt : 1 < (Real.cos (Real.pi / 9))⁻¹ := (one_lt_inv₀ hc_pos).mpr hc_lt
  have hinv_lt : (Real.cos (Real.pi / 9))⁻¹ < 2 := by
    rw [inv_lt_comm₀ hc_pos (by norm_num)]
    linarith
  rw [kanadeX_def]
  exact ⟨by linarith, by linarith⟩

/-- Strict positivity $0 < x$ for $x = \frac{1}{2}\sec(\pi / 9)$. -/
theorem kanadeX_pos : 0 < kanadeX := by linarith [kanadeX_mem_Ioo.1]

/-- Strict upper bound $x < 1$ for $x = \frac{1}{2}\sec(\pi / 9)$. -/
theorem kanadeX_lt_one : kanadeX < 1 := kanadeX_mem_Ioo.2

/-- Triple-angle identity $8\cos^3(\pi / 9) - 6\cos(\pi / 9) = 1$. -/
theorem cos_pi_div_nine_cubic :
    8 * Real.cos (Real.pi / 9) ^ 3 - 6 * Real.cos (Real.pi / 9) = 1 := by
  have h3 : Real.cos (3 * (Real.pi / 9)) = 1 / 2 := by
    rw [show 3 * (Real.pi / 9) = Real.pi / 3 by ring, Real.cos_pi_div_three]
  rw [Real.cos_three_mul] at h3
  linarith

/-- Defining cubic equation $x^3 + 3x^2 - 1 = 0$ for $x = \frac{1}{2}\sec(\pi / 9)$. -/
theorem kanadeX_cubic : kanadeX ^ 3 + 3 * kanadeX ^ 2 - 1 = 0 := by
  have hc_pos : 0 < Real.cos (Real.pi / 9) := by linarith [cos_pi_div_nine_mem_Ioo.1]
  have hcub := cos_pi_div_nine_cubic
  rw [kanadeX_def]
  field_simp [hc_pos.ne']
  linarith

/-- Closed form $\cos(2\pi / 9) = \frac{x + 1}{2}$. -/
theorem cos_two_pi_div_nine_eq : Real.cos (2 * Real.pi / 9) = (kanadeX + 1) / 2 := by
  have hc_pos : 0 < Real.cos (Real.pi / 9) := by linarith [cos_pi_div_nine_mem_Ioo.1]
  have hx_pos : 0 < kanadeX := kanadeX_pos
  have hc_eq : Real.cos (Real.pi / 9) = 1 / (2 * kanadeX) := by
    rw [kanadeX_def]
    field_simp [hc_pos.ne']
  rw [show 2 * Real.pi / 9 = 2 * (Real.pi / 9) by ring, Real.cos_two_mul, hc_eq]
  have hcub := kanadeX_cubic
  field_simp [hx_pos.ne']
  linear_combination -hcub

/-- Closed form $\sin(\pi / 18) = \frac{x^2 + 2x - 1}{2}$. -/
theorem sin_pi_div_eighteen_eq :
    Real.sin (Real.pi / 18) = (kanadeX ^ 2 + 2 * kanadeX - 1) / 2 := by
  rw [← Real.cos_pi_div_two_sub,
    show Real.pi / 2 - Real.pi / 18 = 2 * (2 * Real.pi / 9) by ring,
    Real.cos_two_mul, cos_two_pi_div_nine_eq]
  ring

/-- Trigonometric identification $y = \frac{1}{2}\sec(2\pi / 9)$ (`\eqref{eq:xyz}`). -/
theorem kanadeY_eq_half_sec : kanadeY = (1 / 2 : ℝ) * (Real.cos (2 * Real.pi / 9))⁻¹ := by
  have hx1 : 1 + kanadeX ≠ 0 := by linarith [kanadeX_pos]
  have hxp : kanadeX + 1 ≠ 0 := by linarith [kanadeX_pos]
  rw [kanadeY_def, cos_two_pi_div_nine_eq]
  field_simp
  ring

/-- Identification $j = y$ (`\eqref{eq:jbeta}`). -/
theorem kanadeJ_eq_kanadeY : kanadeJ = kanadeY := by
  rw [kanadeJ_def, kanadeY_eq_half_sec]

/-- Symmetric identification $y = j$ (`\eqref{eq:jbeta}`). -/
theorem kanadeY_eq_kanadeJ : kanadeY = kanadeJ := kanadeJ_eq_kanadeY.symm

/-- Open unit-interval membership $j \in (0, 1)$. -/
theorem kanadeJ_mem_Ioo : kanadeJ ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [kanadeJ_eq_kanadeY, kanadeY_def]
  have hx0 : 0 < kanadeX := kanadeX_pos
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by linarith)]
  linarith

/-- Cubic equation $y^3 - 3y^2 + 1 = 0$ for $y = \frac{1}{1 + x}$. -/
theorem kanadeY_cubic : kanadeY ^ 3 - 3 * kanadeY ^ 2 + 1 = 0 := by
  have hx1 : 1 + kanadeX ≠ 0 := by linarith [kanadeX_pos]
  rw [kanadeY_def]
  field_simp [hx1]
  linear_combination kanadeX_cubic

/-- Cubic equation $j^3 - 3j^2 + 1 = 0$ (`\eqref{eq:jcubic}`). -/
theorem kanadeJ_cubic : kanadeJ ^ 3 - 3 * kanadeJ ^ 2 + 1 = 0 := by
  rw [kanadeJ_eq_kanadeY]
  exact kanadeY_cubic

/-- Uniqueness of the root $j \in (0, 1)$ of $u^3 - 3u^2 + 1 = 0$. -/
theorem kanadeJ_unique_Ioo {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hroot : u ^ 3 - 3 * u ^ 2 + 1 = 0) : u = kanadeJ := by
  have hj := kanadeJ_mem_Ioo
  have hj_cub := kanadeJ_cubic
  have hfac : (u - kanadeJ) * (u ^ 2 + u * kanadeJ + kanadeJ ^ 2 - 3 * u - 3 * kanadeJ) =
      0 := by
    linear_combination hroot - hj_cub
  have hneg : u ^ 2 + u * kanadeJ + kanadeJ ^ 2 - 3 * u - 3 * kanadeJ < 0 := by
    have h1 : u ^ 2 < u := by nlinarith [hu.1, hu.2]
    have h2 : kanadeJ ^ 2 < kanadeJ := by nlinarith [hj.1, hj.2]
    have h3 : u * kanadeJ < u := by nlinarith [hu.1, hj.2]
    linarith [hu.1, hj.1]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hneg.ne)

/-- Complementary relation $z = 1 - y$ (`\eqref{eq:xyz}`). -/
theorem kanadeZ_eq_one_sub_kanadeY : kanadeZ = 1 - kanadeY := by
  have hx1 : 1 + kanadeX ≠ 0 := by linarith [kanadeX_pos]
  rw [kanadeZ_def, kanadeY_def]
  field_simp [hx1]
  ring

/-- Complementary relation $c + h = 1$ (`\eqref{eq:aux}`). -/
theorem kanadeC_add_kanadeH : kanadeC + kanadeH = 1 := by
  have hx0 : 0 < kanadeX := kanadeX_pos
  have hx2 : kanadeX + 2 ≠ 0 := by linarith
  have h2x1 : 1 + 2 * kanadeX ≠ 0 := by linarith
  rw [kanadeC_def, kanadeH_def]
  field_simp [hx0.ne', hx2, h2x1]
  linear_combination -kanadeX_cubic

/-- Open unit-interval membership for all seven parameters $x, y, z, a, b, c, h \in (0, 1)$. -/
theorem kanadeParams_mem_Ioo :
    kanadeX ∈ Set.Ioo (0 : ℝ) 1 ∧ kanadeY ∈ Set.Ioo (0 : ℝ) 1 ∧
      kanadeZ ∈ Set.Ioo (0 : ℝ) 1 ∧ kanadeA ∈ Set.Ioo (0 : ℝ) 1 ∧
      kanadeB ∈ Set.Ioo (0 : ℝ) 1 ∧ kanadeC ∈ Set.Ioo (0 : ℝ) 1 ∧
      kanadeH ∈ Set.Ioo (0 : ℝ) 1 := by
  have hx0 : 0 < kanadeX := kanadeX_pos
  have hx1 : kanadeX < 1 := kanadeX_lt_one
  have hx_gt_half : 1 / 2 < kanadeX := kanadeX_mem_Ioo.1
  refine ⟨⟨hx0, hx1⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [kanadeY_def]; positivity
  · rw [kanadeY_def, div_lt_one (by linarith)]; linarith
  · rw [kanadeZ_def]; positivity
  · rw [kanadeZ_def, div_lt_one (by linarith)]; linarith
  · rw [kanadeA_def]; positivity
  · rw [kanadeA_def, div_lt_one (by linarith)]; linarith
  · rw [kanadeB_def]; positivity
  · rw [kanadeB_def, div_lt_one (by linarith)]; nlinarith
  · rw [kanadeC_def]; positivity
  · rw [kanadeC_def, div_lt_one (by positivity)]; nlinarith
  · rw [kanadeH_def]; positivity
  · rw [kanadeH_def, div_lt_one (by linarith)]; linarith

/-- Identification $Q_1 = 1 - 2\sin(\pi / 18) = \frac{1}{1 + x} = y$. -/
theorem kanadeQ₁_eq_kanadeY : kanadeQ₁ = kanadeY := by
  have hx1 : 1 + kanadeX ≠ 0 := by linarith [kanadeX_pos]
  rw [kanadeQ₁_def, kanadeY_def, sin_pi_div_eighteen_eq, eq_div_iff hx1]
  linear_combination -kanadeX_cubic

/-- Real-power cube evaluation $Q_2^3 = 4\sin^2(\pi / 18) + 4\sin(\pi / 18)$
(`\eqref{eq:Qdef}`). -/
theorem kanadeQ₂_rpow_three_eq :
    Real.rpow kanadeQ₂ 3 = 4 * Real.sin (Real.pi / 18) ^ 2 + 4 * Real.sin (Real.pi / 18) := by
  have hsin_pos : 0 < Real.sin (Real.pi / 18) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hbase_nn : 0 ≤ 4 * Real.sin (Real.pi / 18) ^ 2 + 4 * Real.sin (Real.pi / 18) := by
    positivity
  change kanadeQ₂ ^ (3 : ℝ) = _
  rw [kanadeQ₂_def]
  change ((4 * Real.sin (Real.pi / 18) ^ 2 + 4 * Real.sin (Real.pi / 18)) ^ (1 / 3 : ℝ)) ^
      (3 : ℝ) = _
  rw [← Real.rpow_mul hbase_nn]
  norm_num

/-- Natural-power cube evaluation $Q_2^3 = 4\sin^2(\pi / 18) + 4\sin(\pi / 18)$
(`\eqref{eq:Qdef}`). -/
theorem kanadeQ₂_cube :
    kanadeQ₂ ^ 3 = 4 * Real.sin (Real.pi / 18) ^ 2 + 4 * Real.sin (Real.pi / 18) := by
  have hcast : Real.rpow kanadeQ₂ 3 = kanadeQ₂ ^ 3 := by simp
  rw [← hcast, kanadeQ₂_rpow_three_eq]

/-- Quadratic relation $Q_2^3 = y^2 - 4y + 3$. -/
theorem kanadeQ₂_cube_eq_quad : kanadeQ₂ ^ 3 = kanadeY ^ 2 - 4 * kanadeY + 3 := by
  rw [kanadeQ₂_cube, ← kanadeQ₁_eq_kanadeY, kanadeQ₁_def]
  ring

/-- Identification $Q_2^3 = 1 - b = 1 - \frac{x^2}{1 + x}$. -/
theorem kanadeQ₂_cube_eq_one_sub_kanadeB : kanadeQ₂ ^ 3 = 1 - kanadeB := by
  have hx1 : 1 + kanadeX ≠ 0 := by linarith [kanadeX_pos]
  rw [kanadeQ₂_cube_eq_quad, kanadeY_def, kanadeB_def]
  field_simp [hx1]
  linear_combination kanadeX_cubic

/-- Real-power identification $Q_2^3 = 1 - b$. -/
theorem kanadeQ₂_rpow_three_eq_one_sub_kanadeB : Real.rpow kanadeQ₂ 3 = 1 - kanadeB := by
  have hcast : Real.rpow kanadeQ₂ 3 = kanadeQ₂ ^ 3 := by simp
  rw [hcast, kanadeQ₂_cube_eq_one_sub_kanadeB]

/-- Open unit-interval membership $Q_2 \in (0, 1)$. -/
theorem kanadeQ₂_mem_Ioo : kanadeQ₂ ∈ Set.Ioo (0 : ℝ) 1 := by
  have hb := kanadeParams_mem_Ioo.2.2.2.2.1
  have hbase_pos : 0 < 4 * Real.sin (Real.pi / 18) ^ 2 + 4 * Real.sin (Real.pi / 18) := by
    rw [← kanadeQ₂_cube, kanadeQ₂_cube_eq_one_sub_kanadeB]
    linarith [hb.2]
  have hbase_lt : 4 * Real.sin (Real.pi / 18) ^ 2 + 4 * Real.sin (Real.pi / 18) < 1 := by
    rw [← kanadeQ₂_cube, kanadeQ₂_cube_eq_one_sub_kanadeB]
    linarith [hb.1]
  rw [kanadeQ₂_def]
  exact ⟨Real.rpow_pos_of_pos hbase_pos _, Real.rpow_lt_one hbase_pos.le hbase_lt (by norm_num)⟩

/-- Existence and uniqueness of $Q_2 \in (0, 1)$ satisfying
$Q_2^3 = 4\sin^2(\pi / 18) + 4\sin(\pi / 18)$ (`\eqref{eq:Qdef}`). -/
theorem existsUnique_kanadeQ₂ :
    ∃! Q₂ : ℝ, Q₂ ∈ Set.Ioo (0 : ℝ) 1 ∧
      Q₂ ^ 3 = 4 * Real.sin (Real.pi / 18) ^ 2 + 4 * Real.sin (Real.pi / 18) :=
  ⟨kanadeQ₂, ⟨kanadeQ₂_mem_Ioo, kanadeQ₂_cube⟩, fun Q₂ ⟨hQ₂, hcube⟩ ↦
    (pow_left_inj₀ hQ₂.1.le kanadeQ₂_mem_Ioo.1.le (by decide : 3 ≠ 0)).mp
      (hcube.trans kanadeQ₂_cube.symm)⟩

/-! ### Kirillov's Five-Term Array (`\eqref{eq:k12}`–`\eqref{eq:k18}`) -/

/-- Kirillov duplication relation `\eqref{eq:k12}`:
$\mathrm{L}(y^2) = 2\,\mathrm{L}(y) - 2\,\mathrm{L}(a)$. -/
theorem kanade_rel_k12 :
    rogersDilog (kanadeY ^ 2) = 2 * rogersDilog kanadeY - 2 * rogersDilog kanadeA := by
  have hy := kanadeParams_mem_Ioo.2.1
  have hx0 : 0 < kanadeX := kanadeX_pos
  have h1x : 1 + kanadeX ≠ 0 := by linarith
  have hx2 : kanadeX + 2 ≠ 0 := by linarith
  have hmul : kanadeY = kanadeA * (1 + kanadeY) := by
    rw [kanadeY_def, kanadeA_def]
    field_simp
    ring
  exact rogersDilog_sq_of_eq hy.1.le hy.2.le rfl hmul

/-- Kirillov duplication relation `\eqref{eq:k13}`:
$\mathrm{L}(a^2) = 2\,\mathrm{L}(a) - 2\,\mathrm{L}(x^2)$. -/
theorem kanade_rel_k13 :
    rogersDilog (kanadeA ^ 2) = 2 * rogersDilog kanadeA - 2 * rogersDilog (kanadeX ^ 2) := by
  have ha := kanadeParams_mem_Ioo.2.2.2.1
  have hx0 : 0 < kanadeX := kanadeX_pos
  have hx2 : kanadeX + 2 ≠ 0 := by linarith
  have hmul : kanadeA = kanadeX ^ 2 * (1 + kanadeA) := by
    rw [kanadeA_def]
    field_simp [hx2]
    linear_combination -kanadeX_cubic
  exact rogersDilog_sq_of_eq ha.1.le ha.2.le rfl hmul

/-- Kirillov duplication relation `\eqref{eq:k14}`:
$\mathrm{L}(z^2) = 2\,\mathrm{L}(z) - 2\,\mathrm{L}(h)$. -/
theorem kanade_rel_k14 :
    rogersDilog (kanadeZ ^ 2) = 2 * rogersDilog kanadeZ - 2 * rogersDilog kanadeH := by
  have hz := kanadeParams_mem_Ioo.2.2.1
  have hx0 : 0 < kanadeX := kanadeX_pos
  have h1x : 1 + kanadeX ≠ 0 := by linarith
  have h2x1 : 1 + 2 * kanadeX ≠ 0 := by linarith
  have hmul : kanadeZ = kanadeH * (1 + kanadeZ) := by
    rw [kanadeZ_def, kanadeH_def]
    field_simp
    ring
  exact rogersDilog_sq_of_eq hz.1.le hz.2.le rfl hmul

/-- Kirillov five-term relation `\eqref{eq:k15}`:
$\mathrm{L}(y) + \mathrm{L}(a) = \mathrm{L}(h) + \mathrm{L}(x) + \mathrm{L}(b)$. -/
theorem kanade_rel_k15 :
    rogersDilog kanadeY + rogersDilog kanadeA =
      rogersDilog kanadeH + rogersDilog kanadeX + rogersDilog kanadeB := by
  have hy := kanadeParams_mem_Ioo.2.1
  have ha := kanadeParams_mem_Ioo.2.2.2.1
  have hx0 : 0 < kanadeX := kanadeX_pos
  have h1x : 1 + kanadeX ≠ 0 := by linarith
  have hx2 : kanadeX + 2 ≠ 0 := by linarith
  have h2x1 : 1 + 2 * kanadeX ≠ 0 := by linarith
  refine rogersDilog_five_term_of_eq hy.1.le hy.2.le ha.1.le ha.2.le
    (by nlinarith [hy.1, hy.2, ha.1, ha.2]) ?_ ?_ ?_
  · rw [kanadeY_def, kanadeA_def, kanadeH_def]
    field_simp
    linear_combination -kanadeX_cubic
  · rw [kanadeY_def, kanadeA_def, kanadeH_def]
    field_simp
    linear_combination -(kanadeX + 1) * kanadeX_cubic
  · rw [kanadeY_def, kanadeA_def, kanadeH_def, kanadeB_def]
    field_simp
    linear_combination -kanadeX * kanadeX_cubic

/-- Kirillov five-term relation `\eqref{eq:k16}`:
$\mathrm{L}(x) + \mathrm{L}(x^2) =
\mathrm{L}(x^3) + \mathrm{L}(a^2) + \mathrm{L}(1) - \mathrm{L}(c^2)$. -/
theorem kanade_rel_k16 :
    rogersDilog kanadeX + rogersDilog (kanadeX ^ 2) =
      rogersDilog (kanadeX ^ 3) + rogersDilog (kanadeA ^ 2) +
        rogersDilog 1 - rogersDilog (kanadeC ^ 2) := by
  have hx0 : 0 < kanadeX := kanadeX_pos
  have hx1 : kanadeX < 1 := kanadeX_lt_one
  have hc := kanadeParams_mem_Ioo.2.2.2.2.2.1
  have hx2_0 : 0 ≤ kanadeX ^ 2 := sq_nonneg kanadeX
  have hx2_1 : kanadeX ^ 2 ≤ 1 := pow_le_one₀ hx0.le hx1.le
  have hx2 : kanadeX + 2 ≠ 0 := by linarith
  have hft : rogersDilog kanadeX + rogersDilog (kanadeX ^ 2) =
      rogersDilog (kanadeX ^ 3) + rogersDilog (1 - kanadeC ^ 2) +
        rogersDilog (kanadeA ^ 2) := by
    refine rogersDilog_five_term_of_eq hx0.le hx1.le hx2_0 hx2_1 (by nlinarith) ?_ ?_ ?_
    · ring
    · rw [kanadeC_def]
      field_simp [hx0.ne', hx2]
      linear_combination (kanadeX ^ 2 - 1) * kanadeX_cubic
    · rw [kanadeA_def]
      field_simp [hx2]
      linear_combination (1 - kanadeX ^ 2) * kanadeX_cubic
  have hrefl_c2 : rogersDilog (kanadeC ^ 2) + rogersDilog (1 - kanadeC ^ 2) = rogersDilog 1 :=
    rogersDilog_reflection (sq_nonneg kanadeC) (pow_le_one₀ hc.1.le hc.2.le)
  linarith

/-- Kirillov duplication relation `\eqref{eq:k17}`:
$\mathrm{L}(c^2) = 2\,\mathrm{L}(c) - 2\,\mathrm{L}(y^2)$. -/
theorem kanade_rel_k17 :
    rogersDilog (kanadeC ^ 2) = 2 * rogersDilog kanadeC - 2 * rogersDilog (kanadeY ^ 2) := by
  have hc := kanadeParams_mem_Ioo.2.2.2.2.2.1
  have hx0 : 0 < kanadeX := kanadeX_pos
  have h1x : 1 + kanadeX ≠ 0 := by linarith
  have hx2 : kanadeX + 2 ≠ 0 := by linarith
  have hmul : kanadeC = kanadeY ^ 2 * (1 + kanadeC) := by
    rw [kanadeC_def, kanadeY_def]
    field_simp [hx0.ne', hx2, h1x]
    ring
  exact rogersDilog_sq_of_eq hc.1.le hc.2.le rfl hmul

/-- Kirillov relation `\eqref{eq:k18}`:
$\mathrm{L}(c) = \mathrm{L}(y) + \frac{1}{2}\,\mathrm{L}(z^2)$. -/
theorem kanade_rel_k18 :
    rogersDilog kanadeC = rogersDilog kanadeY + (1 / 2 : ℝ) * rogersDilog (kanadeZ ^ 2) := by
  have hy := kanadeParams_mem_Ioo.2.1
  have hc := kanadeParams_mem_Ioo.2.2.2.2.2.1
  have hrefl_yz : rogersDilog kanadeY + rogersDilog kanadeZ = rogersDilog 1 := by
    rw [kanadeZ_eq_one_sub_kanadeY]
    exact rogersDilog_reflection hy.1.le hy.2.le
  have hrefl_ch : rogersDilog kanadeC + rogersDilog kanadeH = rogersDilog 1 := by
    have h1c : 1 - kanadeC = kanadeH := by linarith [kanadeC_add_kanadeH]
    rw [← h1c]
    exact rogersDilog_reflection hc.1.le hc.2.le
  linarith [kanade_rel_k14]

/-- Combined Kirillov five-term array (`\eqref{eq:k12}`–`\eqref{eq:k18}`). -/
theorem kirillov_five_term_array :
    rogersDilog (kanadeY ^ 2) = 2 * rogersDilog kanadeY - 2 * rogersDilog kanadeA ∧
      rogersDilog (kanadeA ^ 2) = 2 * rogersDilog kanadeA - 2 * rogersDilog (kanadeX ^ 2) ∧
      rogersDilog (kanadeZ ^ 2) = 2 * rogersDilog kanadeZ - 2 * rogersDilog kanadeH ∧
      rogersDilog kanadeY + rogersDilog kanadeA =
        rogersDilog kanadeH + rogersDilog kanadeX + rogersDilog kanadeB ∧
      rogersDilog kanadeX + rogersDilog (kanadeX ^ 2) =
        rogersDilog (kanadeX ^ 3) + rogersDilog (kanadeA ^ 2) +
          rogersDilog 1 - rogersDilog (kanadeC ^ 2) ∧
      rogersDilog (kanadeC ^ 2) = 2 * rogersDilog kanadeC - 2 * rogersDilog (kanadeY ^ 2) ∧
      rogersDilog kanadeC = rogersDilog kanadeY + (1 / 2 : ℝ) * rogersDilog (kanadeZ ^ 2) :=
  ⟨kanade_rel_k12, kanade_rel_k13, kanade_rel_k14, kanade_rel_k15,
    kanade_rel_k16, kanade_rel_k17, kanade_rel_k18⟩

/-! ### Auxiliary Eliminations and Reductions (`\eqref{eq:reduced1}`, `\eqref{eq:reduced2}`) -/

/-- Elimination of $a$: $\mathrm{L}(a) = \mathrm{L}(y) - \frac{1}{2}\,\mathrm{L}(y^2)$. -/
theorem kanade_elim_a :
    rogersDilog kanadeA = rogersDilog kanadeY - (1 / 2 : ℝ) * rogersDilog (kanadeY ^ 2) := by
  linarith [kanade_rel_k12]

/-- Elimination of $a^2$:
$\mathrm{L}(a^2) = 2\,\mathrm{L}(y) - \mathrm{L}(y^2) - 2\,\mathrm{L}(x^2)$. -/
theorem kanade_elim_a_sq :
    rogersDilog (kanadeA ^ 2) =
      2 * rogersDilog kanadeY - rogersDilog (kanadeY ^ 2) - 2 * rogersDilog (kanadeX ^ 2) := by
  linarith [kanade_rel_k13, kanade_elim_a]

/-- Elimination of $c^2$:
$\mathrm{L}(c^2) = 2\,\mathrm{L}(y) + \mathrm{L}(z^2) - 2\,\mathrm{L}(y^2)$. -/
theorem kanade_elim_c_sq :
    rogersDilog (kanadeC ^ 2) =
      2 * rogersDilog kanadeY + rogersDilog (kanadeZ ^ 2) - 2 * rogersDilog (kanadeY ^ 2) := by
  linarith [kanade_rel_k17, kanade_rel_k18]

/-- Elimination of $h$: $\mathrm{L}(h) = \mathrm{L}(z) - \frac{1}{2}\,\mathrm{L}(z^2)$. -/
theorem kanade_elim_h :
    rogersDilog kanadeH = rogersDilog kanadeZ - (1 / 2 : ℝ) * rogersDilog (kanadeZ ^ 2) := by
  linarith [kanade_rel_k14]

/-- Reduced equation `\eqref{eq:reduced1}`:
$\mathrm{L}(x^3) - 3\,\mathrm{L}(x^2) - \mathrm{L}(x) =
\mathrm{L}(z^2) - \mathrm{L}(y^2) - \mathrm{L}(1)$. -/
theorem kanade_reduced_eq1 :
    rogersDilog (kanadeX ^ 3) - 3 * rogersDilog (kanadeX ^ 2) - rogersDilog kanadeX =
      rogersDilog (kanadeZ ^ 2) - rogersDilog (kanadeY ^ 2) - rogersDilog 1 := by
  linarith [kanade_rel_k16, kanade_elim_a_sq, kanade_elim_c_sq]

/-- Reduced equation `\eqref{eq:reduced2}`:
$2\,\mathrm{L}(y) - \frac{1}{2}\,\mathrm{L}(y^2) =
\mathrm{L}(z) - \frac{1}{2}\,\mathrm{L}(z^2) + \mathrm{L}(x) + \mathrm{L}(b)$. -/
theorem kanade_reduced_eq2 :
    2 * rogersDilog kanadeY - (1 / 2 : ℝ) * rogersDilog (kanadeY ^ 2) =
      rogersDilog kanadeZ - (1 / 2 : ℝ) * rogersDilog (kanadeZ ^ 2) +
        rogersDilog kanadeX + rogersDilog kanadeB := by
  linarith [kanade_rel_k15, kanade_elim_a, kanade_elim_h]

/-! ### Loxton's $\pi / 9$ Identity (`\eqref{eq:loxton}`) -/

/-- Loxton's $\pi / 9$ dilogarithm identity (`\eqref{eq:loxton}`):
$\mathrm{L}(x^3) - 3\,\mathrm{L}(x^2) - 3\,\mathrm{L}(x) = -\frac{7}{3}\,\mathrm{L}(1)$. -/
theorem loxton_pi_div_nine :
    rogersDilog (kanadeX ^ 3) - 3 * rogersDilog (kanadeX ^ 2) - 3 * rogersDilog kanadeX =
      -(7 / 3 : ℝ) * rogersDilog 1 := by
  have hy := kanadeParams_mem_Ioo.2.1
  have ha := kanadeParams_mem_Ioo.2.2.2.1
  have hc := kanadeParams_mem_Ioo.2.2.2.2.2.1
  have hx0 : 0 < kanadeX := kanadeX_pos
  have hx1 : kanadeX < 1 := kanadeX_lt_one
  have h1x : 1 + kanadeX ≠ 0 := by linarith
  have hx2 : kanadeX + 2 ≠ 0 := by linarith
  have h2x1 : 1 + 2 * kanadeX ≠ 0 := by linarith
  have hft : rogersDilog (1 - kanadeX) + rogersDilog (1 - kanadeA) =
      rogersDilog (kanadeX ^ 2) + rogersDilog kanadeH + rogersDilog (1 - kanadeC ^ 2) := by
    refine rogersDilog_five_term_of_eq (by linarith) (by linarith) (by linarith [ha.2])
      (by linarith [ha.1]) (by nlinarith [hx0, ha.1]) ?_ ?_ ?_
    · rw [kanadeA_def]
      field_simp [hx2]
      linear_combination -kanadeX_cubic
    · rw [kanadeA_def, kanadeH_def]
      field_simp [hx2, h2x1]
      linear_combination (kanadeX - 1) * kanadeX_cubic
    · rw [kanadeA_def, kanadeC_def]
      field_simp [hx0.ne', hx2]
      linear_combination (kanadeX ^ 3 + 2 * kanadeX ^ 2 - 1) * kanadeX_cubic
  have hrefl_x : rogersDilog kanadeX + rogersDilog (1 - kanadeX) = rogersDilog 1 :=
    rogersDilog_reflection hx0.le hx1.le
  have hrefl_a : rogersDilog kanadeA + rogersDilog (1 - kanadeA) = rogersDilog 1 :=
    rogersDilog_reflection ha.1.le ha.2.le
  have hrefl_ch : rogersDilog kanadeC + rogersDilog kanadeH = rogersDilog 1 := by
    have h1c : 1 - kanadeC = kanadeH := by linarith [kanadeC_add_kanadeH]
    rw [← h1c]
    exact rogersDilog_reflection hc.1.le hc.2.le
  have hrefl_c2 : rogersDilog (kanadeC ^ 2) + rogersDilog (1 - kanadeC ^ 2) = rogersDilog 1 :=
    rogersDilog_reflection (sq_nonneg kanadeC) (pow_le_one₀ hc.1.le hc.2.le)
  have hrefl_yz : rogersDilog kanadeY + rogersDilog kanadeZ = rogersDilog 1 := by
    rw [kanadeZ_eq_one_sub_kanadeY]
    exact rogersDilog_reflection hy.1.le hy.2.le
  have hdup_x : rogersDilog (kanadeX ^ 2) =
      2 * rogersDilog kanadeX - 2 * rogersDilog kanadeZ := by
    have hmul : kanadeX = kanadeZ * (1 + kanadeX) := by
      rw [kanadeZ_def]
      field_simp
    exact rogersDilog_sq_of_eq hx0.le hx1.le rfl hmul
  linarith [kanade_elim_a, kanade_rel_k18, kanade_elim_c_sq, kanade_reduced_eq1]

/-- Loxton's $\pi / 9$ dilogarithm identity in terms of $\pi^2$:
$\mathrm{L}(x^3) - 3\,\mathrm{L}(x^2) - 3\,\mathrm{L}(x) = -\frac{7\pi^2}{18}$. -/
theorem loxton_pi_div_nine_pi :
    rogersDilog (kanadeX ^ 3) - 3 * rogersDilog (kanadeX ^ 2) - 3 * rogersDilog kanadeX =
      -(7 * Real.pi ^ 2 / 18) := by
  rw [loxton_pi_div_nine, rogersDilog_one]
  ring

/-! ### Kanade's Conjecture and $(j, \beta)$ Form (`\eqref{eq:diffsq}`–`\eqref{eq:jcubic}`) -/

/-- Difference of squares identity `\eqref{eq:diffsq}`:
$\mathrm{L}(y^2) - \mathrm{L}(z^2) = \frac{4}{3}\,\mathrm{L}(1) - 2\,\mathrm{L}(x)$. -/
theorem kanade_diff_sq :
    rogersDilog (kanadeY ^ 2) - rogersDilog (kanadeZ ^ 2) =
      (4 / 3 : ℝ) * rogersDilog 1 - 2 * rogersDilog kanadeX := by
  linarith [kanade_reduced_eq1, loxton_pi_div_nine]

/-- Intermediate elimination `\eqref{eq:intermediate}`:
$2\,\mathrm{L}(y) - \mathrm{L}(b) = \mathrm{L}(z) + \frac{2}{3}\,\mathrm{L}(1)$. -/
theorem kanade_intermediate :
    2 * rogersDilog kanadeY - rogersDilog kanadeB =
      rogersDilog kanadeZ + (2 / 3 : ℝ) * rogersDilog 1 := by
  linarith [kanade_reduced_eq2, kanade_diff_sq]

/-- Key relation `\eqref{eq:keykanade}`:
$3\,\mathrm{L}(y) - \mathrm{L}(b) = \frac{5}{3}\,\mathrm{L}(1)$. -/
theorem kanade_key_relation :
    3 * rogersDilog kanadeY - rogersDilog kanadeB = (5 / 3 : ℝ) * rogersDilog 1 := by
  have hy := kanadeParams_mem_Ioo.2.1
  have hrefl_yz : rogersDilog kanadeY + rogersDilog kanadeZ = rogersDilog 1 := by
    rw [kanadeZ_eq_one_sub_kanadeY]
    exact rogersDilog_reflection hy.1.le hy.2.le
  linarith [kanade_intermediate]

/-- Concluding algebraic form `\eqref{eq:kanadefinish}`:
$\mathrm{L}(y) + \frac{1}{3}\,\mathrm{L}(1 - b) = \frac{4\pi^2}{27}$. -/
theorem kanade_finish :
    rogersDilog kanadeY + (1 / 3 : ℝ) * rogersDilog (1 - kanadeB) = 4 * Real.pi ^ 2 / 27 := by
  have hb := kanadeParams_mem_Ioo.2.2.2.2.1
  have hrefl_b : rogersDilog kanadeB + rogersDilog (1 - kanadeB) = rogersDilog 1 :=
    rogersDilog_reflection hb.1.le hb.2.le
  have h89 : rogersDilog kanadeY + (1 / 3 : ℝ) * rogersDilog (1 - kanadeB) =
      (8 / 9 : ℝ) * rogersDilog 1 := by
    linarith [kanade_key_relation]
  rw [h89, rogersDilog_one]
  ring

/-- Kanade's conjectured two-term Rogers dilogarithm identity (`\eqref{eq:kanade}`):
$\mathrm{L}(Q_1) + \frac{1}{3}\,\mathrm{L}(Q_2^3) = \frac{4\pi^2}{27}$. -/
theorem kanade_conjecture :
    rogersDilog kanadeQ₁ + (1 / 3 : ℝ) * rogersDilog (Real.rpow kanadeQ₂ 3) =
      4 * Real.pi ^ 2 / 27 := by
  rw [kanadeQ₁_eq_kanadeY, kanadeQ₂_rpow_three_eq_one_sub_kanadeB]
  exact kanade_finish

/-- Natural-power cube form of Kanade's conjecture (`\eqref{eq:kanade}`):
$\mathrm{L}(Q_1) + \frac{1}{3}\,\mathrm{L}(Q_2^3) = \frac{4\pi^2}{27}$. -/
theorem kanade_conjecture_pow :
    rogersDilog kanadeQ₁ + (1 / 3 : ℝ) * rogersDilog (kanadeQ₂ ^ 3) =
      4 * Real.pi ^ 2 / 27 := by
  rw [kanadeQ₁_eq_kanadeY, kanadeQ₂_cube_eq_one_sub_kanadeB]
  exact kanade_finish

/-- Quantified cube-root form of Kanade's conjecture (`\eqref{eq:kanade}`): for any
$Q_1, Q_2 \in \mathbb{R}$ with $Q_1 = 1 - 2\sin(\pi / 18)$, $Q_2 \in (0, 1)$, and
$Q_2^3 = 4\sin^2(\pi / 18) + 4\sin(\pi / 18)$, one has
$\mathrm{L}(Q_1) + \frac{1}{3}\,\mathrm{L}(Q_2^3) = \frac{4\pi^2}{27}$. -/
theorem kanade_conjecture_of_cube {Q₁ Q₂ : ℝ}
    (hQ₁ : Q₁ = 1 - 2 * Real.sin (Real.pi / 18))
    (hQ₂ : Q₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hcube : Q₂ ^ 3 = 4 * Real.sin (Real.pi / 18) ^ 2 + 4 * Real.sin (Real.pi / 18)) :
    rogersDilog Q₁ + (1 / 3 : ℝ) * rogersDilog (Q₂ ^ 3) = 4 * Real.pi ^ 2 / 27 := by
  have hQ₂_eq : Q₂ = kanadeQ₂ :=
    (pow_left_inj₀ hQ₂.1.le kanadeQ₂_mem_Ioo.1.le (by decide : 3 ≠ 0)).mp
      (hcube.trans kanadeQ₂_cube.symm)
  rw [hQ₁, ← kanadeQ₁_def, hQ₂_eq]
  exact kanade_conjecture_pow

/-- Identification $\beta = b$ (`\eqref{eq:jbeta}`). -/
theorem kanadeBeta_eq_kanadeB : kanadeBeta = kanadeB := by
  have hx0 : 0 < kanadeX := kanadeX_pos
  have h1x : 1 + kanadeX ≠ 0 := by linarith
  rw [kanadeBeta_def, kanadeJ_eq_kanadeY, kanadeY_def, kanadeB_def]
  field_simp [h1x]
  ring

/-- Open unit-interval membership $\beta \in (0, 1)$. -/
theorem kanadeBeta_mem_Ioo : kanadeBeta ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [kanadeBeta_eq_kanadeB]
  exact kanadeParams_mem_Ioo.2.2.2.2.1

/-- Equivalent $(j, \beta)$ identity (`\eqref{eq:jbetaid}`):
$3\,\mathrm{L}(j) - \mathrm{L}(\beta) = \frac{5\pi^2}{18}$. -/
theorem kanadeJ_kanadeBeta_relation :
    3 * rogersDilog kanadeJ - rogersDilog kanadeBeta = 5 * Real.pi ^ 2 / 18 := by
  rw [kanadeJ_eq_kanadeY, kanadeBeta_eq_kanadeB, kanade_key_relation, rogersDilog_one]
  ring

end Papers.arxiv_2603_00836
