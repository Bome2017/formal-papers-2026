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

public import Papers.arxiv_2608_23792.QuarticBases
public import Papers.arxiv_2608_23792.RogersDilogarithm

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.SpecificDegree

/-!
# Classical Quadratic-Cubic Ladders and Conjectural Palindromic Quartic Ladders

This module formalizes the classical quadratic and cubic Rogers dilogarithm ladders together with
the four conjectural palindromic quartic ladders and their unconditional Bloch-wedge reductions
in Lean under standard Lean axioms:
* Browkin's quadratic ladder over $\mathbb{Q}(\sqrt{13})$ at $x = (\sqrt{13} - 1) / 6 \in (0, 1)$
  of minimal polynomial $x^2 + \frac{1}{3} x - \frac{1}{3}$ (root of $3x^2 + x - 1 = 0$), proving
  the sharp identity
  $L_{\mathbb{R}}(x^6) - 6 L_{\mathbb{R}}(x^3) + 3 L_{\mathbb{R}}(x^2) + 18 L_{\mathbb{R}}(x)
  = \frac{4\pi^2}{3}$ from nine instances of Rogers' five-term relation, together with the
  disproof of the misprinted $+ L_{\mathbb{R}}(x^2)$ equation;
* the classical cubic ladder bases and identities of Watson
  ($\alpha = \frac{1}{2}\sec\frac{2\pi}{7}$ of minimal polynomial $x^3 + 2x^2 - x - 1$, proving
  $L_{\mathbb{R}}(\alpha) - L_{\mathbb{R}}(\alpha^2) = \frac{\pi^2}{42}$), Loxton
  ($\mu = 2\cos\frac{4\pi}{9}$ of minimal polynomial $x^3 - 3x + 1$, proving
  $\mathrm{Li}_2(-\mu) + \mathrm{Li}_2(\mu^2) - \frac{1}{3}\mathrm{Li}_2(-\mu^3)
  = -\frac{\pi^2}{54}$ and its Rogers dilogarithm counterpart), and Gordon--McIntosh
  ($a = 2\sqrt{3}\cos\frac{5\pi}{18} - 2$ of minimal polynomial $x^3 + 6x^2 + 3x - 1$, proving
  $2 L_{\mathbb{R}}(a^3) - 2 L_{\mathbb{R}}(a^2) - 11 L_{\mathbb{R}}(a) = -\frac{\pi^2}{2}$);
* the parameterized palindromic quartic ladder relations `IsQuarticV4PalindromicLadder` and
  `IsQuarticC4PalindromicLadder` on `quarticV4LadderLHS` and `quarticC4LadderLHS`, together with
  unconditional proofs of exact Bloch-wedge multiplicative cancellation and reduction to pure real
  `Real.rogersDilog` ladders for every nonzero root in $(-1, 1)$ of `quarticBaseV4` and
  `quarticBaseC4` (and explicitly at `quarticV4RootU`, `quarticV4RootV`, `quarticC4RootU`,
  `quarticC4RootV`).

## Main declarations

* `Papers.arxiv_2608_23792.browkinBaseX`, `Papers.arxiv_2608_23792.browkinBaseX_mem_Ioo`,
  `Papers.arxiv_2608_23792.browkinBaseX_quadratic`,
  `Papers.arxiv_2608_23792.minpoly_browkinBaseX`,
  `Papers.arxiv_2608_23792.browkin_ladder_identity`,
  `Papers.arxiv_2608_23792.browkin_printed_ladder_ne`
* `Papers.arxiv_2608_23792.watsonAlpha`, `Papers.arxiv_2608_23792.watsonAlpha_mem_Ioo`,
  `Papers.arxiv_2608_23792.watsonAlpha_cubic`, `Papers.arxiv_2608_23792.minpoly_watsonAlpha`,
  `Papers.arxiv_2608_23792.watson_ladder_identity`
* `Papers.arxiv_2608_23792.loxtonMu`, `Papers.arxiv_2608_23792.loxtonMu_mem_Ioo`,
  `Papers.arxiv_2608_23792.loxtonMu_cubic`, `Papers.arxiv_2608_23792.minpoly_loxtonMu`,
  `Papers.arxiv_2608_23792.loxton_ladder_rogersDilog`,
  `Papers.arxiv_2608_23792.loxton_ladder_identity`,
  `Papers.arxiv_2608_23792.loxton_ladder_complex_polylog`
* `Papers.arxiv_2608_23792.gordonMcIntoshPi18A`,
  `Papers.arxiv_2608_23792.gordonMcIntoshPi18A_mem_Ioo`,
  `Papers.arxiv_2608_23792.gordonMcIntoshPi18A_cubic`,
  `Papers.arxiv_2608_23792.minpoly_gordonMcIntoshPi18A`,
  `Papers.arxiv_2608_23792.gordonMcIntosh_pi18_ladder_identity`
* `Papers.arxiv_2608_23792.quarticV4LadderLHS`, `Papers.arxiv_2608_23792.quarticC4LadderLHS`,
  `Papers.arxiv_2608_23792.IsQuarticV4PalindromicLadder`,
  `Papers.arxiv_2608_23792.IsQuarticC4PalindromicLadder`,
  `Papers.arxiv_2608_23792.quarticBaseV4_wedge_cancellation`,
  `Papers.arxiv_2608_23792.quarticV4LadderLHS_eq_rogersDilog`,
  `Papers.arxiv_2608_23792.isQuarticV4PalindromicLadder_iff_rogersDilog`,
  `Papers.arxiv_2608_23792.quarticV4Roots_wedge_and_rogersDilog`,
  `Papers.arxiv_2608_23792.quarticBaseC4_wedge_cancellation`,
  `Papers.arxiv_2608_23792.quarticC4LadderLHS_eq_rogersDilog`,
  `Papers.arxiv_2608_23792.isQuarticC4PalindromicLadder_iff_rogersDilog`,
  `Papers.arxiv_2608_23792.quarticC4Roots_wedge_and_rogersDilog`,
  `Papers.arxiv_2608_23792.palindromic_quartic_conjecture_rogersDilog`

## Source correspondence

Corresponds to the introductory classical ladder examples of Section 8 (,
lines 870--897) and Subsection 8.4 (, `\eqref{eq:p1}`, `\eqref{eq:p2}`,
lines 1088--1135) of `main.tex` (`arXiv:2608.23792`):
* Equation `\eqref{eq:browkin}` (lines 874--879): `browkinBaseX`, `browkinBaseX_mem_Ioo`,
  `browkinBaseX_quadratic`, `irreducible_browkinBasePoly`, `minpoly_browkinBaseX`,
  `browkin_ladder_identity`, `browkin_printed_ladder_ne`
* Equation `\eqref{eq:watson}` (lines 879--884): `watsonAlpha`, `watsonAlpha_mem_Ioo`,
  `watsonAlpha_cubic`, `minpoly_watsonAlpha`, `watson_ladder_identity`
* Equation `\eqref{eq:loxton}` (lines 884--889): `loxtonMu`, `loxtonMu_mem_Ioo`,
  `loxtonMu_cubic`, `minpoly_loxtonMu`, `loxton_ladder_rogersDilog`, `loxton_ladder_identity`,
  `loxton_ladder_complex_polylog`
* Equation `\eqref{eq:gm18}` (lines 889--894): `gordonMcIntoshPi18A`,
  `gordonMcIntoshPi18A_mem_Ioo`, `gordonMcIntoshPi18A_cubic`, `minpoly_gordonMcIntoshPi18A`,
  `gordonMcIntosh_pi18_ladder_identity`
* Conjecture , `\eqref{eq:p1}`, `\eqref{eq:p2}` (lines 1088--1135):
  `quarticV4LadderLHS`, `quarticC4LadderLHS`, `IsQuarticV4PalindromicLadder`,
  `IsQuarticC4PalindromicLadder`, `quarticBaseV4_wedge_cancellation`,
  `quarticV4LadderLHS_eq_rogersDilog`, `isQuarticV4PalindromicLadder_iff_rogersDilog`,
  `quarticV4Roots_wedge_and_rogersDilog`, `quarticBaseC4_wedge_cancellation`,
  `quarticC4LadderLHS_eq_rogersDilog`, `isQuarticC4PalindromicLadder_iff_rogersDilog`,
  `quarticC4Roots_wedge_and_rogersDilog`, `palindromic_quartic_conjecture_rogersDilog`

## Formalization notes

* In Section 8 (`arXiv:2608.23792v1`, `\eqref{eq:browkin}`, line 876), the printed display
  $L_{\mathbb{R}}(x^6) - 6 L_{\mathbb{R}}(x^3) + L_{\mathbb{R}}(x^2) + 18 L_{\mathbb{R}}(x)
  = 4\pi^2 / 3$ at $x = (\sqrt{13} - 1) / 6$ omits the coefficient $3$ on $L_{\mathbb{R}}(x^2)$.
  The true identity has $+ 3 L_{\mathbb{R}}(x^2)$ (`browkin_ladder_identity`), and since
  $L_{\mathbb{R}}(x^2) > 0$, the printed equation is strictly false (`browkin_printed_ladder_ne`).
-/

public section

namespace Papers.arxiv_2608_23792

open Polynomial Set

/-! ### Private Helpers for Anharmonic Orbits, Five-Term Rows, and Minimal Polynomials -/

private lemma lt_sqrt_of_sq_lt_local {a b : ℝ} (ha : 0 ≤ a) (h : a ^ 2 < b) :
    a < Real.sqrt b :=
  Real.sqrt_sq ha ▸ Real.sqrt_lt_sqrt (sq_nonneg a) h

private lemma sqrt_lt_of_lt_sq_local {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a < b ^ 2) :
    Real.sqrt a < b :=
  Real.sqrt_sq hb ▸ Real.sqrt_lt_sqrt ha h

private lemma rogersDilog_neg_orbit {a b : ℝ} (ha : a < 1) (hab : a = b * (a - 1)) :
    Real.rogersDilog a = -Real.rogersDilog b := by
  have hb : b = a / (a - 1) := by
    rw [eq_div_iff (sub_ne_zero.mpr ha.ne)]; exact hab.symm
  rw [hb, Real.rogersDilog_div_sub_one ha, neg_neg]

private lemma rogersDilog_pos_inv {a b : ℝ} (ha : 0 < a) (hab : a * b = 1) :
    Real.rogersDilog a = Real.pi ^ 2 / 3 - Real.rogersDilog b := by
  have hb : a⁻¹ = b := inv_eq_of_mul_eq_one_right hab
  have h := rogersDilog_add_inv_of_pos ha
  rw [hb] at h; linarith

private lemma rogersDilog_add_compl {b c : ℝ} (hbc : b + c = 1) :
    Real.rogersDilog c = Real.pi ^ 2 / 6 - Real.rogersDilog b := by
  have hc : c = 1 - b := by linarith
  rw [hc]; linarith [rogersDilog_add_one_sub_univ b]

private lemma rogersFiveTerm_row_neg {x y p u v : ℝ}
    (hx : x < 0) (hy : y < 0) (hp : 1 < p)
    (hxy : x * y = p) (hu : x * (1 - y) = u * (1 - p)) (hv : y * (1 - x) = v * (1 - p)) :
    Real.rogersDilog x + Real.rogersDilog y - Real.rogersDilog p -
      Real.rogersDilog u - Real.rogersDilog v = -(Real.pi ^ 2) := by
  have h1p : 1 - p ≠ 0 := by linarith
  have hu' : x * (1 - y) / (1 - x * y) = u := by rw [hxy, div_eq_iff h1p]; exact hu
  have hv' : y * (1 - x) / (1 - x * y) = v := by rw [hxy, div_eq_iff h1p]; exact hv
  have hft := rogersFiveTerm_eq (x := x) (y := y) (by rwa [hxy])
  rw [rogersFiveTerm_def, hu', hv', hxy,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx, hy, hp⟩ h] at hft
  exact hft

private lemma rogersFiveTerm_row_zero {x y p u v : ℝ}
    (h1p : 1 - p ≠ 0) (hcond : ¬ (x < 0 ∧ y < 0 ∧ 1 < p))
    (hxy : x * y = p) (hu : x * (1 - y) = u * (1 - p)) (hv : y * (1 - x) = v * (1 - p)) :
    Real.rogersDilog x + Real.rogersDilog y - Real.rogersDilog p -
      Real.rogersDilog u - Real.rogersDilog v = 0 := by
  have hu' : x * (1 - y) / (1 - x * y) = u := by rw [hxy, div_eq_iff h1p]; exact hu
  have hv' : y * (1 - x) / (1 - x * y) = v := by rw [hxy, div_eq_iff h1p]; exact hv
  have hft := rogersFiveTerm_eq (x := x) (y := y) (by rwa [hxy])
  rw [rogersFiveTerm_def, hu', hv', hxy,
    ite_eq_right_iff.mpr fun h ↦ absurd h hcond] at hft
  exact hft

private lemma not_even_num_and_den (q : ℚ) (hn : (q.num : ZMod 2) = 0)
    (hd : (q.den : ZMod 2) = 0) : False := by
  have h2n : (2 : ℤ) ∣ q.num := (ZMod.intCast_zmod_eq_zero_iff_dvd q.num 2).mp hn
  have h2d : 2 ∣ q.den := (ZMod.natCast_eq_zero_iff q.den 2).mp hd
  have h2d' : (2 : ℤ) ∣ (q.den : ℤ) := Int.natCast_dvd_natCast.mpr h2d
  have hunit : IsUnit (2 : ℤ) := q.isCoprime_num_den.isUnit_of_dvd' h2n h2d'
  exact absurd (Int.isUnit_iff.mp hunit) (by decide)

private lemma not_rat_root_cubic_odd (c₂ c₁ c₀ : ℤ)
    (hc₂ : (c₂ : ZMod 2) = 0) (hc₁ : (c₁ : ZMod 2) = 1) (hc₀ : (c₀ : ZMod 2) = 1) (q : ℚ) :
    ¬ (X ^ 3 + C (c₂ : ℚ) * X ^ 2 + C (c₁ : ℚ) * X + C (c₀ : ℚ) : ℚ[X]).IsRoot q := by
  intro hroot
  simp only [IsRoot.def, eval_add, eval_mul, eval_pow, eval_C, eval_X] at hroot
  have hd_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  rw [← Rat.num_div_den q] at hroot
  have hclear : (q.num : ℚ) ^ 3 + (c₂ : ℚ) * (q.num : ℚ) ^ 2 * (q.den : ℚ) +
      (c₁ : ℚ) * (q.num : ℚ) * (q.den : ℚ) ^ 2 + (c₀ : ℚ) * (q.den : ℚ) ^ 3 = 0 := by
    field_simp [hd_ne] at hroot
    linarith
  have hz : q.num ^ 3 + c₂ * q.num ^ 2 * (q.den : ℤ) +
      c₁ * q.num * (q.den : ℤ) ^ 2 + c₀ * (q.den : ℤ) ^ 3 = 0 := by
    exact_mod_cast hclear
  have hm := congrArg (Int.cast : ℤ → ZMod 2) hz
  push_cast at hm
  rw [hc₂, hc₁, hc₀] at hm
  have hpair : ∀ a b : ZMod 2,
      a ^ 3 + 0 * a ^ 2 * b + 1 * a * b ^ 2 + 1 * b ^ 3 = 0 → a = 0 ∧ b = 0 := by decide
  obtain ⟨hn, hd⟩ := hpair (q.num : ZMod 2) (q.den : ZMod 2) hm
  exact not_even_num_and_den q hn hd

private lemma minpoly_cubic_odd {x : ℝ} (c₂ c₁ c₀ : ℤ)
    (hc₂ : (c₂ : ZMod 2) = 0) (hc₁ : (c₁ : ZMod 2) = 1) (hc₀ : (c₀ : ZMod 2) = 1)
    (f : ℚ[X]) (hf : f = X ^ 3 + C (c₂ : ℚ) * X ^ 2 + C (c₁ : ℚ) * X + C (c₀ : ℚ))
    (heval : Polynomial.aeval x f = 0) :
    minpoly ℚ x = f := by
  have hf_mon : f.Monic := by rw [hf]; monicity!
  have hf_deg : f.natDegree = 3 := by rw [hf]; compute_degree!
  have hf_irr : Irreducible f := by
    refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hf_deg]; decide) fun q hq ↦ ?_
    rw [hf] at hq
    exact not_rat_root_cubic_odd c₂ c₁ c₀ hc₂ hc₁ hc₀ q hq
  exact (minpoly.eq_of_irreducible_of_monic hf_irr heval hf_mon).symm

/-! ### 1. Browkin's Quadratic Ladder over $\mathbb{Q}(\sqrt{13})$ -/

/-- Browkin's quadratic ladder base $x = (\sqrt{13} - 1) / 6 \in \mathbb{Q}(\sqrt{13})$. -/
noncomputable def browkinBaseX : ℝ := (Real.sqrt 13 - 1) / 6

/-- Definitional unfolding of `browkinBaseX`. -/
theorem browkinBaseX_def : browkinBaseX = (Real.sqrt 13 - 1) / 6 := by rfl

/-- `browkinBaseX` lies strictly in the open unit interval $(0, 1)$. -/
theorem browkinBaseX_mem_Ioo : browkinBaseX ∈ Set.Ioo 0 1 := by
  rw [browkinBaseX_def, Set.mem_Ioo]
  have hgt : 3 < Real.sqrt 13 := lt_sqrt_of_sq_lt_local (by norm_num) (by norm_num)
  have hlt : Real.sqrt 13 < 4 := sqrt_lt_of_lt_sq_local (by norm_num) (by norm_num) (by norm_num)
  constructor <;> linarith

/-- `browkinBaseX` satisfies the quadratic base equation $3x^2 + x - 1 = 0$. -/
theorem browkinBaseX_quadratic : 3 * browkinBaseX ^ 2 + browkinBaseX - 1 = 0 := by
  rw [browkinBaseX_def]
  linear_combination (1 / 12 : ℝ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)

/-- `browkinBaseX` is a root of $3X^2 + X - 1 \in \mathbb{Q}[X]$. -/
theorem aeval_browkinBaseX :
    Polynomial.aeval browkinBaseX (3 * X ^ 2 + X - 1 : ℚ[X]) = 0 := by
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, aeval_X, map_one]
  exact browkinBaseX_quadratic

private lemma not_rat_root_browkin (q : ℚ) :
    ¬ (X ^ 2 + C (1 / 3 : ℚ) * X - C (1 / 3 : ℚ) : ℚ[X]).IsRoot q := by
  intro hroot
  simp only [IsRoot.def, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X] at hroot
  have hd_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  rw [← Rat.num_div_den q] at hroot
  have hclear : (3 : ℚ) * (q.num : ℚ) ^ 2 + (q.num : ℚ) * (q.den : ℚ) - (q.den : ℚ) ^ 2 = 0 := by
    field_simp [hd_ne] at hroot
    linarith
  have hz : 3 * q.num ^ 2 + q.num * (q.den : ℤ) - (q.den : ℤ) ^ 2 = 0 := by
    exact_mod_cast hclear
  have hm := congrArg (Int.cast : ℤ → ZMod 2) hz
  push_cast at hm
  have hpair : ∀ a b : ZMod 2, (3 : ZMod 2) * a ^ 2 + a * b - b ^ 2 = 0 → a = 0 ∧ b = 0 := by
    decide
  obtain ⟨hn, hd⟩ := hpair (q.num : ZMod 2) (q.den : ZMod 2) hm
  exact not_even_num_and_den q hn hd

/-- The quadratic base polynomial $3X^2 + X - 1 \in \mathbb{Q}[X]$ is irreducible over
$\mathbb{Q}$. -/
theorem irreducible_browkinBasePoly : Irreducible (3 * X ^ 2 + X - 1 : ℚ[X]) := by
  have hdeg : (3 * X ^ 2 + X - 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) fun q hq ↦ ?_
  refine not_rat_root_browkin q ?_
  rw [IsRoot.def] at hq ⊢
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_ofNat] at hq ⊢
  linarith

/-- The minimal polynomial of `browkinBaseX` over $\mathbb{Q}$ is
$X^2 + \frac{1}{3} X - \frac{1}{3}$. -/
theorem minpoly_browkinBaseX :
    minpoly ℚ browkinBaseX = X ^ 2 + C (1 / 3 : ℚ) * X - C (1 / 3 : ℚ) := by
  let f : ℚ[X] := X ^ 2 + C (1 / 3 : ℚ) * X - C (1 / 3 : ℚ)
  have hf_mon : f.Monic := by dsimp only [f]; monicity!
  have hf_deg : f.natDegree = 2 := by dsimp only [f]; compute_degree!
  have hf_irr : Irreducible f :=
    irreducible_of_degree_le_three_of_not_isRoot (by rw [hf_deg]; decide) not_rat_root_browkin
  have hf_eval : Polynomial.aeval browkinBaseX f = 0 := by
    dsimp only [f]
    simp only [map_sub, map_add, map_pow, map_mul, aeval_C, aeval_X, eq_ratCast]
    push_cast; linarith [browkinBaseX_quadratic]
  exact (minpoly.eq_of_irreducible_of_monic hf_irr hf_eval hf_mon).symm

private lemma browkin_lin_comb {P v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
    v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36
    v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 v47 v48 : ℝ}
    (r1 : v0 + v0 - v1 - v2 - v2 = -P) (r2 : v3 + v4 - v5 - v6 - v7 = -P)
    (r3 : v3 + v8 - v4 - v9 - v10 = 0) (r4 : v11 + v12 - v10 - v13 - v14 = 0)
    (r5 : v15 + v16 - v17 - v0 - v18 = 0) (r6 : v9 + v19 - v20 - v6 - v21 = -P)
    (r7 : v22 + v23 - v10 - v24 - v25 = 0) (r8 : v18 + v26 - v27 - v28 - v6 = -P)
    (r9 : v19 + v29 - v10 - v11 - v22 = 0) (n1 : v13 = -v30) (n2 : v3 = -v31) (n3 : v24 = -v32)
    (n4 : v11 = -v33) (n5 : v15 = -v34) (n6 : v22 = -v35) (n7 : v25 = -v36) (n8 : v14 = -v17)
    (n9 : v26 = -v37) (n10 : v19 = -v10) (n11 : v29 = -v38) (n12 : v23 = -v39)
    (n13 : v16 = -v8) (n14 : v12 = -v40) (p1 : v2 = P / 3 - v30) (p2 : v7 = P / 3 - v41)
    (p3 : v21 = P / 3 - v37) (p4 : v6 = P / 3 - v42) (p5 : v28 = P / 3 - v43)
    (p6 : v27 = P / 3 - v44) (p7 : v20 = P / 3 - v45) (p8 : v5 = P / 3 - v8)
    (p9 : v1 = P / 3 - v46) (c1 : v31 = P / 6 - v40) (c2 : v32 = P / 6 - v8)
    (c3 : v34 = P / 6 - v39) (c4 : v41 = P / 6 - v45) (c5 : v35 = P / 6 - v38)
    (c6 : v36 = P / 6 - v44) (c7 : v17 = P / 6 - v43) (c8 : v10 = P / 6 - v42)
    (c9 : v33 = P / 6 - v47) (c10 : v30 = P / 6 - v48) :
    v46 - 6 * v48 + 3 * v47 + 18 * v42 = 4 * P / 3 := by
  linear_combination r1 + 2 * r2 + 2 * r3 + 4 * r4 + 2 * r5 + 2 * r6 + 2 * r7 + 2 * r8 + r9 +
    4 * n1 - 4 * n2 + 2 * n3 - 3 * n4 - 2 * n5 - n6 + 2 * n7 + 4 * n8 - 2 * n9 - 3 * n10 -
    n11 - 2 * n12 - 2 * n13 - 4 * n14 + 2 * p1 + 2 * p2 + 2 * p3 + 6 * p4 + 2 * p5 + 2 * p6 +
    2 * p7 + 2 * p8 + p9 + 4 * c1 - 2 * c2 + 2 * c3 - 2 * c4 + c5 - 2 * c6 - 2 * c7 +
    12 * c8 + 3 * c9 - 6 * c10

private lemma browkin_ladder_of_sq {s : ℝ} (hs : s ^ 2 = 13)
    (hs_lo : 18 / 5 < s) (hs_hi : s < 37 / 10) :
    Real.rogersDilog (((s - 1) / 6) ^ 6) - 6 * Real.rogersDilog (((s - 1) / 6) ^ 3) +
      3 * Real.rogersDilog (((s - 1) / 6) ^ 2) + 18 * Real.rogersDilog ((s - 1) / 6) =
        4 * Real.pi ^ 2 / 3 := by
  have hx2 : ((s - 1) / 6) ^ 2 = (7 - s) / 18 := by linear_combination (1 / 36 : ℝ) * hs
  have hx3 : ((s - 1) / 6) ^ 3 = (2 * s - 5) / 27 := by
    linear_combination (s / 216 - 1 / 72) * hs
  have hx6 : ((s - 1) / 6) ^ 6 = (77 - 20 * s) / 729 := by
    rw [show ((s - 1) / 6) ^ 6 = (((s - 1) / 6) ^ 3) ^ 2 by ring, hx3]
    linear_combination (4 / 729 : ℝ) * hs
  have r1 := rogersFiveTerm_row_neg (x := -2 * s - 5) (y := -2 * s - 5) (p := 20 * s + 77)
    (u := (s + 16) / 18) (v := (s + 16) / 18)
    (by linarith only [hs_lo]) (by linarith only [hs_lo]) (by linarith only [hs_lo])
    (by linear_combination (4 : ℝ) * hs) (by linear_combination (-26 / 9 : ℝ) * hs)
    (by linear_combination (-26 / 9 : ℝ) * hs)
  have r2 := rogersFiveTerm_row_neg (x := -4 - s) (y := -1) (p := s + 4)
    (u := (1 + s) / 2) (v := (s - 1) / 2)
    (by linarith only [hs_lo]) (by norm_num) (by linarith only [hs_lo])
    (by ring) (by linear_combination (1 / 2 : ℝ) * hs) (by linear_combination (1 / 2 : ℝ) * hs)
  have r3 := rogersFiveTerm_row_zero (x := -4 - s) (y := (4 - s) / 3) (p := -1)
    (u := (-3 - s) / 2) (v := (7 - s) / 6) (by norm_num) (fun h ↦ by linarith only [h.2.1, hs_hi])
    (by linear_combination (1 / 3 : ℝ) * hs) (by linear_combination (-1 / 3 : ℝ) * hs)
    (by linear_combination (-1 / 3 : ℝ) * hs)
  have r4 := rogersFiveTerm_row_zero (x := (-5 - s) / 2) (y := (-4 + s) / 3) (p := (7 - s) / 6)
    (u := -2 * s - 4) (v := 2 - s) (by linarith only [hs_lo])
    (fun h ↦ by linarith only [h.2.2, hs_lo])
    (by linear_combination (-1 / 6 : ℝ) * hs) (by linear_combination (1 / 2 : ℝ) * hs)
    (by linear_combination (1 / 3 : ℝ) * hs)
  have r5 := rogersFiveTerm_row_zero (x := (-2 * s - 5) / 3) (y := (3 - s) / 4)
    (p := (11 - s) / 12) (u := -2 * s - 5) (v := -2) (by linarith only [hs_lo])
    (fun h ↦ by linarith only [h.2.2, hs_lo])
    (by linear_combination (1 / 6 : ℝ) * hs) (by ring) (by linear_combination (-1 / 6 : ℝ) * hs)
  have r6 := rogersFiveTerm_row_neg (x := (-3 - s) / 2) (y := (1 - s) / 2) (p := (s + 5) / 2)
    (u := (1 + s) / 2) (v := (7 - s) / 2)
    (by linarith only [hs_lo]) (by linarith only [hs_lo]) (by linarith only [hs_lo])
    (by linear_combination (1 / 4 : ℝ) * hs) (by ring) (by linear_combination (-1 / 2 : ℝ) * hs)
  have r7 := rogersFiveTerm_row_zero (x := (-1 - s) / 2) (y := (5 - 2 * s) / 9)
    (p := (7 - s) / 6) (u := -s - 3) (v := (-2 - s) / 3) (by linarith only [hs_lo])
    (fun h ↦ by linarith only [h.2.2, hs_lo]) (by linear_combination (1 / 9 : ℝ) * hs)
    (by linear_combination (1 / 18 : ℝ) * hs) (by linear_combination (-1 / 18 : ℝ) * hs)
  have r8 := rogersFiveTerm_row_neg (x := -2) (y := (-5 - s) / 6) (p := (s + 5) / 3)
    (u := s - 1) (v := (1 + s) / 2) (by norm_num) (by linarith only [hs_lo])
    (by linarith only [hs_lo])
    (by ring) (by linear_combination (1 / 3 : ℝ) * hs) (by linear_combination (1 / 6 : ℝ) * hs)
  have r9 := rogersFiveTerm_row_zero (x := (1 - s) / 2) (y := (1 - s) / 6) (p := (7 - s) / 6)
    (u := (-5 - s) / 2) (v := (-1 - s) / 2) (by linarith only [hs_lo])
    (fun h ↦ by linarith only [h.2.2, hs_lo])
    (by linear_combination (1 / 12 : ℝ) * hs) (by ring) (by ring)
  have n1 := rogersDilog_neg_orbit (a := -2 * s - 4) (b := (32 - 2 * s) / 27)
    (by linarith only [hs_lo]) (by linear_combination (-4 / 27 : ℝ) * hs)
  have n2 := rogersDilog_neg_orbit (a := -4 - s) (b := (7 + s) / 12) (by linarith only [hs_lo])
    (by linear_combination (1 / 12 : ℝ) * hs)
  have n3 := rogersDilog_neg_orbit (a := -s - 3) (b := (s - 1) / 3) (by linarith only [hs_lo])
    (by linear_combination (1 / 3 : ℝ) * hs)
  have n4 := rogersDilog_neg_orbit (a := (-5 - s) / 2) (b := (11 + s) / 18)
    (by linarith only [hs_lo]) (by linear_combination (1 / 36 : ℝ) * hs)
  have n5 := rogersDilog_neg_orbit (a := (-2 * s - 5) / 3) (b := (s - 2) / 2)
    (by linarith only [hs_lo]) (by linear_combination (1 / 3 : ℝ) * hs)
  have n6 := rogersDilog_neg_orbit (a := (-1 - s) / 2) (b := (5 - s) / 2) (by linarith only [hs_lo])
    (by linear_combination (-1 / 4 : ℝ) * hs)
  have n7 := rogersDilog_neg_orbit (a := (-2 - s) / 3) (b := (s - 1) / 4) (by linarith only [hs_lo])
    (by linear_combination (1 / 12 : ℝ) * hs)
  have n8 := rogersDilog_neg_orbit (a := 2 - s) (b := (11 - s) / 12) (by linarith only [hs_lo])
    (by linear_combination (-1 / 12 : ℝ) * hs)
  have n9 := rogersDilog_neg_orbit (a := (-5 - s) / 6) (b := (7 + s) / 18)
    (by linarith only [hs_lo]) (by linear_combination (1 / 108 : ℝ) * hs)
  have n10 := rogersDilog_neg_orbit (a := (1 - s) / 2) (b := (7 - s) / 6) (by linarith only [hs_lo])
    (by linear_combination (-1 / 12 : ℝ) * hs)
  have n11 := rogersDilog_neg_orbit (a := (1 - s) / 6) (b := (s - 3) / 2) (by linarith only [hs_lo])
    (by linear_combination (1 / 12 : ℝ) * hs)
  have n12 := rogersDilog_neg_orbit (a := (5 - 2 * s) / 9) (b := (4 - s) / 2)
    (by linarith only [hs_lo]) (by linear_combination (-1 / 9 : ℝ) * hs)
  have n13 := rogersDilog_neg_orbit (a := (3 - s) / 4) (b := (4 - s) / 3) (by linarith only [hs_lo])
    (by linear_combination (-1 / 12 : ℝ) * hs)
  have n14 := rogersDilog_neg_orbit (a := (-4 + s) / 3) (b := (5 - s) / 12)
    (by linarith only [hs_hi]) (by linear_combination (1 / 36 : ℝ) * hs)
  have p1 := rogersDilog_pos_inv (a := (s + 16) / 18) (b := (32 - 2 * s) / 27)
    (by linarith only [hs_lo]) (by linear_combination (-1 / 243 : ℝ) * hs)
  have p2 := rogersDilog_pos_inv (a := (s - 1) / 2) (b := (1 + s) / 6) (by linarith only [hs_lo])
    (by linear_combination (1 / 12 : ℝ) * hs)
  have p3 := rogersDilog_pos_inv (a := (7 - s) / 2) (b := (7 + s) / 18) (by linarith only [hs_hi])
    (by linear_combination (-1 / 36 : ℝ) * hs)
  have p4 := rogersDilog_pos_inv (a := (1 + s) / 2) (b := (s - 1) / 6) (by linarith only [hs_lo])
    (by linear_combination (1 / 12 : ℝ) * hs)
  have p5 := rogersDilog_pos_inv (a := s - 1) (b := (1 + s) / 12) (by linarith only [hs_lo])
    (by linear_combination (1 / 12 : ℝ) * hs)
  have p6 := rogersDilog_pos_inv (a := (s + 5) / 3) (b := (5 - s) / 4) (by linarith only [hs_lo])
    (by linear_combination (-1 / 12 : ℝ) * hs)
  have p7 := rogersDilog_pos_inv (a := (s + 5) / 2) (b := (5 - s) / 6) (by linarith only [hs_lo])
    (by linear_combination (-1 / 12 : ℝ) * hs)
  have p8 := rogersDilog_pos_inv (a := s + 4) (b := (4 - s) / 3) (by linarith only [hs_lo])
    (by linear_combination (-1 / 3 : ℝ) * hs)
  have p9 := rogersDilog_pos_inv (a := 20 * s + 77) (b := (77 - 20 * s) / 729)
    (by linarith only [hs_lo]) (by linear_combination (-400 / 729 : ℝ) * hs)
  have c1 := rogersDilog_add_compl (b := (5 - s) / 12) (c := (7 + s) / 12) (by ring)
  have c2 := rogersDilog_add_compl (b := (4 - s) / 3) (c := (s - 1) / 3) (by ring)
  have c3 := rogersDilog_add_compl (b := (4 - s) / 2) (c := (s - 2) / 2) (by ring)
  have c4 := rogersDilog_add_compl (b := (5 - s) / 6) (c := (1 + s) / 6) (by ring)
  have c5 := rogersDilog_add_compl (b := (s - 3) / 2) (c := (5 - s) / 2) (by ring)
  have c6 := rogersDilog_add_compl (b := (5 - s) / 4) (c := (s - 1) / 4) (by ring)
  have c7 := rogersDilog_add_compl (b := (1 + s) / 12) (c := (11 - s) / 12) (by ring)
  have c8 := rogersDilog_add_compl (b := (s - 1) / 6) (c := (7 - s) / 6) (by ring)
  have c9 := rogersDilog_add_compl (b := (7 - s) / 18) (c := (11 + s) / 18) (by ring)
  have c10 := rogersDilog_add_compl (b := (2 * s - 5) / 27) (c := (32 - 2 * s) / 27) (by ring)
  rw [hx2, hx3, hx6]
  exact browkin_lin_comb r1 r2 r3 r4 r5 r6 r7 r8 r9 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13
    n14 p1 p2 p3 p4 p5 p6 p7 p8 p9 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10

/-- Sharp Browkin quadratic ladder over $\mathbb{Q}(\sqrt{13})$: for $x = (\sqrt{13} - 1) / 6$,
$L_{\mathbb{R}}(x^6) - 6 L_{\mathbb{R}}(x^3) + 3 L_{\mathbb{R}}(x^2) + 18 L_{\mathbb{R}}(x)
= \frac{4\pi^2}{3}$. -/
theorem browkin_ladder_identity :
    Real.rogersDilog (browkinBaseX ^ 6) - 6 * Real.rogersDilog (browkinBaseX ^ 3) +
      3 * Real.rogersDilog (browkinBaseX ^ 2) + 18 * Real.rogersDilog browkinBaseX =
        4 * Real.pi ^ 2 / 3 := by
  rw [browkinBaseX_def]
  exact browkin_ladder_of_sq (Real.sq_sqrt (by norm_num))
    (lt_sqrt_of_sq_lt_local (by norm_num) (by norm_num))
    (sqrt_lt_of_lt_sq_local (by norm_num) (by norm_num) (by norm_num))

/-- Counterexample to the misprinted Browkin equation: omitting the coefficient $3$ on
$L_{\mathbb{R}}(x^2)$ yields a strictly false equality at $x = (\sqrt{13} - 1) / 6$. -/
theorem browkin_printed_ladder_ne :
    Real.rogersDilog (browkinBaseX ^ 6) - 6 * Real.rogersDilog (browkinBaseX ^ 3) +
      Real.rogersDilog (browkinBaseX ^ 2) + 18 * Real.rogersDilog browkinBaseX ≠
        4 * Real.pi ^ 2 / 3 := by
  have hx := browkinBaseX_mem_Ioo
  have hx2_pos : 0 < browkinBaseX ^ 2 := sq_pos_of_pos hx.1
  have hx2_lt1 : browkinBaseX ^ 2 < 1 := by nlinarith [hx.1, hx.2]
  have hLR_pos : 0 < Real.rogersDilog (browkinBaseX ^ 2) :=
    Real.rogersDilog_pos hx2_pos hx2_lt1.le
  intro heq
  linarith [browkin_ladder_identity]

/-! ### 2. Watson's $\pi / 7$ Cubic Ladder -/

/-- Watson's cubic ladder base $\alpha = \frac{1}{2} \sec\frac{2\pi}{7}
= \bigl(2 \cos\frac{2\pi}{7}\bigr)^{-1}$. -/
noncomputable def watsonAlpha : ℝ := 1 / (2 * Real.cos (2 * Real.pi / 7))

/-- Definitional unfolding of `watsonAlpha`. -/
theorem watsonAlpha_def : watsonAlpha = 1 / (2 * Real.cos (2 * Real.pi / 7)) := by rfl

/-- `watsonAlpha` lies strictly in $(0, 1)$. -/
theorem watsonAlpha_mem_Ioo : watsonAlpha ∈ Set.Ioo 0 1 := by
  rw [watsonAlpha_def, Set.mem_Ioo]
  have hpi := Real.pi_pos
  have hc_gt : 1 / 2 < Real.cos (2 * Real.pi / 7) := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (by linarith)
  have hc_lt : Real.cos (2 * Real.pi / 7) < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  exact ⟨by positivity, (div_lt_one (by linarith)).mpr (by linarith)⟩

private lemma inv_cubic_of_mul_eq_one {x u : ℝ} (hxu : x * u = 1)
    (hu : u ^ 3 + u ^ 2 - 2 * u - 1 = 0) :
    x ^ 3 + 2 * x ^ 2 - x - 1 = 0 := by
  linear_combination -x ^ 3 * hu +
    (x ^ 2 * u ^ 2 + x ^ 2 * u - 2 * x ^ 2 + x * u + x + 1) * hxu

/-- `watsonAlpha` satisfies the cubic base equation $\alpha^3 + 2\alpha^2 - \alpha - 1 = 0$. -/
theorem watsonAlpha_cubic :
    watsonAlpha ^ 3 + 2 * watsonAlpha ^ 2 - watsonAlpha - 1 = 0 := by
  have hpi := Real.pi_pos
  set φ : ℝ := Real.pi / 7
  set z : ℝ := Real.cos φ
  have hz_pos : 0 < z := Real.cos_pos_of_mem_Ioo ⟨by dsimp [φ]; linarith, by dsimp [φ]; linarith⟩
  have hcos43 : Real.cos (4 * φ) + Real.cos (3 * φ) = 0 := by
    rw [show 4 * φ = Real.pi - 3 * φ by dsimp [φ]; ring, Real.cos_pi_sub]; ring
  have hc2 : Real.cos (2 * φ) = 2 * z ^ 2 - 1 := Real.cos_two_mul φ
  have hc3 : Real.cos (3 * φ) = 4 * z ^ 3 - 3 * z := Real.cos_three_mul φ
  have hc4 : Real.cos (4 * φ) = 8 * z ^ 4 - 8 * z ^ 2 + 1 := by
    rw [show 4 * φ = 2 * (2 * φ) by ring, Real.cos_two_mul, hc2]; ring
  have hfac : (z + 1) * (8 * z ^ 3 - 4 * z ^ 2 - 4 * z + 1) = 0 := by
    linear_combination (hc4 ▸ hc3 ▸ hcos43 :
      (8 * z ^ 4 - 8 * z ^ 2 + 1) + (4 * z ^ 3 - 3 * z) = 0)
  have hz_cub : 8 * z ^ 3 - 4 * z ^ 2 - 4 * z + 1 = 0 :=
    (mul_eq_zero.mp hfac).resolve_left (by linarith)
  have hu_eq : 2 * Real.cos (2 * Real.pi / 7) = 4 * z ^ 2 - 2 := by
    rw [show 2 * Real.pi / 7 = 2 * φ by dsimp [φ]; ring, hc2]; ring
  have hu_cub : (2 * Real.cos (2 * Real.pi / 7)) ^ 3 + (2 * Real.cos (2 * Real.pi / 7)) ^ 2 -
      2 * (2 * Real.cos (2 * Real.pi / 7)) - 1 = 0 := by
    rw [hu_eq]
    linear_combination (8 * z ^ 3 + 4 * z ^ 2 - 4 * z - 1) * hz_cub
  have hu_ne : 2 * Real.cos (2 * Real.pi / 7) ≠ 0 := by
    rw [show 2 * Real.pi / 7 = 2 * φ by dsimp [φ]; ring]
    exact mul_ne_zero two_ne_zero
      (Real.cos_pos_of_mem_Ioo ⟨by dsimp [φ]; linarith, by dsimp [φ]; linarith⟩).ne'
  exact inv_cubic_of_mul_eq_one (by rw [watsonAlpha_def]; exact one_div_mul_cancel hu_ne) hu_cub

/-- The minimal polynomial of `watsonAlpha` over $\mathbb{Q}$ is $X^3 + 2X^2 - X - 1$. -/
theorem minpoly_watsonAlpha : minpoly ℚ watsonAlpha = X ^ 3 + 2 * X ^ 2 - X - 1 := by
  refine minpoly_cubic_odd 2 (-1) (-1) (by decide) (by decide) (by decide) _ ?_ ?_
  · simp only [map_intCast]; ring
  · simp only [map_sub, map_add, map_pow, map_mul, aeval_X, map_one, map_ofNat]
    exact watsonAlpha_cubic

private lemma watson_lin_comb {P v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : ℝ}
    (r1 : v0 + v1 - v2 - v2 - v3 = -P) (r2 : v4 + v5 - v6 - v7 - v1 = 0)
    (r3 : v1 + v8 - v9 - v7 - v0 = 0) (n1 : v7 = -v10) (n2 : v0 = -v11) (n3 : v4 = -v12)
    (n4 : v8 = -v13) (n5 : v5 = -v14) (p1 : v3 = P / 3 - v6) (p2 : v2 = P / 3 - v15)
    (c1 : v14 = P / 6 - v10) (c2 : v15 = P / 6 - v12) (c3 : v11 = P / 6 - v13)
    (c4 : v9 = P / 6 - v6) :
    v10 - v12 = P / 42 := by
  linear_combination (2 / 7 : ℝ) * r1 + (3 / 7 : ℝ) * r2 + (1 / 7 : ℝ) * r3 +
    (4 / 7 : ℝ) * n1 - (1 / 7 : ℝ) * n2 - (3 / 7 : ℝ) * n3 - (1 / 7 : ℝ) * n4 -
    (3 / 7 : ℝ) * n5 + (2 / 7 : ℝ) * p1 + (4 / 7 : ℝ) * p2 + (3 / 7 : ℝ) * c1 -
    (4 / 7 : ℝ) * c2 + (1 / 7 : ℝ) * c3 + (1 / 7 : ℝ) * c4

private lemma watson_ladder_of_cubic {a : ℝ} (ha0 : 0 < a)
    (ha_cub : a ^ 3 + 2 * a ^ 2 - a - 1 = 0) :
    Real.rogersDilog a - Real.rogersDilog (a ^ 2) = Real.pi ^ 2 / 42 := by
  have ha_lo : 4 / 5 < a := by
    have hdiff : (a - 4 / 5) * (a ^ 2 + 14 / 5 * a + 31 / 25) = 1 / 125 := by
      linear_combination ha_cub
    have hquad : 0 < a ^ 2 + 14 / 5 * a + 31 / 25 := by positivity
    nlinarith only [hdiff, hquad]
  have ha_hi : a < 5 / 6 := by
    have hdiff : (5 / 6 - a) * (a ^ 2 + 17 / 6 * a + 49 / 36) = 29 / 216 := by
      linear_combination -ha_cub
    have hquad : 0 < a ^ 2 + 17 / 6 * a + 49 / 36 := by positivity
    nlinarith only [hdiff, hquad]
  have ha2_lo : 16 / 25 < a ^ 2 := by nlinarith only [ha_lo]
  have ha2_hi : a ^ 2 < 25 / 36 := by nlinarith only [ha0, ha_hi]
  have r1 := rogersFiveTerm_row_neg (x := -a ^ 2 - 2 * a) (y := -a ^ 2 - 2 * a + 1) (p := a + 2)
    (u := a + 2) (v := a ^ 2 + 2 * a) (by linarith only [ha_lo, ha2_lo])
    (by linarith only [ha_lo, ha2_lo]) (by linarith only [ha_lo])
    (by linear_combination (a + 2) * ha_cub) (by linear_combination (-a - 2) * ha_cub)
    (by linear_combination (-a - 1) * ha_cub)
  have r2 := rogersFiveTerm_row_zero (x := -a - 1) (y := -a ^ 2 - 2 * a + 2)
    (p := a ^ 2 + a - 1) (u := -a ^ 2 - 3 * a - 1) (v := -a ^ 2 - 2 * a + 1)
    (by linarith only [ha_hi, ha2_hi]) (fun h ↦ by linarith only [h.2.2, ha_hi, ha2_hi])
    (by linear_combination ha_cub) (by linear_combination (-a - 3) * ha_cub)
    (by linear_combination (-a - 2) * ha_cub)
  have r3 := rogersFiveTerm_row_zero (x := -a ^ 2 - 2 * a + 1) (y := -a ^ 2 - a + 1)
    (p := -a ^ 2 - a + 2) (u := -a ^ 2 - 3 * a - 1) (v := -a ^ 2 - 2 * a)
    (by linarith only [ha_lo, ha2_lo]) (fun h ↦ by linarith only [h.2.2, ha_lo, ha2_lo])
    (by linear_combination (a + 1) * ha_cub) (by linear_combination ha_cub) (by ring)
  have n1 := rogersDilog_neg_orbit (a := -a ^ 2 - 3 * a - 1) (b := a)
    (by linarith only [ha_lo, ha2_lo]) (by linear_combination ha_cub)
  have n2 := rogersDilog_neg_orbit (a := -a ^ 2 - 2 * a) (b := 2 * a ^ 2 + 3 * a - 3)
    (by linarith only [ha_lo, ha2_lo]) (by linear_combination (2 * a + 3) * ha_cub)
  have n3 := rogersDilog_neg_orbit (a := -a - 1) (b := a ^ 2) (by linarith only [ha_lo])
    (by linear_combination ha_cub)
  have n4 := rogersDilog_neg_orbit (a := -a ^ 2 - a + 1) (b := -2 * a ^ 2 - 3 * a + 4)
    (by linarith only [ha_lo, ha2_lo]) (by linear_combination (-2 * a - 1) * ha_cub)
  have n5 := rogersDilog_neg_orbit (a := -a ^ 2 - 2 * a + 2) (b := 1 - a)
    (by linarith only [ha_lo, ha2_lo]) (by linear_combination -ha_cub)
  have p1 := rogersDilog_pos_inv (a := a ^ 2 + 2 * a) (b := a ^ 2 + a - 1)
    (by linarith only [ha_lo, ha2_lo]) (by linear_combination (a + 1) * ha_cub)
  have p2 := rogersDilog_pos_inv (a := a + 2) (b := 1 - a ^ 2) (by linarith only [ha_lo])
    (by linear_combination -ha_cub)
  have c1 := rogersDilog_add_compl (b := a) (c := 1 - a) (by ring)
  have c2 := rogersDilog_add_compl (b := a ^ 2) (c := 1 - a ^ 2) (by ring)
  have c3 := rogersDilog_add_compl (b := -2 * a ^ 2 - 3 * a + 4) (c := 2 * a ^ 2 + 3 * a - 3)
    (by ring)
  have c4 := rogersDilog_add_compl (b := a ^ 2 + a - 1) (c := -a ^ 2 - a + 2) (by ring)
  exact watson_lin_comb r1 r2 r3 n1 n2 n3 n4 n5 p1 p2 c1 c2 c3 c4

/-- Watson's $\pi / 7$ cubic Rogers dilogarithm ladder: for
$\alpha = \frac{1}{2}\sec\frac{2\pi}{7}$,
$L_{\mathbb{R}}(\alpha) - L_{\mathbb{R}}(\alpha^2) = \frac{\pi^2}{42}$. -/
theorem watson_ladder_identity :
    Real.rogersDilog watsonAlpha - Real.rogersDilog (watsonAlpha ^ 2) = Real.pi ^ 2 / 42 :=
  watson_ladder_of_cubic watsonAlpha_mem_Ioo.1 watsonAlpha_cubic

/-! ### 3. Loxton's $\pi / 9$ Cubic Ladder and Gordon--McIntosh's $\pi / 18$ Cubic Ladder -/

/-- Loxton's cubic ladder base $\mu = 2 \cos\frac{4\pi}{9}$. -/
noncomputable def loxtonMu : ℝ := 2 * Real.cos (4 * Real.pi / 9)

/-- Definitional unfolding of `loxtonMu`. -/
theorem loxtonMu_def : loxtonMu = 2 * Real.cos (4 * Real.pi / 9) := by rfl

/-- `loxtonMu` lies strictly in $(0, 1)$. -/
theorem loxtonMu_mem_Ioo : loxtonMu ∈ Set.Ioo 0 1 := by
  rw [loxtonMu_def, Set.mem_Ioo]
  have hpi := Real.pi_pos
  have hc_pos : 0 < Real.cos (4 * Real.pi / 9) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hc_lt : Real.cos (4 * Real.pi / 9) < 1 / 2 := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (by linarith)
  constructor <;> linarith

/-- `loxtonMu` satisfies the cubic base equation $\mu^3 - 3\mu + 1 = 0$. -/
theorem loxtonMu_cubic : loxtonMu ^ 3 - 3 * loxtonMu + 1 = 0 := by
  rw [loxtonMu_def]
  have h3 := Real.cos_three_mul (4 * Real.pi / 9)
  have hval : Real.cos (3 * (4 * Real.pi / 9)) = -(1 / 2 : ℝ) := by
    rw [show 3 * (4 * Real.pi / 9) = Real.pi / 3 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_three]
  rw [hval] at h3
  linear_combination -2 * h3

/-- The minimal polynomial of `loxtonMu` over $\mathbb{Q}$ is $X^3 - 3X + 1$. -/
theorem minpoly_loxtonMu : minpoly ℚ loxtonMu = X ^ 3 - 3 * X + 1 := by
  refine minpoly_cubic_odd 0 (-3) 1 (by decide) (by decide) (by decide) _ ?_ ?_
  · simp only [map_intCast]; ring
  · simp only [map_add, map_sub, map_pow, map_mul, aeval_X, map_one, map_ofNat]
    exact loxtonMu_cubic

private lemma loxton_lin_comb {P v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
    v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 : ℝ}
    (r1 : v0 + v1 - v2 - v3 - v4 = -P) (r2 : v0 + v5 - v1 - v6 - v7 = 0)
    (r3 : v8 + v9 - v10 - v11 - v2 = -P) (r4 : v12 + v5 - v13 - v14 - v15 = 0)
    (r5 : v16 + v9 - v17 - v8 - v14 = 0) (r6 : v18 + v9 - v19 - v6 - v16 = 0)
    (r7 : v1 + v13 - v20 - v6 - v14 = 0) (n1 : v0 = -v21) (n2 : v8 = -v22) (n3 : v6 = -v23)
    (n4 : v12 = -v24) (n5 : v14 = -v7) (n6 : v16 = -v25) (n7 : v18 = -v26) (n8 : v1 = -v27)
    (n9 : v13 = -v28) (n10 : v9 = -v29) (n11 : v30 = -v31) (p1 : v10 = P / 3 - v32)
    (p2 : v4 = P / 3 - v22) (p3 : v3 = P / 3 - v17) (p4 : v2 = P / 3 - v33)
    (p5 : v11 = P / 3 - v31) (c1 : v21 = P / 6 - v33) (c2 : v32 = P / 6 - v5)
    (c3 : v23 = P / 6 - v29) (c4 : v24 = P / 6 - v28) (c5 : v7 = P / 6 - v15)
    (c6 : v25 = P / 6 - v19) (c7 : v26 = P / 6 - v20) (c8 : v27 = P / 6 - v17) :
    v9 + v33 - (1 / 3 : ℝ) * v30 = -(P / 54) := by
  linear_combination (5 / 27 : ℝ) * r1 + (8 / 27 : ℝ) * r2 + (1 / 3 : ℝ) * r3 +
    (1 / 27 : ℝ) * r4 + (4 / 27 : ℝ) * r5 + (2 / 27 : ℝ) * r6 + (2 / 27 : ℝ) * r7 -
    (13 / 27 : ℝ) * n1 - (5 / 27 : ℝ) * n2 + (4 / 9 : ℝ) * n3 - (1 / 27 : ℝ) * n4 +
    (7 / 27 : ℝ) * n5 - (2 / 27 : ℝ) * n6 - (2 / 27 : ℝ) * n7 + (1 / 27 : ℝ) * n8 -
    (1 / 27 : ℝ) * n9 + (4 / 9 : ℝ) * n10 - (1 / 3 : ℝ) * n11 + (1 / 3 : ℝ) * p1 +
    (5 / 27 : ℝ) * p2 + (5 / 27 : ℝ) * p3 + (14 / 27 : ℝ) * p4 + (1 / 3 : ℝ) * p5 +
    (13 / 27 : ℝ) * c1 - (1 / 3 : ℝ) * c2 - (4 / 9 : ℝ) * c3 + (1 / 27 : ℝ) * c4 +
    (1 / 27 : ℝ) * c5 + (2 / 27 : ℝ) * c6 + (2 / 27 : ℝ) * c7 - (1 / 27 : ℝ) * c8

private lemma loxton_ladder_of_cubic {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hm_cub : m ^ 3 - 3 * m + 1 = 0) :
    Real.rogersDilog (-m) + Real.rogersDilog (m ^ 2) -
      (1 / 3 : ℝ) * Real.rogersDilog (-m ^ 3) = -(Real.pi ^ 2 / 54) := by
  have hm_lo : 1 / 3 < m := by
    have hdiff : (m - 1 / 3) * (3 - m ^ 2 - m / 3 - 1 / 9) = 1 / 27 := by
      linear_combination -hm_cub
    have hquad : 0 < 3 - m ^ 2 - m / 3 - 1 / 9 := by nlinarith only [hm0, hm1]
    nlinarith only [hdiff, hquad]
  have hm_hi : m < 2 / 5 := by
    have hdiff : (2 / 5 - m) * (3 - m ^ 2 - 2 / 5 * m - 4 / 25) = 17 / 125 := by
      linear_combination hm_cub
    have hquad : 0 < 3 - m ^ 2 - 2 / 5 * m - 4 / 25 := by nlinarith only [hm0, hm1]
    nlinarith only [hdiff, hquad]
  have hm2_lo : 1 / 9 < m ^ 2 := by nlinarith only [hm_lo]
  have hm2_hi : m ^ 2 < 4 / 25 := by nlinarith only [hm0, hm_hi]
  have hm3_pos : 0 < m ^ 3 := pow_pos hm0 3
  have r1 := rogersFiveTerm_row_neg (x := 3 * m ^ 2 + m - 8) (y := (2 * m ^ 2 + m - 4) / 3)
    (p := -3 * m ^ 2 - m + 9) (u := (-2 * m ^ 2 - m + 7) / 3) (v := (4 - m ^ 2) / 3)
    (by linarith only [hm_hi, hm2_hi]) (by linarith only [hm_hi, hm2_hi])
    (by linarith only [hm_hi, hm2_hi]) (by linear_combination (2 * m + 5 / 3) * hm_cub)
    (by ring) (by linear_combination (-m - 4 / 3) * hm_cub)
  have r2 := rogersFiveTerm_row_zero (x := 3 * m ^ 2 + m - 8) (y := (m ^ 2 + m) / 3)
    (p := (2 * m ^ 2 + m - 4) / 3) (u := m ^ 2 - 3) (v := (m ^ 2 + 2 * m + 1) / 3)
    (by linarith only [hm_hi, hm2_hi]) (fun h ↦ by linarith only [h.2.1, hm_lo, hm2_lo])
    (by linear_combination (m + 4 / 3) * hm_cub)
    (by linear_combination (-m / 3 - 1) * hm_cub)
    (by linear_combination (-7 * m / 9 - 7 / 9) * hm_cub)
  have r3 := rogersFiveTerm_row_neg (x := 2 * m ^ 2 + m - 4) (y := -m)
    (p := -m ^ 2 - 2 * m + 2) (u := -9 * m ^ 2 - 3 * m + 27) (v := -3 * m ^ 2 - m + 9)
    (by linarith only [hm_hi, hm2_hi]) (by linarith only [hm_lo])
    (by linarith only [hm_hi, hm2_hi]) (by linear_combination (-2 : ℝ) * hm_cub)
    (by linear_combination (9 * m + 23) * hm_cub) (by linear_combination (3 * m + 9) * hm_cub)
  have r4 := rogersFiveTerm_row_zero (x := m ^ 2 + m - 3) (y := (m ^ 2 + m) / 3)
    (p := (m ^ 2 + 2 * m - 2) / 3) (u := m ^ 2 + m - 2) (v := (-m ^ 2 - 2 * m + 2) / 3)
    (by linarith only [hm_hi, hm2_hi]) (fun h ↦ by linarith only [h.2.1, hm_lo, hm2_lo])
    (by linear_combination (m / 3 + 2 / 3) * hm_cub)
    (by linear_combination (1 / 3 : ℝ) * hm_cub)
    (by linear_combination (-4 * m / 9 - 10 / 9) * hm_cub)
  have r5 := rogersFiveTerm_row_zero (x := -m - 1) (y := -m) (p := m ^ 2 + m)
    (u := 2 * m ^ 2 + m - 4) (v := m ^ 2 + m - 2) (by linarith only [hm_hi, hm2_hi])
    (fun h ↦ by linarith only [h.2.2, hm_hi, hm2_hi])
    (by ring) (by linear_combination (2 * m + 3) * hm_cub)
    (by linear_combination (m + 2) * hm_cub)
  have r6 := rogersFiveTerm_row_zero (x := m ^ 2 - m - 1) (y := -m) (p := m ^ 2 - 2 * m + 1)
    (u := m ^ 2 - 3) (v := -m - 1) (by linarith only [hm_lo, hm2_hi])
    (fun h ↦ by linarith only [h.2.2, hm_lo, hm2_hi])
    (by linear_combination -hm_cub) (by linear_combination (m - 1) * hm_cub) (by ring)
  have r7 := rogersFiveTerm_row_zero (x := (2 * m ^ 2 + m - 4) / 3)
    (y := (m ^ 2 + 2 * m - 2) / 3) (p := (m + 1) / 3) (u := m ^ 2 - 3) (v := m ^ 2 + m - 2)
    (by linarith only [hm_hi]) (fun h ↦ by linarith only [h.2.2, hm_hi])
    (by linear_combination (2 * m / 9 + 5 / 9) * hm_cub)
    (by linear_combination (-2 * m / 9 - 2 / 9) * hm_cub)
    (by linear_combination (-2 * m / 9 - 2 / 9) * hm_cub)
  have n1 := rogersDilog_neg_orbit (a := 3 * m ^ 2 + m - 8) (b := 1 - m ^ 2)
    (by linarith only [hm_hi, hm2_hi]) (by linear_combination (3 * m + 1) * hm_cub)
  have n2 := rogersDilog_neg_orbit (a := 2 * m ^ 2 + m - 4) (b := m ^ 2 - m + 1)
    (by linarith only [hm_hi, hm2_hi]) (by linear_combination (1 - 2 * m) * hm_cub)
  have n3 := rogersDilog_neg_orbit (a := m ^ 2 - 3) (b := (-m ^ 2 + m + 2) / 3)
    (by linarith only [hm2_hi]) (by linear_combination (m / 3 - 1 / 3) * hm_cub)
  have n4 := rogersDilog_neg_orbit (a := m ^ 2 + m - 3) (b := -2 * m ^ 2 - 3 * m + 2)
    (by linarith only [hm_hi, hm2_hi]) (by linear_combination (2 * m + 5) * hm_cub)
  have n5 := rogersDilog_neg_orbit (a := m ^ 2 + m - 2) (b := (m ^ 2 + 2 * m + 1) / 3)
    (by linarith only [hm_hi, hm2_hi]) (by linear_combination (-m / 3 - 1) * hm_cub)
  have n6 := rogersDilog_neg_orbit (a := -m - 1) (b := -m ^ 2 + 2 * m)
    (by linarith only [hm_lo]) (by linear_combination -hm_cub)
  have n7 := rogersDilog_neg_orbit (a := m ^ 2 - m - 1) (b := (2 - m) / 3)
    (by linarith only [hm_lo, hm2_hi]) (by linear_combination (1 / 3 : ℝ) * hm_cub)
  have n8 := rogersDilog_neg_orbit (a := (2 * m ^ 2 + m - 4) / 3) (b := -m ^ 2 - m + 1)
    (by linarith only [hm_hi, hm2_hi]) (by linear_combination (2 * m / 3 + 1) * hm_cub)
  have n9 := rogersDilog_neg_orbit (a := (m ^ 2 + 2 * m - 2) / 3) (b := 2 * m ^ 2 + 3 * m - 1)
    (by linarith only [hm_hi, hm2_hi]) (by linear_combination (-2 * m / 3 - 7 / 3) * hm_cub)
  have n10 := rogersDilog_neg_orbit (a := -m) (b := (m ^ 2 - m + 1) / 3)
    (by linarith only [hm_lo]) (by linear_combination (1 / 3 : ℝ) * hm_cub)
  have n11 := rogersDilog_neg_orbit (a := -m ^ 3) (b := m ^ 2 / 3)
    (by linarith only [hm3_pos]) (by linear_combination (m ^ 2 / 3) * hm_cub)
  have p1 := rogersDilog_pos_inv (a := -m ^ 2 - 2 * m + 2) (b := (-m ^ 2 - m + 3) / 3)
    (by linarith only [hm_hi, hm2_hi]) (by linear_combination (m / 3 + 1) * hm_cub)
  have p2 := rogersDilog_pos_inv (a := (4 - m ^ 2) / 3) (b := m ^ 2 - m + 1)
    (by linarith only [hm2_hi]) (by linear_combination (1 / 3 - m / 3) * hm_cub)
  have p3 := rogersDilog_pos_inv (a := (-2 * m ^ 2 - m + 7) / 3) (b := m ^ 2 + m)
    (by linarith only [hm_hi, hm2_hi]) (by linear_combination (-2 * m / 3 - 1) * hm_cub)
  have p4 := rogersDilog_pos_inv (a := -3 * m ^ 2 - m + 9) (b := m ^ 2)
    (by linarith only [hm_hi, hm2_hi]) (by linear_combination (-3 * m - 1) * hm_cub)
  have p5 := rogersDilog_pos_inv (a := -9 * m ^ 2 - 3 * m + 27) (b := m ^ 2 / 3)
    (by linarith only [hm_hi, hm2_hi]) (by linear_combination (-3 * m - 1) * hm_cub)
  have c1 := rogersDilog_add_compl (b := m ^ 2) (c := 1 - m ^ 2) (by ring)
  have c2 := rogersDilog_add_compl (b := (m ^ 2 + m) / 3) (c := (-m ^ 2 - m + 3) / 3) (by ring)
  have c3 := rogersDilog_add_compl (b := (m ^ 2 - m + 1) / 3) (c := (-m ^ 2 + m + 2) / 3) (by ring)
  have c4 := rogersDilog_add_compl (b := 2 * m ^ 2 + 3 * m - 1) (c := -2 * m ^ 2 - 3 * m + 2)
    (by ring)
  have c5 := rogersDilog_add_compl (b := (-m ^ 2 - 2 * m + 2) / 3) (c := (m ^ 2 + 2 * m + 1) / 3)
    (by ring)
  have c6 := rogersDilog_add_compl (b := m ^ 2 - 2 * m + 1) (c := -m ^ 2 + 2 * m) (by ring)
  have c7 := rogersDilog_add_compl (b := (m + 1) / 3) (c := (2 - m) / 3) (by ring)
  have c8 := rogersDilog_add_compl (b := m ^ 2 + m) (c := -m ^ 2 - m + 1) (by ring)
  exact loxton_lin_comb r1 r2 r3 r4 r5 r6 r7 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 p1 p2 p3 p4 p5
    c1 c2 c3 c4 c5 c6 c7 c8

/-- Real Rogers dilogarithm form of Loxton's third $\pi / 9$ ladder: for
$\mu = 2\cos\frac{4\pi}{9}$,
$L_{\mathbb{R}}(-\mu) + L_{\mathbb{R}}(\mu^2) - \frac{1}{3} L_{\mathbb{R}}(-\mu^3)
= -\frac{\pi^2}{54}$. -/
theorem loxton_ladder_rogersDilog :
    Real.rogersDilog (-loxtonMu) + Real.rogersDilog (loxtonMu ^ 2) -
      (1 / 3 : ℝ) * Real.rogersDilog (-loxtonMu ^ 3) = -(Real.pi ^ 2 / 54) :=
  loxton_ladder_of_cubic loxtonMu_mem_Ioo.1 loxtonMu_mem_Ioo.2 loxtonMu_cubic

/-- Loxton's third $\pi / 9$ dilogarithm identity: for $\mu = 2\cos\frac{4\pi}{9}$,
$\mathrm{Li}_2(-\mu) + \mathrm{Li}_2(\mu^2) - \frac{1}{3}\mathrm{Li}_2(-\mu^3)
= -\frac{\pi^2}{54}$. -/
theorem loxton_ladder_identity :
    MultipleZeta.polylog 2 (-loxtonMu) + MultipleZeta.polylog 2 (loxtonMu ^ 2) -
      (1 / 3 : ℝ) * MultipleZeta.polylog 2 (-loxtonMu ^ 3) = -(Real.pi ^ 2 / 54) := by
  have hm := loxtonMu_mem_Ioo
  have hm0 : 0 < loxtonMu := hm.1
  have hm1 : loxtonMu < 1 := hm.2
  have hm2_pos : 0 < loxtonMu ^ 2 := sq_pos_of_pos hm0
  have hm2_lt : loxtonMu ^ 2 < 1 := by nlinarith
  have hm3_pos : 0 < loxtonMu ^ 3 := pow_pos hm0 3
  have hm3_lt : loxtonMu ^ 3 < 1 := by nlinarith
  have hL1 := rogersDilog_eq_polylog_add_half_log (x := -loxtonMu)
    (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hL2 := rogersDilog_eq_polylog_add_half_log (x := loxtonMu ^ 2)
    (abs_le.mpr ⟨by linarith, hm2_lt.le⟩)
  have hL3 := rogersDilog_eq_polylog_add_half_log (x := -loxtonMu ^ 3)
    (abs_le.mpr ⟨by linarith, by linarith⟩)
  rw [abs_neg, abs_of_pos hm0, show 1 - -loxtonMu = 1 + loxtonMu by ring,
    abs_of_pos (by linarith : 0 < 1 + loxtonMu)] at hL1
  rw [abs_of_pos hm2_pos, abs_of_pos (by linarith : 0 < 1 - loxtonMu ^ 2), Real.log_pow,
    Nat.cast_ofNat] at hL2
  rw [abs_neg, abs_of_pos hm3_pos, show 1 - -loxtonMu ^ 3 = 1 + loxtonMu ^ 3 by ring,
    abs_of_pos (by linarith : 0 < 1 + loxtonMu ^ 3), Real.log_pow, Nat.cast_ofNat] at hL3
  have hwedge : (1 + loxtonMu) ^ 3 * (1 - loxtonMu) ^ 2 = 1 + loxtonMu ^ 3 := by
    linear_combination (loxtonMu ^ 2 + loxtonMu) * loxtonMu_cubic
  have hlog1m2 : Real.log (1 - loxtonMu ^ 2) =
      Real.log (1 - loxtonMu) + Real.log (1 + loxtonMu) := by
    rw [show 1 - loxtonMu ^ 2 = (1 - loxtonMu) * (1 + loxtonMu) by ring,
      Real.log_mul (by linarith) (by linarith)]
  have hlog1p3 : Real.log (1 + loxtonMu ^ 3) =
      3 * Real.log (1 + loxtonMu) + 2 * Real.log (1 - loxtonMu) := by
    rw [← hwedge, Real.log_mul (pow_ne_zero 3 (by linarith)) (pow_ne_zero 2 (by linarith)),
      Real.log_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat]
  rw [hlog1m2] at hL2
  rw [hlog1p3] at hL3
  linarith [loxton_ladder_rogersDilog]

/-- Complex dilogarithm form of Loxton's third $\pi / 9$ ladder. -/
theorem loxton_ladder_complex_polylog :
    TauCeti.Polylog.polylog 2 (-loxtonMu : ℂ) +
      TauCeti.Polylog.polylog 2 (loxtonMu ^ 2 : ℂ) -
        (1 / 3 : ℂ) * TauCeti.Polylog.polylog 2 (-loxtonMu ^ 3 : ℂ) =
          -(Real.pi ^ 2 / 54 : ℂ) := by
  have hm := loxtonMu_mem_Ioo
  have h1 := ofReal_multipleZeta_polylog_two_eq (x := -loxtonMu)
    (abs_le.mpr ⟨by linarith [hm.2], by linarith [hm.1]⟩)
  have h2 := ofReal_multipleZeta_polylog_two_eq (x := loxtonMu ^ 2)
    (abs_le.mpr ⟨by nlinarith [hm.1], by nlinarith [hm.1, hm.2]⟩)
  have h3 := ofReal_multipleZeta_polylog_two_eq (x := -loxtonMu ^ 3)
    (abs_le.mpr ⟨by nlinarith [hm.1, hm.2], by nlinarith [hm.1]⟩)
  rw [Complex.ofReal_neg] at h1
  rw [Complex.ofReal_pow] at h2
  rw [Complex.ofReal_neg, Complex.ofReal_pow] at h3
  rw [← h1, ← h2, ← h3]
  have hreal := congrArg (Complex.ofReal : ℝ → ℂ) loxton_ladder_identity
  push_cast at hreal ⊢
  exact hreal

/-- Gordon--McIntosh's $\pi / 18$ cubic ladder base
$a = 2\sqrt{3}\cos\frac{5\pi}{18} - 2$. -/
noncomputable def gordonMcIntoshPi18A : ℝ := 2 * Real.sqrt 3 * Real.cos (5 * Real.pi / 18) - 2

/-- Definitional unfolding of `gordonMcIntoshPi18A`. -/
theorem gordonMcIntoshPi18A_def :
    gordonMcIntoshPi18A = 2 * Real.sqrt 3 * Real.cos (5 * Real.pi / 18) - 2 := by rfl

/-- `gordonMcIntoshPi18A` satisfies the cubic base equation $a^3 + 6a^2 + 3a - 1 = 0$. -/
theorem gordonMcIntoshPi18A_cubic :
    gordonMcIntoshPi18A ^ 3 + 6 * gordonMcIntoshPi18A ^ 2 + 3 * gordonMcIntoshPi18A - 1 = 0 := by
  have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3 := Real.cos_three_mul (5 * Real.pi / 18)
  have hval : Real.cos (3 * (5 * Real.pi / 18)) = -(Real.sqrt 3 / 2) := by
    rw [show 3 * (5 * Real.pi / 18) = Real.pi - Real.pi / 6 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_six]
  rw [hval] at h3
  have hw_cub : (2 * Real.sqrt 3 * Real.cos (5 * Real.pi / 18)) ^ 3 -
      9 * (2 * Real.sqrt 3 * Real.cos (5 * Real.pi / 18)) + 9 = 0 := by
    linear_combination (8 * Real.sqrt 3 * (Real.cos (5 * Real.pi / 18)) ^ 3 - 3) * hs3 -
      6 * Real.sqrt 3 * h3
  rw [gordonMcIntoshPi18A_def]
  linear_combination hw_cub

/-- `gordonMcIntoshPi18A` lies strictly in $(0, 1)$. -/
theorem gordonMcIntoshPi18A_mem_Ioo : gordonMcIntoshPi18A ∈ Set.Ioo 0 1 := by
  set w : ℝ := 2 * Real.sqrt 3 * Real.cos (5 * Real.pi / 18)
  have hpi := Real.pi_pos
  have hs3_gt : 3 / 2 < Real.sqrt 3 := lt_sqrt_of_sq_lt_local (by norm_num) (by norm_num)
  have hs6_lt : Real.sqrt 6 < 5 / 2 :=
    sqrt_lt_of_lt_sq_local (by norm_num) (by norm_num) (by norm_num)
  have hc_gt : 1 / 2 < Real.cos (5 * Real.pi / 18) := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (by linarith)
  have hc_lt : Real.cos (5 * Real.pi / 18) < Real.sqrt 2 / 2 := by
    rw [← Real.cos_pi_div_four]
    exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (by linarith)
  have hw_gt_32 : 3 / 2 < w := by dsimp [w]; nlinarith
  have hw_lt_52 : w < 5 / 2 := by
    have hs32 : Real.sqrt 3 * Real.sqrt 2 = Real.sqrt 6 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    dsimp [w]; nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  have hw_cub : w ^ 3 - 9 * w + 9 = 0 := by
    have hc := gordonMcIntoshPi18A_cubic
    rw [gordonMcIntoshPi18A_def, show 2 * Real.sqrt 3 * Real.cos (5 * Real.pi / 18) = w from rfl]
      at hc
    linear_combination hc
  have hw_gt_2 : 2 < w := by
    have hdiff : (w - 2) * (w ^ 2 + 2 * w - 5) = 1 := by linear_combination hw_cub
    have hquad : 0 < w ^ 2 + 2 * w - 5 := by nlinarith only [hw_gt_32]
    nlinarith only [hdiff, hquad]
  rw [gordonMcIntoshPi18A_def, Set.mem_Ioo]
  exact ⟨by dsimp [w] at hw_gt_2; linarith, by dsimp [w] at hw_lt_52; linarith⟩

/-- The minimal polynomial of `gordonMcIntoshPi18A` over $\mathbb{Q}$ is
$X^3 + 6X^2 + 3X - 1$. -/
theorem minpoly_gordonMcIntoshPi18A :
    minpoly ℚ gordonMcIntoshPi18A = X ^ 3 + 6 * X ^ 2 + 3 * X - 1 := by
  refine minpoly_cubic_odd 6 3 (-1) (by decide) (by decide) (by decide) _ ?_ ?_
  · simp only [map_intCast]; ring
  · simp only [map_sub, map_add, map_pow, map_mul, aeval_X, map_one, map_ofNat]
    exact gordonMcIntoshPi18A_cubic

private lemma gm18_lin_comb {P v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
    v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37
    v38 v39 v40 : ℝ}
    (r1 : v0 + v1 - v2 - v3 - v4 = -P) (r2 : v5 + v6 - v7 - v8 - v3 = -P)
    (r3 : v9 + v10 - v11 - v0 - v12 = 0) (r4 : v13 + v14 - v15 - v12 - v16 = 0)
    (r5 : v17 + v18 - v19 - v12 - v20 = 0) (r6 : v21 + v22 - v23 - v12 - v17 = 0)
    (n1 : v5 = -v24) (n2 : v9 = -v25) (n3 : v1 = -v26) (n4 : v12 = -v27) (n5 : v13 = -v28)
    (n6 : v21 = -v29) (n7 : v20 = -v30) (n8 : v6 = -v31) (n9 : v16 = -v32) (n10 : v22 = -v33)
    (n11 : v18 = -v34) (n12 : v14 = -v35) (n13 : v10 = -v36) (p1 : v4 = P / 3 - v37)
    (p2 : v3 = P / 3 - v27) (p3 : v8 = P / 3 - v23) (p4 : v7 = P / 3 - v36)
    (p5 : v2 = P / 3 - v38) (c1 : v27 = P / 6 - v39) (c2 : v37 = P / 6 - v40)
    (c3 : v24 = P / 6 - v36) (c4 : v25 = P / 6 - v35) (c5 : v26 = P / 6 - v34)
    (c6 : v11 = P / 6 - v33) (c7 : v28 = P / 6 - v15) (c8 : v29 = P / 6 - v19)
    (c9 : v30 = P / 6 - v32) (c10 : v31 = P / 6 - v23) :
    2 * v38 - 2 * v40 - 11 * v39 = -(P / 2) := by
  linear_combination 2 * r1 + r2 + 2 * r3 + 2 * r4 + 2 * r5 + 2 * r6 - n1 - 2 * n2 - 2 * n3 +
    8 * n4 - 2 * n5 - 2 * n6 + 2 * n7 - n8 + 2 * n9 - 2 * n10 - 2 * n11 - 2 * n12 - 2 * n13 +
    2 * p1 + 3 * p2 + p3 + p4 + 2 * p5 - 11 * c1 - 2 * c2 + c3 + 2 * c4 + 2 * c5 + 2 * c6 +
    2 * c7 + 2 * c8 - 2 * c9 + c10

private lemma gordonMcIntosh_pi18_ladder_of_cubic {a : ℝ} (ha0 : 0 < a)
    (ha_cub : a ^ 3 + 6 * a ^ 2 + 3 * a - 1 = 0) :
    2 * Real.rogersDilog (a ^ 3) - 2 * Real.rogersDilog (a ^ 2) - 11 * Real.rogersDilog a =
      -(Real.pi ^ 2 / 2) := by
  have ha3 : a ^ 3 = -6 * a ^ 2 - 3 * a + 1 := by linarith only [ha_cub]
  have ha_lo : 1 / 5 < a := by
    have hdiff : (a - 1 / 5) * (a ^ 2 + 31 / 5 * a + 106 / 25) = 19 / 125 := by
      linear_combination ha_cub
    have hquad : 0 < a ^ 2 + 31 / 5 * a + 106 / 25 := by positivity
    nlinarith only [hdiff, hquad]
  have ha_hi : a < 1 / 4 := by
    have hdiff : (1 / 4 - a) * (a ^ 2 + 25 / 4 * a + 73 / 16) = 9 / 64 := by
      linear_combination -ha_cub
    have hquad : 0 < a ^ 2 + 25 / 4 * a + 73 / 16 := by positivity
    nlinarith only [hdiff, hquad]
  have ha2_lo : 1 / 25 < a ^ 2 := by nlinarith only [ha_lo]
  have ha2_hi : a ^ 2 < 1 / 16 := by nlinarith only [ha0, ha_hi]
  have r1 := rogersFiveTerm_row_neg (x := -4 * a ^ 2 - 25 * a - 18)
    (y := -2 * a ^ 2 - 11 * a - 1) (p := 15 * a ^ 2 + 93 * a + 64)
    (u := (a ^ 2 + 7 * a + 10) / 9) (v := (-4 * a ^ 2 - 19 * a + 14) / 9)
    (by linarith only [ha_lo, ha2_lo]) (by linarith only [ha_lo, ha2_lo])
    (by linarith only [ha_lo, ha2_lo]) (by linear_combination (8 * a + 46) * ha_cub)
    (by linear_combination (-19 * a / 3 - 34) * ha_cub)
    (by linear_combination (-44 * a / 3 - 79) * ha_cub)
  have r2 := rogersFiveTerm_row_neg (x := (-4 * a ^ 2 - 25 * a - 16) / 3)
    (y := (-a ^ 2 - 6 * a - 2) / 3) (p := (4 * a ^ 2 + 25 * a + 19) / 3)
    (u := (a ^ 2 + 6 * a + 5) / 3) (v := (a ^ 2 + 7 * a + 10) / 9)
    (by linarith only [ha_lo, ha2_lo]) (by linarith only [ha_lo, ha2_lo])
    (by linarith only [ha_lo, ha2_lo])
    (by linear_combination (4 * a / 9 + 25 / 9) * ha_cub) (by ring)
    (by linear_combination (-8 * a / 27 - 46 / 27) * ha_cub)
  have r3 := rogersFiveTerm_row_zero (x := -a ^ 2 - 6 * a - 4)
    (y := (-a ^ 2 - 6 * a + 1) / 3) (p := (a + 2) / 3) (u := -4 * a ^ 2 - 25 * a - 18)
    (v := -a ^ 2 - 6 * a - 2) (by linarith only [ha_hi])
    (fun h ↦ by linarith only [h.2.2, ha_hi])
    (by linear_combination (a / 3 + 2) * ha_cub)
    (by linear_combination (-a / 3 - 10 / 3) * ha_cub)
    (by linear_combination (-a / 3 - 7 / 3) * ha_cub)
  have r4 := rogersFiveTerm_row_zero (x := (-a ^ 2 - 7 * a - 4) / 3)
    (y := -a ^ 2 - 5 * a + 1) (p := (-a ^ 2 - 4 * a + 2) / 3) (u := -a ^ 2 - 6 * a - 2)
    (v := a ^ 2 + 5 * a - 2) (by linarith only [ha_lo, ha2_lo])
    (fun h ↦ by linarith only [h.2.2, ha_lo, ha2_lo])
    (by linear_combination (a / 3 + 2) * ha_cub) (by linear_combination (-2 / 3 : ℝ) * ha_cub)
    (by linear_combination (-2 * a / 3 - 3) * ha_cub)
  have r5 := rogersFiveTerm_row_zero (x := (-2 * a ^ 2 - 11 * a - 2) / 3)
    (y := -a ^ 2 - a) (p := (a ^ 2 + a + 1) / 3) (u := -a ^ 2 - 6 * a - 2) (v := -a - 1)
    (by linarith only [ha_hi, ha2_hi]) (fun h ↦ by linarith only [h.2.2, ha_hi, ha2_hi])
    (by linear_combination (2 * a / 3 + 1 / 3) * ha_cub)
    (by linear_combination (-a - 2 / 3) * ha_cub)
    (by linear_combination (-2 * a / 3 - 2 / 3) * ha_cub)
  have r6 := rogersFiveTerm_row_zero (x := (a ^ 2 + 4 * a - 5) / 3)
    (y := (a ^ 2 + 4 * a - 2) / 3) (p := (-2 * a ^ 2 - 11 * a + 4) / 3)
    (u := -a ^ 2 - 6 * a - 2) (v := (-2 * a ^ 2 - 11 * a - 2) / 3)
    (by linarith only [ha_lo, ha2_lo]) (fun h ↦ by linarith only [h.2.2, ha_lo, ha2_lo])
    (by linear_combination (a / 9 + 2 / 9) * ha_cub)
    (by linear_combination (5 * a / 9 + 31 / 9) * ha_cub)
    (by linear_combination (a / 3 + 2) * ha_cub)
  have n1 := rogersDilog_neg_orbit (a := (-4 * a ^ 2 - 25 * a - 16) / 3)
    (b := (a ^ 2 + 7 * a + 1) / 3) (by linarith only [ha_lo, ha2_lo])
    (by linear_combination (4 * a / 9 + 29 / 9) * ha_cub)
  have n2 := rogersDilog_neg_orbit (a := -a ^ 2 - 6 * a - 4) (b := (2 * a ^ 2 + 11 * a + 5) / 9)
    (by linarith only [ha_lo, ha2_lo]) (by linear_combination (2 * a / 9 + 11 / 9) * ha_cub)
  have n3 := rogersDilog_neg_orbit (a := -2 * a ^ 2 - 11 * a - 1)
    (b := (-a ^ 2 - 4 * a + 8) / 9) (by linarith only [ha_lo, ha2_lo])
    (by linear_combination (-2 * a / 9 - 7 / 9) * ha_cub)
  have n4 := rogersDilog_neg_orbit (a := -a ^ 2 - 6 * a - 2) (b := 1 - a)
    (by linarith only [ha_lo, ha2_lo]) (by linear_combination -ha_cub)
  have n5 := rogersDilog_neg_orbit (a := (-a ^ 2 - 7 * a - 4) / 3)
    (b := (a ^ 2 + 4 * a + 1) / 3) (by linarith only [ha_lo, ha2_lo])
    (by linear_combination (a / 9 + 5 / 9) * ha_cub)
  have n6 := rogersDilog_neg_orbit (a := (a ^ 2 + 4 * a - 5) / 3)
    (b := (-a ^ 2 - a + 2) / 3) (by linarith only [ha_hi, ha2_hi])
    (by linear_combination (a / 9 - 1 / 9) * ha_cub)
  have n7 := rogersDilog_neg_orbit (a := -a - 1) (b := (a ^ 2 + 4 * a + 4) / 9)
    (by linarith only [ha_lo]) (by linear_combination (1 / 9 : ℝ) * ha_cub)
  have n8 := rogersDilog_neg_orbit (a := (-a ^ 2 - 6 * a - 2) / 3)
    (b := (2 * a ^ 2 + 11 * a - 1) / 3) (by linarith only [ha_lo, ha2_lo])
    (by linear_combination (2 * a / 9 + 11 / 9) * ha_cub)
  have n9 := rogersDilog_neg_orbit (a := a ^ 2 + 5 * a - 2) (b := (-a ^ 2 - 4 * a + 5) / 9)
    (by linarith only [ha_hi, ha2_hi]) (by linear_combination (a / 9 + 1 / 3) * ha_cub)
  have n10 := rogersDilog_neg_orbit (a := (a ^ 2 + 4 * a - 2) / 3) (b := (1 - a) / 3)
    (by linarith only [ha_hi, ha2_hi]) (by linear_combination (1 / 9 : ℝ) * ha_cub)
  have n11 := rogersDilog_neg_orbit (a := -a ^ 2 - a) (b := (a ^ 2 + 4 * a + 1) / 9)
    (by linarith only [ha_lo, ha2_lo]) (by linear_combination (a / 9 - 1 / 9) * ha_cub)
  have n12 := rogersDilog_neg_orbit (a := -a ^ 2 - 5 * a + 1)
    (b := (-2 * a ^ 2 - 11 * a + 4) / 9) (by linarith only [ha_lo, ha2_lo])
    (by linear_combination (-2 * a / 9 - 1) * ha_cub)
  have n13 := rogersDilog_neg_orbit (a := (-a ^ 2 - 6 * a + 1) / 3)
    (b := (-a ^ 2 - 7 * a + 2) / 3) (by linarith only [ha_lo, ha2_lo])
    (by linear_combination (-a / 9 - 7 / 9) * ha_cub)
  have p1 := rogersDilog_pos_inv (a := (-4 * a ^ 2 - 19 * a + 14) / 9) (b := 1 - a ^ 2)
    (by linarith only [ha_hi, ha2_hi]) (by linear_combination (4 * a / 9 - 5 / 9) * ha_cub)
  have p2 := rogersDilog_pos_inv (a := (a ^ 2 + 7 * a + 10) / 9) (b := 1 - a)
    (by linarith only [ha_lo, ha2_lo]) (by linear_combination (-1 / 9 : ℝ) * ha_cub)
  have p3 := rogersDilog_pos_inv (a := (a ^ 2 + 6 * a + 5) / 3)
    (b := (-2 * a ^ 2 - 11 * a + 4) / 3) (by linarith only [ha_lo, ha2_lo])
    (by linear_combination (-2 * a / 9 - 11 / 9) * ha_cub)
  have p4 := rogersDilog_pos_inv (a := (4 * a ^ 2 + 25 * a + 19) / 3)
    (b := (-a ^ 2 - 7 * a + 2) / 3) (by linarith only [ha_lo, ha2_lo])
    (by linear_combination (-4 * a / 9 - 29 / 9) * ha_cub)
  have p5 := rogersDilog_pos_inv (a := 15 * a ^ 2 + 93 * a + 64) (b := -6 * a ^ 2 - 3 * a + 1)
    (by linarith only [ha_lo, ha2_lo]) (by linear_combination (-90 * a - 63) * ha_cub)
  have c1 := rogersDilog_add_compl (b := a) (c := 1 - a) (by ring)
  have c2 := rogersDilog_add_compl (b := a ^ 2) (c := 1 - a ^ 2) (by ring)
  have c3 := rogersDilog_add_compl (b := (-a ^ 2 - 7 * a + 2) / 3) (c := (a ^ 2 + 7 * a + 1) / 3)
    (by ring)
  have c4 := rogersDilog_add_compl (b := (-2 * a ^ 2 - 11 * a + 4) / 9)
    (c := (2 * a ^ 2 + 11 * a + 5) / 9) (by ring)
  have c5 := rogersDilog_add_compl (b := (a ^ 2 + 4 * a + 1) / 9)
    (c := (-a ^ 2 - 4 * a + 8) / 9) (by ring)
  have c6 := rogersDilog_add_compl (b := (1 - a) / 3) (c := (a + 2) / 3) (by ring)
  have c7 := rogersDilog_add_compl (b := (-a ^ 2 - 4 * a + 2) / 3) (c := (a ^ 2 + 4 * a + 1) / 3)
    (by ring)
  have c8 := rogersDilog_add_compl (b := (a ^ 2 + a + 1) / 3) (c := (-a ^ 2 - a + 2) / 3) (by ring)
  have c9 := rogersDilog_add_compl (b := (-a ^ 2 - 4 * a + 5) / 9) (c := (a ^ 2 + 4 * a + 4) / 9)
    (by ring)
  have c10 := rogersDilog_add_compl (b := (-2 * a ^ 2 - 11 * a + 4) / 3)
    (c := (2 * a ^ 2 + 11 * a - 1) / 3) (by ring)
  rw [ha3]
  exact gm18_lin_comb r1 r2 r3 r4 r5 r6 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 p1 p2 p3 p4
    p5 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10

/-- Gordon--McIntosh's first $\pi / 18$ cubic Rogers dilogarithm ladder: for
$a = 2\sqrt{3}\cos\frac{5\pi}{18} - 2$,
$2 L_{\mathbb{R}}(a^3) - 2 L_{\mathbb{R}}(a^2) - 11 L_{\mathbb{R}}(a) = -\frac{\pi^2}{2}$. -/
theorem gordonMcIntosh_pi18_ladder_identity :
    2 * Real.rogersDilog (gordonMcIntoshPi18A ^ 3) -
      2 * Real.rogersDilog (gordonMcIntoshPi18A ^ 2) - 11 * Real.rogersDilog gordonMcIntoshPi18A =
        -(Real.pi ^ 2 / 2) :=
  gordonMcIntosh_pi18_ladder_of_cubic gordonMcIntoshPi18A_mem_Ioo.1 gordonMcIntoshPi18A_cubic

/-! ### 4. Conjectural Palindromic Quartic Ladders and Bloch-Wedge Reductions -/

/-- The dilogarithm ladder combination
$96 \mathrm{Li}_2(x) - 90 \mathrm{Li}_2(x^2) - 24 \mathrm{Li}_2(x^3) + 9 \mathrm{Li}_2(x^4)
+ 16 \mathrm{Li}_2(x^6) - 2 \mathrm{Li}_2(x^{12}) - 12 \log^2 |x|$ associated with the $V_4$
palindromic quartic base $x^4 + 2x^3 - 7x^2 + 2x + 1 = 0$. -/
noncomputable def quarticV4LadderLHS (x : ℝ) : ℂ :=
  96 * TauCeti.Polylog.polylog 2 (x : ℂ) - 90 * TauCeti.Polylog.polylog 2 (x ^ 2 : ℂ) -
    24 * TauCeti.Polylog.polylog 2 (x ^ 3 : ℂ) + 9 * TauCeti.Polylog.polylog 2 (x ^ 4 : ℂ) +
    16 * TauCeti.Polylog.polylog 2 (x ^ 6 : ℂ) - 2 * TauCeti.Polylog.polylog 2 (x ^ 12 : ℂ) -
    12 * (Real.log |x| : ℂ) ^ 2

/-- Definitional unfolding of `quarticV4LadderLHS`. -/
theorem quarticV4LadderLHS_def (x : ℝ) :
    quarticV4LadderLHS x =
      96 * TauCeti.Polylog.polylog 2 (x : ℂ) - 90 * TauCeti.Polylog.polylog 2 (x ^ 2 : ℂ) -
        24 * TauCeti.Polylog.polylog 2 (x ^ 3 : ℂ) + 9 * TauCeti.Polylog.polylog 2 (x ^ 4 : ℂ) +
        16 * TauCeti.Polylog.polylog 2 (x ^ 6 : ℂ) - 2 * TauCeti.Polylog.polylog 2 (x ^ 12 : ℂ) -
        12 * (Real.log |x| : ℂ) ^ 2 := by rfl

/-- The dilogarithm ladder combination
$34 \mathrm{Li}_2(x) - 47 \mathrm{Li}_2(x^2) + 6 \mathrm{Li}_2(x^4) - 2 \mathrm{Li}_2(x^5)
+ \mathrm{Li}_2(x^{10}) - 2 \log^2 |x|$ associated with the cyclic $C_4$ palindromic quartic base
$x^4 + 4x^3 - 14x^2 + 4x + 1 = 0$. -/
noncomputable def quarticC4LadderLHS (x : ℝ) : ℂ :=
  34 * TauCeti.Polylog.polylog 2 (x : ℂ) - 47 * TauCeti.Polylog.polylog 2 (x ^ 2 : ℂ) +
    6 * TauCeti.Polylog.polylog 2 (x ^ 4 : ℂ) - 2 * TauCeti.Polylog.polylog 2 (x ^ 5 : ℂ) +
    TauCeti.Polylog.polylog 2 (x ^ 10 : ℂ) - 2 * (Real.log |x| : ℂ) ^ 2

/-- Definitional unfolding of `quarticC4LadderLHS`. -/
theorem quarticC4LadderLHS_def (x : ℝ) :
    quarticC4LadderLHS x =
      34 * TauCeti.Polylog.polylog 2 (x : ℂ) - 47 * TauCeti.Polylog.polylog 2 (x ^ 2 : ℂ) +
        6 * TauCeti.Polylog.polylog 2 (x ^ 4 : ℂ) - 2 * TauCeti.Polylog.polylog 2 (x ^ 5 : ℂ) +
        TauCeti.Polylog.polylog 2 (x ^ 10 : ℂ) - 2 * (Real.log |x| : ℂ) ^ 2 := by rfl

/-- Parameterized relation stating that `quarticV4LadderLHS x` equals $c \pi^2 / 6$
(conjectured with $c = 17$ at $x =$ `quarticV4RootU` and $c = -31$ at $x =$ `quarticV4RootV`). -/
def IsQuarticV4PalindromicLadder (x : ℝ) (c : ℤ) : Prop :=
  quarticV4LadderLHS x = (c : ℂ) * (Real.pi ^ 2 / 6 : ℂ)

/-- Unapplied definitional equality for `IsQuarticV4PalindromicLadder`. -/
theorem isQuarticV4PalindromicLadder_def :
    IsQuarticV4PalindromicLadder =
      fun (x : ℝ) (c : ℤ) ↦ quarticV4LadderLHS x = (c : ℂ) * (Real.pi ^ 2 / 6 : ℂ) := by rfl

/-- Characterization of `IsQuarticV4PalindromicLadder`. -/
@[simp] theorem isQuarticV4PalindromicLadder_iff {x : ℝ} {c : ℤ} :
    IsQuarticV4PalindromicLadder x c ↔
      quarticV4LadderLHS x = (c : ℂ) * (Real.pi ^ 2 / 6 : ℂ) := Iff.rfl

/-- Parameterized relation stating that `quarticC4LadderLHS x` equals $c \pi^2 / 6$
(conjectured with $c = 4$ at $x =$ `quarticC4RootU` and $c = -8$ at $x =$ `quarticC4RootV`). -/
def IsQuarticC4PalindromicLadder (x : ℝ) (c : ℤ) : Prop :=
  quarticC4LadderLHS x = (c : ℂ) * (Real.pi ^ 2 / 6 : ℂ)

/-- Unapplied definitional equality for `IsQuarticC4PalindromicLadder`. -/
theorem isQuarticC4PalindromicLadder_def :
    IsQuarticC4PalindromicLadder =
      fun (x : ℝ) (c : ℤ) ↦ quarticC4LadderLHS x = (c : ℂ) * (Real.pi ^ 2 / 6 : ℂ) := by rfl

/-- Characterization of `IsQuarticC4PalindromicLadder`. -/
@[simp] theorem isQuarticC4PalindromicLadder_iff {x : ℝ} {c : ℤ} :
    IsQuarticC4PalindromicLadder x c ↔
      quarticC4LadderLHS x = (c : ℂ) * (Real.pi ^ 2 / 6 : ℂ) := Iff.rfl

private lemma polylog_two_pow_eq_rogersDilog_sub {x : ℝ} (hx : |x| < 1) (k : ℕ) (hk : 1 ≤ k) :
    TauCeti.Polylog.polylog 2 ((x : ℂ) ^ k) =
      ((Real.rogersDilog (x ^ k) -
        ((k : ℝ) / 2) * Real.log |x| * Real.log (1 - x ^ k) : ℝ) : ℂ) ∧
      0 < 1 - x ^ k := by
  have hxk_lt : |x ^ k| < 1 := by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg x) hx (by omega)
  have h1xk_pos : 0 < 1 - x ^ k := by linarith [(abs_lt.mp hxk_lt).2]
  refine ⟨?_, h1xk_pos⟩
  rw [← Complex.ofReal_pow, ← ofReal_multipleZeta_polylog_two_eq hxk_lt.le]
  have hLR := rogersDilog_eq_polylog_add_half_log hxk_lt.le
  rw [abs_pow, Real.log_pow, abs_of_pos h1xk_pos] at hLR
  congr 1; linarith

/-- Exact Bloch-wedge multiplicative cancellation for every real root $x$ of `quarticBaseV4`:
$x^2 (1 - x)^8 (1 - x^4)^3 (1 - x^6)^8 = (1 - x^2)^{15} (1 - x^3)^6 (1 - x^{12})^2$. -/
theorem quarticBaseV4_wedge_cancellation {x : ℝ}
    (hx : Polynomial.aeval x quarticBaseV4 = 0) :
    x ^ 2 * (1 - x) ^ 8 * (1 - x ^ 4) ^ 3 * (1 - x ^ 6) ^ 8 =
      (1 - x ^ 2) ^ 15 * (1 - x ^ 3) ^ 6 * (1 - x ^ 12) ^ 2 := by
  rw [quarticBaseV4_def] at hx
  simp only [map_add, map_sub, map_pow, map_mul, aeval_X, map_one, map_ofNat] at hx
  have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0] at hx; norm_num at hx
  set t : ℝ := x + x⁻¹
  have hmul : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0
  have ht_mul : x ^ 2 * (t ^ 2 + 2 * t - 9) = 0 := by
    dsimp [t]
    linear_combination hx + (2 * x ^ 2 + 2 * x + 1 + x * x⁻¹) * hmul
  have ht : t ^ 2 + 2 * t - 9 = 0 :=
    (mul_eq_zero.mp ht_mul).resolve_left (pow_ne_zero 2 hx0)
  have ht_id : t * (t - 1) ^ 6 = (t - 2) ^ 2 * (t + 2) ^ 3 * (t ^ 2 - 3) ^ 2 := by
    apply sub_eq_zero.mp
    linear_combination (-t ^ 7 + 6 * t ^ 5 + 10 * t ^ 4 - 24 * t ^ 3 - 28 * t ^ 2 +
      23 * t + 32) * ht
  have hp1 : 1 + x ^ 2 = x * t := by dsimp [t]; linear_combination -hmul
  have hp6 : 1 - x + x ^ 2 = x * (t - 1) := by dsimp [t]; linear_combination -hmul
  have hm2 : (1 - x) ^ 2 = x * (t - 2) := by dsimp [t]; linear_combination -hmul
  have hp2 : (1 + x) ^ 2 = x * (t + 2) := by dsimp [t]; linear_combination -hmul
  have hp12 : 1 - x ^ 2 + x ^ 4 = x ^ 2 * (t ^ 2 - 3) := by
    dsimp [t]; linear_combination -(2 * x ^ 2 + 1 + x * x⁻¹) * hmul
  have hcore : x ^ 2 * (1 + x ^ 2) * (1 - x + x ^ 2) ^ 6 =
      ((1 - x) ^ 2) ^ 2 * ((1 + x) ^ 2) ^ 3 * (1 - x ^ 2 + x ^ 4) ^ 2 := by
    rw [hp1, hp6, hm2, hp2, hp12]
    have hx_lhs : x ^ 2 * (x * t) * (x * (t - 1)) ^ 6 = x ^ 9 * (t * (t - 1) ^ 6) := by ring
    have hx_rhs : (x * (t - 2)) ^ 2 * (x * (t + 2)) ^ 3 * (x ^ 2 * (t ^ 2 - 3)) ^ 2 =
        x ^ 9 * ((t - 2) ^ 2 * (t + 2) ^ 3 * (t ^ 2 - 3) ^ 2) := by ring
    rw [hx_lhs, hx_rhs, ht_id]
  have hf4 : (1 - x ^ 4) ^ 3 =
      (1 - x) ^ 3 * (1 + x) ^ 3 * ((1 + x ^ 2) ^ 2 * (1 + x ^ 2)) := by
    rw [show 1 - x ^ 4 = (1 - x) * (1 + x) * (1 + x ^ 2) by ring, mul_pow, mul_pow,
      show (1 + x ^ 2) ^ 3 = (1 + x ^ 2) ^ 2 * (1 + x ^ 2) by ring]
  have hf6 : (1 - x ^ 6) ^ 8 =
      (1 - x) ^ 8 * (1 + x) ^ 8 * (1 + x + x ^ 2) ^ 8 *
        ((1 - x + x ^ 2) ^ 2 * (1 - x + x ^ 2) ^ 6) := by
    rw [show 1 - x ^ 6 = (1 - x) * (1 + x) * (1 + x + x ^ 2) * (1 - x + x ^ 2) by ring,
      mul_pow, mul_pow, mul_pow, ← pow_add]
  have hf2 : (1 - x ^ 2) ^ 15 =
      ((1 - x) ^ 8 * (1 - x) ^ 3 * ((1 - x) ^ 2) ^ 2) *
        ((1 + x) ^ 3 * (1 + x) ^ 8 * (1 + x) ^ 4) := by
    rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring, mul_pow,
      show (15 : ℕ) = (8 + 3) + 2 * 2 from rfl, pow_add, pow_add, pow_mul,
      show (8 + 3 + 2 * 2 : ℕ) = (3 + 8) + 4 from rfl, pow_add, pow_add]
  have hf3 : (1 - x ^ 3) ^ 6 = (1 - x) ^ 6 * (1 + x + x ^ 2) ^ 6 := by
    rw [show 1 - x ^ 3 = (1 - x) * (1 + x + x ^ 2) by ring, mul_pow]
  have hf12 : (1 - x ^ 12) ^ 2 =
      (1 - x) ^ 2 * (1 + x) ^ 2 * (1 + x + x ^ 2) ^ 2 * (1 - x + x ^ 2) ^ 2 *
        (1 + x ^ 2) ^ 2 * (1 - x ^ 2 + x ^ 4) ^ 2 := by
    rw [show 1 - x ^ 12 = (1 - x) * (1 + x) * (1 + x + x ^ 2) * (1 - x + x ^ 2) *
      (1 + x ^ 2) * (1 - x ^ 2 + x ^ 4) by ring]
    simp only [mul_pow]
  have h1x_split : (1 - x) ^ 8 = (1 - x) ^ 6 * (1 - x) ^ 2 := by
    rw [← pow_add]
  have h1px_comb : (1 + x) ^ 4 * (1 + x) ^ 2 = ((1 + x) ^ 2) ^ 3 := by
    rw [← pow_add, ← pow_mul]
  have hp3_comb : (1 + x + x ^ 2) ^ 6 * (1 + x + x ^ 2) ^ 2 = (1 + x + x ^ 2) ^ 8 := by
    rw [← pow_add]
  rw [hf4, hf6, hf2, hf3, hf12]
  calc x ^ 2 * (1 - x) ^ 8 *
        ((1 - x) ^ 3 * (1 + x) ^ 3 * ((1 + x ^ 2) ^ 2 * (1 + x ^ 2))) *
        ((1 - x) ^ 8 * (1 + x) ^ 8 * (1 + x + x ^ 2) ^ 8 *
          ((1 - x + x ^ 2) ^ 2 * (1 - x + x ^ 2) ^ 6))
      = ((1 - x) ^ 8 * (1 - x) ^ 3 * (1 - x) ^ 8 * (1 + x) ^ 3 * (1 + x) ^ 8 *
          (1 + x ^ 2) ^ 2 * (1 + x + x ^ 2) ^ 8 * (1 - x + x ^ 2) ^ 2) *
        (x ^ 2 * (1 + x ^ 2) * (1 - x + x ^ 2) ^ 6) := by ac_rfl
    _ = ((1 - x) ^ 8 * (1 - x) ^ 3 * ((1 - x) ^ 6 * (1 - x) ^ 2) * (1 + x) ^ 3 *
          (1 + x) ^ 8 * (1 + x ^ 2) ^ 2 *
          ((1 + x + x ^ 2) ^ 6 * (1 + x + x ^ 2) ^ 2) * (1 - x + x ^ 2) ^ 2) *
        (((1 - x) ^ 2) ^ 2 * ((1 + x) ^ 4 * (1 + x) ^ 2) *
          (1 - x ^ 2 + x ^ 4) ^ 2) := by
        rw [hcore, ← hp3_comb, h1px_comb, ← h1x_split]
    _ = ((1 - x) ^ 8 * (1 - x) ^ 3 * ((1 - x) ^ 2) ^ 2 *
          ((1 + x) ^ 3 * (1 + x) ^ 8 * (1 + x) ^ 4)) *
        ((1 - x) ^ 6 * (1 + x + x ^ 2) ^ 6) *
        ((1 - x) ^ 2 * (1 + x) ^ 2 * (1 + x + x ^ 2) ^ 2 * (1 - x + x ^ 2) ^ 2 *
          (1 + x ^ 2) ^ 2 * (1 - x ^ 2 + x ^ 4) ^ 2) := by ac_rfl

/-- For every nonzero root $x \in (-1, 1)$ of `quarticBaseV4`, `quarticV4LadderLHS x` equals the
pure real Rogers dilogarithm combination
$96 L_{\mathbb{R}}(x) - 90 L_{\mathbb{R}}(x^2) - 24 L_{\mathbb{R}}(x^3) + 9 L_{\mathbb{R}}(x^4)
+ 16 L_{\mathbb{R}}(x^6) - 2 L_{\mathbb{R}}(x^{12})$. -/
theorem quarticV4LadderLHS_eq_rogersDilog {x : ℝ} (hx_mem : x ∈ Set.Ioo (-1) 1) (hx0 : x ≠ 0)
    (hx : Polynomial.aeval x quarticBaseV4 = 0) :
    quarticV4LadderLHS x =
      ((96 * Real.rogersDilog x - 90 * Real.rogersDilog (x ^ 2) -
        24 * Real.rogersDilog (x ^ 3) + 9 * Real.rogersDilog (x ^ 4) +
        16 * Real.rogersDilog (x ^ 6) - 2 * Real.rogersDilog (x ^ 12) : ℝ) : ℂ) := by
  have hx_abs : |x| < 1 := abs_lt.mpr hx_mem
  obtain ⟨h1, hp1⟩ := polylog_two_pow_eq_rogersDilog_sub hx_abs 1 (by omega)
  obtain ⟨h2, hp2⟩ := polylog_two_pow_eq_rogersDilog_sub hx_abs 2 (by omega)
  obtain ⟨h3, hp3⟩ := polylog_two_pow_eq_rogersDilog_sub hx_abs 3 (by omega)
  obtain ⟨h4, hp4⟩ := polylog_two_pow_eq_rogersDilog_sub hx_abs 4 (by omega)
  obtain ⟨h6, hp6⟩ := polylog_two_pow_eq_rogersDilog_sub hx_abs 6 (by omega)
  obtain ⟨h12, hp12⟩ := polylog_two_pow_eq_rogersDilog_sub hx_abs 12 (by omega)
  simp only [pow_one, Nat.cast_one] at h1 hp1
  have hwedge := congrArg Real.log (quarticBaseV4_wedge_cancellation hx)
  have hx2_ne : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0
  rw [Real.log_mul (mul_ne_zero (mul_ne_zero hx2_ne (pow_ne_zero 8 hp1.ne'))
        (pow_ne_zero 3 hp4.ne')) (pow_ne_zero 8 hp6.ne'),
    Real.log_mul (mul_ne_zero hx2_ne (pow_ne_zero 8 hp1.ne')) (pow_ne_zero 3 hp4.ne'),
    Real.log_mul hx2_ne (pow_ne_zero 8 hp1.ne'),
    Real.log_mul (mul_ne_zero (pow_ne_zero 15 hp2.ne') (pow_ne_zero 6 hp3.ne'))
      (pow_ne_zero 2 hp12.ne'),
    Real.log_mul (pow_ne_zero 15 hp2.ne') (pow_ne_zero 6 hp3.ne'),
    show Real.log (x ^ 2) = 2 * Real.log |x| by
      rw [← sq_abs, Real.log_pow, Nat.cast_ofNat],
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hwedge
  push_cast at hwedge h2 h3 h4 h6 h12
  rw [quarticV4LadderLHS_def, h1, h2, h3, h4, h6, h12]
  have hlog0 : 48 * Real.log (1 - x) - 90 * Real.log (1 - x ^ 2) - 36 * Real.log (1 - x ^ 3) +
      18 * Real.log (1 - x ^ 4) + 48 * Real.log (1 - x ^ 6) - 12 * Real.log (1 - x ^ 12) +
      12 * Real.log |x| = 0 := by linarith
  have hreal : (96 * (Real.rogersDilog x - 1 / 2 * Real.log |x| * Real.log (1 - x)) -
      90 * (Real.rogersDilog (x ^ 2) - 2 / 2 * Real.log |x| * Real.log (1 - x ^ 2)) -
      24 * (Real.rogersDilog (x ^ 3) - 3 / 2 * Real.log |x| * Real.log (1 - x ^ 3)) +
      9 * (Real.rogersDilog (x ^ 4) - 4 / 2 * Real.log |x| * Real.log (1 - x ^ 4)) +
      16 * (Real.rogersDilog (x ^ 6) - 6 / 2 * Real.log |x| * Real.log (1 - x ^ 6)) -
      2 * (Real.rogersDilog (x ^ 12) - 12 / 2 * Real.log |x| * Real.log (1 - x ^ 12)) -
      12 * Real.log |x| ^ 2 : ℝ) =
      96 * Real.rogersDilog x - 90 * Real.rogersDilog (x ^ 2) - 24 * Real.rogersDilog (x ^ 3) +
        9 * Real.rogersDilog (x ^ 4) + 16 * Real.rogersDilog (x ^ 6) -
        2 * Real.rogersDilog (x ^ 12) := by
    linear_combination -Real.log |x| * hlog0
  rw [← hreal]; push_cast; ring

/-- For every nonzero root $x \in (-1, 1)$ of `quarticBaseV4`, `quarticV4LadderLHS x` has zero
imaginary part. -/
theorem im_quarticV4LadderLHS_eq_zero {x : ℝ} (hx_mem : x ∈ Set.Ioo (-1) 1) (hx0 : x ≠ 0)
    (hx : Polynomial.aeval x quarticBaseV4 = 0) :
    (quarticV4LadderLHS x).im = 0 := by
  rw [quarticV4LadderLHS_eq_rogersDilog hx_mem hx0 hx, Complex.ofReal_im]

/-- Equivalence of `IsQuarticV4PalindromicLadder x c` with the pure real Rogers dilogarithm
ladder identity at any nonzero root $x \in (-1, 1)$ of `quarticBaseV4`. -/
theorem isQuarticV4PalindromicLadder_iff_rogersDilog {x : ℝ} {c : ℤ}
    (hx_mem : x ∈ Set.Ioo (-1) 1) (hx0 : x ≠ 0)
    (hx : Polynomial.aeval x quarticBaseV4 = 0) :
    IsQuarticV4PalindromicLadder x c ↔
      96 * Real.rogersDilog x - 90 * Real.rogersDilog (x ^ 2) - 24 * Real.rogersDilog (x ^ 3) +
        9 * Real.rogersDilog (x ^ 4) + 16 * Real.rogersDilog (x ^ 6) -
        2 * Real.rogersDilog (x ^ 12) = (c : ℝ) * Real.pi ^ 2 / 6 := by
  rw [isQuarticV4PalindromicLadder_iff, quarticV4LadderLHS_eq_rogersDilog hx_mem hx0 hx,
    show (c : ℂ) * (Real.pi ^ 2 / 6 : ℂ) = (((c : ℝ) * Real.pi ^ 2 / 6 : ℝ) : ℂ) by
      push_cast; ring,
    Complex.ofReal_inj]

/-- Unconditional Bloch-wedge cancellation and pure real `Real.rogersDilog` reduction at both roots
`quarticV4RootU` and `quarticV4RootV` of `quarticBaseV4` in $(-1, 1)$. -/
theorem quarticV4Roots_wedge_and_rogersDilog (c₁ c₂ : ℤ) :
    quarticV4RootU ^ 2 * (1 - quarticV4RootU) ^ 8 * (1 - quarticV4RootU ^ 4) ^ 3 *
        (1 - quarticV4RootU ^ 6) ^ 8 =
      (1 - quarticV4RootU ^ 2) ^ 15 * (1 - quarticV4RootU ^ 3) ^ 6 *
        (1 - quarticV4RootU ^ 12) ^ 2 ∧
    quarticV4RootV ^ 2 * (1 - quarticV4RootV) ^ 8 * (1 - quarticV4RootV ^ 4) ^ 3 *
        (1 - quarticV4RootV ^ 6) ^ 8 =
      (1 - quarticV4RootV ^ 2) ^ 15 * (1 - quarticV4RootV ^ 3) ^ 6 *
        (1 - quarticV4RootV ^ 12) ^ 2 ∧
    (IsQuarticV4PalindromicLadder quarticV4RootU c₁ ↔
      96 * Real.rogersDilog quarticV4RootU - 90 * Real.rogersDilog (quarticV4RootU ^ 2) -
        24 * Real.rogersDilog (quarticV4RootU ^ 3) + 9 * Real.rogersDilog (quarticV4RootU ^ 4) +
        16 * Real.rogersDilog (quarticV4RootU ^ 6) - 2 * Real.rogersDilog (quarticV4RootU ^ 12) =
          (c₁ : ℝ) * Real.pi ^ 2 / 6) ∧
    (IsQuarticV4PalindromicLadder quarticV4RootV c₂ ↔
      96 * Real.rogersDilog quarticV4RootV - 90 * Real.rogersDilog (quarticV4RootV ^ 2) -
        24 * Real.rogersDilog (quarticV4RootV ^ 3) + 9 * Real.rogersDilog (quarticV4RootV ^ 4) +
        16 * Real.rogersDilog (quarticV4RootV ^ 6) - 2 * Real.rogersDilog (quarticV4RootV ^ 12) =
          (c₂ : ℝ) * Real.pi ^ 2 / 6) :=
  ⟨quarticBaseV4_wedge_cancellation aeval_quarticV4RootU,
   quarticBaseV4_wedge_cancellation aeval_quarticV4RootV,
   isQuarticV4PalindromicLadder_iff_rogersDilog quarticV4RootU_mem_Ioo
     quarticV4RootU_mem_Ioo_zero_one.1.ne' aeval_quarticV4RootU,
   isQuarticV4PalindromicLadder_iff_rogersDilog
     ⟨quarticV4RootV_mem_Ioo.1, by linarith [quarticV4RootV_mem_Ioo.2]⟩
     quarticV4RootV_mem_Ioo.2.ne aeval_quarticV4RootV⟩

/-- Exact Bloch-wedge multiplicative cancellation for every real root $x$ of `quarticBaseC4`:
$x^2 (1 - x)^{17} (1 - x^4)^{12} (1 - x^{10})^5 = (1 - x^2)^{47} (1 - x^5)^5$. -/
theorem quarticBaseC4_wedge_cancellation {x : ℝ}
    (hx : Polynomial.aeval x quarticBaseC4 = 0) :
    x ^ 2 * (1 - x) ^ 17 * (1 - x ^ 4) ^ 12 * (1 - x ^ 10) ^ 5 =
      (1 - x ^ 2) ^ 47 * (1 - x ^ 5) ^ 5 := by
  rw [quarticBaseC4_def] at hx
  simp only [map_add, map_sub, map_pow, map_mul, aeval_X, map_one, map_ofNat] at hx
  have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0] at hx; norm_num at hx
  set t : ℝ := x + x⁻¹
  have hmul : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0
  have ht_mul : x ^ 2 * (t ^ 2 + 4 * t - 16) = 0 := by
    dsimp [t]
    linear_combination hx + (2 * x ^ 2 + 4 * x + 1 + x * x⁻¹) * hmul
  have ht : t ^ 2 + 4 * t - 16 = 0 :=
    (mul_eq_zero.mp ht_mul).resolve_left (pow_ne_zero 2 hx0)
  set s : ℝ := (t + 2) / 2
  have hs2 : s ^ 2 = 5 := by dsimp [s]; linear_combination (1 / 4 : ℝ) * ht
  have hs_cube : (s - 1) ^ 3 = 8 * (s - 2) := by linear_combination (s - 3) * hs2
  have hs_five : 5 - 2 * s = s * (s - 2) := by linear_combination -hs2
  have ht_id : t ^ 12 * (t ^ 2 - t - 1) ^ 5 = (t - 2) ^ 9 * (t + 2) ^ 15 := by
    have ht_eq : t = 2 * s - 2 := by dsimp [s]; ring
    have ht10 : t ^ 2 - t - 1 = 5 * (5 - 2 * s) := by dsimp [s]; linear_combination ht
    have h12 : (2 * s - 2) ^ 12 = (2 : ℝ) ^ 24 * (s - 2) ^ 4 := by
      have hs12 : (s - 1) ^ 12 = (8 : ℝ) ^ 4 * (s - 2) ^ 4 := by
        rw [show (12 : ℕ) = 3 * 4 from rfl, pow_mul, hs_cube, mul_pow]
      rw [show 2 * s - 2 = 2 * (s - 1) by ring, mul_pow, hs12, ← mul_assoc]
      norm_num
    have h5 : (5 * (s * (s - 2))) ^ 5 = s ^ 15 * (s - 2) ^ 5 := by
      rw [show (5 : ℝ) = s ^ 2 from hs2.symm, mul_pow, mul_pow, ← pow_mul,
        show 2 * 5 = 10 from rfl, ← mul_assoc, ← pow_add]
    have hr9 : (2 * s - 2 - 2) ^ 9 = (2 : ℝ) ^ 9 * ((s - 2) ^ 4 * (s - 2) ^ 5) := by
      rw [show 2 * s - 2 - 2 = 2 * (s - 2) by ring, mul_pow, ← pow_add]
    have hr15 : (2 * s - 2 + 2) ^ 15 = (2 : ℝ) ^ 15 * s ^ 15 := by
      rw [show 2 * s - 2 + 2 = 2 * s by ring, mul_pow]
    rw [ht10, ht_eq, hs_five, h12, h5, hr9, hr15,
      show (2 : ℝ) ^ 24 = (2 : ℝ) ^ 9 * (2 : ℝ) ^ 15 by norm_num]
    ac_rfl
  have hp1 : 1 + x ^ 2 = x * t := by dsimp [t]; linear_combination -hmul
  have hm2 : (1 - x) ^ 2 = x * (t - 2) := by dsimp [t]; linear_combination -hmul
  have hp2 : (1 + x) ^ 2 = x * (t + 2) := by dsimp [t]; linear_combination -hmul
  have hp10 : 1 - x + x ^ 2 - x ^ 3 + x ^ 4 = x ^ 2 * (t ^ 2 - t - 1) := by
    dsimp [t]; linear_combination -(2 * x ^ 2 - x + 1 + x * x⁻¹) * hmul
  have hcore : x ^ 2 * (1 + x ^ 2) ^ 12 * (1 - x + x ^ 2 - x ^ 3 + x ^ 4) ^ 5 =
      ((1 - x) ^ 2) ^ 9 * ((1 + x) ^ 2) ^ 15 := by
    rw [hp1, hm2, hp2, hp10, mul_pow, mul_pow, ← pow_mul, show 2 * 5 = 10 from rfl,
      mul_pow, mul_pow]
    calc x ^ 2 * (x ^ 12 * t ^ 12) * (x ^ 10 * (t ^ 2 - t - 1) ^ 5)
        = (x ^ 2 * x ^ 12 * x ^ 10) * (t ^ 12 * (t ^ 2 - t - 1) ^ 5) := by ac_rfl
      _ = (x ^ 9 * x ^ 15) * ((t - 2) ^ 9 * (t + 2) ^ 15) := by
          rw [← pow_add, ← pow_add, ← pow_add, ht_id]
      _ = x ^ 9 * (t - 2) ^ 9 * (x ^ 15 * (t + 2) ^ 15) := by ac_rfl
  have hf4 : (1 - x ^ 4) ^ 12 = (1 - x) ^ 12 * (1 + x) ^ 12 * (1 + x ^ 2) ^ 12 := by
    rw [show 1 - x ^ 4 = (1 - x) * (1 + x) * (1 + x ^ 2) by ring, mul_pow, mul_pow]
  have hf10 : (1 - x ^ 10) ^ 5 =
      (1 - x ^ 5) ^ 5 * (1 + x) ^ 5 * (1 - x + x ^ 2 - x ^ 3 + x ^ 4) ^ 5 := by
    rw [show 1 - x ^ 10 = (1 - x ^ 5) * (1 + x) * (1 - x + x ^ 2 - x ^ 3 + x ^ 4) by ring,
      mul_pow, mul_pow]
  have hf2 : (1 - x ^ 2) ^ 47 =
      ((1 - x) ^ 17 * (1 - x) ^ 12 * ((1 - x) ^ 2) ^ 9) *
        ((1 + x) ^ 12 * (1 + x) ^ 5 * ((1 + x) ^ 2) ^ 15) := by
    rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring, mul_pow,
      show (47 : ℕ) = (17 + 12) + 2 * 9 from rfl, pow_add, pow_add, pow_mul,
      show (17 + 12 + 2 * 9 : ℕ) = (12 + 5) + 2 * 15 from rfl, pow_add, pow_add, pow_mul]
  rw [hf4, hf10, hf2]
  calc x ^ 2 * (1 - x) ^ 17 * ((1 - x) ^ 12 * (1 + x) ^ 12 * (1 + x ^ 2) ^ 12) *
        ((1 - x ^ 5) ^ 5 * (1 + x) ^ 5 * (1 - x + x ^ 2 - x ^ 3 + x ^ 4) ^ 5)
      = ((1 - x ^ 5) ^ 5 * (1 - x) ^ 17 * (1 - x) ^ 12 * (1 + x) ^ 12 * (1 + x) ^ 5) *
          (x ^ 2 * (1 + x ^ 2) ^ 12 * (1 - x + x ^ 2 - x ^ 3 + x ^ 4) ^ 5) := by ac_rfl
    _ = ((1 - x ^ 5) ^ 5 * (1 - x) ^ 17 * (1 - x) ^ 12 * (1 + x) ^ 12 * (1 + x) ^ 5) *
          (((1 - x) ^ 2) ^ 9 * ((1 + x) ^ 2) ^ 15) := by rw [hcore]
    _ = ((1 - x) ^ 17 * (1 - x) ^ 12 * ((1 - x) ^ 2) ^ 9 *
          ((1 + x) ^ 12 * (1 + x) ^ 5 * ((1 + x) ^ 2) ^ 15)) *
          (1 - x ^ 5) ^ 5 := by ac_rfl

/-- For every nonzero root $x \in (-1, 1)$ of `quarticBaseC4`, `quarticC4LadderLHS x` equals the
pure real Rogers dilogarithm combination
$34 L_{\mathbb{R}}(x) - 47 L_{\mathbb{R}}(x^2) + 6 L_{\mathbb{R}}(x^4) - 2 L_{\mathbb{R}}(x^5)
+ L_{\mathbb{R}}(x^{10})$. -/
theorem quarticC4LadderLHS_eq_rogersDilog {x : ℝ} (hx_mem : x ∈ Set.Ioo (-1) 1) (hx0 : x ≠ 0)
    (hx : Polynomial.aeval x quarticBaseC4 = 0) :
    quarticC4LadderLHS x =
      ((34 * Real.rogersDilog x - 47 * Real.rogersDilog (x ^ 2) +
        6 * Real.rogersDilog (x ^ 4) - 2 * Real.rogersDilog (x ^ 5) +
        Real.rogersDilog (x ^ 10) : ℝ) : ℂ) := by
  have hx_abs : |x| < 1 := abs_lt.mpr hx_mem
  obtain ⟨h1, hp1⟩ := polylog_two_pow_eq_rogersDilog_sub hx_abs 1 (by omega)
  obtain ⟨h2, hp2⟩ := polylog_two_pow_eq_rogersDilog_sub hx_abs 2 (by omega)
  obtain ⟨h4, hp4⟩ := polylog_two_pow_eq_rogersDilog_sub hx_abs 4 (by omega)
  obtain ⟨h5, hp5⟩ := polylog_two_pow_eq_rogersDilog_sub hx_abs 5 (by omega)
  obtain ⟨h10, hp10⟩ := polylog_two_pow_eq_rogersDilog_sub hx_abs 10 (by omega)
  simp only [pow_one, Nat.cast_one] at h1 hp1
  have hwedge := congrArg Real.log (quarticBaseC4_wedge_cancellation hx)
  have hx2_ne : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0
  rw [Real.log_mul (mul_ne_zero (mul_ne_zero hx2_ne (pow_ne_zero 17 hp1.ne'))
        (pow_ne_zero 12 hp4.ne')) (pow_ne_zero 5 hp10.ne'),
    Real.log_mul (mul_ne_zero hx2_ne (pow_ne_zero 17 hp1.ne')) (pow_ne_zero 12 hp4.ne'),
    Real.log_mul hx2_ne (pow_ne_zero 17 hp1.ne'),
    Real.log_mul (pow_ne_zero 47 hp2.ne') (pow_ne_zero 5 hp5.ne'),
    show Real.log (x ^ 2) = 2 * Real.log |x| by
      rw [← sq_abs, Real.log_pow, Nat.cast_ofNat],
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hwedge
  push_cast at hwedge h2 h4 h5 h10
  rw [quarticC4LadderLHS_def, h1, h2, h4, h5, h10]
  have hlog0 : 17 * Real.log (1 - x) - 47 * Real.log (1 - x ^ 2) + 12 * Real.log (1 - x ^ 4) -
      5 * Real.log (1 - x ^ 5) + 5 * Real.log (1 - x ^ 10) + 2 * Real.log |x| = 0 := by linarith
  have hreal : (34 * (Real.rogersDilog x - 1 / 2 * Real.log |x| * Real.log (1 - x)) -
      47 * (Real.rogersDilog (x ^ 2) - 2 / 2 * Real.log |x| * Real.log (1 - x ^ 2)) +
      6 * (Real.rogersDilog (x ^ 4) - 4 / 2 * Real.log |x| * Real.log (1 - x ^ 4)) -
      2 * (Real.rogersDilog (x ^ 5) - 5 / 2 * Real.log |x| * Real.log (1 - x ^ 5)) +
      (Real.rogersDilog (x ^ 10) - 10 / 2 * Real.log |x| * Real.log (1 - x ^ 10)) -
      2 * Real.log |x| ^ 2 : ℝ) =
      34 * Real.rogersDilog x - 47 * Real.rogersDilog (x ^ 2) + 6 * Real.rogersDilog (x ^ 4) -
        2 * Real.rogersDilog (x ^ 5) + Real.rogersDilog (x ^ 10) := by
    linear_combination -Real.log |x| * hlog0
  rw [← hreal]; push_cast; ring

/-- For every nonzero root $x \in (-1, 1)$ of `quarticBaseC4`, `quarticC4LadderLHS x` has zero
imaginary part. -/
theorem im_quarticC4LadderLHS_eq_zero {x : ℝ} (hx_mem : x ∈ Set.Ioo (-1) 1) (hx0 : x ≠ 0)
    (hx : Polynomial.aeval x quarticBaseC4 = 0) :
    (quarticC4LadderLHS x).im = 0 := by
  rw [quarticC4LadderLHS_eq_rogersDilog hx_mem hx0 hx, Complex.ofReal_im]

/-- Equivalence of `IsQuarticC4PalindromicLadder x c` with the pure real Rogers dilogarithm
ladder identity at any nonzero root $x \in (-1, 1)$ of `quarticBaseC4`. -/
theorem isQuarticC4PalindromicLadder_iff_rogersDilog {x : ℝ} {c : ℤ}
    (hx_mem : x ∈ Set.Ioo (-1) 1) (hx0 : x ≠ 0)
    (hx : Polynomial.aeval x quarticBaseC4 = 0) :
    IsQuarticC4PalindromicLadder x c ↔
      34 * Real.rogersDilog x - 47 * Real.rogersDilog (x ^ 2) + 6 * Real.rogersDilog (x ^ 4) -
        2 * Real.rogersDilog (x ^ 5) + Real.rogersDilog (x ^ 10) =
          (c : ℝ) * Real.pi ^ 2 / 6 := by
  rw [isQuarticC4PalindromicLadder_iff, quarticC4LadderLHS_eq_rogersDilog hx_mem hx0 hx,
    show (c : ℂ) * (Real.pi ^ 2 / 6 : ℂ) = (((c : ℝ) * Real.pi ^ 2 / 6 : ℝ) : ℂ) by
      push_cast; ring,
    Complex.ofReal_inj]

/-- Unconditional Bloch-wedge cancellation and pure real `Real.rogersDilog` reduction at both roots
`quarticC4RootU` and `quarticC4RootV` of `quarticBaseC4` in $(-1, 1)$. -/
theorem quarticC4Roots_wedge_and_rogersDilog (c₁ c₂ : ℤ) :
    quarticC4RootU ^ 2 * (1 - quarticC4RootU) ^ 17 * (1 - quarticC4RootU ^ 4) ^ 12 *
        (1 - quarticC4RootU ^ 10) ^ 5 =
      (1 - quarticC4RootU ^ 2) ^ 47 * (1 - quarticC4RootU ^ 5) ^ 5 ∧
    quarticC4RootV ^ 2 * (1 - quarticC4RootV) ^ 17 * (1 - quarticC4RootV ^ 4) ^ 12 *
        (1 - quarticC4RootV ^ 10) ^ 5 =
      (1 - quarticC4RootV ^ 2) ^ 47 * (1 - quarticC4RootV ^ 5) ^ 5 ∧
    (IsQuarticC4PalindromicLadder quarticC4RootU c₁ ↔
      34 * Real.rogersDilog quarticC4RootU - 47 * Real.rogersDilog (quarticC4RootU ^ 2) +
        6 * Real.rogersDilog (quarticC4RootU ^ 4) - 2 * Real.rogersDilog (quarticC4RootU ^ 5) +
        Real.rogersDilog (quarticC4RootU ^ 10) = (c₁ : ℝ) * Real.pi ^ 2 / 6) ∧
    (IsQuarticC4PalindromicLadder quarticC4RootV c₂ ↔
      34 * Real.rogersDilog quarticC4RootV - 47 * Real.rogersDilog (quarticC4RootV ^ 2) +
        6 * Real.rogersDilog (quarticC4RootV ^ 4) - 2 * Real.rogersDilog (quarticC4RootV ^ 5) +
        Real.rogersDilog (quarticC4RootV ^ 10) = (c₂ : ℝ) * Real.pi ^ 2 / 6) :=
  ⟨quarticBaseC4_wedge_cancellation aeval_quarticC4RootU,
   quarticBaseC4_wedge_cancellation aeval_quarticC4RootV,
   isQuarticC4PalindromicLadder_iff_rogersDilog quarticC4RootU_mem_Ioo_neg_one_one
     quarticC4RootU_mem_Ioo.1.ne' aeval_quarticC4RootU,
   isQuarticC4PalindromicLadder_iff_rogersDilog
     ⟨quarticC4RootV_mem_Ioo.1, by linarith [quarticC4RootV_mem_Ioo.2]⟩
     quarticC4RootV_mem_Ioo.2.ne aeval_quarticC4RootV⟩

/-- Simultaneous pure real `Real.rogersDilog` reduction of all four conjectured palindromic
quartic ladders in Conjecture  at `quarticV4RootU`, `quarticV4RootV`,
`quarticC4RootU`, and `quarticC4RootV`. -/
theorem palindromic_quartic_conjecture_rogersDilog :
    (IsQuarticV4PalindromicLadder quarticV4RootU 17 ∧
      IsQuarticV4PalindromicLadder quarticV4RootV (-31) ∧
      IsQuarticC4PalindromicLadder quarticC4RootU 4 ∧
      IsQuarticC4PalindromicLadder quarticC4RootV (-8)) ↔
    (96 * Real.rogersDilog quarticV4RootU - 90 * Real.rogersDilog (quarticV4RootU ^ 2) -
        24 * Real.rogersDilog (quarticV4RootU ^ 3) + 9 * Real.rogersDilog (quarticV4RootU ^ 4) +
        16 * Real.rogersDilog (quarticV4RootU ^ 6) - 2 * Real.rogersDilog (quarticV4RootU ^ 12) =
          (17 : ℝ) * Real.pi ^ 2 / 6 ∧
      96 * Real.rogersDilog quarticV4RootV - 90 * Real.rogersDilog (quarticV4RootV ^ 2) -
        24 * Real.rogersDilog (quarticV4RootV ^ 3) + 9 * Real.rogersDilog (quarticV4RootV ^ 4) +
        16 * Real.rogersDilog (quarticV4RootV ^ 6) - 2 * Real.rogersDilog (quarticV4RootV ^ 12) =
          (-31 : ℝ) * Real.pi ^ 2 / 6 ∧
      34 * Real.rogersDilog quarticC4RootU - 47 * Real.rogersDilog (quarticC4RootU ^ 2) +
        6 * Real.rogersDilog (quarticC4RootU ^ 4) - 2 * Real.rogersDilog (quarticC4RootU ^ 5) +
        Real.rogersDilog (quarticC4RootU ^ 10) = (4 : ℝ) * Real.pi ^ 2 / 6 ∧
      34 * Real.rogersDilog quarticC4RootV - 47 * Real.rogersDilog (quarticC4RootV ^ 2) +
        6 * Real.rogersDilog (quarticC4RootV ^ 4) - 2 * Real.rogersDilog (quarticC4RootV ^ 5) +
        Real.rogersDilog (quarticC4RootV ^ 10) = (-8 : ℝ) * Real.pi ^ 2 / 6) := by
  obtain ⟨_, _, hv1, hv2⟩ := quarticV4Roots_wedge_and_rogersDilog 17 (-31)
  obtain ⟨_, _, hc1, hc2⟩ := quarticC4Roots_wedge_and_rogersDilog 4 (-8)
  simp only [Int.cast_ofNat, Int.cast_neg] at hv1 hv2 hc1 hc2
  exact hv1.and (hv2.and (hc1.and hc2))

end Papers.arxiv_2608_23792
