module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geertrui Van de Voorde, Ferdinando Zullo,
   "Weak arcs and applications to the DNA-based storage access problem", arXiv:2608.19550 (v1),
   https://arxiv.org/abs/2608.19550. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Papers.arxiv_2608_19550.Defs
public import Papers.arxiv_2608_19550.SubspaceCounting

/-!
# Tetrahedral Recovery Expectation Formulas and Weighted Tetrahedral Multisets

This module defines the closed-form rational recovery expectation functions
`fullTetraExpectationFormula` and `weightedWeakArcExpectationFormula` for the weighted full
tetrahedron and weighted balanced 3D quasi-arcs of Van de Voorde and Zullo (`arXiv:2608.19550v1`),
proves their partial-fraction expansions, strict monotonicity, shared asymptotic limit
$3428381 / 992250$, finite-size comparison, and rational-clearing summation identities, and
constructs the underlying weighted multisets `weightedFullTetraMultiset` and
`weightedQuasiArcMultiset` together with their multiplicity, cardinality, and
coordinate-permutation symmetry APIs, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_19550.fullTetraExpectationFormula`,
  `Papers.arxiv_2608_19550.fullTetraExpectationFormula_eq_partialFractions`,
  `Papers.arxiv_2608_19550.strictAntiOn_fullTetraExpectationFormula`,
  `Papers.arxiv_2608_19550.tendsto_fullTetraExpectationFormula_atTop`: rational formula for the
  expected recovery read count of the weighted full tetrahedron in $\mathrm{PG}(3, q)$, its value
  $4$ at $q = 2$, partial-fraction expansion, strict decrease on $[2, \infty)$, and asymptotic
  limit $3428381 / 992250$.
* `Papers.arxiv_2608_19550.weightedWeakArcExpectationFormula`,
  `Papers.arxiv_2608_19550.weightedWeakArcExpectationFormula_eq_partialFractions`,
  `Papers.arxiv_2608_19550.strictAntiOn_weightedWeakArcExpectationFormula`,
  `Papers.arxiv_2608_19550.tendsto_weightedWeakArcExpectationFormula_atTop`: rational formula for
  the expected recovery read count of a weighted balanced quasi-arc of parameter $a$, its values
  $79 / 21$ at $a = 1$ and $68825857 / 19575738$ at $a = 4$, partial-fraction expansion, strict
  decrease on $[1, \infty)$, and asymptotic limit $3428381 / 992250$.
* `Papers.arxiv_2608_19550.weightedWeakArcExpectationFormula_lt_fullTetraExpectationFormula`,
  `weightedWeakArcExpectationFormula_sub_one_lt_fullTetraExpectationFormula`:
  strict finite-size superiority of the weighted weak-arc formula over the weighted full-tetrahedron
  formula for all $q \ge 2$.
* `Papers.arxiv_2608_19550.weightedFullTetraMultiset`,
  `Papers.arxiv_2608_19550.weightedQuasiArcMultiset`: canonical weighted multisets in
  $\mathrm{PG}(3, F)$, their point multiplicities, exact lengths $10(q - 1)$ and $10a$, and
  coordinate-permutation equivariance.

## Source correspondence

Citing `arxivversion19Aug.tex` (`arXiv:2608.19550v1`):

* Section 4.1: `weightedFullTetraMultiset`, `fullTetraExpectationFormula`,
  `fullTetraExpectationFormula_eq_partialFractions`, `strictAntiOn_fullTetraExpectationFormula`,
  `tendsto_fullTetraExpectationFormula_atTop`,
  `multisetRecoveryExpectation_weightedFullTetraMultiset_congr`.
* Section 4.2 ( and comparison remark): `weightedQuasiArcMultiset`,
  `weightedWeakArcExpectationFormula`, `weightedWeakArcExpectationFormula_eq_partialFractions`,
  `strictAntiOn_weightedWeakArcExpectationFormula`,
  `tendsto_weightedWeakArcExpectationFormula_atTop`,
  `weightedWeakArcExpectationFormula_sub_one_lt_fullTetraExpectationFormula`,
  `weightedWeakArcExpectationFormula_lt_fullTetraExpectationFormula`.
* Section 5: `weightedWeakArcExpectationFormula_four`,
  `tendsto_fullTetraExpectationFormula_div_four_atTop`,
  `tendsto_weightedWeakArcExpectationFormula_div_four_atTop`.
-/

public section

namespace Papers.arxiv_2608_19550

/-! ### 1. Closed-Form Rational Formulas, Partial Fractions, Monotonicity, and Limits -/

section ExpectationFormulas

private lemma div_eq_mul_div_of_eq {a b d r : ℝ} (hb : 0 < b) (hd : 0 < d) (h : d = b * r) :
    a / b = (a * r) / d := by
  rw [eq_div_iff hd.ne', h, ← mul_assoc, div_mul_cancel₀ _ hb.ne']

private lemma div_sub_div_eq_div_of_ring {a b c d e f : ℝ}
    (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (h : (a * d - b * c) * f = e * (b * d)) :
    a / b - c / d = e / f := by
  rw [div_sub_div _ _ hb.ne' hd.ne', div_eq_div_iff (mul_ne_zero hb.ne' hd.ne') hf.ne']; exact h

private lemma sub_div_linear {c k m b x y : ℝ} (hk : 0 < k)
    (hx : 0 < m * x - b) (hy : 0 < m * y - b) :
    c / (k * (m * x - b)) - c / (k * (m * y - b)) =
      (y - x) * ((c * m) / (k * (m * x - b) * (m * y - b))) := by
  rw [div_sub_div _ _ (mul_pos hk hx).ne' (mul_pos hk hy).ne', ← mul_div_assoc,
    div_eq_div_iff (mul_ne_zero (mul_pos hk hx).ne' (mul_pos hk hy).ne')
      (mul_ne_zero (mul_pos hk hx).ne' hy.ne')]
  ring

private lemma tendsto_const_div_mul_linear_atTop (c k m b : ℝ) (hk : 0 < k) (hm : 0 < m) :
    Filter.Tendsto (fun x : ℝ ↦ c / (k * (m * x - b))) Filter.atTop (nhds 0) := by
  have hlin : Filter.Tendsto (fun x : ℝ ↦ k * (m * x - b)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hk
      (Filter.Tendsto.atTop_add (Filter.Tendsto.const_mul_atTop hm Filter.tendsto_id)
        tendsto_const_nhds)
  have hmul : Filter.Tendsto (fun x : ℝ ↦ c * (k * (m * x - b))⁻¹) Filter.atTop (nhds (c * 0)) :=
    tendsto_const_nhds.mul (Filter.Tendsto.inv_tendsto_atTop hlin)
  rw [mul_zero] at hmul
  exact hmul.congr fun x ↦ (div_eq_mul_inv c _).symm

/-- Real-valued identity $\binom{m}{2} = m(m - 1) / 2$ for $m \in \mathbb{N}$. -/
theorem nat_choose_two_cast (m : ℕ) :
    (m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  rcases m with _ | m
  · simp
  · have hdesc : ((m + 1).descFactorial 2 : ℝ) = 2 * ((m + 1).choose 2 : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (m + 1) 2
    have hexp : ((m + 1).descFactorial 2 : ℝ) = ((m + 1 : ℕ) : ℝ) * (m : ℝ) := by
      rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.add_sub_cancel]; push_cast; ring
    push_cast at hdesc hexp ⊢; linarith

/-- Exact rational formula $A(q) / B(q)$ for the expected recovery read count
$\mathbb{E}[\tau_{P_i}(\mathscr{G})]$ of the weighted full tetrahedron in $\mathrm{PG}(3, q)$ with
fundamental-point multiplicity $q - 1$. -/
noncomputable def fullTetraExpectationFormula (q : ℝ) : ℝ :=
  (68567620 * q ^ 7 - 596753372 * q ^ 6 + 2220097355 * q ^ 5 - 4577254892 * q ^ 4 +
      5648896736 * q ^ 3 - 4173395576 * q ^ 2 + 1709219104 * q - 299377920) /
    (42 * (3 * q - 4) * (5 * q - 8) * (5 * q - 6) * (7 * q - 8) * (9 * q - 10) *
      (10 * q - 13) * (10 * q - 11))

/-- Explicit unfolding of `fullTetraExpectationFormula`. -/
theorem fullTetraExpectationFormula_def (q : ℝ) :
    fullTetraExpectationFormula q =
      (68567620 * q ^ 7 - 596753372 * q ^ 6 + 2220097355 * q ^ 5 - 4577254892 * q ^ 4 +
          5648896736 * q ^ 3 - 4173395576 * q ^ 2 + 1709219104 * q - 299377920) /
        (42 * (3 * q - 4) * (5 * q - 8) * (5 * q - 6) * (7 * q - 8) * (9 * q - 10) *
          (10 * q - 13) * (10 * q - 11)) := by
  rfl

/-- At $q = 2$, `fullTetraExpectationFormula` evaluates to $4$. -/
@[simp]
theorem fullTetraExpectationFormula_two : fullTetraExpectationFormula 2 = 4 := by
  rw [fullTetraExpectationFormula_def]; norm_num

/-- Partial-fraction decomposition of `fullTetraExpectationFormula q` for $q \ge 2$. -/
theorem fullTetraExpectationFormula_eq_partialFractions {q : ℝ} (hq : 2 ≤ q) :
    fullTetraExpectationFormula q =
      3428381 / 992250 + 3 / (250 * (10 * q - 11)) - 81 / (250 * (10 * q - 13)) -
        10 / (81 * (9 * q - 10)) + 30 / (49 * (7 * q - 8)) - 3 / (125 * (5 * q - 6)) +
        81 / (125 * (5 * q - 8)) + 10 / (27 * (3 * q - 4)) := by
  rw [fullTetraExpectationFormula_def]
  let f1 := 3 * q - 4; let f2 := 5 * q - 8; let f3 := 5 * q - 6; let f4 := 7 * q - 8
  let f5 := 9 * q - 10; let f6 := 10 * q - 13; let f7 := 10 * q - 11
  have h1 : 0 < f1 := by dsimp [f1]; linarith
  have h2 : 0 < f2 := by dsimp [f2]; linarith
  have h3 : 0 < f3 := by dsimp [f3]; linarith
  have h4 : 0 < f4 := by dsimp [f4]; linarith
  have h5 : 0 < f5 := by dsimp [f5]; linarith
  have h6 : 0 < f6 := by dsimp [f6]; linarith
  have h7 : 0 < f7 := by dsimp [f7]; linarith
  let D : ℝ := 42 * f1 * f2 * f3 * f4 * f5 * f6 * f7
  have hD : 0 < D := by dsimp only [D]; positivity
  change _ / D = _
  rw [div_eq_mul_div_of_eq (a := 3428381) (b := 992250) (d := D)
      (r := (2 / 47250) * f1 * f2 * f3 * f4 * f5 * f6 * f7) (by positivity) hD (by dsimp [D]; ring),
    div_eq_mul_div_of_eq (a := 3) (b := 250 * f7) (d := D)
      (r := (21 / 125) * f1 * f2 * f3 * f4 * f5 * f6) (by positivity) hD (by dsimp [D]; ring),
    div_eq_mul_div_of_eq (a := 81) (b := 250 * f6) (d := D)
      (r := (21 / 125) * f1 * f2 * f3 * f4 * f5 * f7) (by positivity) hD (by dsimp [D]; ring),
    div_eq_mul_div_of_eq (a := 10) (b := 81 * f5) (d := D)
      (r := (14 / 27) * f1 * f2 * f3 * f4 * f6 * f7) (by positivity) hD (by dsimp [D]; ring),
    div_eq_mul_div_of_eq (a := 30) (b := 49 * f4) (d := D)
      (r := (6 / 7) * f1 * f2 * f3 * f5 * f6 * f7) (by positivity) hD (by dsimp [D]; ring),
    div_eq_mul_div_of_eq (a := 3) (b := 125 * f3) (d := D)
      (r := (42 / 125) * f1 * f2 * f4 * f5 * f6 * f7) (by positivity) hD (by dsimp [D]; ring),
    div_eq_mul_div_of_eq (a := 81) (b := 125 * f2) (d := D)
      (r := (42 / 125) * f1 * f3 * f4 * f5 * f6 * f7) (by positivity) hD (by dsimp [D]; ring),
    div_eq_mul_div_of_eq (a := 10) (b := 27 * f1) (d := D)
      (r := (14 / 9) * f2 * f3 * f4 * f5 * f6 * f7) (by positivity) hD (by dsimp [D]; ring)]
  dsimp only [D, f1, f2, f3, f4, f5, f6, f7]; ring

/-- `fullTetraExpectationFormula` is strictly decreasing on $[2, \infty)$. -/
theorem strictAntiOn_fullTetraExpectationFormula :
    StrictAntiOn fullTetraExpectationFormula (Set.Ici 2) := by
  intro x hx y hy hxy
  rw [Set.mem_Ici] at hx hy
  suffices hdiff : 0 < fullTetraExpectationFormula x - fullTetraExpectationFormula y by linarith
  rw [fullTetraExpectationFormula_eq_partialFractions hx,
    fullTetraExpectationFormula_eq_partialFractions hy]
  have hd : 0 < y - x := sub_pos.mpr hxy
  have d1 := sub_div_linear (c := 3) (k := 250) (m := 10) (b := 11) (x := x) (y := y)
    (by norm_num) (by linarith) (by linarith)
  have d2 := sub_div_linear (c := 81) (k := 250) (m := 10) (b := 13) (x := x) (y := y)
    (by norm_num) (by linarith) (by linarith)
  have d3 := sub_div_linear (c := 10) (k := 81) (m := 9) (b := 10) (x := x) (y := y)
    (by norm_num) (by linarith) (by linarith)
  have d4 := sub_div_linear (c := 30) (k := 49) (m := 7) (b := 8) (x := x) (y := y)
    (by norm_num) (by linarith) (by linarith)
  have d5 := sub_div_linear (c := 3) (k := 125) (m := 5) (b := 6) (x := x) (y := y)
    (by norm_num) (by linarith) (by linarith)
  have d6 := sub_div_linear (c := 81) (k := 125) (m := 5) (b := 8) (x := x) (y := y)
    (by norm_num) (by linarith) (by linarith)
  have d7 := sub_div_linear (c := 10) (k := 27) (m := 3) (b := 4) (x := x) (y := y)
    (by norm_num) (by linarith) (by linarith)
  have hp1 : 0 < (3 * 10 : ℝ) / (250 * (10 * x - 11) * (10 * y - 11)) :=
    div_pos (by norm_num) (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith))
  have hp2 : 0 < (30 * 7 : ℝ) / (49 * (7 * x - 8) * (7 * y - 8)) :=
    div_pos (by norm_num) (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith))
  have hp3 : (10 * 9 : ℝ) / (81 * (9 * x - 10) * (9 * y - 10)) <
      (10 * 3 : ℝ) / (27 * (3 * x - 4) * (3 * y - 4)) := by
    rw [div_lt_div_iff₀ (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith))
      (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith))]
    nlinarith [mul_nonneg (show 0 ≤ x - 2 by linarith) (show 0 ≤ y - 2 by linarith)]
  have hp4 : (3 * 5 : ℝ) / (125 * (5 * x - 6) * (5 * y - 6)) +
      (81 * 10 : ℝ) / (250 * (10 * x - 13) * (10 * y - 13)) <
      (81 * 5 : ℝ) / (125 * (5 * x - 8) * (5 * y - 8)) := by
    have ha : (3 * 5 : ℝ) / (125 * (5 * x - 6) * (5 * y - 6)) ≤
        (3 * 5 : ℝ) / (125 * (5 * x - 8) * (5 * y - 8)) := by
      rw [div_le_div_iff₀ (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith))
        (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith))]
      nlinarith [mul_nonneg (show 0 ≤ x - 2 by linarith) (show 0 ≤ y - 2 by linarith)]
    have hb : (81 * 10 : ℝ) / (250 * (10 * x - 13) * (10 * y - 13)) <
        (78 * 5 : ℝ) / (125 * (5 * x - 8) * (5 * y - 8)) := by
      rw [div_lt_div_iff₀ (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith))
        (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith))]
      nlinarith [mul_nonneg (show 0 ≤ x - 2 by linarith) (show 0 ≤ y - 2 by linarith)]
    have hc : (3 * 5 : ℝ) / (125 * (5 * x - 8) * (5 * y - 8)) +
        (78 * 5 : ℝ) / (125 * (5 * x - 8) * (5 * y - 8)) =
        (81 * 5 : ℝ) / (125 * (5 * x - 8) * (5 * y - 8)) := by ring
    linarith
  nlinarith

/-- Strict unit-step decrease of `fullTetraExpectationFormula` for $q \ge 2$. -/
theorem fullTetraExpectationFormula_add_one_lt {q : ℝ} (hq : 2 ≤ q) :
    fullTetraExpectationFormula (q + 1) < fullTetraExpectationFormula q :=
  strictAntiOn_fullTetraExpectationFormula hq (by linarith : (2 : ℝ) ≤ q + 1) (by linarith)

/-- Asymptotic limit $\lim_{q \to \infty} \mathrm{fullTetraExpectationFormula}(q) =
3428381 / 992250$. -/
theorem tendsto_fullTetraExpectationFormula_atTop :
    Filter.Tendsto fullTetraExpectationFormula Filter.atTop (nhds (3428381 / 992250 : ℝ)) := by
  let g : ℝ → ℝ := fun q ↦
    3428381 / 992250 + 3 / (250 * (10 * q - 11)) - 81 / (250 * (10 * q - 13)) -
      10 / (81 * (9 * q - 10)) + 30 / (49 * (7 * q - 8)) - 3 / (125 * (5 * q - 6)) +
      81 / (125 * (5 * q - 8)) + 10 / (27 * (3 * q - 4))
  have hg_ev : g =ᶠ[Filter.atTop] fullTetraExpectationFormula := by
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with q hq
    exact (fullTetraExpectationFormula_eq_partialFractions hq).symm
  refine Filter.Tendsto.congr' hg_ev ?_
  rw [show (3428381 / 992250 : ℝ) = 3428381 / 992250 + 0 - 0 - 0 + 0 - 0 + 0 + 0 by ring]
  exact ((((((tendsto_const_nhds.add
    (tendsto_const_div_mul_linear_atTop _ _ _ _ (by positivity) (by positivity))).sub
    (tendsto_const_div_mul_linear_atTop _ _ _ _ (by positivity) (by positivity))).sub
    (tendsto_const_div_mul_linear_atTop _ _ _ _ (by positivity) (by positivity))).add
    (tendsto_const_div_mul_linear_atTop _ _ _ _ (by positivity) (by positivity))).sub
    (tendsto_const_div_mul_linear_atTop _ _ _ _ (by positivity) (by positivity))).add
    (tendsto_const_div_mul_linear_atTop _ _ _ _ (by positivity) (by positivity))).add
    (tendsto_const_div_mul_linear_atTop _ _ _ _ (by positivity) (by positivity))

/-- Normalized asymptotic limit $\lim_{q \to \infty} \mathrm{fullTetraExpectationFormula}(q) / 4 =
3428381 / 3969000$. -/
theorem tendsto_fullTetraExpectationFormula_div_four_atTop :
    Filter.Tendsto (fun q ↦ fullTetraExpectationFormula q / 4) Filter.atTop
      (nhds (3428381 / 3969000 : ℝ)) := by
  rw [show (3428381 / 3969000 : ℝ) = (3428381 / 992250 : ℝ) / 4 by norm_num]
  exact tendsto_fullTetraExpectationFormula_atTop.div_const 4

/-- Exact rational formula for the expected recovery read count
$\mathbb{E}[\tau_{P_i}(\mathscr{G})]$ of a weighted balanced quasi-arc of parameter $a$ in
$\mathrm{PG}(3, q)$ with fundamental-point multiplicity $a$. -/
noncomputable def weightedWeakArcExpectationFormula (a : ℝ) : ℝ :=
  (13713524 * a ^ 6 - 13855940 * a ^ 5 + 5676627 * a ^ 4 - 1207089 * a ^ 3 +
      140575 * a ^ 2 - 8515 * a + 210) /
    (14 * (5 * a - 1) * (7 * a - 1) * (9 * a - 1) * (9 * a - 2) * (10 * a - 1) * (10 * a - 3))

/-- Explicit unfolding of `weightedWeakArcExpectationFormula`. -/
theorem weightedWeakArcExpectationFormula_def (a : ℝ) :
    weightedWeakArcExpectationFormula a =
      (13713524 * a ^ 6 - 13855940 * a ^ 5 + 5676627 * a ^ 4 - 1207089 * a ^ 3 +
          140575 * a ^ 2 - 8515 * a + 210) /
        (14 * (5 * a - 1) * (7 * a - 1) * (9 * a - 1) * (9 * a - 2) *
          (10 * a - 1) * (10 * a - 3)) := by
  rfl

/-- At $a = 1$, `weightedWeakArcExpectationFormula` evaluates to $79 / 21$. -/
@[simp]
theorem weightedWeakArcExpectationFormula_one :
    weightedWeakArcExpectationFormula 1 = 79 / 21 := by
  rw [weightedWeakArcExpectationFormula_def]; norm_num

/-- At $a = 4$ (realized over $\mathbb{F}_{17}$), `weightedWeakArcExpectationFormula` evaluates to
$68825857 / 19575738$ ($\approx 3.515875$). -/
@[simp]
theorem weightedWeakArcExpectationFormula_four :
    weightedWeakArcExpectationFormula 4 = 68825857 / 19575738 := by
  rw [weightedWeakArcExpectationFormula_def]; norm_num

/-- Partial-fraction decomposition of `weightedWeakArcExpectationFormula a` for $a \ge 1$. -/
theorem weightedWeakArcExpectationFormula_eq_partialFractions {a : ℝ} (ha : 1 ≤ a) :
    weightedWeakArcExpectationFormula a =
      3428381 / 992250 + 6 / (125 * (10 * a - 1)) + 162 / (125 * (10 * a - 3)) -
        20 / (81 * (9 * a - 1)) + 80 / (81 * (9 * a - 2)) + 30 / (49 * (7 * a - 1)) -
        48 / (125 * (5 * a - 1)) := by
  rw [weightedWeakArcExpectationFormula_def]
  let f1 := 5 * a - 1; let f2 := 7 * a - 1; let f3 := 9 * a - 1
  let f4 := 9 * a - 2; let f5 := 10 * a - 1; let f6 := 10 * a - 3
  have h1 : 0 < f1 := by dsimp [f1]; linarith
  have h2 : 0 < f2 := by dsimp [f2]; linarith
  have h3 : 0 < f3 := by dsimp [f3]; linarith
  have h4 : 0 < f4 := by dsimp [f4]; linarith
  have h5 : 0 < f5 := by dsimp [f5]; linarith
  have h6 : 0 < f6 := by dsimp [f6]; linarith
  let D : ℝ := 14 * f1 * f2 * f3 * f4 * f5 * f6
  have hD : 0 < D := by dsimp only [D]; positivity
  change _ / D = _
  rw [div_eq_mul_div_of_eq (a := 3428381) (b := 992250) (d := D)
      (r := (1 / 70875) * f1 * f2 * f3 * f4 * f5 * f6) (by positivity) hD (by dsimp [D]; ring),
    div_eq_mul_div_of_eq (a := 6) (b := 125 * f5) (d := D)
      (r := (14 / 125) * f1 * f2 * f3 * f4 * f6) (by positivity) hD (by dsimp [D]; ring),
    div_eq_mul_div_of_eq (a := 162) (b := 125 * f6) (d := D)
      (r := (14 / 125) * f1 * f2 * f3 * f4 * f5) (by positivity) hD (by dsimp [D]; ring),
    div_eq_mul_div_of_eq (a := 20) (b := 81 * f3) (d := D)
      (r := (14 / 81) * f1 * f2 * f4 * f5 * f6) (by positivity) hD (by dsimp [D]; ring),
    div_eq_mul_div_of_eq (a := 80) (b := 81 * f4) (d := D)
      (r := (14 / 81) * f1 * f2 * f3 * f5 * f6) (by positivity) hD (by dsimp [D]; ring),
    div_eq_mul_div_of_eq (a := 30) (b := 49 * f2) (d := D)
      (r := (2 / 7) * f1 * f3 * f4 * f5 * f6) (by positivity) hD (by dsimp [D]; ring),
    div_eq_mul_div_of_eq (a := 48) (b := 125 * f1) (d := D)
      (r := (14 / 125) * f2 * f3 * f4 * f5 * f6) (by positivity) hD (by dsimp [D]; ring)]
  dsimp only [D, f1, f2, f3, f4, f5, f6]; ring

/-- `weightedWeakArcExpectationFormula` is strictly decreasing on $[1, \infty)$. -/
theorem strictAntiOn_weightedWeakArcExpectationFormula :
    StrictAntiOn weightedWeakArcExpectationFormula (Set.Ici 1) := by
  intro x hx y hy hxy
  rw [Set.mem_Ici] at hx hy
  suffices hdiff : 0 < weightedWeakArcExpectationFormula x - weightedWeakArcExpectationFormula y by
    linarith
  rw [weightedWeakArcExpectationFormula_eq_partialFractions hx,
    weightedWeakArcExpectationFormula_eq_partialFractions hy]
  have hd : 0 < y - x := sub_pos.mpr hxy
  have d1 := sub_div_linear (c := 6) (k := 125) (m := 10) (b := 1) (x := x) (y := y)
    (by norm_num) (by linarith) (by linarith)
  have d2 := sub_div_linear (c := 162) (k := 125) (m := 10) (b := 3) (x := x) (y := y)
    (by norm_num) (by linarith) (by linarith)
  have d3 := sub_div_linear (c := 20) (k := 81) (m := 9) (b := 1) (x := x) (y := y)
    (by norm_num) (by linarith) (by linarith)
  have d4 := sub_div_linear (c := 80) (k := 81) (m := 9) (b := 2) (x := x) (y := y)
    (by norm_num) (by linarith) (by linarith)
  have d5 := sub_div_linear (c := 30) (k := 49) (m := 7) (b := 1) (x := x) (y := y)
    (by norm_num) (by linarith) (by linarith)
  have d6 := sub_div_linear (c := 48) (k := 125) (m := 5) (b := 1) (x := x) (y := y)
    (by norm_num) (by linarith) (by linarith)
  have hp1 : 0 < (6 * 10 : ℝ) / (125 * (10 * x - 1) * (10 * y - 1)) :=
    div_pos (by norm_num) (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith))
  have hp2 : 0 < (30 * 7 : ℝ) / (49 * (7 * x - 1) * (7 * y - 1)) :=
    div_pos (by norm_num) (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith))
  have hp3 : (20 * 9 : ℝ) / (81 * (9 * x - 1) * (9 * y - 1)) <
      (80 * 9 : ℝ) / (81 * (9 * x - 2) * (9 * y - 2)) := by
    rw [div_lt_div_iff₀ (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith))
      (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith))]
    nlinarith [mul_nonneg (show 0 ≤ x - 1 by linarith) (show 0 ≤ y - 1 by linarith)]
  have hp4 : (48 * 5 : ℝ) / (125 * (5 * x - 1) * (5 * y - 1)) <
      (162 * 10 : ℝ) / (125 * (10 * x - 3) * (10 * y - 3)) := by
    rw [div_lt_div_iff₀ (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith))
      (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith))]
    nlinarith [mul_nonneg (show 0 ≤ x - 1 by linarith) (show 0 ≤ y - 1 by linarith)]
  nlinarith

/-- Strict unit-step decrease of `weightedWeakArcExpectationFormula` for $a \ge 1$. -/
theorem weightedWeakArcExpectationFormula_add_one_lt {a : ℝ} (ha : 1 ≤ a) :
    weightedWeakArcExpectationFormula (a + 1) < weightedWeakArcExpectationFormula a :=
  strictAntiOn_weightedWeakArcExpectationFormula ha (by linarith : (1 : ℝ) ≤ a + 1) (by linarith)

/-- Asymptotic limit $\lim_{a \to \infty} \mathrm{weightedWeakArcExpectationFormula}(a) =
3428381 / 992250$. -/
theorem tendsto_weightedWeakArcExpectationFormula_atTop :
    Filter.Tendsto weightedWeakArcExpectationFormula Filter.atTop
      (nhds (3428381 / 992250 : ℝ)) := by
  let g : ℝ → ℝ := fun a ↦
    3428381 / 992250 + 6 / (125 * (10 * a - 1)) + 162 / (125 * (10 * a - 3)) -
      20 / (81 * (9 * a - 1)) + 80 / (81 * (9 * a - 2)) + 30 / (49 * (7 * a - 1)) -
      48 / (125 * (5 * a - 1))
  have hg_ev : g =ᶠ[Filter.atTop] weightedWeakArcExpectationFormula := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with a ha
    exact (weightedWeakArcExpectationFormula_eq_partialFractions ha).symm
  refine Filter.Tendsto.congr' hg_ev ?_
  rw [show (3428381 / 992250 : ℝ) = 3428381 / 992250 + 0 + 0 - 0 + 0 + 0 - 0 by ring]
  exact (((((tendsto_const_nhds.add
    (tendsto_const_div_mul_linear_atTop _ _ _ _ (by positivity) (by positivity))).add
    (tendsto_const_div_mul_linear_atTop _ _ _ _ (by positivity) (by positivity))).sub
    (tendsto_const_div_mul_linear_atTop _ _ _ _ (by positivity) (by positivity))).add
    (tendsto_const_div_mul_linear_atTop _ _ _ _ (by positivity) (by positivity))).add
    (tendsto_const_div_mul_linear_atTop _ _ _ _ (by positivity) (by positivity))).sub
    (tendsto_const_div_mul_linear_atTop _ _ _ _ (by positivity) (by positivity))

/-- Normalized asymptotic limit $\lim_{a \to \infty}
\mathrm{weightedWeakArcExpectationFormula}(a) / 4 = 3428381 / 3969000$. -/
theorem tendsto_weightedWeakArcExpectationFormula_div_four_atTop :
    Filter.Tendsto (fun a ↦ weightedWeakArcExpectationFormula a / 4) Filter.atTop
      (nhds (3428381 / 3969000 : ℝ)) := by
  rw [show (3428381 / 3969000 : ℝ) = (3428381 / 992250 : ℝ) / 4 by norm_num]
  exact tendsto_weightedWeakArcExpectationFormula_atTop.div_const 4

/-- At matching multiset size $10(q - 1)$ (i.e., $a = q - 1$), the weighted weak-arc expectation
formula is strictly smaller than the weighted full-tetrahedron expectation formula for all
$q \ge 2$. -/
theorem weightedWeakArcExpectationFormula_sub_one_lt_fullTetraExpectationFormula
    {q : ℝ} (hq : 2 ≤ q) :
    weightedWeakArcExpectationFormula (q - 1) < fullTetraExpectationFormula q := by
  suffices hpos : 0 < fullTetraExpectationFormula q - weightedWeakArcExpectationFormula (q - 1) by
    linarith
  rw [fullTetraExpectationFormula_def, weightedWeakArcExpectationFormula_def]
  let t : ℝ := q - 2
  have ht : 0 ≤ t := by dsimp only [t]; linarith
  have h1 : 0 < 3 * q - 4 := by linarith
  have h2 : 0 < 5 * q - 8 := by linarith
  have h3 : 0 < 5 * q - 6 := by linarith
  have h4 : 0 < 7 * q - 8 := by linarith
  have h5 : 0 < 9 * q - 10 := by linarith
  have h6 : 0 < 9 * q - 11 := by linarith
  have h7 : 0 < 10 * q - 13 := by linarith
  have h8 : 0 < 10 * q - 11 := by linarith
  have hid :
      (68567620 * q ^ 7 - 596753372 * q ^ 6 + 2220097355 * q ^ 5 - 4577254892 * q ^ 4 +
          5648896736 * q ^ 3 - 4173395576 * q ^ 2 + 1709219104 * q - 299377920) /
        (42 * (3 * q - 4) * (5 * q - 8) * (5 * q - 6) * (7 * q - 8) * (9 * q - 10) *
          (10 * q - 13) * (10 * q - 11)) -
      (13713524 * (q - 1) ^ 6 - 13855940 * (q - 1) ^ 5 + 5676627 * (q - 1) ^ 4 -
          1207089 * (q - 1) ^ 3 + 140575 * (q - 1) ^ 2 - 8515 * (q - 1) + 210) /
        (14 * (5 * (q - 1) - 1) * (7 * (q - 1) - 1) * (9 * (q - 1) - 1) *
          (9 * (q - 1) - 2) * (10 * (q - 1) - 1) * (10 * (q - 1) - 3)) =
      (3386880 + 28524720 * t + 102502400 * t ^ 2 + 203764260 * t ^ 3 +
          242049640 * t ^ 4 + 171843560 * t ^ 5 + 67523400 * t ^ 6 + 11329780 * t ^ 7) /
        (42 * (3 * q - 4) * (5 * q - 8) * (5 * q - 6) * (7 * q - 8) * (9 * q - 10) *
          (9 * q - 11) * (10 * q - 13) * (10 * q - 11)) := by
    refine div_sub_div_eq_div_of_ring (by positivity) ?_ (by positivity) (by dsimp only [t]; ring)
    rw [show 5 * (q - 1) - 1 = 5 * q - 6 by ring, show 7 * (q - 1) - 1 = 7 * q - 8 by ring,
      show 9 * (q - 1) - 1 = 9 * q - 10 by ring, show 9 * (q - 1) - 2 = 9 * q - 11 by ring,
      show 10 * (q - 1) - 1 = 10 * q - 11 by ring, show 10 * (q - 1) - 3 = 10 * q - 13 by ring]
    positivity
  rw [hid]; positivity

/-- Evaluating `weightedWeakArcExpectationFormula` at $a = q$ yields a strictly smaller value than
`fullTetraExpectationFormula q` for all $q \ge 2$. -/
theorem weightedWeakArcExpectationFormula_lt_fullTetraExpectationFormula {q : ℝ} (hq : 2 ≤ q) :
    weightedWeakArcExpectationFormula q < fullTetraExpectationFormula q :=
  (strictAntiOn_weightedWeakArcExpectationFormula (by linarith : (1 : ℝ) ≤ q - 1)
    (by linarith : (1 : ℝ) ≤ q) (by linarith)).trans
    (weightedWeakArcExpectationFormula_sub_one_lt_fullTetraExpectationFormula hq)

/-- Rational clearing identity reducing the subspace-inclusion-exclusion sum for the weighted full
tetrahedron over $\mathbb{F}_q$ ($q \ge 2$) to `fullTetraExpectationFormula q`. -/
theorem fullTetra_sum_eq_formula {q : ℕ} (hq : 2 ≤ q) :
    let n : ℕ := 10 * (q - 1)
    1 + ((9 * (q - 1) : ℕ) : ℝ) / ((n - 1).choose 1 : ℝ) +
      ((3 * (q - 1) * (12 * (q - 1) - 1) : ℕ) : ℝ) / ((n - 1).choose 2 : ℝ) +
      ((binomialRatioSum n (6 * (q - 1)) +
          3 * ((q : ℝ) - 1) * binomialRatioSum n (3 * (q - 1) + 1) +
          3 * ((q : ℝ) - 1) ^ 2 * binomialRatioSum n (q + 2) +
          ((q : ℝ) - 1) ^ 3 * binomialRatioSum n 6) -
        ((q : ℝ) - 1) *
          (3 * binomialRatioSum n (3 * (q - 1)) +
            (9 * ((q : ℝ) - 1) * binomialRatioSum n (q - 1 + 1) +
              3 * ((q : ℝ) ^ 2 + (q : ℝ) - 2 - 3 * ((q : ℝ) - 1)) *
                binomialRatioSum n (q - 1)) +
            4 * ((q : ℝ) - 1) ^ 2 * binomialRatioSum n 3) +
        ((q : ℝ) - 1) ^ 2 * ((q : ℝ) + 1) * (3 * binomialRatioSum n (q - 1))) =
      fullTetraExpectationFormula (q : ℝ) := by
  intro n
  have hn4 : 4 ≤ n := by dsimp only [n]; omega
  rw [Nat.choose_one_right, nat_choose_two_cast (n - 1),
    binomialRatioSum_eq_of_le hn4 (by dsimp only [n]; omega : 6 * (q - 1) ≤ n - 1),
    binomialRatioSum_eq_of_le hn4 (by dsimp only [n]; omega : 3 * (q - 1) + 1 ≤ n - 1),
    binomialRatioSum_eq_of_le hn4 (by dsimp only [n]; omega : 3 * (q - 1) ≤ n - 1),
    binomialRatioSum_eq_of_le hn4 (by dsimp only [n]; omega : q + 2 ≤ n - 1),
    binomialRatioSum_eq_of_le hn4 (by dsimp only [n]; omega : 6 ≤ n - 1),
    binomialRatioSum_eq_of_le hn4 (by dsimp only [n]; omega : q - 1 + 1 ≤ n - 1),
    binomialRatioSum_eq_of_le hn4 (by dsimp only [n]; omega : q - 1 ≤ n - 1),
    binomialRatioSum_eq_of_le hn4 (by dsimp only [n]; omega : 3 ≤ n - 1),
    fullTetraExpectationFormula_def]
  have hqm1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ q)]; simp
  have hn_cast : (n : ℝ) = 10 * ((q : ℝ) - 1) := by dsimp only [n]; rw [Nat.cast_mul, hqm1]; simp
  have hn1_cast : ((n - 1 : ℕ) : ℝ) = 10 * (q : ℝ) - 11 := by
    rw [Nat.cast_sub (by dsimp only [n]; omega : 1 ≤ n), hn_cast]; ring
  have h12q : ((12 * (q - 1) - 1 : ℕ) : ℝ) = 12 * (q : ℝ) - 13 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 12 * (q - 1)), Nat.cast_mul, hqm1]; push_cast; ring
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, hqm1, hn_cast, hn1_cast,
    h12q]
  have hqr : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
  let f1 := 3 * (q : ℝ) - 4; let f2 := 5 * (q : ℝ) - 8; let f3 := 5 * (q : ℝ) - 6
  let f4 := 7 * (q : ℝ) - 8; let f5 := 9 * (q : ℝ) - 10; let f6 := 10 * (q : ℝ) - 13
  let f7 := 10 * (q : ℝ) - 11
  have hp1 : 0 < f1 := by dsimp [f1]; linarith
  have hp2 : 0 < f2 := by dsimp [f2]; linarith
  have hp3 : 0 < f3 := by dsimp [f3]; linarith
  have hp4 : 0 < f4 := by dsimp [f4]; linarith
  have hp5 : 0 < f5 := by dsimp [f5]; linarith
  have hp6 : 0 < f6 := by dsimp [f6]; linarith
  have hp7 : 0 < f7 := by dsimp [f7]; linarith
  let D : ℝ := 42 * f1 * f2 * f3 * f4 * f5 * f6 * f7
  have hD : 0 < D := by dsimp only [D]; positivity
  have ht6 : 6 * ((q : ℝ) - 1) * (6 * ((q : ℝ) - 1) - 1) * (6 * ((q : ℝ) - 1) - 2) /
      ((10 * ((q : ℝ) - 1) - 1) * (10 * ((q : ℝ) - 1) - 2) *
        (10 * ((q : ℝ) - 1) - 6 * ((q : ℝ) - 1))) =
      (6 * (6 * ((q : ℝ) - 1) - 1) * (6 * ((q : ℝ) - 1) - 2) *
        ((21 / 4) * f1 * f2 * f4 * f5 * f6)) / D := by
    rw [div_eq_div_iff (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)).ne' hD.ne']
    dsimp only [D, f1, f2, f3, f4, f5, f6, f7]; ring
  have ht3 : 3 * ((q : ℝ) - 1) * (3 * ((q : ℝ) - 1) - 1) * (3 * ((q : ℝ) - 1) - 2) /
      ((10 * ((q : ℝ) - 1) - 1) * (10 * ((q : ℝ) - 1) - 2) *
        (10 * ((q : ℝ) - 1) - 3 * ((q : ℝ) - 1))) =
      (9 * (3 * ((q : ℝ) - 1) - 1) * (3 * ((q : ℝ) - 1) - 2) * (f1 * f2 * f4 * f5 * f6)) / D := by
    rw [div_eq_div_iff (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)).ne' hD.ne']
    dsimp only [D, f1, f2, f3, f4, f5, f6, f7]; ring
  have ht1 : ((q : ℝ) - 1) * ((q : ℝ) - 1 - 1) * ((q : ℝ) - 1 - 2) /
      ((10 * ((q : ℝ) - 1) - 1) * (10 * ((q : ℝ) - 1) - 2) *
        (10 * ((q : ℝ) - 1) - ((q : ℝ) - 1))) =
      (((q : ℝ) - 1 - 1) * ((q : ℝ) - 1 - 2) * ((7 / 3) * f1 * f2 * f4 * f5 * f6)) / D := by
    rw [div_eq_div_iff (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)).ne' hD.ne']
    dsimp only [D, f1, f2, f3, f4, f5, f6, f7]; ring
  rw [ht6, ht3, ht1,
    div_eq_mul_div_of_eq (b := 10 * (q : ℝ) - 11) (d := D)
      (r := 42 * f1 * f2 * f3 * f4 * f5 * f6) hp7 hD
      (by dsimp [D, f1, f2, f3, f4, f5, f6, f7]; ring),
    div_eq_mul_div_of_eq (b := (10 * (q : ℝ) - 11) * (10 * (q : ℝ) - 11 - 1) / 2) (d := D)
      (r := 42 * f1 * f2 * f4 * f5 * f6) (div_pos (mul_pos hp7 (by linarith)) (by norm_num)) hD
      (by dsimp [D, f1, f2, f3, f4, f5, f6, f7]; ring),
    div_eq_mul_div_of_eq (b := (10 * ((q : ℝ) - 1) - 1) * (10 * ((q : ℝ) - 1) - 2) *
        (10 * ((q : ℝ) - 1) - (3 * ((q : ℝ) - 1) + 1))) (d := D)
      (r := 21 * f1 * f2 * f5 * f6) (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
      hD (by dsimp [D, f1, f2, f3, f4, f5, f6, f7]; ring),
    div_eq_mul_div_of_eq (b := (10 * ((q : ℝ) - 1) - 1) * (10 * ((q : ℝ) - 1) - 2) *
        (10 * ((q : ℝ) - 1) - ((q : ℝ) + 2))) (d := D)
      (r := 7 * f2 * f4 * f5 * f6) (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
      hD (by dsimp [D, f1, f2, f3, f4, f5, f6, f7]; ring),
    div_eq_mul_div_of_eq
      (b := (10 * ((q : ℝ) - 1) - 1) * (10 * ((q : ℝ) - 1) - 2) * (10 * ((q : ℝ) - 1) - 6))
      (d := D) (r := (21 / 2) * f1 * f4 * f5 * f6)
      (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) hD
      (by dsimp [D, f1, f2, f3, f4, f5, f6, f7]; ring),
    div_eq_mul_div_of_eq (b := (10 * ((q : ℝ) - 1) - 1) * (10 * ((q : ℝ) - 1) - 2) *
        (10 * ((q : ℝ) - 1) - ((q : ℝ) - 1 + 1))) (d := D)
      (r := 21 * f1 * f2 * f4 * f6) (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
      hD (by dsimp [D, f1, f2, f3, f4, f5, f6, f7]; ring),
    div_eq_mul_div_of_eq
      (b := (10 * ((q : ℝ) - 1) - 1) * (10 * ((q : ℝ) - 1) - 2) * (10 * ((q : ℝ) - 1) - 3))
      (d := D) (r := 21 * f1 * f2 * f4 * f5)
      (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) hD
      (by dsimp [D, f1, f2, f3, f4, f5, f6, f7]; ring)]
  nth_rw 1 [show (1 : ℝ) = D / D from (div_self hD.ne').symm]
  dsimp only [D, f1, f2, f3, f4, f5, f6, f7]; ring

/-- Rational clearing identity reducing the subspace-inclusion-exclusion sum for a weighted
balanced quasi-arc of parameter $a \ge 1$ over $\mathbb{F}_q$ to
`weightedWeakArcExpectationFormula a` (canceling $q$ identically). -/
theorem weakArc_sum_eq_formula {a : ℕ} (ha : 1 ≤ a) (q : ℝ) :
    let n : ℕ := 10 * a
    1 + ((9 * a : ℕ) : ℝ) / ((n - 1).choose 1 : ℝ) +
      ((3 * a * (12 * a - 1) : ℕ) : ℝ) / ((n - 1).choose 2 : ℝ) +
      ((binomialRatioSum n (6 * a) +
          (3 * (a : ℝ) * binomialRatioSum n (3 * a + 1) +
            3 * (q - 1 - (a : ℝ)) * binomialRatioSum n (3 * a)) +
          (9 * (a : ℝ) ^ 2 * binomialRatioSum n (a + 2) +
            (9 * (a : ℝ) * (q - 1) - 18 * (a : ℝ) ^ 2) * binomialRatioSum n (a + 1) +
            (3 * (q - 1) ^ 2 - 9 * (a : ℝ) * (q - 1) + 9 * (a : ℝ) ^ 2) *
              binomialRatioSum n a) +
          16 * (a : ℝ) ^ 3 * binomialRatioSum n 3) -
        (q - 1) *
          (3 * binomialRatioSum n (3 * a) +
            (9 * (a : ℝ) * binomialRatioSum n (a + 1) +
              3 * (q ^ 2 + q - 2 - 3 * (a : ℝ)) * binomialRatioSum n a) + 0) +
        (q - 1) ^ 2 * (q + 1) * (3 * binomialRatioSum n a)) =
      weightedWeakArcExpectationFormula (a : ℝ) := by
  intro n
  have hn4 : 4 ≤ n := by dsimp only [n]; omega
  have hcancel_q :
      1 + ((9 * a : ℕ) : ℝ) / ((n - 1).choose 1 : ℝ) +
        ((3 * a * (12 * a - 1) : ℕ) : ℝ) / ((n - 1).choose 2 : ℝ) +
        ((binomialRatioSum n (6 * a) +
            (3 * (a : ℝ) * binomialRatioSum n (3 * a + 1) +
              3 * (q - 1 - (a : ℝ)) * binomialRatioSum n (3 * a)) +
            (9 * (a : ℝ) ^ 2 * binomialRatioSum n (a + 2) +
              (9 * (a : ℝ) * (q - 1) - 18 * (a : ℝ) ^ 2) * binomialRatioSum n (a + 1) +
              (3 * (q - 1) ^ 2 - 9 * (a : ℝ) * (q - 1) + 9 * (a : ℝ) ^ 2) *
                binomialRatioSum n a) +
            16 * (a : ℝ) ^ 3 * binomialRatioSum n 3) -
          (q - 1) *
            (3 * binomialRatioSum n (3 * a) +
              (9 * (a : ℝ) * binomialRatioSum n (a + 1) +
                3 * (q ^ 2 + q - 2 - 3 * (a : ℝ)) * binomialRatioSum n a) + 0) +
          (q - 1) ^ 2 * (q + 1) * (3 * binomialRatioSum n a)) =
      1 + ((9 * a : ℕ) : ℝ) / ((n - 1).choose 1 : ℝ) +
        ((3 * a * (12 * a - 1) : ℕ) : ℝ) / ((n - 1).choose 2 : ℝ) +
        binomialRatioSum n (6 * a) + 3 * (a : ℝ) * binomialRatioSum n (3 * a + 1) +
        9 * (a : ℝ) ^ 2 * binomialRatioSum n (a + 2) +
        16 * (a : ℝ) ^ 3 * binomialRatioSum n 3 -
        3 * (a : ℝ) * binomialRatioSum n (3 * a) -
        18 * (a : ℝ) ^ 2 * binomialRatioSum n (a + 1) +
        9 * (a : ℝ) ^ 2 * binomialRatioSum n a := by ring
  rw [hcancel_q, Nat.choose_one_right, nat_choose_two_cast (n - 1),
    binomialRatioSum_eq_of_le hn4 (by dsimp only [n]; omega : 6 * a ≤ n - 1),
    binomialRatioSum_eq_of_le hn4 (by dsimp only [n]; omega : 3 * a + 1 ≤ n - 1),
    binomialRatioSum_eq_of_le hn4 (by dsimp only [n]; omega : a + 2 ≤ n - 1),
    binomialRatioSum_eq_of_le hn4 (by dsimp only [n]; omega : 3 ≤ n - 1),
    binomialRatioSum_eq_of_le hn4 (by dsimp only [n]; omega : 3 * a ≤ n - 1),
    binomialRatioSum_eq_of_le hn4 (by dsimp only [n]; omega : a + 1 ≤ n - 1),
    binomialRatioSum_eq_of_le hn4 (by dsimp only [n]; omega : a ≤ n - 1),
    weightedWeakArcExpectationFormula_def]
  have hn_cast : (n : ℝ) = 10 * (a : ℝ) := by dsimp only [n]; push_cast; rfl
  have hn1_cast : ((n - 1 : ℕ) : ℝ) = 10 * (a : ℝ) - 1 := by
    rw [Nat.cast_sub (by dsimp only [n]; omega : 1 ≤ n), hn_cast]; push_cast; rfl
  have h12a : ((12 * a - 1 : ℕ) : ℝ) = 12 * (a : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 12 * a)]; push_cast; rfl
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, hn_cast, hn1_cast, h12a]
  have har : (1 : ℝ) ≤ (a : ℝ) := Nat.one_le_cast.mpr ha
  let f1 := 5 * (a : ℝ) - 1; let f2 := 7 * (a : ℝ) - 1; let f3 := 9 * (a : ℝ) - 1
  let f4 := 9 * (a : ℝ) - 2; let f5 := 10 * (a : ℝ) - 1; let f6 := 10 * (a : ℝ) - 3
  have hp1 : 0 < f1 := by dsimp [f1]; linarith
  have hp2 : 0 < f2 := by dsimp [f2]; linarith
  have hp3 : 0 < f3 := by dsimp [f3]; linarith
  have hp4 : 0 < f4 := by dsimp [f4]; linarith
  have hp5 : 0 < f5 := by dsimp [f5]; linarith
  have hp6 : 0 < f6 := by dsimp [f6]; linarith
  let D : ℝ := 14 * f1 * f2 * f3 * f4 * f5 * f6
  have hD : 0 < D := by dsimp only [D]; positivity
  have wt6 : 6 * (a : ℝ) * (6 * (a : ℝ) - 1) * (6 * (a : ℝ) - 2) /
      ((10 * (a : ℝ) - 1) * (10 * (a : ℝ) - 2) * (10 * (a : ℝ) - 6 * (a : ℝ))) =
      (6 * (6 * (a : ℝ) - 1) * (6 * (a : ℝ) - 2) * ((7 / 4) * f2 * f3 * f4 * f6)) / D := by
    rw [div_eq_div_iff (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)).ne' hD.ne']
    dsimp only [D, f1, f2, f3, f4, f5, f6]; ring
  have wt3 : 3 * (a : ℝ) * (3 * (a : ℝ) - 1) * (3 * (a : ℝ) - 2) /
      ((10 * (a : ℝ) - 1) * (10 * (a : ℝ) - 2) * (10 * (a : ℝ) - 3 * (a : ℝ))) =
      (3 * (3 * (a : ℝ) - 1) * (3 * (a : ℝ) - 2) * (f2 * f3 * f4 * f6)) / D := by
    rw [div_eq_div_iff (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)).ne' hD.ne']
    dsimp only [D, f1, f2, f3, f4, f5, f6]; ring
  have wt1 : (a : ℝ) * ((a : ℝ) - 1) * ((a : ℝ) - 2) /
      ((10 * (a : ℝ) - 1) * (10 * (a : ℝ) - 2) * (10 * (a : ℝ) - (a : ℝ))) =
      (((a : ℝ) - 1) * ((a : ℝ) - 2) * ((7 / 9) * f2 * f3 * f4 * f6)) / D := by
    rw [div_eq_div_iff (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)).ne' hD.ne']
    dsimp only [D, f1, f2, f3, f4, f5, f6]; ring
  rw [wt6, wt3, wt1,
    div_eq_mul_div_of_eq (b := 10 * (a : ℝ) - 1) (d := D)
      (r := 14 * f1 * f2 * f3 * f4 * f6) hp5 hD (by dsimp [D, f1, f2, f3, f4, f5, f6]; ring),
    div_eq_mul_div_of_eq (b := (10 * (a : ℝ) - 1) * (10 * (a : ℝ) - 1 - 1) / 2) (d := D)
      (r := 14 * f2 * f3 * f4 * f6) (div_pos (mul_pos hp5 (by linarith)) (by norm_num)) hD
      (by dsimp [D, f1, f2, f3, f4, f5, f6]; ring),
    div_eq_mul_div_of_eq
      (b := (10 * (a : ℝ) - 1) * (10 * (a : ℝ) - 2) * (10 * (a : ℝ) - (3 * (a : ℝ) + 1))) (d := D)
      (r := 7 * f3 * f4 * f6) (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) hD
      (by dsimp [D, f1, f2, f3, f4, f5, f6]; ring),
    div_eq_mul_div_of_eq
      (b := (10 * (a : ℝ) - 1) * (10 * (a : ℝ) - 2) * (10 * (a : ℝ) - ((a : ℝ) + 2))) (d := D)
      (r := 7 * f2 * f3 * f6) (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) hD
      (by dsimp [D, f1, f2, f3, f4, f5, f6]; ring),
    div_eq_mul_div_of_eq
      (b := (10 * (a : ℝ) - 1) * (10 * (a : ℝ) - 2) * (10 * (a : ℝ) - 3)) (d := D)
      (r := 7 * f2 * f3 * f4) (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) hD
      (by dsimp [D, f1, f2, f3, f4, f5, f6]; ring),
    div_eq_mul_div_of_eq
      (b := (10 * (a : ℝ) - 1) * (10 * (a : ℝ) - 2) * (10 * (a : ℝ) - ((a : ℝ) + 1))) (d := D)
      (r := 7 * f2 * f4 * f6) (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) hD
      (by dsimp [D, f1, f2, f3, f4, f5, f6]; ring)]
  nth_rw 1 [show (1 : ℝ) = D / D from (div_self hD.ne').symm]
  dsimp only [D, f1, f2, f3, f4, f5, f6]; ring

end ExpectationFormulas

/-! ### 2. Weighted Tetrahedral Multisets, Multiplicities, Cardinality, and Symmetry -/

section WeightedMultisets

/-- The weighted full-tetrahedron multiset in $\mathrm{PG}(3, F)$ over a finite field $F$ of order
$q$, assigning multiplicity $q - 1$ to each of the four fundamental points ($\Omega_1$) and
multiplicity $1$ to each of the $6(q - 1)$ open-edge points ($\Omega_2$). -/
noncomputable def weightedFullTetraMultiset (F : Type*) [Field F] [Fintype F] :
    Multiset (PG 3 F) :=
  (Fintype.card F - 1) • (supportStratum 3 F 1).val + (supportStratum 3 F 2).val

/-- Explicit unfolding of `weightedFullTetraMultiset`. -/
theorem weightedFullTetraMultiset_def (F : Type*) [Field F] [Fintype F] :
    weightedFullTetraMultiset F =
      (Fintype.card F - 1) • (supportStratum 3 F 1).val + (supportStratum 3 F 2).val := by
  rfl

/-- Given $a \in \mathbb{N}$ and $S \subseteq \mathrm{PG}(3, F)$ over a finite field $F$, the
multiset assigning multiplicity $a$ to each of the four standard fundamental points and
multiplicity $1$ to each non-fundamental point of $S$. -/
noncomputable def weightedQuasiArcMultiset {F : Type*} [Field F] [Fintype F]
    (a : ℕ) (S : Set (PG 3 F)) : Multiset (PG 3 F) :=
  a • (supportStratum 3 F 1).val +
    (Set.toFinite (S \ Set.range (fundamentalPoint 3 F))).toFinset.val

/-- Explicit unfolding of `weightedQuasiArcMultiset`. -/
theorem weightedQuasiArcMultiset_def {F : Type*} [Field F] [Fintype F]
    (a : ℕ) (S : Set (PG 3 F)) :
    weightedQuasiArcMultiset a S =
      a • (supportStratum 3 F 1).val +
        (Set.toFinite (S \ Set.range (fundamentalPoint 3 F))).toFinset.val := by
  rfl

/-- Every point on the join line $P_{i_1} P_{i_2}$ has coordinate support contained in
$\{i_1, i_2\}$. -/
theorem pointSupport_subset_of_mem_joinLine {F : Type*} [Field F] {i₁ i₂ : Fin 4}
    {u : PG 3 F}
    (hu : u ∈ Projectivization.joinLine (fundamentalPoint 3 F i₁) (fundamentalPoint 3 F i₂)) :
    pointSupport u ⊆ {i₁, i₂} := by
  intro k hk
  by_contra hknot
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hknot
  have hu_mem : u ∈ coordHyperplane (Pi.single k (1 : F)) := by
    have hle : Projectivization.joinLine (fundamentalPoint 3 F i₁) (fundamentalPoint 3 F i₂) ≤
        coordHyperplane (Pi.single k (1 : F)) := by
      rw [Projectivization.joinLine_le_iff, fundamentalPoint_mem_coordHyperplane_iff,
        fundamentalPoint_mem_coordHyperplane_iff]
      exact ⟨Pi.single_eq_of_ne (Ne.symm hknot.1) _, Pi.single_eq_of_ne (Ne.symm hknot.2) _⟩
    exact hle hu
  rw [mem_coordHyperplane_iff] at hu_mem
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.single_apply, one_mul, ite_mul,
    zero_mul] at hu_mem
  exact (mem_pointSupport_iff.mp hk) hu_mem

/-- For distinct vertices $i \ne j$, a point $Q \in \mathrm{PG}(3, F)$ lies in the open edge
`edgeInterior (fundamentalPoint 3 F) i j` iff its coordinate support equals $\{i, j\}$. -/
theorem mem_edgeInterior_fundamentalPoint_iff_pointSupport {F : Type*} [Field F]
    {i j : Fin 4} (hij : i ≠ j) {Q : PG 3 F} :
    Q ∈ edgeInterior (fundamentalPoint 3 F) i j ↔ pointSupport Q = {i, j} := by
  refine ⟨fun hQ ↦ ?_, fun hsupp ↦ ?_⟩
  · have hsz : (pointSupport Q).card = 2 :=
      supportSize_def Q ▸ supportSize_eq_two_iff.mpr ⟨i, j, hij, hQ⟩
    exact Finset.eq_of_subset_of_card_le (pointSupport_subset_of_mem_joinLine
      (mem_edgeInterior_iff.mp hQ).1) (by rw [hsz, Finset.card_pair hij])
  · have hsz : supportSize Q = 2 := by rw [supportSize_def, hsupp, Finset.card_pair hij]
    obtain ⟨u, v, huv, hQuv⟩ := supportSize_eq_two_iff.mp hsz
    have huv_eq : ({u, v} : Finset (Fin 4)) = {i, j} := by
      have hu_sz : (pointSupport Q).card = 2 := (supportSize_def Q).symm.trans hsz
      exact (Finset.eq_of_subset_of_card_le (pointSupport_subset_of_mem_joinLine
        (mem_edgeInterior_iff.mp hQuv).1) (by rw [hu_sz, Finset.card_pair huv])).symm.trans hsupp
    have hu_mem : u ∈ ({i, j} : Finset (Fin 4)) := huv_eq ▸ Finset.mem_insert_self u {v}
    have hv_mem : v ∈ ({i, j} : Finset (Fin 4)) :=
      huv_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
    rcases Finset.mem_insert.mp hu_mem with rfl | hu'
    · rcases Finset.mem_insert.mp hv_mem with rfl | hv'
      · exact (huv rfl).elim
      · exact Finset.mem_singleton.mp hv' ▸ hQuv
    · have hui := Finset.mem_singleton.mp hu'; subst hui
      rcases Finset.mem_insert.mp hv_mem with rfl | hv'
      · rwa [edgeInterior_comm] at hQuv
      · exact (huv (Finset.mem_singleton.mp hv').symm).elim

/-- A point $Q \in \mathrm{PG}(3, F)$ lies on the union of the six edges of the standard
tetrahedron if and only if `supportSize Q ≤ 2`. -/
theorem mem_simplexEdges_fundamentalPoint_iff {F : Type*} [Field F] {Q : PG 3 F} :
    Q ∈ simplexEdges (fundamentalPoint 3 F) ↔ supportSize Q ≤ 2 := by
  refine ⟨fun hE ↦ ?_, fun hle ↦ ?_⟩
  · obtain ⟨i, j, _, hQ⟩ := mem_simplexEdges_iff.mp hE
    rw [supportSize_def]
    exact (Finset.card_le_card (pointSupport_subset_of_mem_joinLine hQ)).trans
      (Finset.card_insert_le i {j})
  · have h1 := one_le_supportSize Q
    interval_cases hsz : supportSize Q
    · obtain ⟨i, rfl⟩ := supportSize_eq_one_iff.mp hsz
      exact mem_simplexEdges_iff.mpr ⟨i, i + 1, by fin_cases i <;> decide,
        Projectivization.mem_joinLine_left _ _⟩
    · obtain ⟨i, j, hij, hQ⟩ := supportSize_eq_two_iff.mp hsz
      exact mem_simplexEdges_iff.mpr ⟨i, j, hij, (mem_edgeInterior_iff.mp hQ).1⟩

private lemma mem_supportStratum_three_one_iff {F : Type*} [Field F] [Fintype F] {Q : PG 3 F} :
    Q ∈ supportStratum 3 F 1 ↔ Q ∈ Set.range (fundamentalPoint 3 F) := by
  rw [mem_supportStratum_iff, supportSize_eq_one_iff]

/-- `supportStratum 3 F 1` equals the `Finset.map` image of `fundamentalPoint 3 F`. -/
theorem supportStratum_three_one_eq_map (F : Type*) [Field F] [Fintype F] :
    supportStratum 3 F 1 =
      Finset.univ.map ⟨fundamentalPoint 3 F, injective_fundamentalPoint 3 F⟩ := by
  ext Q; rw [mem_supportStratum_three_one_iff, Finset.mem_map]; simp

/-- Membership in `supportStratum 3 F 2` is equivalent to lying on an open edge of the standard
tetrahedron. -/
theorem mem_supportStratum_three_two_iff {F : Type*} [Field F] [Fintype F] {Q : PG 3 F} :
    Q ∈ supportStratum 3 F 2 ↔
      Q ∈ simplexEdges (fundamentalPoint 3 F) \ Set.range (fundamentalPoint 3 F) := by
  rw [mem_supportStratum_iff, Set.mem_sdiff, mem_simplexEdges_fundamentalPoint_iff,
    ← supportSize_eq_one_iff]
  have := one_le_supportSize Q; omega

/-- `weightedFullTetraMultiset F` coincides with `weightedQuasiArcMultiset (q - 1)` applied to the
full edge set `simplexEdges (fundamentalPoint 3 F)`. -/
theorem weightedFullTetraMultiset_eq_weightedQuasiArcMultiset
    (F : Type*) [Field F] [Fintype F] :
    weightedFullTetraMultiset F =
      weightedQuasiArcMultiset (Fintype.card F - 1) (simplexEdges (fundamentalPoint 3 F)) := by
  rw [weightedFullTetraMultiset_def, weightedQuasiArcMultiset_def]
  congr 2; ext Q; rw [mem_supportStratum_three_two_iff, Set.Finite.mem_toFinset]

private lemma count_finset_val {α : Type*} [DecidableEq α] (s : Finset α) (x : α) :
    s.val.count x = if x ∈ s then 1 else 0 := by
  split_ifs with hx
  · exact Multiset.count_eq_one_of_mem s.nodup hx
  · exact Multiset.count_eq_zero.mpr (by simpa using hx)

/-- In `weightedQuasiArcMultiset a S`, every fundamental point $P_i$ has multiplicity $a$. -/
@[simp]
theorem count_weightedQuasiArcMultiset_fundamentalPoint {F : Type*} [Field F] [Fintype F]
    [DecidableEq (PG 3 F)] (a : ℕ) (S : Set (PG 3 F)) (i : Fin 4) :
    (weightedQuasiArcMultiset a S).count (fundamentalPoint 3 F i) = a := by
  rw [weightedQuasiArcMultiset_def, Multiset.count_add, Multiset.count_nsmul, count_finset_val,
    count_finset_val]
  have h1 : fundamentalPoint 3 F i ∈ supportStratum 3 F 1 :=
    mem_supportStratum_three_one_iff.mpr ⟨i, rfl⟩
  have h2 : fundamentalPoint 3 F i ∉
      (Set.toFinite (S \ Set.range (fundamentalPoint 3 F))).toFinset := by simp
  simp [h1, h2]

/-- In `weightedQuasiArcMultiset a S`, every non-fundamental point of $S$ has multiplicity $1$. -/
theorem count_weightedQuasiArcMultiset_of_mem_sdiff {F : Type*} [Field F] [Fintype F]
    [DecidableEq (PG 3 F)] (a : ℕ) {S : Set (PG 3 F)} {Q : PG 3 F}
    (hQ : Q ∈ S \ Set.range (fundamentalPoint 3 F)) :
    (weightedQuasiArcMultiset a S).count Q = 1 := by
  rw [weightedQuasiArcMultiset_def, Multiset.count_add, Multiset.count_nsmul, count_finset_val,
    count_finset_val]
  have h1 : Q ∉ supportStratum 3 F 1 := fun h ↦ hQ.2 (mem_supportStratum_three_one_iff.mp h)
  have h2 : Q ∈ (Set.toFinite (S \ Set.range (fundamentalPoint 3 F))).toFinset :=
    (Set.Finite.mem_toFinset _).mpr hQ
  simp [h1, h2]

/-- Outside $S \cup \mathrm{range}(P)$, `weightedQuasiArcMultiset a S` has multiplicity $0$. -/
theorem count_weightedQuasiArcMultiset_of_notMem {F : Type*} [Field F] [Fintype F]
    [DecidableEq (PG 3 F)] (a : ℕ) {S : Set (PG 3 F)} {Q : PG 3 F}
    (hQ : Q ∉ S ∪ Set.range (fundamentalPoint 3 F)) :
    (weightedQuasiArcMultiset a S).count Q = 0 := by
  rw [weightedQuasiArcMultiset_def, Multiset.count_add, Multiset.count_nsmul, count_finset_val,
    count_finset_val]
  have h1 : Q ∉ supportStratum 3 F 1 :=
    fun h ↦ hQ (Or.inr (mem_supportStratum_three_one_iff.mp h))
  have h2 : Q ∉ (Set.toFinite (S \ Set.range (fundamentalPoint 3 F))).toFinset := by
    rw [Set.Finite.mem_toFinset]; exact fun h ↦ hQ (Or.inl h.1)
  simp [h1, h2]

/-- Total cardinality of `weightedFullTetraMultiset F`:
$|\mathscr{G}| = 4(q - 1) + 6(q - 1) = 10(q - 1)$. -/
@[simp]
theorem card_weightedFullTetraMultiset (F : Type*) [Field F] [Fintype F] :
    (weightedFullTetraMultiset F).card = 10 * (Fintype.card F - 1) := by
  rw [weightedFullTetraMultiset_def, Multiset.card_add, Multiset.card_nsmul, Finset.card_val,
    Finset.card_val, card_supportStratum_three_one, card_supportStratum_three_two]
  ring

/-- In `weightedFullTetraMultiset F`, each fundamental point $P_i$ has multiplicity $q - 1$. -/
@[simp]
theorem count_weightedFullTetraMultiset_fundamentalPoint (F : Type*) [Field F] [Fintype F]
    [DecidableEq (PG 3 F)] (i : Fin 4) :
    (weightedFullTetraMultiset F).count (fundamentalPoint 3 F i) = Fintype.card F - 1 := by
  rw [weightedFullTetraMultiset_eq_weightedQuasiArcMultiset,
    count_weightedQuasiArcMultiset_fundamentalPoint]

/-- In `weightedFullTetraMultiset F`, every edge-interior point ($j(Q) = 2$) has multiplicity
$1$. -/
theorem count_weightedFullTetraMultiset_of_supportSize_eq_two {F : Type*} [Field F] [Fintype F]
    [DecidableEq (PG 3 F)] {Q : PG 3 F} (hQ : supportSize Q = 2) :
    (weightedFullTetraMultiset F).count Q = 1 := by
  rw [weightedFullTetraMultiset_eq_weightedQuasiArcMultiset]
  exact count_weightedQuasiArcMultiset_of_mem_sdiff _
    (mem_supportStratum_three_two_iff.mp (mem_supportStratum_iff.mpr hQ))

/-- In `weightedFullTetraMultiset F`, every point of support size $\ge 3$ has multiplicity $0$. -/
theorem count_weightedFullTetraMultiset_of_three_le_supportSize {F : Type*} [Field F] [Fintype F]
    [DecidableEq (PG 3 F)] {Q : PG 3 F} (hQ : 3 ≤ supportSize Q) :
    (weightedFullTetraMultiset F).count Q = 0 := by
  rw [weightedFullTetraMultiset_eq_weightedQuasiArcMultiset]
  refine count_weightedQuasiArcMultiset_of_notMem _ ?_
  rintro (hE | hP)
  · have := mem_simplexEdges_fundamentalPoint_iff.mp hE; omega
  · have := supportSize_eq_one_iff.mpr hP; omega

/-- Common edge-balance predicate satisfied both by `simplexEdges (fundamentalPoint 3 F)` (with
$a = q - 1$) and by every balanced quasi-arc of parameter $a$. -/
def IsBalancedTetraEdgeSet {F : Type*} [Field F] (a : ℕ) (S : Set (PG 3 F)) : Prop :=
  (∀ i, fundamentalPoint 3 F i ∈ S) ∧ S ⊆ simplexEdges (fundamentalPoint 3 F) ∧
    ∀ i j, i ≠ j →
      (S ∩ edgeInterior (fundamentalPoint 3 F) i j).Finite ∧
        Set.ncard (S ∩ edgeInterior (fundamentalPoint 3 F) i j) = a

/-- Explicit unfolding of `IsBalancedTetraEdgeSet`. -/
theorem isBalancedTetraEdgeSet_def {F : Type*} [Field F] (a : ℕ) (S : Set (PG 3 F)) :
    IsBalancedTetraEdgeSet a S =
      ((∀ i, fundamentalPoint 3 F i ∈ S) ∧ S ⊆ simplexEdges (fundamentalPoint 3 F) ∧
        ∀ i j, i ≠ j →
          (S ∩ edgeInterior (fundamentalPoint 3 F) i j).Finite ∧
            Set.ncard (S ∩ edgeInterior (fundamentalPoint 3 F) i j) = a) := by
  rfl

/-- Equivalence characterization of `IsBalancedTetraEdgeSet`. -/
theorem isBalancedTetraEdgeSet_iff {F : Type*} [Field F] {a : ℕ} {S : Set (PG 3 F)} :
    IsBalancedTetraEdgeSet a S ↔
      (∀ i, fundamentalPoint 3 F i ∈ S) ∧ S ⊆ simplexEdges (fundamentalPoint 3 F) ∧
        ∀ i j, i ≠ j →
          (S ∩ edgeInterior (fundamentalPoint 3 F) i j).Finite ∧
            Set.ncard (S ∩ edgeInterior (fundamentalPoint 3 F) i j) = a := by
  rfl

/-- Every balanced quasi-arc of parameter $a$ satisfies `IsBalancedTetraEdgeSet a S`. -/
theorem IsBalancedQuasiArc.isBalancedTetraEdgeSet {F : Type*} [Field F] {a : ℕ}
    {S : Set (PG 3 F)} (hB : IsBalancedQuasiArc (fundamentalPoint 3 F) a S) :
    IsBalancedTetraEdgeSet a S := by
  rcases isBalancedQuasiArc_iff.mp hB with ⟨_, hP, hE, hbal⟩
  exact isBalancedTetraEdgeSet_iff.mpr ⟨hP, hE, hbal⟩

/-- The full tetrahedral edge set `simplexEdges (fundamentalPoint 3 F)` satisfies
`IsBalancedTetraEdgeSet (q - 1)`. -/
theorem isBalancedTetraEdgeSet_simplexEdges (F : Type*) [Field F] [Fintype F] :
    IsBalancedTetraEdgeSet (Fintype.card F - 1) (simplexEdges (fundamentalPoint 3 F)) := by
  refine isBalancedTetraEdgeSet_iff.mpr ⟨fun i ↦ mem_simplexEdges_fundamentalPoint_iff.mpr
    (by rw [supportSize_fundamentalPoint]; decide), Set.Subset.rfl, fun i j hij ↦ ?_⟩
  rw [Set.inter_eq_self_of_subset_right fun x hx ↦ mem_simplexEdges_iff.mpr
    ⟨i, j, hij, (mem_edgeInterior_iff.mp hx).1⟩]
  exact ⟨Set.toFinite _, ncard_edgeInterior (independent_fundamentalPoint 3 F) hij⟩

private lemma card_sdiff_range_of_balanced {F : Type*} [Field F] [Finite F] {a : ℕ}
    {S : Set (PG 3 F)} (hB : IsBalancedTetraEdgeSet a S) :
    (Set.toFinite (S \ Set.range (fundamentalPoint 3 F))).toFinset.card = 6 * a := by
  classical
  have _ : Finite (Fin 4 → F) := Pi.finite
  rcases isBalancedTetraEdgeSet_iff.mp hB with ⟨_, hsubE, hbal⟩
  let E : Finset (Finset (Fin 4)) := (Finset.univ : Finset (Fin 4)).powersetCard 2
  let piece (e : Finset (Fin 4)) : Finset (PG 3 F) :=
    (Set.toFinite {Q ∈ S | pointSupport Q = e}).toFinset
  have hbiU : (Set.toFinite (S \ Set.range (fundamentalPoint 3 F))).toFinset = E.biUnion piece := by
    ext Q; simp only [Set.Finite.mem_toFinset, Set.mem_sdiff, Finset.mem_biUnion, E,
      Finset.mem_powersetCard, Finset.subset_univ, true_and, piece, Set.mem_sep_iff]
    refine ⟨fun ⟨hQS, hnotP⟩ ↦ ⟨pointSupport Q, ?_, hQS, rfl⟩, fun ⟨e, he, hQS, hsupp⟩ ↦ ⟨hQS, ?_⟩⟩
    · have hle2 := mem_simplexEdges_fundamentalPoint_iff.mp (hsubE hQS)
      have hne1 : supportSize Q ≠ 1 := fun h1 ↦ hnotP (supportSize_eq_one_iff.mp h1)
      have hge1 := one_le_supportSize Q
      rw [← supportSize_def]; omega
    · intro hP; have h1 := supportSize_eq_one_iff.mpr hP
      rw [supportSize_def, hsupp, he] at h1; omega
  have hdisj : (E : Set (Finset (Fin 4))).PairwiseDisjoint piece := fun e₁ _ e₂ _ hne ↦ by
    change Disjoint (piece e₁) (piece e₂); rw [Finset.disjoint_left]
    intro Q h1 h2; exact hne (((Set.Finite.mem_toFinset _).mp h1).2.symm.trans
      ((Set.Finite.mem_toFinset _).mp h2).2)
  rw [hbiU, Finset.card_biUnion hdisj]
  have hc : ∀ e ∈ E, (piece e).card = a := fun e he ↦ by
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp he).2
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    have heq : {Q ∈ S | pointSupport Q = {i, j}} = S ∩ edgeInterior (fundamentalPoint 3 F) i j := by
      ext Q; simp [mem_edgeInterior_fundamentalPoint_iff_pointSupport hij]
    rw [heq]; exact (hbal i j hij).2
  rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
  have hE6 : E.card = 6 := by decide
  rw [hE6]

/-- For any edge-balanced subset $S$ of parameter $a$, `weightedQuasiArcMultiset a S` has exact
cardinality $10a$. -/
theorem card_weightedQuasiArcMultiset_of_balanced {F : Type*} [Field F] [Fintype F] {a : ℕ}
    {S : Set (PG 3 F)} (hB : IsBalancedTetraEdgeSet a S) :
    (weightedQuasiArcMultiset a S).card = 10 * a := by
  rw [weightedQuasiArcMultiset_def, Multiset.card_add, Multiset.card_nsmul, Finset.card_val,
    Finset.card_val, card_supportStratum_three_one, card_sdiff_range_of_balanced hB]
  ring

/-- When $S \subseteq \mathrm{PG}(3, F)$ is a balanced quasi-arc of parameter $a$ with respect to
the standard fundamental tetrahedron, `weightedQuasiArcMultiset a S` has exact cardinality
$4a + 6a = 10a$. -/
@[simp]
theorem card_weightedQuasiArcMultiset {F : Type*} [Field F] [Fintype F] {a : ℕ}
    {S : Set (PG 3 F)} (hB : IsBalancedQuasiArc (fundamentalPoint 3 F) a S) :
    (weightedQuasiArcMultiset a S).card = 10 * a :=
  card_weightedQuasiArcMultiset_of_balanced hB.isBalancedTetraEdgeSet

/-- Coordinate-permutation $F$-linear equivalence on $F^4$ sending standard basis vector $e_i$ to
$e_{\sigma(i)}$. -/
def coordPermEquiv (F : Type*) [Field F] (σ : Equiv.Perm (Fin 4)) :
    (Fin 4 → F) ≃ₗ[F] (Fin 4 → F) :=
  LinearEquiv.funCongrLeft F F σ.symm

/-- Explicit unfolding of `coordPermEquiv`. -/
theorem coordPermEquiv_def (F : Type*) [Field F] (σ : Equiv.Perm (Fin 4)) :
    coordPermEquiv F σ = LinearEquiv.funCongrLeft F F σ.symm := by
  rfl

/-- Evaluation of `coordPermEquiv F σ` on a coordinate vector. -/
@[simp, grind =]
theorem coordPermEquiv_apply {F : Type*} [Field F] (σ : Equiv.Perm (Fin 4))
    (v : Fin 4 → F) (k : Fin 4) :
    coordPermEquiv F σ v k = v (σ.symm k) := by
  rfl

/-- Inverse of `coordPermEquiv F σ`. -/
theorem coordPermEquiv_symm {F : Type*} [Field F] (σ : Equiv.Perm (Fin 4)) :
    (coordPermEquiv F σ).symm = coordPermEquiv F σ.symm := by
  rfl

/-- Action of `coordPermEquiv F σ` on standard fundamental points via `Projectivization.map`. -/
@[simp]
theorem map_coordPermEquiv_fundamentalPoint {F : Type*} [Field F]
    (σ : Equiv.Perm (Fin 4)) (i : Fin 4) (h : Function.Injective (coordPermEquiv F σ).toLinearMap) :
    Projectivization.map (coordPermEquiv F σ).toLinearMap h (fundamentalPoint 3 F i) =
      fundamentalPoint 3 F (σ i) := by
  rw [fundamentalPoint_def, fundamentalPoint_def, Projectivization.map_mk]
  congr 1; ext k
  change coordPermEquiv F σ (Pi.single i (1 : F) : Fin 4 → F) k =
    (Pi.single (σ i) (1 : F) : Fin 4 → F) k
  simp only [coordPermEquiv_apply, Pi.single_apply, σ.symm_apply_eq]

/-- Action of `coordPermEquiv F σ` on standard fundamental points via
`Projectivization.mapEquiv`. -/
theorem mapEquiv_coordPermEquiv_fundamentalPoint {F : Type*} [Field F]
    (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    Projectivization.mapEquiv (coordPermEquiv F σ) (fundamentalPoint 3 F i) =
      fundamentalPoint 3 F (σ i) :=
  map_coordPermEquiv_fundamentalPoint σ i (coordPermEquiv F σ).injective

/-- Coordinate support of a point permuted by `coordPermEquiv F σ`. -/
theorem pointSupport_mapEquiv_coordPermEquiv {F : Type*} [Field F]
    (σ : Equiv.Perm (Fin 4)) (Q : PG 3 F) :
    pointSupport (Projectivization.mapEquiv (coordPermEquiv F σ) Q) =
      (pointSupport Q).map σ.toEmbedding := by
  induction Q using Projectivization.ind with | h v hv =>
  ext k; simp only [Projectivization.mapEquiv_mk, mem_pointSupport_mk_iff, Finset.mem_map_equiv,
    coordPermEquiv_apply]

/-- Support size is preserved under `coordPermEquiv F σ`. -/
theorem supportSize_mapEquiv_coordPermEquiv {F : Type*} [Field F]
    (σ : Equiv.Perm (Fin 4)) (Q : PG 3 F) :
    supportSize (Projectivization.mapEquiv (coordPermEquiv F σ) Q) = supportSize Q := by
  rw [supportSize_def, pointSupport_mapEquiv_coordPermEquiv, Finset.card_map, supportSize_def]

private lemma map_supportStratum_coordPermEquiv {F : Type*} [Field F] [Fintype F]
    (σ : Equiv.Perm (Fin 4)) (j : ℕ) :
    (supportStratum 3 F j).val.map (Projectivization.mapEquiv (coordPermEquiv F σ)) =
      (supportStratum 3 F j).val := by
  have hfin : (supportStratum 3 F j).map
      (Projectivization.mapEquiv (coordPermEquiv F σ)).toEmbedding = supportStratum 3 F j := by
    ext Q; simp only [Finset.mem_map_equiv, mem_supportStratum_iff]
    rw [Projectivization.mapEquiv_symm, coordPermEquiv_symm, supportSize_mapEquiv_coordPermEquiv]
  exact congr_arg Finset.val hfin

/-- `weightedFullTetraMultiset F` is invariant under every coordinate permutation
$\sigma \in S_4$. -/
theorem map_weightedFullTetraMultiset_coordPermEquiv {F : Type*} [Field F] [Fintype F]
    (σ : Equiv.Perm (Fin 4)) :
    (weightedFullTetraMultiset F).map (Projectivization.mapEquiv (coordPermEquiv F σ)) =
      weightedFullTetraMultiset F := by
  rw [weightedFullTetraMultiset_def, Multiset.map_add, Multiset.map_nsmul,
    map_supportStratum_coordPermEquiv, map_supportStratum_coordPermEquiv]

/-- Coordinate-permutation symmetry of `multisetRecoveryExpectation` on
`weightedFullTetraMultiset F`: all four fundamental points have identical expected recovery read
count. -/
theorem multisetRecoveryExpectation_weightedFullTetraMultiset_congr
    (F : Type*) [Field F] [Fintype F] (i j : Fin 4) :
    multisetRecoveryExpectation (fundamentalPoint 3 F i) (weightedFullTetraMultiset F) =
      multisetRecoveryExpectation (fundamentalPoint 3 F j) (weightedFullTetraMultiset F) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap i j
  have h := multisetRecoveryExpectation_mapEquiv (coordPermEquiv F σ)
    (fundamentalPoint 3 F i) (weightedFullTetraMultiset F)
  rw [mapEquiv_coordPermEquiv_fundamentalPoint, map_weightedFullTetraMultiset_coordPermEquiv] at h
  simpa [σ] using h.symm

/-- Image of an open simplex edge under `coordPermEquiv F σ`. -/
theorem image_edgeInterior_coordPermEquiv {F : Type*} [Field F]
    (σ : Equiv.Perm (Fin 4)) {i j : Fin 4} (hij : i ≠ j) :
    Projectivization.mapEquiv (coordPermEquiv F σ) '' edgeInterior (fundamentalPoint 3 F) i j =
      edgeInterior (fundamentalPoint 3 F) (σ i) (σ j) := by
  ext Q; rw [Set.mem_image_equiv, Projectivization.mapEquiv_symm, coordPermEquiv_symm,
    mem_edgeInterior_fundamentalPoint_iff_pointSupport hij,
    mem_edgeInterior_fundamentalPoint_iff_pointSupport (σ.injective.ne hij),
    pointSupport_mapEquiv_coordPermEquiv]
  exact ⟨fun h ↦ by
    have := congr_arg (Finset.map σ.toEmbedding) h
    simpa [Finset.map_map] using this,
    fun h ↦ by rw [h]; simp⟩

private lemma image_simplexEdges_coordPermEquiv {F : Type*} [Field F] (σ : Equiv.Perm (Fin 4)) :
    Projectivization.mapEquiv (coordPermEquiv F σ) '' simplexEdges (fundamentalPoint 3 F) =
      simplexEdges (fundamentalPoint 3 F) := by
  ext Q; rw [Set.mem_image_equiv, Projectivization.mapEquiv_symm, coordPermEquiv_symm,
    mem_simplexEdges_fundamentalPoint_iff, mem_simplexEdges_fundamentalPoint_iff,
    supportSize_mapEquiv_coordPermEquiv]

private lemma image_range_fundamentalPoint_coordPermEquiv {F : Type*} [Field F]
    (σ : Equiv.Perm (Fin 4)) :
    Projectivization.mapEquiv (coordPermEquiv F σ) '' Set.range (fundamentalPoint 3 F) =
      Set.range (fundamentalPoint 3 F) := by
  ext Q; simp only [Set.mem_image, Set.mem_range]
  exact ⟨fun ⟨_, ⟨i, rfl⟩, hQ⟩ ↦ ⟨σ i, by simpa using hQ⟩,
    fun ⟨i, hQ⟩ ↦ ⟨fundamentalPoint 3 F (σ.symm i), ⟨σ.symm i, rfl⟩, by simpa using hQ⟩⟩

/-- Equivariance of `weightedQuasiArcMultiset a S` under coordinate permutations
$\sigma \in S_4$. -/
theorem map_weightedQuasiArcMultiset_coordPermEquiv {F : Type*} [Field F] [Fintype F]
    (σ : Equiv.Perm (Fin 4)) (a : ℕ) (S : Set (PG 3 F)) :
    (weightedQuasiArcMultiset a S).map (Projectivization.mapEquiv (coordPermEquiv F σ)) =
      weightedQuasiArcMultiset a (Projectivization.mapEquiv (coordPermEquiv F σ) '' S) := by
  rw [weightedQuasiArcMultiset_def, weightedQuasiArcMultiset_def, Multiset.map_add,
    Multiset.map_nsmul, map_supportStratum_coordPermEquiv]
  congr 1
  let e := Projectivization.mapEquiv (coordPermEquiv F σ)
  have hfin : (Set.toFinite (S \ Set.range (fundamentalPoint 3 F))).toFinset.map e.toEmbedding =
      (Set.toFinite ((e '' S) \ Set.range (fundamentalPoint 3 F))).toFinset := by
    ext Q; simp only [Finset.mem_map_equiv, Set.Finite.mem_toFinset, Set.mem_sdiff,
      Set.mem_image_equiv]
    refine and_congr_right fun _ ↦ not_congr ?_
    conv_rhs => rw [← image_range_fundamentalPoint_coordPermEquiv σ]
    exact Set.mem_image_equiv.symm
  exact congr_arg Finset.val hfin

/-- `IsBalancedTetraEdgeSet a` is preserved under coordinate permutations $\sigma \in S_4$. -/
theorem IsBalancedTetraEdgeSet.image_coordPermEquiv {F : Type*} [Field F] {a : ℕ}
    {S : Set (PG 3 F)} (hB : IsBalancedTetraEdgeSet a S) (σ : Equiv.Perm (Fin 4)) :
    IsBalancedTetraEdgeSet a (Projectivization.mapEquiv (coordPermEquiv F σ) '' S) := by
  rcases isBalancedTetraEdgeSet_iff.mp hB with ⟨hP, hE, hbal⟩
  refine isBalancedTetraEdgeSet_iff.mpr
    ⟨fun i ↦ ⟨fundamentalPoint 3 F (σ.symm i), hP _, by simp⟩,
      (Set.image_mono hE).trans_eq (image_simplexEdges_coordPermEquiv σ), fun i j hij ↦ ?_⟩
  have heq : Projectivization.mapEquiv (coordPermEquiv F σ) ''
      (S ∩ edgeInterior (fundamentalPoint 3 F) (σ.symm i) (σ.symm j)) =
      (Projectivization.mapEquiv (coordPermEquiv F σ) '' S) ∩
        edgeInterior (fundamentalPoint 3 F) i j := by
    rw [Set.image_inter (Projectivization.mapEquiv (coordPermEquiv F σ)).injective,
      image_edgeInterior_coordPermEquiv σ (σ.symm.injective.ne hij),
      σ.apply_symm_apply, σ.apply_symm_apply]
  rw [← heq, Set.ncard_image_of_injective _ (Projectivization.mapEquiv _).injective]
  exact ⟨(hbal _ _ (σ.symm.injective.ne hij)).1.image _,
    (hbal _ _ (σ.symm.injective.ne hij)).2⟩

/-- `IsBalancedQuasiArc (fundamentalPoint 3 F) a` is preserved under coordinate permutations
$\sigma \in S_4$. -/
theorem IsBalancedQuasiArc.image_coordPermEquiv {F : Type*} [Field F] {a : ℕ}
    {S : Set (PG 3 F)} (hB : IsBalancedQuasiArc (fundamentalPoint 3 F) a S)
    (σ : Equiv.Perm (Fin 4)) :
    IsBalancedQuasiArc (fundamentalPoint 3 F) a
      (Projectivization.mapEquiv (coordPermEquiv F σ) '' S) := by
  rcases isBalancedQuasiArc_iff.mp hB with ⟨hwa, hP, hE, hbal⟩
  obtain ⟨hP', hE', hbal'⟩ :=
    isBalancedTetraEdgeSet_iff.mp
      (IsBalancedTetraEdgeSet.image_coordPermEquiv
        (isBalancedTetraEdgeSet_iff.mpr ⟨hP, hE, hbal⟩) σ)
  refine isBalancedQuasiArc_iff.mpr ⟨fun H hH ↦ ?_, hP', hE', hbal'⟩
  let f := coordPermEquiv F σ
  let e := Projectivization.mapEquiv f
  let H' := Projectivization.Subspace.comap f.toLinearMap f.injective H
  have hH' : IsGeneralHyperplane (fundamentalPoint 3 F) H' := by
    rw [isGeneralHyperplane_iff] at hH ⊢
    refine ⟨(isHyperplane_comap_iff f).mpr hH.1, fun i ↦ ?_⟩
    rw [Projectivization.Subspace.mem_comap_iff, map_coordPermEquiv_fundamentalPoint]
    exact hH.2 (σ i)
  have himg : e '' ((H' : Set (PG 3 F)) ∩ S) = (H : Set (PG 3 F)) ∩ (e '' S) := by
    ext Q; rw [Set.mem_image_equiv, Set.mem_inter_iff, Set.mem_inter_iff, Set.mem_image_equiv]
    refine and_congr_left fun _ ↦ ?_
    rw [SetLike.mem_coe, SetLike.mem_coe, Projectivization.Subspace.mem_comap_iff,
      ← Projectivization.mapEquiv_apply, e.apply_symm_apply]
  rw [← himg, Set.ncard_image_of_injective _ e.injective]
  exact ⟨(hwa H' hH').1.image _, (hwa H' hH').2⟩

/-- Invariance of `multisetSubspaceCount` under any linear equivalence. -/
theorem multisetSubspaceCount_mapEquiv {F V W : Type*} [Field F] [AddCommGroup V]
    [Module F V] [AddCommGroup W] [Module F W] (e : V ≃ₗ[F] W)
    (G : Multiset (Projectivization F V)) (U : Projectivization.Subspace F V) :
    multisetSubspaceCount (G.map (Projectivization.mapEquiv e))
        (Projectivization.Subspace.map e.toLinearMap e.injective U) =
      multisetSubspaceCount G U := by
  classical
  rw [multisetSubspaceCount_def, multisetSubspaceCount_def, Multiset.filter_map, Multiset.card_map]
  refine congr_arg Multiset.card (Multiset.filter_congr fun Q _ ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [← SetLike.mem_coe, Projectivization.Subspace.coe_map]
  exact (Projectivization.mapEquiv e).injective.mem_set_image

/-- Image of `coordHyperplane c` under `coordPermEquiv F σ`. -/
theorem map_coordHyperplane_coordPermEquiv {F : Type*} [Field F]
    (σ : Equiv.Perm (Fin 4)) (c : Fin 4 → F) :
    Projectivization.Subspace.map (coordPermEquiv F σ).toLinearMap (coordPermEquiv F σ).injective
        (coordHyperplane c) =
      coordHyperplane (c ∘ σ.symm) := by
  apply Projectivization.Subspace.submodule.injective
  rw [Projectivization.Subspace.submodule_map, submodule_coordHyperplane, submodule_coordHyperplane]
  ext w
  simp only [Submodule.mem_map, LinearMap.mem_ker, coordLinearForm_apply, Function.comp_apply]
  refine ⟨fun ⟨v, hv, hvw⟩ ↦ ?_, fun hw ↦ ⟨(coordPermEquiv F σ).symm w, ?_,
      (coordPermEquiv F σ).apply_symm_apply w⟩⟩
  · subst hvw; rw [← hv]; exact Equiv.sum_comp σ.symm (fun i ↦ c i * v i)
  · rw [← hw, coordPermEquiv_symm]
    exact (Equiv.sum_comp σ.symm (fun i ↦ c i * w (σ i))).symm.trans (by simp)

end WeightedMultisets

end Papers.arxiv_2608_19550
