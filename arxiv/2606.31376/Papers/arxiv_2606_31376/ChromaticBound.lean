module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Liu, Guorui Ma, Yangrui Xiang, Zhifei
   Yan, "The sharp threshold for rainbow stackings of random edge‐colourings", arXiv:2606.31376,
   https://arxiv.org/abs/2606.31376v1, DOI: https://doi.org/10.1112/blms.70522. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ChromaticPolynomial.ClusterExpansion
public import Papers.arxiv_2606_31376.AuxGraph
public import Papers.arxiv_2606_31376.FirstMoment

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Cluster-Expansion Synthesis and Uniform Upper Bound on $P_{G_\pi}(r)$

Formalization of the Section 4 synthesis and Proposition 3.2 of *The sharp threshold for rainbow
stackings of random edge-colourings* by Hong Liu, Guorui Ma, Yangrui Xiang, and Zhifei Yan
(`rainbow_stacking.tex`, lines 313–318 and 433–487).

Combining Fadnavis's second-order logarithmic cluster expansion of the chromatic polynomial on
bounded-degree graphs (`SimpleGraph.abs_log_aeval_chromaticPolynomial_div_pow_sub_le`) with the
exact vertex/edge counts, maximum-degree bound $\Delta(G_\pi) \le 2m - 2$, and sharp triangle lower
bound on $G_\pi$ (`AuxGraph.lean`) together with the quadratic Taylor expansion of
$\log E_{n,m,r}$ (`FirstMoment.lean`), we establish explicit finite-$n$ and asymptotic uniform
upper bounds on $P_{G_\pi}(r)$ and $\mathbb{E}[Z_{\mathrm{id}} Z_\pi]$.

## Main declarations

- **Palette divergence**: `tendsto_palette_atTop_of_edgeCount_div_cube_zero`.
- **Second-order algebraic & rational identities**: `half_add_sub_two_div_three_eq_thresholdConst`,
  `second_order_auxGraph_const_eq`, `div_sub_thresholdConst_sub_quadratic_eq`,
  `add_thresholdConst_mul_div_sq_le_div_sub`, `abs_div_sub_thresholdConst_sub_quadratic_le`,
  `abs_totalWeight_div_sub_thresholdConst_sub_quadratic_le`.
- **Explicit finite-$n$ chromatic bounds**: `chromaticRemConst`, `chromaticRemConst_def`,
  `chromaticRemConst_nonneg`, `chromaticRemConst_pos`, `aeval_chromaticPolynomial_auxGraph_pos`,
  `log_chromaticPolynomial_auxGraph_div_pow_le`, `abs_two_mul_log_expectedStackingProb_add_le`,
  `log_chromaticPolynomial_auxGraph_div_le_quadratic`, `log_chromaticPolynomial_auxGraph_div_le`,
  `aeval_chromaticPolynomial_auxGraph_le`, `integral_idStacking_mul_le`.
- **Uniform asymptotic chromatic bounds & concrete witnesses**:
  `exists_tendsto_zero_chromaticPolynomial_auxGraph_le`,
  `eventually_chromaticPolynomial_auxGraph_le`,
  `exists_tendsto_zero_integral_idStacking_mul_le`,
  `eventually_integral_idStacking_mul_le`,
  `aeval_chromaticPolynomial_auxGraph_three_three_at_72`,
  `exists_tendsto_zero_chromaticPolynomial_auxGraph_le_succ_palette`.

## Source correspondence

- Section 3 (`\label{sec:second_moment}`, lines 313–318):
  - `\label{prop:N_pi_final_bound}` and `\label{eq:N_pi_formula}`:
    `tendsto_palette_atTop_of_edgeCount_div_cube_zero`,
    `exists_tendsto_zero_chromaticPolynomial_auxGraph_le`,
    `eventually_chromaticPolynomial_auxGraph_le`,
    `exists_tendsto_zero_integral_idStacking_mul_le`,
    `eventually_integral_idStacking_mul_le`.
- Section 4 (`\label{sec:bound_chromatic}`, lines 433–487):
  - Equation `\label{eq:prop_mid}` (lines 439–450): `chromaticRemConst`,
    `aeval_chromaticPolynomial_auxGraph_pos`, `log_chromaticPolynomial_auxGraph_div_pow_le`.
  - Coefficient matching (lines 451–458): `half_add_sub_two_div_three_eq_thresholdConst`,
    `second_order_auxGraph_const_eq`.
  - Expansion of $2 \log E_{n,m,r}$ and cancellation (lines 459–474):
    `abs_two_mul_log_expectedStackingProb_add_le`,
    `log_chromaticPolynomial_auxGraph_div_le_quadratic`.
  - Comparison with $\mathrm{wt}(\pi) / (r - c_m)$ and conclusion (lines 475–486):
    `div_sub_thresholdConst_sub_quadratic_eq`, `add_thresholdConst_mul_div_sq_le_div_sub`,
    `abs_div_sub_thresholdConst_sub_quadratic_le`,
    `abs_totalWeight_div_sub_thresholdConst_sub_quadratic_le`,
    `log_chromaticPolynomial_auxGraph_div_le`, `aeval_chromaticPolynomial_auxGraph_le`,
    `integral_idStacking_mul_le`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2606_31376

/-! ### 1. Palette Divergence under $N / r^3 = o(1)$ -/

section PaletteDivergence

private lemma le_edgeCount_succ (k : ℕ) : k ≤ edgeCount (k + 1) := by
  rw [edgeCount_def, Nat.choose_succ_succ, Nat.choose_one_right]
  omega

private lemma tendsto_edgeCount_atTop : Tendsto edgeCount atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  filter_upwards [eventually_ge_atTop (b + 1)] with n hn
  refine (le_edgeCount_succ b).trans ?_
  rw [edgeCount_def, edgeCount_def]
  exact Nat.choose_le_choose 2 hn

/-- Under the positive-palette guard `∀ᶠ n in atTop, 1 ≤ r n`, the cubic smallness condition
$N / r(n)^3 \to 0$ forces the palette size $r(n)$ to diverge to infinity. -/
theorem tendsto_palette_atTop_of_edgeCount_div_cube_zero {r : ℕ → ℕ}
    (hr_pos : ∀ᶠ n in atTop, 1 ≤ r n)
    (hcub : Tendsto (fun n ↦ (edgeCount n : ℝ) / (r n : ℝ) ^ 3) atTop (𝓝 0)) :
    Tendsto r atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  have hlt_one : ∀ᶠ n in atTop, (edgeCount n : ℝ) / (r n : ℝ) ^ 3 < 1 :=
    hcub.eventually (isOpen_Iio.mem_nhds zero_lt_one)
  filter_upwards [hr_pos, hlt_one, tendsto_edgeCount_atTop.eventually_ge_atTop (b ^ 3)] with
    n hr1 hlt hedge
  have hr_cube_pos : (0 : ℝ) < (r n : ℝ) ^ 3 := by
    have : (0 : ℝ) < r n := Nat.cast_pos.2 (by omega)
    positivity
  have hlt_cube : (edgeCount n : ℝ) < (r n : ℝ) ^ 3 := (div_lt_one hr_cube_pos).1 hlt
  have hb_lt : (b : ℝ) ^ 3 < (r n : ℝ) ^ 3 :=
    lt_of_le_of_lt (by exact_mod_cast hedge) hlt_cube
  have hb_nat : b ^ 3 < r n ^ 3 := by exact_mod_cast hb_lt
  by_contra hnot
  have hle : r n ≤ b := Nat.lt_iff_le_pred (by omega) |>.mp (Nat.lt_of_not_ge hnot) |>.trans
    (Nat.pred_le b)
  exact (Nat.not_lt.2 (Nat.pow_le_pow_left hle 3)) hb_nat

end PaletteDivergence

/-! ### 2. Second-Order Algebraic Identities and Shifted-Denominator Comparisons -/

section AlgebraicIdentities

/-- The second-order collision-weight coefficient $\frac{1}{2} + \frac{m - 2}{3}$ equals
$c_m = \frac{2m - 1}{6}$ (`thresholdConst m`). -/
theorem half_add_sub_two_div_three_eq_thresholdConst (m : ℕ) :
    (1 / 2 : ℝ) + ((m : ℝ) - 2) / 3 = thresholdConst m := by
  rw [thresholdConst_def]
  ring

/-- Exact combination of the edge and baseline-triangle quadratic coefficients:
$\frac{1}{2} m(m - 1) N + \frac{m(m - 1)(m - 2)}{3} N = \frac{m(m - 1)(2m - 1)}{6} N$. -/
theorem second_order_auxGraph_const_eq (m n : ℕ) :
    (1 / 2 : ℝ) * ((m : ℝ) * ((m : ℝ) - 1) * (edgeCount n : ℝ)) +
        ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 3) * (edgeCount n : ℝ) =
      (m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) / 6 * (edgeCount n : ℝ) := by
  ring

/-- Exact rational remainder identity
$\frac{w}{r - c_m} - \left(\frac{w}{r} + \frac{c_m w}{r^2}\right) =
\frac{c_m^2 w}{r^2 (r - c_m)}$ whenever $r \ne 0$ and $r - c_m \ne 0$. -/
theorem div_sub_thresholdConst_sub_quadratic_eq (m : ℕ) (w : ℝ) {r : ℝ}
    (hr0 : r ≠ 0) (hrc : r - thresholdConst m ≠ 0) :
    w / (r - thresholdConst m) - (w / r + thresholdConst m * w / r ^ 2) =
      thresholdConst m ^ 2 * w / (r ^ 2 * (r - thresholdConst m)) := by
  field_simp
  ring

/-- One-sided rational upper bound $\frac{w}{r} + \frac{c_m w}{r^2} \le \frac{w}{r - c_m}$ for
$1 \le m$, $0 \le w$, and $c_m < r$. -/
theorem add_thresholdConst_mul_div_sq_le_div_sub {m : ℕ} (hm : 1 ≤ m) {w r : ℝ}
    (hw : 0 ≤ w) (hr : thresholdConst m < r) :
    w / r + thresholdConst m * w / r ^ 2 ≤ w / (r - thresholdConst m) := by
  have hc_pos : 0 < thresholdConst m := thresholdConst_pos hm
  have hr_pos : 0 < r := hc_pos.trans hr
  have hrc_pos : 0 < r - thresholdConst m := sub_pos.2 hr
  have hdiff := div_sub_thresholdConst_sub_quadratic_eq m w hr_pos.ne' hrc_pos.ne'
  have hnonneg : 0 ≤ thresholdConst m ^ 2 * w / (r ^ 2 * (r - thresholdConst m)) := by
    positivity
  linarith

/-- Two-sided cubic remainder bound
$\left|\frac{w}{r - c_m} - \left(\frac{w}{r} + \frac{c_m w}{r^2}\right)\right| \le
\frac{2 c_m^2 w}{r^3}$ for $0 \le w$, $0 < r$, and $2 c_m \le r$. -/
theorem abs_div_sub_thresholdConst_sub_quadratic_le (m : ℕ) {w r : ℝ}
    (hw : 0 ≤ w) (hr0 : 0 < r) (hr : 2 * thresholdConst m ≤ r) :
    |w / (r - thresholdConst m) - (w / r + thresholdConst m * w / r ^ 2)| ≤
      2 * thresholdConst m ^ 2 * w / r ^ 3 := by
  have hhalf : r / 2 ≤ r - thresholdConst m := by linarith
  have hrc_pos : 0 < r - thresholdConst m := lt_of_lt_of_le (by positivity) hhalf
  rw [div_sub_thresholdConst_sub_quadratic_eq m w hr0.ne' hrc_pos.ne']
  have hnonneg : 0 ≤ thresholdConst m ^ 2 * w / (r ^ 2 * (r - thresholdConst m)) := by
    positivity
  rw [abs_of_nonneg hnonneg]
  have hden : r ^ 2 * (r / 2) ≤ r ^ 2 * (r - thresholdConst m) :=
    mul_le_mul_of_nonneg_left hhalf (by positivity)
  calc
    thresholdConst m ^ 2 * w / (r ^ 2 * (r - thresholdConst m)) ≤
        thresholdConst m ^ 2 * w / (r ^ 2 * (r / 2)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = 2 * thresholdConst m ^ 2 * w / r ^ 3 := by field_simp

/-- Uniform $O_m(N / r^3)$ cubic remainder bound for replacing
$\frac{\mathrm{wt}(\pi)}{r} + \frac{c_m\,\mathrm{wt}(\pi)}{r^2}$ by
$\frac{\mathrm{wt}(\pi)}{r - c_m}$ across all stackings $\pi \in \mathfrak{S}_n^m$, using
$0 \le \mathrm{wt}(\pi) \le \binom{m}{2} N$. -/
theorem abs_totalWeight_div_sub_thresholdConst_sub_quadratic_le {m n : ℕ}
    (π : Fin m → Equiv.Perm (Fin n)) {r : ℝ} (hr0 : 0 < r) (hr : 2 * thresholdConst m ≤ r) :
    |(totalWeight π : ℝ) / (r - thresholdConst m) -
        ((totalWeight π : ℝ) / r + thresholdConst m * (totalWeight π : ℝ) / r ^ 2)| ≤
      2 * thresholdConst m ^ 2 * (m.choose 2 : ℝ) * (edgeCount n : ℝ) / r ^ 3 := by
  have hwt_le : (totalWeight π : ℝ) ≤ (m.choose 2 : ℝ) * (edgeCount n : ℝ) := by
    exact_mod_cast totalWeight_le π
  refine (abs_div_sub_thresholdConst_sub_quadratic_le m (Nat.cast_nonneg _) hr0 hr).trans ?_
  calc
    2 * thresholdConst m ^ 2 * (totalWeight π : ℝ) / r ^ 3 ≤
        2 * thresholdConst m ^ 2 * ((m.choose 2 : ℝ) * (edgeCount n : ℝ)) / r ^ 3 := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul_of_nonneg_left hwt_le (by positivity)
    _ = 2 * thresholdConst m ^ 2 * (m.choose 2 : ℝ) * (edgeCount n : ℝ) / r ^ 3 := by ring

end AlgebraicIdentities

/-! ### 3. Explicit Finite-$n$ Cluster-Expansion Bounds on $P_{G_\pi}(r)$ -/

section FiniteChromaticBound

/-- Explicit layer-dependent constant
$C_m = 1458 (2m - 2)^3 m + \frac{1}{2} m^2 (m - 1)^2$ governing the $O_m(N / r^3)$ cubic remainder
in the logarithmic chromatic bound for $G_\pi$. -/
noncomputable def chromaticRemConst (m : ℕ) : ℝ :=
  1458 * (2 * (m : ℝ) - 2) ^ 3 * (m : ℝ) + (m : ℝ) ^ 2 * ((m : ℝ) - 1) ^ 2 / 2

theorem chromaticRemConst_def (m : ℕ) :
    chromaticRemConst m =
      1458 * (2 * (m : ℝ) - 2) ^ 3 * (m : ℝ) + (m : ℝ) ^ 2 * ((m : ℝ) - 1) ^ 2 / 2 := by
  rfl

@[simp, grind =]
theorem chromaticRemConst_zero : chromaticRemConst 0 = 0 := by
  rw [chromaticRemConst_def]
  norm_num

@[simp, grind =]
theorem chromaticRemConst_one : chromaticRemConst 1 = 0 := by
  rw [chromaticRemConst_def]
  norm_num

/-- `chromaticRemConst m` is nonnegative for every `m : ℕ`. -/
theorem chromaticRemConst_nonneg (m : ℕ) : 0 ≤ chromaticRemConst m := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hm0)
    have h2m : 0 ≤ 2 * (m : ℝ) - 2 := by linarith
    rw [chromaticRemConst_def]
    positivity

/-- For $2 \le m$, `chromaticRemConst m` is strictly positive. -/
theorem chromaticRemConst_pos {m : ℕ} (hm : 2 ≤ m) : 0 < chromaticRemConst m := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h2m : 0 < 2 * (m : ℝ) - 2 := by linarith
  have hm1 : 0 < (m : ℝ) - 1 := by linarith
  rw [chromaticRemConst_def]
  positivity

/-- For $2 \le m$ and $18(2m - 2) \le r$, the chromatic polynomial of `auxGraph π` is strictly
positive at `r`. -/
theorem aeval_chromaticPolynomial_auxGraph_pos {m : ℕ} (hm : 2 ≤ m) {n r : ℕ}
    (hr : 18 * (2 * m - 2) ≤ r) (π : Fin m → Equiv.Perm (Fin n)) :
    0 < Polynomial.aeval (r : ℝ) (auxGraph π).chromaticPolynomial := by
  have hΔ : 1 ≤ 2 * m - 2 := by omega
  have hΔ_pos : (0 : ℝ) ≤ ((2 * m - 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hr_cast : 18 * ((2 * m - 2 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  exact SimpleGraph.aeval_chromaticPolynomial_pos_of_maxDegree_le (auxGraph π) hΔ
    (maxDegree_auxGraph_le π) (by linarith)

/-- Finite-$n$ logarithmic upper bound on $P_{G_\pi}(r) / r^{m N}$ obtained by substituting the
exact edge count and sharp triangle lower bound of $G_\pi$ into Fadnavis's cluster expansion. -/
theorem log_chromaticPolynomial_auxGraph_div_pow_le {m : ℕ} (hm : 2 ≤ m) {n r : ℕ}
    (hr : 18 * (2 * m - 2) ≤ r) (π : Fin m → Equiv.Perm (Fin n)) :
    Real.log (Polynomial.aeval (r : ℝ) (auxGraph π).chromaticPolynomial /
        (r : ℝ) ^ (m * edgeCount n)) ≤
      -(m : ℝ) * ((m : ℝ) - 1) * (edgeCount n : ℝ) / (r : ℝ) -
        (m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) * (edgeCount n : ℝ) /
          (6 * (r : ℝ) ^ 2) +
        (totalWeight π : ℝ) / (r : ℝ) +
        thresholdConst m * (totalWeight π : ℝ) / (r : ℝ) ^ 2 +
        1458 * (2 * (m : ℝ) - 2) ^ 3 * (m : ℝ) * (edgeCount n : ℝ) / (r : ℝ) ^ 3 := by
  have hΔ : 1 ≤ 2 * m - 2 := by omega
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.2 (by omega)
  have hr_cast : 18 * ((2 * m - 2 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hfad := (abs_le.mp
    (SimpleGraph.abs_log_aeval_chromaticPolynomial_div_pow_sub_le (auxGraph π) hΔ
      (maxDegree_auxGraph_le π) hr_cast)).2
  rw [card_auxVertex, Nat.cast_mul, cast_card_edgeFinset_auxGraph] at hfad
  have hΔ_eq : ((2 * m - 2 : ℕ) : ℝ) = 2 * (m : ℝ) - 2 := by
    have h2 : 2 ≤ 2 * m := by omega
    rw [Nat.cast_sub h2, Nat.cast_mul, Nat.cast_ofNat]
  rw [hΔ_eq] at hfad
  have htri := cast_card_cliqueFinset_three_auxGraph_ge π
  have hquad_ge :
      (((m : ℝ) * ((m : ℝ) - 1) * (edgeCount n : ℝ) - (totalWeight π : ℝ)) / 2 +
          (((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 3) * (edgeCount n : ℝ) -
            (((m : ℝ) - 2) / 3) * (totalWeight π : ℝ))) / (r : ℝ) ^ 2 ≤
        (((m : ℝ) * ((m : ℝ) - 1) * (edgeCount n : ℝ) - (totalWeight π : ℝ)) / 2 +
          (((auxGraph π).cliqueFinset 3).card : ℝ)) / (r : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hc_id := half_add_sub_two_div_three_eq_thresholdConst m
  have hconst_id := second_order_auxGraph_const_eq m n
  have halg :
      -((m : ℝ) * ((m : ℝ) - 1) * (edgeCount n : ℝ) - (totalWeight π : ℝ)) / (r : ℝ) -
        (((m : ℝ) * ((m : ℝ) - 1) * (edgeCount n : ℝ) - (totalWeight π : ℝ)) / 2 +
          (((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 3) * (edgeCount n : ℝ) -
            (((m : ℝ) - 2) / 3) * (totalWeight π : ℝ))) / (r : ℝ) ^ 2 =
      -(m : ℝ) * ((m : ℝ) - 1) * (edgeCount n : ℝ) / (r : ℝ) -
        (m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) * (edgeCount n : ℝ) /
          (6 * (r : ℝ) ^ 2) +
        (totalWeight π : ℝ) / (r : ℝ) +
        thresholdConst m * (totalWeight π : ℝ) / (r : ℝ) ^ 2 := by
    rw [← hc_id]
    linear_combination -hconst_id / (r : ℝ) ^ 2
  have hrem_assoc :
      1458 * (2 * (m : ℝ) - 2) ^ 3 * ((m : ℝ) * (edgeCount n : ℝ)) / (r : ℝ) ^ 3 =
        1458 * (2 * (m : ℝ) - 2) ^ 3 * (m : ℝ) * (edgeCount n : ℝ) / (r : ℝ) ^ 3 := by ring
  linarith

/-- Quadratic Taylor expansion of $2 \log E_{n,m,r}$ with explicit cubic error bound when
$1 \le m$ and $2m \le r$. -/
theorem abs_two_mul_log_expectedStackingProb_add_le {m : ℕ} (hm : 1 ≤ m) (n : ℕ) {r : ℕ}
    (hr : 2 * m ≤ r) :
    |2 * Real.log (expectedStackingProb n m r) +
        (m : ℝ) * ((m : ℝ) - 1) * (edgeCount n : ℝ) / (r : ℝ) +
        (m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) * (edgeCount n : ℝ) /
          (6 * (r : ℝ) ^ 2)| ≤
      (m : ℝ) ^ 2 * ((m : ℝ) - 1) ^ 2 / 2 * (edgeCount n : ℝ) / (r : ℝ) ^ 3 := by
  have hr0 : 0 < r := by omega
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.2 hr0
  have hr_cast : 2 * (m : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hterm_pos : ∀ i ∈ Finset.Ico 1 m, 0 < 1 - (i : ℝ) / (r : ℝ) := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    have hi_lt : (i : ℝ) < r := Nat.cast_lt.2 (lt_of_lt_of_le hi.2 (by omega))
    exact sub_pos.2 ((div_lt_one hr_pos).2 hi_lt)
  have hlog :
      Real.log (expectedStackingProb n m r) =
        (edgeCount n : ℝ) * ∑ i ∈ Finset.Ico 1 m, Real.log (1 - (i : ℝ) / (r : ℝ)) := by
    rw [expectedStackingProb_def, Real.log_pow,
      Real.log_prod (fun i hi ↦ (hterm_pos i hi).ne')]
  rw [hlog]
  let Q : ℝ :=
    (∑ i ∈ Finset.Ico 1 m, Real.log (1 - (i : ℝ) / (r : ℝ))) +
      (m : ℝ) * ((m : ℝ) - 1) / (2 * (r : ℝ)) +
      (m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) / (12 * (r : ℝ) ^ 2)
  have hlhs :
      2 * ((edgeCount n : ℝ) * ∑ i ∈ Finset.Ico 1 m, Real.log (1 - (i : ℝ) / (r : ℝ))) +
          (m : ℝ) * ((m : ℝ) - 1) * (edgeCount n : ℝ) / (r : ℝ) +
          (m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) * (edgeCount n : ℝ) /
            (6 * (r : ℝ) ^ 2) =
        2 * (edgeCount n : ℝ) * Q := by
    simp only [Q]
    ring
  have hnonneg : 0 ≤ 2 * (edgeCount n : ℝ) := by positivity
  rw [hlhs, abs_mul, abs_of_nonneg hnonneg]
  calc
    2 * (edgeCount n : ℝ) * |Q| ≤
        2 * (edgeCount n : ℝ) * (((m : ℝ) * ((m : ℝ) - 1) / 2) ^ 2 / (r : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_left (abs_sum_log_one_sub_div_add_quadratic_le hm hr_cast) hnonneg
    _ = (m : ℝ) ^ 2 * ((m : ℝ) - 1) ^ 2 / 2 * (edgeCount n : ℝ) / (r : ℝ) ^ 3 := by ring

/-- Explicit finite-$n$ quadratic upper bound on
$\log\left(P_{G_\pi}(r) / (r^{m N} E_{n,m,r}^2)\right)$ after cancelling the leading edge and
baseline-triangle terms against $2 \log E_{n,m,r}$. -/
theorem log_chromaticPolynomial_auxGraph_div_le_quadratic {m : ℕ} (hm : 2 ≤ m) {n r : ℕ}
    (hr : 18 * (2 * m - 2) ≤ r) (π : Fin m → Equiv.Perm (Fin n)) :
    Real.log
        (Polynomial.aeval (r : ℝ) (auxGraph π).chromaticPolynomial /
          ((r : ℝ) ^ (m * edgeCount n) * expectedStackingProb n m r ^ 2)) ≤
      (totalWeight π : ℝ) / (r : ℝ) +
        thresholdConst m * (totalWeight π : ℝ) / (r : ℝ) ^ 2 +
        chromaticRemConst m * (edgeCount n : ℝ) / (r : ℝ) ^ 3 := by
  have hm1 : 1 ≤ m := by omega
  have hr2m : 2 * m ≤ r := by omega
  have hmr : m ≤ r := by omega
  have : NeZero r := ⟨by omega⟩
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.2 (by omega)
  have hP_pos : 0 < Polynomial.aeval (r : ℝ) (auxGraph π).chromaticPolynomial :=
    aeval_chromaticPolynomial_auxGraph_pos hm hr π
  have hpow_pos : 0 < (r : ℝ) ^ (m * edgeCount n) := pow_pos hr_pos _
  have hE_pos : 0 < expectedStackingProb n m r := expectedStackingProb_pos_of_le hmr
  have hlog_split :
      Real.log
          (Polynomial.aeval (r : ℝ) (auxGraph π).chromaticPolynomial /
            ((r : ℝ) ^ (m * edgeCount n) * expectedStackingProb n m r ^ 2)) =
        Real.log (Polynomial.aeval (r : ℝ) (auxGraph π).chromaticPolynomial /
            (r : ℝ) ^ (m * edgeCount n)) -
          2 * Real.log (expectedStackingProb n m r) := by
    rw [← div_div, Real.log_div (div_pos hP_pos hpow_pos).ne' (pow_pos hE_pos 2).ne',
      Real.log_pow, Nat.cast_ofNat]
  rw [hlog_split]
  have hupper := log_chromaticPolynomial_auxGraph_div_pow_le hm hr π
  have hlower := (abs_le.mp (abs_two_mul_log_expectedStackingProb_add_le hm1 n hr2m)).1
  have hcomb :
      (-(m : ℝ) * ((m : ℝ) - 1) * (edgeCount n : ℝ) / (r : ℝ) -
          (m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) * (edgeCount n : ℝ) / (6 * (r : ℝ) ^ 2) +
          (totalWeight π : ℝ) / (r : ℝ) +
          thresholdConst m * (totalWeight π : ℝ) / (r : ℝ) ^ 2 +
          1458 * (2 * (m : ℝ) - 2) ^ 3 * (m : ℝ) * (edgeCount n : ℝ) / (r : ℝ) ^ 3) +
        ((m : ℝ) * ((m : ℝ) - 1) * (edgeCount n : ℝ) / (r : ℝ) +
          (m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) * (edgeCount n : ℝ) / (6 * (r : ℝ) ^ 2) +
          (m : ℝ) ^ 2 * ((m : ℝ) - 1) ^ 2 / 2 * (edgeCount n : ℝ) / (r : ℝ) ^ 3) =
      (totalWeight π : ℝ) / (r : ℝ) +
        thresholdConst m * (totalWeight π : ℝ) / (r : ℝ) ^ 2 +
        chromaticRemConst m * (edgeCount n : ℝ) / (r : ℝ) ^ 3 := by
    rw [chromaticRemConst_def]
    ring
  linarith

/-- Explicit finite-$n$ uniform logarithmic upper bound
$\log\left(P_{G_\pi}(r) / (r^{m N} E_{n,m,r}^2)\right) \le
\frac{\mathrm{wt}(\pi)}{r - c_m} + C_m \frac{N}{r^3}$, valid for all $2 \le m$, all $n$, all
$r \ge 18(2m - 2)$, and all $\pi \in \mathfrak{S}_n^m$. -/
theorem log_chromaticPolynomial_auxGraph_div_le {m : ℕ} (hm : 2 ≤ m) {n r : ℕ}
    (hr : 18 * (2 * m - 2) ≤ r) (π : Fin m → Equiv.Perm (Fin n)) :
    Real.log
        (Polynomial.aeval (r : ℝ) (auxGraph π).chromaticPolynomial /
          ((r : ℝ) ^ (m * edgeCount n) * expectedStackingProb n m r ^ 2)) ≤
      (totalWeight π : ℝ) / ((r : ℝ) - thresholdConst m) +
        chromaticRemConst m * (edgeCount n : ℝ) / (r : ℝ) ^ 3 := by
  have hm1 : 1 ≤ m := by omega
  have hrc : thresholdConst m < (r : ℝ) := by
    rw [thresholdConst_def]
    have hm_cast : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hr_cast : 36 * (m : ℝ) - 36 ≤ r := by
      have hsub : ((18 * (2 * m - 2) : ℕ) : ℝ) = 36 * (m : ℝ) - 36 := by
        have h2 : 2 ≤ 2 * m := by omega
        rw [Nat.cast_mul, Nat.cast_sub h2, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
        ring
      linarith [Nat.cast_le (α := ℝ).2 hr]
    linarith
  have hcomp := add_thresholdConst_mul_div_sq_le_div_sub hm1 (Nat.cast_nonneg (totalWeight π)) hrc
  linarith [log_chromaticPolynomial_auxGraph_div_le_quadratic hm hr π]

/-- Explicit finite-$n$ uniform multiplicative upper bound on $P_{G_\pi}(r)$, valid for all
$2 \le m$, all $n$, all $r \ge 18(2m - 2)$, and all $\pi \in \mathfrak{S}_n^m$. -/
theorem aeval_chromaticPolynomial_auxGraph_le {m : ℕ} (hm : 2 ≤ m) {n r : ℕ}
    (hr : 18 * (2 * m - 2) ≤ r) (π : Fin m → Equiv.Perm (Fin n)) :
    Polynomial.aeval (r : ℝ) (auxGraph π).chromaticPolynomial ≤
      Real.exp (chromaticRemConst m * (edgeCount n : ℝ) / (r : ℝ) ^ 3) *
        (r : ℝ) ^ (m * edgeCount n) * expectedStackingProb n m r ^ 2 *
        Real.exp ((totalWeight π : ℝ) / ((r : ℝ) - thresholdConst m)) := by
  have hmr : m ≤ r := by omega
  have : NeZero r := ⟨by omega⟩
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.2 (by omega)
  have hP_pos : 0 < Polynomial.aeval (r : ℝ) (auxGraph π).chromaticPolynomial :=
    aeval_chromaticPolynomial_auxGraph_pos hm hr π
  have hden_pos : 0 < (r : ℝ) ^ (m * edgeCount n) * expectedStackingProb n m r ^ 2 :=
    mul_pos (pow_pos hr_pos _) (pow_pos (expectedStackingProb_pos_of_le hmr) 2)
  have hexp := Real.exp_le_exp.mpr (log_chromaticPolynomial_auxGraph_div_le hm hr π)
  rw [Real.exp_log (div_pos hP_pos hden_pos), Real.exp_add] at hexp
  have hmul := (div_le_iff₀ hden_pos).mp hexp
  linarith [show
    Real.exp ((totalWeight π : ℝ) / ((r : ℝ) - thresholdConst m)) *
        Real.exp (chromaticRemConst m * (edgeCount n : ℝ) / (r : ℝ) ^ 3) *
        ((r : ℝ) ^ (m * edgeCount n) * expectedStackingProb n m r ^ 2) =
      Real.exp (chromaticRemConst m * (edgeCount n : ℝ) / (r : ℝ) ^ 3) *
        (r : ℝ) ^ (m * edgeCount n) * expectedStackingProb n m r ^ 2 *
        Real.exp ((totalWeight π : ℝ) / ((r : ℝ) - thresholdConst m)) by ring]

/-- Explicit finite-$n$ uniform upper bound on the joint rainbow indicator expectation
$\mathbb{E}[Z_{\mathrm{id}} Z_\pi]$ for $2 \le m$ and $18(2m - 2) \le r$. -/
theorem integral_idStacking_mul_le {m : ℕ} (hm : 2 ≤ m) {n r : ℕ}
    (hr : 18 * (2 * m - 2) ≤ r) (π : Fin m → Equiv.Perm (Fin n)) :
    ∫ χ, (rainbowStackingIndicator χ (idStacking m n) : ℝ) *
        (rainbowStackingIndicator χ π : ℝ) ∂uniformEdgeColoringMeasure m n r ≤
      Real.exp (chromaticRemConst m * (edgeCount n : ℝ) / (r : ℝ) ^ 3) *
        expectedStackingProb n m r ^ 2 *
        Real.exp ((totalWeight π : ℝ) / ((r : ℝ) - thresholdConst m)) := by
  have : NeZero r := ⟨by omega⟩
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.2 (by omega)
  have hpow_ne : (r : ℝ) ^ (m * edgeCount n) ≠ 0 := pow_ne_zero _ hr_pos.ne'
  rw [integral_rainbowStackingIndicator_idStacking_mul π]
  calc
    ((r : ℝ) ^ (m * edgeCount n))⁻¹ *
        Polynomial.aeval (r : ℝ) (auxGraph π).chromaticPolynomial ≤
      ((r : ℝ) ^ (m * edgeCount n))⁻¹ *
        (Real.exp (chromaticRemConst m * (edgeCount n : ℝ) / (r : ℝ) ^ 3) *
          (r : ℝ) ^ (m * edgeCount n) * expectedStackingProb n m r ^ 2 *
          Real.exp ((totalWeight π : ℝ) / ((r : ℝ) - thresholdConst m))) :=
      mul_le_mul_of_nonneg_left (aeval_chromaticPolynomial_auxGraph_le hm hr π) (by positivity)
    _ = Real.exp (chromaticRemConst m * (edgeCount n : ℝ) / (r : ℝ) ^ 3) *
          expectedStackingProb n m r ^ 2 *
          Real.exp ((totalWeight π : ℝ) / ((r : ℝ) - thresholdConst m)) := by
      field_simp

end FiniteChromaticBound

/-! ### 4. Asymptotic Uniform Chromatic Bound and Concrete Witnesses -/

section AsymptoticChromaticBound

/-- Uniform $(1 + o(1))$ upper bound on $P_{G_\pi}(r(n))$ across all $\pi \in \mathfrak{S}_n^m$
whenever $2 \le m$, $1 \le r(n)$ eventually, and $N / r(n)^3 \to 0$. -/
theorem exists_tendsto_zero_chromaticPolynomial_auxGraph_le {m : ℕ} (hm : 2 ≤ m)
    {r : ℕ → ℕ} (hr_pos : ∀ᶠ n in atTop, 1 ≤ r n)
    (hcub : Tendsto (fun n ↦ (edgeCount n : ℝ) / (r n : ℝ) ^ 3) atTop (𝓝 0)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ π : Fin m → Equiv.Perm (Fin n),
        Polynomial.aeval (r n : ℝ) (auxGraph π).chromaticPolynomial ≤
          (1 + ε n) * (r n : ℝ) ^ (m * edgeCount n) *
            expectedStackingProb n m (r n) ^ 2 *
            Real.exp ((totalWeight π : ℝ) / ((r n : ℝ) - thresholdConst m)) := by
  let ε : ℕ → ℝ := fun n ↦
    Real.exp (chromaticRemConst m * (edgeCount n : ℝ) / (r n : ℝ) ^ 3) - 1
  have harg_lim :
      Tendsto (fun n ↦ chromaticRemConst m * (edgeCount n : ℝ) / (r n : ℝ) ^ 3) atTop (𝓝 0) := by
    have hmul := hcub.const_mul (chromaticRemConst m)
    rw [mul_zero] at hmul
    exact hmul.congr fun n ↦ (mul_div_assoc _ _ _).symm
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have hexp_lim :
        Tendsto (fun n ↦ Real.exp (chromaticRemConst m * (edgeCount n : ℝ) / (r n : ℝ) ^ 3))
          atTop (𝓝 1) := by
      simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp harg_lim
    simpa [ε] using hexp_lim.sub_const (1 : ℝ)
  have hr_top := tendsto_palette_atTop_of_edgeCount_div_cube_zero hr_pos hcub
  refine ⟨ε, hε_lim, ?_⟩
  filter_upwards [hr_top.eventually_ge_atTop (18 * (2 * m - 2))] with n hrn π
  have h1 : 1 + ε n = Real.exp (chromaticRemConst m * (edgeCount n : ℝ) / (r n : ℝ) ^ 3) := by
    simp [ε]
  rw [h1]
  exact aeval_chromaticPolynomial_auxGraph_le hm hrn π

/-- Quantified $(1 + \delta)$ form of the uniform chromatic upper bound on $P_{G_\pi}(r(n))$ for
every $\delta > 0$. -/
theorem eventually_chromaticPolynomial_auxGraph_le {m : ℕ} (hm : 2 ≤ m)
    {r : ℕ → ℕ} (hr_pos : ∀ᶠ n in atTop, 1 ≤ r n)
    (hcub : Tendsto (fun n ↦ (edgeCount n : ℝ) / (r n : ℝ) ^ 3) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ π : Fin m → Equiv.Perm (Fin n),
      Polynomial.aeval (r n : ℝ) (auxGraph π).chromaticPolynomial ≤
        (1 + δ) * (r n : ℝ) ^ (m * edgeCount n) *
          expectedStackingProb n m (r n) ^ 2 *
          Real.exp ((totalWeight π : ℝ) / ((r n : ℝ) - thresholdConst m)) := by
  obtain ⟨ε, hε_lim, hε_ev⟩ := exists_tendsto_zero_chromaticPolynomial_auxGraph_le hm hr_pos hcub
  filter_upwards [hr_pos, hε_ev, hε_lim.eventually (isOpen_Iio.mem_nhds hδ)] with
    n hr1 hbound hεδ π
  have : NeZero (r n) := ⟨by omega⟩
  refine (hbound π).trans ?_
  have hnonneg :
      0 ≤ (r n : ℝ) ^ (m * edgeCount n) * expectedStackingProb n m (r n) ^ 2 *
          Real.exp ((totalWeight π : ℝ) / ((r n : ℝ) - thresholdConst m)) := by
    positivity
  have hmul :
      (1 + ε n) * ((r n : ℝ) ^ (m * edgeCount n) * expectedStackingProb n m (r n) ^ 2 *
          Real.exp ((totalWeight π : ℝ) / ((r n : ℝ) - thresholdConst m))) ≤
        (1 + δ) * ((r n : ℝ) ^ (m * edgeCount n) * expectedStackingProb n m (r n) ^ 2 *
          Real.exp ((totalWeight π : ℝ) / ((r n : ℝ) - thresholdConst m))) :=
    mul_le_mul_of_nonneg_right (by linarith [Set.mem_Iio.mp hεδ]) hnonneg
  linarith

/-- Uniform $(1 + o(1))$ upper bound on the joint rainbow indicator expectation
$\mathbb{E}[Z_{\mathrm{id}} Z_\pi]$ across all $\pi \in \mathfrak{S}_n^m$ under $N / r(n)^3 \to 0$.
-/
theorem exists_tendsto_zero_integral_idStacking_mul_le {m : ℕ} (hm : 2 ≤ m)
    {r : ℕ → ℕ} (hr_pos : ∀ᶠ n in atTop, 1 ≤ r n)
    (hcub : Tendsto (fun n ↦ (edgeCount n : ℝ) / (r n : ℝ) ^ 3) atTop (𝓝 0)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ π : Fin m → Equiv.Perm (Fin n),
        ∫ χ, (rainbowStackingIndicator χ (idStacking m n) : ℝ) *
            (rainbowStackingIndicator χ π : ℝ) ∂uniformEdgeColoringMeasure m n (r n) ≤
          (1 + ε n) * expectedStackingProb n m (r n) ^ 2 *
            Real.exp ((totalWeight π : ℝ) / ((r n : ℝ) - thresholdConst m)) := by
  obtain ⟨ε, hε_lim, hε_ev⟩ := exists_tendsto_zero_chromaticPolynomial_auxGraph_le hm hr_pos hcub
  refine ⟨ε, hε_lim, ?_⟩
  filter_upwards [hr_pos, hε_ev] with n hr1 hbound π
  have : NeZero (r n) := ⟨by omega⟩
  have hr_cast_pos : (0 : ℝ) < r n := Nat.cast_pos.2 (by omega)
  have hpow_ne : (r n : ℝ) ^ (m * edgeCount n) ≠ 0 := pow_ne_zero _ hr_cast_pos.ne'
  rw [integral_rainbowStackingIndicator_idStacking_mul π]
  calc
    ((r n : ℝ) ^ (m * edgeCount n))⁻¹ *
        Polynomial.aeval (r n : ℝ) (auxGraph π).chromaticPolynomial ≤
      ((r n : ℝ) ^ (m * edgeCount n))⁻¹ *
        ((1 + ε n) * (r n : ℝ) ^ (m * edgeCount n) *
          expectedStackingProb n m (r n) ^ 2 *
          Real.exp ((totalWeight π : ℝ) / ((r n : ℝ) - thresholdConst m))) :=
      mul_le_mul_of_nonneg_left (hbound π) (by positivity)
    _ = (1 + ε n) * expectedStackingProb n m (r n) ^ 2 *
          Real.exp ((totalWeight π : ℝ) / ((r n : ℝ) - thresholdConst m)) := by
      field_simp

/-- Quantified $(1 + \delta)$ uniform upper bound on the joint rainbow indicator expectation
$\mathbb{E}[Z_{\mathrm{id}} Z_\pi]$ for every $\delta > 0$. -/
theorem eventually_integral_idStacking_mul_le {m : ℕ} (hm : 2 ≤ m)
    {r : ℕ → ℕ} (hr_pos : ∀ᶠ n in atTop, 1 ≤ r n)
    (hcub : Tendsto (fun n ↦ (edgeCount n : ℝ) / (r n : ℝ) ^ 3) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ π : Fin m → Equiv.Perm (Fin n),
      ∫ χ, (rainbowStackingIndicator χ (idStacking m n) : ℝ) *
          (rainbowStackingIndicator χ π : ℝ) ∂uniformEdgeColoringMeasure m n (r n) ≤
        (1 + δ) * expectedStackingProb n m (r n) ^ 2 *
          Real.exp ((totalWeight π : ℝ) / ((r n : ℝ) - thresholdConst m)) := by
  obtain ⟨ε, hε_lim, hε_ev⟩ := exists_tendsto_zero_integral_idStacking_mul_le hm hr_pos hcub
  filter_upwards [hr_pos, hε_ev, hε_lim.eventually (isOpen_Iio.mem_nhds hδ)] with
    n hr1 hbound hεδ π
  have : NeZero (r n) := ⟨by omega⟩
  refine (hbound π).trans ?_
  have hnonneg :
      0 ≤ expectedStackingProb n m (r n) ^ 2 *
          Real.exp ((totalWeight π : ℝ) / ((r n : ℝ) - thresholdConst m)) := by
    positivity
  have hmul :
      (1 + ε n) * (expectedStackingProb n m (r n) ^ 2 *
          Real.exp ((totalWeight π : ℝ) / ((r n : ℝ) - thresholdConst m))) ≤
        (1 + δ) * (expectedStackingProb n m (r n) ^ 2 *
          Real.exp ((totalWeight π : ℝ) / ((r n : ℝ) - thresholdConst m))) :=
    mul_le_mul_of_nonneg_right (by linarith [Set.mem_Iio.mp hεδ]) hnonneg
  linarith

/-- Concrete non-vacuity check instantiating `aeval_chromaticPolynomial_auxGraph_le` at
$(m, n) = (3, 3)$ and the exact Fadnavis threshold $r = 18(2 \cdot 3 - 2) = 72$, confirming strict
positivity of both sides across all stackings $\pi \in \mathfrak{S}_3^3$. -/
theorem aeval_chromaticPolynomial_auxGraph_three_three_at_72 :
    0 < chromaticRemConst 3 ∧
      0 < expectedStackingProb 3 3 72 ∧
      0 < Polynomial.aeval (72 : ℝ) (auxGraph witnessCyclicStacking).chromaticPolynomial ∧
      ∀ π : Fin 3 → Equiv.Perm (Fin 3),
        Polynomial.aeval (72 : ℝ) (auxGraph π).chromaticPolynomial ≤
          Real.exp (chromaticRemConst 3 * (edgeCount 3 : ℝ) / (72 : ℝ) ^ 3) *
            (72 : ℝ) ^ (3 * edgeCount 3) * expectedStackingProb 3 3 72 ^ 2 *
            Real.exp ((totalWeight π : ℝ) / ((72 : ℝ) - thresholdConst 3)) := by
  have hm : 2 ≤ 3 := by decide
  have hr : 18 * (2 * 3 - 2) ≤ 72 := by decide
  exact ⟨chromaticRemConst_pos hm, expectedStackingProb_pos_of_le (by decide),
    aeval_chromaticPolynomial_auxGraph_pos hm hr witnessCyclicStacking,
    fun π ↦ aeval_chromaticPolynomial_auxGraph_le hm hr π⟩

/-- Concrete non-vacuity check instantiating `exists_tendsto_zero_chromaticPolynomial_auxGraph_le`
on $m = 3$ and the palette sequence $r(n) = n + 1$, verifying joint satisfiability of `hr_pos` and
`hcub`. -/
theorem exists_tendsto_zero_chromaticPolynomial_auxGraph_le_succ_palette :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ π : Fin 3 → Equiv.Perm (Fin n),
        Polynomial.aeval ((n + 1 : ℕ) : ℝ) (auxGraph π).chromaticPolynomial ≤
          (1 + ε n) * ((n + 1 : ℕ) : ℝ) ^ (3 * edgeCount n) *
            expectedStackingProb n 3 (n + 1) ^ 2 *
            Real.exp ((totalWeight π : ℝ) / (((n + 1 : ℕ) : ℝ) - thresholdConst 3)) := by
  have hr_pos : ∀ᶠ n in atTop, 1 ≤ n + 1 := Filter.Eventually.of_forall fun _ ↦ by omega
  have hcub : Tendsto (fun n : ℕ ↦ (edgeCount n : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 3) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    rw [Metric.tendsto_nhds] at hinv ⊢
    intro δ hδ
    filter_upwards [hinv δ hδ] with n hn
    have h2 : 2 * edgeCount n ≤ (n + 1) ^ 2 := by
      have hc := Nat.descFactorial_eq_factorial_mul_choose n 2
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one,
        Nat.factorial] at hc
      rw [edgeCount_def]
      have hmul : (n - 1) * n ≤ n * n := Nat.mul_le_mul_right n (Nat.sub_le n 1)
      nlinarith
    have hle : (edgeCount n : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 3 ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
      have hp : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
      have h2r : (edgeCount n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
        have h2c : (2 : ℝ) * (edgeCount n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast h2
        have h0 : (0 : ℝ) ≤ (edgeCount n : ℝ) := by positivity
        linarith
      calc
        (edgeCount n : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 3 ≤
            ((n + 1 : ℕ) : ℝ) ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 3 :=
          div_le_div_of_nonneg_right h2r (by positivity)
        _ = 1 / ((n + 1 : ℕ) : ℝ) := by field_simp
    have hnonneg : 0 ≤ (edgeCount n : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 3 := by positivity
    rw [Real.dist_0_eq_abs, abs_of_nonneg hnonneg]
    rw [Real.dist_0_eq_abs] at hn
    exact lt_of_le_of_lt hle ((le_abs_self _).trans_lt hn)
  exact exists_tendsto_zero_chromaticPolynomial_auxGraph_le (m := 3) (by decide) hr_pos hcub

end AsymptoticChromaticBound

end Papers.arxiv_2606_31376
