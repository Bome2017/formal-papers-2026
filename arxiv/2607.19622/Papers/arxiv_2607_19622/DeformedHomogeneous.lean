module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "Negative-index
   $u$-deformed homogeneous functions and Ramanujan partial theta functions", arXiv:2607.19622v1,
   https://arxiv.org/abs/2607.19622. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19622.Preliminaries
public import Mathlib.Analysis.Analytic.OfScalars

import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Complex-Order $u$-Deformed Homogeneous Functions

Formalization of Section 3 of `arXiv:2607.19622v1` (Ronald Orozco López, *Negative-index
$u$-deformed homogeneous functions and Ramanujan partial theta functions*), developing the
algebraic, hypergeometric, analytic, and $q$-difference theory of $\mathrm{R}_\alpha(x, y; u \mid
q)$.

## Main declarations

* `formalDeformedHomogeneous`, `deformedHomogeneousTerm`, `deformedHomogeneous`,
  `deformedHomogeneousPoly`, `deformedHomogeneousPSeries`, `deformedHomogeneous_zero_y`,
  `deformedHomogeneous_zero_order`, `deformedHomogeneous_one_order`, `deformedHomogeneous_zero_u`,
  `formalDeformedHomogeneous_natCast`, `deformedHomogeneous_natCast_eq_sum`,
  `deformedHomogeneous_natCast_eq_eval_poly`.
* `deformedHomogeneousTerm_eq_qPochhammer`, `deformedHomogeneous_eq_qPochhammer_tsum`,
  `deformedHomogeneousTerm_neg`, `deformedHomogeneous_neg_eq_tsum`,
  `formalDeformedHomogeneous_neg_one`, `deformedHomogeneous_neg_one`,
  `deformedHomogeneous_eq_deformedBasicHypergeom`.
* `summable_norm_deformedHomogeneousTerm_natCast`, `differentiable_deformedHomogeneous_natCast`,
  `deformedHomogeneousPSeries_natCast_radius`, `summable_norm_deformedHomogeneousTerm_of_lt`,
  `differentiable_deformedHomogeneous_of_lt`, `deformedHomogeneousPSeries_radius_of_lt`,
  `summable_norm_deformedHomogeneousTerm_of_eq`, `differentiableOn_deformedHomogeneous_of_eq`,
  `deformedHomogeneousPSeries_radius_of_eq`, `summable_norm_deformedHomogeneousTerm`,
  `summable_deformedHomogeneousTerm`.
* `errata_conver_complex_period_counterexample`, `not_summable_deformedHomogeneousTerm_of_gt`,
  `deformedHomogeneousPSeries_radius_eq_zero_of_gt`,
  `deformedHomogeneousPSeries_radius_eq_zero_of_real_not_nat`, `undeformedHomogeneous`,
  `undeformedHomogeneousPSeries`, `not_summable_undeformedHomogeneous_of_forall`,
  `undeformedHomogeneousPSeries_radius_eq_zero`, `differentiable_deformedHomogeneous_neg_nat`,
  `summable_norm_deformedHomogeneousTerm_neg_nat_of_eq`,
  `differentiableOn_deformedHomogeneous_neg_nat_of_eq`,
  `deformedHomogeneousPSeries_neg_nat_radius_of_eq`,
  `not_summable_deformedHomogeneousTerm_neg_nat_of_gt`,
  `deformedHomogeneousPSeries_neg_nat_radius_eq_zero_of_gt`.
* `formalDeformedHomogeneous_add_one_first`, `deformedHomogeneous_add_one_first_of_summable`,
  `deformedHomogeneous_add_one_first`, `formalDeformedHomogeneous_add_one_second`,
  `deformedHomogeneous_add_one_second_of_summable`, `deformedHomogeneous_add_one_second`,
  `formalDeformedHomogeneous_sub_mul_q`, `jacksonDiff_deformedHomogeneous_first_of_summable`,
  `jacksonDiff_deformedHomogeneous_first`, `formalJacksonDiff_formalDeformedHomogeneous`,
  `jacksonDiff_deformedHomogeneous_second_of_summable`, `jacksonDiff_deformedHomogeneous_second`,
  `jacksonDiff_iter_deformedHomogeneous_first_of_summable`,
  `jacksonDiff_iter_deformedHomogeneous_first`, `formalDeformedHomogeneous_iter_diff_first`,
  `formalJacksonDiff_iter_formalDeformedHomogeneous`,
  `jacksonDiff_iter_deformedHomogeneous_second_of_summable`,
  `jacksonDiff_iter_deformedHomogeneous_second`.

## Source correspondence

* Section 3.1 (`main.tex` lines 239–348): `formalDeformedHomogeneous`, `deformedHomogeneous`,
  `deformedHomogeneousPoly`, `deformedHomogeneous_natCast_eq_sum`,
  `deformedHomogeneous_eq_qPochhammer_tsum`,
  `deformedHomogeneous_neg_eq_tsum`, and Proposition 1
  (`deformedHomogeneous_eq_deformedBasicHypergeom`, lines 294–310).
* Section 3.3 (`main.tex` lines 365–467): Theorem 1 (lines 371–391), Remark 1
  (`undeformedHomogeneous`, `undeformedHomogeneousPSeries`, lines 416–457), and Corollary 1
  (lines 459–466).
* Section 3.4 (`main.tex` lines 468–570): Proposition 2 (lines 475–526, Eq. (20) at line 506).

## Formalization Notes

* In Theorem 1(2)(c) (`main.tex` line 388) and Remark 1 (`main.tex` line 431) of
  `arXiv:2607.19622v1`, the divergence hypothesis $\alpha \notin \mathbb{N}_0$ for $\alpha \in
  \mathbb{C}$ overlooks the imaginary period $2 \pi i / \ln q$ of $\alpha \mapsto q^\alpha$: when
  $\alpha = n + 2 \pi i m / \ln q$ with $n \in \mathbb{N}_0$ and $m \in \mathbb{Z} \setminus \{0\}$,
  one has $\alpha \notin \mathbb{N}_0$ yet $q^\alpha = q^n$, so $\begin{bmatrix} \alpha \\ k
  \end{bmatrix}_q = 0$ for $k > n$ and the series terminates with infinite radius of convergence
  (`errata_conver_complex_period_counterexample`). Replacing $\alpha \notin \mathbb{N}_0$ by
  $\forall n \in \mathbb{N}, q^\alpha \ne q^n$ (equivalent to $\alpha \notin \mathbb{N}_0$ for real
  $\alpha$; see `deformedHomogeneousPSeries_radius_eq_zero_of_real_not_nat`) restores the zero
  radius of convergence (`deformedHomogeneousPSeries_radius_eq_zero_of_gt`).
-/

public section

open scoped PowerSeries NNReal

namespace Papers.arxiv_2607_19622

/-! ### Private analytic and complex-power helpers -/

private lemma choose_two_succ' (k : ℕ) : (k + 1).choose 2 = k.choose 2 + k := by
  rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, add_comm]

private lemma choose_two_add_two_ne_zero (k : ℕ) : (k + 2).choose 2 ≠ 0 := by
  rw [choose_two_succ' (k + 1), choose_two_succ' k]; omega

private lemma norm_ofReal_lt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : ‖(q : ℂ)‖ < 1 := by
  rw [Complex.norm_of_nonneg hq0.le]; exact hq1

private lemma norm_u_mul_q_zpow {q : ℝ} (hq0 : 0 < q) (u : ℂ) :
    ‖u‖ * ‖(q : ℂ)‖ ^ ((1 : ℤ) + (0 : ℕ) - (2 : ℕ)) = ‖u‖ / q := by
  have hd : ((1 : ℤ) + (0 : ℕ) - (2 : ℕ)) = -1 := by omega
  rw [hd, zpow_neg_one, Complex.norm_of_nonneg hq0.le, div_eq_mul_inv]

private lemma ofReal_mul_cpow {q : ℝ} (hq : 0 < q) {x : ℂ} (hx : x ≠ 0) (β : ℂ) :
    ((q : ℂ) * x) ^ β = (q : ℂ) ^ β * x ^ β := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hqC hx), Complex.log_ofReal_mul hq hx,
    Complex.ofReal_log hq.le, add_mul, Complex.exp_add, ← Complex.cpow_def_of_ne_zero hqC,
    ← Complex.cpow_def_of_ne_zero hx]

private lemma cpow_ne_zero_of_ne_zero {z : ℂ} (hz : z ≠ 0) (β : ℂ) : z ^ β ≠ 0 := by
  rw [Complex.cpow_def_of_ne_zero hz]; exact Complex.exp_ne_zero _

private lemma mul_cpow_eq_cpow_add_one {x : ℂ} (hx : x ≠ 0) (β : ℂ) :
    x * x ^ β = x ^ (β + 1) := by
  calc x * x ^ β = x ^ (1 : ℂ) * x ^ β := by rw [Complex.cpow_one]
    _ = x ^ (β + 1) := by rw [← Complex.cpow_add _ _ hx, add_comm]

private lemma one_sub_pow_ne_zero_of_lt {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) :
    1 - (q : ℂ) ^ (k + 1) ≠ 0 := by
  have hlt : ‖(q : ℂ) ^ (k + 1)‖ < 1 := by
    rw [norm_pow, Complex.norm_of_nonneg hq0.le]
    exact pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero k)
  intro h; rw [(sub_eq_zero.mp h).symm, norm_one] at hlt; exact lt_irrefl 1 hlt

private lemma differentiableOn_tsum_pow {c : ℕ → ℂ} {R : ℝ}
    (hs : Summable fun n : ℕ ↦ ‖c n‖ * R ^ n) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∑' n : ℕ, c n * z ^ n) (Metric.ball 0 R) := by
  refine Complex.differentiableOn_tsum_of_summable_norm hs (fun _ ↦ by fun_prop)
    Metric.isOpen_ball fun n w hw ↦ ?_
  rw [Metric.mem_ball, dist_zero_right] at hw; rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw.le n) (norm_nonneg _)

private lemma deriv_tsum_pow_zero {c : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (hs : Summable fun n : ℕ ↦ ‖c n‖ * R ^ n) :
    deriv (fun z : ℂ ↦ ∑' n : ℕ, c n * z ^ n) 0 = c 1 := by
  let h : ℂ → ℂ := fun z ↦ ∑' n : ℕ, c (n + 1) * z ^ n
  have hs_shift : Summable fun n : ℕ ↦ ‖c (n + 1)‖ * R ^ n := by
    refine (((summable_nat_add_iff 1).mpr hs).mul_left R⁻¹).congr fun n ↦ ?_
    have hR1 : R⁻¹ * R = 1 := inv_mul_cancel₀ hR.ne'
    rw [pow_succ]; linear_combination ‖c (n + 1)‖ * R ^ n * hR1
  have hd_h : DifferentiableAt ℂ h 0 := (differentiableOn_tsum_pow hs_shift).differentiableAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR))
  have hh0 : h 0 = c 1 := by
    dsimp only [h]; rw [tsum_eq_single 0 (fun k hk ↦ by simp [zero_pow hk])]; simp
  have heq : (fun z : ℂ ↦ ∑' n : ℕ, c n * z ^ n) =ᶠ[nhds (0 : ℂ)] fun z ↦ c 0 + z * h z := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR)] with z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hsz : Summable fun n : ℕ ↦ c n * z ^ n :=
      Summable.of_norm (hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz.le n) (norm_nonneg _))
    rw [hsz.tsum_eq_zero_add, pow_zero, mul_one]; congr 1
    dsimp only [h]; rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by rw [pow_succ]; ring
  have hderiv : HasDerivAt (fun z : ℂ ↦ c 0 + z * h z) (c 1) 0 := by
    simpa [hh0] using ((hasDerivAt_id (0 : ℂ)).mul hd_h.hasDerivAt).const_add (c 0)
  exact (hderiv.congr_of_eventuallyEq heq).deriv

/-! ### Definitions, special values, and hypergeometric representation -/

section DefinitionsAndRepresentations

/-- Formal power series $\sum_{k \ge 0} \begin{bmatrix} \alpha \\ k \end{bmatrix}_q u^{\binom{k}{2}}
x^{\alpha - k} X^k$ in `ℂ⟦X⟧` representing $\mathrm{R}_\alpha(x, X; u \mid q)$. -/
noncomputable def formalDeformedHomogeneous (α x u : ℂ) (q : ℝ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun k ↦ genQBinom (q : ℂ) α k * u ^ (k.choose 2) * x ^ (α - (k : ℂ))

/-- Defining formula for `formalDeformedHomogeneous`. -/
theorem formalDeformedHomogeneous_def (α x u : ℂ) (q : ℝ) :
    formalDeformedHomogeneous α x u q =
      PowerSeries.mk fun k ↦ genQBinom (q : ℂ) α k * u ^ (k.choose 2) * x ^ (α - (k : ℂ)) := by rfl

/-- Coefficient evaluation for `formalDeformedHomogeneous`. -/
@[simp, grind =] theorem coeff_formalDeformedHomogeneous (α x u : ℂ) (q : ℝ) (k : ℕ) :
    PowerSeries.coeff k (formalDeformedHomogeneous α x u q) =
      genQBinom (q : ℂ) α k * u ^ (k.choose 2) * x ^ (α - (k : ℂ)) := PowerSeries.coeff_mk k _

/-- Constant coefficient $[X^0] \mathrm{R}_\alpha(x, X; u \mid q) = x^\alpha$. -/
@[simp, grind =] theorem constantCoeff_formalDeformedHomogeneous (α x u : ℂ) (q : ℝ) :
    PowerSeries.constantCoeff (formalDeformedHomogeneous α x u q) = x ^ α := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_formalDeformedHomogeneous]; simp

/-- The $k$-th series term $\begin{bmatrix} \alpha \\ k \end{bmatrix}_q u^{\binom{k}{2}}
x^{\alpha - k} y^k$ of $\mathrm{R}_\alpha(x, y; u \mid q)$. -/
noncomputable def deformedHomogeneousTerm (α x y u : ℂ) (q : ℝ) (k : ℕ) : ℂ :=
  genQBinom (q : ℂ) α k * u ^ (k.choose 2) * x ^ (α - (k : ℂ)) * y ^ k

/-- Defining formula for `deformedHomogeneousTerm`. -/
theorem deformedHomogeneousTerm_def (α x y u : ℂ) (q : ℝ) (k : ℕ) :
    deformedHomogeneousTerm α x y u q k =
      genQBinom (q : ℂ) α k * u ^ (k.choose 2) * x ^ (α - (k : ℂ)) * y ^ k := by rfl

/-- Relation between `deformedHomogeneousTerm` and `formalDeformedHomogeneous` coefficients. -/
theorem deformedHomogeneousTerm_eq_coeff_mul_pow (α x y u : ℂ) (q : ℝ) (k : ℕ) :
    deformedHomogeneousTerm α x y u q k =
      PowerSeries.coeff k (formalDeformedHomogeneous α x u q) * y ^ k := by
  rw [deformedHomogeneousTerm_def, coeff_formalDeformedHomogeneous]

/-- At index `k = 0`, `deformedHomogeneousTerm α x y u q 0 = x ^ α` (including at $u = 0$). -/
@[simp, grind =] theorem deformedHomogeneousTerm_zero (α x y u : ℂ) (q : ℝ) :
    deformedHomogeneousTerm α x y u q 0 = x ^ α := by simp [deformedHomogeneousTerm_def]

/-- At index `k = 1`, `deformedHomogeneousTerm` is $((1 - q^\alpha)/(1 - q)) x^{\alpha - 1} y$. -/
theorem deformedHomogeneousTerm_one (α x y u : ℂ) (q : ℝ) :
    deformedHomogeneousTerm α x y u q 1 =
      ((1 - (q : ℂ) ^ α) / (1 - (q : ℂ))) * x ^ (α - 1) * y := by simp [deformedHomogeneousTerm_def]

/-- Complex-order $u$-deformed homogeneous function $\mathrm{R}_\alpha(x, y; u \mid q)$. -/
noncomputable def deformedHomogeneous (α x y u : ℂ) (q : ℝ) : ℂ :=
  ∑' k : ℕ, deformedHomogeneousTerm α x y u q k

/-- Defining `tsum` formula for `deformedHomogeneous`. -/
theorem deformedHomogeneous_def (α x y u : ℂ) (q : ℝ) :
    deformedHomogeneous α x y u q = ∑' k : ℕ, deformedHomogeneousTerm α x y u q k := by rfl

/-- Initial value $\mathrm{R}_\alpha(x, 0; u \mid q) = x^\alpha$ at $y = 0$. -/
@[simp, grind =] theorem deformedHomogeneous_zero_y (α x u : ℂ) (q : ℝ) :
    deformedHomogeneous α x 0 u q = x ^ α := by
  rw [deformedHomogeneous_def, tsum_eq_single 0 (fun k hk ↦ by
    simp [deformedHomogeneousTerm_def, zero_pow hk]), deformedHomogeneousTerm_zero]

/-- Polynomial $\mathrm{R}_n(x, X; u \mid q) \in \mathbb{C}[X]$ for order $n \in \mathbb{N}$. -/
noncomputable def deformedHomogeneousPoly (n : ℕ) (x u : ℂ) (q : ℝ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C (QAnalogue.qBinom (q : ℂ) n k * u ^ (k.choose 2) * x ^ (n - k)) * Polynomial.X ^ k

/-- Defining formula for `deformedHomogeneousPoly`. -/
theorem deformedHomogeneousPoly_def (n : ℕ) (x u : ℂ) (q : ℝ) :
    deformedHomogeneousPoly n x u q =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (QAnalogue.qBinom (q : ℂ) n k * u ^ (k.choose 2) * x ^ (n - k)) *
          Polynomial.X ^ k := by rfl

/-- Evaluation formula for `deformedHomogeneousPoly` at $y \in \mathbb{C}$. -/
theorem eval_deformedHomogeneousPoly (n : ℕ) (x y u : ℂ) (q : ℝ) :
    (deformedHomogeneousPoly n x u q).eval y =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom (q : ℂ) n k * u ^ (k.choose 2) * x ^ (n - k) * y ^ k := by
  rw [deformedHomogeneousPoly_def, ← Polynomial.coe_evalRingHom, map_sum]; simp

/-- Formal multilinear power series in $y$ for $\mathrm{R}_\alpha(x, y; u \mid q)$. -/
noncomputable def deformedHomogeneousPSeries (α x u : ℂ) (q : ℝ) :
    FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ
    (fun k ↦ genQBinom (q : ℂ) α k * u ^ (k.choose 2) * x ^ (α - (k : ℂ)))

/-- Defining formula for `deformedHomogeneousPSeries`. -/
theorem deformedHomogeneousPSeries_def (α x u : ℂ) (q : ℝ) :
    deformedHomogeneousPSeries α x u q =
      FormalMultilinearSeries.ofScalars ℂ
        (fun k ↦ genQBinom (q : ℂ) α k * u ^ (k.choose 2) * x ^ (α - (k : ℂ))) := by rfl

/-- Scalar coefficient extraction for `deformedHomogeneousPSeries`. -/
@[simp, grind =] theorem coeff_deformedHomogeneousPSeries (α x u : ℂ) (q : ℝ) (k : ℕ) :
    (deformedHomogeneousPSeries α x u q).coeff k =
      genQBinom (q : ℂ) α k * u ^ (k.choose 2) * x ^ (α - (k : ℂ)) := by
  rw [deformedHomogeneousPSeries_def, FormalMultilinearSeries.coeff_ofScalars]

/-- Applying `deformedHomogeneousPSeries α x u q k` to $(y, \dots, y)$ yields
`deformedHomogeneousTerm`. -/
theorem deformedHomogeneousPSeries_apply_eq (α x y u : ℂ) (q : ℝ) (k : ℕ) :
    deformedHomogeneousPSeries α x u q k (fun _ ↦ y) = deformedHomogeneousTerm α x y u q k := by
  rw [deformedHomogeneousPSeries_def, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    deformedHomogeneousTerm_def]

/-- `(deformedHomogeneousPSeries α x u q).sum y` coincides with `deformedHomogeneous α x y u q`. -/
theorem deformedHomogeneousPSeries_sum_eq (α x y u : ℂ) (q : ℝ) :
    (deformedHomogeneousPSeries α x u q).sum y = deformedHomogeneous α x y u q := by
  rw [FormalMultilinearSeries.sum, deformedHomogeneous_def]
  exact tsum_congr (deformedHomogeneousPSeries_apply_eq α x y u q)

private lemma genQBinom_zero_left_succ (q : ℂ) (k : ℕ) : genQBinom q 0 (k + 1) = 0 := by
  rw [genQBinom_def, Finset.prod_range_succ' _ k]; simp

/-- At order $\alpha = 0$, `formalDeformedHomogeneous 0 x u q = 1`. -/
@[simp, grind =] theorem formalDeformedHomogeneous_zero_order (x u : ℂ) (q : ℝ) :
    formalDeformedHomogeneous 0 x u q = 1 := by ext (_ | k) <;> simp [genQBinom_zero_left_succ]

/-- At order $\alpha = 0$, $\mathrm{R}_0(x, y; u \mid q) = 1$. -/
@[simp, grind =] theorem deformedHomogeneous_zero_order (x y u : ℂ) (q : ℝ) :
    deformedHomogeneous 0 x y u q = 1 := by
  rw [deformedHomogeneous_def, tsum_eq_single 0]
  · simp
  · intro k hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    simp [deformedHomogeneousTerm_def, genQBinom_zero_left_succ]

private lemma genQBinom_one_left_add_two (q : ℂ) (k : ℕ) : genQBinom q 1 (k + 2) = 0 := by
  rw [genQBinom_def, Finset.prod_eq_zero (i := 1) (Finset.mem_range.mpr (by omega)) (by simp),
    zero_div]

/-- At order $\alpha = 1$ with $q \ne 1$, `formalDeformedHomogeneous 1 x u q = C x + X`. -/
theorem formalDeformedHomogeneous_one_order {q : ℝ} (hq : q ≠ 1) (x u : ℂ) :
    formalDeformedHomogeneous 1 x u q = PowerSeries.C x + PowerSeries.X := by
  have h1q : 1 - (q : ℂ) ≠ 0 := sub_ne_zero.mpr (fun h ↦ hq (by exact_mod_cast h.symm))
  ext (_ | _ | k) <;> simp [div_self h1q, genQBinom_one_left_add_two, PowerSeries.coeff_X]

/-- At order $\alpha = 1$ with $q \ne 1$, $\mathrm{R}_1(x, y; u \mid q) = x + y$. -/
theorem deformedHomogeneous_one_order {q : ℝ} (hq : q ≠ 1) (x y u : ℂ) :
    deformedHomogeneous 1 x y u q = x + y := by
  have h1q : 1 - (q : ℂ) ≠ 0 := sub_ne_zero.mpr (fun h ↦ hq (by exact_mod_cast h.symm))
  rw [deformedHomogeneous_def, tsum_eq_sum (s := Finset.range 2)]
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [deformedHomogeneousTerm_one, div_self h1q]
  · intro k hk; rw [Finset.mem_range, not_lt] at hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    simp [deformedHomogeneousTerm_def, genQBinom_one_left_add_two]

/-- At $u = 0$ ($0^0 = 1$), `formalDeformedHomogeneous` reduces to its constant and linear terms. -/
theorem formalDeformedHomogeneous_zero_u (α x : ℂ) (q : ℝ) :
    formalDeformedHomogeneous α x 0 q =
      PowerSeries.C (x ^ α) +
        PowerSeries.C (((1 - (q : ℂ) ^ α) / (1 - (q : ℂ))) * x ^ (α - 1)) * PowerSeries.X := by
  ext (_ | _ | k) <;> simp [choose_two_add_two_ne_zero]

/-- At $u = 0$ ($0^0 = 1$), $\mathrm{R}_\alpha(x, y; 0 \mid q) = x^\alpha +
\frac{1 - q^\alpha}{1 - q} x^{\alpha - 1} y$. -/
theorem deformedHomogeneous_zero_u (α x y : ℂ) (q : ℝ) :
    deformedHomogeneous α x y 0 q =
      x ^ α + ((1 - (q : ℂ) ^ α) / (1 - (q : ℂ))) * x ^ (α - 1) * y := by
  rw [deformedHomogeneous_def, tsum_eq_sum (s := Finset.range 2)]
  · rw [Finset.sum_range_succ, Finset.sum_range_one, deformedHomogeneousTerm_zero,
      deformedHomogeneousTerm_one]
  · intro k hk; rw [Finset.mem_range, not_lt] at hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    simp [deformedHomogeneousTerm_def, zero_pow (choose_two_add_two_ne_zero m)]

/-- Polynomial specialization of `formalDeformedHomogeneous` at $\alpha = n \in \mathbb{N}$. -/
theorem formalDeformedHomogeneous_natCast {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) (x u : ℂ) :
    formalDeformedHomogeneous (n : ℂ) x u q =
      ∑ k ∈ Finset.range (n + 1),
        PowerSeries.C (QAnalogue.qBinom (q : ℂ) n k * u ^ (k.choose 2) * x ^ (n - k)) *
          PowerSeries.X ^ k := by
  ext m
  rw [coeff_formalDeformedHomogeneous, genQBinom_natCast (norm_ofReal_lt_one hq0 hq1) n m, map_sum]
  simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  rcases le_or_gt m n with hmn | hnm
  · rw [Finset.sum_eq_single m (fun k _ hkm ↦ by simp [Ne.symm hkm])
      (fun hm ↦ absurd (Finset.mem_range.mpr (by omega)) hm)]
    simp only [↓reduceIte, mul_one, ← Nat.cast_sub hmn, Complex.cpow_natCast]
  · rw [QAnalogue.qBinom_eq_zero_of_lt _ hnm, zero_mul, zero_mul, Finset.sum_eq_zero]
    intro k hk; rw [Finset.mem_range] at hk; simp [show m ≠ k by omega]

/-- Polynomial truncation of $\mathrm{R}_n(x, y; u \mid q)$ for $n \in \mathbb{N}$, $0 < q < 1$. -/
theorem deformedHomogeneous_natCast_eq_sum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ)
    (x y u : ℂ) :
    deformedHomogeneous (n : ℂ) x y u q =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom (q : ℂ) n k * u ^ (k.choose 2) * x ^ (n - k) * y ^ k := by
  have hq_norm := norm_ofReal_lt_one hq0 hq1
  rw [deformedHomogeneous_def, tsum_eq_sum (s := Finset.range (n + 1))]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_range] at hk
    rw [deformedHomogeneousTerm_def, genQBinom_natCast hq_norm n k,
      ← Nat.cast_sub (by omega : k ≤ n), Complex.cpow_natCast]
  · intro k hk; rw [Finset.mem_range, not_lt] at hk
    rw [deformedHomogeneousTerm_def, genQBinom_natCast hq_norm n k,
      QAnalogue.qBinom_eq_zero_of_lt _ hk, zero_mul, zero_mul, zero_mul]

/-- Agreement of $\mathrm{R}_n(x, y; u \mid q)$ with `(deformedHomogeneousPoly n x u q).eval y`. -/
theorem deformedHomogeneous_natCast_eq_eval_poly {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ)
    (x y u : ℂ) :
    deformedHomogeneous (n : ℂ) x y u q = (deformedHomogeneousPoly n x u q).eval y := by
  rw [deformedHomogeneous_natCast_eq_sum hq0 hq1, eval_deformedHomogeneousPoly]

/-- Termwise $q$-Pochhammer representation of `deformedHomogeneousTerm` ($0 < q$, $x \ne 0$). -/
theorem deformedHomogeneousTerm_eq_qPochhammer {q : ℝ} (hq : 0 < q) {x : ℂ} (hx : x ≠ 0)
    (α y u : ℂ) (k : ℕ) :
    deformedHomogeneousTerm α x y u q k =
      x ^ α * ((u / (q : ℂ)) ^ (k.choose 2) *
        (TauCeti.qPochhammer ((q : ℂ) ^ (-α)) (q : ℂ) k /
          TauCeti.qPochhammer (q : ℂ) (q : ℂ) k) *
        (-(q : ℂ) ^ α * (y / x)) ^ k) := by
  rw [deformedHomogeneousTerm_def,
    genQBinom_eq_qPochhammer_div (Complex.ofReal_ne_zero.mpr hq.ne') α k,
    Complex.cpow_sub α (k : ℂ) hx, Complex.cpow_natCast, div_pow u (q : ℂ) (k.choose 2),
    mul_pow (-(q : ℂ) ^ α) (y / x) k, div_pow y x k]; ring

/-- Series $q$-Pochhammer representation of $\mathrm{R}_\alpha(x, y; u \mid q)$ for $0 < q$,
$x \ne 0$. -/
theorem deformedHomogeneous_eq_qPochhammer_tsum {q : ℝ} (hq : 0 < q) {x : ℂ} (hx : x ≠ 0)
    (α y u : ℂ) :
    deformedHomogeneous α x y u q =
      x ^ α * ∑' k : ℕ,
        (u / (q : ℂ)) ^ (k.choose 2) *
          (TauCeti.qPochhammer ((q : ℂ) ^ (-α)) (q : ℂ) k /
            TauCeti.qPochhammer (q : ℂ) (q : ℂ) k) *
          (-(q : ℂ) ^ α * (y / x)) ^ k := by
  rw [deformedHomogeneous_def, ← tsum_mul_left]
  exact tsum_congr (deformedHomogeneousTerm_eq_qPochhammer hq hx α y u)

/-- Termwise negative-order identity for `deformedHomogeneousTerm (-α)` ($0 < q$, $x \ne 0$). -/
theorem deformedHomogeneousTerm_neg {q : ℝ} (hq : 0 < q) {x : ℂ} (hx : x ≠ 0) (α y u : ℂ)
    (k : ℕ) :
    deformedHomogeneousTerm (-α) x y u q k =
      (x ^ α)⁻¹ * (genQBinom (q : ℂ) (α + (k : ℂ) - 1) k * (u / (q : ℂ)) ^ (k.choose 2) *
        (-(y / ((q : ℂ) ^ α * x))) ^ k) := by
  rw [deformedHomogeneousTerm_def, genQBinom_neg (Complex.ofReal_ne_zero.mpr hq.ne') α k,
    Complex.cpow_sub (-α) (k : ℂ) hx, Complex.cpow_neg x α, Complex.cpow_natCast,
    Complex.cpow_neg (q : ℂ) α, div_pow u (q : ℂ) (k.choose 2),
    show -(y / ((q : ℂ) ^ α * x)) = -((q : ℂ) ^ α)⁻¹ * (y / x) by
      rw [div_mul_eq_div_div_swap]; ring,
    mul_pow (-((q : ℂ) ^ α)⁻¹) (y / x) k, div_pow y x k]; ring

/-- Negative-order generating-function expansion of $\mathrm{R}_{-\alpha}(x, y; u \mid q)$. -/
theorem deformedHomogeneous_neg_eq_tsum {q : ℝ} (hq : 0 < q) {x : ℂ} (hx : x ≠ 0) (α y u : ℂ) :
    deformedHomogeneous (-α) x y u q =
      (x ^ α)⁻¹ * ∑' k : ℕ,
        genQBinom (q : ℂ) (α + (k : ℂ) - 1) k * (u / (q : ℂ)) ^ (k.choose 2) *
          (-(y / ((q : ℂ) ^ α * x))) ^ k := by
  rw [deformedHomogeneous_def, ← tsum_mul_left]
  exact tsum_congr (deformedHomogeneousTerm_neg hq hx α y u)

/-- Formal power series identity $\mathrm{R}_{-1}(x, X; u \mid q) = x^{-1} \Theta(-X / (q x),
u / q)$. -/
theorem formalDeformedHomogeneous_neg_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x : ℂ}
    (hx : x ≠ 0) (u : ℂ) :
    formalDeformedHomogeneous (-1) x u q =
      x⁻¹ • PowerSeries.rescale (-(1 / ((q : ℂ) * x))) (formalPartialTheta (u / (q : ℂ))) := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  ext k
  have hqqk := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one (norm_ofReal_lt_one hq0 hq1) k
  rw [coeff_formalDeformedHomogeneous, PowerSeries.coeff_smul, PowerSeries.coeff_rescale,
    coeff_formalPartialTheta, smul_eq_mul, genQBinom_neg_one hqC hqqk,
    Complex.cpow_sub (-1) (k : ℂ) hx, Complex.cpow_neg_one, Complex.cpow_natCast,
    choose_two_succ' k, pow_add (q : ℂ) (k.choose 2) k, mul_inv, div_pow u (q : ℂ) (k.choose 2),
    show -(1 / ((q : ℂ) * x)) = (-1 : ℂ) * (q : ℂ)⁻¹ * x⁻¹ by rw [one_div, mul_inv]; ring,
    mul_pow, mul_pow, inv_pow, inv_pow]; ring

/-- Analytic identity $\mathrm{R}_{-1}(x, y; u \mid q) = x^{-1} \Theta(-y / (q x), u / q)$. -/
theorem deformedHomogeneous_neg_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x : ℂ} (hx : x ≠ 0)
    (y u : ℂ) :
    deformedHomogeneous (-1) x y u q =
      x⁻¹ * partialTheta (-(y / ((q : ℂ) * x))) (u / (q : ℂ)) := by
  have h := deformedHomogeneous_neg_eq_tsum hq0 hx 1 y u
  rw [Complex.cpow_one, Complex.cpow_one] at h; rw [h, partialTheta_def]; congr 1
  refine tsum_congr fun k ↦ ?_
  have hqqk := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one (norm_ofReal_lt_one hq0 hq1) k
  rw [show (1 : ℂ) + (k : ℂ) - 1 = (k : ℂ) by ring, genQBinom_natCast_self hqqk, one_mul,
    partialThetaTerm_def]

/-- Termwise ${}_2\Phi_0$ representation of `deformedHomogeneousTerm` for $0 < q$ and $x \ne 0$. -/
theorem deformedHomogeneousTerm_eq_deformedBasicHypergeomTerm {q : ℝ} (hq : 0 < q) {x : ℂ}
    (hx : x ≠ 0) (α y u : ℂ) (k : ℕ) :
    deformedHomogeneousTerm α x y u q k =
      x ^ α * deformedBasicHypergeomTerm ![(q : ℂ) ^ (-α), 0] ![] (q : ℂ) u
        ((q : ℂ) ^ α * (y / x)) k := by
  rw [deformedHomogeneousTerm_eq_qPochhammer hq hx,
    deformedBasicHypergeomTerm_eq_mul_multiQPochhammer, multiQPochhammer_empty, mul_one,
    multiQPochhammer_def, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_zero, TauCeti.qPochhammer_zero_left, mul_one]
  have hd : ((1 : ℤ) + (0 : ℕ) - (2 : ℕ)) = -1 := by omega
  have hsign : ((-1 : ℂ) ^ k)⁻¹ = (-1 : ℂ) ^ k := by rw [← inv_pow]; norm_num
  rw [hd, zpow_neg_one, mul_inv, hsign, div_pow u (q : ℂ) (k.choose 2),
    show -(q : ℂ) ^ α * (y / x) = (-1 : ℂ) * ((q : ℂ) ^ α * (y / x)) by ring,
    mul_pow (-1 : ℂ) ((q : ℂ) ^ α * (y / x)) k]; ring

/-- Deformed basic hypergeometric representation $\mathrm{R}_\alpha(x, y; u \mid q) = x^\alpha\,
{}_2\Phi_0(q^{-\alpha}, 0; -; q, u, q^\alpha y / x)$ for $0 < q$ and $x \ne 0$. -/
theorem deformedHomogeneous_eq_deformedBasicHypergeom {q : ℝ} (hq : 0 < q) {x : ℂ} (hx : x ≠ 0)
    (α y u : ℂ) :
    deformedHomogeneous α x y u q =
      x ^ α * deformedBasicHypergeom ![(q : ℂ) ^ (-α), 0] ![] (q : ℂ) u
        ((q : ℂ) ^ α * (y / x)) := by
  rw [deformedHomogeneous_def, deformedBasicHypergeom_def, ← tsum_mul_left]
  exact tsum_congr (deformedHomogeneousTerm_eq_deformedBasicHypergeomTerm hq hx α y u)

end DefinitionsAndRepresentations

/-! ### Convergence, radius of convergence, undeformed obstruction, and negative integers -/

section Convergence

private lemma radius_eq_top_of_summable_term (α x u : ℂ) (q : ℝ)
    (hs : ∀ r : ℝ≥0, Summable fun k : ℕ ↦ ‖deformedHomogeneousTerm α x (r : ℂ) u q k‖) :
    (deformedHomogeneousPSeries α x u q).radius = ⊤ := by
  refine FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r ↦ (hs r).congr fun k ↦ ?_
  rw [deformedHomogeneousPSeries_def, FormalMultilinearSeries.ofScalars_norm,
    deformedHomogeneousTerm_def, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg r.coe_nonneg]

/-- Absolute summability of `deformedHomogeneousTerm` when $0 < q < 1$ and $q^\alpha = q^n$. -/
theorem summable_norm_deformedHomogeneousTerm_of_cpow_eq_pow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {α : ℂ} (hα : ∃ n : ℕ, (q : ℂ) ^ α = (q : ℂ) ^ n) (x y u : ℂ) :
    Summable fun k : ℕ ↦ ‖deformedHomogeneousTerm α x y u q k‖ := by
  obtain ⟨n, hn⟩ := hα
  refine summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  simp [deformedHomogeneousTerm_def, (genQBinom_eq_zero_iff hq0 hq1 α k).mpr ⟨n, hk, hn⟩]

/-- Absolute summability of `deformedHomogeneousTerm` at $\alpha = n \in \mathbb{N}$. -/
theorem summable_norm_deformedHomogeneousTerm_natCast {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (n : ℕ) (x y u : ℂ) :
    Summable fun k : ℕ ↦ ‖deformedHomogeneousTerm (n : ℂ) x y u q k‖ :=
  summable_norm_deformedHomogeneousTerm_of_cpow_eq_pow hq0 hq1 ⟨n, Complex.cpow_natCast _ n⟩ x y u

/-- Summability of `deformedHomogeneousTerm` at $\alpha = n \in \mathbb{N}$ for $0 < q < 1$. -/
theorem summable_deformedHomogeneousTerm_natCast {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (n : ℕ) (x y u : ℂ) : Summable (deformedHomogeneousTerm (n : ℂ) x y u q) :=
  (summable_norm_deformedHomogeneousTerm_natCast hq0 hq1 n x y u).of_norm

/-- Entireness of $y \mapsto \mathrm{R}_n(x, y; u \mid q)$ for $n \in \mathbb{N}$. -/
theorem differentiable_deformedHomogeneous_natCast {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (n : ℕ) (x u : ℂ) : Differentiable ℂ (fun y ↦ deformedHomogeneous (n : ℂ) x y u q) := by
  rw [funext fun y ↦ deformedHomogeneous_natCast_eq_sum hq0 hq1 n x y u]; fun_prop

/-- Infinite radius of convergence of `deformedHomogeneousPSeries` at $\alpha = n$. -/
theorem deformedHomogeneousPSeries_natCast_radius {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (n : ℕ) (x u : ℂ) : (deformedHomogeneousPSeries (n : ℂ) x u q).radius = ⊤ :=
  radius_eq_top_of_summable_term (n : ℂ) x u q fun r ↦
    summable_norm_deformedHomogeneousTerm_natCast hq0 hq1 n x (r : ℂ) u

/-- Sub-threshold ($\lVert u \rVert < q$) absolute summability of `deformedHomogeneousTerm`. -/
theorem summable_norm_deformedHomogeneousTerm_of_lt {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (α x y : ℂ) {u : ℂ} (hu : ‖u‖ < q) :
    Summable fun k : ℕ ↦ ‖deformedHomogeneousTerm α x y u q k‖ := by
  have hu' : ‖u‖ * ‖(q : ℂ)‖ ^ ((1 : ℤ) + (0 : ℕ) - (2 : ℕ)) < 1 := by
    rw [norm_u_mul_q_zpow hq0, div_lt_one hq0]; exact hu
  have h1 : ∀ w : ℂ, w ≠ 0 → Summable fun k : ℕ ↦ ‖deformedHomogeneousTerm α w y u q k‖ :=
    fun w hw ↦ ((summable_norm_deformedBasicHypergeomTerm_of_lt ![(q : ℂ) ^ (-α), 0] (b := ![])
      (norm_ofReal_lt_one hq0 hq1) (fun j ↦ Fin.elim0 j) hu'
      ((q : ℂ) ^ α * (y / w))).mul_left ‖w ^ α‖).congr fun k ↦ by
        rw [deformedHomogeneousTerm_eq_deformedBasicHypergeomTerm hq0 hw, norm_mul]
  rcases eq_or_ne x 0 with rfl | hx
  · refine (h1 1 one_ne_zero).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    simp only [deformedHomogeneousTerm_def, Complex.one_cpow, mul_one, norm_mul]
    have h0 : ‖(0 : ℂ) ^ (α - (k : ℂ))‖ ≤ 1 := by by_cases hk : α - (k : ℂ) = 0 <;> simp [hk]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) h0) (norm_nonneg _)
  · exact h1 x hx

/-- Sub-threshold ($\lVert u \rVert < q$) summability of `deformedHomogeneousTerm`. -/
theorem summable_deformedHomogeneousTerm_of_lt {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (α x y : ℂ) {u : ℂ} (hu : ‖u‖ < q) : Summable (deformedHomogeneousTerm α x y u q) :=
  (summable_norm_deformedHomogeneousTerm_of_lt hq0 hq1 α x y hu).of_norm

/-- Entireness of $y \mapsto \mathrm{R}_\alpha(x, y; u \mid q)$ when $\lVert u \rVert < q$. -/
theorem differentiable_deformedHomogeneous_of_lt {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (α x : ℂ) {u : ℂ} (hu : ‖u‖ < q) :
    Differentiable ℂ (fun y ↦ deformedHomogeneous α x y u q) := by
  intro y; let R : ℝ := ‖y‖ + 1; have hR : 0 < R := by positivity
  have hy_mem : y ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]; dsimp only [R]; linarith
  have hs := (summable_norm_deformedHomogeneousTerm_of_lt hq0 hq1 α x (R : ℂ) hu).congr fun k ↦ by
    rw [deformedHomogeneousTerm_def, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hR.le]
  exact (differentiableOn_tsum_pow hs).differentiableAt (Metric.isOpen_ball.mem_nhds hy_mem)

/-- Infinite radius of convergence of `deformedHomogeneousPSeries` when $\lVert u \rVert < q$. -/
theorem deformedHomogeneousPSeries_radius_of_lt {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (α x : ℂ) {u : ℂ} (hu : ‖u‖ < q) : (deformedHomogeneousPSeries α x u q).radius = ⊤ :=
  radius_eq_top_of_summable_term α x u q fun r ↦
    summable_norm_deformedHomogeneousTerm_of_lt hq0 hq1 α x (r : ℂ) hu

private lemma norm_cpow_mul_div_lt_one {q : ℝ} (hq0 : 0 < q) {α x y : ℂ}
    (hy : ‖y / x‖ < ‖(q : ℂ) ^ (-α)‖) : ‖(q : ℂ) ^ α * (y / x)‖ < 1 := by
  have hqα_pos : 0 < ‖(q : ℂ) ^ α‖ :=
    norm_pos_iff.mpr (cpow_ne_zero_of_ne_zero (Complex.ofReal_ne_zero.mpr hq0.ne') α)
  rw [Complex.cpow_neg, norm_inv] at hy; rw [norm_mul]
  calc ‖(q : ℂ) ^ α‖ * ‖y / x‖ < ‖(q : ℂ) ^ α‖ * ‖(q : ℂ) ^ α‖⁻¹ :=
        mul_lt_mul_of_pos_left hy hqα_pos
    _ = 1 := mul_inv_cancel₀ hqα_pos.ne'

/-- Threshold ($\lVert u \rVert = q$) absolute summability on $\lVert y / x \rVert <
\lVert q^{-\alpha} \rVert$. -/
theorem summable_norm_deformedHomogeneousTerm_of_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (α : ℂ) {x y u : ℂ} (hx : x ≠ 0) (hu : ‖u‖ = q) (hy : ‖y / x‖ < ‖(q : ℂ) ^ (-α)‖) :
    Summable fun k : ℕ ↦ ‖deformedHomogeneousTerm α x y u q k‖ := by
  have hu' : ‖u‖ * ‖(q : ℂ)‖ ^ ((1 : ℤ) + (0 : ℕ) - (2 : ℕ)) = 1 := by
    rw [norm_u_mul_q_zpow hq0, hu, div_self hq0.ne']
  have hs := summable_norm_deformedBasicHypergeomTerm_of_eq ![(q : ℂ) ^ (-α), 0] (b := ![])
    (norm_ofReal_lt_one hq0 hq1) (fun j ↦ Fin.elim0 j) hu' (norm_cpow_mul_div_lt_one hq0 hy)
  exact (hs.mul_left ‖x ^ α‖).congr fun k ↦ by
    rw [deformedHomogeneousTerm_eq_deformedBasicHypergeomTerm hq0 hx, norm_mul]

/-- Threshold ($\lVert u \rVert = q$) summability on $\lVert y / x \rVert < \lVert q^{-\alpha}
\rVert$. -/
theorem summable_deformedHomogeneousTerm_of_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (α : ℂ) {x y u : ℂ} (hx : x ≠ 0) (hu : ‖u‖ = q) (hy : ‖y / x‖ < ‖(q : ℂ) ^ (-α)‖) :
    Summable (deformedHomogeneousTerm α x y u q) :=
  (summable_norm_deformedHomogeneousTerm_of_eq hq0 hq1 α hx hu hy).of_norm

/-- Holomorphy of $y \mapsto \mathrm{R}_\alpha(x, y; u \mid q)$ on $\{y \in \mathbb{C} \mid
\lVert y / x \rVert < \lVert q^{-\alpha} \rVert\}$ at $\lVert u \rVert = q$. -/
theorem differentiableOn_deformedHomogeneous_of_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (α : ℂ) {x u : ℂ} (hx : x ≠ 0) (hu : ‖u‖ = q) :
    DifferentiableOn ℂ (fun y ↦ deformedHomogeneous α x y u q)
      {y : ℂ | ‖y / x‖ < ‖(q : ℂ) ^ (-α)‖} := by
  have hu' : ‖u‖ * ‖(q : ℂ)‖ ^ ((1 : ℤ) + (0 : ℕ) - (2 : ℕ)) = 1 := by
    rw [norm_u_mul_q_zpow hq0, hu, div_self hq0.ne']
  rw [funext fun y ↦ deformedHomogeneous_eq_deformedBasicHypergeom hq0 hx α y u]
  have hmaps : Set.MapsTo (fun y : ℂ ↦ (q : ℂ) ^ α * (y / x))
      {y : ℂ | ‖y / x‖ < ‖(q : ℂ) ^ (-α)‖} {z : ℂ | ‖z‖ < 1} := fun y hy ↦ by
    rw [Set.mem_ofPred_eq] at hy ⊢; exact norm_cpow_mul_div_lt_one hq0 hy
  exact ((differentiableOn_deformedBasicHypergeom_of_eq ![(q : ℂ) ^ (-α), 0] (b := ![])
    (norm_ofReal_lt_one hq0 hq1) (fun j ↦ Fin.elim0 j) hu').comp (by fun_prop) hmaps).const_mul _

/-- Unified absolute summability of `deformedHomogeneousTerm` across convergence regimes. -/
theorem summable_norm_deformedHomogeneousTerm {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {α x y u : ℂ} (hx : x ≠ 0)
    (h : ‖u‖ < q ∨ (‖u‖ = q ∧ ‖y / x‖ < ‖(q : ℂ) ^ (-α)‖) ∨
      (∃ n : ℕ, (q : ℂ) ^ α = (q : ℂ) ^ n)) :
    Summable fun k : ℕ ↦ ‖deformedHomogeneousTerm α x y u q k‖ := by
  rcases h with hu | ⟨hu, hy⟩ | hterm
  · exact summable_norm_deformedHomogeneousTerm_of_lt hq0 hq1 α x y hu
  · exact summable_norm_deformedHomogeneousTerm_of_eq hq0 hq1 α hx hu hy
  · exact summable_norm_deformedHomogeneousTerm_of_cpow_eq_pow hq0 hq1 hterm x y u

/-- Unified summability of `deformedHomogeneousTerm` across all three convergence regimes. -/
theorem summable_deformedHomogeneousTerm {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {α x y u : ℂ} (hx : x ≠ 0)
    (h : ‖u‖ < q ∨ (‖u‖ = q ∧ ‖y / x‖ < ‖(q : ℂ) ^ (-α)‖) ∨
      (∃ n : ℕ, (q : ℂ) ^ α = (q : ℂ) ^ n)) :
    Summable (deformedHomogeneousTerm α x y u q) :=
  (summable_norm_deformedHomogeneousTerm hq0 hq1 hx h).of_norm

private lemma norm_coeff_succ_div_norm_coeff {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {α x u : ℂ} (hx : x ≠ 0) (hu : u ≠ 0) (hα : ∀ n : ℕ, (q : ℂ) ^ α ≠ (q : ℂ) ^ n) (k : ℕ) :
    ‖genQBinom (q : ℂ) α (k + 1) * u ^ ((k + 1).choose 2) * x ^ (α - ((k + 1 : ℕ) : ℂ))‖ /
      ‖genQBinom (q : ℂ) α k * u ^ (k.choose 2) * x ^ (α - (k : ℂ))‖ =
      (‖1 - (q : ℂ) ^ (-α) * (q : ℂ) ^ k‖ / ‖1 - (q : ℂ) ^ (k + 1)‖) *
        (‖(q : ℂ) ^ α‖ / ‖x‖) * (‖u‖ / q) ^ k := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  set ck : ℂ := genQBinom (q : ℂ) α k * u ^ (k.choose 2) * x ^ (α - (k : ℂ))
  have hck_ne : ck ≠ 0 :=
    mul_ne_zero (mul_ne_zero (genQBinom_ne_zero_of_forall hq0 hq1 hα k) (pow_ne_zero _ hu))
      (cpow_ne_zero_of_ne_zero hx _)
  have hfac : 1 - (q : ℂ) ^ (α - (k : ℂ)) =
      (1 - (q : ℂ) ^ (-α) * (q : ℂ) ^ k) * (-(q : ℂ) ^ α) * ((q : ℂ) ^ k)⁻¹ := by
    have hqk : (q : ℂ) ^ k * ((q : ℂ) ^ k)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero k hqC)
    have h1 : (q : ℂ) ^ (-α) * (q : ℂ) ^ α = 1 := by
      rw [← Complex.cpow_add _ _ hqC, neg_add_cancel, Complex.cpow_zero]
    rw [Complex.cpow_sub _ _ hqC, Complex.cpow_natCast, div_eq_mul_inv]
    linear_combination -hqk - (q : ℂ) ^ k * ((q : ℂ) ^ k)⁻¹ * h1
  have hstep : genQBinom (q : ℂ) α (k + 1) * u ^ ((k + 1).choose 2) *
        x ^ (α - ((k + 1 : ℕ) : ℂ)) =
      ck * (((1 - (q : ℂ) ^ (-α) * (q : ℂ) ^ k) / (1 - (q : ℂ) ^ (k + 1))) *
        (-(q : ℂ) ^ α / x) * (u / (q : ℂ)) ^ k) := by
    dsimp only [ck]
    rw [genQBinom_succ, hfac, choose_two_succ' k, pow_add u (k.choose 2) k,
      show α - ((k + 1 : ℕ) : ℂ) = (α - (k : ℂ)) - 1 by push_cast; ring,
      Complex.cpow_sub (α - (k : ℂ)) 1 hx, Complex.cpow_one, div_pow u (q : ℂ) k]; ring
  rw [hstep, norm_mul ck, mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hck_ne), norm_mul,
    norm_mul, norm_div, norm_div, norm_neg, norm_pow, norm_div, Complex.norm_of_nonneg hq0.le]

private lemma tendsto_q_factor_ratio {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (α : ℂ) :
    Filter.Tendsto
      (fun k : ℕ ↦ ‖1 - (q : ℂ) ^ (-α) * (q : ℂ) ^ k‖ / ‖1 - (q : ℂ) ^ (k + 1)‖)
      Filter.atTop (nhds 1) := by
  have hqk := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_ofReal_lt_one hq0 hq1)
  have hnum : Filter.Tendsto (fun k : ℕ ↦ ‖1 - (q : ℂ) ^ (-α) * (q : ℂ) ^ k‖)
      Filter.atTop (nhds 1) := by
    simpa only [mul_zero, sub_zero, norm_one] using
      ((tendsto_const_nhds (x := (1 : ℂ))).sub (hqk.const_mul ((q : ℂ) ^ (-α)))).norm
  have hden : Filter.Tendsto (fun k : ℕ ↦ ‖1 - (q : ℂ) ^ (k + 1)‖) Filter.atTop (nhds 1) := by
    have hm := hqk.mul_const (q : ℂ); rw [zero_mul] at hm
    simpa only [sub_zero, norm_one] using ((tendsto_const_nhds (x := (1 : ℂ))).sub
      (hm.congr fun k ↦ (pow_succ (q : ℂ) k).symm)).norm
  have hdiv := hnum.div hden one_ne_zero; rw [div_one] at hdiv; exact hdiv

/-- Exact radius of convergence $\lVert x \rVert \lVert q^{-\alpha} \rVert$ of
`deformedHomogeneousPSeries` at $\lVert u \rVert = q$ when $\forall n, q^\alpha \ne q^n$. -/
theorem deformedHomogeneousPSeries_radius_of_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {α x u : ℂ} (hx : x ≠ 0) (hu : ‖u‖ = q) (hα : ∀ n : ℕ, (q : ℂ) ^ α ≠ (q : ℂ) ^ n) :
    (deformedHomogeneousPSeries α x u q).radius = ENNReal.ofReal (‖x‖ * ‖(q : ℂ) ^ (-α)‖) := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (hu.symm ▸ hq0.ne')
  have hqα_pos : 0 < ‖(q : ℂ) ^ α‖ := norm_pos_iff.mpr (cpow_ne_zero_of_ne_zero hqC α)
  let r : ℝ≥0 := ⟨‖(q : ℂ) ^ α‖ / ‖x‖, by positivity⟩
  have hr_ne : r ≠ 0 := NNReal.coe_ne_zero.mp (div_pos hqα_pos (norm_pos_iff.mpr hx)).ne'
  have hbase := (tendsto_q_factor_ratio hq0 hq1 α).mul_const (‖(q : ℂ) ^ α‖ / ‖x‖)
  rw [one_mul] at hbase
  have htend : Filter.Tendsto
      (fun k : ℕ ↦
        ‖genQBinom (q : ℂ) α (k + 1) * u ^ ((k + 1).choose 2) * x ^ (α - ((k + 1 : ℕ) : ℂ))‖ /
          ‖genQBinom (q : ℂ) α k * u ^ (k.choose 2) * x ^ (α - (k : ℂ))‖)
      Filter.atTop (nhds (r : ℝ)) :=
    (show Filter.Tendsto _ _ (nhds (r : ℝ)) from hbase).congr fun k ↦ by
      rw [norm_coeff_succ_div_norm_coeff hq0 hq1 hx hu_ne hα k, hu, div_self hq0.ne', one_pow,
        mul_one]
  rw [deformedHomogeneousPSeries_def,
    FormalMultilinearSeries.ofScalars_radius_eq_inv_of_tendsto ℂ _ hr_ne htend,
    ← ENNReal.ofReal_coe_nnreal, NNReal.coe_inv]
  congr 1
  rw [show (r : ℝ)⁻¹ = (‖(q : ℂ) ^ α‖ / ‖x‖)⁻¹ from rfl, inv_div, Complex.cpow_neg, norm_inv]
  ring

/-- Counterexample showing that for $q = 1 / 2$, $x = 1$, $u = 1$, and
$\alpha = 2 \pi i / \ln(1 / 2) \notin \mathbb{N}_0$, one has $|u| > q$ yet $q^\alpha = 1$, so
$\mathrm{R}_\alpha(1, y; 1 \mid 1 / 2) = 1$ with radius of convergence $\infty$. -/
theorem errata_conver_complex_period_counterexample :
    let q : ℝ := 1 / 2
    let x : ℂ := 1
    let u : ℂ := 1
    let α : ℂ := (2 * Real.pi * Complex.I) / Real.log (1 / 2)
    0 < q ∧ q < 1 ∧ x ≠ 0 ∧ q < ‖u‖ ∧ (∀ n : ℕ, α ≠ (n : ℂ)) ∧
      (∀ y : ℂ, deformedHomogeneous α x y u q = 1) ∧
      (∀ y : ℂ, Summable (deformedHomogeneousTerm α x y u q)) ∧
      (deformedHomogeneousPSeries α x u q).radius = ⊤ := by
  intro q x u α
  have hlog_neg : Real.log (1 / 2) < 0 := Real.log_neg (by norm_num) (by norm_num)
  set c : ℝ := 2 * Real.pi / Real.log (1 / 2)
  have hc : c ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hlog_neg.ne
  have hα_im : α.im ≠ 0 := by
    have hα_eq : α = (c : ℂ) * Complex.I := by dsimp only [α, c]; push_cast; ring
    rw [hα_eq]; simpa using hc
  have hqα : (q : ℂ) ^ α = (q : ℂ) ^ (0 : ℕ) := by
    have hqC : (q : ℂ) ≠ 0 := by dsimp only [q]; norm_num
    rw [pow_zero, Complex.cpow_def_of_ne_zero hqC,
      ← Complex.ofReal_log (by dsimp only [q]; norm_num : (0 : ℝ) ≤ q)]
    have hexp : (Real.log q : ℂ) * α = 2 * Real.pi * Complex.I := by
      dsimp only [q, α]; exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hlog_neg.ne)
    rw [hexp, Complex.exp_two_pi_mul_I]
  have hq0 : 0 < q := by dsimp [q]; norm_num
  have hq1 : q < 1 := by dsimp [q]; norm_num
  refine ⟨hq0, hq1, one_ne_zero, by dsimp [q, u]; simp; norm_num,
    fun n hn ↦ hα_im (by simpa using congrArg Complex.im hn), ?_, ?_, ?_⟩
  · intro y; rw [deformedHomogeneous_def, tsum_eq_single 0 (fun k hk ↦ by
      simp [deformedHomogeneousTerm_def,
        (genQBinom_eq_zero_iff hq0 hq1 α k).mpr ⟨0, Nat.pos_of_ne_zero hk, hqα⟩])]; simp [x]
  · intro y
    exact (summable_norm_deformedHomogeneousTerm_of_cpow_eq_pow hq0 hq1 ⟨0, hqα⟩ x y u).of_norm
  · exact radius_eq_top_of_summable_term α x u q fun r ↦
      summable_norm_deformedHomogeneousTerm_of_cpow_eq_pow hq0 hq1 ⟨0, hqα⟩ x (r : ℂ) u

/-- Super-threshold ($q < \lVert u \rVert$) divergence of `deformedHomogeneousTerm` for $y \ne 0$
when $0 < q < 1$, $x \ne 0$, and $\forall n, q^\alpha \ne q^n$. -/
theorem not_summable_deformedHomogeneousTerm_of_gt {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {α x y u : ℂ} (hx : x ≠ 0) (hu : q < ‖u‖) (hα : ∀ n : ℕ, (q : ℂ) ^ α ≠ (q : ℂ) ^ n)
    (hy : y ≠ 0) : ¬ Summable (deformedHomogeneousTerm α x y u q) := by
  intro hs
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hq0' : 0 < ‖(q : ℂ)‖ := by rw [Complex.norm_of_nonneg hq0.le]; exact hq0
  have ha : ∀ i : Fin 2, ∀ k : ℕ, ![(q : ℂ) ^ (-α), 0] i * (q : ℂ) ^ k ≠ 1 := by
    intro i k; fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]; intro heq
      have hmul := congrArg ((q : ℂ) ^ α * ·) heq
      rw [← mul_assoc, ← Complex.cpow_add _ _ hqC, add_neg_cancel, Complex.cpow_zero, one_mul,
        mul_one] at hmul
      exact hα k hmul.symm
    · simp
  have hu' : 1 < ‖u‖ * ‖(q : ℂ)‖ ^ ((1 : ℤ) + (0 : ℕ) - (2 : ℕ)) := by
    rw [norm_u_mul_q_zpow hq0, one_lt_div hq0]; exact hu
  have hz : (q : ℂ) ^ α * (y / x) ≠ 0 :=
    mul_ne_zero (cpow_ne_zero_of_ne_zero hqC α) (div_ne_zero hy hx)
  have hs_hyp := (hs.mul_left (x ^ α)⁻¹).congr fun k ↦ by
    rw [deformedHomogeneousTerm_eq_deformedBasicHypergeomTerm hq0 hx,
      inv_mul_cancel_left₀ (cpow_ne_zero_of_ne_zero hx α)]
  exact not_summable_deformedBasicHypergeomTerm_of_gt hq0' (norm_ofReal_lt_one hq0 hq1) ha
    (fun j ↦ Fin.elim0 j) hu' hz hs_hyp

/-- Zero radius of convergence of `deformedHomogeneousPSeries` when $q < \lVert u \rVert$ and
$\forall n, q^\alpha \ne q^n$. -/
theorem deformedHomogeneousPSeries_radius_eq_zero_of_gt {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {α x u : ℂ} (hx : x ≠ 0) (hu : q < ‖u‖) (hα : ∀ n : ℕ, (q : ℂ) ^ α ≠ (q : ℂ) ^ n) :
    (deformedHomogeneousPSeries α x u q).radius = 0 := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (hq0.trans hu).ne'
  have hconst_pos : 0 < ‖(q : ℂ) ^ α‖ / ‖x‖ :=
    div_pos (norm_pos_iff.mpr (cpow_ne_zero_of_ne_zero hqC α)) (norm_pos_iff.mpr hx)
  have hbase := (tendsto_q_factor_ratio hq0 hq1 α).mul_const (‖(q : ℂ) ^ α‖ / ‖x‖)
  rw [one_mul] at hbase
  have htend := (Filter.Tendsto.pos_mul_atTop hconst_pos hbase
    (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hq0).mpr hu))).congr fun k ↦
      (norm_coeff_succ_div_norm_coeff hq0 hq1 hx hu_ne hα k).symm
  rw [deformedHomogeneousPSeries_def]
  exact FormalMultilinearSeries.ofScalars_radius_eq_zero_of_tendsto ℂ _ htend

private lemma cpow_real_ne_pow_of_ne_nat {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {α : ℝ}
    (hα : ∀ n : ℕ, α ≠ (n : ℝ)) (n : ℕ) : (q : ℂ) ^ (α : ℂ) ≠ (q : ℂ) ^ n := by
  intro heq
  have hreal : q ^ α = q ^ (n : ℝ) := Complex.ofReal_inj.mp (by
    rw [Complex.ofReal_cpow hq0.le α, Complex.ofReal_cpow hq0.le (n : ℝ), Complex.ofReal_natCast,
      Complex.cpow_natCast]; exact heq)
  have hlog := congrArg Real.log hreal
  rw [Real.log_rpow hq0, Real.log_rpow hq0] at hlog
  exact hα n (mul_right_cancel₀ (Real.log_neg hq0 hq1).ne hlog)

/-- Super-threshold divergence for non-natural real order $\alpha \in \mathbb{R} \setminus
\mathbb{N}_0$. -/
theorem not_summable_deformedHomogeneousTerm_of_real_not_nat {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {α : ℝ} (hα : ∀ n : ℕ, α ≠ (n : ℝ)) {x y u : ℂ} (hx : x ≠ 0) (hu : q < ‖u‖) (hy : y ≠ 0) :
    ¬ Summable (deformedHomogeneousTerm (α : ℂ) x y u q) :=
  not_summable_deformedHomogeneousTerm_of_gt hq0 hq1 hx hu
    (cpow_real_ne_pow_of_ne_nat hq0 hq1 hα) hy

/-- Real-order super-threshold divergence ($q < \lVert u \rVert$, $\alpha \notin \mathbb{N}_0$). -/
theorem deformedHomogeneousPSeries_radius_eq_zero_of_real_not_nat {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) {α : ℝ} (hα : ∀ n : ℕ, α ≠ (n : ℝ)) {x u : ℂ} (hx : x ≠ 0) (hu : q < ‖u‖) :
    (deformedHomogeneousPSeries (α : ℂ) x u q).radius = 0 ∧
      ∀ y : ℂ, y ≠ 0 → ¬ Summable (deformedHomogeneousTerm (α : ℂ) x y u q) :=
  ⟨deformedHomogeneousPSeries_radius_eq_zero_of_gt hq0 hq1 hx hu
      (cpow_real_ne_pow_of_ne_nat hq0 hq1 hα),
    fun _ hy ↦ not_summable_deformedHomogeneousTerm_of_real_not_nat hq0 hq1 hα hx hu hy⟩

/-- Undeformed Rogers--Szegő continuation $\mathrm{H}_\alpha(x, y \mid q) =
\mathrm{R}_\alpha(x, y; 1 \mid q)$. -/
noncomputable def undeformedHomogeneous (α x y : ℂ) (q : ℝ) : ℂ := deformedHomogeneous α x y 1 q

/-- Defining formula for `undeformedHomogeneous`. -/
theorem undeformedHomogeneous_def (α x y : ℂ) (q : ℝ) :
    undeformedHomogeneous α x y q = deformedHomogeneous α x y 1 q := by rfl

/-- Explicit $q$-binomial series expansion of `undeformedHomogeneous`. -/
theorem undeformedHomogeneous_eq_tsum (α x y : ℂ) (q : ℝ) :
    undeformedHomogeneous α x y q =
      ∑' k : ℕ, genQBinom (q : ℂ) α k * x ^ (α - (k : ℂ)) * y ^ k := by
  rw [undeformedHomogeneous_def, deformedHomogeneous_def]
  exact tsum_congr fun k ↦ by simp [deformedHomogeneousTerm_def]

/-- Formal multilinear power series in $y$ for $\mathrm{H}_\alpha(x, y \mid q)$. -/
noncomputable def undeformedHomogeneousPSeries (α x : ℂ) (q : ℝ) :
    FormalMultilinearSeries ℂ ℂ ℂ := deformedHomogeneousPSeries α x 1 q

/-- Defining formula for `undeformedHomogeneousPSeries`. -/
theorem undeformedHomogeneousPSeries_def (α x : ℂ) (q : ℝ) :
    undeformedHomogeneousPSeries α x q = deformedHomogeneousPSeries α x 1 q := by rfl

/-- Divergence of the undeformed continuation ($u = 1$) for $y \ne 0$, $\forall n, q^\alpha \ne
q^n$. -/
theorem not_summable_undeformedHomogeneous_of_forall {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {α x y : ℂ} (hx : x ≠ 0) (hα : ∀ n : ℕ, (q : ℂ) ^ α ≠ (q : ℂ) ^ n) (hy : y ≠ 0) :
    ¬ Summable (deformedHomogeneousTerm α x y 1 q) :=
  not_summable_deformedHomogeneousTerm_of_gt hq0 hq1 hx (by simpa using hq1) hα hy

/-- Zero radius of convergence of `undeformedHomogeneousPSeries` when $\forall n, q^\alpha \ne
q^n$. -/
theorem undeformedHomogeneousPSeries_radius_eq_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {α x : ℂ} (hx : x ≠ 0) (hα : ∀ n : ℕ, (q : ℂ) ^ α ≠ (q : ℂ) ^ n) :
    (undeformedHomogeneousPSeries α x q).radius = 0 := by
  rw [undeformedHomogeneousPSeries_def]
  exact deformedHomogeneousPSeries_radius_eq_zero_of_gt hq0 hq1 hx (by simpa using hq1) hα

private lemma cpow_neg_nat_ne_pow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {m : ℕ} (hm : 1 ≤ m)
    (n : ℕ) : (q : ℂ) ^ (-(m : ℂ)) ≠ (q : ℂ) ^ n := by
  intro heq; have hnorm := congrArg norm heq
  rw [Complex.cpow_neg, Complex.cpow_natCast, norm_inv, norm_pow, norm_pow,
    Complex.norm_of_nonneg hq0.le] at hnorm
  have hgt : 1 < (q ^ m)⁻¹ := (one_lt_inv₀ (pow_pos hq0 m)).mpr (pow_lt_one₀ hq0.le hq1 (by omega))
  linarith [pow_le_one₀ hq0.le hq1.le (n := n)]

/-- Entireness of $y \mapsto \mathrm{R}_{-m}(x, y; u \mid q)$ when $\lVert u \rVert < q$. -/
theorem differentiable_deformedHomogeneous_neg_nat {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ)
    (x : ℂ) {u : ℂ} (hu : ‖u‖ < q) :
    Differentiable ℂ (fun y ↦ deformedHomogeneous (-(m : ℂ)) x y u q) :=
  differentiable_deformedHomogeneous_of_lt hq0 hq1 (-(m : ℂ)) x hu

/-- Threshold ($\lVert u \rVert = q$) absolute summability of $\mathrm{R}_{-m}$ on $\lVert y / x
\rVert < q^m$. -/
theorem summable_norm_deformedHomogeneousTerm_neg_nat_of_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (m : ℕ) {x y u : ℂ} (hx : x ≠ 0) (hu : ‖u‖ = q) (hy : ‖y / x‖ < q ^ m) :
    Summable fun k : ℕ ↦ ‖deformedHomogeneousTerm (-(m : ℂ)) x y u q k‖ := by
  refine summable_norm_deformedHomogeneousTerm_of_eq hq0 hq1 (-(m : ℂ)) hx hu ?_
  rwa [neg_neg, Complex.cpow_natCast, norm_pow, Complex.norm_of_nonneg hq0.le]

/-- Threshold ($\lVert u \rVert = q$) summability of $\mathrm{R}_{-m}$ on $\lVert y / x \rVert <
q^m$. -/
theorem summable_deformedHomogeneousTerm_neg_nat_of_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ)
    {x y u : ℂ} (hx : x ≠ 0) (hu : ‖u‖ = q) (hy : ‖y / x‖ < q ^ m) :
    Summable (deformedHomogeneousTerm (-(m : ℂ)) x y u q) :=
  (summable_norm_deformedHomogeneousTerm_neg_nat_of_eq hq0 hq1 m hx hu hy).of_norm

/-- Holomorphy of $y \mapsto \mathrm{R}_{-m}(x, y; u \mid q)$ on $\{y \mid \lVert y / x \rVert <
q^m\}$ at $\lVert u \rVert = q$. -/
theorem differentiableOn_deformedHomogeneous_neg_nat_of_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (m : ℕ) {x u : ℂ} (hx : x ≠ 0) (hu : ‖u‖ = q) :
    DifferentiableOn ℂ (fun y ↦ deformedHomogeneous (-(m : ℂ)) x y u q)
      {y : ℂ | ‖y / x‖ < q ^ m} := by
  have hset : {y : ℂ | ‖y / x‖ < q ^ m} = {y : ℂ | ‖y / x‖ < ‖(q : ℂ) ^ (-(-(m : ℂ)))‖} := by
    ext y; simp only [Set.mem_ofPred_eq, neg_neg, Complex.cpow_natCast, norm_pow,
      Complex.norm_of_nonneg hq0.le]
  rw [hset]; exact differentiableOn_deformedHomogeneous_of_eq hq0 hq1 (-(m : ℂ)) hx hu

/-- Exact radius of convergence $\lVert x \rVert q^m$ of $\mathrm{R}_{-m}$ at $\lVert u \rVert = q$
for $1 \le m$. -/
theorem deformedHomogeneousPSeries_neg_nat_radius_of_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {m : ℕ} (hm : 1 ≤ m) {x u : ℂ} (hx : x ≠ 0) (hu : ‖u‖ = q) :
    (deformedHomogeneousPSeries (-(m : ℂ)) x u q).radius = ENNReal.ofReal (‖x‖ * q ^ m) := by
  rw [deformedHomogeneousPSeries_radius_of_eq hq0 hq1 hx hu (cpow_neg_nat_ne_pow hq0 hq1 hm),
    neg_neg, Complex.cpow_natCast, norm_pow, Complex.norm_of_nonneg hq0.le]

/-- Super-threshold ($q < \lVert u \rVert$) divergence of $\mathrm{R}_{-m}(x, y; u \mid q)$ for
$1 \le m$ and $y \ne 0$. -/
theorem not_summable_deformedHomogeneousTerm_neg_nat_of_gt {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {m : ℕ} (hm : 1 ≤ m) {x y u : ℂ} (hx : x ≠ 0) (hu : q < ‖u‖) (hy : y ≠ 0) :
    ¬ Summable (deformedHomogeneousTerm (-(m : ℂ)) x y u q) :=
  not_summable_deformedHomogeneousTerm_of_gt hq0 hq1 hx hu (cpow_neg_nat_ne_pow hq0 hq1 hm) hy

/-- Zero radius of convergence of $\mathrm{R}_{-m}(x, \cdot; u \mid q)$ when $q < \lVert u \rVert$
and $1 \le m$. -/
theorem deformedHomogeneousPSeries_neg_nat_radius_eq_zero_of_gt {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {m : ℕ} (hm : 1 ≤ m) {x u : ℂ} (hx : x ≠ 0) (hu : q < ‖u‖) :
    (deformedHomogeneousPSeries (-(m : ℂ)) x u q).radius = 0 :=
  deformedHomogeneousPSeries_radius_eq_zero_of_gt hq0 hq1 hx hu (cpow_neg_nat_ne_pow hq0 hq1 hm)

end Convergence

/-! ### Recurrence relations and Jackson $q$-derivatives -/

section RecurrenceAndQDerivatives

private lemma tsum_of_succ_decomp {f g₁ g₂ : ℕ → ℂ} {c₁ c₂ : ℂ}
    (hs1 : Summable g₁) (hs2 : Summable g₂) (h0 : f 0 = c₁ * g₁ 0)
    (hsucc : ∀ k : ℕ, f (k + 1) = c₁ * g₁ (k + 1) + c₂ * g₂ k) :
    ∑' k : ℕ, f k = c₁ * (∑' k : ℕ, g₁ k) + c₂ * (∑' k : ℕ, g₂ k) := by
  have hs1' : HasSum (fun k : ℕ ↦ c₁ * g₁ (k + 1)) (c₁ * (∑' k : ℕ, g₁ k) - f 0) := by
    simpa only [Finset.sum_range_one, h0] using (hasSum_nat_add_iff' 1).mpr (hs1.hasSum.mul_left c₁)
  have hcomb := (hs1'.add (hs2.hasSum.mul_left c₂)).congr_fun hsucc
  have hfull : HasSum f (c₁ * (∑' k : ℕ, g₁ k) + c₂ * (∑' k : ℕ, g₂ k)) := by
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]; convert hcomb using 1; ring
  exact hfull.tsum_eq

/-- First formal $q$-Pascal recurrence in `ℂ⟦X⟧`. -/
theorem formalDeformedHomogeneous_add_one_first {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (α : ℂ)
    {x : ℂ} (hx : x ≠ 0) (u : ℂ) :
    formalDeformedHomogeneous (α + 1) x u q =
      x • PowerSeries.rescale (q : ℂ) (formalDeformedHomogeneous α x u q) +
        PowerSeries.X * PowerSeries.rescale u (formalDeformedHomogeneous α x u q) := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  ext (_ | k)
  · simp only [coeff_formalDeformedHomogeneous, map_add, PowerSeries.coeff_smul,
      PowerSeries.coeff_rescale, PowerSeries.coeff_zero_X_mul, smul_eq_mul, genQBinom_zero,
      one_mul, Nat.cast_zero, sub_zero, add_zero]
    rw [show (0 : ℕ).choose 2 = 0 from rfl]; simp [mul_cpow_eq_cpow_add_one hx α]
  · have hqqk1 :=
      QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one (norm_ofReal_lt_one hq0 hq1) (k + 1)
    simp only [coeff_formalDeformedHomogeneous, map_add, PowerSeries.coeff_smul,
      PowerSeries.coeff_rescale, PowerSeries.coeff_succ_X_mul, smul_eq_mul]
    rw [genQBinom_add_one_succ' hqC α hqqk1, choose_two_succ' k, pow_add u (k.choose 2) k,
      show α + 1 - ((k + 1 : ℕ) : ℂ) = (α - ((k + 1 : ℕ) : ℂ)) + 1 by ring,
      ← mul_cpow_eq_cpow_add_one hx (α - ((k + 1 : ℕ) : ℂ))]
    have hexp : x * x ^ (α - ((k + 1 : ℕ) : ℂ)) = x ^ (α - (k : ℂ)) := by
      rw [mul_cpow_eq_cpow_add_one hx]; congr 1; push_cast; ring
    linear_combination genQBinom (q : ℂ) α k * u ^ (k.choose 2) * u ^ k * hexp

/-- First analytic recurrence $\mathrm{R}_{\alpha + 1}(x, y) = x \mathrm{R}_\alpha(x, q y) +
y \mathrm{R}_\alpha(x, u y)$ under summability. -/
theorem deformedHomogeneous_add_one_first_of_summable {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {α x y u : ℂ} (hx : x ≠ 0)
    (hs1 : Summable (deformedHomogeneousTerm α x ((q : ℂ) * y) u q))
    (hs2 : Summable (deformedHomogeneousTerm α x (u * y) u q)) :
    deformedHomogeneous (α + 1) x y u q =
      x * deformedHomogeneous α x ((q : ℂ) * y) u q + y * deformedHomogeneous α x (u * y) u q := by
  refine tsum_of_succ_decomp hs1 hs2 (by simp [mul_cpow_eq_cpow_add_one hx α]) fun k ↦ ?_
  have hc := congrArg (PowerSeries.coeff (k + 1))
    (formalDeformedHomogeneous_add_one_first hq0 hq1 α hx u)
  simp only [map_add, PowerSeries.coeff_smul, PowerSeries.coeff_rescale,
    PowerSeries.coeff_succ_X_mul, smul_eq_mul] at hc
  rw [deformedHomogeneousTerm_eq_coeff_mul_pow, deformedHomogeneousTerm_eq_coeff_mul_pow,
    deformedHomogeneousTerm_eq_coeff_mul_pow, hc, mul_pow (q : ℂ) y (k + 1), mul_pow u y k,
    pow_succ y k]; ring

/-- First analytic recurrence $\mathrm{R}_{\alpha + 1}(x, y) = x \mathrm{R}_\alpha(x, q y) +
y \mathrm{R}_\alpha(x, u y)$ on the convergence domain. -/
theorem deformedHomogeneous_add_one_first {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {α x y u : ℂ}
    (hx : x ≠ 0) (h : ‖u‖ < q ∨ (‖u‖ = q ∧ ‖y / x‖ < ‖(q : ℂ) ^ (-α - 1)‖) ∨
      (∃ n : ℕ, (q : ℂ) ^ α = (q : ℂ) ^ n)) :
    deformedHomogeneous (α + 1) x y u q =
      x * deformedHomogeneous α x ((q : ℂ) * y) u q + y * deformedHomogeneous α x (u * y) u q := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hscale : ∀ c : ℂ, ‖c‖ = q → ‖y / x‖ < ‖(q : ℂ) ^ (-α - 1)‖ →
      ‖(c * y) / x‖ < ‖(q : ℂ) ^ (-α)‖ := fun c hc hy ↦ by
    rw [Complex.cpow_sub (-α) 1 hqC, Complex.cpow_one, norm_div ((q : ℂ) ^ (-α)) (q : ℂ),
      Complex.norm_of_nonneg hq0.le] at hy
    rw [mul_div_assoc, norm_mul c (y / x), hc, mul_comm]; exact (lt_div_iff₀ hq0).mp hy
  refine deformedHomogeneous_add_one_first_of_summable hq0 hq1 hx
    (summable_deformedHomogeneousTerm hq0 hq1 hx
      (h.imp id (Or.imp (fun ⟨hu, hy⟩ ↦ ⟨hu, hscale (q : ℂ) (Complex.norm_of_nonneg hq0.le) hy⟩)
        id)))
    (summable_deformedHomogeneousTerm hq0 hq1 hx
      (h.imp id (Or.imp (fun ⟨hu, hy⟩ ↦ ⟨hu, hscale u hu hy⟩) id)))

/-- Second formal $q$-Pascal recurrence in `ℂ⟦X⟧`. -/
theorem formalDeformedHomogeneous_add_one_second {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (α : ℂ)
    {x : ℂ} (hx : x ≠ 0) (u : ℂ) :
    formalDeformedHomogeneous (α + 1) x u q =
      x • formalDeformedHomogeneous α x u q +
        PowerSeries.X * PowerSeries.rescale u (formalDeformedHomogeneous α ((q : ℂ) * x) u q) := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  ext (_ | k)
  · simp only [coeff_formalDeformedHomogeneous, map_add, PowerSeries.coeff_smul,
      PowerSeries.coeff_zero_X_mul, smul_eq_mul, genQBinom_zero, one_mul, Nat.cast_zero,
      sub_zero, add_zero]
    rw [show (0 : ℕ).choose 2 = 0 from rfl]; simp [mul_cpow_eq_cpow_add_one hx α]
  · have hqqk1 :=
      QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one (norm_ofReal_lt_one hq0 hq1) (k + 1)
    simp only [coeff_formalDeformedHomogeneous, map_add, PowerSeries.coeff_smul,
      PowerSeries.coeff_rescale, PowerSeries.coeff_succ_X_mul, smul_eq_mul]
    rw [genQBinom_add_one_succ hqC α hqqk1, choose_two_succ' k, pow_add u (k.choose 2) k,
      ofReal_mul_cpow hq0 hx (α - (k : ℂ)),
      show α + 1 - ((k + 1 : ℕ) : ℂ) = α - (k : ℂ) by push_cast; ring]
    have hexp : x * x ^ (α - ((k + 1 : ℕ) : ℂ)) = x ^ (α - (k : ℂ)) := by
      rw [mul_cpow_eq_cpow_add_one hx]; congr 1; push_cast; ring
    linear_combination -genQBinom (q : ℂ) α (k + 1) * (u ^ (k.choose 2) * u ^ k) * hexp

/-- Second analytic recurrence $\mathrm{R}_{\alpha + 1}(x, y) = x \mathrm{R}_\alpha(x, y) +
y \mathrm{R}_\alpha(q x, u y)$ under summability. -/
theorem deformedHomogeneous_add_one_second_of_summable {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {α x y u : ℂ} (hx : x ≠ 0) (hs1 : Summable (deformedHomogeneousTerm α x y u q))
    (hs2 : Summable (deformedHomogeneousTerm α ((q : ℂ) * x) (u * y) u q)) :
    deformedHomogeneous (α + 1) x y u q =
      x * deformedHomogeneous α x y u q +
        y * deformedHomogeneous α ((q : ℂ) * x) (u * y) u q := by
  refine tsum_of_succ_decomp hs1 hs2 (by simp [mul_cpow_eq_cpow_add_one hx α]) fun k ↦ ?_
  have hc := congrArg (PowerSeries.coeff (k + 1))
    (formalDeformedHomogeneous_add_one_second hq0 hq1 α hx u)
  simp only [map_add, PowerSeries.coeff_smul, PowerSeries.coeff_rescale,
    PowerSeries.coeff_succ_X_mul, smul_eq_mul] at hc
  rw [deformedHomogeneousTerm_eq_coeff_mul_pow, deformedHomogeneousTerm_eq_coeff_mul_pow,
    deformedHomogeneousTerm_eq_coeff_mul_pow, hc, mul_pow u y k, pow_succ y k]; ring

/-- Second analytic recurrence $\mathrm{R}_{\alpha + 1}(x, y) = x \mathrm{R}_\alpha(x, y) +
y \mathrm{R}_\alpha(q x, u y)$ on the convergence domain. -/
theorem deformedHomogeneous_add_one_second {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {α x y u : ℂ}
    (hx : x ≠ 0) (h : ‖u‖ < q ∨ (‖u‖ = q ∧ ‖y / x‖ < ‖(q : ℂ) ^ (-α)‖) ∨
      (∃ n : ℕ, (q : ℂ) ^ α = (q : ℂ) ^ n)) :
    deformedHomogeneous (α + 1) x y u q =
      x * deformedHomogeneous α x y u q +
        y * deformedHomogeneous α ((q : ℂ) * x) (u * y) u q := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  refine deformedHomogeneous_add_one_second_of_summable hq0 hq1 hx
    (summable_deformedHomogeneousTerm hq0 hq1 hx h)
    (summable_deformedHomogeneousTerm hq0 hq1 (mul_ne_zero hqC hx) ?_)
  rcases h with hu | ⟨hu, hy⟩ | hterm
  · exact Or.inl hu
  · refine Or.inr (Or.inl ⟨hu, ?_⟩)
    rwa [mul_div_mul_comm, norm_mul, norm_div u (q : ℂ), hu, Complex.norm_of_nonneg hq0.le,
      div_self hq0.ne', one_mul]
  · exact Or.inr (Or.inr hterm)

private lemma x_diff_deformedHomogeneousTerm {q : ℝ} (hq : 0 < q) {x : ℂ} (hx : x ≠ 0)
    (α a u : ℂ) (k : ℕ) :
    x⁻¹ * (deformedHomogeneousTerm α x a u q k - deformedHomogeneousTerm α ((q : ℂ) * x) a u q k) =
      (1 - (q : ℂ) ^ α) * deformedHomogeneousTerm (α - 1) x a u q k := by
  rw [deformedHomogeneousTerm_def, deformedHomogeneousTerm_def, deformedHomogeneousTerm_def,
    ofReal_mul_cpow hq hx (α - (k : ℂ)), show α - 1 - (k : ℂ) = (α - (k : ℂ)) - 1 by ring,
    Complex.cpow_sub (α - (k : ℂ)) 1 hx, Complex.cpow_one, div_eq_mul_inv]
  calc x⁻¹ * (genQBinom (q : ℂ) α k * u ^ (k.choose 2) * x ^ (α - (k : ℂ)) * a ^ k -
        genQBinom (q : ℂ) α k * u ^ (k.choose 2) *
          ((q : ℂ) ^ (α - (k : ℂ)) * x ^ (α - (k : ℂ))) * a ^ k)
      = ((1 - (q : ℂ) ^ (α - (k : ℂ))) * genQBinom (q : ℂ) α k) * u ^ (k.choose 2) *
          (x ^ (α - (k : ℂ)) * x⁻¹) * a ^ k := by ring
    _ = (1 - (q : ℂ) ^ α) * (genQBinom (q : ℂ) (α - 1) k * u ^ (k.choose 2) *
          (x ^ (α - (k : ℂ)) * x⁻¹) * a ^ k) := by rw [mul_genQBinom_sub_cpow]; ring

/-- Formal first-variable $q$-difference identity in `ℂ⟦X⟧`. -/
theorem formalDeformedHomogeneous_sub_mul_q {q : ℝ} (hq : 0 < q) (α : ℂ) {x : ℂ} (hx : x ≠ 0)
    (u : ℂ) :
    x⁻¹ • (formalDeformedHomogeneous α x u q - formalDeformedHomogeneous α ((q : ℂ) * x) u q) =
      (1 - (q : ℂ) ^ α) • formalDeformedHomogeneous (α - 1) x u q := by
  ext k; have h := x_diff_deformedHomogeneousTerm hq hx α 1 u k
  simp only [deformedHomogeneousTerm_eq_coeff_mul_pow, one_pow, mul_one] at h
  simpa [PowerSeries.coeff_smul, smul_eq_mul] using h

/-- First-order $q$-derivative with respect to the first variable under summability. -/
theorem jacksonDiff_deformedHomogeneous_first_of_summable {q : ℝ} (hq : 0 < q) {α x a u : ℂ}
    (hx : x ≠ 0) (hs1 : Summable (deformedHomogeneousTerm α x a u q))
    (hs2 : Summable (deformedHomogeneousTerm α ((q : ℂ) * x) a u q)) :
    jacksonDiff (q : ℂ) (fun t ↦ deformedHomogeneous α t a u q) x =
      (1 - (q : ℂ) ^ α) * deformedHomogeneous (α - 1) x a u q := by
  rw [jacksonDiff_of_ne_zero hx, div_eq_inv_mul, deformedHomogeneous_def, deformedHomogeneous_def,
    ← (hs1.hasSum.sub hs2.hasSum).tsum_eq, ← tsum_mul_left, deformedHomogeneous_def,
    ← tsum_mul_left]
  exact tsum_congr (x_diff_deformedHomogeneousTerm hq hx α a u)

/-- First-order $q$-derivative $D_q\{\mathrm{R}_\alpha(x, a; u \mid q)\} =
(1 - q^\alpha) \mathrm{R}_{\alpha - 1}(x, a; u \mid q)$ on the convergence domain. -/
theorem jacksonDiff_deformedHomogeneous_first {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {α x a u : ℂ}
    (hx : x ≠ 0) (h : ‖u‖ < q ∨ (‖u‖ = q ∧ ‖a / x‖ < ‖(q : ℂ) ^ (1 - α)‖) ∨
      (∃ n : ℕ, (q : ℂ) ^ α = (q : ℂ) ^ n)) :
    jacksonDiff (q : ℂ) (fun t ↦ deformedHomogeneous α t a u q) x =
      (1 - (q : ℂ) ^ α) * deformedHomogeneous (α - 1) x a u q := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hnorm : ‖(q : ℂ) ^ (1 - α)‖ = q * ‖(q : ℂ) ^ (-α)‖ := by
    rw [show (1 : ℂ) - α = 1 + (-α) by ring, Complex.cpow_add 1 (-α) hqC, Complex.cpow_one,
      norm_mul, Complex.norm_of_nonneg hq0.le]
  refine jacksonDiff_deformedHomogeneous_first_of_summable hq0 hx
    (summable_deformedHomogeneousTerm hq0 hq1 hx (h.imp id (Or.imp (fun ⟨hu, ha⟩ ↦ ⟨hu, by
      rw [hnorm] at ha
      exact ha.trans (mul_lt_of_lt_one_left (norm_pos_iff.mpr (cpow_ne_zero_of_ne_zero hqC (-α)))
        hq1)⟩) id)))
    (summable_deformedHomogeneousTerm hq0 hq1 (mul_ne_zero hqC hx) (h.imp id (Or.imp
      (fun ⟨hu, ha⟩ ↦ ⟨hu, by
        rw [hnorm] at ha
        rw [div_mul_eq_div_div_swap, norm_div (a / x) (q : ℂ), Complex.norm_of_nonneg hq0.le]
        exact (div_lt_iff₀' hq0).mpr ha⟩) id)))

/-- Formal second-variable $q$-derivative of `formalDeformedHomogeneous` in `ℂ⟦X⟧`. -/
theorem formalJacksonDiff_formalDeformedHomogeneous {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (α a u : ℂ) :
    formalJacksonDiff (q : ℂ) (formalDeformedHomogeneous α a u q) =
      (1 - (q : ℂ) ^ α) • PowerSeries.rescale u (formalDeformedHomogeneous (α - 1) a u q) := by
  ext k; simp only [coeff_formalJacksonDiff, coeff_formalDeformedHomogeneous,
    PowerSeries.coeff_smul, PowerSeries.coeff_rescale, smul_eq_mul]
  rw [← mul_assoc (1 - (q : ℂ) ^ (k + 1)), ← mul_assoc _ (genQBinom (q : ℂ) α (k + 1)),
    one_sub_pow_mul_genQBinom_succ α (one_sub_pow_ne_zero_of_lt hq0 hq1 k), choose_two_succ' k,
    pow_add u (k.choose 2) k, show α - ((k + 1 : ℕ) : ℂ) = α - 1 - (k : ℂ) by push_cast; ring]
  ring

private lemma y_diff_deformedHomogeneousTerm {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {x : ℂ} (hx : x ≠ 0) (α a u : ℂ) (k : ℕ) :
    x⁻¹ * (deformedHomogeneousTerm α a x u q (k + 1) -
        deformedHomogeneousTerm α a ((q : ℂ) * x) u q (k + 1)) =
      (1 - (q : ℂ) ^ α) * deformedHomogeneousTerm (α - 1) a (u * x) u q k := by
  have hc := congrArg (PowerSeries.coeff k)
    (formalJacksonDiff_formalDeformedHomogeneous hq0 hq1 α a u)
  simp only [coeff_formalJacksonDiff, PowerSeries.coeff_smul, PowerSeries.coeff_rescale,
    smul_eq_mul] at hc
  rw [deformedHomogeneousTerm_eq_coeff_mul_pow, deformedHomogeneousTerm_eq_coeff_mul_pow,
    deformedHomogeneousTerm_eq_coeff_mul_pow, mul_pow (q : ℂ) x (k + 1), pow_succ x k,
    mul_pow u x k]
  calc x⁻¹ * (PowerSeries.coeff (k + 1) (formalDeformedHomogeneous α a u q) * (x ^ k * x) -
        PowerSeries.coeff (k + 1) (formalDeformedHomogeneous α a u q) *
          ((q : ℂ) ^ (k + 1) * (x ^ k * x)))
      = (x⁻¹ * x) * ((1 - (q : ℂ) ^ (k + 1)) *
          PowerSeries.coeff (k + 1) (formalDeformedHomogeneous α a u q)) * x ^ k := by ring
    _ = (1 - (q : ℂ) ^ α) *
          (PowerSeries.coeff k (formalDeformedHomogeneous (α - 1) a u q) * (u ^ k * x ^ k)) := by
        rw [inv_mul_cancel₀ hx, one_mul, hc]; ring

/-- Second-variable $q$-derivative $D_q\{\mathrm{R}_\alpha(a, x; u \mid q)\} =
(1 - q^\alpha) \mathrm{R}_{\alpha - 1}(a, u x; u \mid q)$ for $x \ne 0$ under summability. -/
theorem jacksonDiff_deformedHomogeneous_second_of_summable {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {α a x u : ℂ} (hx : x ≠ 0)
    (hs1 : Summable (deformedHomogeneousTerm α a x u q))
    (hs2 : Summable (deformedHomogeneousTerm α a ((q : ℂ) * x) u q)) :
    jacksonDiff (q : ℂ) (fun t ↦ deformedHomogeneous α a t u q) x =
      (1 - (q : ℂ) ^ α) * deformedHomogeneous (α - 1) a (u * x) u q := by
  have hsub : HasSum
      (fun k : ℕ ↦ x⁻¹ * (deformedHomogeneousTerm α a x u q k -
        deformedHomogeneousTerm α a ((q : ℂ) * x) u q k))
      (jacksonDiff (q : ℂ) (fun t ↦ deformedHomogeneous α a t u q) x) := by
    rw [jacksonDiff_of_ne_zero hx, div_eq_inv_mul, deformedHomogeneous_def, deformedHomogeneous_def]
    exact (hs1.hasSum.sub hs2.hasSum).mul_left x⁻¹
  have hsub_shift : HasSum
      (fun k : ℕ ↦ x⁻¹ * (deformedHomogeneousTerm α a x u q (k + 1) -
        deformedHomogeneousTerm α a ((q : ℂ) * x) u q (k + 1)))
      (jacksonDiff (q : ℂ) (fun t ↦ deformedHomogeneous α a t u q) x) := by
    simpa only [Finset.sum_range_one, deformedHomogeneousTerm_zero, sub_self, mul_zero,
      sub_zero] using (hasSum_nat_add_iff' 1).mpr hsub
  have htsum := (hsub_shift.congr_fun fun k ↦
    (y_diff_deformedHomogeneousTerm hq0 hq1 hx α a u k).symm).tsum_eq
  rw [← htsum, deformedHomogeneous_def, ← tsum_mul_left]

private lemma exists_radius_summable_coeff {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {α a u : ℂ}
    (ha : a ≠ 0) (h : ‖u‖ < q ∨ ‖u‖ = q ∨ (∃ n : ℕ, (q : ℂ) ^ α = (q : ℂ) ^ n)) :
    ∃ R > (0 : ℝ), Summable fun k : ℕ ↦
      ‖genQBinom (q : ℂ) α k * u ^ (k.choose 2) * a ^ (α - (k : ℂ))‖ * R ^ k := by
  rcases h with hu | hu | hterm
  · exact ⟨1, zero_lt_one, (summable_norm_deformedHomogeneousTerm_of_lt hq0 hq1 α a 1 hu).congr
      fun k ↦ by simp [deformedHomogeneousTerm_def]⟩
  · let R : ℝ := ‖a‖ * ‖(q : ℂ) ^ (-α)‖ / 2
    have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    have hqα_pos : 0 < ‖(q : ℂ) ^ (-α)‖ :=
      norm_pos_iff.mpr (cpow_ne_zero_of_ne_zero (Complex.ofReal_ne_zero.mpr hq0.ne') (-α))
    have hR : 0 < R := by dsimp only [R]; positivity
    have hR_lt : ‖(R : ℂ) / a‖ < ‖(q : ℂ) ^ (-α)‖ := by
      rw [norm_div, Complex.norm_of_nonneg hR.le]
      have hdiv : R / ‖a‖ = ‖(q : ℂ) ^ (-α)‖ / 2 := by dsimp only [R]; field_simp [ha_pos.ne']
      rw [hdiv]; linarith
    exact ⟨R, hR, (summable_norm_deformedHomogeneousTerm_of_eq hq0 hq1 α ha hu hR_lt).congr
      fun k ↦ by rw [deformedHomogeneousTerm_def, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hR.le]⟩
  · exact ⟨1, zero_lt_one,
      (summable_norm_deformedHomogeneousTerm_of_cpow_eq_pow hq0 hq1 hterm a 1 u).congr
        fun k ↦ by simp [deformedHomogeneousTerm_def]⟩

/-- Second-variable $q$-derivative $D_q\{\mathrm{R}_\alpha(a, x; u \mid q)\} =
(1 - q^\alpha) \mathrm{R}_{\alpha - 1}(a, u x; u \mid q)$ for all $x$ in the convergence domain
(including $x = 0$). -/
theorem jacksonDiff_deformedHomogeneous_second {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {α a x u : ℂ}
    (ha : a ≠ 0)
    (h : ‖u‖ < q ∨ (‖u‖ = q ∧ ‖x / a‖ < ‖(q : ℂ) ^ (-α)‖) ∨
      (∃ n : ℕ, (q : ℂ) ^ α = (q : ℂ) ^ n)) :
    jacksonDiff (q : ℂ) (fun t ↦ deformedHomogeneous α a t u q) x =
      (1 - (q : ℂ) ^ α) * deformedHomogeneous (α - 1) a (u * x) u q := by
  rcases eq_or_ne x 0 with rfl | hx
  · obtain ⟨R, hR, hsR⟩ := exists_radius_summable_coeff hq0 hq1 ha (h.imp id (Or.imp And.left id))
    have h1q : 1 - (q : ℂ) ≠ 0 := sub_ne_zero.mpr (fun heq ↦ hq1.ne (by exact_mod_cast heq.symm))
    have hfun : (fun t ↦ deformedHomogeneous α a t u q) = fun t ↦ ∑' k : ℕ,
        (genQBinom (q : ℂ) α k * u ^ (k.choose 2) * a ^ (α - (k : ℂ))) * t ^ k := by rfl
    rw [jacksonDiff_def, QCalculus.qDeriv_zero, hfun, deriv_tsum_pow_zero hR hsR, mul_zero,
      deformedHomogeneous_zero_y, genQBinom_one, show (1 : ℕ).choose 2 = 0 from rfl, pow_zero,
      mul_one, Nat.cast_one, ← mul_assoc, mul_div_cancel₀ _ h1q]
  · refine jacksonDiff_deformedHomogeneous_second_of_summable hq0 hq1 hx
      (summable_deformedHomogeneousTerm hq0 hq1 ha h)
      (summable_deformedHomogeneousTerm hq0 hq1 ha ?_)
    rcases h with hu | ⟨hu, hxa⟩ | hterm
    · exact Or.inl hu
    · refine Or.inr (Or.inl ⟨hu, ?_⟩)
      rw [mul_div_assoc, norm_mul (q : ℂ) (x / a), Complex.norm_of_nonneg hq0.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) hq1.le).trans_lt hxa
    · exact Or.inr (Or.inr hterm)

private lemma jacksonDiff_iter_congr_pow {q : ℂ} (hq : q ≠ 0) {k : ℕ} {f₁ f₂ : ℂ → ℂ} {x : ℂ}
    (hx : x ≠ 0) (h : ∀ j ≤ k, f₁ (q ^ j * x) = f₂ (q ^ j * x)) :
    (jacksonDiff q)^[k] f₁ x = (jacksonDiff q)^[k] f₂ x := by
  rw [jacksonDiff_iter_eq_sum hq f₁ k hx, jacksonDiff_iter_eq_sum hq f₂ k hx]
  congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi; rw [mul_comm x (q ^ (k - i)), h (k - i) (by omega)]

private lemma jacksonDiff_iter_const_mul {q : ℂ} (hq : q ≠ 0) (c : ℂ) (f : ℂ → ℂ) (k : ℕ)
    {x : ℂ} (hx : x ≠ 0) :
    (jacksonDiff q)^[k] (fun t ↦ c * f t) x = c * (jacksonDiff q)^[k] f x := by
  rw [jacksonDiff_iter_eq_sum hq _ k hx, jacksonDiff_iter_eq_sum hq f k hx]
  have hsum : (∑ i ∈ Finset.range (k + 1),
      (-1 : ℂ) ^ i * QAnalogue.qBinom q k i * q ^ (i.choose 2) * (c * f (x * q ^ (k - i)))) =
    c * ∑ i ∈ Finset.range (k + 1),
      (-1 : ℂ) ^ i * QAnalogue.qBinom q k i * q ^ (i.choose 2) * f (x * q ^ (k - i)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; ring

private lemma qPochhammer_mul_genQBinom_succ {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (α : ℂ) (k : ℕ) :
    TauCeti.qPochhammer (q : ℂ) (q : ℂ) (k + 1) * genQBinom (q : ℂ) α (k + 1) =
      TauCeti.qPochhammer (q : ℂ) (q : ℂ) k * genQBinom (q : ℂ) α k *
        (1 - (q : ℂ) ^ (α - (k : ℂ))) := by
  rw [TauCeti.qPochhammer_succ, ← pow_succ' (q : ℂ) k, genQBinom_succ]
  calc TauCeti.qPochhammer (q : ℂ) (q : ℂ) k * (1 - (q : ℂ) ^ (k + 1)) *
        (genQBinom (q : ℂ) α k * ((1 - (q : ℂ) ^ (α - (k : ℂ))) / (1 - (q : ℂ) ^ (k + 1))))
      = TauCeti.qPochhammer (q : ℂ) (q : ℂ) k * genQBinom (q : ℂ) α k * ((1 - (q : ℂ) ^ (k + 1)) *
          ((1 - (q : ℂ) ^ (α - (k : ℂ))) / (1 - (q : ℂ) ^ (k + 1)))) := by ring
    _ = TauCeti.qPochhammer (q : ℂ) (q : ℂ) k * genQBinom (q : ℂ) α k *
          (1 - (q : ℂ) ^ (α - (k : ℂ))) := by
        rw [mul_div_cancel₀ _ (one_sub_pow_ne_zero_of_lt hq0 hq1 k)]

/-- Iterated first-variable $q$-derivative $D_q^k\{\mathrm{R}_\alpha(x, a; u \mid q)\} =
(q; q)_k \begin{bmatrix} \alpha \\ k \end{bmatrix}_q \mathrm{R}_{\alpha - k}(x, a; u \mid q)$ under
summability at $q^j x$ ($0 \le j \le k$). -/
theorem jacksonDiff_iter_deformedHomogeneous_first_of_summable {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (k : ℕ) {α x a u : ℂ} (hx : x ≠ 0)
    (hs : ∀ j ≤ k, Summable (deformedHomogeneousTerm α ((q : ℂ) ^ j * x) a u q)) :
    (jacksonDiff (q : ℂ))^[k] (fun t ↦ deformedHomogeneous α t a u q) x =
      TauCeti.qPochhammer (q : ℂ) (q : ℂ) k * genQBinom (q : ℂ) α k *
        deformedHomogeneous (α - (k : ℂ)) x a u q := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  induction k generalizing α x with
  | zero => simp
  | succ k ih =>
    have hcongr : (jacksonDiff (q : ℂ))^[k + 1] (fun t ↦ deformedHomogeneous α t a u q) x =
        (jacksonDiff (q : ℂ))^[k]
          (fun t ↦ (1 - (q : ℂ) ^ α) * deformedHomogeneous (α - 1) t a u q) x := by
      rw [Function.iterate_succ_apply]; refine jacksonDiff_iter_congr_pow hqC hx fun j hj ↦ ?_
      have hs2 : Summable (deformedHomogeneousTerm α ((q : ℂ) * ((q : ℂ) ^ j * x)) a u q) := by
        simpa only [← mul_assoc, ← pow_succ'] using hs (j + 1) (by omega)
      exact jacksonDiff_deformedHomogeneous_first_of_summable hq0
        (mul_ne_zero (pow_ne_zero j hqC) hx) (hs j (by omega)) hs2
    rw [hcongr, jacksonDiff_iter_const_mul hqC (1 - (q : ℂ) ^ α) _ k hx]
    by_cases h1 : 1 - (q : ℂ) ^ α = 0
    · have hqα : (q : ℂ) ^ α = (q : ℂ) ^ (0 : ℕ) := by rw [pow_zero]; exact (sub_eq_zero.mp h1).symm
      rw [h1, zero_mul, (genQBinom_eq_zero_iff hq0 hq1 α (k + 1)).mpr ⟨0, Nat.succ_pos k, hqα⟩,
        mul_zero, zero_mul]
    · have hs_sub : ∀ j ≤ k,
          Summable (deformedHomogeneousTerm (α - 1) ((q : ℂ) ^ j * x) a u q) := fun j hj ↦ by
        have hxj : (q : ℂ) ^ j * x ≠ 0 := mul_ne_zero (pow_ne_zero j hqC) hx
        have hsj2 : Summable (deformedHomogeneousTerm α ((q : ℂ) * ((q : ℂ) ^ j * x)) a u q) := by
          simpa only [← mul_assoc, ← pow_succ'] using hs (j + 1) (by omega)
        refine ((((hs j (by omega)).sub hsj2).mul_left ((q : ℂ) ^ j * x)⁻¹).mul_left
          (1 - (q : ℂ) ^ α)⁻¹).congr fun m ↦ ?_
        rw [x_diff_deformedHomogeneousTerm hq0 hxj α a u m, inv_mul_cancel_left₀ h1]
      rw [ih hx hs_sub, qPochhammer_mul_genQBinom_succ hq0 hq1 α k,
        show α - 1 - (k : ℂ) = α - ((k + 1 : ℕ) : ℂ) by push_cast; ring]
      linear_combination -TauCeti.qPochhammer (q : ℂ) (q : ℂ) k *
        deformedHomogeneous (α - ((k + 1 : ℕ) : ℂ)) x a u q * mul_genQBinom_sub_cpow (q : ℂ) α k

/-- Iterated first-variable $q$-derivative $D_q^k\{\mathrm{R}_\alpha(x, a; u \mid q)\} =
(q; q)_k \begin{bmatrix} \alpha \\ k \end{bmatrix}_q \mathrm{R}_{\alpha - k}(x, a; u \mid q)$ on
the convergence domain. -/
theorem jacksonDiff_iter_deformedHomogeneous_first {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ)
    {α x a u : ℂ} (hx : x ≠ 0) (h : ‖u‖ < q ∨ (‖u‖ = q ∧ ‖a / x‖ < ‖(q : ℂ) ^ ((k : ℂ) - α)‖) ∨
      (∃ n : ℕ, (q : ℂ) ^ α = (q : ℂ) ^ n)) :
    (jacksonDiff (q : ℂ))^[k] (fun t ↦ deformedHomogeneous α t a u q) x =
      TauCeti.qPochhammer (q : ℂ) (q : ℂ) k * genQBinom (q : ℂ) α k *
        deformedHomogeneous (α - (k : ℂ)) x a u q := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  refine jacksonDiff_iter_deformedHomogeneous_first_of_summable hq0 hq1 k hx fun j hj ↦
    summable_deformedHomogeneousTerm hq0 hq1 (mul_ne_zero (pow_ne_zero j hqC) hx) ?_
  rcases h with hu | ⟨hu, ha⟩ | hterm
  · exact Or.inl hu
  · refine Or.inr (Or.inl ⟨hu, ?_⟩)
    rw [show (k : ℂ) - α = (k : ℂ) + (-α) by ring, Complex.cpow_add (k : ℂ) (-α) hqC,
      Complex.cpow_natCast, norm_mul, norm_pow, Complex.norm_of_nonneg hq0.le] at ha
    rw [div_mul_eq_div_div_swap, norm_div (a / x) ((q : ℂ) ^ j), norm_pow,
      Complex.norm_of_nonneg hq0.le, div_lt_iff₀' (pow_pos hq0 j)]
    exact ha.trans_le (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq0.le hq1.le hj)
      (norm_pos_iff.mpr (cpow_ne_zero_of_ne_zero hqC (-α))).le)
  · exact Or.inr (Or.inr hterm)

/-- Iterated formal first-variable $q$-derivative of `formalDeformedHomogeneous` in `ℂ⟦X⟧`
(Eq. (20)): $D_{q,x}^k \{F_\alpha(x, X)\} = (q; q)_k \begin{bmatrix} \alpha \\ k \end{bmatrix}_q
F_{\alpha - k}(x, X)$. -/
theorem formalDeformedHomogeneous_iter_diff_first {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ)
    (α : ℂ) {x : ℂ} (hx : x ≠ 0) (u : ℂ) :
    PowerSeries.mk (fun m ↦ (jacksonDiff (q : ℂ))^[k]
        (fun t ↦ PowerSeries.coeff m (formalDeformedHomogeneous α t u q)) x) =
      (TauCeti.qPochhammer (q : ℂ) (q : ℂ) k * genQBinom (q : ℂ) α k) •
        formalDeformedHomogeneous (α - (k : ℂ)) x u q := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  ext m
  simp only [PowerSeries.coeff_mk, PowerSeries.coeff_smul, coeff_formalDeformedHomogeneous,
    smul_eq_mul]
  rw [jacksonDiff_iter_const_mul hqC _ (fun t : ℂ ↦ t ^ (α - (m : ℂ))) k hx,
    jacksonDiff_iter_cpow hq0 hq1.ne k (α - (m : ℂ)) hx,
    show α - (m : ℂ) - (k : ℂ) = α - (k : ℂ) - (m : ℂ) by ring]
  have hbin : genQBinom (q : ℂ) α m * genQBinom (q : ℂ) (α - (m : ℂ)) k =
      genQBinom (q : ℂ) α k * genQBinom (q : ℂ) (α - (k : ℂ)) m := by
    have hqqm := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one (norm_ofReal_lt_one hq0 hq1) m
    have hqqk := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one (norm_ofReal_lt_one hq0 hq1) k
    have hprod (a b : ℕ) (ha : TauCeti.qPochhammer (q : ℂ) (q : ℂ) a ≠ 0)
        (hb : TauCeti.qPochhammer (q : ℂ) (q : ℂ) b ≠ 0) :
        genQBinom (q : ℂ) α a * genQBinom (q : ℂ) (α - (a : ℂ)) b *
          (TauCeti.qPochhammer (q : ℂ) (q : ℂ) a * TauCeti.qPochhammer (q : ℂ) (q : ℂ) b) =
          ∏ j ∈ Finset.range (a + b), (1 - (q : ℂ) ^ (α - (j : ℂ))) := by
      rw [mul_mul_mul_comm, genQBinom_mul_qPochhammer _ ha, genQBinom_mul_qPochhammer _ hb,
        Finset.prod_range_add]
      exact congrArg (_ * ·) (Finset.prod_congr rfl fun j _ ↦ by congr 2; push_cast; ring)
    apply mul_right_cancel₀ (mul_ne_zero hqqm hqqk)
    rw [hprod m k hqqm hqqk, add_comm m k, mul_comm (TauCeti.qPochhammer _ _ m),
      hprod k m hqqk hqqm]
  linear_combination
    (TauCeti.qPochhammer (q : ℂ) (q : ℂ) k * u ^ (m.choose 2) * x ^ (α - (k : ℂ) - (m : ℂ))) *
      hbin

/-- Iterated formal second-variable $q$-derivative of `formalDeformedHomogeneous` in `ℂ⟦X⟧`. -/
theorem formalJacksonDiff_iter_formalDeformedHomogeneous {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (k : ℕ) (α a u : ℂ) :
    (formalJacksonDiff (q : ℂ))^[k] (formalDeformedHomogeneous α a u q) =
      (u ^ (k.choose 2) * TauCeti.qPochhammer (q : ℂ) (q : ℂ) k * genQBinom (q : ℂ) α k) •
        PowerSeries.rescale (u ^ k) (formalDeformedHomogeneous (α - (k : ℂ)) a u q) := by
  induction k with
  | zero => ext j; simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, formalJacksonDiff_smul, formalJacksonDiff_rescale,
      formalJacksonDiff_formalDeformedHomogeneous hq0 hq1]
    ext j; simp only [PowerSeries.coeff_smul, PowerSeries.coeff_rescale, smul_eq_mul]
    rw [mul_assoc (u ^ ((k + 1).choose 2)), qPochhammer_mul_genQBinom_succ hq0 hq1 α k,
      choose_two_succ' k, pow_add u (k.choose 2) k, pow_succ u k, mul_pow (u ^ k) u j,
      show α - (k : ℂ) - 1 = α - ((k + 1 : ℕ) : ℂ) by push_cast; ring]; ring

/-- Iterated second-variable $q$-derivative of $\mathrm{R}_\alpha(a, x; u \mid q)$ for $x \ne 0$
under summability at $q^j x$ ($0 \le j \le k$). -/
theorem jacksonDiff_iter_deformedHomogeneous_second_of_summable {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (k : ℕ) {α a x u : ℂ} (hx : x ≠ 0)
    (hs : ∀ j ≤ k, Summable (deformedHomogeneousTerm α a ((q : ℂ) ^ j * x) u q)) :
    (jacksonDiff (q : ℂ))^[k] (fun t ↦ deformedHomogeneous α a t u q) x =
      u ^ (k.choose 2) * TauCeti.qPochhammer (q : ℂ) (q : ℂ) k * genQBinom (q : ℂ) α k *
        deformedHomogeneous (α - (k : ℂ)) a (u ^ k * x) u q := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  induction k generalizing α x with
  | zero => simp
  | succ k ih =>
    have hcongr : (jacksonDiff (q : ℂ))^[k + 1] (fun t ↦ deformedHomogeneous α a t u q) x =
        (jacksonDiff (q : ℂ))^[k]
          (fun t ↦ (1 - (q : ℂ) ^ α) * deformedHomogeneous (α - 1) a (u * t) u q) x := by
      rw [Function.iterate_succ_apply]; refine jacksonDiff_iter_congr_pow hqC hx fun j hj ↦ ?_
      have hs2 : Summable (deformedHomogeneousTerm α a ((q : ℂ) * ((q : ℂ) ^ j * x)) u q) := by
        simpa only [← mul_assoc, ← pow_succ'] using hs (j + 1) (by omega)
      exact jacksonDiff_deformedHomogeneous_second_of_summable hq0 hq1
        (mul_ne_zero (pow_ne_zero j hqC) hx) (hs j (by omega)) hs2
    rw [hcongr, jacksonDiff_iter_const_mul hqC (1 - (q : ℂ) ^ α) _ k hx,
      jacksonDiff_iter_comp_mul_left hqC u (fun t ↦ deformedHomogeneous (α - 1) a t u q) k hx]
    by_cases h1 : 1 - (q : ℂ) ^ α = 0
    · have hqα : (q : ℂ) ^ α = (q : ℂ) ^ (0 : ℕ) := by rw [pow_zero]; exact (sub_eq_zero.mp h1).symm
      rw [h1, zero_mul, (genQBinom_eq_zero_iff hq0 hq1 α (k + 1)).mpr ⟨0, Nat.succ_pos k, hqα⟩,
        mul_zero, zero_mul]
    · by_cases hu0 : u = 0
      · subst hu0; rcases k with _ | k
        · have h1q : 1 - (q : ℂ) ≠ 0 := by simpa using one_sub_pow_ne_zero_of_lt hq0 hq1 0
          simp [deformedHomogeneous_zero_y, mul_div_cancel₀ _ h1q]
        · simp [zero_pow (Nat.succ_ne_zero k), zero_pow (choose_two_add_two_ne_zero k)]
      · have hs_sub : ∀ j ≤ k,
            Summable (deformedHomogeneousTerm (α - 1) a ((q : ℂ) ^ j * (u * x)) u q) := by
          intro j hj; have hxj : (q : ℂ) ^ j * x ≠ 0 := mul_ne_zero (pow_ne_zero j hqC) hx
          have hsj1 := (hs j (by omega)).comp_injective Nat.succ_injective
          have hb : Summable (deformedHomogeneousTerm α a ((q : ℂ) * ((q : ℂ) ^ j * x)) u q) := by
            simpa only [← mul_assoc, ← pow_succ'] using hs (j + 1) (by omega)
          refine (((hsj1.sub (hb.comp_injective Nat.succ_injective)).mul_left
            ((q : ℂ) ^ j * x)⁻¹).mul_left (1 - (q : ℂ) ^ α)⁻¹).congr fun m ↦ ?_
          simp only [Function.comp_apply]
          rw [y_diff_deformedHomogeneousTerm hq0 hq1 hxj α a u m, inv_mul_cancel_left₀ h1,
            show u * ((q : ℂ) ^ j * x) = (q : ℂ) ^ j * (u * x) by ring]
        rw [ih (mul_ne_zero hu0 hx) hs_sub, mul_assoc (u ^ ((k + 1).choose 2)),
          qPochhammer_mul_genQBinom_succ hq0 hq1 α k,
          show u ^ ((k + 1).choose 2) = u ^ (k.choose 2) * u ^ k by rw [choose_two_succ', pow_add],
          pow_succ u k, mul_assoc (u ^ k) u x,
          show α - 1 - (k : ℂ) = α - ((k + 1 : ℕ) : ℂ) by push_cast; ring]
        linear_combination -u ^ (k.choose 2) * u ^ k * TauCeti.qPochhammer (q : ℂ) (q : ℂ) k *
          deformedHomogeneous (α - ((k + 1 : ℕ) : ℂ)) a (u ^ k * (u * x)) u q *
          mul_genQBinom_sub_cpow (q : ℂ) α k

private lemma jacksonDiff_congr_ball {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {R : ℝ} (hR : 0 < R)
    {f₁ f₂ : ℂ → ℂ} (h : ∀ t ∈ Metric.ball (0 : ℂ) R, f₁ t = f₂ t)
    {y : ℂ} (hy : y ∈ Metric.ball (0 : ℂ) R) :
    jacksonDiff (q : ℂ) f₁ y = jacksonDiff (q : ℂ) f₂ y := by
  rcases eq_or_ne y 0 with rfl | hy0
  · have hev : f₁ =ᶠ[nhds (0 : ℂ)] f₂ := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR)] with t ht; exact h t ht
    rw [jacksonDiff_def, jacksonDiff_def, QCalculus.qDeriv_zero, QCalculus.qDeriv_zero,
      hev.deriv_eq]
  · have hqy : (q : ℂ) * y ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right] at hy ⊢; rw [norm_mul, Complex.norm_of_nonneg hq0.le]
      exact (mul_le_of_le_one_left (norm_nonneg y) hq1.le).trans_lt hy
    rw [jacksonDiff_of_ne_zero hy0, jacksonDiff_of_ne_zero hy0, h y hy, h ((q : ℂ) * y) hqy]

private lemma jacksonDiff_const_mul_all (q c : ℂ) (f : ℂ → ℂ) (y : ℂ) :
    jacksonDiff q (fun t ↦ c * f t) y = c * jacksonDiff q f y := by
  rcases eq_or_ne y 0 with rfl | hy
  · rw [jacksonDiff_def, jacksonDiff_def, QCalculus.qDeriv_zero, QCalculus.qDeriv_zero,
      deriv_const_mul_field]; ring
  · exact jacksonDiff_const_mul q c f hy

private lemma jacksonDiff_comp_mul_left_of_diffAt_zero (q c : ℂ) {f : ℂ → ℂ}
    (hf0 : DifferentiableAt ℂ f 0) (y : ℂ) :
    jacksonDiff q (fun t ↦ f (c * t)) y = c * jacksonDiff q f (c * y) := by
  rcases eq_or_ne y 0 with rfl | hy
  · rw [mul_zero, jacksonDiff_def, jacksonDiff_def, QCalculus.qDeriv_zero, QCalculus.qDeriv_zero]
    have hf0' : HasDerivAt f (deriv f 0) (c * 0) := by simpa only [mul_zero] using hf0.hasDerivAt
    have hcomp : HasDerivAt (fun t : ℂ ↦ f (c * t)) (deriv f 0 * c) 0 :=
      hf0'.comp (0 : ℂ) (by simpa using (hasDerivAt_id (0 : ℂ)).const_mul c)
    rw [hcomp.deriv]; ring
  · exact jacksonDiff_comp_mul_left q c f hy

/-- Iterated second-variable $q$-derivative $D_q^k\{\mathrm{R}_\alpha(a, x; u \mid q)\} =
u^{\binom{k}{2}} (q; q)_k \begin{bmatrix} \alpha \\ k \end{bmatrix}_q
\mathrm{R}_{\alpha - k}(a, u^k x; u \mid q)$ on the convergence domain (including $x = 0$). -/
theorem jacksonDiff_iter_deformedHomogeneous_second {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (k : ℕ) {α a x u : ℂ} (ha : a ≠ 0)
    (h : ‖u‖ < q ∨ (‖u‖ = q ∧ ‖x / a‖ < ‖(q : ℂ) ^ (-α)‖) ∨
      (∃ n : ℕ, (q : ℂ) ^ α = (q : ℂ) ^ n)) :
    (jacksonDiff (q : ℂ))^[k] (fun t ↦ deformedHomogeneous α a t u q) x =
      u ^ (k.choose 2) * TauCeti.qPochhammer (q : ℂ) (q : ℂ) k * genQBinom (q : ℂ) α k *
        deformedHomogeneous (α - (k : ℂ)) a (u ^ k * x) u q := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  obtain ⟨R, hR, hxR, hball_cond⟩ : ∃ R > (0 : ℝ), x ∈ Metric.ball (0 : ℂ) R ∧
      ∀ t ∈ Metric.ball (0 : ℂ) R, ‖u‖ < q ∨ (‖u‖ = q ∧ ‖t / a‖ < ‖(q : ℂ) ^ (-α)‖) ∨
        (∃ n : ℕ, (q : ℂ) ^ α = (q : ℂ) ^ n) := by
    rcases h with hu | ⟨hu, hxa⟩ | hterm
    · exact ⟨‖x‖ + 1, by positivity, by rw [Metric.mem_ball, dist_zero_right]; linarith,
        fun _ _ ↦ Or.inl hu⟩
    · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
      have hqα_pos : 0 < ‖(q : ℂ) ^ (-α)‖ := norm_pos_iff.mpr (cpow_ne_zero_of_ne_zero hqC (-α))
      refine ⟨‖a‖ * ‖(q : ℂ) ^ (-α)‖, by positivity, ?_, fun t ht ↦ Or.inr (Or.inl ⟨hu, ?_⟩)⟩
      · rw [Metric.mem_ball, dist_zero_right, mul_comm]; rw [norm_div] at hxa
        exact (div_lt_iff₀ ha_pos).mp hxa
      · rw [Metric.mem_ball, dist_zero_right] at ht
        rw [norm_div, div_lt_iff₀ ha_pos, mul_comm]; exact ht
    · exact ⟨‖x‖ + 1, by positivity, by rw [Metric.mem_ball, dist_zero_right]; linarith,
        fun _ _ ↦ Or.inr (Or.inr hterm)⟩
  suffices hball : ∀ m : ℕ, ∀ y ∈ Metric.ball (0 : ℂ) R,
      (jacksonDiff (q : ℂ))^[m] (fun t ↦ deformedHomogeneous α a t u q) y =
        u ^ (m.choose 2) * TauCeti.qPochhammer (q : ℂ) (q : ℂ) m * genQBinom (q : ℂ) α m *
          deformedHomogeneous (α - (m : ℂ)) a (u ^ m * y) u q from hball k x hxR
  intro m; induction m with
  | zero => intro y _; simp
  | succ m ih =>
    intro y hy
    rw [Function.iterate_succ_apply', jacksonDiff_congr_ball hq0 hq1 hR ih hy,
      jacksonDiff_const_mul_all]
    set Cm := u ^ (m.choose 2) * TauCeti.qPochhammer (q : ℂ) (q : ℂ) m * genQBinom (q : ℂ) α m
    by_cases hgen : genQBinom (q : ℂ) α m = 0
    · obtain ⟨j, hj, hqj⟩ := (genQBinom_eq_zero_iff hq0 hq1 α m).mp hgen
      rw [show Cm = 0 by simp [Cm, hgen], zero_mul,
        (genQBinom_eq_zero_iff hq0 hq1 α (m + 1)).mpr ⟨j, by omega, hqj⟩, mul_zero, zero_mul]
    · have hsub_cond : ‖u‖ < q ∨ (‖u‖ = q ∧ ‖(u ^ m * y) / a‖ < ‖(q : ℂ) ^ (-(α - (m : ℂ)))‖) ∨
          (∃ r : ℕ, (q : ℂ) ^ (α - (m : ℂ)) = (q : ℂ) ^ r) := by
        rcases hball_cond y hy with hu | ⟨hu, hya⟩ | ⟨n, hn⟩
        · exact Or.inl hu
        · refine Or.inr (Or.inl ⟨hu, ?_⟩)
          rw [show -(α - (m : ℂ)) = (m : ℂ) + (-α) by ring, Complex.cpow_add (m : ℂ) (-α) hqC,
            Complex.cpow_natCast, norm_mul, norm_pow, Complex.norm_of_nonneg hq0.le, mul_div_assoc,
            norm_mul, norm_pow, hu]
          exact mul_lt_mul_of_pos_left hya (pow_pos hq0 m)
        · have hmn : m ≤ n := by
            by_contra hlt; exact hgen ((genQBinom_eq_zero_iff hq0 hq1 α m).mpr ⟨n, by omega, hn⟩)
          refine Or.inr (Or.inr ⟨n - m, ?_⟩)
          rw [Complex.cpow_sub α (m : ℂ) hqC, hn, Complex.cpow_natCast,
            div_eq_iff (pow_ne_zero m hqC), ← pow_add, Nat.sub_add_cancel hmn]
      obtain ⟨R₀, hR₀, hs₀⟩ :=
        exists_radius_summable_coeff hq0 hq1 ha (hsub_cond.imp id (Or.imp And.left id))
      have hdiff0 : DifferentiableAt ℂ (fun w ↦ deformedHomogeneous (α - (m : ℂ)) a w u q) 0 :=
        (differentiableOn_tsum_pow hs₀).differentiableAt
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR₀))
      rw [jacksonDiff_comp_mul_left_of_diffAt_zero (q : ℂ) (u ^ m) hdiff0 y,
        jacksonDiff_deformedHomogeneous_second hq0 hq1 ha hsub_cond]
      dsimp only [Cm]
      rw [mul_assoc (u ^ ((m + 1).choose 2)), qPochhammer_mul_genQBinom_succ hq0 hq1 α m,
        choose_two_succ' m, pow_add u (m.choose 2) m, pow_succ' u m, mul_assoc u (u ^ m) y,
        show α - (m : ℂ) - 1 = α - ((m + 1 : ℕ) : ℂ) by push_cast; ring]; ring

end RecurrenceAndQDerivatives

end Papers.arxiv_2607_19622
