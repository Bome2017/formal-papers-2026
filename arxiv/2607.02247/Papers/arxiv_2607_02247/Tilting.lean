module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikael Møller Høgsgaard,
   Patrick Rebeschini, and Tobias Wegel, "Aggregation with Exponential Weights
   is Optimal in Expectation", arXiv:2607.02247 (v1),
   https://arxiv.org/abs/2607.02247. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_02247/README.md. -/

public import Papers.arxiv_2607_02247.Defs

/-!
# Exponentially Tilted Aggregation Inequalities

This module formalizes the deterministic exponential-tilting inequalities that drive the
leave-one-out stability analysis of aggregation with exponential weights in `arXiv:2607.02247v1`
(`EW_main.tex`):

1. **Strong-convexity finite Jensen gap and exponential Mean Value bound**:
   `Papers.arxiv_2607_02247.loss_sum_le_sum_sub_variance_of_strongConvex` establishes the exact
   quadratic variance improvement in Jensen's inequality for $\mu$-strongly convex losses, and
   `Papers.arxiv_2607_02247.abs_exp_div_sub_exp_div_le` bounds $|\exp(a/T) - \exp(b/T)|$ by
   $\frac{1}{T}\exp(\max\{a,b\}/T)|a - b|$.
2. **General tilting inequality for bounded, Lipschitz, strongly convex losses**:
   `Papers.arxiv_2607_02247.tiltedWeight_loss_le` proves that whenever
   $(L^2 / T)\exp(B / T) \le \mu / 2$, evaluating $\ell(\cdot, y)$ at the exponentially tilted
   expectation $\sum_j q_j \widehat{y}_j$ is bounded above by the untitled expected loss
   $\sum_j p_j \ell(\widehat{y}_j, y)$ with constant factor $1$;
   `Papers.arxiv_2607_02247.IsBoundedLipStrongConvexLoss.mul_exp_div_le_half_mod_of_ge` verifies
   non-vacuity of this high-temperature regime for every admissible loss.
3. **Sharpened tilting inequality for squared loss on $[0, b]$**:
   `Papers.arxiv_2607_02247.sub_mul_exp_sq_div_le`,
   `Papers.arxiv_2607_02247.tiltedWeight_sqLoss_le`, and
   `Papers.arxiv_2607_02247.tiltedWeight_sqLoss_le_of_nonneg` establish the sharpened threshold
   $T \ge 4 b^2$ via monotonicity of $v \mapsto \exp(v^2 / T) / (v + r)$ on $[0, b]$. We also prove
   `Papers.arxiv_2607_02247.sqLoss_general_temp_cond_lt_at_four_mul_sq` and
   `Papers.arxiv_2607_02247.sqLoss_general_temp_cond_of_ge` separating the specialized $4 b^2$
   threshold from the general $(L^2 / T)\exp(B / T) \le \mu / 2$ condition, together with the
   low-temperature counterexample `exists_tiltedWeight_sqLoss_gt_of_small_temp`.
4. **Multiplicative naive Jensen tilting bound**:
   `Papers.arxiv_2607_02247.tiltedWeight_loss_le_exp_mul` proves the comparator-degrading
   $\exp(B / T)$ bound obtained from convexity and boundedness alone without strong convexity or
   Lipschitz continuity.

## Main declarations

- `Papers.arxiv_2607_02247.loss_sum_le_sum_sub_variance_of_strongConvex`: finite strong-convexity
  Jensen inequality subtracting $\frac{\mu}{2}\sum_j p_j (\widehat{y}_j - \sum_k p_k
  \widehat{y}_k)^2$.
- `Papers.arxiv_2607_02247.abs_exp_div_sub_exp_div_le`: exponential difference bound
  $|\exp(a/T) - \exp(b/T)| \le \frac{1}{T}\exp(\max\{a,b\}/T)|a - b|$ for $T > 0$.
- `Papers.arxiv_2607_02247.tiltedWeight_loss_le`: general tilting inequality
  $\ell(\sum_j q_j \widehat{y}_j, y) \le \sum_j p_j \ell(\widehat{y}_j, y)$ under
  $(L^2 / T)\exp(B / T) \le \mu / 2$.
- `Papers.arxiv_2607_02247.IsBoundedLipStrongConvexLoss.mul_exp_div_le_half_mod_of_ge`: explicit
  sufficient temperature bound witnessing non-vacuity of $(L^2 / T)\exp(B / T) \le \mu / 2$.
- `Papers.arxiv_2607_02247.sub_mul_exp_sq_div_le`: pointwise auxiliary bound
  $(v - r)\exp(v^2 / T) \le \frac{\exp(r^2 / T)}{2 r}(v^2 - r^2)$ for $v \in [0, b]$, $0 < r \le b$,
  and $T \ge 4 b^2$.
- `Papers.arxiv_2607_02247.tiltedWeight_sqLoss_le`: squared-loss tilting inequality on $[0, b]$ for
  $b > 0$ and $T \ge 4 b^2$.
- `Papers.arxiv_2607_02247.tiltedWeight_sqLoss_le_of_nonneg`: squared-loss tilting inequality in
  `sqLoss` form for $b \ge 0$, $T > 0$, and $T \ge 4 b^2$.
- `Papers.arxiv_2607_02247.sqLoss_general_temp_cond_lt_at_four_mul_sq`,
  `Papers.arxiv_2607_02247.sqLoss_general_temp_cond_of_ge`,
  `Papers.arxiv_2607_02247.exists_tiltedWeight_sqLoss_gt_of_small_temp`: separation between the
  $4 b^2$ and general temperature conditions for squared loss, and failure of tilting at small
  temperature.
- `Papers.arxiv_2607_02247.tiltedWeight_loss_le_exp_mul`: naive convex-Jensen tilting bound with
  multiplicative factor $\exp(B / T)$.

## Source correspondence

- Section 1 (`EW_main.tex`, lines 89–92): comparison between the general Assumption 1 temperature
  condition $(4 b^2 / T)\exp(b^2 / T) \le 1$ and the specialized squared-loss threshold $T \ge 4b^2$
  — `Papers.arxiv_2607_02247.sqLoss_general_temp_cond_lt_at_four_mul_sq`,
  `Papers.arxiv_2607_02247.sqLoss_general_temp_cond_of_ge`.
- Section 2.1 & Section 2.2 (`EW_main.tex`, `\label{lem:tilt-inequality-general}`,
  `\label{eqn:tilt-inequality-general}`, `\label{eqn:Jensen-gap-strong-convexity}`, lines 177–190
  and 231–302):
  - Strong-convexity Jensen gap (`\label{eqn:Jensen-gap-strong-convexity}`, lines 234–253):
    `Papers.arxiv_2607_02247.loss_sum_le_sum_sub_variance_of_strongConvex`.
  - Exponential Mean Value bound (line 282): `Papers.arxiv_2607_02247.abs_exp_div_sub_exp_div_le`.
  - General tilting inequality (`\label{lem:tilt-inequality-general}`,
    `\label{eqn:tilt-inequality-general}`, lines 177–190 and 256–302):
    `Papers.arxiv_2607_02247.tiltedWeight_loss_le`,
    `Papers.arxiv_2607_02247.IsBoundedLipStrongConvexLoss.mul_exp_div_le_half_mod_of_ge`.
- Section 2.1 & Section 2.3 (`EW_main.tex`, `\label{lem:squared-tilt-inequality}`,
  `\label{eqn:squared-tilt-inequality}`, `\label{eqn:tilted-intermediate-1}`, lines 193–204 and
  304–346):
  - Monotonicity auxiliary inequality (`\label{eqn:tilted-intermediate-1}`, lines 313–329):
    `Papers.arxiv_2607_02247.sub_mul_exp_sq_div_le`.
  - Squared-loss tilting inequality (`\label{lem:squared-tilt-inequality}`,
    `\label{eqn:squared-tilt-inequality}`, lines 193–204 and 304–346):
    `Papers.arxiv_2607_02247.tiltedWeight_sqLoss_le`,
    `Papers.arxiv_2607_02247.tiltedWeight_sqLoss_le_of_nonneg`,
    `Papers.arxiv_2607_02247.exists_tiltedWeight_sqLoss_gt_of_small_temp`.
- Section 4 (`EW_main.tex`, lines 475–480):
  - Naive Jensen tilting bound $\ell(\sum_j q_j \widehat{y}_j, y) \le e^{B/T}\sum_j p_j
    \ell(\widehat{y}_j, y)$: `Papers.arxiv_2607_02247.tiltedWeight_loss_le_exp_mul`.
-/

@[expose] public section

namespace Papers.arxiv_2607_02247

/-! ### 1. Strong-convexity Jensen gap and general tilting inequality -/

/-- Strong-convexity finite Jensen inequality: if `ℓ` satisfies
`IsBoundedLipStrongConvexLoss Y B L μ ℓ`, `p` is a probability simplex weight on `Fin M`, every
`yhat j ∈ Y`, and `y ∈ Y`, then evaluating `ℓ · y` at the convex combination `∑ j, p j * yhat j` is
at most the `p`-weighted average loss minus `μ / 2` times the `p`-variance of `yhat`. -/
theorem loss_sum_le_sum_sub_variance_of_strongConvex {Y : Set ℝ} {B L μ : ℝ} {ℓ : ℝ → ℝ → ℝ}
    (hℓ : IsBoundedLipStrongConvexLoss Y B L μ ℓ) {M : ℕ} {p : Fin M → ℝ}
    (hp : (Finset.univ : Finset (Fin M)).IsSimplexWeightOn p) {yhat : Fin M → ℝ}
    (hyhat : ∀ j, yhat j ∈ Y) {y : ℝ} (hy : y ∈ Y) :
    ℓ (∑ j : Fin M, p j * yhat j) y ≤
      ∑ j : Fin M, p j * ℓ (yhat j) y -
        μ / 2 * ∑ j : Fin M, p j * (yhat j - ∑ k : Fin M, p k * yhat k) ^ 2 := by
  obtain ⟨hp0, hpsum⟩ := Finset.isSimplexWeightOn_iff.mp hp
  set m : ℝ := ∑ k : Fin M, p k * yhat k
  have hjensen :
      ℓ m y - μ / 2 * m ^ 2 ≤ ∑ j : Fin M, p j * (ℓ (yhat j) y - μ / 2 * yhat j ^ 2) := by
    simpa only [smul_eq_mul, m] using
      (hℓ.convexOn_sub_sq hy).map_sum_le hp0 hpsum (fun j _ ↦ hyhat j)
  have hvar : ∑ j : Fin M, p j * (yhat j - m) ^ 2 = ∑ j : Fin M, p j * yhat j ^ 2 - m ^ 2 := by
    have hlin : ∑ j : Fin M, 2 * m * (p j * yhat j) = 2 * m ^ 2 := by
      rw [← Finset.mul_sum]
      change 2 * m * m = 2 * m ^ 2
      ring
    have hconst : ∑ j : Fin M, p j * m ^ 2 = m ^ 2 := by
      rw [← Finset.sum_mul, hpsum, one_mul]
    calc
      ∑ j : Fin M, p j * (yhat j - m) ^ 2
        = ∑ j : Fin M, (p j * yhat j ^ 2 - 2 * m * (p j * yhat j) + p j * m ^ 2) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ = ∑ j : Fin M, p j * yhat j ^ 2 -
            ∑ j : Fin M, 2 * m * (p j * yhat j) + ∑ j : Fin M, p j * m ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = ∑ j : Fin M, p j * yhat j ^ 2 - m ^ 2 := by
          rw [hlin, hconst]
          ring
  have hrhs :
      ∑ j : Fin M, p j * (ℓ (yhat j) y - μ / 2 * yhat j ^ 2) =
        ∑ j : Fin M, p j * ℓ (yhat j) y - μ / 2 * ∑ j : Fin M, p j * yhat j ^ 2 := by
    calc
      ∑ j : Fin M, p j * (ℓ (yhat j) y - μ / 2 * yhat j ^ 2)
        = ∑ j : Fin M, p j * ℓ (yhat j) y - ∑ j : Fin M, μ / 2 * (p j * yhat j ^ 2) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ = ∑ j : Fin M, p j * ℓ (yhat j) y - μ / 2 * ∑ j : Fin M, p j * yhat j ^ 2 := by
          rw [← Finset.mul_sum]
  rw [hvar]
  linarith [hjensen, hrhs]

/-- Exponential Mean Value bound: for all `a, b : ℝ` and `T > 0`,
`|exp (a / T) - exp (b / T)| ≤ (1 / T) * exp (max a b / T) * |a - b|`. -/
theorem abs_exp_div_sub_exp_div_le {a b T : ℝ} (hT : 0 < T) :
    |Real.exp (a / T) - Real.exp (b / T)| ≤ 1 / T * Real.exp (max a b / T) * |a - b| := by
  wlog hab : b ≤ a generalizing a b
  · rw [abs_sub_comm, max_comm, abs_sub_comm a b]
    exact this (le_of_not_ge hab)
  have hsub : 0 ≤ a - b := sub_nonneg.mpr hab
  have hdiv : b / T ≤ a / T := div_le_div_of_nonneg_right hab hT.le
  have hexp_le : Real.exp (b / T) ≤ Real.exp (a / T) := Real.exp_le_exp.mpr hdiv
  rw [abs_of_nonneg (sub_nonneg.mpr hexp_le), max_eq_left hab, abs_of_nonneg hsub]
  have hone : 1 - Real.exp (-((a - b) / T)) ≤ (a - b) / T := by
    linarith [Real.add_one_le_exp (-((a - b) / T))]
  have hmul :
      Real.exp (a / T) * (1 - Real.exp (-((a - b) / T))) ≤
        Real.exp (a / T) * ((a - b) / T) :=
    mul_le_mul_of_nonneg_left hone (Real.exp_nonneg _)
  have hlhs :
      Real.exp (a / T) * (1 - Real.exp (-((a - b) / T))) =
        Real.exp (a / T) - Real.exp (b / T) := by
    rw [mul_sub, mul_one, ← Real.exp_add]
    have harg : a / T + -((a - b) / T) = b / T := by ring
    rw [harg]
  have hrhs : Real.exp (a / T) * ((a - b) / T) = 1 / T * Real.exp (a / T) * (a - b) := by ring
  linarith [hmul, hlhs, hrhs]

/-- General exponential tilting inequality: if `ℓ` satisfies
`IsBoundedLipStrongConvexLoss Y B L μ ℓ`, `p` is a probability simplex weight on `Fin M`, every
`yhat j ∈ Y`, `y ∈ Y`, and `T > 0` satisfies `(L ^ 2 / T) * exp (B / T) ≤ μ / 2`, then the loss at
the exponentially tilted prediction `∑ j, tiltedWeight ℓ T p yhat y j * yhat j` is at most
`∑ j, p j * ℓ (yhat j) y`. -/
theorem tiltedWeight_loss_le {Y : Set ℝ} {B L μ : ℝ} {ℓ : ℝ → ℝ → ℝ}
    (hℓ : IsBoundedLipStrongConvexLoss Y B L μ ℓ) {M : ℕ} {p : Fin M → ℝ}
    (hp : (Finset.univ : Finset (Fin M)).IsSimplexWeightOn p) {yhat : Fin M → ℝ}
    (hyhat : ∀ j, yhat j ∈ Y) {y : ℝ} (hy : y ∈ Y) {T : ℝ} (hT : 0 < T)
    (hcond : L ^ 2 / T * Real.exp (B / T) ≤ μ / 2) :
    ℓ (∑ j : Fin M, tiltedWeight ℓ T p yhat y j * yhat j) y ≤
      ∑ j : Fin M, p j * ℓ (yhat j) y := by
  obtain ⟨hp0, hpsum⟩ := Finset.isSimplexWeightOn_iff.mp hp
  set q : Fin M → ℝ := tiltedWeight ℓ T p yhat y
  set m : ℝ := ∑ k : Fin M, p k * yhat k
  set qbar : ℝ := ∑ j : Fin M, q j * yhat j
  set Z : ℝ := ∑ k : Fin M, p k * Real.exp (ℓ (yhat k) y / T)
  set V : ℝ := ∑ j : Fin M, p j * (yhat j - m) ^ 2
  have hm_mem : m ∈ Y := by
    simpa only [smul_eq_mul, m] using hℓ.convex_domain.sum_mem hp0 hpsum (fun k _ ↦ hyhat k)
  have hqbar_mem : qbar ∈ Y :=
    sum_tiltedWeight_mul_mem hℓ.convex_domain ℓ T hp hyhat y
  have hq_sum : ∑ j : Fin M, q j = 1 := sum_tiltedWeight ℓ T hp yhat y
  have hZ_ge : 1 ≤ Z :=
    one_le_sum_mul_exp hp hT (fun k ↦ hℓ.loss_nonneg (hyhat k) hy)
  have hZ_pos : 0 < Z := zero_lt_one.trans_le hZ_ge
  have hV_nonneg : 0 ≤ V :=
    Finset.sum_nonneg fun j hj ↦ mul_nonneg (hp0 j hj) (sq_nonneg _)
  have hqbar_sub_m : qbar - m = ∑ j : Fin M, q j * (yhat j - m) := by
    calc
      qbar - m = ∑ j : Fin M, q j * yhat j - (∑ j : Fin M, q j) * m := by
        rw [hq_sum, one_mul]
      _ = ∑ j : Fin M, q j * (yhat j - m) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hlip_step : ℓ qbar y - ℓ m y ≤ L * |∑ j : Fin M, q j * (yhat j - m)| := by
    calc
      ℓ qbar y - ℓ m y ≤ |ℓ qbar y - ℓ m y| := le_abs_self _
      _ ≤ L * |qbar - m| := hℓ.abs_loss_sub_le hy hqbar_mem hm_mem
      _ = L * |∑ j : Fin M, q j * (yhat j - m)| := by rw [hqbar_sub_m]
  have hjensen_step : ℓ m y ≤ ∑ j : Fin M, p j * ℓ (yhat j) y - μ / 2 * V :=
    loss_sum_le_sum_sub_variance_of_strongConvex hℓ hp hyhat hy
  have hcenter : ∑ j : Fin M, p j * (yhat j - m) = 0 := by
    calc
      ∑ j : Fin M, p j * (yhat j - m)
        = ∑ j : Fin M, p j * yhat j - (∑ j : Fin M, p j) * m := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = m - 1 * m := by rw [hpsum]
      _ = 0 := by ring
  let c : ℝ := Real.exp (ℓ m y / T)
  have hq_diff :
      ∑ j : Fin M, q j * (yhat j - m) =
        (∑ j : Fin M, p j * (Real.exp (ℓ (yhat j) y / T) - c) * (yhat j - m)) / Z := by
    have hzero_c : ∑ j : Fin M, p j * c * (yhat j - m) = 0 := by
      calc
        ∑ j : Fin M, p j * c * (yhat j - m)
          = c * ∑ j : Fin M, p j * (yhat j - m) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = 0 := by rw [hcenter, mul_zero]
    calc
      ∑ j : Fin M, q j * (yhat j - m)
        = (∑ j : Fin M, p j * Real.exp (ℓ (yhat j) y / T) * (yhat j - m)) / Z := by
          simp_rw [q, tiltedWeight_apply, div_mul_eq_mul_div, ← Finset.sum_div]
          rfl
      _ = (∑ j : Fin M, p j * Real.exp (ℓ (yhat j) y / T) * (yhat j - m) -
            ∑ j : Fin M, p j * c * (yhat j - m)) / Z := by
          rw [hzero_c, sub_zero]
      _ = (∑ j : Fin M, p j * (Real.exp (ℓ (yhat j) y / T) - c) * (yhat j - m)) / Z := by
          rw [← Finset.sum_sub_distrib]
          congr 1
          exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hterm_le (j : Fin M) :
      |p j * (Real.exp (ℓ (yhat j) y / T) - c) * (yhat j - m)| ≤
        L / T * Real.exp (B / T) * (p j * (yhat j - m) ^ 2) := by
    have hpj : 0 ≤ p j := hp0 j (Finset.mem_univ j)
    have hmvt := abs_exp_div_sub_exp_div_le (a := ℓ (yhat j) y) (b := ℓ m y) hT
    have hmax_le : max (ℓ (yhat j) y) (ℓ m y) / T ≤ B / T :=
      div_le_div_of_nonneg_right
        (max_le (hℓ.loss_le (hyhat j) hy) (hℓ.loss_le hm_mem hy)) hT.le
    have hexp_bound :
        Real.exp (max (ℓ (yhat j) y) (ℓ m y) / T) ≤ Real.exp (B / T) :=
      Real.exp_le_exp.mpr hmax_le
    have hlip_j : |ℓ (yhat j) y - ℓ m y| ≤ L * |yhat j - m| :=
      hℓ.abs_loss_sub_le hy (hyhat j) hm_mem
    have hexp_diff :
        |Real.exp (ℓ (yhat j) y / T) - c| ≤
          L / T * Real.exp (B / T) * |yhat j - m| := by
      calc
        |Real.exp (ℓ (yhat j) y / T) - c|
          ≤ 1 / T * Real.exp (max (ℓ (yhat j) y) (ℓ m y) / T) * |ℓ (yhat j) y - ℓ m y| := hmvt
        _ ≤ 1 / T * Real.exp (B / T) * (L * |yhat j - m|) := by
            refine mul_le_mul ?_ hlip_j (abs_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_left hexp_bound (by positivity)
        _ = L / T * Real.exp (B / T) * |yhat j - m| := by ring
    calc
      |p j * (Real.exp (ℓ (yhat j) y / T) - c) * (yhat j - m)|
        = p j * |Real.exp (ℓ (yhat j) y / T) - c| * |yhat j - m| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hpj]
      _ ≤ p j * (L / T * Real.exp (B / T) * |yhat j - m|) * |yhat j - m| := by
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          exact mul_le_mul_of_nonneg_left hexp_diff hpj
      _ = L / T * Real.exp (B / T) * (p j * |yhat j - m| ^ 2) := by ring
      _ = L / T * Real.exp (B / T) * (p j * (yhat j - m) ^ 2) := by rw [sq_abs]
  have hshift_bound :
      |∑ j : Fin M, q j * (yhat j - m)| ≤ L / T * Real.exp (B / T) * V := by
    rw [hq_diff, abs_div, abs_of_pos hZ_pos]
    calc
      |∑ j : Fin M, p j * (Real.exp (ℓ (yhat j) y / T) - c) * (yhat j - m)| / Z
        ≤ |∑ j : Fin M, p j * (Real.exp (ℓ (yhat j) y / T) - c) * (yhat j - m)| :=
          div_le_self (abs_nonneg _) hZ_ge
      _ ≤ ∑ j : Fin M, |p j * (Real.exp (ℓ (yhat j) y / T) - c) * (yhat j - m)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin M, L / T * Real.exp (B / T) * (p j * (yhat j - m) ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ hterm_le j
      _ = L / T * Real.exp (B / T) * V := by rw [← Finset.mul_sum]
  have hL_shift :
      L * |∑ j : Fin M, q j * (yhat j - m)| ≤ L ^ 2 / T * Real.exp (B / T) * V := by
    calc
      L * |∑ j : Fin M, q j * (yhat j - m)|
        ≤ L * (L / T * Real.exp (B / T) * V) :=
          mul_le_mul_of_nonneg_left hshift_bound hℓ.lip_pos.le
      _ = L ^ 2 / T * Real.exp (B / T) * V := by ring
  have hcond_V : L ^ 2 / T * Real.exp (B / T) * V ≤ μ / 2 * V :=
    mul_le_mul_of_nonneg_right hcond hV_nonneg
  linarith [hlip_step, hjensen_step, hL_shift, hcond_V]

/-- Explicit sufficient high-temperature threshold for any loss satisfying
`IsBoundedLipStrongConvexLoss Y B L μ ℓ`: whenever `max B (2 * exp 1 * L ^ 2 / μ) ≤ T`, both
`0 < T` and `(L ^ 2 / T) * exp (B / T) ≤ μ / 2` hold. -/
theorem IsBoundedLipStrongConvexLoss.mul_exp_div_le_half_mod_of_ge
    {Y : Set ℝ} {B L μ : ℝ} {ℓ : ℝ → ℝ → ℝ}
    (hℓ : IsBoundedLipStrongConvexLoss Y B L μ ℓ) {T : ℝ}
    (hT : max B (2 * Real.exp 1 * L ^ 2 / μ) ≤ T) :
    0 < T ∧ L ^ 2 / T * Real.exp (B / T) ≤ μ / 2 := by
  have hBT : B ≤ T := le_trans (le_max_left _ _) hT
  have hLT : 2 * Real.exp 1 * L ^ 2 / μ ≤ T := le_trans (le_max_right _ _) hT
  have hT_pos : 0 < T := hℓ.bound_pos.trans_le hBT
  refine ⟨hT_pos, ?_⟩
  have hdiv_one : B / T ≤ 1 := (div_le_one hT_pos).mpr hBT
  have hexp_le : Real.exp (B / T) ≤ Real.exp 1 := Real.exp_le_exp.mpr hdiv_one
  have hμ_pos : 0 < μ := hℓ.mod_pos
  have hprod : 2 * Real.exp 1 * L ^ 2 ≤ T * μ := (div_le_iff₀ hμ_pos).mp hLT
  have hstep : L ^ 2 / T * Real.exp 1 ≤ μ / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hT_pos zero_lt_two]
    linarith
  calc
    L ^ 2 / T * Real.exp (B / T)
      ≤ L ^ 2 / T * Real.exp 1 :=
        mul_le_mul_of_nonneg_left hexp_le (div_nonneg (sq_nonneg L) hT_pos.le)
    _ ≤ μ / 2 := hstep

/-! ### 2. Multiplicative naive Jensen tilting bound -/

/-- Naive Jensen tilting bound: if `yhat ↦ ℓ yhat y` is convex on `Y` (which includes convexity of
`Y`), each loss evaluation `ℓ (yhat j) y` lies in `[0, B]`, `p` is a probability simplex weight on
`Fin M`, every `yhat j ∈ Y`, and `T > 0`, then `ℓ (∑ j, tiltedWeight ℓ T p yhat y j * yhat j) y`
is at most `exp (B / T) * ∑ j, p j * ℓ (yhat j) y`. -/
theorem tiltedWeight_loss_le_exp_mul {Y : Set ℝ} {B : ℝ} {ℓ : ℝ → ℝ → ℝ} {y : ℝ}
    (hconv : ConvexOn ℝ Y (fun yhat ↦ ℓ yhat y))
    {M : ℕ} {yhat : Fin M → ℝ} (hnonneg : ∀ j, 0 ≤ ℓ (yhat j) y)
    (hle : ∀ j, ℓ (yhat j) y ≤ B) {p : Fin M → ℝ}
    (hp : (Finset.univ : Finset (Fin M)).IsSimplexWeightOn p)
    (hyhat : ∀ j, yhat j ∈ Y) {T : ℝ} (hT : 0 < T) :
    ℓ (∑ j : Fin M, tiltedWeight ℓ T p yhat y j * yhat j) y ≤
      Real.exp (B / T) * ∑ j : Fin M, p j * ℓ (yhat j) y := by
  obtain ⟨hp0, _⟩ := Finset.isSimplexWeightOn_iff.mp hp
  obtain ⟨hq0, hqsum⟩ :=
    Finset.isSimplexWeightOn_iff.mp (isSimplexWeightOn_tiltedWeight ℓ T hp yhat y)
  have hjensen :
      ℓ (∑ j : Fin M, tiltedWeight ℓ T p yhat y j * yhat j) y ≤
        ∑ j : Fin M, tiltedWeight ℓ T p yhat y j * ℓ (yhat j) y := by
    simpa only [smul_eq_mul] using hconv.map_sum_le hq0 hqsum (fun j _ ↦ hyhat j)
  set Z : ℝ := ∑ k : Fin M, p k * Real.exp (ℓ (yhat k) y / T)
  have hZ_ge : 1 ≤ Z := one_le_sum_mul_exp hp hT hnonneg
  have hnum_nonneg :
      0 ≤ ∑ j : Fin M, p j * Real.exp (ℓ (yhat j) y / T) * ℓ (yhat j) y :=
    Finset.sum_nonneg fun j hj ↦
      mul_nonneg (mul_nonneg (hp0 j hj) (Real.exp_nonneg _)) (hnonneg j)
  calc
    ℓ (∑ j : Fin M, tiltedWeight ℓ T p yhat y j * yhat j) y
      ≤ ∑ j : Fin M, tiltedWeight ℓ T p yhat y j * ℓ (yhat j) y := hjensen
    _ = (∑ j : Fin M, p j * Real.exp (ℓ (yhat j) y / T) * ℓ (yhat j) y) / Z := by
        simp_rw [tiltedWeight_apply, div_mul_eq_mul_div, ← Finset.sum_div]
        rfl
    _ ≤ ∑ j : Fin M, p j * Real.exp (ℓ (yhat j) y / T) * ℓ (yhat j) y :=
        div_le_self hnum_nonneg hZ_ge
    _ ≤ ∑ j : Fin M, Real.exp (B / T) * (p j * ℓ (yhat j) y) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hexp : Real.exp (ℓ (yhat j) y / T) ≤ Real.exp (B / T) :=
          Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (hle j) hT.le)
        calc
          p j * Real.exp (ℓ (yhat j) y / T) * ℓ (yhat j) y
            = Real.exp (ℓ (yhat j) y / T) * (p j * ℓ (yhat j) y) := by ring
          _ ≤ Real.exp (B / T) * (p j * ℓ (yhat j) y) :=
              mul_le_mul_of_nonneg_right hexp (mul_nonneg (hp0 j hj) (hnonneg j))
    _ = Real.exp (B / T) * ∑ j : Fin M, p j * ℓ (yhat j) y := by
        rw [← Finset.mul_sum]

/-! ### 3. Sharpened tilting inequality for squared loss -/

private lemma exp_sq_div_add_antitone {b r v₁ v₂ T : ℝ}
    (hr_pos : 0 < r) (hr_le : r ≤ b) (hv₁ : 0 ≤ v₁) (hv₁₂ : v₁ ≤ v₂) (hv₂ : v₂ ≤ b)
    (hT : 4 * b ^ 2 ≤ T) :
    Real.exp (v₂ ^ 2 / T) / (v₂ + r) ≤ Real.exp (v₁ ^ 2 / T) / (v₁ + r) := by
  have hb_pos : 0 < b := hr_pos.trans_le hr_le
  have hT_pos : 0 < T := (by positivity : 0 < 4 * b ^ 2).trans_le hT
  have hv₁r_pos : 0 < v₁ + r := add_pos_of_nonneg_of_pos hv₁ hr_pos
  have hv₂r_pos : 0 < v₂ + r := add_pos_of_nonneg_of_pos (hv₁.trans hv₁₂) hr_pos
  rw [div_le_div_iff₀ hv₂r_pos hv₁r_pos]
  have hprod_le : (v₁ + v₂) * (v₂ + r) ≤ T := by
    have h1 : v₁ + v₂ ≤ 2 * b := by linarith
    have h2 : v₂ + r ≤ 2 * b := by linarith
    have hmul : (v₁ + v₂) * (v₂ + r) ≤ (2 * b) * (2 * b) :=
      mul_le_mul h1 h2 hv₂r_pos.le (by positivity)
    linarith
  have hdiff_mul : (v₂ - v₁) * ((v₁ + v₂) * (v₂ + r)) ≤ (v₂ - v₁) * T :=
    mul_le_mul_of_nonneg_left hprod_le (sub_nonneg.mpr hv₁₂)
  have hdiv_le : (v₂ - v₁) * ((v₁ + v₂) * (v₂ + r)) / T ≤ v₂ - v₁ :=
    (div_le_iff₀ hT_pos).mpr hdiff_mul
  have hlin : v₁ + r ≤ (v₂ + r) * ((v₁ ^ 2 - v₂ ^ 2) / T + 1) := by
    have hid :
        (v₂ + r) - (v₂ + r) * ((v₁ ^ 2 - v₂ ^ 2) / T + 1) =
          (v₂ - v₁) * ((v₁ + v₂) * (v₂ + r)) / T := by ring
    linarith
  have hexp_step :
      (v₂ + r) * ((v₁ ^ 2 - v₂ ^ 2) / T + 1) ≤
        (v₂ + r) * Real.exp ((v₁ ^ 2 - v₂ ^ 2) / T) :=
    mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hv₂r_pos.le
  calc
    Real.exp (v₂ ^ 2 / T) * (v₁ + r)
      ≤ Real.exp (v₂ ^ 2 / T) * ((v₂ + r) * Real.exp ((v₁ ^ 2 - v₂ ^ 2) / T)) :=
        mul_le_mul_of_nonneg_left (hlin.trans hexp_step) (Real.exp_nonneg _)
    _ = (Real.exp (v₂ ^ 2 / T) * Real.exp ((v₁ ^ 2 - v₂ ^ 2) / T)) * (v₂ + r) := by ring
    _ = Real.exp (v₁ ^ 2 / T) * (v₂ + r) := by
        rw [← Real.exp_add]
        have harg : v₂ ^ 2 / T + (v₁ ^ 2 - v₂ ^ 2) / T = v₁ ^ 2 / T := by ring
        rw [harg]

/-- Pointwise intermediate inequality for squared-loss tilting: for `0 < r ≤ b`, `v ∈ [0, b]`, and
`4 * b ^ 2 ≤ T`, one has
`(v - r) * exp (v ^ 2 / T) ≤ (exp (r ^ 2 / T) / (2 * r)) * (v ^ 2 - r ^ 2)`. -/
theorem sub_mul_exp_sq_div_le {b r v T : ℝ} (hr_pos : 0 < r) (hr_le : r ≤ b)
    (hv : v ∈ Set.Icc 0 b) (hT : 4 * b ^ 2 ≤ T) :
    (v - r) * Real.exp (v ^ 2 / T) ≤ Real.exp (r ^ 2 / T) / (2 * r) * (v ^ 2 - r ^ 2) := by
  have hvr_pos : 0 < v + r := add_pos_of_nonneg_of_pos hv.1 hr_pos
  have hfac :
      (v - r) * Real.exp (v ^ 2 / T) =
        Real.exp (v ^ 2 / T) / (v + r) * (v ^ 2 - r ^ 2) := by
    have hvr_ne : v + r ≠ 0 := hvr_pos.ne'
    field_simp [hvr_ne]
    ring
  have hrr : Real.exp (r ^ 2 / T) / (r + r) = Real.exp (r ^ 2 / T) / (2 * r) := by
    have htwo : r + r = 2 * r := by ring
    rw [htwo]
  rw [hfac, ← hrr]
  rcases le_total r v with hrv | hvr
  · have hanti := exp_sq_div_add_antitone hr_pos hr_le hr_pos.le hrv hv.2 hT
    have hsq_nonneg : 0 ≤ v ^ 2 - r ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right hanti hsq_nonneg
  · have hanti := exp_sq_div_add_antitone hr_pos hr_le hv.1 hvr hr_le hT
    have hsq_nonpos : v ^ 2 - r ^ 2 ≤ 0 := by nlinarith
    exact mul_le_mul_of_nonpos_right hanti hsq_nonpos

/-- Exponential tilting inequality for squared loss on `[0, b]`: for `b > 0`, any probability
simplex weight `p` on `Fin M`, predictions `yhat j ∈ [0, b]`, label `y ∈ [0, b]`, and temperature
`T ≥ 4 * b ^ 2`, the squared error of the `sqLoss`-tilted combination is at most the `p`-weighted
average squared error. -/
theorem tiltedWeight_sqLoss_le {M : ℕ} {b : ℝ} (hb : 0 < b) {p : Fin M → ℝ}
    (hp : (Finset.univ : Finset (Fin M)).IsSimplexWeightOn p) {yhat : Fin M → ℝ}
    (hyhat : ∀ j, yhat j ∈ Set.Icc 0 b) {y : ℝ} (hy : y ∈ Set.Icc 0 b) {T : ℝ}
    (hT : 4 * b ^ 2 ≤ T) :
    (∑ j : Fin M, tiltedWeight sqLoss T p yhat y j * yhat j - y) ^ 2 ≤
      ∑ j : Fin M, p j * (yhat j - y) ^ 2 := by
  obtain ⟨hp0, hpsum⟩ := Finset.isSimplexWeightOn_iff.mp hp
  set q : Fin M → ℝ := tiltedWeight sqLoss T p yhat y
  set u : Fin M → ℝ := fun j ↦ yhat j - y
  set v : Fin M → ℝ := fun j ↦ |u j|
  set R2 : ℝ := ∑ j : Fin M, p j * u j ^ 2
  set Z : ℝ := ∑ k : Fin M, p k * Real.exp (sqLoss (yhat k) y / T)
  have hZ_pos : 0 < Z := sum_mul_exp_pos hp (fun k ↦ sqLoss (yhat k) y / T)
  have hq_sum : ∑ j : Fin M, q j = 1 := sum_tiltedWeight sqLoss T hp yhat y
  have hshift : ∑ j : Fin M, q j * yhat j - y = ∑ j : Fin M, q j * u j := by
    calc
      ∑ j : Fin M, q j * yhat j - y
        = ∑ j : Fin M, q j * yhat j - (∑ j : Fin M, q j) * y := by rw [hq_sum, one_mul]
      _ = ∑ j : Fin M, q j * u j := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hshift]
  have hv_mem (j : Fin M) : v j ∈ Set.Icc 0 b :=
    ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [(hyhat j).1, hy.2], by linarith [(hyhat j).2, hy.1]⟩⟩
  have hv_sq (j : Fin M) : v j ^ 2 = u j ^ 2 := sq_abs (u j)
  have hloss_eq (j : Fin M) : sqLoss (yhat j) y = v j ^ 2 := by
    rw [sqLoss_apply, ← hv_sq j]
  have hR2_nonneg : 0 ≤ R2 :=
    Finset.sum_nonneg fun j hj ↦ mul_nonneg (hp0 j hj) (sq_nonneg _)
  rcases eq_or_lt_of_le hR2_nonneg with hR2_zero | hR2_pos
  · have hterm_zero : ∀ j ∈ (Finset.univ : Finset (Fin M)), p j * u j ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦ mul_nonneg (hp0 j hj) (sq_nonneg _)).mp
        hR2_zero.symm
    have hpju_zero (j : Fin M) : p j * u j = 0 := by
      rcases mul_eq_zero.mp (hterm_zero j (Finset.mem_univ j)) with hpj | huj
      · simp [hpj]
      · simp [sq_eq_zero_iff.mp huj]
    have hqu_zero : ∑ j : Fin M, q j * u j = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp only [q, tiltedWeight_apply]
      calc
        p j * Real.exp (sqLoss (yhat j) y / T) / Z * u j
          = (p j * u j) * Real.exp (sqLoss (yhat j) y / T) / Z := by ring
        _ = 0 := by simp [hpju_zero j]
    rw [hqu_zero]
    linarith
  · set r : ℝ := Real.sqrt R2
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hR2_pos
    have hr_sq : r ^ 2 = R2 := Real.sq_sqrt hR2_nonneg
    have hR2_le : R2 ≤ b ^ 2 := by
      calc
        R2 = ∑ j : Fin M, p j * v j ^ 2 := by
          simp_rw [hv_sq]
          rfl
        _ ≤ ∑ j : Fin M, p j * b ^ 2 := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hvj := hv_mem j
            have hvj_sq : v j ^ 2 ≤ b ^ 2 := by nlinarith [hvj.1, hvj.2]
            exact mul_le_mul_of_nonneg_left hvj_sq (hp0 j hj)
        _ = b ^ 2 := by rw [← Finset.sum_mul, hpsum, one_mul]
    have hr_le : r ≤ b := by
      calc
        r ≤ Real.sqrt (b ^ 2) := Real.sqrt_le_sqrt hR2_le
        _ = b := Real.sqrt_sq hb.le
    have hexp_gap :
        ∑ j : Fin M, p j * ((v j - r) * Real.exp (v j ^ 2 / T)) ≤ 0 := by
      have hsum_zero : ∑ j : Fin M, p j * (v j ^ 2 - r ^ 2) = 0 := by
        calc
          ∑ j : Fin M, p j * (v j ^ 2 - r ^ 2)
            = ∑ j : Fin M, p j * u j ^ 2 - (∑ j : Fin M, p j) * r ^ 2 := by
              simp_rw [hv_sq]
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
          _ = R2 - 1 * R2 := by rw [hpsum, hr_sq]
          _ = 0 := by ring
      calc
        ∑ j : Fin M, p j * ((v j - r) * Real.exp (v j ^ 2 / T))
          ≤ ∑ j : Fin M,
              p j * (Real.exp (r ^ 2 / T) / (2 * r) * (v j ^ 2 - r ^ 2)) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            exact mul_le_mul_of_nonneg_left
              (sub_mul_exp_sq_div_le hr_pos hr_le (hv_mem j) hT) (hp0 j hj)
        _ = Real.exp (r ^ 2 / T) / (2 * r) * ∑ j : Fin M, p j * (v j ^ 2 - r ^ 2) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = 0 := by rw [hsum_zero, mul_zero]
    have hZ_eq : Z = ∑ j : Fin M, p j * Real.exp (v j ^ 2 / T) := by
      simp_rw [Z, hloss_eq]
    have hnum_le_rZ : ∑ j : Fin M, p j * (v j * Real.exp (v j ^ 2 / T)) ≤ r * Z := by
      have hsplit :
          ∑ j : Fin M, p j * ((v j - r) * Real.exp (v j ^ 2 / T)) =
            ∑ j : Fin M, p j * (v j * Real.exp (v j ^ 2 / T)) - r * Z := by
        rw [hZ_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      linarith [hexp_gap, hsplit]
    have habs_le_r : |∑ j : Fin M, q j * u j| ≤ r := by
      calc
        |∑ j : Fin M, q j * u j|
          ≤ ∑ j : Fin M, |q j * u j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin M, q j * v j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (tiltedWeight_nonneg sqLoss T hp yhat y j)]
        _ = (∑ j : Fin M, p j * (v j * Real.exp (v j ^ 2 / T))) / Z := by
            simp_rw [q, tiltedWeight_apply, div_mul_eq_mul_div, ← Finset.sum_div]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hloss_eq]
            ring
        _ ≤ r := (div_le_iff₀ hZ_pos).mpr hnum_le_rZ
    have hsq_le : (∑ j : Fin M, q j * u j) ^ 2 ≤ r ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_pos hr_pos])
    linarith [hsq_le, hr_sq]

/-- Squared-loss exponential tilting inequality in `sqLoss` form for `b ≥ 0`: whenever `0 ≤ b`,
`p` is a probability simplex weight on `Fin M`, `yhat j ∈ [0, b]`, `y ∈ [0, b]`, `0 < T`, and
`4 * b ^ 2 ≤ T`, one has
`sqLoss (∑ j, tiltedWeight sqLoss T p yhat y j * yhat j) y ≤ ∑ j, p j * sqLoss (yhat j) y`. -/
theorem tiltedWeight_sqLoss_le_of_nonneg {M : ℕ} {b : ℝ} (hb : 0 ≤ b) {p : Fin M → ℝ}
    (hp : (Finset.univ : Finset (Fin M)).IsSimplexWeightOn p) {yhat : Fin M → ℝ}
    (hyhat : ∀ j, yhat j ∈ Set.Icc 0 b) {y : ℝ} (hy : y ∈ Set.Icc 0 b) {T : ℝ}
    (hT_pos : 0 < T) (hT : 4 * b ^ 2 ≤ T) :
    sqLoss (∑ j : Fin M, tiltedWeight sqLoss T p yhat y j * yhat j) y ≤
      ∑ j : Fin M, p j * sqLoss (yhat j) y := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have hconv : ConvexOn ℝ (Set.Icc 0 0) (fun u ↦ sqLoss u y) := by
      refine ⟨convex_Icc 0 0, fun u _ v _ a c ha hc hac ↦ ?_⟩
      simp only [sqLoss_apply, smul_eq_mul]
      have hc' : c = 1 - a := eq_sub_of_add_eq' hac
      subst hc'
      have hdiff :
          a * (u - y) ^ 2 + (1 - a) * (v - y) ^ 2 - (a * u + (1 - a) * v - y) ^ 2 =
            a * (1 - a) * (u - v) ^ 2 := by ring
      have hprod_nonneg : 0 ≤ a * (1 - a) * (u - v) ^ 2 := by positivity
      linarith
    have hy0 : y = 0 := le_antisymm hy.2 hy.1
    have hle0 (j : Fin M) : sqLoss (yhat j) y ≤ 0 := by
      have hj0 : yhat j = 0 := le_antisymm (hyhat j).2 (hyhat j).1
      simp [sqLoss_apply, hj0, hy0]
    have hbound :=
      tiltedWeight_loss_le_exp_mul hconv
        (fun j ↦ sqLoss_nonneg (yhat j) y) hle0 hp hyhat hT_pos
    simpa only [zero_div, Real.exp_zero, one_mul] using hbound
  · simp_rw [sqLoss_apply]
    exact tiltedWeight_sqLoss_le hb_pos hp hyhat hy hT

/-! ### 4. Temperature regime comparison and sharpness for squared loss -/

/-- For squared loss on `[0, b]` (`b > 0`) with canonical regularity parameters
`(B, L, μ) = (b ^ 2, 2 * b, 2)`, the critical squared-loss temperature `T = 4 * b ^ 2` violates the
general sufficient condition `(L ^ 2 / T) * exp (B / T) ≤ μ / 2`, witnessing that the specialized
squared-loss tilting analysis strictly widens the admissible temperature range. -/
theorem sqLoss_general_temp_cond_lt_at_four_mul_sq {b : ℝ} (hb : 0 < b) :
    (2 : ℝ) / 2 < (2 * b) ^ 2 / (4 * b ^ 2) * Real.exp (b ^ 2 / (4 * b ^ 2)) := by
  have hb2_ne : b ^ 2 ≠ 0 := (pow_pos hb 2).ne'
  have h1 : (2 * b) ^ 2 / (4 * b ^ 2) = 1 := by
    field_simp [hb2_ne]
    norm_num
  have h2 : b ^ 2 / (4 * b ^ 2) = 1 / 4 := by
    field_simp [hb2_ne]
  rw [h1, h2, one_mul]
  norm_num

/-- For squared loss on `[0, b]` (`b > 0`) with canonical regularity parameters
`(B, L, μ) = (b ^ 2, 2 * b, 2)`, every temperature `T ≥ 5 * b ^ 2` satisfies the general condition
`(L ^ 2 / T) * exp (B / T) ≤ μ / 2`. -/
theorem sqLoss_general_temp_cond_of_ge {b T : ℝ} (hb : 0 < b) (hT : 5 * b ^ 2 ≤ T) :
    (2 * b) ^ 2 / T * Real.exp (b ^ 2 / T) ≤ (2 : ℝ) / 2 := by
  have hb2_pos : 0 < b ^ 2 := pow_pos hb 2
  have hT_pos : 0 < T := (by positivity : 0 < 5 * b ^ 2).trans_le hT
  have h1 : (2 * b) ^ 2 / T ≤ 4 / 5 := by
    rw [div_le_div_iff₀ hT_pos (by norm_num : (0 : ℝ) < 5)]
    linarith
  have h2 : b ^ 2 / T ≤ 1 / 5 := by
    rw [div_le_div_iff₀ hT_pos (by norm_num : (0 : ℝ) < 5)]
    linarith
  have hexp_inv : 4 / 5 ≤ Real.exp (-(1 / 5 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 5 : ℝ))]
  have hexp_fifth : Real.exp (1 / 5 : ℝ) ≤ 5 / 4 := by
    rw [Real.exp_neg] at hexp_inv
    have hmul := mul_le_mul_of_nonneg_left hexp_inv (Real.exp_nonneg (1 / 5 : ℝ))
    rw [mul_inv_cancel₀ (Real.exp_ne_zero _)] at hmul
    linarith
  have hexp_le : Real.exp (b ^ 2 / T) ≤ 5 / 4 :=
    (Real.exp_le_exp.mpr h2).trans hexp_fifth
  calc
    (2 * b) ^ 2 / T * Real.exp (b ^ 2 / T)
      ≤ 4 / 5 * (5 / 4) :=
        mul_le_mul h1 hexp_le (Real.exp_nonneg _) (by norm_num)
    _ = (2 : ℝ) / 2 := by norm_num

/-- Low-temperature counterexample to the squared-loss tilting inequality on `[0, 1]`: at
`T = 1 / 2 > 0` (below `4 * 1 ^ 2 = 4`), there exist a uniform simplex weight `p` on `Fin 2`,
predictions `yhat : Fin 2 → ℝ` in `[0, 1]`, and `y ∈ [0, 1]` for which the tilted squared loss
strictly exceeds `∑ j, p j * (yhat j - y) ^ 2`. -/
theorem exists_tiltedWeight_sqLoss_gt_of_small_temp :
    ∃ (p yhat : Fin 2 → ℝ) (y : ℝ),
      (Finset.univ : Finset (Fin 2)).IsSimplexWeightOn p ∧
      (∀ j, yhat j ∈ Set.Icc (0 : ℝ) 1) ∧
      y ∈ Set.Icc (0 : ℝ) 1 ∧
      ∑ j : Fin 2, p j * (yhat j - y) ^ 2 <
        (∑ j : Fin 2, tiltedWeight sqLoss (1 / 2) p yhat y j * yhat j - y) ^ 2 := by
  refine ⟨fun _ ↦ 1 / 2, ![0, 1], 0, ?_, ?_, ⟨le_rfl, zero_le_one⟩, ?_⟩
  · rw [Finset.isSimplexWeightOn_iff]
    refine ⟨fun _ _ ↦ by norm_num, ?_⟩
    simp
  · intro j
    fin_cases j <;> simp
  · have hexp2 : (3 : ℝ) ≤ Real.exp 2 := by
      linarith [Real.add_one_le_exp (2 : ℝ)]
    have hrhs_eq :
        ∑ j : Fin 2, (1 / 2 : ℝ) * (![0, 1] j - 0) ^ 2 = 1 / 2 := by
      simp [Fin.sum_univ_two]
    have hlhs_eq :
        ∑ j : Fin 2, tiltedWeight sqLoss (1 / 2) (fun _ ↦ 1 / 2) ![0, 1] 0 j * ![0, 1] j - 0 =
          Real.exp 2 / (1 + Real.exp 2) := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_zero, mul_one, zero_add, sub_zero, tiltedWeight_apply,
        sqLoss_apply]
      have h0 : ((0 : ℝ) ^ 2) / (1 / 2) = 0 := by norm_num
      have h1 : ((1 : ℝ) ^ 2) / (1 / 2) = 2 := by norm_num
      rw [h0, h1, Real.exp_zero]
      have hden : (1 / 2 : ℝ) * 1 + 1 / 2 * Real.exp 2 ≠ 0 := by positivity
      field_simp [hden]
    rw [hrhs_eq, hlhs_eq]
    have hq_ge : 3 / 4 ≤ Real.exp 2 / (1 + Real.exp 2) := by
      have hpos : (0 : ℝ) < 1 + Real.exp 2 := by positivity
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) hpos]
      linarith
    nlinarith

end Papers.arxiv_2607_02247
