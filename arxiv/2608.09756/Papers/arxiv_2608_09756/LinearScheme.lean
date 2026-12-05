module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vu Thi Hue, Bao Quoc Tang, Do Duc Thuan,
   "Two-sided estimates of Lyapunov exponents for Milstein schemes of non-autonomous stochastic
   differential equations", arXiv:2608.09756v1, https://arxiv.org/abs/2608.09756v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_09756/README.md.
-/

public import PaperLib.Probability.StochasticDifferentialEquation.Milstein
public import Papers.arxiv_2608_09756.Preliminaries
public import Papers.arxiv_2608_09756.TaylorBounds

import Mathlib.Probability.Independence.Integration

/-!
# Linear Non-Autonomous Milstein Schemes, Polynomial Moments, and Remainder Bounds

Formalization under standard Lean axioms of the linear non-autonomous Milstein scheme recursion,
continuous piecewise-linear interpolant, exact logarithmic and $p$-moment product factorizations,
exact centered polynomial moments of the stochastic step perturbation, deterministic cutoff
positivity, and Taylor remainder expectation bounds of Hue, Tang, and Thuan
(`arXiv:2608.09756v1`).

## Main declarations

* `Papers.arxiv_2608_09756.linearY`, `Papers.arxiv_2608_09756.linearStepFactor`,
  `Papers.arxiv_2608_09756.linearMilsteinGrid`,
  `Papers.arxiv_2608_09756.linearMilsteinInterp`, `Papers.arxiv_2608_09756.linearN`:
  linear Milstein step increment, multiplicative factor, grid recursion, continuous
  piecewise-linear interpolant, and quadratic step perturbation.
* `Papers.arxiv_2608_09756.integral_linearY_pow`,
  `Papers.arxiv_2608_09756.integral_linearY_sub_pow`,
  `Papers.arxiv_2608_09756.integral_linearN`,
  `Papers.arxiv_2608_09756.integral_linearN_sq`,
  `Papers.arxiv_2608_09756.integral_linearN_cube`: exact polynomial moment formulas and uniform
  $O(h^2)$ remainder bounds.
* `Papers.arxiv_2608_09756.exists_m_gt_one_linearStepThreshold`,
  `Papers.arxiv_2608_09756.ae_linearN_gt_neg_cutoff`,
  `Papers.arxiv_2608_09756.abs_integral_xiRemainder_linearN_le`,
  `Papers.arxiv_2608_09756.abs_integral_psiRemainder_linearN_le`: step positivity and Taylor
  remainder expectation bounds.

## Source correspondence

* `\eqref{SDE:MScheme:Gen}`, `\eqref{Nk}`, `\eqref{Gen}`, `\eqref{Lya:Compute}`, `\eqref{Xp}`:
  `linearY`, `linearStepFactor`, `linearMilsteinGrid`, `linearMilsteinInterp`, `linearN`,
  `linearMilsteinGrid_eq_prod`, `log_abs_linearMilsteinGrid`,
  `integral_rpow_abs_linearMilsteinGrid`.
* `\label{Lem:ComputeYkj}` and Appendix `\label{Apd.Lem:ComputeYkj}`: `integral_linearY_pow`,
  `integral_linearY_sub_pow`, `abs_integral_linearY_sub_pow_le`, `integral_linearN`,
  `integral_linearN_sq`, `integral_linearN_cube`.
* `\label{Le:Est:Nk}`, `\label{Lem.E(PsiNk)}`:
  `exists_m_gt_one_linearStepThreshold`, `linearN_gt_neg_cutoff`, `ae_linearN_gt_neg_cutoff`,
  `abs_integral_xiRemainder_linearN_le`, `integral_xiRemainder_linearN_sq_le`,
  `abs_integral_psiRemainder_linearN_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2608_09756

/-! ### 1. Linear Milstein Scheme Definitions and Exact Representations -/

section LinearMilsteinDefinitions

/-- Stochastic quadratic increment $Y_k = \alpha \Delta W_k + \frac{\alpha^2}{2} (\Delta W_k)^2$. -/
def linearY {Ω : Type*} (α : ℝ) (W : ℝ≥0 → Ω → ℝ) (h : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  α * brownianIncrement W h k ω + α ^ 2 / 2 * (brownianIncrement W h k ω) ^ 2

theorem linearY_def {Ω : Type*} (α : ℝ) (W : ℝ≥0 → Ω → ℝ) (h : ℝ) (k : ℕ) :
    linearY α W h k = fun ω ↦
      α * brownianIncrement W h k ω + α ^ 2 / 2 * (brownianIncrement W h k ω) ^ 2 := rfl

@[simp, grind =] theorem linearY_apply {Ω : Type*} (α : ℝ) (W : ℝ≥0 → Ω → ℝ) (h : ℝ) (k : ℕ)
    (ω : Ω) : linearY α W h k ω =
      α * brownianIncrement W h k ω + α ^ 2 / 2 * (brownianIncrement W h k ω) ^ 2 := rfl

/-- Deterministic lower bound $Y_k(\omega) \ge -1 / 2$ via completing the square. -/
theorem linearY_ge_neg_half {Ω : Type*} (α : ℝ) (W : ℝ≥0 → Ω → ℝ) (h : ℝ) (k : ℕ) (ω : Ω) :
    -(1 / 2 : ℝ) ≤ linearY α W h k ω := by
  rw [linearY_apply]; nlinarith [sq_nonneg (α * brownianIncrement W h k ω + 1)]

/-- Multiplicative step factor $1 + \Delta A_k - \frac{\alpha^2}{2} h + Y_k$ of the linear
non-autonomous Milstein scheme. -/
def linearStepFactor {Ω : Type*} (a : ℝ → ℝ) (α : ℝ) (W : ℝ≥0 → Ω → ℝ) (h : ℝ) (k : ℕ) (ω : Ω) :
    ℝ := 1 + driftIncrement a h k - α ^ 2 / 2 * h + linearY α W h k ω

theorem linearStepFactor_def {Ω : Type*} (a : ℝ → ℝ) (α : ℝ) (W : ℝ≥0 → Ω → ℝ) (h : ℝ) (k : ℕ) :
    linearStepFactor a α W h k = fun ω ↦
      1 + driftIncrement a h k - α ^ 2 / 2 * h + linearY α W h k ω := rfl

@[simp, grind =] theorem linearStepFactor_apply {Ω : Type*} (a : ℝ → ℝ) (α : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (h : ℝ) (k : ℕ) (ω : Ω) : linearStepFactor a α W h k ω =
      1 + driftIncrement a h k - α ^ 2 / 2 * h + linearY α W h k ω := rfl

/-- Discrete-time Milstein grid approximation $X_h(t_n)$ for the linear non-autonomous SDE
$\mathrm{d}X(t) = a(t) X(t)\,\mathrm{d}t + \alpha X(t)\,\mathrm{d}W(t)$ started at $x_0$. -/
def linearMilsteinGrid {Ω : Type*} (a : ℝ → ℝ) (α x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (h : ℝ) :
    ℕ → Ω → ℝ
  | 0, _ => x₀
  | n + 1, ω => linearMilsteinGrid a α x₀ W h n ω * linearStepFactor a α W h n ω

theorem linearMilsteinGrid_def {Ω : Type*} (a : ℝ → ℝ) (α x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (h : ℝ)
    (n : ℕ) (ω : Ω) : linearMilsteinGrid a α x₀ W h n ω =
      match n with
      | 0 => x₀
      | m + 1 => linearMilsteinGrid a α x₀ W h m ω * linearStepFactor a α W h m ω := by
  cases n <;> rfl

@[simp, grind =] theorem linearMilsteinGrid_zero {Ω : Type*} (a : ℝ → ℝ) (α x₀ : ℝ)
    (W : ℝ≥0 → Ω → ℝ) (h : ℝ) (ω : Ω) : linearMilsteinGrid a α x₀ W h 0 ω = x₀ := rfl

@[simp, grind =] theorem linearMilsteinGrid_succ {Ω : Type*} (a : ℝ → ℝ) (α x₀ : ℝ)
    (W : ℝ≥0 → Ω → ℝ) (h : ℝ) (n : ℕ) (ω : Ω) : linearMilsteinGrid a α x₀ W h (n + 1) ω =
      linearMilsteinGrid a α x₀ W h n ω * linearStepFactor a α W h n ω := rfl

section
open PaperLib

/-- When $a \equiv c$ is autonomous and $h \ge 0$, `linearMilsteinGrid` coincides identically with
`ProbabilityTheory.milsteinGrid` for $b(x) = c x$ and $\sigma(x) = \alpha x$. -/
theorem linearMilsteinGrid_const_eq_milsteinGrid {Ω : Type*} (c α x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ)
    {h : ℝ} (hh : 0 ≤ h) (n : ℕ) (ω : Ω) :
    linearMilsteinGrid (fun _ ↦ c) α x₀ W h n ω =
      ProbabilityTheory.milsteinGrid (fun x ↦ c * x) (fun x ↦ α * x) (fun _ ↦ α)
        (fun k ↦ Real.toNNReal (gridTime h k)) W (fun _ ↦ x₀) n ω := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [linearMilsteinGrid_succ, ih, ProbabilityTheory.milsteinGrid_succ,
      ProbabilityTheory.milsteinStep_apply, ProbabilityTheory.eulerMaruyamaStep_apply,
      ProbabilityTheory.doubleItoIncrement_apply, linearStepFactor_apply, linearY_apply,
      driftIncrement_const, brownianIncrement_def,
      Real.coe_toNNReal _ (gridTime_nonneg hh (m + 1)),
      Real.coe_toNNReal _ (gridTime_nonneg hh m), gridTime_succ, add_sub_cancel_left]; ring

end

/-- Continuous-time piecewise-linear Milstein approximation $X_h(t)$ interpolating
`linearMilsteinGrid` across each grid interval $(t_n, t_{n+1}]$. -/
def linearMilsteinInterp {Ω : Type*} (a : ℝ → ℝ) (α x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (h t : ℝ) (ω : Ω) :
    ℝ :=
  if h ≤ 0 ∨ t ≤ 0 then x₀
  else
    let n := ⌊t / h⌋₊; let θ := (t - gridTime h n) / h
    (1 - θ) * linearMilsteinGrid a α x₀ W h n ω + θ * linearMilsteinGrid a α x₀ W h (n + 1) ω

theorem linearMilsteinInterp_def {Ω : Type*} (a : ℝ → ℝ) (α x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (h t : ℝ)
    (ω : Ω) : linearMilsteinInterp a α x₀ W h t ω =
      if h ≤ 0 ∨ t ≤ 0 then x₀
      else
        let n := ⌊t / h⌋₊; let θ := (t - gridTime h n) / h
        (1 - θ) * linearMilsteinGrid a α x₀ W h n ω +
          θ * linearMilsteinGrid a α x₀ W h (n + 1) ω := rfl

/-- At every grid node $t_n = n h$ ($h > 0$), `linearMilsteinInterp` agrees with
`linearMilsteinGrid`. -/
@[simp] theorem linearMilsteinInterp_gridTime {Ω : Type*} (a : ℝ → ℝ) (α x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ)
    {h : ℝ} (hh : 0 < h) (n : ℕ) (ω : Ω) :
    linearMilsteinInterp a α x₀ W h (gridTime h n) ω = linearMilsteinGrid a α x₀ W h n ω := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [linearMilsteinInterp_def]
  · have hnot : ¬ (h ≤ 0 ∨ gridTime h n ≤ 0) := by
      push Not; exact ⟨hh, gridTime_pos hh (Nat.pos_of_ne_zero hn)⟩
    have hdiv : gridTime h n / h = (n : ℝ) := by rw [gridTime_def, mul_div_cancel_right₀ _ hh.ne']
    rw [linearMilsteinInterp_def, ite_eq_right hnot]; dsimp only
    rw [hdiv, Nat.floor_natCast, sub_self, zero_div, sub_zero, one_mul, zero_mul, add_zero]

/-- On each half-open grid interval $(t_n, t_{n+1}]$ ($h > 0$), `linearMilsteinInterp` linearly
interpolates `linearMilsteinGrid ... n` and `linearMilsteinGrid ... (n + 1)`. -/
theorem linearMilsteinInterp_of_mem_Ioc {Ω : Type*} (a : ℝ → ℝ) (α x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ)
    {h : ℝ} (hh : 0 < h) (n : ℕ) {t : ℝ} (ht : t ∈ Set.Ioc (gridTime h n) (gridTime h (n + 1)))
    (ω : Ω) : linearMilsteinInterp a α x₀ W h t ω =
      (1 - (t - gridTime h n) / h) * linearMilsteinGrid a α x₀ W h n ω +
        ((t - gridTime h n) / h) * linearMilsteinGrid a α x₀ W h (n + 1) ω := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rw [linearMilsteinInterp_gridTime a α x₀ W hh (n + 1) ω, gridTime_succ, add_sub_cancel_left,
      div_self hh.ne']; ring
  · have ht_pos : 0 < t := (gridTime_nonneg hh.le n).trans_lt ht.1
    have hnot : ¬ (h ≤ 0 ∨ t ≤ 0) := by push Not; exact ⟨hh, ht_pos⟩
    have hfl : ⌊t / h⌋₊ = n := (Nat.floor_eq_iff (div_nonneg ht_pos.le hh.le)).mpr
      ⟨(le_div_iff₀ hh).mpr (by rw [← gridTime_def]; exact ht.1.le),
        (div_lt_iff₀ hh).mpr (by rw [← Nat.cast_one, ← Nat.cast_add, ← gridTime_def]; exact hlt)⟩
    rw [linearMilsteinInterp_def, ite_eq_right hnot]; dsimp only; rw [hfl]

/-- Quadratic step perturbation $N_k = 2(1 + \Delta A_k)(Y_k - \frac{\alpha^2}{2} h) +
(Y_k - \frac{\alpha^2}{2} h)^2$. -/
def linearN {Ω : Type*} (a : ℝ → ℝ) (α : ℝ) (W : ℝ≥0 → Ω → ℝ) (h : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  2 * (1 + driftIncrement a h k) * (linearY α W h k ω - α ^ 2 / 2 * h) +
    (linearY α W h k ω - α ^ 2 / 2 * h) ^ 2

theorem linearN_def {Ω : Type*} (a : ℝ → ℝ) (α : ℝ) (W : ℝ≥0 → Ω → ℝ) (h : ℝ) (k : ℕ) :
    linearN a α W h k = fun ω ↦
      2 * (1 + driftIncrement a h k) * (linearY α W h k ω - α ^ 2 / 2 * h) +
        (linearY α W h k ω - α ^ 2 / 2 * h) ^ 2 := rfl

@[simp, grind =] theorem linearN_apply {Ω : Type*} (a : ℝ → ℝ) (α : ℝ) (W : ℝ≥0 → Ω → ℝ) (h : ℝ)
    (k : ℕ) (ω : Ω) : linearN a α W h k ω =
      2 * (1 + driftIncrement a h k) * (linearY α W h k ω - α ^ 2 / 2 * h) +
        (linearY α W h k ω - α ^ 2 / 2 * h) ^ 2 := rfl

/-- Exact square decomposition `(linearStepFactor)^2 = (1 + \Delta A_k)^2 + N_k`. -/
theorem linearStepFactor_sq {Ω : Type*} (a : ℝ → ℝ) (α : ℝ) (W : ℝ≥0 → Ω → ℝ) (h : ℝ) (k : ℕ)
    (ω : Ω) : (linearStepFactor a α W h k ω) ^ 2 =
      (1 + driftIncrement a h k) ^ 2 + linearN a α W h k ω := by
  simp only [linearStepFactor_apply, linearN_apply]; ring

/-- Closed-form product representation $X_h(t_n) = x_0 \prod_{k=0}^{n-1} \text{step}_k$. -/
theorem linearMilsteinGrid_eq_prod {Ω : Type*} (a : ℝ → ℝ) (α x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (h : ℝ)
    (n : ℕ) (ω : Ω) : linearMilsteinGrid a α x₀ W h n ω =
      x₀ * ∏ k ∈ Finset.range n, linearStepFactor a α W h k ω := by
  induction n with
  | zero => simp
  | succ m ih => rw [linearMilsteinGrid_succ, ih, Finset.prod_range_succ, mul_assoc]

/-- Exact logarithmic Lyapunov identity $\frac{1}{t_n} \log |X_h(t_n)| = \frac{1}{t_n} \log |x_0|
+ \frac{1}{2 t_n} \sum_{k=0}^{n-1} \log((1 + \Delta A_k)^2 + N_k)$. -/
theorem log_abs_linearMilsteinGrid {Ω : Type*} {a : ℝ → ℝ} {α x₀ : ℝ} (hx₀ : x₀ ≠ 0)
    (W : ℝ≥0 → Ω → ℝ) {h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 1 ≤ n) {ω : Ω}
    (hpos : ∀ k < n, 0 < (1 + driftIncrement a h k) ^ 2 + linearN a α W h k ω) :
    (1 / gridTime h n) * Real.log |linearMilsteinGrid a α x₀ W h n ω| =
      (1 / gridTime h n) * Real.log |x₀| + (1 / (2 * gridTime h n)) * ∑ k ∈ Finset.range n,
        Real.log ((1 + driftIncrement a h k) ^ 2 + linearN a α W h k ω) := by
  have hstep_ne : ∀ k ∈ Finset.range n, |linearStepFactor a α W h k ω| ≠ 0 := fun k hk ↦ by
    rw [abs_ne_zero]; intro hzero; have hsq := linearStepFactor_sq a α W h k ω
    rw [hzero, zero_pow two_ne_zero] at hsq; exact (hpos k (Finset.mem_range.mp hk)).ne hsq
  rw [linearMilsteinGrid_eq_prod, abs_mul, Finset.abs_prod,
    Real.log_mul (abs_ne_zero.mpr hx₀) (Finset.prod_ne_zero_iff.mpr hstep_ne),
    Real.log_prod hstep_ne]
  have hlog_sq : ∀ k ∈ Finset.range n, Real.log |linearStepFactor a α W h k ω| =
      (1 / 2 : ℝ) * Real.log ((1 + driftIncrement a h k) ^ 2 + linearN a α W h k ω) := fun k _ ↦ by
    rw [← linearStepFactor_sq, ← sq_abs, Real.log_pow, Nat.cast_ofNat]; ring
  rw [Finset.sum_congr rfl hlog_sq, ← Finset.mul_sum]; field_simp [(gridTime_pos hh hn).ne']

private lemma prod_range_rpow {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) (p : ℝ) (n : ℕ) :
    (∏ k ∈ Finset.range n, u k) ^ p = ∏ k ∈ Finset.range n, u k ^ p := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ,
      Real.mul_rpow (Finset.prod_nonneg fun k _ ↦ hu k) (hu m), ih, Finset.prod_range_succ]

/-- Exact $p$-moment product factorization $\mathbb{E}|X_h(t_n)|^p = |x_0|^p \prod_{k=0}^{n-1}
\mathbb{E}[((1 + \Delta A_k)^2 + N_k)^{p/2}]$ under mutual independence of Brownian increments. -/
theorem integral_rpow_abs_linearMilsteinGrid {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (a : ℝ → ℝ) (α x₀ : ℝ)
    {h : ℝ} (hh : 0 ≤ h) {p : ℝ} (hp : 0 ≤ p) (n : ℕ) :
    ∫ ω, |linearMilsteinGrid a α x₀ W h n ω| ^ p ∂P = |x₀| ^ p * ∏ k ∈ Finset.range n,
      ∫ ω, ((1 + driftIncrement a h k) ^ 2 + linearN a α W h k ω) ^ (p / 2) ∂P := by
  have : IsProbabilityMeasure P := (hW.hasLaw ∅).isProbabilityMeasure
  let f : ℕ → ℝ → ℝ := fun k x ↦
    |1 + driftIncrement a h k - α ^ 2 / 2 * h + (α * x + α ^ 2 / 2 * x ^ 2)| ^ p
  have hf_cont : ∀ i : Fin n, Continuous (f i) :=
    fun _ ↦ Continuous.rpow_const (by fun_prop) (fun _ ↦ Or.inr hp)
  have hind := (iIndepFun_brownianIncrement hW hh).precomp (Fin.val_injective (n := n))
  have hmX : ∀ i : Fin n, AEMeasurable (brownianIncrement W h i) P :=
    fun i ↦ (hasLaw_brownianIncrement hW hh i).aemeasurable
  have hprod_eq : ∀ ω, |linearMilsteinGrid a α x₀ W h n ω| ^ p =
      |x₀| ^ p * ∏ i : Fin n, f i (brownianIncrement W h i ω) := fun ω ↦ by
    rw [linearMilsteinGrid_eq_prod, abs_mul, Real.mul_rpow (abs_nonneg x₀) (abs_nonneg _),
      Finset.abs_prod, prod_range_rpow (fun _ ↦ abs_nonneg _) p n,
      ← Fin.prod_univ_eq_prod_range (fun k ↦ |linearStepFactor a α W h k ω| ^ p)]; rfl
  have hfactor_sq : ∀ k ω, |linearStepFactor a α W h k ω| ^ p =
      ((1 + driftIncrement a h k) ^ 2 + linearN a α W h k ω) ^ (p / 2) := fun k ω ↦ by
    rw [← linearStepFactor_sq, ← sq_abs, ← Real.rpow_natCast |linearStepFactor a α W h k ω| 2,
      ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat, show (2 : ℝ) * (p / 2) = p by ring]
  simp_rw [hprod_eq]
  rw [integral_const_mul, hind.integral_fun_prod_comp hmX
    (fun i ↦ (hf_cont i).aestronglyMeasurable),
    Fin.prod_univ_eq_prod_range (fun k ↦ ∫ ω, f k (brownianIncrement W h k ω) ∂P)]
  congr 1; refine Finset.prod_congr rfl fun k _ ↦ integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  exact hfactor_sq k ω

end LinearMilsteinDefinitions

/-! ### 2. Exact Moments and Uniform Bounds for `linearY` and `linearN` -/

section LinearMoments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

private lemma integrable_and_integral_sum_range (P : Measure Ω) {f : ℕ → Ω → ℝ} {m : ℕ}
    (hf : ∀ r < m, Integrable (f r) P) :
    Integrable (fun ω ↦ ∑ r ∈ Finset.range m, f r ω) P ∧
      ∫ ω, (∑ r ∈ Finset.range m, f r ω) ∂P = ∑ r ∈ Finset.range m, ∫ ω, f r ω ∂P := by
  induction m with
  | zero => simp
  | succ n ih =>
    obtain ⟨hint_n, heq_n⟩ := ih fun r hr ↦ hf r (Nat.lt_succ_of_lt hr)
    have hfn := hf n (Nat.lt_succ_self n)
    have hsum : (fun ω ↦ ∑ r ∈ Finset.range (n + 1), f r ω) =
        fun ω ↦ (∑ r ∈ Finset.range n, f r ω) + f n ω :=
      funext fun ω ↦ Finset.sum_range_succ (fun r ↦ f r ω) n
    rw [hsum, Finset.sum_range_succ]
    exact ⟨hint_n.add hfn, (integral_add hint_n hfn).trans (by rw [heq_n])⟩

/-- Exact $j$-th moment formula
$\mathbb{E}[Y_k^j] = \sum_{i=0}^{\lfloor j \rfloor_{\mathrm{even}}/2}
\binom{j}{2i} \frac{\alpha^{2j-2i}}{2^{j-2i}} (2j - 2i - 1)!! \, h^{j-i}$. -/
theorem integral_linearY_pow (hW : IsPreBrownianReal W P) (α : ℝ) {h : ℝ} (hh : 0 ≤ h) (k j : ℕ) :
    ∫ ω, (linearY α W h k ω) ^ j ∂P = ∑ i ∈ Finset.range (evenFloor j / 2 + 1),
      (Nat.choose j (2 * i) : ℝ) * (α ^ (2 * j - 2 * i) / 2 ^ (j - 2 * i)) *
        ((2 * j - 2 * i - 1 : ℕ)‼ : ℝ) * h ^ (j - i) := by
  let term : ℕ → Ω → ℝ := fun r ω ↦ (Nat.choose j r : ℝ) *
    (α ^ (2 * j - r) / 2 ^ (j - r)) * brownianIncrement W h k ω ^ (2 * j - r)
  have hexp : ∀ ω, (linearY α W h k ω) ^ j = ∑ r ∈ Finset.range (j + 1), term r ω := fun ω ↦ by
    rw [linearY_apply, add_pow]; refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_le : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hα : α ^ r * α ^ (2 * (j - r)) = α ^ (2 * j - r) := by rw [← pow_add]; congr 1; omega
    have hx : brownianIncrement W h k ω ^ r * brownianIncrement W h k ω ^ (2 * (j - r)) =
        brownianIncrement W h k ω ^ (2 * j - r) := by rw [← pow_add]; congr 1; omega
    dsimp only [term]; rw [mul_pow, mul_pow (α ^ 2 / 2), div_pow, ← pow_mul, ← pow_mul]
    calc α ^ r * brownianIncrement W h k ω ^ r *
          (α ^ (2 * (j - r)) / 2 ^ (j - r) * brownianIncrement W h k ω ^ (2 * (j - r))) *
          (Nat.choose j r : ℝ)
        = (Nat.choose j r : ℝ) * ((α ^ r * α ^ (2 * (j - r))) / 2 ^ (j - r)) *
            (brownianIncrement W h k ω ^ r * brownianIncrement W h k ω ^ (2 * (j - r))) := by ring
      _ = _ := by rw [hα, hx]
  have hint : ∀ r < j + 1, Integrable (term r) P :=
    fun r _ ↦ (integrable_brownianIncrement_pow hW hh k (2 * j - r)).const_mul _
  simp_rw [hexp]; rw [(integrable_and_integral_sum_range P hint).2]
  have hterm_int : ∀ r ∈ Finset.range (j + 1), ∫ ω, term r ω ∂P =
      if Even r then (Nat.choose j r : ℝ) * (α ^ (2 * j - r) / 2 ^ (j - r)) *
        ((2 * j - r - 1 : ℕ)‼ : ℝ) * h ^ (j - r / 2) else 0 := fun r hr ↦ by
    have hr_le : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    dsimp only [term]; rw [integral_const_mul]; split_ifs with hev
    · obtain ⟨i, rfl⟩ := hev
      rw [show 2 * j - (i + i) = 2 * (j - i) by omega,
        integral_brownianIncrement_pow_even hW hh k (j - i), show (i + i) / 2 = i by omega]; ring
    · obtain ⟨i, rfl⟩ := Nat.not_even_iff_odd.mp hev
      rw [show 2 * j - (2 * i + 1) = 2 * (j - i) - 1 by omega,
        integral_brownianIncrement_pow_odd hW hh k (by omega : 1 ≤ j - i), mul_zero]
  rw [Finset.sum_congr rfl hterm_int, ← Finset.sum_filter]; symm
  refine Finset.sum_nbij' (fun i ↦ 2 * i) (fun r ↦ r / 2) ?_ ?_ (fun _ _ ↦ by omega) ?_ ?_
  · intro i hi
    have hi_lt : i < j / 2 + 1 := by simpa [evenFloor_div_two] using Finset.mem_range.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨i, by omega⟩⟩
  · intro r hr
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
    rw [Finset.mem_range, evenFloor_div_two]; omega
  · intro r hr; obtain ⟨m, rfl⟩ := (Finset.mem_filter.mp hr).2; omega
  · intro i _; rw [show (2 * i) / 2 = i by omega]

private lemma integrable_linearY_pow (hW : IsPreBrownianReal W P) (α : ℝ) {h : ℝ} (hh : 0 ≤ h)
    (k j : ℕ) : Integrable (fun ω ↦ (linearY α W h k ω) ^ j) P := by
  have hexp : ∀ ω, (linearY α W h k ω) ^ j = ∑ r ∈ Finset.range (j + 1), (Nat.choose j r : ℝ) *
      (α ^ r * (α ^ 2 / 2) ^ (j - r)) * brownianIncrement W h k ω ^ (r + 2 * (j - r)) := fun ω ↦ by
    rw [linearY_apply, add_pow]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_pow, mul_pow, ← pow_mul]
    have hp := (pow_add (brownianIncrement W h k ω) r (2 * (j - r))).symm
    calc α ^ r * brownianIncrement W h k ω ^ r *
          ((α ^ 2 / 2) ^ (j - r) * brownianIncrement W h k ω ^ (2 * (j - r))) * (Nat.choose j r : ℝ)
        = (Nat.choose j r : ℝ) * (α ^ r * (α ^ 2 / 2) ^ (j - r)) *
            (brownianIncrement W h k ω ^ r * brownianIncrement W h k ω ^ (2 * (j - r))) := by ring
      _ = _ := by rw [hp]
  simp_rw [hexp]
  exact (integrable_and_integral_sum_range P fun r _ ↦
    (integrable_brownianIncrement_pow hW hh k (r + 2 * (j - r))).const_mul _).1

private lemma integrable_linearY_sub_pow (hW : IsPreBrownianReal W P) (α : ℝ) {h : ℝ} (hh : 0 ≤ h)
    (k m : ℕ) : Integrable (fun ω ↦ (linearY α W h k ω - α ^ 2 / 2 * h) ^ m) P := by
  have hexp : ∀ ω, (linearY α W h k ω - α ^ 2 / 2 * h) ^ m = ∑ j ∈ Finset.range (m + 1),
      (Nat.choose m j : ℝ) * (linearY α W h k ω) ^ j * (-(α ^ 2 / 2 * h)) ^ (m - j) := fun ω ↦ by
    rw [sub_eq_add_neg, add_pow]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hexp]
  exact (integrable_and_integral_sum_range P fun j _ ↦
    ((integrable_linearY_pow hW α hh k j).const_mul _).mul_const _).1

/-- All natural powers $(N_k)^l$ of `linearN` are integrable for $h \ge 0$. -/
theorem integrable_linearN_pow (hW : IsPreBrownianReal W P) (a : ℝ → ℝ) (α : ℝ) {h : ℝ}
    (hh : 0 ≤ h) (k l : ℕ) : Integrable (fun ω ↦ (linearN a α W h k ω) ^ l) P := by
  have hexp : ∀ ω, (linearN a α W h k ω) ^ l = ∑ r ∈ Finset.range (l + 1), (Nat.choose l r : ℝ) *
      (2 * (1 + driftIncrement a h k)) ^ r *
      (linearY α W h k ω - α ^ 2 / 2 * h) ^ (r + 2 * (l - r)) := fun ω ↦ by
    rw [linearN_apply, add_pow]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_pow, ← pow_mul]
    have hp := (pow_add (linearY α W h k ω - α ^ 2 / 2 * h) r (2 * (l - r))).symm
    calc (2 * (1 + driftIncrement a h k)) ^ r * (linearY α W h k ω - α ^ 2 / 2 * h) ^ r *
          (linearY α W h k ω - α ^ 2 / 2 * h) ^ (2 * (l - r)) * (Nat.choose l r : ℝ)
        = (Nat.choose l r : ℝ) * (2 * (1 + driftIncrement a h k)) ^ r *
            ((linearY α W h k ω - α ^ 2 / 2 * h) ^ r *
              (linearY α W h k ω - α ^ 2 / 2 * h) ^ (2 * (l - r))) := by ring
      _ = _ := by rw [hp]
  simp_rw [hexp]
  exact (integrable_and_integral_sum_range P fun r _ ↦
    (integrable_linearY_sub_pow hW α hh k (r + 2 * (l - r))).const_mul _).1

/-- Explicit polynomial expression for $\beta_m = \mathbb{E}[(Y_k - \frac{\alpha^2}{2} h)^m]$. -/
def linearCenteredMoment (α h : ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * ∑ i ∈ Finset.range (evenFloor j / 2 + 1),
    (Nat.choose j (2 * i) : ℝ) * (-1 : ℝ) ^ (m - j) * (α ^ (2 * m - 2 * i) / 2 ^ (m - 2 * i)) *
      ((2 * j - 2 * i - 1 : ℕ)‼ : ℝ) * h ^ (m - i)

theorem linearCenteredMoment_def (α h : ℝ) (m : ℕ) : linearCenteredMoment α h m =
    ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * ∑ i ∈ Finset.range (evenFloor j / 2 + 1),
      (Nat.choose j (2 * i) : ℝ) * (-1 : ℝ) ^ (m - j) * (α ^ (2 * m - 2 * i) / 2 ^ (m - 2 * i)) *
        ((2 * j - 2 * i - 1 : ℕ)‼ : ℝ) * h ^ (m - i) := rfl

/-- Exact double-sum formula for $\beta_m = \mathbb{E}[(Y_k - \frac{\alpha^2}{2} h)^m]$
(independent of $k$). -/
theorem integral_linearY_sub_pow (hW : IsPreBrownianReal W P) (α : ℝ) {h : ℝ} (hh : 0 ≤ h)
    (k m : ℕ) : ∫ ω, (linearY α W h k ω - α ^ 2 / 2 * h) ^ m ∂P = linearCenteredMoment α h m := by
  let term : ℕ → Ω → ℝ := fun j ω ↦
    (Nat.choose m j : ℝ) * (linearY α W h k ω) ^ j * (-(α ^ 2 / 2 * h)) ^ (m - j)
  have hexp : ∀ ω, (linearY α W h k ω - α ^ 2 / 2 * h) ^ m =
      ∑ j ∈ Finset.range (m + 1), term j ω := fun ω ↦ by
    rw [sub_eq_add_neg, add_pow]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [term]; ring
  have hint : ∀ j < m + 1, Integrable (term j) P :=
    fun j _ ↦ ((integrable_linearY_pow hW α hh k j).const_mul _).mul_const _
  simp_rw [hexp]; rw [(integrable_and_integral_sum_range P hint).2, linearCenteredMoment_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  dsimp only [term]
  rw [integral_mul_const, integral_const_mul, integral_linearY_pow hW α hh k j, mul_assoc,
    Finset.sum_mul]
  congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : 2 * i ≤ j := by
    have := Finset.mem_range.mp hi; rw [evenFloor_div_two] at this; omega
  have hneg_pow : (-(α ^ 2 / 2 * h)) ^ (m - j) =
      (-1 : ℝ) ^ (m - j) * (α ^ (2 * (m - j)) / 2 ^ (m - j)) * h ^ (m - j) := by
    rw [show -(α ^ 2 / 2 * h) = (-1 : ℝ) * (α ^ 2 / 2) * h by ring, mul_pow, mul_pow,
      div_pow, ← pow_mul]
  have hα : α ^ (2 * j - 2 * i) * α ^ (2 * (m - j)) = α ^ (2 * m - 2 * i) := by
    rw [← pow_add]; congr 1; omega
  have h2 : (2 : ℝ) ^ (j - 2 * i) * (2 : ℝ) ^ (m - j) = (2 : ℝ) ^ (m - 2 * i) := by
    rw [← pow_add]; congr 1; omega
  have hh_pow : h ^ (j - i) * h ^ (m - j) = h ^ (m - i) := by rw [← pow_add]; congr 1; omega
  rw [hneg_pow]
  calc (Nat.choose j (2 * i) : ℝ) * (α ^ (2 * j - 2 * i) / 2 ^ (j - 2 * i)) *
        ((2 * j - 2 * i - 1 : ℕ)‼ : ℝ) * h ^ (j - i) *
        ((-1 : ℝ) ^ (m - j) * (α ^ (2 * (m - j)) / 2 ^ (m - j)) * h ^ (m - j))
      = (Nat.choose j (2 * i) : ℝ) * (-1 : ℝ) ^ (m - j) *
          ((α ^ (2 * j - 2 * i) * α ^ (2 * (m - j))) /
            ((2 : ℝ) ^ (j - 2 * i) * (2 : ℝ) ^ (m - j))) *
          ((2 * j - 2 * i - 1 : ℕ)‼ : ℝ) * (h ^ (j - i) * h ^ (m - j)) := by ring
    _ = _ := by rw [hα, h2, hh_pow]

@[simp] theorem linearCenteredMoment_zero (α h : ℝ) : linearCenteredMoment α h 0 = 1 := by
  simp [linearCenteredMoment_def]

@[simp] theorem linearCenteredMoment_one (α h : ℝ) : linearCenteredMoment α h 1 = 0 := by
  simp [linearCenteredMoment_def, Finset.sum_range_succ]

@[simp] theorem linearCenteredMoment_two (α h : ℝ) :
    linearCenteredMoment α h 2 = α ^ 2 * h + (1 / 2 : ℝ) * α ^ 4 * h ^ 2 := by
  norm_num [linearCenteredMoment_def, Finset.sum_range_succ, Nat.doubleFactorial, Nat.choose]; ring

/-- Centered first moment $\beta_1 = \mathbb{E}[Y_k - \frac{\alpha^2}{2} h] = 0$. -/
theorem integral_linearY_sub_pow_one (hW : IsPreBrownianReal W P) (α : ℝ) {h : ℝ} (hh : 0 ≤ h)
    (k : ℕ) : ∫ ω, (linearY α W h k ω - α ^ 2 / 2 * h) ∂P = 0 := by
  simpa only [pow_one, linearCenteredMoment_one] using integral_linearY_sub_pow hW α hh k 1

/-- Centered second moment $\beta_2 = \alpha^2 h + \frac{1}{2} \alpha^4 h^2$. -/
theorem integral_linearY_sub_pow_two (hW : IsPreBrownianReal W P) (α : ℝ) {h : ℝ} (hh : 0 ≤ h)
    (k : ℕ) :
    ∫ ω, (linearY α W h k ω - α ^ 2 / 2 * h) ^ 2 ∂P = α ^ 2 * h + (1 / 2 : ℝ) * α ^ 4 * h ^ 2 := by
  rw [integral_linearY_sub_pow hW α hh k 2, linearCenteredMoment_two]

/-- Explicit $k$-independent coefficient bounding $|\beta_m| \le C_m h^{\lceil m / 2 \rceil}$ on
$h \in [0, 1]$. -/
def linearCenteredMomentBound (α : ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * ∑ i ∈ Finset.range (evenFloor j / 2 + 1),
    (Nat.choose j (2 * i) : ℝ) * (|α| ^ (2 * m - 2 * i) / 2 ^ (m - 2 * i)) *
      ((2 * j - 2 * i - 1 : ℕ)‼ : ℝ)

theorem linearCenteredMomentBound_nonneg (α : ℝ) (m : ℕ) : 0 ≤ linearCenteredMomentBound α m :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) <|
    Finset.sum_nonneg fun _ _ ↦ by positivity

private lemma abs_linearCenteredMoment_le_ceil (α : ℝ) {h : ℝ} (hh : h ∈ Set.Icc 0 1) (m : ℕ) :
    |linearCenteredMoment α h m| ≤ linearCenteredMomentBound α m * h ^ ((m + 1) / 2) := by
  rw [linearCenteredMoment_def, linearCenteredMomentBound, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)) (Nat.cast_nonneg _)
  have hi_le : 2 * i ≤ j := by
    have := Finset.mem_range.mp hi; rw [evenFloor_div_two] at this; omega
  have hh_pow : |h ^ (m - i)| ≤ h ^ ((m + 1) / 2) := by
    rw [abs_of_nonneg (pow_nonneg hh.1 _),
      show m - i = (m + 1) / 2 + (m - i - (m + 1) / 2) by omega, pow_add]
    exact mul_le_of_le_one_right (pow_nonneg hh.1 _) (pow_le_one₀ hh.1 hh.2)
  have hc1 : |(Nat.choose j (2 * i) : ℝ)| = (Nat.choose j (2 * i) : ℝ) :=
    abs_of_nonneg (Nat.cast_nonneg _)
  have hc2 : |(-1 : ℝ) ^ (m - j)| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
  have hc3 : |α ^ (2 * m - 2 * i) / 2 ^ (m - 2 * i)| =
      |α| ^ (2 * m - 2 * i) / 2 ^ (m - 2 * i) := by
    rw [abs_div, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ (m - 2 * i))]
  have hc4 : |((2 * j - 2 * i - 1 : ℕ)‼ : ℝ)| = ((2 * j - 2 * i - 1 : ℕ)‼ : ℝ) :=
    abs_of_nonneg (Nat.cast_nonneg _)
  rw [abs_mul, abs_mul, abs_mul, abs_mul, hc1, hc2, mul_one, hc3, hc4]
  exact mul_le_mul_of_nonneg_left hh_pow (by positivity)

/-- For every $m \ge 3$ and $h \in [0, 1]$, $|\beta_m| \le C_m h^2$ uniformly in $k$. -/
theorem abs_linearCenteredMoment_le (α : ℝ) {h : ℝ} (hh : h ∈ Set.Icc 0 1) {m : ℕ} (hm : 3 ≤ m) :
    |linearCenteredMoment α h m| ≤ linearCenteredMomentBound α m * h ^ 2 := by
  refine (abs_linearCenteredMoment_le_ceil α hh m).trans (mul_le_mul_of_nonneg_left ?_
    (linearCenteredMomentBound_nonneg α m))
  rw [show (m + 1) / 2 = 2 + ((m + 1) / 2 - 2) by omega, pow_add]
  exact mul_le_of_le_one_right (sq_nonneg h) (pow_le_one₀ hh.1 hh.2)

/-- Uniform $O(h^2)$ bound $|\mathbb{E}[(Y_k - \frac{\alpha^2}{2} h)^m]| \le C_m h^2$ for $m \ge 3$
and $h \in [0, 1]$ (independent of $k$). -/
theorem abs_integral_linearY_sub_pow_le (hW : IsPreBrownianReal W P) (α : ℝ)
    {h : ℝ} (hh : h ∈ Set.Icc 0 1) (k : ℕ) {m : ℕ} (hm : 3 ≤ m) :
    |∫ ω, (linearY α W h k ω - α ^ 2 / 2 * h) ^ m ∂P| ≤ linearCenteredMomentBound α m * h ^ 2 := by
  rw [integral_linearY_sub_pow hW α hh.1 k m]; exact abs_linearCenteredMoment_le α hh hm

/-- Exact $l$-th moment of $N_k$ expanded in centered moments $\beta_{2l - r}$:
$\mathbb{E}[N_k^l] = \sum_{r=0}^l \binom{l}{r} (2(1 + \Delta A_k))^r \beta_{2l - r}$. -/
theorem integral_linearN_pow (hW : IsPreBrownianReal W P) (a : ℝ → ℝ) (α : ℝ) {h : ℝ} (hh : 0 ≤ h)
    (k l : ℕ) : ∫ ω, (linearN a α W h k ω) ^ l ∂P = ∑ r ∈ Finset.range (l + 1),
      (Nat.choose l r : ℝ) * (2 * (1 + driftIncrement a h k)) ^ r *
        linearCenteredMoment α h (r + 2 * (l - r)) := by
  let term : ℕ → Ω → ℝ := fun r ω ↦ (Nat.choose l r : ℝ) * (2 * (1 + driftIncrement a h k)) ^ r *
    (linearY α W h k ω - α ^ 2 / 2 * h) ^ (r + 2 * (l - r))
  have hexp : ∀ ω, (linearN a α W h k ω) ^ l = ∑ r ∈ Finset.range (l + 1), term r ω := fun ω ↦ by
    rw [linearN_apply, add_pow]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [term]; rw [mul_pow, ← pow_mul]
    have hp := (pow_add (linearY α W h k ω - α ^ 2 / 2 * h) r (2 * (l - r))).symm
    calc (2 * (1 + driftIncrement a h k)) ^ r * (linearY α W h k ω - α ^ 2 / 2 * h) ^ r *
          (linearY α W h k ω - α ^ 2 / 2 * h) ^ (2 * (l - r)) * (Nat.choose l r : ℝ)
        = (Nat.choose l r : ℝ) * (2 * (1 + driftIncrement a h k)) ^ r *
            ((linearY α W h k ω - α ^ 2 / 2 * h) ^ r *
              (linearY α W h k ω - α ^ 2 / 2 * h) ^ (2 * (l - r))) := by ring
      _ = _ := by rw [hp]
  have hint : ∀ r < l + 1, Integrable (term r) P :=
    fun r _ ↦ (integrable_linearY_sub_pow hW α hh k (r + 2 * (l - r))).const_mul _
  simp_rw [hexp]; rw [(integrable_and_integral_sum_range P hint).2]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  dsimp only [term]
  rw [integral_const_mul, integral_linearY_sub_pow hW α hh k (r + 2 * (l - r))]

/-- Exact first moment $\mathbb{E}[N_k] = \alpha^2 h + \frac{1}{2} \alpha^4 h^2$. -/
theorem integral_linearN (hW : IsPreBrownianReal W P) (a : ℝ → ℝ) (α : ℝ) {h : ℝ} (hh : 0 ≤ h)
    (k : ℕ) : ∫ ω, linearN a α W h k ω ∂P = α ^ 2 * h + (1 / 2 : ℝ) * α ^ 4 * h ^ 2 := by
  have heq : (fun ω ↦ linearN a α W h k ω) = fun ω ↦ (linearN a α W h k ω) ^ 1 :=
    funext fun _ ↦ (pow_one _).symm
  rw [heq, integral_linearN_pow hW a α hh k 1]
  norm_num [Finset.sum_range_succ, Nat.choose, linearCenteredMoment_one, linearCenteredMoment_two]

/-- Exact second moment formula $\mathbb{E}[N_k^2] = 4(1 + \Delta A_k)^2(\alpha^2 h +
\frac{1}{2} \alpha^4 h^2) + 4(1 + \Delta A_k) \beta_3 + \beta_4$. -/
theorem integral_linearN_sq (hW : IsPreBrownianReal W P) (a : ℝ → ℝ) (α : ℝ) {h : ℝ} (hh : 0 ≤ h)
    (k : ℕ) : ∫ ω, (linearN a α W h k ω) ^ 2 ∂P =
      4 * (1 + driftIncrement a h k) ^ 2 * (α ^ 2 * h + (1 / 2 : ℝ) * α ^ 4 * h ^ 2) +
        4 * (1 + driftIncrement a h k) * linearCenteredMoment α h 3 +
        linearCenteredMoment α h 4 := by
  rw [integral_linearN_pow hW a α hh k 2]
  norm_num [Finset.sum_range_succ, Nat.choose, linearCenteredMoment_two]; ring

/-- Exact third moment formula $\mathbb{E}[N_k^3] = 8(1 + \Delta A_k)^3 \beta_3 +
12(1 + \Delta A_k)^2 \beta_4 + 6(1 + \Delta A_k) \beta_5 + \beta_6$. -/
theorem integral_linearN_cube (hW : IsPreBrownianReal W P) (a : ℝ → ℝ) (α : ℝ) {h : ℝ} (hh : 0 ≤ h)
    (k : ℕ) : ∫ ω, (linearN a α W h k ω) ^ 3 ∂P =
      8 * (1 + driftIncrement a h k) ^ 3 * linearCenteredMoment α h 3 +
        12 * (1 + driftIncrement a h k) ^ 2 * linearCenteredMoment α h 4 +
        6 * (1 + driftIncrement a h k) * linearCenteredMoment α h 5 +
        linearCenteredMoment α h 6 := by
  rw [integral_linearN_pow hW a α hh k 3]
  norm_num [Finset.sum_range_succ, Nat.choose]; ring

/-- Under `SatisfiesDriftBound a h₀ γ_low γ_high`, the remainder in $\mathbb{E}[N_k^2]$ after
subtracting $4(1 + \Delta A_k)^2(\alpha^2 h + \frac{1}{2} \alpha^4 h^2)$ is uniformly $O(h^2)$. -/
theorem abs_integral_linearN_sq_sub_le (hW : IsPreBrownianReal W P) {a : ℝ → ℝ}
    {h₀ γ_low γ_high : ℝ} (ha : SatisfiesDriftBound a h₀ γ_low γ_high) (α : ℝ) :
    ∃ C ≥ 0, ∀ h ∈ Set.Ioo 0 (min h₀ 1), ∀ k : ℕ,
      |∫ ω, (linearN a α W h k ω) ^ 2 ∂P -
        4 * (1 + driftIncrement a h k) ^ 2 * (α ^ 2 * h + (1 / 2 : ℝ) * α ^ 4 * h ^ 2)| ≤
        C * h ^ 2 := by
  rw [satisfiesDriftBound_iff] at ha; obtain ⟨_, _, hγ, hinc⟩ := ha
  let M := 1 + max |γ_low| |γ_high|
  have := linearCenteredMomentBound_nonneg α 3; have := linearCenteredMomentBound_nonneg α 4
  refine ⟨4 * M * linearCenteredMomentBound α 3 + linearCenteredMomentBound α 4,
    by positivity, fun h hh k ↦ ?_⟩
  have hh_Icc : h ∈ Set.Icc 0 1 := ⟨hh.1.le, (lt_min_iff.mp hh.2).2.le⟩
  have hh_h₀ : h ∈ Set.Ioo 0 h₀ := ⟨hh.1, (lt_min_iff.mp hh.2).1⟩
  have hAk_le : |1 + driftIncrement a h k| ≤ M := by
    rw [abs_of_pos (by linarith [(hinc h hh_h₀ k).1] : 0 < 1 + driftIncrement a h k)]
    dsimp only [M]; linarith [(hinc h hh_h₀ k).2, le_abs_self γ_high, le_max_right |γ_low| |γ_high|]
  rw [integral_linearN_sq hW a α hh.1.le k, add_assoc, add_sub_cancel_left]
  refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, show |(4 : ℝ)| = 4 by norm_num]
  have hb3 := abs_linearCenteredMoment_le α hh_Icc (by omega : 3 ≤ 3)
  have hb4 := abs_linearCenteredMoment_le α hh_Icc (by omega : 3 ≤ 4)
  linarith [mul_le_mul (mul_le_mul_of_nonneg_left hAk_le (by norm_num : (0 : ℝ) ≤ 4))
    hb3 (abs_nonneg _) (by positivity)]

/-- Under `SatisfiesDriftBound a h₀ γ_low γ_high`, $|\mathbb{E}[N_k^3]| \le C h^2$ uniformly across
$h \in (0, \min(h_0, 1))$ and $k \in \mathbb{N}$. -/
theorem abs_integral_linearN_cube_le (hW : IsPreBrownianReal W P) {a : ℝ → ℝ}
    {h₀ γ_low γ_high : ℝ} (ha : SatisfiesDriftBound a h₀ γ_low γ_high) (α : ℝ) :
    ∃ C ≥ 0, ∀ h ∈ Set.Ioo 0 (min h₀ 1), ∀ k : ℕ,
      |∫ ω, (linearN a α W h k ω) ^ 3 ∂P| ≤ C * h ^ 2 := by
  rw [satisfiesDriftBound_iff] at ha; obtain ⟨_, _, hγ, hinc⟩ := ha
  let M := 1 + max |γ_low| |γ_high|
  let C := ∑ r ∈ Finset.range 4, (Nat.choose 3 r : ℝ) * (2 * M) ^ r *
    linearCenteredMomentBound α (r + 2 * (3 - r))
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun r _ ↦
    mul_nonneg (by positivity) (linearCenteredMomentBound_nonneg α _)
  refine ⟨C, hC_nn, fun h hh k ↦ ?_⟩
  have hh_Icc : h ∈ Set.Icc 0 1 := ⟨hh.1.le, (lt_min_iff.mp hh.2).2.le⟩
  have hh_h₀ : h ∈ Set.Ioo 0 h₀ := ⟨hh.1, (lt_min_iff.mp hh.2).1⟩
  have hAk_pos : 0 < 1 + driftIncrement a h k := by linarith [(hinc h hh_h₀ k).1]
  have hAk_le : 1 + driftIncrement a h k ≤ M := by
    dsimp only [M]; linarith [(hinc h hh_h₀ k).2, le_abs_self γ_high, le_max_right |γ_low| |γ_high|]
  rw [integral_linearN_pow hW a α hh.1.le k 3]; dsimp only [C]; rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr ↦ ?_)
  have hr_le : r ≤ 3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have h2Ak : 2 * (1 + driftIncrement a h k) ≤ 2 * M := by linarith
  have hm_ge : 3 ≤ r + 2 * (3 - r) := by omega
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity),
    mul_assoc (Nat.choose 3 r : ℝ)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (by positivity) h2Ak r)
    (abs_linearCenteredMoment_le α hh_Icc hm_ge) (abs_nonneg _) (by positivity))
    (Nat.cast_nonneg (Nat.choose 3 r))).trans_eq (by ring)

private lemma integral_linearY_sub_even_pow_le (hW : IsPreBrownianReal W P) (α : ℝ)
    {h : ℝ} (hh : h ∈ Set.Icc 0 1) (k q : ℕ) :
    ∫ ω, (linearY α W h k ω - α ^ 2 / 2 * h) ^ (2 * q) ∂P ≤
      linearCenteredMomentBound α (2 * q) * h ^ q := by
  rw [integral_linearY_sub_pow hW α hh.1 k (2 * q)]
  exact (le_abs_self _).trans (by
    simpa only [show (2 * q + 1) / 2 = q by omega] using
      abs_linearCenteredMoment_le_ceil α hh (2 * q))

private lemma integral_abs_linearY_sub_cube_le (hW : IsPreBrownianReal W P) (α : ℝ)
    {h : ℝ} (hh : h ∈ Set.Ioc 0 1) (k : ℕ) :
    ∫ ω, |linearY α W h k ω - α ^ 2 / 2 * h| ^ 3 ∂P ≤
      ((linearCenteredMomentBound α 2 + linearCenteredMomentBound α 4) / 2) *
        h ^ (3 / 2 : ℝ) := by
  let s : ℝ := h ^ (1 / 4 : ℝ)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hh.1 _
  have hs_sq : s ^ 2 = h ^ (1 / 2 : ℝ) := by
    dsimp only [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul hh.1.le]; norm_num
  have hsinv_sq : (s⁻¹) ^ 2 = h ^ (-(1 / 2 : ℝ)) := by
    rw [inv_pow, hs_sq, ← Real.rpow_neg hh.1.le]
  let Z : Ω → ℝ := fun ω ↦ linearY α W h k ω - α ^ 2 / 2 * h
  have hpw : ∀ ω, |Z ω| ^ 3 ≤ (1 / 2 : ℝ) * s ^ 2 * (Z ω) ^ 2 +
      (1 / 2 : ℝ) * (s⁻¹) ^ 2 * (Z ω) ^ 4 := fun ω ↦ by
    have h1 : (s * |Z ω|) ^ 2 = s ^ 2 * (Z ω) ^ 2 := by rw [mul_pow, sq_abs]
    have h2 : (s⁻¹ * (Z ω) ^ 2) ^ 2 = (s⁻¹) ^ 2 * (Z ω) ^ 4 := by ring
    have h3 : (s * |Z ω|) * (s⁻¹ * (Z ω) ^ 2) = |Z ω| ^ 3 := by
      rw [show (s * |Z ω|) * (s⁻¹ * (Z ω) ^ 2) = (s * s⁻¹) * (|Z ω| * |Z ω| ^ 2) by
        rw [sq_abs]; ring, mul_inv_cancel₀ hs_pos.ne', one_mul]; ring
    nlinarith [sq_nonneg (s * |Z ω| - s⁻¹ * (Z ω) ^ 2)]
  have hint_lhs : Integrable (fun ω ↦ |Z ω| ^ 3) P := by
    simpa only [Real.norm_eq_abs, abs_pow] using (integrable_linearY_sub_pow hW α hh.1.le k 3).norm
  have hint1 : Integrable (fun ω ↦ (1 / 2 : ℝ) * s ^ 2 * (Z ω) ^ 2) P :=
    (integrable_linearY_sub_pow hW α hh.1.le k 2).const_mul _
  have hint2 : Integrable (fun ω ↦ (1 / 2 : ℝ) * (s⁻¹) ^ 2 * (Z ω) ^ 4) P :=
    (integrable_linearY_sub_pow hW α hh.1.le k 4).const_mul _
  have hh_Icc : h ∈ Set.Icc 0 1 := ⟨hh.1.le, hh.2⟩
  have hm2 := integral_linearY_sub_even_pow_le hW α hh_Icc k 1
  have hm4 := integral_linearY_sub_even_pow_le hW α hh_Icc k 2
  have hp1 : h ^ (1 / 2 : ℝ) * h ^ 1 = h ^ (3 / 2 : ℝ) := by
    rw [pow_one, ← Real.rpow_add_one hh.1.ne']; norm_num
  have hp2 : h ^ (-(1 / 2 : ℝ)) * h ^ 2 = h ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast h 2, ← Real.rpow_add hh.1]; norm_num
  refine (integral_mono hint_lhs (hint1.add hint2) hpw).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul, hs_sq, hsinv_sq]
  have ht1 := mul_le_mul_of_nonneg_left hm2
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (Real.rpow_nonneg hh.1.le (1 / 2 : ℝ)))
  have ht2 := mul_le_mul_of_nonneg_left hm4
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (Real.rpow_nonneg hh.1.le (-(1 / 2 : ℝ))))
  have heq : (1 / 2 : ℝ) * h ^ (1 / 2 : ℝ) * (linearCenteredMomentBound α 2 * h ^ 1) +
      (1 / 2 : ℝ) * h ^ (-(1 / 2 : ℝ)) * (linearCenteredMomentBound α 4 * h ^ 2) =
      ((linearCenteredMomentBound α 2 + linearCenteredMomentBound α 4) / 2) * h ^ (3 / 2 : ℝ) := by
    calc _ = (1 / 2 : ℝ) * linearCenteredMomentBound α 2 * (h ^ (1 / 2 : ℝ) * h ^ 1) +
            (1 / 2 : ℝ) * linearCenteredMomentBound α 4 * (h ^ (-(1 / 2 : ℝ)) * h ^ 2) := by ring
      _ = _ := by rw [hp1, hp2]; ring
  dsimp only [Z] at ht1 ht2 ⊢; linarith

private lemma integral_linearN_even_pow_le (hW : IsPreBrownianReal W P) {a : ℝ → ℝ}
    {h₀ γ_low : ℝ} (ha : SatisfiesDriftLowerBound a h₀ γ_low) (α : ℝ) (q : ℕ) :
    ∃ C ≥ 0, ∀ h ∈ Set.Ioo 0 (min h₀ 1), ∀ k : ℕ,
      ∫ ω, (linearN a α W h k ω) ^ (2 * q) ∂P ≤
        C * (1 + driftIncrement a h k) ^ (2 * q) * h ^ q := by
  rw [satisfiesDriftLowerBound_iff] at ha; obtain ⟨_, _, hγ, hinc⟩ := ha
  have hγ1_pos : 0 < 1 + γ_low := by linarith
  let C : ℝ := ∑ r ∈ Finset.range (2 * q + 1), (Nat.choose (2 * q) r : ℝ) * (2 : ℝ) ^ r *
    linearCenteredMomentBound α (r + 2 * (2 * q - r)) / (1 + γ_low) ^ (2 * q - r)
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun r _ ↦
    div_nonneg (mul_nonneg (by positivity) (linearCenteredMomentBound_nonneg α _)) (by positivity)
  refine ⟨C, hC_nn, fun h hh k ↦ ?_⟩
  have hh_Icc : h ∈ Set.Icc 0 1 := ⟨hh.1.le, (lt_min_iff.mp hh.2).2.le⟩
  have hh_h₀ : h ∈ Set.Ioo 0 h₀ := ⟨hh.1, (lt_min_iff.mp hh.2).1⟩
  let A := 1 + driftIncrement a h k
  have hA_ge : 1 + γ_low ≤ A := by dsimp only [A]; linarith [hinc h hh_h₀ k]
  have hA_pos : 0 < A := hγ1_pos.trans_le hA_ge
  rw [integral_linearN_pow hW a α hh.1.le k (2 * q)]; dsimp only [C]
  rw [Finset.sum_mul, Finset.sum_mul]
  refine (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun r hr ↦ ?_))
  have hr_le : r ≤ 2 * q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  let m := r + 2 * (2 * q - r)
  have hh_pow : h ^ ((m + 1) / 2) ≤ h ^ q := by
    rw [show (m + 1) / 2 = q + ((m + 1) / 2 - q) by omega, pow_add]
    exact mul_le_of_le_one_right (pow_nonneg hh.1.le q) (pow_le_one₀ hh.1.le hh_Icc.2)
  have hbm := (abs_linearCenteredMoment_le_ceil α hh_Icc m).trans
    (mul_le_mul_of_nonneg_left hh_pow (linearCenteredMomentBound_nonneg α m))
  have hAr : A ^ r ≤ A ^ (2 * q) / (1 + γ_low) ^ (2 * q - r) := by
    rw [le_div_iff₀ (pow_pos hγ1_pos _)]
    calc A ^ r * (1 + γ_low) ^ (2 * q - r) ≤ A ^ r * A ^ (2 * q - r) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hγ1_pos.le hA_ge _) (pow_nonneg hA_pos.le r)
      _ = A ^ (2 * q) := by rw [← pow_add, show r + (2 * q - r) = 2 * q by omega]
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity),
    mul_pow 2 A r, ← mul_assoc, mul_assoc (_ * (2 : ℝ) ^ r)]
  have hprod := mul_le_mul hAr hbm (abs_nonneg _) (div_nonneg (pow_nonneg hA_pos.le _)
    (pow_nonneg hγ1_pos.le _))
  exact (mul_le_mul_of_nonneg_left hprod (by positivity :
    0 ≤ (Nat.choose (2 * q) r : ℝ) * (2 : ℝ) ^ r)).trans_eq (by dsimp only [A, m]; ring)

/-- Uniform bound $\mathbb{E}[|N_k|^3] \le C (1 + \Delta A_k)^3 h^{3/2}$ under
`SatisfiesDriftLowerBound a h₀ γ_low`. -/
theorem integral_abs_linearN_cube_le (hW : IsPreBrownianReal W P) {a : ℝ → ℝ} {h₀ γ_low : ℝ}
    (ha : SatisfiesDriftLowerBound a h₀ γ_low) (α : ℝ) :
    ∃ C ≥ 0, ∀ h ∈ Set.Ioo 0 (min h₀ 1), ∀ k : ℕ,
      ∫ ω, |linearN a α W h k ω| ^ 3 ∂P ≤
        C * (1 + driftIncrement a h k) ^ 3 * h ^ (3 / 2 : ℝ) := by
  rw [satisfiesDriftLowerBound_iff] at ha; obtain ⟨_, _, hγ, hinc⟩ := ha
  have hγ1_pos : 0 < 1 + γ_low := by linarith
  let K₃ := (linearCenteredMomentBound α 2 + linearCenteredMomentBound α 4) / 2
  let K₆ := linearCenteredMomentBound α 6
  let C : ℝ := 32 * K₃ + 4 * K₆ / (1 + γ_low) ^ 3
  have hK₃_nn : 0 ≤ K₃ := by
    dsimp only [K₃]
    have := linearCenteredMomentBound_nonneg α 2; have := linearCenteredMomentBound_nonneg α 4
    positivity
  have hK₆_nn : 0 ≤ K₆ := linearCenteredMomentBound_nonneg α 6
  refine ⟨C, by positivity, fun h hh k ↦ ?_⟩
  have hh_Ioc : h ∈ Set.Ioc 0 1 := ⟨hh.1, (lt_min_iff.mp hh.2).2.le⟩
  have hh_Icc : h ∈ Set.Icc 0 1 := ⟨hh.1.le, hh_Ioc.2⟩
  have hh_h₀ : h ∈ Set.Ioo 0 h₀ := ⟨hh.1, (lt_min_iff.mp hh.2).1⟩
  let A := 1 + driftIncrement a h k
  have hA_ge : 1 + γ_low ≤ A := by dsimp only [A]; linarith [hinc h hh_h₀ k]
  have hA_pos : 0 < A := hγ1_pos.trans_le hA_ge
  let Z : Ω → ℝ := fun ω ↦ linearY α W h k ω - α ^ 2 / 2 * h
  have hpw : ∀ ω, |linearN a α W h k ω| ^ 3 ≤ 32 * A ^ 3 * |Z ω| ^ 3 + 4 * (Z ω) ^ 6 := fun ω ↦ by
    have htri : |linearN a α W h k ω| ≤ 2 * A * |Z ω| + (Z ω) ^ 2 := by
      rw [linearN_apply]; exact (abs_add_le _ _).trans_eq (by
        rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num, abs_of_pos hA_pos, abs_pow, sq_abs])
    set u := 2 * A * |Z ω|; set v := (Z ω) ^ 2
    have hcube : (u + v) ^ 3 ≤ 4 * (u ^ 3 + v ^ 3) := by
      have : 0 ≤ u := by positivity
      have : 0 ≤ v := by positivity
      nlinarith [sq_nonneg (u - v)]
    exact (pow_le_pow_left₀ (abs_nonneg _) htri 3).trans (hcube.trans_eq (by dsimp [u, v]; ring))
  have hint_lhs : Integrable (fun ω ↦ |linearN a α W h k ω| ^ 3) P := by
    simpa only [Real.norm_eq_abs, abs_pow] using (integrable_linearN_pow hW a α hh.1.le k 3).norm
  have hint1 : Integrable (fun ω ↦ 32 * A ^ 3 * |Z ω| ^ 3) P := by
    have hi : Integrable (fun ω ↦ |Z ω| ^ 3) P := by
      simpa only [Real.norm_eq_abs, abs_pow] using
        (integrable_linearY_sub_pow hW α hh.1.le k 3).norm
    exact hi.const_mul _
  have hint2 : Integrable (fun ω ↦ 4 * (Z ω) ^ 6) P :=
    (integrable_linearY_sub_pow hW α hh.1.le k 6).const_mul 4
  have hm3 := integral_abs_linearY_sub_cube_le hW α hh_Ioc k
  have hm6 : ∫ ω, (Z ω) ^ 6 ∂P ≤ K₆ * h ^ (3 / 2 : ℝ) := by
    have hh3 : h ^ 3 ≤ h ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast h 3]
      exact Real.rpow_le_rpow_of_exponent_ge hh.1 hh_Ioc.2 (by norm_num)
    exact (integral_linearY_sub_even_pow_le hW α hh_Icc k 3).trans
      (mul_le_mul_of_nonneg_left hh3 hK₆_nn)
  have hA_ratio : 1 ≤ A ^ 3 / (1 + γ_low) ^ 3 :=
    (one_le_div (pow_pos hγ1_pos 3)).mpr (pow_le_pow_left₀ hγ1_pos.le hA_ge 3)
  refine (integral_mono hint_lhs (hint1.add hint2) hpw).trans ?_
  simp only [Pi.add_apply]; rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul]
  have h2 : 4 * K₆ ≤ (4 * K₆ / (1 + γ_low) ^ 3) * A ^ 3 := by
    have h1 := mul_le_mul_of_nonneg_left hA_ratio (by positivity : 0 ≤ 4 * K₆)
    linarith [show 4 * K₆ * (A ^ 3 / (1 + γ_low) ^ 3) = (4 * K₆ / (1 + γ_low) ^ 3) * A ^ 3 by ring]
  have hscale : 4 * (K₆ * h ^ (3 / 2 : ℝ)) ≤
      (4 * K₆ / (1 + γ_low) ^ 3) * A ^ 3 * h ^ (3 / 2 : ℝ) := by
    have := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hh.1.le (3 / 2 : ℝ))
    linarith
  have hm3' : 32 * A ^ 3 * ∫ ω, |Z ω| ^ 3 ∂P ≤ 32 * K₃ * A ^ 3 * h ^ (3 / 2 : ℝ) :=
    (mul_le_mul_of_nonneg_left hm3 (by positivity : 0 ≤ 32 * A ^ 3)).trans_eq (by dsimp [K₃]; ring)
  have hm6' : 4 * ∫ ω, (Z ω) ^ 6 ∂P ≤ 4 * (K₆ * h ^ (3 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_left hm6 (by norm_num)
  have htot : 32 * K₃ * A ^ 3 * h ^ (3 / 2 : ℝ) +
      (4 * K₆ / (1 + γ_low) ^ 3) * A ^ 3 * h ^ (3 / 2 : ℝ) = C * A ^ 3 * h ^ (3 / 2 : ℝ) := by
    dsimp only [C]; ring
  dsimp only [A] at hm3' hscale htot; linarith

/-- Uniform fourth-moment bound $\mathbb{E}[N_k^4] \le C (1 + \Delta A_k)^4 h^2$ under
`SatisfiesDriftLowerBound a h₀ γ_low`. -/
theorem integral_linearN_pow_four_le (hW : IsPreBrownianReal W P) {a : ℝ → ℝ} {h₀ γ_low : ℝ}
    (ha : SatisfiesDriftLowerBound a h₀ γ_low) (α : ℝ) :
    ∃ C ≥ 0, ∀ h ∈ Set.Ioo 0 (min h₀ 1), ∀ k : ℕ,
      ∫ ω, (linearN a α W h k ω) ^ 4 ∂P ≤ C * (1 + driftIncrement a h k) ^ 4 * h ^ 2 :=
  integral_linearN_even_pow_le hW ha α 2

/-- Uniform sixth-moment bound $\mathbb{E}[N_k^6] \le C (1 + \Delta A_k)^6 h^3$ under
`SatisfiesDriftLowerBound a h₀ γ_low`. -/
theorem integral_linearN_pow_six_le (hW : IsPreBrownianReal W P) {a : ℝ → ℝ} {h₀ γ_low : ℝ}
    (ha : SatisfiesDriftLowerBound a h₀ γ_low) (α : ℝ) :
    ∃ C ≥ 0, ∀ h ∈ Set.Ioo 0 (min h₀ 1), ∀ k : ℕ,
      ∫ ω, (linearN a α W h k ω) ^ 6 ∂P ≤ C * (1 + driftIncrement a h k) ^ 6 * h ^ 3 :=
  integral_linearN_even_pow_le hW ha α 3

end LinearMoments

/-! ### 3. Step Cutoff Positivity and Taylor Remainder Expectation Bounds -/

section CutoffAndRemainderBounds

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- Step-size threshold $h_* = \frac{2(1 - 1 / \sqrt{m})(1 + \gamma_{\mathrm{low}}) - 1}{\alpha^2}$
ensuring deterministic positivity of $N_k + \frac{m - 1}{m}(1 + \Delta A_k)^2$. -/
def linearStepThreshold (γ_low m α : ℝ) : ℝ :=
  (2 * (1 - 1 / Real.sqrt m) * (1 + γ_low) - 1) / α ^ 2

theorem linearStepThreshold_def (γ_low m α : ℝ) :
    linearStepThreshold γ_low m α = (2 * (1 - 1 / Real.sqrt m) * (1 + γ_low) - 1) / α ^ 2 := rfl

/-- For any $\gamma_{\mathrm{low}} > -1/2$, there exists $m > 1$ such that
$2(1 - 1 / \sqrt{m})(1 + \gamma_{\mathrm{low}}) - 1 > 0$, hence `linearStepThreshold γ_low m α > 0`
whenever $\alpha \ne 0$. -/
theorem exists_m_gt_one_linearStepThreshold {γ_low : ℝ} (hγ : -(1 / 2 : ℝ) < γ_low) :
    ∃ m > 1, 0 < 2 * (1 - 1 / Real.sqrt m) * (1 + γ_low) - 1 ∧
      ∀ α ≠ 0, 0 < linearStepThreshold γ_low m α := by
  have hd : 0 < 2 * γ_low + 1 := by linarith
  have hn6 : 0 < 6 * (1 + γ_low) - 2 := by linarith
  let B : ℝ := (6 * (1 + γ_low) - 2) / (2 * γ_low + 1)
  have hB_gt2 : 2 < B := by dsimp only [B]; rw [lt_div_iff₀ hd]; linarith
  have hB_pos : 0 < B := by linarith
  have hprod : (2 * (1 - 1 / B) * (1 + γ_low) - 1) * B * (2 * γ_low + 1) =
      2 * (2 * γ_low + 1) ^ 2 := by dsimp only [B]; field_simp [hn6.ne', hd.ne']; ring
  have hnum : 0 < 2 * (1 - 1 / B) * (1 + γ_low) - 1 :=
    pos_of_mul_pos_left (pos_of_mul_pos_left (by rw [hprod]; positivity) hd.le) hB_pos.le
  refine ⟨B ^ 2, by nlinarith, ?_, fun α hα ↦ ?_⟩
  · rwa [Real.sqrt_sq hB_pos.le]
  · rw [linearStepThreshold_def, Real.sqrt_sq hB_pos.le]; exact div_pos hnum (sq_pos_of_ne_zero hα)

/-- Deterministic cutoff positivity $N_k(\omega) > -\frac{m - 1}{m}(1 + \Delta A_k)^2$ when
$h \in (0, h_0)$ and $\alpha^2 h < 2(1 - 1 / \sqrt{m})(1 + \gamma_{\mathrm{low}}) - 1$. -/
theorem linearN_gt_neg_cutoff {a : ℝ → ℝ} {h₀ γ_low : ℝ} (ha : SatisfiesDriftLowerBound a h₀ γ_low)
    {m : ℝ} (hm : 1 < m) (α : ℝ) {h : ℝ} (hh₀ : h ∈ Set.Ioo 0 h₀)
    (hh_step : α ^ 2 * h < 2 * (1 - 1 / Real.sqrt m) * (1 + γ_low) - 1) (k : ℕ) (ω : Ω) :
    -(m - 1) / m * (1 + driftIncrement a h k) ^ 2 < linearN a α W h k ω := by
  rw [satisfiesDriftLowerBound_iff] at ha; obtain ⟨_, _, hγ, hinc⟩ := ha
  let s := Real.sqrt m; have hm_pos : 0 < m := by linarith
  have hs_gt1 : 1 < s := by dsimp only [s]; rwa [Real.lt_sqrt zero_le_one, one_pow]
  have hs_pos : 0 < s := by linarith
  have hs_sq : s ^ 2 = m := Real.sq_sqrt hm_pos.le
  let A := 1 + driftIncrement a h k
  have hA_ge : 1 + γ_low ≤ A := by dsimp only [A]; linarith [hinc h hh₀ k]
  have hA_pos : 0 < A := by linarith
  let Z := linearY α W h k ω - α ^ 2 / 2 * h
  have hid : linearN a α W h k ω + (m - 1) / m * A ^ 2 =
      ((s - 1) / s * A + Z) ^ 2 + A / s * (2 * (1 - 1 / s) * A + 2 * Z) := by
    dsimp only [A, Z]; rw [linearN_apply, ← hs_sq]; field_simp [hs_pos.ne']; ring
  have h1s_pos : 0 < 1 - 1 / s := by rw [sub_pos, div_lt_one hs_pos]; exact hs_gt1
  have h2Z : -1 - α ^ 2 * h ≤ 2 * Z := by dsimp only [Z]; linarith [linearY_ge_neg_half α W h k ω]
  have h2A : 2 * (1 - 1 / s) * (1 + γ_low) ≤ 2 * (1 - 1 / s) * A :=
    mul_le_mul_of_nonneg_left hA_ge (by positivity)
  have hinner_pos : 0 < 2 * (1 - 1 / s) * A + 2 * Z := by dsimp only [s] at h2A ⊢; linarith
  have hsum_pos : 0 < linearN a α W h k ω + (m - 1) / m * A ^ 2 := by
    rw [hid]; linarith [sq_nonneg ((s - 1) / s * A + Z), mul_pos (div_pos hA_pos hs_pos) hinner_pos]
  dsimp only [A] at hsum_pos; rw [neg_div]; linarith

/-- Under `linearN_gt_neg_cutoff`, $(1 + \Delta A_k)^2 + N_k(\omega) > 0$ and `linearMilsteinGrid`
never vanishes when $x_0 \ne 0$. -/
theorem linearStepFactor_sq_pos_and_grid_ne_zero {a : ℝ → ℝ} {h₀ γ_low : ℝ}
    (ha : SatisfiesDriftLowerBound a h₀ γ_low) {m : ℝ} (hm : 1 < m) (α : ℝ) {x₀ : ℝ}
    (hx₀ : x₀ ≠ 0) {h : ℝ} (hh₀ : h ∈ Set.Ioo 0 h₀)
    (hh_step : α ^ 2 * h < 2 * (1 - 1 / Real.sqrt m) * (1 + γ_low) - 1) (n k : ℕ) (ω : Ω) :
    0 < (1 + driftIncrement a h k) ^ 2 + linearN a α W h k ω ∧
      linearMilsteinGrid a α x₀ W h n ω ≠ 0 := by
  have hm_pos : 0 < m := by linarith
  have hsq_all : ∀ j, 0 < (1 + driftIncrement a h j) ^ 2 + linearN a α W h j ω := fun j ↦ by
    have hAj : 0 < 1 + driftIncrement a h j := by
      rw [satisfiesDriftLowerBound_iff] at ha; linarith [ha.2.2.1, ha.2.2.2 h hh₀ j]
    have hcut := linearN_gt_neg_cutoff (W := W) ha hm α hh₀ hh_step j ω
    rw [neg_div] at hcut
    have hid : (1 + driftIncrement a h j) ^ 2 - (m - 1) / m * (1 + driftIncrement a h j) ^ 2 =
        (1 + driftIncrement a h j) ^ 2 / m := by field_simp [hm_pos.ne']; ring
    linarith [div_pos (sq_pos_of_pos hAj) hm_pos]
  refine ⟨hsq_all k, ?_⟩
  rw [linearMilsteinGrid_eq_prod]
  refine mul_ne_zero hx₀ (Finset.prod_ne_zero_iff.mpr fun j _ hj0 ↦ ?_)
  have hsq := linearStepFactor_sq a α W h j ω
  rw [hj0, zero_pow two_ne_zero] at hsq; exact (hsq_all j).ne hsq

/-- Almost-sure cutoff bound $N_k > -\frac{m - 1}{m}(1 + \Delta A_k)^2$ for $\alpha \ne 0$ and
$h \in (0, \min(h_0, h_*))$. -/
theorem ae_linearN_gt_neg_cutoff {a : ℝ → ℝ} {h₀ γ_low : ℝ}
    (ha : SatisfiesDriftLowerBound a h₀ γ_low) {m : ℝ} (hm : 1 < m) {α : ℝ} (hα : α ≠ 0)
    {h : ℝ} (hh : h ∈ Set.Ioo 0 (min h₀ (linearStepThreshold γ_low m α))) :
    ∀ᵐ ω ∂P, ∀ k : ℕ, -(m - 1) / m * (1 + driftIncrement a h k) ^ 2 < linearN a α W h k ω := by
  have hh₀ : h ∈ Set.Ioo 0 h₀ := ⟨hh.1, (lt_min_iff.mp hh.2).1⟩
  have hh_lt : h < linearStepThreshold γ_low m α := (lt_min_iff.mp hh.2).2
  rw [linearStepThreshold_def, lt_div_iff₀ (sq_pos_of_ne_zero hα)] at hh_lt
  exact Eventually.of_forall fun ω k ↦ linearN_gt_neg_cutoff ha hm α hh₀ (by linarith) k ω

private lemma measurable_xiRemainder (m ρ : ℝ) : Measurable (xiRemainder m ρ) := by
  rw [funext (xiRemainder_apply m ρ)]
  exact Measurable.ite measurableSet_Ici (by fun_prop) (by fun_prop)

private lemma measurable_psiRemainder (m p A : ℝ) : Measurable (psiRemainder m p A) := by
  rw [funext (psiRemainder_apply m p A)]
  exact Measurable.ite measurableSet_Ici (by fun_prop) (by fun_prop)

private lemma aemeasurable_linearN (hW : IsPreBrownianReal W P) (a : ℝ → ℝ) (α : ℝ) {h : ℝ}
    (hh : 0 ≤ h) (k : ℕ) : AEMeasurable (linearN a α W h k) P := by
  have heq : linearN a α W h k = (fun x ↦ 2 * (1 + driftIncrement a h k) *
      (α * x + α ^ 2 / 2 * x ^ 2 - α ^ 2 / 2 * h) +
      (α * x + α ^ 2 / 2 * x ^ 2 - α ^ 2 / 2 * h) ^ 2) ∘ brownianIncrement W h k := rfl
  rw [heq]; exact (by fun_prop : Measurable _).comp_aemeasurable
    (hasLaw_brownianIncrement hW hh k).aemeasurable

private lemma integrable_and_abs_integral_le_of_n_bounds (hW : IsPreBrownianReal W P) (a : ℝ → ℝ)
    (α : ℝ) {h : ℝ} (hh : h ∈ Set.Ioo 0 1) (k : ℕ) {R : ℝ → ℝ} (hR_meas : Measurable R)
    (a₃ a₄ : ℝ) (hR_bdd : ∀ x, |R x| ≤ a₃ * |x| ^ 3 + a₄ * x ^ 4) :
    Integrable (fun ω ↦ R (linearN a α W h k ω)) P ∧
      |∫ ω, R (linearN a α W h k ω) ∂P| ≤
        a₃ * (∫ ω, |linearN a α W h k ω| ^ 3 ∂P) + a₄ * ∫ ω, (linearN a α W h k ω) ^ 4 ∂P := by
  have hi3 : Integrable (fun ω ↦ |linearN a α W h k ω| ^ 3) P := by
    simpa only [Real.norm_eq_abs, abs_pow] using
      (integrable_linearN_pow hW a α hh.1.le k 3).norm
  have hint3 := hi3.const_mul a₃
  have hint4 := (integrable_linearN_pow hW a α hh.1.le k 4).const_mul a₄
  have hintR : Integrable (fun ω ↦ R (linearN a α W h k ω)) P :=
    (hint3.add hint4).mono' (hR_meas.aestronglyMeasurable.comp_aemeasurable
      (aemeasurable_linearN hW a α hh.1.le k))
      (ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs]; exact hR_bdd _)
  refine ⟨hintR, ?_⟩
  have hnorm : |∫ ω, R (linearN a α W h k ω) ∂P| ≤ ∫ ω, |R (linearN a α W h k ω)| ∂P := by
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun ω ↦ R (linearN a α W h k ω)) (μ := P)
  refine hnorm.trans ((integral_mono hintR.norm (hint3.add hint4) fun _ ↦ hR_bdd _).trans_eq ?_)
  simp only [Pi.add_apply]; rw [integral_add hint3 hint4, integral_const_mul, integral_const_mul]

/-- Uniform expectation bound $|\mathbb{E}[\xi_{(1+\Delta A_k)^2}(N_k)]| \le
\frac{C h^{3/2}}{(1 + \Delta A_k)^3}$ (with $\mathbb{E}[\xi_{(1+\Delta A_k)^2}(N_k)] \le 0$ and
integrability). -/
theorem abs_integral_xiRemainder_linearN_le (hW : IsPreBrownianReal W P) {a : ℝ → ℝ}
    {h₀ γ_low : ℝ} (ha : SatisfiesDriftLowerBound a h₀ γ_low) {m : ℝ} (hm : 1 < m) (α : ℝ) :
    ∃ C ≥ 0, ∀ h ∈ Set.Ioo 0 (min h₀ 1), ∀ k : ℕ,
      |∫ ω, xiRemainder m ((1 + driftIncrement a h k) ^ 2) (linearN a α W h k ω) ∂P| ≤
        C * h ^ (3 / 2 : ℝ) / (1 + driftIncrement a h k) ^ 3 ∧
      ∫ ω, xiRemainder m ((1 + driftIncrement a h k) ^ 2) (linearN a α W h k ω) ∂P ≤ 0 ∧
      Integrable (fun ω ↦ xiRemainder m ((1 + driftIncrement a h k) ^ 2)
        (linearN a α W h k ω)) P := by
  obtain ⟨C₃, hC₃_nn, hb3⟩ := integral_abs_linearN_cube_le hW ha α
  obtain ⟨C₄, hC₄_nn, hb4⟩ := integral_linearN_pow_four_le hW ha α
  rw [satisfiesDriftLowerBound_iff] at ha; obtain ⟨_, _, hγ, hinc⟩ := ha
  have hγ1_pos : 0 < 1 + γ_low := by linarith
  have hm0 : 0 ≤ m := by linarith
  let C : ℝ := m ^ 3 / 3 * C₃ + C₄ / (4 * (1 + γ_low))
  refine ⟨C, by positivity, fun h hh k ↦ ?_⟩
  have hh_01 : h ∈ Set.Ioo 0 1 := ⟨hh.1, (lt_min_iff.mp hh.2).2⟩
  have hh_h₀ : h ∈ Set.Ioo 0 h₀ := ⟨hh.1, (lt_min_iff.mp hh.2).1⟩
  let A := 1 + driftIncrement a h k
  have hA_ge : 1 + γ_low ≤ A := by dsimp only [A]; linarith [hinc h hh_h₀ k]
  have hA_pos : 0 < A := hγ1_pos.trans_le hA_ge
  obtain ⟨hint_xi, habs⟩ := integrable_and_abs_integral_le_of_n_bounds hW a α hh_01 k
    (measurable_xiRemainder m (A ^ 2)) (m ^ 3 / (3 * A ^ 6)) (1 / (4 * A ^ 8))
    (abs_xiRemainder_sq_le hA_pos hm0)
  refine ⟨habs.trans ?_, integral_nonpos fun _ ↦ xiRemainder_nonpos (sq_pos_of_pos hA_pos) hm0 _,
    hint_xi⟩
  have hh2 : h ^ 2 ≤ h ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast h 2]
    exact Real.rpow_le_rpow_of_exponent_ge hh.1 hh_01.2.le (by norm_num)
  have ht1 := mul_le_mul_of_nonneg_left (hb3 h hh k) (by positivity : 0 ≤ m ^ 3 / (3 * A ^ 6))
  have ht2 := mul_le_mul_of_nonneg_left
    ((hb4 h hh k).trans (mul_le_mul_of_nonneg_left hh2 (by positivity)))
    (by positivity : 0 ≤ 1 / (4 * A ^ 8))
  have hA_inv : C₄ / (4 * A ^ 4) ≤ C₄ / (4 * (1 + γ_low)) / A ^ 3 := by
    have hle : (4 * (1 + γ_low)) * A ^ 3 ≤ 4 * A ^ 4 := by
      rw [show 4 * A ^ 4 = (4 * A) * A ^ 3 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hA_pos.le 3)
    rw [div_div]
    exact div_le_div_of_nonneg_left hC₄_nn (by positivity) hle
  have hmid : m ^ 3 / (3 * A ^ 6) * (C₃ * A ^ 3 * h ^ (3 / 2 : ℝ)) +
      1 / (4 * A ^ 8) * (C₄ * A ^ 4 * h ^ (3 / 2 : ℝ)) =
      (m ^ 3 / 3 * C₃ / A ^ 3 + C₄ / (4 * A ^ 4)) * h ^ (3 / 2 : ℝ) := by
    field_simp [hA_pos.ne']
  have hsum : (m ^ 3 / 3 * C₃ / A ^ 3 + C₄ / (4 * A ^ 4)) * h ^ (3 / 2 : ℝ) ≤
      C * h ^ (3 / 2 : ℝ) / A ^ 3 := by
    have hs : m ^ 3 / 3 * C₃ / A ^ 3 + C₄ / (4 * A ^ 4) ≤ C / A ^ 3 := by
      dsimp only [C]; rw [add_div]; linarith
    exact (mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg hh.1.le (3 / 2 : ℝ))).trans_eq (by ring)
  dsimp only [A] at ht1 ht2 hmid hsum; linarith

/-- Uniform second-moment bound $\mathbb{E}[(\xi_{(1+\Delta A_k)^2}(N_k))^2] \le C' h^3$ under
`SatisfiesDriftLowerBound a h₀ γ_low`. -/
theorem integral_xiRemainder_linearN_sq_le (hW : IsPreBrownianReal W P) {a : ℝ → ℝ}
    {h₀ γ_low : ℝ} (ha : SatisfiesDriftLowerBound a h₀ γ_low) {m : ℝ} (hm : 1 < m) (α : ℝ) :
    ∃ C' ≥ 0, ∀ h ∈ Set.Ioo 0 (min h₀ 1), ∀ k : ℕ,
      ∫ ω, (xiRemainder m ((1 + driftIncrement a h k) ^ 2) (linearN a α W h k ω)) ^ 2 ∂P ≤
        C' * h ^ 3 := by
  obtain ⟨C₆, hC₆_nn, hb6⟩ := integral_linearN_pow_six_le hW ha α
  obtain ⟨C₈, hC₈_nn, hb8⟩ := integral_linearN_even_pow_le hW ha α 4
  rw [satisfiesDriftLowerBound_iff] at ha; obtain ⟨_, _, hγ, hinc⟩ := ha
  have hγ1_pos : 0 < 1 + γ_low := by linarith
  have hm0 : 0 ≤ m := by linarith
  let C' : ℝ := 2 * m ^ 6 * C₆ / (9 * (1 + γ_low) ^ 6) + C₈ / (8 * (1 + γ_low) ^ 8)
  refine ⟨C', by positivity, fun h hh k ↦ ?_⟩
  have hh_Icc : h ∈ Set.Icc 0 1 := ⟨hh.1.le, (lt_min_iff.mp hh.2).2.le⟩
  have hh_h₀ : h ∈ Set.Ioo 0 h₀ := ⟨hh.1, (lt_min_iff.mp hh.2).1⟩
  let A := 1 + driftIncrement a h k
  have hA_ge : 1 + γ_low ≤ A := by dsimp only [A]; linarith [hinc h hh_h₀ k]
  have hA_pos : 0 < A := hγ1_pos.trans_le hA_ge
  have hpw : ∀ ω, (xiRemainder m (A ^ 2) (linearN a α W h k ω)) ^ 2 ≤
      2 * m ^ 6 / (9 * A ^ 12) * (linearN a α W h k ω) ^ 6 +
        1 / (8 * A ^ 16) * (linearN a α W h k ω) ^ 8 := fun ω ↦ by
    have habs := abs_xiRemainder_sq_le hA_pos hm0 (linearN a α W h k ω)
    have hsq1 : (xiRemainder m (A ^ 2) (linearN a α W h k ω)) ^ 2 ≤
        (m ^ 3 / (3 * A ^ 6) * |linearN a α W h k ω| ^ 3 +
          1 / (4 * A ^ 8) * (linearN a α W h k ω) ^ 4) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    set u := m ^ 3 / (3 * A ^ 6) * |linearN a α W h k ω| ^ 3
    set v := 1 / (4 * A ^ 8) * (linearN a α W h k ω) ^ 4
    have hu2 : 2 * u ^ 2 = 2 * m ^ 6 / (9 * A ^ 12) * (linearN a α W h k ω) ^ 6 := by
      have hN6 : (|linearN a α W h k ω| ^ 3) ^ 2 = (linearN a α W h k ω) ^ 6 := by
        rw [← pow_mul, mul_comm 3 2, pow_mul, sq_abs, ← pow_mul]
      dsimp only [u]; rw [mul_pow, hN6]; field_simp [hA_pos.ne']; ring
    have hv2 : 2 * v ^ 2 = 1 / (8 * A ^ 16) * (linearN a α W h k ω) ^ 8 := by
      dsimp only [v]; field_simp [hA_pos.ne']; ring
    nlinarith [sq_nonneg (u - v)]
  have hint6 := (integrable_linearN_pow hW a α hh.1.le k 6).const_mul (2 * m ^ 6 / (9 * A ^ 12))
  have hint8 := (integrable_linearN_pow hW a α hh.1.le k 8).const_mul (1 / (8 * A ^ 16))
  have hint_lhs := (hint6.add hint8).mono'
    (((measurable_xiRemainder m (A ^ 2)).pow_const 2).aestronglyMeasurable.comp_aemeasurable
      (aemeasurable_linearN hW a α hh.1.le k))
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpw ω)
  have hb8' : ∫ ω, (linearN a α W h k ω) ^ 8 ∂P ≤ C₈ * A ^ 8 * h ^ 3 := by
    have hh4 : h ^ 4 ≤ h ^ 3 := by
      rw [show (4 : ℕ) = 3 + 1 by omega, pow_add, pow_one]
      exact mul_le_of_le_one_right (pow_nonneg hh.1.le 3) hh_Icc.2
    exact (hb8 h hh k).trans (mul_le_mul_of_nonneg_left hh4 (by positivity))
  refine (integral_mono hint_lhs (hint6.add hint8) hpw).trans ?_
  simp only [Pi.add_apply]; rw [integral_add hint6 hint8, integral_const_mul, integral_const_mul]
  have hmid : 2 * m ^ 6 / (9 * A ^ 12) * (C₆ * A ^ 6 * h ^ 3) +
      1 / (8 * A ^ 16) * (C₈ * A ^ 8 * h ^ 3) =
      (2 * m ^ 6 * C₆ / (9 * A ^ 6) + C₈ / (8 * A ^ 8)) * h ^ 3 := by field_simp [hA_pos.ne']
  have ht1 : 2 * m ^ 6 * C₆ / (9 * A ^ 6) ≤ 2 * m ^ 6 * C₆ / (9 * (1 + γ_low) ^ 6) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hγ1_pos.le hA_ge 6) (by norm_num))
  have ht2 : C₈ / (8 * A ^ 8) ≤ C₈ / (8 * (1 + γ_low) ^ 8) :=
    div_le_div_of_nonneg_left hC₈_nn (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hγ1_pos.le hA_ge 8) (by norm_num))
  have hsum : (2 * m ^ 6 * C₆ / (9 * A ^ 6) + C₈ / (8 * A ^ 8)) * h ^ 3 ≤ C' * h ^ 3 :=
    mul_le_mul_of_nonneg_right (by dsimp only [C']; linarith) (pow_nonneg hh.1.le 3)
  have hi6 := mul_le_mul_of_nonneg_left (hb6 h hh k) (by positivity : 0 ≤ 2 * m ^ 6 / (9 * A ^ 12))
  have hi8 := mul_le_mul_of_nonneg_left hb8' (by positivity : 0 ≤ 1 / (8 * A ^ 16))
  dsimp only [A] at hi6 hi8 hmid hsum; linarith

/-- Uniform fractional-power remainder expectation bound
$|\mathbb{E}[\Psi_\rho(N_k)]| \le \frac{C h^{3/2}}{(1 + \Delta A_k)^{3 - p}}$ for $p \in (0, 1)$. -/
theorem abs_integral_psiRemainder_linearN_le (hW : IsPreBrownianReal W P) {a : ℝ → ℝ}
    {h₀ γ_low : ℝ} (ha : SatisfiesDriftLowerBound a h₀ γ_low) {m p : ℝ} (hm : 1 < m)
    (hp : p ∈ Set.Ioo 0 1) (α : ℝ) :
    ∃ C ≥ 0, ∀ h ∈ Set.Ioo 0 (min h₀ 1), ∀ k : ℕ,
      |∫ ω, psiRemainder m p (1 + driftIncrement a h k) (linearN a α W h k ω) ∂P| ≤
        C * h ^ (3 / 2 : ℝ) / (1 + driftIncrement a h k) ^ (3 - p) ∧
      Integrable (fun ω ↦ psiRemainder m p (1 + driftIncrement a h k) (linearN a α W h k ω)) P := by
  obtain ⟨C₃, hC₃_nn, hb3⟩ := integral_abs_linearN_cube_le hW ha α
  obtain ⟨C₄, hC₄_nn, hb4⟩ := integral_linearN_pow_four_le hW ha α
  rw [satisfiesDriftLowerBound_iff] at ha; obtain ⟨_, _, hγ, hinc⟩ := ha
  have hγ1_pos : 0 < 1 + γ_low := by linarith
  let K₃ := |Ring.choose (p / 2) 3| * m ^ (3 - p / 2); let K₄ := |Ring.choose (p / 2) 4|
  let C : ℝ := K₃ * C₃ + K₄ * C₄ / (1 + γ_low)
  have hK₃_nn : 0 ≤ K₃ := by dsimp only [K₃]; positivity
  have hK₄_nn : 0 ≤ K₄ := abs_nonneg _
  refine ⟨C, by positivity, fun h hh k ↦ ?_⟩
  have hh_01 : h ∈ Set.Ioo 0 1 := ⟨hh.1, (lt_min_iff.mp hh.2).2⟩
  have hh_h₀ : h ∈ Set.Ioo 0 h₀ := ⟨hh.1, (lt_min_iff.mp hh.2).1⟩
  let A := 1 + driftIncrement a h k
  have hA_ge : 1 + γ_low ≤ A := by dsimp only [A]; linarith [hinc h hh_h₀ k]
  have hA_pos : 0 < A := hγ1_pos.trans_le hA_ge
  obtain ⟨hint_psi, habs⟩ := integrable_and_abs_integral_le_of_n_bounds hW a α hh_01 k
    (measurable_psiRemainder m p A) (K₃ / A ^ (6 - p)) (K₄ / A ^ (8 - p))
    (fun x ↦ (abs_psiRemainder_le hA_pos hp.1 hp.2 hm x).trans_eq (by dsimp only [K₃, K₄]; ring))
  refine ⟨habs.trans ?_, hint_psi⟩
  have hh2 : h ^ 2 ≤ h ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast h 2]
    exact Real.rpow_le_rpow_of_exponent_ge hh.1 hh_01.2.le (by norm_num)
  have hA6 : A ^ 3 / A ^ (6 - p) = 1 / A ^ (3 - p) := by
    have hsplit : A ^ (6 - p) = A ^ 3 * A ^ (3 - p) := by
      rw [← Real.rpow_natCast A 3, ← Real.rpow_add hA_pos]; congr 1; push_cast; ring
    rw [hsplit, ← div_div, div_self (pow_ne_zero 3 hA_pos.ne')]
  have hA8 : A ^ 4 / A ^ (8 - p) ≤ 1 / (1 + γ_low) / A ^ (3 - p) := by
    have hsplit : A ^ (8 - p) = A ^ 4 * (A * A ^ (3 - p)) := by
      have h1 : A * A ^ (3 - p) = A ^ (4 - p) := by
        nth_rw 1 [← Real.rpow_one A]; rw [← Real.rpow_add hA_pos]; congr 1; ring
      rw [h1, ← Real.rpow_natCast A 4, ← Real.rpow_add hA_pos]; congr 1; push_cast; ring
    rw [hsplit, ← div_div, div_self (pow_ne_zero 4 hA_pos.ne'), div_div]
    exact one_div_le_one_div_of_le (mul_pos hγ1_pos (Real.rpow_pos_of_pos hA_pos _))
      (mul_le_mul_of_nonneg_right hA_ge (Real.rpow_nonneg hA_pos.le _))
  have ht1 := mul_le_mul_of_nonneg_left (hb3 h hh k)
    (div_nonneg hK₃_nn (Real.rpow_nonneg hA_pos.le (6 - p)))
  have ht2 := mul_le_mul_of_nonneg_left
    ((hb4 h hh k).trans (mul_le_mul_of_nonneg_left hh2 (by positivity)))
    (div_nonneg hK₄_nn (Real.rpow_nonneg hA_pos.le (8 - p)))
  have hmid : K₃ / A ^ (6 - p) * (C₃ * A ^ 3 * h ^ (3 / 2 : ℝ)) +
      K₄ / A ^ (8 - p) * (C₄ * A ^ 4 * h ^ (3 / 2 : ℝ)) =
      (K₃ * C₃ * (A ^ 3 / A ^ (6 - p)) + K₄ * C₄ * (A ^ 4 / A ^ (8 - p))) *
        h ^ (3 / 2 : ℝ) := by ring
  have hs : K₃ * C₃ * (A ^ 3 / A ^ (6 - p)) + K₄ * C₄ * (A ^ 4 / A ^ (8 - p)) ≤
      C / A ^ (3 - p) := by
    rw [hA6]; dsimp only [C]; rw [add_div]
    have hst := mul_le_mul_of_nonneg_left hA8 (by positivity : 0 ≤ K₄ * C₄)
    linarith [show K₃ * C₃ * (1 / A ^ (3 - p)) = K₃ * C₃ / A ^ (3 - p) by ring,
      show K₄ * C₄ * (1 / (1 + γ_low) / A ^ (3 - p)) = K₄ * C₄ / (1 + γ_low) / A ^ (3 - p) by ring]
  have hsum : (K₃ * C₃ * (A ^ 3 / A ^ (6 - p)) + K₄ * C₄ * (A ^ 4 / A ^ (8 - p))) *
      h ^ (3 / 2 : ℝ) ≤ C * h ^ (3 / 2 : ℝ) / A ^ (3 - p) :=
    (mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg hh.1.le (3 / 2 : ℝ))).trans_eq (by ring)
  dsimp only [A] at ht1 ht2 hmid hsum; linarith

end CutoffAndRemainderBounds
end Papers.arxiv_2608_09756
end
