module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. E. Chorfi, A. Habbal, M. Jahid, L.
   Maniar, A. Ratnani, "Backward problem for a degenerate viscous Hamilton-Jacobi equation:
   stability and numerical identification", arXiv:2603.09509v1, https://arxiv.org/abs/2603.09509v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_09509.InverseIdentification
public import PaperLib.Optimization.FirstOrder.Smoothness
import TauCeti.Analysis.LocallyConvex.WeakSpace
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Landweber and Projected Landweber Convergence

Formalizes the unprojected Landweber iteration `\eqref{44}` (monotonicity, step-size bounds of
Remark `(ii)`, and gradient convergence to zero) and the sharp projected Landweber iteration onto
the admissible closed ball `Metric.closedBall 0 M` (monotonicity, Fej\'er monotonicity, $O(1/n)$
objective convergence rate, weak convergence to a constrained minimizer, and specialization to the
degenerate parabolic input-output operator `inputOutputOp`) from `arXiv:2603.09509`, Section 4.1.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_09509

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology InnerProductSpace

/-! ### Generic misfit functional and unprojected Landweber iteration (`\eqref{44}`) -/

section UnprojectedLandweber

/-- Generic least-squares misfit functional
$J(f) = \frac{1}{2} \|\Psi f - u^\delta_T\|^2$ on a real inner product space. -/
def genMisfit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Ψ : H →L[ℝ] H) (uTδ f : H) : ℝ :=
  (1 / 2 : ℝ) * ‖Ψ f - uTδ‖ ^ 2

/-- Definitional characterization of `genMisfit`. -/
theorem genMisfit_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Ψ : H →L[ℝ] H) (uTδ f : H) :
    genMisfit Ψ uTδ f = (1 / 2 : ℝ) * ‖Ψ f - uTδ‖ ^ 2 := by
  unfold genMisfit; rfl

/-- Simp evaluation of `genMisfit`. -/
@[simp]
theorem genMisfit_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Ψ : H →L[ℝ] H) (uTδ f : H) :
    genMisfit Ψ uTδ f = (1 / 2 : ℝ) * ‖Ψ f - uTδ‖ ^ 2 := by
  unfold genMisfit; rfl

/-- Generic gradient $\Psi^* (\Psi f - u^\delta_T)$ of `genMisfit`. -/
def genMisfitGrad {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Ψ : H →L[ℝ] H) (uTδ f : H) : H :=
  ContinuousLinearMap.adjoint Ψ (Ψ f - uTδ)

/-- Definitional characterization of `genMisfitGrad`. -/
theorem genMisfitGrad_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Ψ : H →L[ℝ] H) (uTδ f : H) :
    genMisfitGrad Ψ uTδ f = ContinuousLinearMap.adjoint Ψ (Ψ f - uTδ) := by
  unfold genMisfitGrad; rfl

/-- Simp evaluation of `genMisfitGrad`. -/
@[simp]
theorem genMisfitGrad_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Ψ : H →L[ℝ] H) (uTδ f : H) :
    genMisfitGrad Ψ uTδ f = ContinuousLinearMap.adjoint Ψ (Ψ f - uTδ) := by
  unfold genMisfitGrad; rfl

/-- Unprojected Landweber iteration `\eqref{44}`:
$f_{n+1} = f_n - \alpha_n J'(f_n)$. -/
def landweberIter {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Ψ : H →L[ℝ] H) (uTδ : H) (α : ℕ → ℝ) (f₀ : H) : ℕ → H
  | 0 => f₀
  | n + 1 =>
    landweberIter Ψ uTδ α f₀ n - α n • genMisfitGrad Ψ uTδ (landweberIter Ψ uTδ α f₀ n)

/-- Base case of `landweberIter`. -/
@[simp]
theorem landweberIter_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Ψ : H →L[ℝ] H) (uTδ : H) (α : ℕ → ℝ) (f₀ : H) :
    landweberIter Ψ uTδ α f₀ 0 = f₀ := by
  unfold landweberIter; rfl

/-- Recursive step of `landweberIter`. -/
@[simp]
theorem landweberIter_succ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Ψ : H →L[ℝ] H) (uTδ : H) (α : ℕ → ℝ) (f₀ : H) (n : ℕ) :
    landweberIter Ψ uTδ α f₀ (n + 1) =
      landweberIter Ψ uTδ α f₀ n - α n • genMisfitGrad Ψ uTδ (landweberIter Ψ uTδ α f₀ n) := by
  conv_lhs => unfold landweberIter

private theorem genMisfit_diff_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Ψ : H →L[ℝ] H) (uTδ x y : H) :
    genMisfit Ψ uTδ y - genMisfit Ψ uTδ x =
      ⟪genMisfitGrad Ψ uTδ x, y - x⟫_ℝ + (1 / 2 : ℝ) * ‖Ψ (y - x)‖ ^ 2 := by
  simp only [genMisfit_apply, genMisfitGrad_apply]
  have hsplit : Ψ y - uTδ = (Ψ x - uTδ) + Ψ (y - x) := by
    rw [map_sub]; abel
  rw [hsplit, norm_add_sq_real, ContinuousLinearMap.adjoint_inner_left]
  ring

private theorem genMisfit_convex_subgrad {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (Ψ : H →L[ℝ] H) (uTδ x y : H) :
    ⟪genMisfitGrad Ψ uTδ x, y - x⟫_ℝ ≤ genMisfit Ψ uTδ y - genMisfit Ψ uTδ x := by
  rw [genMisfit_diff_eq]
  linarith [sq_nonneg ‖Ψ (y - x)‖]

private theorem genMisfit_descent_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Ψ : H →L[ℝ] H} (hΨ : ‖Ψ‖ ≤ 1) (uTδ x y : H) :
    genMisfit Ψ uTδ y - genMisfit Ψ uTδ x ≤
      ⟪genMisfitGrad Ψ uTδ x, y - x⟫_ℝ + (1 / 2 : ℝ) * ‖y - x‖ ^ 2 := by
  rw [genMisfit_diff_eq]
  have hnorm : ‖Ψ (y - x)‖ ≤ ‖y - x‖ := by
    calc ‖Ψ (y - x)‖ ≤ ‖Ψ‖ * ‖y - x‖ := Ψ.le_opNorm _
      _ ≤ 1 * ‖y - x‖ := mul_le_mul_of_nonneg_right hΨ (norm_nonneg _)
      _ = ‖y - x‖ := one_mul _
  have hsq : ‖Ψ (y - x)‖ ^ 2 ≤ ‖y - x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  linarith

/-- One-step descent inequality for the unprojected Landweber iteration when `‖Ψ‖ ≤ 1`. -/
theorem landweber_step_descent {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Ψ : H →L[ℝ] H} (hΨ : ‖Ψ‖ ≤ 1) (uTδ : H) (α : ℕ → ℝ) (f₀ : H)
    (n : ℕ) :
    genMisfit Ψ uTδ (landweberIter Ψ uTδ α f₀ (n + 1)) -
        genMisfit Ψ uTδ (landweberIter Ψ uTδ α f₀ n) ≤
      -(α n * (1 - α n / 2)) * ‖genMisfitGrad Ψ uTδ (landweberIter Ψ uTδ α f₀ n)‖ ^ 2 := by
  let fn := landweberIter Ψ uTδ α f₀ n
  let gn := genMisfitGrad Ψ uTδ fn
  have hdesc := genMisfit_descent_le hΨ uTδ fn (landweberIter Ψ uTδ α f₀ (n + 1))
  have hdiff : landweberIter Ψ uTδ α f₀ (n + 1) - fn = -(α n • gn) := by
    rw [landweberIter_succ]
    change fn - α n • gn - fn = -(α n • gn)
    abel
  rw [hdiff, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hdesc
  linarith

/-- Monotonicity, convergence of values, step-size bound, and gradient vanishing for constant
step-size unprojected Landweber iteration with `0 < αs ≤ 1`. -/
theorem landweber_const_monotone_and_step_sq_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Ψ : H →L[ℝ] H} (hΨ : ‖Ψ‖ ≤ 1) (uTδ : H)
    {αs : ℝ} (hα₀ : 0 < αs) (hα₁ : αs ≤ 1) (f₀ : H) :
    let f := landweberIter Ψ uTδ (fun _ ↦ αs) f₀
    Antitone (fun n ↦ genMisfit Ψ uTδ (f n)) ∧
    (∃ Jlim, Tendsto (fun n ↦ genMisfit Ψ uTδ (f n)) atTop (𝓝 Jlim)) ∧
    (∀ n, ‖f (n + 1) - f n‖ ^ 2 ≤ 2 * (genMisfit Ψ uTδ (f n) - genMisfit Ψ uTδ (f (n + 1)))) ∧
    Tendsto (fun n ↦ ‖genMisfitGrad Ψ uTδ (f n)‖) atTop (𝓝 0) := by
  intro f
  have hc_pos : 0 < αs * (1 - αs / 2) := mul_pos hα₀ (by linarith)
  have hstep : ∀ n : ℕ,
      αs * (1 - αs / 2) * ‖genMisfitGrad Ψ uTδ (f n)‖ ^ 2 ≤
        genMisfit Ψ uTδ (f n) - genMisfit Ψ uTδ (f (n + 1)) := fun n ↦ by
    linarith [landweber_step_descent hΨ uTδ (fun _ ↦ αs) f₀ n]
  have hanti : Antitone (fun n ↦ genMisfit Ψ uTδ (f n)) := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    have hnn : 0 ≤ αs * (1 - αs / 2) * ‖genMisfitGrad Ψ uTδ (f n)‖ ^ 2 := by positivity
    linarith [hstep n]
  have hlim : ∃ Jlim, Tendsto (fun n ↦ genMisfit Ψ uTδ (f n)) atTop (𝓝 Jlim) := by
    have hbdd : BddBelow (Set.range (fun n ↦ genMisfit Ψ uTδ (f n))) :=
      ⟨0, by rintro _ ⟨n, rfl⟩; dsimp only; rw [genMisfit_apply]; positivity⟩
    exact ⟨⨅ n, genMisfit Ψ uTδ (f n), tendsto_atTop_ciInf hanti hbdd⟩
  have hsq_le : ∀ n : ℕ,
      ‖f (n + 1) - f n‖ ^ 2 ≤ 2 * (genMisfit Ψ uTδ (f n) - genMisfit Ψ uTδ (f (n + 1))) := by
    intro n
    have hdiff : f (n + 1) - f n = -(αs • genMisfitGrad Ψ uTδ (f n)) := by
      dsimp only [f]
      rw [landweberIter_succ]
      abel
    rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hcoeff : αs ^ 2 ≤ 2 * (αs * (1 - αs / 2)) := by nlinarith
    calc αs ^ 2 * ‖genMisfitGrad Ψ uTδ (f n)‖ ^ 2
        ≤ (2 * (αs * (1 - αs / 2))) * ‖genMisfitGrad Ψ uTδ (f n)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
      _ = 2 * (αs * (1 - αs / 2) * ‖genMisfitGrad Ψ uTδ (f n)‖ ^ 2) := by ring
      _ ≤ 2 * (genMisfit Ψ uTδ (f n) - genMisfit Ψ uTδ (f (n + 1))) := by gcongr; exact hstep n
  have hgrad : Tendsto (fun n ↦ ‖genMisfitGrad Ψ uTδ (f n)‖) atTop (𝓝 0) := by
    obtain ⟨Jlim, hJlim⟩ := hlim
    have hdiff_lim : Tendsto (fun n ↦ genMisfit Ψ uTδ (f n) - genMisfit Ψ uTδ (f (n + 1)))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, sub_self] using
        hJlim.sub (hJlim.comp (tendsto_add_atTop_nat 1))
    have hsq_lim : Tendsto (fun n ↦ ‖genMisfitGrad Ψ uTδ (f n)‖ ^ 2) atTop (𝓝 0) := by
      have hdiv : Tendsto
          (fun n ↦ (genMisfit Ψ uTδ (f n) - genMisfit Ψ uTδ (f (n + 1))) / (αs * (1 - αs / 2)))
          atTop (𝓝 0) := by
        simpa only [zero_div] using hdiff_lim.div_const (αs * (1 - αs / 2))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv
        (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
      rw [le_div_iff₀ hc_pos]
      linarith [hstep n]
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq_lim
  exact ⟨hanti, hlim, hsq_le, hgrad⟩

/-- Variable-step Landweber convergence under Remark `(ii)` (`Identication_HJ.tex:813-815`). -/
theorem landweber_variable_step_grad_tendsto_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Ψ : H →L[ℝ] H} (hΨ : ‖Ψ‖ ≤ 1) (uTδ : H)
    {α : ℕ → ℝ} {l₀ l₁ : ℝ} (hl₀ : 0 < l₀) (hl₁ : 0 < l₁)
    (hα : ∀ n, l₀ ≤ α n ∧ α n ≤ 2 / (1 + 2 * l₁)) (f₀ : H) :
    let f := landweberIter Ψ uTδ α f₀
    Antitone (fun n ↦ genMisfit Ψ uTδ (f n)) ∧
    Tendsto (fun n ↦ ‖genMisfitGrad Ψ uTδ (f n)‖) atTop (𝓝 0) := by
  intro f
  have hden : 0 < 1 + 2 * l₁ := by linarith
  set c : ℝ := l₀ * (2 * l₁ / (1 + 2 * l₁))
  have hc_pos : 0 < c := by positivity
  have hc_le : ∀ n : ℕ, c ≤ α n * (1 - α n / 2) := fun n ↦ by
    obtain ⟨hn_lo, hn_hi⟩ := hα n
    have h1 : 2 * l₁ / (1 + 2 * l₁) ≤ 1 - α n / 2 := by
      have hdiv : α n / 2 ≤ 1 / (1 + 2 * l₁) := by
        calc α n / 2 ≤ (2 / (1 + 2 * l₁)) / 2 := by gcongr
          _ = 1 / (1 + 2 * l₁) := by ring
      have hEq : 1 - 1 / (1 + 2 * l₁) = 2 * l₁ / (1 + 2 * l₁) := by
        field_simp [hden.ne']
        ring
      linarith
    exact mul_le_mul hn_lo h1 (by positivity) (hl₀.le.trans hn_lo)
  have hstep : ∀ n : ℕ,
      c * ‖genMisfitGrad Ψ uTδ (f n)‖ ^ 2 ≤
        genMisfit Ψ uTδ (f n) - genMisfit Ψ uTδ (f (n + 1)) := fun n ↦ by
    have hd := landweber_step_descent hΨ uTδ α f₀ n
    have hmul : c * ‖genMisfitGrad Ψ uTδ (f n)‖ ^ 2 ≤
        α n * (1 - α n / 2) * ‖genMisfitGrad Ψ uTδ (f n)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (hc_le n) (sq_nonneg _)
    linarith
  have hanti : Antitone (fun n ↦ genMisfit Ψ uTδ (f n)) := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    have hnn : 0 ≤ c * ‖genMisfitGrad Ψ uTδ (f n)‖ ^ 2 := by positivity
    linarith [hstep n]
  have hbdd : BddBelow (Set.range (fun n ↦ genMisfit Ψ uTδ (f n))) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; dsimp only; rw [genMisfit_apply]; positivity⟩
  have hJlim : Tendsto (fun n ↦ genMisfit Ψ uTδ (f n)) atTop
      (𝓝 (⨅ n, genMisfit Ψ uTδ (f n))) :=
    tendsto_atTop_ciInf hanti hbdd
  have hdiff_lim : Tendsto (fun n ↦ genMisfit Ψ uTδ (f n) - genMisfit Ψ uTδ (f (n + 1)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using hJlim.sub (hJlim.comp (tendsto_add_atTop_nat 1))
  have hsq_lim : Tendsto (fun n ↦ ‖genMisfitGrad Ψ uTδ (f n)‖ ^ 2) atTop (𝓝 0) := by
    have hdiv : Tendsto
        (fun n ↦ (genMisfit Ψ uTδ (f n) - genMisfit Ψ uTδ (f (n + 1))) / c) atTop (𝓝 0) := by
      simpa only [zero_div] using hdiff_lim.div_const c
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv
      (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
    rw [le_div_iff₀ hc_pos]
    linarith [hstep n]
  refine ⟨hanti, ?_⟩
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsq_lim

end UnprojectedLandweber

/-! ### Metric projection and projected Landweber convergence (sharp repair of `L820-834`) -/

section ProjectedLandweber

/-- Projected Landweber iteration onto `Metric.closedBall (0 : H) M`. -/
def projLandweberIter {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Ψ : H →L[ℝ] H) (uTδ : H) (M α : ℝ) (f₀ : H) : ℕ → H
  | 0 => f₀
  | n + 1 =>
    TauCeti.projClosedBall 0 M
      (projLandweberIter Ψ uTδ M α f₀ n -
        α • genMisfitGrad Ψ uTδ (projLandweberIter Ψ uTδ M α f₀ n))

/-- Base case of `projLandweberIter`. -/
@[simp]
theorem projLandweberIter_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Ψ : H →L[ℝ] H) (uTδ : H) (M α : ℝ) (f₀ : H) :
    projLandweberIter Ψ uTδ M α f₀ 0 = f₀ := by
  unfold projLandweberIter; rfl

/-- Recursive step of `projLandweberIter`. -/
@[simp]
theorem projLandweberIter_succ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Ψ : H →L[ℝ] H) (uTδ : H) (M α : ℝ) (f₀ : H) (n : ℕ) :
    projLandweberIter Ψ uTδ M α f₀ (n + 1) =
      TauCeti.projClosedBall 0 M
        (projLandweberIter Ψ uTδ M α f₀ n -
          α • genMisfitGrad Ψ uTδ (projLandweberIter Ψ uTδ M α f₀ n)) := by
  conv_lhs => unfold projLandweberIter

/-- All iterates of `projLandweberIter` remain in `Metric.closedBall 0 M`. -/
theorem projLandweber_mem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Ψ : H →L[ℝ] H) (uTδ : H) {M : ℝ} (hM : 0 ≤ M) (α : ℝ)
    {f₀ : H} (hf₀ : f₀ ∈ Metric.closedBall (0 : H) M) (n : ℕ) :
    projLandweberIter Ψ uTδ M α f₀ n ∈ Metric.closedBall (0 : H) M := by
  cases n with
  | zero => exact hf₀
  | succ k => exact TauCeti.mem_closedBall_projClosedBall hM _

/-- Part (i) for projected Landweber iteration: monotonicity, value convergence, step-size
estimate `‖f_{n+1} - f_n‖² ≤ 2 (J(f_n) - J(f_{n+1}))`, and `‖f_{n+1} - f_n‖ → 0`. -/
theorem projLandweber_part_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Ψ : H →L[ℝ] H} (hΨ : ‖Ψ‖ ≤ 1) (uTδ : H)
    {M α : ℝ} (hM : 0 ≤ M) (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {f₀ : H} (hf₀ : f₀ ∈ Metric.closedBall (0 : H) M) :
    let f := projLandweberIter Ψ uTδ M α f₀
    Antitone (fun n ↦ genMisfit Ψ uTδ (f n)) ∧
    (∃ Jlim, Tendsto (fun n ↦ genMisfit Ψ uTδ (f n)) atTop (𝓝 Jlim)) ∧
    (∀ n, ‖f (n + 1) - f n‖ ^ 2 ≤ 2 * (genMisfit Ψ uTδ (f n) - genMisfit Ψ uTδ (f (n + 1)))) ∧
    Tendsto (fun n ↦ ‖f (n + 1) - f n‖) atTop (𝓝 0) := by
  intro f
  have hstep : ∀ n : ℕ,
      ‖f (n + 1) - f n‖ ^ 2 ≤ 2 * (genMisfit Ψ uTδ (f n) - genMisfit Ψ uTδ (f (n + 1))) := by
    intro n
    let gn := genMisfitGrad Ψ uTδ (f n)
    have hvar := TauCeti.inner_sub_projClosedBall_nonpos (0 : H) M (f n - α • gn)
      (projLandweber_mem Ψ uTδ hM α hf₀ n)
    have hfn1 : TauCeti.projClosedBall 0 M (f n - α • gn) = f (n + 1) := rfl
    rw [hfn1] at hvar
    have hsplit : (f n - α • gn) - f (n + 1) = (f n - f (n + 1)) - α • gn := by abel
    rw [hsplit, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      ← neg_sub (f (n + 1)) (f n), inner_neg_right, norm_neg] at hvar
    have hdesc := genMisfit_descent_le hΨ uTδ (f n) (f (n + 1))
    have hα_pos_ineq : ‖f (n + 1) - f n‖ ^ 2 ≤ -(α * ⟪gn, f (n + 1) - f n⟫_ℝ) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hdesc hα₀.le
    have hle : (1 - α / 2) * ‖f (n + 1) - f n‖ ^ 2 ≤
        α * (genMisfit Ψ uTδ (f n) - genMisfit Ψ uTδ (f (n + 1))) := by nlinarith
    have hcoeff : α / 2 ≤ 1 - α / 2 := by linarith
    have h3 : (α / 2) * ‖f (n + 1) - f n‖ ^ 2 ≤
        α * (genMisfit Ψ uTδ (f n) - genMisfit Ψ uTδ (f (n + 1))) :=
      (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)).trans hle
    exact le_of_mul_le_mul_left
      (by nlinarith : α * ‖f (n + 1) - f n‖ ^ 2 ≤
        α * (2 * (genMisfit Ψ uTδ (f n) - genMisfit Ψ uTδ (f (n + 1))))) hα₀
  have hanti : Antitone (fun n ↦ genMisfit Ψ uTδ (f n)) := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    linarith [hstep n, sq_nonneg ‖f (n + 1) - f n‖]
  have hbdd : BddBelow (Set.range (fun n ↦ genMisfit Ψ uTδ (f n))) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; dsimp only; rw [genMisfit_apply]; positivity⟩
  have hJlim : Tendsto (fun n ↦ genMisfit Ψ uTδ (f n)) atTop (𝓝 (⨅ n, genMisfit Ψ uTδ (f n))) :=
    tendsto_atTop_ciInf hanti hbdd
  have hdiff_lim : Tendsto (fun n ↦ genMisfit Ψ uTδ (f n) - genMisfit Ψ uTδ (f (n + 1)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using hJlim.sub (hJlim.comp (tendsto_add_atTop_nat 1))
  have hsq_lim : Tendsto (fun n ↦ ‖f (n + 1) - f n‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using hdiff_lim.const_mul 2) (fun _ ↦ sq_nonneg _) hstep
  refine ⟨hanti, ⟨_, hJlim⟩, hstep, ?_⟩
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsq_lim

private theorem projLandweber_step_fejer {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Ψ : H →L[ℝ] H} (hΨ : ‖Ψ‖ ≤ 1) (uTδ : H)
    {M α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (f₀ : H)
    {z : H} (hz : z ∈ Metric.closedBall (0 : H) M) (n : ℕ) :
    let f := projLandweberIter Ψ uTδ M α f₀
    2 * α * (genMisfit Ψ uTδ (f (n + 1)) - genMisfit Ψ uTδ z) ≤
      ‖f n - z‖ ^ 2 - ‖f (n + 1) - z‖ ^ 2 := by
  intro f
  let gn := genMisfitGrad Ψ uTδ (f n)
  have hvar := TauCeti.inner_sub_projClosedBall_nonpos (0 : H) M (f n - α • gn) hz
  have hfn1 : TauCeti.projClosedBall 0 M (f n - α • gn) = f (n + 1) := rfl
  rw [hfn1] at hvar
  have hsplit : (f n - α • gn) - f (n + 1) = (f n - f (n + 1)) - α • gn := by abel
  have hz_split : z - f (n + 1) = -(f (n + 1) - z) := by abel
  rw [hsplit, hz_split, inner_sub_left, inner_neg_right, inner_neg_right,
    real_inner_smul_left] at hvar
  have hvar' : α * ⟪gn, f (n + 1) - z⟫_ℝ ≤ ⟪f n - f (n + 1), f (n + 1) - z⟫_ℝ := by linarith
  have hpol : 2 * ⟪f n - f (n + 1), f (n + 1) - z⟫_ℝ =
      ‖f n - z‖ ^ 2 - ‖f (n + 1) - z‖ ^ 2 - ‖f (n + 1) - f n‖ ^ 2 := by
    have hadd : (f n - f (n + 1)) + (f (n + 1) - z) = f n - z := by abel
    have hsq := norm_add_sq_real (f n - f (n + 1)) (f (n + 1) - z)
    rw [hadd, norm_sub_rev (f n) (f (n + 1))] at hsq
    linarith
  have hconv : genMisfit Ψ uTδ (f n) - genMisfit Ψ uTδ z ≤ ⟪gn, f n - z⟫_ℝ := by
    have h := genMisfit_convex_subgrad Ψ uTδ (f n) z
    rw [← neg_sub (f n) z, inner_neg_right] at h
    linarith
  have hdesc := genMisfit_descent_le hΨ uTδ (f n) (f (n + 1))
  have hgrad_split : ⟪gn, f (n + 1) - z⟫_ℝ = ⟪gn, f (n + 1) - f n⟫_ℝ + ⟪gn, f n - z⟫_ℝ := by
    rw [← inner_add_right]
    congr 1
    abel
  have hgrad_lb : genMisfit Ψ uTδ (f (n + 1)) - genMisfit Ψ uTδ z -
      (1 / 2 : ℝ) * ‖f (n + 1) - f n‖ ^ 2 ≤ ⟪gn, f (n + 1) - z⟫_ℝ := by
    linarith
  have hmul : 2 * α * (genMisfit Ψ uTδ (f (n + 1)) - genMisfit Ψ uTδ z -
      (1 / 2 : ℝ) * ‖f (n + 1) - f n‖ ^ 2) ≤ 2 * (α * ⟪gn, f (n + 1) - z⟫_ℝ) := by
    nlinarith
  have h1α : 0 ≤ (1 - α) * ‖f (n + 1) - f n‖ ^ 2 := mul_nonneg (sub_nonneg.mpr hα₁) (sq_nonneg _)
  linarith

/-- $O(1/n)$ objective convergence rate for the projected Landweber iteration
(`Identication_HJ.tex:831-832`, sharp repair). -/
theorem projLandweber_rate_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Ψ : H →L[ℝ] H} (hΨ : ‖Ψ‖ ≤ 1) (uTδ : H)
    {M α : ℝ} (hM : 0 ≤ M) (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {f₀ : H} (hf₀ : f₀ ∈ Metric.closedBall (0 : H) M)
    {fstar : H} (hfstar : fstar ∈ Metric.closedBall (0 : H) M)
    (hmin : IsMinOn (genMisfit Ψ uTδ) (Metric.closedBall (0 : H) M) fstar) :
    let f := projLandweberIter Ψ uTδ M α f₀
    ∀ n : ℕ, 0 < n →
      0 ≤ genMisfit Ψ uTδ (f n) - genMisfit Ψ uTδ fstar ∧
      genMisfit Ψ uTδ (f n) - genMisfit Ψ uTδ fstar ≤ (2 * M) ^ 2 / (2 * α * (n : ℝ)) := by
  intro f n hn
  have hanti := (projLandweber_part_one hΨ uTδ hM hα₀ hα₁ hf₀).1
  have hnonneg : 0 ≤ genMisfit Ψ uTδ (f n) - genMisfit Ψ uTδ fstar :=
    sub_nonneg.mpr (hmin (projLandweber_mem Ψ uTδ hM α hf₀ n))
  refine ⟨hnonneg, ?_⟩
  have hterm : ∀ k ∈ Finset.range n,
      2 * α * (genMisfit Ψ uTδ (f n) - genMisfit Ψ uTδ fstar) ≤
        ‖f k - fstar‖ ^ 2 - ‖f (k + 1) - fstar‖ ^ 2 := by
    intro k hk
    have hk_le : k + 1 ≤ n := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    have hanti_k : genMisfit Ψ uTδ (f n) ≤ genMisfit Ψ uTδ (f (k + 1)) := hanti hk_le
    have hfejer := projLandweber_step_fejer hΨ uTδ hα₀ hα₁ f₀ hfstar k
    have hmul : 2 * α * (genMisfit Ψ uTδ (f n) - genMisfit Ψ uTδ fstar) ≤
        2 * α * (genMisfit Ψ uTδ (f (k + 1)) - genMisfit Ψ uTδ fstar) := by
      gcongr
    exact hmul.trans hfejer
  have hsum :
      (n : ℝ) * (2 * α * (genMisfit Ψ uTδ (f n) - genMisfit Ψ uTδ fstar)) ≤
        ∑ k ∈ Finset.range n, (‖f k - fstar‖ ^ 2 - ‖f (k + 1) - fstar‖ ^ 2) := by
    have h1 := Finset.sum_le_sum hterm
    simpa [Finset.sum_const, nsmul_eq_mul] using h1
  have htele :
      ∑ k ∈ Finset.range n, (‖f k - fstar‖ ^ 2 - ‖f (k + 1) - fstar‖ ^ 2) =
        ‖f₀ - fstar‖ ^ 2 - ‖f n - fstar‖ ^ 2 := by
    simpa [f] using Finset.sum_range_sub' (fun k ↦ ‖f k - fstar‖ ^ 2) n
  have hdiam : ‖f₀ - fstar‖ ≤ 2 * M := by
    rw [Metric.mem_closedBall, dist_zero_right] at hf₀ hfstar
    calc ‖f₀ - fstar‖ ≤ ‖f₀‖ + ‖fstar‖ := norm_sub_le f₀ fstar
      _ ≤ M + M := add_le_add hf₀ hfstar
      _ = 2 * M := by ring
  have hdiam_sq : ‖f₀ - fstar‖ ^ 2 ≤ (2 * M) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdiam 2
  have hbound :
      (2 * α * (n : ℝ)) * (genMisfit Ψ uTδ (f n) - genMisfit Ψ uTδ fstar) ≤ (2 * M) ^ 2 := by
    have hnn := sq_nonneg ‖f n - fstar‖
    linarith
  have hden_pos : 0 < 2 * α * (n : ℝ) := mul_pos (mul_pos two_pos hα₀) (Nat.cast_pos.mpr hn)
  exact (le_div_iff₀ hden_pos).mpr (by linarith)

/-- Corollary of `projLandweber_rate_le` for the optimal step size `α = 1`, matching the
constant in `Identication_HJ.tex:831`. -/
theorem projLandweber_rate_alpha_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Ψ : H →L[ℝ] H} (hΨ : ‖Ψ‖ ≤ 1) (uTδ : H)
    {M : ℝ} (hM : 0 ≤ M) {f₀ : H} (hf₀ : f₀ ∈ Metric.closedBall (0 : H) M)
    {fstar : H} (hfstar : fstar ∈ Metric.closedBall (0 : H) M)
    (hmin : IsMinOn (genMisfit Ψ uTδ) (Metric.closedBall (0 : H) M) fstar)
    (n : ℕ) (hn : 0 < n) :
    genMisfit Ψ uTδ (projLandweberIter Ψ uTδ M 1 f₀ n) - genMisfit Ψ uTδ fstar ≤
      2 * (2 * M) ^ 2 / (n : ℝ) := by
  have h := (projLandweber_rate_le hΨ uTδ hM zero_lt_one le_rfl hf₀ hfstar hmin n hn).2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcmp : (2 * M) ^ 2 / (2 * 1 * (n : ℝ)) ≤ 2 * (2 * M) ^ 2 / (n : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hn_pos]
    nlinarith [sq_nonneg (2 * M)]
  exact h.trans hcmp

private theorem genMisfit_convexOn {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Ψ : H →L[ℝ] H) (uTδ : H) : ConvexOn ℝ Set.univ (genMisfit Ψ uTδ) := by
  refine ⟨convex_univ, fun x _ y _ c d hc hd hcd ↦ ?_⟩
  simp only [genMisfit_apply, smul_eq_mul]
  let u : H := Ψ x - uTδ
  let v : H := Ψ y - uTδ
  have hcomb : Ψ (c • x + d • y) - uTδ = c • u + d • v := by
    have h1 : (c + d) • uTδ = uTδ := by rw [hcd, one_smul]
    simp only [u, v, map_add, map_smul, smul_sub]
    nth_rw 1 [← h1]
    rw [add_smul, add_sub_add_comm]
  rw [hcomb]
  have hid : c * ‖u‖ ^ 2 + d * ‖v‖ ^ 2 - ‖c • u + d • v‖ ^ 2 = c * d * ‖u - v‖ ^ 2 := by
    rw [norm_add_sq_real (c • u) (d • v), norm_sub_sq_real u v, norm_smul, norm_smul,
      Real.norm_of_nonneg hc, Real.norm_of_nonneg hd,
      real_inner_smul_left, real_inner_smul_right]
    have hcd1 : c ^ 2 = c - c * d := by nlinarith
    have hcd2 : d ^ 2 = d - c * d := by nlinarith
    nlinarith
  have hnn : 0 ≤ c * d * ‖u - v‖ ^ 2 := by positivity
  linarith

private theorem continuous_eval_weakSpace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (v : H) :
    Continuous (fun w : WeakSpace ℝ H ↦ ⟪v, (toWeakSpace ℝ H).symm w⟫_ℝ) := by
  rw [continuous_iff_continuousAt]
  intro w
  rw [ContinuousAt]
  have htw := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto (𝕜 := ℝ) (E := H)
    (l := 𝓝 w) (u := fun z : WeakSpace ℝ H ↦ (toWeakSpace ℝ H).symm z)
    (x := (toWeakSpace ℝ H).symm w)).mp
    (by simpa only [LinearEquiv.apply_symm_apply] using
      (continuous_id' : Continuous (fun z : WeakSpace ℝ H ↦ z)).tendsto w)
  simpa only [Function.comp_def, innerSL_apply_apply] using htw (innerSL ℝ v)

/-- Weak convergence of the projected Landweber iteration to a constrained minimizer on
`Metric.closedBall (0 : H) M` (`Identication_HJ.tex:830`, sharp repair). -/
theorem projLandweber_tendsto_weak {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Ψ : H →L[ℝ] H} (hΨ : ‖Ψ‖ ≤ 1) (uTδ : H)
    {M α : ℝ} (hM : 0 ≤ M) (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {f₀ : H} (hf₀ : f₀ ∈ Metric.closedBall (0 : H) M) :
    ∃ fstar ∈ Metric.closedBall (0 : H) M,
      IsMinOn (genMisfit Ψ uTδ) (Metric.closedBall (0 : H) M) fstar ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (projLandweberIter Ψ uTδ M α f₀ n)) atTop
        (𝓝 (toWeakSpace ℝ H fstar)) := by
  let f := projLandweberIter Ψ uTδ M α f₀
  let Jw : WeakSpace ℝ H → ℝ := fun w ↦ genMisfit Ψ uTδ ((toWeakSpace ℝ H).symm w)
  have hJ_cont : Continuous (genMisfit Ψ uTδ) :=
    continuous_const.mul ((Ψ.continuous.sub continuous_const).norm.pow 2)
  have hJw_lsc : LowerSemicontinuous Jw :=
    (genMisfit_convexOn Ψ uTδ).quasiconvexOn.lowerSemicontinuous_comp_toWeakSpace_symm
      hJ_cont.lowerSemicontinuous
  let K : Set (WeakSpace ℝ H) := toWeakSpace ℝ H '' Metric.closedBall (0 : H) M
  have hK_ne : K.Nonempty := ⟨toWeakSpace ℝ H 0, 0, Metric.mem_closedBall_self hM, rfl⟩
  have hK_cpt : IsCompact K := InnerProductSpace.isCompact_toWeakSpace_closedBall 0 M
  obtain ⟨wmin, ⟨fmin, hfmin_mem, rfl⟩, hwmin⟩ :=
    (hJw_lsc.lowerSemicontinuousOn K).exists_isMinOn hK_ne hK_cpt
  have hfmin_min : IsMinOn (genMisfit Ψ uTδ) (Metric.closedBall (0 : H) M) fmin := fun g hg ↦ by
    change genMisfit Ψ uTδ fmin ≤ genMisfit Ψ uTδ g
    simpa only [Jw, LinearEquiv.symm_apply_apply, Set.mem_ofPred_eq] using
      @hwmin (toWeakSpace ℝ H g) ⟨g, hg, rfl⟩
  have hJ_lim : Tendsto (fun n ↦ genMisfit Ψ uTδ (f n)) atTop (𝓝 (genMisfit Ψ uTδ fmin)) := by
    have hupper : Tendsto (fun n : ℕ ↦ (2 * M) ^ 2 / (2 * α * (n : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
    have hdiff_lim : Tendsto (fun n ↦ genMisfit Ψ uTδ (f n) - genMisfit Ψ uTδ fmin) atTop
        (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with n hn
        exact (projLandweber_rate_le hΨ uTδ hM hα₀ hα₁ hf₀ hfmin_mem hfmin_min n hn).1
      · filter_upwards [eventually_ge_atTop 1] with n hn
        exact (projLandweber_rate_le hΨ uTδ hM hα₀ hα₁ hf₀ hfmin_mem hfmin_min n hn).2
    simpa only [sub_add_cancel, zero_add] using hdiff_lim.add_const (genMisfit Ψ uTδ fmin)
  have hf_in_K : ∀ᶠ n in atTop, toWeakSpace ℝ H (f n) ∈ K :=
    Eventually.of_forall fun n ↦ ⟨f n, projLandweber_mem Ψ uTδ hM α hf₀ n, rfl⟩
  obtain ⟨wstar, hwstar_mem, hwstar_cl⟩ :=
    hK_cpt.exists_mapClusterPt (Filter.tendsto_principal.mpr hf_in_K)
  obtain ⟨fstar, hfstar_mem, rfl⟩ := hwstar_mem
  have hcl_min : ∀ y ∈ K, MapClusterPt y atTop (fun n ↦ toWeakSpace ℝ H (f n)) →
      IsMinOn (genMisfit Ψ uTδ) (Metric.closedBall (0 : H) M) ((toWeakSpace ℝ H).symm y) := by
    intro y hy hcl
    have hle : Jw y ≤ genMisfit Ψ uTδ fmin := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hopen : {w : WeakSpace ℝ H | Jw y - ε / 2 < Jw w} ∈ 𝓝 y :=
        (hJw_lsc.isOpen_preimage (Jw y - ε / 2)).mem_nhds (sub_lt_self _ (half_pos hε))
      have hfreq : ∃ᶠ n in atTop, Jw y - ε / 2 < genMisfit Ψ uTδ (f n) := by
        simpa only [Jw, LinearEquiv.symm_apply_apply] using hcl.frequently hopen
      have hev : ∀ᶠ n in atTop, genMisfit Ψ uTδ (f n) < genMisfit Ψ uTδ fmin + ε / 2 :=
        hJ_lim (Iio_mem_nhds (by linarith))
      obtain ⟨n, hn1, hn2⟩ := (hfreq.and_eventually hev).exists
      linarith
    intro g hg
    calc genMisfit Ψ uTδ ((toWeakSpace ℝ H).symm y) = Jw y := rfl
      _ ≤ genMisfit Ψ uTδ fmin := hle
      _ ≤ genMisfit Ψ uTδ g := hfmin_min hg
  have hfstar_min : IsMinOn (genMisfit Ψ uTδ) (Metric.closedBall (0 : H) M) fstar := by
    simpa only [LinearEquiv.symm_apply_apply] using
      hcl_min (toWeakSpace ℝ H fstar) ⟨fstar, hfstar_mem, rfl⟩ hwstar_cl
  have hfejer_conv : ∀ z ∈ Metric.closedBall (0 : H) M,
      IsMinOn (genMisfit Ψ uTδ) (Metric.closedBall (0 : H) M) z →
      ∃ L : ℝ, Tendsto (fun n ↦ ‖f n - z‖ ^ 2) atTop (𝓝 L) := by
    intro z hz hz_min
    have hanti : Antitone (fun n ↦ ‖f n - z‖ ^ 2) := by
      refine antitone_nat_of_succ_le fun n ↦ ?_
      have hf := projLandweber_step_fejer hΨ uTδ hα₀ hα₁ f₀ hz n
      have hnn : 0 ≤ 2 * α * (genMisfit Ψ uTδ (f (n + 1)) - genMisfit Ψ uTδ z) :=
        mul_nonneg (mul_pos two_pos hα₀).le
          (sub_nonneg.mpr (hz_min (projLandweber_mem Ψ uTδ hM α hf₀ (n + 1))))
      linarith
    exact ⟨⨅ n, ‖f n - z‖ ^ 2, tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨n, rfl⟩; positivity⟩⟩
  have huniq_cl : ∀ y ∈ K, MapClusterPt y atTop (fun n ↦ toWeakSpace ℝ H (f n)) →
      y = toWeakSpace ℝ H fstar := by
    intro y hy hcl
    obtain ⟨gstar, hgstar_mem, rfl⟩ := hy
    have hgstar_min : IsMinOn (genMisfit Ψ uTδ) (Metric.closedBall (0 : H) M) gstar := by
      simpa only [LinearEquiv.symm_apply_apply] using
        hcl_min (toWeakSpace ℝ H gstar) ⟨gstar, hgstar_mem, rfl⟩ hcl
    obtain ⟨L₁, hL₁⟩ := hfejer_conv fstar hfstar_mem hfstar_min
    obtain ⟨L₂, hL₂⟩ := hfejer_conv gstar hgstar_mem hgstar_min
    have hinner_conv : Tendsto (fun n ↦ ⟪gstar - fstar, f n⟫_ℝ) atTop
        (𝓝 ((L₁ - L₂ - ‖fstar‖ ^ 2 + ‖gstar‖ ^ 2) / 2)) := by
      have hid : ∀ n : ℕ, ⟪gstar - fstar, f n⟫_ℝ =
          (‖f n - fstar‖ ^ 2 - ‖f n - gstar‖ ^ 2 - ‖fstar‖ ^ 2 + ‖gstar‖ ^ 2) / 2 := fun n ↦ by
        rw [norm_sub_sq_real (f n) fstar, norm_sub_sq_real (f n) gstar, inner_sub_left,
          real_inner_comm (f n) fstar, real_inner_comm (f n) gstar]
        ring
      simp_rw [hid]
      exact (((hL₁.sub hL₂).sub_const _).add_const _).div_const 2
    have hcont_eval := continuous_eval_weakSpace (gstar - fstar)
    have hcl₁ : MapClusterPt ⟪gstar - fstar, fstar⟫_ℝ atTop (fun n ↦ ⟪gstar - fstar, f n⟫_ℝ) := by
      rw [MapClusterPt]
      simpa only [Filter.map_map, Function.comp_def, LinearEquiv.symm_apply_apply] using
        hwstar_cl.map hcont_eval.continuousAt Filter.tendsto_map
    have hcl₂ : MapClusterPt ⟪gstar - fstar, gstar⟫_ℝ atTop (fun n ↦ ⟪gstar - fstar, f n⟫_ℝ) := by
      rw [MapClusterPt]
      simpa only [Filter.map_map, Function.comp_def, LinearEquiv.symm_apply_apply] using
        hcl.map hcont_eval.continuousAt Filter.tendsto_map
    have heq₁ : ⟪gstar - fstar, fstar⟫_ℝ = (L₁ - L₂ - ‖fstar‖ ^ 2 + ‖gstar‖ ^ 2) / 2 :=
      eq_of_nhds_neBot (hcl₁.neBot.mono (inf_le_inf_left _ hinner_conv))
    have heq₂ : ⟪gstar - fstar, gstar⟫_ℝ = (L₁ - L₂ - ‖fstar‖ ^ 2 + ‖gstar‖ ^ 2) / 2 :=
      eq_of_nhds_neBot (hcl₂.neBot.mono (inf_le_inf_left _ hinner_conv))
    have hnorm0 : ‖gstar - fstar‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_right, heq₂, heq₁, sub_self]
    have hg_eq : gstar = fstar := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
    rw [hg_eq]
  exact ⟨fstar, hfstar_mem, hfstar_min,
    hK_cpt.tendsto_nhds_of_unique_mapClusterPt hf_in_K huniq_cl⟩

/-- Identification of `genMisfit` at `inputOutputOp ha T` with `misfitFunctional`. -/
theorem genMisfit_inputOutputOp {a : ℝ → ℝ} (ha : IsDegenerateWeight a) (T : ℝ)
    (uTδ f : L2InvWeight a) :
    genMisfit (inputOutputOp ha T) uTδ f = misfitFunctional a ha T uTδ f := by
  rw [genMisfit_apply, misfitFunctional_apply]

/-- Identification of `genMisfitGrad` at `inputOutputOp ha T` with `misfitGrad` when `0 ≤ T`. -/
theorem genMisfitGrad_inputOutputOp {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    {T : ℝ} (hT : 0 ≤ T) (uTδ f : L2InvWeight a) :
    genMisfitGrad (inputOutputOp ha T) uTδ f = misfitGrad a ha T uTδ f := by
  rw [genMisfitGrad_apply, misfitGrad_apply]
  have hsa : (inputOutputOp ha T).adjoint = inputOutputOp ha T :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (inputOutputOp_isSelfAdjoint ha hT)
  rw [hsa]

/-- Projected Landweber convergence for the degenerate parabolic backward problem on
`L2InvWeight a` (`Identication_HJ.tex:820-834`, sharp repair). -/
theorem degProjLandweber_convergence {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    {T : ℝ} (hT : 0 < T) (uTδ : L2InvWeight a)
    {M α : ℝ} (hM : 0 ≤ M) (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {f₀ : L2InvWeight a} (hf₀ : f₀ ∈ admissibleSetW a M) :
    let f := projLandweberIter (inputOutputOp ha T) uTδ M α f₀
    ∃ fstar ∈ admissibleSetW a M,
      IsMinOn (misfitFunctional a ha T uTδ) (admissibleSetW a M) fstar ∧
      (∀ g ∈ admissibleSetW a M, IsMinOn (misfitFunctional a ha T uTδ) (admissibleSetW a M) g →
        g = fstar) ∧
      Antitone (fun n ↦ misfitFunctional a ha T uTδ (f n)) ∧
      (∀ n : ℕ, 0 < n →
        0 ≤ misfitFunctional a ha T uTδ (f n) - misfitFunctional a ha T uTδ fstar ∧
        misfitFunctional a ha T uTδ (f n) - misfitFunctional a ha T uTδ fstar ≤
          (2 * M) ^ 2 / (2 * α * (n : ℝ))) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ (L2InvWeight a) (f n)) atTop
        (𝓝 (toWeakSpace ℝ (L2InvWeight a) fstar)) := by
  intro f
  have hΨ : ‖inputOutputOp ha T‖ ≤ 1 := norm_inputOutputOp_le_one ha T
  have hf₀' : f₀ ∈ Metric.closedBall (0 : L2InvWeight a) M := by
    rwa [← admissibleSetW_def a M]
  have hpart1 := projLandweber_part_one hΨ uTδ hM hα₀ hα₁ hf₀'
  obtain ⟨fstar, hfstar_mem, hfstar_min, hweak⟩ :=
    projLandweber_tendsto_weak hΨ uTδ hM hα₀ hα₁ hf₀'
  have hfstar_W : fstar ∈ admissibleSetW a M := by rwa [admissibleSetW_def]
  have hfstar_J : IsMinOn (misfitFunctional a ha T uTδ) (admissibleSetW a M) fstar :=
    fun g hg ↦ by
      simpa only [genMisfit_inputOutputOp] using
        hfstar_min (by rwa [← admissibleSetW_def] : g ∈ Metric.closedBall (0 : L2InvWeight a) M)
  have huniq : ∀ g ∈ admissibleSetW a M,
      IsMinOn (misfitFunctional a ha T uTδ) (admissibleSetW a M) g → g = fstar :=
    fun g hg hmin ↦ misfit_minimizer_unique ha hT uTδ M hg hfstar_W hmin hfstar_J
  have hrate : ∀ n : ℕ, 0 < n →
      0 ≤ misfitFunctional a ha T uTδ (f n) - misfitFunctional a ha T uTδ fstar ∧
      misfitFunctional a ha T uTδ (f n) - misfitFunctional a ha T uTδ fstar ≤
        (2 * M) ^ 2 / (2 * α * (n : ℝ)) := by
    intro n hn
    simpa only [genMisfit_inputOutputOp] using
      projLandweber_rate_le hΨ uTδ hM hα₀ hα₁ hf₀' hfstar_mem hfstar_min n hn
  have hanti : Antitone (fun n ↦ misfitFunctional a ha T uTδ (f n)) := by
    simpa only [genMisfit_inputOutputOp] using hpart1.1
  exact ⟨fstar, hfstar_W, hfstar_J, huniq, hanti, hrate, hweak⟩

end ProjectedLandweber

end Papers.arxiv_2603_09509
