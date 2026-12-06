module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanwar Ahmad, Joy Watson, Mohammad
   Tabanjeh, "On Convergence of an Accelerated Modified Newton Method for Nonlinear Equations",
   arXiv:2608.22060 (v1), https://arxiv.org/abs/2608.22060, DOI:
   https://doi.org/10.3390/appliedmath6110190. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_22060.ModifiedNewton
public import Papers.arxiv_2608_22060.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import PaperLib.NumericalAnalysis.NonlinearEquations.PicardNewton

/-!
# Convergence Order of the Modified Newton Method and Counterexample to Quadratic Order

Formalizes Corollary 3.2 from Section 3 of Sanwar Ahmad, Joy Watson, and Mohammad Tabanjeh,
*On Convergence of an Accelerated Modified Newton Method for Nonlinear Equations*
(`arXiv:2608.22060v1`):

- **Corollary 3.2(a)** (`modifiedNewton_converges_atLeast_linear`): under the hypotheses of
  Theorem 3.1, the modified Newton iterates remain in `Metric.closedBall x₀ δ` and satisfy
  `‖x_{k+1} - α‖ ≤ (C * M * δ) * ‖x_k - α‖ ≤ (1 / 2) * ‖x_k - α‖` for all `k : ℕ`, establishing
  convergence with `q`-order at least `1` (`ConvergesWithQOrderAtLeast ... 1` and
  `Optimization.ConvergesQLinearlyTo ... (1 / 2)`).
- **Corollary 3.2(b) (sharp bound & repaired quadratic case)**
  (`modifiedNewton_error_bound_and_quadratic_of_fderiv_eq`): in general under Theorem 3.1,
  `‖x_{k+1} - α‖ ≤ M * ‖f'(α) - f'(x₀)‖ * ‖x_k - α‖ + (M * C / 2) * ‖x_k - α‖ ^ 2`; when
  `f'(α) = f'(x₀)` (in particular when `x₀ = α` or `C = 0`), convergence has `q`-order at least `2`
  (`ConvergesWithQOrderAtLeast ... 2` and `Optimization.ConvergesQSuperlinearlyTo`).
- **Counterexample to unamended Corollary 3.2(b)**
  (`modifiedNewton_not_always_quadratic_counterexample`): for `f(x) = x ^ 2 - 1` on `ℝ` starting at
  `x₀ = 11 / 10` (`C = 2`), every hypothesis of Theorem 3.1 holds (`h = 21 / 242 ≤ 1 / 4`), the
  unique root in `closedBall x₀ δ` is `α = 1`, yet `x_k - 1 ≥ (1 / 22) ^ k * (1 / 10) > 0` with
  ratio `(x_{k+1} - 1) / (x_k - 1) → 1 / 11 ≠ 0`, so `q`-quadratic convergence fails.

## Main declarations

- `Papers.arxiv_2608_22060.modifiedNewtonIter_mem_closedBall`
- `Papers.arxiv_2608_22060.modifiedNewton_converges_atLeast_linear`
- `Papers.arxiv_2608_22060.norm_modifiedNewtonStep_sub_root_le`
- `Papers.arxiv_2608_22060.modifiedNewton_error_bound_and_quadratic_of_fderiv_eq`
- `Papers.arxiv_2608_22060.modifiedNewton_not_always_quadratic_counterexample`

## Source correspondence

- `TemplateIJMCS.tex`: Subsection 3.1 Corollary 3.2(a)–(b) (lines 193–234). Corollary 3.2(b)
  (`TemplateIJMCS.tex:197`) claims quadratic convergence under the hypotheses of Theorem 3.1 alone,
  overlooking the linear remainder term `J₀⁻¹ ((f'(α) - f'(x₀))(x_k - α))` when
  `f'(α) ≠ f'(x₀)`; see `README.md#formalization-notes`.
-/

public section

open Filter Set Metric
open scoped Topology

namespace Papers.arxiv_2608_22060

/-! ### Trajectory invariance and Corollary 3.2(a): at least Q-linear convergence -/

section LinearRate

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Every iterate `modifiedNewtonIter J₀ f x₀ k` remains in `closedBall x₀ δ` under Theorem 3.1's
hypotheses. -/
theorem modifiedNewtonIter_mem_closedBall
    {U : Set X} {f : X → Y} {C : NNReal} {x₀ : X} {J₀ : X ≃L[ℝ] Y}
    (hU : IsOpen U) (hf : DifferentiableOn ℝ f U) (hf' : LipschitzOnWith C (fderiv ℝ f) U)
    (hJ₀ : fderiv ℝ f x₀ = (J₀ : X →L[ℝ] Y)) (hh : modifiedNewtonParam (C : ℝ) J₀ f x₀ ≤ 1 / 4)
    (hball : closedBall x₀ (modifiedNewtonRadius (C : ℝ) J₀ f x₀) ⊆ U) (k : ℕ) :
    modifiedNewtonIter J₀ f x₀ k ∈ closedBall x₀ (modifiedNewtonRadius (C : ℝ) J₀ f x₀) := by
  have hf_fderiv : ∀ x ∈ U, HasFDerivAt f (fderiv ℝ f x) x :=
    fun x hx ↦ hf.hasFDerivAt (hU.mem_nhds hx)
  have hmaps := modifiedNewtonStep_mapsTo_closedBall hf_fderiv hf' hJ₀ hh hball
  induction k with
  | zero => exact mem_closedBall_self (modifiedNewtonRadius_nonneg hh)
  | succ k ih =>
    rw [modifiedNewtonIter_succ]
    exact hmaps ih

/-- **Corollary 3.2(a) (`arXiv:2608.22060v1`, Subsection 3.1)**: Under the hypotheses of
Theorem 3.1, if `α ∈ closedBall x₀ δ` satisfies `f α = 0`, then for every `k : ℕ`,
`‖x_{k+1} - α‖ ≤ (C * M * δ) * ‖x_k - α‖ ≤ (1 / 2) * ‖x_k - α‖`. Consequently,
`modifiedNewtonIter J₀ f x₀` converges to `α` with `q`-order at least `1` and Q-linearly with
factor `1 / 2`. -/
theorem modifiedNewton_converges_atLeast_linear [CompleteSpace X]
    {U : Set X} {f : X → Y} {C : NNReal} {x₀ α : X} {J₀ : X ≃L[ℝ] Y}
    (hU : IsOpen U) (hx₀U : x₀ ∈ U)
    (hf : DifferentiableOn ℝ f U) (hf' : LipschitzOnWith C (fderiv ℝ f) U)
    (hJ₀ : fderiv ℝ f x₀ = (J₀ : X →L[ℝ] Y)) (hh : modifiedNewtonParam (C : ℝ) J₀ f x₀ ≤ 1 / 4)
    (hball : closedBall x₀ (modifiedNewtonRadius (C : ℝ) J₀ f x₀) ⊆ U)
    (hα : α ∈ closedBall x₀ (modifiedNewtonRadius (C : ℝ) J₀ f x₀)) (hαroot : f α = 0) :
    (∀ k : ℕ, ‖modifiedNewtonIter J₀ f x₀ (k + 1) - α‖ ≤
        (C : ℝ) * modifiedNewtonInvNorm J₀ * modifiedNewtonRadius (C : ℝ) J₀ f x₀ *
          ‖modifiedNewtonIter J₀ f x₀ k - α‖) ∧
      (∀ k : ℕ, ‖modifiedNewtonIter J₀ f x₀ (k + 1) - α‖ ≤
        (1 / 2 : ℝ) * ‖modifiedNewtonIter J₀ f x₀ k - α‖) ∧
      ConvergesWithQOrderAtLeast (modifiedNewtonIter J₀ f x₀) α 1 ∧
      Optimization.ConvergesQLinearlyTo (modifiedNewtonIter J₀ f x₀) α (1 / 2) := by
  have hf_fderiv : ∀ x ∈ U, HasFDerivAt f (fderiv ℝ f x) x :=
    fun x hx ↦ hf.hasFDerivAt (hU.mem_nhds hx)
  have hfix : modifiedNewtonStep J₀ f α = α :=
    (modifiedNewtonStep_eq_self_iff J₀ f α).mpr hαroot
  have hstep_bounds : ∀ k : ℕ,
      ‖modifiedNewtonIter J₀ f x₀ (k + 1) - α‖ ≤
          (C : ℝ) * modifiedNewtonInvNorm J₀ * modifiedNewtonRadius (C : ℝ) J₀ f x₀ *
            ‖modifiedNewtonIter J₀ f x₀ k - α‖ ∧
        ‖modifiedNewtonIter J₀ f x₀ (k + 1) - α‖ ≤
          (1 / 2 : ℝ) * ‖modifiedNewtonIter J₀ f x₀ k - α‖ := by
    intro k
    have hk_mem := modifiedNewtonIter_mem_closedBall hU hf hf' hJ₀ hh hball k
    have hb :=
      norm_modifiedNewtonStep_sub_le_on_closedBall hx₀U hf_fderiv hf' hJ₀ hh hball hk_mem hα
    simpa only [modifiedNewtonIter_succ, hfix] using hb
  have htend : Tendsto (modifiedNewtonIter J₀ f x₀) atTop (𝓝 α) :=
    (modifiedNewton_existsUnique_and_tendsto hU hx₀U hf hf' hJ₀ hh hball).2 α hα hαroot
  refine ⟨fun k ↦ (hstep_bounds k).1, fun k ↦ (hstep_bounds k).2, ?_, ?_⟩
  · refine ⟨htend, 1 / 2, by norm_num, 0, fun k _ ↦ ?_⟩
    simpa only [Real.rpow_one] using (hstep_bounds k).2
  · refine ⟨by norm_num, by norm_num, Eventually.of_forall fun k ↦ ?_⟩
    simpa only [dist_eq_norm] using (hstep_bounds k).2

end LinearRate

/-! ### Sharp error bound and repaired Corollary 3.2(b) -/

section QuadraticRepair

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Exact error identity about a root `α` (`f α = 0`):
`modifiedNewtonStep J₀ f x - α =
-J₀.symm ((f x - f α - f' α (x - α)) + (f' α - J₀) (x - α))`. -/
theorem modifiedNewtonStep_sub_root_eq (J₀ : X ≃L[ℝ] Y) (f : X → Y) (dfα : X →L[ℝ] Y)
    {α : X} (hαroot : f α = 0) (x : X) :
    modifiedNewtonStep J₀ f x - α =
      -J₀.symm ((f x - f α - dfα (x - α)) + (dfα - (J₀ : X →L[ℝ] Y)) (x - α)) := by
  simp only [modifiedNewtonStep_apply, hαroot, sub_zero, map_add, map_sub, sub_apply,
    ContinuousLinearEquiv.coe_coe, J₀.symm_apply_apply]
  abel

/-- Sharp one-step error bound for the modified Newton method: for any `x, α ∈ closedBall x₀ δ`
with `f α = 0`,
`‖modifiedNewtonStep J₀ f x - α‖ ≤
M * ‖fderiv ℝ f α - fderiv ℝ f x₀‖ * ‖x - α‖ + (M * C / 2) * ‖x - α‖ ^ 2`. -/
theorem norm_modifiedNewtonStep_sub_root_le
    {U : Set X} {f : X → Y} {C : NNReal} {x₀ α x : X} {J₀ : X ≃L[ℝ] Y}
    (hU : IsOpen U) (hf : DifferentiableOn ℝ f U) (hf' : LipschitzOnWith C (fderiv ℝ f) U)
    (hJ₀ : fderiv ℝ f x₀ = (J₀ : X →L[ℝ] Y))
    (hball : closedBall x₀ (modifiedNewtonRadius (C : ℝ) J₀ f x₀) ⊆ U)
    (hα : α ∈ closedBall x₀ (modifiedNewtonRadius (C : ℝ) J₀ f x₀)) (hαroot : f α = 0)
    (hx : x ∈ closedBall x₀ (modifiedNewtonRadius (C : ℝ) J₀ f x₀)) :
    ‖modifiedNewtonStep J₀ f x - α‖ ≤
      modifiedNewtonInvNorm J₀ * ‖fderiv ℝ f α - fderiv ℝ f x₀‖ * ‖x - α‖ +
        (modifiedNewtonInvNorm J₀ * (C : ℝ) / 2) * ‖x - α‖ ^ 2 := by
  set δ : ℝ := modifiedNewtonRadius (C : ℝ) J₀ f x₀
  have hf_fderiv : ∀ z ∈ U, HasFDerivAt f (fderiv ℝ f z) z :=
    fun z hz ↦ hf.hasFDerivAt (hU.mem_nhds hz)
  have htaylor :
      ‖f x - f α - fderiv ℝ f α (x - α)‖ ≤ ((C : ℝ) / 2) * ‖x - α‖ ^ 2 :=
    NumericalAnalysis.NonlinearEquations.norm_sub_fderiv_le_half_mul_sq_of_lipschitzOnWith
      (convex_closedBall x₀ δ) (fun z hz ↦ hf_fderiv z (hball hz)) (hf'.mono hball) hα hx
  have hlin_term :
      ‖(fderiv ℝ f α - (J₀ : X →L[ℝ] Y)) (x - α)‖ ≤
        ‖fderiv ℝ f α - fderiv ℝ f x₀‖ * ‖x - α‖ := by
    rw [← hJ₀]
    exact ContinuousLinearMap.le_opNorm _ _
  calc
    ‖modifiedNewtonStep J₀ f x - α‖
        = ‖-J₀.symm ((f x - f α - fderiv ℝ f α (x - α)) +
            (fderiv ℝ f α - (J₀ : X →L[ℝ] Y)) (x - α))‖ := by
          rw [modifiedNewtonStep_sub_root_eq J₀ f (fderiv ℝ f α) hαroot x]
    _ = ‖J₀.symm ((f x - f α - fderiv ℝ f α (x - α)) +
            (fderiv ℝ f α - (J₀ : X →L[ℝ] Y)) (x - α))‖ := norm_neg _
    _ ≤ modifiedNewtonInvNorm J₀ *
          ‖(f x - f α - fderiv ℝ f α (x - α)) +
            (fderiv ℝ f α - (J₀ : X →L[ℝ] Y)) (x - α)‖ :=
          ContinuousLinearMap.le_opNorm (J₀.symm : Y →L[ℝ] X) _
    _ ≤ modifiedNewtonInvNorm J₀ *
          (‖f x - f α - fderiv ℝ f α (x - α)‖ +
            ‖(fderiv ℝ f α - (J₀ : X →L[ℝ] Y)) (x - α)‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (modifiedNewtonInvNorm_nonneg J₀)
    _ ≤ modifiedNewtonInvNorm J₀ *
          (((C : ℝ) / 2) * ‖x - α‖ ^ 2 + ‖fderiv ℝ f α - fderiv ℝ f x₀‖ * ‖x - α‖) :=
          mul_le_mul_of_nonneg_left (add_le_add htaylor hlin_term)
            (modifiedNewtonInvNorm_nonneg J₀)
    _ = modifiedNewtonInvNorm J₀ * ‖fderiv ℝ f α - fderiv ℝ f x₀‖ * ‖x - α‖ +
          (modifiedNewtonInvNorm J₀ * (C : ℝ) / 2) * ‖x - α‖ ^ 2 := by ring

/-- **Repaired Corollary 3.2(b) (`arXiv:2608.22060v1`, Subsection 3.1)**: Under the hypotheses of
Theorem 3.1, every iterate satisfies the sharp mixed linear-quadratic error bound
`‖x_{k+1} - α‖ ≤ M * ‖f'(α) - f'(x₀)‖ * ‖x_k - α‖ + (M * C / 2) * ‖x_k - α‖ ^ 2`.
In particular, when `f'(α) = f'(x₀)` (e.g., when `x₀ = α` or `C = 0`), the modified Newton
sequence converges with `q`-order at least `2` (`‖x_{k+1} - α‖ ≤ (M * C / 2) * ‖x_k - α‖ ^ 2 ≤
M * C * ‖x_k - α‖ ^ 2`) and Q-superlinearly. -/
theorem modifiedNewton_error_bound_and_quadratic_of_fderiv_eq [CompleteSpace X]
    {U : Set X} {f : X → Y} {C : NNReal} {x₀ α : X} {J₀ : X ≃L[ℝ] Y}
    (hU : IsOpen U) (hx₀U : x₀ ∈ U)
    (hf : DifferentiableOn ℝ f U) (hf' : LipschitzOnWith C (fderiv ℝ f) U)
    (hJ₀ : fderiv ℝ f x₀ = (J₀ : X →L[ℝ] Y)) (hh : modifiedNewtonParam (C : ℝ) J₀ f x₀ ≤ 1 / 4)
    (hball : closedBall x₀ (modifiedNewtonRadius (C : ℝ) J₀ f x₀) ⊆ U)
    (hα : α ∈ closedBall x₀ (modifiedNewtonRadius (C : ℝ) J₀ f x₀)) (hαroot : f α = 0) :
    (∀ k : ℕ, ‖modifiedNewtonIter J₀ f x₀ (k + 1) - α‖ ≤
        modifiedNewtonInvNorm J₀ * ‖fderiv ℝ f α - fderiv ℝ f x₀‖ *
            ‖modifiedNewtonIter J₀ f x₀ k - α‖ +
          (modifiedNewtonInvNorm J₀ * (C : ℝ) / 2) *
            ‖modifiedNewtonIter J₀ f x₀ k - α‖ ^ 2) ∧
      (fderiv ℝ f α = fderiv ℝ f x₀ →
        (∀ k : ℕ, ‖modifiedNewtonIter J₀ f x₀ (k + 1) - α‖ ≤
            (modifiedNewtonInvNorm J₀ * (C : ℝ) / 2) *
              ‖modifiedNewtonIter J₀ f x₀ k - α‖ ^ 2) ∧
          (∀ k : ℕ, ‖modifiedNewtonIter J₀ f x₀ (k + 1) - α‖ ≤
            modifiedNewtonInvNorm J₀ * (C : ℝ) *
              ‖modifiedNewtonIter J₀ f x₀ k - α‖ ^ 2) ∧
          ConvergesWithQOrderAtLeast (modifiedNewtonIter J₀ f x₀) α 2 ∧
          Optimization.ConvergesQSuperlinearlyTo (modifiedNewtonIter J₀ f x₀) α) := by
  have hbound : ∀ k : ℕ, ‖modifiedNewtonIter J₀ f x₀ (k + 1) - α‖ ≤
      modifiedNewtonInvNorm J₀ * ‖fderiv ℝ f α - fderiv ℝ f x₀‖ *
          ‖modifiedNewtonIter J₀ f x₀ k - α‖ +
        (modifiedNewtonInvNorm J₀ * (C : ℝ) / 2) *
          ‖modifiedNewtonIter J₀ f x₀ k - α‖ ^ 2 := by
    intro k
    rw [modifiedNewtonIter_succ]
    exact norm_modifiedNewtonStep_sub_root_le hU hf hf' hJ₀ hball hα hαroot
      (modifiedNewtonIter_mem_closedBall hU hf hf' hJ₀ hh hball k)
  refine ⟨hbound, fun hfα ↦ ?_⟩
  have hquad_half : ∀ k : ℕ, ‖modifiedNewtonIter J₀ f x₀ (k + 1) - α‖ ≤
      (modifiedNewtonInvNorm J₀ * (C : ℝ) / 2) *
        ‖modifiedNewtonIter J₀ f x₀ k - α‖ ^ 2 := by
    intro k
    simpa [hfα] using hbound k
  have hquad_full : ∀ k : ℕ, ‖modifiedNewtonIter J₀ f x₀ (k + 1) - α‖ ≤
      modifiedNewtonInvNorm J₀ * (C : ℝ) *
        ‖modifiedNewtonIter J₀ f x₀ k - α‖ ^ 2 := by
    intro k
    have hnonneg : 0 ≤ modifiedNewtonInvNorm J₀ * (C : ℝ) *
        ‖modifiedNewtonIter J₀ f x₀ k - α‖ ^ 2 := by
      have := modifiedNewtonInvNorm_nonneg J₀
      positivity
    linarith [hquad_half k]
  have htend : Tendsto (modifiedNewtonIter J₀ f x₀) atTop (𝓝 α) :=
    (modifiedNewton_existsUnique_and_tendsto hU hx₀U hf hf' hJ₀ hh hball).2 α hα hαroot
  have hq2 : ConvergesWithQOrderAtLeast (modifiedNewtonIter J₀ f x₀) α 2 := by
    refine ⟨htend, modifiedNewtonInvNorm J₀ * (C : ℝ) / 2, ?_, 0, fun k _ ↦ ?_⟩
    · have := modifiedNewtonInvNorm_nonneg J₀
      positivity
    · simpa only [Real.rpow_two] using hquad_half k
  exact ⟨hquad_half, hquad_full, hq2, hq2.convergesQSuperlinearlyTo_of_two⟩

end QuadraticRepair

/-! ### Explicit counterexample to unamended Corollary 3.2(b) -/

section Counterexample

private noncomputable def quadCounterexampleFn (x : ℝ) : ℝ :=
  x ^ 2 - 1

private lemma hasDerivAt_quadCounterexampleFn (x : ℝ) :
    HasDerivAt quadCounterexampleFn (2 * x) x := by
  unfold quadCounterexampleFn
  convert (hasDerivAt_pow 2 x).sub_const (1 : ℝ) using 1
  norm_num

private lemma fderiv_quadCounterexampleFn (x : ℝ) :
    fderiv ℝ quadCounterexampleFn x =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (2 * x) :=
  (hasDerivAt_quadCounterexampleFn x).hasFDerivAt.fderiv

private lemma lipschitzWith_fderiv_quadCounterexampleFn :
    LipschitzWith 2 (fderiv ℝ quadCounterexampleFn) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, fderiv_quadCounterexampleFn u, fderiv_quadCounterexampleFn v]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  simp only [sub_apply, ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, smul_eq_mul, NNReal.coe_ofNat, Real.norm_eq_abs]
  have hrew : |w * (2 * u) - w * (2 * v)| = 2 * |u - v| * |w| := by
    have h1 : w * (2 * u) - w * (2 * v) = 2 * (u - v) * w := by ring
    rw [h1, abs_mul, abs_mul, abs_of_pos (zero_lt_two (α := ℝ))]
  rw [hrew]

private lemma quadCounterexample_iter_bounds (k : ℕ) :
    0 < scalarModifiedNewtonIter quadCounterexampleFn (11 / 5) (11 / 10) k - 1 ∧
      scalarModifiedNewtonIter quadCounterexampleFn (11 / 5) (11 / 10) k - 1 ≤ 1 / 10 := by
  induction k with
  | zero =>
    rw [scalarModifiedNewtonIter_zero]
    constructor <;> norm_num
  | succ k ih =>
    set y : ℝ := scalarModifiedNewtonIter quadCounterexampleFn (11 / 5) (11 / 10) k
    have hstep :
        scalarModifiedNewtonIter quadCounterexampleFn (11 / 5) (11 / 10) (k + 1) - 1 =
          (y - 1) * ((6 / 5 - y) / (11 / 5)) := by
      rw [scalarModifiedNewtonIter_succ, scalarModifiedNewtonStep_apply]
      change (y - (y ^ 2 - 1) / (11 / 5)) - 1 = (y - 1) * ((6 / 5 - y) / (11 / 5))
      ring
    rw [hstep]
    have hy_gt : 1 < y := by linarith [ih.1]
    have hy_le : y ≤ 11 / 10 := by linarith [ih.2]
    have hfac_ge : (1 / 22 : ℝ) ≤ (6 / 5 - y) / (11 / 5) := by linarith
    have hfac_le : (6 / 5 - y) / (11 / 5) ≤ 1 / 11 := by linarith
    refine ⟨mul_pos ih.1 (by linarith), ?_⟩
    calc
      (y - 1) * ((6 / 5 - y) / (11 / 5))
          ≤ (y - 1) * (1 / 11) := mul_le_mul_of_nonneg_left hfac_le ih.1.le
      _ ≤ (1 / 10) * (1 / 11) := by linarith
      _ ≤ 1 / 10 := by norm_num

private lemma quadCounterexample_iter_lower_step (k : ℕ) :
    (1 / 22 : ℝ) *
        (scalarModifiedNewtonIter quadCounterexampleFn (11 / 5) (11 / 10) k - 1) ≤
      scalarModifiedNewtonIter quadCounterexampleFn (11 / 5) (11 / 10) (k + 1) - 1 := by
  set y : ℝ := scalarModifiedNewtonIter quadCounterexampleFn (11 / 5) (11 / 10) k
  have hbounds := quadCounterexample_iter_bounds k
  have hy_le : y ≤ 11 / 10 := by linarith [hbounds.2]
  have hstep :
      scalarModifiedNewtonIter quadCounterexampleFn (11 / 5) (11 / 10) (k + 1) - 1 =
        (y - 1) * ((6 / 5 - y) / (11 / 5)) := by
    rw [scalarModifiedNewtonIter_succ, scalarModifiedNewtonStep_apply]
    change (y - (y ^ 2 - 1) / (11 / 5)) - 1 = (y - 1) * ((6 / 5 - y) / (11 / 5))
    ring
  rw [hstep]
  have hfac_ge : (1 / 22 : ℝ) ≤ (6 / 5 - y) / (11 / 5) := by linarith
  calc
    (1 / 22 : ℝ) * (y - 1) = (y - 1) * (1 / 22) := mul_comm _ _
    _ ≤ (y - 1) * ((6 / 5 - y) / (11 / 5)) :=
          mul_le_mul_of_nonneg_left hfac_ge hbounds.1.le

/-- **Counterexample to unamended Corollary 3.2(b) (`arXiv:2608.22060v1`, Subsection 3.1)**:
For `f(x) = x ^ 2 - 1` on `U = ℝ` starting at `x₀ = 11 / 10` with Lipschitz constant `C = 2`:
1. Every hypothesis of Theorem 3.1 holds (`h = 21 / 242 ≤ 1 / 4`, `closedBall x₀ δ ⊆ univ`),
2. `α = 1` is the unique root of `f` in `closedBall x₀ δ`,
3. The modified Newton sequence `x_k` converges to `1` Q-linearly, yet does **not** converge
   with `q`-order at least `2` (`¬ ConvergesWithQOrderAtLeast ... 1 2`) and does **not** converge
   Q-superlinearly (`¬ Optimization.ConvergesQSuperlinearlyTo ... 1`). -/
theorem modifiedNewton_not_always_quadratic_counterexample :
    ∃ (f : ℝ → ℝ) (x₀ : ℝ) (J₀ : ℝ ≃L[ℝ] ℝ) (C : NNReal) (α : ℝ),
      IsOpen (univ : Set ℝ) ∧
      x₀ ∈ (univ : Set ℝ) ∧
      DifferentiableOn ℝ f univ ∧
      LipschitzOnWith C (fderiv ℝ f) univ ∧
      fderiv ℝ f x₀ = (J₀ : ℝ →L[ℝ] ℝ) ∧
      modifiedNewtonParam (C : ℝ) J₀ f x₀ ≤ 1 / 4 ∧
      closedBall x₀ (modifiedNewtonRadius (C : ℝ) J₀ f x₀) ⊆ univ ∧
      α ∈ closedBall x₀ (modifiedNewtonRadius (C : ℝ) J₀ f x₀) ∧
      f α = 0 ∧
      Tendsto (modifiedNewtonIter J₀ f x₀) atTop (𝓝 α) ∧
      ¬ ConvergesWithQOrderAtLeast (modifiedNewtonIter J₀ f x₀) α 2 ∧
      ¬ Optimization.ConvergesQSuperlinearlyTo (modifiedNewtonIter J₀ f x₀) α := by
  let J₀ : ℝ ≃L[ℝ] ℝ := scalarScaleEquiv (11 / 5) (by norm_num)
  refine ⟨quadCounterexampleFn, 11 / 10, J₀, 2, 1, isOpen_univ, mem_univ _,
    fun x _ ↦ (hasDerivAt_quadCounterexampleFn x).differentiableAt.differentiableWithinAt,
    lipschitzWith_fderiv_quadCounterexampleFn.lipschitzOnWith, ?_, ?_, subset_univ _, ?_,
    by norm_num [quadCounterexampleFn], ?_, ?_, ?_⟩
  · ext
    rw [fderiv_quadCounterexampleFn]
    simp [J₀, scalarScaleEquiv_apply]
    ring
  · have hM : modifiedNewtonInvNorm J₀ = 5 / 11 := by
      rw [modifiedNewtonInvNorm_def, norm_scalarScaleEquiv_symm]
      norm_num
    have hη : modifiedNewtonInitStepNorm J₀ quadCounterexampleFn (11 / 10) = 21 / 220 := by
      rw [modifiedNewtonInitStepNorm_def]
      simp only [J₀, scalarScaleEquiv_symm_apply, quadCounterexampleFn, Real.norm_eq_abs]
      norm_num
    rw [modifiedNewtonParam_def, hM, hη]
    norm_num
  · have hM : modifiedNewtonInvNorm J₀ = 5 / 11 := by
      rw [modifiedNewtonInvNorm_def, norm_scalarScaleEquiv_symm]
      norm_num
    have hη : modifiedNewtonInitStepNorm J₀ quadCounterexampleFn (11 / 10) = 21 / 220 := by
      rw [modifiedNewtonInitStepNorm_def]
      simp only [J₀, scalarScaleEquiv_symm_apply, quadCounterexampleFn, Real.norm_eq_abs]
      norm_num
    have hh : modifiedNewtonParam (2 : ℝ) J₀ quadCounterexampleFn (11 / 10) ≤ 1 / 4 := by
      rw [modifiedNewtonParam_def, hM, hη]
      norm_num
    have hsqrt : Real.sqrt (1 - 4 * modifiedNewtonParam (2 : ℝ) J₀ quadCounterexampleFn (11 / 10))
        < 9 / 11 := by
      have hp : modifiedNewtonParam (2 : ℝ) J₀ quadCounterexampleFn (11 / 10) = 21 / 242 := by
        rw [modifiedNewtonParam_def, hM, hη]
        norm_num
      rw [hp]
      have h79 : (1 - 4 * (21 / 242 : ℝ)) < (9 / 11 : ℝ) ^ 2 := by norm_num
      calc
        Real.sqrt (1 - 4 * (21 / 242 : ℝ)) < Real.sqrt ((9 / 11 : ℝ) ^ 2) :=
          Real.sqrt_lt_sqrt (by norm_num) h79
        _ = 9 / 11 := Real.sqrt_sq (by norm_num)
    have hδ_gt :
        (1 / 10 : ℝ) < modifiedNewtonRadius (2 : ℝ) J₀ quadCounterexampleFn (11 / 10) := by
      rw [modifiedNewtonRadius_eq_rationalized hh, hη]
      set hval := modifiedNewtonParam (2 : ℝ) J₀ quadCounterexampleFn (11 / 10)
      have hs0 : 0 ≤ Real.sqrt (1 - 4 * hval) := Real.sqrt_nonneg _
      have hfrac : (11 / 10 : ℝ) < 2 / (1 + Real.sqrt (1 - 4 * hval)) := by
        rw [lt_div_iff₀ (by linarith)]
        linarith
      calc
        (1 / 10 : ℝ) < (21 / 220) * (11 / 10) := by norm_num
        _ < (21 / 220) * (2 / (1 + Real.sqrt (1 - 4 * hval))) :=
            mul_lt_mul_of_pos_left hfrac (by norm_num)
    rw [mem_closedBall_iff_norm, Real.norm_eq_abs]
    have habs : |(1 : ℝ) - 11 / 10| = 1 / 10 := by norm_num
    norm_num at habs hδ_gt ⊢
    linarith
  · have hiter : modifiedNewtonIter J₀ quadCounterexampleFn (11 / 10) =
        scalarModifiedNewtonIter quadCounterexampleFn (11 / 5) (11 / 10) := by
      ext k
      exact (scalarModifiedNewtonIter_eq_modifiedNewtonIter quadCounterexampleFn (11 / 5)
        (by norm_num) (11 / 10) k).symm
    have hM : modifiedNewtonInvNorm J₀ = 5 / 11 := by
      rw [modifiedNewtonInvNorm_def, norm_scalarScaleEquiv_symm]
      norm_num
    have hη : modifiedNewtonInitStepNorm J₀ quadCounterexampleFn (11 / 10) = 21 / 220 := by
      rw [modifiedNewtonInitStepNorm_def]
      simp only [J₀, scalarScaleEquiv_symm_apply, quadCounterexampleFn, Real.norm_eq_abs]
      norm_num
    have hh : modifiedNewtonParam (2 : ℝ) J₀ quadCounterexampleFn (11 / 10) ≤ 1 / 4 := by
      rw [modifiedNewtonParam_def, hM, hη]
      norm_num
    have hδ_gt :
        (1 / 10 : ℝ) < modifiedNewtonRadius (2 : ℝ) J₀ quadCounterexampleFn (11 / 10) := by
      rw [modifiedNewtonRadius_eq_rationalized hh, hη]
      set hval := modifiedNewtonParam (2 : ℝ) J₀ quadCounterexampleFn (11 / 10)
      have hs0 : 0 ≤ Real.sqrt (1 - 4 * hval) := Real.sqrt_nonneg _
      have hp : hval = 21 / 242 := by
        simp only [hval, modifiedNewtonParam_def, hM, hη]
        norm_num
      have hsqrt : Real.sqrt (1 - 4 * hval) < 9 / 11 := by
        rw [hp]
        calc
          Real.sqrt (1 - 4 * (21 / 242 : ℝ)) < Real.sqrt ((9 / 11 : ℝ) ^ 2) :=
            Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
          _ = 9 / 11 := Real.sqrt_sq (by norm_num)
      have hfrac : (11 / 10 : ℝ) < 2 / (1 + Real.sqrt (1 - 4 * hval)) := by
        rw [lt_div_iff₀ (by linarith)]
        linarith
      calc
        (1 / 10 : ℝ) < (21 / 220) * (11 / 10) := by norm_num
        _ < (21 / 220) * (2 / (1 + Real.sqrt (1 - 4 * hval))) :=
            mul_lt_mul_of_pos_left hfrac (by norm_num)
    have h1_mem :
        (1 : ℝ) ∈ closedBall (11 / 10)
          (modifiedNewtonRadius (2 : ℝ) J₀ quadCounterexampleFn (11 / 10)) := by
      rw [mem_closedBall_iff_norm, Real.norm_eq_abs]
      have habs : |(1 : ℝ) - 11 / 10| = 1 / 10 := by norm_num
      linarith
    exact (modifiedNewton_existsUnique_and_tendsto isOpen_univ (mem_univ _)
      (fun x _ ↦ (hasDerivAt_quadCounterexampleFn x).differentiableAt.differentiableWithinAt)
      lipschitzWith_fderiv_quadCounterexampleFn.lipschitzOnWith
      (by ext; rw [fderiv_quadCounterexampleFn]; simp [J₀, scalarScaleEquiv_apply]; ring)
      hh (subset_univ _)).2 1 h1_mem (by norm_num [quadCounterexampleFn])
  · intro hq2
    have hiter : modifiedNewtonIter J₀ quadCounterexampleFn (11 / 10) =
        scalarModifiedNewtonIter quadCounterexampleFn (11 / 5) (11 / 10) := by
      ext k
      exact (scalarModifiedNewtonIter_eq_modifiedNewtonIter quadCounterexampleFn (11 / 5)
        (by norm_num) (11 / 10) k).symm
    rw [hiter] at hq2
    rcases hq2 with ⟨htend, c, hc, K, hK⟩
    have hlow : ∀ k : ℕ, K ≤ k →
        (1 / 22 : ℝ) ≤
          c * (scalarModifiedNewtonIter quadCounterexampleFn (11 / 5) (11 / 10) k - 1) := by
      intro k hk
      have hb := quadCounterexample_iter_bounds k
      have hk_ineq := hK k hk
      simp only [Real.norm_eq_abs, Real.rpow_two, abs_of_pos hb.1,
        abs_of_pos (quadCounterexample_iter_bounds (k + 1)).1] at hk_ineq
      have hstep := quadCounterexample_iter_lower_step k
      have hmul : (1 / 22 : ℝ) *
          (scalarModifiedNewtonIter quadCounterexampleFn (11 / 5) (11 / 10) k - 1) ≤
          (c * (scalarModifiedNewtonIter quadCounterexampleFn (11 / 5) (11 / 10) k - 1)) *
            (scalarModifiedNewtonIter quadCounterexampleFn (11 / 5) (11 / 10) k - 1) := by
        calc
          (1 / 22 : ℝ) *
              (scalarModifiedNewtonIter quadCounterexampleFn (11 / 5) (11 / 10) k - 1)
              ≤ scalarModifiedNewtonIter quadCounterexampleFn (11 / 5) (11 / 10) (k + 1) - 1 :=
                hstep
          _ ≤ c * (scalarModifiedNewtonIter quadCounterexampleFn (11 / 5) (11 / 10) k - 1) ^ 2 :=
              hk_ineq
          _ = (c * (scalarModifiedNewtonIter quadCounterexampleFn (11 / 5) (11 / 10) k - 1)) *
                (scalarModifiedNewtonIter quadCounterexampleFn (11 / 5) (11 / 10) k - 1) := by ring
      exact le_of_mul_le_mul_right hmul hb.1
    have htend_zero :
        Tendsto (fun k : ℕ ↦
            c * (scalarModifiedNewtonIter quadCounterexampleFn (11 / 5) (11 / 10) k - 1))
          atTop (𝓝 0) := by
      simpa using (htend.sub_const (1 : ℝ)).const_mul c
    have hcontra : (1 / 22 : ℝ) ≤ 0 :=
      ge_of_tendsto htend_zero (eventually_atTop.mpr ⟨K, hlow⟩)
    norm_num at hcontra
  · intro hsup
    have hiter : modifiedNewtonIter J₀ quadCounterexampleFn (11 / 10) =
        scalarModifiedNewtonIter quadCounterexampleFn (11 / 5) (11 / 10) := by
      ext k
      exact (scalarModifiedNewtonIter_eq_modifiedNewtonIter quadCounterexampleFn (11 / 5)
        (by norm_num) (11 / 10) k).symm
    rw [hiter] at hsup
    have hlin := hsup.convergesQLinearlyTo (r := 1 / 44) (by norm_num) (by norm_num)
    rcases eventually_atTop.mp hlin.2.2 with ⟨K, hK⟩
    have hK' := hK K le_rfl
    have hb := quadCounterexample_iter_bounds K
    simp only [dist_eq_norm, Real.norm_eq_abs, abs_of_pos hb.1,
      abs_of_pos (quadCounterexample_iter_bounds (K + 1)).1] at hK'
    have hstep := quadCounterexample_iter_lower_step K
    linarith [hb.1]

end Counterexample

end Papers.arxiv_2608_22060
