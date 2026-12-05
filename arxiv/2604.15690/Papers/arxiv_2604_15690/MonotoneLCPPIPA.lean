module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiguang Yu, "Optimization Workshop Notes for Mathematical Programming with Equilibrium Constraints
Algorithms: Penalty Interior-Point, Implicit-Programming, and Piecewise SQP", arXiv:2604.15690
(v1, 2026-04-17), https://arxiv.org/abs/2604.15690v1. Original paper copyright (c) 2026 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Papers.arxiv_2604_15690.Defs

import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Monotone-LCP Variant of PIPA for MPECs

Formalization of Section 4, Practice T/F (iv), and Computational Problem 2 of Jiguang Yu's MPEC
workshop notes (`ch6ed2.tex`, `arXiv:2604.15690v1`):

1. **LCP-PIPA QP direction subproblem (`\eqref{eq:lcp-qp}`, Subsection 4.2)**: partial gradients
   `lcpPIPAObjGradX`/`Y`, feasibility `IsLCPPIPAQPFeasible`, quadratic objective `lcpPIPAQPObj`,
   optimality `IsLCPPIPAQPSubproblemOpt`, and unique solvability of both the lower-level step
   under `Complementarity.IsMonotoneMatrix P.MMat` and the full QP under `Q.PosDef`.
2. **Exact affine residual decay & synchronized complementarity control (Subsections 4.2–4.3,
   T/F (iv))**: linear residual decay `r(u + τ d) = (1 - τ) r(u)`, `HasLimitedCompDecrease`,
   strict positivity of complementarity for all `τ < 1` (refuting T/F (iv)), and residual-to-gap
   ratio contraction.
3. **Explicit quadratic arc identities & step-size bounds (Subsection 4.4)**: Hadamard arc
   expansion, centered Hadamard and dot-product arc identities, scalar quadratic equivalences for
   limited complementarity decrease and centrality, exact quadratic expansion of `P.phi`, and
   explicit positive threshold `τ_bar ∈ (0, 1]` preserving all invariants simultaneously.
4. **Penalty dichotomy, stationarity extraction, & Computational Problem 2 (Subsection 4.5,
   Section 7.2 Problem 2)**: unbounded vs. bounded penalty convergence (`P.phi → 0`, `dx → 0`,
   feasible cluster points, and variational stationarity under strict complementarity & nonsingular
   active block), plus complete verification and exact solution of `compProblem2LCP`.

## Main declarations

- `lcpPIPAObjGradX`, `lcpPIPAObjGradY`, `lcpPIPAObjGrad_dotProduct_eq_fderiv`,
  `IsLCPPIPAQPFeasible`, `lcpPIPAQPObj`, `lcpPIPAQPObj_eq_qpObj_add`,
  `IsLCPPIPAQPSubproblemOpt`, `existsUnique_lcpPIPALowerStep_of_isMonotoneMatrix`,
  `existsUnique_isLCPPIPAQPSubproblemOpt_of_posDef`.
- `residual_add_smul_eq_sub_smul`, `euclidNorm_residual_add_smul`, `HasLimitedCompDecrease`,
  `dotProduct_pos_of_hasLimitedCompDecrease`,
  `residual_eq_zero_of_comp_eq_zero_of_hasLimitedCompDecrease`,
  `euclidNorm_residual_div_dotProduct_le_of_hasLimitedCompDecrease`.
- `hadamard_add_smul`, `hadamard_add_smul_of_comp_linear`,
  `dotProduct_add_smul_of_comp_linear`, `hasLimitedCompDecrease_iff_quadratic`,
  `isCentral_add_smul_iff_quadratic`, `phi_add_smul_centered_eq`,
  `exists_lcpPIPA_explicit_step_bound`, `exists_lcpPIPA_merit_lineSearch_step`.
- `tendsto_phi_zero_of_penalty_unbounded`, `tendsto_phi_zero_and_dx_zero_of_bounded_penalty`,
  `isUnit_det_diagonal_add_diagonal_mul_of_strictComp`, `isStationary_of_inactive_stepBound`,
  `compProblem2LCP_qp0_setup_and_opt`.

## Source correspondence

Anchored to `ch6ed2.tex` (`arXiv:2604.15690v1`):
- `\label{eq:lcp-mpec}`, `\label{eq:lcp-qp}` (Subsections 4.1–4.2): `lcpPIPAObjGradX`/`Y`,
  `IsLCPPIPAQPFeasible`, `lcpPIPAQPObj`, `IsLCPPIPAQPSubproblemOpt`,
  `existsUnique_lcpPIPALowerStep_of_isMonotoneMatrix`,
  `existsUnique_isLCPPIPAQPSubproblemOpt_of_posDef`.
- Subsections 4.2–4.3 & Section 7.1 T/F (iv): `residual_add_smul_eq_sub_smul`,
  `HasLimitedCompDecrease`, `dotProduct_pos_of_hasLimitedCompDecrease`,
  `residual_eq_zero_of_comp_eq_zero_of_hasLimitedCompDecrease`.
- Subsection 4.4: `hadamard_add_smul`, `hadamard_add_smul_of_comp_linear`,
  `dotProduct_add_smul_of_comp_linear`, `hasLimitedCompDecrease_iff_quadratic`,
  `isCentral_add_smul_iff_quadratic`, `phi_add_smul_centered_eq`,
  `exists_lcpPIPA_explicit_step_bound`.
- Subsection 4.5 & Section 7.2 Computational Problem 2:
  `tendsto_phi_zero_of_penalty_unbounded`, `tendsto_phi_zero_and_dx_zero_of_bounded_penalty`,
  `varIneq_of_isLCPPIPAQPSubproblemOpt_inactive`, `isStationary_of_inactive_stepBound`,
  `compProblem2LCP_qp0_setup_and_opt`.

## Formalization Notes

None.
-/
@[expose] public section
open Filter Matrix Set
open scoped Topology BigOperators
namespace Papers.arxiv_2604_15690

/-! ### 1. LCP-PIPA Direction Subproblem and Unique Solvability -/

section DirectionSubproblem
variable {n m k : ℕ} (P : LCPMPECProblem n m k)

/-- Partial gradient `∇_x f(x, y)` computed via `fderiv ℝ`. -/
noncomputable def lcpPIPAObjGradX (x : Fin n → ℝ) (y : Fin m → ℝ) : Fin n → ℝ :=
  fun i ↦ fderiv ℝ (fun x' ↦ P.obj x' y) x (Pi.single i 1)
theorem lcpPIPAObjGradX_def (x : Fin n → ℝ) (y : Fin m → ℝ) :
    lcpPIPAObjGradX P x y = fun i ↦ fderiv ℝ (fun x' ↦ P.obj x' y) x (Pi.single i 1) := rfl
@[simp, grind =] theorem lcpPIPAObjGradX_apply (x : Fin n → ℝ) (y : Fin m → ℝ) (i : Fin n) :
    lcpPIPAObjGradX P x y i = fderiv ℝ (fun x' ↦ P.obj x' y) x (Pi.single i 1) := rfl

/-- Partial gradient `∇_y f(x, y)` computed via `fderiv ℝ`. -/
noncomputable def lcpPIPAObjGradY (x : Fin n → ℝ) (y : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ fderiv ℝ (fun y' ↦ P.obj x y') y (Pi.single i 1)
theorem lcpPIPAObjGradY_def (x : Fin n → ℝ) (y : Fin m → ℝ) :
    lcpPIPAObjGradY P x y = fun i ↦ fderiv ℝ (fun y' ↦ P.obj x y') y (Pi.single i 1) := rfl
@[simp, grind =] theorem lcpPIPAObjGradY_apply (x : Fin n → ℝ) (y : Fin m → ℝ) (i : Fin m) :
    lcpPIPAObjGradY P x y i = fderiv ℝ (fun y' ↦ P.obj x y') y (Pi.single i 1) := rfl

private lemma lcpGradVec_dotProduct_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : (ι → ℝ) →L[ℝ] ℝ) (v : ι → ℝ) : (fun i ↦ L (Pi.single i 1)) ⬝ᵥ v = L v := by
  have hv : v = ∑ i : ι, v i • Pi.single i (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  rw [map_sum]; simp [dotProduct, map_smul, mul_comm]

/-- Exact decomposition of the joint directional derivative of `P.obj` into `lcpPIPAObjGradX/Y`. -/
theorem lcpPIPAObjGrad_dotProduct_eq_fderiv {x : Fin n → ℝ} {y : Fin m → ℝ}
    (hf : DifferentiableAt ℝ (fun u : (Fin n → ℝ) × (Fin m → ℝ) ↦ P.obj u.1 u.2) (x, y))
    (dx : Fin n → ℝ) (dy : Fin m → ℝ) :
    lcpPIPAObjGradX P x y ⬝ᵥ dx + lcpPIPAObjGradY P x y ⬝ᵥ dy =
      fderiv ℝ (fun u : (Fin n → ℝ) × (Fin m → ℝ) ↦ P.obj u.1 u.2) (x, y) (dx, dy) := by
  rw [lcpPIPAObjGradX_def, lcpPIPAObjGradY_def, lcpGradVec_dotProduct_eq, lcpGradVec_dotProduct_eq]
  have hD := hf.hasFDerivAt
  have h1' : HasFDerivAt (fun x' : Fin n → ℝ ↦ (x', y))
      ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod (0 : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ))) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
  have h2' : HasFDerivAt (fun y' : Fin m → ℝ ↦ (x, y'))
      ((0 : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)).prod (ContinuousLinearMap.id ℝ (Fin m → ℝ))) y :=
    (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)
  have h1 : HasFDerivAt (fun x' : Fin n → ℝ ↦ P.obj x' y)
      ((fderiv ℝ (fun u : (Fin n → ℝ) × (Fin m → ℝ) ↦ P.obj u.1 u.2) (x, y)).comp
        ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod (0 : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)))) x :=
    by simpa only [Function.comp_def] using hD.comp x h1'
  have h2 : HasFDerivAt (fun y' : Fin m → ℝ ↦ P.obj x y')
      ((fderiv ℝ (fun u : (Fin n → ℝ) × (Fin m → ℝ) ↦ P.obj u.1 u.2) (x, y)).comp
        ((0 : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)).prod (ContinuousLinearMap.id ℝ (Fin m → ℝ)))) y :=
    by simpa only [Function.comp_def] using hD.comp y h2'
  rw [h1.fderiv, h2.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply]
  rw [← map_add]; congr 1; ext <;> simp

/-- Feasibility predicate for the LCP-PIPA QP direction subproblem `\eqref{eq:lcp-qp}`. -/
noncomputable def IsLCPPIPAQPFeasible
    (x : Fin n → ℝ) (y w : Fin m → ℝ) (c σ : ℝ)
    (dx : Fin n → ℝ) (dy dw : Fin m → ℝ) : Prop :=
  x + dx ∈ P.upperSet ∧
    diagonal w *ᵥ dy + diagonal y *ᵥ dw =
      -(fun i ↦ y i * w i) + (σ * avgCompProduct y w) • (fun _ ↦ 1) ∧
    P.NMat *ᵥ dx + P.MMat *ᵥ dy - dw = -P.residual x y w ∧
    euclidNorm dx ^ 2 ≤ c * P.phi x y w
theorem isLCPPIPAQPFeasible_def (x : Fin n → ℝ) (y w : Fin m → ℝ) (c σ : ℝ)
    (dx : Fin n → ℝ) (dy dw : Fin m → ℝ) : IsLCPPIPAQPFeasible P x y w c σ dx dy dw ↔
      x + dx ∈ P.upperSet ∧ diagonal w *ᵥ dy + diagonal y *ᵥ dw =
        -(fun i ↦ y i * w i) + (σ * avgCompProduct y w) • (fun _ ↦ 1) ∧
      P.NMat *ᵥ dx + P.MMat *ᵥ dy - dw = -P.residual x y w ∧
      euclidNorm dx ^ 2 ≤ c * P.phi x y w := Iff.rfl
@[simp, grind =] theorem isLCPPIPAQPFeasible_iff {x : Fin n → ℝ} {y w : Fin m → ℝ} {c σ : ℝ}
    {dx : Fin n → ℝ} {dy dw : Fin m → ℝ} : IsLCPPIPAQPFeasible P x y w c σ dx dy dw ↔
      x + dx ∈ P.upperSet ∧ diagonal w *ᵥ dy + diagonal y *ᵥ dw =
        -(fun i ↦ y i * w i) + (σ * avgCompProduct y w) • (fun _ ↦ 1) ∧
      P.NMat *ᵥ dx + P.MMat *ᵥ dy - dw = -P.residual x y w ∧
      euclidNorm dx ^ 2 ≤ c * P.phi x y w := Iff.rfl

section FeasibleProjections
variable {P} {x : Fin n → ℝ} {y w : Fin m → ℝ} {c σ : ℝ} {dx : Fin n → ℝ} {dy dw : Fin m → ℝ}
theorem IsLCPPIPAQPFeasible.upper_mem (h : IsLCPPIPAQPFeasible P x y w c σ dx dy dw) :
    x + dx ∈ P.upperSet := h.1
theorem IsLCPPIPAQPFeasible.comp_linear (h : IsLCPPIPAQPFeasible P x y w c σ dx dy dw) :
    diagonal w *ᵥ dy + diagonal y *ᵥ dw =
      -(fun i ↦ y i * w i) + (σ * avgCompProduct y w) • (fun _ ↦ 1) := h.2.1
theorem IsLCPPIPAQPFeasible.comp_apply (h : IsLCPPIPAQPFeasible P x y w c σ dx dy dw)
    (i : Fin m) : w i * dy i + y i * dw i = -(y i * w i) + σ * avgCompProduct y w := by
  simpa [mulVec_diagonal] using congrFun h.comp_linear i
theorem IsLCPPIPAQPFeasible.eq_linear (h : IsLCPPIPAQPFeasible P x y w c σ dx dy dw) :
    P.NMat *ᵥ dx + P.MMat *ᵥ dy - dw = -P.residual x y w := h.2.2.1
theorem IsLCPPIPAQPFeasible.step_sq_le (h : IsLCPPIPAQPFeasible P x y w c σ dx dy dw) :
    euclidNorm dx ^ 2 ≤ c * P.phi x y w := h.2.2.2
end FeasibleProjections

/-- Objective function of the LCP-PIPA QP subproblem `\eqref{eq:lcp-qp}`. -/
noncomputable def lcpPIPAQPObj (x : Fin n → ℝ) (y : Fin m → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (dx : Fin n → ℝ) (dy : Fin m → ℝ) : ℝ :=
  lcpPIPAObjGradX P x y ⬝ᵥ dx + lcpPIPAObjGradY P x y ⬝ᵥ dy + (1 / 2 : ℝ) * (dx ⬝ᵥ (Q *ᵥ dx))
theorem lcpPIPAQPObj_def (x : Fin n → ℝ) (y : Fin m → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (dx : Fin n → ℝ) (dy : Fin m → ℝ) :
    lcpPIPAQPObj P x y Q dx dy = lcpPIPAObjGradX P x y ⬝ᵥ dx + lcpPIPAObjGradY P x y ⬝ᵥ dy +
      (1 / 2 : ℝ) * (dx ⬝ᵥ (Q *ᵥ dx)) := rfl
@[simp, grind =] theorem lcpPIPAQPObj_apply (x : Fin n → ℝ) (y : Fin m → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (dx : Fin n → ℝ) (dy : Fin m → ℝ) :
    lcpPIPAQPObj P x y Q dx dy = lcpPIPAObjGradX P x y ⬝ᵥ dx + lcpPIPAObjGradY P x y ⬝ᵥ dy +
      (1 / 2 : ℝ) * (dx ⬝ᵥ (Q *ᵥ dx)) := rfl
/-- Connection between `lcpPIPAQPObj` and `Optimization.qpObj` in the `dx` variable. -/
theorem lcpPIPAQPObj_eq_qpObj_add (x : Fin n → ℝ) (y : Fin m → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (dx : Fin n → ℝ) (dy : Fin m → ℝ) :
    lcpPIPAQPObj P x y Q dx dy =
      Optimization.qpObj Q (lcpPIPAObjGradX P x y) dx + lcpPIPAObjGradY P x y ⬝ᵥ dy := by
  rw [lcpPIPAQPObj_apply, Optimization.qpObj_def]; ring

/-- Optimality predicate for the LCP-PIPA QP direction subproblem `\eqref{eq:lcp-qp}`. -/
noncomputable def IsLCPPIPAQPSubproblemOpt (x : Fin n → ℝ) (y w : Fin m → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c σ : ℝ) (dx : Fin n → ℝ) (dy dw : Fin m → ℝ) : Prop :=
  IsLCPPIPAQPFeasible P x y w c σ dx dy dw ∧
    ∀ dx' dy' dw', IsLCPPIPAQPFeasible P x y w c σ dx' dy' dw' →
      lcpPIPAQPObj P x y Q dx dy ≤ lcpPIPAQPObj P x y Q dx' dy'
theorem isLCPPIPAQPSubproblemOpt_def (x : Fin n → ℝ) (y w : Fin m → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c σ : ℝ) (dx : Fin n → ℝ) (dy dw : Fin m → ℝ) :
    IsLCPPIPAQPSubproblemOpt P x y w Q c σ dx dy dw ↔
      IsLCPPIPAQPFeasible P x y w c σ dx dy dw ∧
        ∀ dx' dy' dw', IsLCPPIPAQPFeasible P x y w c σ dx' dy' dw' →
          lcpPIPAQPObj P x y Q dx dy ≤ lcpPIPAQPObj P x y Q dx' dy' := Iff.rfl
@[simp, grind =] theorem isLCPPIPAQPSubproblemOpt_iff {x : Fin n → ℝ} {y w : Fin m → ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {c σ : ℝ} {dx : Fin n → ℝ} {dy dw : Fin m → ℝ} :
    IsLCPPIPAQPSubproblemOpt P x y w Q c σ dx dy dw ↔
      IsLCPPIPAQPFeasible P x y w c σ dx dy dw ∧
        ∀ dx' dy' dw', IsLCPPIPAQPFeasible P x y w c σ dx' dy' dw' →
          lcpPIPAQPObj P x y Q dx dy ≤ lcpPIPAQPObj P x y Q dx' dy' := Iff.rfl
section OptProjections
variable {P} {x : Fin n → ℝ} {y w : Fin m → ℝ} {Q : Matrix (Fin n) (Fin n) ℝ} {c σ : ℝ}
  {dx : Fin n → ℝ} {dy dw : Fin m → ℝ}
theorem IsLCPPIPAQPSubproblemOpt.feasible
    (h : IsLCPPIPAQPSubproblemOpt P x y w Q c σ dx dy dw) :
    IsLCPPIPAQPFeasible P x y w c σ dx dy dw := h.1
theorem IsLCPPIPAQPSubproblemOpt.le_of_feasible
    (h : IsLCPPIPAQPSubproblemOpt P x y w Q c σ dx dy dw)
    {dx' : Fin n → ℝ} {dy' dw' : Fin m → ℝ} (h' : IsLCPPIPAQPFeasible P x y w c σ dx' dy' dw') :
    lcpPIPAQPObj P x y Q dx dy ≤ lcpPIPAQPObj P x y Q dx' dy' := h.2 dx' dy' dw' h'
end OptProjections

private lemma lcpPIPA_lowerEq_iff_lcpSearchDir (x : Fin n → ℝ) (y w : Fin m → ℝ) (σ : ℝ)
    (dy dw : Fin m → ℝ) (dx_u : Fin n → ℝ) :
    (diagonal w *ᵥ dy + diagonal y *ᵥ dw =
        -(fun i ↦ y i * w i) + (σ * avgCompProduct y w) • (fun _ ↦ 1) ∧
      P.NMat *ᵥ dx_u + P.MMat *ᵥ dy - dw = -P.residual x y w) ↔
      (P.MMat *ᵥ dy = dw - (P.NMat *ᵥ dx_u + P.residual x y w) ∧
        ∀ i, w i * dy i + y i * (dw - (P.NMat *ᵥ dx_u + P.residual x y w)) i =
          -(y i * w i) + σ * avgCompProduct y w - y i * (P.NMat *ᵥ dx_u + P.residual x y w) i) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hdw : P.MMat *ᵥ dy = dw - (P.NMat *ᵥ dx_u + P.residual x y w) := by
      ext i; have hi := congrFun h2 i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply] at hi ⊢; linarith
    refine ⟨hdw, fun i ↦ ?_⟩
    have h1i : w i * dy i + y i * dw i = -(y i * w i) + σ * avgCompProduct y w := by
      simpa [mulVec_diagonal] using congrFun h1 i
    simp only [Pi.sub_apply]; linarith
  · rintro ⟨hM, hlin⟩
    refine ⟨?_, ?_⟩
    · ext i; have hi := hlin i; simp only [Pi.sub_apply] at hi
      simp only [mulVec_diagonal, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
        smul_eq_mul, mul_one]
      linarith
    · ext i; have hi := congrFun hM i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply] at hi ⊢; linarith

/-- **Unique lower-level step solvability**: when `Complementarity.IsMonotoneMatrix P.MMat` and
`IsInteriorComp y w`, every upper step `dx` uniquely determines `(dy, dw)` solving the two
lower-level equality constraints of `\eqref{eq:lcp-qp}`. -/
theorem existsUnique_lcpPIPALowerStep_of_isMonotoneMatrix
    {x : Fin n → ℝ} {y w : Fin m → ℝ} (σ : ℝ)
    (hM : Complementarity.IsMonotoneMatrix P.MMat) (hint : IsInteriorComp y w)
    (dx : Fin n → ℝ) :
    ∃! step : (Fin m → ℝ) × (Fin m → ℝ),
      diagonal w *ᵥ step.1 + diagonal y *ᵥ step.2 =
        -(fun i ↦ y i * w i) + (σ * avgCompProduct y w) • (fun _ ↦ 1) ∧
      P.NMat *ᵥ dx + P.MMat *ᵥ step.1 - step.2 = -P.residual x y w := by
  let b := P.NMat *ᵥ dx + P.residual x y w
  let a := fun i ↦ -(y i * w i) + σ * avgCompProduct y w - y i * b i
  let dy0 := Complementarity.lcpSearchDirX P.MMat y w a
  let ds0 := Complementarity.lcpSearchDirS P.MMat y w a
  have hspec := Complementarity.lcpSearchDir_spec hM hint.y_pos hint.w_pos a
  refine ⟨(dy0, ds0 + b), ?_, ?_⟩
  · refine (lcpPIPA_lowerEq_iff_lcpSearchDir P x y w σ dy0 (ds0 + b) dx).mpr ⟨?_, ?_⟩
    · simp [b, ds0, dy0, Complementarity.lcpSearchDirS_def]
    · intro i; dsimp only [dy0, ds0, a, b]
      rw [add_sub_cancel_right]
      exact hspec.2 i
  · rintro ⟨dy, dw⟩ hstep
    obtain ⟨h1, h2⟩ := (lcpPIPA_lowerEq_iff_lcpSearchDir P x y w σ dy dw dx).mp hstep
    have h2' : ∀ i, w i * dy i + y i * (dw - (P.NMat *ᵥ dx + P.residual x y w)) i = a i := h2
    obtain ⟨hdy, hds⟩ := Complementarity.lcpSearchDir_eq_of_spec hM hint.y_pos hint.w_pos h1 h2'
    ext i
    · exact congrFun hdy i
    · have hi := congrFun hds i; simp only [Pi.sub_apply, Pi.add_apply] at hi
      dsimp only [ds0, b]; simp only [Pi.add_apply]; linarith

private lemma lcp_transpose_mulVec_dotProduct {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix κ ι ℝ) (v : κ → ℝ) (u : ι → ℝ) : (Aᵀ *ᵥ v) ⬝ᵥ u = v ⬝ᵥ (A *ᵥ u) := by
  rw [← vecMul_transpose, transpose_transpose, dotProduct_mulVec]

/-- **Unique solvability of the LCP-PIPA QP subproblem**: when `Q.PosDef`,
`Complementarity.IsMonotoneMatrix P.MMat`, `IsInteriorComp y w`, `x ∈ P.upperSet`, and `0 ≤ c`,
the LCP-PIPA QP `\eqref{eq:lcp-qp}` admits a unique optimal solution `(dx, dy, dw)`. -/
theorem existsUnique_isLCPPIPAQPSubproblemOpt_of_posDef
    {x : Fin n → ℝ} {y w : Fin m → ℝ} {Q : Matrix (Fin n) (Fin n) ℝ} {c σ : ℝ}
    (hQ : Q.PosDef) (hM : Complementarity.IsMonotoneMatrix P.MMat)
    (hint : IsInteriorComp y w) (hx : x ∈ P.upperSet) (hc : 0 ≤ c) :
    ∃! d : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ),
      IsLCPPIPAQPSubproblemOpt P x y w Q c σ d.1 d.2.1 d.2.2 := by
  let K := (diagonal w + diagonal y * P.MMat)⁻¹
  let a0 := -(fun i ↦ y i * w i) + (σ * avgCompProduct y w) • (fun _ ↦ 1) -
    diagonal y *ᵥ P.residual x y w
  let dy0 := K *ᵥ a0
  let L_y := -(K * diagonal y * P.NMat)
  let dyMap (dx : Fin n → ℝ) := dy0 + L_y *ᵥ dx
  let dwMap (dx : Fin n → ℝ) := P.MMat *ᵥ dyMap dx + P.NMat *ᵥ dx + P.residual x y w
  have hunit := Complementarity.isUnit_det_diagonal_add_diagonal_mul_of_isMonotoneMatrix
    hM hint.y_pos hint.w_pos
  have hdyMap_spec : ∀ dx,
      diagonal w *ᵥ dyMap dx + diagonal y *ᵥ dwMap dx =
        -(fun i ↦ y i * w i) + (σ * avgCompProduct y w) • (fun _ ↦ 1) ∧
      P.NMat *ᵥ dx + P.MMat *ᵥ dyMap dx - dwMap dx = -P.residual x y w := fun dx ↦ by
    have hK : (diagonal w + diagonal y * P.MMat) *ᵥ dyMap dx =
        a0 - diagonal y *ᵥ (P.NMat *ᵥ dx) := by
      have hdy_eq : dyMap dx = K *ᵥ (a0 - diagonal y *ᵥ (P.NMat *ᵥ dx)) := by
        dsimp only [dyMap, dy0, L_y]
        rw [sub_eq_add_neg, mulVec_add, mulVec_neg, neg_mulVec, mulVec_mulVec, mulVec_mulVec,
          Matrix.mul_assoc]
      rw [hdy_eq, mulVec_mulVec]; dsimp only [K]; rw [mul_nonsing_inv _ hunit, one_mulVec]
    refine ⟨?_, by ext i; simp [dwMap]; ring⟩
    ext i; have hKi := congrFun hK i
    simp only [add_mulVec, mulVec_diagonal, ← mulVec_mulVec, Pi.sub_apply, Pi.add_apply,
      Pi.neg_apply, Pi.smul_apply, smul_eq_mul, mul_one, a0] at hKi ⊢
    simp only [dwMap, Pi.add_apply]; linarith
  have huniq : ∀ dx dy dw,
      diagonal w *ᵥ dy + diagonal y *ᵥ dw =
        -(fun i ↦ y i * w i) + (σ * avgCompProduct y w) • (fun _ ↦ 1) →
      P.NMat *ᵥ dx + P.MMat *ᵥ dy - dw = -P.residual x y w →
      dy = dyMap dx ∧ dw = dwMap dx := fun dx dy dw h1 h2 ↦ by
    obtain ⟨_, _, hw_u⟩ := existsUnique_lcpPIPALowerStep_of_isMonotoneMatrix P σ hM hint dx
    have hstep := (hw_u (dy, dw) ⟨h1, h2⟩).trans (hw_u (dyMap dx, dwMap dx) (hdyMap_spec dx)).symm
    exact ⟨congrArg Prod.fst hstep, congrArg Prod.snd hstep⟩
  let g_eff : Fin n → ℝ := lcpPIPAObjGradX P x y + L_yᵀ *ᵥ lcpPIPAObjGradY P x y
  let c0 : ℝ := lcpPIPAObjGradY P x y ⬝ᵥ dy0
  have hobj_eq : ∀ dx : Fin n → ℝ,
      lcpPIPAQPObj P x y Q dx (dyMap dx) = Optimization.qpObj Q g_eff dx + c0 := fun dx ↦ by
    rw [lcpPIPAQPObj_apply, Optimization.qpObj_def]
    dsimp only [g_eff, c0]
    rw [show dyMap dx = dy0 + L_y *ᵥ dx from rfl, dotProduct_add, add_dotProduct,
      lcp_transpose_mulVec_dotProduct]
    ring
  let R : ℝ := c * P.phi x y w
  let S : Set (Fin n → ℝ) := {dx | x + dx ∈ P.upperSet ∧ euclidNorm dx ^ 2 ≤ R}
  have hR_nn : 0 ≤ R := mul_nonneg hc (P.phi_nonneg hint.y_nonneg hint.w_nonneg)
  have hS_comp : IsCompact S :=
    (isCompact_closedBall (0 : Fin n → ℝ) (Real.sqrt R)).of_isClosed_subset
      ((P.isClosed_upperSet.preimage (continuous_const.add continuous_id)).inter
        (isClosed_le (continuous_euclidNorm.pow 2) continuous_const)) fun dx hdx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg R)]
      intro i; have hsq : (dx i) ^ 2 ≤ euclidNorm dx ^ 2 := by
        rw [euclidNorm_sq]; simpa [dotProduct, sq] using Finset.single_le_sum
          (f := fun j : Fin n ↦ dx j * dx j) (fun j _ ↦ mul_self_nonneg (dx j)) (Finset.mem_univ i)
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (hsq.trans hdx.2)
  have hS_conv : Convex ℝ S := fun u hu v hv a b ha hb hab ↦ by
    refine ⟨?_, ?_⟩
    · have hcomb : x + (a • u + b • v) = a • (x + u) + b • (x + v) := by
        rw [smul_add, smul_add]; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have := congrArg (· * x i) hab; linarith
      rw [hcomb]; exact P.convex_upperSet hu.1 hv.1 ha hb hab
    · have htri : euclidNorm (a • u + b • v) ≤ a * euclidNorm u + b * euclidNorm v :=
        (euclidNorm_add_le _ _).trans <| by
          rw [euclidNorm_smul, euclidNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
      have hle_sqrt : a * euclidNorm u + b * euclidNorm v ≤ Real.sqrt R := by
        have h1 := mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hu.2) ha
        have h2 := mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hv.2) hb
        calc a * euclidNorm u + b * euclidNorm v
            ≤ a * Real.sqrt R + b * Real.sqrt R := add_le_add h1 h2
          _ = (a + b) * Real.sqrt R := by ring
          _ = Real.sqrt R := by rw [hab, one_mul]
      calc euclidNorm (a • u + b • v) ^ 2 ≤ Real.sqrt R ^ 2 :=
            pow_le_pow_left₀ (euclidNorm_nonneg _) (htri.trans hle_sqrt) 2
        _ = R := Real.sq_sqrt hR_nn
  obtain ⟨dxStar, hdxStarS, hdxStarMin⟩ := hS_comp.exists_isMinOn
    ⟨0, ⟨by simpa using hx, by simpa using hR_nn⟩⟩
    ((Optimization.continuous_qpObj Q g_eff).add continuous_const).continuousOn
  have hfeas_iff : ∀ dx dy dw, IsLCPPIPAQPFeasible P x y w c σ dx dy dw ↔
      dx ∈ S ∧ dy = dyMap dx ∧ dw = dwMap dx := fun dx dy dw ↦ by
    rw [isLCPPIPAQPFeasible_iff]
    refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h4⟩, huniq dx dy dw h2 h3⟩,
      fun ⟨⟨h1, h4⟩, hdy, hdw⟩ ↦ ⟨h1, hdy ▸ hdw ▸ (hdyMap_spec dx).1,
        hdy ▸ hdw ▸ (hdyMap_spec dx).2, h4⟩⟩
  let dStar := (dxStar, dyMap dxStar, dwMap dxStar)
  refine ⟨dStar, ⟨(hfeas_iff _ _ _).mpr ⟨hdxStarS, rfl, rfl⟩, fun dx' dy' dw' h' ↦ ?_⟩,
    fun dAlt hdAlt ↦ ?_⟩
  · obtain ⟨hdx'S, hdy', hdw'⟩ := (hfeas_iff dx' dy' dw').mp h'
    subst hdy' hdw'; rw [hobj_eq dxStar, hobj_eq dx']; exact hdxStarMin hdx'S
  · obtain ⟨hdxAltS, hdyAlt, hdwAlt⟩ := (hfeas_iff _ _ _).mp hdAlt.1
    have hdx_eq : dAlt.1 = dxStar := by
      by_contra hne
      let mid := (1 / 2 : ℝ) • dAlt.1 + (1 / 2 : ℝ) • dxStar
      have hmidS : mid ∈ S := hS_conv hdxAltS hdxStarS (by norm_num) (by norm_num) (by norm_num)
      have hlt : Optimization.qpObj Q g_eff mid <
          (1 / 2 : ℝ) * Optimization.qpObj Q g_eff dAlt.1 +
            (1 / 2 : ℝ) * Optimization.qpObj Q g_eff dxStar := by
        simpa [mid, smul_eq_mul] using (Optimization.strictConvexOn_qpObj_of_posDef hQ g_eff).2
          (Set.mem_univ dAlt.1) (Set.mem_univ dxStar) hne
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      have hle1 : Optimization.qpObj Q g_eff dAlt.1 + c0 ≤
          Optimization.qpObj Q g_eff dxStar + c0 := by
        have hopt :=
          hdAlt.2 dStar.1 dStar.2.1 dStar.2.2 ((hfeas_iff _ _ _).mpr ⟨hdxStarS, rfl, rfl⟩)
        dsimp only [dStar] at hopt
        rw [hdyAlt, hobj_eq dAlt.1, hobj_eq dxStar] at hopt; exact hopt
      have hle2 : Optimization.qpObj Q g_eff dxStar + c0 ≤
          Optimization.qpObj Q g_eff mid + c0 := hdxStarMin hmidS
      linarith
    ext i
    · exact congrFun hdx_eq i
    · rw [hdyAlt, hdx_eq]
    · rw [hdwAlt, hdx_eq]

end DirectionSubproblem

/-! ### 2. Exact Affine Residual Decay and Synchronized Complementarity Control -/

section ResidualAndSynchronization
variable {n m k : ℕ} (P : LCPMPECProblem n m k)

/-- **Exact Affine Residual Identity (Subsection 4.2)**: along any trial arc solving
`P.NMat *ᵥ dx + P.MMat *ᵥ dy - dw = -P.residual x y w`, the affine residual scales by `1 - τ`. -/
theorem residual_add_smul_eq_sub_smul {x dx : Fin n → ℝ} {y dy w dw : Fin m → ℝ}
    (hEq : P.NMat *ᵥ dx + P.MMat *ᵥ dy - dw = -P.residual x y w) (τ : ℝ) :
    P.residual (x + τ • dx) (y + τ • dy) (w + τ • dw) = (1 - τ) • P.residual x y w := by
  rw [P.residual_add_smul, hEq]; ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
    smul_eq_mul]; ring

/-- Exact norm scaling `euclidNorm (r(u + τ d)) = (1 - τ) * euclidNorm (r(u))` for `τ ≤ 1`. -/
theorem euclidNorm_residual_add_smul {x dx : Fin n → ℝ} {y dy w dw : Fin m → ℝ}
    (hEq : P.NMat *ᵥ dx + P.MMat *ᵥ dy - dw = -P.residual x y w) {τ : ℝ} (hτ : τ ≤ 1) :
    euclidNorm (P.residual (x + τ • dx) (y + τ • dy) (w + τ • dw)) =
      (1 - τ) * euclidNorm (P.residual x y w) := by
  rw [residual_add_smul_eq_sub_smul P hEq τ, euclidNorm_smul, abs_of_nonneg (sub_nonneg.mpr hτ)]

/-- At unit step `τ = 1`, the affine residual vanishes identically. -/
theorem residual_add_eq_zero {x dx : Fin n → ℝ} {y dy w dw : Fin m → ℝ}
    (hEq : P.NMat *ᵥ dx + P.MMat *ᵥ dy - dw = -P.residual x y w) :
    P.residual (x + dx) (y + dy) (w + dw) = 0 := by
  simpa using residual_add_smul_eq_sub_smul P hEq 1

/-- Limited complementarity decrease condition `(1 - τ) * (w ⬝ᵥ y) ≤ (w + τ • dw) ⬝ᵥ (y + τ • dy)`
from Subsection 4.3 (`\eqref{eq:lcp-qp}` line-search rule). -/
def HasLimitedCompDecrease (y w dy dw : Fin m → ℝ) (τ : ℝ) : Prop :=
  (1 - τ) * (w ⬝ᵥ y) ≤ (w + τ • dw) ⬝ᵥ (y + τ • dy)
theorem hasLimitedCompDecrease_def (y w dy dw : Fin m → ℝ) (τ : ℝ) :
    HasLimitedCompDecrease y w dy dw τ ↔ (1 - τ) * (w ⬝ᵥ y) ≤ (w + τ • dw) ⬝ᵥ (y + τ • dy) :=
  Iff.rfl
@[simp, grind =] theorem hasLimitedCompDecrease_iff {y w dy dw : Fin m → ℝ} {τ : ℝ} :
    HasLimitedCompDecrease y w dy dw τ ↔ (1 - τ) * (w ⬝ᵥ y) ≤ (w + τ • dw) ⬝ᵥ (y + τ • dy) :=
  Iff.rfl

/-- **Synchronization / Priority Theorem (re: Practice T/F (iv))**: under limited complementarity
decrease, strict interiority `IsInteriorComp y w`, and `0 < m`, any damped step `τ < 1` keeps the
complementarity gap strictly positive (`(w + τ • dw) ⬝ᵥ (y + τ • dy) > 0`). -/
theorem dotProduct_pos_of_hasLimitedCompDecrease (hm : 0 < m) {y w dy dw : Fin m → ℝ}
    {τ : ℝ} (hlim : HasLimitedCompDecrease y w dy dw τ) (hint : IsInteriorComp y w)
    (hτ : τ < 1) : 0 < (w + τ • dw) ⬝ᵥ (y + τ • dy) := by
  have hpos : 0 < (1 - τ) * (w ⬝ᵥ y) :=
    mul_pos (sub_pos.mpr hτ) (by rw [dotProduct_comm]; exact hint.dotProduct_pos hm)
  exact hpos.trans_le hlim

/-- **Priority over complementarity (refuting T/F (iv))**: if complementarity vanishes at step
`τ ≤ 1` under `HasLimitedCompDecrease`, then necessarily `τ = 1` and linear feasibility
`P.residual = 0` already holds at `τ`. -/
theorem residual_eq_zero_of_comp_eq_zero_of_hasLimitedCompDecrease (hm : 0 < m)
    {x dx : Fin n → ℝ} {y dy w dw : Fin m → ℝ} {τ : ℝ}
    (hEq : P.NMat *ᵥ dx + P.MMat *ᵥ dy - dw = -P.residual x y w)
    (hlim : HasLimitedCompDecrease y w dy dw τ) (hint : IsInteriorComp y w) (hτ : τ ≤ 1)
    (hcomp0 : (w + τ • dw) ⬝ᵥ (y + τ • dy) = 0) :
    τ = 1 ∧ P.residual (x + τ • dx) (y + τ • dy) (w + τ • dw) = 0 := by
  have hτ1 : τ = 1 := by
    by_contra hne
    exact (dotProduct_pos_of_hasLimitedCompDecrease hm hlim hint
      (lt_of_le_of_ne hτ hne)).ne' hcomp0
  subst hτ1; exact ⟨rfl, by simpa using residual_add_eq_zero P hEq⟩

/-- Contraction of the residual-to-complementarity ratio under `HasLimitedCompDecrease` for
`τ ∈ Set.Ico 0 1`. -/
theorem euclidNorm_residual_div_dotProduct_le_of_hasLimitedCompDecrease (hm : 0 < m)
    {x dx : Fin n → ℝ} {y dy w dw : Fin m → ℝ} {τ : ℝ}
    (hEq : P.NMat *ᵥ dx + P.MMat *ᵥ dy - dw = -P.residual x y w)
    (hlim : HasLimitedCompDecrease y w dy dw τ) (hint : IsInteriorComp y w) (hτ : τ < 1) :
    euclidNorm (P.residual (x + τ • dx) (y + τ • dy) (w + τ • dw)) /
        ((w + τ • dw) ⬝ᵥ (y + τ • dy)) ≤
      euclidNorm (P.residual x y w) / (w ⬝ᵥ y) := by
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ
  have hwy : 0 < w ⬝ᵥ y := by rw [dotProduct_comm]; exact hint.dotProduct_pos hm
  have hwy' : 0 < (w + τ • dw) ⬝ᵥ (y + τ • dy) :=
    dotProduct_pos_of_hasLimitedCompDecrease hm hlim hint hτ
  rw [euclidNorm_residual_add_smul P hEq hτ.le, div_le_div_iff₀ hwy' hwy]
  calc (1 - τ) * euclidNorm (P.residual x y w) * (w ⬝ᵥ y)
      = euclidNorm (P.residual x y w) * ((1 - τ) * (w ⬝ᵥ y)) := by ring
    _ ≤ euclidNorm (P.residual x y w) * ((w + τ • dw) ⬝ᵥ (y + τ • dy)) :=
        mul_le_mul_of_nonneg_left hlim (euclidNorm_nonneg _)

/-- Exact `P.phi` formula along any affine-residual-decreasing step `τ ≤ 1`. -/
theorem phi_add_smul_eq_of_eq_linear {x dx : Fin n → ℝ} {y dy w dw : Fin m → ℝ}
    (hEq : P.NMat *ᵥ dx + P.MMat *ᵥ dy - dw = -P.residual x y w) {τ : ℝ} (hτ : τ ≤ 1) :
    P.phi (x + τ • dx) (y + τ • dy) (w + τ • dw) =
      (y + τ • dy) ⬝ᵥ (w + τ • dw) + (1 - τ) * euclidNorm (P.residual x y w) := by
  rw [P.phi_apply, euclidNorm_residual_add_smul P hEq hτ]

end ResidualAndSynchronization

/-! ### 3. Explicit Quadratic Arc Identities and Step-Size Bounds -/

section QuadraticArcAndLineSearch
variable {n m k : ℕ} (P : LCPMPECProblem n m k)

/-- **Hadamard Arc Expansion (Subsection 4.4, line 374)**:
`w(τ) ∘ y(τ) = w ∘ y + τ (w ∘ dy + y ∘ dw) + τ^2 (dw ∘ dy)`. -/
theorem hadamard_add_smul (y dy w dw : Fin m → ℝ) (τ : ℝ) :
    (fun i ↦ (w + τ • dw) i * (y + τ • dy) i) =
      (fun i ↦ w i * y i) + τ • (fun i ↦ w i * dy i + y i * dw i) +
        (τ ^ 2) • (fun i ↦ dw i * dy i) := by
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- **Centered Hadamard Arc Identity (Subsection 4.4, line 380)**: under the perturbed
complementarity equation, `w(τ) i * y(τ) i = (1 - τ) * (w i * y i) + τ * σ μ + τ^2 * (dw i * dy i)`.
-/
theorem hadamard_add_smul_of_comp_linear {y dy w dw : Fin m → ℝ} {σ : ℝ}
    (hComp : diagonal w *ᵥ dy + diagonal y *ᵥ dw =
      -(fun i ↦ y i * w i) + (σ * avgCompProduct y w) • (fun _ ↦ 1)) (τ : ℝ) (i : Fin m) :
    (w + τ • dw) i * (y + τ • dy) i =
      (1 - τ) * (w i * y i) + τ * (σ * avgCompProduct y w) + τ ^ 2 * (dw i * dy i) := by
  have hci : w i * dy i + y i * dw i = -(y i * w i) + σ * avgCompProduct y w := by
    simpa [mulVec_diagonal] using congrFun hComp i
  have hexp := congrFun (hadamard_add_smul y dy w dw τ) i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hexp ⊢
  rw [hexp, hci]; ring

/-- **Centered Dot-Product Arc Identity (Subsection 4.4, line 388)**: when `0 < m` and the
perturbed complementarity equation holds,
`w(τ) ⬝ᵥ y(τ) = (1 - τ) (w ⬝ᵥ y) + σ τ (w ⬝ᵥ y) + τ^2 (dw ⬝ᵥ dy)`. -/
theorem dotProduct_add_smul_of_comp_linear (hm : 0 < m) {y dy w dw : Fin m → ℝ} {σ : ℝ}
    (hComp : diagonal w *ᵥ dy + diagonal y *ᵥ dw =
      -(fun i ↦ y i * w i) + (σ * avgCompProduct y w) • (fun _ ↦ 1)) (τ : ℝ) :
    (w + τ • dw) ⬝ᵥ (y + τ • dy) =
      (1 - τ) * (w ⬝ᵥ y) + σ * τ * (w ⬝ᵥ y) + τ ^ 2 * (dw ⬝ᵥ dy) := by
  calc (w + τ • dw) ⬝ᵥ (y + τ • dy)
      = ∑ i : Fin m, (w + τ • dw) i * (y + τ • dy) i := rfl
    _ = ∑ i : Fin m, ((1 - τ) * (w i * y i) + τ * (σ * avgCompProduct y w) +
          τ ^ 2 * (dw i * dy i)) := Finset.sum_congr rfl fun i _ ↦
            hadamard_add_smul_of_comp_linear hComp τ i
    _ = (1 - τ) * (w ⬝ᵥ y) + τ * σ * ((m : ℝ) * avgCompProduct y w) + τ ^ 2 * (dw ⬝ᵥ dy) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul, dotProduct]
        ring
    _ = (1 - τ) * (w ⬝ᵥ y) + σ * τ * (w ⬝ᵥ y) + τ ^ 2 * (dw ⬝ᵥ dy) := by
        rw [mul_avgCompProduct hm y w, dotProduct_comm y w]; ring

/-- **Explicit scalar quadratic equivalence for `HasLimitedCompDecrease`**. -/
theorem hasLimitedCompDecrease_iff_quadratic (hm : 0 < m) {y dy w dw : Fin m → ℝ} {σ : ℝ}
    (hComp : diagonal w *ᵥ dy + diagonal y *ᵥ dw =
      -(fun i ↦ y i * w i) + (σ * avgCompProduct y w) • (fun _ ↦ 1)) (τ : ℝ) :
    HasLimitedCompDecrease y w dy dw τ ↔ 0 ≤ σ * τ * (w ⬝ᵥ y) + τ ^ 2 * (dw ⬝ᵥ dy) := by
  rw [hasLimitedCompDecrease_iff, dotProduct_add_smul_of_comp_linear hm hComp τ]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Explicit scalar quadratic equivalence for coordinatewise centrality**. -/
theorem isCentral_coord_add_smul_iff_quadratic (hm : 0 < m) {y dy w dw : Fin m → ℝ} {σ p : ℝ}
    (hComp : diagonal w *ᵥ dy + diagonal y *ᵥ dw =
      -(fun i ↦ y i * w i) + (σ * avgCompProduct y w) • (fun _ ↦ 1)) (τ : ℝ) (i : Fin m) :
    p * avgCompProduct (y + τ • dy) (w + τ • dw) ≤ (y + τ • dy) i * (w + τ • dw) i ↔
      0 ≤ (1 - τ) * (w i * y i - p * avgCompProduct y w) +
        τ * (σ * (1 - p) * avgCompProduct y w) +
        τ ^ 2 * (dw i * dy i - p * ((dw ⬝ᵥ dy) / (m : ℝ))) := by
  have havg : avgCompProduct (y + τ • dy) (w + τ • dw) =
      (1 - τ) * avgCompProduct y w + σ * τ * avgCompProduct y w +
        τ ^ 2 * ((dw ⬝ᵥ dy) / (m : ℝ)) := by
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    rw [avgCompProduct_def, dotProduct_comm, dotProduct_add_smul_of_comp_linear hm hComp τ,
      dotProduct_comm w y, ← mul_avgCompProduct hm y w]
    field_simp [hm0]
  have hid := hadamard_add_smul_of_comp_linear hComp τ i
  rw [havg, mul_comm ((y + τ • dy) i) _, hid]
  constructor <;> intro h <;> linarith

/-- **Exact quadratic expansion of `P.phi` along a centered LCP-PIPA direction (`τ ≤ 1`)**:
`P.phi(u + τ d) = P.phi(u) - τ * ((1 - σ) * (w ⬝ᵥ y) + ‖r(u)‖) + τ^2 * (dw ⬝ᵥ dy)`. -/
theorem phi_add_smul_centered_eq (hm : 0 < m) {x dx : Fin n → ℝ} {y dy w dw : Fin m → ℝ} {σ : ℝ}
    (hEq : P.NMat *ᵥ dx + P.MMat *ᵥ dy - dw = -P.residual x y w)
    (hComp : diagonal w *ᵥ dy + diagonal y *ᵥ dw =
      -(fun i ↦ y i * w i) + (σ * avgCompProduct y w) • (fun _ ↦ 1))
    {τ : ℝ} (hτ : τ ≤ 1) :
    P.phi (x + τ • dx) (y + τ • dy) (w + τ • dw) =
      P.phi x y w - τ * ((1 - σ) * (w ⬝ᵥ y) + euclidNorm (P.residual x y w)) +
        τ ^ 2 * (dw ⬝ᵥ dy) := by
  rw [phi_add_smul_eq_of_eq_linear P hEq hτ, dotProduct_comm (y + τ • dy),
    dotProduct_add_smul_of_comp_linear hm hComp τ, P.phi_apply, dotProduct_comm y w]
  ring

/-- **Explicit positive line-search step bound (Subsection 4.4)**: given an `IsLCPPIPAQPFeasible`
step at `x ∈ P.upperSet`, `IsCentral p y w` (`p < 1`), `0 < σ < 1`, and `0 < c_arm < 1`, there
exists an explicit threshold `τ_bar ∈ Set.Ioc 0 1` such that **every** `τ ∈ Set.Ioc 0 τ_bar`
preserves upper feasibility, `IsInteriorComp`, `IsCentral p`, and `HasLimitedCompDecrease`, while
achieving explicit Armijo-type decrease of `P.phi`. -/
theorem exists_lcpPIPA_explicit_step_bound (hm : 0 < m)
    {x : Fin n → ℝ} {y w : Fin m → ℝ} {c σ p c_arm : ℝ} {dx : Fin n → ℝ} {dy dw : Fin m → ℝ}
    (hx : x ∈ P.upperSet) (hcent : IsCentral p y w) (hp : p < 1)
    (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hc_arm : c_arm ∈ Set.Ioo (0 : ℝ) 1)
    (hqp : IsLCPPIPAQPFeasible P x y w c σ dx dy dw) :
    ∃ τ_bar ∈ Set.Ioc (0 : ℝ) 1, ∀ τ ∈ Set.Ioc (0 : ℝ) τ_bar,
      x + τ • dx ∈ P.upperSet ∧
        IsInteriorComp (y + τ • dy) (w + τ • dw) ∧
        IsCentral p (y + τ • dy) (w + τ • dw) ∧
        HasLimitedCompDecrease y w dy dw τ ∧
        P.phi (x + τ • dx) (y + τ • dy) (w + τ • dw) ≤
          P.phi x y w - c_arm * τ * ((1 - σ) * (w ⬝ᵥ y) + euclidNorm (P.residual x y w)) := by
  have hint := hcent.isInteriorComp
  have hμ_pos : 0 < avgCompProduct y w := hint.avgCompProduct_pos hm
  have hwy_pos : 0 < w ⬝ᵥ y := by rw [dotProduct_comm]; exact hint.dotProduct_pos hm
  have hΔ_pos : 0 < (1 - σ) * (w ⬝ᵥ y) + euclidNorm (P.residual x y w) :=
    add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hσ.2) hwy_pos) (euclidNorm_nonneg _)
  let i₀ : Fin m := ⟨0, hm⟩
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  let τ_y : ℝ := Finset.univ.inf' hne fun i ↦ y i / (2 * (|dy i| + 1))
  let τ_w : ℝ := Finset.univ.inf' hne fun i ↦ w i / (2 * (|dw i| + 1))
  let τ_c : ℝ := Finset.univ.inf' hne fun i ↦
    (σ * (1 - p) * avgCompProduct y w) / (|dw i * dy i - p * ((dw ⬝ᵥ dy) / (m : ℝ))| + 1)
  let τ_lim : ℝ := (σ * (w ⬝ᵥ y)) / (|dw ⬝ᵥ dy| + 1)
  let τ_phi : ℝ := ((1 - c_arm) * ((1 - σ) * (w ⬝ᵥ y) + euclidNorm (P.residual x y w))) /
    (|dw ⬝ᵥ dy| + 1)
  let τ_bar : ℝ := min 1 (min τ_y (min τ_w (min τ_c (min τ_lim τ_phi))))
  have hτ_y_pos : 0 < τ_y := (Finset.lt_inf'_iff _).mpr fun i _ ↦
    div_pos (hint.y_pos i) (by positivity)
  have hτ_w_pos : 0 < τ_w := (Finset.lt_inf'_iff _).mpr fun i _ ↦
    div_pos (hint.w_pos i) (by positivity)
  have hτ_c_pos : 0 < τ_c := (Finset.lt_inf'_iff _).mpr fun i _ ↦
    div_pos (mul_pos (mul_pos hσ.1 (sub_pos.mpr hp)) hμ_pos) (by positivity)
  have hτ_lim_pos : 0 < τ_lim := div_pos (mul_pos hσ.1 hwy_pos) (by positivity)
  have hτ_phi_pos : 0 < τ_phi := div_pos (mul_pos (sub_pos.mpr hc_arm.2) hΔ_pos) (by positivity)
  have hτ_bar_pos : 0 < τ_bar := lt_min one_pos (lt_min hτ_y_pos (lt_min hτ_w_pos
    (lt_min hτ_c_pos (lt_min hτ_lim_pos hτ_phi_pos))))
  refine ⟨τ_bar, ⟨hτ_bar_pos, min_le_left _ _⟩, fun τ ⟨hτ_pos, hτ_le⟩ ↦ ?_⟩
  have hτ_le1 : τ ≤ 1 := hτ_le.trans (min_le_left _ _)
  have hτ_le_y : τ ≤ τ_y := hτ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτ_le_w : τ ≤ τ_w :=
    hτ_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hτ_le_c : τ ≤ τ_c := hτ_le.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hτ_le_lim : τ ≤ τ_lim := hτ_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hτ_le_phi : τ ≤ τ_phi := hτ_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  have hupper : x + τ • dx ∈ P.upperSet := by
    have hcomb : x + τ • dx = (1 - τ) • x + τ • (x + dx) := by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hcomb]; exact P.convex_upperSet hx hqp.upper_mem (sub_nonneg.mpr hτ_le1) hτ_pos.le
      (sub_add_cancel 1 τ)
  have hint' : IsInteriorComp (y + τ • dy) (w + τ • dw) := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have hi : τ ≤ y i / (2 * (|dy i| + 1)) :=
        hτ_le_y.trans (Finset.inf'_le _ (Finset.mem_univ i))
      have hmul : τ * (2 * (|dy i| + 1)) ≤ y i := (le_div_iff₀ (by positivity)).mp hi
      have hab : τ * (-dy i) ≤ τ * (|dy i| + 1) :=
        mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (le_add_of_nonneg_right zero_le_one))
          hτ_pos.le
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [hint.y_pos i]
    · have hi : τ ≤ w i / (2 * (|dw i| + 1)) :=
        hτ_le_w.trans (Finset.inf'_le _ (Finset.mem_univ i))
      have hmul : τ * (2 * (|dw i| + 1)) ≤ w i := (le_div_iff₀ (by positivity)).mp hi
      have hab : τ * (-dw i) ≤ τ * (|dw i| + 1) :=
        mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (le_add_of_nonneg_right zero_le_one))
          hτ_pos.le
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [hint.w_pos i]
  have hcent' : IsCentral p (y + τ • dy) (w + τ • dw) := by
    refine ⟨hint', fun i ↦ ?_⟩
    rw [isCentral_coord_add_smul_iff_quadratic hm hqp.comp_linear τ i]
    have hi : τ ≤ (σ * (1 - p) * avgCompProduct y w) /
        (|dw i * dy i - p * ((dw ⬝ᵥ dy) / (m : ℝ))| + 1) :=
      hτ_le_c.trans (Finset.inf'_le _ (Finset.mem_univ i))
    have hmul : τ * (|dw i * dy i - p * ((dw ⬝ᵥ dy) / (m : ℝ))| + 1) ≤
        σ * (1 - p) * avgCompProduct y w := (le_div_iff₀ (by positivity)).mp hi
    have hneg_le : τ * (-(dw i * dy i - p * ((dw ⬝ᵥ dy) / (m : ℝ)))) ≤
        τ * (|dw i * dy i - p * ((dw ⬝ᵥ dy) / (m : ℝ))| + 1) :=
      mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (le_add_of_nonneg_right zero_le_one))
        hτ_pos.le
    have h1 : 0 ≤ (1 - τ) * (w i * y i - p * avgCompProduct y w) :=
      mul_nonneg (sub_nonneg.mpr hτ_le1)
        (sub_nonneg.mpr (by rw [mul_comm (w i) (y i)]; exact hcent.prod_ge i))
    have h2 : 0 ≤ τ * (σ * (1 - p) * avgCompProduct y w +
        τ * (dw i * dy i - p * ((dw ⬝ᵥ dy) / (m : ℝ)))) :=
      mul_nonneg hτ_pos.le (by linarith)
    linarith
  have hlim' : HasLimitedCompDecrease y w dy dw τ := by
    rw [hasLimitedCompDecrease_iff_quadratic hm hqp.comp_linear τ]
    have hmul : τ * (|dw ⬝ᵥ dy| + 1) ≤ σ * (w ⬝ᵥ y) :=
      (le_div_iff₀ (by positivity)).mp hτ_le_lim
    have hneg_le : τ * (-(dw ⬝ᵥ dy)) ≤ τ * (|dw ⬝ᵥ dy| + 1) :=
      mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (le_add_of_nonneg_right zero_le_one))
        hτ_pos.le
    nlinarith [hτ_pos]
  have hphi' : P.phi (x + τ • dx) (y + τ • dy) (w + τ • dw) ≤
      P.phi x y w - c_arm * τ * ((1 - σ) * (w ⬝ᵥ y) + euclidNorm (P.residual x y w)) := by
    rw [phi_add_smul_centered_eq P hm hqp.eq_linear hqp.comp_linear hτ_le1]
    have hmul : τ * (|dw ⬝ᵥ dy| + 1) ≤
        (1 - c_arm) * ((1 - σ) * (w ⬝ᵥ y) + euclidNorm (P.residual x y w)) :=
      (le_div_iff₀ (by positivity)).mp hτ_le_phi
    have hle_abs : τ * (dw ⬝ᵥ dy) ≤ τ * (|dw ⬝ᵥ dy| + 1) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
        hτ_pos.le
    nlinarith [hτ_pos]
  exact ⟨hupper, hint', hcent', hlim', hphi'⟩

/-- **Armijo line search on the penalized merit function `f + α * P.phi`**: whenever
`P.obj` is differentiable at `(x, y)` and `α > 0` makes the right-hand merit directional derivative
`Δ_M := ∇f(x, y) · (dx, dy) - α * ((1 - σ) * (w ⬝ᵥ y) + ‖r(x, y, w)‖) < 0`, there exists
`τ ∈ Set.Ioc 0 1` preserving upper feasibility, `IsInteriorComp`, `IsCentral p`,
`HasLimitedCompDecrease`, and decreasing both `P.phi` and `f + α * P.phi` with Armijo factor
`c_arm`. -/
theorem exists_lcpPIPA_merit_lineSearch_step (hm : 0 < m)
    {x : Fin n → ℝ} {y w : Fin m → ℝ} {c σ p c_arm α : ℝ} {dx : Fin n → ℝ} {dy dw : Fin m → ℝ}
    (hx : x ∈ P.upperSet) (hcent : IsCentral p y w) (hp : p < 1)
    (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hc_arm : c_arm ∈ Set.Ioo (0 : ℝ) 1) (hα : 0 < α)
    (hqp : IsLCPPIPAQPFeasible P x y w c σ dx dy dw)
    (hf : DifferentiableAt ℝ (fun u : (Fin n → ℝ) × (Fin m → ℝ) ↦ P.obj u.1 u.2) (x, y))
    (hdesc : fderiv ℝ (fun u : (Fin n → ℝ) × (Fin m → ℝ) ↦ P.obj u.1 u.2) (x, y) (dx, dy) -
        α * ((1 - σ) * (w ⬝ᵥ y) + euclidNorm (P.residual x y w)) < 0) :
    ∃ τ ∈ Set.Ioc (0 : ℝ) 1,
      x + τ • dx ∈ P.upperSet ∧ IsInteriorComp (y + τ • dy) (w + τ • dw) ∧
        IsCentral p (y + τ • dy) (w + τ • dw) ∧ HasLimitedCompDecrease y w dy dw τ ∧
        P.phi (x + τ • dx) (y + τ • dy) (w + τ • dw) ≤
          P.phi x y w - c_arm * τ * ((1 - σ) * (w ⬝ᵥ y) + euclidNorm (P.residual x y w)) ∧
        P.obj (x + τ • dx) (y + τ • dy) + α * P.phi (x + τ • dx) (y + τ • dy) (w + τ • dw) ≤
          P.obj x y + α * P.phi x y w + c_arm * τ *
            (fderiv ℝ (fun u : (Fin n → ℝ) × (Fin m → ℝ) ↦ P.obj u.1 u.2) (x, y) (dx, dy) -
              α * ((1 - σ) * (w ⬝ᵥ y) + euclidNorm (P.residual x y w))) := by
  obtain ⟨τ_bar, hτ_bar, hbound⟩ :=
    exists_lcpPIPA_explicit_step_bound P hm hx hcent hp hσ hc_arm hqp
  set Δ_M := fderiv ℝ (fun u : (Fin n → ℝ) × (Fin m → ℝ) ↦ P.obj u.1 u.2) (x, y) (dx, dy) -
    α * ((1 - σ) * (w ⬝ᵥ y) + euclidNorm (P.residual x y w))
  have hline : HasFDerivAt (fun τ : ℝ ↦ (x, y) + τ • (dx, dy))
      (ContinuousLinearMap.toSpanSingleton ℝ (dx, dy)) 0 :=
    ((hasFDerivAt_id (0 : ℝ)).smul_const (dx, dy)).const_add (x, y)
  have hf0 : HasFDerivAt (fun u : (Fin n → ℝ) × (Fin m → ℝ) ↦ P.obj u.1 u.2)
      (fderiv ℝ (fun u : (Fin n → ℝ) × (Fin m → ℝ) ↦ P.obj u.1 u.2) (x, y))
      ((x, y) + (0 : ℝ) • (dx, dy)) := by simpa using hf.hasFDerivAt
  have hO := (hasFDerivAt_iff_isLittleO_nhds_zero.mp (hf0.comp 0 hline)).bound
  have hε : 0 < (1 - c_arm) * (-Δ_M) / 2 :=
    div_pos (mul_pos (sub_pos.mpr hc_arm.2) (neg_pos.mpr hdesc)) zero_lt_two
  have hquad_small : ∀ᶠ τ : ℝ in 𝓝[>] 0, α * τ * (dw ⬝ᵥ dy) ≤ (1 - c_arm) * (-Δ_M) / 2 := by
    have hcont : Continuous (fun τ : ℝ ↦ α * τ * (dw ⬝ᵥ dy)) :=
      (continuous_const.mul continuous_id).mul continuous_const
    have ht := hcont.tendsto 0; simp only [mul_zero, zero_mul] at ht
    exact nhdsWithin_le_nhds (ht.eventually (ge_mem_nhds hε))
  have hbar_ev : ∀ᶠ τ : ℝ in 𝓝[>] (0 : ℝ), τ ≤ τ_bar :=
    nhdsWithin_le_nhds <| Filter.mem_of_superset (Iio_mem_nhds hτ_bar.1) fun _ h ↦ h.le
  have hpos_ev : ∀ᶠ τ : ℝ in 𝓝[>] (0 : ℝ), 0 < τ := self_mem_nhdsWithin
  have hO_ev : ∀ᶠ τ : ℝ in 𝓝[>] (0 : ℝ),
      ‖P.obj (x + τ • dx) (y + τ • dy) - P.obj x y -
          ((fderiv ℝ (fun u : (Fin n → ℝ) × (Fin m → ℝ) ↦ P.obj u.1 u.2) (x, y)).comp
            (ContinuousLinearMap.toSpanSingleton ℝ (dx, dy))) τ‖ ≤
        ((1 - c_arm) * (-Δ_M) / 2) * ‖τ‖ := by
    filter_upwards [nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)) (hO hε)] with τ hτ
    simpa only [Function.comp_apply, zero_add, zero_smul, add_zero, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd] using hτ
  obtain ⟨τ, hτ_pos, hτ_le_bar, hobj_bound, hquad_b⟩ :=
    (hpos_ev.and (hbar_ev.and (hO_ev.and hquad_small))).exists
  have hτ_le1 : τ ≤ 1 := hτ_le_bar.trans hτ_bar.2
  obtain ⟨hup, hint', hcent', hlim', hphi'⟩ := hbound τ ⟨hτ_pos, hτ_le_bar⟩
  have hobj_le : P.obj (x + τ • dx) (y + τ • dy) - P.obj x y -
      τ * fderiv ℝ (fun u : (Fin n → ℝ) × (Fin m → ℝ) ↦ P.obj u.1 u.2) (x, y) (dx, dy) ≤
      ((1 - c_arm) * (-Δ_M) / 2) * τ := by
    have hsub : ((fderiv ℝ (fun u : (Fin n → ℝ) × (Fin m → ℝ) ↦ P.obj u.1 u.2) (x, y)).comp
        (ContinuousLinearMap.toSpanSingleton ℝ (dx, dy))) τ =
        τ * fderiv ℝ (fun u : (Fin n → ℝ) × (Fin m → ℝ) ↦ P.obj u.1 u.2) (x, y) (dx, dy) := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, map_smul,
        smul_eq_mul]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hτ_pos, hsub] at hobj_bound
    exact (abs_le.mp hobj_bound).2
  have hphi_eq := phi_add_smul_centered_eq P hm hqp.eq_linear hqp.comp_linear hτ_le1
  have hquad_τ : α * (τ ^ 2 * (dw ⬝ᵥ dy)) ≤ ((1 - c_arm) * (-Δ_M) / 2) * τ := by
    calc α * (τ ^ 2 * (dw ⬝ᵥ dy)) = (α * τ * (dw ⬝ᵥ dy)) * τ := by ring
      _ ≤ ((1 - c_arm) * (-Δ_M) / 2) * τ := mul_le_mul_of_nonneg_right hquad_b hτ_pos.le
  refine ⟨τ, ⟨hτ_pos, hτ_le1⟩, hup, hint', hcent', hlim', hphi', ?_⟩
  nlinarith [hα]

end QuadraticArcAndLineSearch

/-! ### 4. Penalty Dichotomy, Stationarity, and Computational Problem 2 -/

section DichotomyAndCompProblem2
variable {n m k : ℕ} (P : LCPMPECProblem n m k)

/-- **Penalty dichotomy Case (i) (Subsection 4.5)**: if `α_v → ∞`, `P.obj` is bounded below along
iterates, and `P.obj + α_v * P.phi` remains bounded above, then `P.phi → 0`; moreover any cluster
point is `P.IsFeasible`. -/
theorem tendsto_phi_zero_of_penalty_unbounded
    {α : ℕ → ℝ} {x : ℕ → Fin n → ℝ} {y w : ℕ → Fin m → ℝ}
    (hα_lim : Tendsto α atTop atTop)
    (hfeas : ∀ v, x v ∈ P.upperSet ∧ (∀ i, 0 ≤ y v i) ∧ (∀ i, 0 ≤ w v i))
    {B₀ M : ℝ} (hobj_lb : ∀ v, B₀ ≤ P.obj (x v) (y v))
    (hmerit_ub : ∀ v, P.obj (x v) (y v) + α v * P.phi (x v) (y v) (w v) ≤ M) :
    Tendsto (fun v ↦ P.phi (x v) (y v) (w v)) atTop (𝓝 0) ∧
      ∀ {xStar : Fin n → ℝ} {yStar wStar : Fin m → ℝ} {φ : ℕ → ℕ},
        StrictMono φ →
        Tendsto (fun v ↦ (x (φ v), y (φ v), w (φ v))) atTop (𝓝 (xStar, yStar, wStar)) →
        P.IsFeasible xStar yStar wStar := by
  have hphi_lim : Tendsto (fun v ↦ P.phi (x v) (y v) (w v)) atTop (𝓝 0) := by
    have hbound : ∀ᶠ v in atTop, P.phi (x v) (y v) (w v) ≤ (M - B₀ + 1) / α v := by
      filter_upwards [hα_lim (Ioi_mem_atTop (0 : ℝ))] with v (hv : 0 < α v)
      rw [le_div_iff₀ hv]
      have h1 := hobj_lb v; have h2 := hmerit_ub v
      have hphi_nn : 0 ≤ P.phi (x v) (y v) (w v) :=
        P.phi_nonneg (hfeas v).2.1 (hfeas v).2.2
      nlinarith
    have hrhs : Tendsto (fun v ↦ (M - B₀ + 1) / α v) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hα_lim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
      (Eventually.of_forall fun v ↦ P.phi_nonneg (hfeas v).2.1 (hfeas v).2.2) hbound
  refine ⟨hphi_lim, fun {xStar yStar wStar φ} hφ hlim ↦ ?_⟩
  have hx_lim : Tendsto (x ∘ φ) atTop (𝓝 xStar) := (continuous_fst.tendsto _).comp hlim
  have hy_lim : Tendsto (y ∘ φ) atTop (𝓝 yStar) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hlim
  have hw_lim : Tendsto (w ∘ φ) atTop (𝓝 wStar) :=
    ((continuous_snd.comp continuous_snd).tendsto _).comp hlim
  have hxStar : xStar ∈ P.upperSet :=
    P.isClosed_upperSet.mem_of_tendsto hx_lim (Eventually.of_forall fun v ↦ (hfeas (φ v)).1)
  have hyStar : ∀ i, 0 ≤ yStar i := fun i ↦
    ge_of_tendsto (((continuous_apply i).tendsto yStar).comp hy_lim)
      (Eventually.of_forall fun v ↦ (hfeas (φ v)).2.1 i)
  have hwStar : ∀ i, 0 ≤ wStar i := fun i ↦
    ge_of_tendsto (((continuous_apply i).tendsto wStar).comp hw_lim)
      (Eventually.of_forall fun v ↦ (hfeas (φ v)).2.2 i)
  have hr_cont : ContinuousAt (fun u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) ↦
      P.residual u.1 u.2.1 u.2.2) (xStar, yStar, wStar) := by
    have heq : (fun u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) ↦
        P.residual u.1 u.2.1 u.2.2) = fun u ↦ P.qVec + P.NMat *ᵥ u.1 + P.MMat *ᵥ u.2.1 - u.2.2 := by
      funext u; simp [LCPMPECProblem.residual_apply]
    have hcN : Continuous (fun u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) ↦ P.NMat *ᵥ u.1) :=
      continuous_pi fun i ↦ by
        simp only [mulVec, dotProduct]
        exact continuous_finsetSum _ fun j _ ↦
          continuous_const.mul ((continuous_apply j).comp continuous_fst)
    have hcM : Continuous (fun u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) ↦ P.MMat *ᵥ u.2.1) :=
      continuous_pi fun i ↦ by
        simp only [mulVec, dotProduct]
        exact continuous_finsetSum _ fun j _ ↦
          continuous_const.mul ((continuous_apply j).comp (continuous_fst.comp continuous_snd))
    rw [heq]
    exact (((continuous_const.add hcN).add hcM).sub
      (continuous_snd.comp continuous_snd)).continuousAt
  have hphi_cont : ContinuousAt (fun u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) ↦
      P.phi u.1 u.2.1 u.2.2) (xStar, yStar, wStar) := by
    have heq : (fun u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) ↦ P.phi u.1 u.2.1 u.2.2) =
        fun u ↦ u.2.1 ⬝ᵥ u.2.2 + euclidNorm (P.residual u.1 u.2.1 u.2.2) := by
      funext u; simp [LCPMPECProblem.phi_apply]
    rw [heq]
    have hdot : Continuous (fun u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) ↦ u.2.1 ⬝ᵥ u.2.2) :=
      continuous_finsetSum _ fun i _ ↦
        ((continuous_apply i).comp (continuous_fst.comp continuous_snd)).mul
          ((continuous_apply i).comp (continuous_snd.comp continuous_snd))
    exact hdot.continuousAt.add (continuous_euclidNorm.continuousAt.comp hr_cont)
  have hphi_sub := hphi_lim.comp hφ.tendsto_atTop
  have hphi0 : P.phi xStar yStar wStar = 0 :=
    tendsto_nhds_unique (hphi_cont.tendsto.comp hlim) hphi_sub
  rw [P.isFeasible_iff]
  have hparts := (P.phi_eq_zero_iff hyStar hwStar).mp hphi0
  refine ⟨hxStar, ?_, hyStar, hwStar, hparts.1⟩
  have hr0 := congrFun hparts.2
  ext i; have hi := hr0 i
  simp only [LCPMPECProblem.residual_apply, Pi.sub_apply, Pi.zero_apply] at hi
  linarith

/-- **Penalty dichotomy Case (ii) (Subsection 4.5)**: if the penalty parameter stabilizes at
`α_bar`, accepted steps `τ_v ≥ τ_min > 0` achieve Armijo decrease with `σ_v ≤ σ_max < 1`, and the
penalized merit is bounded below, then `P.phi → 0`, `P.residual → 0`, `y_v ⬝ᵥ w_v → 0`, and
`dx_v → 0`. -/
theorem tendsto_phi_zero_and_dx_zero_of_bounded_penalty
    {α_bar τ_min σ_max δ c B : ℝ} (hτ_min : 0 < τ_min) (hσ_max : σ_max < 1) (hδ : 0 < δ)
    {x dx : ℕ → Fin n → ℝ} {y w : ℕ → Fin m → ℝ} {τ σ : ℕ → ℝ}
    (hy : ∀ v i, 0 ≤ y v i) (hw : ∀ v i, 0 ≤ w v i)
    (hτ : ∀ v, τ_min ≤ τ v) (hσ : ∀ v, σ v ≤ σ_max)
    (hlb : ∀ v, B ≤ P.obj (x v) (y v) + α_bar * P.phi (x v) (y v) (w v))
    (hdec : ∀ v,
      P.obj (x (v + 1)) (y (v + 1)) + α_bar * P.phi (x (v + 1)) (y (v + 1)) (w (v + 1)) ≤
        P.obj (x v) (y v) + α_bar * P.phi (x v) (y v) (w v) -
          δ * τ v * ((1 - σ v) * (w v ⬝ᵥ y v) +
            euclidNorm (P.residual (x v) (y v) (w v))))
    (hstep : ∀ v, euclidNorm (dx v) ^ 2 ≤ c * P.phi (x v) (y v) (w v)) :
    Tendsto (fun v ↦ P.phi (x v) (y v) (w v)) atTop (𝓝 0) ∧
      Tendsto (fun v ↦ P.residual (x v) (y v) (w v)) atTop (𝓝 0) ∧
      Tendsto (fun v ↦ y v ⬝ᵥ w v) atTop (𝓝 0) ∧
      Tendsto dx atTop (𝓝 0) := by
  let M : ℕ → ℝ := fun v ↦ P.obj (x v) (y v) + α_bar * P.phi (x v) (y v) (w v)
  have hanti : Antitone M := antitone_nat_of_succ_le fun v ↦ by
    have hnn : 0 ≤ δ * τ v * ((1 - σ v) * (w v ⬝ᵥ y v) +
        euclidNorm (P.residual (x v) (y v) (w v))) :=
      mul_nonneg (mul_nonneg hδ.le (hτ_min.le.trans (hτ v)))
        (add_nonneg (mul_nonneg (sub_nonneg.mpr ((hσ v).trans hσ_max.le))
          (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw v i) (hy v i))) (euclidNorm_nonneg _))
    linarith [hdec v]
  have hM_lim : Tendsto M atTop (𝓝 (⨅ v, M v)) :=
    tendsto_atTop_ciInf hanti ⟨B, fun _ ⟨v, hv⟩ ↦ hv ▸ hlb v⟩
  have hdiff_lim : Tendsto (fun v ↦ M v - M (v + 1)) atTop (𝓝 0) := by
    simpa using hM_lim.sub (hM_lim.comp (tendsto_add_atTop_nat 1))
  let g : ℕ → ℝ := fun v ↦ (1 - σ_max) * (y v ⬝ᵥ w v) + euclidNorm (P.residual (x v) (y v) (w v))
  have hg_le : ∀ v, g v ≤ (M v - M (v + 1)) / (δ * τ_min) := fun v ↦ by
    rw [le_div_iff₀ (mul_pos hδ hτ_min)]
    have hdot_nn : 0 ≤ w v ⬝ᵥ y v := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw v i) (hy v i)
    have h1 : (1 - σ_max) * (y v ⬝ᵥ w v) ≤ (1 - σ v) * (w v ⬝ᵥ y v) := by
      rw [dotProduct_comm (w v) (y v)]
      exact mul_le_mul_of_nonneg_right (sub_le_sub_left (hσ v) 1)
        (dotProduct_comm (w v) (y v) ▸ hdot_nn)
    have h2 : g v ≤ (1 - σ v) * (w v ⬝ᵥ y v) + euclidNorm (P.residual (x v) (y v) (w v)) :=
      add_le_add h1 le_rfl
    have h3 : δ * τ_min * g v ≤ δ * τ v *
        ((1 - σ v) * (w v ⬝ᵥ y v) + euclidNorm (P.residual (x v) (y v) (w v))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hτ v) hδ.le) h2
        (add_nonneg (mul_nonneg (sub_pos.mpr hσ_max).le (dotProduct_comm (w v) (y v) ▸ hdot_nn))
          (euclidNorm_nonneg _))
        (mul_pos hδ (hτ_min.trans_le (hτ v))).le
    linarith [hdec v]
  have hg_lim : Tendsto g atTop (𝓝 0) :=
    squeeze_zero (fun v ↦ add_nonneg (mul_nonneg (sub_pos.mpr hσ_max).le
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hy v i) (hw v i))) (euclidNorm_nonneg _))
      hg_le (by simpa using hdiff_lim.div_const (δ * τ_min))
  have hyw_lim : Tendsto (fun v ↦ y v ⬝ᵥ w v) atTop (𝓝 0) := by
    have h1 : Tendsto (fun v ↦ (1 - σ_max) * (y v ⬝ᵥ w v)) atTop (𝓝 0) :=
      squeeze_zero (fun v ↦ mul_nonneg (sub_pos.mpr hσ_max).le
          (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hy v i) (hw v i)))
        (fun v ↦ le_add_of_nonneg_right (euclidNorm_nonneg _)) hg_lim
    simpa [(sub_pos.mpr hσ_max).ne'] using h1.div_const (1 - σ_max)
  have hrnorm_lim : Tendsto (fun v ↦ euclidNorm (P.residual (x v) (y v) (w v))) atTop (𝓝 0) :=
    squeeze_zero (fun v ↦ euclidNorm_nonneg _) (fun v ↦ le_add_of_nonneg_left
      (mul_nonneg (sub_pos.mpr hσ_max).le
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hy v i) (hw v i)))) hg_lim
  have hr_lim : Tendsto (fun v ↦ P.residual (x v) (y v) (w v)) atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]; intro i; simp only [Pi.zero_apply]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun v ↦ ?_) hrnorm_lim
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (euclidNorm_nonneg _)]
    refine Real.sqrt_le_sqrt ?_; rw [euclidNorm_sq]
    simpa [dotProduct, sq] using Finset.single_le_sum
      (f := fun j : Fin m ↦ P.residual (x v) (y v) (w v) j * P.residual (x v) (y v) (w v) j)
      (fun j _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
  have hphi_lim : Tendsto (fun v ↦ P.phi (x v) (y v) (w v)) atTop (𝓝 0) := by
    simpa [LCPMPECProblem.phi_apply] using hyw_lim.add hrnorm_lim
  have heuclid_dx : Tendsto (fun v ↦ euclidNorm (dx v)) atTop (𝓝 0) := by
    have hrhs : Tendsto (fun v ↦ c * P.phi (x v) (y v) (w v)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hphi_lim
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp
      (squeeze_zero (fun v ↦ sq_nonneg (euclidNorm (dx v))) hstep hrhs)
    rw [Real.sqrt_zero] at hsqrt; exact hsqrt.congr fun v ↦ Real.sqrt_sq (euclidNorm_nonneg (dx v))
  have hdx_lim : Tendsto dx atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]; intro i; simp only [Pi.zero_apply]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun v ↦ ?_) heuclid_dx
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (euclidNorm_nonneg (dx v))]
    refine Real.sqrt_le_sqrt ?_; rw [euclidNorm_sq]
    simpa [dotProduct, sq] using Finset.single_le_sum (f := fun j : Fin n ↦ dx v j * dx v j)
      (fun j _ ↦ mul_self_nonneg (dx v j)) (Finset.mem_univ i)
  exact ⟨hphi_lim, hr_lim, hyw_lim, hdx_lim⟩

/-- Under strict complementarity (`IsStrictlyComplementary y w` with `y, w ≥ 0`, `y ⬝ᵥ w = 0`)
and nonsingularity of the active principal submatrix `M_{α α}`, the complementarity matrix
`diagonal w + diagonal y * M` has unit determinant. -/
theorem isUnit_det_diagonal_add_diagonal_mul_of_strictComp {M : Matrix (Fin m) (Fin m) ℝ}
    {y w : Fin m → ℝ} (hy : ∀ i, 0 ≤ y i) (hw : ∀ i, 0 ≤ w i) (hdot : y ⬝ᵥ w = 0)
    (hsc : IsStrictlyComplementary y w)
    (hsub : IsUnit (M.submatrix (fun i : {j // j ∈ alphaSet y w} ↦ i.1)
      (fun i : {j // j ∈ alphaSet y w} ↦ i.1)).det) :
    IsUnit (diagonal w + diagonal y * M).det := by
  refine Ne.isUnit fun hdet ↦ ?_
  obtain ⟨v, hvne, hv0⟩ := (exists_mulVec_eq_zero_iff (M := diagonal w + diagonal y * M)).mpr hdet
  have hgamma : ∀ i, i ∉ alphaSet y w → v i = 0 := fun i hi ↦ by
    have huniv := alphaSet_union_betaSet_union_gammaSet_eq_univ hy hw hdot
    have hbeta := (isStrictlyComplementary_iff_betaSet_eq_empty hy hw).mp hsc
    rw [hbeta, Finset.union_empty] at huniv
    have hγ : i ∈ gammaSet y w :=
      (Finset.mem_union.mp (huniv ▸ Finset.mem_univ i)).resolve_left hi
    rw [mem_gammaSet_iff] at hγ
    have hvi := congrFun hv0 i
    simp only [add_mulVec, mulVec_diagonal, ← mulVec_mulVec, Pi.add_apply, Pi.zero_apply,
      hγ.1, zero_mul, add_zero] at hvi
    exact (mul_eq_zero.mp hvi).resolve_left hγ.2.ne'
  let vα : {j // j ∈ alphaSet y w} → ℝ := fun i ↦ v i.1
  have hvα : (M.submatrix (fun i : {j // j ∈ alphaSet y w} ↦ i.1)
      (fun i : {j // j ∈ alphaSet y w} ↦ i.1)) *ᵥ vα = 0 := by
    ext i
    have hiα : i.1 ∈ alphaSet y w := i.2; rw [mem_alphaSet_iff] at hiα
    have hvi := congrFun hv0 i.1
    simp only [add_mulVec, mulVec_diagonal, ← mulVec_mulVec, Pi.add_apply, Pi.zero_apply,
      hiα.2, zero_mul, zero_add] at hvi
    have hMi : (M *ᵥ v) i.1 = 0 := (mul_eq_zero.mp hvi).resolve_left hiα.1.ne'
    have hsum : (M.submatrix (fun j : {k // k ∈ alphaSet y w} ↦ j.1)
        (fun j : {k // k ∈ alphaSet y w} ↦ j.1) *ᵥ vα) i = (M *ᵥ v) i.1 := by
      simp only [mulVec, dotProduct, submatrix_apply, vα]
      rw [← Finset.sum_subtype (alphaSet y w) (fun _ ↦ Iff.rfl) (fun j ↦ M i.1 j * v j)]
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
      rw [hgamma j hj, mul_zero]
    rw [hsum, hMi]; rfl
  have hvα0 : vα = 0 :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr hsub) <| by
      simpa using hvα
  exact hvne (funext fun i ↦ if hi : i ∈ alphaSet y w then congrFun hvα0 ⟨i, hi⟩ else hgamma i hi)

/-- **Variational inequality at an inactive QP optimum**: when `P.MMat` is monotone,
`IsInteriorComp y w`, `Q.IsSymm`, `(dx, dy, dw)` solves `\eqref{eq:lcp-qp}`, and the step-size
bound `euclidNorm dx ^ 2 < c * P.phi x y w` is strictly inactive, moving toward any `x' ∈
P.upperSet` yields `0 ≤ (∇_x f + Q *ᵥ dx) ⬝ᵥ (x' - x - dx) + ∇_y f ⬝ᵥ (dy' - dy)`. -/
theorem varIneq_of_isLCPPIPAQPSubproblemOpt_inactive
    {x x' : Fin n → ℝ} {y w : Fin m → ℝ} {Q : Matrix (Fin n) (Fin n) ℝ} {c σ : ℝ}
    {dx : Fin n → ℝ} {dy dw : Fin m → ℝ} {dy' dw' : Fin m → ℝ}
    (hQ : Q.IsSymm) (hopt : IsLCPPIPAQPSubproblemOpt P x y w Q c σ dx dy dw)
    (hinact : euclidNorm dx ^ 2 < c * P.phi x y w) (hx' : x' ∈ P.upperSet)
    (hcomp' : diagonal w *ᵥ dy' + diagonal y *ᵥ dw' =
      -(fun i ↦ y i * w i) + (σ * avgCompProduct y w) • (fun _ ↦ 1))
    (heq' : P.NMat *ᵥ (x' - x) + P.MMat *ᵥ dy' - dw' = -P.residual x y w) :
    0 ≤ (lcpPIPAObjGradX P x y + Q *ᵥ dx) ⬝ᵥ (x' - x - dx) +
      lcpPIPAObjGradY P x y ⬝ᵥ (dy' - dy) := by
  set hx := x' - x - dx
  set hy := dy' - dy
  set L := (lcpPIPAObjGradX P x y + Q *ᵥ dx) ⬝ᵥ hx + lcpPIPAObjGradY P x y ⬝ᵥ hy
  have hcont : Continuous (fun t : ℝ ↦ euclidNorm (dx + t • hx) ^ 2) :=
    (continuous_euclidNorm.comp (continuous_const.add (continuous_id.smul continuous_const))).pow 2
  have hball : ∀ᶠ t : ℝ in 𝓝[>] 0, euclidNorm (dx + t • hx) ^ 2 ≤ c * P.phi x y w := by
    have ht := hcont.tendsto 0; simp only [zero_smul, add_zero] at ht
    exact nhdsWithin_le_nhds (ht.eventually (ge_mem_nhds hinact))
  have hle1 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ≤ 1 :=
    nhdsWithin_le_nhds <| Filter.mem_of_superset (Iio_mem_nhds one_pos) fun _ h ↦ h.le
  have hpos_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hlin_t : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ L + ((1 / 2 : ℝ) * (hx ⬝ᵥ (Q *ᵥ hx))) * t := by
    filter_upwards [hpos_ev, hle1, hball] with t ht_pos ht_le1 ht_ball
    let dx_t := dx + t • hx; let dy_t := dy + t • hy; let dw_t := dw + t • (dw' - dw)
    have hfeas_t : IsLCPPIPAQPFeasible P x y w c σ dx_t dy_t dw_t := by
      refine ⟨?_, ?_, ?_, ht_ball⟩
      · have hcomb : x + dx_t = (1 - t) • (x + dx) + t • x' := by
          ext i; simp only [dx_t, hx, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hcomb]; exact P.convex_upperSet hopt.feasible.upper_mem hx' (sub_nonneg.mpr ht_le1)
          ht_pos.le (sub_add_cancel 1 t)
      · ext i
        have h1 := congrFun hopt.feasible.comp_linear i; have h2 := congrFun hcomp' i
        simp only [dy_t, dw_t, hy, mulVec_diagonal, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, Pi.neg_apply, mul_one] at h1 h2 ⊢
        linear_combination (1 - t) * h1 + t * h2
      · ext i
        have h1 := congrFun hopt.feasible.eq_linear i; have h2 := congrFun heq' i
        have hN : P.NMat *ᵥ (x' - x - dx) = P.NMat *ᵥ (x' - x) - P.NMat *ᵥ dx := mulVec_sub _ _ _
        have hM : P.MMat *ᵥ (dy' - dy) = P.MMat *ᵥ dy' - P.MMat *ᵥ dy := mulVec_sub _ _ _
        simp only [dx_t, dy_t, dw_t, hx, hy, mulVec_add, mulVec_smul, hN, hM, Pi.sub_apply,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at h1 h2 ⊢
        linear_combination (1 - t) * h1 + t * h2
    have hle_obj := hopt.le_of_feasible hfeas_t
    have hsym : dx ⬝ᵥ (Q *ᵥ hx) = (Q *ᵥ dx) ⬝ᵥ hx := by
      calc dx ⬝ᵥ (Q *ᵥ hx) = (Qᵀ *ᵥ dx) ⬝ᵥ hx := (lcp_transpose_mulVec_dotProduct Q dx hx).symm
        _ = (Q *ᵥ dx) ⬝ᵥ hx := by rw [hQ.eq]
    have hdiff : lcpPIPAQPObj P x y Q dx_t dy_t - lcpPIPAQPObj P x y Q dx dy =
        t * (L + ((1 / 2 : ℝ) * (hx ⬝ᵥ (Q *ᵥ hx))) * t) := by
      simp only [lcpPIPAQPObj_apply, dx_t, dy_t, L, dotProduct_add, dotProduct_smul, mulVec_add,
        mulVec_smul, add_dotProduct, smul_dotProduct, smul_eq_mul, hsym,
        dotProduct_comm hx (Q *ᵥ dx)]
      ring
    have hpos_prod : 0 ≤ t * (L + ((1 / 2 : ℝ) * (hx ⬝ᵥ (Q *ᵥ hx))) * t) := by linarith
    exact nonneg_of_mul_nonneg_right hpos_prod ht_pos
  have ht_lim : Tendsto (fun t : ℝ ↦ L + ((1 / 2 : ℝ) * (hx ⬝ᵥ (Q *ᵥ hx))) * t) (𝓝[>] 0)
      (𝓝 L) := by
    have hcont2 : Continuous (fun t : ℝ ↦ L + ((1 / 2 : ℝ) * (hx ⬝ᵥ (Q *ᵥ hx))) * t) :=
      continuous_const.add (continuous_const.mul continuous_id)
    have ht0 := hcont2.tendsto 0; simp only [mul_zero, add_zero] at ht0
    exact ht0.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto ht_lim hlin_t

private lemma tendsto_finset_sum_gen {ι : Type*} (s : Finset ι) {f : ℕ → ι → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (fun v ↦ f v i) atTop (𝓝 (l i))) :
    Tendsto (fun v ↦ ∑ i ∈ s, f v i) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_prod_gen {ι : Type*} (s : Finset ι) {f : ℕ → ι → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (fun v ↦ f v i) atTop (𝓝 (l i))) :
    Tendsto (fun v ↦ ∏ i ∈ s, f v i) atTop (𝓝 (∏ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_matrix_det {m : ℕ} {A : ℕ → Matrix (Fin m) (Fin m) ℝ}
    {AStar : Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ i j, Tendsto (fun v ↦ A v i j) atTop (𝓝 (AStar i j))) :
    Tendsto (fun v ↦ (A v).det) atTop (𝓝 AStar.det) := by
  simp_rw [Matrix.det_apply']
  exact tendsto_finset_sum_gen _ fun σ _ ↦ tendsto_const_nhds.mul
    (tendsto_finset_prod_gen _ fun i _ ↦ hA (σ i) i)

private lemma tendsto_matrix_inv {m : ℕ} {A : ℕ → Matrix (Fin m) (Fin m) ℝ}
    {AStar : Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ i j, Tendsto (fun v ↦ A v i j) atTop (𝓝 (AStar i j))) (hunit : IsUnit AStar.det) :
    ∀ i j, Tendsto (fun v ↦ (A v)⁻¹ i j) atTop (𝓝 (AStar⁻¹ i j)) := by
  intro i j
  have hdet := tendsto_matrix_det hA
  have hadj : Tendsto (fun v ↦ (A v).adjugate i j) atTop (𝓝 (AStar.adjugate i j)) := by
    simp_rw [Matrix.adjugate_apply]
    refine tendsto_matrix_det fun r c ↦ ?_
    by_cases hr : r = j
    · subst hr; simp [Matrix.updateRow_self]
    · simp only [Matrix.updateRow_ne hr]; exact hA r c
  have hinv_eq : ∀ M : Matrix (Fin m) (Fin m) ℝ, M⁻¹ i j = (M.det)⁻¹ * M.adjugate i j :=
    fun M ↦ by rw [Matrix.inv_def]; simp [Ring.inverse_eq_inv]
  simp_rw [hinv_eq]
  exact (hdet.inv₀ (isUnit_iff_ne_zero.mp hunit)).mul hadj

/-- **First-order stationarity at a regular limit point (Subsection 4.5)**: if `(x*, y*, w*)` is
feasible, `K* := diagonal w* + diagonal y* * P.MMat` is invertible (`IsUnit K*.det`), `P.MMat`
is monotone, `(dx_v, dy_v, dw_v)` solve `\eqref{eq:lcp-qp}` with inactive step bound
`euclidNorm (dx_v) ^ 2 < c * P.phi (x_v, y_v, w_v)`, and `dx_v → 0`, `dy_v → 0`, `Q_v dx_v → 0`,
`σ_v * avgCompProduct (y_v) (w_v) → 0`, then `(x*, y*)` satisfies the variational stationarity
inequality over `P.upperSet` along the active lower complementarity piece. -/
theorem isStationary_of_inactive_stepBound {xStar : Fin n → ℝ} {yStar wStar : Fin m → ℝ}
    {c : ℝ} {σ : ℕ → ℝ} {x dx : ℕ → Fin n → ℝ} {y w dy dw : ℕ → Fin m → ℝ}
    {Q : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hM : Complementarity.IsMonotoneMatrix P.MMat)
    (hint : ∀ v, IsInteriorComp (y v) (w v)) (hQ : ∀ v, (Q v).IsSymm)
    (hopt : ∀ v, IsLCPPIPAQPSubproblemOpt P (x v) (y v) (w v) (Q v) c (σ v) (dx v) (dy v) (dw v))
    (hinact : ∀ v, euclidNorm (dx v) ^ 2 < c * P.phi (x v) (y v) (w v))
    (hx_lim : Tendsto x atTop (𝓝 xStar)) (hy_lim : Tendsto y atTop (𝓝 yStar))
    (hw_lim : Tendsto w atTop (𝓝 wStar)) (hfeasStar : P.IsFeasible xStar yStar wStar)
    (hdx_lim : Tendsto dx atTop (𝓝 0)) (hdy_lim : Tendsto dy atTop (𝓝 0))
    (hQdx_lim : Tendsto (fun v ↦ Q v *ᵥ dx v) atTop (𝓝 0))
    (hσ_lim : Tendsto (fun v ↦ σ v * avgCompProduct (y v) (w v)) atTop (𝓝 0))
    (hgradX_lim : Tendsto (fun v ↦ lcpPIPAObjGradX P (x v) (y v)) atTop
      (𝓝 (lcpPIPAObjGradX P xStar yStar)))
    (hgradY_lim : Tendsto (fun v ↦ lcpPIPAObjGradY P (x v) (y v)) atTop
      (𝓝 (lcpPIPAObjGradY P xStar yStar)))
    (hunit : IsUnit (diagonal wStar + diagonal yStar * P.MMat).det) :
    ∀ x' ∈ P.upperSet, ∀ dy' : Fin m → ℝ,
      diagonal wStar *ᵥ dy' + diagonal yStar *ᵥ (P.NMat *ᵥ (x' - xStar) + P.MMat *ᵥ dy') = 0 →
      0 ≤ lcpPIPAObjGradX P xStar yStar ⬝ᵥ (x' - xStar) + lcpPIPAObjGradY P xStar yStar ⬝ᵥ dy' := by
  intro x' hx' dy' hlin'
  let K : ℕ → Matrix (Fin m) (Fin m) ℝ := fun v ↦ diagonal (w v) + diagonal (y v) * P.MMat
  let KStar : Matrix (Fin m) (Fin m) ℝ := diagonal wStar + diagonal yStar * P.MMat
  have hK_lim : ∀ i j, Tendsto (fun v ↦ K v i j) atTop (𝓝 (KStar i j)) := fun i j ↦ by
    have hwi : Tendsto (fun v ↦ w v i) atTop (𝓝 (wStar i)) :=
      (continuous_apply i).tendsto _ |>.comp hw_lim
    have hyi : Tendsto (fun v ↦ y v i) atTop (𝓝 (yStar i)) :=
      (continuous_apply i).tendsto _ |>.comp hy_lim
    by_cases hij : i = j
    · subst hij; simpa [K, KStar, diagonal_apply_eq] using hwi.add (hyi.mul tendsto_const_nhds)
    · simpa [K, KStar, diagonal_apply_ne _ hij] using hyi.mul tendsto_const_nhds
  have hKinv_lim := tendsto_matrix_inv hK_lim hunit
  let b : ℕ → Fin m → ℝ := fun v ↦ P.NMat *ᵥ (x' - x v) + P.residual (x v) (y v) (w v)
  let a : ℕ → Fin m → ℝ := fun v i ↦
    -(y v i * w v i) + σ v * avgCompProduct (y v) (w v) - y v i * b v i
  let dy_v : ℕ → Fin m → ℝ := fun v ↦ Complementarity.lcpSearchDirX P.MMat (y v) (w v) (a v)
  let dw_v : ℕ → Fin m → ℝ := fun v ↦ Complementarity.lcpSearchDirS P.MMat (y v) (w v) (a v) + b v
  have hineq : ∀ v, 0 ≤ (lcpPIPAObjGradX P (x v) (y v) + Q v *ᵥ dx v) ⬝ᵥ (x' - x v - dx v) +
      lcpPIPAObjGradY P (x v) (y v) ⬝ᵥ (dy_v v - dy v) := fun v ↦ by
    have hspec := Complementarity.lcpSearchDir_spec hM (hint v).y_pos (hint v).w_pos (a v)
    have hpair := (lcpPIPA_lowerEq_iff_lcpSearchDir P (x v) (y v) (w v) (σ v) (dy_v v) (dw_v v)
      (x' - x v)).mpr ⟨by simp [dy_v, dw_v, b, hspec.1],
        fun i ↦ by simpa [dy_v, dw_v, b, a] using hspec.2 i⟩
    exact varIneq_of_isLCPPIPAQPSubproblemOpt_inactive P (hQ v) (hopt v) (hinact v) hx'
      hpair.1 hpair.2
  have hres_lim : ∀ i, Tendsto (fun v ↦ P.residual (x v) (y v) (w v) i) atTop (𝓝 0) := fun i ↦ by
    have hNx : Tendsto (fun v ↦ (P.NMat *ᵥ x v) i) atTop (𝓝 ((P.NMat *ᵥ xStar) i)) := by
      simp only [mulVec, dotProduct]
      exact tendsto_finset_sum_gen _ fun j _ ↦
        tendsto_const_nhds.mul ((continuous_apply j).tendsto _ |>.comp hx_lim)
    have hMy : Tendsto (fun v ↦ (P.MMat *ᵥ y v) i) atTop (𝓝 ((P.MMat *ᵥ yStar) i)) := by
      simp only [mulVec, dotProduct]
      exact tendsto_finset_sum_gen _ fun j _ ↦
        tendsto_const_nhds.mul ((continuous_apply j).tendsto _ |>.comp hy_lim)
    have hwi : Tendsto (fun v ↦ w v i) atTop (𝓝 (wStar i)) :=
      (continuous_apply i).tendsto _ |>.comp hw_lim
    have hres_star : P.qVec i + (P.NMat *ᵥ xStar) i + (P.MMat *ᵥ yStar) i - wStar i = 0 := by
      simpa [LCPMPECProblem.residual_apply] using congrFun hfeasStar.residual_eq_zero i
    have ht := (((tendsto_const_nhds (x := P.qVec i)).add hNx).add hMy).sub hwi
    rw [hres_star] at ht
    simpa [LCPMPECProblem.residual_apply] using ht
  have ha_lim : ∀ i, Tendsto (fun v ↦ a v i) atTop
      (𝓝 (-(yStar i * (P.NMat *ᵥ (x' - xStar)) i))) := fun i ↦ by
    have hN : Tendsto (fun v ↦ (P.NMat *ᵥ (x' - x v)) i) atTop
        (𝓝 ((P.NMat *ᵥ (x' - xStar)) i)) := by
      simp only [mulVec, dotProduct]
      exact tendsto_finset_sum_gen _ fun j _ ↦ tendsto_const_nhds.mul
        (tendsto_const_nhds.sub ((continuous_apply j).tendsto _ |>.comp hx_lim))
    have hb : Tendsto (fun v ↦ b v i) atTop (𝓝 ((P.NMat *ᵥ (x' - xStar)) i)) := by
      simpa [b] using hN.add (hres_lim i)
    have hyi := (continuous_apply i).tendsto _ |>.comp hy_lim
    have hwi := (continuous_apply i).tendsto _ |>.comp hw_lim
    have hyw0 : yStar i * wStar i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (hfeasStar.y_nonneg j) (hfeasStar.w_nonneg j)).mp
        hfeasStar.dotProduct_eq_zero i (Finset.mem_univ i)
    have ht := ((hyi.mul hwi).neg.add hσ_lim).sub (hyi.mul hb)
    simpa [a, hyw0] using ht
  have hdy'_eq : dy' = KStar⁻¹ *ᵥ (fun i ↦ -(yStar i * (P.NMat *ᵥ (x' - xStar)) i)) := by
    have hKdy' : KStar *ᵥ dy' = fun i ↦ -(yStar i * (P.NMat *ᵥ (x' - xStar)) i) := by
      ext i; have hi := congrFun hlin' i
      simp only [KStar, add_mulVec, mulVec_diagonal, ← mulVec_mulVec, mulVec_add, Pi.add_apply,
        Pi.zero_apply] at hi ⊢
      linarith
    have hmul := congrArg (KStar⁻¹ *ᵥ ·) hKdy'
    rwa [mulVec_mulVec, nonsing_inv_mul _ hunit, one_mulVec] at hmul
  have hdy_v_lim : ∀ i, Tendsto (fun v ↦ dy_v v i) atTop (𝓝 (dy' i)) := fun i ↦ by
    have hdy_eq : ∀ v, dy_v v i = ∑ j : Fin m, (K v)⁻¹ i j * a v j := fun v ↦ by
      simp [dy_v, Complementarity.lcpSearchDirX_apply, K, mulVec, dotProduct]
    simp_rw [hdy_eq]
    have hsum := tendsto_finset_sum_gen Finset.univ fun j _ ↦ (hKinv_lim i j).mul (ha_lim j)
    simpa [hdy'_eq, mulVec, dotProduct] using hsum
  have hrhs_lim : Tendsto (fun v ↦ (lcpPIPAObjGradX P (x v) (y v) + Q v *ᵥ dx v) ⬝ᵥ
      (x' - x v - dx v) + lcpPIPAObjGradY P (x v) (y v) ⬝ᵥ (dy_v v - dy v)) atTop
      (𝓝 (lcpPIPAObjGradX P xStar yStar ⬝ᵥ (x' - xStar) +
        lcpPIPAObjGradY P xStar yStar ⬝ᵥ dy')) := by
    have h1 := tendsto_finset_sum_gen Finset.univ fun i _ ↦
      (((continuous_apply i).tendsto _ |>.comp hgradX_lim).add
        ((continuous_apply i).tendsto _ |>.comp hQdx_lim)).mul
        (((tendsto_const_nhds (x := x' i)).sub ((continuous_apply i).tendsto _ |>.comp hx_lim)).sub
          ((continuous_apply i).tendsto _ |>.comp hdx_lim))
    have h2 := tendsto_finset_sum_gen Finset.univ fun j _ ↦
      ((continuous_apply j).tendsto _ |>.comp hgradY_lim).mul
        ((hdy_v_lim j).sub ((continuous_apply j).tendsto _ |>.comp hdy_lim))
    simpa [dotProduct] using h1.add h2
  exact ge_of_tendsto hrhs_lim (Eventually.of_forall hineq)

/-- **Computational Problem 2 (Section 7.2, lines 682–705 & 825–863)**: exact verification of all
numerical values, `QP₀` formulation, and exact unique global optimum `(![1 / 3], ![-5 / 9],
![-2 / 9])` for `compProblem2LCP` at `(![1], ![2], ![1])` with `σ₀ = 1 / 2`, `c = 10`,
`Q₀ = ![![1]]`. -/
theorem compProblem2LCP_qp0_setup_and_opt :
    let x0 : Fin 1 → ℝ := ![1]
    let y0 : Fin 1 → ℝ := ![2]
    let w0 : Fin 1 → ℝ := ![1]
    let Q0 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)]]
    compProblem2LCP.residual x0 y0 w0 = 0 ∧
      compProblem2LCP.phi x0 y0 w0 = 2 ∧
      avgCompProduct y0 w0 = 2 ∧
      lcpPIPAObjGradX compProblem2LCP x0 y0 = ![3] ∧
      lcpPIPAObjGradY compProblem2LCP x0 y0 = ![5] ∧
      (∀ dx dy : Fin 1 → ℝ,
        lcpPIPAQPObj compProblem2LCP x0 y0 Q0 dx dy =
          3 * dx 0 + 5 * dy 0 + (1 / 2 : ℝ) * (dx 0) ^ 2) ∧
      (∀ dx dy dw : Fin 1 → ℝ,
        IsLCPPIPAQPFeasible compProblem2LCP x0 y0 w0 10 (1 / 2 : ℝ) dx dy dw ↔
          -1 ≤ dx 0 ∧ (dx 0) ^ 2 ≤ 20 ∧ dx 0 + dy 0 - dw 0 = 0 ∧ dy 0 + 2 * dw 0 = -1) ∧
      IsLCPPIPAQPSubproblemOpt compProblem2LCP x0 y0 w0 Q0 10 (1 / 2 : ℝ)
        ![1 / 3] ![-5 / 9] ![-2 / 9] ∧
      lcpPIPAQPObj compProblem2LCP x0 y0 Q0 ![1 / 3] ![-5 / 9] = -(31 / 18 : ℝ) := by
  intro x0 y0 w0 Q0
  have hobj : ∀ a b, compProblem2LCP.obj a b =
      (1 / 2 : ℝ) * (a 0) ^ 2 + (a 0) * (b 0) + (b 0) ^ 2 := fun _ _ ↦ rfl
  have hupMat : compProblem2LCP.upperMat = Matrix.of ![![(-1 : ℝ)]] := rfl
  have hupRhs : compProblem2LCP.upperRhs = ![0] := rfl
  have hq : compProblem2LCP.qVec = ![-2] := rfl
  have hN : compProblem2LCP.NMat = Matrix.of ![![(1 : ℝ)]] := rfl
  have hM : compProblem2LCP.MMat = Matrix.of ![![(1 : ℝ)]] := rfl
  have hres : compProblem2LCP.residual x0 y0 w0 = 0 := by
    ext i; obtain rfl : i = 0 := Fin.eq_zero i
    rw [LCPMPECProblem.residual_apply]; simp only [hq, hN, hM, x0, y0, w0, mulVec, dotProduct,
      Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero, Pi.add_apply, Pi.sub_apply,
      Pi.zero_apply]
    norm_num
  have hphi : compProblem2LCP.phi x0 y0 w0 = 2 := by
    rw [LCPMPECProblem.phi_apply, hres, euclidNorm_zero, add_zero]
    simp only [y0, w0, dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero]; norm_num
  have havg : avgCompProduct y0 w0 = 2 := by
    simp only [avgCompProduct_def, y0, w0, dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero,
      Nat.cast_one, div_one]; norm_num
  have hgradX : lcpPIPAObjGradX compProblem2LCP x0 y0 = ![3] := by
    ext i; obtain rfl : i = 0 := Fin.eq_zero i
    have hp0 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt (x := x0)
    have hsq : HasFDerivAt (fun x' : Fin 1 → ℝ ↦ (1 / 2 : ℝ) * (x' 0) ^ 2)
        ((1 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) x0 := by
      have hm := (hp0.mul hp0).const_mul (1 / 2 : ℝ)
      refine hm.congr_of_eventuallyEq (Eventually.of_forall fun x' ↦ by simp [sq]) |>.congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [x0]; ring
    have hlin := (hp0.mul_const (y0 0)).add_const ((y0 0) ^ 2)
    have hf : HasFDerivAt (fun x' : Fin 1 → ℝ ↦ compProblem2LCP.obj x' y0)
        ((3 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) x0 := by
      refine (hsq.fun_add hlin).congr_of_eventuallyEq (Eventually.of_forall fun x' ↦ ?_)
        |>.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      · rw [hobj]; simp only [ContinuousLinearMap.proj_apply]; ring
      · simp [y0]; ring
    rw [lcpPIPAObjGradX_apply, hf.fderiv]; simp
  have hgradY : lcpPIPAObjGradY compProblem2LCP x0 y0 = ![5] := by
    ext i; obtain rfl : i = 0 := Fin.eq_zero i
    have hp0 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt (x := y0)
    have hlin := (hp0.const_mul (x0 0)).const_add ((1 / 2 : ℝ) * (x0 0) ^ 2)
    have hsq : HasFDerivAt (fun y' : Fin 1 → ℝ ↦ (y' 0) ^ 2)
        ((4 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) y0 := by
      refine (hp0.mul hp0).congr_of_eventuallyEq (Eventually.of_forall fun y' ↦ by simp [sq])
        |>.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [y0]; ring
    have hf : HasFDerivAt (fun y' : Fin 1 → ℝ ↦ compProblem2LCP.obj x0 y')
        ((5 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) y0 := by
      refine (hlin.fun_add hsq).congr_of_eventuallyEq (Eventually.of_forall fun y' ↦ ?_)
        |>.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      · rw [hobj]; simp only [ContinuousLinearMap.proj_apply]
      · simp [x0]; ring
    rw [lcpPIPAObjGradY_apply, hf.fderiv]; simp
  have hqpObj : ∀ dx dy : Fin 1 → ℝ, lcpPIPAQPObj compProblem2LCP x0 y0 Q0 dx dy =
      3 * dx 0 + 5 * dy 0 + (1 / 2 : ℝ) * (dx 0) ^ 2 := fun dx dy ↦ by
    rw [lcpPIPAQPObj_apply, hgradX, hgradY]
    simp [dotProduct, Q0, mulVec]; ring
  have hfeas_iff : ∀ dx dy dw : Fin 1 → ℝ,
      IsLCPPIPAQPFeasible compProblem2LCP x0 y0 w0 10 (1 / 2 : ℝ) dx dy dw ↔
        -1 ≤ dx 0 ∧ (dx 0) ^ 2 ≤ 20 ∧ dx 0 + dy 0 - dw 0 = 0 ∧ dy 0 + 2 * dw 0 = -1 := by
    intro dx dy dw; rw [isLCPPIPAQPFeasible_iff, hphi, hres, havg, neg_zero]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      rw [LCPMPECProblem.mem_upperSet_iff] at h1
      have h10' := h1 0; rw [hupMat, hupRhs] at h10'
      simp only [mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero,
        Pi.add_apply, x0] at h10'
      have h20 := congrFun h2 0
      simp only [mulVec_diagonal, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
        y0, w0, Matrix.cons_val_zero] at h20
      have h30 := congrFun h3 0; rw [hN, hM] at h30
      simp only [mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero,
        Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at h30
      rw [euclidNorm_sq] at h4; simp only [dotProduct, Fin.sum_univ_one] at h4
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨fun j ↦ ?_, ?_, ?_, ?_⟩
      · obtain rfl : j = 0 := Fin.eq_zero j; rw [hupMat, hupRhs]
        simp only [mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero,
          Pi.add_apply, x0]; linarith
      · ext i; obtain rfl : i = 0 := Fin.eq_zero i
        simp only [mulVec_diagonal, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
          smul_eq_mul, mul_one, y0, w0, Matrix.cons_val_zero]; linarith
      · ext i; obtain rfl : i = 0 := Fin.eq_zero i; rw [hN, hM]
        simp only [mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero,
          Pi.sub_apply, Pi.add_apply, Pi.zero_apply]; linarith
      · rw [euclidNorm_sq]; simp only [dotProduct, Fin.sum_univ_one]; linarith
  have hopt : IsLCPPIPAQPSubproblemOpt compProblem2LCP x0 y0 w0 Q0 10 (1 / 2 : ℝ)
      ![1 / 3] ![-5 / 9] ![-2 / 9] := by
    refine ⟨(hfeas_iff _ _ _).mpr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
      fun dx' dy' dw' h' ↦ ?_⟩
    obtain ⟨_, _, h3, h4⟩ := (hfeas_iff dx' dy' dw').mp h'
    rw [hqpObj, hqpObj]
    have hdy' : dy' 0 = -(1 + 2 * dx' 0) / 3 := by linarith
    simp only [Matrix.cons_val_zero]; rw [hdy']
    have hsq : 0 ≤ (1 / 2 : ℝ) * (dx' 0 - 1 / 3) ^ 2 := by positivity
    linarith
  refine ⟨hres, hphi, havg, hgradX, hgradY, hqpObj, hfeas_iff, hopt, ?_⟩
  rw [hqpObj]; norm_num

end DichotomyAndCompProblem2
end Papers.arxiv_2604_15690
