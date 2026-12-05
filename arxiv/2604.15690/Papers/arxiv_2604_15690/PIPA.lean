module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiguang Yu, "Optimization Workshop Notes for Mathematical Programming with Equilibrium Constraints
Algorithms: Penalty Interior-Point, Implicit-Programming, and Piecewise SQP", arXiv:2604.15690
(v1, 2026-04-17), https://arxiv.org/abs/2604.15690v1. Original paper copyright (c) 2026 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Optimization.Complementarity.MixedP
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Papers.arxiv_2604_15690.Defs

import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Penalty Interior-Point Algorithm (PIPA) for MPECs

Formalization of Section 3 and Practice / Proof Problems 1–2 of Jiguang Yu's MPEC workshop notes
(`ch6ed2.tex`, `arXiv:2604.15690v1`):

1. **Direction-finding QP (`\eqref{eq:pipa-qp}`, `\eqref{eq:stepp_size}`)**: partial gradients
   `pipaObjGradX/Y/W/Z`, partial Jacobians `pipaEqJacX/Y/W/Z`, `IsPIPAQPFeasible`, `pipaQPObj`,
   and `IsPIPAQPSubproblemOpt`.
2. **Well-posedness (Subsection 3.4, Proof Problem 1)**: column linear independence under
   `Complementarity.IsMixedP`, T/F (ii) non-posDef counterexample, unique lower step under
   `Complementarity.IsMixedP0`, and unique QP optimality under `Q.PosDef`.
3. **Merit directional derivative and line search (Subsection 3.5, Proof Problem 2)**: partial
   gradients `pipaPhiGradX/Y/W/Z`, exact directional derivative `-2‖F‖^2 - (1 - σ) y^T w`,
   penalty-merit descent, and Armijo step existence preserving positivity and centrality.
4. **Accumulation, step-suppression, and non-stationary convergence (Subsection 3.5)**: compact
   sublevel accumulation points, vanishing `euclidNorm (dx^v) → 0`, and a constructive
   counterexample witness showing unit-step PIPA iterates converging to a feasible non-stationary
   point.

## Main declarations

- `pipaObjGradX`, `pipaObjGradY`, `pipaObjGradW`, `pipaObjGradZ`, `pipaEqJacX`, `pipaEqJacY`,
  `pipaEqJacW`, `pipaEqJacZ`, `IsPIPAQPFeasible`, `pipaQPObj`, `IsPIPAQPSubproblemOpt`.
- `pipa_mixedColRep_linearIndependent_of_isMixedP`, `pipa_not_posDef_of_isMixedP_counterexample`,
  `existsUnique_pipaLowerStep_of_isMixedP0`, `existsUnique_isPIPAQPSubproblemOpt_of_posDef`.
- `pipaPhiGradX`, `pipaPhiGradY`, `pipaPhiGradW`, `pipaPhiGradZ`, `fderiv_phi_apply`,
  `pipaPhiGrad_dotProduct_eq`, `pipaPhiGrad_dotProduct_eq_of_isPIPAQPFeasible`,
  `pipaPhiGrad_dotProduct_neg`, `fderiv_penaltyMerit_apply`,
  `exists_penalty_threshold_dirDeriv_neg`, `exists_pipa_lineSearch_step_of_penalty`,
  `exists_pipa_lineSearch_step`.
- `exists_subseq_tendsto_of_compact_sublevel`, `isFeasible_of_tendsto_phi_zero`,
  `euclidNorm_dx_le_of_step_bound`, `tendsto_euclidNorm_dx_zero_of_step_bound`,
  `exists_pipa_nonstationary_convergence_witness`.

## Source correspondence

Anchored to `ch6ed2.tex` (`arXiv:2604.15690v1`):
- `\label{eq:pipa-qp}`, `\label{eq:stepp_size}` (Subsection 3.3): `pipaObjGrad*`, `pipaEqJac*`,
  `IsPIPAQPFeasible`, `pipaQPObj`, `IsPIPAQPSubproblemOpt`.
- Subsection 3.4 & T/F (ii) & Proof Problem 1: `pipa_mixedColRep_linearIndependent_of_isMixedP`,
  `pipa_not_posDef_of_isMixedP_counterexample`, `existsUnique_pipaLowerStep_of_isMixedP0`,
  `existsUnique_isPIPAQPSubproblemOpt_of_posDef`.
- Subsection 3.5 & Proof Problem 2: `pipaPhiGrad*`, `fderiv_phi_apply`,
  `pipaPhiGrad_dotProduct_eq`, `exists_penalty_threshold_dirDeriv_neg`,
  `exists_pipa_lineSearch_step_of_penalty`, `exists_pipa_lineSearch_step`.
- Subsection 3.5 & T/F (iii): `exists_subseq_tendsto_of_compact_sublevel`,
  `isFeasible_of_tendsto_phi_zero`, `tendsto_euclidNorm_dx_zero_of_step_bound`,
  `exists_pipa_nonstationary_convergence_witness`.

## Formalization Notes

- Section 3.5 (lines 305–310) notes that global convergence to a stationary point fails in
  general under `\eqref{eq:stepp_size}` due to step suppression (`dx^v → 0` before stationarity);
  this is constructively verified in `exists_pipa_nonstationary_convergence_witness`.
-/
@[expose] public section
open Filter Matrix Set
open scoped Topology BigOperators NNReal
namespace Papers.arxiv_2604_15690

/-! ### 1. PIPA QP Direction-Finding Subproblem -/

section DerivativesAndQP
variable {n m l k : ℕ} (P : MPECProgram n m l k)

/-- Partial gradient `∇_x f(x, y, w, z)` computed via `fderiv ℝ`. -/
noncomputable def pipaObjGradX (x : Fin n → ℝ) (y w : Fin m → ℝ) (z : Fin l → ℝ) : Fin n → ℝ :=
  fun i ↦ fderiv ℝ (fun x' ↦ P.obj x' y w z) x (Pi.single i 1)
theorem pipaObjGradX_def (x : Fin n → ℝ) (y w : Fin m → ℝ) (z : Fin l → ℝ) :
    pipaObjGradX P x y w z = fun i ↦ fderiv ℝ (fun x' ↦ P.obj x' y w z) x (Pi.single i 1) := rfl
@[simp, grind =] theorem pipaObjGradX_apply (x : Fin n → ℝ) (y w : Fin m → ℝ) (z : Fin l → ℝ)
    (i : Fin n) : pipaObjGradX P x y w z i = fderiv ℝ (fun x' ↦ P.obj x' y w z) x (Pi.single i 1) :=
  rfl
/-- Partial gradient `∇_y f(x, y, w, z)` computed via `fderiv ℝ`. -/
noncomputable def pipaObjGradY (x : Fin n → ℝ) (y w : Fin m → ℝ) (z : Fin l → ℝ) : Fin m → ℝ :=
  fun i ↦ fderiv ℝ (fun y' ↦ P.obj x y' w z) y (Pi.single i 1)
theorem pipaObjGradY_def (x : Fin n → ℝ) (y w : Fin m → ℝ) (z : Fin l → ℝ) :
    pipaObjGradY P x y w z = fun i ↦ fderiv ℝ (fun y' ↦ P.obj x y' w z) y (Pi.single i 1) := rfl
@[simp, grind =] theorem pipaObjGradY_apply (x : Fin n → ℝ) (y w : Fin m → ℝ) (z : Fin l → ℝ)
    (i : Fin m) : pipaObjGradY P x y w z i = fderiv ℝ (fun y' ↦ P.obj x y' w z) y (Pi.single i 1) :=
  rfl
/-- Partial gradient `∇_w f(x, y, w, z)` computed via `fderiv ℝ`. -/
noncomputable def pipaObjGradW (x : Fin n → ℝ) (y w : Fin m → ℝ) (z : Fin l → ℝ) : Fin m → ℝ :=
  fun i ↦ fderiv ℝ (fun w' ↦ P.obj x y w' z) w (Pi.single i 1)
theorem pipaObjGradW_def (x : Fin n → ℝ) (y w : Fin m → ℝ) (z : Fin l → ℝ) :
    pipaObjGradW P x y w z = fun i ↦ fderiv ℝ (fun w' ↦ P.obj x y w' z) w (Pi.single i 1) := rfl
@[simp, grind =] theorem pipaObjGradW_apply (x : Fin n → ℝ) (y w : Fin m → ℝ) (z : Fin l → ℝ)
    (i : Fin m) : pipaObjGradW P x y w z i = fderiv ℝ (fun w' ↦ P.obj x y w' z) w (Pi.single i 1) :=
  rfl
/-- Partial gradient `∇_z f(x, y, w, z)` computed via `fderiv ℝ`. -/
noncomputable def pipaObjGradZ (x : Fin n → ℝ) (y w : Fin m → ℝ) (z : Fin l → ℝ) : Fin l → ℝ :=
  fun i ↦ fderiv ℝ (fun z' ↦ P.obj x y w z') z (Pi.single i 1)
theorem pipaObjGradZ_def (x : Fin n → ℝ) (y w : Fin m → ℝ) (z : Fin l → ℝ) :
    pipaObjGradZ P x y w z = fun i ↦ fderiv ℝ (fun z' ↦ P.obj x y w z') z (Pi.single i 1) := rfl
@[simp, grind =] theorem pipaObjGradZ_apply (x : Fin n → ℝ) (y w : Fin m → ℝ) (z : Fin l → ℝ)
    (i : Fin l) : pipaObjGradZ P x y w z i = fderiv ℝ (fun z' ↦ P.obj x y w z') z (Pi.single i 1) :=
  rfl

/-- Partial Jacobian `∇_x F(x, y, w, z)` computed via `fderiv ℝ`. -/
noncomputable def pipaEqJacX (x : Fin n → ℝ) (y w : Fin m → ℝ) (z : Fin l → ℝ) :
    Matrix (Fin (m + l)) (Fin n) ℝ :=
  Matrix.of fun r i ↦ fderiv ℝ (fun x' ↦ P.eqMap x' y w z) x (Pi.single i 1) r
theorem pipaEqJacX_def (x : Fin n → ℝ) (y w : Fin m → ℝ) (z : Fin l → ℝ) : pipaEqJacX P x y w z =
    Matrix.of fun r i ↦ fderiv ℝ (fun x' ↦ P.eqMap x' y w z) x (Pi.single i 1) r := rfl
@[simp, grind =] theorem pipaEqJacX_apply (x : Fin n → ℝ) (y w : Fin m → ℝ) (z : Fin l → ℝ)
    (r : Fin (m + l)) (i : Fin n) :
    pipaEqJacX P x y w z r i = fderiv ℝ (fun x' ↦ P.eqMap x' y w z) x (Pi.single i 1) r := rfl
/-- Partial Jacobian `∇_y F(x, y, w, z)` computed via `fderiv ℝ`. -/
noncomputable def pipaEqJacY (x : Fin n → ℝ) (y w : Fin m → ℝ) (z : Fin l → ℝ) :
    Matrix (Fin (m + l)) (Fin m) ℝ :=
  Matrix.of fun r i ↦ fderiv ℝ (fun y' ↦ P.eqMap x y' w z) y (Pi.single i 1) r
theorem pipaEqJacY_def (x : Fin n → ℝ) (y w : Fin m → ℝ) (z : Fin l → ℝ) : pipaEqJacY P x y w z =
    Matrix.of fun r i ↦ fderiv ℝ (fun y' ↦ P.eqMap x y' w z) y (Pi.single i 1) r := rfl
@[simp, grind =] theorem pipaEqJacY_apply (x : Fin n → ℝ) (y w : Fin m → ℝ) (z : Fin l → ℝ)
    (r : Fin (m + l)) (i : Fin m) :
    pipaEqJacY P x y w z r i = fderiv ℝ (fun y' ↦ P.eqMap x y' w z) y (Pi.single i 1) r := rfl
/-- Partial Jacobian `∇_w F(x, y, w, z)` computed via `fderiv ℝ`. -/
noncomputable def pipaEqJacW (x : Fin n → ℝ) (y w : Fin m → ℝ) (z : Fin l → ℝ) :
    Matrix (Fin (m + l)) (Fin m) ℝ :=
  Matrix.of fun r i ↦ fderiv ℝ (fun w' ↦ P.eqMap x y w' z) w (Pi.single i 1) r
theorem pipaEqJacW_def (x : Fin n → ℝ) (y w : Fin m → ℝ) (z : Fin l → ℝ) : pipaEqJacW P x y w z =
    Matrix.of fun r i ↦ fderiv ℝ (fun w' ↦ P.eqMap x y w' z) w (Pi.single i 1) r := rfl
@[simp, grind =] theorem pipaEqJacW_apply (x : Fin n → ℝ) (y w : Fin m → ℝ) (z : Fin l → ℝ)
    (r : Fin (m + l)) (i : Fin m) :
    pipaEqJacW P x y w z r i = fderiv ℝ (fun w' ↦ P.eqMap x y w' z) w (Pi.single i 1) r := rfl
/-- Partial Jacobian `∇_z F(x, y, w, z)` computed via `fderiv ℝ`. -/
noncomputable def pipaEqJacZ (x : Fin n → ℝ) (y w : Fin m → ℝ) (z : Fin l → ℝ) :
    Matrix (Fin (m + l)) (Fin l) ℝ :=
  Matrix.of fun r i ↦ fderiv ℝ (fun z' ↦ P.eqMap x y w z') z (Pi.single i 1) r
theorem pipaEqJacZ_def (x : Fin n → ℝ) (y w : Fin m → ℝ) (z : Fin l → ℝ) : pipaEqJacZ P x y w z =
    Matrix.of fun r i ↦ fderiv ℝ (fun z' ↦ P.eqMap x y w z') z (Pi.single i 1) r := rfl
@[simp, grind =] theorem pipaEqJacZ_apply (x : Fin n → ℝ) (y w : Fin m → ℝ) (z : Fin l → ℝ)
    (r : Fin (m + l)) (i : Fin l) :
    pipaEqJacZ P x y w z r i = fderiv ℝ (fun z' ↦ P.eqMap x y w z') z (Pi.single i 1) r := rfl

private lemma gradVec_dotProduct_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : (ι → ℝ) →L[ℝ] ℝ) (v : ι → ℝ) : (fun i ↦ L (Pi.single i 1)) ⬝ᵥ v = L v := by
  have hv : v = ∑ i : ι, v i • Pi.single i (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  rw [map_sum]; simp [dotProduct, map_smul, mul_comm]

private lemma jacMat_mulVec_eq {ι ρ : Type*} [Fintype ι] [DecidableEq ι]
    (L : (ι → ℝ) →L[ℝ] (ρ → ℝ)) (v : ι → ℝ) :
    (Matrix.of fun r i ↦ L (Pi.single i 1) r) *ᵥ v = L v := by
  ext r; simpa [mulVec, dotProduct] using
    gradVec_dotProduct_eq ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ρ ↦ ℝ) r).comp L) v

private lemma blockTuple_fderiv_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ) → E}
    {x : Fin n → ℝ} {y w : Fin m → ℝ} {z : Fin l → ℝ} (hg : DifferentiableAt ℝ g (x, y, w, z))
    (dx : Fin n → ℝ) (dy dw : Fin m → ℝ) (dz : Fin l → ℝ) :
    fderiv ℝ (fun x' ↦ g (x', y, w, z)) x dx + fderiv ℝ (fun y' ↦ g (x, y', w, z)) y dy +
      fderiv ℝ (fun w' ↦ g (x, y, w', z)) w dw + fderiv ℝ (fun z' ↦ g (x, y, w, z')) z dz =
      fderiv ℝ g (x, y, w, z) (dx, dy, dw, dz) := by
  have hD := hg.hasFDerivAt
  have h1 : HasFDerivAt (fun x' : Fin n → ℝ ↦ g (x', y, w, z))
      ((fderiv ℝ g (x, y, w, z)).comp ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod
        (0 : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ)))) x :=
    hD.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const (y, w, z) x))
  have h2 : HasFDerivAt (fun y' : Fin m → ℝ ↦ g (x, y', w, z))
      ((fderiv ℝ g (x, y, w, z)).comp ((0 : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)).prod
        ((ContinuousLinearMap.id ℝ (Fin m → ℝ)).prod
          (0 : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) × (Fin l → ℝ))))) y :=
    hD.comp y ((hasFDerivAt_const x y).prodMk
      ((hasFDerivAt_id y).prodMk (hasFDerivAt_const (w, z) y)))
  have h3 : HasFDerivAt (fun w' : Fin m → ℝ ↦ g (x, y, w', z))
      ((fderiv ℝ g (x, y, w, z)).comp ((0 : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)).prod
        ((0 : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)).prod
          ((ContinuousLinearMap.id ℝ (Fin m → ℝ)).prod
            (0 : (Fin m → ℝ) →L[ℝ] (Fin l → ℝ)))))) w :=
    hD.comp w ((hasFDerivAt_const x w).prodMk
      ((hasFDerivAt_const y w).prodMk ((hasFDerivAt_id w).prodMk (hasFDerivAt_const z w))))
  have h4 : HasFDerivAt (fun z' : Fin l → ℝ ↦ g (x, y, w, z'))
      ((fderiv ℝ g (x, y, w, z)).comp ((0 : (Fin l → ℝ) →L[ℝ] (Fin n → ℝ)).prod
        ((0 : (Fin l → ℝ) →L[ℝ] (Fin m → ℝ)).prod
          ((0 : (Fin l → ℝ) →L[ℝ] (Fin m → ℝ)).prod
            (ContinuousLinearMap.id ℝ (Fin l → ℝ)))))) z :=
    hD.comp z ((hasFDerivAt_const x z).prodMk
      ((hasFDerivAt_const y z).prodMk ((hasFDerivAt_const w z).prodMk (hasFDerivAt_id z))))
  rw [h1.fderiv, h2.fderiv, h3.fderiv, h4.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply]
  rw [← map_add, ← map_add, ← map_add]; congr 1; ext <;> simp

/-- Exact decomposition of the joint directional derivative of `P.obj` into `pipaObjGrad*`. -/
theorem pipaObjGrad_dotProduct_eq_fderiv {x : Fin n → ℝ} {y w : Fin m → ℝ} {z : Fin l → ℝ}
    (hf : DifferentiableAt ℝ (fun u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ) ↦
        P.obj u.1 u.2.1 u.2.2.1 u.2.2.2) (x, y, w, z))
    (dx : Fin n → ℝ) (dy dw : Fin m → ℝ) (dz : Fin l → ℝ) :
    pipaObjGradX P x y w z ⬝ᵥ dx + pipaObjGradY P x y w z ⬝ᵥ dy +
      pipaObjGradW P x y w z ⬝ᵥ dw + pipaObjGradZ P x y w z ⬝ᵥ dz =
      fderiv ℝ (fun u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ) ↦
        P.obj u.1 u.2.1 u.2.2.1 u.2.2.2) (x, y, w, z) (dx, dy, dw, dz) := by
  rw [pipaObjGradX_def, pipaObjGradY_def, pipaObjGradW_def, pipaObjGradZ_def,
    gradVec_dotProduct_eq, gradVec_dotProduct_eq, gradVec_dotProduct_eq, gradVec_dotProduct_eq]
  exact blockTuple_fderiv_sum hf dx dy dw dz

/-- Exact decomposition of the joint directional derivative of `P.eqMap` into `pipaEqJac*`. -/
theorem pipaEqJac_mulVec_eq_fderiv {x : Fin n → ℝ} {y w : Fin m → ℝ} {z : Fin l → ℝ}
    (hF : DifferentiableAt ℝ (fun u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ) ↦
        P.eqMap u.1 u.2.1 u.2.2.1 u.2.2.2) (x, y, w, z))
    (dx : Fin n → ℝ) (dy dw : Fin m → ℝ) (dz : Fin l → ℝ) :
    pipaEqJacX P x y w z *ᵥ dx + pipaEqJacY P x y w z *ᵥ dy +
      pipaEqJacW P x y w z *ᵥ dw + pipaEqJacZ P x y w z *ᵥ dz =
      fderiv ℝ (fun u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ) ↦
        P.eqMap u.1 u.2.1 u.2.2.1 u.2.2.2) (x, y, w, z) (dx, dy, dw, dz) := by
  rw [pipaEqJacX_def, pipaEqJacY_def, pipaEqJacW_def, pipaEqJacZ_def,
    jacMat_mulVec_eq, jacMat_mulVec_eq, jacMat_mulVec_eq, jacMat_mulVec_eq]
  exact blockTuple_fderiv_sum hF dx dy dw dz

/-- Feasibility predicate for the PIPA QP direction-finding subproblem `\eqref{eq:pipa-qp}` and
step-size restriction `\eqref{eq:stepp_size}`. -/
noncomputable def IsPIPAQPFeasible
    (x : Fin n → ℝ) (y w : Fin m → ℝ) (z : Fin l → ℝ) (c σ : ℝ)
    (dx : Fin n → ℝ) (dy dw : Fin m → ℝ) (dz : Fin l → ℝ) : Prop :=
  x + dx ∈ P.upperSet ∧ euclidNorm dx ^ 2 ≤ c * (euclidNorm (P.eqMap x y w z) + y ⬝ᵥ w) ∧
    pipaEqJacX P x y w z *ᵥ dx + pipaEqJacY P x y w z *ᵥ dy +
      pipaEqJacW P x y w z *ᵥ dw + pipaEqJacZ P x y w z *ᵥ dz = -P.eqMap x y w z ∧
    diagonal w *ᵥ dy + diagonal y *ᵥ dw =
      -(fun i ↦ y i * w i) + (σ * avgCompProduct y w) • (fun _ ↦ 1)
theorem isPIPAQPFeasible_def (x : Fin n → ℝ) (y w : Fin m → ℝ) (z : Fin l → ℝ) (c σ : ℝ)
    (dx : Fin n → ℝ) (dy dw : Fin m → ℝ) (dz : Fin l → ℝ) :
    IsPIPAQPFeasible P x y w z c σ dx dy dw dz ↔ x + dx ∈ P.upperSet ∧
      euclidNorm dx ^ 2 ≤ c * (euclidNorm (P.eqMap x y w z) + y ⬝ᵥ w) ∧
      pipaEqJacX P x y w z *ᵥ dx + pipaEqJacY P x y w z *ᵥ dy +
        pipaEqJacW P x y w z *ᵥ dw + pipaEqJacZ P x y w z *ᵥ dz = -P.eqMap x y w z ∧
      diagonal w *ᵥ dy + diagonal y *ᵥ dw =
        -(fun i ↦ y i * w i) + (σ * avgCompProduct y w) • (fun _ ↦ 1) := Iff.rfl
@[simp, grind =] theorem isPIPAQPFeasible_iff {x : Fin n → ℝ} {y w : Fin m → ℝ} {z : Fin l → ℝ}
    {c σ : ℝ} {dx : Fin n → ℝ} {dy dw : Fin m → ℝ} {dz : Fin l → ℝ} :
    IsPIPAQPFeasible P x y w z c σ dx dy dw dz ↔ x + dx ∈ P.upperSet ∧
      euclidNorm dx ^ 2 ≤ c * (euclidNorm (P.eqMap x y w z) + y ⬝ᵥ w) ∧
      pipaEqJacX P x y w z *ᵥ dx + pipaEqJacY P x y w z *ᵥ dy +
        pipaEqJacW P x y w z *ᵥ dw + pipaEqJacZ P x y w z *ᵥ dz = -P.eqMap x y w z ∧
      diagonal w *ᵥ dy + diagonal y *ᵥ dw =
        -(fun i ↦ y i * w i) + (σ * avgCompProduct y w) • (fun _ ↦ 1) := Iff.rfl

section FeasibleProjections
variable {P} {x : Fin n → ℝ} {y w : Fin m → ℝ} {z : Fin l → ℝ} {c σ : ℝ}
  {dx : Fin n → ℝ} {dy dw : Fin m → ℝ} {dz : Fin l → ℝ}
theorem IsPIPAQPFeasible.upper_mem (h : IsPIPAQPFeasible P x y w z c σ dx dy dw dz) :
    x + dx ∈ P.upperSet := h.1
theorem IsPIPAQPFeasible.step_sq_le (h : IsPIPAQPFeasible P x y w z c σ dx dy dw dz) :
    euclidNorm dx ^ 2 ≤ c * (euclidNorm (P.eqMap x y w z) + y ⬝ᵥ w) := h.2.1
theorem IsPIPAQPFeasible.eq_linear (h : IsPIPAQPFeasible P x y w z c σ dx dy dw dz) :
    pipaEqJacX P x y w z *ᵥ dx + pipaEqJacY P x y w z *ᵥ dy +
      pipaEqJacW P x y w z *ᵥ dw + pipaEqJacZ P x y w z *ᵥ dz = -P.eqMap x y w z := h.2.2.1
theorem IsPIPAQPFeasible.comp_linear (h : IsPIPAQPFeasible P x y w z c σ dx dy dw dz) :
    diagonal w *ᵥ dy + diagonal y *ᵥ dw =
      -(fun i ↦ y i * w i) + (σ * avgCompProduct y w) • (fun _ ↦ 1) := h.2.2.2
/-- Coordinatewise centering equation `w i * dy i + y i * dw i = -(y i * w i) + σ * μ`. -/
theorem IsPIPAQPFeasible.comp_apply (h : IsPIPAQPFeasible P x y w z c σ dx dy dw dz) (i : Fin m) :
    w i * dy i + y i * dw i = -(y i * w i) + σ * avgCompProduct y w := by
  simpa [mulVec_diagonal] using congrFun h.comp_linear i
end FeasibleProjections

/-- Objective function of the PIPA QP subproblem `\eqref{eq:pipa-qp}`. -/
noncomputable def pipaQPObj
    (x : Fin n → ℝ) (y w : Fin m → ℝ) (z : Fin l → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (dx : Fin n → ℝ) (dy dw : Fin m → ℝ) (dz : Fin l → ℝ) : ℝ :=
  pipaObjGradX P x y w z ⬝ᵥ dx + pipaObjGradY P x y w z ⬝ᵥ dy +
    pipaObjGradW P x y w z ⬝ᵥ dw + pipaObjGradZ P x y w z ⬝ᵥ dz + (1 / 2 : ℝ) * (dx ⬝ᵥ (Q *ᵥ dx))
theorem pipaQPObj_def (x : Fin n → ℝ) (y w : Fin m → ℝ) (z : Fin l → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (dx : Fin n → ℝ) (dy dw : Fin m → ℝ) (dz : Fin l → ℝ) :
    pipaQPObj P x y w z Q dx dy dw dz = pipaObjGradX P x y w z ⬝ᵥ dx +
      pipaObjGradY P x y w z ⬝ᵥ dy + pipaObjGradW P x y w z ⬝ᵥ dw +
      pipaObjGradZ P x y w z ⬝ᵥ dz + (1 / 2 : ℝ) * (dx ⬝ᵥ (Q *ᵥ dx)) := rfl
@[simp, grind =] theorem pipaQPObj_apply (x : Fin n → ℝ) (y w : Fin m → ℝ) (z : Fin l → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (dx : Fin n → ℝ) (dy dw : Fin m → ℝ) (dz : Fin l → ℝ) :
    pipaQPObj P x y w z Q dx dy dw dz = pipaObjGradX P x y w z ⬝ᵥ dx +
      pipaObjGradY P x y w z ⬝ᵥ dy + pipaObjGradW P x y w z ⬝ᵥ dw +
      pipaObjGradZ P x y w z ⬝ᵥ dz + (1 / 2 : ℝ) * (dx ⬝ᵥ (Q *ᵥ dx)) := rfl
/-- Connection between `pipaQPObj` and `Optimization.qpObj` in the `dx` variable. -/
theorem pipaQPObj_eq_qpObj_add (x : Fin n → ℝ) (y w : Fin m → ℝ) (z : Fin l → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (dx : Fin n → ℝ) (dy dw : Fin m → ℝ) (dz : Fin l → ℝ) :
    pipaQPObj P x y w z Q dx dy dw dz =
      Optimization.qpObj Q (pipaObjGradX P x y w z) dx + pipaObjGradY P x y w z ⬝ᵥ dy +
        pipaObjGradW P x y w z ⬝ᵥ dw + pipaObjGradZ P x y w z ⬝ᵥ dz := by
  rw [pipaQPObj_apply, Optimization.qpObj_def]; ring

/-- Optimality predicate for the PIPA QP direction-finding subproblem `\eqref{eq:pipa-qp}`. -/
noncomputable def IsPIPAQPSubproblemOpt (x : Fin n → ℝ) (y w : Fin m → ℝ) (z : Fin l → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c σ : ℝ) (dx : Fin n → ℝ) (dy dw : Fin m → ℝ)
    (dz : Fin l → ℝ) : Prop :=
  IsPIPAQPFeasible P x y w z c σ dx dy dw dz ∧
    ∀ dx' dy' dw' dz', IsPIPAQPFeasible P x y w z c σ dx' dy' dw' dz' →
      pipaQPObj P x y w z Q dx dy dw dz ≤ pipaQPObj P x y w z Q dx' dy' dw' dz'
theorem isPIPAQPSubproblemOpt_def (x : Fin n → ℝ) (y w : Fin m → ℝ) (z : Fin l → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c σ : ℝ) (dx : Fin n → ℝ) (dy dw : Fin m → ℝ)
    (dz : Fin l → ℝ) : IsPIPAQPSubproblemOpt P x y w z Q c σ dx dy dw dz ↔
      IsPIPAQPFeasible P x y w z c σ dx dy dw dz ∧ ∀ dx' dy' dw' dz',
        IsPIPAQPFeasible P x y w z c σ dx' dy' dw' dz' →
          pipaQPObj P x y w z Q dx dy dw dz ≤ pipaQPObj P x y w z Q dx' dy' dw' dz' := Iff.rfl
@[simp, grind =] theorem isPIPAQPSubproblemOpt_iff {x : Fin n → ℝ} {y w : Fin m → ℝ}
    {z : Fin l → ℝ} {Q : Matrix (Fin n) (Fin n) ℝ} {c σ : ℝ} {dx : Fin n → ℝ}
    {dy dw : Fin m → ℝ} {dz : Fin l → ℝ} :
    IsPIPAQPSubproblemOpt P x y w z Q c σ dx dy dw dz ↔
      IsPIPAQPFeasible P x y w z c σ dx dy dw dz ∧ ∀ dx' dy' dw' dz',
        IsPIPAQPFeasible P x y w z c σ dx' dy' dw' dz' →
          pipaQPObj P x y w z Q dx dy dw dz ≤ pipaQPObj P x y w z Q dx' dy' dw' dz' := Iff.rfl
section OptProjections
variable {P} {x : Fin n → ℝ} {y w : Fin m → ℝ} {z : Fin l → ℝ}
  {Q : Matrix (Fin n) (Fin n) ℝ} {c σ : ℝ} {dx : Fin n → ℝ} {dy dw : Fin m → ℝ} {dz : Fin l → ℝ}
theorem IsPIPAQPSubproblemOpt.feasible (h : IsPIPAQPSubproblemOpt P x y w z Q c σ dx dy dw dz) :
    IsPIPAQPFeasible P x y w z c σ dx dy dw dz := h.1
theorem IsPIPAQPSubproblemOpt.le_of_feasible
    (h : IsPIPAQPSubproblemOpt P x y w z Q c σ dx dy dw dz) {dx' : Fin n → ℝ}
    {dy' dw' : Fin m → ℝ} {dz' : Fin l → ℝ} (h' : IsPIPAQPFeasible P x y w z c σ dx' dy' dw' dz') :
    pipaQPObj P x y w z Q dx dy dw dz ≤ pipaQPObj P x y w z Q dx' dy' dw' dz' :=
  h.2 dx' dy' dw' dz' h'
end OptProjections
end DerivativesAndQP

/-! ### 2. Well-Posedness Mechanism (Mixed-P, Mixed-P₀, and QP Existence/Uniqueness) -/

section WellPosedness

/-- **Proof Problem 1(b)**: under `Complementarity.IsMixedP A B C`, every column representative
`[A_α B_{\overline{α}} C]` (`α : Finset (Fin m)`) has linearly independent columns over `ℝ`. -/
theorem pipa_mixedColRep_linearIndependent_of_isMixedP {m l : ℕ}
    {A B : Matrix (Fin (m + l)) (Fin m) ℝ} {C : Matrix (Fin (m + l)) (Fin l) ℝ}
    (h : Complementarity.IsMixedP A B C) (α : Finset (Fin m)) :
    LinearIndependent ℝ (fun col row ↦ Complementarity.mixedColRep A B C α row col) :=
  h.linearIndependent_cols_mixedColRep α

/-- **T/F (ii) counterexample**: a matrix triple satisfying `Complementarity.IsMixedP` need not
produce a positive-definite column representative `[A_α B_{\overline{α}} C]`. -/
theorem pipa_not_posDef_of_isMixedP_counterexample :
    ∃ (A B : Matrix (Fin 1) (Fin 1) ℝ) (C : Matrix (Fin 1) (Fin 0) ℝ),
      Complementarity.IsMixedP A B C ∧
        ¬ (Matrix.reindex (Equiv.refl (Fin 1)) (Equiv.sumEmpty (Fin 1) (Fin 0))
          (Complementarity.mixedColRep A B C Finset.univ)).PosDef :=
  Complementarity.exists_isMixedP_not_posDef_mixedColRep_fin_one

private lemma mulVec_submatrix_finSumFinEquiv {m l : ℕ} {κ : Type*} [Fintype κ]
    (M : Matrix (Fin (m + l)) κ ℝ) (v : κ → ℝ) (p : Fin m ⊕ Fin l) :
    (M.submatrix finSumFinEquiv id *ᵥ v) p = (M *ᵥ v) (finSumFinEquiv p) := by
  simp [mulVec, dotProduct]

private lemma isMixedP0_submatrix_finSumFinEquiv {m l : ℕ}
    {A B : Matrix (Fin (m + l)) (Fin m) ℝ} {C : Matrix (Fin (m + l)) (Fin l) ℝ}
    (h : Complementarity.IsMixedP0 A B C) :
    Complementarity.IsMixedP0 (A.submatrix finSumFinEquiv id)
      (B.submatrix finSumFinEquiv id) (C.submatrix finSumFinEquiv id) := by
  rw [Complementarity.isMixedP0_iff]
  refine ⟨fun t₁ t₂ ht ↦ h.injective_C ?_, fun r s t hsum hne ↦ ?_⟩
  · ext row; simpa [mulVec_submatrix_finSumFinEquiv] using congrFun ht (finSumFinEquiv.symm row)
  · have hsum' : A *ᵥ r + B *ᵥ s + C *ᵥ t = 0 := by
      ext row; simpa [mulVec_submatrix_finSumFinEquiv] using congrFun hsum (finSumFinEquiv.symm row)
    exact (Complementarity.isMixedP0_iff.mp h).2 r s t hsum' hne

private lemma pipaLowerEq_iff_interiorBlock {n m l k : ℕ} (P : MPECProgram n m l k)
    (x : Fin n → ℝ) (y w : Fin m → ℝ) (z : Fin l → ℝ) (σ : ℝ)
    (dx : Fin n → ℝ) (v : Fin m ⊕ Fin m ⊕ Fin l → ℝ) :
    Complementarity.interiorBlock
        ((pipaEqJacY P x y w z).submatrix finSumFinEquiv id)
        ((pipaEqJacW P x y w z).submatrix finSumFinEquiv id)
        ((pipaEqJacZ P x y w z).submatrix finSumFinEquiv id) w y *ᵥ v =
      Sum.elim ((-P.eqMap x y w z - pipaEqJacX P x y w z *ᵥ dx) ∘ finSumFinEquiv)
        (-(fun i ↦ y i * w i) + (σ * avgCompProduct y w) • (fun _ ↦ 1)) ↔
      (pipaEqJacX P x y w z *ᵥ dx + pipaEqJacY P x y w z *ᵥ (v ∘ Sum.inl) +
          pipaEqJacW P x y w z *ᵥ (v ∘ Sum.inr ∘ Sum.inl) +
          pipaEqJacZ P x y w z *ᵥ (v ∘ Sum.inr ∘ Sum.inr) = -P.eqMap x y w z ∧
        diagonal w *ᵥ (v ∘ Sum.inl) + diagonal y *ᵥ (v ∘ Sum.inr ∘ Sum.inl) =
          -(fun i ↦ y i * w i) + (σ * avgCompProduct y w) • (fun _ ↦ 1)) := by
  rw [Complementarity.interiorBlock_mulVec]
  constructor
  · intro heq
    have htop := congrArg (fun f ↦ f ∘ Sum.inl) heq
    have hbot := congrArg (fun f ↦ f ∘ Sum.inr) heq
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr] at htop hbot
    refine ⟨?_, ?_⟩
    · ext row; have hrow := congrFun htop (finSumFinEquiv.symm row)
      simp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
        mulVec_submatrix_finSumFinEquiv, finSumFinEquiv.apply_symm_apply] at hrow
      simp only [Pi.add_apply, Pi.neg_apply]; linarith
    · ext i; simpa [add_mulVec, mulVec_diagonal] using congrFun hbot i
  · rintro ⟨h1, h2⟩; ext row; rcases row with p | i
    · have hp := congrFun h1 (finSumFinEquiv p)
      simp only [Sum.elim_inl, Function.comp_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
        mulVec_submatrix_finSumFinEquiv] at hp ⊢
      linarith
    · simpa [add_mulVec, mulVec_diagonal] using congrFun h2 i

/-- **Lower-level step uniqueness (Subsection 3.4)**: under `Complementarity.IsMixedP0` on the
lower-level Jacobian block `(∇_y F, ∇_w F, ∇_z F)` and `IsInteriorComp y w`, every `dx` uniquely
determines `(dy, dw, dz)` solving the two lower-level equality constraints of `\eqref{eq:pipa-qp}`.
-/
theorem existsUnique_pipaLowerStep_of_isMixedP0 {n m l k : ℕ} (P : MPECProgram n m l k)
    {x : Fin n → ℝ} {y w : Fin m → ℝ} {z : Fin l → ℝ} (σ : ℝ)
    (hmp : Complementarity.IsMixedP0
      (pipaEqJacY P x y w z) (pipaEqJacW P x y w z) (pipaEqJacZ P x y w z))
    (hint : IsInteriorComp y w) (dx : Fin n → ℝ) :
    ∃! step : (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ),
      pipaEqJacX P x y w z *ᵥ dx + pipaEqJacY P x y w z *ᵥ step.1 +
        pipaEqJacW P x y w z *ᵥ step.2.1 + pipaEqJacZ P x y w z *ᵥ step.2.2 =
        -P.eqMap x y w z ∧
      diagonal w *ᵥ step.1 + diagonal y *ᵥ step.2.1 =
        -(fun i ↦ y i * w i) + (σ * avgCompProduct y w) • (fun _ ↦ 1) := by
  let A' := (pipaEqJacY P x y w z).submatrix finSumFinEquiv id
  let B' := (pipaEqJacW P x y w z).submatrix finSumFinEquiv id
  let C' := (pipaEqJacZ P x y w z).submatrix finSumFinEquiv id
  let rhs : (Fin m ⊕ Fin l) ⊕ Fin m → ℝ :=
    Sum.elim ((-P.eqMap x y w z - pipaEqJacX P x y w z *ᵥ dx) ∘ finSumFinEquiv)
      (-(fun i ↦ y i * w i) + (σ * avgCompProduct y w) • (fun _ ↦ 1))
  obtain ⟨v, hv, hvuniq⟩ :=
    (isMixedP0_submatrix_finSumFinEquiv hmp).existsUnique_mulVec_interiorBlock
      hint.w_pos hint.y_pos rhs
  refine ⟨(v ∘ Sum.inl, v ∘ Sum.inr ∘ Sum.inl, v ∘ Sum.inr ∘ Sum.inr),
    (pipaLowerEq_iff_interiorBlock P x y w z σ dx v).mp hv, fun step hstep ↦ ?_⟩
  have hveq : Sum.elim step.1 (Sum.elim step.2.1 step.2.2) = v := hvuniq _ <|
    (pipaLowerEq_iff_interiorBlock P x y w z σ dx _).mpr hstep
  ext i
  · exact congrFun hveq (Sum.inl i)
  · exact congrFun hveq (Sum.inr (Sum.inl i))
  · exact congrFun hveq (Sum.inr (Sum.inr i))

/-- **Unique solvability of the PIPA QP subproblem**: when `Q.PosDef`, the lower-level Jacobian
satisfies `Complementarity.IsMixedP0`, `IsInteriorComp y w`, `x ∈ P.upperSet`, and `0 ≤ c`, the
PIPA direction-finding QP `\eqref{eq:pipa-qp}` admits a unique optimal solution `(dx, dy, dw, dz)`.
-/
theorem existsUnique_isPIPAQPSubproblemOpt_of_posDef {n m l k : ℕ} (P : MPECProgram n m l k)
    {x : Fin n → ℝ} {y w : Fin m → ℝ} {z : Fin l → ℝ} {Q : Matrix (Fin n) (Fin n) ℝ} {c σ : ℝ}
    (hQ : Q.PosDef)
    (hmp : Complementarity.IsMixedP0
      (pipaEqJacY P x y w z) (pipaEqJacW P x y w z) (pipaEqJacZ P x y w z))
    (hint : IsInteriorComp y w) (hx : x ∈ P.upperSet) (hc : 0 ≤ c) :
    ∃! d : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ),
      IsPIPAQPSubproblemOpt P x y w z Q c σ d.1 d.2.1 d.2.2.1 d.2.2.2 := by
  let A' := (pipaEqJacY P x y w z).submatrix finSumFinEquiv id
  let B' := (pipaEqJacW P x y w z).submatrix finSumFinEquiv id
  let C' := (pipaEqJacZ P x y w z).submatrix finSumFinEquiv id
  let e : (Fin m ⊕ Fin l) ⊕ Fin m ≃ Fin m ⊕ Fin m ⊕ Fin l := Equiv.sumComm (Fin m ⊕ Fin l) (Fin m)
  let M : Matrix (Fin m ⊕ Fin m ⊕ Fin l) (Fin m ⊕ Fin m ⊕ Fin l) ℝ :=
    Matrix.reindex e (Equiv.refl (Fin m ⊕ Fin m ⊕ Fin l))
      (Complementarity.interiorBlock A' B' C' w y)
  have hunit : IsUnit M.det :=
    (isMixedP0_submatrix_finSumFinEquiv hmp).isUnit_det_interiorBlock hint.w_pos hint.y_pos
  let rhs0 : Fin m ⊕ Fin m ⊕ Fin l → ℝ :=
    (Sum.elim ((-P.eqMap x y w z) ∘ finSumFinEquiv)
      (-(fun i ↦ y i * w i) + (σ * avgCompProduct y w) • (fun _ ↦ 1))) ∘ e.symm
  let rhsL : (Fin n → ℝ) →ₗ[ℝ] (Fin m ⊕ Fin m ⊕ Fin l → ℝ) :=
    { toFun := fun dx ↦ (Sum.elim ((-pipaEqJacX P x y w z *ᵥ dx) ∘ finSumFinEquiv) 0) ∘ e.symm
      map_add' := fun dx₁ dx₂ ↦ by
        ext p; rcases hp : e.symm p with q | i <;> simp [hp, neg_mulVec, mulVec_add, Pi.add_apply]
      map_smul' := fun r dx ↦ by
        ext p; rcases hp : e.symm p with q | i <;>
          simp [hp, neg_mulVec, mulVec_smul, Pi.smul_apply, smul_eq_mul] }
  let v0 : Fin m ⊕ Fin m ⊕ Fin l → ℝ := M⁻¹ *ᵥ rhs0
  let vL : (Fin n → ℝ) →ₗ[ℝ] (Fin m ⊕ Fin m ⊕ Fin l → ℝ) := (Matrix.mulVecLin M⁻¹).comp rhsL
  let vMap (dx : Fin n → ℝ) : Fin m ⊕ Fin m ⊕ Fin l → ℝ := v0 + vL dx
  have hvMap_spec : ∀ dx, Complementarity.interiorBlock A' B' C' w y *ᵥ vMap dx =
      Sum.elim ((-P.eqMap x y w z - pipaEqJacX P x y w z *ᵥ dx) ∘ finSumFinEquiv)
        (-(fun i ↦ y i * w i) + (σ * avgCompProduct y w) • (fun _ ↦ 1)) := fun dx ↦ by
    have hM : M *ᵥ vMap dx = rhs0 + rhsL dx := by
      simp only [vMap, v0, vL, LinearMap.comp_apply, Matrix.mulVecLin_apply, mulVec_add,
        mulVec_mulVec, Matrix.mul_nonsing_inv M hunit, one_mulVec]
    ext row; have hrow := congrFun hM (e row)
    have hlhs : (M *ᵥ vMap dx) (e row) =
        (Complementarity.interiorBlock A' B' C' w y *ᵥ vMap dx) row := by
      simp [M, mulVec, dotProduct]
    rw [← hlhs, hrow]; rcases row with p | i <;> simp [rhs0, rhsL, e, neg_mulVec, sub_eq_add_neg]
  have hv_uniq : ∀ dx v, Complementarity.interiorBlock A' B' C' w y *ᵥ v =
      Sum.elim ((-P.eqMap x y w z - pipaEqJacX P x y w z *ᵥ dx) ∘ finSumFinEquiv)
        (-(fun i ↦ y i * w i) + (σ * avgCompProduct y w) • (fun _ ↦ 1)) →
      v = vMap dx := fun dx v hv ↦ by
    obtain ⟨w', -, hw'_uniq⟩ := existsUnique_pipaLowerStep_of_isMixedP0 P σ hmp hint dx
    have hstep := (hw'_uniq (v ∘ Sum.inl, v ∘ Sum.inr ∘ Sum.inl, v ∘ Sum.inr ∘ Sum.inr)
      ((pipaLowerEq_iff_interiorBlock P x y w z σ dx v).mp hv)).trans
      (hw'_uniq (vMap dx ∘ Sum.inl, vMap dx ∘ Sum.inr ∘ Sum.inl, vMap dx ∘ Sum.inr ∘ Sum.inr)
        ((pipaLowerEq_iff_interiorBlock P x y w z σ dx (vMap dx)).mp (hvMap_spec dx))).symm
    ext col; rcases col with i | (i | j)
    · exact congrFun (congrArg Prod.fst hstep) i
    · exact congrFun (congrArg (fun t ↦ t.2.1) hstep) i
    · exact congrFun (congrArg (fun t ↦ t.2.2) hstep) j
  let dy0 := v0 ∘ Sum.inl; let dw0 := v0 ∘ Sum.inr ∘ Sum.inl; let dz0 := v0 ∘ Sum.inr ∘ Sum.inr
  let dyL (dx : Fin n → ℝ) := vL dx ∘ Sum.inl
  let dwL (dx : Fin n → ℝ) := vL dx ∘ Sum.inr ∘ Sum.inl
  let dzL (dx : Fin n → ℝ) := vL dx ∘ Sum.inr ∘ Sum.inr
  let Tlin : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun dx ↦ pipaObjGradY P x y w z ⬝ᵥ dyL dx + pipaObjGradW P x y w z ⬝ᵥ dwL dx +
        pipaObjGradZ P x y w z ⬝ᵥ dzL dx
      map_add' := fun a b ↦ by
        have h1 : dyL (a + b) = dyL a + dyL b := by ext i; simp [dyL, map_add]
        have h2 : dwL (a + b) = dwL a + dwL b := by ext i; simp [dwL, map_add]
        have h3 : dzL (a + b) = dzL a + dzL b := by ext i; simp [dzL, map_add]
        rw [h1, h2, h3, dotProduct_add, dotProduct_add, dotProduct_add]; ring
      map_smul' := fun r a ↦ by
        have h1 : dyL (r • a) = r • dyL a := by ext i; simp [dyL, map_smul]
        have h2 : dwL (r • a) = r • dwL a := by ext i; simp [dwL, map_smul]
        have h3 : dzL (r • a) = r • dzL a := by ext i; simp [dzL, map_smul]
        rw [h1, h2, h3, dotProduct_smul, dotProduct_smul, dotProduct_smul]
        simp only [smul_eq_mul, RingHom.id_apply]; ring }
  let g_eff : Fin n → ℝ := pipaObjGradX P x y w z + fun i ↦ Tlin (Pi.single i 1)
  let c0 : ℝ := pipaObjGradY P x y w z ⬝ᵥ dy0 + pipaObjGradW P x y w z ⬝ᵥ dw0 +
    pipaObjGradZ P x y w z ⬝ᵥ dz0
  have hobj_eq : ∀ dx : Fin n → ℝ,
      pipaQPObj P x y w z Q dx (vMap dx ∘ Sum.inl) (vMap dx ∘ Sum.inr ∘ Sum.inl)
          (vMap dx ∘ Sum.inr ∘ Sum.inr) = Optimization.qpObj Q g_eff dx + c0 := fun dx ↦ by
    have hT : Tlin dx = (fun i ↦ Tlin (Pi.single i 1)) ⬝ᵥ dx := by
      have hdx : dx = ∑ i : Fin n, dx i • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hdx, map_sum]
      simp [dotProduct, map_smul, mul_comm]
    have hTeval : Tlin dx = pipaObjGradY P x y w z ⬝ᵥ dyL dx + pipaObjGradW P x y w z ⬝ᵥ dwL dx +
        pipaObjGradZ P x y w z ⬝ᵥ dzL dx := rfl
    rw [pipaQPObj_eq_qpObj_add, show vMap dx ∘ Sum.inl = dy0 + dyL dx from rfl,
      show vMap dx ∘ Sum.inr ∘ Sum.inl = dw0 + dwL dx from rfl,
      show vMap dx ∘ Sum.inr ∘ Sum.inr = dz0 + dzL dx from rfl,
      dotProduct_add, dotProduct_add, dotProduct_add, Optimization.qpObj_def,
      Optimization.qpObj_def]
    dsimp only [g_eff]; rw [add_dotProduct, ← hT, hTeval]; dsimp only [c0]; ring
  let R : ℝ := c * (euclidNorm (P.eqMap x y w z) + y ⬝ᵥ w)
  let S : Set (Fin n → ℝ) := {dx | x + dx ∈ P.upperSet ∧ euclidNorm dx ^ 2 ≤ R}
  have hR_nn : 0 ≤ R := mul_nonneg hc (add_nonneg (euclidNorm_nonneg _)
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hint.y_nonneg i) (hint.w_nonneg i)))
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
  have hfeas_iff : ∀ dx dy dw dz, IsPIPAQPFeasible P x y w z c σ dx dy dw dz ↔
      dx ∈ S ∧ dy = vMap dx ∘ Sum.inl ∧ dw = vMap dx ∘ Sum.inr ∘ Sum.inl ∧
        dz = vMap dx ∘ Sum.inr ∘ Sum.inr := fun dx dy dw dz ↦ by
    rw [isPIPAQPFeasible_iff]
    refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ?_, fun ⟨⟨h1, h2⟩, hdy, hdw, hdz⟩ ↦ ?_⟩
    · have hv' : Sum.elim dy (Sum.elim dw dz) = vMap dx := hv_uniq dx _ <|
        (pipaLowerEq_iff_interiorBlock P x y w z σ dx _).mpr ⟨h3, h4⟩
      exact ⟨⟨h1, h2⟩, funext fun i ↦ congrFun hv' (Sum.inl i),
        funext fun i ↦ congrFun hv' (Sum.inr (Sum.inl i)),
        funext fun j ↦ congrFun hv' (Sum.inr (Sum.inr j))⟩
    · subst hdy hdw hdz
      have hlow := (pipaLowerEq_iff_interiorBlock P x y w z σ dx (vMap dx)).mp (hvMap_spec dx)
      exact ⟨h1, h2, hlow.1, hlow.2⟩
  let dStar := (dxStar, vMap dxStar ∘ Sum.inl, vMap dxStar ∘ Sum.inr ∘ Sum.inl,
    vMap dxStar ∘ Sum.inr ∘ Sum.inr)
  refine ⟨dStar, ⟨(hfeas_iff _ _ _ _).mpr ⟨hdxStarS, rfl, rfl, rfl⟩,
      fun dx' dy' dw' dz' h' ↦ ?_⟩, fun dAlt hdAlt ↦ ?_⟩
  · obtain ⟨hdx'S, hdy', hdw', hdz'⟩ := (hfeas_iff dx' dy' dw' dz').mp h'
    subst hdy' hdw' hdz'; rw [hobj_eq dxStar, hobj_eq dx']; exact hdxStarMin hdx'S
  · obtain ⟨hdxAltS, hdyAlt, hdwAlt, hdzAlt⟩ := (hfeas_iff _ _ _ _).mp hdAlt.1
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
        have hopt := hdAlt.2 dStar.1 dStar.2.1 dStar.2.2.1 dStar.2.2.2
          ((hfeas_iff _ _ _ _).mpr ⟨hdxStarS, rfl, rfl, rfl⟩)
        dsimp only [dStar] at hopt
        rw [hdyAlt, hdwAlt, hdzAlt, hobj_eq dAlt.1, hobj_eq dxStar] at hopt; exact hopt
      have hle2 : Optimization.qpObj Q g_eff dxStar + c0 ≤
          Optimization.qpObj Q g_eff mid + c0 := hdxStarMin hmidS
      linarith
    ext i
    · exact congrFun hdx_eq i
    · rw [hdyAlt, hdx_eq]
    · rw [hdwAlt, hdx_eq]
    · rw [hdzAlt, hdx_eq]

end WellPosedness

/-! ### 3. Merit Directional Derivative and Line Search -/

section MeritAndLineSearch
variable {n m l k : ℕ} (P : MPECProgram n m l k)

/-- Partial gradient `∇_x φ(x, y, w, z) = 2 (∇_x F)^T F`. -/
noncomputable def pipaPhiGradX (x : Fin n → ℝ) (y w : Fin m → ℝ) (z : Fin l → ℝ) : Fin n → ℝ :=
  (2 : ℝ) • ((pipaEqJacX P x y w z)ᵀ *ᵥ P.eqMap x y w z)
theorem pipaPhiGradX_def (x : Fin n → ℝ) (y w : Fin m → ℝ) (z : Fin l → ℝ) :
    pipaPhiGradX P x y w z = (2 : ℝ) • ((pipaEqJacX P x y w z)ᵀ *ᵥ P.eqMap x y w z) := rfl
@[simp, grind =] theorem pipaPhiGradX_apply (x : Fin n → ℝ) (y w : Fin m → ℝ) (z : Fin l → ℝ) :
    pipaPhiGradX P x y w z = (2 : ℝ) • ((pipaEqJacX P x y w z)ᵀ *ᵥ P.eqMap x y w z) := rfl
/-- Partial gradient `∇_y φ(x, y, w, z) = 2 (∇_y F)^T F + w`. -/
noncomputable def pipaPhiGradY (x : Fin n → ℝ) (y w : Fin m → ℝ) (z : Fin l → ℝ) : Fin m → ℝ :=
  (2 : ℝ) • ((pipaEqJacY P x y w z)ᵀ *ᵥ P.eqMap x y w z) + w
theorem pipaPhiGradY_def (x : Fin n → ℝ) (y w : Fin m → ℝ) (z : Fin l → ℝ) :
    pipaPhiGradY P x y w z = (2 : ℝ) • ((pipaEqJacY P x y w z)ᵀ *ᵥ P.eqMap x y w z) + w := rfl
@[simp, grind =] theorem pipaPhiGradY_apply (x : Fin n → ℝ) (y w : Fin m → ℝ) (z : Fin l → ℝ) :
    pipaPhiGradY P x y w z = (2 : ℝ) • ((pipaEqJacY P x y w z)ᵀ *ᵥ P.eqMap x y w z) + w := rfl
/-- Partial gradient `∇_w φ(x, y, w, z) = 2 (∇_w F)^T F + y`. -/
noncomputable def pipaPhiGradW (x : Fin n → ℝ) (y w : Fin m → ℝ) (z : Fin l → ℝ) : Fin m → ℝ :=
  (2 : ℝ) • ((pipaEqJacW P x y w z)ᵀ *ᵥ P.eqMap x y w z) + y
theorem pipaPhiGradW_def (x : Fin n → ℝ) (y w : Fin m → ℝ) (z : Fin l → ℝ) :
    pipaPhiGradW P x y w z = (2 : ℝ) • ((pipaEqJacW P x y w z)ᵀ *ᵥ P.eqMap x y w z) + y := rfl
@[simp, grind =] theorem pipaPhiGradW_apply (x : Fin n → ℝ) (y w : Fin m → ℝ) (z : Fin l → ℝ) :
    pipaPhiGradW P x y w z = (2 : ℝ) • ((pipaEqJacW P x y w z)ᵀ *ᵥ P.eqMap x y w z) + y := rfl
/-- Partial gradient `∇_z φ(x, y, w, z) = 2 (∇_z F)^T F`. -/
noncomputable def pipaPhiGradZ (x : Fin n → ℝ) (y w : Fin m → ℝ) (z : Fin l → ℝ) : Fin l → ℝ :=
  (2 : ℝ) • ((pipaEqJacZ P x y w z)ᵀ *ᵥ P.eqMap x y w z)
theorem pipaPhiGradZ_def (x : Fin n → ℝ) (y w : Fin m → ℝ) (z : Fin l → ℝ) :
    pipaPhiGradZ P x y w z = (2 : ℝ) • ((pipaEqJacZ P x y w z)ᵀ *ᵥ P.eqMap x y w z) := rfl
@[simp, grind =] theorem pipaPhiGradZ_apply (x : Fin n → ℝ) (y w : Fin m → ℝ) (z : Fin l → ℝ) :
    pipaPhiGradZ P x y w z = (2 : ℝ) • ((pipaEqJacZ P x y w z)ᵀ *ᵥ P.eqMap x y w z) := rfl

private lemma smul_transpose_mulVec_dotProduct {ρ ι : Type*} [Fintype ι] [Fintype ρ]
    (J : Matrix ρ ι ℝ) (F : ρ → ℝ) (d : ι → ℝ) :
    ((2 : ℝ) • (Jᵀ *ᵥ F)) ⬝ᵥ d = 2 * (F ⬝ᵥ (J *ᵥ d)) := by
  rw [smul_dotProduct, smul_eq_mul, ← vecMul_transpose, transpose_transpose, dotProduct_mulVec]

private lemma pipaPhiGrad_dotProduct_decomp (x : Fin n → ℝ) (y w : Fin m → ℝ) (z : Fin l → ℝ)
    (dx : Fin n → ℝ) (dy dw : Fin m → ℝ) (dz : Fin l → ℝ) :
    pipaPhiGradX P x y w z ⬝ᵥ dx + pipaPhiGradY P x y w z ⬝ᵥ dy +
      pipaPhiGradW P x y w z ⬝ᵥ dw + pipaPhiGradZ P x y w z ⬝ᵥ dz =
      2 * (P.eqMap x y w z ⬝ᵥ (pipaEqJacX P x y w z *ᵥ dx + pipaEqJacY P x y w z *ᵥ dy +
        pipaEqJacW P x y w z *ᵥ dw + pipaEqJacZ P x y w z *ᵥ dz)) + (w ⬝ᵥ dy + y ⬝ᵥ dw) := by
  simp only [pipaPhiGradX_apply, pipaPhiGradY_apply, pipaPhiGradW_apply, pipaPhiGradZ_apply,
    add_dotProduct, smul_transpose_mulVec_dotProduct, dotProduct_add]; ring

private lemma hasFDerivAt_dotProduct_yw {x : Fin n → ℝ} {y w : Fin m → ℝ} {z : Fin l → ℝ} :
    HasFDerivAt (fun u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ) ↦ u.2.1 ⬝ᵥ u.2.2.1)
      (∑ i : Fin m,
        (w i • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).comp
            ((ContinuousLinearMap.fst ℝ (Fin m → ℝ) ((Fin m → ℝ) × (Fin l → ℝ))).comp
              (ContinuousLinearMap.snd ℝ (Fin n → ℝ) _))) +
          y i • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).comp
            ((ContinuousLinearMap.fst ℝ (Fin m → ℝ) (Fin l → ℝ)).comp
              ((ContinuousLinearMap.snd ℝ (Fin m → ℝ) _).comp
                (ContinuousLinearMap.snd ℝ (Fin n → ℝ) _)))))) (x, y, w, z) := by
  change HasFDerivAt (fun u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ) ↦
      ∑ i : Fin m, u.2.1 i * u.2.2.1 i) _ (x, y, w, z)
  refine HasFDerivAt.fun_sum fun i _ ↦ ?_
  let py : ((Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).comp
      ((ContinuousLinearMap.fst ℝ (Fin m → ℝ) ((Fin m → ℝ) × (Fin l → ℝ))).comp
        (ContinuousLinearMap.snd ℝ (Fin n → ℝ) _))
  let pw : ((Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).comp
      ((ContinuousLinearMap.fst ℝ (Fin m → ℝ) (Fin l → ℝ)).comp
        ((ContinuousLinearMap.snd ℝ (Fin m → ℝ) _).comp
          (ContinuousLinearMap.snd ℝ (Fin n → ℝ) _)))
  refine (py.hasFDerivAt.mul pw.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  change (y i • pw + w i • py) v = (w i • py + y i • pw) v
  simp only [add_apply, smul_apply, smul_eq_mul]; ring

/-- Exact Fréchet derivative evaluation of `P.phi` via `pipaPhiGrad*`. -/
theorem fderiv_phi_apply {x : Fin n → ℝ} {y w : Fin m → ℝ} {z : Fin l → ℝ}
    (hF : DifferentiableAt ℝ (fun u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ) ↦
        P.eqMap u.1 u.2.1 u.2.2.1 u.2.2.2) (x, y, w, z))
    (dx : Fin n → ℝ) (dy dw : Fin m → ℝ) (dz : Fin l → ℝ) :
    fderiv ℝ (fun u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ) ↦
        P.phi u.1 u.2.1 u.2.2.1 u.2.2.2) (x, y, w, z) (dx, dy, dw, dz) =
      pipaPhiGradX P x y w z ⬝ᵥ dx + pipaPhiGradY P x y w z ⬝ᵥ dy +
        pipaPhiGradW P x y w z ⬝ᵥ dw + pipaPhiGradZ P x y w z ⬝ᵥ dz := by
  have h1 := hasFDerivAt_euclidNorm_sq_comp hF.hasFDerivAt
  have h2 := hasFDerivAt_dotProduct_yw (n := n) (l := l) (x := x) (y := y) (w := w) (z := z)
  have hphi := h1.fun_add h2
  change fderiv ℝ (fun u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ) ↦
      euclidNorm (P.eqMap u.1 u.2.1 u.2.2.1 u.2.2.2) ^ 2 + u.2.1 ⬝ᵥ u.2.2.1)
    (x, y, w, z) (dx, dy, dw, dz) = _
  rw [hphi.fderiv, add_apply]
  have h1_val :
      ((2 : ℕ) • ((innerSL ℝ (WithLp.toLp 2 (P.eqMap x y w z))).comp
        (((EuclideanSpace.equiv (Fin (m + l)) ℝ).symm :
          (Fin (m + l) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (m + l))).comp
          (fderiv ℝ (fun u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ) ↦
            P.eqMap u.1 u.2.1 u.2.2.1 u.2.2.2) (x, y, w, z))))) (dx, dy, dw, dz) =
        2 * (P.eqMap x y w z ⬝ᵥ (pipaEqJacX P x y w z *ᵥ dx + pipaEqJacY P x y w z *ᵥ dy +
          pipaEqJacW P x y w z *ᵥ dw + pipaEqJacZ P x y w z *ᵥ dz)) := by
    rw [pipaEqJac_mulVec_eq_fderiv P hF dx dy dw dz]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]
    rw [PiLp.inner_apply]; simp [dotProduct, mul_comm]
  have h2_val : (∑ i : Fin m,
        (w i • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).comp
            ((ContinuousLinearMap.fst ℝ (Fin m → ℝ) ((Fin m → ℝ) × (Fin l → ℝ))).comp
              (ContinuousLinearMap.snd ℝ (Fin n → ℝ) _))) +
          y i • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).comp
            ((ContinuousLinearMap.fst ℝ (Fin m → ℝ) (Fin l → ℝ)).comp
              ((ContinuousLinearMap.snd ℝ (Fin m → ℝ) _).comp
                (ContinuousLinearMap.snd ℝ (Fin n → ℝ) _)))))) (dx, dy, dw, dz) =
      w ⬝ᵥ dy + y ⬝ᵥ dw := by
    simp [dotProduct, Finset.sum_add_distrib]
  rw [h1_val, h2_val, pipaPhiGrad_dotProduct_decomp]

/-- **Lemma 6.1.9 / Proof Problem 2(a)**: along any direction satisfying the two lower equality
constraints of `\eqref{eq:pipa-qp}` (`0 < m`), the directional derivative of `P.phi` equals
`-2 * euclidNorm (P.eqMap x y w z) ^ 2 - (1 - σ) * (y ⬝ᵥ w)`. -/
theorem pipaPhiGrad_dotProduct_eq (hm : 0 < m)
    {x : Fin n → ℝ} {y w : Fin m → ℝ} {z : Fin l → ℝ} {σ : ℝ}
    {dx : Fin n → ℝ} {dy dw : Fin m → ℝ} {dz : Fin l → ℝ}
    (hEq : pipaEqJacX P x y w z *ᵥ dx + pipaEqJacY P x y w z *ᵥ dy +
      pipaEqJacW P x y w z *ᵥ dw + pipaEqJacZ P x y w z *ᵥ dz = -P.eqMap x y w z)
    (hComp : diagonal w *ᵥ dy + diagonal y *ᵥ dw =
      -(fun i ↦ y i * w i) + (σ * avgCompProduct y w) • (fun _ ↦ 1)) :
    pipaPhiGradX P x y w z ⬝ᵥ dx + pipaPhiGradY P x y w z ⬝ᵥ dy +
      pipaPhiGradW P x y w z ⬝ᵥ dw + pipaPhiGradZ P x y w z ⬝ᵥ dz =
      -2 * euclidNorm (P.eqMap x y w z) ^ 2 - (1 - σ) * (y ⬝ᵥ w) := by
  rw [pipaPhiGrad_dotProduct_decomp, hEq, dotProduct_neg, ← euclidNorm_sq]
  have hsum : w ⬝ᵥ dy + y ⬝ᵥ dw = -(1 - σ) * (y ⬝ᵥ w) := by
    calc w ⬝ᵥ dy + y ⬝ᵥ dw = ∑ i : Fin m, (w i * dy i + y i * dw i) := by
          simp only [dotProduct, Finset.sum_add_distrib]
      _ = ∑ i : Fin m, (-(y i * w i) + σ * avgCompProduct y w) :=
          Finset.sum_congr rfl fun i _ ↦ by simpa [mulVec_diagonal] using congrFun hComp i
      _ = -(y ⬝ᵥ w) + σ * ((m : ℝ) * avgCompProduct y w) := by
          rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_fin,
            nsmul_eq_mul]; change -(y ⬝ᵥ w) + _ = _; ring
      _ = -(1 - σ) * (y ⬝ᵥ w) := by rw [mul_avgCompProduct hm y w]; ring
  rw [hsum]; ring

/-- **Lemma 6.1.9** specialized to any `IsPIPAQPFeasible` direction. -/
theorem pipaPhiGrad_dotProduct_eq_of_isPIPAQPFeasible (hm : 0 < m)
    {x : Fin n → ℝ} {y w : Fin m → ℝ} {z : Fin l → ℝ} {c σ : ℝ}
    {dx : Fin n → ℝ} {dy dw : Fin m → ℝ} {dz : Fin l → ℝ}
    (h : IsPIPAQPFeasible P x y w z c σ dx dy dw dz) :
    pipaPhiGradX P x y w z ⬝ᵥ dx + pipaPhiGradY P x y w z ⬝ᵥ dy +
      pipaPhiGradW P x y w z ⬝ᵥ dw + pipaPhiGradZ P x y w z ⬝ᵥ dz =
      -2 * euclidNorm (P.eqMap x y w z) ^ 2 - (1 - σ) * (y ⬝ᵥ w) :=
  pipaPhiGrad_dotProduct_eq P hm h.eq_linear h.comp_linear

/-- Strict descent of `P.phi` along a PIPA direction when `σ < 1` and
`P.eqMap u ≠ 0 ∨ 0 < y ⬝ᵥ w`. -/
theorem pipaPhiGrad_dotProduct_neg (hm : 0 < m)
    {x : Fin n → ℝ} {y w : Fin m → ℝ} {z : Fin l → ℝ} {c σ : ℝ}
    {dx : Fin n → ℝ} {dy dw : Fin m → ℝ} {dz : Fin l → ℝ}
    (hσ : σ < 1) (hy : ∀ i, 0 ≤ y i) (hw : ∀ i, 0 ≤ w i)
    (hne : P.eqMap x y w z ≠ 0 ∨ 0 < y ⬝ᵥ w) (h : IsPIPAQPFeasible P x y w z c σ dx dy dw dz) :
    pipaPhiGradX P x y w z ⬝ᵥ dx + pipaPhiGradY P x y w z ⬝ᵥ dy +
      pipaPhiGradW P x y w z ⬝ᵥ dw + pipaPhiGradZ P x y w z ⬝ᵥ dz < 0 := by
  rw [pipaPhiGrad_dotProduct_eq_of_isPIPAQPFeasible P hm h]
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ
  have hdot : 0 ≤ y ⬝ᵥ w := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hy i) (hw i)
  rcases hne with hF | hyw
  · nlinarith [sq_pos_of_ne_zero (mt euclidNorm_eq_zero_iff.mp hF)]
  · nlinarith [sq_nonneg (euclidNorm (P.eqMap x y w z))]

/-- Exact Fréchet derivative evaluation of the penalty merit function `P.penaltyMerit α`. -/
theorem fderiv_penaltyMerit_apply (α : ℝ) {x : Fin n → ℝ} {y w : Fin m → ℝ} {z : Fin l → ℝ}
    (hf : DifferentiableAt ℝ (fun u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ) ↦
        P.obj u.1 u.2.1 u.2.2.1 u.2.2.2) (x, y, w, z))
    (hF : DifferentiableAt ℝ (fun u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ) ↦
        P.eqMap u.1 u.2.1 u.2.2.1 u.2.2.2) (x, y, w, z))
    (dx : Fin n → ℝ) (dy dw : Fin m → ℝ) (dz : Fin l → ℝ) :
    fderiv ℝ (fun u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ) ↦
        P.penaltyMerit α u.1 u.2.1 u.2.2.1 u.2.2.2) (x, y, w, z) (dx, dy, dw, dz) =
      (pipaObjGradX P x y w z ⬝ᵥ dx + pipaObjGradY P x y w z ⬝ᵥ dy +
        pipaObjGradW P x y w z ⬝ᵥ dw + pipaObjGradZ P x y w z ⬝ᵥ dz) +
      α * (pipaPhiGradX P x y w z ⬝ᵥ dx + pipaPhiGradY P x y w z ⬝ᵥ dy +
        pipaPhiGradW P x y w z ⬝ᵥ dw + pipaPhiGradZ P x y w z ⬝ᵥ dz) := by
  have hphi_diff : DifferentiableAt ℝ
      (fun u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ) ↦
        P.phi u.1 u.2.1 u.2.2.1 u.2.2.2) (x, y, w, z) :=
    ((hasFDerivAt_euclidNorm_sq_comp hF.hasFDerivAt).add
      (hasFDerivAt_dotProduct_yw (n := n) (l := l))).differentiableAt
  have hmerit : (fun u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ) ↦
      P.penaltyMerit α u.1 u.2.1 u.2.2.1 u.2.2.2) =
      (fun u ↦ P.obj u.1 u.2.1 u.2.2.1 u.2.2.2) +
        α • (fun u ↦ P.phi u.1 u.2.1 u.2.2.1 u.2.2.2) := by
    funext u; simp [MPECProgram.penaltyMerit_apply]
  rw [hmerit, fderiv_add hf (hphi_diff.const_smul α), fderiv_const_smul hphi_diff]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [pipaObjGrad_dotProduct_eq_fderiv P hf, fderiv_phi_apply P hF]

/-- For sufficiently large penalty parameter `α > 0`, the directional derivative of
`P.penaltyMerit α` along a PIPA direction is strictly negative whenever `σ < 1` and
`P.eqMap u ≠ 0 ∨ 0 < y ⬝ᵥ w`. -/
theorem exists_penalty_threshold_dirDeriv_neg (hm : 0 < m)
    {x : Fin n → ℝ} {y w : Fin m → ℝ} {z : Fin l → ℝ} {c σ : ℝ}
    {dx : Fin n → ℝ} {dy dw : Fin m → ℝ} {dz : Fin l → ℝ}
    (hσ : σ < 1) (hy : ∀ i, 0 ≤ y i) (hw : ∀ i, 0 ≤ w i)
    (hne : P.eqMap x y w z ≠ 0 ∨ 0 < y ⬝ᵥ w) (h : IsPIPAQPFeasible P x y w z c σ dx dy dw dz)
    (hf : DifferentiableAt ℝ (fun u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ) ↦
        P.obj u.1 u.2.1 u.2.2.1 u.2.2.2) (x, y, w, z))
    (hF : DifferentiableAt ℝ (fun u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ) ↦
        P.eqMap u.1 u.2.1 u.2.2.1 u.2.2.2) (x, y, w, z)) :
    ∃ α₀ > 0, ∀ α ≥ α₀,
      fderiv ℝ (fun u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ) ↦
        P.penaltyMerit α u.1 u.2.1 u.2.2.1 u.2.2.2) (x, y, w, z) (dx, dy, dw, dz) < 0 := by
  have hneg := pipaPhiGrad_dotProduct_neg P hm hσ hy hw hne h
  set df_d := pipaObjGradX P x y w z ⬝ᵥ dx + pipaObjGradY P x y w z ⬝ᵥ dy +
    pipaObjGradW P x y w z ⬝ᵥ dw + pipaObjGradZ P x y w z ⬝ᵥ dz
  set dphi_d := pipaPhiGradX P x y w z ⬝ᵥ dx + pipaPhiGradY P x y w z ⬝ᵥ dy +
    pipaPhiGradW P x y w z ⬝ᵥ dw + pipaPhiGradZ P x y w z ⬝ᵥ dz
  refine ⟨max 1 (df_d / (-dphi_d) + 1), by positivity, fun α hα ↦ ?_⟩
  rw [fderiv_penaltyMerit_apply P α hf hF]
  have hpos : 0 < -dphi_d := neg_pos.mpr hneg
  have h2 : df_d + (-dphi_d) ≤ α * (-dphi_d) := by
    have := mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) hα) hpos.le
    rwa [add_mul, div_mul_cancel₀ _ hpos.ne', one_mul] at this
  linarith

private lemma armijo_eventually_of_differentiableAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {u d : E} (hg : DifferentiableAt ℝ g u) (hg' : fderiv ℝ g u d < 0)
    {c_arm : ℝ} (hc : c_arm < 1) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, g (u + τ • d) ≤ g u + c_arm * τ * fderiv ℝ g u d := by
  have hline : HasFDerivAt (fun τ : ℝ ↦ u + τ • d) (ContinuousLinearMap.toSpanSingleton ℝ d) 0 :=
    ((hasFDerivAt_id (0 : ℝ)).smul_const d).const_add u
  have hg0 : HasFDerivAt g (fderiv ℝ g u) (u + (0 : ℝ) • d) := by
    simpa only [zero_smul, add_zero] using hg.hasFDerivAt
  have hcomp : HasFDerivAt (fun τ : ℝ ↦ g (u + τ • d))
      ((fderiv ℝ g u).comp (ContinuousLinearMap.toSpanSingleton ℝ d)) 0 := hg0.comp 0 hline
  have hO := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hcomp).bound
  have hε : 0 < (1 - c_arm) * (-fderiv ℝ g u d) := mul_pos (sub_pos.mpr hc) (neg_pos.mpr hg')
  filter_upwards [nhdsWithin_le_nhds (hO hε), self_mem_nhdsWithin] with τ hτ (hτpos : 0 < τ)
  have hsub : ((fderiv ℝ g u).comp (ContinuousLinearMap.toSpanSingleton ℝ d)) τ =
      τ * fderiv ℝ g u d := by
    simp [ContinuousLinearMap.toSpanSingleton_apply, map_smul, smul_eq_mul]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hτpos, hsub] at hτ
  simp only [zero_add, zero_smul, add_zero] at hτ
  linarith [(abs_le.mp hτ).2]

/-- **Line-search step existence (Subsection 3.5(i)–(iii))**: for any penalty parameter `α` making
the directional derivative of `P.penaltyMerit α` strictly negative (`< 0`), there exists
`τ ∈ (0, 1]` preserving upper feasibility, `IsInteriorComp`, and `IsCentral p`, while satisfying
Armijo sufficient decrease for both `P.phi` and `P.penaltyMerit α`. -/
theorem exists_pipa_lineSearch_step_of_penalty {n m l k : ℕ} (P : MPECProgram n m l k)
    (hm : 0 < m) {x : Fin n → ℝ} {y w : Fin m → ℝ} {z : Fin l → ℝ} {c σ p c_arm α : ℝ}
    {dx : Fin n → ℝ} {dy dw : Fin m → ℝ} {dz : Fin l → ℝ}
    (hx : x ∈ P.upperSet) (hcent : IsCentral p y w) (hp : p < 1)
    (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hc_arm : c_arm ∈ Set.Ioo (0 : ℝ) 1)
    (hqp : IsPIPAQPFeasible P x y w z c σ dx dy dw dz)
    (hf : DifferentiableAt ℝ (fun u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ) ↦
        P.obj u.1 u.2.1 u.2.2.1 u.2.2.2) (x, y, w, z))
    (hF : DifferentiableAt ℝ (fun u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ) ↦
        P.eqMap u.1 u.2.1 u.2.2.1 u.2.2.2) (x, y, w, z))
    (hα_desc : fderiv ℝ (fun u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ) ↦
        P.penaltyMerit α u.1 u.2.1 u.2.2.1 u.2.2.2) (x, y, w, z) (dx, dy, dw, dz) < 0) :
    ∃ τ ∈ Set.Ioc (0 : ℝ) 1,
      x + τ • dx ∈ P.upperSet ∧ IsInteriorComp (y + τ • dy) (w + τ • dw) ∧
        IsCentral p (y + τ • dy) (w + τ • dw) ∧
        P.phi (x + τ • dx) (y + τ • dy) (w + τ • dw) (z + τ • dz) ≤
          P.phi x y w z +
            c_arm * τ * (-2 * euclidNorm (P.eqMap x y w z) ^ 2 - (1 - σ) * (y ⬝ᵥ w)) ∧
        P.penaltyMerit α (x + τ • dx) (y + τ • dy) (w + τ • dw) (z + τ • dz) ≤
          P.penaltyMerit α x y w z +
            c_arm * τ * fderiv ℝ (fun u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ) ↦
                P.penaltyMerit α u.1 u.2.1 u.2.2.1 u.2.2.2) (x, y, w, z) (dx, dy, dw, dz) := by
  have hint := hcent.isInteriorComp
  have hμ_pos : 0 < avgCompProduct y w := hint.avgCompProduct_pos hm
  have hpos_y : ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ i : Fin m, 0 < y i + τ * dy i :=
    Filter.eventually_all.2 fun i ↦ nhdsWithin_le_nhds <|
      ((continuous_const.add (continuous_id.mul continuous_const)).tendsto 0).eventually
        (lt_mem_nhds (by simpa using hint.y_pos i))
  have hpos_w : ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ i : Fin m, 0 < w i + τ * dw i :=
    Filter.eventually_all.2 fun i ↦ nhdsWithin_le_nhds <|
      ((continuous_const.add (continuous_id.mul continuous_const)).tendsto 0).eventually
        (lt_mem_nhds (by simpa using hint.w_pos i))
  have hquad_cent : ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ i : Fin m, 0 ≤ σ * (1 - p) * avgCompProduct y w +
        τ * (dy i * dw i - p * ((dy ⬝ᵥ dw) / (m : ℝ))) :=
    Filter.eventually_all.2 fun i ↦ nhdsWithin_le_nhds <| by
      have hcont : Continuous (fun τ : ℝ ↦ σ * (1 - p) * avgCompProduct y w +
          τ * (dy i * dw i - p * ((dy ⬝ᵥ dw) / (m : ℝ)))) :=
        continuous_const.add (continuous_id.mul continuous_const)
      have ht := hcont.tendsto 0; simp only [zero_mul, add_zero] at ht
      exact ht.eventually (le_mem_nhds (mul_pos (mul_pos hσ.1 (sub_pos.mpr hp)) hμ_pos))
  have hphi_diff : DifferentiableAt ℝ (fun u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) ×
      (Fin l → ℝ) ↦ P.phi u.1 u.2.1 u.2.2.1 u.2.2.2) (x, y, w, z) :=
    ((hasFDerivAt_euclidNorm_sq_comp hF.hasFDerivAt).add
      (hasFDerivAt_dotProduct_yw (n := n) (l := l))).differentiableAt
  have hphi_deriv_eq : fderiv ℝ (fun u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ) ↦
      P.phi u.1 u.2.1 u.2.2.1 u.2.2.2) (x, y, w, z) (dx, dy, dw, dz) =
        -2 * euclidNorm (P.eqMap x y w z) ^ 2 - (1 - σ) * (y ⬝ᵥ w) := by
    rw [fderiv_phi_apply P hF, pipaPhiGrad_dotProduct_eq_of_isPIPAQPFeasible P hm hqp]
  have hphi_neg : -2 * euclidNorm (P.eqMap x y w z) ^ 2 - (1 - σ) * (y ⬝ᵥ w) < 0 := by
    have hdot := hint.dotProduct_pos hm; have h1σ : 0 < 1 - σ := sub_pos.mpr hσ.2
    nlinarith [sq_nonneg (euclidNorm (P.eqMap x y w z))]
  have harm_phi :=
    armijo_eventually_of_differentiableAt hphi_diff (hphi_deriv_eq ▸ hphi_neg) hc_arm.2
  have hmerit_eq : (fun u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ) ↦
      P.penaltyMerit α u.1 u.2.1 u.2.2.1 u.2.2.2) =
      (fun u ↦ P.obj u.1 u.2.1 u.2.2.1 u.2.2.2) +
        α • (fun u ↦ P.phi u.1 u.2.1 u.2.2.1 u.2.2.2) := by
    funext u; simp [MPECProgram.penaltyMerit_apply]
  have harm_merit := armijo_eventually_of_differentiableAt (hf.add (hphi_diff.const_smul α))
    (hmerit_eq ▸ hα_desc) hc_arm.2
  have hle1 : ∀ᶠ τ : ℝ in 𝓝[>] (0 : ℝ), τ ≤ 1 :=
    nhdsWithin_le_nhds <| Filter.mem_of_superset (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
      fun _ h ↦ h.le
  have hτ_pos_ev : ∀ᶠ τ : ℝ in 𝓝[>] (0 : ℝ), 0 < τ := self_mem_nhdsWithin
  obtain ⟨τ, hτ_pos, hτ_le1, hy_pos, hw_pos, hcent_quad, hφ_arm, hP_arm⟩ :=
    (hτ_pos_ev.and (hle1.and (hpos_y.and (hpos_w.and
      (hquad_cent.and (harm_phi.and harm_merit)))))).exists
  have hupper : x + τ • dx ∈ P.upperSet := by
    have hconv_eq : x + τ • dx = (1 - τ) • x + τ • (x + dx) := by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hconv_eq]
    exact P.convex_upperSet hx hqp.upper_mem (sub_nonneg.mpr hτ_le1) hτ_pos.le (sub_add_cancel 1 τ)
  have hint' : IsInteriorComp (y + τ • dy) (w + τ • dw) := ⟨hy_pos, hw_pos⟩
  have hcent' : IsCentral p (y + τ • dy) (w + τ • dw) := by
    refine ⟨hint', fun i ↦ ?_⟩
    have hid_i : (y + τ • dy) i * (w + τ • dw) i =
        (1 - τ) * (y i * w i) + τ * (σ * avgCompProduct y w) + τ ^ 2 * (dy i * dw i) := by
      have hc := hqp.comp_apply i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination τ * hc
    have hμ_eq : avgCompProduct (y + τ • dy) (w + τ • dw) =
        (1 - τ) * avgCompProduct y w + τ * (σ * avgCompProduct y w) +
          τ ^ 2 * ((dy ⬝ᵥ dw) / (m : ℝ)) := by
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      have hdot_eq : (y + τ • dy) ⬝ᵥ (w + τ • dw) =
          (1 - τ) * (y ⬝ᵥ w) + τ * (σ * (y ⬝ᵥ w)) + τ ^ 2 * (dy ⬝ᵥ dw) := by
        have hcomp_sum : w ⬝ᵥ dy + y ⬝ᵥ dw = -(1 - σ) * (y ⬝ᵥ w) := by
          calc w ⬝ᵥ dy + y ⬝ᵥ dw = ∑ j : Fin m, (w j * dy j + y j * dw j) := by
                simp only [dotProduct, Finset.sum_add_distrib]
            _ = ∑ j : Fin m, (-(y j * w j) + σ * avgCompProduct y w) :=
                Finset.sum_congr rfl fun j _ ↦ hqp.comp_apply j
            _ = -(y ⬝ᵥ w) + σ * ((m : ℝ) * avgCompProduct y w) := by
                rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const,
                  Finset.card_fin, nsmul_eq_mul]; change -(y ⬝ᵥ w) + _ = _; ring
            _ = -(1 - σ) * (y ⬝ᵥ w) := by rw [mul_avgCompProduct hm y w]; ring
        simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          dotProduct_comm dy w]
        linear_combination τ * hcomp_sum
      rw [avgCompProduct_def, hdot_eq, ← mul_avgCompProduct hm y w]; field_simp [hm0]
    rw [hid_i, hμ_eq]
    linarith [mul_nonneg (sub_nonneg.mpr hτ_le1) (sub_nonneg.mpr (hcent.prod_ge i)),
      mul_nonneg hτ_pos.le (hcent_quad i)]
  refine ⟨τ, ⟨hτ_pos, hτ_le1⟩, hupper, hint', hcent', ?_, ?_⟩
  · rw [hphi_deriv_eq] at hφ_arm; exact hφ_arm
  · rw [hmerit_eq]; exact hP_arm

/-- **Line-search step existence** with automatic penalty threshold `α₀ > 0`. -/
theorem exists_pipa_lineSearch_step {n m l k : ℕ} (P : MPECProgram n m l k)
    (hm : 0 < m) {x : Fin n → ℝ} {y w : Fin m → ℝ} {z : Fin l → ℝ} {c σ p c_arm : ℝ}
    {dx : Fin n → ℝ} {dy dw : Fin m → ℝ} {dz : Fin l → ℝ}
    (hx : x ∈ P.upperSet) (hcent : IsCentral p y w) (hp : p < 1)
    (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hc_arm : c_arm ∈ Set.Ioo (0 : ℝ) 1)
    (hqp : IsPIPAQPFeasible P x y w z c σ dx dy dw dz)
    (hf : DifferentiableAt ℝ (fun u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ) ↦
        P.obj u.1 u.2.1 u.2.2.1 u.2.2.2) (x, y, w, z))
    (hF : DifferentiableAt ℝ (fun u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ) ↦
        P.eqMap u.1 u.2.1 u.2.2.1 u.2.2.2) (x, y, w, z)) :
    ∃ α₀ > 0, ∀ α ≥ α₀, ∃ τ ∈ Set.Ioc (0 : ℝ) 1,
      x + τ • dx ∈ P.upperSet ∧ IsInteriorComp (y + τ • dy) (w + τ • dw) ∧
        IsCentral p (y + τ • dy) (w + τ • dw) ∧
        P.phi (x + τ • dx) (y + τ • dy) (w + τ • dw) (z + τ • dz) ≤
          P.phi x y w z +
            c_arm * τ * (-2 * euclidNorm (P.eqMap x y w z) ^ 2 - (1 - σ) * (y ⬝ᵥ w)) ∧
        P.penaltyMerit α (x + τ • dx) (y + τ • dy) (w + τ • dw) (z + τ • dz) <
          P.penaltyMerit α x y w z := by
  have hint := hcent.isInteriorComp
  obtain ⟨α₀, hα₀, hthresh⟩ := exists_penalty_threshold_dirDeriv_neg P hm hσ.2
    hint.y_nonneg hint.w_nonneg (Or.inr (hint.dotProduct_pos hm)) hqp hf hF
  refine ⟨α₀, hα₀, fun α hα ↦ ?_⟩
  have hdesc := hthresh α hα
  obtain ⟨τ, hτ, hupper, hint', hcent', hφ, hP⟩ :=
    exists_pipa_lineSearch_step_of_penalty P hm hx hcent hp hσ hc_arm hqp hf hF hdesc
  refine ⟨τ, hτ, hupper, hint', hcent', hφ, ?_⟩
  linarith [mul_neg_of_pos_of_neg (mul_pos hc_arm.1 hτ.1) hdesc]

end MeritAndLineSearch

/-! ### 4. Accumulation Points, Step-Suppression Pathology, and Counterexample -/

section ConvergenceAndPathology

/-- **Accumulation point existence (Subsection 3.5)**: any iterate sequence in a compact sublevel
set of `P.penaltyMerit α` admits a convergent subsequence whose limit lies in `P.upperSet` with
`y* ≥ 0`, `w* ≥ 0`, and `P.penaltyMerit α u* ≤ M`. -/
theorem exists_subseq_tendsto_of_compact_sublevel {n m l k : ℕ} (P : MPECProgram n m l k)
    (α M : ℝ) (u : ℕ → (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ))
    (hsub : ∀ v, (u v).1 ∈ P.upperSet ∧ (∀ i, 0 ≤ (u v).2.1 i) ∧
      (∀ i, 0 ≤ (u v).2.2.1 i) ∧ P.penaltyMerit α (u v).1 (u v).2.1 (u v).2.2.1 (u v).2.2.2 ≤ M)
    (hcomp : IsCompact {v : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ) |
        v.1 ∈ P.upperSet ∧ (∀ i, 0 ≤ v.2.1 i) ∧ (∀ i, 0 ≤ v.2.2.1 i) ∧
          P.penaltyMerit α v.1 v.2.1 v.2.2.1 v.2.2.2 ≤ M}) :
    ∃ (uStar : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ)) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 uStar) ∧ uStar.1 ∈ P.upperSet ∧
        (∀ i, 0 ≤ uStar.2.1 i) ∧ (∀ i, 0 ≤ uStar.2.2.1 i) ∧
        P.penaltyMerit α uStar.1 uStar.2.1 uStar.2.2.1 uStar.2.2.2 ≤ M := by
  obtain ⟨uStar, huStar, φ, hφ, hlim⟩ := hcomp.tendsto_subseq hsub
  exact ⟨uStar, φ, hφ, hlim, huStar.1, huStar.2.1, huStar.2.2.1, huStar.2.2.2⟩

private lemma continuous_dotProduct_fin {m : ℕ} :
    Continuous (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ p.1 ⬝ᵥ p.2) :=
  continuous_finsetSum _ fun i _ ↦
    ((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd)

/-- Any limit point of orthant-feasible iterates whose `P.phi` vanishes in the limit is feasible
for `P` when `P.eqMap` is continuous at the limit point. -/
theorem isFeasible_of_tendsto_phi_zero {n m l k : ℕ} (P : MPECProgram n m l k)
    {u : ℕ → (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ)}
    {uStar : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ)}
    (hlim : Tendsto u atTop (𝓝 uStar))
    (hx : ∀ v, (u v).1 ∈ P.upperSet) (hy : ∀ v i, 0 ≤ (u v).2.1 i)
    (hw : ∀ v i, 0 ≤ (u v).2.2.1 i)
    (hphi : Tendsto (fun v ↦ P.phi (u v).1 (u v).2.1 (u v).2.2.1 (u v).2.2.2) atTop (𝓝 0))
    (hF_cont : ContinuousAt (fun v : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ) ↦
        P.eqMap v.1 v.2.1 v.2.2.1 v.2.2.2) uStar) :
    P.IsFeasible uStar.1 uStar.2.1 uStar.2.2.1 uStar.2.2.2 := by
  have hxStar : uStar.1 ∈ P.upperSet := P.isClosed_upperSet.mem_of_tendsto
    ((continuous_fst.tendsto uStar).comp hlim) (Eventually.of_forall hx)
  have hyStar : ∀ i, 0 ≤ uStar.2.1 i := fun i ↦ ge_of_tendsto
    (((continuous_apply i).comp (continuous_fst.comp continuous_snd)).tendsto uStar |>.comp hlim)
    (Eventually.of_forall fun v ↦ hy v i)
  have hwStar : ∀ i, 0 ≤ uStar.2.2.1 i := fun i ↦ ge_of_tendsto
    (((continuous_apply i).comp
      (continuous_fst.comp (continuous_snd.comp continuous_snd))).tendsto uStar |>.comp hlim)
    (Eventually.of_forall fun v ↦ hw v i)
  have hphi_cont : ContinuousAt (fun v : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ) ↦
      P.phi v.1 v.2.1 v.2.2.1 v.2.2.2) uStar := by
    have heq : (fun v : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ) ↦
        P.phi v.1 v.2.1 v.2.2.1 v.2.2.2) =
        fun v ↦ euclidNorm (P.eqMap v.1 v.2.1 v.2.2.1 v.2.2.2) ^ 2 + v.2.1 ⬝ᵥ v.2.2.1 := by
      funext v; simp [MPECProgram.phi_apply]
    rw [heq]; refine ((continuous_euclidNorm.continuousAt.comp hF_cont).pow 2).add ?_
    exact (continuous_dotProduct_fin.comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.comp (continuous_snd.comp continuous_snd)))).continuousAt
  exact (P.isFeasible_iff_mem_upperSet_and_phi_eq_zero hyStar hwStar).mpr
    ⟨hxStar, tendsto_nhds_unique (hphi_cont.tendsto.comp hlim) hphi⟩

/-- Pointwise Euclidean step bound from `\eqref{eq:stepp_size}`. -/
theorem euclidNorm_dx_le_of_step_bound {n m l k : ℕ} (P : MPECProgram n m l k)
    {x : Fin n → ℝ} {y w : Fin m → ℝ} {z : Fin l → ℝ} {c : ℝ} {dx : Fin n → ℝ}
    (hstep : euclidNorm dx ^ 2 ≤ c * (euclidNorm (P.eqMap x y w z) + y ⬝ᵥ w)) :
    euclidNorm dx ≤ Real.sqrt (c * (euclidNorm (P.eqMap x y w z) + y ⬝ᵥ w)) :=
  Real.le_sqrt_of_sq_le hstep

/-- **Step-suppression pathology (Subsection 3.5)**: under `\eqref{eq:stepp_size}`, vanishing
`P.eqMap u^v → 0` and `y^v ⬝ᵥ w^v → 0` force `euclidNorm (dx^v) → 0` and `dx^v → 0`. -/
theorem tendsto_euclidNorm_dx_zero_of_step_bound {n m l k : ℕ} (P : MPECProgram n m l k)
    (c : ℝ) (x : ℕ → Fin n → ℝ) (y w : ℕ → Fin m → ℝ) (z : ℕ → Fin l → ℝ) (dx : ℕ → Fin n → ℝ)
    (hstep : ∀ v, euclidNorm (dx v) ^ 2 ≤ c * (euclidNorm (P.eqMap (x v) (y v) (w v) (z v)) +
      y v ⬝ᵥ w v))
    (hF : Tendsto (fun v ↦ P.eqMap (x v) (y v) (w v) (z v)) atTop (𝓝 0))
    (hyw : Tendsto (fun v ↦ y v ⬝ᵥ w v) atTop (𝓝 0)) :
    Tendsto (fun v ↦ euclidNorm (dx v)) atTop (𝓝 0) ∧ Tendsto dx atTop (𝓝 0) := by
  have hnorm_lim :
      Tendsto (fun v ↦ euclidNorm (P.eqMap (x v) (y v) (w v) (z v))) atTop (𝓝 0) := by
    have h0 := (continuous_euclidNorm (ι := Fin (m + l))).tendsto 0
    rw [euclidNorm_zero] at h0; exact h0.comp hF
  have hrhs_lim : Tendsto (fun v ↦ c * (euclidNorm (P.eqMap (x v) (y v) (w v) (z v)) +
      y v ⬝ᵥ w v)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (hnorm_lim.add hyw)
  have heuclid : Tendsto (fun v ↦ euclidNorm (dx v)) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp
      (squeeze_zero (fun v ↦ sq_nonneg (euclidNorm (dx v))) hstep hrhs_lim)
    rw [Real.sqrt_zero] at hsqrt; exact hsqrt.congr fun v ↦ Real.sqrt_sq (euclidNorm_nonneg (dx v))
  have hdx : Tendsto dx atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]; intro i; simp only [Pi.zero_apply]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun v ↦ ?_) heuclid
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (euclidNorm_nonneg (dx v))]
    refine Real.sqrt_le_sqrt ?_; rw [euclidNorm_sq]
    simpa [dotProduct, sq] using Finset.single_le_sum (f := fun j : Fin n ↦ dx v j * dx v j)
      (fun j _ ↦ mul_self_nonneg (dx v j)) (Finset.mem_univ i)
  exact ⟨heuclid, hdx⟩

private noncomputable def leyfferStallState : ℕ → ℝ × ℝ × ℝ
  | 0 => (2, 1 / 64, 2 + 1 / 64)
  | v + 1 =>
    let (x, y, w) := leyfferStallState v
    let dx := -Real.sqrt (y * w)
    let dy := (-(1 - (1 / 16 : ℝ)) * y * w - y * dx) / (w + y)
    (x + dx, y + dy, w + dy + dx)

private lemma leyffer_y_succ_le {y w : ℝ} (hy_pos : 0 < y) (hy_le : y ≤ 1 / 64)
    (hw_lo : 3 / 2 ≤ w) (hsqrt : Real.sqrt (y * w) ≤ 1 / 4) :
    y + (-(1 - (1 / 16 : ℝ)) * y * w - y * (-Real.sqrt (y * w))) / (w + y) ≤ (1 / 4 : ℝ) * y := by
  have hwy : 0 < w + y := by linarith
  have heq : y + (-(1 - (1 / 16 : ℝ)) * y * w - y * (-Real.sqrt (y * w))) / (w + y) =
      y * (y + (1 / 16 : ℝ) * w + Real.sqrt (y * w)) / (w + y) := by field_simp [hwy.ne']; ring
  rw [heq, div_le_iff₀ hwy]
  calc y * (y + (1 / 16 : ℝ) * w + Real.sqrt (y * w)) ≤ y * ((1 / 4 : ℝ) * (w + y)) :=
        mul_le_mul_of_nonneg_left (by linarith) hy_pos.le
    _ = (1 / 4 : ℝ) * y * (w + y) := by ring

private lemma leyfferStallState_invariants (v : ℕ) :
    let (x, y, w) := leyfferStallState v
    3 / 2 + (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ v ≤ x ∧ x ≤ 2 ∧
      0 < y ∧ y ≤ (1 / 64 : ℝ) * (1 / 4 : ℝ) ^ v ∧ w = x + y := by
  induction v with
  | zero => simp only [leyfferStallState, pow_zero, mul_one]; norm_num
  | succ v ih =>
    rcases ih with ⟨hx_lo, hx_hi, hy_pos, hy_hi, hw_eq⟩
    set x := (leyfferStallState v).1; set y := (leyfferStallState v).2.1
    set w := (leyfferStallState v).2.2
    have hpow4 : (1 / 4 : ℝ) ^ v ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hpow2_le : (1 / 2 : ℝ) ^ v ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hpow2_nn : 0 ≤ (1 / 2 : ℝ) ^ v := by positivity
    have hw_lo : 3 / 2 ≤ w := by linarith
    have hw_hi : w < 4 := by linarith
    have hwy_pos : 0 < w + y := by linarith
    have hsqrt_le : Real.sqrt (y * w) ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ v := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hsq : ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ v) ^ 2 = (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ v := by
        rw [mul_pow, ← pow_mul, mul_comm v 2, pow_mul]; norm_num
      rw [hsq]; nlinarith [mul_le_mul hy_hi hw_hi.le (by positivity) (by positivity)]
    have hsqrt_14 : Real.sqrt (y * w) ≤ 1 / 4 := hsqrt_le.trans (by nlinarith)
    have hsqrt_pos : 0 < Real.sqrt (y * w) := Real.sqrt_pos.mpr (mul_pos hy_pos (by linarith))
    have hx'_lo : 3 / 2 + (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (v + 1) ≤ x - Real.sqrt (y * w) := by
      rw [pow_succ]; linarith
    have hy'_eq :
        y + (-(1 - (1 / 16 : ℝ)) * y * w - y * (-Real.sqrt (y * w))) / (w + y) =
          y * (y + (1 / 16 : ℝ) * w + Real.sqrt (y * w)) / (w + y) := by
      field_simp [hwy_pos.ne']; ring
    have hy'_pos : 0 < (leyfferStallState (v + 1)).2.1 := by
      change 0 < y + (-(1 - (1 / 16 : ℝ)) * y * w - y * (-Real.sqrt (y * w))) / (w + y)
      rw [hy'_eq]; positivity
    have hy'_hi : (leyfferStallState (v + 1)).2.1 ≤ (1 / 64 : ℝ) * (1 / 4 : ℝ) ^ (v + 1) := by
      have h1 := leyffer_y_succ_le hy_pos (by nlinarith) hw_lo hsqrt_14
      calc (leyfferStallState (v + 1)).2.1 ≤ (1 / 4 : ℝ) * y := h1
        _ ≤ (1 / 4 : ℝ) * ((1 / 64 : ℝ) * (1 / 4 : ℝ) ^ v) := by gcongr
        _ = (1 / 64 : ℝ) * (1 / 4 : ℝ) ^ (v + 1) := by rw [pow_succ]; ring
    exact ⟨hx'_lo, by change x + (-Real.sqrt (y * w)) ≤ 2; linarith, hy'_pos, hy'_hi,
      by change w + _ + _ = x + _ + (y + _); linarith [hw_eq]⟩

private lemma fin1_affine_fderiv {a : Fin 1 → ℝ} (α c : ℝ) :
    fderiv ℝ (fun t : Fin 1 → ℝ ↦ ![α * t 0 + c]) a =
      ContinuousLinearMap.pi fun _ : Fin 1 ↦
        α • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0 :=
  (hasFDerivAt_pi.2 fun i ↦ by
    obtain rfl : i = 0 := Fin.eq_zero i
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt.const_mul
      α).add_const c).fderiv

/-- **Non-degenerate counterexample witness (Subsection 3.5 / Leyffer's mechanism)**:
explicit `MPECProgram 1 1 0 1` (`obj = x₀`, `F(x, y, w) = x₀ + y₀ - w₀`, `x₀ ≥ 0`, `Q = [1]`,
`c = 1`, `σ = 1 / 16`) with unit-step iterates `u (v + 1) = u v + d v` satisfying upper-level
feasibility, `IsInteriorComp`, `IsCentral (1 / 2)`, `IsPIPAQPSubproblemOpt`, strict decrease of
`P.phi` and `P.penaltyMerit α` for all `α ≥ 0`, and convergence to a feasible point `uStar`
which is **not** stationary (`dir ∈ posTangentConeAt P.feasibleSet uStar` with `fderiv < 0`). -/
theorem exists_pipa_nonstationary_convergence_witness :
    ∃ (P : MPECProgram 1 1 0 1) (Q : Matrix (Fin 1) (Fin 1) ℝ) (c σ : ℝ)
      (u d : ℕ → (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 0 → ℝ))
      (uStar dir : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 0 → ℝ)),
      Q.PosDef ∧
        (∀ v, Complementarity.IsMixedP (pipaEqJacY P (u v).1 (u v).2.1 (u v).2.2.1 (u v).2.2.2)
          (pipaEqJacW P (u v).1 (u v).2.1 (u v).2.2.1 (u v).2.2.2)
          (pipaEqJacZ P (u v).1 (u v).2.1 (u v).2.2.1 (u v).2.2.2)) ∧
        (∀ v, (u v).1 ∈ P.upperSet ∧ IsInteriorComp (u v).2.1 (u v).2.2.1 ∧
          IsCentral (1 / 2 : ℝ) (u v).2.1 (u v).2.2.1 ∧
          IsPIPAQPSubproblemOpt P (u v).1 (u v).2.1 (u v).2.2.1 (u v).2.2.2 Q c σ
            (d v).1 (d v).2.1 (d v).2.2.1 (d v).2.2.2 ∧
          u (v + 1) = u v + d v ∧
          P.phi (u (v + 1)).1 (u (v + 1)).2.1 (u (v + 1)).2.2.1 (u (v + 1)).2.2.2 <
            P.phi (u v).1 (u v).2.1 (u v).2.2.1 (u v).2.2.2 ∧
          ∀ α ≥ 0,
            P.penaltyMerit α (u (v + 1)).1 (u (v + 1)).2.1 (u (v + 1)).2.2.1 (u (v + 1)).2.2.2 <
              P.penaltyMerit α (u v).1 (u v).2.1 (u v).2.2.1 (u v).2.2.2) ∧
        Tendsto u atTop (𝓝 uStar) ∧
        P.IsFeasible uStar.1 uStar.2.1 uStar.2.2.1 uStar.2.2.2 ∧
        dir ∈ posTangentConeAt P.feasibleSet uStar ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, uStar + t • dir ∈ P.feasibleSet) ∧
        fderiv ℝ (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 0 → ℝ) ↦
          P.obj p.1 p.2.1 p.2.2.1 p.2.2.2) uStar dir < 0 := by
  let P : MPECProgram 1 1 0 1 :=
    { obj := fun x _ _ _ ↦ x 0, eqMap := fun x y w _ ↦ ![x 0 + y 0 - w 0],
      upperMat := Matrix.of ![![(-1 : ℝ)]], upperRhs := ![0] }
  let Q : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)]]
  let c : ℝ := 1; let σ : ℝ := 1 / 16
  let u : ℕ → (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 0 → ℝ) := fun v ↦
    (![(leyfferStallState v).1], ![(leyfferStallState v).2.1],
      ![(leyfferStallState v).2.2], Fin.elim0)
  let d : ℕ → (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 0 → ℝ) := fun v ↦
    let (_, y, w) := leyfferStallState v
    let dx := -Real.sqrt (y * w)
    let dy := (-(1 - σ) * y * w - y * dx) / (w + y)
    (![dx], ![dy], ![dy + dx], Fin.elim0)
  have hQ_posDef : Q.PosDef := ⟨by ext i j; fin_cases i; fin_cases j; rfl, fun v hv ↦ by
    have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (Finsupp.ext fun i ↦ by fin_cases i; exact h0)
    have hsum : (v.sum fun i xi ↦ v.sum fun j xj ↦ star xi * Q i j * xj) = v 0 * v 0 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_one]
      simp [Finsupp.sum_fintype, Q]
    rw [hsum]; exact mul_self_pos.mpr hv0⟩
  have hjacX : ∀ a b c' d', pipaEqJacX P a b c' d' = Matrix.of ![![1]] := fun a b c' d' ↦ by
    ext r i; obtain rfl : r = 0 := Fin.eq_zero r; obtain rfl : i = 0 := Fin.eq_zero i
    have heq : (fun x' ↦ P.eqMap x' b c' d') = fun x' ↦ ![1 * x' 0 + (b 0 - c' 0)] := by
      ext x' j; obtain rfl : j = 0 := Fin.eq_zero j; simp [P]; ring
    rw [pipaEqJacX_apply, heq, fin1_affine_fderiv]; simp
  have hjacY : ∀ a b c' d', pipaEqJacY P a b c' d' = Matrix.of ![![1]] := fun a b c' d' ↦ by
    ext r i; obtain rfl : r = 0 := Fin.eq_zero r; obtain rfl : i = 0 := Fin.eq_zero i
    have heq : (fun y' ↦ P.eqMap a y' c' d') = fun y' ↦ ![1 * y' 0 + (a 0 - c' 0)] := by
      ext y' j; obtain rfl : j = 0 := Fin.eq_zero j; simp [P]; ring
    rw [pipaEqJacY_apply, heq, fin1_affine_fderiv]; simp
  have hjacW : ∀ a b c' d', pipaEqJacW P a b c' d' = Matrix.of ![![-1]] := fun a b c' d' ↦ by
    ext r i; obtain rfl : r = 0 := Fin.eq_zero r; obtain rfl : i = 0 := Fin.eq_zero i
    have heq : (fun w' ↦ P.eqMap a b w' d') = fun w' ↦ ![(-1) * w' 0 + (a 0 + b 0)] := by
      ext w' j; obtain rfl : j = 0 := Fin.eq_zero j; simp [P]; ring
    rw [pipaEqJacW_apply, heq, fin1_affine_fderiv]; simp
  have hjacZ : ∀ a b c' d', pipaEqJacZ P a b c' d' = 0 := fun _ _ _ _ ↦ by
    ext _ i; exact Fin.elim0 i
  have hf_gradX : ∀ a b c' d', pipaObjGradX P a b c' d' = ![1] := fun a b c' d' ↦ by
    ext i; obtain rfl : i = 0 := Fin.eq_zero i
    have heq : (fun x' ↦ P.obj x' b c' d') =
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) := rfl
    rw [pipaObjGradX_apply, heq, ContinuousLinearMap.fderiv]; simp
  have hf_gradY : ∀ a b c' d', pipaObjGradY P a b c' d' = 0 := fun a b c' d' ↦ by
    ext i; obtain rfl : i = 0 := Fin.eq_zero i
    rw [pipaObjGradY_apply, (hasFDerivAt_const (a 0) b).fderiv]; simp
  have hf_gradW : ∀ a b c' d', pipaObjGradW P a b c' d' = 0 := fun a b c' d' ↦ by
    ext i; obtain rfl : i = 0 := Fin.eq_zero i
    rw [pipaObjGradW_apply, (hasFDerivAt_const (a 0) c').fderiv]; simp
  have hf_gradZ : ∀ a b c' d', pipaObjGradZ P a b c' d' = 0 := fun _ _ _ _ ↦ by
    ext i; exact Fin.elim0 i
  have hMP : ∀ v, Complementarity.IsMixedP
      (pipaEqJacY P (u v).1 (u v).2.1 (u v).2.2.1 (u v).2.2.2)
      (pipaEqJacW P (u v).1 (u v).2.1 (u v).2.2.1 (u v).2.2.2)
      (pipaEqJacZ P (u v).1 (u v).2.1 (u v).2.2.1 (u v).2.2.2) := fun v ↦ by
    rw [hjacY, hjacW, hjacZ]
    refine ⟨fun _ _ _ ↦ funext fun k ↦ Fin.elim0 k, fun r s _ hsum hne ↦ ⟨0, ?_⟩⟩
    have h0 := congrFun hsum 0
    simp only [mulVec, dotProduct, Fin.sum_univ_one, Fin.sum_univ_zero, add_zero, Matrix.of_apply,
      Matrix.cons_val_zero, Pi.add_apply, Pi.zero_apply] at h0
    have hrs : s 0 = r 0 := by linarith
    have hr0 : r 0 ≠ 0 := fun hz ↦ by
      have hs0 : s 0 = 0 := by linarith
      rcases hne with hnr | hns
      · exact hnr (funext fun i ↦ by fin_cases i; exact hz)
      · exact hns (funext fun i ↦ by fin_cases i; exact hs0)
    rw [hrs]; exact mul_self_pos.mpr hr0
  have hstep_all : ∀ v, (u v).1 ∈ P.upperSet ∧ IsInteriorComp (u v).2.1 (u v).2.2.1 ∧
      IsCentral (1 / 2 : ℝ) (u v).2.1 (u v).2.2.1 ∧
      IsPIPAQPSubproblemOpt P (u v).1 (u v).2.1 (u v).2.2.1 (u v).2.2.2 Q c σ
        (d v).1 (d v).2.1 (d v).2.2.1 (d v).2.2.2 ∧
      u (v + 1) = u v + d v ∧
      P.phi (u (v + 1)).1 (u (v + 1)).2.1 (u (v + 1)).2.2.1 (u (v + 1)).2.2.2 <
        P.phi (u v).1 (u v).2.1 (u v).2.2.1 (u v).2.2.2 ∧
      ∀ α ≥ 0,
        P.penaltyMerit α (u (v + 1)).1 (u (v + 1)).2.1 (u (v + 1)).2.2.1 (u (v + 1)).2.2.2 <
          P.penaltyMerit α (u v).1 (u v).2.1 (u v).2.2.1 (u v).2.2.2 := fun v ↦ by
    obtain ⟨hx_lo, hx_hi, hy_pos, hy_hi, hw_eq⟩ := leyfferStallState_invariants v
    have h_succ := leyfferStallState_invariants (v + 1)
    dsimp only at h_succ
    set xv := (leyfferStallState v).1; set yv := (leyfferStallState v).2.1
    set wv := (leyfferStallState v).2.2
    set x' := (leyfferStallState (v + 1)).1; set y' := (leyfferStallState (v + 1)).2.1
    set w' := (leyfferStallState (v + 1)).2.2
    have hpow4_le : (1 / 4 : ℝ) ^ v ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hpow2_nn : 0 ≤ (1 / 2 : ℝ) ^ v := by positivity
    have hx_ge32 : 3 / 2 ≤ xv := by linarith
    have hy_le64 : yv ≤ 1 / 64 := by nlinarith
    have hw_lo : 3 / 2 ≤ wv := by linarith
    have hw_pos : 0 < wv := by linarith
    have hupper : (u v).1 ∈ P.upperSet := fun j ↦ by
      obtain rfl : j = 0 := Fin.eq_zero j; simp [P, u, mulVec, dotProduct]; linarith
    have hint : IsInteriorComp (u v).2.1 (u v).2.2.1 :=
      ⟨fun i ↦ by obtain rfl : i = 0 := Fin.eq_zero i; exact hy_pos,
       fun i ↦ by obtain rfl : i = 0 := Fin.eq_zero i; exact hw_pos⟩
    have hcent : IsCentral (1 / 2 : ℝ) (u v).2.1 (u v).2.2.1 := by
      refine ⟨hint, fun i ↦ ?_⟩; obtain rfl : i = 0 := Fin.eq_zero i
      simp only [avgCompProduct_def, u, dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero,
        Nat.cast_one, div_one]
      nlinarith [mul_pos hy_pos hw_pos]
    have hsucc : u (v + 1) = u v + d v := by
      ext i <;> fin_cases i <;> simp [u, d, leyfferStallState, σ, add_assoc]
    have heq_zero : P.eqMap (u v).1 (u v).2.1 (u v).2.2.1 (u v).2.2.2 = 0 := by
      ext i; obtain rfl : i = 0 := Fin.eq_zero i; simp [P, u]; linarith [hw_eq]
    have hdx_le_14 : Real.sqrt (yv * wv) ≤ 1 / 4 := by
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      have : wv < 4 := by linarith
      nlinarith [hy_le64]
    have hdx_le_one : Real.sqrt (yv * wv) ≤ 1 := hdx_le_14.trans (by norm_num)
    have hfeas_d : IsPIPAQPFeasible P (u v).1 (u v).2.1 (u v).2.2.1 (u v).2.2.2 c σ
        (d v).1 (d v).2.1 (d v).2.2.1 (d v).2.2.2 := by
      rw [isPIPAQPFeasible_iff]
      refine ⟨fun j ↦ ?_, ?_, ?_, ?_⟩
      · obtain rfl : j = 0 := Fin.eq_zero j
        have hpow'_nn : 0 ≤ (1 / 2 : ℝ) ^ (v + 1) := by positivity
        have hx'lo : 3 / 2 + (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (v + 1) ≤ xv + (-Real.sqrt (yv * wv)) :=
          h_succ.1
        simp [P, u, d, mulVec, dotProduct]; linarith
      · rw [heq_zero, euclidNorm_zero, zero_add]
        simp only [euclidNorm_sq, d, u, dotProduct, Fin.sum_univ_one, c, one_mul,
          Matrix.cons_val_zero, neg_mul, mul_neg, neg_neg]
        rw [Real.mul_self_sqrt (mul_pos hy_pos hw_pos).le]
      · rw [hjacX, hjacY, hjacW, hjacZ, heq_zero, neg_zero]
        ext i; obtain rfl : i = 0 := Fin.eq_zero i
        simp only [d, mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero,
          Pi.add_apply, Pi.zero_apply]
        ring
      · ext i; obtain rfl : i = 0 := Fin.eq_zero i
        have hwy : (leyfferStallState v).2.2 + (leyfferStallState v).2.1 ≠ 0 := by linarith
        simp only [d, u, mulVec_diagonal, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
          avgCompProduct_def, dotProduct, Fin.sum_univ_one, Nat.cast_one, div_one, mul_one,
          Matrix.cons_val_zero]
        field_simp [hwy]; ring
    have hopt_d : IsPIPAQPSubproblemOpt P (u v).1 (u v).2.1 (u v).2.2.1 (u v).2.2.2 Q c σ
        (d v).1 (d v).2.1 (d v).2.2.1 (d v).2.2.2 := by
      refine ⟨hfeas_d, fun dx' dy' dw' dz' h' ↦ ?_⟩
      rw [pipaQPObj_apply, pipaQPObj_apply, hf_gradX, hf_gradY, hf_gradW, hf_gradZ]
      simp only [dotProduct, Fin.sum_univ_one, Q, mulVec, Matrix.of_apply, Matrix.cons_val_zero, d]
      have hsq' : (dx' 0) ^ 2 ≤ yv * wv := by
        have hs := h'.step_sq_le
        rw [heq_zero, euclidNorm_zero, zero_add, euclidNorm_sq] at hs
        simpa [u, c, dotProduct, sq] using hs
      have hge : -Real.sqrt (yv * wv) ≤ dx' 0 := by
        have habs : |dx' 0| ≤ Real.sqrt (yv * wv) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq'
        linarith [(abs_le.mp habs).1]
      set s := dx' 0; set t := -Real.sqrt (yv * wv)
      have hdiff_nn :
          0 ≤ (1 * s + 1 / 2 * (s * (1 * s))) - (1 * t + 1 / 2 * (t * (1 * t))) := by
        rw [show (1 * s + 1 / 2 * (s * (1 * s))) - (1 * t + 1 / 2 * (t * (1 * t))) =
            (s - t) * (1 + (s + t) / 2) by ring]
        exact mul_nonneg (sub_nonneg.mpr hge) (by linarith)
      simpa [Matrix.cons_val_zero] using hdiff_nn
    have hx_lt : x' < xv := by
      change xv + (-Real.sqrt (yv * wv)) < xv
      linarith [Real.sqrt_pos.mpr (mul_pos hy_pos hw_pos)]
    have hy_lt : y' < yv := by
      have h14 := leyffer_y_succ_le hy_pos hy_le64 hw_lo hdx_le_14
      change yv + (-(1 - (1 / 16 : ℝ)) * yv * wv - yv * (-Real.sqrt (yv * wv))) /
        (wv + yv) < yv
      linarith
    have hw_lt : w' < wv := by linarith [h_succ.2.2.2.2, hw_eq, hx_lt, hy_lt]
    have hphi_lt : P.phi (u (v + 1)).1 (u (v + 1)).2.1 (u (v + 1)).2.2.1 (u (v + 1)).2.2.2 <
        P.phi (u v).1 (u v).2.1 (u v).2.2.1 (u v).2.2.2 := by
      have heq_zero' : P.eqMap (u (v + 1)).1 (u (v + 1)).2.1 (u (v + 1)).2.2.1
          (u (v + 1)).2.2.2 = 0 := by
        ext i; obtain rfl : i = 0 := Fin.eq_zero i
        simp only [P, u, Matrix.cons_val_zero, Pi.zero_apply]; linarith [h_succ.2.2.2.2]
      rw [MPECProgram.phi_apply, MPECProgram.phi_apply, heq_zero, heq_zero', euclidNorm_zero,
        zero_pow (by norm_num), zero_add, zero_add]
      simp only [u, dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero]
      have hw'_pos : 0 < w' := by
        have hpow'_nn : 0 ≤ (1 / 2 : ℝ) ^ (v + 1) := by positivity
        linarith [h_succ.2.2.2.2, h_succ.1, h_succ.2.2.1]
      nlinarith [h_succ.2.2.1, hw'_pos, hy_lt, hw_lt]
    refine ⟨hupper, hint, hcent, hopt_d, hsucc, hphi_lt, fun α hα ↦ ?_⟩
    rw [MPECProgram.penaltyMerit_apply, MPECProgram.penaltyMerit_apply]
    have hobj_lt : P.obj (u (v + 1)).1 (u (v + 1)).2.1 (u (v + 1)).2.2.1 (u (v + 1)).2.2.2 <
        P.obj (u v).1 (u v).2.1 (u v).2.2.1 (u v).2.2.2 := hx_lt
    nlinarith [hphi_lt, hobj_lt]
  let xSeq : ℕ → ℝ := fun v ↦ (leyfferStallState v).1
  let ySeq : ℕ → ℝ := fun v ↦ (leyfferStallState v).2.1
  let wSeq : ℕ → ℝ := fun v ↦ (leyfferStallState v).2.2
  have hx_anti : Antitone xSeq := antitone_nat_of_succ_le fun v ↦ by
    obtain ⟨-, -, hy_pos, -, hw_eq⟩ := leyfferStallState_invariants v
    change xSeq v + (-Real.sqrt (ySeq v * wSeq v)) ≤ xSeq v
    linarith [Real.sqrt_nonneg (ySeq v * wSeq v)]
  have hx_bdd : BddBelow (Set.range xSeq) := ⟨3 / 2, fun _ ⟨v, hv⟩ ↦ by
    obtain ⟨hx_lo, -, -, -, -⟩ := leyfferStallState_invariants v
    have hpow2_nn : 0 ≤ (1 / 2 : ℝ) ^ v := by positivity
    rw [← hv]; change 3 / 2 ≤ (leyfferStallState v).1; linarith⟩
  let xStar : ℝ := ⨅ v : ℕ, xSeq v
  have hx_lim : Tendsto xSeq atTop (𝓝 xStar) := tendsto_atTop_ciInf hx_anti hx_bdd
  have hxStar_ge : 3 / 2 ≤ xStar := le_ciInf fun v ↦ by
    obtain ⟨hx_lo, -, -, -, -⟩ := leyfferStallState_invariants v
    have hpow2_nn : 0 ≤ (1 / 2 : ℝ) ^ v := by positivity
    change 3 / 2 ≤ (leyfferStallState v).1; linarith
  have hy_lim : Tendsto ySeq atTop (𝓝 0) := by
    have hpow : Tendsto (fun v : ℕ ↦ (1 / 64 : ℝ) * (1 / 4 : ℝ) ^ v) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1))
    exact squeeze_zero (fun v ↦ (leyfferStallState_invariants v).2.2.1.le)
      (fun v ↦ (leyfferStallState_invariants v).2.2.2.1) hpow
  have hw_lim : Tendsto wSeq atTop (𝓝 xStar) := by
    have heq : wSeq = fun v ↦ xSeq v + ySeq v := funext fun v ↦
      (leyfferStallState_invariants v).2.2.2.2
    rw [heq]; simpa using hx_lim.add hy_lim
  let uStar : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 0 → ℝ) :=
    (![xStar], ![0], ![xStar], Fin.elim0)
  let dir : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 0 → ℝ) :=
    (![-1], ![0], ![-1], Fin.elim0)
  have hu_lim : Tendsto u atTop (𝓝 uStar) := by
    rw [nhds_prod_eq, nhds_prod_eq, nhds_prod_eq]
    refine (tendsto_pi_nhds.2 fun i ↦ ?_).prodMk ((tendsto_pi_nhds.2 fun i ↦ ?_).prodMk
      ((tendsto_pi_nhds.2 fun i ↦ ?_).prodMk (tendsto_pi_nhds.2 fun i ↦ Fin.elim0 i)))
    · obtain rfl : i = 0 := Fin.eq_zero i; exact hx_lim
    · obtain rfl : i = 0 := Fin.eq_zero i; exact hy_lim
    · obtain rfl : i = 0 := Fin.eq_zero i; exact hw_lim
  have hcurve_feas : ∀ t ∈ Set.Icc (0 : ℝ) 1, uStar + t • dir ∈ P.feasibleSet := fun t ht ↦ by
    rw [MPECProgram.mem_feasibleSet_iff, MPECProgram.isFeasible_iff]
    refine ⟨fun j ↦ by
        obtain rfl : j = 0 := Fin.eq_zero j
        simp [P, uStar, dir, mulVec, dotProduct]; linarith [ht.2, hxStar_ge],
      ?_, fun i ↦ by obtain rfl : i = 0 := Fin.eq_zero i; simp [uStar, dir],
      fun i ↦ by obtain rfl : i = 0 := Fin.eq_zero i; simp [uStar, dir]; linarith [ht.2, hxStar_ge],
      by simp [uStar, dir, dotProduct]⟩
    ext i; obtain rfl : i = 0 := Fin.eq_zero i; simp [P, uStar, dir]
  have hdir_tan : dir ∈ posTangentConeAt P.feasibleSet uStar := by
    refine mem_tangentConeAt_of_seq atTop (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ≥0))
      (fun k : ℕ ↦ ((k + 1 : ℝ)⁻¹) • dir) ?_ ?_ ?_
    · have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [one_div, zero_smul] using hinv.smul_const dir
    · refine Eventually.of_forall fun k ↦ hcurve_feas ((k + 1 : ℝ)⁻¹) ⟨by positivity, ?_⟩
      exact inv_le_one_of_one_le₀ (by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k])
    · refine tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ ?_)
      dsimp only; rw [NNReal.smul_def, smul_smul]; push_cast
      rw [mul_inv_cancel₀ (by positivity), one_smul]
  have hf_neg : fderiv ℝ (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 0 → ℝ) ↦
      P.obj p.1 p.2.1 p.2.2.1 p.2.2.2) uStar dir < 0 := by
    let L : ((Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 0 → ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
        (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) ((Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 0 → ℝ)))
    have hL : (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 0 → ℝ) ↦
        P.obj p.1 p.2.1 p.2.2.1 p.2.2.2) = L := rfl
    rw [hL, L.hasFDerivAt.fderiv]; change dir.1 0 < 0; norm_num [dir]
  exact ⟨P, Q, c, σ, u, d, uStar, dir, hQ_posDef, hMP, hstep_all, hu_lim,
    by simpa using hcurve_feas 0 ⟨le_rfl, zero_le_one⟩, hdir_tan, hcurve_feas, hf_neg⟩

end ConvergenceAndPathology
end Papers.arxiv_2604_15690
