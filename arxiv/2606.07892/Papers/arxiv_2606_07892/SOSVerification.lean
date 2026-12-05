module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chuanrui Jiang and Andrew Clark, "Verification Framework for the Union of Control Barrier
Functions", arXiv:2606.07892, https://arxiv.org/abs/2606.07892. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Rename
public import Papers.arxiv_2606_07892.Preliminaries

import PaperLib.Optimization.IntegerProgramming.Basic
import TauCeti.Analysis.MvPolynomial.Jacobian

/-!
# Sum-of-Squares Verification Framework for Union-CBFs

This module formalizes Section V of Jiang and Clark,
*Verification Framework for the Union of Control Barrier Functions* (`arXiv:2606.07892v1`):
polynomial Lie derivatives and their analytic derivative bridges, tightened polyhedral input sets,
the verification linear system $(\Lambda_p(x), \xi_p(x))$ and finite-type squared-variable Farkas
duality, the Strategy I partition-cell SOS verification framework (`VerifProblem1`, `StatementT1`,
`StatementT2`, `StatementT3`), the Strategy II per-barrier SOS verification framework
(`VerifProblem2`) and its reduction to Strategy I, CBF validity verification and a counterexample
to the sign discrepancy in `\label{eq:verify_validity_prog}`, and a non-degenerate planar four-CBF
witness (`exists_motivating_example_sos_witness`).

## Main declarations

* `polyLieDerivDrift`, `polyLieDerivControl`, `contDiff_eval_mvPolynomial`,
  `eval_polyLieDerivDrift`, `eval_polyLieDerivControl`, `tightControlSet`,
  `tightControlSet_subset_interior`, `verifLambdaPoly`, `verifXiPoly`, `verifLambdaAt`,
  `verifXiAt`, `verif_le_iff_strict_safety`, `farkas_le_iff_empty_fintype`,
  `farkas_le_iff_sq_empty_fintype`, `liftLeftPoly`
* `polyUnionSafeSet`, `partitionCell`, `closedPartitionCell`,
  `iUnion_partitionCell_eq_polyUnionSafeSet`, `pairwiseDisjoint_partitionCell`, `VerifProblem1`,
  `StatementT1`, `StatementT2`, `StatementT3`, `emptyCellSOSPoly`, `IsEmptyCellSOSFeasible`,
  `partitionCell_eq_empty_of_sos`, `t3SOSPoly`, `IsT3SOSFeasible`, `statementT3_of_sos`,
  `verifProblem1_of_sos_strategyI`
* `VerifProblem2`, `verif2SOSPoly`, `IsVerif2SOSFeasible`, `verifProblem2_at_of_sos`,
  `verifProblem2_of_sos`, `verifProblem1_of_verifProblem2`,
  `isT3SOSFeasible_of_exists_mem_isVerif2SOSFeasible`
* `unsafePolySet`, `validitySOSPoly`, `IsValiditySOSFeasible`, `disjoint_unsafe_at_of_sos_validity`,
  `disjoint_unsafe_of_sos_validity`, `disjoint_unsafe_of_sample_covering`,
  `validity_sos_sign_erratum_counterexample`, `exists_motivating_example_sos_witness`

## Source correspondence

* `\label{eq:xi_lambda}` (lines 5–20): `tightControlSet`, `tightControlSet_subset_interior`,
  `verifLambdaPoly`, `verifXiPoly`, `verifLambdaAt`, `verifXiAt`, `verif_le_iff_strict_safety`.
* `\label{sec:verification_I}` (lines 21–42): `VerifProblem1`, `partitionCell`,
  `iUnion_partitionCell_eq_polyUnionSafeSet`, `pairwiseDisjoint_partitionCell`, `StatementT1`,
  `StatementT2`, `verifProblem1_iff_statementT1`, `statementT1_iff_forall_nonempty_statementT2`.
* `\label{lemma:non_empty_subset_union}` (`\label{eq:non_empty_subset_union}`, lines 44–64):
  `lt_zero_iff_exists_sq_mul_add_one_eq_zero`, `emptyCellSOSPoly`, `IsEmptyCellSOSFeasible`,
  `partitionCell_eq_empty_of_sos`.
* Step 3 and `\label{thm:verification_T3}` (`\label{eq:T3_verification_prog}`, lines 66–119):
  `closedPartitionCell`, `StatementT3`, `statementT2_of_statementT3`, `t3SOSPoly`,
  `IsT3SOSFeasible`, `statementT3_of_sos`, `verifProblem1_of_sos_strategyI`.
* Section V-B and `\label{eq:verify_theorem4}` (lines 120–148): `VerifProblem2`, `verif2SOSPoly`,
  `IsVerif2SOSFeasible`, `verifProblem2_at_of_sos`, `verifProblem2_of_sos`,
  `verifProblem1_of_verifProblem2`, `isT3SOSFeasible_of_exists_mem_isVerif2SOSFeasible`.
* Section V-C and `\label{eq:verify_validity_prog}` (lines 150–160): `unsafePolySet`,
  `validitySOSPoly`, `IsValiditySOSFeasible`, `disjoint_unsafe_at_of_sos_validity`,
  `disjoint_unsafe_of_sos_validity`, `disjoint_unsafe_of_sample_covering`,
  `validity_sos_sign_erratum_counterexample`.

## Formalization Notes

* In `arXiv:2606.07892v1`, Section V-C, `\label{eq:verify_validity_prog}`
  (`Sum_Of_Squares_Verification_Framework.tex`, lines 155–158), for
  $\mathcal{X}_u = \{\mathbf{x} \mid \mathbf{l}(\mathbf{x}) \le \mathbf{0}\}$, certifying emptiness
  of $\{\mathbf{x} \mid h_p(\mathbf{x}) \ge 0,\; -\mathbf{l}(\mathbf{x}) \ge \mathbf{0}\}$ requires
  $-1 - s(\mathbf{x}) h_p(\mathbf{x}) + \mathbf{s}_l^\top(\mathbf{x}) \mathbf{l}(\mathbf{x})$
  to be SOS, whereas the displayed constraint writes `-` before $\mathbf{s}_l^\top \mathbf{l}$.
  `Papers.arxiv_2606_07892.disjoint_unsafe_of_sos_validity` proves disjointness under the `+`
  sign, and
  `Papers.arxiv_2606_07892.validity_sos_sign_erratum_counterexample` gives a `n_x = 2`, `N_h = 1`,
  `K = 1`
  counterexample to the literal `-` constraint.
* In `Sum_Of_Squares_Verification_Framework.tex`, line 160, the sampling remark writes
  $h_p(\mathbf{x}_i) - c \ge 0$ at samples $\mathbf{x}_i \in \mathcal{X}_u$ with $c > 0$,
  reversing the sign and omitting a covering/Lipschitz margin; see
  `Papers.arxiv_2606_07892.disjoint_unsafe_of_sample_covering`.
-/

@[expose] public section

open Matrix Set
open scoped BigOperators NNReal

namespace Papers.arxiv_2606_07892

/-! ## 1. Polynomial Dynamics, Lie Derivatives, Tightened Control Set, and Farkas Helpers -/

section PolynomialDynamics

/-- Polynomial drift Lie derivative
$L_{\mathbf{f}} h(\mathbf{x}) = \sum_i \frac{\partial h}{\partial x_i}(\mathbf{x}) f_i(\mathbf{x})$
in `MvPolynomial (Fin n_x) ℝ`. -/
noncomputable def polyLieDerivDrift {n_x : ℕ} (fPoly : Fin n_x → MvPolynomial (Fin n_x) ℝ)
    (h : MvPolynomial (Fin n_x) ℝ) : MvPolynomial (Fin n_x) ℝ :=
  ∑ i : Fin n_x, MvPolynomial.pderiv i h * fPoly i
theorem polyLieDerivDrift_def {n_x : ℕ} (fPoly : Fin n_x → MvPolynomial (Fin n_x) ℝ)
    (h : MvPolynomial (Fin n_x) ℝ) :
    polyLieDerivDrift fPoly h = ∑ i : Fin n_x, MvPolynomial.pderiv i h * fPoly i := rfl

/-- `j`-th entry of the polynomial control Lie derivative vector
$L_{\mathbf{G}} h(\mathbf{x}) \in (\mathbb{R}[\mathbf{x}])^{n_u}$. -/
noncomputable def polyLieDerivControl {n_x n_u : ℕ}
    (GPoly : Matrix (Fin n_x) (Fin n_u) (MvPolynomial (Fin n_x) ℝ))
    (h : MvPolynomial (Fin n_x) ℝ) (j : Fin n_u) : MvPolynomial (Fin n_x) ℝ :=
  ∑ i : Fin n_x, MvPolynomial.pderiv i h * GPoly i j
theorem polyLieDerivControl_def {n_x n_u : ℕ}
    (GPoly : Matrix (Fin n_x) (Fin n_u) (MvPolynomial (Fin n_x) ℝ))
    (h : MvPolynomial (Fin n_x) ℝ) (j : Fin n_u) :
    polyLieDerivControl GPoly h j = ∑ i : Fin n_x, MvPolynomial.pderiv i h * GPoly i j := rfl

/-- Evaluating a multivariate polynomial on `σ → ℝ` (`[Fintype σ]`) is `C^n` smooth for every
order `n : WithTop ℕ∞`. -/
theorem contDiff_eval_mvPolynomial {σ : Type*} [Fintype σ] (h : MvPolynomial σ ℝ)
    {n : WithTop ℕ∞} : ContDiff ℝ n (fun y : σ → ℝ ↦ MvPolynomial.eval y h) :=
  (AnalyticOnNhd.eval_mvPolynomial h).contDiff

/-- Polynomial drift Lie derivative agrees pointwise with the analytic `lieDerivDrift`. -/
theorem eval_polyLieDerivDrift {n_x : ℕ} (fPoly : Fin n_x → MvPolynomial (Fin n_x) ℝ)
    (h : MvPolynomial (Fin n_x) ℝ) (x : Fin n_x → ℝ) :
    MvPolynomial.eval x (polyLieDerivDrift fPoly h) =
      lieDerivDrift (fun y i ↦ MvPolynomial.eval y (fPoly i))
        (fun y ↦ MvPolynomial.eval y h) x := by
  rw [lieDerivDrift_apply, (MvPolynomial.hasFDerivAt_eval h x).fderiv, polyLieDerivDrift_def]
  simp only [FunLike.coe_sum, FunLike.coe_smul, ContinuousLinearMap.proj_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]

/-- Polynomial control Lie derivative agrees pointwise with the analytic `lieDerivControl`. -/
theorem eval_polyLieDerivControl {n_x n_u : ℕ}
    (GPoly : Matrix (Fin n_x) (Fin n_u) (MvPolynomial (Fin n_x) ℝ))
    (h : MvPolynomial (Fin n_x) ℝ) (x : Fin n_x → ℝ) (j : Fin n_u) :
    MvPolynomial.eval x (polyLieDerivControl GPoly h j) =
      lieDerivControl (fun y ↦ GPoly.map (MvPolynomial.eval y))
        (fun y ↦ MvPolynomial.eval y h) x j := by
  rw [lieDerivControl_apply, (MvPolynomial.hasFDerivAt_eval h x).fderiv, polyLieDerivControl_def]
  simp only [FunLike.coe_sum, FunLike.coe_smul, ContinuousLinearMap.proj_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.map_apply, map_sum, map_mul]

/-- Tightened polyhedral control set
$\bar{\mathcal{U}} = \{u \in \mathbb{R}^{n_u} \mid A u \le c - \varepsilon_u\}$. -/
def tightControlSet {m n_u : ℕ} (A : Matrix (Fin m) (Fin n_u) ℝ) (c : Fin m → ℝ) (ε_u : ℝ) :
    Set (Fin n_u → ℝ) := {u | A *ᵥ u ≤ fun i ↦ c i - ε_u}
theorem tightControlSet_def {m n_u : ℕ} (A : Matrix (Fin m) (Fin n_u) ℝ) (c : Fin m → ℝ)
    (ε_u : ℝ) : tightControlSet A c ε_u = {u | A *ᵥ u ≤ fun i ↦ c i - ε_u} := rfl
@[simp, grind =]
theorem mem_tightControlSet_iff {m n_u : ℕ} {A : Matrix (Fin m) (Fin n_u) ℝ} {c : Fin m → ℝ}
    {ε_u : ℝ} {u : Fin n_u → ℝ} :
    u ∈ tightControlSet A c ε_u ↔ A *ᵥ u ≤ fun i ↦ c i - ε_u := Iff.rfl

/-- For `0 < ε_u`, `tightControlSet A c ε_u ⊆ interior (polyhedralControlSet A c)`. -/
theorem tightControlSet_subset_interior {m n_u : ℕ} {A : Matrix (Fin m) (Fin n_u) ℝ}
    {c : Fin m → ℝ} {ε_u : ℝ} (hε : 0 < ε_u) :
    tightControlSet A c ε_u ⊆ interior (polyhedralControlSet A c) := fun u hu ↦
  strict_mem_interior_polyhedralControlSet fun i ↦ by
    have hi : (A *ᵥ u) i ≤ c i - ε_u := (mem_tightControlSet_iff.mp hu) i; linarith

/-- For `0 ≤ ε_u`, `tightControlSet A c ε_u ⊆ polyhedralControlSet A c`. -/
theorem tightControlSet_subset_polyhedralControlSet {m n_u : ℕ} {A : Matrix (Fin m) (Fin n_u) ℝ}
    {c : Fin m → ℝ} {ε_u : ℝ} (hε : 0 ≤ ε_u) :
    tightControlSet A c ε_u ⊆ polyhedralControlSet A c := fun u hu i ↦ by
  have hi : (A *ᵥ u) i ≤ c i - ε_u := (mem_tightControlSet_iff.mp hu) i; linarith

/-- Polynomial verification matrix
$\Lambda_p(x) = \begin{bmatrix} -L_{\mathbf{G}} h_p(x) \\ A \end{bmatrix}$ indexed by
`Option (Fin m) × Fin n_u`. -/
noncomputable def verifLambdaPoly {m n_x n_u : ℕ}
    (GPoly : Matrix (Fin n_x) (Fin n_u) (MvPolynomial (Fin n_x) ℝ))
    (A : Matrix (Fin m) (Fin n_u) ℝ) (h : MvPolynomial (Fin n_x) ℝ) :
    Matrix (Option (Fin m)) (Fin n_u) (MvPolynomial (Fin n_x) ℝ) :=
  Matrix.of fun k j ↦
    match k with
    | none => -polyLieDerivControl GPoly h j
    | some i => MvPolynomial.C (A i j)
theorem verifLambdaPoly_def {m n_x n_u : ℕ}
    (GPoly : Matrix (Fin n_x) (Fin n_u) (MvPolynomial (Fin n_x) ℝ))
    (A : Matrix (Fin m) (Fin n_u) ℝ) (h : MvPolynomial (Fin n_x) ℝ) :
    verifLambdaPoly GPoly A h = Matrix.of fun k j ↦
      match k with
      | none => -polyLieDerivControl GPoly h j
      | some i => MvPolynomial.C (A i j) := rfl

/-- Polynomial verification vector
$\xi_p(x) = \begin{bmatrix} L_{\mathbf{f}} h_p(x) + \kappa h_p(x) - \varepsilon_{\mathrm{cbf}} \\
c - \varepsilon_u \end{bmatrix}$ indexed by `Option (Fin m)`. -/
noncomputable def verifXiPoly {m n_x : ℕ} (fPoly : Fin n_x → MvPolynomial (Fin n_x) ℝ)
    (c : Fin m → ℝ) (h : MvPolynomial (Fin n_x) ℝ) (κ ε_cbf ε_u : ℝ) :
    Option (Fin m) → MvPolynomial (Fin n_x) ℝ
  | none => polyLieDerivDrift fPoly h + MvPolynomial.C κ * h - MvPolynomial.C ε_cbf
  | some i => MvPolynomial.C (c i - ε_u)
theorem verifXiPoly_def {m n_x : ℕ} (fPoly : Fin n_x → MvPolynomial (Fin n_x) ℝ)
    (c : Fin m → ℝ) (h : MvPolynomial (Fin n_x) ℝ) (κ ε_cbf ε_u : ℝ) :
    verifXiPoly fPoly c h κ ε_cbf ε_u = fun k ↦
      match k with
      | none => polyLieDerivDrift fPoly h + MvPolynomial.C κ * h - MvPolynomial.C ε_cbf
      | some i => MvPolynomial.C (c i - ε_u) := rfl

/-- Real-evaluated verification matrix $\Lambda_p(x)$ at state `x : Fin n_x → ℝ`. -/
noncomputable def verifLambdaAt {m n_x n_u : ℕ}
    (GPoly : Matrix (Fin n_x) (Fin n_u) (MvPolynomial (Fin n_x) ℝ))
    (A : Matrix (Fin m) (Fin n_u) ℝ) (h : MvPolynomial (Fin n_x) ℝ) (x : Fin n_x → ℝ) :
    Matrix (Option (Fin m)) (Fin n_u) ℝ :=
  (verifLambdaPoly GPoly A h).map (MvPolynomial.eval x)
theorem verifLambdaAt_def {m n_x n_u : ℕ}
    (GPoly : Matrix (Fin n_x) (Fin n_u) (MvPolynomial (Fin n_x) ℝ))
    (A : Matrix (Fin m) (Fin n_u) ℝ) (h : MvPolynomial (Fin n_x) ℝ) (x : Fin n_x → ℝ) :
    verifLambdaAt GPoly A h x = (verifLambdaPoly GPoly A h).map (MvPolynomial.eval x) := rfl

/-- Real-evaluated verification vector $\xi_p(x)$ at state `x : Fin n_x → ℝ`. -/
noncomputable def verifXiAt {m n_x : ℕ} (fPoly : Fin n_x → MvPolynomial (Fin n_x) ℝ)
    (c : Fin m → ℝ) (h : MvPolynomial (Fin n_x) ℝ) (κ ε_cbf ε_u : ℝ) (x : Fin n_x → ℝ) :
    Option (Fin m) → ℝ :=
  fun k ↦ MvPolynomial.eval x (verifXiPoly fPoly c h κ ε_cbf ε_u k)
theorem verifXiAt_def {m n_x : ℕ} (fPoly : Fin n_x → MvPolynomial (Fin n_x) ℝ)
    (c : Fin m → ℝ) (h : MvPolynomial (Fin n_x) ℝ) (κ ε_cbf ε_u : ℝ) (x : Fin n_x → ℝ) :
    verifXiAt fPoly c h κ ε_cbf ε_u x =
      fun k ↦ MvPolynomial.eval x (verifXiPoly fPoly c h κ ε_cbf ε_u k) := rfl

section VerifLambdaAPI
variable {m n_x n_u : ℕ} {GPoly : Matrix (Fin n_x) (Fin n_u) (MvPolynomial (Fin n_x) ℝ)}
  {A : Matrix (Fin m) (Fin n_u) ℝ} {h : MvPolynomial (Fin n_x) ℝ}
@[simp, grind =] theorem verifLambdaPoly_none (j : Fin n_u) :
    verifLambdaPoly GPoly A h none j = -polyLieDerivControl GPoly h j := rfl
@[simp, grind =] theorem verifLambdaPoly_some (i : Fin m) (j : Fin n_u) :
    verifLambdaPoly GPoly A h (some i) j = MvPolynomial.C (A i j) := rfl
@[simp, grind =] theorem verifLambdaAt_apply (x : Fin n_x → ℝ) (k : Option (Fin m)) (j : Fin n_u) :
    verifLambdaAt GPoly A h x k j = MvPolynomial.eval x (verifLambdaPoly GPoly A h k j) := rfl

theorem verifLambdaAt_none (x : Fin n_x → ℝ) (j : Fin n_u) :
    verifLambdaAt GPoly A h x none j =
      -lieDerivControl (fun y ↦ GPoly.map (MvPolynomial.eval y))
        (fun y ↦ MvPolynomial.eval y h) x j := by simp [eval_polyLieDerivControl]

theorem verifLambdaAt_some (x : Fin n_x → ℝ) (i : Fin m) (j : Fin n_u) :
    verifLambdaAt GPoly A h x (some i) j = A i j := by simp

theorem mulVec_verifLambdaAt_none (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) :
    (verifLambdaAt GPoly A h x *ᵥ u) none =
      -(lieDerivControl (fun y ↦ GPoly.map (MvPolynomial.eval y))
        (fun y ↦ MvPolynomial.eval y h) x ⬝ᵥ u) := by
  rw [Matrix.mulVec, dotProduct]; simp_rw [verifLambdaAt_none]
  simp [dotProduct, neg_mul, Finset.sum_neg_distrib]

theorem mulVec_verifLambdaAt_some (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) (i : Fin m) :
    (verifLambdaAt GPoly A h x *ᵥ u) (some i) = (A *ᵥ u) i := by simp [Matrix.mulVec, dotProduct]

end VerifLambdaAPI

section VerifXiAPI
variable {m n_x : ℕ} {fPoly : Fin n_x → MvPolynomial (Fin n_x) ℝ}
  {c : Fin m → ℝ} {h : MvPolynomial (Fin n_x) ℝ} {κ ε_cbf ε_u : ℝ}
@[simp, grind =] theorem verifXiPoly_none :
    verifXiPoly fPoly c h κ ε_cbf ε_u none =
      polyLieDerivDrift fPoly h + MvPolynomial.C κ * h - MvPolynomial.C ε_cbf := rfl
@[simp, grind =] theorem verifXiPoly_some (i : Fin m) :
    verifXiPoly fPoly c h κ ε_cbf ε_u (some i) = MvPolynomial.C (c i - ε_u) := rfl
@[simp, grind =] theorem verifXiAt_apply (x : Fin n_x → ℝ) (k : Option (Fin m)) :
    verifXiAt fPoly c h κ ε_cbf ε_u x k =
      MvPolynomial.eval x (verifXiPoly fPoly c h κ ε_cbf ε_u k) := rfl

theorem verifXiAt_none (x : Fin n_x → ℝ) :
    verifXiAt fPoly c h κ ε_cbf ε_u x none =
      lieDerivDrift (fun y i ↦ MvPolynomial.eval y (fPoly i))
        (fun y ↦ MvPolynomial.eval y h) x + κ * MvPolynomial.eval x h - ε_cbf := by
  simp [eval_polyLieDerivDrift]

theorem verifXiAt_some (x : Fin n_x → ℝ) (i : Fin m) :
    verifXiAt fPoly c h κ ε_cbf ε_u x (some i) = c i - ε_u := by simp

end VerifXiAPI

section VerifBridge
variable {m n_x n_u : ℕ} {fPoly : Fin n_x → MvPolynomial (Fin n_x) ℝ}
  {GPoly : Matrix (Fin n_x) (Fin n_u) (MvPolynomial (Fin n_x) ℝ)}
  {A : Matrix (Fin m) (Fin n_u) ℝ} {c : Fin m → ℝ}
  {h : MvPolynomial (Fin n_x) ℝ} {κ ε_cbf ε_u : ℝ} {x : Fin n_x → ℝ} {u : Fin n_u → ℝ}

/-- Equivalence between `verifLambdaAt ... x *ᵥ u ≤ verifXiAt ... x` and simultaneous tightened
control admissibility `u ∈ tightControlSet A c ε_u` together with the margin-`ε_cbf` CBF
inequality. -/
theorem verif_le_iff_strict_safety :
    verifLambdaAt GPoly A h x *ᵥ u ≤ verifXiAt fPoly c h κ ε_cbf ε_u x ↔
      u ∈ tightControlSet A c ε_u ∧
        ε_cbf ≤ lieDerivDrift (fun y i ↦ MvPolynomial.eval y (fPoly i))
            (fun y ↦ MvPolynomial.eval y h) x +
          lieDerivControl (fun y ↦ GPoly.map (MvPolynomial.eval y))
            (fun y ↦ MvPolynomial.eval y h) x ⬝ᵥ u +
          κ * MvPolynomial.eval x h := by
  rw [Pi.le_def, Option.forall, mulVec_verifLambdaAt_none, verifXiAt_none,
    mem_tightControlSet_iff, Pi.le_def]
  simp only [mulVec_verifLambdaAt_some, verifXiAt_some]
  exact ⟨fun ⟨hcbf, hA⟩ ↦ ⟨hA, by linarith⟩, fun ⟨hA, hcbf⟩ ↦ ⟨by linarith, hA⟩⟩

/-- Any input satisfying `verifLambdaAt ... x *ᵥ u ≤ verifXiAt ... x` with `0 < ε_u` lies in
`interior (polyhedralControlSet A c)` and satisfies the `ε_cbf`-strict CBF safety margin. -/
theorem mem_interior_and_strict_cbf_of_verif_le (hε_u : 0 < ε_u)
    (hle : verifLambdaAt GPoly A h x *ᵥ u ≤ verifXiAt fPoly c h κ ε_cbf ε_u x) :
    u ∈ interior (polyhedralControlSet A c) ∧
      ε_cbf ≤ lieDerivDrift (fun y i ↦ MvPolynomial.eval y (fPoly i))
          (fun y ↦ MvPolynomial.eval y h) x +
        lieDerivControl (fun y ↦ GPoly.map (MvPolynomial.eval y))
          (fun y ↦ MvPolynomial.eval y h) x ⬝ᵥ u +
        κ * MvPolynomial.eval x h := by
  obtain ⟨hu, hcbf⟩ := verif_le_iff_strict_safety.mp hle
  exact ⟨tightControlSet_subset_interior hε_u hu, hcbf⟩

/-- Any input satisfying `verifLambdaAt ... x *ᵥ u ≤ verifXiAt ... x` with `0 < ε_u` and
`0 < ε_cbf` satisfies `IsCBFQPFeasible` and Slater's strict feasibility condition at `x`. -/
theorem isCBFQPFeasible_and_slater_of_verif_le (hε_u : 0 < ε_u) (hε_cbf : 0 < ε_cbf)
    (hle : verifLambdaAt GPoly A h x *ᵥ u ≤ verifXiAt fPoly c h κ ε_cbf ε_u x) :
    IsCBFQPFeasible (fun y i ↦ MvPolynomial.eval y (fPoly i))
        (fun y ↦ GPoly.map (MvPolynomial.eval y)) A c
        (fun y ↦ MvPolynomial.eval y h) κ x u ∧
      (∀ i, (A *ᵥ u) i < c i) ∧
      -κ * MvPolynomial.eval x h <
        lieDerivDrift (fun y i ↦ MvPolynomial.eval y (fPoly i))
          (fun y ↦ MvPolynomial.eval y h) x +
        lieDerivControl (fun y ↦ GPoly.map (MvPolynomial.eval y))
          (fun y ↦ MvPolynomial.eval y h) x ⬝ᵥ u := by
  obtain ⟨hu, hcbf⟩ := verif_le_iff_strict_safety.mp hle
  exact ⟨isCBFQPFeasible_iff.mpr
      ⟨tightControlSet_subset_polyhedralControlSet hε_u.le hu, by linarith⟩,
    fun i ↦ by linarith [hu i], by linarith⟩

end VerifBridge

/-- General finite-index empty-set Farkas duality: `Λ *ᵥ u ≤ ξ` is feasible if and only if
`{z : ι → ℝ | 0 ≤ z ∧ Λᵀ *ᵥ z = 0 ∧ ξ ⬝ᵥ z = -1} = ∅`. -/
theorem farkas_le_iff_empty_fintype {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Λ : Matrix ι κ ℝ) (ξ : ι → ℝ) :
    (∃ u : κ → ℝ, Λ *ᵥ u ≤ ξ) ↔
      {z : ι → ℝ | 0 ≤ z ∧ Λᵀ *ᵥ z = 0 ∧ ξ ⬝ᵥ z = -1} = ∅ := by
  rw [Λ.exists_mulVec_le_iff_not_exists_dual ξ, eq_empty_iff_forall_notMem]
  refine ⟨fun hno z ⟨hz0, hΛz, hξz⟩ ↦ hno ⟨z, hz0, hΛz, by rw [dotProduct_comm, hξz]; norm_num⟩,
    fun hno ⟨w, hw0, hΛw, hwξ⟩ ↦ ?_⟩
  let t : ℝ := -(w ⬝ᵥ ξ); have ht_pos : 0 < t := neg_pos.mpr hwξ
  refine hno (t⁻¹ • w) ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr ht_pos.le) (hw0 i),
    by rw [Matrix.mulVec_smul, hΛw, smul_zero], ?_⟩
  rw [dotProduct_smul, smul_eq_mul, dotProduct_comm, show w ⬝ᵥ ξ = -t by simp [t],
    mul_neg, inv_mul_cancel₀ ht_pos.ne']

/-- General finite-index squared-variable Farkas duality: `Λ *ᵥ u ≤ ξ` is feasible if and only if
`{y : ι → ℝ | Λᵀ *ᵥ (fun i ↦ (y i) ^ 2) = 0 ∧ ξ ⬝ᵥ (fun i ↦ (y i) ^ 2) = -1} = ∅`. -/
theorem farkas_le_iff_sq_empty_fintype {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Λ : Matrix ι κ ℝ) (ξ : ι → ℝ) :
    (∃ u : κ → ℝ, Λ *ᵥ u ≤ ξ) ↔
      {y : ι → ℝ | Λᵀ *ᵥ (fun i ↦ (y i) ^ 2) = 0 ∧
        ξ ⬝ᵥ (fun i ↦ (y i) ^ 2) = -1} = ∅ := by
  rw [farkas_le_iff_empty_fintype Λ ξ, eq_empty_iff_forall_notMem, eq_empty_iff_forall_notMem]
  refine ⟨fun hno y ⟨hΛy, hξy⟩ ↦ hno (fun i ↦ (y i) ^ 2) ⟨fun i ↦ sq_nonneg (y i), hΛy, hξy⟩,
    fun hno z ⟨hz0, hΛz, hξz⟩ ↦ ?_⟩
  have hsq : (fun i ↦ (Real.sqrt (z i)) ^ 2) = z := funext fun i ↦ Real.sq_sqrt (hz0 i)
  refine hno (fun i ↦ Real.sqrt (z i)) ?_
  change Λᵀ *ᵥ (fun i ↦ (Real.sqrt (z i)) ^ 2) = 0 ∧
    ξ ⬝ᵥ (fun i ↦ (Real.sqrt (z i)) ^ 2) = -1
  rw [hsq]; exact ⟨hΛz, hξz⟩

/-- Lift a multivariate polynomial in variables `α` to `α ⊕ β` via `Sum.inl`. -/
noncomputable def liftLeftPoly {α β : Type*} (p : MvPolynomial α ℝ) : MvPolynomial (α ⊕ β) ℝ :=
  MvPolynomial.rename Sum.inl p
theorem liftLeftPoly_def {α β : Type*} (p : MvPolynomial α ℝ) :
    liftLeftPoly (β := β) p = MvPolynomial.rename Sum.inl p := rfl
@[simp, grind =]
theorem eval_liftLeftPoly {α β : Type*} (z : α ⊕ β → ℝ) (p : MvPolynomial α ℝ) :
    MvPolynomial.eval z (liftLeftPoly p) = MvPolynomial.eval (fun i ↦ z (Sum.inl i)) p := by
  rw [liftLeftPoly_def, MvPolynomial.eval_rename]; rfl

end PolynomialDynamics

/-! ## 2. SOS Verification Framework for Switching Strategy I -/

section StrategyI

/-- Union zero-superlevel safe set $\mathcal{X}_c = \bigcup_{p=1}^{N_h} \{x \mid h_p(x) \ge 0\}$.
-/
def polyUnionSafeSet {n_x N_h : ℕ} (hPoly : Fin N_h → MvPolynomial (Fin n_x) ℝ) :
    Set (Fin n_x → ℝ) := {x | ∃ p : Fin N_h, 0 ≤ MvPolynomial.eval x (hPoly p)}
theorem polyUnionSafeSet_def {n_x N_h : ℕ} (hPoly : Fin N_h → MvPolynomial (Fin n_x) ℝ) :
    polyUnionSafeSet hPoly = {x | ∃ p : Fin N_h, 0 ≤ MvPolynomial.eval x (hPoly p)} := rfl

/-- Exact partition cell
$\mathcal{X}_{\mathcal{N}} = \{x \mid (\forall p \in \mathcal{N},\, h_p(x) \ge 0) \land
(\forall p' \notin \mathcal{N},\, h_{p'}(x) < 0)\}$. -/
def partitionCell {n_x N_h : ℕ} (hPoly : Fin N_h → MvPolynomial (Fin n_x) ℝ)
    (N : Finset (Fin N_h)) : Set (Fin n_x → ℝ) :=
  {x | (∀ p ∈ N, 0 ≤ MvPolynomial.eval x (hPoly p)) ∧
    (∀ p' ∉ N, MvPolynomial.eval x (hPoly p') < 0)}
theorem partitionCell_def {n_x N_h : ℕ} (hPoly : Fin N_h → MvPolynomial (Fin n_x) ℝ)
    (N : Finset (Fin N_h)) :
    partitionCell hPoly N = {x | (∀ p ∈ N, 0 ≤ MvPolynomial.eval x (hPoly p)) ∧
      (∀ p' ∉ N, MvPolynomial.eval x (hPoly p') < 0)} := rfl

/-- Closed relaxation
$\mathcal{X}'_{\mathcal{N}} = \{x \mid (\forall p \in \mathcal{N},\, h_p(x) \ge 0) \land
(\forall p' \notin \mathcal{N},\, h_{p'}(x) \le 0)\}$. -/
def closedPartitionCell {n_x N_h : ℕ} (hPoly : Fin N_h → MvPolynomial (Fin n_x) ℝ)
    (N : Finset (Fin N_h)) : Set (Fin n_x → ℝ) :=
  {x | (∀ p ∈ N, 0 ≤ MvPolynomial.eval x (hPoly p)) ∧
    (∀ p' ∉ N, MvPolynomial.eval x (hPoly p') ≤ 0)}
theorem closedPartitionCell_def {n_x N_h : ℕ} (hPoly : Fin N_h → MvPolynomial (Fin n_x) ℝ)
    (N : Finset (Fin N_h)) :
    closedPartitionCell hPoly N = {x | (∀ p ∈ N, 0 ≤ MvPolynomial.eval x (hPoly p)) ∧
      (∀ p' ∉ N, MvPolynomial.eval x (hPoly p') ≤ 0)} := rfl

section PartitionAPI
variable {n_x N_h : ℕ} {hPoly : Fin N_h → MvPolynomial (Fin n_x) ℝ}
@[simp, grind =] theorem mem_polyUnionSafeSet_iff {x : Fin n_x → ℝ} :
    x ∈ polyUnionSafeSet hPoly ↔ ∃ p : Fin N_h, 0 ≤ MvPolynomial.eval x (hPoly p) := Iff.rfl
@[simp, grind =] theorem mem_partitionCell_iff {N : Finset (Fin N_h)} {x : Fin n_x → ℝ} :
    x ∈ partitionCell hPoly N ↔ (∀ p ∈ N, 0 ≤ MvPolynomial.eval x (hPoly p)) ∧
      (∀ p' ∉ N, MvPolynomial.eval x (hPoly p') < 0) := Iff.rfl
@[simp, grind =] theorem mem_closedPartitionCell_iff {N : Finset (Fin N_h)} {x : Fin n_x → ℝ} :
    x ∈ closedPartitionCell hPoly N ↔ (∀ p ∈ N, 0 ≤ MvPolynomial.eval x (hPoly p)) ∧
      (∀ p' ∉ N, MvPolynomial.eval x (hPoly p') ≤ 0) := Iff.rfl

/-- `Papers.arxiv_2606_07892.polyUnionSafeSet` coincides with the indexed union of
`cbfSuperlevelSet`. -/
theorem polyUnionSafeSet_eq_iUnion_cbfSuperlevelSet :
    polyUnionSafeSet hPoly =
      ⋃ p : Fin N_h, cbfSuperlevelSet (fun x ↦ MvPolynomial.eval x (hPoly p)) :=
  by ext x; simp [mem_cbfSuperlevelSet_iff]

/-- Every exact partition cell `partitionCell hPoly N` is contained in
`closedPartitionCell hPoly N`. -/
theorem partitionCell_subset_closedPartitionCell (N : Finset (Fin N_h)) :
    partitionCell hPoly N ⊆ closedPartitionCell hPoly N := fun _ hx ↦
  ⟨hx.1, fun p' hp' ↦ (hx.2 p' hp').le⟩

/-- For every nonempty index subset `N`, `partitionCell hPoly N ⊆ polyUnionSafeSet hPoly`. -/
theorem partitionCell_subset_polyUnionSafeSet {N : Finset (Fin N_h)} (hN : N.Nonempty) :
    partitionCell hPoly N ⊆ polyUnionSafeSet hPoly := fun _ hx ↦
  let ⟨p, hp⟩ := hN; ⟨p, hx.1 p hp⟩

/-- The exact partition cells indexed by nonempty subsets `N : Finset (Fin N_h)` cover
`polyUnionSafeSet hPoly`. -/
theorem iUnion_partitionCell_eq_polyUnionSafeSet :
    (⋃ (N : Finset (Fin N_h)) (_ : N.Nonempty), partitionCell hPoly N) =
      polyUnionSafeSet hPoly := by
  classical
  ext x; simp only [mem_iUnion, exists_prop, mem_polyUnionSafeSet_iff]
  refine ⟨fun ⟨N, ⟨p, hp⟩, hx⟩ ↦ ⟨p, (mem_partitionCell_iff.mp hx).1 p hp⟩, fun ⟨p₀, hp₀⟩ ↦ ?_⟩
  refine ⟨Finset.univ.filter (fun p : Fin N_h ↦ 0 ≤ MvPolynomial.eval x (hPoly p)),
    ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀⟩⟩, ?_⟩
  rw [mem_partitionCell_iff]
  refine ⟨fun p hp ↦ (Finset.mem_filter.mp hp).2, fun p' hp' ↦ ?_⟩
  rw [Finset.mem_filter] at hp'; push Not at hp'; exact hp' (Finset.mem_univ p')

/-- Distinct partition cells `partitionCell hPoly N₁` and `partitionCell hPoly N₂` are disjoint. -/
theorem pairwiseDisjoint_partitionCell :
    Set.PairwiseDisjoint (Set.univ : Set (Finset (Fin N_h))) (partitionCell hPoly) := by
  intro N₁ _ N₂ _ hne; refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
  ext p; exact ⟨fun hp ↦ by_contra fun hp₂ ↦
      by linarith [(mem_partitionCell_iff.mp hx₁).1 p hp, (mem_partitionCell_iff.mp hx₂).2 p hp₂],
    fun hp ↦ by_contra fun hp₁ ↦
      by linarith [(mem_partitionCell_iff.mp hx₂).1 p hp, (mem_partitionCell_iff.mp hx₁).2 p hp₁]⟩

end PartitionAPI

/-- Algebraic equivalence turning strict negativity `a < 0` into `∃ c, c ^ 2 * a + 1 = 0`. -/
theorem lt_zero_iff_exists_sq_mul_add_one_eq_zero (a : ℝ) :
    a < 0 ↔ ∃ c : ℝ, c ^ 2 * a + 1 = 0 := by
  refine ⟨fun ha ↦ ⟨Real.sqrt (-1 / a), ?_⟩, fun ⟨c, hc⟩ ↦ by nlinarith [sq_nonneg c]⟩
  rw [Real.sq_sqrt (div_nonneg_of_nonpos (by norm_num) ha.le)]
  have ha_ne : a ≠ 0 := ha.ne; field_simp; ring

/-- Certificate polynomial for certifying `partitionCell hPoly N = ∅` via SOS. -/
noncomputable def emptyCellSOSPoly {n_x N_h : ℕ}
    (hPoly : Fin N_h → MvPolynomial (Fin n_x) ℝ) (N : Finset (Fin N_h))
    (s : {p : Fin N_h // p ∈ N} → MvPolynomial (Fin n_x ⊕ {p' : Fin N_h // p' ∉ N}) ℝ)
    (q : {p' : Fin N_h // p' ∉ N} → MvPolynomial (Fin n_x ⊕ {p' : Fin N_h // p' ∉ N}) ℝ) :
    MvPolynomial (Fin n_x ⊕ {p' : Fin N_h // p' ∉ N}) ℝ :=
  -1 - ∑ p : {p : Fin N_h // p ∈ N}, s p * liftLeftPoly (hPoly p.1) -
    ∑ p' : {p' : Fin N_h // p' ∉ N},
      q p' * (MvPolynomial.X (Sum.inr p') ^ 2 * liftLeftPoly (hPoly p'.1) + 1)
theorem emptyCellSOSPoly_def {n_x N_h : ℕ}
    (hPoly : Fin N_h → MvPolynomial (Fin n_x) ℝ) (N : Finset (Fin N_h))
    (s : {p : Fin N_h // p ∈ N} → MvPolynomial (Fin n_x ⊕ {p' : Fin N_h // p' ∉ N}) ℝ)
    (q : {p' : Fin N_h // p' ∉ N} → MvPolynomial (Fin n_x ⊕ {p' : Fin N_h // p' ∉ N}) ℝ) :
    emptyCellSOSPoly hPoly N s q =
      -1 - ∑ p : {p : Fin N_h // p ∈ N}, s p * liftLeftPoly (hPoly p.1) -
        ∑ p' : {p' : Fin N_h // p' ∉ N},
          q p' * (MvPolynomial.X (Sum.inr p') ^ 2 * liftLeftPoly (hPoly p'.1) + 1) := rfl

/-- Feasibility predicate for the cell-emptiness SOS program on `partitionCell hPoly N`. -/
def IsEmptyCellSOSFeasible {n_x N_h : ℕ} (hPoly : Fin N_h → MvPolynomial (Fin n_x) ℝ)
    (N : Finset (Fin N_h)) : Prop :=
  ∃ s q, (∀ p, IsSumSq (s p)) ∧ IsSumSq (emptyCellSOSPoly hPoly N s q)
theorem isEmptyCellSOSFeasible_def {n_x N_h : ℕ}
    (hPoly : Fin N_h → MvPolynomial (Fin n_x) ℝ) (N : Finset (Fin N_h)) :
    IsEmptyCellSOSFeasible hPoly N =
      (∃ s q, (∀ p, IsSumSq (s p)) ∧ IsSumSq (emptyCellSOSPoly hPoly N s q)) := rfl
@[simp, grind =]
theorem isEmptyCellSOSFeasible_iff {n_x N_h : ℕ}
    {hPoly : Fin N_h → MvPolynomial (Fin n_x) ℝ} {N : Finset (Fin N_h)} :
    IsEmptyCellSOSFeasible hPoly N ↔
      ∃ s q, (∀ p, IsSumSq (s p)) ∧ IsSumSq (emptyCellSOSPoly hPoly N s q) := Iff.rfl

/-- **Cell-emptiness SOS certificate**: if `s_p` are sums of squares for `p ∈ N`, `q_{p'}` are
polynomials for `p' ∉ N`, and `emptyCellSOSPoly hPoly N s q` is a sum of squares, then
`partitionCell hPoly N = ∅`. -/
theorem partitionCell_eq_empty_of_sos {n_x N_h : ℕ}
    (hPoly : Fin N_h → MvPolynomial (Fin n_x) ℝ) (N : Finset (Fin N_h))
    (s : {p : Fin N_h // p ∈ N} → MvPolynomial (Fin n_x ⊕ {p' : Fin N_h // p' ∉ N}) ℝ)
    (q : {p' : Fin N_h // p' ∉ N} → MvPolynomial (Fin n_x ⊕ {p' : Fin N_h // p' ∉ N}) ℝ)
    (hs : ∀ p, IsSumSq (s p)) (hsos : IsSumSq (emptyCellSOSPoly hPoly N s q)) :
    partitionCell hPoly N = ∅ := by
  let φ : {p' : Fin N_h // p' ∉ N} → MvPolynomial (Fin n_x ⊕ {p' : Fin N_h // p' ∉ N}) ℝ :=
    fun p' ↦ MvPolynomial.X (Sum.inr p') ^ 2 * liftLeftPoly (hPoly p'.1) + 1
  let ψ : {p : Fin N_h // p ∈ N} → MvPolynomial (Fin n_x ⊕ {p' : Fin N_h // p' ∉ N}) ℝ :=
    fun p ↦ liftLeftPoly (hPoly p.1)
  have hcert : -1 - ∑ p', q p' * φ p' - ∑ p, s p * ψ p = emptyCellSOSPoly hPoly N s q := by
    rw [emptyCellSOSPoly_def]; ring
  have hempty := empty_of_sos_certificate_general hs (hcert ▸ hsos)
  rw [eq_empty_iff_forall_notMem]; intro x hx
  have hlt : ∀ p' : {p' : Fin N_h // p' ∉ N},
      ∃ c : ℝ, c ^ 2 * MvPolynomial.eval x (hPoly p'.1) + 1 = 0 := fun p' ↦
    (lt_zero_iff_exists_sq_mul_add_one_eq_zero _).mp ((mem_partitionCell_iff.mp hx).2 p'.1 p'.2)
  choose c hc using hlt
  let z : Fin n_x ⊕ {p' : Fin N_h // p' ∉ N} → ℝ := Sum.elim x c
  have hz : z ∈ {z : Fin n_x ⊕ {p' : Fin N_h // p' ∉ N} → ℝ |
      (∀ p', MvPolynomial.eval z (φ p') = 0) ∧ (∀ p, 0 ≤ MvPolynomial.eval z (ψ p))} := by
    refine ⟨fun p' ↦ ?_, fun p ↦ ?_⟩
    · simp only [φ, map_add, map_mul, map_pow, MvPolynomial.eval_X, z, eval_liftLeftPoly,
        Sum.elim_inl, Sum.elim_inr, map_one]; exact hc p'
    · simp only [ψ, z, eval_liftLeftPoly, Sum.elim_inl]
      exact (mem_partitionCell_iff.mp hx).1 p.1 p.2
  rw [hempty] at hz; exact hz

/-- **Verification Problem 1**: for every `x ∈ polyUnionSafeSet hPoly`, there exist `p : Fin N_h`
and `u : Fin n_u → ℝ` with `0 ≤ eval x (hPoly p)` and
`verifLambdaAt GPoly A (hPoly p) x *ᵥ u ≤ verifXiAt fPoly c (hPoly p) κ ε_cbf ε_u x`. -/
def VerifProblem1 {m n_x n_u N_h : ℕ} (fPoly : Fin n_x → MvPolynomial (Fin n_x) ℝ)
    (GPoly : Matrix (Fin n_x) (Fin n_u) (MvPolynomial (Fin n_x) ℝ))
    (A : Matrix (Fin m) (Fin n_u) ℝ) (c : Fin m → ℝ)
    (hPoly : Fin N_h → MvPolynomial (Fin n_x) ℝ) (κ ε_cbf ε_u : ℝ) : Prop :=
  ∀ x ∈ polyUnionSafeSet hPoly, ∃ (p : Fin N_h) (u : Fin n_u → ℝ),
    0 ≤ MvPolynomial.eval x (hPoly p) ∧
      verifLambdaAt GPoly A (hPoly p) x *ᵥ u ≤ verifXiAt fPoly c (hPoly p) κ ε_cbf ε_u x
theorem verifProblem1_def {m n_x n_u N_h : ℕ} (fPoly : Fin n_x → MvPolynomial (Fin n_x) ℝ)
    (GPoly : Matrix (Fin n_x) (Fin n_u) (MvPolynomial (Fin n_x) ℝ))
    (A : Matrix (Fin m) (Fin n_u) ℝ) (c : Fin m → ℝ)
    (hPoly : Fin N_h → MvPolynomial (Fin n_x) ℝ) (κ ε_cbf ε_u : ℝ) :
    VerifProblem1 fPoly GPoly A c hPoly κ ε_cbf ε_u =
      (∀ x ∈ polyUnionSafeSet hPoly, ∃ (p : Fin N_h) (u : Fin n_u → ℝ),
        0 ≤ MvPolynomial.eval x (hPoly p) ∧ verifLambdaAt GPoly A (hPoly p) x *ᵥ u ≤
          verifXiAt fPoly c (hPoly p) κ ε_cbf ε_u x) := rfl

/-- Cell-indexed verification statement `T2` on `partitionCell hPoly N`. -/
def StatementT2 {m n_x n_u N_h : ℕ} (fPoly : Fin n_x → MvPolynomial (Fin n_x) ℝ)
    (GPoly : Matrix (Fin n_x) (Fin n_u) (MvPolynomial (Fin n_x) ℝ))
    (A : Matrix (Fin m) (Fin n_u) ℝ) (c : Fin m → ℝ)
    (hPoly : Fin N_h → MvPolynomial (Fin n_x) ℝ) (κ ε_cbf ε_u : ℝ)
    (N : Finset (Fin N_h)) : Prop :=
  ∀ x ∈ partitionCell hPoly N, ∃ p ∈ N, ∃ u : Fin n_u → ℝ,
    verifLambdaAt GPoly A (hPoly p) x *ᵥ u ≤ verifXiAt fPoly c (hPoly p) κ ε_cbf ε_u x
theorem statementT2_def {m n_x n_u N_h : ℕ} (fPoly : Fin n_x → MvPolynomial (Fin n_x) ℝ)
    (GPoly : Matrix (Fin n_x) (Fin n_u) (MvPolynomial (Fin n_x) ℝ))
    (A : Matrix (Fin m) (Fin n_u) ℝ) (c : Fin m → ℝ)
    (hPoly : Fin N_h → MvPolynomial (Fin n_x) ℝ) (κ ε_cbf ε_u : ℝ) (N : Finset (Fin N_h)) :
    StatementT2 fPoly GPoly A c hPoly κ ε_cbf ε_u N =
      (∀ x ∈ partitionCell hPoly N, ∃ p ∈ N, ∃ u : Fin n_u → ℝ,
        verifLambdaAt GPoly A (hPoly p) x *ᵥ u ≤
          verifXiAt fPoly c (hPoly p) κ ε_cbf ε_u x) := rfl

/-- Global partition-cell verification statement `T1`: `StatementT2` holds for every nonempty
subset `N : Finset (Fin N_h)`. -/
def StatementT1 {m n_x n_u N_h : ℕ} (fPoly : Fin n_x → MvPolynomial (Fin n_x) ℝ)
    (GPoly : Matrix (Fin n_x) (Fin n_u) (MvPolynomial (Fin n_x) ℝ))
    (A : Matrix (Fin m) (Fin n_u) ℝ) (c : Fin m → ℝ)
    (hPoly : Fin N_h → MvPolynomial (Fin n_x) ℝ) (κ ε_cbf ε_u : ℝ) : Prop :=
  ∀ N : Finset (Fin N_h), N.Nonempty → StatementT2 fPoly GPoly A c hPoly κ ε_cbf ε_u N
theorem statementT1_def {m n_x n_u N_h : ℕ} (fPoly : Fin n_x → MvPolynomial (Fin n_x) ℝ)
    (GPoly : Matrix (Fin n_x) (Fin n_u) (MvPolynomial (Fin n_x) ℝ))
    (A : Matrix (Fin m) (Fin n_u) ℝ) (c : Fin m → ℝ)
    (hPoly : Fin N_h → MvPolynomial (Fin n_x) ℝ) (κ ε_cbf ε_u : ℝ) :
    StatementT1 fPoly GPoly A c hPoly κ ε_cbf ε_u =
      (∀ N : Finset (Fin N_h), N.Nonempty →
        StatementT2 fPoly GPoly A c hPoly κ ε_cbf ε_u N) := rfl

/-- Closed-cell verification statement `T3` on `closedPartitionCell hPoly N`. -/
def StatementT3 {m n_x n_u N_h : ℕ} (fPoly : Fin n_x → MvPolynomial (Fin n_x) ℝ)
    (GPoly : Matrix (Fin n_x) (Fin n_u) (MvPolynomial (Fin n_x) ℝ))
    (A : Matrix (Fin m) (Fin n_u) ℝ) (c : Fin m → ℝ)
    (hPoly : Fin N_h → MvPolynomial (Fin n_x) ℝ) (κ ε_cbf ε_u : ℝ)
    (N : Finset (Fin N_h)) : Prop :=
  ∀ x ∈ closedPartitionCell hPoly N, ∃ p ∈ N, ∃ u : Fin n_u → ℝ,
    verifLambdaAt GPoly A (hPoly p) x *ᵥ u ≤ verifXiAt fPoly c (hPoly p) κ ε_cbf ε_u x
theorem statementT3_def {m n_x n_u N_h : ℕ} (fPoly : Fin n_x → MvPolynomial (Fin n_x) ℝ)
    (GPoly : Matrix (Fin n_x) (Fin n_u) (MvPolynomial (Fin n_x) ℝ))
    (A : Matrix (Fin m) (Fin n_u) ℝ) (c : Fin m → ℝ)
    (hPoly : Fin N_h → MvPolynomial (Fin n_x) ℝ) (κ ε_cbf ε_u : ℝ) (N : Finset (Fin N_h)) :
    StatementT3 fPoly GPoly A c hPoly κ ε_cbf ε_u N =
      (∀ x ∈ closedPartitionCell hPoly N, ∃ p ∈ N, ∃ u : Fin n_u → ℝ,
        verifLambdaAt GPoly A (hPoly p) x *ᵥ u ≤
          verifXiAt fPoly c (hPoly p) κ ε_cbf ε_u x) := rfl

/-- Certificate polynomial for verifying `StatementT3` on `closedPartitionCell hPoly N`. -/
noncomputable def t3SOSPoly {m n_x n_u N_h : ℕ} (fPoly : Fin n_x → MvPolynomial (Fin n_x) ℝ)
    (GPoly : Matrix (Fin n_x) (Fin n_u) (MvPolynomial (Fin n_x) ℝ))
    (A : Matrix (Fin m) (Fin n_u) ℝ) (c : Fin m → ℝ)
    (hPoly : Fin N_h → MvPolynomial (Fin n_x) ℝ) (κ ε_cbf ε_u : ℝ) (N : Finset (Fin N_h))
    (sIn : {p : Fin N_h // p ∈ N} →
      MvPolynomial (Fin n_x ⊕ ({p : Fin N_h // p ∈ N} × Option (Fin m))) ℝ)
    (sOut : {p' : Fin N_h // p' ∉ N} →
      MvPolynomial (Fin n_x ⊕ ({p : Fin N_h // p ∈ N} × Option (Fin m))) ℝ)
    (q : {p : Fin N_h // p ∈ N} → Fin n_u →
      MvPolynomial (Fin n_x ⊕ ({p : Fin N_h // p ∈ N} × Option (Fin m))) ℝ)
    (rPoly : {p : Fin N_h // p ∈ N} →
      MvPolynomial (Fin n_x ⊕ ({p : Fin N_h // p ∈ N} × Option (Fin m))) ℝ) :
    MvPolynomial (Fin n_x ⊕ ({p : Fin N_h // p ∈ N} × Option (Fin m))) ℝ :=
  -1 - ∑ p : {p : Fin N_h // p ∈ N}, sIn p * liftLeftPoly (hPoly p.1) +
    ∑ p' : {p' : Fin N_h // p' ∉ N}, sOut p' * liftLeftPoly (hPoly p'.1) -
    ∑ p : {p : Fin N_h // p ∈ N},
      (∑ j : Fin n_u, q p j * (∑ k : Option (Fin m),
        liftLeftPoly (verifLambdaPoly GPoly A (hPoly p.1) k j) *
          MvPolynomial.X (Sum.inr (p, k)) ^ 2) +
      rPoly p * ((∑ k : Option (Fin m),
        liftLeftPoly (verifXiPoly fPoly c (hPoly p.1) κ ε_cbf ε_u k) *
          MvPolynomial.X (Sum.inr (p, k)) ^ 2) + 1))

/-- Feasibility predicate for the closed-cell SOS program verifying `StatementT3` on `N`. -/
def IsT3SOSFeasible {m n_x n_u N_h : ℕ} (fPoly : Fin n_x → MvPolynomial (Fin n_x) ℝ)
    (GPoly : Matrix (Fin n_x) (Fin n_u) (MvPolynomial (Fin n_x) ℝ))
    (A : Matrix (Fin m) (Fin n_u) ℝ) (c : Fin m → ℝ)
    (hPoly : Fin N_h → MvPolynomial (Fin n_x) ℝ) (κ ε_cbf ε_u : ℝ)
    (N : Finset (Fin N_h)) : Prop :=
  ∃ sIn sOut q rPoly, (∀ p, IsSumSq (sIn p)) ∧ (∀ p', IsSumSq (sOut p')) ∧
    IsSumSq (t3SOSPoly fPoly GPoly A c hPoly κ ε_cbf ε_u N sIn sOut q rPoly)
theorem isT3SOSFeasible_def {m n_x n_u N_h : ℕ} (fPoly : Fin n_x → MvPolynomial (Fin n_x) ℝ)
    (GPoly : Matrix (Fin n_x) (Fin n_u) (MvPolynomial (Fin n_x) ℝ))
    (A : Matrix (Fin m) (Fin n_u) ℝ) (c : Fin m → ℝ)
    (hPoly : Fin N_h → MvPolynomial (Fin n_x) ℝ) (κ ε_cbf ε_u : ℝ) (N : Finset (Fin N_h)) :
    IsT3SOSFeasible fPoly GPoly A c hPoly κ ε_cbf ε_u N =
      (∃ sIn sOut q rPoly, (∀ p, IsSumSq (sIn p)) ∧ (∀ p', IsSumSq (sOut p')) ∧
        IsSumSq (t3SOSPoly fPoly GPoly A c hPoly κ ε_cbf ε_u N sIn sOut q rPoly)) := rfl

section StrategyIAPI
variable {m n_x n_u N_h : ℕ} {fPoly : Fin n_x → MvPolynomial (Fin n_x) ℝ}
  {GPoly : Matrix (Fin n_x) (Fin n_u) (MvPolynomial (Fin n_x) ℝ)}
  {A : Matrix (Fin m) (Fin n_u) ℝ} {c : Fin m → ℝ}
  {hPoly : Fin N_h → MvPolynomial (Fin n_x) ℝ} {κ ε_cbf ε_u : ℝ}
theorem t3SOSPoly_def (N : Finset (Fin N_h))
    (sIn : {p : Fin N_h // p ∈ N} →
      MvPolynomial (Fin n_x ⊕ ({p : Fin N_h // p ∈ N} × Option (Fin m))) ℝ)
    (sOut : {p' : Fin N_h // p' ∉ N} →
      MvPolynomial (Fin n_x ⊕ ({p : Fin N_h // p ∈ N} × Option (Fin m))) ℝ)
    (q : {p : Fin N_h // p ∈ N} → Fin n_u →
      MvPolynomial (Fin n_x ⊕ ({p : Fin N_h // p ∈ N} × Option (Fin m))) ℝ)
    (rPoly : {p : Fin N_h // p ∈ N} →
      MvPolynomial (Fin n_x ⊕ ({p : Fin N_h // p ∈ N} × Option (Fin m))) ℝ) :
    t3SOSPoly fPoly GPoly A c hPoly κ ε_cbf ε_u N sIn sOut q rPoly =
      -1 - ∑ p : {p : Fin N_h // p ∈ N}, sIn p * liftLeftPoly (hPoly p.1) +
        ∑ p' : {p' : Fin N_h // p' ∉ N}, sOut p' * liftLeftPoly (hPoly p'.1) -
        ∑ p : {p : Fin N_h // p ∈ N},
          (∑ j : Fin n_u, q p j * (∑ k : Option (Fin m),
            liftLeftPoly (verifLambdaPoly GPoly A (hPoly p.1) k j) *
              MvPolynomial.X (Sum.inr (p, k)) ^ 2) +
          rPoly p * ((∑ k : Option (Fin m),
            liftLeftPoly (verifXiPoly fPoly c (hPoly p.1) κ ε_cbf ε_u k) *
              MvPolynomial.X (Sum.inr (p, k)) ^ 2) + 1)) := rfl
@[simp, grind =] theorem verifProblem1_iff : VerifProblem1 fPoly GPoly A c hPoly κ ε_cbf ε_u ↔
    ∀ x ∈ polyUnionSafeSet hPoly, ∃ (p : Fin N_h) (u : Fin n_u → ℝ),
      0 ≤ MvPolynomial.eval x (hPoly p) ∧ verifLambdaAt GPoly A (hPoly p) x *ᵥ u ≤
        verifXiAt fPoly c (hPoly p) κ ε_cbf ε_u x := Iff.rfl
@[simp, grind =] theorem statementT2_iff {N : Finset (Fin N_h)} :
    StatementT2 fPoly GPoly A c hPoly κ ε_cbf ε_u N ↔
      ∀ x ∈ partitionCell hPoly N, ∃ p ∈ N, ∃ u : Fin n_u → ℝ,
        verifLambdaAt GPoly A (hPoly p) x *ᵥ u ≤
          verifXiAt fPoly c (hPoly p) κ ε_cbf ε_u x := Iff.rfl
@[simp, grind =] theorem statementT1_iff : StatementT1 fPoly GPoly A c hPoly κ ε_cbf ε_u ↔
    ∀ N : Finset (Fin N_h), N.Nonempty →
      StatementT2 fPoly GPoly A c hPoly κ ε_cbf ε_u N := Iff.rfl
@[simp, grind =] theorem statementT3_iff {N : Finset (Fin N_h)} :
    StatementT3 fPoly GPoly A c hPoly κ ε_cbf ε_u N ↔
      ∀ x ∈ closedPartitionCell hPoly N, ∃ p ∈ N, ∃ u : Fin n_u → ℝ,
        verifLambdaAt GPoly A (hPoly p) x *ᵥ u ≤
          verifXiAt fPoly c (hPoly p) κ ε_cbf ε_u x := Iff.rfl
@[simp, grind =] theorem isT3SOSFeasible_iff {N : Finset (Fin N_h)} :
    IsT3SOSFeasible fPoly GPoly A c hPoly κ ε_cbf ε_u N ↔
      ∃ sIn sOut q rPoly, (∀ p, IsSumSq (sIn p)) ∧ (∀ p', IsSumSq (sOut p')) ∧
        IsSumSq (t3SOSPoly fPoly GPoly A c hPoly κ ε_cbf ε_u N sIn sOut q rPoly) := Iff.rfl

/-- `VerifProblem1` is equivalent to `StatementT1`. -/
theorem verifProblem1_iff_statementT1 :
    VerifProblem1 fPoly GPoly A c hPoly κ ε_cbf ε_u ↔
      StatementT1 fPoly GPoly A c hPoly κ ε_cbf ε_u := by
  refine ⟨fun h1 N hN x hx ↦ ?_, fun hT1 x hx ↦ ?_⟩
  · obtain ⟨p, u, _, hle⟩ := h1 x (partitionCell_subset_polyUnionSafeSet hN hx)
    exact ⟨p, by_contra fun hnot ↦ by linarith [(mem_partitionCell_iff.mp hx).2 p hnot], u, hle⟩
  · rw [← iUnion_partitionCell_eq_polyUnionSafeSet] at hx
    rcases mem_iUnion.mp hx with ⟨N, hxN⟩; rcases mem_iUnion.mp hxN with ⟨hN, hxcell⟩
    obtain ⟨p, hpN, u, hle⟩ := hT1 N hN x hxcell
    exact ⟨p, u, (mem_partitionCell_iff.mp hxcell).1 p hpN, hle⟩

/-- `StatementT1` implies `VerifProblem1`. -/
theorem verifProblem1_of_statementT1 (h : StatementT1 fPoly GPoly A c hPoly κ ε_cbf ε_u) :
    VerifProblem1 fPoly GPoly A c hPoly κ ε_cbf ε_u := verifProblem1_iff_statementT1.mpr h

/-- `StatementT1` holds if and only if `StatementT2` holds on every nonempty subset `N`. -/
theorem statementT1_iff_forall_nonempty_statementT2 :
    StatementT1 fPoly GPoly A c hPoly κ ε_cbf ε_u ↔
      ∀ N : Finset (Fin N_h), N.Nonempty → StatementT2 fPoly GPoly A c hPoly κ ε_cbf ε_u N :=
  Iff.rfl

/-- `StatementT3` on `closedPartitionCell hPoly N` implies `StatementT2` on
`partitionCell hPoly N`. -/
theorem statementT2_of_statementT3 {N : Finset (Fin N_h)}
    (hT3 : StatementT3 fPoly GPoly A c hPoly κ ε_cbf ε_u N) :
    StatementT2 fPoly GPoly A c hPoly κ ε_cbf ε_u N := fun x hx ↦
  hT3 x (partitionCell_subset_closedPartitionCell N hx)

/-- If `partitionCell hPoly N = ∅`, then `StatementT2` holds vacuously on `N`. -/
theorem statementT2_of_partitionCell_eq_empty {N : Finset (Fin N_h)}
    (hempty : partitionCell hPoly N = ∅) :
    StatementT2 fPoly GPoly A c hPoly κ ε_cbf ε_u N := fun x hx ↦ by simp [hempty] at hx

/-- `VerifProblem1` with `0 < ε_u` implies the strict interior union-CBF switching conditions
across `polyUnionSafeSet hPoly`. -/
theorem c1_conditions_of_verifProblem1 (hε_u : 0 < ε_u)
    (hvp : VerifProblem1 fPoly GPoly A c hPoly κ ε_cbf ε_u) :
    ∀ x ∈ polyUnionSafeSet hPoly, ∃ (p : Fin N_h) (u : Fin n_u → ℝ),
      u ∈ interior (polyhedralControlSet A c) ∧ 0 ≤ MvPolynomial.eval x (hPoly p) ∧
      ε_cbf ≤ lieDerivDrift (fun y i ↦ MvPolynomial.eval y (fPoly i))
          (fun y ↦ MvPolynomial.eval y (hPoly p)) x +
        lieDerivControl (fun y ↦ GPoly.map (MvPolynomial.eval y))
          (fun y ↦ MvPolynomial.eval y (hPoly p)) x ⬝ᵥ u +
        κ * MvPolynomial.eval x (hPoly p) := fun x hx ↦ by
  obtain ⟨p, u, hp, hle⟩ := hvp x hx
  obtain ⟨hu, hcbf⟩ := mem_interior_and_strict_cbf_of_verif_le hε_u hle
  exact ⟨p, u, hu, hp, hcbf⟩

/-- **Closed-cell SOS verification**: if `t3SOSPoly ... sIn sOut q rPoly` is a sum of squares with
SOS multipliers `sIn` and `sOut`, then `StatementT3` holds on `closedPartitionCell hPoly N`. -/
theorem statementT3_of_sos (N : Finset (Fin N_h))
    (sIn : {p : Fin N_h // p ∈ N} →
      MvPolynomial (Fin n_x ⊕ ({p : Fin N_h // p ∈ N} × Option (Fin m))) ℝ)
    (sOut : {p' : Fin N_h // p' ∉ N} →
      MvPolynomial (Fin n_x ⊕ ({p : Fin N_h // p ∈ N} × Option (Fin m))) ℝ)
    (q : {p : Fin N_h // p ∈ N} → Fin n_u →
      MvPolynomial (Fin n_x ⊕ ({p : Fin N_h // p ∈ N} × Option (Fin m))) ℝ)
    (rPoly : {p : Fin N_h // p ∈ N} →
      MvPolynomial (Fin n_x ⊕ ({p : Fin N_h // p ∈ N} × Option (Fin m))) ℝ)
    (hsIn : ∀ p, IsSumSq (sIn p)) (hsOut : ∀ p', IsSumSq (sOut p'))
    (hsos : IsSumSq (t3SOSPoly fPoly GPoly A c hPoly κ ε_cbf ε_u N sIn sOut q rPoly)) :
    StatementT3 fPoly GPoly A c hPoly κ ε_cbf ε_u N := by
  let φ : ({p : Fin N_h // p ∈ N} × Fin n_u) ⊕ {p : Fin N_h // p ∈ N} → _ := Sum.elim
    (fun pj ↦ ∑ k : Option (Fin m),
      liftLeftPoly (verifLambdaPoly GPoly A (hPoly pj.1.1) k pj.2) *
        MvPolynomial.X (Sum.inr (pj.1, k)) ^ 2)
    (fun p ↦ (∑ k : Option (Fin m),
      liftLeftPoly (verifXiPoly fPoly c (hPoly p.1) κ ε_cbf ε_u k) *
        MvPolynomial.X (Sum.inr (p, k)) ^ 2) + 1)
  let ψ : {p : Fin N_h // p ∈ N} ⊕ {p' : Fin N_h // p' ∉ N} →
      MvPolynomial (Fin n_x ⊕ ({p : Fin N_h // p ∈ N} × Option (Fin m))) ℝ :=
    Sum.elim (fun p ↦ liftLeftPoly (hPoly p.1)) (fun p' ↦ -liftLeftPoly (hPoly p'.1))
  let qEq := Sum.elim (fun pj : {p : Fin N_h // p ∈ N} × Fin n_u ↦ q pj.1 pj.2) rPoly
  let sIneq := Sum.elim sIn sOut
  have hcert_eq : -1 - ∑ i, qEq i * φ i - ∑ j, sIneq j * ψ j =
      t3SOSPoly fPoly GPoly A c hPoly κ ε_cbf ε_u N sIn sOut q rPoly := by
    rw [t3SOSPoly_def]
    simp only [qEq, φ, sIneq, ψ, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Fintype.sum_prod_type, mul_neg, Finset.sum_neg_distrib, Finset.sum_add_distrib]; ring
  have hempty := empty_of_sos_certificate_general (Sum.rec hsIn hsOut) (hcert_eq ▸ hsos)
  intro x hx; by_contra hno
  have hsq_ne : ∀ p : {p : Fin N_h // p ∈ N},
      ∃ y : Option (Fin m) → ℝ,
        (verifLambdaAt GPoly A (hPoly p.1) x)ᵀ *ᵥ (fun k ↦ (y k) ^ 2) = 0 ∧
        verifXiAt fPoly c (hPoly p.1) κ ε_cbf ε_u x ⬝ᵥ (fun k ↦ (y k) ^ 2) = -1 := fun p ↦ by
    have hno_p : ¬ ∃ u : Fin n_u → ℝ,
        verifLambdaAt GPoly A (hPoly p.1) x *ᵥ u ≤
          verifXiAt fPoly c (hPoly p.1) κ ε_cbf ε_u x := fun ⟨u, hu⟩ ↦ hno ⟨p.1, p.2, u, hu⟩
    rwa [farkas_le_iff_sq_empty_fintype, ← ne_eq, ← Set.nonempty_iff_ne_empty] at hno_p
  choose y hy using hsq_ne
  let z : Fin n_x ⊕ ({p : Fin N_h // p ∈ N} × Option (Fin m)) → ℝ :=
    Sum.elim x (fun pk ↦ y pk.1 pk.2)
  have hz_mem : z ∈ {z | (∀ i, MvPolynomial.eval z (φ i) = 0) ∧
      (∀ j, 0 ≤ MvPolynomial.eval z (ψ j))} := by
    refine ⟨?_, ?_⟩
    · rintro (⟨p, j⟩ | p)
      · have h1 := congrFun (hy p).1 j; rw [Matrix.mulVec, dotProduct] at h1
        simp only [φ, Sum.elim_inl, map_sum, map_mul, map_pow, MvPolynomial.eval_X, z,
          eval_liftLeftPoly, Sum.elim_inr]
        simpa only [Matrix.transpose_apply, verifLambdaAt_apply, Pi.zero_apply] using h1
      · have h1 := (hy p).2; rw [dotProduct] at h1
        have hξ : ∑ k : Option (Fin m),
            MvPolynomial.eval x (verifXiPoly fPoly c (hPoly p.1) κ ε_cbf ε_u k) *
              (y p k) ^ 2 = -1 := by simpa only [verifXiAt_apply] using h1
        simp only [φ, Sum.elim_inr, map_add, map_sum, map_mul, map_pow, MvPolynomial.eval_X, z,
          eval_liftLeftPoly, Sum.elim_inl, map_one]; linarith
    · rintro (p | p')
      · simp only [ψ, Sum.elim_inl, z, eval_liftLeftPoly]
        exact (mem_closedPartitionCell_iff.mp hx).1 p.1 p.2
      · simp only [ψ, Sum.elim_inr, map_neg, z, eval_liftLeftPoly, Sum.elim_inl, neg_nonneg]
        exact (mem_closedPartitionCell_iff.mp hx).2 p'.1 p'.2
  rw [hempty] at hz_mem; exact hz_mem

/-- **End-to-end Strategy I SOS verification pipeline**: if every nonempty subset
`N : Finset (Fin N_h)` is either certified empty by `IsEmptyCellSOSFeasible` or verified on its
closed relaxation by `IsT3SOSFeasible`, then `VerifProblem1` holds. -/
theorem verifProblem1_of_sos_strategyI
    (hcert : ∀ N : Finset (Fin N_h), N.Nonempty →
      IsEmptyCellSOSFeasible hPoly N ∨
        IsT3SOSFeasible fPoly GPoly A c hPoly κ ε_cbf ε_u N) :
    VerifProblem1 fPoly GPoly A c hPoly κ ε_cbf ε_u :=
  verifProblem1_of_statementT1 fun N hN ↦
    (hcert N hN).elim
      (fun ⟨s, q, hs, hsos⟩ ↦
        statementT2_of_partitionCell_eq_empty (partitionCell_eq_empty_of_sos hPoly N s q hs hsos))
      (fun ⟨sIn, sOut, q, rPoly, hsIn, hsOut, hsos⟩ ↦
        statementT2_of_statementT3 (statementT3_of_sos N sIn sOut q rPoly hsIn hsOut hsos))

/-- Combined Strategy I corollary yielding strict interior control admissibility and `ε_cbf`-strict
CBF decay across `polyUnionSafeSet hPoly`. -/
theorem c1_conditions_of_sos_strategyI (hε_u : 0 < ε_u)
    (hcert : ∀ N : Finset (Fin N_h), N.Nonempty →
      IsEmptyCellSOSFeasible hPoly N ∨
        IsT3SOSFeasible fPoly GPoly A c hPoly κ ε_cbf ε_u N) :
    ∀ x ∈ polyUnionSafeSet hPoly, ∃ (p : Fin N_h) (u : Fin n_u → ℝ),
      u ∈ interior (polyhedralControlSet A c) ∧ 0 ≤ MvPolynomial.eval x (hPoly p) ∧
      ε_cbf ≤ lieDerivDrift (fun y i ↦ MvPolynomial.eval y (fPoly i))
          (fun y ↦ MvPolynomial.eval y (hPoly p)) x +
        lieDerivControl (fun y ↦ GPoly.map (MvPolynomial.eval y))
          (fun y ↦ MvPolynomial.eval y (hPoly p)) x ⬝ᵥ u +
        κ * MvPolynomial.eval x (hPoly p) :=
  c1_conditions_of_verifProblem1 hε_u (verifProblem1_of_sos_strategyI hcert)

end StrategyIAPI

end StrategyI

/-! ## 3. SOS Verification Framework for Switching Strategy II -/

section StrategyII

/-- **Verification Problem 2**: for every `p : Fin N_h` and every `x` with `0 ≤ eval x (hPoly p)`,
there exists `u : Fin n_u → ℝ` satisfying `verifLambdaAt ... *ᵥ u ≤ verifXiAt ...`. -/
def VerifProblem2 {m n_x n_u N_h : ℕ} (fPoly : Fin n_x → MvPolynomial (Fin n_x) ℝ)
    (GPoly : Matrix (Fin n_x) (Fin n_u) (MvPolynomial (Fin n_x) ℝ))
    (A : Matrix (Fin m) (Fin n_u) ℝ) (c : Fin m → ℝ)
    (hPoly : Fin N_h → MvPolynomial (Fin n_x) ℝ) (κ ε_cbf ε_u : ℝ) : Prop :=
  ∀ (p : Fin N_h) (x : Fin n_x → ℝ), 0 ≤ MvPolynomial.eval x (hPoly p) →
    ∃ u : Fin n_u → ℝ,
      verifLambdaAt GPoly A (hPoly p) x *ᵥ u ≤ verifXiAt fPoly c (hPoly p) κ ε_cbf ε_u x
theorem verifProblem2_def {m n_x n_u N_h : ℕ} (fPoly : Fin n_x → MvPolynomial (Fin n_x) ℝ)
    (GPoly : Matrix (Fin n_x) (Fin n_u) (MvPolynomial (Fin n_x) ℝ))
    (A : Matrix (Fin m) (Fin n_u) ℝ) (c : Fin m → ℝ)
    (hPoly : Fin N_h → MvPolynomial (Fin n_x) ℝ) (κ ε_cbf ε_u : ℝ) :
    VerifProblem2 fPoly GPoly A c hPoly κ ε_cbf ε_u =
      (∀ (p : Fin N_h) (x : Fin n_x → ℝ), 0 ≤ MvPolynomial.eval x (hPoly p) →
        ∃ u : Fin n_u → ℝ, verifLambdaAt GPoly A (hPoly p) x *ᵥ u ≤
          verifXiAt fPoly c (hPoly p) κ ε_cbf ε_u x) := rfl

/-- Certificate polynomial for per-barrier Strategy II SOS verification. -/
noncomputable def verif2SOSPoly {m n_x n_u : ℕ} (fPoly : Fin n_x → MvPolynomial (Fin n_x) ℝ)
    (GPoly : Matrix (Fin n_x) (Fin n_u) (MvPolynomial (Fin n_x) ℝ))
    (A : Matrix (Fin m) (Fin n_u) ℝ) (c : Fin m → ℝ) (h : MvPolynomial (Fin n_x) ℝ)
    (κ ε_cbf ε_u : ℝ) (s : MvPolynomial (Fin n_x ⊕ Option (Fin m)) ℝ)
    (q : Fin n_u → MvPolynomial (Fin n_x ⊕ Option (Fin m)) ℝ)
    (rPoly : MvPolynomial (Fin n_x ⊕ Option (Fin m)) ℝ) :
    MvPolynomial (Fin n_x ⊕ Option (Fin m)) ℝ :=
  -1 - s * liftLeftPoly h -
    ∑ j : Fin n_u, q j * (∑ k : Option (Fin m),
      liftLeftPoly (verifLambdaPoly GPoly A h k j) * MvPolynomial.X (Sum.inr k) ^ 2) -
    rPoly * ((∑ k : Option (Fin m),
      liftLeftPoly (verifXiPoly fPoly c h κ ε_cbf ε_u k) *
        MvPolynomial.X (Sum.inr k) ^ 2) + 1)

/-- Per-barrier SOS feasibility predicate for Switching Strategy II (`VerifProblem2`). -/
def IsVerif2SOSFeasible {m n_x n_u N_h : ℕ} (fPoly : Fin n_x → MvPolynomial (Fin n_x) ℝ)
    (GPoly : Matrix (Fin n_x) (Fin n_u) (MvPolynomial (Fin n_x) ℝ))
    (A : Matrix (Fin m) (Fin n_u) ℝ) (c : Fin m → ℝ)
    (hPoly : Fin N_h → MvPolynomial (Fin n_x) ℝ) (κ ε_cbf ε_u : ℝ) (p : Fin N_h) : Prop :=
  ∃ s q rPoly, IsSumSq s ∧ IsSumSq (verif2SOSPoly fPoly GPoly A c (hPoly p) κ ε_cbf ε_u s q rPoly)
theorem isVerif2SOSFeasible_def {m n_x n_u N_h : ℕ}
    (fPoly : Fin n_x → MvPolynomial (Fin n_x) ℝ)
    (GPoly : Matrix (Fin n_x) (Fin n_u) (MvPolynomial (Fin n_x) ℝ))
    (A : Matrix (Fin m) (Fin n_u) ℝ) (c : Fin m → ℝ)
    (hPoly : Fin N_h → MvPolynomial (Fin n_x) ℝ) (κ ε_cbf ε_u : ℝ) (p : Fin N_h) :
    IsVerif2SOSFeasible fPoly GPoly A c hPoly κ ε_cbf ε_u p =
      (∃ s q rPoly, IsSumSq s ∧
        IsSumSq (verif2SOSPoly fPoly GPoly A c (hPoly p) κ ε_cbf ε_u s q rPoly)) := rfl

private lemma isSumSq_map {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) {s : R} (hs : IsSumSq s) : IsSumSq (f s) := by
  induction hs with
  | zero => simp
  | sq_add a _ ih => simp only [map_add, map_mul]; exact IsSumSq.add (IsSumSq.mul_self (f a)) ih

private lemma rename_liftLeftPoly {α β γ : Type*} (e : β → γ) (p : MvPolynomial α ℝ) :
    MvPolynomial.rename (Sum.elim Sum.inl (fun b ↦ Sum.inr (e b))) (liftLeftPoly (β := β) p) =
      liftLeftPoly (β := γ) p := by
  rw [liftLeftPoly_def, liftLeftPoly_def, MvPolynomial.rename_rename]; rfl

section StrategyIISingle
variable {m n_x n_u : ℕ} {fPoly : Fin n_x → MvPolynomial (Fin n_x) ℝ}
  {GPoly : Matrix (Fin n_x) (Fin n_u) (MvPolynomial (Fin n_x) ℝ)}
  {A : Matrix (Fin m) (Fin n_u) ℝ} {c : Fin m → ℝ} {κ ε_cbf ε_u : ℝ}
theorem verif2SOSPoly_def (h : MvPolynomial (Fin n_x) ℝ)
    (s : MvPolynomial (Fin n_x ⊕ Option (Fin m)) ℝ)
    (q : Fin n_u → MvPolynomial (Fin n_x ⊕ Option (Fin m)) ℝ)
    (rPoly : MvPolynomial (Fin n_x ⊕ Option (Fin m)) ℝ) :
    verif2SOSPoly fPoly GPoly A c h κ ε_cbf ε_u s q rPoly =
      -1 - s * liftLeftPoly h -
        ∑ j : Fin n_u, q j * (∑ k : Option (Fin m),
          liftLeftPoly (verifLambdaPoly GPoly A h k j) * MvPolynomial.X (Sum.inr k) ^ 2) -
        rPoly * ((∑ k : Option (Fin m),
          liftLeftPoly (verifXiPoly fPoly c h κ ε_cbf ε_u k) *
            MvPolynomial.X (Sum.inr k) ^ 2) + 1) := rfl

/-- **Per-barrier Strategy II SOS verification**: if `IsSumSq s` and
`IsSumSq (verif2SOSPoly fPoly GPoly A c h κ ε_cbf ε_u s q rPoly)`, then for every `x` with
`0 ≤ eval x h`, there exists `u` satisfying `verifLambdaAt ... *ᵥ u ≤ verifXiAt ...`. -/
theorem verifProblem2_at_of_sos (h : MvPolynomial (Fin n_x) ℝ)
    (s : MvPolynomial (Fin n_x ⊕ Option (Fin m)) ℝ)
    (q : Fin n_u → MvPolynomial (Fin n_x ⊕ Option (Fin m)) ℝ)
    (rPoly : MvPolynomial (Fin n_x ⊕ Option (Fin m)) ℝ) (hs : IsSumSq s)
    (hsos : IsSumSq (verif2SOSPoly fPoly GPoly A c h κ ε_cbf ε_u s q rPoly)) :
    ∀ x : Fin n_x → ℝ, 0 ≤ MvPolynomial.eval x h →
      ∃ u : Fin n_u → ℝ,
        verifLambdaAt GPoly A h x *ᵥ u ≤ verifXiAt fPoly c h κ ε_cbf ε_u x := by
  let φ : Option (Fin n_u) → MvPolynomial (Fin n_x ⊕ Option (Fin m)) ℝ
    | none => (∑ k : Option (Fin m),
        liftLeftPoly (verifXiPoly fPoly c h κ ε_cbf ε_u k) * MvPolynomial.X (Sum.inr k) ^ 2) + 1
    | some j => ∑ k : Option (Fin m),
        liftLeftPoly (verifLambdaPoly GPoly A h k j) * MvPolynomial.X (Sum.inr k) ^ 2
  let ψ : Unit → MvPolynomial (Fin n_x ⊕ Option (Fin m)) ℝ := fun _ ↦ liftLeftPoly h
  let qEq : Option (Fin n_u) → MvPolynomial (Fin n_x ⊕ Option (Fin m)) ℝ := Option.rec rPoly q
  let sIneq : Unit → MvPolynomial (Fin n_x ⊕ Option (Fin m)) ℝ := fun _ ↦ s
  have hunit : ∑ j : Unit, sIneq j * ψ j = s * liftLeftPoly h := by simp [sIneq, ψ]
  have hcert_eq : -1 - ∑ i : Option (Fin n_u), qEq i * φ i - ∑ j : Unit, sIneq j * ψ j =
      verif2SOSPoly fPoly GPoly A c h κ ε_cbf ε_u s q rPoly := by
    rw [Fintype.sum_option, hunit, verif2SOSPoly_def]; simp only [qEq, φ]; ring
  have hempty := empty_of_sos_certificate_general (fun _ ↦ hs) (hcert_eq ▸ hsos)
  intro x hx; by_contra hno
  rw [farkas_le_iff_sq_empty_fintype, ← ne_eq, ← Set.nonempty_iff_ne_empty] at hno
  obtain ⟨y, hyΛ, hyξ⟩ := hno
  let z : Fin n_x ⊕ Option (Fin m) → ℝ := Sum.elim x y
  have hz_mem : z ∈ {z | (∀ i, MvPolynomial.eval z (φ i) = 0) ∧
      (∀ j, 0 ≤ MvPolynomial.eval z (ψ j))} := by
    refine ⟨?_, fun _ ↦ by simp only [ψ, z, eval_liftLeftPoly, Sum.elim_inl]; exact hx⟩
    rintro (_ | j)
    · rw [dotProduct] at hyξ
      have hξ : ∑ k : Option (Fin m),
          MvPolynomial.eval x (verifXiPoly fPoly c h κ ε_cbf ε_u k) * (y k) ^ 2 = -1 := by
        simpa only [verifXiAt_apply] using hyξ
      simp only [φ, map_add, map_sum, map_mul, map_pow, MvPolynomial.eval_X, z,
        eval_liftLeftPoly, Sum.elim_inl, Sum.elim_inr, map_one]; linarith
    · have h1 := congrFun hyΛ j; rw [Matrix.mulVec, dotProduct] at h1
      simp only [φ, map_sum, map_mul, map_pow, MvPolynomial.eval_X, z,
        eval_liftLeftPoly, Sum.elim_inl, Sum.elim_inr]
      simpa only [Matrix.transpose_apply, verifLambdaAt_apply, Pi.zero_apply] using h1
  rw [hempty] at hz_mem; exact hz_mem

end StrategyIISingle

section StrategyIIAPI
variable {m n_x n_u N_h : ℕ} {fPoly : Fin n_x → MvPolynomial (Fin n_x) ℝ}
  {GPoly : Matrix (Fin n_x) (Fin n_u) (MvPolynomial (Fin n_x) ℝ)}
  {A : Matrix (Fin m) (Fin n_u) ℝ} {c : Fin m → ℝ}
  {hPoly : Fin N_h → MvPolynomial (Fin n_x) ℝ} {κ ε_cbf ε_u : ℝ}
@[simp, grind =] theorem verifProblem2_iff : VerifProblem2 fPoly GPoly A c hPoly κ ε_cbf ε_u ↔
    ∀ (p : Fin N_h) (x : Fin n_x → ℝ), 0 ≤ MvPolynomial.eval x (hPoly p) →
      ∃ u : Fin n_u → ℝ, verifLambdaAt GPoly A (hPoly p) x *ᵥ u ≤
        verifXiAt fPoly c (hPoly p) κ ε_cbf ε_u x := Iff.rfl
@[simp, grind =] theorem isVerif2SOSFeasible_iff {p : Fin N_h} :
    IsVerif2SOSFeasible fPoly GPoly A c hPoly κ ε_cbf ε_u p ↔
      ∃ s q rPoly, IsSumSq s ∧
        IsSumSq (verif2SOSPoly fPoly GPoly A c (hPoly p) κ ε_cbf ε_u s q rPoly) := Iff.rfl

/-- **Strategy II SOS verification**: if `IsVerif2SOSFeasible` holds for all `p : Fin N_h`, then
`VerifProblem2` holds. -/
theorem verifProblem2_of_sos
    (hcert : ∀ p : Fin N_h, IsVerif2SOSFeasible fPoly GPoly A c hPoly κ ε_cbf ε_u p) :
    VerifProblem2 fPoly GPoly A c hPoly κ ε_cbf ε_u := fun p x hx ↦
  let ⟨s, q, rPoly, hs, hsos⟩ := hcert p
  verifProblem2_at_of_sos (hPoly p) s q rPoly hs hsos x hx

/-- `VerifProblem2` with `0 < ε_u` implies the strict interior Strategy II safety condition on
every barrier superlevel set `cbfSuperlevelSet (eval · (hPoly p))`. -/
theorem c2_condition_of_verifProblem2 (hε_u : 0 < ε_u)
    (hvp : VerifProblem2 fPoly GPoly A c hPoly κ ε_cbf ε_u) :
    ∀ (p : Fin N_h) (x : Fin n_x → ℝ),
      x ∈ cbfSuperlevelSet (fun y ↦ MvPolynomial.eval y (hPoly p)) →
      ∃ u ∈ interior (polyhedralControlSet A c),
        ε_cbf ≤ lieDerivDrift (fun y i ↦ MvPolynomial.eval y (fPoly i))
            (fun y ↦ MvPolynomial.eval y (hPoly p)) x +
          lieDerivControl (fun y ↦ GPoly.map (MvPolynomial.eval y))
            (fun y ↦ MvPolynomial.eval y (hPoly p)) x ⬝ᵥ u +
          κ * MvPolynomial.eval x (hPoly p) := fun p x hx ↦ by
  obtain ⟨u, hle⟩ := hvp p x (mem_cbfSuperlevelSet_iff.mp hx)
  obtain ⟨hu, hcbf⟩ := mem_interior_and_strict_cbf_of_verif_le hε_u hle
  exact ⟨u, hu, hcbf⟩

/-- Combined Strategy II SOS corollary yielding strict interior control admissibility and
`ε_cbf`-strict CBF decay on every `cbfSuperlevelSet (eval · (hPoly p))`. -/
theorem c2_condition_of_sos_strategyII (hε_u : 0 < ε_u)
    (hcert : ∀ p : Fin N_h, IsVerif2SOSFeasible fPoly GPoly A c hPoly κ ε_cbf ε_u p) :
    ∀ (p : Fin N_h) (x : Fin n_x → ℝ),
      x ∈ cbfSuperlevelSet (fun y ↦ MvPolynomial.eval y (hPoly p)) →
      ∃ u ∈ interior (polyhedralControlSet A c),
        ε_cbf ≤ lieDerivDrift (fun y i ↦ MvPolynomial.eval y (fPoly i))
            (fun y ↦ MvPolynomial.eval y (hPoly p)) x +
          lieDerivControl (fun y ↦ GPoly.map (MvPolynomial.eval y))
            (fun y ↦ MvPolynomial.eval y (hPoly p)) x ⬝ᵥ u +
          κ * MvPolynomial.eval x (hPoly p) :=
  c2_condition_of_verifProblem2 hε_u (verifProblem2_of_sos hcert)

/-- Every `VerifProblem2` solution with `0 < κ`, `0 ≤ ε_cbf`, and `0 ≤ ε_u` certifies that each
individual polynomial barrier function `fun y ↦ MvPolynomial.eval y (hPoly p)` is an
`IsLinearCBF` over `polyhedralControlSet A c`. -/
theorem isLinearCBF_of_verifProblem2 (hκ : 0 < κ) (hε_cbf : 0 ≤ ε_cbf) (hε_u : 0 ≤ ε_u)
    (hvp : VerifProblem2 fPoly GPoly A c hPoly κ ε_cbf ε_u) :
    ∀ p : Fin N_h, IsLinearCBF (fun y i ↦ MvPolynomial.eval y (fPoly i))
      (fun y ↦ GPoly.map (MvPolynomial.eval y)) (polyhedralControlSet A c)
      (fun y ↦ MvPolynomial.eval y (hPoly p)) κ := fun p ↦
  isLinearCBF_iff.mpr ⟨hκ, contDiff_eval_mvPolynomial (hPoly p), fun x hx ↦ by
    obtain ⟨u, hle⟩ := hvp p x (mem_cbfSuperlevelSet_iff.mp hx)
    obtain ⟨hu, hcbf⟩ := verif_le_iff_strict_safety.mp hle
    exact ⟨u, tightControlSet_subset_polyhedralControlSet hε_u hu, by linarith⟩⟩

/-- `VerifProblem2` implies `VerifProblem1`. -/
theorem verifProblem1_of_verifProblem2
    (hvp2 : VerifProblem2 fPoly GPoly A c hPoly κ ε_cbf ε_u) :
    VerifProblem1 fPoly GPoly A c hPoly κ ε_cbf ε_u := fun x hx ↦
  let ⟨p, hp⟩ := mem_polyUnionSafeSet_iff.mp hx; let ⟨u, hle⟩ := hvp2 p x hp; ⟨p, u, hp, hle⟩

/-- Program-level correspondence between Strategy II and Strategy I: if some member `p₀ ∈ N`
satisfies `IsVerif2SOSFeasible`, then `IsT3SOSFeasible` holds on `N`. -/
theorem isT3SOSFeasible_of_exists_mem_isVerif2SOSFeasible {N : Finset (Fin N_h)}
    (hex : ∃ p₀ ∈ N, IsVerif2SOSFeasible fPoly GPoly A c hPoly κ ε_cbf ε_u p₀) :
    IsT3SOSFeasible fPoly GPoly A c hPoly κ ε_cbf ε_u N := by
  obtain ⟨p₀, hp₀, s, q, rPoly, hs, hsos⟩ := hex
  let pSub : {p : Fin N_h // p ∈ N} := ⟨p₀, hp₀⟩
  let embed : Fin n_x ⊕ Option (Fin m) → Fin n_x ⊕ ({p : Fin N_h // p ∈ N} × Option (Fin m)) :=
    Sum.elim Sum.inl (fun k ↦ Sum.inr (pSub, k))
  let sIn := fun p : {p : Fin N_h // p ∈ N} ↦ if p = pSub then MvPolynomial.rename embed s else 0
  let sOut : {p' : Fin N_h // p' ∉ N} →
      MvPolynomial (Fin n_x ⊕ ({p : Fin N_h // p ∈ N} × Option (Fin m))) ℝ := fun _ ↦ 0
  let qT3 := fun (p : {p : Fin N_h // p ∈ N}) j ↦
    if p = pSub then MvPolynomial.rename embed (q j) else 0
  let rT3 := fun p : {p : Fin N_h // p ∈ N} ↦
    if p = pSub then MvPolynomial.rename embed rPoly else 0
  refine ⟨sIn, sOut, qT3, rT3, fun p ↦ ?_, fun _ ↦ IsSumSq.zero, ?_⟩
  · by_cases hp : p = pSub
    · simp only [sIn, hp, ↓reduceIte]; exact isSumSq_map (MvPolynomial.rename embed).toRingHom hs
    · simp [sIn, hp]
  · have hsIn_sum : ∑ p : {p : Fin N_h // p ∈ N}, sIn p * liftLeftPoly (hPoly p.1) =
        MvPolynomial.rename embed s * liftLeftPoly (hPoly p₀) := by
      rw [Finset.sum_eq_single pSub (fun p _ hp ↦ by simp [sIn, hp])
        (fun h ↦ False.elim (h (Finset.mem_univ pSub)))]; simp [sIn, pSub]
    have hqr_sum :
        ∑ p : {p : Fin N_h // p ∈ N},
            (∑ j : Fin n_u, qT3 p j * (∑ k : Option (Fin m),
              liftLeftPoly (verifLambdaPoly GPoly A (hPoly p.1) k j) *
                MvPolynomial.X (Sum.inr (p, k)) ^ 2) +
            rT3 p * ((∑ k : Option (Fin m),
              liftLeftPoly (verifXiPoly fPoly c (hPoly p.1) κ ε_cbf ε_u k) *
                MvPolynomial.X (Sum.inr (p, k)) ^ 2) + 1)) =
          ∑ j : Fin n_u, MvPolynomial.rename embed (q j) * (∑ k : Option (Fin m),
            liftLeftPoly (verifLambdaPoly GPoly A (hPoly p₀) k j) *
              MvPolynomial.X (Sum.inr (pSub, k)) ^ 2) +
          MvPolynomial.rename embed rPoly * ((∑ k : Option (Fin m),
            liftLeftPoly (verifXiPoly fPoly c (hPoly p₀) κ ε_cbf ε_u k) *
              MvPolynomial.X (Sum.inr (pSub, k)) ^ 2) + 1) := by
      rw [Finset.sum_eq_single pSub (fun p _ hp ↦ by simp [qT3, rT3, hp])
        (fun h ↦ False.elim (h (Finset.mem_univ pSub)))]; simp [qT3, rT3, pSub]
    have hpoly_eq : (MvPolynomial.rename embed)
        (verif2SOSPoly fPoly GPoly A c (hPoly p₀) κ ε_cbf ε_u s q rPoly) =
        t3SOSPoly fPoly GPoly A c hPoly κ ε_cbf ε_u N sIn sOut qT3 rT3 := by
      rw [verif2SOSPoly_def, t3SOSPoly_def, hsIn_sum, hqr_sum]
      simp only [sOut, zero_mul, Finset.sum_const_zero, add_zero, map_sub, map_neg, map_one,
        map_mul, map_sum, map_add, map_pow, MvPolynomial.rename_X, embed, Sum.elim_inr]
      simp_rw [rename_liftLeftPoly (fun k ↦ (pSub, k))]; rw [← sub_sub]
    exact hpoly_eq ▸ isSumSq_map (MvPolynomial.rename embed).toRingHom hsos

end StrategyIIAPI

end StrategyII

/-! ## 4. Verifying CBF Validity and Sign-Erratum Counterexample -/

section Validity

/-- Polynomial unsafe region
$\mathcal{X}_u = \{x \in \mathbb{R}^{n_x} \mid \forall k,\, l_k(x) \le 0\}$. -/
def unsafePolySet {n_x K : ℕ} (lPoly : Fin K → MvPolynomial (Fin n_x) ℝ) :
    Set (Fin n_x → ℝ) := {x | ∀ k : Fin K, MvPolynomial.eval x (lPoly k) ≤ 0}
theorem unsafePolySet_def {n_x K : ℕ} (lPoly : Fin K → MvPolynomial (Fin n_x) ℝ) :
    unsafePolySet lPoly = {x | ∀ k : Fin K, MvPolynomial.eval x (lPoly k) ≤ 0} := rfl
@[simp, grind =]
theorem mem_unsafePolySet_iff {n_x K : ℕ} {lPoly : Fin K → MvPolynomial (Fin n_x) ℝ}
    {x : Fin n_x → ℝ} :
    x ∈ unsafePolySet lPoly ↔ ∀ k : Fin K, MvPolynomial.eval x (lPoly k) ≤ 0 := Iff.rfl

/-- Repaired validity SOS certificate polynomial `-1 - s * h + ∑ k, s_l k * lPoly k`. -/
noncomputable def validitySOSPoly {n_x K : ℕ} (h : MvPolynomial (Fin n_x) ℝ)
    (lPoly : Fin K → MvPolynomial (Fin n_x) ℝ) (s : MvPolynomial (Fin n_x) ℝ)
    (s_l : Fin K → MvPolynomial (Fin n_x) ℝ) : MvPolynomial (Fin n_x) ℝ :=
  -1 - s * h + ∑ k : Fin K, s_l k * lPoly k
theorem validitySOSPoly_def {n_x K : ℕ} (h : MvPolynomial (Fin n_x) ℝ)
    (lPoly : Fin K → MvPolynomial (Fin n_x) ℝ) (s : MvPolynomial (Fin n_x) ℝ)
    (s_l : Fin K → MvPolynomial (Fin n_x) ℝ) :
    validitySOSPoly h lPoly s s_l = -1 - s * h + ∑ k : Fin K, s_l k * lPoly k := rfl

/-- Repaired per-barrier validity SOS feasibility predicate. -/
def IsValiditySOSFeasible {n_x N_h K : ℕ} (hPoly : Fin N_h → MvPolynomial (Fin n_x) ℝ)
    (lPoly : Fin K → MvPolynomial (Fin n_x) ℝ) (p : Fin N_h) : Prop :=
  ∃ (s : MvPolynomial (Fin n_x) ℝ) (s_l : Fin K → MvPolynomial (Fin n_x) ℝ),
    IsSumSq s ∧ (∀ k, IsSumSq (s_l k)) ∧ IsSumSq (validitySOSPoly (hPoly p) lPoly s s_l)
theorem isValiditySOSFeasible_def {n_x N_h K : ℕ} (hPoly : Fin N_h → MvPolynomial (Fin n_x) ℝ)
    (lPoly : Fin K → MvPolynomial (Fin n_x) ℝ) (p : Fin N_h) :
    IsValiditySOSFeasible hPoly lPoly p =
      (∃ s s_l, IsSumSq s ∧ (∀ k, IsSumSq (s_l k)) ∧
        IsSumSq (validitySOSPoly (hPoly p) lPoly s s_l)) := rfl
@[simp, grind =]
theorem isValiditySOSFeasible_iff {n_x N_h K : ℕ} {hPoly : Fin N_h → MvPolynomial (Fin n_x) ℝ}
    {lPoly : Fin K → MvPolynomial (Fin n_x) ℝ} {p : Fin N_h} :
    IsValiditySOSFeasible hPoly lPoly p ↔
      ∃ s s_l, IsSumSq s ∧ (∀ k, IsSumSq (s_l k)) ∧
        IsSumSq (validitySOSPoly (hPoly p) lPoly s s_l) := Iff.rfl

/-- **Repaired per-barrier SOS validity theorem**: if `s` and each `s_l k` are sums of squares and
`validitySOSPoly h lPoly s s_l` is a sum of squares, then the superlevel set of `h` is disjoint
from `unsafePolySet lPoly`. -/
theorem disjoint_unsafe_at_of_sos_validity {n_x K : ℕ} (h : MvPolynomial (Fin n_x) ℝ)
    (lPoly : Fin K → MvPolynomial (Fin n_x) ℝ) (s : MvPolynomial (Fin n_x) ℝ)
    (s_l : Fin K → MvPolynomial (Fin n_x) ℝ) (hs : IsSumSq s) (hs_l : ∀ k, IsSumSq (s_l k))
    (hsos : IsSumSq (validitySOSPoly h lPoly s s_l)) :
    Disjoint (cbfSuperlevelSet (fun x ↦ MvPolynomial.eval x h)) (unsafePolySet lPoly) := by
  let ψ : Option (Fin K) → MvPolynomial (Fin n_x) ℝ := Option.rec h fun k ↦ -lPoly k
  let sIneq : Option (Fin K) → MvPolynomial (Fin n_x) ℝ := Option.rec s s_l
  have hcert_eq : -1 - ∑ i : Empty, (Empty.elim i) * (Empty.elim i) -
      ∑ j : Option (Fin K), sIneq j * ψ j = validitySOSPoly h lPoly s s_l := by
    rw [Fintype.sum_empty, Fintype.sum_option, validitySOSPoly_def]
    simp only [sIneq, ψ, mul_neg, Finset.sum_neg_distrib]; ring
  have hempty := empty_of_sos_certificate_general (ιEq := Empty) (Option.rec hs hs_l)
    (hcert_eq ▸ hsos)
  rw [Set.disjoint_left]; intro x hx_safe hx_unsafe
  have hx_mem : x ∈ {x : Fin n_x → ℝ |
      (∀ i : Empty, MvPolynomial.eval x (Empty.elim i) = 0) ∧
      (∀ j : Option (Fin K), 0 ≤ MvPolynomial.eval x (ψ j))} :=
    ⟨fun i ↦ Empty.elim i, Option.rec (mem_cbfSuperlevelSet_iff.mp hx_safe) fun k ↦
      by simpa [ψ] using mem_unsafePolySet_iff.mp hx_unsafe k⟩
  rw [hempty] at hx_mem; exact hx_mem

/-- **Repaired union-CBF SOS validity theorem**: if `IsValiditySOSFeasible` holds for all
`p : Fin N_h`, then `polyUnionSafeSet hPoly` is disjoint from `unsafePolySet lPoly`. -/
theorem disjoint_unsafe_of_sos_validity {n_x N_h K : ℕ}
    {hPoly : Fin N_h → MvPolynomial (Fin n_x) ℝ} {lPoly : Fin K → MvPolynomial (Fin n_x) ℝ}
    (hcert : ∀ p : Fin N_h, IsValiditySOSFeasible hPoly lPoly p) :
    Disjoint (polyUnionSafeSet hPoly) (unsafePolySet lPoly) :=
  Set.disjoint_left.mpr fun _ hx_union hx_unsafe ↦
    let ⟨p, hp⟩ := mem_polyUnionSafeSet_iff.mp hx_union
    let ⟨s, s_l, hs, hs_l, hsos⟩ := hcert p
    Set.disjoint_left.mp (disjoint_unsafe_at_of_sos_validity (hPoly p) lPoly s s_l hs hs_l hsos)
      (mem_cbfSuperlevelSet_iff.mpr hp) hx_unsafe

/-- Under `IsValiditySOSFeasible` for all `p : Fin N_h`, `polyUnionSafeSet hPoly` lies inside
`(unsafePolySet lPoly)ᶜ`. -/
theorem polyUnionSafeSet_subset_compl_unsafe_of_sos_validity {n_x N_h K : ℕ}
    {hPoly : Fin N_h → MvPolynomial (Fin n_x) ℝ} {lPoly : Fin K → MvPolynomial (Fin n_x) ℝ}
    (hcert : ∀ p : Fin N_h, IsValiditySOSFeasible hPoly lPoly p) :
    polyUnionSafeSet hPoly ⊆ (unsafePolySet lPoly)ᶜ := fun _ hx_union hx_unsafe ↦
  Set.disjoint_left.mp (disjoint_unsafe_of_sos_validity hcert) hx_union hx_unsafe

/-- Rigorous sampling-based validity criterion under a covering radius and Lipschitz margin: if
every `x ∈ X_u` lies within distance `δ` of some sample `xSample i`, each `eval · (hPoly p)` is
`L`-Lipschitz on `W` (containing `X_u` and all samples), and `eval (xSample i) (hPoly p) ≤ -c`
with `(L : ℝ) * δ < c`, then `polyUnionSafeSet hPoly` is disjoint from `X_u`. -/
theorem disjoint_unsafe_of_sample_covering {n_x N_h N_s : ℕ}
    {hPoly : Fin N_h → MvPolynomial (Fin n_x) ℝ} {X_u W : Set (Fin n_x → ℝ)}
    {xSample : Fin N_s → Fin n_x → ℝ} {L : ℝ≥0} {δ c : ℝ}
    (hXu_sub : X_u ⊆ W) (hSample_sub : ∀ i, xSample i ∈ W)
    (hLip : ∀ p : Fin N_h, LipschitzOnWith L (fun x ↦ MvPolynomial.eval x (hPoly p)) W)
    (hcover : ∀ x ∈ X_u, ∃ i : Fin N_s, dist x (xSample i) ≤ δ)
    (hsamp : ∀ (p : Fin N_h) (i : Fin N_s), MvPolynomial.eval (xSample i) (hPoly p) ≤ -c)
    (hmargin : (L : ℝ) * δ < c) :
    Disjoint (polyUnionSafeSet hPoly) X_u := by
  rw [Set.disjoint_left]; intro x hx_union hx_u
  obtain ⟨p, hp⟩ := mem_polyUnionSafeSet_iff.mp hx_union; obtain ⟨i, hi⟩ := hcover x hx_u
  have hdist : MvPolynomial.eval x (hPoly p) - MvPolynomial.eval (xSample i) (hPoly p) ≤
      (L : ℝ) * dist x (xSample i) :=
    (le_abs_self _).trans (by
      simpa [Real.dist_eq] using (hLip p).dist_le_mul x (hXu_sub hx_u) (xSample i) (hSample_sub i))
  linarith [mul_le_mul_of_nonneg_left hi L.coe_nonneg, hsamp p i]

/-- **Counterexample to the sign discrepancy in the displayed validity SOS program.** For
`n_x = 2`, `N_h = 1`, `K = 1`, with compact safe disk `hPoly 0 = 1 - X 0 ^ 2 - X 1 ^ 2`, compact
unsafe disk `lPoly 0 = X 0 ^ 2 + X 1 ^ 2 - 3` (leaving `(2, 0)` outside `X_u`), and `s = 1`,
`s_l 0 = 1`, the literal displayed expression `-1 - s * hPoly 0 - ∑ k, s_l k * lPoly k` equals `1`
(a sum of squares), even though `0 ∈ polyUnionSafeSet hPoly ∩ unsafePolySet lPoly`. -/
theorem validity_sos_sign_erratum_counterexample :
    ∃ (hPoly : Fin 1 → MvPolynomial (Fin 2) ℝ) (lPoly : Fin 1 → MvPolynomial (Fin 2) ℝ)
      (s : MvPolynomial (Fin 2) ℝ) (s_l : Fin 1 → MvPolynomial (Fin 2) ℝ),
      IsSumSq s ∧ (∀ k, IsSumSq (s_l k)) ∧
      IsSumSq (-1 - s * hPoly 0 - ∑ k : Fin 1, s_l k * lPoly k) ∧
      ((unsafePolySet lPoly)ᶜ).Nonempty ∧
      ¬ Disjoint (polyUnionSafeSet hPoly) (unsafePolySet lPoly) := by
  let hPoly : Fin 1 → MvPolynomial (Fin 2) ℝ :=
    fun _ ↦ 1 - MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2
  let lPoly : Fin 1 → MvPolynomial (Fin 2) ℝ :=
    fun _ ↦ MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 3
  refine ⟨hPoly, lPoly, 1, fun _ ↦ 1, IsSumSq.one, fun _ ↦ IsSumSq.one, ?_, ?_, ?_⟩
  · have hpoly : (-1 - (1 : MvPolynomial (Fin 2) ℝ) * hPoly 0 -
        ∑ k : Fin 1, (1 : MvPolynomial (Fin 2) ℝ) * lPoly k) = 1 := by
      simp only [Fin.sum_univ_one, hPoly, lPoly]; ring
    rw [hpoly]; exact IsSumSq.one
  · refine ⟨![2, 0], ?_⟩
    simp only [mem_compl_iff, mem_unsafePolySet_iff, Fin.forall_fin_one, not_le, lPoly,
      map_sub, map_add, map_pow, MvPolynomial.eval_X, map_ofNat]; norm_num
  · rw [Set.not_disjoint_iff]
    refine ⟨0, mem_polyUnionSafeSet_iff.mpr ⟨0, by simp [hPoly]⟩, fun _ ↦ ?_⟩
    have h3 : (3 : MvPolynomial (Fin 2) ℝ) = MvPolynomial.C 3 := (map_ofNat MvPolynomial.C 3).symm
    simp only [lPoly, h3, map_sub, map_add, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_sub]
    norm_num

end Validity

/-! ## 5. Non-Degenerate Planar SOS Verification Witness -/

section PlanarWitness

private lemma isSumSq_three_halves_mul_sq {σ : Type*} (y : MvPolynomial σ ℝ) :
    IsSumSq (MvPolynomial.C (3 / 2 : ℝ) * y ^ 2) := by
  have h12 : (MvPolynomial.C (1 / 2 : ℝ) : MvPolynomial σ ℝ) * MvPolynomial.C (1 / 2 : ℝ) =
      MvPolynomial.C (1 / 4 : ℝ) := by rw [← map_mul]; norm_num
  have heq : MvPolynomial.C (3 / 2 : ℝ) * y ^ 2 =
      y * y + ((MvPolynomial.C (1 / 2 : ℝ) * y) * (MvPolynomial.C (1 / 2 : ℝ) * y) +
        (MvPolynomial.C (1 / 2 : ℝ) * y) * (MvPolynomial.C (1 / 2 : ℝ) * y)) := by
    calc MvPolynomial.C (3 / 2 : ℝ) * y ^ 2
        = MvPolynomial.C (1 + 1 / 4 + 1 / 4 : ℝ) * (y * y) := by norm_num [sq]
      _ = (1 + MvPolynomial.C (1 / 4 : ℝ) + MvPolynomial.C (1 / 4 : ℝ)) * (y * y) := by
          simp only [map_add, map_one]
      _ = _ := by rw [← h12]; ring
  rw [heq]
  exact IsSumSq.add (IsSumSq.mul_self y) (IsSumSq.add (IsSumSq.mul_self _) (IsSumSq.mul_self _))

private lemma isSumSq_five {σ : Type*} : IsSumSq (5 : MvPolynomial σ ℝ) := by
  rw [show (5 : MvPolynomial σ ℝ) = 2 * 2 + 1 * 1 by norm_num]
  exact IsSumSq.add (IsSumSq.mul_self _) (IsSumSq.mul_self _)

private lemma isSumSq_ten {σ : Type*} : IsSumSq (10 : MvPolynomial σ ℝ) := by
  rw [show (10 : MvPolynomial σ ℝ) = 3 * 3 + 1 * 1 by norm_num]
  exact IsSumSq.add (IsSumSq.mul_self _) (IsSumSq.mul_self _)

private def planarBoxMat : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 0 then -1
    else if i = 2 ∧ j = 1 then 1 else if i = 3 ∧ j = 1 then -1 else 0

private lemma planar_four_cbf_verif2_sos (a0 a1 : ℝ) (ha0 : a0 = 1 ∨ a0 = -1)
    (ha1 : a1 = 1 ∨ a1 = -1) :
    IsVerif2SOSFeasible (fun _ : Fin 2 ↦ (0 : MvPolynomial (Fin 2) ℝ))
      (1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℝ)) planarBoxMat (fun _ ↦ 1)
      (fun _ : Fin 1 ↦ MvPolynomial.C a0 * MvPolynomial.X 0 +
        MvPolynomial.C a1 * MvPolynomial.X 1 - 3) 1 (1 / 2) (1 / 4) 0 := by
  let h : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.C a0 * MvPolynomial.X 0 + MvPolynomial.C a1 * MvPolynomial.X 1 - 3
  let s : MvPolynomial (Fin 2 ⊕ Option (Fin 4)) ℝ := MvPolynomial.X (Sum.inr none) ^ 2
  let q : Fin 2 → MvPolynomial (Fin 2 ⊕ Option (Fin 4)) ℝ
    | 0 => MvPolynomial.C ((3 / 4 : ℝ) * a0) | 1 => MvPolynomial.C ((3 / 4 : ℝ) * a1)
  let rPoly : MvPolynomial (Fin 2 ⊕ Option (Fin 4)) ℝ := -1
  refine ⟨s, q, rPoly, by simp [s, sq], ?_⟩
  have h3 : (3 : MvPolynomial (Fin 2) ℝ) = MvPolynomial.C 3 := (map_ofNat MvPolynomial.C 3).symm
  have hp0 : MvPolynomial.pderiv (0 : Fin 2) h = MvPolynomial.C a0 := by simp [h, h3]
  have hp1 : MvPolynomial.pderiv (1 : Fin 2) h = MvPolynomial.C a1 := by simp [h, h3]
  have hdrift : polyLieDerivDrift (fun _ : Fin 2 ↦ (0 : MvPolynomial (Fin 2) ℝ)) h = 0 := by
    simp [polyLieDerivDrift_def]
  have hctrl0 : polyLieDerivControl (1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℝ)) h 0 =
      MvPolynomial.C a0 := by simp [polyLieDerivControl_def, Fin.sum_univ_two, hp0]
  have hctrl1 : polyLieDerivControl (1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℝ)) h 1 =
      MvPolynomial.C a1 := by simp [polyLieDerivControl_def, Fin.sum_univ_two, hp1]
  have hlam0 : ∑ k : Option (Fin 4), liftLeftPoly (verifLambdaPoly 1 planarBoxMat h k 0) *
        MvPolynomial.X (Sum.inr k) ^ 2 = -(MvPolynomial.C a0 * MvPolynomial.X (Sum.inr none) ^ 2) +
          MvPolynomial.X (Sum.inr (some 0)) ^ 2 - MvPolynomial.X (Sum.inr (some 1)) ^ 2 := by
    rw [Fintype.sum_option, Fin.sum_univ_four]
    simp only [verifLambdaPoly_none, verifLambdaPoly_some, hctrl0, planarBoxMat, Matrix.of_apply,
      liftLeftPoly_def, map_neg, MvPolynomial.rename_C]; norm_num; ring
  have hlam1 : ∑ k : Option (Fin 4), liftLeftPoly (verifLambdaPoly 1 planarBoxMat h k 1) *
        MvPolynomial.X (Sum.inr k) ^ 2 = -(MvPolynomial.C a1 * MvPolynomial.X (Sum.inr none) ^ 2) +
          MvPolynomial.X (Sum.inr (some 2)) ^ 2 - MvPolynomial.X (Sum.inr (some 3)) ^ 2 := by
    rw [Fintype.sum_option, Fin.sum_univ_four]
    simp only [verifLambdaPoly_none, verifLambdaPoly_some, hctrl1, planarBoxMat, Matrix.of_apply,
      liftLeftPoly_def, map_neg, MvPolynomial.rename_C]; norm_num; ring
  have h34 : (1 : MvPolynomial (Fin 2 ⊕ Option (Fin 4)) ℝ) - MvPolynomial.C (1 / 4 : ℝ) =
      MvPolynomial.C (3 / 4 : ℝ) := by rw [← map_one MvPolynomial.C, ← map_sub]; norm_num
  have hxi : ∑ k : Option (Fin 4),
        liftLeftPoly (verifXiPoly (fun _ : Fin 2 ↦ (0 : MvPolynomial (Fin 2) ℝ))
          (fun _ : Fin 4 ↦ (1 : ℝ)) h 1 (1 / 2) (1 / 4) k) * MvPolynomial.X (Sum.inr k) ^ 2 =
      (liftLeftPoly h - MvPolynomial.C (1 / 2 : ℝ)) * MvPolynomial.X (Sum.inr none) ^ 2 +
        MvPolynomial.C (3 / 4 : ℝ) * (MvPolynomial.X (Sum.inr (some 0)) ^ 2 +
          MvPolynomial.X (Sum.inr (some 1)) ^ 2 + MvPolynomial.X (Sum.inr (some 2)) ^ 2 +
          MvPolynomial.X (Sum.inr (some 3)) ^ 2) := by
    rw [Fintype.sum_option, Fin.sum_univ_four]
    simp only [verifXiPoly_none, verifXiPoly_some, hdrift, liftLeftPoly_def,
      map_sub, MvPolynomial.rename_C, map_one, zero_add, one_mul]; rw [← h34]; ring
  rw [verif2SOSPoly_def, Fin.sum_univ_two, hlam0, hlam1, hxi]
  have ha0_sq : a0 * a0 = 1 := by rcases ha0 with rfl | rfl <;> norm_num
  have ha1_sq : a1 * a1 = 1 := by rcases ha1 with rfl | rfl <;> norm_num
  have hC0 : (MvPolynomial.C ((3 / 4 : ℝ) * a0) :
      MvPolynomial (Fin 2 ⊕ Option (Fin 4)) ℝ) * MvPolynomial.C a0 =
      MvPolynomial.C (3 / 4 : ℝ) := by rw [← map_mul, mul_assoc, ha0_sq, mul_one]
  have hC1 : (MvPolynomial.C ((3 / 4 : ℝ) * a1) :
      MvPolynomial (Fin 2 ⊕ Option (Fin 4)) ℝ) * MvPolynomial.C a1 =
      MvPolynomial.C (3 / 4 : ℝ) := by rw [← map_mul, mul_assoc, ha1_sq, mul_one]
  have hcoeff : (MvPolynomial.C ((3 / 4 : ℝ) * a0) :
      MvPolynomial (Fin 2 ⊕ Option (Fin 4)) ℝ) * MvPolynomial.C a0 +
      MvPolynomial.C ((3 / 4 : ℝ) * a1) * MvPolynomial.C a1 - MvPolynomial.C (1 / 2 : ℝ) = 1 := by
    rw [hC0, hC1, ← map_add, ← map_sub]; norm_num
  have hring : -1 - s * liftLeftPoly h -
      (q 0 * (-(MvPolynomial.C a0 * MvPolynomial.X (Sum.inr none) ^ 2) +
          MvPolynomial.X (Sum.inr (some 0)) ^ 2 - MvPolynomial.X (Sum.inr (some 1)) ^ 2) +
        q 1 * (-(MvPolynomial.C a1 * MvPolynomial.X (Sum.inr none) ^ 2) +
          MvPolynomial.X (Sum.inr (some 2)) ^ 2 - MvPolynomial.X (Sum.inr (some 3)) ^ 2)) -
      rPoly * (((liftLeftPoly h - MvPolynomial.C (1 / 2 : ℝ)) *
          MvPolynomial.X (Sum.inr none) ^ 2 + MvPolynomial.C (3 / 4 : ℝ) *
          (MvPolynomial.X (Sum.inr (some 0)) ^ 2 + MvPolynomial.X (Sum.inr (some 1)) ^ 2 +
            MvPolynomial.X (Sum.inr (some 2)) ^ 2 + MvPolynomial.X (Sum.inr (some 3)) ^ 2)) + 1) =
      (MvPolynomial.C ((3 / 4 : ℝ) * a0) * MvPolynomial.C a0 +
        MvPolynomial.C ((3 / 4 : ℝ) * a1) * MvPolynomial.C a1 - MvPolynomial.C (1 / 2 : ℝ)) *
        MvPolynomial.X (Sum.inr none) ^ 2 +
      ((MvPolynomial.C (3 / 4 : ℝ) - MvPolynomial.C ((3 / 4 : ℝ) * a0)) *
          MvPolynomial.X (Sum.inr (some 0)) ^ 2 +
        (MvPolynomial.C (3 / 4 : ℝ) + MvPolynomial.C ((3 / 4 : ℝ) * a0)) *
          MvPolynomial.X (Sum.inr (some 1)) ^ 2) +
      ((MvPolynomial.C (3 / 4 : ℝ) - MvPolynomial.C ((3 / 4 : ℝ) * a1)) *
          MvPolynomial.X (Sum.inr (some 2)) ^ 2 +
        (MvPolynomial.C (3 / 4 : ℝ) + MvPolynomial.C ((3 / 4 : ℝ) * a1)) *
          MvPolynomial.X (Sum.inr (some 3)) ^ 2) := by dsimp only [s, q, rPoly]; ring
  rw [hring, hcoeff, one_mul]
  have hpair (a : ℝ) (ha : a = 1 ∨ a = -1) (y₀ y₁ : MvPolynomial (Fin 2 ⊕ Option (Fin 4)) ℝ) :
      IsSumSq ((MvPolynomial.C (3 / 4 : ℝ) - MvPolynomial.C ((3 / 4 : ℝ) * a)) * y₀ ^ 2 +
        (MvPolynomial.C (3 / 4 : ℝ) + MvPolynomial.C ((3 / 4 : ℝ) * a)) * y₁ ^ 2) := by
    rcases ha with rfl | rfl
    · have hsub : (MvPolynomial.C (3 / 4 : ℝ) : MvPolynomial (Fin 2 ⊕ Option (Fin 4)) ℝ) -
          MvPolynomial.C ((3 / 4 : ℝ) * 1) = 0 := by norm_num
      have hadd : (MvPolynomial.C (3 / 4 : ℝ) : MvPolynomial (Fin 2 ⊕ Option (Fin 4)) ℝ) +
          MvPolynomial.C ((3 / 4 : ℝ) * 1) = MvPolynomial.C (3 / 2 : ℝ) := by
        rw [mul_one, ← map_add]; norm_num
      rw [hsub, hadd, zero_mul, zero_add]; exact isSumSq_three_halves_mul_sq y₁
    · have hsub : (MvPolynomial.C (3 / 4 : ℝ) : MvPolynomial (Fin 2 ⊕ Option (Fin 4)) ℝ) -
          MvPolynomial.C ((3 / 4 : ℝ) * -1) = MvPolynomial.C (3 / 2 : ℝ) := by
        rw [mul_neg_one, map_neg, sub_neg_eq_add, ← map_add]; norm_num
      have hadd : (MvPolynomial.C (3 / 4 : ℝ) : MvPolynomial (Fin 2 ⊕ Option (Fin 4)) ℝ) +
          MvPolynomial.C ((3 / 4 : ℝ) * -1) = 0 := by rw [mul_neg_one, map_neg, add_neg_cancel]
      rw [hsub, hadd, zero_mul, add_zero]; exact isSumSq_three_halves_mul_sq y₀
  have hmain : IsSumSq ((MvPolynomial.X (Sum.inr none) :
      MvPolynomial (Fin 2 ⊕ Option (Fin 4)) ℝ) ^ 2) := by rw [sq]; exact IsSumSq.mul_self _
  exact IsSumSq.add (IsSumSq.add hmain (hpair a0 ha0 _ _)) (hpair a1 ha1 _ _)

/-- **Non-degenerate planar SOS verification witness** (`n_x = 2`, `n_u = 2`, `m = 4`, `N_h = 4`,
`K = 4`): for the 2D single integrator $\dot{x} = u$ on `[-1, 1]^2` with four linear CBFs
$h_p(x) = \pm x_0 \pm x_1 - 3$ and rotated-square unsafe region
$\mathcal{X}_u = \{x \mid |x_0| + |x_1| \le 2.9\}$, both the Strategy II and Strategy I SOS
programs are feasible for `(κ, ε_cbf, ε_u) = (1, 1/2, 1/4)`, the validity SOS program certifies
`Disjoint (polyUnionSafeSet hPoly) (unsafePolySet lPoly)`, each barrier is an `IsLinearCBF` and an
`IsCBF`, and `(unsafePolySet lPoly)ᶜ` strictly contains `polyUnionSafeSet hPoly`. -/
theorem exists_motivating_example_sos_witness :
    ∃ (fPoly : Fin 2 → MvPolynomial (Fin 2) ℝ)
      (GPoly : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℝ))
      (A : Matrix (Fin 4) (Fin 2) ℝ) (c : Fin 4 → ℝ)
      (hPoly : Fin 4 → MvPolynomial (Fin 2) ℝ) (lPoly : Fin 4 → MvPolynomial (Fin 2) ℝ),
      IsCompact (polyhedralControlSet A c) ∧ (polyUnionSafeSet hPoly).Nonempty ∧
      (unsafePolySet lPoly).Nonempty ∧ ((unsafePolySet lPoly)ᶜ \ polyUnionSafeSet hPoly).Nonempty ∧
      (∀ p : Fin 4, IsVerif2SOSFeasible fPoly GPoly A c hPoly 1 (1 / 2) (1 / 4) p) ∧
      (∀ N : Finset (Fin 4), N.Nonempty →
        IsEmptyCellSOSFeasible hPoly N ∨
          IsT3SOSFeasible fPoly GPoly A c hPoly 1 (1 / 2) (1 / 4) N) ∧
      (∀ p : Fin 4, IsValiditySOSFeasible hPoly lPoly p) ∧
      VerifProblem2 fPoly GPoly A c hPoly 1 (1 / 2) (1 / 4) ∧
      VerifProblem1 fPoly GPoly A c hPoly 1 (1 / 2) (1 / 4) ∧
      Disjoint (polyUnionSafeSet hPoly) (unsafePolySet lPoly) ∧
      (∀ p : Fin 4,
        IsLinearCBF (fun y i ↦ MvPolynomial.eval y (fPoly i))
          (fun y ↦ GPoly.map (MvPolynomial.eval y)) (polyhedralControlSet A c)
          (fun y ↦ MvPolynomial.eval y (hPoly p)) 1 ∧
        IsCBF (fun y i ↦ MvPolynomial.eval y (fPoly i))
          (fun y ↦ GPoly.map (MvPolynomial.eval y)) (polyhedralControlSet A c)
          (fun y ↦ MvPolynomial.eval y (hPoly p))) := by
  let fPoly : Fin 2 → MvPolynomial (Fin 2) ℝ := fun _ ↦ 0
  let GPoly : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℝ) := 1
  let c : Fin 4 → ℝ := fun _ ↦ 1
  let a0 : Fin 4 → ℝ | 0 => -1 | 1 => 1 | 2 => 1 | 3 => -1
  let a1 : Fin 4 → ℝ | 0 => 1 | 1 => 1 | 2 => -1 | 3 => -1
  let hPoly : Fin 4 → MvPolynomial (Fin 2) ℝ :=
    fun p ↦ MvPolynomial.C (a0 p) * MvPolynomial.X 0 + MvPolynomial.C (a1 p) * MvPolynomial.X 1 - 3
  let lPoly : Fin 4 → MvPolynomial (Fin 2) ℝ := fun p ↦
    MvPolynomial.C (a0 p) * MvPolynomial.X 0 + MvPolynomial.C (a1 p) * MvPolynomial.X 1 -
      MvPolynomial.C (29 / 10 : ℝ)
  have hbox : polyhedralControlSet planarBoxMat c = Icc (-1 : Fin 2 → ℝ) 1 := by
    ext u; rw [mem_polyhedralControlSet_iff, mem_Icc]; simp_rw [Pi.le_def]
    simp only [Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff, and_true, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, planarBoxMat, c, Matrix.of_apply, Pi.neg_apply, Pi.one_apply]
    norm_num
    exact ⟨fun ⟨h0, h1, h2, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
      fun ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
  have hU_compact : IsCompact (polyhedralControlSet planarBoxMat c) := hbox ▸ isCompact_Icc
  have hXc_ne : (polyUnionSafeSet hPoly).Nonempty :=
    ⟨![3, 0], mem_polyUnionSafeSet_iff.mpr ⟨2, by simp [hPoly, a0, a1]⟩⟩
  have hXu_ne : (unsafePolySet lPoly).Nonempty := ⟨0, mem_unsafePolySet_iff.mpr fun k ↦ by
    simp only [lPoly, map_sub, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Pi.zero_apply, mul_zero, add_zero, zero_sub]; norm_num⟩
  have hgap_ne : ((unsafePolySet lPoly)ᶜ \ polyUnionSafeSet hPoly).Nonempty := by
    refine ⟨![59 / 20, 0], ?_, ?_⟩
    · simp only [mem_compl_iff, mem_unsafePolySet_iff, not_forall, not_le]; refine ⟨2, ?_⟩
      simp only [lPoly, a0, a1, map_sub, map_add, map_mul, MvPolynomial.eval_C,
        MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
    · simp only [mem_polyUnionSafeSet_iff, not_exists, not_le]; intro p
      fin_cases p <;> simp [hPoly, a0, a1, Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
  have hverif2 : ∀ p : Fin 4,
      IsVerif2SOSFeasible fPoly GPoly planarBoxMat c hPoly 1 (1 / 2) (1 / 4) p := fun p ↦ by
    obtain ⟨s, q, rPoly, hs, hsos⟩ := planar_four_cbf_verif2_sos (a0 p) (a1 p)
      (by fin_cases p <;> simp [a0]) (by fin_cases p <;> simp [a1])
    exact ⟨s, q, rPoly, hs, by simpa [hPoly] using hsos⟩
  have hstrat1 : ∀ N : Finset (Fin 4), N.Nonempty →
      IsEmptyCellSOSFeasible hPoly N ∨
        IsT3SOSFeasible fPoly GPoly planarBoxMat c hPoly 1 (1 / 2) (1 / 4) N := fun N hN ↦ by
    by_cases h02 : (0 : Fin 4) ∈ N ∧ (2 : Fin 4) ∈ N
    · left
      let s : {p : Fin 4 // p ∈ N} → MvPolynomial (Fin 2 ⊕ {p' : Fin 4 // p' ∉ N}) ℝ :=
        fun p ↦ if p.1 = 0 ∨ p.1 = 2 then 1 else 0
      refine ⟨s, fun _ ↦ 0, fun p ↦ by by_cases hp : p.1 = 0 ∨ p.1 = 2 <;> simp [s, hp], ?_⟩
      let p0 : {p : Fin 4 // p ∈ N} := ⟨0, h02.1⟩
      let p2 : {p : Fin 4 // p ∈ N} := ⟨2, h02.2⟩
      have hpair_sum : ∑ p : {p : Fin 4 // p ∈ N}, s p * liftLeftPoly (hPoly p.1) =
          liftLeftPoly (hPoly 0) + liftLeftPoly (hPoly 2) := by
        rw [← Finset.sum_sdiff (Finset.subset_univ ({p0, p2} : Finset {p : Fin 4 // p ∈ N}))]
        have hrest : ∑ p ∈ Finset.univ \ ({p0, p2} : Finset {p : Fin 4 // p ∈ N}),
            s p * liftLeftPoly (hPoly p.1) = 0 := Finset.sum_eq_zero fun p hp ↦ by
          have hnot : p ≠ p0 ∧ p ≠ p2 := by
            simpa [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] using hp
          simp [s, show p.1 ≠ 0 from fun h ↦ hnot.1 (Subtype.ext h),
            show p.1 ≠ 2 from fun h ↦ hnot.2 (Subtype.ext h)]
        rw [hrest, zero_add, Finset.sum_pair (by simp [p0, p2])]; simp [s, p0, p2]
      have hsum_neg6 : liftLeftPoly (β := {p' : Fin 4 // p' ∉ N}) (hPoly 0) +
          liftLeftPoly (hPoly 2) = -6 := by
        simp only [hPoly, a0, a1, liftLeftPoly_def, map_sub, map_add, map_mul,
          MvPolynomial.rename_C, map_ofNat]; norm_num; ring
      have hcert_five : emptyCellSOSPoly hPoly N s (fun _ ↦ 0) = 5 := by
        rw [emptyCellSOSPoly_def, hpair_sum, hsum_neg6]
        simp only [zero_mul, Finset.sum_const_zero, sub_zero]; norm_num
      rw [hcert_five]; exact isSumSq_five
    · exact Or.inr (let ⟨p₀, hp₀⟩ := hN
        isT3SOSFeasible_of_exists_mem_isVerif2SOSFeasible ⟨p₀, hp₀, hverif2 p₀⟩)
  have hvalid : ∀ p : Fin 4, IsValiditySOSFeasible hPoly lPoly p := fun p ↦ by
    let s_l : Fin 4 → MvPolynomial (Fin 2) ℝ := fun k ↦ if k = p then 10 else 0
    refine ⟨10, s_l, isSumSq_ten,
      fun k ↦ by by_cases hk : k = p <;> simp [s_l, hk, isSumSq_ten], ?_⟩
    have hsum_l : ∑ k : Fin 4, s_l k * lPoly k = 10 * lPoly p := by
      rw [Finset.sum_eq_single p (fun k _ hkp ↦ by simp [s_l, hkp])
        (fun h ↦ False.elim (h (Finset.mem_univ p)))]; simp [s_l]
    have h29 : MvPolynomial.C (29 / 10 : ℝ) * (10 : MvPolynomial (Fin 2) ℝ) = 29 := by
      rw [(map_ofNat MvPolynomial.C 10).symm, ← map_mul]; simp [map_ofNat]
    have hzero : validitySOSPoly (hPoly p) lPoly 10 s_l = 0 := by
      rw [validitySOSPoly_def, hsum_l]; simp only [hPoly, lPoly]
      calc (-1 : MvPolynomial (Fin 2) ℝ) -
            10 * (MvPolynomial.C (a0 p) * MvPolynomial.X 0 +
              MvPolynomial.C (a1 p) * MvPolynomial.X 1 - 3) +
            10 * (MvPolynomial.C (a0 p) * MvPolynomial.X 0 +
              MvPolynomial.C (a1 p) * MvPolynomial.X 1 - MvPolynomial.C (29 / 10 : ℝ))
          = 29 - MvPolynomial.C (29 / 10 : ℝ) * 10 := by ring
        _ = 0 := by rw [h29, sub_self]
    rw [hzero]; exact IsSumSq.zero
  have hvp2 := verifProblem2_of_sos hverif2
  have hlincbf := isLinearCBF_of_verifProblem2 one_pos (by norm_num) (by norm_num) hvp2
  exact ⟨fPoly, GPoly, planarBoxMat, c, hPoly, lPoly, hU_compact, hXc_ne, hXu_ne, hgap_ne,
    hverif2, hstrat1, hvalid, hvp2, verifProblem1_of_verifProblem2 hvp2,
    disjoint_unsafe_of_sos_validity hvalid, fun p ↦ ⟨hlincbf p, (hlincbf p).isCBF hU_compact⟩⟩

end PlanarWitness

end Papers.arxiv_2606_07892
