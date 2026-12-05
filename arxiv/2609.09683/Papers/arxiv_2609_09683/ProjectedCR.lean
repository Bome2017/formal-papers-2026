module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Smee, Fred Roosta, "Primal-Dual
   Inexact Newton-MR for Nonconvex Optimization with Equality Constraints", arXiv:2609.09683,
   https://arxiv.org/abs/2609.09683v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09683.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Projected Conjugate Residual Drivers, Termination Blocks, and Shared Helpers

Formalization of Algorithm 1 (`alg:conjugate residual`), Direct Termination Block (`term:direct`),
Indirect Termination Block (`term:indirect`), the indirect tangent descent lemma
(`lemma:indirect case descent of tangent component`), matrix-free primitive-vector implementation
identities from Appendix B (`apx:CR algorithm details`), plus shared telescoping-sum and
nonconvex `Fin 3` benchmark helpers from Oscar Smee and Fred Roosta, *Primal-Dual Inexact
Newton-MR for Nonconvex Optimization with Equality Constraints* (`arXiv:2609.09683v1`).

## Main declarations

- **Appendix B primitive-vector correspondence**: `projCRPrim_inner_r_Hr`,
  `projCRPrim_inner_r_r`, `projCRPrim_inner_Hr_Hr`, `projCRPrim_inner_r_add_g`,
  `projCRPrim_toEuclideanLin_d`, `projCRPrim_toEuclideanLin_r`.
- **Direct Projected CR driver (Algorithm 1 + Termination Block 1)**: `IsDirectCRTerm`,
  `exists_isDirectCRTerm`, `projectedCRDirectSteps`, `projectedCRDirect`,
  `projectedCRDirect_mem_range`, `projectedCRDirect_eq_prim`, `projectedCRDirect_spec`,
  `projectedCRDirect_ker_spec`, `projectedCRDirect_of_gbar_eq_zero`.
- **Indirect Projected CR driver (Algorithm 1 + Termination Block 2)**: `IsIndirectCRTerm`,
  `exists_isIndirectCRTerm`, `projectedCRIndirectSteps`, `projectedCRIndirect`,
  `projectedCRIndirect_mem_range`, `projectedCRIndirect_eq_prim`, `projectedCRIndirect_spec`,
  `projectedCRIndirect_of_gbar_eq_zero`.
- **Shared telescoping & nonconvex `Fin 3` model**: `sum_merit_diff_div_ge_telescope`, `fin3Obj`,
  `fin3Con`, `fin3Ball`, `fin3Obj_grad`, `fin3Con_jacobian`, `fin3_isJacobianRegularOn`,
  `fin3_isBasicRegularity`.

## Source correspondence

- Section 2.2, Section 3.1:
  `IsDirectCRTerm`, `projectedCRDirectSteps`, `projectedCRDirect`, `projectedCRDirect_spec`,
  `projectedCRDirect_ker_spec`.
- Section 3.2, Section 4.2: `sum_merit_diff_div_ge_telescope`.
- Section 4.1, Section 4.2: `IsIndirectCRTerm`, `projectedCRIndirectSteps`, `projectedCRIndirect`,
  `projectedCRIndirect_spec`.
- Appendix B: `projCRPrim_inner_r_Hr`,
  `projCRPrim_inner_r_r`, `projCRPrim_inner_Hr_Hr`, `projCRPrim_inner_r_add_g`,
  `projCRPrim_toEuclideanLin_d`, `projCRPrim_toEuclideanLin_r`,
  `projectedCRDirect_eq_prim`, `projectedCRIndirect_eq_prim`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Metric Set
open scoped BigOperators Gradient InnerProductSpace Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2609_09683

/-! ### 1. Appendix B: Primitive-Vector Implementation Identities -/

section AppendixB

variable {d k : ℕ}

private lemma inner_proj_eq_inner_transpose (Z : Matrix (Fin d) (Fin k) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    let P := Z * Zᵀ
    ⟪u, P.toEuclideanLin v⟫_ℝ = ⟪Zᵀ.toEuclideanLin u, Zᵀ.toEuclideanLin v⟫_ℝ := by
  intro P
  have hP : P.toEuclideanLin v = Z.toEuclideanLin (Zᵀ.toEuclideanLin v) := by
    apply WithLp.ofLp_injective 2; simp [P, Matrix.mulVec_mulVec]
  rw [hP, ← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma proj_toEuclideanLin_eq_lift (Z : Matrix (Fin d) (Fin k) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    (Z * Zᵀ).toEuclideanLin u = Z.toEuclideanLin (Zᵀ.toEuclideanLin u) := by
  apply WithLp.ofLp_injective 2; simp [Matrix.mulVec_mulVec]

/-- Primitive-vector curvature inner product identity:
$\langle \tilde{r}^{(t)}, P \tilde{H}_r^{(t)} \rangle =
\langle \bar{r}^{(t)}, \bar{H} \bar{r}^{(t)} \rangle$. -/
theorem projCRPrim_inner_r_Hr (H : Matrix (Fin d) (Fin d) ℝ) (Z : Matrix (Fin d) (Fin k) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    let P := Z * Zᵀ; let Hbar := Zᵀ * H * Z; let gbar := Zᵀ.toEuclideanLin g
    let s := Matrix.projCRPrimState H P g t; let red := Matrix.crState Hbar gbar t
    ⟪s.r, P.toEuclideanLin s.Hr⟫_ℝ = ⟪red.r, Hbar.toEuclideanLin red.r⟫_ℝ := by
  intro P Hbar gbar s red
  have h := Matrix.projCRPrimState_eq_crState H Z g t
  dsimp only at h
  rw [inner_proj_eq_inner_transpose Z, h.2.1, h.2.2.2.1]

/-- Primitive-vector residual norm-squared identity:
$\langle \tilde{r}^{(t)}, P \tilde{r}^{(t)} \rangle = \|\bar{r}^{(t)}\|_2^2$. -/
theorem projCRPrim_inner_r_r (H : Matrix (Fin d) (Fin d) ℝ) (Z : Matrix (Fin d) (Fin k) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    let P := Z * Zᵀ; let Hbar := Zᵀ * H * Z; let gbar := Zᵀ.toEuclideanLin g
    let s := Matrix.projCRPrimState H P g t; let red := Matrix.crState Hbar gbar t
    ⟪s.r, P.toEuclideanLin s.r⟫_ℝ = ‖red.r‖ ^ 2 := by
  intro P Hbar gbar s red
  have h := Matrix.projCRPrimState_eq_crState H Z g t
  dsimp only at h
  rw [inner_proj_eq_inner_transpose Z, h.2.1, real_inner_self_eq_norm_sq]

/-- Primitive-vector residual Hessian norm-squared identity:
$\langle \tilde{H}_r^{(t)}, P \tilde{H}_r^{(t)} \rangle = \|\bar{H} \bar{r}^{(t)}\|_2^2$. -/
theorem projCRPrim_inner_Hr_Hr (H : Matrix (Fin d) (Fin d) ℝ) (Z : Matrix (Fin d) (Fin k) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    let P := Z * Zᵀ; let Hbar := Zᵀ * H * Z; let gbar := Zᵀ.toEuclideanLin g
    let s := Matrix.projCRPrimState H P g t; let red := Matrix.crState Hbar gbar t
    ⟪s.Hr, P.toEuclideanLin s.Hr⟫_ℝ = ‖Hbar.toEuclideanLin red.r‖ ^ 2 := by
  intro P Hbar gbar s red
  have h := Matrix.projCRPrimState_eq_crState H Z g t
  dsimp only at h
  rw [inner_proj_eq_inner_transpose Z, h.2.2.2.1, real_inner_self_eq_norm_sq]

/-- Primitive-vector normal-equation term identity:
$\langle \tilde{r}^{(t)} + g, P (\tilde{r}^{(t)} + g) \rangle = \|\bar{H} \bar{d}^{(t)}\|_2^2$. -/
theorem projCRPrim_inner_r_add_g (H : Matrix (Fin d) (Fin d) ℝ) (Z : Matrix (Fin d) (Fin k) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    let P := Z * Zᵀ; let Hbar := Zᵀ * H * Z; let gbar := Zᵀ.toEuclideanLin g
    let s := Matrix.projCRPrimState H P g t; let red := Matrix.crState Hbar gbar t
    ⟪s.r + g, P.toEuclideanLin (s.r + g)⟫_ℝ = ‖Hbar.toEuclideanLin red.d‖ ^ 2 := by
  intro P Hbar gbar s red
  have h := Matrix.projCRPrimState_eq_crState H Z g t
  dsimp only at h
  have hreq : (Matrix.crState Hbar gbar t).r =
      -(Hbar.toEuclideanLin (Matrix.crState Hbar gbar t).d + gbar) :=
    Matrix.crState_r_eq Hbar gbar t
  have hsum : (Matrix.crState Hbar gbar t).r + gbar =
      -Hbar.toEuclideanLin (Matrix.crState Hbar gbar t).d := by
    rw [hreq]; abel
  have hHd : Hbar.toEuclideanLin red.d = -(Zᵀ.toEuclideanLin (s.r + g)) := by
    rw [map_add, h.2.1]
    change Hbar.toEuclideanLin (Matrix.crState Hbar gbar t).d =
      -((Matrix.crState Hbar gbar t).r + gbar)
    rw [hsum, neg_neg]
  rw [inner_proj_eq_inner_transpose Z, ← real_inner_self_eq_norm_sq, hHd, inner_neg_left,
    inner_neg_right, neg_neg, real_inner_self_eq_norm_sq]

/-- Primitive-vector iterate recovery (`FLAG = SOL`): $P \tilde{d}^{(t)} = Z \bar{d}^{(t)}$. -/
theorem projCRPrim_toEuclideanLin_d (H : Matrix (Fin d) (Fin d) ℝ) (Z : Matrix (Fin d) (Fin k) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    let P := Z * Zᵀ; let Hbar := Zᵀ * H * Z; let gbar := Zᵀ.toEuclideanLin g
    P.toEuclideanLin (Matrix.projCRPrimState H P g t).d =
      Z.toEuclideanLin (Matrix.crState Hbar gbar t).d := by
  intro P Hbar gbar
  have h := Matrix.projCRPrimState_eq_crState H Z g t
  dsimp only at h
  have hP : P.toEuclideanLin (Matrix.projCRPrimState H P g t).d =
      Z.toEuclideanLin (Zᵀ.toEuclideanLin (Matrix.projCRPrimState H P g t).d) := by
    apply WithLp.ofLp_injective 2; simp [P, Matrix.mulVec_mulVec]
  rw [hP, h.1]

/-- Primitive-vector residual recovery (`FLAG = LPC`): $P \tilde{r}^{(t)} = Z \bar{r}^{(t)}$. -/
theorem projCRPrim_toEuclideanLin_r (H : Matrix (Fin d) (Fin d) ℝ) (Z : Matrix (Fin d) (Fin k) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    let P := Z * Zᵀ; let Hbar := Zᵀ * H * Z; let gbar := Zᵀ.toEuclideanLin g
    P.toEuclideanLin (Matrix.projCRPrimState H P g t).r =
      Z.toEuclideanLin (Matrix.crState Hbar gbar t).r := by
  intro P Hbar gbar
  have h := Matrix.projCRPrimState_eq_crState H Z g t
  dsimp only at h
  have hP : P.toEuclideanLin (Matrix.projCRPrimState H P g t).r =
      Z.toEuclideanLin (Zᵀ.toEuclideanLin (Matrix.projCRPrimState H P g t).r) := by
    apply WithLp.ofLp_injective 2; simp [P, Matrix.mulVec_mulVec]
  rw [hP, h.2.1]

end AppendixB

/-! ### 2. Algorithm 1 with Direct Termination Block (`term:direct`) -/

section DirectProjectedCR

variable {d k : ℕ}

/-- Direct termination predicate for projected Conjugate Residual at iteration `t`: at `t = 0`,
checks the limited-positive-curvature (LPC) threshold; at `t ≥ 1`, checks the tangent
normal-equation residual tolerance followed by the LPC threshold. -/
def IsDirectCRTerm (d : ℕ) (Hbar : Matrix (Fin k) (Fin k) ℝ)
    (gbar : EuclideanSpace ℝ (Fin k)) (sigma tau_tan : ℝ) (t : ℕ) : Prop :=
  let st := Matrix.crState Hbar gbar t
  if t = 0 then
    ⟪st.r, Hbar.toEuclideanLin st.r⟫_ℝ ≤ ((d : ℝ) + 1) * sigma * ‖st.r‖ ^ 2
  else
    ‖Hbar.toEuclideanLin st.r‖ ≤ tau_tan * ‖Hbar.toEuclideanLin st.d‖ ∨
      ⟪st.r, Hbar.toEuclideanLin st.r⟫_ℝ ≤ ((d : ℝ) + 1) * sigma * ‖st.r‖ ^ 2

/-- Definitional unfolding of `IsDirectCRTerm`. -/
theorem isDirectCRTerm_def (d : ℕ) (Hbar : Matrix (Fin k) (Fin k) ℝ)
    (gbar : EuclideanSpace ℝ (Fin k)) (sigma tau_tan : ℝ) (t : ℕ) :
    IsDirectCRTerm d Hbar gbar sigma tau_tan t =
      (let st := Matrix.crState Hbar gbar t
      if t = 0 then
        ⟪st.r, Hbar.toEuclideanLin st.r⟫_ℝ ≤ ((d : ℝ) + 1) * sigma * ‖st.r‖ ^ 2
      else
        ‖Hbar.toEuclideanLin st.r‖ ≤ tau_tan * ‖Hbar.toEuclideanLin st.d‖ ∨
          ⟪st.r, Hbar.toEuclideanLin st.r⟫_ℝ ≤ ((d : ℝ) + 1) * sigma * ‖st.r‖ ^ 2) := rfl

/-- Characterization of `IsDirectCRTerm` at `t = 0`. -/
@[simp, grind =] theorem isDirectCRTerm_zero (d : ℕ) (Hbar : Matrix (Fin k) (Fin k) ℝ)
    (gbar : EuclideanSpace ℝ (Fin k)) (sigma tau_tan : ℝ) :
    IsDirectCRTerm d Hbar gbar sigma tau_tan 0 ↔
      ⟪(Matrix.crState Hbar gbar 0).r,
          Hbar.toEuclideanLin (Matrix.crState Hbar gbar 0).r⟫_ℝ ≤
        ((d : ℝ) + 1) * sigma * ‖(Matrix.crState Hbar gbar 0).r‖ ^ 2 := by
  simp [IsDirectCRTerm]

/-- Characterization of `IsDirectCRTerm` at `t + 1`. -/
@[simp, grind =] theorem isDirectCRTerm_succ (d : ℕ) (Hbar : Matrix (Fin k) (Fin k) ℝ)
    (gbar : EuclideanSpace ℝ (Fin k)) (sigma tau_tan : ℝ) (t : ℕ) :
    IsDirectCRTerm d Hbar gbar sigma tau_tan (t + 1) ↔
      ‖Hbar.toEuclideanLin (Matrix.crState Hbar gbar (t + 1)).r‖ ≤
          tau_tan * ‖Hbar.toEuclideanLin (Matrix.crState Hbar gbar (t + 1)).d‖ ∨
        ⟪(Matrix.crState Hbar gbar (t + 1)).r,
            Hbar.toEuclideanLin (Matrix.crState Hbar gbar (t + 1)).r⟫_ℝ ≤
          ((d : ℝ) + 1) * sigma * ‖(Matrix.crState Hbar gbar (t + 1)).r‖ ^ 2 := by
  simp [IsDirectCRTerm]

/-- Finite termination of direct projected Conjugate Residual in at most `k` iterations. -/
theorem exists_isDirectCRTerm {Hbar : Matrix (Fin k) (Fin k) ℝ} (hH : Hbar.IsHermitian)
    (gbar : EuclideanSpace ℝ (Fin k)) {sigma : ℝ} (hsigma : 0 ≤ sigma) (tau_tan : ℝ) :
    ∃ t ≤ k, IsDirectCRTerm d Hbar gbar sigma tau_tan t := by
  obtain ⟨m, hm_le, hm_eq, -⟩ := Matrix.exists_crState_inner_eq_zero_le_card hH gbar
  refine ⟨m, hm_le.trans_eq (Fintype.card_fin k), ?_⟩
  have hrhs : 0 ≤ ((d : ℝ) + 1) * sigma * ‖(Matrix.crState Hbar gbar m).r‖ ^ 2 := by positivity
  cases m with
  | zero => rw [isDirectCRTerm_zero, hm_eq]; exact hrhs
  | succ t => rw [isDirectCRTerm_succ, hm_eq]; exact Or.inr hrhs

/-- Stopping iteration index of direct projected Conjugate Residual. -/
noncomputable def projectedCRDirectSteps (H : Matrix (Fin d) (Fin d) ℝ)
    (Z : Matrix (Fin d) (Fin k) ℝ) (g : EuclideanSpace ℝ (Fin d)) (sigma tau_tan : ℝ) : ℕ := by
  classical
  exact if h : ∃ t : ℕ, IsDirectCRTerm d (Zᵀ * H * Z) (Zᵀ.toEuclideanLin g) sigma tau_tan t
    then Nat.find h else 0

/-- Definitional unfolding of `projectedCRDirectSteps`. -/
theorem projectedCRDirectSteps_def (H : Matrix (Fin d) (Fin d) ℝ)
    (Z : Matrix (Fin d) (Fin k) ℝ) (g : EuclideanSpace ℝ (Fin d)) (sigma tau_tan : ℝ) :
    projectedCRDirectSteps H Z g sigma tau_tan = by
      classical
      exact if h : ∃ t : ℕ,
          IsDirectCRTerm d (Zᵀ * H * Z) (Zᵀ.toEuclideanLin g) sigma tau_tan t
        then Nat.find h else 0 := rfl

/-- Direction and termination flag returned by direct projected Conjugate Residual. -/
noncomputable def projectedCRDirect (H : Matrix (Fin d) (Fin d) ℝ)
    (Z : Matrix (Fin d) (Fin k) ℝ) (g : EuclideanSpace ℝ (Fin d)) (sigma tau_tan : ℝ) :
    EuclideanSpace ℝ (Fin d) × Matrix.ProjCRFlag := by
  classical
  let Hbar := Zᵀ * H * Z
  let gbar := Zᵀ.toEuclideanLin g
  let t := projectedCRDirectSteps H Z g sigma tau_tan
  let st := Matrix.crState Hbar gbar t
  exact if t = 0 then (Z.toEuclideanLin st.r, Matrix.ProjCRFlag.LPC)
    else if ‖Hbar.toEuclideanLin st.r‖ ≤ tau_tan * ‖Hbar.toEuclideanLin st.d‖ then
      (Z.toEuclideanLin st.d, Matrix.ProjCRFlag.SOL)
    else (Z.toEuclideanLin st.r, Matrix.ProjCRFlag.LPC)

/-- Definitional unfolding of `projectedCRDirect`. -/
theorem projectedCRDirect_def (H : Matrix (Fin d) (Fin d) ℝ) (Z : Matrix (Fin d) (Fin k) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (sigma tau_tan : ℝ) :
    projectedCRDirect H Z g sigma tau_tan = by
      classical
      let Hbar := Zᵀ * H * Z
      let gbar := Zᵀ.toEuclideanLin g
      let t := projectedCRDirectSteps H Z g sigma tau_tan
      let st := Matrix.crState Hbar gbar t
      exact if t = 0 then (Z.toEuclideanLin st.r, Matrix.ProjCRFlag.LPC)
        else if ‖Hbar.toEuclideanLin st.r‖ ≤ tau_tan * ‖Hbar.toEuclideanLin st.d‖ then
          (Z.toEuclideanLin st.d, Matrix.ProjCRFlag.SOL)
        else (Z.toEuclideanLin st.r, Matrix.ProjCRFlag.LPC) := rfl

private lemma projectedCRDirectSteps_le {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian)
    (Z : Matrix (Fin d) (Fin k) ℝ) (g : EuclideanSpace ℝ (Fin d))
    {sigma : ℝ} (hsigma : 0 ≤ sigma) (tau_tan : ℝ) :
    projectedCRDirectSteps H Z g sigma tau_tan ≤ k ∧
      ∀ i < projectedCRDirectSteps H Z g sigma tau_tan,
        ¬ IsDirectCRTerm d (Zᵀ * H * Z) (Zᵀ.toEuclideanLin g) sigma tau_tan i := by
  classical
  let Hbar := Zᵀ * H * Z
  let gbar := Zᵀ.toEuclideanLin g
  have hHbar_herm : Hbar.IsHermitian := Matrix.isHermitian_projected hH Z
  obtain ⟨m, hm_le, hm⟩ := exists_isDirectCRTerm (d := d) hHbar_herm gbar hsigma tau_tan
  have hex : ∃ t : ℕ, IsDirectCRTerm d Hbar gbar sigma tau_tan t := ⟨m, hm⟩
  have hfind : projectedCRDirectSteps H Z g sigma tau_tan = Nat.find hex := by
    simp only [projectedCRDirectSteps_def, Hbar, gbar, hex, ↓reduceDIte]
  rw [hfind]
  exact ⟨(Nat.find_min' hex hm).trans hm_le, fun i hi ↦ Nat.find_min hex hi⟩

/-- The direction returned by `projectedCRDirect` lies in `range(Z.toEuclideanLin)`. -/
theorem projectedCRDirect_mem_range (H : Matrix (Fin d) (Fin d) ℝ) (Z : Matrix (Fin d) (Fin k) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (sigma tau_tan : ℝ) :
    (projectedCRDirect H Z g sigma tau_tan).1 ∈ LinearMap.range Z.toEuclideanLin := by
  classical
  dsimp only [projectedCRDirect]
  split_ifs <;> exact LinearMap.mem_range.mpr ⟨_, rfl⟩

private lemma sol_branch_bounds {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian)
    {Z : Matrix (Fin d) (Fin k) ℝ} (hZ : Zᵀ * Z = 1) (g : EuclideanSpace ℝ (Fin d))
    {t s : ℕ} {sigma tau_tan kappa : ℝ} (hsigma : 0 < sigma) (hkappa : 0 < kappa)
    (hHbar_norm : ‖Zᵀ * H * Z‖ ≤ kappa)
    (hlpc : ∀ i ≤ t, ((d : ℝ) + 1) * sigma *
        ‖(Matrix.crState (Zᵀ * H * Z) (Zᵀ.toEuclideanLin g) i).r‖ ^ 2 <
      ⟪(Matrix.crState (Zᵀ * H * Z) (Zᵀ.toEuclideanLin g) i).r,
        (Zᵀ * H * Z).toEuclideanLin
          (Matrix.crState (Zᵀ * H * Z) (Zᵀ.toEuclideanLin g) i).r⟫_ℝ)
    (hs1 : 1 ≤ s) (hst : s ≤ t + 1) :
    let w := Z.toEuclideanLin (Matrix.crState (Zᵀ * H * Z) (Zᵀ.toEuclideanLin g) s).d
    ⟪g, w⟫_ℝ ≤ -(min 1 sigma) * ‖w‖ ^ 2 ∧
      min (sigma / kappa ^ 2) (tau_tan / Real.sqrt (tau_tan ^ 2 + kappa ^ 2)) *
        ‖(Z * Zᵀ).toEuclideanLin g‖ ≤ ‖w‖ := by
  obtain ⟨h1, h2, hlen⟩ := projectedCR_sol_descent_and_norm hH hZ g hsigma hkappa hHbar_norm
    hlpc hs1 hst
  have hgbar_eq : ‖(Z * Zᵀ).toEuclideanLin g‖ = ‖Zᵀ.toEuclideanLin g‖ :=
    (norm_transpose_toEuclideanLin_eq_norm_proj hZ g).symm
  refine ⟨?_, ?_⟩
  · have hsig := h1.trans h2
    nlinarith [min_le_right (1 : ℝ) sigma,
      sq_nonneg ‖Z.toEuclideanLin (Matrix.crState (Zᵀ * H * Z) (Zᵀ.toEuclideanLin g) s).d‖]
  · rw [hgbar_eq]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans hlen

private lemma lpc_branch_bounds {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian)
    {Z : Matrix (Fin d) (Fin k) ℝ} (hZ : Zᵀ * Z = 1) (g : EuclideanSpace ℝ (Fin d))
    {t : ℕ} (sigma : ℝ) {tau_tan kappa : ℝ} (htau : 0 < tau_tan)
    (hHbar_norm : ‖Zᵀ * H * Z‖ ≤ kappa)
    (hcurv : ∀ i < t, ⟪(Matrix.crState (Zᵀ * H * Z) (Zᵀ.toEuclideanLin g) i).r,
      (Zᵀ * H * Z).toEuclideanLin (Matrix.crState (Zᵀ * H * Z) (Zᵀ.toEuclideanLin g) i).r⟫_ℝ ≠ 0)
    (hfail : t = 0 ∨ tau_tan * ‖(Zᵀ * H * Z).toEuclideanLin
          (Matrix.crState (Zᵀ * H * Z) (Zᵀ.toEuclideanLin g) t).d‖ ≤
        ‖(Zᵀ * H * Z).toEuclideanLin
          (Matrix.crState (Zᵀ * H * Z) (Zᵀ.toEuclideanLin g) t).r‖) :
    let w := Z.toEuclideanLin (Matrix.crState (Zᵀ * H * Z) (Zᵀ.toEuclideanLin g) t).r
    ⟪g, w⟫_ℝ ≤ -(min 1 sigma) * ‖w‖ ^ 2 ∧
      min (sigma / kappa ^ 2) (tau_tan / Real.sqrt (tau_tan ^ 2 + kappa ^ 2)) *
        ‖(Z * Zᵀ).toEuclideanLin g‖ ≤ ‖w‖ := by
  obtain ⟨hdesc, hlen⟩ := projectedCR_lpc_descent_and_norm hH hZ g htau hHbar_norm hcurv hfail
  have hgbar_eq : ‖(Z * Zᵀ).toEuclideanLin g‖ = ‖Zᵀ.toEuclideanLin g‖ :=
    (norm_transpose_toEuclideanLin_eq_norm_proj hZ g).symm
  refine ⟨?_, ?_⟩
  · rw [hdesc]
    nlinarith [min_le_left (1 : ℝ) sigma,
      sq_nonneg ‖Z.toEuclideanLin (Matrix.crState (Zᵀ * H * Z) (Zᵀ.toEuclideanLin g) t).r‖]
  · rw [hgbar_eq]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans hlen

/-- When `H` is symmetric and `Z` is orthonormal (`Zᵀ * Z = 1`), `projectedCRDirect` terminates
in at most `k` iterations and returns a direction `w` satisfying the descent and lower step-length
bounds with `gamma_tan = min 1 sigma` and `omega_tan = min (sigma / kappa ^ 2) (tau_tan /
Real.sqrt (tau_tan ^ 2 + kappa ^ 2))`. -/
theorem projectedCRDirect_spec {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian)
    {Z : Matrix (Fin d) (Fin k) ℝ} (hZ : Zᵀ * Z = 1) (g : EuclideanSpace ℝ (Fin d))
    {sigma tau_tan kappa : ℝ} (hsigma : 0 < sigma) (htau : 0 < tau_tan) (hkappa : 0 < kappa)
    (hH_norm : ‖H‖ ≤ kappa) :
    let out := projectedCRDirect H Z g sigma tau_tan
    let gamma_tan := min 1 sigma
    let omega_tan := min (sigma / kappa ^ 2) (tau_tan / Real.sqrt (tau_tan ^ 2 + kappa ^ 2))
    projectedCRDirectSteps H Z g sigma tau_tan ≤ k ∧
      out.1 ∈ LinearMap.range Z.toEuclideanLin ∧
      ⟪g, out.1⟫_ℝ ≤ -gamma_tan * ‖out.1‖ ^ 2 ∧
      omega_tan * ‖(Z * Zᵀ).toEuclideanLin g‖ ≤ ‖out.1‖ := by
  classical
  let Hbar := Zᵀ * H * Z
  let gbar := Zᵀ.toEuclideanLin g
  have hHbar_norm : ‖Hbar‖ ≤ kappa := (Matrix.l2_opNorm_projected_le H hZ).trans hH_norm
  obtain ⟨htStar_le, hmin⟩ := projectedCRDirectSteps_le hH Z g hsigma.le tau_tan
  have hcurv_prev : ∀ i < projectedCRDirectSteps H Z g sigma tau_tan,
      ((d : ℝ) + 1) * sigma * ‖(Matrix.crState Hbar gbar i).r‖ ^ 2 <
        ⟪(Matrix.crState Hbar gbar i).r,
          Hbar.toEuclideanLin (Matrix.crState Hbar gbar i).r⟫_ℝ := fun i hi ↦ by
    have hni := hmin i hi
    cases i with
    | zero => rw [isDirectCRTerm_zero] at hni; exact lt_of_not_ge hni
    | succ j =>
      rw [isDirectCRTerm_succ, not_or] at hni
      exact lt_of_not_ge hni.2
  refine ⟨htStar_le, projectedCRDirect_mem_range H Z g sigma tau_tan, ?_⟩
  cases ht : projectedCRDirectSteps H Z g sigma tau_tan with
  | zero =>
    have hout : (projectedCRDirect H Z g sigma tau_tan).1 =
        Z.toEuclideanLin (Matrix.crState Hbar gbar 0).r := by
      rw [projectedCRDirect_def]; dsimp only
      rw [ht, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    rw [hout]
    exact lpc_branch_bounds hH hZ g sigma htau hHbar_norm (fun i hi ↦ by omega) (Or.inl rfl)
  | succ m =>
    have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
    by_cases hsol : ‖Hbar.toEuclideanLin (Matrix.crState Hbar gbar (m + 1)).r‖ ≤
        tau_tan * ‖Hbar.toEuclideanLin (Matrix.crState Hbar gbar (m + 1)).d‖
    · have hout : (projectedCRDirect H Z g sigma tau_tan).1 =
          Z.toEuclideanLin (Matrix.crState Hbar gbar (m + 1)).d := by
        rw [projectedCRDirect_def]; dsimp only
        rw [ht, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
          ite_eq_left_iff.mpr fun h ↦ absurd hsol h]
      rw [hout]
      exact sol_branch_bounds hH hZ g hsigma hkappa hHbar_norm
        (fun i hi ↦ hcurv_prev i (ht ▸ (by omega : i < m + 1))) (Nat.le_add_left 1 m) le_rfl
    · have hout : (projectedCRDirect H Z g sigma tau_tan).1 =
          Z.toEuclideanLin (Matrix.crState Hbar gbar (m + 1)).r := by
        rw [projectedCRDirect_def]; dsimp only
        rw [ht, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
          ite_eq_right_iff.mpr fun h ↦ absurd h hsol]
      have hcurv : ∀ i < m + 1, ⟪(Matrix.crState Hbar gbar i).r,
          Hbar.toEuclideanLin (Matrix.crState Hbar gbar i).r⟫_ℝ ≠ 0 := fun i hi ↦ by
        have hlt := hcurv_prev i (ht ▸ hi)
        have hnn : 0 ≤ ((d : ℝ) + 1) * sigma * ‖(Matrix.crState Hbar gbar i).r‖ ^ 2 := by
          positivity
        exact (lt_of_le_of_lt hnn hlt).ne'
      rw [hout]
      exact lpc_branch_bounds hH hZ g sigma htau hHbar_norm hcurv (Or.inr (not_le.mp hsol).le)

/-- Specialization of `projectedCRDirect_spec` when `Z * Zᵀ = Optimization.kerProjector J`:
the returned direction `w` lies in `ker(J.toEuclideanLin)` and satisfies the descent and
projected-gradient lower bounds. -/
theorem projectedCRDirect_ker_spec {c_dim : ℕ} (J : Matrix (Fin c_dim) (Fin d) ℝ)
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian) {Z : Matrix (Fin d) (Fin k) ℝ}
    (hZ : Zᵀ * Z = 1) (hP : Z * Zᵀ = Optimization.kerProjector J)
    (g : EuclideanSpace ℝ (Fin d)) {sigma tau_tan kappa : ℝ} (hsigma : 0 < sigma)
    (htau : 0 < tau_tan) (hkappa : 0 < kappa) (hH_norm : ‖H‖ ≤ kappa) :
    let out := projectedCRDirect H Z g sigma tau_tan
    let gamma_tan := min 1 sigma
    let omega_tan := min (sigma / kappa ^ 2) (tau_tan / Real.sqrt (tau_tan ^ 2 + kappa ^ 2))
    out.1 ∈ LinearMap.ker J.toEuclideanLin ∧
      ⟪g, out.1⟫_ℝ ≤ -gamma_tan * ‖out.1‖ ^ 2 ∧
      omega_tan * ‖(Optimization.kerProjector J).toEuclideanLin g‖ ≤ ‖out.1‖ := by
  obtain ⟨_, hmem, hdesc, hlen⟩ := projectedCRDirect_spec hH hZ g hsigma htau hkappa hH_norm
  refine ⟨?_, hdesc, by rwa [← hP]⟩
  rcases hmem with ⟨u, hu⟩
  have hZu : Z.toEuclideanLin u = (Z * Zᵀ).toEuclideanLin (Z.toEuclideanLin u) := by
    apply WithLp.ofLp_injective 2
    calc Z *ᵥ u.ofLp = (Z * (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ u.ofLp := by rw [Matrix.mul_one]
      _ = (Z * (Zᵀ * Z)) *ᵥ u.ofLp := by rw [hZ]
      _ = ((Z * Zᵀ) * Z) *ᵥ u.ofLp := by rw [Matrix.mul_assoc]
      _ = (Z * Zᵀ) *ᵥ (Z *ᵥ u.ofLp) := (Matrix.mulVec_mulVec _ _ _).symm
  rw [← hu, hZu, hP, Optimization.toEuclideanLin_kerProjector_apply]
  exact Submodule.starProjection_apply_mem _ _

/-- Factorization-free primitive-vector equivalence for `projectedCRDirect`: with $P = Z Z^\top$
and $\tau_{\mathrm{tan}} \ge 0$, all stopping tests (`IsDirectCRTerm`) and lifted iterates
computed from `Matrix.projCRPrimState H P g` (using only $H \cdot$ and $P \cdot$) match reduced
Conjugate Residual. -/
theorem projectedCRDirect_eq_prim (H : Matrix (Fin d) (Fin d) ℝ) (Z : Matrix (Fin d) (Fin k) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (sigma : ℝ) {tau_tan : ℝ} (hτ : 0 ≤ tau_tan) :
    let P := Z * Zᵀ
    let Hbar := Zᵀ * H * Z
    let gbar := Zᵀ.toEuclideanLin g
    let s := fun t ↦ Matrix.projCRPrimState H P g t
    ∀ t : ℕ,
      (t = 0 →
        (⟪(s 0).r, P.toEuclideanLin (s 0).Hr⟫_ℝ ≤
            ((d : ℝ) + 1) * sigma * ⟪(s 0).r, P.toEuclideanLin (s 0).r⟫_ℝ ↔
          IsDirectCRTerm d Hbar gbar sigma tau_tan 0)) ∧
      (1 ≤ t →
        ((⟪(s t).Hr, P.toEuclideanLin (s t).Hr⟫_ℝ ≤
              tau_tan ^ 2 * ⟪(s t).r + g, P.toEuclideanLin ((s t).r + g)⟫_ℝ ∨
            ⟪(s t).r, P.toEuclideanLin (s t).Hr⟫_ℝ ≤
              ((d : ℝ) + 1) * sigma * ⟪(s t).r, P.toEuclideanLin (s t).r⟫_ℝ) ↔
          IsDirectCRTerm d Hbar gbar sigma tau_tan t)) ∧
      (P.toEuclideanLin (s t).d = Z.toEuclideanLin (Matrix.crState Hbar gbar t).d) ∧
      (P.toEuclideanLin (s t).r = Z.toEuclideanLin (Matrix.crState Hbar gbar t).r) := by
  intro P Hbar gbar s t
  have h1 := projCRPrim_inner_r_Hr H Z g t
  have h2 := projCRPrim_inner_r_r H Z g t
  have h3 := projCRPrim_inner_Hr_Hr H Z g t
  have h4 := projCRPrim_inner_r_add_g H Z g t
  have h5 := projCRPrim_toEuclideanLin_d H Z g t
  have h6 := projCRPrim_toEuclideanLin_r H Z g t
  dsimp only at h1 h2 h3 h4 h5 h6
  have hlpc_iff : ⟪(s t).r, P.toEuclideanLin (s t).Hr⟫_ℝ ≤
        ((d : ℝ) + 1) * sigma * ⟪(s t).r, P.toEuclideanLin (s t).r⟫_ℝ ↔
      ⟪(Matrix.crState Hbar gbar t).r,
          Hbar.toEuclideanLin (Matrix.crState Hbar gbar t).r⟫_ℝ ≤
        ((d : ℝ) + 1) * sigma * ‖(Matrix.crState Hbar gbar t).r‖ ^ 2 := by
    rw [h1, h2]
  have hsol_iff : ⟪(s t).Hr, P.toEuclideanLin (s t).Hr⟫_ℝ ≤
        tau_tan ^ 2 * ⟪(s t).r + g, P.toEuclideanLin ((s t).r + g)⟫_ℝ ↔
      ‖Hbar.toEuclideanLin (Matrix.crState Hbar gbar t).r‖ ≤
        tau_tan * ‖Hbar.toEuclideanLin (Matrix.crState Hbar gbar t).d‖ := by
    rw [h3, h4]
    simpa only [mul_pow] using
      sq_le_sq₀ (norm_nonneg _) (mul_nonneg hτ (norm_nonneg _))
  refine ⟨fun ht0 ↦ ?_, fun ht1 ↦ ?_, h5, h6⟩
  · subst ht0
    rw [isDirectCRTerm_zero]
    exact hlpc_iff
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp ht1)
    rw [isDirectCRTerm_succ]
    exact or_congr hsol_iff hlpc_iff

/-- When $Z^\top g = 0$, `projectedCRDirect` stops at $t = 0$ and returns `0`. -/
theorem projectedCRDirect_of_gbar_eq_zero (H : Matrix (Fin d) (Fin d) ℝ)
    (Z : Matrix (Fin d) (Fin k) ℝ) (g : EuclideanSpace ℝ (Fin d)) (sigma tau_tan : ℝ)
    (hg0 : Zᵀ.toEuclideanLin g = 0) :
    (projectedCRDirect H Z g sigma tau_tan).1 = 0 := by
  classical
  let Hbar := Zᵀ * H * Z
  let gbar := Zᵀ.toEuclideanLin g
  have h0 : IsDirectCRTerm d Hbar gbar sigma tau_tan 0 := by
    rw [isDirectCRTerm_zero, Matrix.crState_zero]
    simp [gbar, hg0]
  have hex : ∃ t : ℕ, IsDirectCRTerm d Hbar gbar sigma tau_tan t := ⟨0, h0⟩
  have ht0 : projectedCRDirectSteps H Z g sigma tau_tan = 0 := by
    rw [projectedCRDirectSteps_def]
    split_ifs with h
    · exact (Nat.find_eq_zero h).mpr h0
    · exact absurd hex h
  rw [projectedCRDirect_def]; dsimp only
  rw [ht0]
  simp [hg0, Matrix.crState_zero]

end DirectProjectedCR

/-! ### 3. Algorithm 1 with Indirect Termination Block (`term:indirect`) -/

section IndirectProjectedCR

variable {d c_dim k : ℕ}

/-- Indirect termination predicate for projected Conjugate Residual at iteration `t`: at `t = 0`,
checks the limited-positive-curvature (LPC) threshold; at `t ≥ 1`, checks the null-space
backtracking safeguard, the tangent normal-equation residual tolerance, and the LPC threshold. -/
def IsIndirectCRTerm (d c_dim k : ℕ) (Hbar : Matrix (Fin k) (Fin k) ℝ)
    (J : Matrix (Fin c_dim) (Fin d) ℝ) (Z : Matrix (Fin d) (Fin k) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (pi sigma tau_tan tau_null : ℝ) (t : ℕ) : Prop :=
  let gbar := Zᵀ.toEuclideanLin g
  let st := Matrix.crState Hbar gbar t
  if t = 0 then
    ⟪st.r, Hbar.toEuclideanLin st.r⟫_ℝ ≤ ((d : ℝ) + 1) * sigma * ‖st.r‖ ^ 2
  else
    -(tau_null / pi) * ⟪g, Z.toEuclideanLin st.d⟫_ℝ <
        ‖J.toEuclideanLin (Z.toEuclideanLin st.d)‖ ∨
      ‖Hbar.toEuclideanLin st.r‖ ≤ tau_tan * ‖Hbar.toEuclideanLin st.d‖ ∨
      ⟪st.r, Hbar.toEuclideanLin st.r⟫_ℝ ≤ ((d : ℝ) + 1) * sigma * ‖st.r‖ ^ 2

/-- Definitional unfolding of `IsIndirectCRTerm`. -/
theorem isIndirectCRTerm_def (d c_dim k : ℕ) (Hbar : Matrix (Fin k) (Fin k) ℝ)
    (J : Matrix (Fin c_dim) (Fin d) ℝ) (Z : Matrix (Fin d) (Fin k) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (pi sigma tau_tan tau_null : ℝ) (t : ℕ) :
    IsIndirectCRTerm d c_dim k Hbar J Z g pi sigma tau_tan tau_null t =
      (let gbar := Zᵀ.toEuclideanLin g
      let st := Matrix.crState Hbar gbar t
      if t = 0 then
        ⟪st.r, Hbar.toEuclideanLin st.r⟫_ℝ ≤ ((d : ℝ) + 1) * sigma * ‖st.r‖ ^ 2
      else
        -(tau_null / pi) * ⟪g, Z.toEuclideanLin st.d⟫_ℝ <
            ‖J.toEuclideanLin (Z.toEuclideanLin st.d)‖ ∨
          ‖Hbar.toEuclideanLin st.r‖ ≤ tau_tan * ‖Hbar.toEuclideanLin st.d‖ ∨
          ⟪st.r, Hbar.toEuclideanLin st.r⟫_ℝ ≤ ((d : ℝ) + 1) * sigma * ‖st.r‖ ^ 2) := rfl

/-- Characterization of `IsIndirectCRTerm` at `t = 0`. -/
@[simp, grind =] theorem isIndirectCRTerm_zero (d c_dim k : ℕ) (Hbar : Matrix (Fin k) (Fin k) ℝ)
    (J : Matrix (Fin c_dim) (Fin d) ℝ) (Z : Matrix (Fin d) (Fin k) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (pi sigma tau_tan tau_null : ℝ) :
    IsIndirectCRTerm d c_dim k Hbar J Z g pi sigma tau_tan tau_null 0 ↔
      ⟪(Matrix.crState Hbar (Zᵀ.toEuclideanLin g) 0).r,
          Hbar.toEuclideanLin (Matrix.crState Hbar (Zᵀ.toEuclideanLin g) 0).r⟫_ℝ ≤
        ((d : ℝ) + 1) * sigma *
          ‖(Matrix.crState Hbar (Zᵀ.toEuclideanLin g) 0).r‖ ^ 2 := by
  simp [IsIndirectCRTerm]

/-- Characterization of `IsIndirectCRTerm` at `t + 1`. -/
@[simp, grind =] theorem isIndirectCRTerm_succ (d c_dim k : ℕ) (Hbar : Matrix (Fin k) (Fin k) ℝ)
    (J : Matrix (Fin c_dim) (Fin d) ℝ) (Z : Matrix (Fin d) (Fin k) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (pi sigma tau_tan tau_null : ℝ) (t : ℕ) :
    IsIndirectCRTerm d c_dim k Hbar J Z g pi sigma tau_tan tau_null (t + 1) ↔
      -(tau_null / pi) *
            ⟪g, Z.toEuclideanLin (Matrix.crState Hbar (Zᵀ.toEuclideanLin g) (t + 1)).d⟫_ℝ <
          ‖J.toEuclideanLin
            (Z.toEuclideanLin (Matrix.crState Hbar (Zᵀ.toEuclideanLin g) (t + 1)).d)‖ ∨
        ‖Hbar.toEuclideanLin (Matrix.crState Hbar (Zᵀ.toEuclideanLin g) (t + 1)).r‖ ≤
          tau_tan *
            ‖Hbar.toEuclideanLin (Matrix.crState Hbar (Zᵀ.toEuclideanLin g) (t + 1)).d‖ ∨
        ⟪(Matrix.crState Hbar (Zᵀ.toEuclideanLin g) (t + 1)).r,
            Hbar.toEuclideanLin (Matrix.crState Hbar (Zᵀ.toEuclideanLin g) (t + 1)).r⟫_ℝ ≤
          ((d : ℝ) + 1) * sigma *
            ‖(Matrix.crState Hbar (Zᵀ.toEuclideanLin g) (t + 1)).r‖ ^ 2 := by
  simp [IsIndirectCRTerm]

/-- Finite termination of indirect projected Conjugate Residual in at most `k` iterations. -/
theorem exists_isIndirectCRTerm {Hbar : Matrix (Fin k) (Fin k) ℝ} (hH : Hbar.IsHermitian)
    (J : Matrix (Fin c_dim) (Fin d) ℝ) (Z : Matrix (Fin d) (Fin k) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (pi : ℝ) {sigma : ℝ} (hsigma : 0 ≤ sigma)
    (tau_tan tau_null : ℝ) :
    ∃ t ≤ k, IsIndirectCRTerm d c_dim k Hbar J Z g pi sigma tau_tan tau_null t := by
  obtain ⟨m, hm_le, hm_eq, -⟩ :=
    Matrix.exists_crState_inner_eq_zero_le_card hH (Zᵀ.toEuclideanLin g)
  refine ⟨m, hm_le.trans_eq (Fintype.card_fin k), ?_⟩
  have hrhs : 0 ≤ ((d : ℝ) + 1) * sigma *
      ‖(Matrix.crState Hbar (Zᵀ.toEuclideanLin g) m).r‖ ^ 2 := by positivity
  cases m with
  | zero => rw [isIndirectCRTerm_zero, hm_eq]; exact hrhs
  | succ t => rw [isIndirectCRTerm_succ, hm_eq]; exact Or.inr (Or.inr hrhs)

/-- Stopping iteration index of indirect projected Conjugate Residual. -/
noncomputable def projectedCRIndirectSteps (H : Matrix (Fin d) (Fin d) ℝ)
    (J : Matrix (Fin c_dim) (Fin d) ℝ) (Z : Matrix (Fin d) (Fin k) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (pi sigma tau_tan tau_null : ℝ) : ℕ := by
  classical
  exact if h : ∃ t : ℕ, IsIndirectCRTerm d c_dim k (Zᵀ * H * Z) J Z g pi sigma tau_tan tau_null t
    then Nat.find h else 0

/-- Definitional unfolding of `projectedCRIndirectSteps`. -/
theorem projectedCRIndirectSteps_def (H : Matrix (Fin d) (Fin d) ℝ)
    (J : Matrix (Fin c_dim) (Fin d) ℝ) (Z : Matrix (Fin d) (Fin k) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (pi sigma tau_tan tau_null : ℝ) :
    projectedCRIndirectSteps H J Z g pi sigma tau_tan tau_null = by
      classical
      exact if h : ∃ t : ℕ,
          IsIndirectCRTerm d c_dim k (Zᵀ * H * Z) J Z g pi sigma tau_tan tau_null t
        then Nat.find h else 0 := rfl

/-- Direction and termination flag returned by indirect projected Conjugate Residual. -/
noncomputable def projectedCRIndirect (H : Matrix (Fin d) (Fin d) ℝ)
    (J : Matrix (Fin c_dim) (Fin d) ℝ) (Z : Matrix (Fin d) (Fin k) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (pi sigma tau_tan tau_null : ℝ) :
    EuclideanSpace ℝ (Fin d) × Matrix.ProjCRFlag := by
  classical
  let Hbar := Zᵀ * H * Z
  let gbar := Zᵀ.toEuclideanLin g
  let t := projectedCRIndirectSteps H J Z g pi sigma tau_tan tau_null
  let st := Matrix.crState Hbar gbar t
  exact if t = 0 then (Z.toEuclideanLin st.r, Matrix.ProjCRFlag.LPC)
    else if -(tau_null / pi) * ⟪g, Z.toEuclideanLin st.d⟫_ℝ <
        ‖J.toEuclideanLin (Z.toEuclideanLin st.d)‖ then
      (Z.toEuclideanLin (Matrix.crState Hbar gbar (t - 1)).d, Matrix.ProjCRFlag.SOL)
    else if ‖Hbar.toEuclideanLin st.r‖ ≤ tau_tan * ‖Hbar.toEuclideanLin st.d‖ then
      (Z.toEuclideanLin st.d, Matrix.ProjCRFlag.SOL)
    else if -(tau_null / pi) * ⟪g, Z.toEuclideanLin st.r⟫_ℝ <
        ‖J.toEuclideanLin (Z.toEuclideanLin st.r)‖ then
      (Z.toEuclideanLin st.d, Matrix.ProjCRFlag.SOL)
    else (Z.toEuclideanLin st.r, Matrix.ProjCRFlag.LPC)

/-- Definitional unfolding of `projectedCRIndirect`. -/
theorem projectedCRIndirect_def (H : Matrix (Fin d) (Fin d) ℝ)
    (J : Matrix (Fin c_dim) (Fin d) ℝ) (Z : Matrix (Fin d) (Fin k) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (pi sigma tau_tan tau_null : ℝ) :
    projectedCRIndirect H J Z g pi sigma tau_tan tau_null = by
      classical
      let Hbar := Zᵀ * H * Z
      let gbar := Zᵀ.toEuclideanLin g
      let t := projectedCRIndirectSteps H J Z g pi sigma tau_tan tau_null
      let st := Matrix.crState Hbar gbar t
      exact if t = 0 then (Z.toEuclideanLin st.r, Matrix.ProjCRFlag.LPC)
        else if -(tau_null / pi) * ⟪g, Z.toEuclideanLin st.d⟫_ℝ <
            ‖J.toEuclideanLin (Z.toEuclideanLin st.d)‖ then
          (Z.toEuclideanLin (Matrix.crState Hbar gbar (t - 1)).d, Matrix.ProjCRFlag.SOL)
        else if ‖Hbar.toEuclideanLin st.r‖ ≤ tau_tan * ‖Hbar.toEuclideanLin st.d‖ then
          (Z.toEuclideanLin st.d, Matrix.ProjCRFlag.SOL)
        else if -(tau_null / pi) * ⟪g, Z.toEuclideanLin st.r⟫_ℝ <
            ‖J.toEuclideanLin (Z.toEuclideanLin st.r)‖ then
          (Z.toEuclideanLin st.d, Matrix.ProjCRFlag.SOL)
        else (Z.toEuclideanLin st.r, Matrix.ProjCRFlag.LPC) := rfl

private lemma projectedCRIndirectSteps_le {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian)
    (J : Matrix (Fin c_dim) (Fin d) ℝ) (Z : Matrix (Fin d) (Fin k) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (pi : ℝ) {sigma : ℝ} (hsigma : 0 ≤ sigma)
    (tau_tan tau_null : ℝ) :
    projectedCRIndirectSteps H J Z g pi sigma tau_tan tau_null ≤ k ∧
      ∀ i < projectedCRIndirectSteps H J Z g pi sigma tau_tan tau_null,
        ¬ IsIndirectCRTerm d c_dim k (Zᵀ * H * Z) J Z g pi sigma tau_tan tau_null i := by
  classical
  let Hbar := Zᵀ * H * Z
  have hHbar_herm : Hbar.IsHermitian := Matrix.isHermitian_projected hH Z
  obtain ⟨m, hm_le, hm⟩ :=
    exists_isIndirectCRTerm (d := d) hHbar_herm J Z g pi hsigma tau_tan tau_null
  have hex : ∃ t : ℕ, IsIndirectCRTerm d c_dim k Hbar J Z g pi sigma tau_tan tau_null t := ⟨m, hm⟩
  have hfind : projectedCRIndirectSteps H J Z g pi sigma tau_tan tau_null = Nat.find hex := by
    simp only [projectedCRIndirectSteps_def, Hbar, hex, ↓reduceDIte]
  rw [hfind]
  exact ⟨(Nat.find_min' hex hm).trans hm_le, fun i hi ↦ Nat.find_min hex hi⟩

/-- The direction returned by `projectedCRIndirect` lies in `range(Z.toEuclideanLin)`. -/
theorem projectedCRIndirect_mem_range (H : Matrix (Fin d) (Fin d) ℝ)
    (J : Matrix (Fin c_dim) (Fin d) ℝ) (Z : Matrix (Fin d) (Fin k) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (pi sigma tau_tan tau_null : ℝ) :
    (projectedCRIndirect H J Z g pi sigma tau_tan tau_null).1 ∈
      LinearMap.range Z.toEuclideanLin := by
  classical
  dsimp only [projectedCRIndirect]
  split_ifs <;> exact LinearMap.mem_range.mpr ⟨_, rfl⟩

/-- Descent, step-length, and null-space bounds for indirect projected Conjugate Residual:
whenever `P_hat = Z * Zᵀ` (`Zᵀ * Z = 1`) satisfies the approximate null-space gradient condition
`‖J (P_hat g)‖ ≤ (tau_null / pi) * ⟪g, P_hat g⟫` and `‖H‖ ≤ kappa`, `projectedCRIndirect`
terminates in at most `k` iterations and returns `w` satisfying:
- `⟪g, w⟫ ≤ -gamma_tan * ‖w‖^2`,
- `omega_tan * ‖P_hat g‖ ≤ ‖w‖`,
- `‖J w‖ ≤ -(tau_null / pi) * ⟪g, w⟫`. -/
theorem projectedCRIndirect_spec {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian)
    (J : Matrix (Fin c_dim) (Fin d) ℝ) {Z : Matrix (Fin d) (Fin k) ℝ} (hZ : Zᵀ * Z = 1)
    (g : EuclideanSpace ℝ (Fin d)) {pi sigma tau_tan tau_null kappa : ℝ}
    (hsigma : 0 < sigma) (htau_tan : 0 < tau_tan)
    (hkappa : 0 < kappa) (hH_norm : ‖H‖ ≤ kappa)
    (hgrad_null : ‖J.toEuclideanLin ((Z * Zᵀ).toEuclideanLin g)‖ ≤
      (tau_null / pi) * ⟪g, (Z * Zᵀ).toEuclideanLin g⟫_ℝ) :
    let out := projectedCRIndirect H J Z g pi sigma tau_tan tau_null
    let gamma_tan := min 1 sigma
    let omega_tan := min (sigma / kappa ^ 2) (tau_tan / Real.sqrt (tau_tan ^ 2 + kappa ^ 2))
    projectedCRIndirectSteps H J Z g pi sigma tau_tan tau_null ≤ k ∧
      out.1 ∈ LinearMap.range Z.toEuclideanLin ∧
      ⟪g, out.1⟫_ℝ ≤ -gamma_tan * ‖out.1‖ ^ 2 ∧
      omega_tan * ‖(Z * Zᵀ).toEuclideanLin g‖ ≤ ‖out.1‖ ∧
      ‖J.toEuclideanLin out.1‖ ≤ -(tau_null / pi) * ⟪g, out.1⟫_ℝ := by
  classical
  let Hbar := Zᵀ * H * Z
  let gbar := Zᵀ.toEuclideanLin g
  have hHbar_herm : Hbar.IsHermitian := Matrix.isHermitian_projected hH Z
  have hHbar_norm : ‖Hbar‖ ≤ kappa := (Matrix.l2_opNorm_projected_le H hZ).trans hH_norm
  obtain ⟨htStar_le, hmin⟩ :=
    projectedCRIndirectSteps_le hH J Z g pi hsigma.le tau_tan tau_null
  have hcurv_prev : ∀ i < projectedCRIndirectSteps H J Z g pi sigma tau_tan tau_null,
      ((d : ℝ) + 1) * sigma * ‖(Matrix.crState Hbar gbar i).r‖ ^ 2 <
        ⟪(Matrix.crState Hbar gbar i).r,
          Hbar.toEuclideanLin (Matrix.crState Hbar gbar i).r⟫_ℝ := fun i hi ↦ by
    have hni := hmin i hi
    cases i with
    | zero => rw [isIndirectCRTerm_zero] at hni; exact lt_of_not_ge hni
    | succ j =>
      rw [isIndirectCRTerm_succ, not_or, not_or] at hni
      exact lt_of_not_ge hni.2.2
  have hP_eq : (Z * Zᵀ).toEuclideanLin g = Z.toEuclideanLin gbar :=
    proj_toEuclideanLin_eq_lift Z g
  refine ⟨htStar_le, projectedCRIndirect_mem_range H J Z g pi sigma tau_tan tau_null, ?_⟩
  cases ht : projectedCRIndirectSteps H J Z g pi sigma tau_tan tau_null with
  | zero =>
    have hout : (projectedCRIndirect H J Z g pi sigma tau_tan tau_null).1 =
        Z.toEuclideanLin (Matrix.crState Hbar gbar 0).r := by
      rw [projectedCRIndirect_def]; dsimp only
      rw [ht, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    obtain ⟨h1, h2⟩ := lpc_branch_bounds hH hZ g sigma htau_tan hHbar_norm
      (fun i hi ↦ by omega) (Or.inl rfl)
    have hr0_lift : Z.toEuclideanLin (Matrix.crState Hbar gbar 0).r =
        -((Z * Zᵀ).toEuclideanLin g) := by
      rw [Matrix.crState_zero]; dsimp only; rw [map_neg, hP_eq]
    have hnull' : ‖J.toEuclideanLin (Z.toEuclideanLin (Matrix.crState Hbar gbar 0).r)‖ ≤
        -(tau_null / pi) * ⟪g, Z.toEuclideanLin (Matrix.crState Hbar gbar 0).r⟫_ℝ := by
      rw [hr0_lift, map_neg, norm_neg, inner_neg_right, neg_mul_neg]
      exact hgrad_null
    rw [hout]
    exact ⟨h1, h2, hnull'⟩
  | succ m =>
    have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
    have hcurv0 : ((d : ℝ) + 1) * sigma * ‖(Matrix.crState Hbar gbar 0).r‖ ^ 2 <
        ⟪(Matrix.crState Hbar gbar 0).r,
          Hbar.toEuclideanLin (Matrix.crState Hbar gbar 0).r⟫_ℝ :=
      hcurv_prev 0 (ht ▸ Nat.zero_lt_succ m)
    have hd1_not_null : ¬ (-(tau_null / pi) *
        ⟪g, Z.toEuclideanLin (Matrix.crState Hbar gbar 1).d⟫_ℝ <
        ‖J.toEuclideanLin (Z.toEuclideanLin (Matrix.crState Hbar gbar 1).d)‖) := by
      rw [not_lt]
      have hpos0 : 0 < ⟪(Matrix.crState Hbar gbar 0).r,
          Hbar.toEuclideanLin (Matrix.crState Hbar gbar 0).r⟫_ℝ :=
        lt_of_le_of_lt (by positivity) hcurv0
      have hzeta0 : 0 < Matrix.crZeta Hbar gbar 0 :=
        Matrix.crZeta_pos hHbar_herm gbar
          (fun i hi ↦ by have hi0 : i = 0 := Nat.lt_one_iff.mp hi; subst hi0; exact hpos0)
          Nat.zero_lt_one
      have hd1_lift : Z.toEuclideanLin (Matrix.crState Hbar gbar 1).d =
          (-Matrix.crZeta Hbar gbar 0) • (Z * Zᵀ).toEuclideanLin g := by
        rw [Matrix.crState_succ_d, Matrix.crState_zero, map_add, map_zero, zero_add, map_smul,
          map_neg, smul_neg, ← neg_smul, hP_eq]
      rw [hd1_lift, map_smul, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hzeta0,
        inner_smul_right]
      have hle := mul_le_mul_of_nonneg_left hgrad_null hzeta0.le
      linarith
    by_cases hnull_d : -(tau_null / pi) *
        ⟪g, Z.toEuclideanLin (Matrix.crState Hbar gbar (m + 1)).d⟫_ℝ <
        ‖J.toEuclideanLin (Z.toEuclideanLin (Matrix.crState Hbar gbar (m + 1)).d)‖
    · have hm_ge : 1 ≤ m := by
        by_contra hm0
        have hm_eq : m = 0 := by omega
        subst hm_eq
        exact hd1_not_null hnull_d
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      have hout : (projectedCRIndirect H J Z g pi sigma tau_tan tau_null).1 =
          Z.toEuclideanLin (Matrix.crState Hbar gbar (m' + 1)).d := by
        rw [projectedCRIndirect_def]; dsimp only
        rw [ht, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
          ite_eq_left_iff.mpr fun h ↦ absurd hnull_d h, Nat.add_sub_cancel]
      have hprev_term :
          ¬ IsIndirectCRTerm d c_dim k Hbar J Z g pi sigma tau_tan tau_null (m' + 1) :=
        hmin (m' + 1) (ht ▸ (by omega : m' + 1 < m' + 1 + 1))
      rw [isIndirectCRTerm_succ, not_or, not_or] at hprev_term
      have hnull_prev :
          ‖J.toEuclideanLin (Z.toEuclideanLin (Matrix.crState Hbar gbar (m' + 1)).d)‖ ≤
          -(tau_null / pi) * ⟪g, Z.toEuclideanLin (Matrix.crState Hbar gbar (m' + 1)).d⟫_ℝ :=
        not_lt.mp hprev_term.1
      obtain ⟨h1, h2⟩ := sol_branch_bounds hH hZ g hsigma hkappa hHbar_norm
        (fun i hi ↦ hcurv_prev i (ht ▸ (by omega : i < m' + 1 + 1)))
        (Nat.le_add_left 1 m') le_rfl
      rw [hout]
      exact ⟨h1, h2, hnull_prev⟩
    · have hnull_d_le :
          ‖J.toEuclideanLin (Z.toEuclideanLin (Matrix.crState Hbar gbar (m + 1)).d)‖ ≤
          -(tau_null / pi) * ⟪g, Z.toEuclideanLin (Matrix.crState Hbar gbar (m + 1)).d⟫_ℝ :=
        not_lt.mp hnull_d
      by_cases hsol : ‖Hbar.toEuclideanLin (Matrix.crState Hbar gbar (m + 1)).r‖ ≤
          tau_tan * ‖Hbar.toEuclideanLin (Matrix.crState Hbar gbar (m + 1)).d‖
      · have hout : (projectedCRIndirect H J Z g pi sigma tau_tan tau_null).1 =
            Z.toEuclideanLin (Matrix.crState Hbar gbar (m + 1)).d := by
          rw [projectedCRIndirect_def]; dsimp only
          rw [ht, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
            ite_eq_right_iff.mpr fun h ↦ absurd h hnull_d,
            ite_eq_left_iff.mpr fun h ↦ absurd hsol h]
        obtain ⟨h1, h2⟩ := sol_branch_bounds hH hZ g hsigma hkappa hHbar_norm
          (fun i hi ↦ hcurv_prev i (ht ▸ (by omega : i < m + 1))) (Nat.le_add_left 1 m) le_rfl
        rw [hout]
        exact ⟨h1, h2, hnull_d_le⟩
      · by_cases hnull_r : -(tau_null / pi) *
            ⟪g, Z.toEuclideanLin (Matrix.crState Hbar gbar (m + 1)).r⟫_ℝ <
            ‖J.toEuclideanLin (Z.toEuclideanLin (Matrix.crState Hbar gbar (m + 1)).r)‖
        · have hout : (projectedCRIndirect H J Z g pi sigma tau_tan tau_null).1 =
              Z.toEuclideanLin (Matrix.crState Hbar gbar (m + 1)).d := by
            rw [projectedCRIndirect_def]; dsimp only
            rw [ht, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
              ite_eq_right_iff.mpr fun h ↦ absurd h hnull_d,
              ite_eq_right_iff.mpr fun h ↦ absurd h hsol,
              ite_eq_left_iff.mpr fun h ↦ absurd hnull_r h]
          obtain ⟨h1, h2⟩ := sol_branch_bounds hH hZ g hsigma hkappa hHbar_norm
            (fun i hi ↦ hcurv_prev i (ht ▸ (by omega : i < m + 1))) (Nat.le_add_left 1 m) le_rfl
          rw [hout]
          exact ⟨h1, h2, hnull_d_le⟩
        · have hout : (projectedCRIndirect H J Z g pi sigma tau_tan tau_null).1 =
              Z.toEuclideanLin (Matrix.crState Hbar gbar (m + 1)).r := by
            rw [projectedCRIndirect_def]; dsimp only
            rw [ht, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
              ite_eq_right_iff.mpr fun h ↦ absurd h hnull_d,
              ite_eq_right_iff.mpr fun h ↦ absurd h hsol,
              ite_eq_right_iff.mpr fun h ↦ absurd h hnull_r]
          have hcurv : ∀ i < m + 1, ⟪(Matrix.crState Hbar gbar i).r,
              Hbar.toEuclideanLin (Matrix.crState Hbar gbar i).r⟫_ℝ ≠ 0 := fun i hi ↦ by
            have hlt := hcurv_prev i (ht ▸ hi)
            have hnn : 0 ≤ ((d : ℝ) + 1) * sigma * ‖(Matrix.crState Hbar gbar i).r‖ ^ 2 := by
              positivity
            exact (lt_of_le_of_lt hnn hlt).ne'
          obtain ⟨h1, h2⟩ := lpc_branch_bounds hH hZ g sigma htau_tan hHbar_norm hcurv
            (Or.inr (not_le.mp hsol).le)
          rw [hout]
          exact ⟨h1, h2, not_lt.mp hnull_r⟩

/-- Factorization-free primitive-vector equivalence for `projectedCRIndirect`: with $P = Z Z^\top$
and $\tau_{\mathrm{tan}} \ge 0$, every indirect termination check (including the null-space
safeguards on $\tilde{d}^{(t)}$ and $\tilde{r}^{(t)}$) and all lifted iterates computed from
`Matrix.projCRPrimState H P g` match `IsIndirectCRTerm` and reduced Conjugate Residual. -/
theorem projectedCRIndirect_eq_prim (H : Matrix (Fin d) (Fin d) ℝ)
    (J : Matrix (Fin c_dim) (Fin d) ℝ) (Z : Matrix (Fin d) (Fin k) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (pi sigma : ℝ) {tau_tan : ℝ} (hτ : 0 ≤ tau_tan)
    (tau_null : ℝ) :
    let P := Z * Zᵀ
    let Hbar := Zᵀ * H * Z
    let gbar := Zᵀ.toEuclideanLin g
    let s := fun t ↦ Matrix.projCRPrimState H P g t
    ∀ t : ℕ,
      (-(tau_null / pi) * ⟪g, P.toEuclideanLin (s t).d⟫_ℝ <
          ‖J.toEuclideanLin (P.toEuclideanLin (s t).d)‖ ↔
        -(tau_null / pi) * ⟪g, Z.toEuclideanLin (Matrix.crState Hbar gbar t).d⟫_ℝ <
          ‖J.toEuclideanLin (Z.toEuclideanLin (Matrix.crState Hbar gbar t).d)‖) ∧
      (-(tau_null / pi) * ⟪g, P.toEuclideanLin (s t).r⟫_ℝ <
          ‖J.toEuclideanLin (P.toEuclideanLin (s t).r)‖ ↔
        -(tau_null / pi) * ⟪g, Z.toEuclideanLin (Matrix.crState Hbar gbar t).r⟫_ℝ <
          ‖J.toEuclideanLin (Z.toEuclideanLin (Matrix.crState Hbar gbar t).r)‖) ∧
      (t = 0 →
        (⟪(s 0).r, P.toEuclideanLin (s 0).Hr⟫_ℝ ≤
            ((d : ℝ) + 1) * sigma * ⟪(s 0).r, P.toEuclideanLin (s 0).r⟫_ℝ ↔
          IsIndirectCRTerm d c_dim k Hbar J Z g pi sigma tau_tan tau_null 0)) ∧
      (1 ≤ t →
        ((-(tau_null / pi) * ⟪g, P.toEuclideanLin (s t).d⟫_ℝ <
              ‖J.toEuclideanLin (P.toEuclideanLin (s t).d)‖ ∨
            ⟪(s t).Hr, P.toEuclideanLin (s t).Hr⟫_ℝ ≤
              tau_tan ^ 2 * ⟪(s t).r + g, P.toEuclideanLin ((s t).r + g)⟫_ℝ ∨
            ⟪(s t).r, P.toEuclideanLin (s t).Hr⟫_ℝ ≤
              ((d : ℝ) + 1) * sigma * ⟪(s t).r, P.toEuclideanLin (s t).r⟫_ℝ) ↔
          IsIndirectCRTerm d c_dim k Hbar J Z g pi sigma tau_tan tau_null t)) ∧
      (P.toEuclideanLin (s (t - 1)).d =
          Z.toEuclideanLin (Matrix.crState Hbar gbar (t - 1)).d) ∧
      (P.toEuclideanLin (s t).d = Z.toEuclideanLin (Matrix.crState Hbar gbar t).d) ∧
      (P.toEuclideanLin (s t).r = Z.toEuclideanLin (Matrix.crState Hbar gbar t).r) := by
  intro P Hbar gbar s t
  have h1 := projCRPrim_inner_r_Hr H Z g t
  have h2 := projCRPrim_inner_r_r H Z g t
  have h3 := projCRPrim_inner_Hr_Hr H Z g t
  have h4 := projCRPrim_inner_r_add_g H Z g t
  have h5 := projCRPrim_toEuclideanLin_d H Z g t
  have h5_prev := projCRPrim_toEuclideanLin_d H Z g (t - 1)
  have h6 := projCRPrim_toEuclideanLin_r H Z g t
  dsimp only at h1 h2 h3 h4 h5 h5_prev h6
  have hnull_d : -(tau_null / pi) * ⟪g, P.toEuclideanLin (s t).d⟫_ℝ <
        ‖J.toEuclideanLin (P.toEuclideanLin (s t).d)‖ ↔
      -(tau_null / pi) * ⟪g, Z.toEuclideanLin (Matrix.crState Hbar gbar t).d⟫_ℝ <
        ‖J.toEuclideanLin (Z.toEuclideanLin (Matrix.crState Hbar gbar t).d)‖ := by
    rw [h5]
  have hnull_r : -(tau_null / pi) * ⟪g, P.toEuclideanLin (s t).r⟫_ℝ <
        ‖J.toEuclideanLin (P.toEuclideanLin (s t).r)‖ ↔
      -(tau_null / pi) * ⟪g, Z.toEuclideanLin (Matrix.crState Hbar gbar t).r⟫_ℝ <
        ‖J.toEuclideanLin (Z.toEuclideanLin (Matrix.crState Hbar gbar t).r)‖ := by
    rw [h6]
  have hlpc_iff : ⟪(s t).r, P.toEuclideanLin (s t).Hr⟫_ℝ ≤
        ((d : ℝ) + 1) * sigma * ⟪(s t).r, P.toEuclideanLin (s t).r⟫_ℝ ↔
      ⟪(Matrix.crState Hbar gbar t).r,
          Hbar.toEuclideanLin (Matrix.crState Hbar gbar t).r⟫_ℝ ≤
        ((d : ℝ) + 1) * sigma * ‖(Matrix.crState Hbar gbar t).r‖ ^ 2 := by
    rw [h1, h2]
  have hsol_iff : ⟪(s t).Hr, P.toEuclideanLin (s t).Hr⟫_ℝ ≤
        tau_tan ^ 2 * ⟪(s t).r + g, P.toEuclideanLin ((s t).r + g)⟫_ℝ ↔
      ‖Hbar.toEuclideanLin (Matrix.crState Hbar gbar t).r‖ ≤
        tau_tan * ‖Hbar.toEuclideanLin (Matrix.crState Hbar gbar t).d‖ := by
    rw [h3, h4]
    simpa only [mul_pow] using
      sq_le_sq₀ (norm_nonneg _) (mul_nonneg hτ (norm_nonneg _))
  refine ⟨hnull_d, hnull_r, fun ht0 ↦ ?_, fun ht1 ↦ ?_, h5_prev, h5, h6⟩
  · subst ht0
    rw [isIndirectCRTerm_zero]
    exact hlpc_iff
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp ht1)
    rw [isIndirectCRTerm_succ]
    exact or_congr hnull_d (or_congr hsol_iff hlpc_iff)

/-- When $Z^\top g = 0$, `projectedCRIndirect` stops at $t = 0$ and returns `0`. -/
theorem projectedCRIndirect_of_gbar_eq_zero (H : Matrix (Fin d) (Fin d) ℝ)
    (J : Matrix (Fin c_dim) (Fin d) ℝ) (Z : Matrix (Fin d) (Fin k) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) (pi sigma tau_tan tau_null : ℝ)
    (hg0 : Zᵀ.toEuclideanLin g = 0) :
    (projectedCRIndirect H J Z g pi sigma tau_tan tau_null).1 = 0 := by
  classical
  let Hbar := Zᵀ * H * Z
  let gbar := Zᵀ.toEuclideanLin g
  have h0 : IsIndirectCRTerm d c_dim k Hbar J Z g pi sigma tau_tan tau_null 0 := by
    rw [isIndirectCRTerm_zero, Matrix.crState_zero]
    simp [hg0]
  have hex : ∃ t : ℕ, IsIndirectCRTerm d c_dim k Hbar J Z g pi sigma tau_tan tau_null t := ⟨0, h0⟩
  have ht0 : projectedCRIndirectSteps H J Z g pi sigma tau_tan tau_null = 0 := by
    rw [projectedCRIndirectSteps_def]
    split_ifs with h
    · exact (Nat.find_eq_zero h).mpr h0
    · exact absurd hex h
  rw [projectedCRIndirect_def]; dsimp only
  rw [ht0]
  simp [hg0, Matrix.crState_zero]

end IndirectProjectedCR

/-! ### 4. Telescoping Merit Lower Bound -/

section Telescoping

/-- Telescoping lower bound on
$\sum_{k=0}^{K-1} \frac{\phi(x_{k+1}; \pi_k) - \phi(x_k; \pi_k)}{\pi_k}$ under monotone penalty
parameters $\pi_{-1} \le \pi_k \le \pi_{k+1}$ and uniform objective lower bound
$f_{\mathrm{low}} \le f(x_k)$. -/
theorem sum_merit_diff_div_ge_telescope {d c_dim : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (pi : ℕ → ℝ) (pi_init f_low : ℝ)
    (hpi_init : 0 < pi_init) (hpi_lo : ∀ k, pi_init ≤ pi k)
    (hpi_mono : ∀ k, pi k ≤ pi (k + 1)) (hf_low : ∀ k, f_low ≤ f (x k)) (K : ℕ) :
    (f_low - f (x 0)) / pi_init - ‖c (x 0)‖ ≤
      ∑ k ∈ Finset.range K,
        (l2Merit f c (pi k) (x (k + 1)) - l2Merit f c (pi k) (x k)) / pi k := by
  have hpi_pos : ∀ k, 0 < pi k := fun k ↦ hpi_init.trans_le (hpi_lo k)
  have hterm : ∀ k : ℕ,
      (f (x (k + 1)) / pi (k + 1) - f (x k) / pi k) +
        f_low * ((pi k)⁻¹ - (pi (k + 1))⁻¹) + (‖c (x (k + 1))‖ - ‖c (x k)‖) ≤
      (l2Merit f c (pi k) (x (k + 1)) - l2Merit f c (pi k) (x k)) / pi k := by
    intro k
    have hp0 := (hpi_pos k).ne'
    have hp1 := (hpi_pos (k + 1)).ne'
    have hsplit : (l2Merit f c (pi k) (x (k + 1)) - l2Merit f c (pi k) (x k)) / pi k =
        (f (x (k + 1)) / pi (k + 1) - f (x k) / pi k) +
          f (x (k + 1)) * ((pi k)⁻¹ - (pi (k + 1))⁻¹) + (‖c (x (k + 1))‖ - ‖c (x k)‖) := by
      simp only [l2Merit_apply]
      field_simp [hp0, hp1]
      ring
    rw [hsplit]
    have hinv_diff : 0 ≤ (pi k)⁻¹ - (pi (k + 1))⁻¹ :=
      sub_nonneg.mpr (inv_anti₀ (hpi_pos k) (hpi_mono k))
    have hlow := mul_le_mul_of_nonneg_right (hf_low (k + 1)) hinv_diff
    linarith
  have hsum_le : ∑ k ∈ Finset.range K,
      ((f (x (k + 1)) / pi (k + 1) - f (x k) / pi k) +
        f_low * ((pi k)⁻¹ - (pi (k + 1))⁻¹) + (‖c (x (k + 1))‖ - ‖c (x k)‖)) ≤
      ∑ k ∈ Finset.range K,
        (l2Merit f c (pi k) (x (k + 1)) - l2Merit f c (pi k) (x k)) / pi k :=
    Finset.sum_le_sum fun k _ ↦ hterm k
  have htel1 : ∑ k ∈ Finset.range K, (f (x (k + 1)) / pi (k + 1) - f (x k) / pi k) =
      f (x K) / pi K - f (x 0) / pi 0 :=
    Finset.sum_range_sub (fun k ↦ f (x k) / pi k) K
  have htel2 : ∑ k ∈ Finset.range K, f_low * ((pi k)⁻¹ - (pi (k + 1))⁻¹) =
      f_low * ((pi 0)⁻¹ - (pi K)⁻¹) := by
    rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k ↦ (pi k)⁻¹) K]
  have htel3 : ∑ k ∈ Finset.range K, (‖c (x (k + 1))‖ - ‖c (x k)‖) = ‖c (x K)‖ - ‖c (x 0)‖ :=
    Finset.sum_range_sub (fun k ↦ ‖c (x k)‖) K
  have hsum_eq : ∑ k ∈ Finset.range K,
      ((f (x (k + 1)) / pi (k + 1) - f (x k) / pi k) +
        f_low * ((pi k)⁻¹ - (pi (k + 1))⁻¹) + (‖c (x (k + 1))‖ - ‖c (x k)‖)) =
      (f (x K) / pi K - f (x 0) / pi 0) + f_low * ((pi 0)⁻¹ - (pi K)⁻¹) +
        (‖c (x K)‖ - ‖c (x 0)‖) := by
    simp only [Finset.sum_add_distrib, htel1, htel2, htel3]
  rw [hsum_eq] at hsum_le
  have hfK : f_low / pi K ≤ f (x K) / pi K :=
    div_le_div_of_nonneg_right (hf_low K) (hpi_pos K).le
  have hcK : 0 ≤ ‖c (x K)‖ := norm_nonneg _
  have hdiff0 : f_low - f (x 0) ≤ 0 := sub_nonpos.mpr (hf_low 0)
  have hinv0 : (pi 0)⁻¹ ≤ pi_init⁻¹ := inv_anti₀ hpi_init (hpi_lo 0)
  have hpi0_bound : (f_low - f (x 0)) / pi_init ≤ (f_low - f (x 0)) / pi 0 := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonpos_left hinv0 hdiff0
  have heq : (f_low - f (x 0)) / pi 0 =
      f_low / pi K - f (x 0) / pi 0 + f_low * ((pi 0)⁻¹ - (pi K)⁻¹) := by
    have hp0 := (hpi_pos 0).ne'
    have hpK := (hpi_pos K).ne'
    field_simp [hp0, hpK]
    ring
  linarith

end Telescoping

/-! ### 5. Shared Nonconvex Nonlinear `Fin 3` Intended-Domain Model -/

section Fin3Model

/-- Indefinite quadratic objective $f(x) = \frac{1}{2}(x_0^2 - x_1^2 - x_2^2)$ on $\mathbb{R}^3$.
-/
noncomputable def fin3Obj (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (x.ofLp 0 ^ 2 - x.ofLp 1 ^ 2 - x.ofLp 2 ^ 2) / 2

/-- Definitional unfolding of `fin3Obj`. -/
theorem fin3Obj_def (x : EuclideanSpace ℝ (Fin 3)) :
    fin3Obj x = (x.ofLp 0 ^ 2 - x.ofLp 1 ^ 2 - x.ofLp 2 ^ 2) / 2 := rfl

/-- Evaluation formula for `fin3Obj`. -/
@[simp, grind =] theorem fin3Obj_apply (x : EuclideanSpace ℝ (Fin 3)) :
    fin3Obj x = (x.ofLp 0 ^ 2 - x.ofLp 1 ^ 2 - x.ofLp 2 ^ 2) / 2 := rfl

/-- Value of `fin3Obj` at `0`. -/
theorem fin3Obj_zero : fin3Obj 0 = 0 := by simp [fin3Obj_apply]

/-- Nonlinear equality constraint $c(x) = (x_0 + x_2^2 / 8, x_1)$ on $\mathbb{R}^3$. -/
noncomputable def fin3Con (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  (x.ofLp 0 + x.ofLp 2 ^ 2 / 8) • EuclideanSpace.single 0 1 +
    x.ofLp 1 • EuclideanSpace.single 1 1

/-- Definitional unfolding of `fin3Con`. -/
theorem fin3Con_def (x : EuclideanSpace ℝ (Fin 3)) :
    fin3Con x = (x.ofLp 0 + x.ofLp 2 ^ 2 / 8) • EuclideanSpace.single 0 1 +
      x.ofLp 1 • EuclideanSpace.single 1 1 := rfl

/-- Evaluation formula for `fin3Con`. -/
@[simp, grind =] theorem fin3Con_apply (x : EuclideanSpace ℝ (Fin 3)) :
    fin3Con x = (x.ofLp 0 + x.ofLp 2 ^ 2 / 8) • EuclideanSpace.single 0 1 +
      x.ofLp 1 • EuclideanSpace.single 1 1 := rfl

/-- Value of `fin3Con` at `0`. -/
theorem fin3Con_zero : fin3Con 0 = 0 := by
  ext i; fin_cases i <;> simp [fin3Con_apply]

/-- Open unit ball $X = B(0, 1) \subset \mathbb{R}^3$. -/
noncomputable def fin3Ball : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1

/-- Definitional unfolding of `fin3Ball`. -/
theorem fin3Ball_def : fin3Ball = Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := rfl

/-- Membership characterization for `fin3Ball`. -/
@[simp, grind =] theorem fin3Ball_mem_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ fin3Ball ↔ ‖x‖ < 1 := by
  simp [fin3Ball_def, Metric.mem_ball, dist_zero_right]

/-- Exact gradient formula for `fin3Obj`. -/
theorem fin3Obj_grad (x : EuclideanSpace ℝ (Fin 3)) :
    ∇ fin3Obj x = WithLp.toLp 2 ![x.ofLp 0, -x.ofLp 1, -x.ofLp 2] := by
  let p3 (k : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj k
  have hf_fderiv :
      HasFDerivAt fin3Obj (x.ofLp 0 • p3 0 - x.ofLp 1 • p3 1 - x.ofLp 2 • p3 2) x := by
    have hp (k : Fin 3) : HasFDerivAt (fun y ↦ p3 k y ^ 2) ((2 * p3 k x) • p3 k) x := by
      simpa using (p3 k).hasFDerivAt.pow 2
    convert (((hp 0).sub (hp 1)).sub (hp 2)).mul_const (1 / 2 : ℝ) using 1
    · ext y; simp [fin3Obj, p3, div_eq_mul_inv]
    · ext v; simp [p3, smul_eq_mul]; ring
  apply WithLp.ofLp_injective 2; ext j
  have h1 : (∇ fin3Obj x).ofLp j = fderiv ℝ fin3Obj x (EuclideanSpace.single j 1) := by
    have h0 : (∇ fin3Obj x).ofLp j = ⟪∇ fin3Obj x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      simp [EuclideanSpace.single]
    rw [h0]
    change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm (fderiv ℝ fin3Obj x)))
      (EuclideanSpace.single j 1) = _
    simp
  rw [h1, hf_fderiv.fderiv]; fin_cases j <;> simp [p3]

/-- Exact Jacobian formula for `fin3Con`. -/
theorem fin3Con_jacobian (x : EuclideanSpace ℝ (Fin 3)) :
    jacobian fin3Con x = Matrix.of ![![(1 : ℝ), 0, x.ofLp 2 / 4], ![0, 1, 0]] := by
  let p3 (k : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj k
  have hc0 : HasFDerivAt (fun y ↦ (fin3Con y).ofLp 0) (p3 0 + (x.ofLp 2 / 4) • p3 2) x := by
    have h2 : HasFDerivAt (fun y ↦ p3 2 y ^ 2) ((2 * p3 2 x) • p3 2) x := by
      simpa using (p3 2).hasFDerivAt.pow 2
    convert (p3 0).hasFDerivAt.add (h2.mul_const (1 / 8 : ℝ)) using 1
    · ext y; simp [fin3Con, p3, div_eq_mul_inv]
    · ext v; simp [p3, smul_eq_mul]; ring
  have hc1 : HasFDerivAt (fun y ↦ (fin3Con y).ofLp 1) (p3 1) x := by
    convert (p3 1).hasFDerivAt using 1; ext y; simp [fin3Con, p3]
  ext i j; rw [jacobian_apply]; fin_cases i
  · change fderiv ℝ (fun y ↦ (fin3Con y).ofLp 0) x (EuclideanSpace.single j 1) =
        ![(1 : ℝ), 0, x.ofLp 2 / 4] j
    rw [hc0.fderiv]; fin_cases j <;> simp [p3]
  · change fderiv ℝ (fun y ↦ (fin3Con y).ofLp 1) x (EuclideanSpace.single j 1) =
        ![(0 : ℝ), 1, 0] j
    rw [hc1.fderiv]; fin_cases j <;> simp [p3]

private lemma fin3Ball_coords {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ fin3Ball) :
    ‖x‖ < 1 ∧ x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 < 1 ∧ |x.ofLp 2| < 1 := by
  have hnx : ‖x‖ < 1 := (fin3Ball_mem_iff x).mp hx
  have hsq : x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 < 1 := by
    have h1 : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1; simpa [Real.norm_eq_abs] using h1
  exact ⟨hnx, hsq, (PiLp.norm_apply_le x 2).trans_lt hnx⟩

/-- Uniform Jacobian regularity `IsJacobianRegularOn fin3Con fin3Ball 1 2`. -/
theorem fin3_isJacobianRegularOn : IsJacobianRegularOn fin3Con fin3Ball 1 2 := by
  refine ⟨one_pos, by norm_num, fun x hx ↦ ?_⟩
  obtain ⟨_, _, hx2⟩ := fin3Ball_coords hx; constructor
  · let T := (jacobian fin3Con x)ᵀ.toEuclideanLin
    let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) :=
      ⟨1, by simp [finrank_euclideanSpace]⟩
    let u := T.rightSingularBasis idx
    have hmin_eq : (jacobian fin3Con x)ᵀ.minSingularValue = ‖T u‖ := by
      rw [Matrix.minSingularValue_def, Fintype.card_fin]
      exact (T.norm_apply_rightSingularBasis idx).symm
    have hsq_le : ‖u‖ ^ 2 ≤ ‖T u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_three]
      have hT0 : (T u).ofLp 0 = u.ofLp 0 := by
        simp [T, fin3Con_jacobian x, Matrix.toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two]
      have hT1 : (T u).ofLp 1 = u.ofLp 1 := by
        simp [T, fin3Con_jacobian x, Matrix.toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, hT0, hT1]; nlinarith [sq_nonneg ((T u).ofLp 2)]
    rw [hmin_eq, ← T.rightSingularBasis.norm_eq_one idx]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_le
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
    have hsq_le : ‖(jacobian fin3Con x).toEuclideanLin v‖ ^ 2 ≤ (2 * ‖v‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_three]
      have hJ0 : ((jacobian fin3Con x).toEuclideanLin v).ofLp 0 =
          v.ofLp 0 + (x.ofLp 2 / 4) * v.ofLp 2 := by
        simp [fin3Con_jacobian x, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
      have hJ1 : ((jacobian fin3Con x).toEuclideanLin v).ofLp 1 = v.ofLp 1 := by
        simp [fin3Con_jacobian x, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
      have hx2_abs := abs_lt.mp hx2
      have hx2_sq : (x.ofLp 2 / 4) ^ 2 ≤ 1 := by nlinarith
      have hcross : (v.ofLp 0 + (x.ofLp 2 / 4) * v.ofLp 2) ^ 2 ≤
          2 * (v.ofLp 0 ^ 2 + (x.ofLp 2 / 4) ^ 2 * v.ofLp 2 ^ 2) := by
        nlinarith [sq_nonneg (v.ofLp 0 - (x.ofLp 2 / 4) * v.ofLp 2)]
      have hterm := mul_le_of_le_one_left (sq_nonneg (v.ofLp 2 ^ 2)) hx2_sq
      simp only [Real.norm_eq_abs, sq_abs, hJ0, hJ1]
      nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1), sq_nonneg (v.ofLp 2)]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_le

/-- Uniform basic smoothness and boundedness regularity
`IsBasicRegularity fin3Obj fin3Con fin3Ball 1 (1 / 4) (-1 / 2) 1 2`. -/
theorem fin3_isBasicRegularity :
    IsBasicRegularity fin3Obj fin3Con fin3Ball 1 (1 / 4) (-1 / 2) 1 2 := by
  let p3 (k : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj k
  have hf_eq : fin3Obj =
      fun x : EuclideanSpace ℝ (Fin 3) ↦
        ((p3 0 x ^ 2 - p3 1 x ^ 2) - p3 2 x ^ 2) * (1 / 2 : ℝ) := by
    ext x; simp [fin3Obj, p3, div_eq_mul_inv]
  have hf_cd : ContDiff ℝ 2 fin3Obj := by
    rw [hf_eq]
    exact ((((p3 0).contDiff.pow 2).sub ((p3 1).contDiff.pow 2)).sub
      ((p3 2).contDiff.pow 2)).mul contDiff_const
  have hc_eq : fin3Con =
      fun x : EuclideanSpace ℝ (Fin 3) ↦
        (p3 0 x + p3 2 x ^ 2 * (1 / 8 : ℝ)) • EuclideanSpace.single 0 (1 : ℝ) +
          p3 1 x • EuclideanSpace.single 1 (1 : ℝ) := by
    ext x; simp [fin3Con, p3, div_eq_mul_inv]
  have hc_cd : ContDiff ℝ 2 fin3Con := by
    rw [hc_eq]
    have ha : ContDiff ℝ 2 fun x : EuclideanSpace ℝ (Fin 3) ↦
        p3 0 x + p3 2 x ^ 2 * (1 / 8 : ℝ) :=
      (p3 0).contDiff.add (((p3 2).contDiff.pow 2).mul contDiff_const)
    exact (ha.smul contDiff_const).add ((p3 1).contDiff.smul contDiff_const)
  refine ⟨fin3Ball_def ▸ Metric.isOpen_ball, hf_cd.contDiffOn, hc_cd.contDiffOn, zero_le_one,
    by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro y _ z _; rw [one_mul]
    refine le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_)
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
      Fin.sum_univ_three, fin3Obj_grad y, fin3Obj_grad z]; simp [Real.norm_eq_abs]; ring
  · intro y _ z _; rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hvec : ((jacobian fin3Con y - jacobian fin3Con z).toEuclideanLin v).ofLp 0 =
        ((y.ofLp 2 - z.ofLp 2) / 4) * v.ofLp 2 ∧
        ((jacobian fin3Con y - jacobian fin3Con z).toEuclideanLin v).ofLp 1 = 0 := by
      constructor <;> simp [fin3Con_jacobian y, fin3Con_jacobian z, Matrix.toLpLin_apply,
        dotProduct, Fin.sum_univ_three, sub_div]
    have hsq : ‖(jacobian fin3Con y - jacobian fin3Con z).toEuclideanLin v‖ ^ 2 ≤
        ((1 / 4 : ℝ) * ‖y - z‖ * ‖v‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, hvec.1, hvec.2, zero_pow two_ne_zero, add_zero]
      have hyz : (y.ofLp 2 - z.ofLp 2) ^ 2 ≤ ‖y - z‖ ^ 2 := by
        have := PiLp.norm_apply_le (y - z) 2; rw [Real.norm_eq_abs] at this
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) this 2
      have hv2 : v.ofLp 2 ^ 2 ≤ ‖v‖ ^ 2 := by
        have := PiLp.norm_apply_le v 2; rw [Real.norm_eq_abs] at this
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) this 2
      calc ((y.ofLp 2 - z.ofLp 2) / 4 * v.ofLp 2) ^ 2
          = (1 / 4 : ℝ) ^ 2 * (y.ofLp 2 - z.ofLp 2) ^ 2 * v.ofLp 2 ^ 2 := by ring
        _ ≤ (1 / 4 : ℝ) ^ 2 * ‖y - z‖ ^ 2 * ‖v‖ ^ 2 := by gcongr
        _ = ((1 / 4 : ℝ) * ‖y - z‖ * ‖v‖) ^ 2 := by ring
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  · intro x hx
    dsimp only [fin3Obj]
    have hsq := (fin3Ball_coords hx).2.1
    linarith [sq_nonneg (x.ofLp 0)]
  · intro x hx; obtain ⟨hnx, _, _⟩ := fin3Ball_coords hx
    refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, fin3Obj_grad x]; simp [Real.norm_eq_abs]
    have h1 : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
    simpa [Real.norm_eq_abs] using h1.le
  · intro x hx; obtain ⟨_, hsq, hx2⟩ := fin3Ball_coords hx
    refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hc0 : (fin3Con x).ofLp 0 = x.ofLp 0 + x.ofLp 2 ^ 2 / 8 := by simp [fin3Con]
    have hc1 : (fin3Con x).ofLp 1 = x.ofLp 1 := by simp [fin3Con]
    have hcross : (x.ofLp 0 + x.ofLp 2 ^ 2 / 8) ^ 2 ≤
        2 * (x.ofLp 0 ^ 2 + (x.ofLp 2 ^ 2 / 8) ^ 2) := by
      nlinarith [sq_nonneg (x.ofLp 0 - x.ofLp 2 ^ 2 / 8)]
    have hx2_4 : (x.ofLp 2 ^ 2 / 8) ^ 2 ≤ 1 := by nlinarith [abs_lt.mp hx2]
    simp only [Real.norm_eq_abs, sq_abs, hc0, hc1]; nlinarith [sq_nonneg (x.ofLp 1)]

end Fin3Model

end Papers.arxiv_2609_09683
