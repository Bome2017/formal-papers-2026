module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zavier Li, "Optimization Geometrodynamics:
   Variational Reduction and Interaction Curvature", arXiv:2607.06723,
   https://arxiv.org/abs/2607.06723. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_06723.ControllerAnalyticity
public import Papers.arxiv_2607_06723.ResponseComplements

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Action-Fiber Interaction Response, Frame Covariance, and Section Chain Rule

Formalizes Section 4.3 of *Optimization Geometrodynamics: Variational Reduction and Interaction
Curvature* (`arXiv:2607.06723`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):
- Perturbed action-fiber objective $F_B(\Sigma, u) = f_B(\Sigma) + \sum_{i=1}^p u_i
  \Delta_i(B, \Sigma)$ and complement-frame rotation
  (`orthogonal_abs_det`, `frameRotate`) covariance across `actionBundleMap`, `actionFiberObj`,
  `actionHiddenMinimizer`, `perturbedActionFiberObj`, and local minimizers.
- AIRM strong convexity $H_B \succeq \mathrm{Id}$ at $\Sigma_\star$ (`traceMetric`), Corollary 2
  (`action_interaction_response`, ,
  ), and the `DetOneSPD` lift
  `action_interaction_response_detOneSPD`.
- Canonical section chain rule:
  $D_B \xi_\star = -H_B^{-1} (D_B \nabla_\xi E)$ and
  $D_B s_A = D_B \Phi_A + D_\Sigma \Phi_A [D_B \Sigma_\star]$.
- Non-degenerate $d = 3, m = 1, p = 2$ perturbation witness (`A = B = e_1`, `Σ_⋆ = I_2`) with
  strictly negative interaction curvature on all nonzero directions.

## Source correspondence

* `sections/04_response_interaction.tex`:
  , ,
  , and section chain rule.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function Matrix Metric Set Topology
open Matrix (PosDefMatrix)
open Matrix.PosDefMatrix (frobNorm frobNormSq traceMetric)
open NormedSpace (exp)
open scoped ContDiff Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2607_06723

/-! ### Private calculus, projection, and matrix helpers -/

section Helpers

private def coordCLM' (p : ℕ) (i : Fin p) : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).toContinuousLinearMap

private lemma isHermitian_transpose_eq {ι : Type*} {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    Mᵀ = M := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hM.eq

private lemma toDual_clm_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E] (x y : E) :
    (InnerProductSpace.toDual ℝ E).toContinuousLinearMap x y = inner ℝ x y := rfl

section FDerivHelpers
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private lemma fderiv_comp_fst {f : X × Y → Z} {x : X} {y : Y} (hf : DifferentiableAt ℝ f (x, y)) :
    fderiv ℝ (fun x' ↦ f (x', y)) x = (fderiv ℝ f (x, y)).comp (ContinuousLinearMap.inl ℝ X Y) :=
  (hf.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x))).fderiv

private lemma fderiv_comp_snd {f : X × Y → Z} {x : X} {y : Y} (hf : DifferentiableAt ℝ f (x, y)) :
    fderiv ℝ (fun y' ↦ f (x, y')) y = (fderiv ℝ f (x, y)).comp (ContinuousLinearMap.inr ℝ X Y) :=
  (hf.hasFDerivAt.comp y ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y))).fderiv

private lemma fderiv_comp_prod {f : X × Y → Z} {g : X → Y} {x : X}
    (hf : DifferentiableAt ℝ f (x, g x)) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun x' ↦ f (x', g x')) x =
      (fderiv ℝ f (x, g x)).comp ((ContinuousLinearMap.id ℝ X).prod (fderiv ℝ g x)) :=
  (hf.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk hg.hasFDerivAt)).fderiv

end FDerivHelpers

private lemma congrSL_transpose_mul {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : Rᵀ * R = 1) (hR_det : |R.det| = 1) (hRt_det : |Rᵀ.det| = 1) (S : DetOneSPD n) :
    DetOneSPD.congrSL R hR_det (DetOneSPD.congrSL Rᵀ hRt_det S) = S := by
  apply DetOneSPD.ext; ext : 1; simp only [DetOneSPD.coe_congrSL, transpose_transpose,
    Matrix.mul_assoc]; rw [← Matrix.mul_assoc Rᵀ R, hR, Matrix.one_mul, Matrix.mul_one]

private lemma mul_congrSL_transpose {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : Rᵀ * R = 1) (hR_det : |R.det| = 1) (hRt_det : |Rᵀ.det| = 1) (S : DetOneSPD n) :
    DetOneSPD.congrSL Rᵀ hRt_det (DetOneSPD.congrSL R hR_det S) = S := by
  apply DetOneSPD.ext; ext : 1; simp only [DetOneSPD.coe_congrSL, transpose_transpose,
    Matrix.mul_assoc]; rw [← Matrix.mul_assoc R Rᵀ, mul_eq_one_comm.mp hR, one_mul, mul_one]

private lemma invSqrt_mul_invSqrt_eq_inv {n : ℕ} (S : PosDefMatrix (Fin n)) :
    (S.invSqrt : Matrix (Fin n) (Fin n) ℝ) * S.invSqrt = (S : Matrix (Fin n) (Fin n) ℝ)⁻¹ :=
  (Matrix.inv_eq_left_inv <| by
    rw [show (S.invSqrt : Matrix (Fin n) (Fin n) ℝ) * S.invSqrt * S = S.invSqrt *
        (S.invSqrt * S.sqrt) * S.sqrt by rw [← S.sqrt_mul_sqrt]; simp [Matrix.mul_assoc],
      S.invSqrt_mul_sqrt, Matrix.mul_one, S.invSqrt_mul_sqrt]).symm

private lemma sqrt_conj_invSqrt {n : ℕ} (S : PosDefMatrix (Fin n))
    (V : Matrix (Fin n) (Fin n) ℝ) : (S.sqrt : Matrix (Fin n) (Fin n) ℝ) *
      ((S.invSqrt : Matrix (Fin n) (Fin n) ℝ) * V * S.invSqrt) * S.sqrt = V := by
  simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (S.sqrt : Matrix (Fin n) (Fin n) ℝ),
    S.sqrt_mul_invSqrt, Matrix.one_mul, S.invSqrt_mul_sqrt, Matrix.mul_one]

private lemma continuous_detOneLog_chart (n : ℕ) :
    Continuous (fun S : DetOneSPD n ↦ slFrobEquiv n (detOneLog S)) :=
  (slFrobEquiv n).continuous.comp <| Topology.IsInducing.subtypeVal.continuous_iff.mpr <| by
    simpa only [Function.comp_def, coe_detOneLog] using (continuousOn_univ.mp <|
      contDiffOn_detOneLog.continuousOn.comp (PosDefMatrix.isEmbedding_coe.continuous.comp
        DetOneSPD.isometry_toPosDef.continuous).continuousOn fun S _ ↦ S.toPosDef.prop)

private lemma continuous_detOneExp_chart (n : ℕ) :
    Continuous (fun ξ : slFrobSubmodule n ↦ detOneExp ((slFrobEquiv n).symm ξ)) :=
  DetOneSPD.isometry_toPosDef.isEmbedding.isInducing.continuous_iff.mpr <|
    PosDefMatrix.isEmbedding_coe.isInducing.continuous_iff.mpr <|
      contDiff_detOneExp.continuous.comp (slFrobEquiv n).symm.continuous

private lemma slFrob_inner_smul_left {n : ℕ} (r : ℝ) (x y : slFrobSubmodule n) :
    inner ℝ (r • x) y = r * inner ℝ x y := by
  rw [Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_left, ← Submodule.coe_inner]

private lemma slFrob_inner_smul_right {n : ℕ} (r : ℝ) (x y : slFrobSubmodule n) :
    inner ℝ x (r • y) = r * inner ℝ x y := by
  rw [Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_right, ← Submodule.coe_inner]

end Helpers

/-! ### 1. Perturbed action-fiber objective and complement-frame covariance -/

section PerturbedObjectiveAndCovariance

variable {d m n : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}

/-- Perturbed action-fiber objective $F_B(\Sigma, u) = f_B(\Sigma) + \sum_{i=1}^p u_i
\Delta_i(B, \Sigma)$. -/
def perturbedActionFiberObj (F : ActionFrame (n := n) A) (B : ActionBase A) {p : ℕ}
    (Δ : Fin p → ActionBase A → DetOneSPD n → ℝ) (S : DetOneSPD n)
    (u : EuclideanSpace ℝ (Fin p)) : ℝ := actionFiberObj F B S + ∑ i : Fin p, u i * Δ i B S

/-- Definitional equality for `perturbedActionFiberObj`. -/
theorem perturbedActionFiberObj_def (F : ActionFrame (n := n) A) (B : ActionBase A) {p : ℕ}
    (Δ : Fin p → ActionBase A → DetOneSPD n → ℝ) (S : DetOneSPD n)
    (u : EuclideanSpace ℝ (Fin p)) : perturbedActionFiberObj F B Δ S u =
      actionFiberObj F B S + ∑ i : Fin p, u i * Δ i B S := by rfl

/-- At $u = 0$, `perturbedActionFiberObj` reduces to `actionFiberObj`. -/
@[simp] theorem perturbedActionFiberObj_zero (F : ActionFrame (n := n) A) (B : ActionBase A)
    {p : ℕ} (Δ : Fin p → ActionBase A → DetOneSPD n → ℝ) (S : DetOneSPD n) :
    perturbedActionFiberObj F B Δ S 0 = actionFiberObj F B S := by
  simp [perturbedActionFiberObj_def]

/-- Perturbed action-fiber objective in Frobenius chart coordinates on `slFrobSubmodule n`. -/
def perturbedActionFiberChartObj (F : ActionFrame (n := n) A) (B₀ : ActionSymSubspace A) {p : ℕ}
    (Δ_chart : Fin p → ActionSymSubspace A → slFrobSubmodule n → ℝ)
    (u : EuclideanSpace ℝ (Fin p)) (ξ : slFrobSubmodule n) : ℝ :=
  actionBundleChartEnergy F B₀ ξ + ∑ i : Fin p, u i * Δ_chart i B₀ ξ

/-- Definitional equality for `perturbedActionFiberChartObj`. -/
theorem perturbedActionFiberChartObj_def (F : ActionFrame (n := n) A) (B₀ : ActionSymSubspace A)
    {p : ℕ} (Δ_chart : Fin p → ActionSymSubspace A → slFrobSubmodule n → ℝ)
    (u : EuclideanSpace ℝ (Fin p)) (ξ : slFrobSubmodule n) :
    perturbedActionFiberChartObj F B₀ Δ_chart u ξ =
      actionBundleChartEnergy F B₀ ξ + ∑ i : Fin p, u i * Δ_chart i B₀ ξ := by rfl

/-- On the admissible cone, `perturbedActionFiberChartObj` matches `perturbedActionFiberObj`. -/
theorem perturbedActionFiberChartObj_eq_perturbedActionFiberObj (F : ActionFrame (n := n) A)
    {B₀ : ActionSymSubspace A} (hB₀ : (Aᵀ * (B₀ : Matrix (Fin d) (Fin m) ℝ)).PosDef) {p : ℕ}
    {Δ : Fin p → ActionBase A → DetOneSPD n → ℝ}
    {Δ_chart : Fin p → ActionSymSubspace A → slFrobSubmodule n → ℝ}
    (hΔ : ∀ i ξ, Δ_chart i B₀ ξ = Δ i ⟨B₀.1, hB₀⟩ (detOneExp ((slFrobEquiv n).symm ξ)))
    (u : EuclideanSpace ℝ (Fin p)) (ξ : slFrobSubmodule n) :
    perturbedActionFiberChartObj F B₀ Δ_chart u ξ =
      perturbedActionFiberObj F ⟨B₀.1, hB₀⟩ Δ (detOneExp ((slFrobEquiv n).symm ξ)) u := by
  simp [perturbedActionFiberChartObj_def, perturbedActionFiberObj_def,
    actionBundleChartEnergy_eq_actionFiberObj F hB₀, hΔ]

/-- Any orthogonal matrix $R \in O(n)$ satisfies $|\det R| = 1$. -/
theorem orthogonal_abs_det {R : Matrix (Fin n) (Fin n) ℝ} (hR : Rᵀ * R = 1) : |R.det| = 1 := by
  simpa [Matrix.det_transpose] using orthogonal_transpose_abs_det hR

/-- Two `ActionFrame`s with the same visible column frame `U` share `C`. -/
theorem actionFrame_C_eq_of_U_eq {F₁ F₂ : ActionFrame (n := n) A} (hU : F₂.U = F₁.U) :
    F₂.C = F₁.C := by
  calc F₂.C = (F₂.Uᵀ * F₂.U) * F₂.C := by rw [F₂.orth_U, Matrix.one_mul]
    _ = F₁.Uᵀ * (F₁.U * F₁.C) := by rw [Matrix.mul_assoc, F₂.fac_A, hU, F₁.fac_A]
    _ = F₁.C := by rw [← Matrix.mul_assoc, F₁.orth_U, Matrix.one_mul]

/-- Complement-frame rotation $V \mapsto V R$ of an action frame `F` by $R \in O(n)$. -/
def frameRotate (F : ActionFrame (n := n) A) {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : Rᵀ * R = 1) : ActionFrame (n := n) A where
  dim_add := F.dim_add; hn_pos := F.hn_pos; U := F.U; V := F.V * R; C := F.C
  isUnit_C := F.isUnit_C; fac_A := F.fac_A; orth_U := F.orth_U
  orth_V := by rw [transpose_mul]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc F.Vᵀ,
    F.orth_V, Matrix.one_mul, hR]
  orth_UV := by rw [← Matrix.mul_assoc, F.orth_UV, Matrix.zero_mul]
  proj_sum := by rw [transpose_mul]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc R,
    mul_eq_one_comm.mp hR, Matrix.one_mul, F.proj_sum]

/-- Definitional coordinate characterization for `frameRotate`. -/
theorem frameRotate_def (F : ActionFrame (n := n) A) {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : Rᵀ * R = 1) : (frameRotate F hR).U = F.U ∧ (frameRotate F hR).V = F.V * R ∧
      (frameRotate F hR).C = F.C := ⟨by rfl, by rfl, by rfl⟩

/-- Visible frame `U` of `frameRotate F hR`. -/
@[simp] theorem frameRotate_U (F : ActionFrame (n := n) A) {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : Rᵀ * R = 1) : (frameRotate F hR).U = F.U := by rfl

/-- Hidden complement frame `V` of `frameRotate F hR`. -/
@[simp] theorem frameRotate_V (F : ActionFrame (n := n) A) {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : Rᵀ * R = 1) : (frameRotate F hR).V = F.V * R := by rfl

/-- Coordinate factor `C` of `frameRotate F hR`. -/
@[simp] theorem frameRotate_C (F : ActionFrame (n := n) A) {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : Rᵀ * R = 1) : (frameRotate F hR).C = F.C := by rfl

/-- Complement-frame covariance of `actionBundleMap`: rotating $V \mapsto V R$ and transforming
$\Sigma \mapsto R^\top \Sigma R$ leaves $\Phi_A(B, \Sigma)$ invariant. -/
theorem actionBundleMap_comp_orthogonal_frame (F₁ F₂ : ActionFrame (n := n) A)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : Rᵀ * R = 1) (hU : F₂.U = F₁.U)
    (hV : F₂.V = F₁.V * R) (B : ActionBase A) (S : DetOneSPD n) :
    actionBundleMap F₂ B (DetOneSPD.congrSL R (orthogonal_abs_det hR) S) =
      actionBundleMap F₁ B S := by
  have hC := actionFrame_C_eq_of_U_eq hU; have hRRt : R * Rᵀ = 1 := mul_eq_one_comm.mp hR
  let B_R : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ := fromBlocks 1 0 0 R
  have hQ : F₂.Q = F₁.Q * B_R := by
    ext i (j | k)
    · simp [hU, Matrix.mul_apply, Fintype.sum_sum_type, B_R, Matrix.one_apply]
    · simp [hV, Matrix.mul_apply, Fintype.sum_sum_type, B_R]
  have hM : coordM F₂ B = coordM F₁ B := PosDefMatrix.ext (by simp [coe_coordM_eq_U, hU, hC])
  have hrho : coordRho F₂ B = coordRho F₁ B := by simp [coordRho_def, hM]
  have hL : B_R * coordL F₂ B = coordL F₁ B * B_R := by
    rw [coordL_def, coordL_def, blockLowerShear_def, blockLowerShear_def]; dsimp only [B_R]
    rw [fromBlocks_multiply, fromBlocks_multiply, coordT_def, coordT_def, coordN_def, coordN_def,
      hV, hC, hM, transpose_mul]
    simp only [Matrix.mul_assoc, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, zero_add, ← Matrix.mul_assoc R Rᵀ, hRRt]
  let D₂ : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ := blockDiagSPD (coordM F₂ B) (coordRho F₂ B)
    (coordRho_pos F₂ B) (DetOneSPD.congrSL R (orthogonal_abs_det hR) S)
  let D₁ : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
    blockDiagSPD (coordM F₁ B) (coordRho F₁ B) (coordRho_pos F₁ B) S
  have hD : B_R * D₂ * B_Rᵀ = D₁ := by
    dsimp only [B_R, D₂, D₁]
    rw [coe_blockDiagSPD, coe_blockDiagSPD, hM, hrho, DetOneSPD.coe_congrSL]
    simp only [fromBlocks_transpose, transpose_one, transpose_zero, fromBlocks_multiply,
      one_mul, mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      smul_mul_assoc, mul_smul_comm, Matrix.mul_assoc, hRRt, ← Matrix.mul_assoc R Rᵀ]
  apply DetOneSPD.ext; ext : 1; rw [coe_actionBundleMap, coe_actionBundleMap, hQ,
    show F₁.Q * B_R * (coordL F₂ B * D₂ * (coordL F₂ B)ᵀ) * (F₁.Q * B_R)ᵀ = F₁.Q *
      ((B_R * coordL F₂ B) * D₂ * (B_R * coordL F₂ B)ᵀ) * F₁.Qᵀ by
      rw [transpose_mul, transpose_mul]; simp only [Matrix.mul_assoc], hL,
    show coordL F₁ B * B_R * D₂ * (coordL F₁ B * B_R)ᵀ = coordL F₁ B * (B_R * D₂ * B_Rᵀ) *
      (coordL F₁ B)ᵀ by rw [transpose_mul]; simp only [Matrix.mul_assoc], hD]

/-- Specialization of `actionBundleMap_comp_orthogonal_frame` to `frameRotate F hR`. -/
theorem actionBundleMap_frameRotate (F : ActionFrame (n := n) A) {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : Rᵀ * R = 1) (B : ActionBase A) (S : DetOneSPD n) :
    actionBundleMap (frameRotate F hR) B (DetOneSPD.congrSL R (orthogonal_abs_det hR) S) =
      actionBundleMap F B S :=
  actionBundleMap_comp_orthogonal_frame F (frameRotate F hR) hR rfl rfl B S

/-- Complement-frame covariance of `actionFiberObj`. -/
theorem actionFiberObj_comp_orthogonal_frame (F₁ F₂ : ActionFrame (n := n) A)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : Rᵀ * R = 1) (hU : F₂.U = F₁.U)
    (hV : F₂.V = F₁.V * R) (B : ActionBase A) (S : DetOneSPD n) :
    actionFiberObj F₂ B (DetOneSPD.congrSL R (orthogonal_abs_det hR) S) =
      actionFiberObj F₁ B S := by
  rw [actionFiberObj_eq_half_dist_sq, actionFiberObj_eq_half_dist_sq,
    actionBundleMap_comp_orthogonal_frame F₁ F₂ hR hU hV B S]

/-- Specialization of `actionFiberObj_comp_orthogonal_frame` to `frameRotate F hR`. -/
theorem actionFiberObj_frameRotate (F : ActionFrame (n := n) A) {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : Rᵀ * R = 1) (B : ActionBase A) (S : DetOneSPD n) :
    actionFiberObj (frameRotate F hR) B (DetOneSPD.congrSL R (orthogonal_abs_det hR) S) =
      actionFiberObj F B S :=
  actionFiberObj_comp_orthogonal_frame F (frameRotate F hR) hR rfl rfl B S

/-- Complement-frame covariance of $\Sigma_\star(B)$:
$\Sigma_{\star, VR}(B) = R^\top \Sigma_{\star, V}(B) R$. -/
theorem actionHiddenMinimizer_comp_orthogonal_frame (F₁ F₂ : ActionFrame (n := n) A)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : Rᵀ * R = 1) (hU : F₂.U = F₁.U)
    (hV : F₂.V = F₁.V * R) (B : ActionBase A) :
    actionHiddenMinimizer F₂ B =
      DetOneSPD.congrSL R (orthogonal_abs_det hR) (actionHiddenMinimizer F₁ B) := by
  have hR_det := orthogonal_abs_det hR; have hRt_det := orthogonal_transpose_abs_det hR
  rw [actionHiddenMinimizer_def, actionHiddenMinimizer_def]; symm; rw [eq_blockFiberMinimizer_iff]
  intro S'; have h1 := blockFiberObj_minimizer_le (coordM F₁ B) (coordRho F₁ B)
    (coordRho_pos F₁ B) (coordR₀ F₁ B) (DetOneSPD.congrSL Rᵀ hRt_det S')
  simp only [← actionFiberObj_def, ← actionHiddenMinimizer_def] at h1
  rw [← actionFiberObj_comp_orthogonal_frame F₁ F₂ hR hU hV B,
    ← actionFiberObj_comp_orthogonal_frame F₁ F₂ hR hU hV B,
    congrSL_transpose_mul hR hR_det hRt_det S'] at h1
  simpa only [actionFiberObj_def, actionHiddenMinimizer_def] using h1

/-- Specialization of `actionHiddenMinimizer_comp_orthogonal_frame` to `frameRotate F hR`. -/
theorem actionHiddenMinimizer_frameRotate (F : ActionFrame (n := n) A)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : Rᵀ * R = 1) (B : ActionBase A) :
    actionHiddenMinimizer (frameRotate F hR) B =
      DetOneSPD.congrSL R (orthogonal_abs_det hR) (actionHiddenMinimizer F B) :=
  actionHiddenMinimizer_comp_orthogonal_frame F (frameRotate F hR) hR rfl rfl B

/-- Complement-frame invariance of `perturbedActionFiberObj` under
$\Delta_{i, 2}(B, R^\top \Sigma R) = \Delta_{i, 1}(B, \Sigma)$. -/
theorem perturbedActionFiberObj_comp_orthogonal_frame (F₁ F₂ : ActionFrame (n := n) A)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : Rᵀ * R = 1) (hU : F₂.U = F₁.U)
    (hV : F₂.V = F₁.V * R) {p : ℕ} {Δ₁ Δ₂ : Fin p → ActionBase A → DetOneSPD n → ℝ}
    (hΔ : ∀ i B S, Δ₂ i B (DetOneSPD.congrSL R (orthogonal_abs_det hR) S) = Δ₁ i B S)
    (B : ActionBase A) (S : DetOneSPD n) (u : EuclideanSpace ℝ (Fin p)) :
    perturbedActionFiberObj F₂ B Δ₂ (DetOneSPD.congrSL R (orthogonal_abs_det hR) S) u =
      perturbedActionFiberObj F₁ B Δ₁ S u := by
  simp [perturbedActionFiberObj_def, actionFiberObj_comp_orthogonal_frame F₁ F₂ hR hU hV B S, hΔ]

/-- Specialization of `perturbedActionFiberObj_comp_orthogonal_frame` to `frameRotate F hR`. -/
theorem perturbedActionFiberObj_frameRotate (F : ActionFrame (n := n) A)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : Rᵀ * R = 1) {p : ℕ}
    {Δ₁ Δ₂ : Fin p → ActionBase A → DetOneSPD n → ℝ}
    (hΔ : ∀ i B S, Δ₂ i B (DetOneSPD.congrSL R (orthogonal_abs_det hR) S) = Δ₁ i B S)
    (B : ActionBase A) (S : DetOneSPD n) (u : EuclideanSpace ℝ (Fin p)) :
    perturbedActionFiberObj (frameRotate F hR) B Δ₂
        (DetOneSPD.congrSL R (orthogonal_abs_det hR) S) u =
      perturbedActionFiberObj F B Δ₁ S u :=
  perturbedActionFiberObj_comp_orthogonal_frame F (frameRotate F hR) hR rfl rfl hΔ B S u

/-- Complement-frame covariance of local minimizers of `perturbedActionFiberObj`. -/
theorem perturbedActionFiberObj_isLocalMin_iff_orthogonal_frame (F₁ F₂ : ActionFrame (n := n) A)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : Rᵀ * R = 1) (hU : F₂.U = F₁.U)
    (hV : F₂.V = F₁.V * R) {p : ℕ} {Δ₁ Δ₂ : Fin p → ActionBase A → DetOneSPD n → ℝ}
    (hΔ : ∀ i B S, Δ₂ i B (DetOneSPD.congrSL R (orthogonal_abs_det hR) S) = Δ₁ i B S)
    (B : ActionBase A) (S₁ : DetOneSPD n) (u : EuclideanSpace ℝ (Fin p)) :
    IsLocalMin (fun S ↦ perturbedActionFiberObj F₁ B Δ₁ S u) S₁ ↔
      IsLocalMin (fun S ↦ perturbedActionFiberObj F₂ B Δ₂ S u)
        (DetOneSPD.congrSL R (orthogonal_abs_det hR) S₁) := by
  have hR_det := orthogonal_abs_det hR; have hRt_det := orthogonal_transpose_abs_det hR
  let g := DetOneSPD.congrSL R hR_det; let ginv := DetOneSPD.congrSL Rᵀ hRt_det
  have hcov (S) := perturbedActionFiberObj_comp_orthogonal_frame F₁ F₂ hR hU hV hΔ B S u
  have hc (M : Matrix (Fin n) (Fin n) ℝ) (hM : |M.det| = 1) :=
    (isometry_iff_dist_eq.mpr (DetOneSPD.dist_congrSL M hM)).continuous
  rw [IsLocalMin, IsMinFilter, IsLocalMin, IsMinFilter]; constructor <;> intro hmin
  · have ht : Tendsto ginv (𝓝 (g S₁)) (𝓝 S₁) := by
      simpa only [g, ginv, mul_congrSL_transpose hR hR_det hRt_det S₁] using
        ((hc Rᵀ hRt_det).continuousAt (x := g S₁)).tendsto
    filter_upwards [ht.eventually hmin] with S hS
    have h2 := hcov (ginv S); rw [congrSL_transpose_mul hR hR_det hRt_det S] at h2
    linarith [hcov S₁]
  · filter_upwards [((hc R hR_det).continuousAt (x := S₁)).tendsto.eventually hmin] with S hS
    linarith [hcov S₁, hcov S]

/-- Specialization of `perturbedActionFiberObj_isLocalMin_iff_orthogonal_frame` to
`frameRotate F hR`. -/
theorem perturbedActionFiberObj_isLocalMin_iff_frameRotate (F : ActionFrame (n := n) A)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : Rᵀ * R = 1) {p : ℕ}
    {Δ₁ Δ₂ : Fin p → ActionBase A → DetOneSPD n → ℝ}
    (hΔ : ∀ i B S, Δ₂ i B (DetOneSPD.congrSL R (orthogonal_abs_det hR) S) = Δ₁ i B S)
    (B : ActionBase A) (S₁ : DetOneSPD n) (u : EuclideanSpace ℝ (Fin p)) :
    IsLocalMin (fun S ↦ perturbedActionFiberObj F B Δ₁ S u) S₁ ↔
      IsLocalMin (fun S ↦ perturbedActionFiberObj (frameRotate F hR) B Δ₂ S u)
        (DetOneSPD.congrSL R (orthogonal_abs_det hR) S₁) :=
  perturbedActionFiberObj_isLocalMin_iff_orthogonal_frame F (frameRotate F hR) hR rfl rfl
    hΔ B S₁ u

/-- Complement-frame covariance of strict local minimizers on AIRM balls. -/
theorem perturbedActionFiberObj_strictBallMin_iff_orthogonal_frame
    (F₁ F₂ : ActionFrame (n := n) A) {R : Matrix (Fin n) (Fin n) ℝ} (hR : Rᵀ * R = 1)
    (hU : F₂.U = F₁.U) (hV : F₂.V = F₁.V * R) {p : ℕ}
    {Δ₁ Δ₂ : Fin p → ActionBase A → DetOneSPD n → ℝ}
    (hΔ : ∀ i B S, Δ₂ i B (DetOneSPD.congrSL R (orthogonal_abs_det hR) S) = Δ₁ i B S)
    (B : ActionBase A) (S₀ S₁ : DetOneSPD n) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin p)) :
    let g := DetOneSPD.congrSL R (orthogonal_abs_det hR)
    (S₁ ∈ Metric.ball S₀ ρ ∧ ∀ S ∈ Metric.ball S₀ ρ, S ≠ S₁ →
        perturbedActionFiberObj F₁ B Δ₁ S₁ u < perturbedActionFiberObj F₁ B Δ₁ S u) ↔
      (g S₁ ∈ Metric.ball (g S₀) ρ ∧ ∀ S ∈ Metric.ball (g S₀) ρ, S ≠ g S₁ →
        perturbedActionFiberObj F₂ B Δ₂ (g S₁) u < perturbedActionFiberObj F₂ B Δ₂ S u) := by
  intro g; have hR_det := orthogonal_abs_det hR; have hRt_det := orthogonal_transpose_abs_det hR
  let ginv := DetOneSPD.congrSL Rᵀ hRt_det
  have hcov (S) := perturbedActionFiberObj_comp_orthogonal_frame F₁ F₂ hR hU hV hΔ B S u
  have hball (S : DetOneSPD n) : g S ∈ Metric.ball (g S₀) ρ ↔ S ∈ Metric.ball S₀ ρ := by
    simp only [Metric.mem_ball, g, DetOneSPD.dist_congrSL]
  constructor <;> rintro ⟨hm, hs⟩
  · refine ⟨(hball S₁).mpr hm, fun S hS hne ↦ ?_⟩
    have hgS : g (ginv S) = S := congrSL_transpose_mul hR hR_det hRt_det S
    rw [hcov S₁, ← hgS, hcov (ginv S)]
    exact hs (ginv S) (by rwa [← hball (ginv S), hgS]) fun h ↦ hne (by rw [← hgS, h])
  · refine ⟨(hball S₁).mp hm, fun S hS hne ↦ ?_⟩
    rw [← hcov S₁, ← hcov S]; exact hs (g S) ((hball S).mpr hS) fun h ↦ hne <| by
      simpa [g, ginv, mul_congrSL_transpose hR hR_det hRt_det] using congrArg ginv h

/-- Specialization of `perturbedActionFiberObj_strictBallMin_iff_orthogonal_frame` to
`frameRotate F hR`. -/
theorem perturbedActionFiberObj_strictBallMin_iff_frameRotate (F : ActionFrame (n := n) A)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : Rᵀ * R = 1) {p : ℕ}
    {Δ₁ Δ₂ : Fin p → ActionBase A → DetOneSPD n → ℝ}
    (hΔ : ∀ i B S, Δ₂ i B (DetOneSPD.congrSL R (orthogonal_abs_det hR) S) = Δ₁ i B S)
    (B : ActionBase A) (S₀ S₁ : DetOneSPD n) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin p)) :
    let g := DetOneSPD.congrSL R (orthogonal_abs_det hR)
    (S₁ ∈ Metric.ball S₀ ρ ∧ ∀ S ∈ Metric.ball S₀ ρ, S ≠ S₁ →
        perturbedActionFiberObj F B Δ₁ S₁ u < perturbedActionFiberObj F B Δ₁ S u) ↔
      (g S₁ ∈ Metric.ball (g S₀) ρ ∧ ∀ S ∈ Metric.ball (g S₀) ρ, S ≠ g S₁ →
        perturbedActionFiberObj (frameRotate F hR) B Δ₂ (g S₁) u <
          perturbedActionFiberObj (frameRotate F hR) B Δ₂ S u) :=
  perturbedActionFiberObj_strictBallMin_iff_orthogonal_frame F (frameRotate F hR) hR rfl rfl
    hΔ B S₀ S₁ ρ u

/-- Unique strict ball minimizers under orthogonal complement rotation satisfy
$S_{\star, 2} = R^\top S_{\star, 1} R$, have identical bundle image $\Phi_A$, and yield the
exact same local reduced energy. -/
theorem perturbedActionFiberObj_ballMin_covariant (F₁ F₂ : ActionFrame (n := n) A)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : Rᵀ * R = 1) (hU : F₂.U = F₁.U)
    (hV : F₂.V = F₁.V * R) {p : ℕ} {Δ₁ Δ₂ : Fin p → ActionBase A → DetOneSPD n → ℝ}
    (hΔ : ∀ i B S, Δ₂ i B (DetOneSPD.congrSL R (orthogonal_abs_det hR) S) = Δ₁ i B S)
    (B : ActionBase A) (S₀ S₁ S₂ : DetOneSPD n) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin p))
    (h₁ : S₁ ∈ Metric.ball S₀ ρ ∧ ∀ S ∈ Metric.ball S₀ ρ, S ≠ S₁ →
      perturbedActionFiberObj F₁ B Δ₁ S₁ u < perturbedActionFiberObj F₁ B Δ₁ S u)
    (h₂ : S₂ ∈ Metric.ball (DetOneSPD.congrSL R (orthogonal_abs_det hR) S₀) ρ ∧
      ∀ S ∈ Metric.ball (DetOneSPD.congrSL R (orthogonal_abs_det hR) S₀) ρ,
        perturbedActionFiberObj F₂ B Δ₂ S₂ u ≤ perturbedActionFiberObj F₂ B Δ₂ S u) :
    S₂ = DetOneSPD.congrSL R (orthogonal_abs_det hR) S₁ ∧
      actionBundleMap F₂ B S₂ = actionBundleMap F₁ B S₁ ∧
      perturbedActionFiberObj F₂ B Δ₂ S₂ u = perturbedActionFiberObj F₁ B Δ₁ S₁ u := by
  have hcov := (perturbedActionFiberObj_strictBallMin_iff_orthogonal_frame F₁ F₂ hR hU hV hΔ B S₀
    S₁ ρ u).mp h₁
  have hS₂ : S₂ = DetOneSPD.congrSL R (orthogonal_abs_det hR) S₁ := by
    by_contra hne; exact absurd (h₂.2 _ hcov.1) (not_le_of_gt (hcov.2 S₂ h₂.1 hne))
  exact ⟨hS₂, hS₂ ▸ actionBundleMap_comp_orthogonal_frame F₁ F₂ hR hU hV B S₁,
    hS₂ ▸ perturbedActionFiberObj_comp_orthogonal_frame F₁ F₂ hR hU hV hΔ B S₁ u⟩

end PerturbedObjectiveAndCovariance

/-! ### 2. AIRM strong convexity ($H_B \succeq \mathrm{Id}$) and Corollary 2 -/

section ActionInteractionResponse

variable {d m n : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}

/-- Riesz gradient $\nabla_\xi f(\xi) \in \mathrm{slFrobSubmodule}(n)$. -/
def slFrobGrad (f : slFrobSubmodule n → ℝ) (ξ : slFrobSubmodule n) : slFrobSubmodule n :=
  (InnerProductSpace.toDual ℝ (slFrobSubmodule n)).symm (fderiv ℝ f ξ)

/-- Definitional equality for `slFrobGrad`. -/
theorem slFrobGrad_def (f : slFrobSubmodule n → ℝ) (ξ : slFrobSubmodule n) :
    slFrobGrad f ξ =
      (InnerProductSpace.toDual ℝ (slFrobSubmodule n)).symm (fderiv ℝ f ξ) := by rfl

/-- Inner product characterization of `slFrobGrad`. -/
theorem inner_slFrobGrad (f : slFrobSubmodule n → ℝ) (ξ w : slFrobSubmodule n) :
    inner ℝ (slFrobGrad f ξ) w = fderiv ℝ f ξ w := InnerProductSpace.toDual_symm_apply

/-- The action-fiber interaction gradient map
$G_B a = \sum_{i=1}^p a_i \nabla_\xi \Delta_i(\xi)$. -/
def actionInteractionMap {p : ℕ} (Δ_chart : Fin p → slFrobSubmodule n → ℝ)
    (ξ : slFrobSubmodule n) : EuclideanSpace ℝ (Fin p) →L[ℝ] slFrobSubmodule n :=
  ∑ i : Fin p, ((ContinuousLinearMap.proj i).comp
    (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).toContinuousLinearMap).smulRight
      (slFrobGrad (Δ_chart i) ξ)

/-- Definitional equality for `actionInteractionMap`. -/
theorem actionInteractionMap_def {p : ℕ} (Δ_chart : Fin p → slFrobSubmodule n → ℝ)
    (ξ : slFrobSubmodule n) :
    actionInteractionMap Δ_chart ξ = ∑ i : Fin p, ((ContinuousLinearMap.proj i).comp
      (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).toContinuousLinearMap).smulRight
        (slFrobGrad (Δ_chart i) ξ) := by rfl

/-- Evaluation formula `G_B a = ∑ i, a i • slFrobGrad (Δ_chart i) ξ`. -/
@[simp] theorem actionInteractionMap_apply {p : ℕ} (Δ_chart : Fin p → slFrobSubmodule n → ℝ)
    (ξ : slFrobSubmodule n) (a : EuclideanSpace ℝ (Fin p)) :
    actionInteractionMap Δ_chart ξ a = ∑ i : Fin p, a i • slFrobGrad (Δ_chart i) ξ := by
  simp [actionInteractionMap_def]

/-- Exact AIRM Riemannian speed along a trace-free geodesic step at $t = 0$. -/
theorem traceMetric_detOneGeodesicStep_zero (S : DetOneSPD n) (Z : Matrix (Fin n) (Fin n) ℝ)
    (hZ : Z.IsHermitian) (htr : Z.trace = 0) :
    let V : Matrix (Fin n) (Fin n) ℝ := deriv (fun t ↦
      ((detOneGeodesicStep S Z hZ htr t : DetOneSPD n) : Matrix (Fin n) (Fin n) ℝ)) 0
    V = (S.toPosDef.sqrt : Matrix (Fin n) (Fin n) ℝ) * Z *
        (S.toPosDef.sqrt : Matrix (Fin n) (Fin n) ℝ) ∧
      traceMetric S.toPosDef V V = frobNorm Z ^ 2 := by
  let A_h : Matrix (Fin n) (Fin n) ℝ := S.toPosDef.sqrt
  let A_nh : Matrix (Fin n) (Fin n) ℝ := S.toPosDef.invSqrt
  have hderiv : HasDerivAt (fun t ↦ ((detOneGeodesicStep S Z hZ htr t : DetOneSPD n) :
      Matrix (Fin n) (Fin n) ℝ)) (A_h * Z * A_h) 0 := by
    rw [show (fun t ↦ ((detOneGeodesicStep S Z hZ htr t : DetOneSPD n) :
        Matrix (Fin n) (Fin n) ℝ)) = fun t ↦ A_h * exp (t • Z) * A_h from
      funext (coe_detOneGeodesicStep S Z hZ htr)]
    exact ((((TauCeti.hasFDerivAt_exp (𝕂 := ℝ) ((0 : ℝ) • Z)).comp_hasDerivAt 0
      (((hasDerivAt_id (0 : ℝ)).smul_const Z).congr_deriv (one_smul ℝ Z))).congr_deriv
      (by rw [zero_smul, TauCeti.expFDeriv_zero, one_apply_eq_self])).const_mul A_h).mul_const
        A_h
  refine ⟨hderiv.deriv, ?_⟩
  rw [hderiv.deriv, PosDefMatrix.traceMetric_def, ← invSqrt_mul_invSqrt_eq_inv S.toPosDef]
  change ((A_nh * A_nh) * (A_h * Z * A_h) * (A_nh * A_nh) * (A_h * Z * A_h)).trace = _
  simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc A_nh A_h, S.toPosDef.invSqrt_mul_sqrt,
    Matrix.one_mul, ← Matrix.mul_assoc A_h A_nh, S.toPosDef.sqrt_mul_invSqrt, Matrix.one_mul,
    ← Matrix.mul_assoc A_nh A_h, S.toPosDef.invSqrt_mul_sqrt, Matrix.one_mul,
    Matrix.trace_mul_comm A_nh, Matrix.mul_assoc Z, Matrix.mul_assoc Z,
    S.toPosDef.sqrt_mul_invSqrt, Matrix.mul_one, PosDefMatrix.frobNorm_sq,
    PosDefMatrix.frobNormSq_eq_trace_transpose_mul, isHermitian_transpose_eq hZ]

/-- **AIRM strong convexity $H_B \succeq \mathrm{Id}$ along trace-free geodesics.** -/
theorem actionFiberObj_airm_hessian_ge_traceMetric (F : ActionFrame (n := n) A) (B : ActionBase A)
    (S : DetOneSPD n) (Z : Matrix (Fin n) (Fin n) ℝ) (hZ : Z.IsHermitian) (htr : Z.trace = 0) :
    let V : Matrix (Fin n) (Fin n) ℝ := deriv (fun t ↦
      ((detOneGeodesicStep S Z hZ htr t : DetOneSPD n) : Matrix (Fin n) (Fin n) ℝ)) 0
    traceMetric S.toPosDef V V ≤
      deriv (deriv (fun t ↦ actionFiberObj F B (detOneGeodesicStep S Z hZ htr t))) 0 := by
  dsimp only; rw [(traceMetric_detOneGeodesicStep_zero S Z hZ htr).2]
  simpa only [actionFiberObj_def] using (deriv2_blockFiberObj_step_bounds (coordM F B)
    (coordRho F B) (coordRho_pos F B) (coordR₀ F B) S Z hZ htr 0).1

/-- **AIRM strong convexity $H_B \succeq \mathrm{Id}$ for tangent vectors to $\mathscr{P}_n$.** -/
theorem actionFiberObj_airm_hessian_ge_traceMetric_tangent (F : ActionFrame (n := n) A)
    (B : ActionBase A) (V : Matrix (Fin n) (Fin n) ℝ) (hV : V.IsHermitian)
    (htrV : (((actionHiddenMinimizer F B : PosDefMatrix (Fin n)) :
      Matrix (Fin n) (Fin n) ℝ)⁻¹ * V).trace = 0) :
    let S_star := actionHiddenMinimizer F B
    let Z := (S_star.toPosDef.invSqrt : Matrix (Fin n) (Fin n) ℝ) * V *
      (S_star.toPosDef.invSqrt : Matrix (Fin n) (Fin n) ℝ)
    ∃ (hZ : Z.IsHermitian) (htr : Z.trace = 0), traceMetric S_star.toPosDef V V ≤
      deriv (deriv (fun t ↦ actionFiberObj F B (detOneGeodesicStep S_star Z hZ htr t))) 0 := by
  intro S_star Z
  have hZ : Z.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; dsimp only [Z]
    rw [transpose_mul, transpose_mul, isHermitian_transpose_eq S_star.toPosDef.invSqrt.prop.1,
      isHermitian_transpose_eq hV, Matrix.mul_assoc]
  have htr : Z.trace = 0 := by
    dsimp only [Z]; rwa [Matrix.trace_mul_cycle, invSqrt_mul_invSqrt_eq_inv S_star.toPosDef]
  refine ⟨hZ, htr, ?_⟩; have hb := actionFiberObj_airm_hessian_ge_traceMetric F B S_star Z hZ htr
  rwa [(traceMetric_detOneGeodesicStep_zero S_star Z hZ htr).1, sqrt_conj_invSqrt] at hb

/-- **Chart-level AIRM bound $H_B \succeq \mathrm{Id}$ at $\Sigma_\star$.** -/
theorem actionVertHessianEquiv_ge_traceMetric_chart (F : ActionFrame (n := n) A)
    {B : ActionSymSubspace A} (hB : (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef)
    (v : slFrobSubmodule n) :
    let S_star := actionHiddenMinimizer F ⟨B.1, hB⟩
    let V := TauCeti.expFDeriv ℝ (detOneLog S_star : Matrix (Fin n) (Fin n) ℝ)
      (((slFrobEquiv n).symm v : slSymSubspace n) : Matrix (Fin n) (Fin n) ℝ)
    traceMetric S_star.toPosDef V V ≤ inner ℝ (actionVertHessianEquiv F hB v) v := by
  intro S_star V; let ξ₀ := actionHiddenMinimizerChart F B; let X₀ := (slFrobEquiv n).symm ξ₀
  have hX₀ : X₀ = detOneLog S_star := by
    simp [X₀, ξ₀, actionHiddenMinimizerChart_apply_posDef F hB]; rfl
  let Z := whitenedExpFDerivEquiv X₀ ((slFrobEquiv n).symm v)
  let γ := detOneGeodesicStep S_star Z.1 (isHermitian_coe_slSymSubspace Z)
    (trace_coe_slSymSubspace Z)
  let η : ℝ → slFrobSubmodule n := fun t ↦ slFrobEquiv n (detOneLog (γ t))
  have hγ_cd : ContDiff ℝ ω (fun t : ℝ ↦ ((γ t : DetOneSPD n) : Matrix (Fin n) (Fin n) ℝ)) :=
    (funext (coe_detOneGeodesicStep S_star Z.1 _ _)).symm ▸ (contDiff_const.mul
      ((NormedSpace.contDiff_exp (𝕂 := ℝ) (k := ω)).comp (contDiff_id.smul contDiff_const))).mul
        contDiff_const
  obtain ⟨q, hpq⟩ := (slSymSubspace n).exists_isCompl
  have hη_cd : ContDiff ℝ ω η := (slFrobEquiv n).toContinuousLinearMap.contDiff.comp <|
    contDiffOn_univ.mp <| (((slSymSubspace n).projectionOnto q hpq).toContinuousLinearMap.contDiff
      |>.comp_contDiffOn (contDiffOn_detOneLog.comp hγ_cd.contDiffOn fun t _ ↦
        (γ t).toPosDef.prop)).congr fun t _ ↦ by
      dsimp only [Function.comp_apply]; rw [← coe_detOneLog (γ t)]
      exact (Submodule.projectionOnto_apply_left hpq (detOneLog (γ t))).symm
  have hη_diff := hη_cd.differentiable (by simp)
  have hη0 : η 0 = ξ₀ := by
    dsimp only [η, γ, ξ₀]; rw [detOneGeodesicStep_zero, actionHiddenMinimizerChart_apply_posDef]
  have hV_eq : V = (S_star.toPosDef.sqrt : Matrix (Fin n) (Fin n) ℝ) * Z.1 *
      S_star.toPosDef.sqrt := by
    dsimp only [V, Z]
    rw [← hX₀, coe_whitenedExpFDerivEquiv_apply, hX₀, detOneExp_detOneLog, sqrt_conj_invSqrt]
  have hstep := traceMetric_detOneGeodesicStep_zero S_star Z.1
    (isHermitian_coe_slSymSubspace Z) (trace_coe_slSymSubspace Z)
  have hderiv_η0 : deriv η 0 = v := by
    let L := (slSymSubspace n).subtypeL.comp (slFrobEquiv n).symm.toContinuousLinearMap
    have h := (TauCeti.hasFDerivAt_exp (𝕂 := ℝ) (L (η 0))).comp_hasDerivAt 0
      (L.hasFDerivAt.comp_hasDerivAt 0 (hη_diff 0).hasDerivAt)
    rw [show L (η 0) = X₀.val from by rw [hη0]; rfl, show (exp ∘ ⇑L ∘ η) = fun t ↦
        ((γ t : DetOneSPD n) : Matrix (Fin n) (Fin n) ℝ) from funext fun t ↦ by
      change exp (((slFrobEquiv n).symm (η t) : slSymSubspace n) : Matrix (Fin n) (Fin n) ℝ) = _
      simp only [η, ContinuousLinearEquiv.symm_apply_apply, ← coe_detOneExp,
        detOneExp_detOneLog]] at h
    refine (slFrobEquiv n).symm.injective <| Subtype.ext <|
      (isHermitian_coe_slSymSubspace X₀).bijective_expFDeriv.1 ?_
    change TauCeti.expFDeriv ℝ X₀.val (L (deriv η 0)) = _
    rw [← h.deriv, hstep.1, ← hV_eq]; dsimp only [V]; rw [← hX₀]
  let φ : ℝ → ℝ := fun t ↦ actionBundleChartEnergy F B (η t)
  have hφ_d1 : deriv φ = fun t ↦ inner ℝ (actionBundleVertGrad F B (η t)) (deriv η t) :=
    funext fun t ↦ by
      rw [show deriv φ t = fderiv ℝ (actionBundleChartEnergy F B) (η t) (deriv η t) from
        ((((contDiff_actionBundleChartEnergy_vertical F hB).differentiable (by simp))
          (η t)).hasFDerivAt.comp_hasDerivAt t (hη_diff t).hasDerivAt).deriv,
        inner_actionBundleVertGrad]
  have hφ_d2 : deriv (deriv φ) 0 = inner ℝ (actionVertHessianEquiv F hB v) v := by
    rw [hφ_d1, actionVertHessianEquiv_apply]
    have hg := (((contDiff_actionBundleVertGrad_vertical F hB).differentiable (by simp))
      (η 0)).hasFDerivAt.comp_hasDerivAt 0 (hη_diff 0).hasDerivAt
    dsimp only [Function.comp_def] at hg; rw [hη0, hderiv_η0] at hg
    rw [(hg.inner ℝ ((hη_cd.of_le (by simp)).differentiable_deriv_two 0).hasDerivAt).deriv,
      hη0, hderiv_η0, actionBundleVertGrad_minimizer F hB, inner_zero_left, zero_add]
  have hb := actionFiberObj_airm_hessian_ge_traceMetric F ⟨B.1, hB⟩ S_star Z.1
    (isHermitian_coe_slSymSubspace Z) (trace_coe_slSymSubspace Z)
  rw [← show φ = fun t ↦ actionFiberObj F ⟨B.1, hB⟩ (γ t) from funext fun t ↦ by
    dsimp only [φ, η]; rw [actionBundleChartEnergy_eq_actionFiberObj F hB,
      ContinuousLinearEquiv.symm_apply_apply, detOneExp_detOneLog], hφ_d2] at hb
  rwa [hstep.1, ← hV_eq] at hb

/-- Symmetry of `(actionVertHessianEquiv F hB).symm`. -/
theorem isSymm_actionVertHessianEquiv_symm (F : ActionFrame (n := n) A)
    {B : ActionSymSubspace A} (hB : (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef)
    (v w : slFrobSubmodule n) : inner ℝ ((actionVertHessianEquiv F hB).symm v) w =
      inner ℝ v ((actionVertHessianEquiv F hB).symm w) := by
  let H_B := actionVertHessianEquiv F hB
  nth_rw 1 [← H_B.apply_symm_apply w]; nth_rw 2 [← H_B.apply_symm_apply v]
  rw [actionVertHessianEquiv_apply, actionVertHessianEquiv_apply]
  exact (isSymm_fderiv_actionBundleVertGrad F hB _ _ _).symm

/-- Strict positive definiteness of `(actionVertHessianEquiv F hB).symm` on nonzero directions. -/
theorem posDef_actionVertHessianEquiv_symm (F : ActionFrame (n := n) A)
    {B : ActionSymSubspace A} (hB : (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef)
    {v : slFrobSubmodule n} (hv : v ≠ 0) :
    0 < inner ℝ v ((actionVertHessianEquiv F hB).symm v) := by
  let H_B := actionVertHessianEquiv F hB
  have hpos := posDef_fderiv_actionBundleVertGrad F hB (v := H_B.symm v)
    fun h0 ↦ hv (by simpa using congrArg H_B h0)
  rwa [← actionVertHessianEquiv_apply F hB, H_B.apply_symm_apply] at hpos

/-- Positive semidefiniteness of `(actionVertHessianEquiv F hB).symm`. -/
theorem posSemidef_actionVertHessianEquiv_symm (F : ActionFrame (n := n) A)
    {B : ActionSymSubspace A} (hB : (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef)
    (v : slFrobSubmodule n) : 0 ≤ inner ℝ v ((actionVertHessianEquiv F hB).symm v) :=
  if hv : v = 0 then by subst hv; simp else (posDef_actionVertHessianEquiv_symm F hB hv).le

private lemma uniform_posDef_perturbed_hessian {p n : ℕ}
    (H_B : slFrobSubmodule n ≃L[ℝ] slFrobSubmodule n)
    (hH_pos : ∀ v : slFrobSubmodule n, v ≠ 0 → 0 < inner ℝ (H_B v) v)
    {H_op : EuclideanSpace ℝ (Fin p) × slFrobSubmodule n →
      slFrobSubmodule n →L[ℝ] slFrobSubmodule n} {ξ_star : slFrobSubmodule n} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hHop_cont : ContinuousAt H_op (0, ξ_star))
    (hHop_0 : H_op (0, ξ_star) = (H_B : slFrobSubmodule n →L[ℝ] slFrobSubmodule n)) :
    ∃ (δ₂ ρ₂ : ℝ), 0 < δ₂ ∧ 0 < ρ₂ ∧ ρ₂ ≤ r₀ ∧
      ∀ u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin p)) δ₂,
        ∀ ξ ∈ Metric.ball ξ_star ρ₂, ∀ w ≠ 0, 0 < inner ℝ (H_op (u, ξ) w) w := by
  rcases subsingleton_or_nontrivial (slFrobSubmodule n) with _ | _
  · exact ⟨1, r₀, zero_lt_one, hr₀, le_rfl, fun _ _ _ _ w hw ↦ (hw (Subsingleton.elim w 0)).elim⟩
  · obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := (isCompact_sphere (0 : slFrobSubmodule n) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr zero_le_one)
      (H_B.continuous.inner (𝕜 := ℝ) continuous_id).continuousOn
    let c := inner ℝ (H_B w₀) w₀
    have hc : 0 < c := hH_pos w₀ fun h0 ↦ by simp [h0] at hw₀_mem
    have hc_bound (w : slFrobSubmodule n) : c * ‖w‖ ^ 2 ≤ inner ℝ (H_B w) w := by
      by_cases hw : w = 0; · subst hw; simp
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have hmin : c ≤ inner ℝ (H_B ((‖w‖⁻¹) • w)) ((‖w‖⁻¹) • w) := hw₀_min <| by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le),
          inv_mul_cancel₀ hw_pos.ne']
      rw [show inner ℝ (H_B ((‖w‖⁻¹) • w)) ((‖w‖⁻¹) • w) = (‖w‖ ^ 2)⁻¹ * inner ℝ (H_B w) w by
        rw [map_smul, slFrob_inner_smul_left, slFrob_inner_smul_right]; ring] at hmin
      nlinarith [mul_le_mul_of_nonneg_left hmin (sq_nonneg ‖w‖),
        mul_inv_cancel_left₀ (pow_ne_zero 2 hw_pos.ne') (inner ℝ (H_B w) w)]
    let b := stdOrthonormalBasis ℝ (slFrobSubmodule n)
    let φ (q : EuclideanSpace ℝ (Fin p) × slFrobSubmodule n) := ∑ k, ‖H_op q (b k) - H_B (b k)‖
    have hφ_cont : ContinuousAt φ (0, ξ_star) := tendsto_finsetSum _ fun k _ ↦
      ((hHop_cont.clm_apply continuousAt_const).sub continuousAt_const).norm
    obtain ⟨η₂, hη₂, hball_η₂⟩ := Metric.mem_nhds_iff.mp <| hφ_cont.eventually
      (by rw [show φ (0, ξ_star) = 0 by simp [φ, hHop_0]]; exact Iio_mem_nhds (half_pos hc))
    refine ⟨η₂, min r₀ η₂, hη₂, lt_min hr₀ hη₂, min_le_left _ _, fun u hu ξ hξ w hw ↦ ?_⟩
    have hnorm_w : ‖H_op (u, ξ) w - H_B w‖ ≤ φ (u, ξ) * ‖w‖ := by
      rw [show H_op (u, ξ) w - H_B w = ∑ k, inner ℝ (b k) w • (H_op (u, ξ) (b k) - H_B (b k))
        from by conv_lhs => { rw [← b.sum_repr' w] }; simp only [map_sum, map_smul,
          Finset.sum_sub_distrib, smul_sub]]
      refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun k _ ↦ ?_).trans_eq
        (by rw [← Finset.mul_sum, mul_comm])
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right
        (by simpa [b.orthonormal.1 k] using abs_real_inner_le_norm (b k) w) (norm_nonneg _)
    have hφ_lt : φ (u, ξ) < c / 2 := hball_η₂ <| Metric.mem_ball.mpr <| by
      rw [Prod.dist_eq]
      exact max_lt (by simpa using hu) (lt_of_lt_of_le (by simpa using hξ) (min_le_right _ _))
    have herr : |inner ℝ (H_op (u, ξ) w) w - inner ℝ (H_B w) w| ≤ (c / 2) * ‖w‖ ^ 2 := by
      rw [← inner_sub_left]; exact (abs_real_inner_le_norm _ _).trans <|
        (mul_le_mul_of_nonneg_right hnorm_w (norm_nonneg w)).trans <| by
          rw [mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_right hφ_lt.le (sq_nonneg _)
    nlinarith [hc_bound w, (abs_le.mp herr).1,
      mul_pos hc (sq_pos_iff.mpr (norm_ne_zero_iff.mpr hw))]

private lemma contDiffAt_slFrobGrad {n : ℕ} {f : slFrobSubmodule n → ℝ}
    {ξ : slFrobSubmodule n} (hf : ContDiffAt ℝ (2 : ℕ) f ξ) :
    ContDiffAt ℝ (1 : ℕ) (slFrobGrad f) ξ :=
  (((InnerProductSpace.toDual ℝ (slFrobSubmodule n)).symm.toContinuousLinearMap.contDiff
    (n := (1 : ℕ))).contDiffAt.comp ξ (hf.fderiv_right (m := 1) le_rfl)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp [slFrobGrad_def])

private lemma strictLocalMin_ball_of_posDef_hessian {n : ℕ}
    {E_u : slFrobSubmodule n → ℝ} {grad_u : slFrobSubmodule n → slFrobSubmodule n}
    {ξ_star ξ_loc : slFrobSubmodule n} {r₀ ρ : ℝ} (hρ_le : ρ ≤ r₀)
    (hE_cdOn : ContDiffOn ℝ (2 : ℕ) E_u (Metric.ball ξ_star r₀))
    (hgrad_eq : ∀ ξ ∈ Metric.ball ξ_star r₀, slFrobGrad E_u ξ = grad_u ξ)
    (hloc_mem : ξ_loc ∈ Metric.ball ξ_star ρ) (hloc_0 : grad_u ξ_loc = 0)
    (hpos : ∀ ξ ∈ Metric.ball ξ_star ρ, ∀ w ≠ 0, 0 < inner ℝ (fderiv ℝ grad_u ξ w) w)
    {ξ : slFrobSubmodule n} (hξ : ξ ∈ Metric.ball ξ_star ρ) (hne : ξ ≠ ξ_loc) :
    E_u ξ_loc < E_u ξ := by
  let γ (t : ℝ) : slFrobSubmodule n := ξ_loc + t • (ξ - ξ_loc)
  let g (t : ℝ) : ℝ := E_u (γ t); let S_t : Set ℝ := γ ⁻¹' Metric.ball ξ_star ρ
  have hγ_ball : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.ball ξ_star ρ := fun t ht ↦ by
    rw [show γ t = (1 - t) • ξ_loc + t • ξ by dsimp [γ]; rw [sub_smul, one_smul, smul_sub]; abel]
    exact (convex_ball ξ_star ρ) hloc_mem hξ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ_deriv (t : ℝ) : HasDerivAt γ (ξ - ξ_loc) t := by
    simpa [γ] using (hasDerivAt_id t).smul_const (ξ - ξ_loc)
  have hg_deriv (t : ℝ) (ht : t ∈ S_t) : deriv g t = inner ℝ (grad_u (γ t)) (ξ - ξ_loc) := by
    have ht_r₀ := Metric.ball_subset_ball hρ_le ht
    have hc := (((hE_cdOn.contDiffAt (Metric.isOpen_ball.mem_nhds ht_r₀)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)).deriv
    change deriv g t = _ at hc; rw [hc, ← inner_slFrobGrad, hgrad_eq _ ht_r₀]
  have hgrad_cdAt (τ : slFrobSubmodule n) (hτ : τ ∈ Metric.ball ξ_star r₀) :
      ContDiffAt ℝ (1 : ℕ) grad_u τ := (contDiffAt_slFrobGrad (hE_cdOn.contDiffAt
    (Metric.isOpen_ball.mem_nhds hτ))).congr_of_eventuallyEq <| Filter.eventually_of_mem
      (Metric.isOpen_ball.mem_nhds hτ) fun σ hσ ↦ (hgrad_eq σ hσ).symm
  have hg1_cont : ContinuousOn (deriv g) (Icc 0 1) := ContinuousOn.congr (fun t ht ↦
    (((hgrad_cdAt (γ t) (Metric.ball_subset_ball hρ_le (hγ_ball t ht))).continuousAt.comp
      (hγ_deriv t).continuousAt).inner (𝕜 := ℝ) continuousAt_const).continuousWithinAt)
    fun t ht ↦ hg_deriv t (hγ_ball t ht)
  have hderiv_mono := strictMonoOn_of_deriv_pos (convex_Icc 0 1) hg1_cont fun t ht ↦ by
    have ht_S := hγ_ball t (interior_subset ht)
    have hvt := ((hgrad_cdAt (γ t) (Metric.ball_subset_ball hρ_le ht_S)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    have hgt : HasDerivAt (deriv g) (inner ℝ (fderiv ℝ grad_u (γ t) (ξ - ξ_loc)) (ξ - ξ_loc)) t :=
      ((hvt.inner ℝ (hasDerivAt_const t (ξ - ξ_loc))).congr_deriv (by simp)).congr_of_eventuallyEq
        <| Filter.eventually_of_mem ((Metric.isOpen_ball.preimage (by fun_prop)).mem_nhds ht_S)
          hg_deriv
    rw [hgt.deriv]; exact hpos (γ t) ht_S (ξ - ξ_loc) (sub_ne_zero.mpr hne)
  have hg_mono := strictMonoOn_of_deriv_pos (convex_Icc 0 1) (hE_cdOn.continuousOn.comp
      (continuous_const.add (continuous_id.smul continuous_const)).continuousOn fun t ht ↦
        Metric.ball_subset_ball hρ_le (hγ_ball t ht)) fun t ht ↦ by
    have ht' : t ∈ Ioo (0 : ℝ) 1 := by rwa [interior_Icc] at ht
    rw [← show deriv g 0 = 0 by
      rw [hg_deriv 0 (hγ_ball 0 ⟨le_rfl, zero_le_one⟩)]; simp [γ, hloc_0]]
    exact hderiv_mono ⟨le_rfl, zero_le_one⟩ (Ioo_subset_Icc_self ht') ht'.1
  simpa [g, γ] using hg_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one

private lemma action_interaction_reduced_derivs {d m n p : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}
    (F : ActionFrame (n := n) A) {B : ActionSymSubspace A}
    (hB : (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef) (Δ_chart : Fin p → slFrobSubmodule n → ℝ)
    {U_u : Set (EuclideanSpace ℝ (Fin p))} (hU_open : IsOpen U_u) (h0_mem : 0 ∈ U_u)
    (ξ_loc : EuclideanSpace ℝ (Fin p) → slFrobSubmodule n)
    (hξ_cdOn : ContDiffOn ℝ (1 : ℕ) ξ_loc U_u) (hξ_0 : ξ_loc 0 = actionHiddenMinimizerChart F B)
    (hΔ_on : ∀ u ∈ U_u, ∀ i : Fin p, ContDiffAt ℝ (2 : ℕ) (Δ_chart i) (ξ_loc u))
    (hξ_stat : ∀ u ∈ U_u, slFrobGrad (fun ξ ↦ actionBundleChartEnergy F B ξ +
      ∑ i : Fin p, u i * Δ_chart i ξ) (ξ_loc u) = 0)
    (hξ_deriv0 : fderiv ℝ ξ_loc 0 =
      -((actionVertHessianEquiv F hB).symm.toContinuousLinearMap.comp
        (actionInteractionMap Δ_chart (actionHiddenMinimizerChart F B)))) :
    let ξ_star := actionHiddenMinimizerChart F B; let H_B := actionVertHessianEquiv F hB
    let G_B := actionInteractionMap Δ_chart ξ_star
    let F_bar_loc : EuclideanSpace ℝ (Fin p) → ℝ :=
      fun u ↦ actionBundleChartEnergy F B (ξ_loc u) + ∑ i : Fin p, u i * Δ_chart i (ξ_loc u)
    ContDiffAt ℝ (2 : ℕ) F_bar_loc 0 ∧ HasFDerivAt (fderiv ℝ F_bar_loc)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))).toContinuousLinearMap.comp
        (-(G_B.adjoint.comp (H_B.symm.toContinuousLinearMap.comp G_B)))) 0 := by
  intro ξ_star H_B G_B F_bar_loc
  have hξ_cd0 := hξ_cdOn.contDiffAt (hU_open.mem_nhds h0_mem)
  let L (ξ : slFrobSubmodule n) := ∑ i : Fin p, Δ_chart i ξ • coordCLM' p i
  have hcoord (i : Fin p) (u : EuclideanSpace ℝ (Fin p)) : coordCLM' p i u = u i := rfl
  have hFbar_deriv : ∀ u ∈ U_u, HasFDerivAt F_bar_loc (L (ξ_loc u)) u := fun u hu ↦ by
    have hξ_at := ((hξ_cdOn.contDiffAt (hU_open.mem_nhds hu)).differentiableAt
      (by simp)).hasFDerivAt
    have hE_at := ((contDiff_actionBundleChartEnergy_vertical F hB).differentiable
      (by simp) (ξ_loc u)).hasFDerivAt
    have hΔ_at (i : Fin p) := ((hΔ_on u hu i).differentiableAt (by simp)).hasFDerivAt
    refine ((hE_at.comp u hξ_at).fun_add (HasFDerivAt.fun_sum fun i _ ↦
      (coordCLM' p i).hasFDerivAt.mul ((hΔ_at i).comp u hξ_at))).congr_fderiv ?_
    ext a; have hst := (inner_slFrobGrad (fun ξ ↦ actionBundleChartEnergy F B ξ +
      ∑ i : Fin p, u i * Δ_chart i ξ) (ξ_loc u) (fderiv ℝ ξ_loc u a)).symm.trans
        (by rw [hξ_stat u hu, inner_zero_left])
    rw [(hE_at.fun_add (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      (hΔ_at i).const_mul (u i))).fderiv] at hst
    simp only [L, add_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
      Function.comp_apply, smul_eq_mul, hcoord, Finset.sum_add_distrib] at hst ⊢; linarith
  have hLξ_fderiv : HasFDerivAt (fun u ↦ L (ξ_loc u))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))).toContinuousLinearMap.comp
        (-(G_B.adjoint.comp (H_B.symm.toContinuousLinearMap.comp G_B)))) 0 := by
    refine ((HasFDerivAt.fun_sum fun i _ ↦ ((hΔ_on 0 h0_mem i).differentiableAt
      (by simp)).hasFDerivAt.smul_const (coordCLM' p i)).comp 0
        (hξ_cd0.differentiableAt (by simp)).hasFDerivAt).congr_fderiv ?_
    ext a b; simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearEquiv.coe_coe,
      toDual_clm_apply, inner_neg_left, ContinuousLinearMap.adjoint_inner_left, sum_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, hcoord, smul_eq_mul, hξ_0]
    rw [show fderiv ℝ ξ_loc 0 a = -(H_B.symm (G_B a)) by
      simp only [hξ_deriv0, neg_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe]; rfl,
      show (∑ i : Fin p, fderiv ℝ (Δ_chart i) ξ_star (-(H_B.symm (G_B a))) * b i) =
          -inner ℝ (G_B b) (H_B.symm (G_B a)) by
        simp only [G_B, actionInteractionMap_apply, sum_inner, slFrob_inner_smul_left,
          inner_slFrobGrad, map_neg, neg_mul, Finset.sum_neg_distrib]
        exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _), real_inner_comm]
  have hL_cd : ContDiffAt ℝ (1 : ℕ) (fun u ↦ L (ξ_loc u)) 0 := (ContDiffAt.sum fun i _ ↦
    ((hΔ_on 0 h0_mem i).of_le (by decide)).smul contDiffAt_const).comp 0 hξ_cd0
  refine ⟨contDiffAt_succ_iff_hasFDerivAt.mpr ⟨fun u ↦ L (ξ_loc u), ⟨U_u, hU_open.mem_nhds
      h0_mem, hFbar_deriv⟩, hL_cd⟩, hLξ_fderiv.congr_of_eventuallyEq <|
    Filter.eventually_of_mem (hU_open.mem_nhds h0_mem) fun u hu ↦ (hFbar_deriv u hu).fderiv⟩

private lemma vertical_ift_branch {U E : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [CompleteSpace U] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (vertGrad : U → E → E) (ξ_star : E) (G_B : U →L[ℝ] E) (H_B : E ≃L[ℝ] E)
    (h0 : vertGrad 0 ξ_star = 0)
    (hcd : ContDiffAt ℝ (1 : ℕ) (Function.uncurry vertGrad) (0, ξ_star))
    (hdu : ∀ du : U, fderiv ℝ (Function.uncurry vertGrad) (0, ξ_star) (du, 0) = G_B du)
    (hdξ : ∀ dξ : E, fderiv ℝ (Function.uncurry vertGrad) (0, ξ_star) (0, dξ) = H_B dξ)
    {δ₂ ρ₂ : ℝ} (hδ₂ : 0 < δ₂) (hρ₂ : 0 < ρ₂) :
    ∃ (U_u : Set U) (ρ : ℝ) (ξ_loc : U → E), IsOpen U_u ∧ (0 : U) ∈ U_u ∧
      U_u ⊆ Metric.ball 0 δ₂ ∧ 0 < ρ ∧ ρ ≤ ρ₂ ∧ ContDiffOn ℝ (1 : ℕ) ξ_loc U_u ∧
      ContDiffAt ℝ (1 : ℕ) ξ_loc 0 ∧ ξ_loc 0 = ξ_star ∧
      (∀ u ∈ U_u, ξ_loc u ∈ Metric.ball ξ_star ρ) ∧
      (∀ u ∈ U_u, ∀ ξ ∈ Metric.ball ξ_star ρ, vertGrad u ξ = 0 ↔ ξ = ξ_loc u) ∧
      fderiv ℝ ξ_loc 0 = -(H_B.symm.toContinuousLinearMap.comp G_B) := by
  have hv_at := hcd.differentiableAt (by simp)
  let Φ : U × E → U × E := fun q ↦ (q.1, vertGrad q.1 q.2)
  have hΦ_cd : ContDiffAt ℝ (1 : ℕ) Φ (0, ξ_star) := contDiffAt_fst.prodMk hcd
  let Φ' : (U × E) ≃L[ℝ] (U × E) :=
    { toFun := fun q ↦ (q.1, G_B q.1 + H_B q.2), invFun := fun q ↦ (q.1, H_B.symm (q.2 - G_B q.1))
      map_add' := fun _ _ ↦ Prod.ext rfl (by simp [add_add_add_comm])
      map_smul' := fun _ _ ↦ Prod.ext rfl (by simp [smul_add])
      left_inv := fun _ ↦ Prod.ext rfl (by simp), right_inv := fun _ ↦ Prod.ext rfl (by simp)
      continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
  have hΦ'_has : HasFDerivAt Φ (Φ' : (U × E) →L[ℝ] (U × E)) (0, ξ_star) :=
    (hasFDerivAt_fst.prodMk hv_at.hasFDerivAt).congr_fderiv <| ContinuousLinearMap.ext
      fun ⟨du, dξ⟩ ↦ Prod.ext rfl <| by
        change fderiv ℝ (Function.uncurry vertGrad) (0, ξ_star) (du, dξ) = G_B du + H_B dξ
        rw [show (du, dξ) = (du, (0 : E)) + (0, dξ) from
          Prod.ext (add_zero du).symm (zero_add _).symm, map_add, hdu du, hdξ dξ]
  let ψ := hΦ_cd.localInverse hΦ'_has (by simp); let ξ_loc : U → E := fun u ↦ (ψ (u, 0)).2
  have hΦ_pt : Φ (0, ξ_star) = (0, (0 : E)) := Prod.ext rfl h0
  have hψ_at := hΦ_pt ▸ hΦ_cd.to_localInverse hΦ'_has (by simp)
  have hs := hΦ_cd.hasStrictFDerivAt hΦ'_has (by simp)
  have hξ_at0 : ContDiffAt ℝ (1 : ℕ) ξ_loc 0 :=
    contDiffAt_snd.comp (0 : U) (hψ_at.comp (0 : U) (contDiffAt_id.prodMk contDiffAt_const))
  have hξ_0 : ξ_loc 0 = ξ_star := by
    have h := hs.localInverse_apply_image
    change ψ (Φ (0, ξ_star)) = (0, ξ_star) at h; rw [hΦ_pt] at h; exact congrArg Prod.snd h
  obtain ⟨ε_L, hε_L, hball_L⟩ := Metric.mem_nhds_iff.mp hs.eventually_left_inverse
  let ρ : ℝ := min ρ₂ (ε_L / 2); have hρ : 0 < ρ := lt_min hρ₂ (half_pos hε_L)
  have hline : Tendsto (fun u : U ↦ (u, (0 : E))) (𝓝 0) (𝓝 (0, 0)) :=
    continuousAt_id.prodMk continuousAt_const
  obtain ⟨δ_u, hδ_u, hball_u⟩ := Metric.mem_nhds_iff.mp <|
    Filter.inter_mem (Metric.ball_mem_nhds 0 hδ₂) <|
    Filter.inter_mem (Metric.ball_mem_nhds 0 hε_L) <|
    Filter.inter_mem (hline.eventually (hψ_at.eventually (by simp))) <|
    Filter.inter_mem ((by simpa [hξ_0] using hξ_at0.continuousAt.tendsto : Tendsto ξ_loc (𝓝 0)
      (𝓝 ξ_star)).eventually (Metric.ball_mem_nhds ξ_star hρ)) <|
    hline.eventually (hΦ_pt ▸ hs.eventually_right_inverse)
  have hstat_u : ∀ u ∈ Metric.ball 0 δ_u, vertGrad u (ξ_loc u) = 0 := fun u hu ↦ by
    have h := (hball_u hu).2.2.2.2; have h1 : (ψ (u, 0)).1 = u := congrArg Prod.fst h
    have h2 : vertGrad (ψ (u, 0)).1 (ψ (u, 0)).2 = 0 := congrArg Prod.snd h
    dsimp only [ξ_loc]; rwa [h1] at h2
  have hξ_deriv0 : fderiv ℝ ξ_loc 0 = -(H_B.symm.toContinuousLinearMap.comp G_B) := by
    have hc := fderiv_comp_prod (x := (0 : U)) (by simpa [hξ_0] using hv_at)
      (hξ_at0.differentiableAt (by simp))
    have hstat_ev : (fun x' ↦ Function.uncurry vertGrad (x', ξ_loc x')) =ᶠ[𝓝 0] 0 :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_u)) hstat_u
    rw [hstat_ev.fderiv_eq, hξ_0] at hc; refine ContinuousLinearMap.ext fun a ↦ H_B.injective ?_
    have ha := DFunLike.congr_fun hc a; simp only [fderiv_zero, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe,
      neg_apply, ContinuousLinearEquiv.apply_symm_apply, map_neg] at ha ⊢
    rw [show (a, fderiv ℝ ξ_loc 0 a) = (a, (0 : E)) + (0, fderiv ℝ ξ_loc 0 a) from
      Prod.ext (add_zero a).symm (zero_add _).symm, map_add, hdu a, hdξ] at ha
    exact eq_neg_of_add_eq_zero_right ha.symm
  refine ⟨Metric.ball 0 δ_u, ρ, ξ_loc, Metric.isOpen_ball, Metric.mem_ball_self hδ_u,
    fun _ hu ↦ (hball_u hu).1, hρ, min_le_left _ _, fun u hu ↦ (contDiffAt_snd.comp u
      ((hball_u hu).2.2.1.comp u (contDiffAt_id.prodMk contDiffAt_const))).contDiffWithinAt,
    hξ_at0, hξ_0, fun u hu ↦ (hball_u hu).2.2.2.1,
    fun u hu ξ hξ ↦ ⟨fun h0' ↦ ?_, fun h ↦ h ▸ hstat_u u hu⟩, hξ_deriv0⟩
  have hinv := hball_L (show (u, ξ) ∈ Metric.ball (0, ξ_star) ε_L by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(hball_u hu).2.1, lt_of_lt_of_le hξ ((min_le_right _ _).trans (half_lt_self hε_L).le)⟩)
  rw [Set.mem_ofPred_eq, show Φ (u, ξ) = (u, (0 : E)) from Prod.ext rfl h0'] at hinv
  exact (congrArg Prod.snd hinv).symm

/-- **Action interaction response:** for $C^2$ perturbations $\Delta_i$ near
$\xi_\star(B)$, there exist an open neighborhood $U_u$ of $0$, radius $\rho > 0$, and a unique
$C^1$ local critical branch $u \mapsto \xi_{\mathrm{loc}}(u) \in B(\xi_\star, \rho)$ that is
a strict local minimizer, with $D_u \xi_{\mathrm{loc}}(0) = -H_B^{-1} G_B$ and
$D^2_{uu} \bar{F}_B^{\mathrm{loc}}(0) = -G_B^* H_B^{-1} G_B \preceq 0$. -/
theorem action_interaction_response (F : ActionFrame (n := n) A)
    {B : ActionSymSubspace A} (hB : (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef)
    {p : ℕ} (Δ_chart : Fin p → slFrobSubmodule n → ℝ)
    (hΔ : ∀ i : Fin p, ContDiffAt ℝ (2 : ℕ) (Δ_chart i) (actionHiddenMinimizerChart F B)) :
    let ξ_star := actionHiddenMinimizerChart F B; let H_B := actionVertHessianEquiv F hB
    let G_B := actionInteractionMap Δ_chart ξ_star
    let E_chart : EuclideanSpace ℝ (Fin p) → slFrobSubmodule n → ℝ :=
      fun u ξ ↦ actionBundleChartEnergy F B ξ + ∑ i : Fin p, u i * Δ_chart i ξ
    ∃ (U_u : Set (EuclideanSpace ℝ (Fin p))) (ρ : ℝ)
      (ξ_loc : EuclideanSpace ℝ (Fin p) → slFrobSubmodule n),
      IsOpen U_u ∧ (0 : EuclideanSpace ℝ (Fin p)) ∈ U_u ∧ 0 < ρ ∧
        ContDiffOn ℝ (1 : ℕ) ξ_loc U_u ∧ ContDiffAt ℝ (1 : ℕ) ξ_loc 0 ∧ ξ_loc 0 = ξ_star ∧
        (∀ u ∈ U_u, ξ_loc u ∈ Metric.ball ξ_star ρ) ∧
        (∀ u ∈ U_u, ∀ ξ ∈ Metric.ball ξ_star ρ, slFrobGrad (E_chart u) ξ = 0 ↔ ξ = ξ_loc u) ∧
        (∀ u ∈ U_u, ∀ ξ ∈ Metric.ball ξ_star ρ, ξ ≠ ξ_loc u →
          E_chart u (ξ_loc u) < E_chart u ξ) ∧
        fderiv ℝ ξ_loc 0 = -(H_B.symm.toContinuousLinearMap.comp G_B) ∧
        (let F_bar_loc : EuclideanSpace ℝ (Fin p) → ℝ := fun u ↦ E_chart u (ξ_loc u)
         ContDiffAt ℝ (2 : ℕ) F_bar_loc 0 ∧ HasFDerivAt (fderiv ℝ F_bar_loc)
           ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))).toContinuousLinearMap.comp
             (-(G_B.adjoint.comp (H_B.symm.toContinuousLinearMap.comp G_B)))) 0 ∧
         (∀ a b : EuclideanSpace ℝ (Fin p),
           fderiv ℝ (fderiv ℝ F_bar_loc) 0 a b = -inner ℝ (G_B a) (H_B.symm (G_B b))) ∧
         (∀ a : EuclideanSpace ℝ (Fin p), fderiv ℝ (fderiv ℝ F_bar_loc) 0 a a ≤ 0)) := by
  intro ξ_star H_B G_B E_chart
  have := FiniteDimensional.completeSpace ℝ (EuclideanSpace ℝ (Fin p))
  have := FiniteDimensional.completeSpace ℝ (slFrobSubmodule n)
  let gE := contDiff_actionBundleChartEnergy_vertical F hB
  let gV := contDiff_actionBundleVertGrad_vertical F hB
  obtain ⟨r₀, hr₀, hball_r₀⟩ := Metric.mem_nhds_iff.mp
    (Filter.eventually_all.mpr fun i ↦ (hΔ i).eventually (by simp))
  let vertGrad : EuclideanSpace ℝ (Fin p) → slFrobSubmodule n → slFrobSubmodule n :=
    fun u ξ ↦ actionBundleVertGrad F B ξ + ∑ i : Fin p, u i • slFrobGrad (Δ_chart i) ξ
  have hgrad_eq : ∀ u {ξ}, ξ ∈ Metric.ball ξ_star r₀ →
      slFrobGrad (E_chart u) ξ = vertGrad u ξ := fun u ξ hξ ↦ by
    have hd := ((gE.differentiable (by simp)) ξ).hasFDerivAt.fun_add (HasFDerivAt.fun_sum
      (u := Finset.univ) fun i _ ↦
        (((hball_r₀ hξ i).differentiableAt (by simp)).hasFDerivAt).const_mul (u i))
    rw [slFrobGrad_def, hd.fderiv]; change (InnerProductSpace.toDual ℝ
      (slFrobSubmodule n)).symm.toContinuousLinearMap _ = _
    rw [map_add, map_sum]; simp only [map_smul]
    exact congrArg (· + _) (actionBundleVertGrad_def F B ξ).symm
  have hgradΔ_cd (i : Fin p) := contDiffAt_slFrobGrad (hΔ i)
  have hvert_cd : ContDiffAt ℝ (1 : ℕ) (Function.uncurry vertGrad) (0, ξ_star) :=
    ((gV.of_le le_top).contDiffAt.comp (0, ξ_star) contDiffAt_snd).add <| ContDiffAt.sum fun i _ ↦
      (((coordCLM' p i).contDiff (n := (1 : ℕ))).contDiffAt.comp (0, ξ_star) contDiffAt_fst).smul
        (ContDiffAt.comp (g := slFrobGrad (Δ_chart i)) (0, ξ_star) (hgradΔ_cd i) contDiffAt_snd)
  have hv_at := hvert_cd.differentiableAt (by simp)
  have hvert_du (du : EuclideanSpace ℝ (Fin p)) :
      fderiv ℝ (Function.uncurry vertGrad) (0, ξ_star) (du, 0) = G_B du := by
    change (fderiv ℝ (Function.uncurry vertGrad) (0, ξ_star)).comp
      (ContinuousLinearMap.inl ℝ _ (slFrobSubmodule n)) du = G_B du
    rw [← fderiv_comp_fst hv_at, show (fun u ↦ Function.uncurry vertGrad (u, ξ_star)) = fun u ↦
        actionBundleVertGrad F B ξ_star + G_B u from funext fun u ↦ by simp [vertGrad, G_B],
      ((hasFDerivAt_const (actionBundleVertGrad F B ξ_star) 0).fun_add G_B.hasFDerivAt).fderiv]
    simp
  have hvert_dξ (dξ : slFrobSubmodule n) :
      fderiv ℝ (Function.uncurry vertGrad) (0, ξ_star) (0, dξ) = H_B dξ := by
    change (fderiv ℝ (Function.uncurry vertGrad) (0, ξ_star)).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin p)) _) dξ = H_B dξ
    rw [← fderiv_comp_snd hv_at, show (fun ξ ↦ Function.uncurry vertGrad (0, ξ)) =
        actionBundleVertGrad F B from funext fun ξ ↦ by simp [vertGrad],
      actionVertHessianEquiv_apply]
  let H_op : EuclideanSpace ℝ (Fin p) × slFrobSubmodule n →
      slFrobSubmodule n →L[ℝ] slFrobSubmodule n := fun q ↦
    fderiv ℝ (actionBundleVertGrad F B) q.2 +
      ∑ i : Fin p, q.1 i • fderiv ℝ (slFrobGrad (Δ_chart i)) q.2
  have hHop_eq : ∀ u, ∀ ξ ∈ Metric.ball ξ_star r₀, fderiv ℝ (vertGrad u) ξ = H_op (u, ξ) :=
    fun u ξ hξ ↦ ((gV.differentiable (by simp)) ξ).hasFDerivAt.add (HasFDerivAt.fun_sum fun i _ ↦
      ((contDiffAt_slFrobGrad (hball_r₀ hξ i)).differentiableAt (by simp)).hasFDerivAt.const_smul
        (u i)) |>.fderiv
  have hHop_cont : ContinuousAt H_op (0, ξ_star) :=
    ((gV.continuous_fderiv (by simp)).continuousAt.comp continuousAt_snd).add <|
      tendsto_finsetSum _ fun i _ ↦ ((coordCLM' p i).continuous.continuousAt.comp
        continuousAt_fst).smul (ContinuousAt.comp (g := fderiv ℝ (slFrobGrad (Δ_chart i)))
          ((hgradΔ_cd i).continuousAt_fderiv (by simp)) continuousAt_snd)
  obtain ⟨δ₂, ρ₂, hδ₂, hρ₂, hρ₂_le, hpos_H⟩ := uniform_posDef_perturbed_hessian H_B
    (fun w hw ↦ actionVertHessianEquiv_apply F hB w ▸ posDef_fderiv_actionBundleVertGrad F hB hw)
    hr₀ hHop_cont (by ext v; simp [H_op, H_B, ξ_star, actionVertHessianEquiv_apply])
  obtain ⟨U_u, ρ, ξ_loc, hU_open, h0_mem, hU_sub, hρ, hρ_le_ρ₂, hξ_cdOn, hξ_cd0, hξ_0,
    hξ_ball, hξ_uniq, hξ_deriv0⟩ := vertical_ift_branch vertGrad ξ_star G_B H_B
    (by simp [vertGrad, ξ_star, actionBundleVertGrad_minimizer F hB])
    hvert_cd hvert_du hvert_dξ hδ₂ hρ₂
  have hρ_le : ρ ≤ r₀ := hρ_le_ρ₂.trans hρ₂_le
  have huniq : ∀ u ∈ U_u, ∀ ξ ∈ Metric.ball ξ_star ρ,
      slFrobGrad (E_chart u) ξ = 0 ↔ ξ = ξ_loc u := fun u hu ξ hξ ↦
    (hgrad_eq u (Metric.ball_subset_ball hρ_le hξ)).symm ▸ hξ_uniq u hu ξ hξ
  obtain ⟨hFbar_cd, hFbar_has⟩ := action_interaction_reduced_derivs F hB Δ_chart hU_open h0_mem
    ξ_loc hξ_cdOn hξ_0 (fun u hu ↦ hball_r₀ (Metric.ball_subset_ball hρ_le (hξ_ball u hu)))
    (fun u hu ↦ (huniq u hu (ξ_loc u) (hξ_ball u hu)).mpr rfl) hξ_deriv0
  have hM (a b : EuclideanSpace ℝ (Fin p)) : fderiv ℝ (fderiv ℝ (fun u ↦ E_chart u (ξ_loc u))) 0 a
      b = -inner ℝ (G_B a) (H_B.symm (G_B b)) := by
    rw [hFbar_has.fderiv]; simp only [ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearEquiv.coe_coe, toDual_clm_apply, inner_neg_left,
      ContinuousLinearMap.adjoint_inner_left, isSymm_actionVertHessianEquiv_symm F hB]; rfl
  refine ⟨U_u, ρ, ξ_loc, hU_open, h0_mem, hρ, hξ_cdOn, hξ_cd0, hξ_0, hξ_ball, huniq,
    fun u hu ξ hξ hne ↦ strictLocalMin_ball_of_posDef_hessian hρ_le
      (fun τ hτ ↦ ((gE.contDiffAt.of_le (by simp)).add (ContDiffAt.sum fun i _ ↦
        contDiffAt_const.mul (hball_r₀ hτ i))).contDiffWithinAt) (fun τ hτ ↦ hgrad_eq u hτ)
      (hξ_ball u hu) ((hξ_uniq u hu (ξ_loc u) (hξ_ball u hu)).mpr rfl) (fun τ hτ w hw ↦
        hHop_eq u τ (Metric.ball_subset_ball hρ_le hτ) ▸
          hpos_H u (hU_sub hu) τ (Metric.ball_subset_ball hρ_le_ρ₂ hτ) w hw) hξ hne,
    hξ_deriv0, hFbar_cd, hFbar_has, hM, fun a ↦
      hM a a ▸ neg_nonpos.mpr (posSemidef_actionVertHessianEquiv_symm F hB (G_B a))⟩

/-- **Ambient `Matrix (Fin n) (Fin n) ℝ` pullback regularity:** any `C^2` matrix functional on
`Matrix (Fin n) (Fin n) ℝ` at `S` pulls back to a `C^2` functional on `slFrobSubmodule n`. -/
theorem contDiffAt_detOneChart_of_matrix {φ : Matrix (Fin n) (Fin n) ℝ → ℝ} {S : DetOneSPD n}
    (hφ : ContDiffAt ℝ (2 : ℕ) φ (S.toPosDef : Matrix (Fin n) (Fin n) ℝ)) :
    ContDiffAt ℝ (2 : ℕ) (fun ξ : slFrobSubmodule n ↦
      φ ((detOneExp ((slFrobEquiv n).symm ξ) : DetOneSPD n) : Matrix (Fin n) (Fin n) ℝ))
      (slFrobEquiv n (detOneLog S)) :=
  ContDiffAt.comp (E := slFrobSubmodule n) (F := Matrix (Fin n) (Fin n) ℝ) (G := ℝ)
    (slFrobEquiv n (detOneLog S))
    (by simpa [ContinuousLinearEquiv.symm_apply_apply, detOneExp_detOneLog] using hφ)
    ((contDiff_detOneExp.comp
      (slFrobEquiv n).symm.toContinuousLinearMap.contDiff).of_le le_top).contDiffAt

/-- **Action interaction response on `DetOneSPD n`:** lifting manifold perturbations
`Δ : Fin p → DetOneSPD n → ℝ` smooth in exponential coordinates to `perturbedActionFiberObj`. -/
theorem action_interaction_response_detOneSPD (F : ActionFrame (n := n) A)
    {B : ActionSymSubspace A} (hB : (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef)
    {p : ℕ} (Δ : Fin p → DetOneSPD n → ℝ)
    (hΔ : ∀ i : Fin p, ContDiffAt ℝ (2 : ℕ)
      (fun ξ : slFrobSubmodule n ↦ Δ i (detOneExp ((slFrobEquiv n).symm ξ)))
      (actionHiddenMinimizerChart F B)) :
    let B₀ : ActionBase A := ⟨B.1, hB⟩; let S_star := actionHiddenMinimizer F B₀
    let ξ_star := actionHiddenMinimizerChart F B; let H_B := actionVertHessianEquiv F hB
    let Δ_chart : Fin p → slFrobSubmodule n → ℝ :=
      fun i ξ ↦ Δ i (detOneExp ((slFrobEquiv n).symm ξ))
    let G_B := actionInteractionMap Δ_chart ξ_star
    ∃ (U_u : Set (EuclideanSpace ℝ (Fin p))) (ρ_S : ℝ)
      (S_loc : EuclideanSpace ℝ (Fin p) → DetOneSPD n),
      IsOpen U_u ∧ (0 : EuclideanSpace ℝ (Fin p)) ∈ U_u ∧ 0 < ρ_S ∧ S_loc 0 = S_star ∧
        ContDiffOn ℝ (1 : ℕ) (fun u ↦ slFrobEquiv n (detOneLog (S_loc u))) U_u ∧
        (∀ u ∈ U_u, S_loc u ∈ Metric.ball S_star ρ_S) ∧
        (∀ u ∈ U_u, ∀ S ∈ Metric.ball S_star ρ_S, S ≠ S_loc u →
          perturbedActionFiberObj F B₀ (fun i _ S' ↦ Δ i S') (S_loc u) u <
            perturbedActionFiberObj F B₀ (fun i _ S' ↦ Δ i S') S u) ∧
        fderiv ℝ (fun u ↦ slFrobEquiv n (detOneLog (S_loc u))) 0 =
          -(H_B.symm.toContinuousLinearMap.comp G_B) ∧
        (let F_bar_loc : EuclideanSpace ℝ (Fin p) → ℝ :=
          fun u ↦ perturbedActionFiberObj F B₀ (fun i _ S' ↦ Δ i S') (S_loc u) u
         ContDiffAt ℝ (2 : ℕ) F_bar_loc 0 ∧ HasFDerivAt (fderiv ℝ F_bar_loc)
           ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))).toContinuousLinearMap.comp
             (-(G_B.adjoint.comp (H_B.symm.toContinuousLinearMap.comp G_B)))) 0 ∧
         (∀ a b : EuclideanSpace ℝ (Fin p),
           fderiv ℝ (fderiv ℝ F_bar_loc) 0 a b = -inner ℝ (G_B a) (H_B.symm (G_B b))) ∧
         (∀ a : EuclideanSpace ℝ (Fin p), fderiv ℝ (fderiv ℝ F_bar_loc) 0 a a ≤ 0)) := by
  intro B₀ S_star ξ_star H_B Δ_chart G_B
  obtain ⟨U_u, ρ, ξ_loc, hU_open, h0_mem, hρ, hξ_cdOn, hξ_cd0, hξ_0, _, _, hξ_strict,
    hξ_deriv, hFbar⟩ := action_interaction_response F hB Δ_chart hΔ
  let toChart (S : DetOneSPD n) : slFrobSubmodule n := slFrobEquiv n (detOneLog S)
  let fromChart (ξ : slFrobSubmodule n) : DetOneSPD n := detOneExp ((slFrobEquiv n).symm ξ)
  let S_loc (u : EuclideanSpace ℝ (Fin p)) : DetOneSPD n := fromChart (ξ_loc u)
  have ht_tend : Tendsto toChart (𝓝 S_star) (𝓝 ξ_star) := by
    have ht := ((continuous_detOneLog_chart n).continuousAt (x := S_star)).tendsto
    rwa [show slFrobEquiv n (detOneLog S_star) = ξ_star from
      (actionHiddenMinimizerChart_apply_posDef F hB).symm] at ht
  obtain ⟨ρ_S, hρ_S, hball_S⟩ := Metric.mem_nhds_iff.mp (ht_tend (Metric.ball_mem_nhds ξ_star hρ))
  have hSloc_0 : S_loc 0 = S_star := by
    dsimp [S_loc, fromChart]; rw [hξ_0, actionHiddenMinimizerChart_apply_posDef F hB]; simp; rfl
  obtain ⟨δ_S, hδ_S, hball_uS⟩ := Metric.mem_nhds_iff.mp <|
    (hSloc_0 ▸ ((continuous_detOneExp_chart n).continuousAt.comp hξ_cd0.continuousAt).tendsto :
      Tendsto S_loc (𝓝 0) (𝓝 S_star)) (Metric.ball_mem_nhds S_star hρ_S)
  have hF_eq (u) (S) : perturbedActionFiberObj F B₀ (fun i _ S' ↦ Δ i S') S u =
      actionBundleChartEnergy F B (toChart S) + ∑ i : Fin p, u i * Δ_chart i (toChart S) := by
    dsimp [B₀, toChart, Δ_chart]; rw [perturbedActionFiberObj_def,
      actionBundleChartEnergy_eq_actionFiberObj F hB]; simp
  have htoChart (u) : toChart (S_loc u) = ξ_loc u := by simp [toChart, S_loc, fromChart]
  have hchart_eq : (fun u ↦ slFrobEquiv n (detOneLog (S_loc u))) = ξ_loc := funext htoChart
  have hFbar_eq : (fun u ↦ perturbedActionFiberObj F B₀ (fun i _ S' ↦ Δ i S') (S_loc u) u) =
      fun u ↦ actionBundleChartEnergy F B (ξ_loc u) + ∑ i : Fin p, u i * Δ_chart i (ξ_loc u) :=
    funext fun u ↦ by rw [hF_eq, htoChart]
  refine ⟨U_u ∩ Metric.ball 0 δ_S, ρ_S, S_loc, hU_open.inter Metric.isOpen_ball,
    ⟨h0_mem, Metric.mem_ball_self hδ_S⟩, hρ_S, hSloc_0,
    hchart_eq ▸ hξ_cdOn.mono inter_subset_left, fun u hu ↦ hball_uS hu.2,
    fun u hu S hS hne ↦ ?_, hchart_eq ▸ hξ_deriv, hFbar_eq ▸ hFbar⟩
  rw [hF_eq, htoChart, hF_eq]; exact hξ_strict u hu.1 (toChart S) (hball_S hS) fun heq ↦
    hne (by simpa [fromChart, toChart] using congrArg fromChart heq)

end ActionInteractionResponse

/-! ### 3. Canonical section chain rule (`D_B s_A = D_B Φ_A + D_Σ Φ_A [D_B Σ_⋆]`) -/

section SectionChainRule

variable {d m n : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}

/-- Bundle map $\Phi_A(B, \xi) = \exp(\Phi_{\mathrm{fwd}}(B, \mathrm{slFrobEquiv}^{-1}(\xi)))$
in ambient $d \times d$ matrix coordinates on `ActionSymSubspace A × slFrobSubmodule n`. -/
def logBundleMap (F : ActionFrame (n := n) A)
    (p : ActionSymSubspace A × slFrobSubmodule n) : Matrix (Fin d) (Fin d) ℝ :=
  ((detOneExp (actionBundleChartForward F (p.1, (slFrobEquiv n).symm p.2)) : DetOneSPD d) :
    Matrix (Fin d) (Fin d) ℝ)

/-- Definitional equality for `logBundleMap`. -/
theorem logBundleMap_def (F : ActionFrame (n := n) A)
    (p : ActionSymSubspace A × slFrobSubmodule n) :
    logBundleMap F p = ((detOneExp (actionBundleChartForward F
      (p.1, (slFrobEquiv n).symm p.2)) : DetOneSPD d) : Matrix (Fin d) (Fin d) ℝ) := by rfl

/-- On the admissible cone, `logBundleMap F (B, ξ)` matches `actionBundleMap`. -/
theorem logBundleMap_apply_posDef (F : ActionFrame (n := n) A)
    {B : ActionSymSubspace A} (hB : (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef)
    (ξ : slFrobSubmodule n) :
    logBundleMap F (B, ξ) = ((actionBundleMap F ⟨B.1, hB⟩
      (detOneExp ((slFrobEquiv n).symm ξ)) : PosDefMatrix (Fin d)) :
        Matrix (Fin d) (Fin d) ℝ) := by
  rw [logBundleMap_def, actionBundleChartForward_apply_posDef F hB, detOneExp_detOneLog]

/-- Evaluating `logBundleMap F` at the chart minimizer recovers `canonicalController`. -/
theorem logBundleMap_minimizer (F : ActionFrame (n := n) A)
    {B : ActionSymSubspace A} (hB : (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef) :
    logBundleMap F (B, actionHiddenMinimizerChart F B) =
      ((canonicalController F.mulVec_injective F.dim_lt ⟨B.1, hB⟩ : PosDefMatrix (Fin d)) :
        Matrix (Fin d) (Fin d) ℝ) := by
  rw [logBundleMap_apply_posDef F hB, actionHiddenMinimizerChart_apply_posDef F hB,
    ContinuousLinearEquiv.symm_apply_apply, detOneExp_detOneLog,
    canonicalController_eq_actionBundleMap]

/-- Real-analyticity (`ContDiffOn ℝ ω`) of `logBundleMap F` on the open admissible cone. -/
theorem contDiffOn_logBundleMap (F : ActionFrame (n := n) A) :
    ContDiffOn ℝ ω (logBundleMap F)
      ({B : ActionSymSubspace A | (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef} ×ˢ Set.univ) :=
  contDiff_detOneExp.comp_contDiffOn <| (contDiffOn_actionBundleChartForward F).comp
    (contDiff_fst.prodMk ((slFrobEquiv n).symm.toContinuousLinearMap.contDiff.comp
      contDiff_snd)).contDiffOn fun _ hp ↦ ⟨hp.1, trivial⟩

/-- **Hidden-coordinate base susceptibility:**
$D_B \xi_\star(B_0) = -H_{B_0}^{-1} \bigl(D_B \nabla_\xi E(B_0, \xi_\star(B_0))\bigr)$. -/
theorem fderiv_actionHiddenMinimizerChart_eq (F : ActionFrame (n := n) A)
    {B₀ : ActionSymSubspace A} (hB₀ : (Aᵀ * (B₀ : Matrix (Fin d) (Fin m) ℝ)).PosDef) :
    let ξ₀ := actionHiddenMinimizerChart F B₀; let H_B := actionVertHessianEquiv F hB₀
    fderiv ℝ (actionHiddenMinimizerChart F) B₀ = -(H_B.symm.toContinuousLinearMap.comp
      (fderiv ℝ (fun B ↦ actionBundleVertGrad F B ξ₀) B₀)) := by
  intro ξ₀ H_B; have hU := isOpen_actionBase_symSubspace A
  have hg := ((contDiffOn_actionBundleVertGrad F).contDiffAt ((hU.prod isOpen_univ).mem_nhds
    (x := (B₀, ξ₀)) ⟨hB₀, trivial⟩)).differentiableAt (by simp)
  have hξ := ((contDiffOn_actionHiddenMinimizerChart F).contDiffAt
    (hU.mem_nhds hB₀)).differentiableAt (by simp)
  have hc := fderiv_comp_prod (x := B₀) (by simpa [ξ₀] using hg) hξ
  have hstat_ev : (fun x' ↦ Function.uncurry (actionBundleVertGrad F)
      (x', actionHiddenMinimizerChart F x')) =ᶠ[𝓝 B₀] 0 :=
    Filter.eventually_of_mem (hU.mem_nhds hB₀) fun _ hB ↦ actionBundleVertGrad_minimizer F hB
  rw [hstat_ev.fderiv_eq] at hc
  refine ContinuousLinearMap.ext fun dB ↦ ?_
  have hd := DFunLike.congr_fun hc dB; simp only [fderiv_zero, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply] at hd
  change 0 = fderiv ℝ (Function.uncurry (actionBundleVertGrad F)) (B₀, ξ₀)
    (dB, fderiv ℝ (actionHiddenMinimizerChart F) B₀ dB) at hd
  rw [show (dB, fderiv ℝ (actionHiddenMinimizerChart F) B₀ dB) = ContinuousLinearMap.inl ℝ _
      (slFrobSubmodule n) dB + ContinuousLinearMap.inr ℝ (ActionSymSubspace A) _
        (fderiv ℝ (actionHiddenMinimizerChart F) B₀ dB) from
      Prod.ext (add_zero dB).symm (zero_add _).symm, map_add, ← ContinuousLinearMap.comp_apply,
    ← fderiv_comp_fst hg, ← ContinuousLinearMap.comp_apply, ← fderiv_comp_snd hg] at hd
  dsimp only [Function.uncurry] at hd; rw [← actionVertHessianEquiv_apply F hB₀] at hd
  have hr := congrArg H_B.symm (eq_neg_of_add_eq_zero_right hd.symm)
  rwa [ContinuousLinearEquiv.symm_apply_apply, map_neg] at hr

/-- Base derivative of `B ↦ detOneLog (actionHiddenMinimizer F B)` on the admissible cone. -/
theorem fderiv_detOneLog_actionHiddenMinimizer_eq (F : ActionFrame (n := n) A)
    {B₀ : ActionSymSubspace A} (hB₀ : (Aᵀ * (B₀ : Matrix (Fin d) (Fin m) ℝ)).PosDef) :
    let ξ₀ := actionHiddenMinimizerChart F B₀; let H_B := actionVertHessianEquiv F hB₀
    fderiv ℝ (fun B : ActionSymSubspace A ↦ let _ := Classical.propDecidable
        if hB : (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef then
          detOneLog (actionHiddenMinimizer F ⟨B.1, hB⟩) else 0) B₀ =
      (slFrobEquiv n).symm.toContinuousLinearMap.comp (-(H_B.symm.toContinuousLinearMap.comp
        (fderiv ℝ (fun B ↦ actionBundleVertGrad F B ξ₀) B₀))) := by
  intro ξ₀ H_B; have hU := isOpen_actionBase_symSubspace A
  have hev : (fun B : ActionSymSubspace A ↦ let _ := Classical.propDecidable
        if hB : (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef then
          detOneLog (actionHiddenMinimizer F ⟨B.1, hB⟩) else 0) =ᶠ[𝓝 B₀]
      (slFrobEquiv n).symm.toContinuousLinearMap ∘ actionHiddenMinimizerChart F :=
    Filter.eventually_of_mem (hU.mem_nhds hB₀) fun B hB ↦ by
      classical
      have hB' : (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef := hB
      simp [dite_eq_left hB', actionHiddenMinimizerChart_apply_posDef F hB']
  have hξ := ((contDiffOn_actionHiddenMinimizerChart F).contDiffAt
    (hU.mem_nhds hB₀)).differentiableAt (by simp)
  rw [hev.fderiv_eq, ((slFrobEquiv n).symm.toContinuousLinearMap.hasFDerivAt.comp B₀
    hξ.hasFDerivAt).fderiv, fderiv_actionHiddenMinimizerChart_eq F hB₀]

/-- **Canonical section chain rule:**
$D_B s_A = D_B \Phi_A + D_\Sigma \Phi_A [D_B \Sigma_\star]$ at every admissible base point
$B_0 \in \mathcal{B}_A$. -/
theorem fderiv_canonicalController_eq_chain (F : ActionFrame (n := n) A)
    (hA : Function.Injective A.mulVec) (hlt : m < d)
    {B₀ : ActionSymSubspace A} (hB₀ : (Aᵀ * (B₀ : Matrix (Fin d) (Fin m) ℝ)).PosDef) :
    let ξ₀ := actionHiddenMinimizerChart F B₀
    fderiv ℝ (fun B : ActionSymSubspace A ↦ let _ := Classical.propDecidable
        if hB : (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef then
          ((canonicalController hA hlt ⟨B.1, hB⟩ : PosDefMatrix (Fin d)) :
            Matrix (Fin d) (Fin d) ℝ) else 0) B₀ =
      fderiv ℝ (fun B ↦ logBundleMap F (B, ξ₀)) B₀ + (fderiv ℝ (fun ξ ↦ logBundleMap F (B₀, ξ))
        ξ₀).comp (fderiv ℝ (actionHiddenMinimizerChart F) B₀) := by
  intro ξ₀; have hU := isOpen_actionBase_symSubspace A
  have hev : (fun B : ActionSymSubspace A ↦ let _ := Classical.propDecidable
        if hB : (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef then
          ((canonicalController hA hlt ⟨B.1, hB⟩ : PosDefMatrix (Fin d)) :
            Matrix (Fin d) (Fin d) ℝ) else 0) =ᶠ[𝓝 B₀]
      fun B ↦ logBundleMap F (B, actionHiddenMinimizerChart F B) :=
    Filter.eventually_of_mem (hU.mem_nhds hB₀) fun B hB ↦ by
      classical
      have hB' : (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef := hB
      simp only [dite_eq_left hB']; exact (logBundleMap_minimizer F hB').symm
  have hlog := ((contDiffOn_logBundleMap F).contDiffAt
    ((hU.prod isOpen_univ).mem_nhds (x := (B₀, ξ₀)) ⟨hB₀, trivial⟩)).differentiableAt (by simp)
  have hξ := ((contDiffOn_actionHiddenMinimizerChart F).contDiffAt
    (hU.mem_nhds hB₀)).differentiableAt (by simp)
  rw [hev.fderiv_eq, fderiv_comp_prod (x := B₀) (by simpa [ξ₀] using hlog) hξ,
    fderiv_comp_fst hlog, fderiv_comp_snd hlog]
  ext dB; simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply]
  rw [show (dB, fderiv ℝ (actionHiddenMinimizerChart F) B₀ dB) = ContinuousLinearMap.inl ℝ _
      (slFrobSubmodule n) dB + ContinuousLinearMap.inr ℝ (ActionSymSubspace A) _
        (fderiv ℝ (actionHiddenMinimizerChart F) B₀ dB) from
      Prod.ext (add_zero dB).symm (zero_add _).symm, map_add]

end SectionChainRule

/-! ### 4. Non-degenerate $d = 3, m = 1, p = 2$ intended-domain witness -/

section Witness

/-- Concrete $3 \times 1$ visible action matrix $A = e_1$ (`![![1], ![0], ![0]]`). -/
def witnessA : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![1], ![0], ![0]]

/-- Definitional equality for `witnessA`. -/
theorem witnessA_def : witnessA = Matrix.of ![![1], ![0], ![0]] := by rfl

/-- Concrete admissible base matrix $B = e_1$ for `witnessA`. -/
def witnessB : Matrix (Fin 3) (Fin 1) ℝ := witnessA

/-- Definitional equality for `witnessB`. -/
theorem witnessB_def : witnessB = witnessA := by rfl

/-- Positivity $A^\top B = I_1 \in \mathrm{SPD}^1$ for the concrete witness. -/
theorem witnessB_posDef : (witnessAᵀ * witnessB).PosDef := by
  rw [show witnessAᵀ * witnessB = (1 : Matrix (Fin 1) (Fin 1) ℝ) by
    ext i j; fin_cases i; fin_cases j
    simp [witnessA_def, witnessB_def, Matrix.mul_apply, Fin.sum_univ_three]]
  exact Matrix.PosDef.one

/-- `witnessB` viewed in `ActionSymSubspace witnessA`. -/
def witnessBBase : ActionSymSubspace witnessA :=
  ⟨witnessB, mem_actionSymSubspace_iff.mpr (isHermitian_transpose_eq witnessB_posDef.1)⟩

/-- Definitional equality for `witnessBBase`. -/
theorem witnessBBase_def : (witnessBBase : Matrix (Fin 3) (Fin 1) ℝ) = witnessB := by rfl

/-- Positivity $(A^\top B_{\mathrm{sub}}) \in \mathrm{SPD}^1$ directly on `witnessBBase`. -/
theorem witnessBBase_posDef : (witnessAᵀ * (witnessBBase : Matrix (Fin 3) (Fin 1) ℝ)).PosDef :=
  witnessB_posDef

/-- Concrete orthonormal action frame `U = e_0, V = [e_1, e_2], C = I_1` for `witnessA`. -/
def witnessFrame : ActionFrame (n := 2) witnessA where
  dim_add := rfl; hn_pos := by decide
  U := witnessA; V := Matrix.of ![![0, 0], ![1, 0], ![0, 1]]; C := 1
  isUnit_C := isUnit_one; fac_A := Matrix.mul_one witnessA
  orth_U := by ext i j; fin_cases i; fin_cases j; simp [witnessA_def, Matrix.mul_apply,
    Fin.sum_univ_three]
  orth_V := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,
    Fin.sum_univ_three]
  orth_UV := by ext i j; fin_cases i; fin_cases j <;> simp [witnessA_def, Matrix.mul_apply,
    Fin.sum_univ_three]
  proj_sum := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [witnessA_def, Matrix.vecHead, Matrix.vecTail]

/-- Definitional coordinate characterization for `witnessFrame`. -/
theorem witnessFrame_def : witnessFrame.U = witnessA ∧
    witnessFrame.V = Matrix.of ![![0, 0], ![1, 0], ![0, 1]] ∧ witnessFrame.C = 1 :=
  ⟨by rfl, by rfl, by rfl⟩

/-- On the witness, chart fiber energy is exact half squared norm
$E(B, \xi) = \frac{1}{2} \|\xi\|^2$. -/
theorem witnessFrame_chartEnergy (ξ : slFrobSubmodule 2) :
    actionBundleChartEnergy witnessFrame witnessBBase ξ = (1 / 2 : ℝ) * ‖ξ‖ ^ 2 := by
  let B₀ : ActionBase witnessA := ⟨witnessBBase.1, witnessBBase_posDef⟩
  have hM : coordM witnessFrame B₀ = 1 := PosDefMatrix.ext <| by
    rw [coe_coordM_eq_U]; ext i j; fin_cases i; fin_cases j; simp [witnessFrame_def,
      witnessBBase_def, B₀, witnessA_def, witnessB_def, Matrix.mul_apply, Fin.sum_univ_three]
  have hN : coordN witnessFrame B₀ = 0 := by
    rw [coordN_def]; ext i j; fin_cases i <;> fin_cases j <;> simp [witnessFrame_def,
      witnessBBase_def, B₀, witnessB_def, witnessA_def, Matrix.mul_apply, Fin.sum_univ_three]
  have hL : coordL witnessFrame B₀ = 1 := by
    rw [coordL_def, coordT_def, hN, Matrix.zero_mul, Matrix.blockLowerShear_zero]
  have hrho : coordRho witnessFrame B₀ = 1 := by simp [coordRho_def, hM]
  have hb1 : actionBundleMap witnessFrame B₀ 1 = 1 := by
    apply DetOneSPD.ext; ext : 1; simp [coe_actionBundleMap, hL, coe_blockDiagSPD, hM, hrho,
      DetOneSPD.coe_one, PosDefMatrix.coe_one, fromBlocks_one, witnessFrame.Q_mul_transpose_Q]
  rw [actionBundleChartEnergy_eq_actionFiberObj witnessFrame witnessBBase_posDef,
    actionFiberObj_eq_half_dist_sq]
  change (1 / 2 : ℝ) * dist (1 : DetOneSPD 3)
      (actionBundleMap witnessFrame B₀ (detOneExp ((slFrobEquiv 2).symm ξ))) ^ 2 = _
  rw [← hb1, dist_actionBundleMap, dist_comm, DetOneSPD.dist_def, DetOneSPD.coe_one,
    PosDefMatrix.dist_one_right_eq_frobNorm, ← coe_detOneLog, detOneLog_detOneExp,
    ← norm_slFrobEquiv_eq_frobNorm, ContinuousLinearEquiv.apply_symm_apply]

/-- The witness hidden minimizer is $\Sigma_\star = I_2$ and its chart coordinate is $0$. -/
theorem witnessFrame_minimizer :
    actionHiddenMinimizer witnessFrame ⟨witnessBBase.1, witnessBBase_posDef⟩ = 1 ∧
      actionHiddenMinimizerChart witnessFrame witnessBBase = 0 := by
  have hc0 : actionHiddenMinimizerChart witnessFrame witnessBBase = 0 :=
    (eq_actionHiddenMinimizerChart_of_isMin witnessFrame witnessBBase_posDef fun τ ↦ by
      rw [witnessFrame_chartEnergy, witnessFrame_chartEnergy, norm_zero, sq, mul_zero, mul_zero]
      exact mul_nonneg (by norm_num) (sq_nonneg _)).symm
  have h1 := actionHiddenMinimizerChart_apply_posDef witnessFrame witnessBBase_posDef
  rw [hc0] at h1; exact ⟨by simpa only [map_zero, detOneExp_zero,
    ContinuousLinearEquiv.symm_apply_apply, detOneExp_detOneLog] using
      (congrArg (fun ξ ↦ detOneExp ((slFrobEquiv 2).symm ξ)) h1).symm, hc0⟩

/-- On the witness, `actionVertHessianEquiv` is the identity. -/
theorem witnessFrame_hessianEquiv :
    actionVertHessianEquiv witnessFrame witnessBBase_posDef =
      ContinuousLinearEquiv.refl ℝ (slFrobSubmodule 2) := by
  have hg : actionBundleVertGrad witnessFrame witnessBBase = id := funext fun ξ ↦ by
    have hd : HasFDerivAt (fun τ : slFrobSubmodule 2 ↦ (1 / 2 : ℝ) * ‖τ‖ ^ 2) (innerSL ℝ ξ) ξ :=
      ((((hasFDerivAt_id ξ).inner ℝ (hasFDerivAt_id ξ)).const_mul
        (1 / 2 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦
          by simp)).congr_fderiv (by ext w; simp [real_inner_comm]; ring)
    apply (InnerProductSpace.toDual ℝ (slFrobSubmodule 2)).injective; ext w
    rw [InnerProductSpace.toDual_apply_apply, inner_actionBundleVertGrad,
      funext witnessFrame_chartEnergy, hd.fderiv]; rfl
  ext v; rw [actionVertHessianEquiv_apply, hg]; simp

/-- Trace-free symmetric chart directions for the $d = 3, m = 1, p = 2$ witness. -/
def witnessDir (i : Fin 2) : slFrobSubmodule 2 :=
  slFrobEquiv 2 ⟨if i = 0 then !![1, 0; 0, -1] else !![1, 1; 1, -1], mem_slSymSubspace.mpr <| by
    fin_cases i <;> exact ⟨by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; ext r c
                              fin_cases r <;> fin_cases c <;> simp, by simp [Matrix.trace]⟩⟩

/-- Definitional equality for `witnessDir`. -/
theorem witnessDir_def (i : Fin 2) :
    ((slFrobEquiv 2).symm (witnessDir i) : Matrix (Fin 2) (Fin 2) ℝ) =
      if i = 0 then !![1, 0; 0, -1] else !![1, 1; 1, -1] := by
  dsimp only [witnessDir]; rw [ContinuousLinearEquiv.symm_apply_apply]

/-- Concrete SPD perturbations $\Delta_i(S) = \langle \text{witnessDir } i, \log S \rangle_F$. -/
def witnessPerturbSPD (i : Fin 2) (S : DetOneSPD 2) : ℝ :=
  inner ℝ (witnessDir i) (slFrobEquiv 2 (detOneLog S))

/-- Definitional equality for `witnessPerturbSPD`. -/
theorem witnessPerturbSPD_def (i : Fin 2) (S : DetOneSPD 2) :
    witnessPerturbSPD i S = inner ℝ (witnessDir i) (slFrobEquiv 2 (detOneLog S)) := by rfl

/-- Chart coordinate representation of `witnessPerturbSPD`. -/
def witnessPerturbChart (i : Fin 2) (ξ : slFrobSubmodule 2) : ℝ := inner ℝ (witnessDir i) ξ

/-- Definitional equality for `witnessPerturbChart`. -/
theorem witnessPerturbChart_def (i : Fin 2) (ξ : slFrobSubmodule 2) :
    witnessPerturbChart i ξ = inner ℝ (witnessDir i) ξ := by rfl

/-- Pullback identity for `witnessPerturbSPD` and `witnessPerturbChart`. -/
@[simp] theorem witnessPerturbChart_eq_SPD (i : Fin 2) (ξ : slFrobSubmodule 2) :
    witnessPerturbSPD i (detOneExp ((slFrobEquiv 2).symm ξ)) = witnessPerturbChart i ξ := by
  simp [witnessPerturbSPD_def, witnessPerturbChart_def]

private lemma witnessDir_inner (i j : Fin 2) :
    inner ℝ (witnessDir i) (witnessDir j) = if i = 1 ∧ j = 1 then 4 else 2 := by
  rw [← (slFrobEquiv 2).apply_symm_apply (witnessDir i), ← (slFrobEquiv 2).apply_symm_apply
    (witnessDir j), inner_slFrobEquiv, witnessDir_def, witnessDir_def]
  fin_cases i <;> fin_cases j <;>
    (simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]; norm_num)

/-- **Non-degenerate $d = 3, m = 1, p = 2$ intended-domain witness:** for `witnessA = witnessB`
($e_1$ in 1-based indexing) with hidden minimizer $\Sigma_\star = I_2$ and perturbations
`witnessPerturbSPD`, interaction response yields exact $D_u \xi_{\mathrm{loc}}(0)$, exact
interaction curvature entries $(-2, -2, -4)$, and strictly negative
$D^2_{uu} \bar{F}_B^{\mathrm{loc}}(0)$ on every nonzero direction $a \ne 0$. -/
theorem witness_action_interaction_response :
    let B₀ : ActionBase witnessA := ⟨witnessBBase.1, witnessBBase_posDef⟩
    let S_star := actionHiddenMinimizer witnessFrame B₀
    ∃ (U_u : Set (EuclideanSpace ℝ (Fin 2))) (ρ_S : ℝ)
      (S_loc : EuclideanSpace ℝ (Fin 2) → DetOneSPD 2),
      IsOpen U_u ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ U_u ∧ 0 < ρ_S ∧ S_loc 0 = S_star ∧
        S_star = 1 ∧ ContDiffOn ℝ (1 : ℕ) (fun u ↦ slFrobEquiv 2 (detOneLog (S_loc u))) U_u ∧
        (∀ u ∈ U_u, S_loc u ∈ Metric.ball S_star ρ_S) ∧
        (∀ u ∈ U_u, ∀ S ∈ Metric.ball S_star ρ_S, S ≠ S_loc u →
          perturbedActionFiberObj witnessFrame B₀ (fun i _ S' ↦ witnessPerturbSPD i S')
              (S_loc u) u < perturbedActionFiberObj witnessFrame B₀
              (fun i _ S' ↦ witnessPerturbSPD i S') S u) ∧
        (∀ a : EuclideanSpace ℝ (Fin 2),
          fderiv ℝ (fun u ↦ slFrobEquiv 2 (detOneLog (S_loc u))) 0 a =
            -(a 0 • witnessDir 0 + a 1 • witnessDir 1)) ∧
        (let F_bar_loc : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ perturbedActionFiberObj
          witnessFrame B₀ (fun i _ S' ↦ witnessPerturbSPD i S') (S_loc u) u
         fderiv ℝ (fderiv ℝ F_bar_loc) 0 (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
           = -2 ∧
         fderiv ℝ (fderiv ℝ F_bar_loc) 0 (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
           = -2 ∧
         fderiv ℝ (fderiv ℝ F_bar_loc) 0 (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1)
           = -4 ∧
         ∀ a : EuclideanSpace ℝ (Fin 2), a ≠ 0 → fderiv ℝ (fderiv ℝ F_bar_loc) 0 a a < 0) := by
  intro B₀ S_star; let ξ_star := actionHiddenMinimizerChart witnessFrame witnessBBase
  have hΔ (i : Fin 2) : ContDiffAt ℝ (2 : ℕ)
      (fun ξ ↦ witnessPerturbSPD i (detOneExp ((slFrobEquiv 2).symm ξ))) ξ_star := by
    simp only [witnessPerturbChart_eq_SPD]; exact ((innerSL ℝ (witnessDir i)).contDiff
      (n := (2 : ℕ))).contDiffAt
  obtain ⟨U_u, ρ_S, S_loc, hU_open, h0_mem, hρ_S, hS0, hS_cdOn, hS_ball, hS_strict, hS_deriv, _,
    _, hFbar_bilin, _⟩ := action_interaction_response_detOneSPD witnessFrame witnessBBase_posDef
      witnessPerturbSPD hΔ
  have hgrad_dir (i : Fin 2) : slFrobGrad (witnessPerturbChart i) ξ_star = witnessDir i := by
    apply (InnerProductSpace.toDual ℝ (slFrobSubmodule 2)).injective; ext w
    rw [InnerProductSpace.toDual_apply_apply, inner_slFrobGrad, show witnessPerturbChart i =
      (innerSL ℝ (witnessDir i) : slFrobSubmodule 2 → ℝ) from funext fun _ ↦ rfl,
      (innerSL ℝ (witnessDir i)).hasFDerivAt.fderiv]; rfl
  have hG_apply (a : EuclideanSpace ℝ (Fin 2)) : actionInteractionMap
      (fun i ξ ↦ witnessPerturbSPD i (detOneExp ((slFrobEquiv 2).symm ξ))) ξ_star a =
        a 0 • witnessDir 0 + a 1 • witnessDir 1 := by
    simp only [witnessPerturbChart_eq_SPD, actionInteractionMap_apply, Fin.sum_univ_two,
      hgrad_dir]
  have hH_symm : (actionVertHessianEquiv witnessFrame witnessBBase_posDef).symm =
      ContinuousLinearEquiv.refl ℝ (slFrobSubmodule 2) := by rw [witnessFrame_hessianEquiv]; rfl
  refine ⟨U_u, ρ_S, S_loc, hU_open, h0_mem, hρ_S, hS0, witnessFrame_minimizer.1, hS_cdOn,
    hS_ball, hS_strict, fun a ↦ by
      rw [hS_deriv]; exact congrArg Neg.neg (by
        change (actionVertHessianEquiv witnessFrame witnessBBase_posDef).symm
          (actionInteractionMap _ ξ_star a) = _
        rw [hH_symm, ContinuousLinearEquiv.refl_apply, hG_apply]), ?_⟩
  intro F_bar_loc
  have hbilin (a b : EuclideanSpace ℝ (Fin 2)) : fderiv ℝ (fderiv ℝ F_bar_loc) 0 a b =
      -(2 * a 0 * b 0 + 2 * a 0 * b 1 + 2 * a 1 * b 0 + 4 * a 1 * b 1) := by
    have h1 := hFbar_bilin a b; change fderiv ℝ (fderiv ℝ F_bar_loc) 0 a b = _ at h1
    rw [h1, hG_apply, hG_apply, hH_symm, ContinuousLinearEquiv.refl_apply, inner_add_left,
      inner_add_right, inner_add_right]; simp only [slFrob_inner_smul_left,
        slFrob_inner_smul_right, witnessDir_inner, Fin.isValue]; norm_num; ring
  refine ⟨by rw [hbilin]; simp [EuclideanSpace.single],
    by rw [hbilin]; simp [EuclideanSpace.single],
    by rw [hbilin]; simp [EuclideanSpace.single], fun a ha ↦ ?_⟩
  rw [hbilin, show 2 * a 0 * a 0 + 2 * a 0 * a 1 + 2 * a 1 * a 0 + 4 * a 1 * a 1 =
    2 * (a 0 + a 1) ^ 2 + 2 * a 1 ^ 2 by ring, neg_lt_zero]
  by_contra hle; push Not at hle
  have h1 : a 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (a 0 + a 1), sq_nonneg (a 1)])
  have h0 : a 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [h1, sq_nonneg (a 0)])
  exact ha (by ext i; fin_cases i <;> simp [h0, h1])

end Witness

end Papers.arxiv_2607_06723
