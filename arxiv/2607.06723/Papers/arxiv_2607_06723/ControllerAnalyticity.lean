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

public import Papers.arxiv_2607_06723.CanonicalController

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Matrix.Rpow

/-!
# Real-Analyticity of the Canonical Action Controller and Squared Cost

This module formalizes the Section 5 real-analyticity results and Appendix B Step 5
(`b_action_bundle.tex:101-120`) of
`arXiv:2607.06723` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
real-analyticity (`ContDiffOn ℝ ω`) of the hidden minimizer $\Sigma_\star$, the canonical
controller $s_A$, and the squared cost $\mathfrak{C}_A^2$ on the open admissible cone
$\mathcal{B}_A \subseteq \mathrm{ActionSymSubspace}(A)$.

## Main declarations

* `Papers.arxiv_2607_06723.slFrobSubmodule`,
  `Papers.arxiv_2607_06723.slFrobEquiv`,
  `Papers.arxiv_2607_06723.norm_slFrobEquiv_eq_frobNorm`: Euclidean Frobenius inner-product model
  of `slSymSubspace n`.
* `Papers.arxiv_2607_06723.actionBundleChartEnergy`,
  `Papers.arxiv_2607_06723.contDiffOn_actionBundleChartEnergy`,
  `Papers.arxiv_2607_06723.actionBundleVertGrad`,
  `Papers.arxiv_2607_06723.contDiffOn_actionBundleVertGrad`: real-analytic fiber energy and
  vertical Riesz gradient in chart coordinates.
* `Papers.arxiv_2607_06723.actionVertHessianEquiv`: positive-definite symmetric vertical Hessian
  automorphism at the fiber minimizer.
* `Papers.arxiv_2607_06723.contDiffOn_detOneLog_actionHiddenMinimizer`,
  `Papers.arxiv_2607_06723.contDiffOn_actionHiddenMinimizer`,
  `Papers.arxiv_2607_06723.contDiffOn_detOneLog_canonicalController`,
  `Papers.arxiv_2607_06723.contDiffOn_canonicalController`,
  `Papers.arxiv_2607_06723.contDiffOn_canonicalCost_sq`: real-analyticity of $\log \Sigma_\star$,
  $\Sigma_\star$, $\log s_A$, $s_A$, and $\mathfrak{C}_A^2$ on the open admissible cone.

## Source correspondence

* `sections/06_spd_action_bundle.tex` &
  `appendix/b_action_bundle.tex`:
  ,  (Step 5: canonical projection and
  analyticity).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function Matrix Metric Set Topology
open Matrix (PosDefMatrix)
open scoped ContDiff Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2607_06723

open Matrix.PosDefMatrix (frobNorm frobNormSq)
open NormedSpace (exp)

/-! ### Private calculus, matrix, and subspace helpers -/

section Helpers

private def matEntryCLM {ι : Type*} [Fintype ι] (i j : ι) :
    Matrix ι ι ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma contDiff_frobNormSq {k : ℕ} :
    ContDiff ℝ ω (frobNormSq : Matrix (Fin k) (Fin k) ℝ → ℝ) := by
  have h_eq : (frobNormSq : Matrix (Fin k) (Fin k) ℝ → ℝ) =
      fun M ↦ ∑ i : Fin k, ∑ j : Fin k, (matEntryCLM i j M) ^ 2 := by
    ext M
    rw [PosDefMatrix.frobNormSq_def]
    rfl
  rw [h_eq]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ (matEntryCLM i j).contDiff.pow 2

private lemma continuous_frobNorm {k : ℕ} :
    Continuous (frobNorm : Matrix (Fin k) (Fin k) ℝ → ℝ) := by
  have h_eq : (frobNorm : Matrix (Fin k) (Fin k) ℝ → ℝ) =
      fun M ↦ Real.sqrt (frobNormSq M) := funext PosDefMatrix.frobNorm_def
  rw [h_eq]
  exact Real.continuous_sqrt.comp contDiff_frobNormSq.continuous

private lemma contDiff_submodule_mk {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    (p : Submodule ℝ M) {f : E → p} {g : E → M}
    (hg : ContDiff ℝ ω g) (hfg : ∀ x, (f x : M) = g x) :
    ContDiff ℝ ω f := by
  obtain ⟨q, hpq⟩ := p.exists_isCompl
  let π : M →L[ℝ] p := (p.projectionOnto q hpq).toContinuousLinearMap
  have h_eq : f = π ∘ g := by
    ext1 x
    change f x = p.projectionOnto q hpq (g x)
    rw [← hfg x, Submodule.projectionOnto_apply_left hpq (f x)]
  rw [h_eq]
  exact π.contDiff.comp hg

private lemma fderiv_comp_fst {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : X × Y → Z} {x : X} {y : Y} (hf : DifferentiableAt ℝ f (x, y)) :
    fderiv ℝ (fun x' ↦ f (x', y)) x = (fderiv ℝ f (x, y)).comp (ContinuousLinearMap.inl ℝ X Y) :=
  (hf.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x))).fderiv

private lemma fderiv_comp_snd {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : X × Y → Z} {x : X} {y : Y} (hf : DifferentiableAt ℝ f (x, y)) :
    fderiv ℝ (fun y' ↦ f (x, y')) y = (fderiv ℝ f (x, y)).comp (ContinuousLinearMap.inr ℝ X Y) :=
  (hf.hasFDerivAt.comp y ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y))).fderiv

private lemma posDef_symm_conj_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S P : Matrix ι ι ℝ} (hS : S.IsHermitian) (hSu : IsUnit S) (hP : P.PosDef) :
    (S * P * S).PosDef := by
  have hS_tr : Sᴴ = S := hS.eq
  nth_rw 1 [← hS_tr]
  exact hP.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hSu)

private lemma contDiffOn_inv_isUnit_l2Op {k : Type*} [Fintype k] [DecidableEq k] :
    ContDiffOn ℝ ω (Inv.inv : Matrix k k ℝ → Matrix k k ℝ) {M | IsUnit M} := by
  have : CompleteSpace (Matrix k k ℝ) := FiniteDimensional.completeSpace ℝ _
  intro M hM
  have hAt : ContDiffAt ℝ ω Ring.inverse M :=
    contDiffAt_ringInverse (n := ω) (𝕜 := ℝ) hM.unit
  exact (hAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun N ↦
    Matrix.nonsing_inv_eq_ringInverse (A := N))).contDiffWithinAt

private lemma contDiff_det_l2Op {k : Type*} [Fintype k] [DecidableEq k] :
    ContDiff ℝ ω (Matrix.det : Matrix k k ℝ → ℝ) := by
  have h_eq : (Matrix.det : Matrix k k ℝ → ℝ) =
      fun M ↦ ∑ σ : Equiv.Perm k, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : k, M (σ i) i := by
    ext M
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [h_eq]
  exact ContDiff.sum fun σ _ ↦ contDiff_const.mul (contDiff_prod fun i _ ↦
    (matEntryCLM (σ i) i).contDiff)

end Helpers

/-! ### 1. Euclidean / Frobenius inner-product model of `slSymSubspace n` -/

section FrobeniusModel

/-- The Euclidean Frobenius inner-product model of `slSymSubspace n` as a submodule of
`EuclideanSpace ℝ (Fin n × Fin n)`. -/
def slFrobSubmodule (n : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n × Fin n)) :=
  (slSymSubspace n).map
    ({ toFun := fun M ↦ WithLp.toLp 2 (fun p : Fin n × Fin n ↦ M p.1 p.2)
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } :
      Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin n × Fin n))

/-- Definitional equality for `slFrobSubmodule`. -/
theorem slFrobSubmodule_def (n : ℕ) :
    (slFrobSubmodule n : Set (EuclideanSpace ℝ (Fin n × Fin n))) =
      {v | (Matrix.of fun i j ↦ v.ofLp (i, j)) ∈ slSymSubspace n} := by
  ext v
  constructor
  · rintro ⟨M, hM, rfl⟩
    rw [Set.mem_ofPred_eq]
    change (Matrix.of fun i j ↦ M i j) ∈ slSymSubspace n
    exact hM
  · intro hv
    refine ⟨Matrix.of fun i j ↦ v.ofLp (i, j), hv, ?_⟩
    ext ⟨i, j⟩
    rfl

/-- Membership characterization for `slFrobSubmodule n`. -/
@[simp]
theorem mem_slFrobSubmodule {n : ℕ} {v : EuclideanSpace ℝ (Fin n × Fin n)} :
    v ∈ slFrobSubmodule n ↔ (Matrix.of fun i j ↦ v.ofLp (i, j)) ∈ slSymSubspace n := by
  rw [← SetLike.mem_coe, slFrobSubmodule_def]
  rfl

/-- Continuous linear isomorphism `slSymSubspace n ≃L[ℝ] slFrobSubmodule n` equipping the
trace-free symmetric space with the Frobenius inner product while bridging to the `L2Operator`
norm on `slSymSubspace n`. -/
def slFrobEquiv (n : ℕ) : slSymSubspace n ≃L[ℝ] slFrobSubmodule n :=
  ({ toFun := fun X ↦ ⟨WithLp.toLp 2 (fun p : Fin n × Fin n ↦
        (X : Matrix (Fin n) (Fin n) ℝ) p.1 p.2),
      mem_slFrobSubmodule.mpr (by convert X.prop; ext i j; rfl)⟩
     invFun := fun ξ ↦ ⟨Matrix.of fun i j ↦
        (ξ : EuclideanSpace ℝ (Fin n × Fin n)).ofLp (i, j),
      mem_slFrobSubmodule.mp ξ.prop⟩
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl
     left_inv := fun X ↦ by ext i j; rfl
     right_inv := fun ξ ↦ by ext ⟨i, j⟩; rfl } :
    slSymSubspace n ≃ₗ[ℝ] slFrobSubmodule n).toContinuousLinearEquiv

/-- Definitional equality for `slFrobEquiv`. -/
theorem slFrobEquiv_def (n : ℕ) (X : slSymSubspace n) :
    ((slFrobEquiv n X : slFrobSubmodule n) : EuclideanSpace ℝ (Fin n × Fin n)) =
      WithLp.toLp 2 (fun p : Fin n × Fin n ↦ (X : Matrix (Fin n) (Fin n) ℝ) p.1 p.2) := by
  rfl

/-- Underlying Euclidean vector formula for `slFrobEquiv n X`. -/
@[simp]
theorem coe_slFrobEquiv (n : ℕ) (X : slSymSubspace n) :
    ((slFrobEquiv n X : slFrobSubmodule n) : EuclideanSpace ℝ (Fin n × Fin n)) =
      WithLp.toLp 2 (fun p : Fin n × Fin n ↦ (X : Matrix (Fin n) (Fin n) ℝ) p.1 p.2) := by
  rfl

/-- Underlying matrix formula for `(slFrobEquiv n).symm ξ`. -/
@[simp]
theorem coe_slFrobEquiv_symm (n : ℕ) (ξ : slFrobSubmodule n) :
    ((slFrobEquiv n).symm ξ : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.of fun i j ↦ (ξ : EuclideanSpace ℝ (Fin n × Fin n)).ofLp (i, j) := by
  rfl

/-- The Euclidean norm on `slFrobSubmodule n` equals the Frobenius norm on `slSymSubspace n`. -/
theorem norm_slFrobEquiv_eq_frobNorm (n : ℕ) (X : slSymSubspace n) :
    ‖slFrobEquiv n X‖ = frobNorm (X : Matrix (Fin n) (Fin n) ℝ) := by
  change ‖((slFrobEquiv n X : slFrobSubmodule n) : EuclideanSpace ℝ (Fin n × Fin n))‖ = _
  rw [coe_slFrobEquiv, EuclideanSpace.norm_eq, Fintype.sum_prod_type,
    PosDefMatrix.frobNorm_def, PosDefMatrix.frobNormSq_def]
  simp [Real.norm_eq_abs, sq_abs]

/-- The inner product on `slFrobSubmodule n` equals the Frobenius trace inner product. -/
theorem inner_slFrobEquiv (n : ℕ) (X Y : slSymSubspace n) :
    inner ℝ (slFrobEquiv n X) (slFrobEquiv n Y) =
      ((X : Matrix (Fin n) (Fin n) ℝ)ᵀ * (Y : Matrix (Fin n) (Fin n) ℝ)).trace := by
  rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fintype.sum_prod_type, Matrix.trace]
  simp only [coe_slFrobEquiv, Pi.star_apply, star_trivial, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

end FrobeniusModel

/-! ### 2. Real-analytic fiber energy, vertical gradient, and continuity of `Sigma_star` -/

section ChartEnergyAndVertGrad

variable {d m n : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}

/-- Fiber energy $E(B, \xi) = \frac{1}{2} \|\Phi_{\mathrm{fwd}}(B, \xi)\|_F^2$ in Frobenius
exponential coordinates on `ActionSymSubspace A × slFrobSubmodule n`. -/
def actionBundleChartEnergy (F : ActionFrame (n := n) A) (B : ActionSymSubspace A)
    (ξ : slFrobSubmodule n) : ℝ :=
  (1 / 2 : ℝ) * frobNormSq
    (actionBundleChartForward F (B, (slFrobEquiv n).symm ξ) : Matrix (Fin d) (Fin d) ℝ)

/-- Definitional equality for `actionBundleChartEnergy`. -/
theorem actionBundleChartEnergy_def (F : ActionFrame (n := n) A) (B : ActionSymSubspace A)
    (ξ : slFrobSubmodule n) :
    actionBundleChartEnergy F B ξ =
      (1 / 2 : ℝ) * frobNormSq
        (actionBundleChartForward F (B, (slFrobEquiv n).symm ξ) :
          Matrix (Fin d) (Fin d) ℝ) := by
  rfl

/-- On the admissible base cone, `actionBundleChartEnergy F B ξ` agrees with the hidden-fiber
objective `actionFiberObj F ⟨B.1, hB⟩ (detOneExp ((slFrobEquiv n).symm ξ))`. -/
theorem actionBundleChartEnergy_eq_actionFiberObj (F : ActionFrame (n := n) A)
    {B : ActionSymSubspace A} (hB : (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef)
    (ξ : slFrobSubmodule n) :
    actionBundleChartEnergy F B ξ =
      actionFiberObj F ⟨B.1, hB⟩ (detOneExp ((slFrobEquiv n).symm ξ)) := by
  rw [actionBundleChartEnergy_def, actionBundleChartForward_apply_posDef F hB, coe_detOneLog,
    ← PosDefMatrix.frobNorm_sq, ← PosDefMatrix.dist_one_right_eq_frobNorm,
    ← DetOneSPD.coe_one, ← DetOneSPD.dist_def, dist_comm,
    actionFiberObj_eq_half_dist_sq]

/-- Real-analyticity (`ContDiffOn ℝ ω`) of `actionBundleChartEnergy F` on the open product
domain `{B : ActionSymSubspace A | (Aᵀ * B.1).PosDef} ×ˢ Set.univ`. -/
theorem contDiffOn_actionBundleChartEnergy (F : ActionFrame (n := n) A) :
    ContDiffOn ℝ ω (Function.uncurry (actionBundleChartEnergy F))
      ({B : ActionSymSubspace A | (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef} ×ˢ Set.univ) := by
  let U₀ : Set (ActionSymSubspace A × slFrobSubmodule n) :=
    {B : ActionSymSubspace A | (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef} ×ˢ Set.univ
  let coordMap : ActionSymSubspace A × slFrobSubmodule n →
      ActionSymSubspace A × slSymSubspace n :=
    fun p ↦ (p.1, (slFrobEquiv n).symm p.2)
  have hcoord : ContDiff ℝ ω coordMap :=
    contDiff_fst.prodMk ((slFrobEquiv n).symm.toContinuousLinearMap.contDiff.comp contDiff_snd)
  have hf : ContDiffOn ℝ ω (actionBundleChartForward F ∘ coordMap) U₀ :=
    (contDiffOn_actionBundleChartForward F).comp hcoord.contDiffOn fun _ hp ↦ ⟨hp.1, trivial⟩
  have hmat : ContDiffOn ℝ ω
      ((slSymSubspace d).subtypeL ∘ (actionBundleChartForward F ∘ coordMap)) U₀ :=
    (slSymSubspace d).subtypeL.contDiff.comp_contDiffOn hf
  have hsq : ContDiffOn ℝ ω
      (frobNormSq ∘ ((slSymSubspace d).subtypeL ∘ (actionBundleChartForward F ∘ coordMap))) U₀ :=
    contDiff_frobNormSq.comp_contDiffOn hmat
  refine ((contDiffOn_const (c := (1 / 2 : ℝ))).mul hsq).congr fun p _ ↦ ?_
  rcases p with ⟨B, ξ⟩
  rfl

/-- For fixed admissible `B`, `actionBundleChartEnergy F B` is globally real analytic on
`slFrobSubmodule n`. -/
theorem contDiff_actionBundleChartEnergy_vertical (F : ActionFrame (n := n) A)
    {B : ActionSymSubspace A} (hB : (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef) :
    ContDiff ℝ ω (actionBundleChartEnergy F B) :=
  contDiffOn_univ.mp <|
    ((contDiffOn_actionBundleChartEnergy F).comp
      ((contDiff_const (c := B)).prodMk contDiff_id).contDiffOn
      fun _ _ ↦ ⟨hB, trivial⟩).congr fun _ _ ↦ rfl

/-- Vertical Riesz gradient $\nabla_\xi E(B, \xi) \in \mathrm{slFrobSubmodule}(n)$ representing
the vertical Fréchet derivative $D_\xi E(B, \xi)$. -/
def actionBundleVertGrad (F : ActionFrame (n := n) A) (B : ActionSymSubspace A)
    (ξ : slFrobSubmodule n) : slFrobSubmodule n :=
  (InnerProductSpace.toDual ℝ (slFrobSubmodule n)).symm
    (fderiv ℝ (actionBundleChartEnergy F B) ξ)

/-- Definitional equality for `actionBundleVertGrad`. -/
theorem actionBundleVertGrad_def (F : ActionFrame (n := n) A) (B : ActionSymSubspace A)
    (ξ : slFrobSubmodule n) :
    actionBundleVertGrad F B ξ =
      (InnerProductSpace.toDual ℝ (slFrobSubmodule n)).symm
        (fderiv ℝ (actionBundleChartEnergy F B) ξ) := by
  rfl

/-- Inner product identity for `actionBundleVertGrad`. -/
theorem inner_actionBundleVertGrad (F : ActionFrame (n := n) A) (B : ActionSymSubspace A)
    (ξ w : slFrobSubmodule n) :
    inner ℝ (actionBundleVertGrad F B ξ) w = fderiv ℝ (actionBundleChartEnergy F B) ξ w :=
  InnerProductSpace.toDual_symm_apply

/-- Real-analyticity (`ContDiffOn ℝ ω`) of `actionBundleVertGrad F` on the open product domain
`{B : ActionSymSubspace A | (Aᵀ * B.1).PosDef} ×ˢ Set.univ`. -/
theorem contDiffOn_actionBundleVertGrad (F : ActionFrame (n := n) A) :
    ContDiffOn ℝ ω (Function.uncurry (actionBundleVertGrad F))
      ({B : ActionSymSubspace A | (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef} ×ˢ Set.univ) := by
  let U₀ : Set (ActionSymSubspace A × slFrobSubmodule n) :=
    {B : ActionSymSubspace A | (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef} ×ˢ Set.univ
  have hU₀ : IsOpen U₀ := (isOpen_actionBase_symSubspace A).prod isOpen_univ
  have hE : ContDiffOn ℝ ω (Function.uncurry (actionBundleChartEnergy F)) U₀ :=
    contDiffOn_actionBundleChartEnergy F
  have hfd : ContDiffOn ℝ ω (fderiv ℝ (Function.uncurry (actionBundleChartEnergy F))) U₀ :=
    hE.fderiv_of_isOpen hU₀ (by simp)
  let postCLM :
      ((ActionSymSubspace A × slFrobSubmodule n) →L[ℝ] ℝ) →L[ℝ] slFrobSubmodule n :=
    ((InnerProductSpace.toDual ℝ (slFrobSubmodule n)).symm.toContinuousLinearMap).comp
      ((ContinuousLinearMap.compL ℝ (slFrobSubmodule n)
        (ActionSymSubspace A × slFrobSubmodule n) ℝ).flip
        (ContinuousLinearMap.inr ℝ (ActionSymSubspace A) (slFrobSubmodule n)))
  refine (postCLM.contDiff.comp_contDiffOn hfd).congr fun ⟨B, ξ⟩ hp ↦ ?_
  have hd : DifferentiableAt ℝ (Function.uncurry (actionBundleChartEnergy F)) (B, ξ) :=
    (hE.contDiffAt (hU₀.mem_nhds hp)).differentiableAt (by simp)
  change actionBundleVertGrad F B ξ =
    (InnerProductSpace.toDual ℝ (slFrobSubmodule n)).symm
      ((fderiv ℝ (Function.uncurry (actionBundleChartEnergy F)) (B, ξ)).comp
        (ContinuousLinearMap.inr ℝ (ActionSymSubspace A) (slFrobSubmodule n)))
  rw [actionBundleVertGrad_def, ← fderiv_comp_snd hd]
  rfl

/-- For fixed admissible `B`, `actionBundleVertGrad F B` is globally real analytic on
`slFrobSubmodule n`. -/
theorem contDiff_actionBundleVertGrad_vertical (F : ActionFrame (n := n) A)
    {B : ActionSymSubspace A} (hB : (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef) :
    ContDiff ℝ ω (actionBundleVertGrad F B) :=
  contDiffOn_univ.mp <|
    ((contDiffOn_actionBundleVertGrad F).comp
      ((contDiff_const (c := B)).prodMk contDiff_id).contDiffOn
      fun _ _ ↦ ⟨hB, trivial⟩).congr fun _ _ ↦ rfl

/-- Canonical hidden minimizer expressed in Frobenius logarithmic chart coordinates, extended by
`0` outside the admissible cone. -/
def actionHiddenMinimizerChart (F : ActionFrame (n := n) A) (B : ActionSymSubspace A) :
    slFrobSubmodule n := by
  classical
  exact if hB : (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef then
    slFrobEquiv n (detOneLog (actionHiddenMinimizer F ⟨B.1, hB⟩))
  else 0

/-- Definitional equality for `actionHiddenMinimizerChart`. -/
theorem actionHiddenMinimizerChart_def (F : ActionFrame (n := n) A) (B : ActionSymSubspace A) :
    actionHiddenMinimizerChart F B =
      let _ := Classical.propDecidable
      if hB : (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef then
        slFrobEquiv n (detOneLog (actionHiddenMinimizer F ⟨B.1, hB⟩))
      else 0 := by
  rfl

/-- Evaluation of `actionHiddenMinimizerChart F B` on the admissible base cone. -/
@[simp]
theorem actionHiddenMinimizerChart_apply_posDef (F : ActionFrame (n := n) A)
    {B : ActionSymSubspace A} (hB : (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef) :
    actionHiddenMinimizerChart F B =
      slFrobEquiv n (detOneLog (actionHiddenMinimizer F ⟨B.1, hB⟩)) := by
  classical
  simp only [actionHiddenMinimizerChart, hB, ↓reduceDIte]

/-- Global optimality of `actionHiddenMinimizerChart F B` for `actionBundleChartEnergy F B`. -/
theorem actionBundleChartEnergy_minimizer_le (F : ActionFrame (n := n) A)
    {B : ActionSymSubspace A} (hB : (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef)
    (ξ : slFrobSubmodule n) :
    actionBundleChartEnergy F B (actionHiddenMinimizerChart F B) ≤
      actionBundleChartEnergy F B ξ := by
  rw [actionBundleChartEnergy_eq_actionFiberObj F hB,
    actionBundleChartEnergy_eq_actionFiberObj F hB, actionHiddenMinimizerChart_apply_posDef F hB,
    ContinuousLinearEquiv.symm_apply_apply, detOneExp_detOneLog,
    actionFiberObj_def, actionFiberObj_def, actionHiddenMinimizer_def]
  exact blockFiberObj_minimizer_le _ _ _ _ _

/-- Uniqueness characterization of `actionHiddenMinimizerChart F B` among global minimizers. -/
theorem eq_actionHiddenMinimizerChart_of_isMin (F : ActionFrame (n := n) A)
    {B : ActionSymSubspace A} (hB : (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef)
    {ξ : slFrobSubmodule n}
    (hmin : ∀ τ : slFrobSubmodule n,
      actionBundleChartEnergy F B ξ ≤ actionBundleChartEnergy F B τ) :
    ξ = actionHiddenMinimizerChart F B := by
  have hS_min : ∀ S : DetOneSPD n,
      blockFiberObj (coordM F ⟨B.1, hB⟩) (coordRho F ⟨B.1, hB⟩)
          (coordRho_pos F ⟨B.1, hB⟩) (coordR₀ F ⟨B.1, hB⟩)
          (detOneExp ((slFrobEquiv n).symm ξ)) ≤
        blockFiberObj (coordM F ⟨B.1, hB⟩) (coordRho F ⟨B.1, hB⟩)
          (coordRho_pos F ⟨B.1, hB⟩) (coordR₀ F ⟨B.1, hB⟩) S := fun S ↦ by
    have hτ := hmin (slFrobEquiv n (detOneLog S))
    rw [actionBundleChartEnergy_eq_actionFiberObj F hB,
      actionBundleChartEnergy_eq_actionFiberObj F hB,
      ContinuousLinearEquiv.symm_apply_apply, detOneExp_detOneLog,
      actionFiberObj_def, actionFiberObj_def] at hτ
    exact hτ
  have hS_eq : detOneExp ((slFrobEquiv n).symm ξ) = actionHiddenMinimizer F ⟨B.1, hB⟩ := by
    rw [actionHiddenMinimizer_def]
    exact (eq_blockFiberMinimizer_iff _ _ _ _ _).mpr hS_min
  have hX_eq := congrArg (fun S ↦ slFrobEquiv n (detOneLog S)) hS_eq
  simpa only [detOneLog_detOneExp, ContinuousLinearEquiv.apply_symm_apply,
    actionHiddenMinimizerChart_apply_posDef F hB] using hX_eq

/-- Vertical first-order stationarity $\nabla_\xi E(B, \xi_\star(B)) = 0$ at the canonical
minimizer. -/
theorem actionBundleVertGrad_minimizer (F : ActionFrame (n := n) A) {B : ActionSymSubspace A}
    (hB : (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef) :
    actionBundleVertGrad F B (actionHiddenMinimizerChart F B) = 0 := by
  have hloc : IsLocalMin (actionBundleChartEnergy F B) (actionHiddenMinimizerChart F B) :=
    Filter.Eventually.of_forall (actionBundleChartEnergy_minimizer_le F hB)
  rw [actionBundleVertGrad_def, hloc.fderiv_eq_zero, map_zero]

private def actionHiddenMinimizerOrOne (F : ActionFrame (n := n) A) (B : ActionSymSubspace A) :
    DetOneSPD n := by
  classical
  exact if hB : (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef then
    actionHiddenMinimizer F ⟨B.1, hB⟩
  else 1

private lemma actionHiddenMinimizerOrOne_apply_posDef (F : ActionFrame (n := n) A)
    {B : ActionSymSubspace A} (hB : (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef) :
    actionHiddenMinimizerOrOne F B = actionHiddenMinimizer F ⟨B.1, hB⟩ := by
  classical
  simp only [actionHiddenMinimizerOrOne, hB, ↓reduceDIte]

private lemma tendsto_actionHiddenMinimizer_at (F : ActionFrame (n := n) A)
    {B₀ : ActionSymSubspace A} (hB₀ : (Aᵀ * (B₀ : Matrix (Fin d) (Fin m) ℝ)).PosDef) :
    Tendsto (actionHiddenMinimizerOrOne F) (𝓝 B₀)
      (𝓝 (actionHiddenMinimizer F ⟨B₀.1, hB₀⟩)) := by
  let U : Set (ActionSymSubspace A) :=
    {B : ActionSymSubspace A | (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef}
  have hU_open : IsOpen U := isOpen_actionBase_symSubspace A
  let S₀ : DetOneSPD n := actionHiddenMinimizer F ⟨B₀.1, hB₀⟩
  let Mmat : ActionSymSubspace A → Matrix (Fin m) (Fin m) ℝ :=
    fun B ↦ F.Uᵀ * (B : Matrix (Fin d) (Fin m) ℝ) * F.C⁻¹
  have hM_cont : Continuous Mmat :=
    (continuous_const.matrix_mul ((ActionSymSubspace A).subtypeL.continuous)).matrix_mul
      continuous_const
  let Nmat : ActionSymSubspace A → Matrix (Fin n) (Fin m) ℝ :=
    fun B ↦ F.Vᵀ * (B : Matrix (Fin d) (Fin m) ℝ) * F.C⁻¹
  have hN_cont : Continuous Nmat :=
    (continuous_const.matrix_mul ((ActionSymSubspace A).subtypeL.continuous)).matrix_mul
      continuous_const
  have hM_eq (B : ActionSymSubspace A) (hB : B ∈ U) :
      Mmat B = (coordM F ⟨B.1, hB⟩ : Matrix (Fin m) (Fin m) ℝ) := by
    rw [coe_coordM_eq_U, ActionBase.coe_mk]
  have hM_pos (B : ActionSymSubspace A) (hB : B ∈ U) : (Mmat B).PosDef := by
    rw [hM_eq B hB]; exact (coordM F ⟨B.1, hB⟩).prop
  let Tmat : ActionSymSubspace A → Matrix (Fin n) (Fin m) ℝ := fun B ↦ Nmat B * (Mmat B)⁻¹
  have hMinv_cont : ContinuousOn (fun B ↦ (Mmat B)⁻¹) U :=
    contDiffOn_inv_isUnit_l2Op.continuousOn.comp hM_cont.continuousOn fun B hB ↦
      (hM_pos B hB).isUnit
  have hT_cont : ContinuousOn Tmat U :=
    (continuous_fst.matrix_mul continuous_snd).comp_continuousOn
      (hN_cont.continuousOn.prodMk hMinv_cont)
  let rhomat : ActionSymSubspace A → ℝ := fun B ↦ (Mmat B).det ^ (-(1 / (n : ℝ)))
  have hrho_cont : ContinuousOn rhomat U := fun B hB ↦ by
    have hdet_ne : (Mmat B).det ≠ 0 := (hM_pos B hB).det_pos.ne'
    have h1 : ContinuousAt (fun x : ℝ ↦ x ^ (-(1 / (n : ℝ)))) (Mmat B).det :=
      (Real.contDiffAt_rpow_const_of_ne (n := ω) hdet_ne).continuousAt
    exact ((h1.comp contDiff_det_l2Op.continuous.continuousAt).comp
      hM_cont.continuousAt).continuousWithinAt
  let blockDiagCLM :
      Matrix (Fin m) (Fin m) ℝ × Matrix (Fin n) (Fin n) ℝ →L[ℝ]
        Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun q ↦ fromBlocks q.1 0 0 q.2
        map_add' := fun q₁ q₂ ↦ by ext (i | i) (j | j) <;> simp
        map_smul' := fun c q ↦ by ext (i | i) (j | j) <;> simp }
  let Qmat : ActionSymSubspace A → Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
    fun B ↦ blockDiagCLM (Mmat B, rhomat B • (S₀ : Matrix (Fin n) (Fin n) ℝ))
  have hQ_cont : ContinuousOn Qmat U :=
    blockDiagCLM.continuous.comp_continuousOn
      (hM_cont.continuousOn.prodMk (hrho_cont.smul continuousOn_const))
  have hQ_eq (B : ActionSymSubspace A) (hB : B ∈ U) :
      Qmat B = (blockDiagSPD (coordM F ⟨B.1, hB⟩) (coordRho F ⟨B.1, hB⟩)
        (coordRho_pos F ⟨B.1, hB⟩) S₀ : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) := by
    rw [coe_blockDiagSPD]
    have hrho_eq : rhomat B = coordRho F ⟨B.1, hB⟩ := by
      dsimp only [rhomat]; rw [coordRho_def, hM_eq B hB]
    change fromBlocks (Mmat B) 0 0 (rhomat B • (S₀ : Matrix (Fin n) (Fin n) ℝ)) = _
    rw [hM_eq B hB, hrho_eq]
  have hQ_pos (B : ActionSymSubspace A) (hB : B ∈ U) : (Qmat B).PosDef := by
    rw [hQ_eq B hB]
    exact (blockDiagSPD (coordM F ⟨B.1, hB⟩) (coordRho F ⟨B.1, hB⟩)
      (coordRho_pos F ⟨B.1, hB⟩) S₀).prop
  let QinvSqrt : ActionSymSubspace A → Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
    fun B ↦ (Qmat B) ^ (-(1 / 2 : ℝ))
  have hQinvSqrt_cont : ContinuousOn QinvSqrt U :=
    (Matrix.contDiffOn_rpow (n := Fin m ⊕ Fin n) (𝕜 := ℝ) (k := 0)
      (-(1 / 2 : ℝ))).continuousOn.comp hQ_cont hQ_pos
  let shearCLM :
      Matrix (Fin n) (Fin m) ℝ →L[ℝ] Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun T ↦ fromBlocks 0 0 T 0
        map_add' := fun T₁ T₂ ↦ by ext (i | i) (j | j) <;> simp
        map_smul' := fun c T ↦ by ext (i | i) (j | j) <;> simp }
  let transCLM :
      Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ →L[ℝ]
        Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.transpose
        map_add' := fun _ _ ↦ transpose_add _ _
        map_smul' := fun _ _ ↦ transpose_smul _ _ }
  let Linv : ActionSymSubspace A → Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
    fun B ↦ (1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) + shearCLM (-Tmat B)
  have hLinv_cont : ContinuousOn Linv U :=
    continuousOn_const.add (shearCLM.continuous.comp_continuousOn hT_cont.neg)
  let R₀mat : ActionSymSubspace A → Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
    fun B ↦ Linv B * transCLM (Linv B)
  have hR₀_cont : ContinuousOn R₀mat U :=
    (continuous_fst.matrix_mul continuous_snd).comp_continuousOn
      (hLinv_cont.prodMk (transCLM.continuous.comp_continuousOn hLinv_cont))
  have hR₀_eq (B : ActionSymSubspace A) (hB : B ∈ U) :
      R₀mat B = (coordR₀ F ⟨B.1, hB⟩ : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) := by
    have hL_eq : Linv B = Matrix.blockLowerShear (-coordT F ⟨B.1, hB⟩) := by
      rw [Matrix.blockLowerShear_def]
      ext (i | i) (j | j) <;>
        simp [Linv, shearCLM, Tmat, coordT_def, coordN_def, Mmat, Nmat, coe_coordM_eq_U,
          Matrix.one_apply]
    rw [coe_coordR₀, ← hL_eq]
    rfl
  have hinner_pos (B : ActionSymSubspace A) (hB : B ∈ U) :
      (QinvSqrt B * R₀mat B * QinvSqrt B).PosDef := by
    have hQinv_eq : QinvSqrt B =
        ((blockDiagSPD (coordM F ⟨B.1, hB⟩) (coordRho F ⟨B.1, hB⟩)
          (coordRho_pos F ⟨B.1, hB⟩) S₀).invSqrt :
            Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) := by
      dsimp only [QinvSqrt]
      rw [PosDefMatrix.coe_invSqrt, hQ_eq B hB]
    rw [hQinv_eq, hR₀_eq B hB]
    exact posDef_symm_conj_isUnit (blockDiagSPD _ _ _ _).invSqrt.prop.1
      (blockDiagSPD _ _ _ _).invSqrt.prop.isUnit (coordR₀ F ⟨B.1, hB⟩).prop
  let Rmat : ActionSymSubspace A → Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
    fun B ↦ cfc Real.log (QinvSqrt B * R₀mat B * QinvSqrt B)
  have hRmat_cont : ContinuousOn Rmat U :=
    (Matrix.contDiffOn_cfc_log (k := 0)).continuousOn.comp
      ((continuous_fst.matrix_mul continuous_snd).comp_continuousOn
        (((continuous_fst.matrix_mul continuous_snd).comp_continuousOn
          (hQinvSqrt_cont.prodMk hR₀_cont)).prodMk hQinvSqrt_cont)) hinner_pos
  let toBlocks₂₂CLM :
      Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.toBlocks₂₂
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  let traceCLM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.trace
        map_add' := Matrix.trace_add
        map_smul' := Matrix.trace_smul }
  let Wmat : ActionSymSubspace A → Matrix (Fin n) (Fin n) ℝ :=
    fun B ↦ toBlocks₂₂CLM (Rmat B) -
      ((traceCLM (toBlocks₂₂CLM (Rmat B))) / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hW_cont : ContinuousOn Wmat U :=
    (toBlocks₂₂CLM.continuous.comp_continuousOn hRmat_cont).sub
      (((traceCLM.continuous.comp_continuousOn
        (toBlocks₂₂CLM.continuous.comp_continuousOn hRmat_cont)).div_const (n : ℝ)).smul
        continuousOn_const)
  have hW_eq (B : ActionSymSubspace A) (hB : B ∈ U) :
      Wmat B = actionWhitenedResidual F ⟨B.1, hB⟩ S₀ := by
    rw [actionWhitenedResidual_def, blockWhitenedResidual_def]
    have hQinv_eq : QinvSqrt B =
        ((blockDiagSPD (coordM F ⟨B.1, hB⟩) (coordRho F ⟨B.1, hB⟩)
          (coordRho_pos F ⟨B.1, hB⟩) S₀).invSqrt :
            Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) := by
      dsimp only [QinvSqrt]
      rw [PosDefMatrix.coe_invSqrt, hQ_eq B hB]
    change (Rmat B).toBlocks₂₂ - ((Rmat B).toBlocks₂₂.trace / (n : ℝ)) • 1 = _
    dsimp only [Rmat]
    rw [hQinv_eq, hR₀_eq B hB]
  have hW_zero : Wmat B₀ = 0 := by
    rw [hW_eq B₀ hB₀, actionWhitenedResidual_def]
    dsimp only [S₀]
    rw [actionHiddenMinimizer_def]
    exact blockWhitenedResidual_minimizer (coordM F ⟨B₀.1, hB₀⟩)
      (coordRho F ⟨B₀.1, hB₀⟩) (coordRho_pos F ⟨B₀.1, hB₀⟩) (coordR₀ F ⟨B₀.1, hB₀⟩)
  have hW_tendsto : Tendsto (fun B ↦ frobNorm (Wmat B)) (𝓝 B₀) (𝓝 0) := by
    have h_at : ContinuousAt (fun B ↦ frobNorm (Wmat B)) B₀ :=
      continuous_frobNorm.continuousAt.comp ((hW_cont B₀ hB₀).continuousAt (hU_open.mem_nhds hB₀))
    simpa [hW_zero] using h_at.tendsto
  have hdist_tendsto :
      Tendsto (fun B : ActionSymSubspace A ↦ dist (actionHiddenMinimizerOrOne F B) S₀)
        (𝓝 B₀) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hW_tendsto
      (Filter.Eventually.of_forall fun _ ↦ dist_nonneg) ?_
    filter_upwards [hU_open.mem_nhds hB₀] with B hB
    rw [actionHiddenMinimizerOrOne_apply_posDef F hB, dist_comm, hW_eq B hB,
      actionWhitenedResidual_def, actionHiddenMinimizer_def]
    exact dist_le_frobNorm_blockWhitenedResidual _ _ _ _ S₀
  exact tendsto_iff_dist_tendsto_zero.mpr hdist_tendsto

/-- Continuity of `actionHiddenMinimizerChart F` on the open admissible base cone. -/
theorem continuousOn_actionHiddenMinimizerChart (F : ActionFrame (n := n) A) :
    ContinuousOn (actionHiddenMinimizerChart F)
      {B : ActionSymSubspace A | (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef} := by
  let U : Set (ActionSymSubspace A) :=
    {B : ActionSymSubspace A | (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef}
  have hU_open : IsOpen U := isOpen_actionBase_symSubspace A
  intro B₀ hB₀
  refine ContinuousAt.continuousWithinAt ?_
  let S_map : ActionSymSubspace A → DetOneSPD n := actionHiddenMinimizerOrOne F
  have hS_tendsto : Tendsto S_map (𝓝 B₀) (𝓝 (actionHiddenMinimizer F ⟨B₀.1, hB₀⟩)) :=
    tendsto_actionHiddenMinimizer_at F hB₀
  have hM_tendsto : Tendsto (fun B ↦ ((S_map B : DetOneSPD n) : Matrix (Fin n) (Fin n) ℝ))
      (𝓝 B₀) (𝓝 ((actionHiddenMinimizer F ⟨B₀.1, hB₀⟩ : DetOneSPD n) :
        Matrix (Fin n) (Fin n) ℝ)) :=
    (PosDefMatrix.isEmbedding_coe.continuous.comp
      DetOneSPD.isometry_toPosDef.continuous).tendsto _ |>.comp hS_tendsto
  have hM_pos : Tendsto (fun B ↦ ((S_map B : DetOneSPD n) : Matrix (Fin n) (Fin n) ℝ))
      (𝓝 B₀) (𝓝[{P : Matrix (Fin n) (Fin n) ℝ | P.PosDef}]
        ((actionHiddenMinimizer F ⟨B₀.1, hB₀⟩ : DetOneSPD n) : Matrix (Fin n) (Fin n) ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hM_tendsto
      (Filter.Eventually.of_forall fun B ↦ (S_map B).toPosDef.prop)
  have hlog_tendsto : Tendsto (fun B ↦ cfc Real.log
      ((S_map B : DetOneSPD n) : Matrix (Fin n) (Fin n) ℝ))
      (𝓝 B₀) (𝓝 (cfc Real.log
        ((actionHiddenMinimizer F ⟨B₀.1, hB₀⟩ : DetOneSPD n) : Matrix (Fin n) (Fin n) ℝ))) :=
    (contDiffOn_detOneLog.continuousOn _
      (actionHiddenMinimizer F ⟨B₀.1, hB₀⟩).toPosDef.prop).tendsto.comp hM_pos
  let L_map : ActionSymSubspace A → slSymSubspace n := fun B ↦ detOneLog (S_map B)
  have hL_tendsto : Tendsto L_map (𝓝 B₀)
      (𝓝 (detOneLog (actionHiddenMinimizer F ⟨B₀.1, hB₀⟩))) := by
    rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff, coe_detOneLog]
    refine hlog_tendsto.congr' (Filter.Eventually.of_forall fun B ↦ ?_)
    exact (coe_detOneLog (S_map B)).symm
  have hξ_tendsto : Tendsto (fun B ↦ slFrobEquiv n (L_map B)) (𝓝 B₀)
      (𝓝 (actionHiddenMinimizerChart F B₀)) := by
    rw [actionHiddenMinimizerChart_apply_posDef F hB₀]
    exact (slFrobEquiv n).continuous.tendsto _ |>.comp hL_tendsto
  refine hξ_tendsto.congr' ?_
  filter_upwards [hU_open.mem_nhds hB₀] with B hB
  dsimp only [L_map, S_map]
  rw [actionHiddenMinimizerOrOne_apply_posDef F hB, actionHiddenMinimizerChart_apply_posDef F hB]

end ChartEnergyAndVertGrad

/-! ### 3. Symmetry, positive definiteness, and invertibility of the vertical Hessian -/

section VerticalHessian

variable {d m n : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}

/-- Symmetry of the vertical Hessian operator $D_\xi (\nabla_\xi E(B, \xi))$ on
`slFrobSubmodule n` via Schwarz symmetry of the second Fréchet derivative. -/
theorem isSymm_fderiv_actionBundleVertGrad (F : ActionFrame (n := n) A)
    {B : ActionSymSubspace A} (hB : (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef)
    (ξ u w : slFrobSubmodule n) :
    inner ℝ (fderiv ℝ (actionBundleVertGrad F B) ξ u) w =
      inner ℝ u (fderiv ℝ (actionBundleVertGrad F B) ξ w) := by
  let f : slFrobSubmodule n → ℝ := actionBundleChartEnergy F B
  let g : slFrobSubmodule n → slFrobSubmodule n := actionBundleVertGrad F B
  have hf_cd : ContDiff ℝ ω f := contDiff_actionBundleChartEnergy_vertical F hB
  have hg_cd : ContDiff ℝ ω g := contDiff_actionBundleVertGrad_vertical F hB
  have hg_diff : DifferentiableAt ℝ g ξ := (hg_cd.differentiable (by simp)) ξ
  have hf'_diff : DifferentiableAt ℝ (fderiv ℝ f) ξ :=
    (hf_cd.fderiv_right (m := 1) le_top).differentiable one_ne_zero ξ
  have hinner_eq (a b : slFrobSubmodule n) :
      inner ℝ (fderiv ℝ g ξ a) b = fderiv ℝ (fderiv ℝ f) ξ a b := by
    have h1 : fderiv ℝ (fun τ ↦ inner ℝ (g τ) b) ξ a = inner ℝ (fderiv ℝ g ξ a) b := by
      rw [fderiv_inner_apply ℝ hg_diff (differentiableAt_const b)]
      simp
    have h2 : fderiv ℝ (fun τ ↦ inner ℝ (g τ) b) ξ a = fderiv ℝ (fderiv ℝ f) ξ a b := by
      rw [show (fun τ ↦ inner ℝ (g τ) b) = fun τ ↦ (ContinuousLinearMap.apply ℝ ℝ b) (fderiv ℝ f τ)
        from funext fun τ ↦ inner_actionBundleVertGrad F B τ b]
      have hcomp :=
        ((ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp ξ hf'_diff.hasFDerivAt).fderiv
      simpa [Function.comp_def] using DFunLike.congr_fun hcomp a
    exact h1.symm.trans h2
  rw [hinner_eq u w, real_inner_comm, hinner_eq w u]
  exact hf_cd.contDiffAt.isSymmSndFDerivAt_of_omega u w

/-- Strict positive definiteness of the vertical Hessian at the canonical fiber minimizer
$\xi_\star(B)$: $\langle D_\xi \nabla_\xi E(B, \xi_\star(B)) v, v \rangle > 0$ for all
$v \ne 0$. -/
theorem posDef_fderiv_actionBundleVertGrad (F : ActionFrame (n := n) A)
    {B : ActionSymSubspace A} (hB : (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef)
    {v : slFrobSubmodule n} (hv : v ≠ 0) :
    0 < inner ℝ
      (fderiv ℝ (actionBundleVertGrad F B) (actionHiddenMinimizerChart F B) v) v := by
  let ξ₀ : slFrobSubmodule n := actionHiddenMinimizerChart F B
  let X₀ : slSymSubspace n := (slFrobEquiv n).symm ξ₀
  let S₀ : DetOneSPD n := actionHiddenMinimizer F ⟨B.1, hB⟩
  have hX₀_eq : X₀ = detOneLog S₀ := by
    dsimp only [X₀, ξ₀]
    rw [actionHiddenMinimizerChart_apply_posDef F hB, ContinuousLinearEquiv.symm_apply_apply]
  have hS₀_eq : detOneExp X₀ = S₀ := by rw [hX₀_eq, detOneExp_detOneLog]
  let Y : slSymSubspace n := (slFrobEquiv n).symm v
  have hY_ne : Y ≠ 0 := fun h0 ↦ hv ((slFrobEquiv n).symm.injective (h0.trans (map_zero _).symm))
  let Z : slSymSubspace n := whitenedExpFDerivEquiv X₀ Y
  have hZ_ne : Z ≠ 0 :=
    fun h0 ↦ hY_ne ((whitenedExpFDerivEquiv X₀).injective (h0.trans (map_zero _).symm))
  let γ : ℝ → DetOneSPD n := fun t ↦
    detOneGeodesicStep S₀ Z.1 (isHermitian_coe_slSymSubspace Z) (trace_coe_slSymSubspace Z) t
  let η : ℝ → slFrobSubmodule n := fun t ↦ slFrobEquiv n (detOneLog (γ t))
  have hγ_cd : ContDiff ℝ ω (fun t : ℝ ↦ ((γ t : DetOneSPD n) : Matrix (Fin n) (Fin n) ℝ)) := by
    rw [show (fun t : ℝ ↦ ((γ t : DetOneSPD n) : Matrix (Fin n) (Fin n) ℝ)) =
        fun t ↦ (S₀.toPosDef.sqrt : Matrix (Fin n) (Fin n) ℝ) * exp (t • Z.1) *
          (S₀.toPosDef.sqrt : Matrix (Fin n) (Fin n) ℝ) from
      funext fun t ↦ coe_detOneGeodesicStep S₀ Z.1
        (isHermitian_coe_slSymSubspace Z) (trace_coe_slSymSubspace Z) t]
    exact (contDiff_const.mul ((NormedSpace.contDiff_exp (𝕂 := ℝ) (k := ω)).comp
      (contDiff_id.smul contDiff_const))).mul contDiff_const
  have hlog_cd : ContDiff ℝ ω (fun t : ℝ ↦
      cfc Real.log ((γ t : DetOneSPD n) : Matrix (Fin n) (Fin n) ℝ)) :=
    contDiffOn_univ.mp <| contDiffOn_detOneLog.comp hγ_cd.contDiffOn fun t _ ↦ (γ t).toPosDef.prop
  have hdetOneLog_cd : ContDiff ℝ ω (fun t : ℝ ↦ detOneLog (γ t)) :=
    contDiff_submodule_mk (slSymSubspace n) hlog_cd fun t ↦ coe_detOneLog (γ t)
  have hη_cd : ContDiff ℝ ω η :=
    (slFrobEquiv n).toContinuousLinearMap.contDiff.comp hdetOneLog_cd
  have hη_c2 : ContDiff ℝ 2 η := hη_cd.of_le (by simp)
  have hη_diff : Differentiable ℝ η := hη_cd.differentiable (by simp)
  have hη0 : η 0 = ξ₀ := by
    dsimp only [η, γ, ξ₀]
    rw [detOneGeodesicStep_zero, actionHiddenMinimizerChart_apply_posDef F hB]
  have hderiv_η0 : deriv η 0 = v := by
    let L : slFrobSubmodule n →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
      (slSymSubspace n).subtypeL.comp (slFrobEquiv n).symm.toContinuousLinearMap
    have hγ_exp : (fun t : ℝ ↦ ((γ t : DetOneSPD n) : Matrix (Fin n) (Fin n) ℝ)) =
        fun t ↦ exp (L (η t)) := by
      funext t
      have h1 : (slFrobEquiv n).symm (η t) = detOneLog (γ t) :=
        ContinuousLinearEquiv.symm_apply_apply _ _
      change ((γ t : DetOneSPD n) : Matrix (Fin n) (Fin n) ℝ) =
        exp (((slFrobEquiv n).symm (η t) : slSymSubspace n) : Matrix (Fin n) (Fin n) ℝ)
      rw [h1, ← coe_detOneExp, detOneExp_detOneLog]
    have hd_lhs : HasDerivAt (fun t : ℝ ↦ ((γ t : DetOneSPD n) : Matrix (Fin n) (Fin n) ℝ))
        (TauCeti.expFDeriv ℝ X₀.val (L (deriv η 0))) 0 := by
      rw [hγ_exp]
      have hL_deriv : HasDerivAt (fun t : ℝ ↦ L (η t)) (L (deriv η 0)) 0 :=
        L.hasFDerivAt.comp_hasDerivAt 0 (hη_diff 0).hasDerivAt
      have hL0 : L (η 0) = X₀.val := by
        rw [hη0]
        rfl
      have hexp := (TauCeti.hasFDerivAt_exp (𝕂 := ℝ) (L (η 0))).comp_hasDerivAt 0 hL_deriv
      rwa [hL0] at hexp
    have hd_rhs : HasDerivAt (fun t : ℝ ↦ ((γ t : DetOneSPD n) : Matrix (Fin n) (Fin n) ℝ))
        (TauCeti.expFDeriv ℝ X₀.val Y.val) 0 := by
      rw [show (fun t : ℝ ↦ ((γ t : DetOneSPD n) : Matrix (Fin n) (Fin n) ℝ)) =
          fun t ↦ (S₀.toPosDef.sqrt : Matrix (Fin n) (Fin n) ℝ) * exp (t • Z.1) *
            (S₀.toPosDef.sqrt : Matrix (Fin n) (Fin n) ℝ) from
        funext fun t ↦ coe_detOneGeodesicStep S₀ Z.1
          (isHermitian_coe_slSymSubspace Z) (trace_coe_slSymSubspace Z) t]
      have hexp0 := ((TauCeti.hasFDerivAt_exp (𝕂 := ℝ) ((0 : ℝ) • Z.1)).comp_hasDerivAt 0
        (((hasDerivAt_id (0 : ℝ)).smul_const Z.1).congr_deriv (one_smul ℝ Z.1))).congr_deriv
        (by rw [zero_smul, TauCeti.expFDeriv_zero, one_apply_eq_self])
      have hmul := (hexp0.const_mul (S₀.toPosDef.sqrt : Matrix (Fin n) (Fin n) ℝ)).mul_const
        (S₀.toPosDef.sqrt : Matrix (Fin n) (Fin n) ℝ)
      refine hmul.congr_deriv ?_
      have hZ_eq : (Z : Matrix (Fin n) (Fin n) ℝ) =
          (S₀.toPosDef.invSqrt : Matrix (Fin n) (Fin n) ℝ) * TauCeti.expFDeriv ℝ X₀.val Y.val *
            (S₀.toPosDef.invSqrt : Matrix (Fin n) (Fin n) ℝ) := by
        dsimp only [Z]
        rw [coe_whitenedExpFDerivEquiv_apply, hS₀_eq]
      rw [hZ_eq]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (S₀.toPosDef.invSqrt : Matrix (Fin n) (Fin n) ℝ),
        S₀.toPosDef.invSqrt_mul_sqrt, Matrix.mul_one, ← Matrix.mul_assoc,
        S₀.toPosDef.sqrt_mul_invSqrt, Matrix.one_mul]
    have heq := (isHermitian_coe_slSymSubspace X₀).bijective_expFDeriv.1
      (hd_lhs.unique hd_rhs)
    exact (slFrobEquiv n).symm.injective (Subtype.ext heq)
  let φ : ℝ → ℝ := fun t ↦ actionBundleChartEnergy F B (η t)
  have hf_cd : ContDiff ℝ ω (actionBundleChartEnergy F B) :=
    contDiff_actionBundleChartEnergy_vertical F hB
  have hg_cd : ContDiff ℝ ω (actionBundleVertGrad F B) :=
    contDiff_actionBundleVertGrad_vertical F hB
  have hφ_deriv1 : deriv φ =
      fun t ↦ inner ℝ (actionBundleVertGrad F B (η t)) (deriv η t) := by
    funext t
    have hf_at : HasFDerivAt (actionBundleChartEnergy F B)
        (fderiv ℝ (actionBundleChartEnergy F B) (η t)) (η t) :=
      ((hf_cd.differentiable (by simp)) (η t)).hasFDerivAt
    have hcomp : HasDerivAt φ (fderiv ℝ (actionBundleChartEnergy F B) (η t) (deriv η t)) t :=
      hf_at.comp_hasDerivAt t (hη_diff t).hasDerivAt
    rw [hcomp.deriv, inner_actionBundleVertGrad]
  have hφ_deriv2 : deriv (deriv φ) 0 =
      inner ℝ (fderiv ℝ (actionBundleVertGrad F B) ξ₀ v) v := by
    rw [hφ_deriv1]
    have hg_at : HasDerivAt (fun t ↦ actionBundleVertGrad F B (η t))
        (fderiv ℝ (actionBundleVertGrad F B) ξ₀ v) 0 := by
      have h1 := ((hg_cd.differentiable (by simp)) (η 0)).hasFDerivAt.comp_hasDerivAt 0
        (hη_diff 0).hasDerivAt
      rwa [hη0, hderiv_η0] at h1
    have hη'_at : HasDerivAt (deriv η) (deriv (deriv η) 0) 0 :=
      (hη_c2.differentiable_deriv_two 0).hasDerivAt
    have hinner := hg_at.inner ℝ hη'_at
    rw [hinner.deriv, hη0, hderiv_η0, actionBundleVertGrad_minimizer F hB, inner_zero_left,
      zero_add]
  have hφ_eq : φ = fun t ↦ blockFiberObj (coordM F ⟨B.1, hB⟩) (coordRho F ⟨B.1, hB⟩)
      (coordRho_pos F ⟨B.1, hB⟩) (coordR₀ F ⟨B.1, hB⟩) (γ t) := by
    funext t
    dsimp only [φ]
    rw [actionBundleChartEnergy_eq_actionFiberObj F hB, actionFiberObj_def]
    congr 1
    dsimp only [η]
    rw [ContinuousLinearEquiv.symm_apply_apply, detOneExp_detOneLog]
  have hbound := (deriv2_blockFiberObj_step_bounds (coordM F ⟨B.1, hB⟩)
    (coordRho F ⟨B.1, hB⟩) (coordRho_pos F ⟨B.1, hB⟩) (coordR₀ F ⟨B.1, hB⟩)
    S₀ Z.1 (isHermitian_coe_slSymSubspace Z) (trace_coe_slSymSubspace Z) 0).1
  rw [← hφ_eq, hφ_deriv2] at hbound
  have hfrob_pos : 0 < frobNorm (Z : Matrix (Fin n) (Fin n) ℝ) := by
    refine lt_of_le_of_ne (PosDefMatrix.frobNorm_nonneg _) fun h0 ↦ hZ_ne ?_
    exact Subtype.ext ((PosDefMatrix.frobNorm_eq_zero_iff _).mp h0.symm)
  exact lt_of_lt_of_le (sq_pos_of_pos hfrob_pos) hbound

/-- Strict positive definiteness of the vertical Hessian at any global minimizer of
`actionBundleChartEnergy F B`. -/
theorem posDef_fderiv_actionBundleVertGrad_of_isMin (F : ActionFrame (n := n) A)
    {B : ActionSymSubspace A} (hB : (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef)
    {ξ : slFrobSubmodule n}
    (hmin : ∀ τ : slFrobSubmodule n,
      actionBundleChartEnergy F B ξ ≤ actionBundleChartEnergy F B τ)
    {v : slFrobSubmodule n} (hv : v ≠ 0) :
    0 < inner ℝ (fderiv ℝ (actionBundleVertGrad F B) ξ v) v := by
  rw [eq_actionHiddenMinimizerChart_of_isMin F hB hmin]
  exact posDef_fderiv_actionBundleVertGrad F hB hv

/-- The vertical Hessian $H_v(B) = D_\xi \nabla_\xi E(B, \xi_\star(B))$ promoted to a continuous
linear automorphism of `slFrobSubmodule n`. -/
def actionVertHessianEquiv (F : ActionFrame (n := n) A) {B : ActionSymSubspace A}
    (hB : (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef) :
    slFrobSubmodule n ≃L[ℝ] slFrobSubmodule n := by
  let H_v : slFrobSubmodule n →L[ℝ] slFrobSubmodule n :=
    fderiv ℝ (actionBundleVertGrad F B) (actionHiddenMinimizerChart F B)
  have hinj : Function.Injective H_v.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    by_contra hne
    have hpos := posDef_fderiv_actionBundleVertGrad F hB hne
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hv
    rw [hv, inner_zero_left] at hpos
    exact lt_irrefl 0 hpos
  exact (LinearEquiv.ofInjectiveEndo H_v.toLinearMap hinj).toContinuousLinearEquiv

/-- Definitional equality for `actionVertHessianEquiv`. -/
theorem actionVertHessianEquiv_def (F : ActionFrame (n := n) A) {B : ActionSymSubspace A}
    (hB : (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef) :
    (actionVertHessianEquiv F hB : slFrobSubmodule n →L[ℝ] slFrobSubmodule n) =
      fderiv ℝ (actionBundleVertGrad F B) (actionHiddenMinimizerChart F B) := by
  ext v
  rfl

/-- Application formula for `actionVertHessianEquiv`. -/
@[simp]
theorem actionVertHessianEquiv_apply (F : ActionFrame (n := n) A) {B : ActionSymSubspace A}
    (hB : (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef) (v : slFrobSubmodule n) :
    actionVertHessianEquiv F hB v =
      fderiv ℝ (actionBundleVertGrad F B) (actionHiddenMinimizerChart F B) v := by
  rfl

end VerticalHessian

/-! ### 4. Analytic Implicit Function Theorem and real-analyticity theorems -/

section AnalyticityTheorems

variable {d m n : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}

/-- Real-analyticity (`ContDiffOn ℝ ω`) of `actionHiddenMinimizerChart F` on the open admissible
base cone `{B : ActionSymSubspace A | (Aᵀ * B.1).PosDef}` via the analytic implicit function
theorem (`ContDiffAt.to_localInverse`). -/
theorem contDiffOn_actionHiddenMinimizerChart (F : ActionFrame (n := n) A) :
    ContDiffOn ℝ ω (actionHiddenMinimizerChart F)
      {B : ActionSymSubspace A | (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef} := by
  let U : Set (ActionSymSubspace A) :=
    {B : ActionSymSubspace A | (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef}
  have hU_open : IsOpen U := isOpen_actionBase_symSubspace A
  have hUV_open : IsOpen (U ×ˢ (Set.univ : Set (slFrobSubmodule n))) := hU_open.prod isOpen_univ
  have hg_cd := contDiffOn_actionBundleVertGrad F
  have : CompleteSpace (ActionSymSubspace A × slFrobSubmodule n) := FiniteDimensional.completeSpace
    ℝ _
  intro B₀ hB₀
  refine ContDiffAt.contDiffWithinAt ?_
  let ξ₀ : slFrobSubmodule n := actionHiddenMinimizerChart F B₀
  let G : ActionSymSubspace A × slFrobSubmodule n → ActionSymSubspace A × slFrobSubmodule n :=
    fun p ↦ (p.1, actionBundleVertGrad F p.1 p.2)
  have hG_cd : ContDiffAt ℝ ω G (B₀, ξ₀) :=
    contDiffAt_fst.prodMk (hg_cd.contDiffAt (hUV_open.mem_nhds ⟨hB₀, trivial⟩))
  let H_v : slFrobSubmodule n ≃L[ℝ] slFrobSubmodule n := actionVertHessianEquiv F hB₀
  let L_B : ActionSymSubspace A →L[ℝ] slFrobSubmodule n :=
    fderiv ℝ (fun B ↦ actionBundleVertGrad F B ξ₀) B₀
  let G' : (ActionSymSubspace A × slFrobSubmodule n) ≃L[ℝ]
      (ActionSymSubspace A × slFrobSubmodule n) :=
    { toFun := fun p ↦ (p.1, L_B p.1 + H_v p.2)
      invFun := fun q ↦ (q.1, H_v.symm (q.2 - L_B q.1))
      map_add' := fun p q ↦ Prod.ext rfl (by simp [add_add_add_comm])
      map_smul' := fun c p ↦ Prod.ext rfl (by simp [smul_add])
      left_inv := fun p ↦ Prod.ext rfl (by simp)
      right_inv := fun q ↦ Prod.ext rfl (by simp)
      continuous_toFun := continuous_fst.prodMk
        ((L_B.continuous.comp continuous_fst).add (H_v.continuous.comp continuous_snd))
      continuous_invFun := continuous_fst.prodMk
        (H_v.symm.continuous.comp (continuous_snd.sub (L_B.continuous.comp continuous_fst))) }
  have hG'_eq : fderiv ℝ G (B₀, ξ₀) =
      (G' : (ActionSymSubspace A × slFrobSubmodule n) →L[ℝ]
        (ActionSymSubspace A × slFrobSubmodule n)) := by
    have hg_at : DifferentiableAt ℝ (Function.uncurry (actionBundleVertGrad F)) (B₀, ξ₀) :=
      (hg_cd.contDiffAt (hUV_open.mem_nhds ⟨hB₀, trivial⟩)).differentiableAt (by simp)
    have hG_fderiv : fderiv ℝ G (B₀, ξ₀) =
        (ContinuousLinearMap.fst ℝ (ActionSymSubspace A) (slFrobSubmodule n)).prod
          (fderiv ℝ (Function.uncurry (actionBundleVertGrad F)) (B₀, ξ₀)) :=
      (hasFDerivAt_fst.prodMk hg_at.hasFDerivAt).fderiv
    rw [hG_fderiv]
    refine ContinuousLinearMap.ext fun ⟨dB, dξ⟩ ↦ Prod.ext rfl ?_
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearEquiv.coe_coe]
    change fderiv ℝ (Function.uncurry (actionBundleVertGrad F)) (B₀, ξ₀) (dB, dξ) =
      L_B dB + H_v dξ
    have hdB : L_B dB =
        fderiv ℝ (Function.uncurry (actionBundleVertGrad F)) (B₀, ξ₀) (dB, 0) := by
      have hL : (fun B ↦ actionBundleVertGrad F B ξ₀) =
          fun B ↦ Function.uncurry (actionBundleVertGrad F) (B, ξ₀) := rfl
      dsimp only [L_B]
      rw [hL, fderiv_comp_fst hg_at]
      rfl
    have hdξ : H_v dξ =
        fderiv ℝ (Function.uncurry (actionBundleVertGrad F)) (B₀, ξ₀) (0, dξ) := by
      have hH : actionBundleVertGrad F B₀ =
          fun ξ ↦ Function.uncurry (actionBundleVertGrad F) (B₀, ξ) := rfl
      dsimp only [H_v, ξ₀]
      rw [actionVertHessianEquiv_apply, hH, fderiv_comp_snd hg_at]
      rfl
    rw [hdB, hdξ, ← map_add]
    congr 1
    exact Prod.ext (add_zero dB).symm (zero_add dξ).symm
  have hG'_has : HasFDerivAt G
      (G' : (ActionSymSubspace A × slFrobSubmodule n) →L[ℝ]
        (ActionSymSubspace A × slFrobSubmodule n)) (B₀, ξ₀) :=
    hG'_eq ▸ (hG_cd.differentiableAt (by simp)).hasFDerivAt
  let ψ := hG_cd.localInverse hG'_has (by simp)
  have hG_pt : G (B₀, ξ₀) = (B₀, (0 : slFrobSubmodule n)) :=
    Prod.ext rfl (actionBundleVertGrad_minimizer F hB₀)
  have hψ_at : ContDiffAt ℝ ω ψ (B₀, (0 : slFrobSubmodule n)) := by
    have h := hG_cd.to_localInverse hG'_has (by simp)
    rwa [hG_pt] at h
  have hψ_cd : ContDiffAt ℝ ω (fun B ↦ (ψ (B, (0 : slFrobSubmodule n))).2) B₀ :=
    (contDiffAt_snd : ContDiffAt ℝ ω Prod.snd (ψ (B₀, (0 : slFrobSubmodule n)))).comp B₀
      (hψ_at.comp B₀ (contDiffAt_id.prodMk contDiffAt_const))
  have hleft := (hG_cd.hasStrictFDerivAt hG'_has (by simp)).eventually_left_inverse
  have hcont_sec : ContinuousAt (fun B ↦ (B, actionHiddenMinimizerChart F B)) B₀ :=
    continuousAt_id.prodMk
      ((continuousOn_actionHiddenMinimizerChart F).continuousAt (hU_open.mem_nhds hB₀))
  refine hψ_cd.congr_of_eventuallyEq ?_
  filter_upwards [hU_open.mem_nhds hB₀, hcont_sec.tendsto.eventually hleft] with B hB hinv
  have hGB : G (B, actionHiddenMinimizerChart F B) = (B, (0 : slFrobSubmodule n)) :=
    Prod.ext rfl (actionBundleVertGrad_minimizer F hB)
  have hinv' : ψ (B, (0 : slFrobSubmodule n)) = (B, actionHiddenMinimizerChart F B) := by
    change (hG_cd.hasStrictFDerivAt hG'_has (by simp)).localInverse G G' (B₀, ξ₀)
        (B, (0 : slFrobSubmodule n)) = _
    rwa [← hGB]
  exact (congrArg Prod.snd hinv').symm

/-- **Real-analyticity of $\log \Sigma_\star$ (, Appendix B Step 5):**
`B ↦ detOneLog (actionHiddenMinimizer F B)` is real analytic (`ContDiffOn ℝ ω`) on the open
admissible cone `{B : ActionSymSubspace A | (Aᵀ * B.1).PosDef}`. -/
theorem contDiffOn_detOneLog_actionHiddenMinimizer (F : ActionFrame (n := n) A) :
    ContDiffOn ℝ ω
      (fun B : ActionSymSubspace A ↦
        let _ := Classical.propDecidable
        if hB : (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef then
          detOneLog (actionHiddenMinimizer F ⟨B.1, hB⟩)
        else 0)
      {B : ActionSymSubspace A | (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef} := by
  refine ((slFrobEquiv n).symm.toContinuousLinearMap.contDiff.comp_contDiffOn
    (contDiffOn_actionHiddenMinimizerChart F)).congr fun B hB ↦ ?_
  classical
  have hB' : (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef := hB
  dsimp only [Function.comp_apply]
  rw [dite_eq_left hB', actionHiddenMinimizerChart_apply_posDef F hB']
  exact ((slFrobEquiv n).symm_apply_apply _).symm

/-- **Real-analyticity of the hidden minimizer $\Sigma_\star$:**
`B ↦ (actionHiddenMinimizer F B : Matrix (Fin n) (Fin n) ℝ)` is real analytic (`ContDiffOn ℝ ω`)
on the open admissible cone `{B : ActionSymSubspace A | (Aᵀ * B.1).PosDef}`. -/
theorem contDiffOn_actionHiddenMinimizer (F : ActionFrame (n := n) A) :
    ContDiffOn ℝ ω
      (fun B : ActionSymSubspace A ↦
        let _ := Classical.propDecidable
        if hB : (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef then
          ((actionHiddenMinimizer F ⟨B.1, hB⟩ : PosDefMatrix (Fin n)) :
            Matrix (Fin n) (Fin n) ℝ)
        else 0)
      {B : ActionSymSubspace A | (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef} := by
  refine (contDiff_detOneExp.comp_contDiffOn
    (contDiffOn_detOneLog_actionHiddenMinimizer F)).congr fun B hB ↦ ?_
  classical
  have hB' : (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef := hB
  dsimp only [Function.comp_apply]
  rw [dite_eq_left hB', dite_eq_left hB', detOneExp_detOneLog]

/-- **Real-analyticity of $\log s_A$:** for any full-column-rank
$A \in \mathbb{R}^{d \times m}$ with $m < d$, `B ↦ detOneLog (canonicalController hA hlt B)` is
real analytic (`ContDiffOn ℝ ω`) on the open admissible cone
`{B : ActionSymSubspace A | (Aᵀ * B.1).PosDef}`. -/
theorem contDiffOn_detOneLog_canonicalController (hA : Function.Injective A.mulVec)
    (hlt : m < d) :
    ContDiffOn ℝ ω
      (fun B : ActionSymSubspace A ↦
        let _ := Classical.propDecidable
        if hB : (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef then
          detOneLog (canonicalController hA hlt ⟨B.1, hB⟩)
        else 0)
      {B : ActionSymSubspace A | (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef} := by
  obtain ⟨F⟩ := exists_actionFrame hA (Nat.add_sub_of_le hlt.le) (Nat.sub_pos_of_lt hlt)
  let logMap : ActionSymSubspace A → ActionSymSubspace A × slSymSubspace (d - m) :=
    fun B ↦ (B,
      let _ := Classical.propDecidable
      if hB : (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef then
        detOneLog (actionHiddenMinimizer F ⟨B.1, hB⟩)
      else 0)
  have hlog : ContDiffOn ℝ ω logMap
      {B : ActionSymSubspace A | (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef} :=
    contDiffOn_id.prodMk (contDiffOn_detOneLog_actionHiddenMinimizer F)
  refine ((contDiffOn_actionBundleChartForward F).comp hlog fun B hB ↦ ⟨hB, trivial⟩).congr
    fun B hB ↦ ?_
  classical
  have hB' : (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef := hB
  dsimp only [Function.comp_apply, logMap]
  rw [dite_eq_left hB', dite_eq_left hB', actionBundleChartForward_apply_posDef F hB',
    detOneExp_detOneLog, ← canonicalController_eq_actionBundleMap F ⟨B.1, hB'⟩]

/-- **Real-analyticity of the canonical controller $s_A$ (,
`06_spd_action_bundle.tex:76`):** for any full-column-rank $A \in \mathbb{R}^{d \times m}$ with
$m < d$, `B ↦ (canonicalController hA hlt B : Matrix (Fin d) (Fin d) ℝ)` is real analytic
(`ContDiffOn ℝ ω`) on the open admissible cone
`{B : ActionSymSubspace A | (Aᵀ * B.1).PosDef}`. -/
theorem contDiffOn_canonicalController (hA : Function.Injective A.mulVec) (hlt : m < d) :
    ContDiffOn ℝ ω
      (fun B : ActionSymSubspace A ↦
        let _ := Classical.propDecidable
        if hB : (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef then
          ((canonicalController hA hlt ⟨B.1, hB⟩ : PosDefMatrix (Fin d)) :
            Matrix (Fin d) (Fin d) ℝ)
        else 0)
      {B : ActionSymSubspace A | (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef} := by
  refine (contDiff_detOneExp.comp_contDiffOn
    (contDiffOn_detOneLog_canonicalController hA hlt)).congr fun B hB ↦ ?_
  classical
  have hB' : (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef := hB
  dsimp only [Function.comp_apply]
  rw [dite_eq_left hB', dite_eq_left hB', detOneExp_detOneLog]

/-- **Real-analyticity of the squared canonical cost $\mathfrak{C}_A^2$
(, `06_spd_action_bundle.tex:76`):** for any full-column-rank
$A \in \mathbb{R}^{d \times m}$ with $m < d$, `B ↦ canonicalCost hA hlt B ^ 2` is real analytic
(`ContDiffOn ℝ ω`) on the open admissible cone
`{B : ActionSymSubspace A | (Aᵀ * B.1).PosDef}`. -/
theorem contDiffOn_canonicalCost_sq (hA : Function.Injective A.mulVec) (hlt : m < d) :
    ContDiffOn ℝ ω
      (fun B : ActionSymSubspace A ↦
        let _ := Classical.propDecidable
        if hB : (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef then
          canonicalCost hA hlt ⟨B.1, hB⟩ ^ 2
        else 0)
      {B : ActionSymSubspace A | (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef} := by
  have hmat : ContDiffOn ℝ ω
      (fun B : ActionSymSubspace A ↦
        let _ := Classical.propDecidable
        if hB : (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef then
          (detOneLog (canonicalController hA hlt ⟨B.1, hB⟩) : Matrix (Fin d) (Fin d) ℝ)
        else 0)
      {B : ActionSymSubspace A | (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef} := by
    refine ((slSymSubspace d).subtypeL.contDiff.comp_contDiffOn
      (contDiffOn_detOneLog_canonicalController hA hlt)).congr fun B hB ↦ ?_
    classical
    have hB' : (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef := hB
    dsimp only [Function.comp_apply, ContinuousLinearMap.coe_coe, Submodule.coe_subtypeL,
      Submodule.subtype_apply]
    rw [dite_eq_left hB', dite_eq_left hB']
  refine (contDiff_frobNormSq.comp_contDiffOn hmat).congr fun B hB ↦ ?_
  classical
  have hB' : (Aᵀ * (B : Matrix (Fin d) (Fin m) ℝ)).PosDef := hB
  dsimp only [Function.comp_apply]
  rw [dite_eq_left hB', dite_eq_left hB', canonicalCost_eq_frobNorm_log, PosDefMatrix.frobNorm_sq,
    coe_detOneLog]

end AnalyticityTheorems

end Papers.arxiv_2607_06723
