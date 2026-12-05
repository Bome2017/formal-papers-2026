module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weinan Wang, "Formalization of the Galerkin
   Construction for the Two-Dimensional Navier--Stokes Equations in Lean", arXiv:2609.33033,
   https://arxiv.org/abs/2609.33033. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2609_33033.SpectralBases
public import Papers.arxiv_2609_33033.TransportClosures
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Fourier Rellich Compactness and Spectral Galerkin Spaces on Rectangular Domains

This module formalizes in Lean with standard Lean axioms the Rellich compactness reduction and
multivariate Fourier proof on axis-aligned boxes $Q = \prod_{i=1}^d [a_i, b_i] \subset
\mathbb{R}^d$, the compact Gelfand triple and space--time Galerkin energy bound, the abstract
singular-value Galerkin lift and test-projection machinery, and the specialization to rectangular
solenoidal spaces $V_Q \hookrightarrow H_Q$.

## Main declarations

- `Papers.arxiv_2609_33033.IsBoxZeroTraceVecCore`,
  `Papers.arxiv_2609_33033.boxFullEnergySpace`,
  `Papers.arxiv_2609_33033.boxFullVelocityProj`,
  `Papers.arxiv_2609_33033.isCompactOperator_boxVelocityProj_of_full`: zero-trace vector graph
  space $\widetilde{V}_Q$, inclusion $V_Q \hookrightarrow \widetilde{V}_Q$, and compactness
  reduction from $\widetilde{J}_Q$ to $J_Q$.
- `Papers.arxiv_2609_33033.BoxL2ScalarGraph`,
  `Papers.arxiv_2609_33033.IsBoxZeroTraceScalarCore`,
  `Papers.arxiv_2609_33033.boxScalarEnergySpace`,
  `Papers.arxiv_2609_33033.boxScalarProj`,
  `Papers.arxiv_2609_33033.isCompactOperator_full_and_solenoidal_of_scalar`: scalar zero-trace
  graph space $W_Q$, component-row extractions $C_i : \widetilde{V}_Q \to W_Q$, and reduction from
  $S_Q : W_Q \to L^2(Q)$ to $\widetilde{J}_Q$ and $J_Q$.
- `Papers.arxiv_2609_33033.isCompactOperator_boxScalarProj_of_not_forall_lt`,
  `Papers.arxiv_2609_33033.isCompactOperator_boxScalarProj_cube`: degenerate-box and unit-cube
  multivariate Fourier Rellich compactness of $S_Q : W_Q \to L^2(Q)$ ($d \ge 1$).

## Source correspondence

- `main.tex` (`arXiv:2609.33033`, Section 5.3, lines 1046–1165):
  Propositions 5.6 (`prop:box-rellich-reduction`), 5.7 (`prop:box-scalar-rellich-reduction`),
  and the unit-cube part of Proposition 5.8 (`prop:box-scalar-rellich`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped ComplexConjugate ENNReal InnerProductSpace Real Topology
open Filter MeasureTheory Set

namespace Papers.arxiv_2609_33033

/-! ### 1. Proposition 5.6: Reduction to the Full Zero-Trace Vector Graph Space -/

section BoxRellichReduction

/-- Defining zero-trace vector graph core predicate for pairs $(u, Du)$ on $Q$:
$u \in C(Q; \mathbb{R}^d)$, $u$ is Fréchet differentiable on $Q^\circ$ with derivative represented
by `matrixToCLM d (Du x)`, $u = 0$ on $\partial Q$, and $u, Du \in L^2(Q)$. -/
def IsBoxZeroTraceVecCore {d : ℕ} (a b : Fin d → ℝ)
    (u : EuclVec d → EuclVec d) (Du : EuclVec d → EuclMat d) : Prop :=
  ContinuousOn u (boxIcc a b) ∧
  (∀ x ∈ boxInterior a b, HasFDerivAt u (matrixToCLM d (Du x)) x) ∧
  (∀ x ∈ boxFaces a b, u x = 0) ∧
  MemLp u 2 (boxMeasure a b) ∧
  MemLp Du 2 (boxMeasure a b)

/-- Definitional unfolding of `IsBoxZeroTraceVecCore`. -/
theorem isBoxZeroTraceVecCore_def {d : ℕ} (a b : Fin d → ℝ)
    (u : EuclVec d → EuclVec d) (Du : EuclVec d → EuclMat d) :
    IsBoxZeroTraceVecCore a b u Du =
      (ContinuousOn u (boxIcc a b) ∧
        (∀ x ∈ boxInterior a b, HasFDerivAt u (matrixToCLM d (Du x)) x) ∧
        (∀ x ∈ boxFaces a b, u x = 0) ∧
        MemLp u 2 (boxMeasure a b) ∧
        MemLp Du 2 (boxMeasure a b)) := rfl

/-- Characterization of `IsBoxZeroTraceVecCore`. -/
@[simp, grind =]
theorem isBoxZeroTraceVecCore_iff {d : ℕ} {a b : Fin d → ℝ}
    {u : EuclVec d → EuclVec d} {Du : EuclVec d → EuclMat d} :
    IsBoxZeroTraceVecCore a b u Du ↔
      ContinuousOn u (boxIcc a b) ∧
      (∀ x ∈ boxInterior a b, HasFDerivAt u (matrixToCLM d (Du x)) x) ∧
      (∀ x ∈ boxFaces a b, u x = 0) ∧
      MemLp u 2 (boxMeasure a b) ∧
      MemLp Du 2 (boxMeasure a b) := Iff.rfl

/-- Any velocity field in `IsBoxZeroTraceVecCore` belongs to $L^2(Q; \mathbb{R}^d)$. -/
theorem IsBoxZeroTraceVecCore.memLp_vel {d : ℕ} {a b : Fin d → ℝ}
    {u : EuclVec d → EuclVec d} {Du : EuclVec d → EuclMat d}
    (h : IsBoxZeroTraceVecCore a b u Du) : MemLp u 2 (boxMeasure a b) :=
  (isBoxZeroTraceVecCore_iff.mp h).2.2.2.1

/-- Any gradient field in `IsBoxZeroTraceVecCore` belongs to $L^2(Q; \mathbb{R}^{d \times d})$. -/
theorem IsBoxZeroTraceVecCore.memLp_grad {d : ℕ} {a b : Fin d → ℝ}
    {u : EuclVec d → EuclVec d} {Du : EuclVec d → EuclMat d}
    (h : IsBoxZeroTraceVecCore a b u Du) : MemLp Du 2 (boxMeasure a b) :=
  (isBoxZeroTraceVecCore_iff.mp h).2.2.2.2

/-- Every solenoidal $C_c^1$ core pair `(u, Du)` belongs to the zero-trace vector core
`IsBoxZeroTraceVecCore a b u Du`. -/
theorem IsBoxSolenoidalCore.isBoxZeroTraceVecCore {d : ℕ} {a b : Fin d → ℝ}
    {u : EuclVec d → EuclVec d} {Du : EuclVec d → EuclMat d}
    (h : IsBoxSolenoidalCore a b u Du) : IsBoxZeroTraceVecCore a b u Du := by
  obtain ⟨hc, _, _, hJ, hface, _, hvel, hgrad⟩ := isBoxSolenoidalCore_iff.mp h
  refine ⟨hc.continuous.continuousOn, fun x hx ↦ ?_, hface, hvel, hgrad⟩
  have hdiff := (hc.differentiable one_ne_zero x).hasFDerivAt
  rw [← hJ x hx, matrixToCLM_jacobianMatrix]
  exact hdiff

/-- Set of $L^2$ velocity-gradient graph pairs arising from `IsBoxZeroTraceVecCore`. -/
def boxFullGraphCoreSet {d : ℕ} (a b : Fin d → ℝ) : Set (BoxL2Graph a b) :=
  {p | ∃ (u : EuclVec d → EuclVec d) (Du : EuclVec d → EuclMat d)
    (h : IsBoxZeroTraceVecCore a b u Du),
    WithLp.toLp 2 (h.memLp_vel.toLp u, h.memLp_grad.toLp Du) = p}

/-- Definitional unfolding of `boxFullGraphCoreSet`. -/
theorem boxFullGraphCoreSet_def {d : ℕ} (a b : Fin d → ℝ) :
    boxFullGraphCoreSet a b =
      {p | ∃ (u : EuclVec d → EuclVec d) (Du : EuclVec d → EuclMat d)
        (h : IsBoxZeroTraceVecCore a b u Du),
        WithLp.toLp 2 (h.memLp_vel.toLp u, h.memLp_grad.toLp Du) = p} := rfl

/-- Closed full zero-trace vector energy graph space $\widetilde{V}_Q \subset
L^2(Q; \mathbb{R}^d) \times L^2(Q; \mathbb{R}^{d \times d})$. -/
noncomputable def boxFullEnergySpace {d : ℕ} (a b : Fin d → ℝ) :
    Submodule ℝ (BoxL2Graph a b) :=
  (Submodule.span ℝ (boxFullGraphCoreSet a b)).topologicalClosure

/-- Definitional unfolding of `boxFullEnergySpace`. -/
theorem boxFullEnergySpace_def {d : ℕ} (a b : Fin d → ℝ) :
    boxFullEnergySpace a b =
      (Submodule.span ℝ (boxFullGraphCoreSet a b)).topologicalClosure := rfl

/-- `boxFullEnergySpace a b` is a complete real Hilbert space. -/
instance instCompleteSpaceBoxFullEnergySpace {d : ℕ} (a b : Fin d → ℝ) :
    CompleteSpace (boxFullEnergySpace a b) := by
  rw [boxFullEnergySpace_def]
  infer_instance

/-- First-coordinate projection $\widetilde{J}_Q : \widetilde{V}_Q \to L^2(Q; \mathbb{R}^d)$. -/
noncomputable def boxFullVelocityProj {d : ℕ} (a b : Fin d → ℝ) :
    boxFullEnergySpace a b →L[ℝ] BoxL2Vec a b :=
  (WithLp.fstL 2 ℝ (BoxL2Vec a b) (BoxL2Mat a b)).comp (boxFullEnergySpace a b).subtypeL

/-- Evaluation of `boxFullVelocityProj` agrees with the first graph coordinate. -/
@[simp, grind =]
theorem boxFullVelocityProj_apply {d : ℕ} (a b : Fin d → ℝ) (v : boxFullEnergySpace a b) :
    boxFullVelocityProj a b v = (v : BoxL2Graph a b).fst := rfl

/-- Second-coordinate projection $\widetilde{G}_Q : \widetilde{V}_Q \to
L^2(Q; \mathbb{R}^{d \times d})$. -/
noncomputable def boxFullGradProj {d : ℕ} (a b : Fin d → ℝ) :
    boxFullEnergySpace a b →L[ℝ] BoxL2Mat a b :=
  (WithLp.sndL 2 ℝ (BoxL2Vec a b) (BoxL2Mat a b)).comp (boxFullEnergySpace a b).subtypeL

/-- Evaluation of `boxFullGradProj` agrees with the second graph coordinate. -/
@[simp, grind =]
theorem boxFullGradProj_apply {d : ℕ} (a b : Fin d → ℝ) (v : boxFullEnergySpace a b) :
    boxFullGradProj a b v = (v : BoxL2Graph a b).snd := rfl

/-- The solenoidal energy space $V_Q$ is a submodule of the full zero-trace space
$\widetilde{V}_Q$. -/
theorem boxEnergySpace_le_boxFullEnergySpace {d : ℕ} (a b : Fin d → ℝ) :
    boxEnergySpace a b ≤ boxFullEnergySpace a b := by
  rw [boxEnergySpace_def, boxFullEnergySpace_def]
  refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_)
  rintro p ⟨u, Du, h, rfl⟩
  refine ⟨u, Du, h.isBoxZeroTraceVecCore, ?_⟩
  rfl

/-- Continuous linear inclusion $V_Q \hookrightarrow \widetilde{V}_Q$. -/
noncomputable def boxEnergyInclusion {d : ℕ} (a b : Fin d → ℝ) :
    boxEnergySpace a b →L[ℝ] boxFullEnergySpace a b :=
  (boxEnergySpace a b).subtypeL.codRestrict (boxFullEnergySpace a b) fun v ↦
    boxEnergySpace_le_boxFullEnergySpace a b v.2

/-- Coercing `boxEnergyInclusion a b v` back to `BoxL2Graph a b` equals `(v : BoxL2Graph a b)`. -/
@[simp, grind =]
theorem coe_boxEnergyInclusion_apply {d : ℕ} (a b : Fin d → ℝ) (v : boxEnergySpace a b) :
    (boxEnergyInclusion a b v : BoxL2Graph a b) = (v : BoxL2Graph a b) := rfl

/-- Composition identity `(boxVelocitySpace a b).subtypeL ∘ J_Q = \widetilde{J}_Q ∘ ι`. -/
theorem subtypeL_comp_boxVelocityProj {d : ℕ} (a b : Fin d → ℝ) :
    (boxVelocitySpace a b).subtypeL.comp (boxVelocityProj a b) =
      (boxFullVelocityProj a b).comp (boxEnergyInclusion a b) := by
  ext1 v
  rfl

/-- Proposition 5.6 (`prop:box-rellich-reduction`): if $\widetilde{J}_Q : \widetilde{V}_Q \to
L^2(Q; \mathbb{R}^d)$ is compact, then $J_Q : V_Q \to H_Q$ is compact. -/
theorem isCompactOperator_boxVelocityProj_of_full {d : ℕ} (a b : Fin d → ℝ)
    (hfull : IsCompactOperator (boxFullVelocityProj a b)) :
    IsCompactOperator (boxVelocityProj a b) := by
  have hcomp : IsCompactOperator
      (⇑((boxFullVelocityProj a b).comp (boxEnergyInclusion a b))) :=
    hfull.comp_clm (boxEnergyInclusion a b)
  have hsub : IsCompactOperator
      (⇑((boxVelocitySpace a b).subtypeL.comp (boxVelocityProj a b))) := by
    rwa [subtypeL_comp_boxVelocityProj]
  have hclosed : IsClosed ((boxVelocitySpace a b : Set (BoxL2Vec a b))) :=
    (Submodule.isClosed_topologicalClosure _ : IsClosed _)
  have hcod := hsub.codRestrict (fun v ↦ (boxVelocityProj a b v).2) hclosed
  exact hcod

end BoxRellichReduction

/-! ### 2. Proposition 5.7: Reduction to Scalar Zero-Trace Rellich Compactness -/

section BoxScalarRellichReduction

/-- Ambient Hilbert product $L^2(Q; \mathbb{R}) \times L^2(Q; \mathbb{R}^d)$ for scalar fields and
their gradients on `boxIcc a b`. -/
abbrev BoxL2ScalarGraph {d : ℕ} (a b : Fin d → ℝ) : Type :=
  WithLp 2 (Lp ℝ 2 (boxMeasure a b) × BoxL2Vec a b)

/-- Defining scalar zero-trace graph core predicate for pairs $(f, Df)$ on $Q$:
$f \in C(Q; \mathbb{R})$, $f$ is Fréchet differentiable on $Q^\circ$ with derivative
`innerSL ℝ (Df x)`, $f = 0$ on $\partial Q$, and $f, Df \in L^2(Q)$. -/
def IsBoxZeroTraceScalarCore {d : ℕ} (a b : Fin d → ℝ)
    (f : EuclVec d → ℝ) (Df : EuclVec d → EuclVec d) : Prop :=
  ContinuousOn f (boxIcc a b) ∧
  (∀ x ∈ boxInterior a b, HasFDerivAt f (innerSL ℝ (Df x)) x) ∧
  (∀ x ∈ boxFaces a b, f x = 0) ∧
  MemLp f 2 (boxMeasure a b) ∧
  MemLp Df 2 (boxMeasure a b)

/-- Definitional unfolding of `IsBoxZeroTraceScalarCore`. -/
theorem isBoxZeroTraceScalarCore_def {d : ℕ} (a b : Fin d → ℝ)
    (f : EuclVec d → ℝ) (Df : EuclVec d → EuclVec d) :
    IsBoxZeroTraceScalarCore a b f Df =
      (ContinuousOn f (boxIcc a b) ∧
        (∀ x ∈ boxInterior a b, HasFDerivAt f (innerSL ℝ (Df x)) x) ∧
        (∀ x ∈ boxFaces a b, f x = 0) ∧
        MemLp f 2 (boxMeasure a b) ∧
        MemLp Df 2 (boxMeasure a b)) := rfl

/-- Characterization of `IsBoxZeroTraceScalarCore`. -/
@[simp, grind =]
theorem isBoxZeroTraceScalarCore_iff {d : ℕ} {a b : Fin d → ℝ}
    {f : EuclVec d → ℝ} {Df : EuclVec d → EuclVec d} :
    IsBoxZeroTraceScalarCore a b f Df ↔
      ContinuousOn f (boxIcc a b) ∧
      (∀ x ∈ boxInterior a b, HasFDerivAt f (innerSL ℝ (Df x)) x) ∧
      (∀ x ∈ boxFaces a b, f x = 0) ∧
      MemLp f 2 (boxMeasure a b) ∧
      MemLp Df 2 (boxMeasure a b) := Iff.rfl

/-- Any scalar field in `IsBoxZeroTraceScalarCore` belongs to $L^2(Q; \mathbb{R})$. -/
theorem IsBoxZeroTraceScalarCore.memLp_val {d : ℕ} {a b : Fin d → ℝ}
    {f : EuclVec d → ℝ} {Df : EuclVec d → EuclVec d}
    (h : IsBoxZeroTraceScalarCore a b f Df) : MemLp f 2 (boxMeasure a b) :=
  (isBoxZeroTraceScalarCore_iff.mp h).2.2.2.1

/-- Any scalar gradient in `IsBoxZeroTraceScalarCore` belongs to $L^2(Q; \mathbb{R}^d)$. -/
theorem IsBoxZeroTraceScalarCore.memLp_grad {d : ℕ} {a b : Fin d → ℝ}
    {f : EuclVec d → ℝ} {Df : EuclVec d → EuclVec d}
    (h : IsBoxZeroTraceScalarCore a b f Df) : MemLp Df 2 (boxMeasure a b) :=
  (isBoxZeroTraceScalarCore_iff.mp h).2.2.2.2

/-- Set of scalar $L^2$ value-gradient pairs arising from `IsBoxZeroTraceScalarCore`. -/
def boxScalarGraphCoreSet {d : ℕ} (a b : Fin d → ℝ) : Set (BoxL2ScalarGraph a b) :=
  {p | ∃ (f : EuclVec d → ℝ) (Df : EuclVec d → EuclVec d)
    (h : IsBoxZeroTraceScalarCore a b f Df),
    WithLp.toLp 2 (h.memLp_val.toLp f, h.memLp_grad.toLp Df) = p}

/-- Definitional unfolding of `boxScalarGraphCoreSet`. -/
theorem boxScalarGraphCoreSet_def {d : ℕ} (a b : Fin d → ℝ) :
    boxScalarGraphCoreSet a b =
      {p | ∃ (f : EuclVec d → ℝ) (Df : EuclVec d → EuclVec d)
        (h : IsBoxZeroTraceScalarCore a b f Df),
        WithLp.toLp 2 (h.memLp_val.toLp f, h.memLp_grad.toLp Df) = p} := rfl

/-- Closed scalar zero-trace energy graph space $W_Q \subset L^2(Q; \mathbb{R}) \times
L^2(Q; \mathbb{R}^d)$. -/
noncomputable def boxScalarEnergySpace {d : ℕ} (a b : Fin d → ℝ) :
    Submodule ℝ (BoxL2ScalarGraph a b) :=
  (Submodule.span ℝ (boxScalarGraphCoreSet a b)).topologicalClosure

/-- Definitional unfolding of `boxScalarEnergySpace`. -/
theorem boxScalarEnergySpace_def {d : ℕ} (a b : Fin d → ℝ) :
    boxScalarEnergySpace a b =
      (Submodule.span ℝ (boxScalarGraphCoreSet a b)).topologicalClosure := rfl

/-- `boxScalarEnergySpace a b` is a complete real Hilbert space. -/
instance instCompleteSpaceBoxScalarEnergySpace {d : ℕ} (a b : Fin d → ℝ) :
    CompleteSpace (boxScalarEnergySpace a b) := by
  rw [boxScalarEnergySpace_def]
  infer_instance

/-- First-coordinate projection $S_Q : W_Q \to L^2(Q; \mathbb{R})$. -/
noncomputable def boxScalarProj {d : ℕ} (a b : Fin d → ℝ) :
    boxScalarEnergySpace a b →L[ℝ] Lp ℝ 2 (boxMeasure a b) :=
  (WithLp.fstL 2 ℝ (Lp ℝ 2 (boxMeasure a b)) (BoxL2Vec a b)).comp
    (boxScalarEnergySpace a b).subtypeL

/-- Evaluation of `boxScalarProj` agrees with the first graph coordinate. -/
@[simp, grind =]
theorem boxScalarProj_apply {d : ℕ} (a b : Fin d → ℝ) (w : boxScalarEnergySpace a b) :
    boxScalarProj a b w = (w : BoxL2ScalarGraph a b).fst := rfl

/-- Second-coordinate gradient projection $G_{W,Q} : W_Q \to L^2(Q; \mathbb{R}^d)$. -/
noncomputable def boxScalarGradProj {d : ℕ} (a b : Fin d → ℝ) :
    boxScalarEnergySpace a b →L[ℝ] BoxL2Vec a b :=
  (WithLp.sndL 2 ℝ (Lp ℝ 2 (boxMeasure a b)) (BoxL2Vec a b)).comp
    (boxScalarEnergySpace a b).subtypeL

/-- Evaluation of `boxScalarGradProj` agrees with the second graph coordinate. -/
@[simp, grind =]
theorem boxScalarGradProj_apply {d : ℕ} (a b : Fin d → ℝ) (w : boxScalarEnergySpace a b) :
    boxScalarGradProj a b w = (w : BoxL2ScalarGraph a b).snd := rfl

/-- Coordinatewise row extraction $\mathbb{R}^{d \times d} \to \mathbb{R}^d$ at row index $i$. -/
noncomputable def euclMatRowCLM {d : ℕ} (i : Fin d) : EuclMat d →L[ℝ] EuclVec d :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j : Fin d ↦ (EuclideanSpace.proj (i, j) : EuclMat d →L[ℝ] ℝ))

@[simp]
private theorem euclMatRowCLM_apply {d : ℕ} (i : Fin d) (M : EuclMat d) (j : Fin d) :
    euclMatRowCLM i M j = M (i, j) := rfl

/-- Ambient row extraction $L^2(Q; \mathbb{R}^d) \times L^2(Q; \mathbb{R}^{d \times d}) \to
L^2(Q; \mathbb{R}) \times L^2(Q; \mathbb{R}^d)$. -/
noncomputable def boxGraphRowAmbientCLM {d : ℕ} (a b : Fin d → ℝ) (i : Fin d) :
    BoxL2Graph a b →L[ℝ] BoxL2ScalarGraph a b :=
  let fstComp : BoxL2Vec a b →L[ℝ] Lp ℝ 2 (boxMeasure a b) :=
    (EuclideanSpace.proj i : EuclVec d →L[ℝ] ℝ).compLpL 2 (boxMeasure a b)
  let sndComp : BoxL2Mat a b →L[ℝ] BoxL2Vec a b :=
    (euclMatRowCLM i).compLpL 2 (boxMeasure a b)
  let eOut :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Lp ℝ 2 (boxMeasure a b)) (BoxL2Vec a b)).symm
  let eIn := WithLp.prodContinuousLinearEquiv 2 ℝ (BoxL2Vec a b) (BoxL2Mat a b)
  eOut.toContinuousLinearMap.comp ((fstComp.prodMap sndComp).comp eIn.toContinuousLinearMap)

private theorem isBoxZeroTraceScalarCore_coord {d : ℕ} {a b : Fin d → ℝ}
    {u : EuclVec d → EuclVec d} {Du : EuclVec d → EuclMat d}
    (h : IsBoxZeroTraceVecCore a b u Du) (i : Fin d) :
    IsBoxZeroTraceScalarCore a b (fun x ↦ u x i) (fun x ↦ euclMatRowCLM i (Du x)) := by
  obtain ⟨hu_cont, hu_diff, hu_face, hu_lp, hDu_lp⟩ := isBoxZeroTraceVecCore_iff.mp h
  let proj_i : EuclVec d →L[ℝ] ℝ := EuclideanSpace.proj i
  refine ⟨proj_i.continuous.comp_continuousOn hu_cont, fun x hx ↦ ?_,
    fun x hfx ↦ by simp [hu_face x hfx], proj_i.comp_memLp' hu_lp,
    (euclMatRowCLM i).comp_memLp' hDu_lp⟩
  have hcomp : HasFDerivAt (fun y ↦ u y i) (proj_i.comp (matrixToCLM d (Du x))) x :=
    proj_i.hasFDerivAt.comp x (hu_diff x hx)
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, proj_i, EuclideanSpace.coe_proj, innerSL_apply_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, euclMatRowCLM_apply, matrixToCLM_apply]
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Membership of row-extracted graph elements in the scalar energy space $W_Q$. -/
theorem boxGraphRowAmbientCLM_mem {d : ℕ} (a b : Fin d → ℝ) (i : Fin d)
    {p : BoxL2Graph a b} (hp : p ∈ boxFullEnergySpace a b) :
    boxGraphRowAmbientCLM a b i p ∈ boxScalarEnergySpace a b := by
  let proj_i : EuclVec d →L[ℝ] ℝ := EuclideanSpace.proj i
  have hspan : Submodule.map
      (boxGraphRowAmbientCLM a b i : BoxL2Graph a b →ₗ[ℝ] BoxL2ScalarGraph a b)
      (Submodule.span ℝ (boxFullGraphCoreSet a b)) ≤ boxScalarEnergySpace a b := by
    rw [Submodule.map_span_le]
    rintro _ ⟨u, Du, h, rfl⟩
    have hsc := isBoxZeroTraceScalarCore_coord h i
    have heq : boxGraphRowAmbientCLM a b i
        (WithLp.toLp 2 (h.memLp_vel.toLp u, h.memLp_grad.toLp Du)) =
        WithLp.toLp 2 (hsc.memLp_val.toLp (fun x ↦ u x i),
          hsc.memLp_grad.toLp (fun x ↦ euclMatRowCLM i (Du x))) := by
      let eOut :=
        WithLp.prodContinuousLinearEquiv 2 ℝ (Lp ℝ 2 (boxMeasure a b)) (BoxL2Vec a b)
      apply eOut.injective
      ext1
      · change proj_i.compLpL 2 (boxMeasure a b) (h.memLp_vel.toLp u) =
          hsc.memLp_val.toLp (fun y ↦ u y i)
        apply Lp.ext
        filter_upwards [proj_i.coeFn_compLpL (h.memLp_vel.toLp u),
          h.memLp_vel.coeFn_toLp, hsc.memLp_val.coeFn_toLp] with x h1 h2 h3
        rw [h1, h2, h3]
        rfl
      · change (euclMatRowCLM i).compLpL 2 (boxMeasure a b) (h.memLp_grad.toLp Du) =
          hsc.memLp_grad.toLp (fun y ↦ euclMatRowCLM i (Du y))
        apply Lp.ext
        filter_upwards [(euclMatRowCLM i).coeFn_compLpL (h.memLp_grad.toLp Du),
          h.memLp_grad.coeFn_toLp, hsc.memLp_grad.coeFn_toLp] with x h1 h2 h3
        rw [h1, h2, h3]
    change (boxGraphRowAmbientCLM a b i)
        (WithLp.toLp 2 (h.memLp_vel.toLp u, h.memLp_grad.toLp Du)) ∈ boxScalarEnergySpace a b
    rw [heq]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, _, hsc, rfl⟩)
  have hle : Submodule.span ℝ (boxFullGraphCoreSet a b) ≤
      (boxScalarEnergySpace a b).comap
        (boxGraphRowAmbientCLM a b i : BoxL2Graph a b →ₗ[ℝ] BoxL2ScalarGraph a b) :=
    Submodule.map_le_iff_le_comap.mp hspan
  have hclosed : IsClosed
      (((boxScalarEnergySpace a b).comap
        (boxGraphRowAmbientCLM a b i : BoxL2Graph a b →ₗ[ℝ] BoxL2ScalarGraph a b) :
        Submodule ℝ (BoxL2Graph a b)) : Set (BoxL2Graph a b)) :=
    (Submodule.isClosed_topologicalClosure _).preimage (boxGraphRowAmbientCLM a b i).continuous
  exact Submodule.topologicalClosure_minimal _ hle hclosed hp

/-- Component-and-row extraction $C_i : \widetilde{V}_Q \to W_Q$ taking the $i$-th velocity
component and the $i$-th row of the gradient. -/
noncomputable def boxScalarCoordExtract {d : ℕ} (a b : Fin d → ℝ) (i : Fin d) :
    boxFullEnergySpace a b →L[ℝ] boxScalarEnergySpace a b :=
  ((boxGraphRowAmbientCLM a b i).comp (boxFullEnergySpace a b).subtypeL).codRestrict
    (boxScalarEnergySpace a b) fun v ↦ boxGraphRowAmbientCLM_mem a b i v.2

private theorem boxScalarProj_boxScalarCoordExtract {d : ℕ} (a b : Fin d → ℝ) (i : Fin d)
    (v : boxFullEnergySpace a b) :
    boxScalarProj a b (boxScalarCoordExtract a b i v) =
      (EuclideanSpace.proj i : EuclVec d →L[ℝ] ℝ).compLpL 2 (boxMeasure a b)
        (boxFullVelocityProj a b v) :=
  rfl

/-- Scalar-to-vector coordinate insertion $\iota_i : L^2(Q; \mathbb{R}) \to L^2(Q; \mathbb{R}^d)$
placing a scalar function into coordinate $i$. -/
noncomputable def boxScalarInsert {d : ℕ} (a b : Fin d → ℝ) (i : Fin d) :
    Lp ℝ 2 (boxMeasure a b) →L[ℝ] BoxL2Vec a b :=
  (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ))).compLpL 2
    (boxMeasure a b)

/-- Coordinatewise decomposition $\widetilde{J}_Q = \sum_{i : \mathrm{Fin}\,d} \iota_i \circ S_Q
\circ C_i$. -/
theorem boxFullVelocityProj_eq_sum {d : ℕ} (a b : Fin d → ℝ) :
    boxFullVelocityProj a b =
      ∑ i : Fin d, (boxScalarInsert a b i).comp
        ((boxScalarProj a b).comp (boxScalarCoordExtract a b i)) := by
  ext1 v
  rw [sum_apply]
  apply Lp.ext
  have hae_coord : ∀ i : Fin d,
      ((boxScalarInsert a b i) ((boxScalarProj a b) (boxScalarCoordExtract a b i v))) =ᵐ[
        boxMeasure a b]
        fun x ↦ ((boxFullVelocityProj a b v) x i) • (EuclideanSpace.single i (1 : ℝ) : EuclVec d) :=
    fun i ↦ by
      let proj_i : EuclVec d →L[ℝ] ℝ := EuclideanSpace.proj i
      rw [boxScalarProj_boxScalarCoordExtract]
      filter_upwards
        [(ContinuousLinearMap.toSpanSingleton ℝ
          (EuclideanSpace.single i (1 : ℝ))).coeFn_compLpL
          (proj_i.compLpL 2 (boxMeasure a b) (boxFullVelocityProj a b v)),
        proj_i.coeFn_compLpL (boxFullVelocityProj a b v)] with x h1 h2
      change ((ContinuousLinearMap.toSpanSingleton ℝ
          (EuclideanSpace.single i (1 : ℝ))).compLpL 2 (boxMeasure a b)
          (proj_i.compLpL 2 (boxMeasure a b) (boxFullVelocityProj a b v))) x = _
      rw [h1, h2, ContinuousLinearMap.toSpanSingleton_apply]
      rfl
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i ↦
      (boxScalarInsert a b i) ((boxScalarProj a b) (boxScalarCoordExtract a b i v))),
    ae_all_iff.mpr hae_coord] with x hsum hcoords
  change (boxFullVelocityProj a b v) x =
    (∑ i : Fin d, (boxScalarInsert a b i) ((boxScalarProj a b) (boxScalarCoordExtract a b i v))) x
  rw [hsum]
  simp_rw [hcoords]
  ext j
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Proposition 5.7 (`prop:box-scalar-rellich-reduction`): if $S_Q : W_Q \to L^2(Q)$ is compact,
then both $\widetilde{J}_Q : \widetilde{V}_Q \to L^2(Q; \mathbb{R}^d)$ and $J_Q : V_Q \to H_Q$ are
compact. -/
theorem isCompactOperator_full_and_solenoidal_of_scalar {d : ℕ} (a b : Fin d → ℝ)
    (hscalar : IsCompactOperator (boxScalarProj a b)) :
    IsCompactOperator (boxFullVelocityProj a b) ∧ IsCompactOperator (boxVelocityProj a b) := by
  have hfull : IsCompactOperator (boxFullVelocityProj a b) := by
    rw [boxFullVelocityProj_eq_sum]
    let g_sum : Finset (Fin d) → (boxFullEnergySpace a b → BoxL2Vec a b) := fun s v ↦
      ∑ i ∈ s, boxScalarInsert a b i (boxScalarProj a b (boxScalarCoordExtract a b i v))
    have hsum : ∀ s : Finset (Fin d), IsCompactOperator (g_sum s) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have hz : g_sum ∅ = 0 := by ext1 v; simp [g_sum]
        rw [hz]
        exact isCompactOperator_zero
      | @insert i s hi ih =>
        have hstep : g_sum (insert i s) =
            (fun v ↦ boxScalarInsert a b i (boxScalarProj a b (boxScalarCoordExtract a b i v))) +
              g_sum s := by
          ext1 v; simp [g_sum, Finset.sum_insert hi]
        rw [hstep]
        have hterm : IsCompactOperator (fun v : boxFullEnergySpace a b ↦
            boxScalarInsert a b i (boxScalarProj a b (boxScalarCoordExtract a b i v))) :=
          ((hscalar.comp_clm (boxScalarCoordExtract a b i)).clm_comp (boxScalarInsert a b i))
        exact hterm.add ih
    have hfun : (⇑(∑ i : Fin d, (boxScalarInsert a b i).comp
        ((boxScalarProj a b).comp (boxScalarCoordExtract a b i)))) = g_sum Finset.univ := by
      ext1 v; rw [sum_apply]; rfl
    rw [hfun]
    exact hsum Finset.univ
  exact ⟨hfull, isCompactOperator_boxVelocityProj_of_full a b hfull⟩

end BoxScalarRellichReduction

/-! ### 3. Proposition 5.8: Scalar Rellich Compactness on Rectangles via Fourier Modes -/

section BoxScalarRellich

private theorem boxMeasure_eq_zero_of_not_forall_lt {d : ℕ} {a b : Fin d → ℝ}
    (hnot : ¬ ∀ j, a j < b j) : boxMeasure a b = 0 := by
  rw [boxMeasure_def, Measure.restrict_eq_zero]
  by_cases hle : a ≤ b
  · push Not at hnot
    obtain ⟨j, hj⟩ := hnot
    have hEq : a j = b j := le_antisymm (hle j) hj
    have hsub : boxIcc a b ⊆ {x : EuclVec d | x j = a j} := by
      intro x hx
      exact le_antisymm (le_trans (hx j).2 hEq.symm.le) (hx j).1
    have hpi : volume {x : EuclVec d | x j = a j} = 0 := by
      let eL := EuclideanSpace.equiv (Fin d) ℝ
      have he : MeasurePreserving eL volume volume := PiLp.volume_preserving_ofLp (Fin d)
      have hpre : {x : EuclVec d | x j = a j} = eL ⁻¹' {y : Fin d → ℝ | y j = a j} := by
        ext x; simp [eL]
      rw [hpre]
      have hmeas : MeasurableSet ({y : Fin d → ℝ | y j = a j}) :=
        isClosed_eq (continuous_apply j) continuous_const |>.measurableSet
      rw [he.measure_preimage hmeas.nullMeasurableSet]
      exact Measure.pi_hyperplane (fun _ : Fin d ↦ (volume : Measure ℝ)) j (a j)
    exact measure_mono_null hsub hpi
  · rw [boxIcc_eq_empty_of_not_le hle, measure_empty]

/-- Degenerate-rectangle scalar Rellich compactness: if $\neg \forall j, a_j < b_j$, then
`boxMeasure a b = 0` and $S_Q = 0$ is compact. -/
theorem isCompactOperator_boxScalarProj_of_not_forall_lt {d : ℕ}
    {a b : Fin d → ℝ} (hnot : ¬ ∀ j, a j < b j) :
    IsCompactOperator (boxScalarProj a b) := by
  have hμ0 : boxMeasure a b = 0 := boxMeasure_eq_zero_of_not_forall_lt hnot
  have hzero : (boxScalarProj a b : boxScalarEnergySpace a b → Lp ℝ 2 (boxMeasure a b)) = 0 := by
    ext1 w
    rw [Pi.zero_apply, ← norm_eq_zero, Lp.norm_def]
    simp [hμ0]
  rw [hzero]
  exact isCompactOperator_zero

private noncomputable def cubeZero (d : ℕ) : Fin d → ℝ := 0

private noncomputable def cubeOne (d : ℕ) : Fin d → ℝ := fun _ ↦ 1

private noncomputable def unitTorusToBoxIoc (d : ℕ) :
    UnitAddTorus (Fin d) ≃ᵐ {x : EuclVec d // ∀ j, x j ∈ Set.Ioc (0 : ℝ) 1} :=
  let e1 := UnitAddTorus.measurableEquivPiIoc (fun _ : Fin d ↦ (0 : ℝ))
  let e2 : {x : Fin d → ℝ // ∀ i, x i ∈ Set.Ioc (0 : ℝ) (0 + 1)} ≃ᵐ
      {x : EuclVec d // ∀ j, x j ∈ Set.Ioc (0 : ℝ) 1} :=
    { toFun := fun x ↦ ⟨(EuclideanSpace.equiv (Fin d) ℝ).symm x.1, fun j ↦ by
        simpa [zero_add] using x.2 j⟩
      invFun := fun y ↦ ⟨EuclideanSpace.equiv (Fin d) ℝ y.1, fun j ↦ by
        simpa [zero_add] using y.2 j⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by ext j; rfl)
      right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext (by ext j; rfl)
      measurable_toFun :=
        ((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.comp
          measurable_subtype_coe).subtype_mk
      measurable_invFun :=
        ((EuclideanSpace.equiv (Fin d) ℝ).continuous.measurable.comp
          measurable_subtype_coe).subtype_mk }
  e1.trans e2

private theorem measurePreserving_unitTorusToBoxIoc (d : ℕ) :
    MeasurePreserving (unitTorusToBoxIoc d) (volume : Measure (UnitAddTorus (Fin d)))
      (Measure.comap Subtype.val volume) := by
  have he1 : MeasurePreserving (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin d ↦ (0 : ℝ)))
      (volume : Measure (UnitAddTorus (Fin d))) (Measure.comap Subtype.val volume) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    exact UnitAddTorus.measurePreserving_equivPiIoc (fun _ : Fin d ↦ (0 : ℝ))
  let eL := EuclideanSpace.equiv (Fin d) ℝ
  have hpi : MeasurePreserving eL.symm volume volume := PiLp.volume_preserving_toLp (Fin d)
  let s1 : Set (Fin d → ℝ) := {x | ∀ i, x i ∈ Set.Ioc (0 : ℝ) (0 + 1)}
  let s2 : Set (EuclVec d) := {x | ∀ j, x j ∈ Set.Ioc (0 : ℝ) 1}
  have hs1 : MeasurableSet s1 :=
    MeasurableSet.univ_pi' fun _ ↦ measurableSet_Ioc
  have hs2 : MeasurableSet s2 := by
    have hpre : s2 = eL ⁻¹' Set.univ.pi (fun _ ↦ Set.Ioc (0 : ℝ) 1) := by
      ext x; simp [s2, eL]
    rw [hpre]
    exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc).preimage eL.continuous.measurable
  have hsub1 : MeasurePreserving (Subtype.val : s1 → Fin d → ℝ)
      (Measure.comap Subtype.val volume) (volume.restrict s1) :=
    measurePreserving_subtype_coe hs1
  have hsub2 : MeasurePreserving (Subtype.val : s2 → EuclVec d)
      (Measure.comap Subtype.val volume) (volume.restrict s2) :=
    measurePreserving_subtype_coe hs2
  have him : eL.symm '' s1 = s2 := by
    ext x
    simp only [Set.mem_image, s1, s2, zero_add]
    constructor
    · rintro ⟨y, hy, rfl⟩ j; exact hy j
    · intro hx; exact ⟨eL x, hx, eL.symm_apply_apply x⟩
  have hres : MeasurePreserving eL.symm (volume.restrict s1) (volume.restrict s2) := by
    rw [← him]
    exact hpi.restrict_image_emb eL.symm.toHomeomorph.measurableEmbedding s1
  let m2 : s1 ≃ᵐ s2 :=
    { toFun := fun x ↦ ⟨eL.symm x.1, fun j ↦ by
        have hxj := x.2 j
        rw [zero_add] at hxj
        exact hxj⟩
      invFun := fun y ↦ ⟨eL y.1, fun j ↦ by
        have hyj := y.2 j
        rw [zero_add]
        exact hyj⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (eL.apply_symm_apply x)
      right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext (eL.symm_apply_apply y)
      measurable_toFun :=
        (eL.symm.continuous.measurable.comp measurable_subtype_coe).subtype_mk
      measurable_invFun :=
        (eL.continuous.measurable.comp measurable_subtype_coe).subtype_mk }
  have hm2 : MeasurePreserving m2 (Measure.comap Subtype.val volume)
      (Measure.comap Subtype.val volume) := by
    refine ⟨m2.measurable, ?_⟩
    have hcomp := hres.comp hsub1
    have h_eq : (Subtype.val : s2 → EuclVec d) ∘ m2 = eL.symm ∘ (Subtype.val : s1 → Fin d → ℝ) :=
      rfl
    have hmap : Measure.map (Subtype.val : s2 → EuclVec d) (Measure.map m2
        (Measure.comap Subtype.val volume)) =
        Measure.map (Subtype.val : s2 → EuclVec d) (Measure.comap Subtype.val volume) := by
      rw [Measure.map_map measurable_subtype_coe m2.measurable, h_eq, hcomp.map_eq, hsub2.map_eq]
    exact (MeasurableEmbedding.subtype_coe hs2).map_injective hmap
  exact he1.trans hm2

private noncomputable def boxUnitIocSubToEucl (d : ℕ) :
    {x : EuclVec d // ∀ j, x j ∈ Set.Ioc (0 : ℝ) 1} → EuclVec d :=
  Subtype.val

private theorem measurePreserving_boxUnitIocSubToEucl (d : ℕ) :
    MeasurePreserving (boxUnitIocSubToEucl d)
      (Measure.comap Subtype.val (volume : Measure (EuclVec d)))
      (boxMeasure (cubeZero d) (cubeOne d)) := by
  let sIoc : Set (EuclVec d) := {x | ∀ j, x j ∈ Set.Ioc (0 : ℝ) 1}
  have hsIoc : MeasurableSet sIoc := by
    let eL := EuclideanSpace.equiv (Fin d) ℝ
    have hpre : sIoc = eL ⁻¹' Set.univ.pi (fun _ ↦ Set.Ioc (0 : ℝ) 1) := by
      ext x; simp [sIoc, eL]
    rw [hpre]
    exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc).preimage eL.continuous.measurable
  have hae : sIoc =ᵐ[volume] boxIcc (cubeZero d) (cubeOne d) := by
    let eL := EuclideanSpace.equiv (Fin d) ℝ
    have hpre1 : sIoc = eL ⁻¹' Set.univ.pi (fun _ ↦ Set.Ioc (0 : ℝ) 1) := by
      ext x; simp [sIoc, eL]
    have hpre2 : boxIcc (cubeZero d) (cubeOne d) =
        eL ⁻¹' Set.univ.pi (fun _ ↦ Set.Icc (0 : ℝ) 1) := by
      ext x
      simp only [boxIcc_def, mem_ofPred_eq, cubeZero, Pi.zero_apply, cubeOne, mem_Icc,
        mem_preimage, mem_univ_pi, eL, EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv]
    have hpi : (Set.univ.pi fun _ : Fin d ↦ Set.Ioc (0 : ℝ) 1) =ᵐ[Measure.pi fun _ ↦ volume]
        (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) :=
      Measure.pi_Ioc_ae_eq_pi_Icc
    have hpi' : (Set.univ.pi fun _ : Fin d ↦ Set.Ioc (0 : ℝ) 1) =ᵐ[volume]
        (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
      rwa [volume_pi]
    rw [hpre1, hpre2]
    have he : MeasurePreserving eL volume volume := PiLp.volume_preserving_ofLp (Fin d)
    exact (measure_symmDiff_eq_zero_iff).mp <| by
      rw [← Set.preimage_symmDiff, he.measure_preimage]
      · exact (measure_symmDiff_eq_zero_iff).mpr hpi'
      · exact ((MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc).symmDiff
          (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)).nullMeasurableSet
  rw [boxMeasure_def, ← Measure.restrict_congr_set hae]
  exact measurePreserving_subtype_coe hsIoc

private noncomputable def unitTorusToCubeMap (d : ℕ) : UnitAddTorus (Fin d) → EuclVec d :=
  (boxUnitIocSubToEucl d) ∘ (unitTorusToBoxIoc d)

private theorem measurePreserving_unitTorusToCubeMap (d : ℕ) :
    MeasurePreserving (unitTorusToCubeMap d) (volume : Measure (UnitAddTorus (Fin d)))
      (boxMeasure (cubeZero d) (cubeOne d)) :=
  (measurePreserving_boxUnitIocSubToEucl d).comp (measurePreserving_unitTorusToBoxIoc d)

private noncomputable def boxCubeRealToTorusComplex (d : ℕ) :
    Lp ℝ 2 (boxMeasure (cubeZero d) (cubeOne d)) →ₗᵢ[ℝ]
      Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
  let I₁ : Lp ℝ 2 (boxMeasure (cubeZero d) (cubeOne d)) →ₗᵢ[ℝ]
      Lp ℂ 2 (boxMeasure (cubeZero d) (cubeOne d)) :=
    { toLinearMap := Complex.ofRealCLM.compLpₗ 2 (boxMeasure (cubeZero d) (cubeOne d))
      norm_map' := fun f ↦ by
        rw [Lp.norm_def, Lp.norm_def]
        congr 1
        refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
        filter_upwards [Complex.ofRealCLM.coeFn_compLp f] with x hx
        change ‖(Complex.ofRealCLM.compLp f) x‖ = ‖f x‖
        rw [hx, Complex.ofRealCLM_apply, Complex.norm_real] }
  let I₂ : Lp ℂ 2 (boxMeasure (cubeZero d) (cubeOne d)) →ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
    Lp.compMeasurePreservingₗᵢ ℂ (unitTorusToCubeMap d) (measurePreserving_unitTorusToCubeMap d)
  { toLinearMap := (I₂.toLinearMap.restrictScalars ℝ).comp I₁.toLinearMap
    norm_map' := fun f ↦ by
      change ‖I₂ (I₁ f)‖ = ‖f‖
      rw [I₂.norm_map, I₁.norm_map] }

private theorem coeFn_boxCubeRealToTorusComplex (d : ℕ)
    (f : Lp ℝ 2 (boxMeasure (cubeZero d) (cubeOne d))) :
    (boxCubeRealToTorusComplex d f : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume]
      fun z ↦ (f (unitTorusToCubeMap d z) : ℂ) := by
  have h1 := Lp.coeFn_compMeasurePreserving
    (Complex.ofRealCLM.compLp f) (measurePreserving_unitTorusToCubeMap d)
  have h2 := (measurePreserving_unitTorusToCubeMap d).quasiMeasurePreserving.ae
    (Complex.ofRealCLM.coeFn_compLp f)
  filter_upwards [h1, h2] with z hz1 hz2
  have h_eq : boxCubeRealToTorusComplex d f =
      Lp.compMeasurePreserving (unitTorusToCubeMap d)
        (measurePreserving_unitTorusToCubeMap d) (Complex.ofRealCLM.compLp f) := rfl
  rw [h_eq, hz1]
  exact hz2

private theorem mFourierCoeff_boxCubeRealToTorusComplex_eq_integral (d : ℕ)
    (f : Lp ℝ 2 (boxMeasure (cubeZero d) (cubeOne d))) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (boxCubeRealToTorusComplex d f) k =
      ∫ x in boxIcc (cubeZero d) (cubeOne d),
        UnitAddTorus.mFourier (-k) (fun j ↦ (x j : UnitAddCircle)) * (f x : ℂ) := by
  let μ_Q := boxMeasure (cubeZero d) (cubeOne d)
  let Φ := unitTorusToCubeMap d
  have hmp : MeasurePreserving Φ volume μ_Q := measurePreserving_unitTorusToCubeMap d
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have h_ae1 : (fun z : UnitAddTorus (Fin d) ↦
      UnitAddTorus.mFourier (-k) z • (boxCubeRealToTorusComplex d f) z) =ᵐ[volume]
      fun z ↦ UnitAddTorus.mFourier (-k) z * (f (Φ z) : ℂ) := by
    filter_upwards [coeFn_boxCubeRealToTorusComplex d f] with z hz
    rw [hz, smul_eq_mul]
  have h_ae2 : (fun z : UnitAddTorus (Fin d) ↦
      UnitAddTorus.mFourier (-k) z * (f (Φ z) : ℂ)) =ᵐ[volume]
      fun z ↦ UnitAddTorus.mFourier (-k) (fun j ↦ ((Φ z j : ℝ) : UnitAddCircle)) *
        (f (Φ z) : ℂ) := by
    refine Filter.Eventually.of_forall fun z ↦ ?_
    have harg : (fun j ↦ ((Φ z j : ℝ) : UnitAddCircle)) = z := by
      funext j
      dsimp only [Φ, unitTorusToCubeMap, Function.comp_apply, boxUnitIocSubToEucl,
        unitTorusToBoxIoc, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_mk]
      simp only [EuclideanSpace.equiv, PiLp.continuousLinearEquiv_symm_apply]
      change ((AddCircle.equivIoc 1 0 (z j)).1 : UnitAddCircle) = z j
      simp
    have hz_eq : (UnitAddTorus.mFourier (-k)) z =
        (UnitAddTorus.mFourier (-k)) (fun j ↦ ((Φ z j : ℝ) : UnitAddCircle)) :=
      congrArg (UnitAddTorus.mFourier (-k)) harg.symm
    exact congrArg (· * (f (Φ z) : ℂ)) hz_eq
  have hint_Q : AEStronglyMeasurable
      (fun x : EuclVec d ↦
        UnitAddTorus.mFourier (-k) (fun j ↦ (x j : UnitAddCircle)) * (f x : ℂ)) μ_Q := by
    have hcont : Continuous (fun x : EuclVec d ↦
        UnitAddTorus.mFourier (-k) (fun j ↦ (x j : UnitAddCircle))) :=
      (UnitAddTorus.mFourier (-k)).continuous.comp
        (continuous_pi fun j ↦ (AddCircle.continuous_mk' 1).comp
          (EuclideanSpace.proj j : EuclVec d →L[ℝ] ℝ).continuous)
    exact hcont.aestronglyMeasurable.mul
      (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))
  rw [integral_congr_ae (h_ae1.trans h_ae2)]
  change ∫ z, (fun x : EuclVec d ↦
      UnitAddTorus.mFourier (-k) (fun j ↦ (x j : UnitAddCircle)) * (f x : ℂ)) (Φ z) ∂volume =
    ∫ x, UnitAddTorus.mFourier (-k) (fun j ↦ (x j : UnitAddCircle)) * (f x : ℂ) ∂μ_Q
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hint_Q)]

private theorem fourier_deriv_identity_cube_core (d : ℕ) [NeZero d]
    {f : EuclVec d → ℝ} {Df : EuclVec d → EuclVec d}
    (h : IsBoxZeroTraceScalarCore (cubeZero d) (cubeOne d) f Df)
    (k : Fin d → ℤ) (j : Fin d) :
    ∫ x in boxIcc (cubeZero d) (cubeOne d),
        UnitAddTorus.mFourier (-k) (fun l ↦ (x l : UnitAddCircle)) * (Df x j : ℂ) =
      (2 * π * Complex.I * (k j : ℂ)) *
        ∫ x in boxIcc (cubeZero d) (cubeOne d),
          UnitAddTorus.mFourier (-k) (fun l ↦ (x l : UnitAddCircle)) * (f x : ℂ) := by
  obtain ⟨hf_cont, hf_diff, hf_face, _, hDf_lp⟩ := isBoxZeroTraceScalarCore_iff.mp h
  let φ : EuclVec d → ℂ := fun x ↦
    UnitAddTorus.mFourier (-k) (fun l ↦ (x l : UnitAddCircle))
  let L_k : EuclVec d →L[ℝ] ℂ :=
    ∑ l : Fin d, ((-2 * π * Complex.I * (k l : ℂ)) •
      (Complex.ofRealCLM.comp (EuclideanSpace.proj l : EuclVec d →L[ℝ] ℝ)))
  have hφ_exp : ∀ x : EuclVec d, φ x = Complex.exp (L_k x) := by
    intro x
    simp only [φ, TauCeti.UnitAddTorus.mFourier_coe_apply]
    congr 1
    simp only [L_k, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
      EuclideanSpace.coe_proj, Complex.ofRealCLM_apply, smul_eq_mul, Pi.neg_apply,
      Int.cast_neg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  have hφ_diff : ∀ x : EuclVec d, HasFDerivAt φ (φ x • L_k) x := fun x ↦ by
    have h' := (L_k.hasFDerivAt (x := x)).cexp
    simpa only [← hφ_exp] using h'
  let ej : EuclVec d := EuclideanSpace.single j 1
  have hLk_ej : L_k ej = -2 * π * Complex.I * (k j : ℂ) := by
    simp only [L_k, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
      EuclideanSpace.coe_proj, Complex.ofRealCLM_apply, smul_eq_mul, ej, PiLp.single_apply,
      apply_ite, Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  let U : EuclVec d → EuclVec d := fun _ ↦ ej
  let DU : EuclVec d → EuclVec d →L[ℝ] EuclVec d := fun _ ↦ 0
  have hU_diff : ∀ x ∈ boxInterior (cubeZero d) (cubeOne d), HasFDerivAt U (DU x) x :=
    fun x _ ↦ hasFDerivAt_const ej x
  have hDU_div : ∀ x ∈ boxIcc (cubeZero d) (cubeOne d), divergenceAt (DU x) = 0 := by
    intro x _; simp [DU, divergenceAt_def]
  have hφ_cont : Continuous φ := by
    rw [show φ = fun x ↦ Complex.exp (L_k x) from funext hφ_exp]
    exact Complex.continuous_exp.comp L_k.continuous
  have hDfj_int : IntegrableOn (fun x ↦ Df x j) (boxIcc (cubeZero d) (cubeOne d)) := by
    have hmem : MemLp (fun x ↦ Df x j) 2 (boxMeasure (cubeZero d) (cubeOne d)) :=
      (EuclideanSpace.proj j : EuclVec d →L[ℝ] ℝ).comp_memLp' hDf_lp
    exact hmem.integrable one_le_two
  have hpart : ∀ (Λ : ℂ →L[ℝ] ℝ),
      ∫ x in boxIcc (cubeZero d) (cubeOne d), Λ (φ x) * Df x j =
        - ∫ x in boxIcc (cubeZero d) (cubeOne d), Λ (φ x • L_k ej) * f x := by
    intro Λ
    let g : EuclVec d → ℝ := fun x ↦ Λ (φ x) * f x
    let Dg : EuclVec d → EuclVec d →L[ℝ] ℝ := fun x ↦
      (Λ.comp (φ x • L_k)).smulRight (f x) + Λ (φ x) • innerSL ℝ (Df x)
    have hg_cont : ContinuousOn g (boxIcc (cubeZero d) (cubeOne d)) :=
      (Λ.continuous.comp hφ_cont).continuousOn.mul hf_cont
    have hg_diff : ∀ x ∈ boxInterior (cubeZero d) (cubeOne d), HasFDerivAt g (Dg x) x := by
      intro x hx
      have h1 : HasFDerivAt (fun y ↦ Λ (φ y)) (Λ.comp (φ x • L_k)) x :=
        Λ.hasFDerivAt.comp x (hφ_diff x)
      have h2 : HasFDerivAt f (innerSL ℝ (Df x)) x := hf_diff x hx
      refine (h1.mul h2).congr_fderiv ?_
      ext v
      simp only [Dg, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.comp_apply, smul_eq_mul]
      ring
    have hg_face : ∀ x ∈ boxFaces (cubeZero d) (cubeOne d), g x = 0 := fun x hx ↦ by
      simp [g, hf_face x hx]
    have hDg_split : ∀ x : EuclVec d,
        Dg x (U x) = Λ (φ x • L_k ej) * f x + Λ (φ x) * Df x j := fun x ↦ by
      simp only [Dg, U, add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ej, PiLp.single_apply,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hint1 : IntegrableOn (fun x ↦ Λ (φ x • L_k ej) * f x)
        (boxIcc (cubeZero d) (cubeOne d)) :=
      ((Λ.continuous.comp (hφ_cont.smul continuous_const)).continuousOn.mul
        hf_cont).integrableOn_compact (isCompact_boxIcc (cubeZero d) (cubeOne d))
    have hint2 : IntegrableOn (fun x ↦ Λ (φ x) * Df x j)
        (boxIcc (cubeZero d) (cubeOne d)) := by
      have hb : ContinuousOn (fun x ↦ Λ (φ x)) (boxIcc (cubeZero d) (cubeOne d)) :=
        (Λ.continuous.comp hφ_cont).continuousOn
      obtain ⟨C, hC⟩ := (isCompact_boxIcc (cubeZero d) (cubeOne d)).exists_bound_of_continuousOn hb
      exact hDfj_int.bdd_mul (hb.aestronglyMeasurable (measurableSet_boxIcc _ _))
        ((ae_restrict_mem (measurableSet_boxIcc _ _)).mono hC)
    have hint_dg : IntegrableOn (fun x ↦ Dg x (U x)) (boxIcc (cubeZero d) (cubeOne d)) :=
      (hint1.add hint2).congr_fun (fun x _ ↦ (hDg_split x).symm) (measurableSet_boxIcc _ _)
    have hint_div : IntegrableOn (fun x ↦ g x * divergenceAt (DU x))
        (boxIcc (cubeZero d) (cubeOne d)) := by
      have : (fun x ↦ g x * divergenceAt (DU x)) = 0 := by ext x; simp [DU, divergenceAt_def]
      rw [this]
      exact integrableOn_zero
    have hibp := integral_fderiv_apply_eq_neg_integral_mul_divergence (cubeZero d) (cubeOne d)
      U g DU Dg continuousOn_const hg_cont hU_diff hg_diff hg_face hint_dg hint_div
    have hdiv0 : (∫ x in boxIcc (cubeZero d) (cubeOne d), g x * divergenceAt (DU x)) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hDU_div x hx, mul_zero]
    rw [hdiv0, neg_zero] at hibp
    have hsum : (∫ x in boxIcc (cubeZero d) (cubeOne d), Λ (φ x • L_k ej) * f x) +
        (∫ x in boxIcc (cubeZero d) (cubeOne d), Λ (φ x) * Df x j) = 0 := by
      rw [← integral_add hint1 hint2]
      exact (setIntegral_congr_fun (measurableSet_boxIcc _ _) fun x _ ↦
        (hDg_split x).symm).trans hibp
    linarith
  have hre := hpart Complex.reCLM
  have him := hpart Complex.imCLM
  have hLHS_int : IntegrableOn (fun x ↦ φ x * (Df x j : ℂ))
      (boxIcc (cubeZero d) (cubeOne d)) := by
    have hb : ContinuousOn φ (boxIcc (cubeZero d) (cubeOne d)) := hφ_cont.continuousOn
    obtain ⟨C, hC⟩ := (isCompact_boxIcc (cubeZero d) (cubeOne d)).exists_bound_of_continuousOn hb
    exact (Complex.ofRealCLM.integrable_comp hDfj_int).bdd_mul
      (hb.aestronglyMeasurable (measurableSet_boxIcc _ _))
      ((ae_restrict_mem (measurableSet_boxIcc _ _)).mono hC)
  have hRHS_int : IntegrableOn (fun x ↦ φ x * (f x : ℂ)) (boxIcc (cubeZero d) (cubeOne d)) :=
    (hφ_cont.continuousOn.mul (Complex.ofRealCLM.continuous.continuousOn.comp hf_cont
      (mapsTo_image _ _))).integrableOn_compact (isCompact_boxIcc _ _)
  have hLHS_split : ∫ x in boxIcc (cubeZero d) (cubeOne d), φ x * (Df x j : ℂ) =
      ((∫ x in boxIcc (cubeZero d) (cubeOne d), (φ x).re * Df x j : ℝ) : ℂ) +
        ((∫ x in boxIcc (cubeZero d) (cubeOne d), (φ x).im * Df x j : ℝ) : ℂ) * Complex.I := by
    rw [← integral_re_add_im hLHS_int]
    change ↑(∫ (x : EuclVec d) in boxIcc (cubeZero d) (cubeOne d), (φ x * ↑(Df x j)).re) +
        ↑(∫ (x : EuclVec d) in boxIcc (cubeZero d) (cubeOne d), (φ x * ↑(Df x j)).im) *
          Complex.I =
      ↑(∫ (x : EuclVec d) in boxIcc (cubeZero d) (cubeOne d), (φ x).re * Df x j) +
        ↑(∫ (x : EuclVec d) in boxIcc (cubeZero d) (cubeOne d), (φ x).im * Df x j) * Complex.I
    have hr : (fun x ↦ (φ x * (Df x j : ℂ)).re) = fun x ↦ (φ x).re * Df x j := by
      ext x; simp
    have hi : (fun x ↦ (φ x * (Df x j : ℂ)).im) = fun x ↦ (φ x).im * Df x j := by
      ext x; simp
    rw [hr, hi]
  have hRHS_split : ∫ x in boxIcc (cubeZero d) (cubeOne d), φ x * (f x : ℂ) =
      ((∫ x in boxIcc (cubeZero d) (cubeOne d), (φ x).re * f x : ℝ) : ℂ) +
        ((∫ x in boxIcc (cubeZero d) (cubeOne d), (φ x).im * f x : ℝ) : ℂ) * Complex.I := by
    rw [← integral_re_add_im hRHS_int]
    change ↑(∫ (x : EuclVec d) in boxIcc (cubeZero d) (cubeOne d), (φ x * ↑(f x)).re) +
        ↑(∫ (x : EuclVec d) in boxIcc (cubeZero d) (cubeOne d), (φ x * ↑(f x)).im) *
          Complex.I =
      ↑(∫ (x : EuclVec d) in boxIcc (cubeZero d) (cubeOne d), (φ x).re * f x) +
        ↑(∫ (x : EuclVec d) in boxIcc (cubeZero d) (cubeOne d), (φ x).im * f x) * Complex.I
    have hr : (fun x ↦ (φ x * (f x : ℂ)).re) = fun x ↦ (φ x).re * f x := by
      ext x; simp
    have hi : (fun x ↦ (φ x * (f x : ℂ)).im) = fun x ↦ (φ x).im * f x := by
      ext x; simp
    rw [hr, hi]
  have h_re_int : ∫ x in boxIcc (cubeZero d) (cubeOne d),
      Complex.reCLM (φ x • L_k ej) * f x =
      (2 * π * (k j : ℝ)) * ∫ x in boxIcc (cubeZero d) (cubeOne d), (φ x).im * f x := by
    have hfun : ∀ x, Complex.reCLM (φ x • L_k ej) * f x =
        (2 * π * (k j : ℝ)) * ((φ x).im * f x) := fun x ↦ by
      rw [Complex.reCLM_apply, hLk_ej, smul_eq_mul]
      have hmul : φ x * (-2 * π * Complex.I * (k j : ℂ)) =
          (((-2 * π * (k j : ℝ) : ℝ) : ℂ) * Complex.I) * φ x := by
        push_cast; ring
      rw [hmul, mul_assoc, Complex.re_ofReal_mul, Complex.I_mul_re]
      ring
    simp_rw [hfun, integral_const_mul]
  have h_im_int : ∫ x in boxIcc (cubeZero d) (cubeOne d),
      Complex.imCLM (φ x • L_k ej) * f x =
      -(2 * π * (k j : ℝ)) * ∫ x in boxIcc (cubeZero d) (cubeOne d), (φ x).re * f x := by
    have hfun : ∀ x, Complex.imCLM (φ x • L_k ej) * f x =
        -(2 * π * (k j : ℝ)) * ((φ x).re * f x) := fun x ↦ by
      rw [Complex.imCLM_apply, hLk_ej, smul_eq_mul]
      have hmul : φ x * (-2 * π * Complex.I * (k j : ℂ)) =
          (((-2 * π * (k j : ℝ) : ℝ) : ℂ) * Complex.I) * φ x := by
        push_cast; ring
      rw [hmul, mul_assoc, Complex.im_ofReal_mul, Complex.I_mul_im]
      ring
    simp_rw [hfun, integral_const_mul]
  rw [hLHS_split, hRHS_split]
  simp only [Complex.reCLM_apply, Complex.imCLM_apply] at hre him h_re_int h_im_int
  rw [hre, him, h_re_int, h_im_int]
  push_cast
  have hstep : -(2 * (π : ℂ) * (k j : ℂ) *
        ↑(∫ x in boxIcc (cubeZero d) (cubeOne d), (φ x).im * f x)) +
      -(-(2 * (π : ℂ) * (k j : ℂ)) *
        ↑(∫ x in boxIcc (cubeZero d) (cubeOne d), (φ x).re * f x)) * Complex.I =
      2 * (π : ℂ) * (k j : ℂ) *
        ((↑(∫ x in boxIcc (cubeZero d) (cubeOne d), (φ x).im * f x) * Complex.I ^ 2) +
          ↑(∫ x in boxIcc (cubeZero d) (cubeOne d), (φ x).re * f x) * Complex.I) := by
    rw [Complex.I_sq]; ring
  rw [hstep]
  ring

private noncomputable def torusFourierLp (d : ℕ) (k : Fin d → ℤ) :
    Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
  ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ
    (UnitAddTorus.mFourier k)

private theorem coeFn_torusFourierLp (d : ℕ) (k : Fin d → ℤ) :
    torusFourierLp d k =ᵐ[volume] UnitAddTorus.mFourier k :=
  ContinuousMap.coeFn_toLp (volume : Measure (UnitAddTorus (Fin d))) (UnitAddTorus.mFourier k)

private theorem orthonormal_torusFourierLp (d : ℕ) : Orthonormal ℂ (torusFourierLp d) := by
  rw [orthonormal_iff_ite]
  intro m n
  have h := orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := Fin d)) m n
  have h_eq : ⟪torusFourierLp d m, torusFourierLp d n⟫_ℂ =
      ∫ z : UnitAddTorus (Fin d), UnitAddTorus.mFourier n z *
        starRingEnd ℂ (UnitAddTorus.mFourier m z) := by
    change ⟪ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ
        (UnitAddTorus.mFourier m),
      ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ
        (UnitAddTorus.mFourier n)⟫_ℂ = _
    rw [ContinuousMap.inner_toLp]
  have h_m : ⟪UnitAddTorus.mFourierLp (d := Fin d) 2 m,
        UnitAddTorus.mFourierLp (d := Fin d) 2 n⟫_ℂ =
      ∫ z : UnitAddTorus (Fin d), UnitAddTorus.mFourier n z *
        starRingEnd ℂ (UnitAddTorus.mFourier m z)
        ∂(Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle) := by
    change ⟪ContinuousMap.toLp (E := ℂ) 2
        (Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle) ℂ (UnitAddTorus.mFourier m),
      ContinuousMap.toLp (E := ℂ) 2
        (Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle) ℂ (UnitAddTorus.mFourier n)⟫_ℂ = _
    rw [ContinuousMap.inner_toLp]
  rw [h_eq, TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle, ← h_m]
  exact h

private theorem span_torusFourierLp_closure_eq_top (d : ℕ) :
    (Submodule.span ℂ (Set.range (torusFourierLp d))).topologicalClosure = ⊤ := by
  have hd : DenseRange (ContinuousMap.toLp (E := ℂ) 2
      (volume : Measure (UnitAddTorus (Fin d))) ℂ) :=
    ContinuousMap.toLp_denseRange ℂ (volume : Measure (UnitAddTorus (Fin d))) ℂ
      (ENNReal.ofNat_ne_top (n := 2))
  have hsp : (Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin d)))).map
      (ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ).toLinearMap =
      Submodule.span ℂ (Set.range (torusFourierLp d)) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  rw [← hsp]
  exact hd.topologicalClosure_map_submodule UnitAddTorus.span_mFourier_closure_eq_top

private noncomputable def torusFourierBasis (d : ℕ) :
    HilbertBasis (Fin d → ℤ) ℂ (Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :=
  HilbertBasis.mk (orthonormal_torusFourierLp d) (span_torusFourierLp_closure_eq_top d).ge

@[simp]
private theorem coe_torusFourierBasis (d : ℕ) :
    ⇑(torusFourierBasis d) = torusFourierLp d :=
  HilbertBasis.coe_mk _ _

private theorem torusFourierBasis_repr (d : ℕ)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) (k : Fin d → ℤ) :
    (torusFourierBasis d).repr f k = UnitAddTorus.mFourierCoeff f k := by
  rw [(torusFourierBasis d).repr_apply_apply f k, L2.inner_def, coe_torusFourierBasis,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_torusFourierLp d k] with z hz
  rw [hz, RCLike.inner_apply, ← UnitAddTorus.mFourier_neg, smul_eq_mul]
  exact mul_comm _ _

private noncomputable def cubeFourierCoeffCLM (d : ℕ) (k : Fin d → ℤ) :
    Lp ℝ 2 (boxMeasure (cubeZero d) (cubeOne d)) →L[ℝ] ℂ :=
  ((lp.evalCLM ℂ (fun _ : Fin d → ℤ ↦ ℂ) 2 k).comp
    (torusFourierBasis d).repr.toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars ℝ
    |>.comp (boxCubeRealToTorusComplex d).toContinuousLinearMap

private theorem cubeFourierCoeffCLM_apply (d : ℕ) (k : Fin d → ℤ)
    (f : Lp ℝ 2 (boxMeasure (cubeZero d) (cubeOne d))) :
    cubeFourierCoeffCLM d k f = UnitAddTorus.mFourierCoeff (boxCubeRealToTorusComplex d f) k :=
  torusFourierBasis_repr d (boxCubeRealToTorusComplex d f) k

private theorem fourier_deriv_identity_cube (d : ℕ) [NeZero d]
    (w : boxScalarEnergySpace (cubeZero d) (cubeOne d)) (k : Fin d → ℤ) (j : Fin d) :
    cubeFourierCoeffCLM d k
        ((EuclideanSpace.proj j : EuclVec d →L[ℝ] ℝ).compLpL 2 (boxMeasure (cubeZero d) (cubeOne d))
          (boxScalarGradProj (cubeZero d) (cubeOne d) w)) =
      (2 * π * Complex.I * (k j : ℂ)) *
        cubeFourierCoeffCLM d k (boxScalarProj (cubeZero d) (cubeOne d) w) := by
  let L₁ : BoxL2ScalarGraph (cubeZero d) (cubeOne d) →L[ℝ] ℂ :=
    (cubeFourierCoeffCLM d k).comp
      (((EuclideanSpace.proj j : EuclVec d →L[ℝ] ℝ).compLpL 2
        (boxMeasure (cubeZero d) (cubeOne d))).comp
        (WithLp.sndL 2 ℝ (Lp ℝ 2 (boxMeasure (cubeZero d) (cubeOne d)))
          (BoxL2Vec (cubeZero d) (cubeOne d))))
  let L₂ : BoxL2ScalarGraph (cubeZero d) (cubeOne d) →L[ℝ] ℂ :=
    (2 * π * Complex.I * (k j : ℂ)) •
      ((cubeFourierCoeffCLM d k).comp
        (WithLp.fstL 2 ℝ (Lp ℝ 2 (boxMeasure (cubeZero d) (cubeOne d)))
          (BoxL2Vec (cubeZero d) (cubeOne d))))
  have hker : boxScalarEnergySpace (cubeZero d) (cubeOne d) ≤
      LinearMap.ker ((L₁ - L₂ : BoxL2ScalarGraph (cubeZero d) (cubeOne d) →L[ℝ] ℂ) :
        BoxL2ScalarGraph (cubeZero d) (cubeOne d) →ₗ[ℝ] ℂ) := by
    refine Submodule.topologicalClosure_minimal _ ?_
      (isClosed_singleton.preimage (L₁ - L₂).continuous)
    rw [Submodule.span_le]
    rintro _ ⟨f, Df, h, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      sub_apply, sub_eq_zero]
    dsimp only [L₁, L₂, ContinuousLinearMap.comp_apply, smul_apply,
      WithLp.fstL_apply, WithLp.sndL_apply, WithLp.toLp_fst, WithLp.toLp_snd]
    change cubeFourierCoeffCLM d k
        ((EuclideanSpace.proj j : EuclVec d →L[ℝ] ℝ).compLpL 2
          (boxMeasure (cubeZero d) (cubeOne d)) (h.memLp_grad.toLp Df)) =
      (2 * π * Complex.I * (k j : ℂ)) • cubeFourierCoeffCLM d k (h.memLp_val.toLp f)
    rw [smul_eq_mul, cubeFourierCoeffCLM_apply, cubeFourierCoeffCLM_apply,
      mFourierCoeff_boxCubeRealToTorusComplex_eq_integral,
      mFourierCoeff_boxCubeRealToTorusComplex_eq_integral]
    have hL_eq : (∫ x in boxIcc (cubeZero d) (cubeOne d),
        UnitAddTorus.mFourier (-k) (fun l ↦ (x l : UnitAddCircle)) *
          (((EuclideanSpace.proj j : EuclVec d →L[ℝ] ℝ).compLpL 2
            (boxMeasure (cubeZero d) (cubeOne d)) (h.memLp_grad.toLp Df)) x : ℂ)) =
        ∫ x in boxIcc (cubeZero d) (cubeOne d),
          UnitAddTorus.mFourier (-k) (fun l ↦ (x l : UnitAddCircle)) * (Df x j : ℂ) := by
      change (∫ x, UnitAddTorus.mFourier (-k) (fun l ↦ (x l : UnitAddCircle)) *
          (((EuclideanSpace.proj j : EuclVec d →L[ℝ] ℝ).compLpL 2
            (boxMeasure (cubeZero d) (cubeOne d)) (h.memLp_grad.toLp Df)) x : ℂ)
          ∂(boxMeasure (cubeZero d) (cubeOne d))) =
        ∫ x, UnitAddTorus.mFourier (-k) (fun l ↦ (x l : UnitAddCircle)) * (Df x j : ℂ)
          ∂(boxMeasure (cubeZero d) (cubeOne d))
      refine integral_congr_ae ?_
      filter_upwards [(EuclideanSpace.proj j : EuclVec d →L[ℝ] ℝ).coeFn_compLpL
        (h.memLp_grad.toLp Df), h.memLp_grad.coeFn_toLp] with x h1 h2
      rw [h1, h2]
      rfl
    have hR_eq : (∫ x in boxIcc (cubeZero d) (cubeOne d),
        UnitAddTorus.mFourier (-k) (fun l ↦ (x l : UnitAddCircle)) *
          ((h.memLp_val.toLp f) x : ℂ)) =
        ∫ x in boxIcc (cubeZero d) (cubeOne d),
          UnitAddTorus.mFourier (-k) (fun l ↦ (x l : UnitAddCircle)) * (f x : ℂ) := by
      change (∫ x, UnitAddTorus.mFourier (-k) (fun l ↦ (x l : UnitAddCircle)) *
          ((h.memLp_val.toLp f) x : ℂ) ∂(boxMeasure (cubeZero d) (cubeOne d))) =
        ∫ x, UnitAddTorus.mFourier (-k) (fun l ↦ (x l : UnitAddCircle)) * (f x : ℂ)
          ∂(boxMeasure (cubeZero d) (cubeOne d))
      refine integral_congr_ae ?_
      filter_upwards [h.memLp_val.coeFn_toLp] with x hx
      rw [hx]
    rw [hL_eq, hR_eq]
    exact fourier_deriv_identity_cube_core d h k j
  have hw_mem := hker w.2
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, sub_eq_zero] at hw_mem
  exact hw_mem

private noncomputable def cubeFourierFinset (d N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (- (N : ℤ)) (N : ℤ)

private theorem mem_cubeFourierFinset {d N : ℕ} {k : Fin d → ℤ} :
    k ∈ cubeFourierFinset d N ↔ ∀ j : Fin d, |k j| ≤ (N : ℤ) := by
  simp only [cubeFourierFinset, Fintype.mem_piFinset, Finset.mem_Icc]
  exact forall_congr' fun j ↦ abs_le.symm

private theorem norm_fourier_le_sum_deriv_sq (d : ℕ) [NeZero d]
    (w : boxScalarEnergySpace (cubeZero d) (cubeOne d)) {N : ℕ} (hN : 1 ≤ N)
    {k : Fin d → ℤ} (hk : k ∉ cubeFourierFinset d N) :
    ‖cubeFourierCoeffCLM d k (boxScalarProj (cubeZero d) (cubeOne d) w)‖ ^ 2 ≤
      (1 / (N : ℝ) ^ 2) * ∑ j : Fin d,
        ‖cubeFourierCoeffCLM d k
          ((EuclideanSpace.proj j : EuclVec d →L[ℝ] ℝ).compLpL 2
            (boxMeasure (cubeZero d) (cubeOne d))
            (boxScalarGradProj (cubeZero d) (cubeOne d) w))‖ ^ 2 := by
  rw [mem_cubeFourierFinset, not_forall] at hk
  obtain ⟨j, hj⟩ := hk
  push Not at hj
  have hNj : (N : ℝ) ≤ |(k j : ℝ)| := by
    have hz : (N : ℤ) + 1 ≤ |k j| := hj
    have hr : (((N : ℤ) + 1 : ℤ) : ℝ) ≤ ((|k j| : ℤ) : ℝ) := Int.cast_le.mpr hz
    push_cast at hr
    linarith
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hid := fourier_deriv_identity_cube d w k j
  have hnorm_id : ‖cubeFourierCoeffCLM d k
        ((EuclideanSpace.proj j : EuclVec d →L[ℝ] ℝ).compLpL 2
          (boxMeasure (cubeZero d) (cubeOne d))
          (boxScalarGradProj (cubeZero d) (cubeOne d) w))‖ =
      (2 * π * |(k j : ℝ)|) *
        ‖cubeFourierCoeffCLM d k (boxScalarProj (cubeZero d) (cubeOne d) w)‖ := by
    rw [hid, norm_mul]
    congr 1
    have heq : 2 * (π : ℂ) * Complex.I * (k j : ℂ) =
        (((2 * π * (k j : ℝ) : ℝ) : ℂ)) * Complex.I := by push_cast; ring
    rw [heq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_pos (mul_pos zero_lt_two Real.pi_pos)]
  have h4pi2 : (1 : ℝ) ≤ (2 * π) ^ 2 := by
    nlinarith [Real.two_le_pi]
  have hsq_j : (N : ℝ) ^ 2 *
      ‖cubeFourierCoeffCLM d k (boxScalarProj (cubeZero d) (cubeOne d) w)‖ ^ 2 ≤
      ‖cubeFourierCoeffCLM d k
        ((EuclideanSpace.proj j : EuclVec d →L[ℝ] ℝ).compLpL 2
          (boxMeasure (cubeZero d) (cubeOne d))
          (boxScalarGradProj (cubeZero d) (cubeOne d) w))‖ ^ 2 := by
    rw [hnorm_id, mul_pow, mul_pow]
    have h1 : (N : ℝ) ^ 2 ≤ |(k j : ℝ)| ^ 2 := by
      nlinarith [abs_nonneg (k j : ℝ)]
    have h2 : (N : ℝ) ^ 2 ≤ (2 * π) ^ 2 * |(k j : ℝ)| ^ 2 :=
      le_trans h1 (le_mul_of_one_le_left (sq_nonneg _) h4pi2)
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  let Fterm : Fin d → ℝ := fun i ↦
    ‖cubeFourierCoeffCLM d k
      ((EuclideanSpace.proj i : EuclVec d →L[ℝ] ℝ).compLpL 2
        (boxMeasure (cubeZero d) (cubeOne d))
        (boxScalarGradProj (cubeZero d) (cubeOne d) w))‖ ^ 2
  have hsum_le : Fterm j ≤ ∑ i : Fin d, Fterm i :=
    Finset.single_le_sum (f := Fterm) (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (pow_pos hN_pos 2), mul_comm]
  exact hsq_j.trans hsum_le

private theorem sum_grad_norm_sq_eq (d : ℕ) (g : BoxL2Vec (cubeZero d) (cubeOne d)) :
    ∑ j : Fin d, ‖(EuclideanSpace.proj j : EuclVec d →L[ℝ] ℝ).compLpL 2
      (boxMeasure (cubeZero d) (cubeOne d)) g‖ ^ 2 = ‖g‖ ^ 2 := by
  let μ_Q := boxMeasure (cubeZero d) (cubeOne d)
  have hcoord : ∀ j : Fin d,
      ‖(EuclideanSpace.proj j : EuclVec d →L[ℝ] ℝ).compLpL 2 μ_Q g‖ ^ 2 =
        ∫ x in boxIcc (cubeZero d) (cubeOne d), (g x j) ^ 2 := by
    intro j
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(EuclideanSpace.proj j : EuclVec d →L[ℝ] ℝ).coeFn_compLpL g] with x hx
    rw [hx, EuclideanSpace.coe_proj, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hint_j : ∀ j : Fin d, Integrable (fun x ↦ (g x j) ^ 2) μ_Q := fun j ↦ by
    have hmem : MemLp (fun x ↦ g x j) 2 μ_Q :=
      (EuclideanSpace.proj j : EuclVec d →L[ℝ] ℝ).comp_memLp g
    exact hmem.integrable_sq
  have hsum_eq : ∑ j : Fin d, ‖(EuclideanSpace.proj j : EuclVec d →L[ℝ] ℝ).compLpL 2 μ_Q g‖ ^ 2 =
      ∑ j : Fin d, ∫ x, (g x j) ^ 2 ∂μ_Q :=
    Finset.sum_congr rfl fun j _ ↦ hcoord j
  rw [hsum_eq, ← integral_finsetSum Finset.univ fun j _ ↦ hint_j j, ← real_inner_self_eq_norm_sq,
    L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, sq]

private noncomputable def cubeFourierApproxCLM (d : ℕ) (N : ℕ) :
    boxScalarEnergySpace (cubeZero d) (cubeOne d) →L[ℝ]
      Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
  ∑ k ∈ cubeFourierFinset d N,
    ((ContinuousLinearMap.toSpanSingleton ℂ (torusFourierLp d k)).restrictScalars ℝ).comp
      ((cubeFourierCoeffCLM d k).comp (boxScalarProj (cubeZero d) (cubeOne d)))

private theorem isCompactOperator_cubeFourierApprox (d N : ℕ) :
    IsCompactOperator (cubeFourierApproxCLM d N) := by
  have hfin : ((cubeFourierApproxCLM d N :
      boxScalarEnergySpace (cubeZero d) (cubeOne d) →ₗ[ℝ]
        Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))))).HasFiniteRange := by
    let S : Set (Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :=
      (cubeFourierFinset d N : Set (Fin d → ℤ)).image (fun k ↦ torusFourierLp d k) ∪
      (cubeFourierFinset d N : Set (Fin d → ℤ)).image
        (fun k ↦ Complex.I • torusFourierLp d k)
    have hS_fin : S.Finite :=
      ((cubeFourierFinset d N).finite_toSet.image _).union
        ((cubeFourierFinset d N).finite_toSet.image _)
    have hle : LinearMap.range (cubeFourierApproxCLM d N :
        boxScalarEnergySpace (cubeZero d) (cubeOne d) →ₗ[ℝ]
          Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) ≤
        Submodule.span ℝ S := by
      rintro _ ⟨w, rfl⟩
      rw [ContinuousLinearMap.coe_coe]
      dsimp only [cubeFourierApproxCLM]
      rw [sum_apply]
      refine Submodule.sum_mem _ fun k hk ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.toSpanSingleton_apply]
      set z : ℂ := cubeFourierCoeffCLM d k (boxScalarProj (cubeZero d) (cubeOne d) w)
      have hz_split : z • torusFourierLp d k =
          z.re • torusFourierLp d k + z.im • (Complex.I • torusFourierLp d k) := by
        calc
          z • torusFourierLp d k = ((z.re : ℂ) + (z.im : ℂ) * Complex.I) • torusFourierLp d k := by
            rw [Complex.re_add_im]
          _ = z.re • torusFourierLp d k + z.im • (Complex.I • torusFourierLp d k) := by
            rw [add_smul, mul_smul]
            rfl
      rw [hz_split]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
      · exact Submodule.subset_span (Or.inl ⟨k, hk, rfl⟩)
      · exact Submodule.subset_span (Or.inr ⟨k, hk, rfl⟩)
    rw [LinearMap.HasFiniteRange]
    exact Submodule.FG.of_le (Submodule.fg_span hS_fin) hle
  exact hfin.isCompactOperator

private theorem parseval_tail_le_cube (d : ℕ) [NeZero d]
    (w : boxScalarEnergySpace (cubeZero d) (cubeOne d)) {N : ℕ} (hN : 1 ≤ N) :
    ‖((boxCubeRealToTorusComplex d).toContinuousLinearMap.comp
          (boxScalarProj (cubeZero d) (cubeOne d)) -
        cubeFourierApproxCLM d N) w‖ ≤
      (1 / (N : ℝ)) * ‖w‖ := by
  let b := torusFourierBasis d
  let F := boxCubeRealToTorusComplex d (boxScalarProj (cubeZero d) (cubeOne d) w)
  let K_set : Finset (Fin d → ℤ) := cubeFourierFinset d N
  let P_F : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
    ∑ k ∈ K_set, ⟪b k, F⟫_ℂ • b k
  have happrox : cubeFourierApproxCLM d N w = P_F := by
    dsimp only [cubeFourierApproxCLM, P_F, K_set]
    rw [sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply]
    have hcoeff : cubeFourierCoeffCLM d k (boxScalarProj (cubeZero d) (cubeOne d) w) =
        ⟪b k, F⟫_ℂ := by
      rw [← b.repr_apply_apply F k, cubeFourierCoeffCLM_apply, torusFourierBasis_repr]
    rw [hcoeff, coe_torusFourierBasis]
  change ‖F - cubeFourierApproxCLM d N w‖ ≤ (1 / (N : ℝ)) * ‖w‖
  rw [happrox]
  let g_tail : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 :=
    ⟨fun k ↦ if k ∈ K_set then 0 else b.repr F k, by
      have hmem := lp.memℓp (b.repr F)
      refine (memℓp_gen_iff (p := 2) (by norm_num)).mpr ?_
      refine ((memℓp_gen_iff (p := 2) (by norm_num)).mp hmem).of_nonneg_of_le
        (fun _ ↦ by positivity) fun k ↦ ?_
      by_cases hk : k ∈ K_set <;> simp [hk]⟩
  have hdiff_repr : b.repr (F - P_F) = g_tail := by
    ext k
    rw [map_sub, map_sum, lp.coeFn_sub, lp.coeFn_sum, Pi.sub_apply, Finset.sum_apply]
    have hterm : ∀ c : Fin d → ℤ,
        (b.repr (⟪b c, F⟫_ℂ • b c)) k = if c = k then ⟪b c, F⟫_ℂ else 0 := fun c ↦ by
      rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, b.repr_self]
      by_cases hck : c = k
      · subst hck; simp
      · simp [hck]
    simp_rw [hterm]
    change (b.repr F) k - ∑ c ∈ K_set, (if c = k then ⟪b c, F⟫_ℂ else 0) =
      if k ∈ K_set then 0 else (b.repr F) k
    by_cases hk : k ∈ K_set
    · have hsum_k : (∑ c ∈ K_set, (if c = k then ⟪b c, F⟫_ℂ else 0)) = ⟪b k, F⟫_ℂ := by
        rw [Finset.sum_eq_single k (fun c _ hck ↦ by simp [hck]) (fun hk_abs ↦ (hk_abs hk).elim)]
        simp
      simp [hk, hsum_k, b.repr_apply_apply]
    · have hsum0 : (∑ c ∈ K_set, (if c = k then ⟪b c, F⟫_ℂ else 0)) = 0 :=
        Finset.sum_eq_zero fun c hc ↦ by
          have hne : c ≠ k := fun hck ↦ hk (hck ▸ hc)
          simp [hne]
      simp [hk, hsum0]
  have hnorm_sq : ‖F - P_F‖ ^ 2 = ∑' k : Fin d → ℤ, ‖g_tail k‖ ^ 2 := by
    rw [← b.repr.norm_map, hdiff_repr]
    simpa using (lp.norm_rpow_eq_tsum (p := 2) (by norm_num) g_tail)
  let gradComp : Fin d → Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) := fun j ↦
    boxCubeRealToTorusComplex d
      ((EuclideanSpace.proj j : EuclVec d →L[ℝ] ℝ).compLpL 2 (boxMeasure (cubeZero d) (cubeOne d))
        (boxScalarGradProj (cubeZero d) (cubeOne d) w))
  have hgrad_sum : ∀ j : Fin d,
      Summable (fun k : Fin d → ℤ ↦ ‖(b.repr (gradComp j)) k‖ ^ 2) := fun j ↦ by
    simpa using ((memℓp_gen_iff (p := 2) (by norm_num)).mp (lp.memℓp (b.repr (gradComp j))))
  have hgrad_tsum : ∀ j : Fin d,
      (∑' k : Fin d → ℤ, ‖(b.repr (gradComp j)) k‖ ^ 2) = ‖gradComp j‖ ^ 2 := fun j ↦ by
    rw [← b.repr.norm_map]
    simpa using (lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (b.repr (gradComp j))).symm
  have hsum_all : Summable (fun k : Fin d → ℤ ↦
      (1 / (N : ℝ) ^ 2) * ∑ j : Fin d, ‖(b.repr (gradComp j)) k‖ ^ 2) :=
    (summable_sum fun j _ ↦ hgrad_sum j).mul_left (1 / (N : ℝ) ^ 2)
  have hpt_le : ∀ k : Fin d → ℤ,
      ‖g_tail k‖ ^ 2 ≤ (1 / (N : ℝ) ^ 2) * ∑ j : Fin d, ‖(b.repr (gradComp j)) k‖ ^ 2 := by
    intro k
    dsimp only [g_tail]
    by_cases hk : k ∈ K_set
    · simp only [hk, ite_true, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      positivity
    · simp only [hk, ite_false]
      have hterm := norm_fourier_le_sum_deriv_sq d w hN hk
      have heq_sum : (∑ j : Fin d,
          ‖cubeFourierCoeffCLM d k
            ((EuclideanSpace.proj j : EuclVec d →L[ℝ] ℝ).compLpL 2
              (boxMeasure (cubeZero d) (cubeOne d))
              (boxScalarGradProj (cubeZero d) (cubeOne d) w))‖ ^ 2) =
          ∑ j : Fin d, ‖(b.repr (gradComp j)) k‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have heq_j : cubeFourierCoeffCLM d k
            ((EuclideanSpace.proj j : EuclVec d →L[ℝ] ℝ).compLpL 2
              (boxMeasure (cubeZero d) (cubeOne d))
              (boxScalarGradProj (cubeZero d) (cubeOne d) w)) =
            (b.repr (gradComp j)) k :=
          (cubeFourierCoeffCLM_apply d k _).trans (torusFourierBasis_repr d (gradComp j) k).symm
        rw [heq_j]
      exact hterm.trans_eq (by rw [heq_sum])
  have htsum_tail : ‖F - P_F‖ ^ 2 ≤
      (1 / (N : ℝ) ^ 2) * ‖boxScalarGradProj (cubeZero d) (cubeOne d) w‖ ^ 2 := by
    rw [hnorm_sq]
    have htail_sum : Summable (fun k : Fin d → ℤ ↦ ‖g_tail k‖ ^ 2) := by
      simpa using ((memℓp_gen_iff (p := 2) (by norm_num)).mp (lp.memℓp g_tail))
    have h1 : (∑' k : Fin d → ℤ, ‖g_tail k‖ ^ 2) ≤
        ∑' k : Fin d → ℤ, (1 / (N : ℝ) ^ 2) * ∑ j : Fin d, ‖(b.repr (gradComp j)) k‖ ^ 2 :=
      htail_sum.tsum_le_tsum hpt_le hsum_all
    have h2 : (∑' k : Fin d → ℤ, (1 / (N : ℝ) ^ 2) * ∑ j : Fin d, ‖(b.repr (gradComp j)) k‖ ^ 2) =
        (1 / (N : ℝ) ^ 2) * ∑ j : Fin d, ‖gradComp j‖ ^ 2 := by
      rw [tsum_mul_left, Summable.tsum_finsetSum (fun j _ ↦ hgrad_sum j)]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ hgrad_tsum j
    have h3 : ∑ j : Fin d, ‖gradComp j‖ ^ 2 =
        ‖boxScalarGradProj (cubeZero d) (cubeOne d) w‖ ^ 2 := by
      simp_rw [gradComp, (boxCubeRealToTorusComplex d).norm_map]
      exact sum_grad_norm_sq_eq d (boxScalarGradProj (cubeZero d) (cubeOne d) w)
    rw [h2, h3] at h1
    exact h1
  have hgrad_le_w : ‖boxScalarGradProj (cubeZero d) (cubeOne d) w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    have hle : ‖boxScalarGradProj (cubeZero d) (cubeOne d) w‖ ≤ ‖w‖ := by
      have hsub : boxScalarGradProj (cubeZero d) (cubeOne d) w =
          (WithLp.sndL 2 ℝ (Lp ℝ 2 (boxMeasure (cubeZero d) (cubeOne d)))
            (BoxL2Vec (cubeZero d) (cubeOne d))) (w : BoxL2ScalarGraph (cubeZero d) (cubeOne d)) :=
        rfl
      have hnorm : ‖(w : BoxL2ScalarGraph (cubeZero d) (cubeOne d)).snd‖ ≤
          ‖(w : BoxL2ScalarGraph (cubeZero d) (cubeOne d))‖ :=
        WithLp.norm_snd_le (α := Lp ℝ 2 (boxMeasure (cubeZero d) (cubeOne d)))
          (β := BoxL2Vec (cubeZero d) (cubeOne d)) (p := 2)
          (w : BoxL2ScalarGraph (cubeZero d) (cubeOne d))
      simpa [hsub] using hnorm
    nlinarith [norm_nonneg (boxScalarGradProj (cubeZero d) (cubeOne d) w)]
  have hsq_le : ‖F - P_F‖ ^ 2 ≤ ((1 / (N : ℝ)) * ‖w‖) ^ 2 := by
    calc
      ‖F - P_F‖ ^ 2
          ≤ (1 / (N : ℝ) ^ 2) * ‖boxScalarGradProj (cubeZero d) (cubeOne d) w‖ ^ 2 := htsum_tail
      _ ≤ (1 / (N : ℝ) ^ 2) * ‖w‖ ^ 2 := by gcongr
      _ = ((1 / (N : ℝ)) * ‖w‖) ^ 2 := by ring
  exact le_of_sq_le_sq hsq_le (by positivity)

/-- Unit-cube Fourier Rellich compactness: for $d \ge 1$, the first-coordinate projection
$S_{[0,1]^d} : W_{[0,1]^d} \to L^2([0,1]^d)$ is a compact linear operator. -/
theorem isCompactOperator_boxScalarProj_cube (d : ℕ) [NeZero d] :
    IsCompactOperator (boxScalarProj (0 : Fin d → ℝ) (fun _ : Fin d ↦ (1 : ℝ))) := by
  let I := boxCubeRealToTorusComplex d
  let T : boxScalarEnergySpace (cubeZero d) (cubeOne d) →L[ℝ]
      Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
    I.toContinuousLinearMap.comp (boxScalarProj (cubeZero d) (cubeOne d))
  have hT_cpt : IsCompactOperator T := by
    refine isCompactOperator_of_tendsto (l := atTop)
      (F := fun N : ℕ ↦ cubeFourierApproxCLM d (N + 1)) (f := T) ?_
      (Eventually.of_forall fun N ↦ isCompactOperator_cubeFourierApprox d (N + 1))
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hε
    refine eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    have hN_ge : 1 ≤ N + 1 := Nat.succ_le_succ (Nat.zero_le N)
    have hnorm_le : ‖T - cubeFourierApproxCLM d (N + 1)‖ ≤ 1 / ((N + 1 : ℕ) : ℝ) :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦
        parseval_tail_le_cube d w hN_ge
    have hlt : 1 / ((N + 1 : ℕ) : ℝ) < ε := by
      refine lt_of_le_of_lt ?_ hN₀
      rw [one_div, one_div]
      refine inv_anti₀ (by positivity) ?_
      exact_mod_cast Nat.succ_le_succ hN
    exact lt_of_le_of_lt hnorm_le hlt
  have htb_T : TotallyBounded (T '' Metric.closedBall 0 1) :=
    hT_cpt.totallyBounded_image_closedBall 1
  have himg : T '' Metric.closedBall 0 1 =
      I '' (boxScalarProj (cubeZero d) (cubeOne d) '' Metric.closedBall 0 1) := by
    ext y
    simp only [T, Set.mem_image, ContinuousLinearMap.coe_comp, Function.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨boxScalarProj (cubeZero d) (cubeOne d) x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
  rw [himg] at htb_T
  have htb_S : TotallyBounded (boxScalarProj (cubeZero d) (cubeOne d) '' Metric.closedBall 0 1) :=
    (_root_.totallyBounded_image_iff I.isometry.isUniformInducing).mp htb_T
  have h_iff := isCompactOperator_iff_totallyBounded_image_closedBall
    (boxScalarProj (cubeZero d) (cubeOne d) :
      boxScalarEnergySpace (cubeZero d) (cubeOne d) →ₗ[ℝ]
        Lp ℝ 2 (boxMeasure (cubeZero d) (cubeOne d))) zero_lt_one
  exact h_iff.mpr htb_S

end BoxScalarRellich

end Papers.arxiv_2609_33033
