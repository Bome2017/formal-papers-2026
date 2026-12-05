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

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2609_33033.TransportIBP
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Solenoidal Velocity and Energy Hilbert Closures on Rectangular Domains

This module formalizes in Lean with standard Lean axioms the solenoidal $C_c^1$ core
$\mathcal{D}_\sigma(Q)$, the velocity and energy Hilbert closures $H_Q$ and $V_Q$ on an
axis-aligned box $Q = \prod_{i=1}^d [a_i, b_i] \subset \mathbb{R}^d$, their coordinate and
gradient projections, weak partial derivative and weak incompressibility identities, diffusion
and pivot bilinear pairings, and finite-dimensional variational Galerkin lifts.

## Main declarations

- `Papers.arxiv_2609_33033.boxMeasure`, `Papers.arxiv_2609_33033.BoxL2Vec`,
  `Papers.arxiv_2609_33033.BoxL2Mat`, `Papers.arxiv_2609_33033.BoxL2Graph`: restricted Lebesgue
  measure on $Q$ and ambient $L^2$ velocity, matrix, and velocity-gradient product spaces.
- `Papers.arxiv_2609_33033.IsBoxSolenoidalCore`, `Papers.arxiv_2609_33033.boxVelocityCoreSet`,
  `Papers.arxiv_2609_33033.boxVelocitySpace`, `Papers.arxiv_2609_33033.boxGraphCoreSet`,
  `Papers.arxiv_2609_33033.boxEnergySpace`: solenoidal $C_c^1$ core $\mathcal{D}_\sigma(Q)$ and
  complete Hilbert closures $H_Q$ and $V_Q$.
- `Papers.arxiv_2609_33033.boxVelocityProj`, `Papers.arxiv_2609_33033.boxGradProj`,
  `Papers.arxiv_2609_33033.denseRange_boxVelocityProj`,
  `Papers.arxiv_2609_33033.injective_boxVelocityProj`: continuous linear coordinate and gradient
  maps $J_Q : V_Q \to H_Q$ and $G_Q : V_Q \to L^2(Q; \mathbb{R}^{d \times d})$, graph norm
  identities, dense range, and injectivity of $J_Q$.
- `Papers.arxiv_2609_33033.integral_boxGradProj_mul_add_boxVelocityProj_fderiv_eq_zero`,
  `Papers.arxiv_2609_33033.boxMatrixTraceL2`,
  `Papers.arxiv_2609_33033.boxMatrixTraceL2_boxGradProj_eq_zero`,
  `Papers.arxiv_2609_33033.ae_matrixTrace_boxGradProj_eq_zero`,
  `Papers.arxiv_2609_33033.integral_sum_boxVelocityProj_fderiv_eq_zero`: weak partial derivative
  identity, vanishing $L^2$ matrix trace, and weak divergence-free identity on $V_Q$.
- `Papers.arxiv_2609_33033.boxDiffusionForm`, `Papers.arxiv_2609_33033.boxPivotMap`,
  `Papers.arxiv_2609_33033.injective_boxPivotMap`,
  `Papers.arxiv_2609_33033.boxSolenoidalCoreLift`,
  `Papers.arxiv_2609_33033.boxRestrictedDiffusionForm`,
  `Papers.arxiv_2609_33033.boxCoreConvectionForm`,
  `Papers.arxiv_2609_33033.isVariationalGalerkin_of_boxSolenoidalCoreLift`: gradient diffusion
  form $A_Q$, injective pivot map $\iota_Q : H_Q \to V_Q'$, and finite-dimensional variational
  Galerkin lift from $\mathcal{D}_\sigma(Q)$.

## Source correspondence

- `main.tex` (`arXiv:2609.33033`, Section 5.2, lines 842–927):
  Proposition 5.3.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ContDiff InnerProductSpace
open MeasureTheory Set

namespace Papers.arxiv_2609_33033

/-! ### 1. Solenoidal Core and Hilbert Closures on a Rectangular Domain -/

/-- Restricted Lebesgue measure on the closed rectangle $Q = \prod_{i=1}^d [a_i, b_i]$. -/
noncomputable def boxMeasure {d : ℕ} (a b : Fin d → ℝ) : Measure (EuclVec d) :=
  volume.restrict (boxIcc a b)

/-- Definitional unfolding of `boxMeasure`. -/
theorem boxMeasure_def {d : ℕ} (a b : Fin d → ℝ) :
    boxMeasure a b = volume.restrict (boxIcc a b) := rfl

/-- The rectangle measure `boxMeasure a b` is finite. -/
instance instIsFiniteMeasureBoxMeasure {d : ℕ} (a b : Fin d → ℝ) :
    IsFiniteMeasure (boxMeasure a b) := by
  rw [boxMeasure_def]
  have _ : Fact (volume (boxIcc a b) < ⊤) := ⟨volume_boxIcc_lt_top a b⟩
  infer_instance

/-- Ambient $L^2(Q; \mathbb{R}^d)$ vector field space on `boxIcc a b`. -/
abbrev BoxL2Vec {d : ℕ} (a b : Fin d → ℝ) : Type :=
  Lp (EuclVec d) 2 (boxMeasure a b)

/-- Ambient $L^2(Q; \mathbb{R}^{d \times d})$ matrix field space on `boxIcc a b`. -/
abbrev BoxL2Mat {d : ℕ} (a b : Fin d → ℝ) : Type :=
  Lp (EuclMat d) 2 (boxMeasure a b)

/-- Ambient Hilbert product $L^2(Q; \mathbb{R}^d) \times L^2(Q; \mathbb{R}^{d \times d})$ equipped
with the $\ell^2$ product norm. -/
abbrev BoxL2Graph {d : ℕ} (a b : Fin d → ℝ) : Type :=
  WithLp 2 (BoxL2Vec a b × BoxL2Mat a b)

/-- Defining solenoidal $C_c^1$ core predicate $\mathcal{D}_\sigma(Q)$ for velocity-gradient pairs
$(u, Du)$ on $Q$: $u \in C_c^1(\mathbb{R}^d; \mathbb{R}^d)$ is supported in $Q$, $Du$ represents
the Fréchet derivative of $u$ on $Q^\circ$, $u$ vanishes on every face of $Q$, $\mathrm{tr}\,Du = 0$
on $Q$, and $u, Du \in L^2(Q)$. -/
def IsBoxSolenoidalCore {d : ℕ} (a b : Fin d → ℝ)
    (u : EuclVec d → EuclVec d) (Du : EuclVec d → EuclMat d) : Prop :=
  ContDiff ℝ 1 u ∧
  HasCompactSupport u ∧
  tsupport u ⊆ boxIcc a b ∧
  (∀ x ∈ boxInterior a b, jacobianMatrix (fderiv ℝ u x) = Du x) ∧
  (∀ x ∈ boxFaces a b, u x = 0) ∧
  (∀ x ∈ boxIcc a b, matrixTrace (Du x) = 0) ∧
  MemLp u 2 (boxMeasure a b) ∧
  MemLp Du 2 (boxMeasure a b)

/-- Definitional unfolding of `IsBoxSolenoidalCore`. -/
theorem isBoxSolenoidalCore_def {d : ℕ} (a b : Fin d → ℝ)
    (u : EuclVec d → EuclVec d) (Du : EuclVec d → EuclMat d) :
    IsBoxSolenoidalCore a b u Du =
      (ContDiff ℝ 1 u ∧
        HasCompactSupport u ∧
        tsupport u ⊆ boxIcc a b ∧
        (∀ x ∈ boxInterior a b, jacobianMatrix (fderiv ℝ u x) = Du x) ∧
        (∀ x ∈ boxFaces a b, u x = 0) ∧
        (∀ x ∈ boxIcc a b, matrixTrace (Du x) = 0) ∧
        MemLp u 2 (boxMeasure a b) ∧
        MemLp Du 2 (boxMeasure a b)) := rfl

/-- Characterization of `IsBoxSolenoidalCore`. -/
@[simp, grind =]
theorem isBoxSolenoidalCore_iff {d : ℕ} {a b : Fin d → ℝ}
    {u : EuclVec d → EuclVec d} {Du : EuclVec d → EuclMat d} :
    IsBoxSolenoidalCore a b u Du ↔
      ContDiff ℝ 1 u ∧
      HasCompactSupport u ∧
      tsupport u ⊆ boxIcc a b ∧
      (∀ x ∈ boxInterior a b, jacobianMatrix (fderiv ℝ u x) = Du x) ∧
      (∀ x ∈ boxFaces a b, u x = 0) ∧
      (∀ x ∈ boxIcc a b, matrixTrace (Du x) = 0) ∧
      MemLp u 2 (boxMeasure a b) ∧
      MemLp Du 2 (boxMeasure a b) := Iff.rfl

/-- Any velocity field in the solenoidal core $\mathcal{D}_\sigma(Q)$ belongs to $L^2(Q)$. -/
theorem IsBoxSolenoidalCore.memLp_vel {d : ℕ} {a b : Fin d → ℝ}
    {u : EuclVec d → EuclVec d} {Du : EuclVec d → EuclMat d}
    (h : IsBoxSolenoidalCore a b u Du) : MemLp u 2 (boxMeasure a b) :=
  (isBoxSolenoidalCore_iff.mp h).2.2.2.2.2.2.1

/-- Any gradient field in the solenoidal core $\mathcal{D}_\sigma(Q)$ belongs to $L^2(Q)$. -/
theorem IsBoxSolenoidalCore.memLp_grad {d : ℕ} {a b : Fin d → ℝ}
    {u : EuclVec d → EuclVec d} {Du : EuclVec d → EuclMat d}
    (h : IsBoxSolenoidalCore a b u Du) : MemLp Du 2 (boxMeasure a b) :=
  (isBoxSolenoidalCore_iff.mp h).2.2.2.2.2.2.2

/-- Set of $L^2(Q; \mathbb{R}^d)$ velocity classes arising from $\mathcal{D}_\sigma(Q)$. -/
def boxVelocityCoreSet {d : ℕ} (a b : Fin d → ℝ) : Set (BoxL2Vec a b) :=
  {v | ∃ (u : EuclVec d → EuclVec d) (Du : EuclVec d → EuclMat d)
    (h : IsBoxSolenoidalCore a b u Du), (isBoxSolenoidalCore_iff.mp h).2.2.2.2.2.2.1.toLp u = v}

/-- Definitional unfolding of `boxVelocityCoreSet`. -/
theorem boxVelocityCoreSet_def {d : ℕ} (a b : Fin d → ℝ) :
    boxVelocityCoreSet a b =
      {v | ∃ (u : EuclVec d → EuclVec d) (Du : EuclVec d → EuclMat d)
        (h : IsBoxSolenoidalCore a b u Du),
        (isBoxSolenoidalCore_iff.mp h).2.2.2.2.2.2.1.toLp u = v} := rfl

/-- Closed solenoidal velocity space $H_Q \subset L^2(Q; \mathbb{R}^d)$. -/
noncomputable def boxVelocitySpace {d : ℕ} (a b : Fin d → ℝ) : Submodule ℝ (BoxL2Vec a b) :=
  (Submodule.span ℝ (boxVelocityCoreSet a b)).topologicalClosure

/-- Definitional unfolding of `boxVelocitySpace`. -/
theorem boxVelocitySpace_def {d : ℕ} (a b : Fin d → ℝ) :
    boxVelocitySpace a b = (Submodule.span ℝ (boxVelocityCoreSet a b)).topologicalClosure := rfl

/-- `boxVelocitySpace a b` is a complete real Hilbert space. -/
instance instCompleteSpaceBoxVelocitySpace {d : ℕ} (a b : Fin d → ℝ) :
    CompleteSpace (boxVelocitySpace a b) := by
  rw [boxVelocitySpace_def]
  infer_instance

/-- Set of $L^2$ velocity-gradient graph pairs arising from $\mathcal{D}_\sigma(Q)$. -/
def boxGraphCoreSet {d : ℕ} (a b : Fin d → ℝ) : Set (BoxL2Graph a b) :=
  {p | ∃ (u : EuclVec d → EuclVec d) (Du : EuclVec d → EuclMat d)
    (h : IsBoxSolenoidalCore a b u Du),
    WithLp.toLp 2 ((isBoxSolenoidalCore_iff.mp h).2.2.2.2.2.2.1.toLp u,
      (isBoxSolenoidalCore_iff.mp h).2.2.2.2.2.2.2.toLp Du) = p}

/-- Definitional unfolding of `boxGraphCoreSet`. -/
theorem boxGraphCoreSet_def {d : ℕ} (a b : Fin d → ℝ) :
    boxGraphCoreSet a b =
      {p | ∃ (u : EuclVec d → EuclVec d) (Du : EuclVec d → EuclMat d)
        (h : IsBoxSolenoidalCore a b u Du),
        WithLp.toLp 2 ((isBoxSolenoidalCore_iff.mp h).2.2.2.2.2.2.1.toLp u,
          (isBoxSolenoidalCore_iff.mp h).2.2.2.2.2.2.2.toLp Du) = p} := rfl

/-- Closed solenoidal energy graph space $V_Q \subset L^2(Q; \mathbb{R}^d) \times
L^2(Q; \mathbb{R}^{d \times d})$. -/
noncomputable def boxEnergySpace {d : ℕ} (a b : Fin d → ℝ) : Submodule ℝ (BoxL2Graph a b) :=
  (Submodule.span ℝ (boxGraphCoreSet a b)).topologicalClosure

/-- Definitional unfolding of `boxEnergySpace`. -/
theorem boxEnergySpace_def {d : ℕ} (a b : Fin d → ℝ) :
    boxEnergySpace a b = (Submodule.span ℝ (boxGraphCoreSet a b)).topologicalClosure := rfl

/-- `boxEnergySpace a b` is a complete real Hilbert space. -/
instance instCompleteSpaceBoxEnergySpace {d : ℕ} (a b : Fin d → ℝ) :
    CompleteSpace (boxEnergySpace a b) := by
  rw [boxEnergySpace_def]
  infer_instance

/-! ### 2. Coordinate Projections, Graph Norm, and Weak Identities -/

/-- First-coordinate projection sends `boxEnergySpace a b` into `boxVelocitySpace a b`. -/
theorem fst_mem_boxVelocitySpace {d : ℕ} {a b : Fin d → ℝ}
    {p : BoxL2Graph a b} (hp : p ∈ boxEnergySpace a b) :
    p.fst ∈ boxVelocitySpace a b := by
  let fstL := WithLp.fstL 2 ℝ (BoxL2Vec a b) (BoxL2Mat a b)
  have hspan : Submodule.map (fstL : BoxL2Graph a b →ₗ[ℝ] BoxL2Vec a b)
      (Submodule.span ℝ (boxGraphCoreSet a b)) ≤ boxVelocitySpace a b := by
    rw [Submodule.map_span_le]
    rintro _ ⟨u, Du, h, rfl⟩
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨u, Du, h, rfl⟩)
  have hle : Submodule.span ℝ (boxGraphCoreSet a b) ≤
      (boxVelocitySpace a b).comap (fstL : BoxL2Graph a b →ₗ[ℝ] BoxL2Vec a b) :=
    Submodule.map_le_iff_le_comap.mp hspan
  have hclosed : IsClosed
      (((boxVelocitySpace a b).comap (fstL : BoxL2Graph a b →ₗ[ℝ] BoxL2Vec a b) :
        Submodule ℝ (BoxL2Graph a b)) : Set (BoxL2Graph a b)) :=
    (Submodule.isClosed_topologicalClosure _).preimage fstL.continuous
  exact Submodule.topologicalClosure_minimal _ hle hclosed hp

/-- First-coordinate continuous linear map $J_Q : V_Q \to H_Q$. -/
noncomputable def boxVelocityProj {d : ℕ} (a b : Fin d → ℝ) :
    boxEnergySpace a b →L[ℝ] boxVelocitySpace a b :=
  ((WithLp.fstL 2 ℝ (BoxL2Vec a b) (BoxL2Mat a b)).comp
    (boxEnergySpace a b).subtypeL).codRestrict
    (boxVelocitySpace a b) fun v ↦ fst_mem_boxVelocitySpace v.2

/-- Underlying $L^2(Q; \mathbb{R}^d)$ value of `boxVelocityProj`. -/
@[simp, grind =]
theorem coe_boxVelocityProj_apply {d : ℕ} (a b : Fin d → ℝ) (v : boxEnergySpace a b) :
    (boxVelocityProj a b v : BoxL2Vec a b) = (v : BoxL2Graph a b).fst := rfl

/-- Second-coordinate continuous linear gradient map $G_Q : V_Q \to L^2(Q; \mathbb{R}^{d \times
d})$. -/
noncomputable def boxGradProj {d : ℕ} (a b : Fin d → ℝ) :
    boxEnergySpace a b →L[ℝ] BoxL2Mat a b :=
  (WithLp.sndL 2 ℝ (BoxL2Vec a b) (BoxL2Mat a b)).comp (boxEnergySpace a b).subtypeL

/-- Evaluation of `boxGradProj` agrees with the second graph coordinate. -/
@[simp, grind =]
theorem boxGradProj_apply {d : ℕ} (a b : Fin d → ℝ) (v : boxEnergySpace a b) :
    boxGradProj a b v = (v : BoxL2Graph a b).snd := rfl

/-- Graph inner product identity on $V_Q$:
$\langle v, w \rangle_{V_Q} = \langle J_Q v, J_Q w \rangle_{H_Q} + \langle G_Q v, G_Q w
\rangle_{L^2}$. -/
theorem inner_boxEnergySpace_eq {d : ℕ} (a b : Fin d → ℝ) (v w : boxEnergySpace a b) :
    ⟪v, w⟫_ℝ = ⟪boxVelocityProj a b v, boxVelocityProj a b w⟫_ℝ +
      ⟪boxGradProj a b v, boxGradProj a b w⟫_ℝ := by
  change ⟪(v : BoxL2Graph a b), (w : BoxL2Graph a b)⟫_ℝ =
    ⟪(boxVelocityProj a b v : BoxL2Vec a b), (boxVelocityProj a b w : BoxL2Vec a b)⟫_ℝ +
      ⟪boxGradProj a b v, boxGradProj a b w⟫_ℝ
  simp only [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, coe_boxVelocityProj_apply,
    boxGradProj_apply]

/-- Graph norm identity on $V_Q$:
$\|v\|_{V_Q}^2 = \|J_Q v\|_{H_Q}^2 + \|G_Q v\|_{L^2}^2$. -/
theorem norm_boxEnergySpace_sq {d : ℕ} (a b : Fin d → ℝ) (v : boxEnergySpace a b) :
    ‖v‖ ^ 2 = ‖boxVelocityProj a b v‖ ^ 2 + ‖boxGradProj a b v‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq]
  exact inner_boxEnergySpace_eq a b v v

/-- Pointwise contraction bound $\|J_Q v\|_{H_Q} \le \|v\|_{V_Q}$. -/
theorem norm_boxVelocityProj_apply_le {d : ℕ} (a b : Fin d → ℝ) (v : boxEnergySpace a b) :
    ‖boxVelocityProj a b v‖ ≤ ‖v‖ := by
  have hsq : ‖boxVelocityProj a b v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [norm_boxEnergySpace_sq]
    linarith [sq_nonneg ‖boxGradProj a b v‖]
  exact le_of_sq_le_sq hsq (norm_nonneg v)

/-- Pointwise contraction bound $\|G_Q v\|_{L^2} \le \|v\|_{V_Q}$. -/
theorem norm_boxGradProj_apply_le {d : ℕ} (a b : Fin d → ℝ) (v : boxEnergySpace a b) :
    ‖boxGradProj a b v‖ ≤ ‖v‖ := by
  have hsq : ‖boxGradProj a b v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [norm_boxEnergySpace_sq]
    linarith [sq_nonneg ‖boxVelocityProj a b v‖]
  exact le_of_sq_le_sq hsq (norm_nonneg v)

/-- Operator contraction bound $\|J_Q\| \le 1$. -/
theorem norm_boxVelocityProj_le {d : ℕ} (a b : Fin d → ℝ) :
    ‖boxVelocityProj a b‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    simpa only [one_mul] using norm_boxVelocityProj_apply_le a b v

/-- Operator contraction bound $\|G_Q\| \le 1$. -/
theorem norm_boxGradProj_le {d : ℕ} (a b : Fin d → ℝ) :
    ‖boxGradProj a b‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    simpa only [one_mul] using norm_boxGradProj_apply_le a b v

/-- The coordinate map $J_Q : V_Q \to H_Q$ has dense range. -/
theorem denseRange_boxVelocityProj {d : ℕ} (a b : Fin d → ℝ) :
    DenseRange (boxVelocityProj a b) := by
  rw [denseRange_iff_closure_range]
  apply Set.Subset.antisymm (Set.subset_univ _)
  intro y _
  have hy : (y : BoxL2Vec a b) ∈ closure ((Submodule.span ℝ (boxVelocityCoreSet a b) :
      Submodule ℝ (BoxL2Vec a b)) : Set (BoxL2Vec a b)) := by
    rw [← Submodule.topologicalClosure_coe]
    exact y.2
  rw [Metric.mem_closure_iff] at hy ⊢
  intro ε hε
  obtain ⟨z, hz_span, hdist⟩ := hy ε hε
  have hz_range : ∃ v : boxEnergySpace a b, (boxVelocityProj a b v : BoxL2Vec a b) = z := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz_span
    · rintro _ ⟨u, Du, h, rfl⟩
      refine ⟨⟨WithLp.toLp 2 ((IsBoxSolenoidalCore.memLp_vel h).toLp u,
          (IsBoxSolenoidalCore.memLp_grad h).toLp Du),
        Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨u, Du, h, rfl⟩)⟩, rfl⟩
    · exact ⟨0, by simp⟩
    · rintro z₁ z₂ _ _ ⟨v₁, rfl⟩ ⟨v₂, rfl⟩
      exact ⟨v₁ + v₂, by simp⟩
    · rintro c z₁ _ ⟨v₁, rfl⟩
      exact ⟨c • v₁, by simp⟩
  obtain ⟨v, hv⟩ := hz_range
  refine ⟨boxVelocityProj a b v, Set.mem_range_self v, ?_⟩
  simpa [Subtype.dist_eq, hv] using hdist

private theorem ae_mem_boxInterior_boxMeasure {d : ℕ} (a b : Fin d → ℝ) :
    ∀ᵐ x ∂(boxMeasure a b), x ∈ boxInterior a b := by
  rw [ae_iff, boxMeasure_def, Measure.restrict_apply' (measurableSet_boxIcc a b)]
  have hdiff : {x : EuclVec d | x ∉ boxInterior a b} ∩ boxIcc a b =
      boxIcc a b \ boxInterior a b := by
    ext x
    simp [and_comm]
  rw [hdiff]
  exact volume_boxIcc_diff_boxInterior a b

private theorem hasCompactSupport_fderiv_single {d : ℕ} {g : EuclVec d → ℝ}
    (hgc : HasCompactSupport g) (j : Fin d) :
    HasCompactSupport (fun x ↦ fderiv ℝ g x (EuclideanSpace.single j 1)) := by
  let ev : (EuclVec d →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)
  exact (hgc.fderiv ℝ).comp_left (map_zero ev)

private noncomputable def boxScalarTestForm {d : ℕ} (a b : Fin d → ℝ)
    (g : EuclVec d → ℝ) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (i j : Fin d) : BoxL2Graph a b →L[ℝ] ℝ :=
  let dg_j : EuclVec d → ℝ := fun x ↦ fderiv ℝ g x (EuclideanSpace.single j 1)
  have hdg_cont : Continuous dg_j :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).continuous.comp
      (hg.continuous_fderiv (by simp))
  let gLp : Lp ℝ 2 (boxMeasure a b) :=
    (hg.continuous.memLp_of_hasCompactSupport hgc).toLp g
  let dgLp : Lp ℝ 2 (boxMeasure a b) :=
    (hdg_cont.memLp_of_hasCompactSupport (hasCompactSupport_fderiv_single hgc j)).toLp dg_j
  let pMat : EuclMat d →L[ℝ] ℝ := EuclideanSpace.proj (i, j)
  let pVec : EuclVec d →L[ℝ] ℝ := EuclideanSpace.proj i
  ((innerSL ℝ gLp).comp (pMat.compLpL 2 (boxMeasure a b))).comp
    (WithLp.sndL 2 ℝ (BoxL2Vec a b) (BoxL2Mat a b)) +
  ((innerSL ℝ dgLp).comp (pVec.compLpL 2 (boxMeasure a b))).comp
    (WithLp.fstL 2 ℝ (BoxL2Vec a b) (BoxL2Mat a b))

private theorem boxScalarTestForm_apply {d : ℕ} (a b : Fin d → ℝ)
    (g : EuclVec d → ℝ) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (i j : Fin d) (p : BoxL2Graph a b) :
    boxScalarTestForm a b g hg hgc i j p =
      (∫ x in boxIcc a b, (p.snd x) (i, j) * g x) +
        (∫ x in boxIcc a b, (p.fst x) i * (fderiv ℝ g x (EuclideanSpace.single j 1))) := by
  let dg_j : EuclVec d → ℝ := fun x ↦ fderiv ℝ g x (EuclideanSpace.single j 1)
  have hdg_cont : Continuous dg_j :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).continuous.comp
      (hg.continuous_fderiv (by simp))
  have hg_mem : MemLp g 2 (boxMeasure a b) := hg.continuous.memLp_of_hasCompactSupport hgc
  have hdg_mem : MemLp dg_j 2 (boxMeasure a b) :=
    hdg_cont.memLp_of_hasCompactSupport (hasCompactSupport_fderiv_single hgc j)
  let pMat : EuclMat d →L[ℝ] ℝ := EuclideanSpace.proj (i, j)
  let pVec : EuclVec d →L[ℝ] ℝ := EuclideanSpace.proj i
  change (∫ x, ⟪hg_mem.toLp g x, (pMat.compLpL 2 (boxMeasure a b) p.snd) x⟫_ℝ ∂(boxMeasure a b)) +
      (∫ x, ⟪hdg_mem.toLp dg_j x, (pVec.compLpL 2 (boxMeasure a b) p.fst) x⟫_ℝ
        ∂(boxMeasure a b)) =
    (∫ x, (p.snd x) (i, j) * g x ∂(boxMeasure a b)) +
      (∫ x, (p.fst x) i * (fderiv ℝ g x (EuclideanSpace.single j 1)) ∂(boxMeasure a b))
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [hg_mem.coeFn_toLp, pMat.coeFn_compLpL p.snd] with x hx1 hx2
    simp only [hx1, hx2, pMat, EuclideanSpace.coe_proj, RCLike.inner_apply, conj_trivial]
  · refine integral_congr_ae ?_
    filter_upwards [hdg_mem.coeFn_toLp, pVec.coeFn_compLpL p.fst] with x hx1 hx2
    simp only [hx1, hx2, pVec, dg_j, EuclideanSpace.coe_proj, RCLike.inner_apply, conj_trivial]

private theorem boxScalarTestForm_eq_zero_on_core {d : ℕ} [NeZero d] (a b : Fin d → ℝ)
    (g : EuclVec d → ℝ) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (i j : Fin d) {u : EuclVec d → EuclVec d} {Du : EuclVec d → EuclMat d}
    (hcore : IsBoxSolenoidalCore a b u Du) :
    boxScalarTestForm a b g hg hgc i j
      (WithLp.toLp 2 ((IsBoxSolenoidalCore.memLp_vel hcore).toLp u,
        (IsBoxSolenoidalCore.memLp_grad hcore).toLp Du)) = 0 := by
  rw [boxScalarTestForm_apply]
  obtain ⟨hu_c1, _, _, hDu_int, hu_face, _, hu_lp, hDu_lp⟩ := isBoxSolenoidalCore_iff.mp hcore
  let ej : EuclVec d := EuclideanSpace.single j 1
  let U : EuclVec d → EuclVec d := fun _ ↦ ej
  let DU : EuclVec d → EuclVec d →L[ℝ] EuclVec d := fun _ ↦ 0
  let fProd : EuclVec d → ℝ := fun x ↦ u x i * g x
  let DfProd : EuclVec d → EuclVec d →L[ℝ] ℝ := fun x ↦
    ((EuclideanSpace.proj i).comp (fderiv ℝ u x)).smulRight (g x) +
      (u x i) • fderiv ℝ g x
  have h1_ne : (1 : WithTop ℕ∞) ≠ 0 := one_ne_zero
  have hfProd_cont : Continuous fProd :=
    ((EuclideanSpace.proj i).continuous.comp hu_c1.continuous).mul hg.continuous
  have hfProd_diff : ∀ x ∈ boxInterior a b, HasFDerivAt fProd (DfProd x) x := by
    intro x _
    have hui : HasFDerivAt (fun y ↦ u y i)
        ((EuclideanSpace.proj i).comp (fderiv ℝ u x)) x :=
      ((EuclideanSpace.proj i : StrongDual ℝ (EuclVec d)).hasFDerivAt).comp x
        ((hu_c1.differentiable h1_ne x).hasFDerivAt)
    refine (hui.mul ((hg.differentiable (by simp) x).hasFDerivAt)).congr_fderiv ?_
    ext v
    simp only [DfProd, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, EuclideanSpace.coe_proj, smul_eq_mul]
    ring
  have hfProd_face : ∀ x ∈ boxFaces a b, fProd x = 0 := fun x hx ↦ by simp [fProd, hu_face x hx]
  have hfd_u : Continuous (fderiv ℝ u) := hu_c1.continuous_fderiv h1_ne
  have hfd_g : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
  have hterm1_cont : Continuous (fun x ↦ (fderiv ℝ u x ej) i * g x) :=
    ((EuclideanSpace.proj i).continuous.comp
      ((ContinuousLinearMap.apply ℝ (EuclVec d) ej).continuous.comp hfd_u)).mul hg.continuous
  have hterm2_cont : Continuous (fun x ↦ u x i * fderiv ℝ g x ej) :=
    ((EuclideanSpace.proj i).continuous.comp hu_c1.continuous).mul
      ((ContinuousLinearMap.apply ℝ ℝ ej).continuous.comp hfd_g)
  have hDf_split : ∀ x : EuclVec d,
      DfProd x (U x) = (fderiv ℝ u x ej) i * g x + u x i * fderiv ℝ g x ej := fun x ↦ by
    simp [DfProd, U, mul_comm]
  have hterm1_int : IntegrableOn (fun x ↦ (fderiv ℝ u x ej) i * g x) (boxIcc a b) :=
    hterm1_cont.continuousOn.integrableOn_compact (isCompact_boxIcc a b)
  have hterm2_int : IntegrableOn (fun x ↦ u x i * fderiv ℝ g x ej) (boxIcc a b) :=
    hterm2_cont.continuousOn.integrableOn_compact (isCompact_boxIcc a b)
  have h_int_df : IntegrableOn (fun x ↦ DfProd x (U x)) (boxIcc a b) :=
    ((hterm1_cont.add hterm2_cont).congr fun x ↦ (hDf_split x).symm).continuousOn
      |>.integrableOn_compact (isCompact_boxIcc a b)
  have h_div_zero : ∀ x : EuclVec d, fProd x * divergenceAt (DU x) = 0 := fun x ↦ by
    simp [DU]
  have h_int_div : IntegrableOn (fun x ↦ fProd x * divergenceAt (DU x)) (boxIcc a b) := by
    simp only [h_div_zero]
    exact integrableOn_zero
  have hibp := integral_fderiv_apply_eq_neg_integral_mul_divergence a b U fProd DU DfProd
    continuousOn_const hfProd_cont.continuousOn (fun x _ ↦ hasFDerivAt_const ej x)
    hfProd_diff hfProd_face h_int_df h_int_div
  simp only [h_div_zero, integral_zero, neg_zero, hDf_split] at hibp
  rw [integral_add hterm1_int hterm2_int] at hibp
  have h1_eq : (∫ x in boxIcc a b, ((hDu_lp.toLp Du) x) (i, j) * g x) =
      ∫ x in boxIcc a b, (fderiv ℝ u x ej) i * g x := by
    change (∫ x, ((hDu_lp.toLp Du) x) (i, j) * g x ∂(boxMeasure a b)) =
      ∫ x, (fderiv ℝ u x ej) i * g x ∂(boxMeasure a b)
    refine integral_congr_ae ?_
    filter_upwards [hDu_lp.coeFn_toLp, ae_mem_boxInterior_boxMeasure a b] with x hxDu hx_int
    rw [hxDu, ← hDu_int x hx_int, jacobianMatrix_apply]
  have h2_eq : (∫ x in boxIcc a b, ((hu_lp.toLp u) x) i * fderiv ℝ g x ej) =
      ∫ x in boxIcc a b, u x i * fderiv ℝ g x ej := by
    change (∫ x, ((hu_lp.toLp u) x) i * fderiv ℝ g x ej ∂(boxMeasure a b)) =
      ∫ x, u x i * fderiv ℝ g x ej ∂(boxMeasure a b)
    refine integral_congr_ae ?_
    filter_upwards [hu_lp.coeFn_toLp] with x hxu
    rw [hxu]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  change (∫ x in boxIcc a b, ((hDu_lp.toLp Du) x) (i, j) * g x) +
      (∫ x in boxIcc a b, ((hu_lp.toLp u) x) i * fderiv ℝ g x ej) = 0
  rw [h1_eq, h2_eq]
  exact hibp

/-- Weak partial derivative identity on $V_Q$: for every $v \in V_Q$,
$g \in C_c^\infty(\mathbb{R}^d)$, and indices $i, j$,
$\langle (G_Q v)_{ij}, g \rangle_{L^2(Q)} + \langle (J_Q v)_i, \partial_j g \rangle_{L^2(Q)} = 0$.
-/
theorem integral_boxGradProj_mul_add_boxVelocityProj_fderiv_eq_zero {d : ℕ} [NeZero d]
    (a b : Fin d → ℝ) (v : boxEnergySpace a b)
    (g : EuclVec d → ℝ) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (i j : Fin d) :
    (∫ x in boxIcc a b, (boxGradProj a b v x) (i, j) * g x) +
      (∫ x in boxIcc a b,
        (boxVelocityProj a b v : BoxL2Vec a b) x i *
          (fderiv ℝ g x (EuclideanSpace.single j 1))) = 0 := by
  let L := boxScalarTestForm a b g hg hgc i j
  have hker : boxEnergySpace a b ≤ LinearMap.ker (L : BoxL2Graph a b →ₗ[ℝ] ℝ) := by
    refine Submodule.topologicalClosure_minimal _ ?_
      (isClosed_singleton.preimage L.continuous)
    rw [Submodule.span_le]
    rintro _ ⟨u, Du, h, rfl⟩
    exact boxScalarTestForm_eq_zero_on_core a b g hg hgc i j h
  have hv0 : L (v : BoxL2Graph a b) = 0 := hker v.2
  rw [boxScalarTestForm_apply] at hv0
  simpa only [coe_boxVelocityProj_apply, boxGradProj_apply] using hv0

/-- First-coordinate projection $J_Q : V_Q \to H_Q$ is injective. -/
theorem injective_boxVelocityProj {d : ℕ} [NeZero d] (a b : Fin d → ℝ) :
    Function.Injective (boxVelocityProj a b) := by
  intro v₁ v₂ hv_eq
  suffices h0 : ∀ v : boxEnergySpace a b, boxVelocityProj a b v = 0 → v = 0 by
    have hsub : boxVelocityProj a b (v₁ - v₂) = 0 := by
      rw [map_sub, hv_eq, sub_self]
    exact sub_eq_zero.mp (h0 (v₁ - v₂) hsub)
  intro v hv
  have hv_fst : ((v : BoxL2Graph a b).fst : BoxL2Vec a b) = 0 := congrArg Subtype.val hv
  have hv_snd : (v : BoxL2Graph a b).snd = 0 := by
    have h_entry_ae : ∀ p : Fin d × Fin d,
        ∀ᵐ x ∂(boxMeasure a b), (boxGradProj a b v x) p = 0 := by
      rintro ⟨i, j⟩
      let pMat : EuclMat d →L[ℝ] ℝ := EuclideanSpace.proj (i, j)
      have hf_lp : MemLp (fun x ↦ (boxGradProj a b v x) (i, j)) 2 (boxMeasure a b) :=
        pMat.comp_memLp (boxGradProj a b v)
      have hf_int : Integrable (fun x ↦ (boxGradProj a b v x) (i, j)) (boxMeasure a b) :=
        hf_lp.integrable one_le_two
      refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hf_int.locallyIntegrable
        fun g hg hgc ↦ ?_
      have hweak := integral_boxGradProj_mul_add_boxVelocityProj_fderiv_eq_zero
        a b v g hg hgc i j
      have hvel_zero : (∫ x in boxIcc a b,
          (boxVelocityProj a b v : BoxL2Vec a b) x i *
            (fderiv ℝ g x (EuclideanSpace.single j 1))) = 0 := by
        change (∫ x, (boxVelocityProj a b v : BoxL2Vec a b) x i *
            (fderiv ℝ g x (EuclideanSpace.single j 1)) ∂(boxMeasure a b)) = 0
        have hv_zero_ae : ∀ᵐ x ∂(boxMeasure a b),
            (boxVelocityProj a b v : BoxL2Vec a b) x = 0 := by
          rw [coe_boxVelocityProj_apply, hv_fst]
          exact Lp.coeFn_zero (EuclVec d) 2 (boxMeasure a b)
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hv_zero_ae] with x hx
        rw [Pi.zero_apply, hx]
        simp
      rw [hvel_zero, add_zero] at hweak
      change (∫ x, (boxGradProj a b v x) (i, j) * g x ∂(boxMeasure a b)) = 0 at hweak
      change (∫ x, g x * (boxGradProj a b v x) (i, j) ∂(boxMeasure a b)) = 0
      rw [← hweak]
      refine integral_congr_ae ?_
      filter_upwards with x
      ring
    have hall_ae : ∀ᵐ x ∂(boxMeasure a b), boxGradProj a b v x = 0 := by
      rw [← Filter.eventually_all] at h_entry_ae
      filter_upwards [h_entry_ae] with x hx
      ext p
      exact hx p
    apply Lp.ext
    filter_upwards [hall_ae, Lp.coeFn_zero (EuclMat d) 2 (boxMeasure a b)] with x hx hz
    rw [boxGradProj_apply] at hx
    rw [hx, hz, Pi.zero_apply]
  ext : 1
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ (BoxL2Vec a b) (BoxL2Mat a b)).injective
  ext1 <;> simp [hv_fst, hv_snd]

/-- Continuous linear map sending $L^2(Q; \mathbb{R}^{d \times d})$ to $L^2(Q; \mathbb{R})$ via
matrix trace. -/
noncomputable def boxMatrixTraceL2 {d : ℕ} (a b : Fin d → ℝ) :
    BoxL2Mat a b →L[ℝ] Lp ℝ 2 (boxMeasure a b) :=
  (matrixTraceCLM d).compLpL 2 (boxMeasure a b)

/-- For every $v \in V_Q$, the matrix trace of $G_Q v$ vanishes in $L^2(Q)$. -/
@[grind =]
theorem boxMatrixTraceL2_boxGradProj_eq_zero {d : ℕ} (a b : Fin d → ℝ)
    (v : boxEnergySpace a b) :
    boxMatrixTraceL2 a b (boxGradProj a b v) = 0 := by
  let T : BoxL2Graph a b →L[ℝ] Lp ℝ 2 (boxMeasure a b) :=
    (boxMatrixTraceL2 a b).comp (WithLp.sndL 2 ℝ (BoxL2Vec a b) (BoxL2Mat a b))
  have hker : boxEnergySpace a b ≤
      LinearMap.ker (T : BoxL2Graph a b →ₗ[ℝ] Lp ℝ 2 (boxMeasure a b)) := by
    refine Submodule.topologicalClosure_minimal _ ?_
      (isClosed_singleton.preimage T.continuous)
    rw [Submodule.span_le]
    rintro _ ⟨u, Du, h, rfl⟩
    have htr := (isBoxSolenoidalCore_iff.mp h).2.2.2.2.2.1
    let hDu_lp := IsBoxSolenoidalCore.memLp_grad h
    change (matrixTraceCLM d).compLpL 2 (boxMeasure a b) (hDu_lp.toLp Du) = 0
    apply Lp.ext
    have hae_box : ∀ᵐ x ∂(boxMeasure a b), x ∈ boxIcc a b :=
      ae_restrict_mem (measurableSet_boxIcc a b)
    filter_upwards [(matrixTraceCLM d).coeFn_compLpL (hDu_lp.toLp Du),
      hDu_lp.coeFn_toLp, hae_box,
      Lp.coeFn_zero ℝ 2 (boxMeasure a b)] with x hx1 hx2 hxQ hx0
    rw [hx1, hx2, matrixTraceCLM_apply, htr x hxQ, hx0, Pi.zero_apply]
  have hv_mem : (v : BoxL2Graph a b) ∈
      LinearMap.ker (T : BoxL2Graph a b →ₗ[ℝ] Lp ℝ 2 (boxMeasure a b)) := hker v.2
  exact hv_mem

/-- For every $v \in V_Q$, $\mathrm{tr}(G_Q v) = 0$ almost everywhere on $Q$. -/
theorem ae_matrixTrace_boxGradProj_eq_zero {d : ℕ} (a b : Fin d → ℝ)
    (v : boxEnergySpace a b) :
    ∀ᵐ x ∂(boxMeasure a b), matrixTrace (boxGradProj a b v x) = 0 := by
  have hzero : (matrixTraceCLM d).compLpL 2 (boxMeasure a b) (boxGradProj a b v) = 0 :=
    boxMatrixTraceL2_boxGradProj_eq_zero a b v
  filter_upwards [(matrixTraceCLM d).coeFn_compLpL (boxGradProj a b v),
    Lp.coeFn_zero ℝ 2 (boxMeasure a b)] with x hx1 hx0
  rw [hzero] at hx1
  rw [← matrixTraceCLM_apply, ← hx1, hx0, Pi.zero_apply]

/-- Weak divergence-free identity on $V_Q$: for every $v \in V_Q$ and
$g \in C_c^\infty(\mathbb{R}^d)$, $\int_Q \sum_{i=1}^d (J_Q v)_i(x)\,\partial_i g(x)\,dx = 0$. -/
theorem integral_sum_boxVelocityProj_fderiv_eq_zero {d : ℕ} [NeZero d]
    (a b : Fin d → ℝ) (v : boxEnergySpace a b)
    (g : EuclVec d → ℝ) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    (∫ x in boxIcc a b,
      ∑ i : Fin d, (boxVelocityProj a b v : BoxL2Vec a b) x i *
        (fderiv ℝ g x (EuclideanSpace.single i 1))) = 0 := by
  have h_sum_zero : (∑ i : Fin d,
      ((∫ x in boxIcc a b, (boxGradProj a b v x) (i, i) * g x) +
        (∫ x in boxIcc a b,
          (boxVelocityProj a b v : BoxL2Vec a b) x i *
            (fderiv ℝ g x (EuclideanSpace.single i 1))))) = 0 :=
    Finset.sum_eq_zero fun i _ ↦
      integral_boxGradProj_mul_add_boxVelocityProj_fderiv_eq_zero a b v g hg hgc i i
  rw [Finset.sum_add_distrib] at h_sum_zero
  have hg_mem : MemLp g 2 (boxMeasure a b) := hg.continuous.memLp_of_hasCompactSupport hgc
  have h_int_grad : ∀ i : Fin d,
      Integrable (fun x ↦ (boxGradProj a b v x) (i, i) * g x) (boxMeasure a b) := by
    intro i
    let pMat : EuclMat d →L[ℝ] ℝ := EuclideanSpace.proj (i, i)
    have hi_mem : MemLp (fun x ↦ (boxGradProj a b v x) (i, i)) 2 (boxMeasure a b) :=
      pMat.comp_memLp (boxGradProj a b v)
    exact (hg_mem.integrable_mul hi_mem).congr (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  have h_int_vel : ∀ i : Fin d,
      Integrable (fun x ↦ (boxVelocityProj a b v : BoxL2Vec a b) x i *
        (fderiv ℝ g x (EuclideanSpace.single i 1))) (boxMeasure a b) := by
    intro i
    let pVec : EuclVec d →L[ℝ] ℝ := EuclideanSpace.proj i
    have hvi_mem : MemLp (fun x ↦ (boxVelocityProj a b v : BoxL2Vec a b) x i) 2 (boxMeasure a b) :=
      pVec.comp_memLp (boxVelocityProj a b v : BoxL2Vec a b)
    have hdg_cont : Continuous (fun x ↦ fderiv ℝ g x (EuclideanSpace.single i 1)) :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp
        (hg.continuous_fderiv (by simp))
    have hdg_mem : MemLp (fun x ↦ fderiv ℝ g x (EuclideanSpace.single i 1)) 2 (boxMeasure a b) :=
      hdg_cont.memLp_of_hasCompactSupport (hasCompactSupport_fderiv_single hgc i)
    exact hvi_mem.integrable_mul hdg_mem
  have h_grad_sum : (∑ i : Fin d, ∫ x in boxIcc a b, (boxGradProj a b v x) (i, i) * g x) = 0 := by
    change (∑ i : Fin d, ∫ x, (boxGradProj a b v x) (i, i) * g x ∂(boxMeasure a b)) = 0
    rw [← integral_finsetSum Finset.univ fun i _ ↦ h_int_grad i]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_matrixTrace_boxGradProj_eq_zero a b v] with x hx
    rw [Pi.zero_apply, ← Finset.sum_mul, ← matrixTrace_def, hx, zero_mul]
  have h_vel_sum : (∑ i : Fin d, ∫ x in boxIcc a b,
      (boxVelocityProj a b v : BoxL2Vec a b) x i *
        (fderiv ℝ g x (EuclideanSpace.single i 1))) =
      ∫ x in boxIcc a b, ∑ i : Fin d, (boxVelocityProj a b v : BoxL2Vec a b) x i *
        (fderiv ℝ g x (EuclideanSpace.single i 1)) := by
    change (∑ i : Fin d, ∫ x, (boxVelocityProj a b v : BoxL2Vec a b) x i *
        (fderiv ℝ g x (EuclideanSpace.single i 1)) ∂(boxMeasure a b)) =
      ∫ x, ∑ i : Fin d, (boxVelocityProj a b v : BoxL2Vec a b) x i *
        (fderiv ℝ g x (EuclideanSpace.single i 1)) ∂(boxMeasure a b)
    exact (integral_finsetSum Finset.univ fun i _ ↦ h_int_vel i).symm
  rw [h_grad_sum, zero_add, h_vel_sum] at h_sum_zero
  exact h_sum_zero

/-! ### 3. Diffusion Form, Pivot Pairing, and Finite-Dimensional Galerkin Lifts -/

/-- Continuous bilinear gradient diffusion form $A_Q(v, w) := \langle G_Q v, G_Q w \rangle_{L^2}$
on $V_Q$. -/
noncomputable def boxDiffusionForm {d : ℕ} (a b : Fin d → ℝ) :
    boxEnergySpace a b →L[ℝ] boxEnergySpace a b →L[ℝ] ℝ :=
  (innerSL ℝ (E := BoxL2Mat a b)).bilinearComp (boxGradProj a b) (boxGradProj a b)

/-- Evaluation of `boxDiffusionForm`. -/
@[simp, grind =]
theorem boxDiffusionForm_apply {d : ℕ} (a b : Fin d → ℝ) (v w : boxEnergySpace a b) :
    boxDiffusionForm a b v w = ⟪boxGradProj a b v, boxGradProj a b w⟫_ℝ := by
  simp [boxDiffusionForm]

/-- Cauchy-Schwarz bound $|A_Q(v, w)| \le \|v\|_{V_Q} \|w\|_{V_Q}$ on $V_Q$. -/
theorem abs_boxDiffusionForm_le {d : ℕ} (a b : Fin d → ℝ) (v w : boxEnergySpace a b) :
    |boxDiffusionForm a b v w| ≤ ‖v‖ * ‖w‖ := by
  rw [boxDiffusionForm_apply]
  calc
    |⟪boxGradProj a b v, boxGradProj a b w⟫_ℝ|
        ≤ ‖boxGradProj a b v‖ * ‖boxGradProj a b w‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖v‖ * ‖w‖ := mul_le_mul (norm_boxGradProj_apply_le a b v)
        (norm_boxGradProj_apply_le a b w) (norm_nonneg _) (norm_nonneg _)

/-- Coercivity on gradients: $A_Q(v, v) = \|G_Q v\|_{L^2}^2$. -/
@[grind =]
theorem boxDiffusionForm_self {d : ℕ} (a b : Fin d → ℝ) (v : boxEnergySpace a b) :
    boxDiffusionForm a b v v = ‖boxGradProj a b v‖ ^ 2 := by
  rw [boxDiffusionForm_apply, real_inner_self_eq_norm_sq]

/-- Nonnegativity of the diffusion form: $0 \le A_Q(v, v)$. -/
theorem boxDiffusionForm_self_nonneg {d : ℕ} (a b : Fin d → ℝ) (v : boxEnergySpace a b) :
    0 ≤ boxDiffusionForm a b v v := by
  rw [boxDiffusionForm_self]
  exact sq_nonneg _

/-- Continuous linear pivot pairing $\iota_Q : H_Q \to V_Q'$ defined by
$(\iota_Q h)(v) = \langle h, J_Q v \rangle_{H_Q}$. -/
noncomputable def boxPivotMap {d : ℕ} (a b : Fin d → ℝ) :
    boxVelocitySpace a b →L[ℝ] StrongDual ℝ (boxEnergySpace a b) :=
  (innerSL ℝ (E := boxVelocitySpace a b)).bilinearComp
    (ContinuousLinearMap.id ℝ (boxVelocitySpace a b)) (boxVelocityProj a b)

/-- Evaluation of `boxPivotMap` on $h \in H_Q$ and $v \in V_Q$. -/
@[simp, grind =]
theorem boxPivotMap_apply {d : ℕ} (a b : Fin d → ℝ)
    (h : boxVelocitySpace a b) (v : boxEnergySpace a b) :
    boxPivotMap a b h v = ⟪h, boxVelocityProj a b v⟫_ℝ := by
  simp [boxPivotMap]

/-- Pointwise dual pairing bound $|(\iota_Q h)(v)| \le \|h\|_{H_Q} \|v\|_{V_Q}$. -/
theorem abs_boxPivotMap_apply_le {d : ℕ} (a b : Fin d → ℝ)
    (h : boxVelocitySpace a b) (v : boxEnergySpace a b) :
    |boxPivotMap a b h v| ≤ ‖h‖ * ‖v‖ := by
  rw [boxPivotMap_apply]
  calc
    |⟪h, boxVelocityProj a b v⟫_ℝ|
        ≤ ‖h‖ * ‖boxVelocityProj a b v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖h‖ * ‖v‖ :=
      mul_le_mul_of_nonneg_left (norm_boxVelocityProj_apply_le a b v) (norm_nonneg h)

/-- Dual operator norm bound $\|\iota_Q h\|_{V_Q'} \le \|h\|_{H_Q}$. -/
theorem norm_boxPivotMap_apply_le {d : ℕ} (a b : Fin d → ℝ) (h : boxVelocitySpace a b) :
    ‖boxPivotMap a b h‖ ≤ ‖h‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg h) fun v ↦
    abs_boxPivotMap_apply_le a b h v

/-- The pivot map $\iota_Q : H_Q \to V_Q'$ is injective (by density of $J_Q(V_Q)$ in $H_Q$). -/
theorem injective_boxPivotMap {d : ℕ} (a b : Fin d → ℝ) :
    Function.Injective (boxPivotMap a b) := by
  intro h₁ h₂ hh_eq
  suffices h0 : ∀ h : boxVelocitySpace a b, boxPivotMap a b h = 0 → h = 0 by
    have hsub : boxPivotMap a b (h₁ - h₂) = 0 := by
      rw [map_sub, hh_eq, sub_self]
    exact sub_eq_zero.mp (h0 (h₁ - h₂) hsub)
  intro h hh
  have h_orth : Set.range (boxVelocityProj a b) ⊆ {y : boxVelocitySpace a b | ⟪h, y⟫_ℝ = 0} := by
    rintro _ ⟨v, rfl⟩
    change ⟪h, boxVelocityProj a b v⟫_ℝ = 0
    rw [← boxPivotMap_apply, hh, zero_apply]
  have h_all : ∀ y : boxVelocitySpace a b, ⟪h, y⟫_ℝ = 0 := fun y ↦
    closure_minimal h_orth (isClosed_eq (innerSL ℝ h).continuous continuous_const)
      (denseRange_boxVelocityProj a b y)
  exact inner_self_eq_zero.mp (h_all h)

/-- Continuous linear lift $W \to V_Q$ from a finite-dimensional real Hilbert space $W$ whose
linear field and derivative maps $(\mathcal{E}, D\mathcal{E})$ take values in
$\mathcal{D}_\sigma(Q)$. -/
noncomputable def boxSolenoidalCoreLift {d : ℕ}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (a b : Fin d → ℝ)
    (ℰ : W →ₗ[ℝ] (EuclVec d → EuclVec d))
    (Dℰ : W →ₗ[ℝ] (EuclVec d → EuclMat d))
    (hcore : ∀ w : W, IsBoxSolenoidalCore a b (ℰ w) (Dℰ w)) :
    W →L[ℝ] boxEnergySpace a b :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦
        ⟨WithLp.toLp 2 ((IsBoxSolenoidalCore.memLp_vel (hcore w)).toLp (ℰ w),
            (IsBoxSolenoidalCore.memLp_grad (hcore w)).toLp (Dℰ w)),
          Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨ℰ w, Dℰ w, hcore w, rfl⟩)⟩
      map_add' := fun w₁ w₂ ↦ by
        apply Subtype.ext
        apply (WithLp.prodContinuousLinearEquiv 2 ℝ (BoxL2Vec a b) (BoxL2Mat a b)).injective
        ext1
        · let h12 := IsBoxSolenoidalCore.memLp_vel (hcore (w₁ + w₂))
          let h1 := IsBoxSolenoidalCore.memLp_vel (hcore w₁)
          let h2 := IsBoxSolenoidalCore.memLp_vel (hcore w₂)
          change h12.toLp (ℰ (w₁ + w₂)) = h1.toLp (ℰ w₁) + h2.toLp (ℰ w₂)
          apply Lp.ext
          filter_upwards [h12.coeFn_toLp, Lp.coeFn_add (h1.toLp (ℰ w₁)) (h2.toLp (ℰ w₂)),
            h1.coeFn_toLp, h2.coeFn_toLp] with x hx12 hx_add hx1 hx2
          rw [hx12, hx_add, Pi.add_apply, hx1, hx2, map_add, Pi.add_apply]
        · let h12 := IsBoxSolenoidalCore.memLp_grad (hcore (w₁ + w₂))
          let h1 := IsBoxSolenoidalCore.memLp_grad (hcore w₁)
          let h2 := IsBoxSolenoidalCore.memLp_grad (hcore w₂)
          change h12.toLp (Dℰ (w₁ + w₂)) = h1.toLp (Dℰ w₁) + h2.toLp (Dℰ w₂)
          apply Lp.ext
          filter_upwards [h12.coeFn_toLp, Lp.coeFn_add (h1.toLp (Dℰ w₁)) (h2.toLp (Dℰ w₂)),
            h1.coeFn_toLp, h2.coeFn_toLp] with x hx12 hx_add hx1 hx2
          rw [hx12, hx_add, Pi.add_apply, hx1, hx2, map_add, Pi.add_apply]
      map_smul' := fun c w ↦ by
        apply Subtype.ext
        apply (WithLp.prodContinuousLinearEquiv 2 ℝ (BoxL2Vec a b) (BoxL2Mat a b)).injective
        ext1
        · let hcw := IsBoxSolenoidalCore.memLp_vel (hcore (c • w))
          let hw := IsBoxSolenoidalCore.memLp_vel (hcore w)
          change hcw.toLp (ℰ (c • w)) = c • hw.toLp (ℰ w)
          apply Lp.ext
          filter_upwards [hcw.coeFn_toLp, Lp.coeFn_smul c (hw.toLp (ℰ w)),
            hw.coeFn_toLp] with x hxc hx_smul hx
          rw [hxc, hx_smul, Pi.smul_apply, hx, map_smul, Pi.smul_apply]
        · let hcw := IsBoxSolenoidalCore.memLp_grad (hcore (c • w))
          let hw := IsBoxSolenoidalCore.memLp_grad (hcore w)
          change hcw.toLp (Dℰ (c • w)) = c • hw.toLp (Dℰ w)
          apply Lp.ext
          filter_upwards [hcw.coeFn_toLp, Lp.coeFn_smul c (hw.toLp (Dℰ w)),
            hw.coeFn_toLp] with x hxc hx_smul hx
          rw [hxc, hx_smul, Pi.smul_apply, hx, map_smul, Pi.smul_apply] }

/-- Velocity coordinate of `boxSolenoidalCoreLift` represents `ℰ w` almost everywhere on $Q$. -/
theorem ae_boxVelocityProj_boxSolenoidalCoreLift {d : ℕ}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (a b : Fin d → ℝ)
    (ℰ : W →ₗ[ℝ] (EuclVec d → EuclVec d))
    (Dℰ : W →ₗ[ℝ] (EuclVec d → EuclMat d))
    (hcore : ∀ w : W, IsBoxSolenoidalCore a b (ℰ w) (Dℰ w)) (w : W) :
    ∀ᵐ x ∂(boxMeasure a b),
      (boxVelocityProj a b (boxSolenoidalCoreLift a b ℰ Dℰ hcore w) : BoxL2Vec a b) x = ℰ w x := by
  change ∀ᵐ x ∂(boxMeasure a b),
    ((IsBoxSolenoidalCore.memLp_vel (hcore w)).toLp (ℰ w)) x = ℰ w x
  exact (IsBoxSolenoidalCore.memLp_vel (hcore w)).coeFn_toLp

/-- Gradient coordinate of `boxSolenoidalCoreLift` represents `Dℰ w` almost everywhere on $Q$. -/
theorem ae_boxGradProj_boxSolenoidalCoreLift {d : ℕ}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (a b : Fin d → ℝ)
    (ℰ : W →ₗ[ℝ] (EuclVec d → EuclVec d))
    (Dℰ : W →ₗ[ℝ] (EuclVec d → EuclMat d))
    (hcore : ∀ w : W, IsBoxSolenoidalCore a b (ℰ w) (Dℰ w)) (w : W) :
    ∀ᵐ x ∂(boxMeasure a b),
      boxGradProj a b (boxSolenoidalCoreLift a b ℰ Dℰ hcore w) x = Dℰ w x := by
  change ∀ᵐ x ∂(boxMeasure a b),
    ((IsBoxSolenoidalCore.memLp_grad (hcore w)).toLp (Dℰ w)) x = Dℰ w x
  exact (IsBoxSolenoidalCore.memLp_grad (hcore w)).coeFn_toLp

/-- Continuous bilinear diffusion form on $W$ induced by pulling back `boxDiffusionForm a b` along
`boxSolenoidalCoreLift`. -/
noncomputable def boxRestrictedDiffusionForm {d : ℕ}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (a b : Fin d → ℝ)
    (ℰ : W →ₗ[ℝ] (EuclVec d → EuclVec d))
    (Dℰ : W →ₗ[ℝ] (EuclVec d → EuclMat d))
    (hcore : ∀ w : W, IsBoxSolenoidalCore a b (ℰ w) (Dℰ w)) :
    W →L[ℝ] W →L[ℝ] ℝ :=
  (boxDiffusionForm a b).bilinearComp
    (boxSolenoidalCoreLift a b ℰ Dℰ hcore) (boxSolenoidalCoreLift a b ℰ Dℰ hcore)

/-- The pulled-back diffusion form equals the $L^2(Q)$ inner product of gradients. -/
@[simp, grind =]
theorem boxRestrictedDiffusionForm_apply {d : ℕ}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (a b : Fin d → ℝ)
    (ℰ : W →ₗ[ℝ] (EuclVec d → EuclVec d))
    (Dℰ : W →ₗ[ℝ] (EuclVec d → EuclMat d))
    (hcore : ∀ w : W, IsBoxSolenoidalCore a b (ℰ w) (Dℰ w)) (v w : W) :
    boxRestrictedDiffusionForm a b ℰ Dℰ hcore v w =
      ∫ x in boxIcc a b, ⟪Dℰ v x, Dℰ w x⟫_ℝ := by
  change boxDiffusionForm a b (boxSolenoidalCoreLift a b ℰ Dℰ hcore v)
      (boxSolenoidalCoreLift a b ℰ Dℰ hcore w) =
    ∫ x in boxIcc a b, ⟪Dℰ v x, Dℰ w x⟫_ℝ
  rw [boxDiffusionForm_apply]
  change (∫ x, ⟪boxGradProj a b (boxSolenoidalCoreLift a b ℰ Dℰ hcore v) x,
      boxGradProj a b (boxSolenoidalCoreLift a b ℰ Dℰ hcore w) x⟫_ℝ ∂(boxMeasure a b)) =
    ∫ x, ⟪Dℰ v x, Dℰ w x⟫_ℝ ∂(boxMeasure a b)
  refine integral_congr_ae ?_
  filter_upwards [ae_boxGradProj_boxSolenoidalCoreLift a b ℰ Dℰ hcore v,
    ae_boxGradProj_boxSolenoidalCoreLift a b ℰ Dℰ hcore w] with x hxv hxw
  rw [hxv, hxw]

private theorem integrableOn_core_convection {d : ℕ}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (a b : Fin d → ℝ)
    (ℰ : W →ₗ[ℝ] (EuclVec d → EuclVec d))
    (Dℰ : W →ₗ[ℝ] (EuclVec d → EuclMat d))
    (hcore : ∀ w : W, IsBoxSolenoidalCore a b (ℰ w) (Dℰ w)) (u v w : W) :
    IntegrableOn (fun x ↦ ⟪matrixToCLM d (Dℰ v x) (ℰ u x), ℰ w x⟫_ℝ) (boxIcc a b) := by
  have hv := isBoxSolenoidalCore_iff.mp (hcore v)
  have hu := isBoxSolenoidalCore_iff.mp (hcore u)
  have hw := isBoxSolenoidalCore_iff.mp (hcore w)
  have h1_ne : (1 : WithTop ℕ∞) ≠ 0 := one_ne_zero
  have hcont : Continuous (fun x ↦ ⟪fderiv ℝ (ℰ v) x (ℰ u x), ℰ w x⟫_ℝ) :=
    (Continuous.clm_apply (hv.1.continuous_fderiv h1_ne) hu.1.continuous).inner hw.1.continuous
  refine (hcont.continuousOn.integrableOn_compact (isCompact_boxIcc a b)).congr ?_
  filter_upwards [ae_mem_boxInterior_boxMeasure a b] with x hx
  rw [← hv.2.2.2.1 x hx, matrixToCLM_jacobianMatrix]

/-- Continuous trilinear integral convection form on a finite-dimensional space $W$ taking values
in $\mathcal{D}_\sigma(Q)$. -/
noncomputable def boxCoreConvectionForm {d : ℕ}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (a b : Fin d → ℝ)
    (ℰ : W →ₗ[ℝ] (EuclVec d → EuclVec d))
    (Dℰ : W →ₗ[ℝ] (EuclVec d → EuclMat d))
    (hcore : ∀ w : W, IsBoxSolenoidalCore a b (ℰ w) (Dℰ w)) :
    W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ LinearMap.toContinuousLinearMap
            { toFun := fun w ↦ ∫ x in boxIcc a b, ⟪matrixToCLM d (Dℰ v x) (ℰ u x), ℰ w x⟫_ℝ
              map_add' := fun w₁ w₂ ↦ by
                have hfn : (fun x ↦ ⟪matrixToCLM d (Dℰ v x) (ℰ u x), ℰ (w₁ + w₂) x⟫_ℝ) =
                    (fun x ↦ ⟪matrixToCLM d (Dℰ v x) (ℰ u x), ℰ w₁ x⟫_ℝ +
                      ⟪matrixToCLM d (Dℰ v x) (ℰ u x), ℰ w₂ x⟫_ℝ) := by
                  ext x; simp [map_add, inner_add_right]
                rw [hfn, integral_add (integrableOn_core_convection a b ℰ Dℰ hcore u v w₁)
                  (integrableOn_core_convection a b ℰ Dℰ hcore u v w₂)]
              map_smul' := fun c w ↦ by
                have hfn : (fun x ↦ ⟪matrixToCLM d (Dℰ v x) (ℰ u x), ℰ (c • w) x⟫_ℝ) =
                    (fun x ↦ c * ⟪matrixToCLM d (Dℰ v x) (ℰ u x), ℰ w x⟫_ℝ) := by
                  ext x; simp [map_smul, inner_smul_right]
                simp only [RingHom.id_apply, smul_eq_mul, hfn, integral_const_mul] }
          map_add' := fun v₁ v₂ ↦ by
            ext w
            simp only [add_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
              AddHom.coe_mk]
            have hfn : (fun x ↦ ⟪matrixToCLM d (Dℰ (v₁ + v₂) x) (ℰ u x), ℰ w x⟫_ℝ) =
                (fun x ↦ ⟪matrixToCLM d (Dℰ v₁ x) (ℰ u x), ℰ w x⟫_ℝ +
                  ⟪matrixToCLM d (Dℰ v₂ x) (ℰ u x), ℰ w x⟫_ℝ) := by
              ext x; simp [map_add, inner_add_left]
            rw [hfn, integral_add (integrableOn_core_convection a b ℰ Dℰ hcore u v₁ w)
              (integrableOn_core_convection a b ℰ Dℰ hcore u v₂ w)]
          map_smul' := fun c v ↦ by
            ext w
            simp only [smul_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
              AddHom.coe_mk, RingHom.id_apply, smul_eq_mul]
            have hfn : (fun x ↦ ⟪matrixToCLM d (Dℰ (c • v) x) (ℰ u x), ℰ w x⟫_ℝ) =
                (fun x ↦ c * ⟪matrixToCLM d (Dℰ v x) (ℰ u x), ℰ w x⟫_ℝ) := by
              ext x; simp [map_smul, inner_smul_left]
            rw [hfn, integral_const_mul] }
      map_add' := fun u₁ u₂ ↦ by
        ext v w
        simp only [add_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
          AddHom.coe_mk]
        have hfn : (fun x ↦ ⟪matrixToCLM d (Dℰ v x) (ℰ (u₁ + u₂) x), ℰ w x⟫_ℝ) =
            (fun x ↦ ⟪matrixToCLM d (Dℰ v x) (ℰ u₁ x), ℰ w x⟫_ℝ +
              ⟪matrixToCLM d (Dℰ v x) (ℰ u₂ x), ℰ w x⟫_ℝ) := by
          ext x; simp [map_add, inner_add_left]
        rw [hfn, integral_add (integrableOn_core_convection a b ℰ Dℰ hcore u₁ v w)
          (integrableOn_core_convection a b ℰ Dℰ hcore u₂ v w)]
      map_smul' := fun c u ↦ by
        ext v w
        simp only [smul_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
          AddHom.coe_mk, RingHom.id_apply, smul_eq_mul]
        have hfn : (fun x ↦ ⟪matrixToCLM d (Dℰ v x) (ℰ (c • u) x), ℰ w x⟫_ℝ) =
            (fun x ↦ c * ⟪matrixToCLM d (Dℰ v x) (ℰ u x), ℰ w x⟫_ℝ) := by
          ext x; simp [map_smul, inner_smul_left]
        rw [hfn, integral_const_mul] }

/-- Evaluation of `boxCoreConvectionForm` on $u, v, w \in W$. -/
@[simp, grind =]
theorem boxCoreConvectionForm_apply {d : ℕ}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (a b : Fin d → ℝ)
    (ℰ : W →ₗ[ℝ] (EuclVec d → EuclVec d))
    (Dℰ : W →ₗ[ℝ] (EuclVec d → EuclMat d))
    (hcore : ∀ w : W, IsBoxSolenoidalCore a b (ℰ w) (Dℰ w)) (u v w : W) :
    boxCoreConvectionForm a b ℰ Dℰ hcore u v w =
      ∫ x in boxIcc a b, ⟪matrixToCLM d (Dℰ v x) (ℰ u x), ℰ w x⟫_ℝ := rfl

/-- Restricting `boxDiffusionForm a b` through `boxSolenoidalCoreLift` and pairing with the
integral convection form `boxCoreConvectionForm` produces a finite-dimensional variational Galerkin
system (`IsVariationalGalerkin`). -/
theorem isVariationalGalerkin_of_boxSolenoidalCoreLift {d : ℕ} [NeZero d]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (a b : Fin d → ℝ)
    (ℰ : W →ₗ[ℝ] (EuclVec d → EuclVec d))
    (Dℰ : W →ₗ[ℝ] (EuclVec d → EuclMat d))
    (hcore : ∀ w : W, IsBoxSolenoidalCore a b (ℰ w) (Dℰ w)) :
    IsVariationalGalerkin
      (boxRestrictedDiffusionForm a b ℰ Dℰ hcore)
      (boxCoreConvectionForm a b ℰ Dℰ hcore) := by
  let Dℰ_op : W →ₗ[ℝ] (EuclVec d → EuclVec d →L[ℝ] EuclVec d) :=
    { toFun := fun w x ↦ matrixToCLM d (Dℰ w x)
      map_add' := fun w₁ w₂ ↦ by ext x v i; simp [map_add]
      map_smul' := fun c w ↦ by ext x v i; simp [map_smul] }
  have h1_ne : (1 : WithTop ℕ∞) ≠ 0 := one_ne_zero
  refine isVariationalGalerkin_of_box_transport a b ℰ Dℰ_op
    (boxRestrictedDiffusionForm a b ℰ Dℰ hcore)
    (boxCoreConvectionForm a b ℰ Dℰ hcore)
    (fun w ↦ ?_)
    (fun w ↦ (isBoxSolenoidalCore_iff.mp (hcore w)).1.continuous.continuousOn)
    (fun w x hx ↦ ?_)
    (fun w x hx ↦ ?_)
    (fun w x hx ↦ (isBoxSolenoidalCore_iff.mp (hcore w)).2.2.2.2.1 x hx)
    (fun _ _ _ ↦ rfl)
    (fun u v w ↦ integrableOn_core_convection a b ℰ Dℰ hcore u v w)
  · change 0 ≤ boxDiffusionForm a b (boxSolenoidalCoreLift a b ℰ Dℰ hcore w)
        (boxSolenoidalCoreLift a b ℰ Dℰ hcore w)
    exact boxDiffusionForm_self_nonneg a b (boxSolenoidalCoreLift a b ℰ Dℰ hcore w)
  · have hw := isBoxSolenoidalCore_iff.mp (hcore w)
    have hdiff : HasFDerivAt (ℰ w) (fderiv ℝ (ℰ w) x) x :=
      (hw.1.differentiable h1_ne x).hasFDerivAt
    change HasFDerivAt (ℰ w) (matrixToCLM d (Dℰ w x)) x
    rw [← hw.2.2.2.1 x hx, matrixToCLM_jacobianMatrix]
    exact hdiff
  · change divergenceAt (matrixToCLM d (Dℰ w x)) = 0
    rw [divergenceAt_matrixToCLM]
    exact (isBoxSolenoidalCore_iff.mp (hcore w)).2.2.2.2.2.1 x hx

end Papers.arxiv_2609_33033
