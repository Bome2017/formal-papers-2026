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

public import Papers.arxiv_2609_33033.LadyzhenskayaPoincare
public import Papers.arxiv_2609_33033.RellichGalerkinSpaces
public import Papers.arxiv_2609_33033.VariationalODE

/-!
# Bounded Open Domain Solenoidal Spaces and Gelfand Triple

This module formalizes in Lean with standard Lean axioms the enclosing-rectangle construction, the
zero-extended solenoidal velocity and energy Hilbert spaces $H_\Omega$ and $V_\Omega$ on an open
planar domain $\Omega \subset Q^\circ$, the Gelfand triple $V_\Omega \hookrightarrow H_\Omega
\hookrightarrow V_\Omega'$, the diffusion and convection forms $A_\Omega$ and $b_\Omega$, and
almost-everywhere vanishing off $\Omega$.

## Main declarations

- `Papers.arxiv_2609_33033.exists_enclosing_box`: construction of an auxiliary axis-aligned
  rectangle $Q = \prod_{i=1}^d [a_i, b_i]$ with $\overline{\Omega} \subset Q^\circ$ for any
  bounded set $\Omega \subset \mathbb{R}^d$.
- `Papers.arxiv_2609_33033.IsOpenDomainSolenoidalCore`,
  `Papers.arxiv_2609_33033.openDomainVelocitySpace`,
  `Papers.arxiv_2609_33033.openDomainEnergySpace`,
  `Papers.arxiv_2609_33033.openDomainVelocityProj`,
  `Papers.arxiv_2609_33033.openDomainGradProj`,
  `Papers.arxiv_2609_33033.openDomainDiffusionForm`,
  `Papers.arxiv_2609_33033.openDomainConvectionForm`,
  `Papers.arxiv_2609_33033.ae_eq_zero_off_openDomain_velocity`,
  `Papers.arxiv_2609_33033.ae_eq_zero_off_openDomain_energy`: solenoidal $C_c^1(\Omega)$ core
  $\mathcal{D}_\sigma(\Omega)$, zero-extended velocity and energy Hilbert closures $H_\Omega$ and
  $V_\Omega$, coordinate maps $J_\Omega$ and $G_\Omega$, diffusion and convection forms $A_\Omega$
  and $b_\Omega$, compactness/injectivity/dense-range of $J_\Omega$, Ladyzhenskaya and skew bounds
  for $b_\Omega$, and almost-everywhere vanishing on $Q \setminus \Omega$.

## Source correspondence

- `main.tex` (`arXiv:2609.33033`, Section 2 lines 197--209 and
  Section 8 lines 1883--1902): prerequisites for Theorem 2.1 (`thm:open-domain-global`).

## Formalization Notes

None.
-/

public section

open scoped ContDiff ENNReal InnerProductSpace NNReal Real Topology
open Filter MeasureTheory Set

namespace Papers.arxiv_2609_33033

local instance instFactOneLeFourBoundedSpaces : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-! ### 1. Enclosing Rectangle Construction -/

/-- Any bounded subset $\Omega \subset \mathbb{R}^d$ admits a nondegenerate axis-aligned rectangle
$Q = \prod_{i=1}^d [a_i, b_i]$ such that $\overline{\Omega} \subset Q^\circ$. -/
theorem exists_enclosing_box {d : ℕ} {Ω : Set (EuclVec d)} (hΩ : Bornology.IsBounded Ω) :
    ∃ (a b : Fin d → ℝ), (∀ i, a i < b i) ∧ closure Ω ⊆ boxInterior a b := by
  obtain ⟨R, hR⟩ := hΩ.subset_closedBall (0 : EuclVec d)
  let M : ℝ := max R 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hcl_ball : closure Ω ⊆ Metric.closedBall (0 : EuclVec d) M :=
    closure_minimal (hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 1)))
      Metric.isClosed_closedBall
  refine ⟨fun _ ↦ -(M + 1), fun _ ↦ M + 1, fun _ ↦ by linarith, fun x hx i ↦ ?_⟩
  have hx_norm : ‖x‖ ≤ M := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hcl_ball hx
  have hxi : |x i| ≤ ‖x‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  have habs := abs_le.mp (hxi.trans hx_norm)
  exact ⟨by linarith [habs.1], by linarith [habs.2]⟩

/-! ### 2. Bounded Open Domain Spaces $H_\Omega, V_\Omega$ and Zero Extension -/

/-- Compactly supported $C^1$ divergence-free core predicate $\mathcal{D}_\sigma(\Omega)$ on an
open subset $\Omega \subset \mathbb{R}^2$. -/
def IsOpenDomainSolenoidalCore (Ω : Set (EuclVec 2))
    (u : EuclVec 2 → EuclVec 2) (Du : EuclVec 2 → EuclMat 2) : Prop :=
  ContDiff ℝ 1 u ∧
  HasCompactSupport u ∧
  tsupport u ⊆ Ω ∧
  (∀ x, jacobianMatrix (fderiv ℝ u x) = Du x) ∧
  (∀ x, matrixTrace (Du x) = 0)

/-- Definitional unfolding of `IsOpenDomainSolenoidalCore`. -/
theorem isOpenDomainSolenoidalCore_def (Ω : Set (EuclVec 2))
    (u : EuclVec 2 → EuclVec 2) (Du : EuclVec 2 → EuclMat 2) :
    IsOpenDomainSolenoidalCore Ω u Du =
      (ContDiff ℝ 1 u ∧
        HasCompactSupport u ∧
        tsupport u ⊆ Ω ∧
        (∀ x, jacobianMatrix (fderiv ℝ u x) = Du x) ∧
        (∀ x, matrixTrace (Du x) = 0)) := by rfl

/-- Characterization of `IsOpenDomainSolenoidalCore`. -/
@[simp, grind =]
theorem isOpenDomainSolenoidalCore_iff {Ω : Set (EuclVec 2)}
    {u : EuclVec 2 → EuclVec 2} {Du : EuclVec 2 → EuclMat 2} :
    IsOpenDomainSolenoidalCore Ω u Du ↔
      ContDiff ℝ 1 u ∧
      HasCompactSupport u ∧
      tsupport u ⊆ Ω ∧
      (∀ x, jacobianMatrix (fderiv ℝ u x) = Du x) ∧
      (∀ x, matrixTrace (Du x) = 0) := by rfl

/-- Extending a field in $\mathcal{D}_\sigma(\Omega)$ by zero outside $\Omega \subseteq Q^\circ$
yields an element of the rectangular solenoidal core $\mathcal{D}_\sigma(Q)$. -/
theorem IsOpenDomainSolenoidalCore.isBoxSolenoidalCore {Ω : Set (EuclVec 2)}
    {a b : Fin 2 → ℝ} (hΩ_sub : Ω ⊆ boxInterior a b)
    {u : EuclVec 2 → EuclVec 2} {Du : EuclVec 2 → EuclMat 2}
    (hc : IsOpenDomainSolenoidalCore Ω u Du) : IsBoxSolenoidalCore a b u Du := by
  obtain ⟨hu_c1, hu_cs, hu_ts, hDu_eq, htr⟩ := isOpenDomainSolenoidalCore_iff.mp hc
  have h1_ne : (1 : WithTop ℕ∞) ≠ 0 := one_ne_zero
  have hDu_fn : Du = fun x ↦ jacobianMatrix (fderiv ℝ u x) := funext fun x ↦ (hDu_eq x).symm
  have hDu_cont : Continuous Du := by
    rw [hDu_fn]; exact (jacobianMatrixCLM 2).continuous.comp (hu_c1.continuous_fderiv h1_ne)
  have hDu_cs : HasCompactSupport Du := by
    rw [hDu_fn]; exact (hu_cs.fderiv ℝ).comp_left (map_zero (jacobianMatrixCLM 2))
  have hu_face : ∀ x ∈ boxFaces a b, u x = 0 := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    intro hx_ts
    have hx_int : x ∈ boxInterior a b := hΩ_sub (hu_ts hx_ts)
    have hx_diff : x ∈ boxIcc a b \ boxInterior a b := by rwa [boxIcc_diff_boxInterior_eq_boxFaces]
    exact hx_diff.2 hx_int
  rw [isBoxSolenoidalCore_iff]
  exact ⟨hu_c1, hu_cs, hu_ts.trans (hΩ_sub.trans (boxInterior_subset_boxIcc a b)),
    fun x _ ↦ hDu_eq x, hu_face, fun x _ ↦ htr x,
    hu_c1.continuous.memLp_of_hasCompactSupport hu_cs,
    hDu_cont.memLp_of_hasCompactSupport hDu_cs⟩

/-- Set of $L^2(Q; \mathbb{R}^2)$ velocity classes arising from $\mathcal{D}_\sigma(\Omega)$. -/
def openDomainVelocityCoreSet (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) :
    Set (BoxL2Vec a b) :=
  {h | ∃ (u : EuclVec 2 → EuclVec 2) (Du : EuclVec 2 → EuclMat 2)
    (_ : IsOpenDomainSolenoidalCore Ω u Du) (hbc : IsBoxSolenoidalCore a b u Du),
    hbc.memLp_vel.toLp u = h}

/-- Definitional unfolding of `openDomainVelocityCoreSet`. -/
private theorem openDomainVelocityCoreSet_def (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) :
    openDomainVelocityCoreSet Ω a b =
      {h | ∃ (u : EuclVec 2 → EuclVec 2) (Du : EuclVec 2 → EuclMat 2)
        (_ : IsOpenDomainSolenoidalCore Ω u Du) (hbc : IsBoxSolenoidalCore a b u Du),
        hbc.memLp_vel.toLp u = h} := rfl

/-- Closed solenoidal velocity space $H_\Omega \subset L^2(Q; \mathbb{R}^2)$ for
$\Omega \subset Q^\circ$. -/
noncomputable def openDomainVelocitySpace (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) :
    Submodule ℝ (BoxL2Vec a b) :=
  (Submodule.span ℝ (openDomainVelocityCoreSet Ω a b)).topologicalClosure

/-- Definitional unfolding of `openDomainVelocitySpace`. -/
private theorem openDomainVelocitySpace_def (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) :
    openDomainVelocitySpace Ω a b =
      (Submodule.span ℝ (openDomainVelocityCoreSet Ω a b)).topologicalClosure := rfl

/-- `openDomainVelocitySpace Ω a b` is a complete real Hilbert space. -/
instance instCompleteSpaceOpenDomainVelocitySpace (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) :
    CompleteSpace (openDomainVelocitySpace Ω a b) :=
  @IsClosed.completeSpace_coe (BoxL2Vec a b) _ _
    (openDomainVelocitySpace Ω a b : Set (BoxL2Vec a b))
    (by rw [openDomainVelocitySpace_def]; exact Submodule.isClosed_topologicalClosure _)

/-- `openDomainVelocitySpace Ω a b` is separable. -/
instance instSeparableSpaceOpenDomainVelocitySpace (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) :
    TopologicalSpace.SeparableSpace (openDomainVelocitySpace Ω a b) := inferInstance

/-- Set of $L^2(Q; \mathbb{R}^2) \times L^2(Q; \mathbb{R}^{2 \times 2})$ velocity--gradient
graph pairs arising from $\mathcal{D}_\sigma(\Omega)$. -/
def openDomainGraphCoreSet (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) :
    Set (BoxL2Graph a b) :=
  {p | ∃ (u : EuclVec 2 → EuclVec 2) (Du : EuclVec 2 → EuclMat 2)
    (_ : IsOpenDomainSolenoidalCore Ω u Du) (hbc : IsBoxSolenoidalCore a b u Du),
    WithLp.toLp 2 (hbc.memLp_vel.toLp u, hbc.memLp_grad.toLp Du) = p}

/-- Definitional unfolding of `openDomainGraphCoreSet`. -/
private theorem openDomainGraphCoreSet_def (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) :
    openDomainGraphCoreSet Ω a b =
      {p | ∃ (u : EuclVec 2 → EuclVec 2) (Du : EuclVec 2 → EuclMat 2)
        (_ : IsOpenDomainSolenoidalCore Ω u Du) (hbc : IsBoxSolenoidalCore a b u Du),
        WithLp.toLp 2 (hbc.memLp_vel.toLp u, hbc.memLp_grad.toLp Du) = p} := rfl

/-- Closed solenoidal energy graph space
$V_\Omega \subset L^2(Q; \mathbb{R}^2) \times L^2(Q; \mathbb{R}^{2 \times 2})$ for
$\Omega \subset Q^\circ$. -/
noncomputable def openDomainEnergySpace (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) :
    Submodule ℝ (BoxL2Graph a b) :=
  (Submodule.span ℝ (openDomainGraphCoreSet Ω a b)).topologicalClosure

/-- Definitional unfolding of `openDomainEnergySpace`. -/
private theorem openDomainEnergySpace_def (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) :
    openDomainEnergySpace Ω a b =
      (Submodule.span ℝ (openDomainGraphCoreSet Ω a b)).topologicalClosure := rfl

/-- `openDomainEnergySpace Ω a b` is a complete real Hilbert space. -/
instance instCompleteSpaceOpenDomainEnergySpace (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) :
    CompleteSpace (openDomainEnergySpace Ω a b) :=
  @IsClosed.completeSpace_coe (BoxL2Graph a b) _ _
    (openDomainEnergySpace Ω a b : Set (BoxL2Graph a b))
    (by rw [openDomainEnergySpace_def]; exact Submodule.isClosed_topologicalClosure _)

/-- `openDomainEnergySpace Ω a b` is separable. -/
instance instSeparableSpaceOpenDomainEnergySpace (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) :
    TopologicalSpace.SeparableSpace (openDomainEnergySpace Ω a b) := inferInstance

/-- Inclusion $V_\Omega \le V_Q$ as closed subspaces of `BoxL2Graph a b`. -/
theorem openDomainEnergySpace_le_boxEnergySpace (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) :
    openDomainEnergySpace Ω a b ≤ boxEnergySpace a b := by
  rw [openDomainEnergySpace_def, boxEnergySpace_def]
  refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_)
  rintro _ ⟨u, Du, _, hbc, rfl⟩
  exact ⟨u, Du, hbc, rfl⟩

/-- Continuous linear inclusion $V_\Omega \to V_Q$. -/
noncomputable def openDomainToBoxEnergy (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) :
    openDomainEnergySpace Ω a b →L[ℝ] boxEnergySpace a b :=
  (openDomainEnergySpace Ω a b).subtypeL.codRestrict (boxEnergySpace a b)
    fun v ↦ openDomainEnergySpace_le_boxEnergySpace Ω a b v.2

/-- Coercing `openDomainToBoxEnergy Ω a b v` to `BoxL2Graph a b` equals `(v : BoxL2Graph a b)`. -/
@[simp, grind =]
theorem coe_openDomainToBoxEnergy (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ)
    (v : openDomainEnergySpace Ω a b) :
    (openDomainToBoxEnergy Ω a b v : BoxL2Graph a b) = (v : BoxL2Graph a b) := by rfl

/-- Operator norm bound $\|V_\Omega \hookrightarrow V_Q\| \le 1$. -/
theorem norm_openDomainToBoxEnergy_le (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) :
    ‖openDomainToBoxEnergy Ω a b‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by
    rw [one_mul]; exact le_rfl

/-- Canonical element of `openDomainEnergySpace Ω a b` induced by a core pair $(u, Du)$ on
$\Omega \subseteq Q^\circ$. -/
noncomputable def IsOpenDomainSolenoidalCore.toEnergySpace {Ω : Set (EuclVec 2)}
    {a b : Fin 2 → ℝ} (hΩ_sub : Ω ⊆ boxInterior a b)
    {u : EuclVec 2 → EuclVec 2} {Du : EuclVec 2 → EuclMat 2}
    (hc : IsOpenDomainSolenoidalCore Ω u Du) : openDomainEnergySpace Ω a b :=
  let hbc := hc.isBoxSolenoidalCore hΩ_sub
  ⟨WithLp.toLp 2 (hbc.memLp_vel.toLp u, hbc.memLp_grad.toLp Du), by
    rw [openDomainEnergySpace_def]
    exact Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨u, Du, hc, hbc, rfl⟩)⟩

/-- Coercing `hc.toEnergySpace hΩ_sub` to `BoxL2Graph a b` recovers the velocity--gradient pair. -/
@[simp, grind =]
theorem IsOpenDomainSolenoidalCore.coe_toEnergySpace {Ω : Set (EuclVec 2)}
    {a b : Fin 2 → ℝ} (hΩ_sub : Ω ⊆ boxInterior a b)
    {u : EuclVec 2 → EuclVec 2} {Du : EuclVec 2 → EuclMat 2}
    (hc : IsOpenDomainSolenoidalCore Ω u Du) :
    ((hc.toEnergySpace hΩ_sub : openDomainEnergySpace Ω a b) : BoxL2Graph a b) =
      WithLp.toLp 2 ((hc.isBoxSolenoidalCore hΩ_sub).memLp_vel.toLp u,
        (hc.isBoxSolenoidalCore hΩ_sub).memLp_grad.toLp Du) := by rfl

/-- First-coordinate projection sends `openDomainEnergySpace Ω a b` into
`openDomainVelocitySpace Ω a b`. -/
theorem fst_mem_openDomainVelocitySpace {Ω : Set (EuclVec 2)} {a b : Fin 2 → ℝ}
    {p : BoxL2Graph a b} (hp : p ∈ openDomainEnergySpace Ω a b) :
    p.fst ∈ openDomainVelocitySpace Ω a b := by
  let fstL := WithLp.fstL 2 ℝ (BoxL2Vec a b) (BoxL2Mat a b)
  have hspan : Submodule.map (fstL : BoxL2Graph a b →ₗ[ℝ] BoxL2Vec a b)
      (Submodule.span ℝ (openDomainGraphCoreSet Ω a b)) ≤ openDomainVelocitySpace Ω a b := by
    rw [Submodule.map_span_le]
    rintro _ ⟨u, Du, hc, hbc, rfl⟩
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨u, Du, hc, hbc, rfl⟩)
  have hle : Submodule.span ℝ (openDomainGraphCoreSet Ω a b) ≤
      (openDomainVelocitySpace Ω a b).comap (fstL : BoxL2Graph a b →ₗ[ℝ] BoxL2Vec a b) :=
    Submodule.map_le_iff_le_comap.mp hspan
  have hclosed : IsClosed
      (((openDomainVelocitySpace Ω a b).comap (fstL : BoxL2Graph a b →ₗ[ℝ] BoxL2Vec a b) :
        Submodule ℝ (BoxL2Graph a b)) : Set (BoxL2Graph a b)) :=
    (Submodule.isClosed_topologicalClosure _).preimage fstL.continuous
  exact Submodule.topologicalClosure_minimal _ hle hclosed hp

/-- Continuous linear velocity embedding $J_\Omega : V_\Omega \to H_\Omega$. -/
noncomputable def openDomainVelocityProj (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) :
    openDomainEnergySpace Ω a b →L[ℝ] openDomainVelocitySpace Ω a b :=
  ((WithLp.fstL 2 ℝ (BoxL2Vec a b) (BoxL2Mat a b)).comp
    (openDomainEnergySpace Ω a b).subtypeL).codRestrict
    (openDomainVelocitySpace Ω a b) fun v ↦ fst_mem_openDomainVelocitySpace v.2

/-- Underlying $L^2(Q; \mathbb{R}^2)$ value of `openDomainVelocityProj`. -/
@[simp, grind =]
theorem coe_openDomainVelocityProj_apply (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ)
    (v : openDomainEnergySpace Ω a b) :
    (openDomainVelocityProj Ω a b v : BoxL2Vec a b) = (v : BoxL2Graph a b).fst := by rfl

/-- Continuous linear gradient map $G_\Omega : V_\Omega \to L^2(Q; \mathbb{R}^{2 \times 2})$. -/
noncomputable def openDomainGradProj (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) :
    openDomainEnergySpace Ω a b →L[ℝ] BoxL2Mat a b :=
  (WithLp.sndL 2 ℝ (BoxL2Vec a b) (BoxL2Mat a b)).comp (openDomainEnergySpace Ω a b).subtypeL

/-- Evaluation of `openDomainGradProj` agrees with the second graph coordinate. -/
@[simp, grind =]
theorem openDomainGradProj_apply (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ)
    (v : openDomainEnergySpace Ω a b) :
    openDomainGradProj Ω a b v = (v : BoxL2Graph a b).snd := by rfl

/-- Continuous bilinear gradient diffusion form $A_\Omega(v, w) = \langle G_\Omega v, G_\Omega w
\rangle_{L^2}$ on $V_\Omega$. -/
noncomputable def openDomainDiffusionForm (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) :
    openDomainEnergySpace Ω a b →L[ℝ] openDomainEnergySpace Ω a b →L[ℝ] ℝ :=
  (innerSL ℝ (E := BoxL2Mat a b)).bilinearComp
    (openDomainGradProj Ω a b) (openDomainGradProj Ω a b)

/-- Evaluation of `openDomainDiffusionForm`. -/
@[simp, grind =]
theorem openDomainDiffusionForm_apply (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ)
    (v w : openDomainEnergySpace Ω a b) :
    openDomainDiffusionForm Ω a b v w =
      ⟪openDomainGradProj Ω a b v, openDomainGradProj Ω a b w⟫_ℝ := by
  simp [openDomainDiffusionForm]

/-- Continuous trilinear convection form $b_\Omega : V_\Omega^3 \to \mathbb{R}$ obtained by
restricting $b_Q$ along `openDomainToBoxEnergy`. -/
noncomputable def openDomainConvectionForm (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) :
    openDomainEnergySpace Ω a b →L[ℝ] openDomainEnergySpace Ω a b →L[ℝ]
      openDomainEnergySpace Ω a b →L[ℝ] ℝ :=
  let L := openDomainToBoxEnergy Ω a b
  LinearMap.mkContinuous
    { toFun := fun u ↦ (boxConvectionForm a b (L u)).bilinearComp L L
      map_add' := fun u₁ u₂ ↦ by ext v w; simp
      map_smul' := fun c u ↦ by ext v w; simp }
    (‖boxConvectionForm a b‖ * ‖L‖ ^ 3)
    fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
      change ‖boxConvectionForm a b (L u) (L v) (L w)‖ ≤
        ‖boxConvectionForm a b‖ * ‖L‖ ^ 3 * ‖u‖ * ‖v‖ * ‖w‖
      calc
        ‖boxConvectionForm a b (L u) (L v) (L w)‖
            ≤ ‖boxConvectionForm a b (L u) (L v)‖ * ‖L w‖ :=
              (boxConvectionForm a b (L u) (L v)).le_opNorm (L w)
        _ ≤ (‖boxConvectionForm a b (L u)‖ * ‖L v‖) * ‖L w‖ :=
              mul_le_mul_of_nonneg_right ((boxConvectionForm a b (L u)).le_opNorm (L v))
                (norm_nonneg _)
        _ ≤ ((‖boxConvectionForm a b‖ * ‖L u‖) * ‖L v‖) * ‖L w‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right ((boxConvectionForm a b).le_opNorm (L u))
                  (norm_nonneg _))
                (norm_nonneg _)
        _ ≤ ((‖boxConvectionForm a b‖ * (‖L‖ * ‖u‖)) * (‖L‖ * ‖v‖)) * (‖L‖ * ‖w‖) := by
              gcongr
              · exact L.le_opNorm u
              · exact L.le_opNorm v
              · exact L.le_opNorm w
        _ = ‖boxConvectionForm a b‖ * ‖L‖ ^ 3 * ‖u‖ * ‖v‖ * ‖w‖ := by ring

/-- Evaluation of `openDomainConvectionForm`. -/
@[simp, grind =]
theorem openDomainConvectionForm_apply (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ)
    (u v w : openDomainEnergySpace Ω a b) :
    openDomainConvectionForm Ω a b u v w =
      boxConvectionForm a b
        (openDomainToBoxEnergy Ω a b u)
        (openDomainToBoxEnergy Ω a b v)
        (openDomainToBoxEnergy Ω a b w) := by
  dsimp only [openDomainConvectionForm]
  rfl

/-- Graph inner product identity on $V_\Omega$:
$\langle v, w \rangle_{V_\Omega} = \langle J_\Omega v, J_\Omega w \rangle_{H_\Omega} +
\langle G_\Omega v, G_\Omega w \rangle_{L^2}$. -/
theorem inner_openDomainEnergySpace_eq (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ)
    (v w : openDomainEnergySpace Ω a b) :
    ⟪v, w⟫_ℝ = ⟪openDomainVelocityProj Ω a b v, openDomainVelocityProj Ω a b w⟫_ℝ +
      ⟪openDomainGradProj Ω a b v, openDomainGradProj Ω a b w⟫_ℝ := by
  change ⟪(v : BoxL2Graph a b), (w : BoxL2Graph a b)⟫_ℝ =
    ⟪(openDomainVelocityProj Ω a b v : BoxL2Vec a b),
      (openDomainVelocityProj Ω a b w : BoxL2Vec a b)⟫_ℝ +
    ⟪openDomainGradProj Ω a b v, openDomainGradProj Ω a b w⟫_ℝ
  simp only [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd,
    coe_openDomainVelocityProj_apply, openDomainGradProj_apply]

/-- Graph norm identity on $V_\Omega$:
$\|v\|_{V_\Omega}^2 = \|J_\Omega v\|_{H_\Omega}^2 + \|G_\Omega v\|_{L^2}^2$. -/
theorem norm_openDomainEnergySpace_sq (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ)
    (v : openDomainEnergySpace Ω a b) :
    ‖v‖ ^ 2 = ‖openDomainVelocityProj Ω a b v‖ ^ 2 + ‖openDomainGradProj Ω a b v‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq]
  exact inner_openDomainEnergySpace_eq Ω a b v v

/-- Operator contraction bound $\|J_\Omega\| \le 1$. -/
theorem norm_openDomainVelocityProj_le (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) :
    ‖openDomainVelocityProj Ω a b‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]
  have hsq : ‖openDomainVelocityProj Ω a b v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [norm_openDomainEnergySpace_sq]
    linarith [sq_nonneg ‖openDomainGradProj Ω a b v‖]
  exact le_of_sq_le_sq hsq (norm_nonneg v)

/-- Injectivity of $J_\Omega : V_\Omega \to H_\Omega$. -/
theorem injective_openDomainVelocityProj (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) :
    Function.Injective (openDomainVelocityProj Ω a b) := by
  intro v₁ v₂ hv
  have hbox : boxVelocityProj a b (openDomainToBoxEnergy Ω a b v₁) =
      boxVelocityProj a b (openDomainToBoxEnergy Ω a b v₂) := by
    apply Subtype.ext
    simpa only [coe_boxVelocityProj_apply, coe_openDomainToBoxEnergy,
      coe_openDomainVelocityProj_apply] using congrArg Subtype.val hv
  have hval : (v₁ : BoxL2Graph a b) = (v₂ : BoxL2Graph a b) :=
    congrArg (fun w : boxEnergySpace a b ↦ (w : BoxL2Graph a b))
      (injective_boxVelocityProj a b hbox)
  exact Subtype.ext hval

/-- Dense range of $J_\Omega : V_\Omega \to H_\Omega$. -/
theorem denseRange_openDomainVelocityProj (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) :
    DenseRange (openDomainVelocityProj Ω a b) := by
  rw [denseRange_iff_closure_range]
  apply Set.Subset.antisymm (Set.subset_univ _)
  intro y _
  have hy : (y : BoxL2Vec a b) ∈
      closure ((Submodule.span ℝ (openDomainVelocityCoreSet Ω a b) :
        Submodule ℝ (BoxL2Vec a b)) : Set (BoxL2Vec a b)) := by
    rw [← Submodule.topologicalClosure_coe]
    exact y.2
  rw [Metric.mem_closure_iff] at hy ⊢
  intro ε hε
  obtain ⟨z, hz_span, hdist⟩ := hy ε hε
  have hz_range : ∃ v : openDomainEnergySpace Ω a b,
      (openDomainVelocityProj Ω a b v : BoxL2Vec a b) = z := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz_span
    · rintro _ ⟨u, Du, hc, hbc, rfl⟩
      refine ⟨⟨WithLp.toLp 2 (hbc.memLp_vel.toLp u, hbc.memLp_grad.toLp Du),
        Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨u, Du, hc, hbc, rfl⟩)⟩, rfl⟩
    · exact ⟨0, by simp⟩
    · rintro z₁ z₂ _ _ ⟨v₁, rfl⟩ ⟨v₂, rfl⟩
      exact ⟨v₁ + v₂, by simp⟩
    · rintro c z₁ _ ⟨v₁, rfl⟩
      exact ⟨c • v₁, by simp⟩
  obtain ⟨v, hv⟩ := hz_range
  refine ⟨openDomainVelocityProj Ω a b v, Set.mem_range_self v, ?_⟩
  simpa [Subtype.dist_eq, hv] using hdist

/-- Compactness of $J_\Omega : V_\Omega \to H_\Omega$ inherited from $J_Q : V_Q \to H_Q$. -/
theorem isCompactOperator_openDomainVelocityProj (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) :
    IsCompactOperator (openDomainVelocityProj Ω a b) := by
  obtain ⟨K, hK_cpt, hK_nhds⟩ :=
    (isCompactOperator_boxVelocityProj a b).comp_clm (openDomainToBoxEnergy Ω a b)
  let emb : openDomainVelocitySpace Ω a b → BoxL2Vec a b := Subtype.val
  let ι_Q : boxVelocitySpace a b → BoxL2Vec a b := Subtype.val
  have hclosed : IsClosed
      ((openDomainVelocitySpace Ω a b : Submodule ℝ (BoxL2Vec a b)) : Set (BoxL2Vec a b)) :=
    Submodule.isClosed_topologicalClosure _
  refine ⟨emb ⁻¹' (ι_Q '' K),
    hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage (hK_cpt.image continuous_subtype_val),
    ?_⟩
  refine Filter.mem_of_superset hK_nhds fun v hv ↦ ?_
  change (openDomainVelocityProj Ω a b v : BoxL2Vec a b) ∈ ι_Q '' K
  refine ⟨boxVelocityProj a b (openDomainToBoxEnergy Ω a b v), hv, ?_⟩
  simp [ι_Q, coe_boxVelocityProj_apply]

/-- Skew-symmetry of $b_\Omega$ in its last two arguments:
$b_\Omega(u, v, w) = -b_\Omega(u, w, v)$. -/
theorem openDomainConvectionForm_skew (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ)
    (u v w : openDomainEnergySpace Ω a b) :
    openDomainConvectionForm Ω a b u v w = -openDomainConvectionForm Ω a b u w v := by
  simp only [openDomainConvectionForm_apply]
  exact boxConvectionForm_skew a b
    (openDomainToBoxEnergy Ω a b u) (openDomainToBoxEnergy Ω a b v) (openDomainToBoxEnergy Ω a b w)

/-- Orthogonality of $b_\Omega$ when its last two arguments coincide: $b_\Omega(u, v, v) = 0$. -/
@[grind =]
theorem openDomainConvectionForm_self_right (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ)
    (u v : openDomainEnergySpace Ω a b) :
    openDomainConvectionForm Ω a b u v v = 0 := by
  simp only [openDomainConvectionForm_apply]
  exact boxConvectionForm_self_right a b
    (openDomainToBoxEnergy Ω a b u) (openDomainToBoxEnergy Ω a b v)

/-- $L^4$--$L^2$--$L^4$ Hölder bound for $b_\Omega$. -/
theorem abs_openDomainConvectionForm_le (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ)
    (u v w : openDomainEnergySpace Ω a b) :
    |openDomainConvectionForm Ω a b u v w| ≤
      boxConvectionConst * ‖boxL4Map a b (openDomainToBoxEnergy Ω a b u)‖ *
        ‖openDomainGradProj Ω a b v‖ * ‖boxL4Map a b (openDomainToBoxEnergy Ω a b w)‖ := by
  simpa only [openDomainConvectionForm_apply, boxGradProj_apply, openDomainGradProj_apply,
    coe_openDomainToBoxEnergy] using
    abs_boxConvectionForm_le a b
      (openDomainToBoxEnergy Ω a b u) (openDomainToBoxEnergy Ω a b v)
      (openDomainToBoxEnergy Ω a b w)

/-- Diagonal dual operator-norm bound for $b_\Omega$ on $V_\Omega$:
$\|b_\Omega(u, u, \cdot)\|_{V_\Omega'} \le c_Q C_L \|J_\Omega u\|_{H_\Omega} \|u\|_{V_\Omega}$. -/
theorem norm_openDomainConvectionForm_diag_le (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ)
    (u : openDomainEnergySpace Ω a b) :
    ‖openDomainConvectionForm Ω a b u u‖ ≤
      boxConvectionConst * boxLadyzhenskayaConst *
        ‖openDomainVelocityProj Ω a b u‖ * ‖u‖ := by
  have hC : 0 ≤ boxConvectionConst * boxLadyzhenskayaConst *
      ‖openDomainVelocityProj Ω a b u‖ * ‖u‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg boxConvectionConst_pos.le boxLadyzhenskayaConst_nonneg)
      (norm_nonneg _)) (norm_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun φ ↦ ?_
  rw [Real.norm_eq_abs, openDomainConvectionForm_apply]
  calc
    |boxConvectionForm a b (openDomainToBoxEnergy Ω a b u) (openDomainToBoxEnergy Ω a b u)
        (openDomainToBoxEnergy Ω a b φ)|
      ≤ ‖boxConvectionForm a b (openDomainToBoxEnergy Ω a b u)
          (openDomainToBoxEnergy Ω a b u)‖ * ‖openDomainToBoxEnergy Ω a b φ‖ :=
        (boxConvectionForm a b _ _).le_opNorm _
    _ ≤ (boxConvectionConst * boxLadyzhenskayaConst *
          ‖boxVelocityProj a b (openDomainToBoxEnergy Ω a b u)‖ *
          ‖openDomainToBoxEnergy Ω a b u‖) * ‖openDomainToBoxEnergy Ω a b φ‖ :=
        mul_le_mul_of_nonneg_right
          (norm_boxConvectionForm_diag_le a b (openDomainToBoxEnergy Ω a b u)) (norm_nonneg _)
    _ = boxConvectionConst * boxLadyzhenskayaConst *
          ‖openDomainVelocityProj Ω a b u‖ * ‖u‖ * ‖φ‖ := by
        simp [coe_boxVelocityProj_apply]

/-- Every element of $H_\Omega$ vanishes almost everywhere on $Q \setminus \Omega$. -/
theorem ae_eq_zero_off_openDomain_velocity {Ω : Set (EuclVec 2)} {a b : Fin 2 → ℝ}
    (h : openDomainVelocitySpace Ω a b) :
    ∀ᵐ x ∂(boxMeasure a b), x ∉ Ω → (h : BoxL2Vec a b) x = 0 := by
  let S : Set (BoxL2Vec a b) := {y | ∀ᵐ x ∂(boxMeasure a b), x ∉ Ω → y x = 0}
  have hS_closed : IsClosed S := by
    rw [← isSeqClosed_iff_isClosed]
    intro y_n y hy_n hy_lim
    obtain ⟨φ, _, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hy_lim).exists_seq_tendsto_ae
    filter_upwards [hφ_ae, ae_all_iff.mpr fun k ↦ hy_n (φ k)] with x hlim hall hxΩ
    have hconst : (fun k ↦ y_n (φ k) x) = fun _ ↦ (0 : EuclVec 2) := funext fun k ↦ hall k hxΩ
    rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hspan : (Submodule.span ℝ (openDomainVelocityCoreSet Ω a b) : Set (BoxL2Vec a b)) ⊆ S := by
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨u, Du, hc, hbc, rfl⟩
      change ∀ᵐ x ∂(boxMeasure a b), x ∉ Ω → (hbc.memLp_vel.toLp u) x = 0
      filter_upwards [hbc.memLp_vel.coeFn_toLp] with x hxu hxΩ
      rw [hxu]
      exact image_eq_zero_of_notMem_tsupport fun hx_ts ↦ hxΩ (hc.2.2.1 hx_ts)
    · change ∀ᵐ x ∂(boxMeasure a b), x ∉ Ω → (0 : BoxL2Vec a b) x = 0
      filter_upwards [Lp.coeFn_zero (EuclVec 2) 2 (boxMeasure a b)] with x hx0 _
      exact hx0
    · intro y₁ y₂ _ _ hy₁ hy₂
      change ∀ᵐ x ∂(boxMeasure a b), x ∉ Ω → (y₁ + y₂) x = 0
      filter_upwards [Lp.coeFn_add y₁ y₂, hy₁, hy₂] with x hadd h1 h2 hxΩ
      rw [hadd, Pi.add_apply, h1 hxΩ, h2 hxΩ, add_zero]
    · intro c y₁ _ hy₁
      change ∀ᵐ x ∂(boxMeasure a b), x ∉ Ω → (c • y₁) x = 0
      filter_upwards [Lp.coeFn_smul c y₁, hy₁] with x hsmul h1 hxΩ
      rw [hsmul, Pi.smul_apply, h1 hxΩ, smul_zero]
  exact closure_minimal hspan hS_closed h.2

/-- Every element of $V_\Omega$ has both its velocity and gradient components vanishing almost
everywhere on $Q \setminus \Omega$. -/
theorem ae_eq_zero_off_openDomain_energy {Ω : Set (EuclVec 2)} {a b : Fin 2 → ℝ}
    (v : openDomainEnergySpace Ω a b) :
    (∀ᵐ x ∂(boxMeasure a b),
      x ∉ Ω → (openDomainVelocityProj Ω a b v : BoxL2Vec a b) x = 0) ∧
    (∀ᵐ x ∂(boxMeasure a b), x ∉ Ω → openDomainGradProj Ω a b v x = 0) := by
  refine ⟨ae_eq_zero_off_openDomain_velocity (openDomainVelocityProj Ω a b v), ?_⟩
  let S : Set (BoxL2Graph a b) := {w | ∀ᵐ x ∂(boxMeasure a b), x ∉ Ω → w.snd x = 0}
  have hS_closed : IsClosed S := by
    rw [← isSeqClosed_iff_isClosed]
    intro w_n w hw_n hw_lim
    have hw_coe : Tendsto (fun n ↦ (w_n n).snd) atTop (𝓝 w.snd) :=
      ((WithLp.sndL 2 ℝ (BoxL2Vec a b) (BoxL2Mat a b)).continuous.tendsto w).comp hw_lim
    obtain ⟨φ, _, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hw_coe).exists_seq_tendsto_ae
    filter_upwards [hφ_ae, ae_all_iff.mpr fun k ↦ hw_n (φ k)] with x hlim hall hxΩ
    have hconst : (fun k ↦ (w_n (φ k)).snd x) = fun _ ↦ (0 : EuclMat 2) := funext fun k ↦ hall k hxΩ
    rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hspan : (Submodule.span ℝ (openDomainGraphCoreSet Ω a b) : Set (BoxL2Graph a b)) ⊆ S := by
    intro w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨u, Du, hc, hbc, rfl⟩
      change ∀ᵐ x ∂(boxMeasure a b), x ∉ Ω → (hbc.memLp_grad.toLp Du) x = 0
      filter_upwards [hbc.memLp_grad.coeFn_toLp] with x hxDu hxΩ
      rw [hxDu, ← hc.2.2.2.1 x]
      have hu_ev : u =ᶠ[𝓝 x] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp fun hx_ts ↦ hxΩ (hc.2.2.1 hx_ts)
      have h0 : (0 : EuclVec 2 → EuclVec 2) = fun _ ↦ 0 := rfl
      rw [hu_ev.fderiv_eq, h0, fderiv_const_apply, ← jacobianMatrixCLM_apply, map_zero]
    · change ∀ᵐ x ∂(boxMeasure a b), x ∉ Ω → (0 : BoxL2Mat a b) x = 0
      filter_upwards [Lp.coeFn_zero (EuclMat 2) 2 (boxMeasure a b)] with x hx0 _
      exact hx0
    · intro w₁ w₂ _ _ hw₁ hw₂
      change ∀ᵐ x ∂(boxMeasure a b), x ∉ Ω → (w₁.snd + w₂.snd) x = 0
      filter_upwards [Lp.coeFn_add w₁.snd w₂.snd, hw₁, hw₂] with x hadd h1 h2 hxΩ
      rw [hadd, Pi.add_apply, h1 hxΩ, h2 hxΩ, add_zero]
    · intro c w₁ _ hw₁
      change ∀ᵐ x ∂(boxMeasure a b), x ∉ Ω → (c • w₁.snd) x = 0
      filter_upwards [Lp.coeFn_smul c w₁.snd, hw₁] with x hsmul h1 hxΩ
      rw [hsmul, Pi.smul_apply, h1 hxΩ, smul_zero]
  exact closure_minimal hspan hS_closed v.2

end Papers.arxiv_2609_33033
