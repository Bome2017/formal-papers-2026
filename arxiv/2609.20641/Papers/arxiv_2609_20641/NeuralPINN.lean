module

/- Source paper attribution (adapted work):
   Adapted from: Nilo Schwencke and Roland Maier, "Beyond PINNs: A Unified
   Gauss--Newton and Petrov--Galerkin Framework for Neural and Hybrid PDE
   Solvers", arXiv:2609.20641 (v1), https://arxiv.org/abs/2609.20641v1.
   Copyright (c) 2026 Nilo Schwencke, Roland Maier. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original authors or licensors is implied.
-/

public import Papers.arxiv_2609_20641.Basic

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Model Boundary Value Problems, Multi-Layer Perceptrons, and PINN Formulations

This module formalizes the boundary-value-problem, neural-network, and physics-informed neural
network (PINN) foundations from Section 2 (`§2.1`, `§2.4`, `§2.5`) of `arXiv:2609.20641v1`:

1. **Model boundary value problems and joint-nullspace Hilbert quotients** (`§2.1`): for linear
   interior and boundary operators $D : \mathcal{H} \to L^2(\Omega)$ and
   $B : \mathcal{H} \to L^2(\partial\Omega)$, we define the $(D, B)$ scalar-product bilinear form
   $\langle v, w \rangle = (D[v], D[w])_{L^2(\Omega)} + (B[v], B[w])_{L^2(\partial\Omega)}$,
   construct the normed inner-product space `BVPQuotient` factoring out the joint
   nullspace $\ker D \cap \ker B$, formalize strong boundary value problem solutions
   `IsStrongBVPSolution`, and specialize the homogeneous Dirichlet elliptic
   problem $-\mathrm{div}(A \nabla u) = f$ to $H_0^1(\Omega)$ (`TauCeti.W1p0 volume Omega 2`) and
   $H^{-1}(\Omega)$ via `weakBilinEquiv` and
   `TauCeti.PDE.UniformlyEllipticOn.existsUnique_isWeakSolutionDirichlet_of_subset_ball`.
2. **Multi-layer perceptron architectures as nonlinear parametric models** (`§2.4`): we formalize
   `MLPArchitecture` with depth $L$, layer widths $(l_i)_{0 \le i \le L}$,
   locally Lipschitz activations $\chi_k \in W_{\mathrm{loc}}^{1,\infty}(\mathbb{R}^{l_k};
   \mathbb{R}^{l_k})$, constrained parameter counts $1 \le p \le \sum_{i=1}^L l_i (l_{i-1} + 1)$,
   and $C^1$ weight/bias charts $\psi$, prove continuity of the realization map into
   $C^0(\Omega; \mathbb{R}^{l_L})$, construct the full unconstrained parameter-space continuous
   linear equivalence `mlpFullParamEquiv`, instantiate a concrete two-layer
   `Real.tanh` network `tanhTwoLayerMLP`, lift its scalar realizations into both
   $C([0, 1]; \mathbb{R})$ and $L^2((0, 1))$, and prove that its tangent spaces depend
   nontrivially on the parameter vector $\theta$.
3. **Physics-informed neural networks** (`§2.5`): we formalize the compound operator model
   $\Gamma^{D, B} = (D, B) \circ v : \mathbb{R}^p \to L^2(\Omega) \times L^2(\partial\Omega)$,
   its functional residual and squared-norm functional loss `pinnFunctionalLoss`
   with integral decomposition and `bvpInner` error identity, and the discrete collocation PINN
   loss `pinnCollocationLoss` together with its divergence-form elliptic
   specialization `pinnEllipticCollocationLoss`.

## Main declarations

* `PINNTargetSpace`, `bvpInner`,
  `BVPQuotient`, `IsStrongBVPSolution`: $(D, B)$ scalar
  product, Hilbert quotient modulo $\ker D \cap \ker B$, and strong BVP formulation.
* `isWeakSolutionDirichlet_iff_weakBilinEquiv_eq`,
  `existsUnique_weakDirichlet_elliptic_of_subset_ball`,
  `symmetric_energyIntegral_of_isWeakSolutionDirichlet`: weak homogeneous
  Dirichlet elliptic specialization on $H_0^1(\Omega)$ and $H^{-1}(\Omega)$.
* `MLPArchitecture`, `MLPArchitecture.layerStep`,
  `MLPArchitecture.evalPoint`, `MLPArchitecture.realize`,
  `componentwiseActivation`, `mlpFullParamEquiv`,
  `MLPArchitecture.unconstrained`: MLP architecture, continuous realization map,
  componentwise activations, and full parameter-space isomorphism.
* `lipschitzWith_tanh`, `locallyLipschitz_tanh`,
  `tanhTwoLayerMLP`, `tanhMLPContModel`,
  `tanhMLPL2Model`,
  `paramTangentSpace_tanhMLPL2Model_ne`: concrete two-layer `Real.tanh` MLP model
  in $L^2((0, 1))$ with parameter-dependent tangent spaces.
* `bvpPairCLM`, `pinnCompoundModel`,
  `pinnFunctionalResidual`, `pinnFunctionalLoss`,
  `pinnCollocationLoss`, `euclidDivergence`,
  `ellipticDivFormOp`, `pinnEllipticCollocationLoss`:
  functional and discrete collocation PINN models and loss functionals.

## Source correspondence

* `main.tex` (`arXiv:2609.20641v1`):
  * `\label{subsec:model-problem}`, `\label{eq:defScaPro}`:
    `bvpInner`, `bvpInner_eq_integral`,
    `bvpInner_self_eq_zero_iff`, `BVPQuotient`,
    `BVPQuotient.inner_mk`.
  * `\label{eq:PDEstrong}`: `IsStrongBVPSolution`,
    `sub_mem_ker_of_isStrongBVPSolution`,
    `eq_of_isStrongBVPSolution_of_ker_inf_eq_bot`.
  * `\label{ex:pde}`, `\label{eq:propA}`:
    `isWeakSolutionDirichlet_iff_weakBilinEquiv_eq`,
    `existsUnique_weakDirichlet_elliptic_of_subset_ball`,
    `symmetric_energyIntegral_of_isWeakSolutionDirichlet`.
  * `\label{subsec:neural-networks}`, `\label{eq:architecture-map}`:
    `MLPArchitecture`, `MLPArchitecture.layerStep`,
    `MLPArchitecture.evalPoint`,
    `MLPArchitecture.continuous_evalPoint`,
    `MLPArchitecture.realize`,
    `componentwiseActivation`,
    `locallyLipschitz_componentwiseActivation`,
    `mlpFullParamEquiv`, `MLPArchitecture.unconstrained`,
    `tanhTwoLayerMLP`, `tanhMLPL2Model`,
    `paramTangentSpace_tanhMLPL2Model_ne`.
  * `\label{subsec:pinns}`, `\label{eq:lossPINNfunctional}`:
    `PINNTargetSpace`, `pinnCompoundModel`,
    `pinnFunctionalResidual`, `pinnFunctionalLoss`,
    `pinnFunctionalLoss_eq_integral`,
    `pinnFunctionalLoss_eq_bvpInner_sub`,
    `pinnFunctionalLoss_eq_zero_iff`.
  * `\label{eq:lossPINN}`, `\label{eq:lossPINNell}`:
    `pinnCollocationLoss`, `pinnCollocationLoss_nonneg`,
    `pinnCollocationLoss_eq_zero_iff`,
    `ellipticDivFormOp`, `pinnEllipticCollocationLoss`,
    `pinnEllipticCollocationLoss_eq_zero_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_20641

open scoped InnerProductSpace NNReal Topology

/-! ### 1. Model Boundary Value Problem and Joint-Nullspace Hilbert Quotient (§2.1) -/

section TargetSpace

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The Hilbert product space $\mathcal{Y} = L^2(\Omega) \times L^2(\partial\Omega)$ equipped with
the $\ell^2$ product norm and inner product. -/
abbrev PINNTargetSpace (μ_Ω : MeasureTheory.Measure α) (μ_bdry : MeasureTheory.Measure β) :
    Type _ :=
  WithLp 2 (MeasureTheory.Lp ℝ 2 μ_Ω × MeasureTheory.Lp ℝ 2 μ_bdry)

end TargetSpace

section ModelBVP

variable {α β ℋ : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ_Ω : MeasureTheory.Measure α} {μ_bdry : MeasureTheory.Measure β}
  [AddCommGroup ℋ] [Module ℝ ℋ]
  (D : ℋ →ₗ[ℝ] MeasureTheory.Lp ℝ 2 μ_Ω) (B : ℋ →ₗ[ℝ] MeasureTheory.Lp ℝ 2 μ_bdry)

/-- The bilinear form $\langle v, w \rangle = (D[v], D[w])_{L^2(\Omega)} +
(B[v], B[w])_{L^2(\partial\Omega)}$ induced on $\mathcal{H}$ by linear interior and boundary
operators $D : \mathcal{H} \to L^2(\Omega)$ and $B : \mathcal{H} \to L^2(\partial\Omega)$. -/
def bvpInner (v w : ℋ) : ℝ :=
  ⟪D v, D w⟫_ℝ + ⟪B v, B w⟫_ℝ

/-- Definitional unfolding of `bvpInner`. -/
theorem bvpInner_def (v w : ℋ) : bvpInner D B v w = ⟪D v, D w⟫_ℝ + ⟪B v, B w⟫_ℝ := by rfl

/-- Symmetry of `bvpInner`. -/
theorem bvpInner_comm (v w : ℋ) : bvpInner D B v w = bvpInner D B w v := by
  rw [bvpInner_def, bvpInner_def, real_inner_comm (D v) (D w), real_inner_comm (B v) (B w)]

/-- Additivity in the left argument of `bvpInner`. -/
theorem bvpInner_add_left (v₁ v₂ w : ℋ) :
    bvpInner D B (v₁ + v₂) w = bvpInner D B v₁ w + bvpInner D B v₂ w := by
  simp only [bvpInner_def, map_add, inner_add_left]; ring

/-- Additivity in the right argument of `bvpInner`. -/
theorem bvpInner_add_right (v w₁ w₂ : ℋ) :
    bvpInner D B v (w₁ + w₂) = bvpInner D B v w₁ + bvpInner D B v w₂ := by
  simp only [bvpInner_def, map_add, inner_add_right]; ring

/-- Scalar linearity in the left argument of `bvpInner`. -/
theorem bvpInner_smul_left (r : ℝ) (v w : ℋ) :
    bvpInner D B (r • v) w = r * bvpInner D B v w := by
  simp only [bvpInner_def, map_smul, real_inner_smul_left]; ring

/-- Scalar linearity in the right argument of `bvpInner`. -/
theorem bvpInner_smul_right (r : ℝ) (v w : ℋ) :
    bvpInner D B v (r • w) = r * bvpInner D B v w := by
  simp only [bvpInner_def, map_smul, real_inner_smul_right]; ring

@[simp, grind =]
theorem bvpInner_zero_left (w : ℋ) : bvpInner D B 0 w = 0 := by simp [bvpInner_def]

@[simp, grind =]
theorem bvpInner_zero_right (v : ℋ) : bvpInner D B v 0 = 0 := by simp [bvpInner_def]

/-- Integral representation of `bvpInner` over $(\Omega, \mu_\Omega)$ and
$(\partial\Omega, \mu_{\partial\Omega})$. -/
theorem bvpInner_eq_integral (v w : ℋ) :
    bvpInner D B v w = (∫ x, D v x * D w x ∂μ_Ω) + ∫ s, B v s * B w s ∂μ_bdry := by
  rw [bvpInner_def, MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  congr 1
  · exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [mul_comm])
  · exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s ↦ by simp [mul_comm])

/-- Diagonal evaluation $\langle v, v \rangle = \|D[v]\|_{L^2(\Omega)}^2 +
\|B[v]\|_{L^2(\partial\Omega)}^2$ of `bvpInner`. -/
theorem bvpInner_self_eq_norm_sq (v : ℋ) : bvpInner D B v v = ‖D v‖ ^ 2 + ‖B v‖ ^ 2 := by
  rw [bvpInner_def, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- Positive semi-definiteness of `bvpInner`. -/
theorem bvpInner_self_nonneg (v : ℋ) : 0 ≤ bvpInner D B v v := by
  rw [bvpInner_self_eq_norm_sq]; positivity

/-- The diagonal form `bvpInner D B v v` vanishes if and only if $v$ belongs to the joint nullspace
$\ker D \cap \ker B$. -/
theorem bvpInner_self_eq_zero_iff (v : ℋ) :
    bvpInner D B v v = 0 ↔ v ∈ LinearMap.ker D ⊓ LinearMap.ker B := by
  rw [bvpInner_self_eq_norm_sq, add_eq_zero_iff_of_nonneg (sq_nonneg ‖D v‖) (sq_nonneg ‖B v‖),
    sq_eq_zero_iff, sq_eq_zero_iff, norm_eq_zero, norm_eq_zero,
    Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker]

/-- Bundled linear operator $v \mapsto (D[v], B[v])$ into `PINNTargetSpace μ_Ω μ_bdry`. -/
def bvpPairLinearMap : ℋ →ₗ[ℝ] PINNTargetSpace μ_Ω μ_bdry :=
  (WithLp.linearEquiv 2 ℝ
    (MeasureTheory.Lp ℝ 2 μ_Ω × MeasureTheory.Lp ℝ 2 μ_bdry)).symm.toLinearMap.comp (D.prod B)

/-- Definitional unfolding of `bvpPairLinearMap`. -/
theorem bvpPairLinearMap_def (v : ℋ) : bvpPairLinearMap D B v = WithLp.toLp 2 (D v, B v) := by rfl

/-- The kernel of `bvpPairLinearMap D B` equals the joint nullspace $\ker D \cap \ker B$. -/
theorem ker_bvpPairLinearMap :
    LinearMap.ker (bvpPairLinearMap D B) = LinearMap.ker D ⊓ LinearMap.ker B := by
  ext v; simp [bvpPairLinearMap_def, Prod.ext_iff]

/-- The quotient space $\mathcal{H} / (\ker D \cap \ker B)$ obtained by factoring out the joint
nullspace of the operator pair $(D, B)$, equipped below with the genuine inner-product-space
structure induced by `bvpInner D B`. -/
@[ext]
structure BVPQuotient : Type _ where
  /-- Construct a quotient element from its underlying module-quotient class. -/
  ofQuotient ::
  /-- Underlying equivalence class in the module quotient $\mathcal{H} / (\ker D \cap \ker B)$. -/
  ofQuot : ℋ ⧸ (LinearMap.ker D ⊓ LinearMap.ker B)

/-- Additive group structure on `BVPQuotient D B`. -/
instance instAddCommGroupBVPQuotient : AddCommGroup (BVPQuotient D B) where
  zero := ⟨0⟩
  add x y := ⟨x.ofQuot + y.ofQuot⟩
  neg x := ⟨-x.ofQuot⟩
  sub x y := ⟨x.ofQuot - y.ofQuot⟩
  nsmul n x := ⟨n • x.ofQuot⟩
  zsmul n x := ⟨n • x.ofQuot⟩
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul_zero _ := by ext; exact zero_smul ℕ _
  nsmul_succ _ _ := by ext; exact succ_nsmul _ _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  zsmul_zero' _ := by ext; exact zero_smul ℤ _
  zsmul_succ' _ _ := by ext; exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by ext; exact SubNegMonoid.zsmul_neg' _ _
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  add_comm _ _ := by ext; exact add_comm _ _

/-- Real module structure on `BVPQuotient D B`. -/
instance instModuleBVPQuotient : Module ℝ (BVPQuotient D B) where
  smul r x := ⟨r • x.ofQuot⟩
  one_smul _ := by ext; exact one_smul ℝ _
  mul_smul _ _ _ := by ext; exact mul_smul _ _ _
  smul_zero _ := by ext; exact smul_zero _
  smul_add _ _ _ := by ext; exact smul_add _ _ _
  add_smul _ _ _ := by ext; exact add_smul _ _ _
  zero_smul _ := by ext; exact zero_smul ℝ _

/-- Linear isomorphism identifying `BVPQuotient D B` with the module quotient
`ℋ ⧸ (LinearMap.ker D ⊓ LinearMap.ker B)`. -/
def BVPQuotient.equivQuotient : BVPQuotient D B ≃ₗ[ℝ] ℋ ⧸ (LinearMap.ker D ⊓ LinearMap.ker B) where
  toFun := BVPQuotient.ofQuot
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun q := ⟨q⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical linear quotient projection $\mathcal{H} \to \mathcal{H} / (\ker D \cap \ker B)$. -/
def BVPQuotient.mk : ℋ →ₗ[ℝ] BVPQuotient D B :=
  (BVPQuotient.equivQuotient D B).symm.toLinearMap.comp
    (Submodule.mkQ (LinearMap.ker D ⊓ LinearMap.ker B))

/-- Surjectivity of `BVPQuotient.mk D B`. -/
theorem BVPQuotient.mk_surjective : Function.Surjective (BVPQuotient.mk D B) :=
  (BVPQuotient.equivQuotient D B).symm.surjective.comp
    (Submodule.mkQ_surjective (LinearMap.ker D ⊓ LinearMap.ker B))

@[simp, grind =]
theorem BVPQuotient.mk_eq_zero_iff (v : ℋ) :
    BVPQuotient.mk D B v = 0 ↔ v ∈ LinearMap.ker D ⊓ LinearMap.ker B := by
  rw [← (BVPQuotient.equivQuotient D B).map_eq_zero_iff]
  exact Submodule.Quotient.mk_eq_zero (LinearMap.ker D ⊓ LinearMap.ker B)

/-- Equality of quotient classes in `BVPQuotient D B` holds if and only if the difference lies in
$\ker D \cap \ker B$. -/
theorem BVPQuotient.mk_eq_mk_iff (v w : ℋ) :
    BVPQuotient.mk D B v = BVPQuotient.mk D B w ↔ v - w ∈ LinearMap.ker D ⊓ LinearMap.ker B := by
  rw [← sub_eq_zero, ← map_sub, BVPQuotient.mk_eq_zero_iff]

/-- Injective linear embedding of `BVPQuotient D B` into `PINNTargetSpace μ_Ω μ_bdry` descended from
`bvpPairLinearMap D B`. -/
def BVPQuotient.toTargetSpace : BVPQuotient D B →ₗ[ℝ] PINNTargetSpace μ_Ω μ_bdry :=
  ((LinearMap.ker D ⊓ LinearMap.ker B).liftQ (bvpPairLinearMap D B)
    (ker_bvpPairLinearMap D B).symm.le).comp (BVPQuotient.equivQuotient D B).toLinearMap

@[simp, grind =]
theorem BVPQuotient.toTargetSpace_mk (v : ℋ) :
    BVPQuotient.toTargetSpace D B (BVPQuotient.mk D B v) = bvpPairLinearMap D B v := by rfl

/-- Injectivity of `BVPQuotient.toTargetSpace D B`. -/
theorem BVPQuotient.toTargetSpace_injective :
    Function.Injective (BVPQuotient.toTargetSpace D B) := by
  have hinj : Function.Injective
      ((LinearMap.ker D ⊓ LinearMap.ker B).liftQ (bvpPairLinearMap D B)
        (ker_bvpPairLinearMap D B).symm.le) :=
    LinearMap.ker_eq_bot.mp <|
      Submodule.ker_liftQ_eq_bot (LinearMap.ker D ⊓ LinearMap.ker B) (bvpPairLinearMap D B)
        (ker_bvpPairLinearMap D B).symm.le (ker_bvpPairLinearMap D B).le
  exact hinj.comp (BVPQuotient.equivQuotient D B).injective

/-- Normed group structure on `BVPQuotient D B` induced by `(D, B)`. -/
instance instNormedAddCommGroupBVPQuotient : NormedAddCommGroup (BVPQuotient D B) :=
  NormedAddCommGroup.induced (BVPQuotient D B) (PINNTargetSpace μ_Ω μ_bdry)
    (BVPQuotient.toTargetSpace D B) (BVPQuotient.toTargetSpace_injective D B)

/-- Real inner-product-space structure on `BVPQuotient D B` whose inner product on quotient classes
`[v], [w]` equals `bvpInner D B v w`. -/
instance instInnerProductSpaceBVPQuotient : InnerProductSpace ℝ (BVPQuotient D B) where
  inner x y := ⟪BVPQuotient.toTargetSpace D B x, BVPQuotient.toTargetSpace D B y⟫_ℝ
  norm_sq_eq_re_inner x := norm_sq_eq_re_inner (BVPQuotient.toTargetSpace D B x)
  conj_inner_symm _ _ := inner_conj_symm _ _
  add_left _ _ _ := by rw [map_add, inner_add_left]
  smul_left _ _ _ := by rw [map_smul, inner_smul_left]
  norm_smul_le r x := by
    change ‖BVPQuotient.toTargetSpace D B (r • x)‖ ≤ ‖r‖ * ‖BVPQuotient.toTargetSpace D B x‖
    rw [map_smul, norm_smul]

/-- On quotient classes `[v], [w]` in `BVPQuotient D B`, the inner product coincides identically
with `bvpInner D B v w`. -/
@[simp, grind =]
theorem BVPQuotient.inner_mk (v w : ℋ) :
    ⟪BVPQuotient.mk D B v, BVPQuotient.mk D B w⟫_ℝ = bvpInner D B v w := by rfl

/-- Squared norm of a quotient class `[v]` in `BVPQuotient D B`. -/
theorem BVPQuotient.norm_mk_sq (v : ℋ) : ‖BVPQuotient.mk D B v‖ ^ 2 = bvpInner D B v v := by
  rw [← real_inner_self_eq_norm_sq, BVPQuotient.inner_mk]

/-- Strong boundary value problem predicate: $u \in \mathcal{H}$ solves $D[u] = f$ in
$L^2(\Omega)$ and $B[u] = g_{\mathrm{bc}}$ in $L^2(\partial\Omega)$. -/
def IsStrongBVPSolution (f : MeasureTheory.Lp ℝ 2 μ_Ω) (g_bc : MeasureTheory.Lp ℝ 2 μ_bdry)
    (u : ℋ) : Prop :=
  D u = f ∧ B u = g_bc

/-- Definitional unfolding of `IsStrongBVPSolution`. -/
theorem isStrongBVPSolution_def (f : MeasureTheory.Lp ℝ 2 μ_Ω) (g_bc : MeasureTheory.Lp ℝ 2 μ_bdry)
    (u : ℋ) : IsStrongBVPSolution D B f g_bc u = (D u = f ∧ B u = g_bc) := by rfl

end ModelBVP

section ModelBVPLemmas

variable {α β ℋ : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ_Ω : MeasureTheory.Measure α} {μ_bdry : MeasureTheory.Measure β}
  [AddCommGroup ℋ] [Module ℝ ℋ]
  {D : ℋ →ₗ[ℝ] MeasureTheory.Lp ℝ 2 μ_Ω} {B : ℋ →ₗ[ℝ] MeasureTheory.Lp ℝ 2 μ_bdry}
  {f : MeasureTheory.Lp ℝ 2 μ_Ω} {g_bc : MeasureTheory.Lp ℝ 2 μ_bdry}

@[simp, grind =]
theorem isStrongBVPSolution_iff {u : ℋ} :
    IsStrongBVPSolution D B f g_bc u ↔ D u = f ∧ B u = g_bc := by
  rw [isStrongBVPSolution_def]

/-- The difference of any two strong BVP solutions lies in the joint nullspace
$\ker D \cap \ker B$. -/
theorem sub_mem_ker_of_isStrongBVPSolution {u₁ u₂ : ℋ}
    (hu₁ : IsStrongBVPSolution D B f g_bc u₁) (hu₂ : IsStrongBVPSolution D B f g_bc u₂) :
    u₁ - u₂ ∈ LinearMap.ker D ⊓ LinearMap.ker B := by
  rcases isStrongBVPSolution_iff.mp hu₁ with ⟨hD1, hB1⟩
  rcases isStrongBVPSolution_iff.mp hu₂ with ⟨hD2, hB2⟩
  rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker, map_sub, map_sub,
    hD1, hD2, hB1, hB2, sub_self, sub_self]
  exact ⟨rfl, rfl⟩

/-- Strong BVP solutions determine a unique equivalence class in `BVPQuotient D B`. -/
theorem mk_eq_mk_of_isStrongBVPSolution {u₁ u₂ : ℋ}
    (hu₁ : IsStrongBVPSolution D B f g_bc u₁) (hu₂ : IsStrongBVPSolution D B f g_bc u₂) :
    BVPQuotient.mk D B u₁ = BVPQuotient.mk D B u₂ :=
  (BVPQuotient.mk_eq_mk_iff D B u₁ u₂).mpr (sub_mem_ker_of_isStrongBVPSolution hu₁ hu₂)

/-- When the joint nullspace $\ker D \cap \ker B$ is trivial, strong BVP solutions are unique in
$\mathcal{H}$. -/
theorem eq_of_isStrongBVPSolution_of_ker_inf_eq_bot {u₁ u₂ : ℋ}
    (hker : LinearMap.ker D ⊓ LinearMap.ker B = ⊥)
    (hu₁ : IsStrongBVPSolution D B f g_bc u₁) (hu₂ : IsStrongBVPSolution D B f g_bc u₂) :
    u₁ = u₂ := by
  have hmem := sub_mem_ker_of_isStrongBVPSolution hu₁ hu₂
  rw [hker, Submodule.mem_bot] at hmem
  exact sub_eq_zero.mp hmem

end ModelBVPLemmas

section EllipticExample

attribute [local instance] TauCeti.W1p0.instInnerProductSpace TauCeti.W1p0.instNormedAddCommGroup

variable {n : ℕ} {Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))}
  {A : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {α_ell β_ell : ℝ}

/-- Weak homogeneous Dirichlet formulation on $H_0^1(\Omega)$ (`TauCeti.W1p0 volume Omega 2`)
expressed via the Lax--Milgram isomorphism `weakBilinEquiv` between $H_0^1(\Omega)$ and
$H^{-1}(\Omega) = (H_0^1(\Omega))'$: for any coercive principal energy form, $u \in H_0^1(\Omega)$
is a weak Dirichlet solution of $-\mathrm{div}(A \nabla u) = f$ if and only if
`weakBilinEquiv hcoer u` agrees pointwise on $H_0^1(\Omega)$ with
`TauCeti.PDE.dirichletForcing f`. -/
theorem isWeakSolutionDirichlet_iff_weakBilinEquiv_eq
    (hcoeff : MeasureTheory.MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (MeasureTheory.volume.restrict Omega))
    (hcoer : IsCoercive (TauCeti.PDE.energyFormH1L0 (a := A) (b := 0) (c := 0) hcoeff))
    (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict
      (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (u : TauCeti.W1p0 MeasureTheory.volume Omega 2) :
    TauCeti.PDE.IsWeakSolutionDirichlet A 0 0 f u ↔
      ∀ v : TauCeti.W1p0 MeasureTheory.volume Omega 2,
        weakBilinEquiv hcoer u v = TauCeti.PDE.dirichletForcing f v :=
  (TauCeti.PDE.isWeakSolutionDirichlet_iff f u).trans <|
    forall_congr' fun v ↦
      let hL := (weakBilinEquiv_apply hcoer u v).trans
        (TauCeti.PDE.energyFormH1L0_apply (a := A) (b := 0) (c := 0) hcoeff u v)
      let hR := TauCeti.PDE.dirichletForcing_apply_eq_setIntegral f v
      ⟨fun h ↦ hL.trans (h.trans hR.symm), fun h ↦ hL.symm.trans (h.trans hR)⟩

/-- Existence, uniqueness, and Lax--Milgram `greenLift` / `weakBilinEquiv` representation in
$H_0^1(\Omega)$ for the homogeneous Dirichlet elliptic problem $-\mathrm{div}(A \nabla u) = f$ on
$\Omega \subseteq B(z, R)$: there exists a unique weak solution $u \in H_0^1(\Omega)$, and for
every forcing functional $\ell \in H^{-1}(\Omega)$ matching `TauCeti.PDE.dirichletForcing f` on
$H_0^1(\Omega)$, `(weakBilinEquiv hcoer).symm ℓ` solves the weak Dirichlet problem. -/
theorem existsUnique_weakDirichlet_elliptic_of_subset_ball
    (hA : TauCeti.PDE.UniformlyEllipticOn
      (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) A α_ell β_ell)
    (hA_meas : MeasureTheory.AEStronglyMeasurable A (MeasureTheory.volume.restrict Omega))
    {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball z R)
    (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict
      (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    (∃! u : TauCeti.W1p0 MeasureTheory.volume Omega 2,
      TauCeti.PDE.IsWeakSolutionDirichlet A 0 0 f u) ∧
      ∀ (ℓ : StrongDual ℝ (TauCeti.W1p0 MeasureTheory.volume Omega 2)),
        (∀ v : TauCeti.W1p0 MeasureTheory.volume Omega 2,
          ℓ v = TauCeti.PDE.dirichletForcing f v) →
        TauCeti.PDE.IsWeakSolutionDirichlet A 0 0 f
          ((weakBilinEquiv
            (isCoercive_energyFormH1L0_of_uniformlyEllipticOn_subset_ball hA hA_meas hball
              (memLp_energyIntegrand_of_uniformlyEllipticOn hA hA_meas))).symm ℓ) := by
  refine ⟨hA.existsUnique_isWeakSolutionDirichlet_of_subset_ball hA_meas
    MeasureTheory.aestronglyMeasurable_const MeasureTheory.aestronglyMeasurable_const
    (beta := 0) (fun _ _ ↦ by simp) (gamma := 0) (fun _ _ ↦ by simp)
    (fun _ _ ↦ le_rfl) hball (by simpa using hA.pos) f, fun ℓ hℓ ↦ ?_⟩
  refine (isWeakSolutionDirichlet_iff_weakBilinEquiv_eq
    (memLp_energyIntegrand_of_uniformlyEllipticOn hA hA_meas)
    (isCoercive_energyFormH1L0_of_uniformlyEllipticOn_subset_ball hA hA_meas hball
      (memLp_energyIntegrand_of_uniformlyEllipticOn hA hA_meas)) f _).mpr fun v ↦ ?_
  exact (DFunLike.congr_fun (ContinuousLinearEquiv.apply_symm_apply _ ℓ) v).trans (hℓ v)

/-- For an almost-everywhere symmetric uniformly elliptic diffusion matrix $A$ on $\Omega$, every
weak homogeneous Dirichlet solution $u \in H_0^1(\Omega)$ satisfies the symmetric energy identity
$\int_\Omega (A(x) \nabla u(x)) \cdot \nabla w(x)\,\mathrm{d}x = \int_\Omega f(x) w(x)\,\mathrm{d}x$
for all $w \in H_0^1(\Omega)$. -/
theorem symmetric_energyIntegral_of_isWeakSolutionDirichlet
    (hA : TauCeti.PDE.UniformlyEllipticOn
      (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) A α_ell β_ell)
    (hA_meas : MeasureTheory.AEStronglyMeasurable A (MeasureTheory.volume.restrict Omega))
    (hA_symm : ∀ᵐ x ∂MeasureTheory.volume.restrict
      (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), (A x).IsSymm)
    {f : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict
      (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    {u : TauCeti.W1p0 MeasureTheory.volume Omega 2}
    (hu : TauCeti.PDE.IsWeakSolutionDirichlet A 0 0 f u)
    (w : TauCeti.W1p0 MeasureTheory.volume Omega 2) :
    (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      TauCeti.PDE.matrixBilinearForm (A x)
        (TauCeti.W1p.gradient (u : TauCeti.W1p MeasureTheory.volume Omega 2) x)
        (TauCeti.W1p.gradient (w : TauCeti.W1p MeasureTheory.volume Omega 2) x)) =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        f x * TauCeti.W1p.value (w : TauCeti.W1p MeasureTheory.volume Omega 2) x := by
  have hcoeff := memLp_energyIntegrand_of_uniformlyEllipticOn hA hA_meas
  rw [← TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral A
    (w : TauCeti.W1p MeasureTheory.volume Omega 2)
    (u : TauCeti.W1p MeasureTheory.volume Omega 2),
    ← TauCeti.PDE.energyFormH1L0_apply (a := A) (b := 0) (c := 0) hcoeff w u,
    energyFormH1L0_zero_zero_comm hcoeff hA_symm w u,
    TauCeti.PDE.energyFormH1L0_apply (a := A) (b := 0) (c := 0) hcoeff u w]
  exact (TauCeti.PDE.isWeakSolutionDirichlet_iff f u).mp hu w

end EllipticExample

/-! ### 2. Multi-Layer Perceptron Architecture and Nonlinear Tangent Spaces (§2.4) -/

section MLPArchitecture

open scoped Matrix.Norms.Elementwise

/-- Multi-layer perceptron (MLP) architecture bundling depth $L$, layer widths
$(l_i)_{0 \le i \le L}$, locally Lipschitz layerwise activations
$\chi_k \in W_{\mathrm{loc}}^{1,\infty}(\mathbb{R}^{l_k}; \mathbb{R}^{l_k})$, parameter count
$1 \le p \le \sum_{i=1}^L l_i (l_{i-1} + 1)$, and $C^1$ weight/bias parameterization maps
$(\psi_k, \psi_{L+k})_{1 \le k \le L}$. -/
@[ext]
structure MLPArchitecture where
  /-- Network depth $L \in \mathbb{N}$. -/
  depth : ℕ
  /-- Layer widths $(l_i)_{0 \le i \le L} \in \mathbb{N}^{L+1}$. -/
  widths : Fin (depth + 1) → ℕ
  /-- Layerwise activation maps $\chi_k : \mathbb{R}^{l_k} \to \mathbb{R}^{l_k}$. -/
  activations :
    ∀ k : Fin depth,
      EuclideanSpace ℝ (Fin (widths k.succ)) → EuclideanSpace ℝ (Fin (widths k.succ))
  /-- Local Lipschitz regularity $\chi_k \in W_{\mathrm{loc}}^{1,\infty}(\mathbb{R}^{l_k};
  \mathbb{R}^{l_k})$ of each activation map. -/
  locallyLipschitz_activations : ∀ k : Fin depth, LocallyLipschitz (activations k)
  /-- Parameter dimension $p \in \mathbb{N}$. -/
  numParams : ℕ
  /-- Lower bound $1 \le p$ on the number of parameters. -/
  one_le_numParams : 1 ≤ numParams
  /-- Upper bound $p \le \sum_{i=1}^L l_i (l_{i-1} + 1)$ relative to the full unconstrained
  parameter dimension. -/
  numParams_le_full : numParams ≤ ∑ k : Fin depth, widths k.succ * (widths k.castSucc + 1)
  /-- $k$-th layer weight-matrix parameterization map $\psi_k : \mathbb{R}^p \to
  \mathbb{R}^{l_k \times l_{k-1}}$. -/
  weightMap :
    ∀ k : Fin depth,
      EuclideanSpace ℝ (Fin numParams) → Matrix (Fin (widths k.succ)) (Fin (widths k.castSucc)) ℝ
  /-- $k$-th layer bias-vector parameterization map $\psi_{L+k} : \mathbb{R}^p \to
  \mathbb{R}^{l_k}$. -/
  biasMap :
    ∀ k : Fin depth,
      EuclideanSpace ℝ (Fin numParams) → EuclideanSpace ℝ (Fin (widths k.succ))
  /-- $C^1$ smoothness of each weight-matrix parameterization map $\psi_k$. -/
  contDiff_weightMap : ∀ k : Fin depth, ContDiff ℝ 1 (weightMap k)
  /-- $C^1$ smoothness of each bias-vector parameterization map $\psi_{L+k}$. -/
  contDiff_biasMap : ∀ k : Fin depth, ContDiff ℝ 1 (biasMap k)

namespace MLPArchitecture

/-- Single-layer transition map $x \mapsto \chi_k(\psi_k(\theta) x + \psi_{L+k}(\theta))$ for layer
$k \in \{0, \dots, L - 1\}$. -/
def layerStep (arch : MLPArchitecture) (k : Fin arch.depth)
    (θ : EuclideanSpace ℝ (Fin arch.numParams))
    (x : EuclideanSpace ℝ (Fin (arch.widths k.castSucc))) :
    EuclideanSpace ℝ (Fin (arch.widths k.succ)) :=
  arch.activations k (Matrix.toEuclideanLin (arch.weightMap k θ) x + arch.biasMap k θ)

/-- Definitional unfolding of `MLPArchitecture.layerStep`. -/
theorem layerStep_def (arch : MLPArchitecture) (k : Fin arch.depth)
    (θ : EuclideanSpace ℝ (Fin arch.numParams))
    (x : EuclideanSpace ℝ (Fin (arch.widths k.castSucc))) :
    arch.layerStep k θ x =
      arch.activations k (Matrix.toEuclideanLin (arch.weightMap k θ) x + arch.biasMap k θ) := by
  rfl

/-- Local Lipschitz regularity of `arch.layerStep k θ`. -/
theorem locallyLipschitz_layerStep (arch : MLPArchitecture) (k : Fin arch.depth)
    (θ : EuclideanSpace ℝ (Fin arch.numParams)) : LocallyLipschitz (arch.layerStep k θ) := by
  have hlin : ContDiff ℝ 1
      (fun x : EuclideanSpace ℝ (Fin (arch.widths k.castSucc)) ↦
        Matrix.toEuclideanLin (arch.weightMap k θ) x + arch.biasMap k θ) :=
    (LinearMap.toContinuousLinearMap
      (Matrix.toEuclideanLin (arch.weightMap k θ))).contDiff.add contDiff_const
  exact (arch.locallyLipschitz_activations k).comp hlin.locallyLipschitz

/-- Continuity of `arch.layerStep k θ`. -/
theorem continuous_layerStep (arch : MLPArchitecture) (k : Fin arch.depth)
    (θ : EuclideanSpace ℝ (Fin arch.numParams)) : Continuous (arch.layerStep k θ) :=
  (arch.locallyLipschitz_layerStep k θ).continuous

/-- Prefix composition through the first $j$ layers ($0 \le j \le L$), applying layer $0$ first and
layer $j - 1$ last. -/
def evalUpTo (arch : MLPArchitecture) (θ : EuclideanSpace ℝ (Fin arch.numParams)) :
    ∀ j : Fin (arch.depth + 1),
      EuclideanSpace ℝ (Fin (arch.widths 0)) → EuclideanSpace ℝ (Fin (arch.widths j)) :=
  Fin.induction (fun x ↦ x) (fun k prev x ↦ arch.layerStep k θ (prev x))

@[simp, grind =]
theorem evalUpTo_zero (arch : MLPArchitecture) (θ : EuclideanSpace ℝ (Fin arch.numParams))
    (x : EuclideanSpace ℝ (Fin (arch.widths 0))) : arch.evalUpTo θ 0 x = x := by rfl

@[simp, grind =]
theorem evalUpTo_succ (arch : MLPArchitecture) (θ : EuclideanSpace ℝ (Fin arch.numParams))
    (k : Fin arch.depth) (x : EuclideanSpace ℝ (Fin (arch.widths 0))) :
    arch.evalUpTo θ k.succ x = arch.layerStep k θ (arch.evalUpTo θ k.castSucc x) := by
  simp [evalUpTo]

/-- Local Lipschitz regularity of `arch.evalUpTo θ j` for every $0 \le j \le L$. -/
theorem locallyLipschitz_evalUpTo (arch : MLPArchitecture)
    (θ : EuclideanSpace ℝ (Fin arch.numParams)) (j : Fin (arch.depth + 1)) :
    LocallyLipschitz (arch.evalUpTo θ j) := by
  induction j using Fin.induction with
  | zero => exact LocallyLipschitz.id
  | succ k ih => exact (arch.locallyLipschitz_layerStep k θ).comp ih

/-- Pointwise evaluation on $\mathbb{R}^{l_0}$ of the $L$-layer MLP composition
$\chi_L(\psi_L(\theta) \bullet + \psi_{2L}(\theta)) \circ \dots \circ
\chi_1(\psi_1(\theta) \bullet + \psi_{L+1}(\theta))$. -/
def evalPoint (arch : MLPArchitecture) (θ : EuclideanSpace ℝ (Fin arch.numParams)) :
    EuclideanSpace ℝ (Fin (arch.widths 0)) →
      EuclideanSpace ℝ (Fin (arch.widths (Fin.last arch.depth))) :=
  arch.evalUpTo θ (Fin.last arch.depth)

/-- Definitional unfolding of `MLPArchitecture.evalPoint`. -/
theorem evalPoint_def (arch : MLPArchitecture) (θ : EuclideanSpace ℝ (Fin arch.numParams)) :
    arch.evalPoint θ = arch.evalUpTo θ (Fin.last arch.depth) := by rfl

/-- Local Lipschitz regularity of `arch.evalPoint θ` on $\mathbb{R}^{l_0}$. -/
theorem locallyLipschitz_evalPoint (arch : MLPArchitecture)
    (θ : EuclideanSpace ℝ (Fin arch.numParams)) : LocallyLipschitz (arch.evalPoint θ) :=
  arch.locallyLipschitz_evalUpTo θ (Fin.last arch.depth)

/-- Continuity of `arch.evalPoint θ` on $\mathbb{R}^{l_0}$. -/
theorem continuous_evalPoint (arch : MLPArchitecture)
    (θ : EuclideanSpace ℝ (Fin arch.numParams)) : Continuous (arch.evalPoint θ) :=
  (arch.locallyLipschitz_evalPoint θ).continuous

/-- Smoothness (`ContDiff ℝ n`) of `arch.evalPoint θ` whenever every layer activation $\chi_k$ is
`ContDiff ℝ n`. -/
theorem contDiff_evalPoint_of_activations (arch : MLPArchitecture) {n : WithTop ℕ∞}
    (hact : ∀ k : Fin arch.depth, ContDiff ℝ n (arch.activations k))
    (θ : EuclideanSpace ℝ (Fin arch.numParams)) : ContDiff ℝ n (arch.evalPoint θ) := by
  suffices ∀ j : Fin (arch.depth + 1), ContDiff ℝ n (arch.evalUpTo θ j) from
    this (Fin.last arch.depth)
  intro j
  induction j using Fin.induction with
  | zero => exact contDiff_id
  | succ k ih =>
    have hstep : ContDiff ℝ n (arch.layerStep k θ) :=
      (hact k).comp ((LinearMap.toContinuousLinearMap
        (Matrix.toEuclideanLin (arch.weightMap k θ))).contDiff.add contDiff_const)
    exact hstep.comp ih

/-- Continuous realization map $\theta \mapsto v_\theta \in C^0(\Omega; \mathbb{R}^{l_L})$ of an
`MLPArchitecture` restricted to any subdomain $\Omega \subseteq \mathbb{R}^{l_0}$. -/
def realize (arch : MLPArchitecture) (Ω : Set (EuclideanSpace ℝ (Fin (arch.widths 0))))
    (θ : EuclideanSpace ℝ (Fin arch.numParams)) :
    C(Ω, EuclideanSpace ℝ (Fin (arch.widths (Fin.last arch.depth)))) where
  toFun x := arch.evalPoint θ x.1
  continuous_toFun := (arch.continuous_evalPoint θ).comp continuous_subtype_val

/-- Definitional unfolding of `MLPArchitecture.realize`. -/
theorem realize_def (arch : MLPArchitecture) (Ω : Set (EuclideanSpace ℝ (Fin (arch.widths 0))))
    (θ : EuclideanSpace ℝ (Fin arch.numParams)) :
    arch.realize Ω θ =
      ⟨fun x : Ω ↦ arch.evalPoint θ x.1,
        (arch.continuous_evalPoint θ).comp continuous_subtype_val⟩ := by rfl

@[simp, grind =]
theorem realize_apply (arch : MLPArchitecture) (Ω : Set (EuclideanSpace ℝ (Fin (arch.widths 0))))
    (θ : EuclideanSpace ℝ (Fin arch.numParams)) (x : Ω) :
    arch.realize Ω θ x = arch.evalPoint θ x.1 := by rfl

end MLPArchitecture

/-- Coordinatewise vector activation $\chi(x) = (\sigma(x_i))_{1 \le i \le k} \in \mathbb{R}^k$
induced by a scalar activation function $\sigma : \mathbb{R} \to \mathbb{R}$. -/
def componentwiseActivation (σ : ℝ → ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun i ↦ σ (x i)

/-- Definitional unfolding of `componentwiseActivation`. -/
theorem componentwiseActivation_def (σ : ℝ → ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin k)) :
    componentwiseActivation σ k x = WithLp.toLp 2 fun i ↦ σ (x i) := by rfl

@[simp, grind =]
theorem componentwiseActivation_apply (σ : ℝ → ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin k))
    (i : Fin k) : componentwiseActivation σ k x i = σ (x i) := by rfl

/-- If $\sigma : \mathbb{R} \to \mathbb{R}$ is $C^n$, then `componentwiseActivation σ k` is $C^n$
on $\mathbb{R}^k$. -/
theorem contDiff_componentwiseActivation {n : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ n σ)
    (k : ℕ) : ContDiff ℝ n (componentwiseActivation σ k) :=
  (PiLp.contDiff_toLp (p := 2)).comp
    (contDiff_pi.mpr fun i ↦
      hσ.comp ((contDiff_apply ℝ (fun _ : Fin k ↦ ℝ) i).comp (PiLp.contDiff_ofLp (p := 2))))

/-- If $\sigma : \mathbb{R} \to \mathbb{R}$ is locally Lipschitz, then
`componentwiseActivation σ k` is locally Lipschitz on $\mathbb{R}^k$. -/
theorem locallyLipschitz_componentwiseActivation {σ : ℝ → ℝ} (hσ : LocallyLipschitz σ)
    (k : ℕ) : LocallyLipschitz (componentwiseActivation σ k) := by
  have hpi : LocallyLipschitz (fun y : Fin k → ℝ ↦ fun i : Fin k ↦ σ (y i)) := by
    intro y
    choose K t ht hLip using fun i : Fin k ↦ hσ (y i)
    refine ⟨Finset.univ.sup K, ⋂ i : Fin k, (fun z : Fin k → ℝ ↦ z i) ⁻¹' t i,
      Filter.iInter_mem.mpr fun i ↦ (continuous_apply i).continuousAt (ht i), ?_⟩
    intro z₁ hz₁ z₂ hz₂
    rw [edist_pi_def]
    refine Finset.sup_le fun i _ ↦ ?_
    calc
      edist (σ (z₁ i)) (σ (z₂ i))
        ≤ K i * edist (z₁ i) (z₂ i) := hLip i (Set.mem_iInter.mp hz₁ i) (Set.mem_iInter.mp hz₂ i)
      _ ≤ (Finset.univ.sup K : ℝ≥0) * edist z₁ z₂ :=
        mul_le_mul' (ENNReal.coe_le_coe.mpr (Finset.le_sup (Finset.mem_univ i)))
          (edist_le_pi_edist z₁ z₂ i)
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)
  exact e.symm.toContinuousLinearMap.lipschitzWith.locallyLipschitz.comp
    (hpi.comp e.toContinuousLinearMap.lipschitzWith.locallyLipschitz)

/-! #### Full Unconstrained Parameter-Space Isomorphism -/

private def finSigmaEquiv {L : ℕ} (f : Fin L → ℕ) :
    (Σ k : Fin L, Fin (f k)) ≃ Fin (∑ k : Fin L, f k) :=
  Fintype.equivFinOfCardEq (by simp)

private def piProdLinearEquiv {ι : Type*} {M₁ M₂ : ι → Type*}
    [∀ i, AddCommMonoid (M₁ i)] [∀ i, AddCommMonoid (M₂ i)]
    [∀ i, Module ℝ (M₁ i)] [∀ i, Module ℝ (M₂ i)] :
    (∀ i, M₁ i × M₂ i) ≃ₗ[ℝ] (∀ i, M₁ i) × (∀ i, M₂ i) where
  toFun f := (fun i ↦ (f i).1, fun i ↦ (f i).2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p i := (p.1 i, p.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

private def rowSplitLinearEquiv (n : ℕ) : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) × ℝ where
  toFun r := (fun j ↦ r j.castSucc, r (Fin.last n))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := Fin.snoc p.1 p.2
  left_inv r := Fin.snoc_init_self r
  right_inv p := by ext j <;> simp

private def singleLayerParamLinearEquiv (m n : ℕ) :
    (Fin (m * (n + 1)) → ℝ) ≃ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m) :=
  (LinearEquiv.funCongrLeft ℝ ℝ finProdFinEquiv).trans <|
    (LinearEquiv.curry ℝ ℝ (Fin m) (Fin (n + 1))).trans <|
      (LinearEquiv.piCongrRight fun _ : Fin m ↦ rowSplitLinearEquiv n).trans <|
        piProdLinearEquiv.trans <|
          LinearEquiv.prodCongr (Matrix.ofLinearEquiv ℝ)
            (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm

/-- Full unconstrained parameter-space continuous linear isomorphism between
$\mathbb{R}^p$ with $p = \sum_{i=1}^L l_i (l_{i-1} + 1)$ and the product space
$\bigl(\prod_{i=1}^L \mathbb{R}^{l_i \times l_{i-1}}\bigr) \times \bigl(\prod_{i=1}^L
\mathbb{R}^{l_i}\bigr)$ of layerwise weight matrices and bias vectors. -/
def mlpFullParamEquiv (L : ℕ) (widths : Fin (L + 1) → ℕ) :
    EuclideanSpace ℝ (Fin (∑ k : Fin L, widths k.succ * (widths k.castSucc + 1))) ≃L[ℝ]
      (∀ k : Fin L, Matrix (Fin (widths k.succ)) (Fin (widths k.castSucc)) ℝ) ×
        (∀ k : Fin L, EuclideanSpace ℝ (Fin (widths k.succ))) :=
  LinearEquiv.toContinuousLinearEquiv <|
    (WithLp.linearEquiv 2 ℝ _).trans <|
      (LinearEquiv.funCongrLeft ℝ ℝ
        (finSigmaEquiv (fun k : Fin L ↦ widths k.succ * (widths k.castSucc + 1)))).trans <|
        (LinearEquiv.piCurry ℝ (fun (k : Fin L) (_ : Fin (widths k.succ * (widths k.castSucc + 1)))
          ↦ ℝ)).trans <|
          (LinearEquiv.piCongrRight fun k : Fin L ↦
            singleLayerParamLinearEquiv (widths k.succ) (widths k.castSucc)).trans
            piProdLinearEquiv

/-- Canonical unconstrained `MLPArchitecture` of depth $L$ and widths $(l_i)_{0 \le i \le L}$ with
full parameter count $p = \sum_{i=1}^L l_i (l_{i-1} + 1)$ and chart `mlpFullParamEquiv L widths`. -/
def MLPArchitecture.unconstrained (depth : ℕ) (widths : Fin (depth + 1) → ℕ)
    (activations :
      ∀ k : Fin depth,
        EuclideanSpace ℝ (Fin (widths k.succ)) → EuclideanSpace ℝ (Fin (widths k.succ)))
    (hLip : ∀ k : Fin depth, LocallyLipschitz (activations k))
    (hone : 1 ≤ ∑ k : Fin depth, widths k.succ * (widths k.castSucc + 1)) :
    MLPArchitecture where
  depth := depth
  widths := widths
  activations := activations
  locallyLipschitz_activations := hLip
  numParams := ∑ k : Fin depth, widths k.succ * (widths k.castSucc + 1)
  one_le_numParams := hone
  numParams_le_full := le_rfl
  weightMap k θ := (mlpFullParamEquiv depth widths θ).1 k
  biasMap k θ := (mlpFullParamEquiv depth widths θ).2 k
  contDiff_weightMap k :=
    ((ContinuousLinearMap.proj k).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp
        (mlpFullParamEquiv depth widths).toContinuousLinearMap)).contDiff
  contDiff_biasMap k :=
    ((ContinuousLinearMap.proj k).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp
        (mlpFullParamEquiv depth widths).toContinuousLinearMap)).contDiff

/-! #### Concrete `Real.tanh` MLP Instantiation and Parameter-Dependent Tangent Spaces -/

private lemma hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh ((Real.cosh x ^ 2)⁻¹) x := by
  have hfun : Real.tanh = fun y : ℝ ↦ Real.sinh y / Real.cosh y :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [hfun]
  convert (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne' using 1
  have hsq : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
  rw [← one_div]; congr 1; linarith

private lemma deriv_tanh_eq (x : ℝ) : deriv Real.tanh x = (Real.cosh x ^ 2)⁻¹ :=
  (hasDerivAt_tanh x).deriv

private lemma abs_tanh_le_one (x : ℝ) : |Real.tanh x| ≤ 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos x),
    div_le_one (Real.cosh_pos x)]
  have hsq : Real.sinh x ^ 2 ≤ Real.cosh x ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq x]
  simpa [abs_of_pos (Real.cosh_pos x)] using sq_le_sq.mp hsq

private lemma abs_deriv_tanh_le_one (x : ℝ) : |deriv Real.tanh x| ≤ 1 := by
  rw [deriv_tanh_eq, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
  exact inv_le_one_of_one_le₀ (by nlinarith [Real.one_le_cosh x])

/-- `Real.tanh` is globally $1$-Lipschitz on $\mathbb{R}$, proved via its bounded derivative
$|\mathrm{tanh}'(x)| = \mathrm{cosh}(x)^{-2} \le 1$. -/
theorem lipschitzWith_tanh : LipschitzWith 1 Real.tanh :=
  lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (hasDerivAt_tanh x).differentiableAt) fun x ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_one]
    exact abs_deriv_tanh_le_one x

/-- Local Lipschitz regularity $\mathrm{tanh} \in W_{\mathrm{loc}}^{1,\infty}(\mathbb{R};
\mathbb{R})$ of the hyperbolic tangent activation. -/
theorem locallyLipschitz_tanh : LocallyLipschitz Real.tanh :=
  lipschitzWith_tanh.locallyLipschitz

private lemma lipschitzWith_deriv_tanh : LipschitzWith 2 (deriv Real.tanh) := by
  have hd : ∀ x : ℝ,
      HasDerivAt (deriv Real.tanh) (-2 * Real.sinh x / Real.cosh x ^ 3) x := fun x ↦ by
    have hfun : deriv Real.tanh = fun y : ℝ ↦ (Real.cosh y * Real.cosh y)⁻¹ := by
      ext y; rw [deriv_tanh_eq, sq]
    rw [hfun]
    have hmul : HasDerivAt (fun y : ℝ ↦ Real.cosh y * Real.cosh y)
        (Real.sinh x * Real.cosh x + Real.cosh x * Real.sinh x) x :=
      (Real.hasDerivAt_cosh x).fun_mul (Real.hasDerivAt_cosh x)
    have hne : Real.cosh x * Real.cosh x ≠ 0 :=
      mul_ne_zero (Real.cosh_pos x).ne' (Real.cosh_pos x).ne'
    convert hmul.fun_inv hne using 1
    have hne1 : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
    field_simp [hne1]
    ring
  refine lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (hd x).differentiableAt) fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, (hd x).deriv, NNReal.coe_ofNat]
  have hcosh1 : 1 ≤ Real.cosh x := Real.one_le_cosh x
  have hcosh_pos : 0 < Real.cosh x := Real.cosh_pos x
  have hsinh_le : |Real.sinh x| ≤ Real.cosh x := by
    have h := abs_tanh_le_one x
    rwa [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos hcosh_pos, div_le_one hcosh_pos] at h
  have hpow3 : 0 < Real.cosh x ^ 3 := pow_pos hcosh_pos 3
  rw [abs_div, abs_mul, abs_neg, abs_two, abs_of_pos hpow3, div_le_iff₀ hpow3]
  nlinarith [sq_nonneg (Real.cosh x - 1)]

private lemma abs_tanh_taylor_remainder (a h : ℝ) :
    |Real.tanh (a + h) - Real.tanh a - deriv Real.tanh a * h| ≤ 2 * h ^ 2 := by
  let φ : ℝ → ℝ := fun y ↦ Real.tanh y - deriv Real.tanh a * y
  have hφ_deriv : ∀ y : ℝ, HasDerivAt φ (deriv Real.tanh y - deriv Real.tanh a) y := fun y ↦ by
    have h1 : HasDerivAt Real.tanh (deriv Real.tanh y) y := by
      rw [deriv_tanh_eq]; exact hasDerivAt_tanh y
    have h2 : HasDerivAt (fun z : ℝ ↦ deriv Real.tanh a * z) (deriv Real.tanh a) y := by
      simpa using (hasDerivAt_id' y).const_mul (deriv Real.tanh a)
    exact h1.fun_sub h2
  have hbound : ∀ y ∈ segment ℝ a (a + h),
      ‖deriv Real.tanh y - deriv Real.tanh a‖ ≤ 2 * |h| := by
    intro y hy
    rw [Real.norm_eq_abs, ← Real.dist_eq]
    have hlip := lipschitzWith_deriv_tanh.dist_le_mul y a
    rw [NNReal.coe_ofNat] at hlip
    have hseg : dist y a ≤ |h| := by
      rw [segment_eq_image] at hy
      rcases hy with ⟨t, ht, rfl⟩
      simp only [smul_eq_mul, Real.dist_eq]
      have hcalc : (1 - t) * a + t * (a + h) - a = t * h := by ring
      rw [hcalc, abs_mul, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (abs_nonneg h) ht.2
    exact hlip.trans (mul_le_mul_of_nonneg_left hseg zero_le_two)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ ↦ (hφ_deriv y).hasDerivWithinAt) hbound (convex_segment a (a + h))
    (left_mem_segment ℝ a (a + h)) (right_mem_segment ℝ a (a + h))
  have hdiff : φ (a + h) - φ a = Real.tanh (a + h) - Real.tanh a - deriv Real.tanh a * h := by
    simp only [φ]; ring
  have harg : (a + h) - a = h := by ring
  have habs : |h| * |h| = h ^ 2 := by rw [← sq, sq_abs]
  rw [hdiff, harg, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  linarith

private def postcompTanh {K : Type*} [TopologicalSpace K] (f : C(K, ℝ)) : C(K, ℝ) :=
  ⟨fun x ↦ Real.tanh (f x), lipschitzWith_tanh.continuous.comp f.continuous⟩

private def postcompTanhDeriv {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (f : C(K, ℝ)) : C(K, ℝ) →L[ℝ] C(K, ℝ) :=
  ContinuousLinearMap.mulLeftRight ℝ C(K, ℝ)
    ⟨fun x ↦ deriv Real.tanh (f x), lipschitzWith_deriv_tanh.continuous.comp f.continuous⟩ 1

private lemma hasFDerivAt_postcompTanh {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (f : C(K, ℝ)) : HasFDerivAt postcompTanh (postcompTanhDeriv f) f := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : C(K, ℝ)) (half_pos hc)] with h hh
  have hh_norm : ‖h‖ < c / 2 := by simpa [dist_zero_right] using hh
  have hrem : ‖postcompTanh (f + h) - postcompTanh f - postcompTanhDeriv f h‖ ≤ 2 * ‖h‖ ^ 2 := by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
    have hx : ‖(postcompTanh (f + h) - postcompTanh f - postcompTanhDeriv f h) x‖ =
        |Real.tanh (f x + h x) - Real.tanh (f x) - deriv Real.tanh (f x) * h x| := by
      simp [postcompTanh, postcompTanhDeriv, Real.norm_eq_abs]
    rw [hx]
    have hle : (h x) ^ 2 ≤ ‖h‖ ^ 2 :=
      sq_le_sq.mpr
        (by simpa [abs_of_nonneg (norm_nonneg h)] using ContinuousMap.norm_coe_le_norm h x)
    exact (abs_tanh_taylor_remainder (f x) (h x)).trans (mul_le_mul_of_nonneg_left hle zero_le_two)
  calc
    ‖postcompTanh (f + h) - postcompTanh f - postcompTanhDeriv f h‖ ≤ 2 * ‖h‖ ^ 2 := hrem
    _ ≤ c * ‖h‖ := by nlinarith [norm_nonneg h]

/-- Layer-width profile `(1, 2, 1)` for `tanhTwoLayerMLP`. -/
abbrev tanhTwoLayerWidths : Fin 3 → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 1

private def tanhTwoLayerWeight :
    ∀ k : Fin 2,
      EuclideanSpace ℝ (Fin 7) →
        Matrix (Fin (tanhTwoLayerWidths k.succ)) (Fin (tanhTwoLayerWidths k.castSucc)) ℝ
  | 0, θ => Matrix.of fun i _ ↦ if i = (0 : Fin 2) then θ 0 else θ 1
  | 1, θ => Matrix.of fun _ j ↦ if j = (0 : Fin 2) then θ 4 else θ 5

private def tanhTwoLayerBias :
    ∀ k : Fin 2, EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (tanhTwoLayerWidths k.succ))
  | 0, θ => WithLp.toLp 2 fun i ↦ if i = (0 : Fin 2) then θ 2 else θ 3
  | 1, θ => WithLp.toLp 2 fun _ ↦ θ 6

private lemma contDiff_coord7 (idx : Fin 7) :
    ContDiff ℝ 1 (fun θ : EuclideanSpace ℝ (Fin 7) ↦ θ idx) :=
  (contDiff_apply ℝ (fun _ : Fin 7 ↦ ℝ) idx).comp (PiLp.contDiff_ofLp (p := 2))

private lemma contDiff_tanhTwoLayerWeight (k : Fin 2) : ContDiff ℝ 1 (tanhTwoLayerWeight k) := by
  fin_cases k
  · refine contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun _ ↦ ?_
    by_cases hi : i = (0 : Fin 2) <;> simp [tanhTwoLayerWeight, hi, contDiff_coord7]
  · refine contDiff_pi.mpr fun _ ↦ contDiff_pi.mpr fun j ↦ ?_
    by_cases hj : j = (0 : Fin 2) <;> simp [tanhTwoLayerWeight, hj, contDiff_coord7]

private lemma contDiff_tanhTwoLayerBias (k : Fin 2) : ContDiff ℝ 1 (tanhTwoLayerBias k) := by
  fin_cases k
  · refine (PiLp.contDiff_toLp (p := 2)).comp (contDiff_pi.mpr fun i ↦ ?_)
    by_cases hi : i = (0 : Fin 2) <;> simp [hi, contDiff_coord7]
  · exact (PiLp.contDiff_toLp (p := 2)).comp (contDiff_pi.mpr fun _ ↦ contDiff_coord7 6)

/-- Concrete non-degenerate two-layer `Real.tanh` MLP architecture (`depth = 2`, widths
$(1, 2, 1)$, full unconstrained parameter count $p = 7$). -/
def tanhTwoLayerMLP : MLPArchitecture where
  depth := 2
  widths := tanhTwoLayerWidths
  activations k := componentwiseActivation Real.tanh (tanhTwoLayerWidths k.succ)
  locallyLipschitz_activations _ := locallyLipschitz_componentwiseActivation locallyLipschitz_tanh _
  numParams := 7
  one_le_numParams := by decide
  numParams_le_full := by decide
  weightMap := tanhTwoLayerWeight
  biasMap := tanhTwoLayerBias
  contDiff_weightMap := contDiff_tanhTwoLayerWeight
  contDiff_biasMap := contDiff_tanhTwoLayerBias

@[simp, grind =] theorem tanhTwoLayerMLP_depth : tanhTwoLayerMLP.depth = 2 := by rfl
@[simp, grind =] theorem tanhTwoLayerMLP_numParams : tanhTwoLayerMLP.numParams = 7 := by rfl

private abbrev tanhOutZero : Fin (tanhTwoLayerMLP.widths (Fin.last tanhTwoLayerMLP.depth)) :=
  ⟨0, by decide⟩

/-- Scalar continuous-function parametric model $\theta \mapsto v_\theta \in C([0, 1]; \mathbb{R})$
realized on $[0, 1]$ by `tanhTwoLayerMLP`. -/
def tanhMLPContModel
    (θ : EuclideanSpace ℝ (Fin tanhTwoLayerMLP.numParams)) : C(Set.Icc (0 : ℝ) 1, ℝ) where
  toFun s := tanhTwoLayerMLP.evalPoint θ (WithLp.toLp 2 fun _ ↦ s.1) tanhOutZero
  continuous_toFun := by
    have hin : Continuous fun s : Set.Icc (0 : ℝ) 1 ↦
        (WithLp.toLp 2 (fun _ ↦ s.1) : EuclideanSpace ℝ (Fin (tanhTwoLayerMLP.widths 0))) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_subtype_val)
    exact ((EuclideanSpace.proj tanhOutZero).continuous.comp
      (tanhTwoLayerMLP.continuous_evalPoint θ)).comp hin

private instance instIsFiniteMeasureRestrictIoo :
    MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  ⟨by simp⟩

private def extendIccBCF (g : C(Set.Icc (0 : ℝ) 1, ℝ)) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ℝ ↦ g (Set.projIcc 0 1 zero_le_one x))
    (g.continuous.comp continuous_projIcc) ‖g‖
    (fun x ↦ ContinuousMap.norm_coe_le_norm g (Set.projIcc 0 1 zero_le_one x))

private def extendIccCLM : C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] BoundedContinuousFunction ℝ ℝ :=
  LinearMap.mkContinuous
    { toFun := extendIccBCF
      map_add' := fun _ _ ↦ by ext x; rfl
      map_smul' := fun _ _ ↦ by ext x; rfl } 1
    (fun g ↦ by
      rw [one_mul]
      exact (BoundedContinuousFunction.norm_le (norm_nonneg g)).mpr fun x ↦
        ContinuousMap.norm_coe_le_norm g _)

/-- Continuous linear restriction-and-$L^2$-inclusion operator
$C([0, 1]; \mathbb{R}) \to_L L^2((0, 1))$ sending $g \in C([0, 1]; \mathbb{R})$ to its equivalence
class in `MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo 0 1))`. -/
def iccToLpIoo :
    C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  (BoundedContinuousFunction.toLp 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) ℝ).comp
    extendIccCLM

/-- Injectivity of `iccToLpIoo` from $C([0, 1]; \mathbb{R})$ into $L^2((0, 1))$. -/
theorem iccToLpIoo_injective : Function.Injective iccToLpIoo := by
  intro g₁ g₂ h
  have h₁ := BoundedContinuousFunction.coeFn_toLp (p := 2)
    (μ := MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) (𝕜 := ℝ) (extendIccBCF g₁)
  have h₂ := BoundedContinuousFunction.coeFn_toLp (p := 2)
    (μ := MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) (𝕜 := ℝ) (extendIccBCF g₂)
  have heq :
      ((BoundedContinuousFunction.toLp 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) ℝ
          (extendIccBCF g₁)) : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
        ((BoundedContinuousFunction.toLp 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) ℝ
          (extendIccBCF g₂)) : ℝ → ℝ) :=
    Filter.EventuallyEq.of_eq (congrArg (fun f : MeasureTheory.Lp ℝ 2 _ ↦ (f : ℝ → ℝ)) h)
  have heqOn_Ioo : Set.EqOn (extendIccBCF g₁) (extendIccBCF g₂) (Set.Ioo (0 : ℝ) 1) :=
    MeasureTheory.Measure.eqOn_open_of_ae_eq (h₁.symm.trans (heq.trans h₂)) isOpen_Ioo
      (extendIccBCF g₁).continuous.continuousOn (extendIccBCF g₂).continuous.continuousOn
  have heqOn_Icc : Set.EqOn (extendIccBCF g₁) (extendIccBCF g₂) (Set.Icc (0 : ℝ) 1) := by
    rw [← closure_Ioo (zero_ne_one' ℝ)]
    exact heqOn_Ioo.of_subset_closure (extendIccBCF g₁).continuous.continuousOn
      (extendIccBCF g₂).continuous.continuousOn subset_closure Set.Subset.rfl
  ext s
  simpa [extendIccBCF, Set.projIcc_of_mem zero_le_one s.2] using heqOn_Icc s.2

/-- Hilbert-space parametric model $\theta \mapsto v_\theta \in L^2((0, 1))$ induced by the
two-layer `Real.tanh` MLP architecture `tanhTwoLayerMLP`. -/
def tanhMLPL2Model :
    EuclideanSpace ℝ (Fin tanhTwoLayerMLP.numParams) →
      MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  compoundParamModel iccToLpIoo tanhMLPContModel

/-- Definitional unfolding of `tanhMLPL2Model`. -/
theorem tanhMLPL2Model_def :
    tanhMLPL2Model = compoundParamModel iccToLpIoo tanhMLPContModel := by rfl

private def coordIcc : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
private def oneIcc : C(Set.Icc (0 : ℝ) 1, ℝ) := ContinuousMap.const _ 1

private def paramProj (idx : Fin 7) :
    EuclideanSpace ℝ (Fin tanhTwoLayerMLP.numParams) →L[ℝ] ℝ :=
  EuclideanSpace.proj idx

@[simp]
private lemma paramProj_toLp (idx : Fin 7) (f : Fin 7 → ℝ) :
    paramProj idx (WithLp.toLp 2 f) = f idx :=
  rfl

private def hidden0 (θ : EuclideanSpace ℝ (Fin tanhTwoLayerMLP.numParams)) :
    C(Set.Icc (0 : ℝ) 1, ℝ) :=
  postcompTanh (paramProj 0 θ • coordIcc + paramProj 2 θ • oneIcc)

private def hidden1 (θ : EuclideanSpace ℝ (Fin tanhTwoLayerMLP.numParams)) :
    C(Set.Icc (0 : ℝ) 1, ℝ) :=
  postcompTanh (paramProj 1 θ • coordIcc + paramProj 3 θ • oneIcc)

private lemma tanhMLPContModel_eq (θ : EuclideanSpace ℝ (Fin tanhTwoLayerMLP.numParams)) :
    tanhMLPContModel θ =
      postcompTanh
        ((paramProj 4 θ • hidden0 θ + paramProj 5 θ • hidden1 θ) + paramProj 6 θ • oneIcc) := by
  ext s
  have hvec : tanhTwoLayerMLP.evalPoint θ (WithLp.toLp 2 fun _ ↦ s.1) =
      componentwiseActivation Real.tanh (tanhTwoLayerMLP.widths (Fin.last tanhTwoLayerMLP.depth))
        (Matrix.toEuclideanLin (tanhTwoLayerWeight 1 θ)
          (componentwiseActivation Real.tanh 2
            (Matrix.toEuclideanLin (tanhTwoLayerWeight 0 θ) (WithLp.toLp 2 fun _ ↦ s.1) +
              tanhTwoLayerBias 0 θ)) + tanhTwoLayerBias 1 θ) := by
    unfold tanhTwoLayerMLP at *
    exact (MLPArchitecture.evalUpTo_succ _ θ 1 _).trans
      (congrArg (MLPArchitecture.layerStep _ 1 θ)
        ((MLPArchitecture.evalUpTo_succ _ θ 0 _).trans
          (congrArg (MLPArchitecture.layerStep _ 0 θ)
            (MLPArchitecture.evalUpTo_zero _ θ _))))
  have hs := congrArg
    (fun v : EuclideanSpace ℝ (Fin (tanhTwoLayerMLP.widths (Fin.last tanhTwoLayerMLP.depth))) ↦
      v.ofLp tanhOutZero) hvec
  refine hs.trans ?_
  change (componentwiseActivation Real.tanh 1 _).ofLp (0 : Fin 1) = _
  dsimp only [tanhTwoLayerWidths, tanhTwoLayerWeight, tanhTwoLayerBias, postcompTanh, hidden0,
    hidden1, paramProj, coordIcc, oneIcc]
  simp only [componentwiseActivation_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.of_apply, Fin.isValue, PiLp.add_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    ContinuousMap.coe_mk, ContinuousMap.const_apply, EuclideanSpace.proj, smul_eq_mul, mul_one]
  congr 1
  let w : Fin 7 → ℝ := θ.ofLp
  change (∑ x : Fin 2,
      (if x = 0 then w 4 else w 5) *
        Real.tanh ((∑ _ : Fin 1, (if x = 0 then w 0 else w 1) * s.1) +
          if x = 0 then w 2 else w 3)) + w 6 =
    (w 4 * Real.tanh (w 0 * s.1 + w 2) + w 5 * Real.tanh (w 1 * s.1 + w 3)) + w 6
  simp only [Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, one_ne_zero, ite_true, ite_false]

private def tanhMLPContDeriv
    (θ : EuclideanSpace ℝ (Fin tanhTwoLayerMLP.numParams)) :
    EuclideanSpace ℝ (Fin tanhTwoLayerMLP.numParams) →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ) :=
  (postcompTanhDeriv
    ((paramProj 4 θ • hidden0 θ + paramProj 5 θ • hidden1 θ) + paramProj 6 θ • oneIcc)).comp
    (((paramProj 4 θ • (postcompTanhDeriv (paramProj 0 θ • coordIcc + paramProj 2 θ • oneIcc)).comp
        ((paramProj 0).smulRight coordIcc + (paramProj 2).smulRight oneIcc) +
      (paramProj 4).smulRight (hidden0 θ)) +
      (paramProj 5 θ • (postcompTanhDeriv (paramProj 1 θ • coordIcc + paramProj 3 θ • oneIcc)).comp
        ((paramProj 1).smulRight coordIcc + (paramProj 3).smulRight oneIcc) +
      (paramProj 5).smulRight (hidden1 θ))) +
      (paramProj 6).smulRight oneIcc)

private lemma hasFDerivAt_tanhMLPContModel
    (θ : EuclideanSpace ℝ (Fin tanhTwoLayerMLP.numParams)) :
    HasFDerivAt tanhMLPContModel (tanhMLPContDeriv θ) θ := by
  have hh0 : HasFDerivAt hidden0
      ((postcompTanhDeriv (paramProj 0 θ • coordIcc + paramProj 2 θ • oneIcc)).comp
        ((paramProj 0).smulRight coordIcc + (paramProj 2).smulRight oneIcc)) θ :=
    (hasFDerivAt_postcompTanh _).comp θ
      (((paramProj 0).hasFDerivAt.smul_const coordIcc).add
        ((paramProj 2).hasFDerivAt.smul_const oneIcc))
  have hh1 : HasFDerivAt hidden1
      ((postcompTanhDeriv (paramProj 1 θ • coordIcc + paramProj 3 θ • oneIcc)).comp
        ((paramProj 1).smulRight coordIcc + (paramProj 3).smulRight oneIcc)) θ :=
    (hasFDerivAt_postcompTanh _).comp θ
      (((paramProj 1).hasFDerivAt.smul_const coordIcc).add
        ((paramProj 3).hasFDerivAt.smul_const oneIcc))
  have hinner := (((paramProj 4).hasFDerivAt.smul hh0).add
    ((paramProj 5).hasFDerivAt.smul hh1)).add
    ((paramProj 6).hasFDerivAt.smul_const oneIcc)
  refine ((hasFDerivAt_postcompTanh _).comp θ hinner).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ ?_)
  exact tanhMLPContModel_eq x

/-- Differentiability of `tanhMLPContModel` on $\mathbb{R}^7$. -/
theorem differentiable_tanhMLPContModel : Differentiable ℝ tanhMLPContModel :=
  fun θ ↦ (hasFDerivAt_tanhMLPContModel θ).differentiableAt

/-- Differentiability of the $L^2((0, 1))$-valued neural parametric model `tanhMLPL2Model`. -/
theorem differentiable_tanhMLPL2Model : Differentiable ℝ tanhMLPL2Model :=
  fun θ ↦ differentiableAt_compoundParamModel_clm iccToLpIoo (differentiable_tanhMLPContModel θ)

/-- Concrete parameter vector $\theta_2 = e_0 \in \mathbb{R}^7$ for `tanhTwoLayerMLP` activating the
first hidden weight $W_0(0, 0) = 1$ with all remaining weights and biases set to $0$. -/
def tanhMLPActiveParam : EuclideanSpace ℝ (Fin tanhTwoLayerMLP.numParams) :=
  WithLp.toLp 2 fun i : Fin 7 ↦ if i = 0 then 1 else 0

private def tanhMLPTestDir : EuclideanSpace ℝ (Fin tanhTwoLayerMLP.numParams) :=
  WithLp.toLp 2 fun i : Fin 7 ↦ if i = 4 then 1 else 0

/-- Nonlinearity of neural tangent spaces: at $\theta_1 = 0$ and
$\theta_2 = \text{`tanhMLPActiveParam`}$, the tangent spaces of `tanhMLPContModel` in
$C([0, 1]; \mathbb{R})$ are distinct. -/
theorem paramTangentSpace_tanhMLPContModel_ne :
    paramTangentSpace tanhMLPContModel 0 ≠
      paramTangentSpace tanhMLPContModel tanhMLPActiveParam := by
  intro heq
  have hderiv0 : deriv Real.tanh 0 = 1 := by simp [deriv_tanh_eq]
  have hfderiv0 : ∀ ξ, fderiv ℝ tanhMLPContModel 0 ξ = paramProj 6 ξ • oneIcc := fun ξ ↦ by
    rw [(hasFDerivAt_tanhMLPContModel 0).fderiv]
    ext s
    simp [tanhMLPContDeriv, hidden0, hidden1, postcompTanh, postcompTanhDeriv, oneIcc, hderiv0]
  have h_eval2 : tanhMLPContDeriv tanhMLPActiveParam tanhMLPTestDir = postcompTanh coordIcc := by
    ext s
    simp [tanhMLPContDeriv, tanhMLPActiveParam, tanhMLPTestDir, hidden0, hidden1,
      postcompTanh, postcompTanhDeriv, coordIcc, oneIcc, hderiv0]
  have hmem2 : postcompTanh coordIcc ∈ paramTangentSpace tanhMLPContModel tanhMLPActiveParam :=
    mem_paramTangentSpace_iff.mpr ⟨tanhMLPTestDir, by
      rw [(hasFDerivAt_tanhMLPContModel tanhMLPActiveParam).fderiv, h_eval2]⟩
  rw [← heq, mem_paramTangentSpace_iff] at hmem2
  obtain ⟨ξ, hξ⟩ := hmem2
  rw [hfderiv0 ξ] at hξ
  have hd0_eq_zero : paramProj 6 ξ = 0 := by
    simpa [oneIcc, postcompTanh, coordIcc] using
      DFunLike.congr_fun hξ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  have h_at_1 := DFunLike.congr_fun hξ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
  simp only [hd0_eq_zero, zero_smul, ContinuousMap.zero_apply, postcompTanh,
    ContinuousMap.coe_mk, coordIcc] at h_at_1
  have htanh1_pos : 0 < Real.tanh 1 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr one_pos) (Real.cosh_pos 1)
  linarith

/-- Parameter-dependence of neural tangent spaces in $L^2((0, 1))$: the Hilbert-space tangent
spaces $T_\theta \mathcal{M}_v \subseteq L^2((0, 1))$ of `tanhMLPL2Model` at $\theta_1 = 0$ and
$\theta_2 = \text{`tanhMLPActiveParam`}$ are distinct, contrasting nonlinear neural manifolds with
parameter-independent linear Galerkin models (`paramTangentSpace_linearParamModel`). -/
theorem paramTangentSpace_tanhMLPL2Model_ne :
    paramTangentSpace tanhMLPL2Model 0 ≠
      paramTangentSpace tanhMLPL2Model tanhMLPActiveParam := by
  rw [tanhMLPL2Model_def,
    paramTangentSpace_compoundParamModel_clm iccToLpIoo (differentiable_tanhMLPContModel 0),
    paramTangentSpace_compoundParamModel_clm iccToLpIoo
      (differentiable_tanhMLPContModel tanhMLPActiveParam)]
  intro heq
  exact paramTangentSpace_tanhMLPContModel_ne
    (Submodule.map_injective_of_injective iccToLpIoo_injective heq)

/-- Existential witness that the $L^2((0, 1))$ parametric model induced by `tanhTwoLayerMLP` has
parameter-dependent tangent spaces. -/
theorem exists_paramTangentSpace_tanhMLPL2Model_ne :
    ∃ θ₁ θ₂ : EuclideanSpace ℝ (Fin tanhTwoLayerMLP.numParams),
      paramTangentSpace tanhMLPL2Model θ₁ ≠ paramTangentSpace tanhMLPL2Model θ₂ :=
  ⟨0, tanhMLPActiveParam, paramTangentSpace_tanhMLPL2Model_ne⟩

end MLPArchitecture

/-! ### 3. Physics-Informed Neural Networks: Functional and Collocation Losses (§2.5) -/

section PINNFunctional

variable {p : ℕ} {α β ℋ : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ_Ω : MeasureTheory.Measure α} {μ_bdry : MeasureTheory.Measure β}
  [NormedAddCommGroup ℋ] [NormedSpace ℝ ℋ]
  (D : ℋ →L[ℝ] MeasureTheory.Lp ℝ 2 μ_Ω) (B : ℋ →L[ℝ] MeasureTheory.Lp ℝ 2 μ_bdry)

/-- Continuous linear operator $(D, B) : \mathcal{H} \to_L L^2(\Omega) \times L^2(\partial\Omega)$
into the Hilbert target space `PINNTargetSpace μ_Ω μ_bdry`. -/
def bvpPairCLM : ℋ →L[ℝ] PINNTargetSpace μ_Ω μ_bdry :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ
    (MeasureTheory.Lp ℝ 2 μ_Ω)
    (MeasureTheory.Lp ℝ 2 μ_bdry)).symm.toContinuousLinearMap.comp (D.prod B)

/-- Definitional unfolding of `bvpPairCLM`. -/
theorem bvpPairCLM_def (u : ℋ) : bvpPairCLM D B u = WithLp.toLp 2 (D u, B u) := by rfl

@[simp, grind =]
theorem bvpPairCLM_fst (u : ℋ) : WithLp.fst (bvpPairCLM D B u) = D u := by rfl

@[simp, grind =]
theorem bvpPairCLM_snd (u : ℋ) : WithLp.snd (bvpPairCLM D B u) = B u := by rfl

/-- Compound PINN parametric model $\Gamma^{D, B} = (D, B) \circ v : \mathbb{R}^p \to
L^2(\Omega) \times L^2(\partial\Omega)$ mapping $\theta \mapsto (D[v_\theta], B[v_\theta])$. -/
def pinnCompoundModel (v : EuclideanSpace ℝ (Fin p) → ℋ) :
    EuclideanSpace ℝ (Fin p) → PINNTargetSpace μ_Ω μ_bdry :=
  compoundParamModel (bvpPairCLM D B) v

/-- Definitional unfolding of `pinnCompoundModel`. -/
theorem pinnCompoundModel_def (v : EuclideanSpace ℝ (Fin p) → ℋ) :
    pinnCompoundModel D B v = compoundParamModel (bvpPairCLM D B) v := by rfl

@[simp, grind =]
theorem pinnCompoundModel_apply (v : EuclideanSpace ℝ (Fin p) → ℋ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    pinnCompoundModel D B v θ = WithLp.toLp 2 (D (v θ), B (v θ)) := by
  rw [pinnCompoundModel_def, compoundParamModel_apply, bvpPairCLM_def]

/-- Coordinate parameter derivative of `pinnCompoundModel D B v` at a differentiable point
$\theta$. -/
theorem paramDeriv_pinnCompoundModel {v : EuclideanSpace ℝ (Fin p) → ℋ}
    {θ : EuclideanSpace ℝ (Fin p)} (hv : DifferentiableAt ℝ v θ) (i : Fin p) :
    paramDeriv (pinnCompoundModel D B v) θ i =
      WithLp.toLp 2 (D (paramDeriv v θ i), B (paramDeriv v θ i)) := by
  rw [pinnCompoundModel_def, paramDeriv_compoundParamModel_clm (bvpPairCLM D B) hv i,
    bvpPairCLM_def]

/-- Tangent space of `pinnCompoundModel D B v` at a differentiable point $\theta$. -/
theorem paramTangentSpace_pinnCompoundModel {v : EuclideanSpace ℝ (Fin p) → ℋ}
    {θ : EuclideanSpace ℝ (Fin p)} (hv : DifferentiableAt ℝ v θ) :
    paramTangentSpace (pinnCompoundModel D B v) θ =
      (paramTangentSpace v θ).map (bvpPairCLM D B).toLinearMap := by
  rw [pinnCompoundModel_def, paramTangentSpace_compoundParamModel_clm (bvpPairCLM D B) hv]

/-- Functional PINN residual $r_\theta^{D, B} = \Gamma_\theta^{D, B} - (f, g_{\mathrm{bc}}) =
(D[v_\theta] - f, B[v_\theta] - g_{\mathrm{bc}})$ in `PINNTargetSpace μ_Ω μ_bdry`. -/
def pinnFunctionalResidual (v : EuclideanSpace ℝ (Fin p) → ℋ)
    (f : MeasureTheory.Lp ℝ 2 μ_Ω) (g_bc : MeasureTheory.Lp ℝ 2 μ_bdry) :
    EuclideanSpace ℝ (Fin p) → PINNTargetSpace μ_Ω μ_bdry :=
  functionalResidual (pinnCompoundModel D B v) (WithLp.toLp 2 (f, g_bc))

/-- Definitional unfolding of `pinnFunctionalResidual`. -/
theorem pinnFunctionalResidual_def (v : EuclideanSpace ℝ (Fin p) → ℋ)
    (f : MeasureTheory.Lp ℝ 2 μ_Ω) (g_bc : MeasureTheory.Lp ℝ 2 μ_bdry) :
    pinnFunctionalResidual D B v f g_bc =
      functionalResidual (pinnCompoundModel D B v) (WithLp.toLp 2 (f, g_bc)) := by rfl

@[simp, grind =]
theorem pinnFunctionalResidual_apply (v : EuclideanSpace ℝ (Fin p) → ℋ)
    (f : MeasureTheory.Lp ℝ 2 μ_Ω) (g_bc : MeasureTheory.Lp ℝ 2 μ_bdry)
    (θ : EuclideanSpace ℝ (Fin p)) :
    pinnFunctionalResidual D B v f g_bc θ = WithLp.toLp 2 (D (v θ) - f, B (v θ) - g_bc) := by
  rw [pinnFunctionalResidual_def, functionalResidual_apply, pinnCompoundModel_apply]
  rfl

/-- Functional PINN loss $\ell(\theta) = \|r_\theta^{D, B}\|_{\mathcal{Y}}^2$ measuring the squared
$L^2(\Omega) \times L^2(\partial\Omega)$ norm of `pinnFunctionalResidual`. -/
def pinnFunctionalLoss (v : EuclideanSpace ℝ (Fin p) → ℋ)
    (f : MeasureTheory.Lp ℝ 2 μ_Ω) (g_bc : MeasureTheory.Lp ℝ 2 μ_bdry)
    (θ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ‖pinnFunctionalResidual D B v f g_bc θ‖ ^ 2

/-- Definitional unfolding of `pinnFunctionalLoss`. -/
theorem pinnFunctionalLoss_def (v : EuclideanSpace ℝ (Fin p) → ℋ)
    (f : MeasureTheory.Lp ℝ 2 μ_Ω) (g_bc : MeasureTheory.Lp ℝ 2 μ_bdry)
    (θ : EuclideanSpace ℝ (Fin p)) :
    pinnFunctionalLoss D B v f g_bc θ = ‖pinnFunctionalResidual D B v f g_bc θ‖ ^ 2 := by rfl

/-- Decomposition of `pinnFunctionalLoss` into interior and boundary squared $L^2$ norms. -/
theorem pinnFunctionalLoss_eq_add_norm_sq (v : EuclideanSpace ℝ (Fin p) → ℋ)
    (f : MeasureTheory.Lp ℝ 2 μ_Ω) (g_bc : MeasureTheory.Lp ℝ 2 μ_bdry)
    (θ : EuclideanSpace ℝ (Fin p)) :
    pinnFunctionalLoss D B v f g_bc θ = ‖D (v θ) - f‖ ^ 2 + ‖B (v θ) - g_bc‖ ^ 2 := by
  rw [pinnFunctionalLoss_def, pinnFunctionalResidual_apply, WithLp.prod_norm_sq_eq_of_L2]
  rfl

private lemma l2_norm_sub_sq_eq_integral {γ : Type*} [MeasurableSpace γ]
    {μ : MeasureTheory.Measure γ} (g₁ g₂ : MeasureTheory.Lp ℝ 2 μ) :
    ‖g₁ - g₂‖ ^ 2 = ∫ x, (g₁ x - g₂ x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [MeasureTheory.Lp.coeFn_sub g₁ g₂] with x hx
  rw [Pi.sub_apply] at hx
  simp only [RCLike.inner_apply, conj_trivial, hx, sq]

/-- Exact integral decomposition
$\ell(\theta) = \int_\Omega (D[v_\theta](x) - f(x))^2\,\mathrm{d}\mu_\Omega(x) +
\int_{\partial\Omega} (B[v_\theta](s) - g_{\mathrm{bc}}(s))^2\,\mathrm{d}\mu_{\partial\Omega}(s)$
of `pinnFunctionalLoss`. -/
theorem pinnFunctionalLoss_eq_integral (v : EuclideanSpace ℝ (Fin p) → ℋ)
    (f : MeasureTheory.Lp ℝ 2 μ_Ω) (g_bc : MeasureTheory.Lp ℝ 2 μ_bdry)
    (θ : EuclideanSpace ℝ (Fin p)) :
    pinnFunctionalLoss D B v f g_bc θ =
      (∫ x, (D (v θ) x - f x) ^ 2 ∂μ_Ω) + ∫ s, (B (v θ) s - g_bc s) ^ 2 ∂μ_bdry := by
  rw [pinnFunctionalLoss_eq_add_norm_sq, l2_norm_sub_sq_eq_integral, l2_norm_sub_sq_eq_integral]

/-- When $u \in \mathcal{H}$ solves the strong BVP $D[u] = f$, $B[u] = g_{\mathrm{bc}}$, the
functional PINN loss equals the $(D, B)$-scalar-product squared error $\langle v_\theta - u,
v_\theta - u \rangle$. -/
theorem pinnFunctionalLoss_eq_bvpInner_sub (v : EuclideanSpace ℝ (Fin p) → ℋ)
    {f : MeasureTheory.Lp ℝ 2 μ_Ω} {g_bc : MeasureTheory.Lp ℝ 2 μ_bdry} {u : ℋ}
    (hu : IsStrongBVPSolution D.toLinearMap B.toLinearMap f g_bc u)
    (θ : EuclideanSpace ℝ (Fin p)) :
    pinnFunctionalLoss D B v f g_bc θ =
      bvpInner D.toLinearMap B.toLinearMap (v θ - u) (v θ - u) := by
  rcases isStrongBVPSolution_iff.mp hu with ⟨rfl, rfl⟩
  rw [pinnFunctionalLoss_eq_add_norm_sq, bvpInner_self_eq_norm_sq]
  simp [map_sub]

/-- Nonnegativity of `pinnFunctionalLoss`. -/
theorem pinnFunctionalLoss_nonneg (v : EuclideanSpace ℝ (Fin p) → ℋ)
    (f : MeasureTheory.Lp ℝ 2 μ_Ω) (g_bc : MeasureTheory.Lp ℝ 2 μ_bdry)
    (θ : EuclideanSpace ℝ (Fin p)) : 0 ≤ pinnFunctionalLoss D B v f g_bc θ :=
  sq_nonneg _

/-- Zero-loss characterization: `pinnFunctionalLoss D B v f g_bc θ = 0` holds if and only if
$v_\theta$ is a strong solution of the boundary value problem $(D, B, f, g_{\mathrm{bc}})$. -/
theorem pinnFunctionalLoss_eq_zero_iff (v : EuclideanSpace ℝ (Fin p) → ℋ)
    (f : MeasureTheory.Lp ℝ 2 μ_Ω) (g_bc : MeasureTheory.Lp ℝ 2 μ_bdry)
    (θ : EuclideanSpace ℝ (Fin p)) :
    pinnFunctionalLoss D B v f g_bc θ = 0 ↔
      IsStrongBVPSolution D.toLinearMap B.toLinearMap f g_bc (v θ) := by
  rw [pinnFunctionalLoss_eq_add_norm_sq, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),
    sq_eq_zero_iff, sq_eq_zero_iff, norm_eq_zero, norm_eq_zero,
    sub_eq_zero, sub_eq_zero, isStrongBVPSolution_iff]
  rfl

end PINNFunctional

section PINNCollocation

section GeneralCollocation

variable {p N_Ω N_bdry : ℕ} {α β ℋ : Type*} (D : ℋ → α → ℝ) (B : ℋ → β → ℝ)
  (v : EuclideanSpace ℝ (Fin p) → ℋ) (f : α → ℝ) (g_bc : β → ℝ)
  (x_int : Fin N_Ω → α) (s_bdry : Fin N_bdry → β)

/-- Discrete collocation PINN loss
$\ell_{\mathrm{pinn}}(\theta) = \frac{1}{N_\Omega} \sum_{i=1}^{N_\Omega}
(D[v_\theta](x_i) - f(x_i))^2 + \frac{1}{N_{\partial\Omega}} \sum_{j=1}^{N_{\partial\Omega}}
(B[v_\theta](s_j) - g_{\mathrm{bc}}(s_j))^2$ over interior and boundary collocation families
(require `[NeZero N_Ω] [NeZero N_bdry]` for non-degenerate sample means; see
`pinnCollocationLoss_eq_zero_iff`). -/
def pinnCollocationLoss (θ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (1 / (N_Ω : ℝ)) * (∑ i : Fin N_Ω, (D (v θ) (x_int i) - f (x_int i)) ^ 2) +
    (1 / (N_bdry : ℝ)) * (∑ j : Fin N_bdry, (B (v θ) (s_bdry j) - g_bc (s_bdry j)) ^ 2)

/-- Definitional unfolding of `pinnCollocationLoss`. -/
theorem pinnCollocationLoss_def (θ : EuclideanSpace ℝ (Fin p)) :
    pinnCollocationLoss D B v f g_bc x_int s_bdry θ =
      (1 / (N_Ω : ℝ)) * (∑ i : Fin N_Ω, (D (v θ) (x_int i) - f (x_int i)) ^ 2) +
        (1 / (N_bdry : ℝ)) * (∑ j : Fin N_bdry, (B (v θ) (s_bdry j) - g_bc (s_bdry j)) ^ 2) := by
  rfl

/-- Nonnegativity of `pinnCollocationLoss`. -/
theorem pinnCollocationLoss_nonneg (θ : EuclideanSpace ℝ (Fin p)) :
    0 ≤ pinnCollocationLoss D B v f g_bc x_int s_bdry θ := by
  rw [pinnCollocationLoss_def]
  exact add_nonneg
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Exact pointwise vanishing characterization on nonempty collocation grids:
`pinnCollocationLoss D B v f g_bc x_int s_bdry θ = 0` holds if and only if $D[v_\theta](x_i) =
f(x_i)$ for all $i \in \mathrm{Fin}\,N_\Omega$ and $B[v_\theta](s_j) = g_{\mathrm{bc}}(s_j)$ for
all $j \in \mathrm{Fin}\,N_{\partial\Omega}$. -/
theorem pinnCollocationLoss_eq_zero_iff [NeZero N_Ω] [NeZero N_bdry]
    (θ : EuclideanSpace ℝ (Fin p)) :
    pinnCollocationLoss D B v f g_bc x_int s_bdry θ = 0 ↔
      (∀ i : Fin N_Ω, D (v θ) (x_int i) = f (x_int i)) ∧
        (∀ j : Fin N_bdry, B (v θ) (s_bdry j) = g_bc (s_bdry j)) := by
  have hN1 : (0 : ℝ) < (N_Ω : ℝ) := Nat.cast_pos.mpr (NeZero.pos N_Ω)
  have hN2 : (0 : ℝ) < (N_bdry : ℝ) := Nat.cast_pos.mpr (NeZero.pos N_bdry)
  rw [pinnCollocationLoss_def,
    add_eq_zero_iff_of_nonneg
      (mul_nonneg (one_div_nonneg.mpr hN1.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (mul_nonneg (one_div_nonneg.mpr hN2.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)),
    mul_eq_zero, mul_eq_zero,
    or_iff_right (one_div_ne_zero hN1.ne'), or_iff_right (one_div_ne_zero hN2.ne'),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [sub_eq_zero]

end GeneralCollocation

/-- Euclidean divergence $\mathrm{div}\,F(x) = \sum_{k=1}^d \partial_k F_k(x)$ of a vector field
$F : \mathbb{R}^d \to \mathbb{R}^d$ at $x \in \mathbb{R}^d$ (note that `fderiv ℝ F x` totalizes to
`0` if $F$ is not differentiable at $x$). -/
def euclidDivergence {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin d, fderiv ℝ F x (EuclideanSpace.single k 1) k

/-- Definitional unfolding of `euclidDivergence`. -/
theorem euclidDivergence_def {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    euclidDivergence F x = ∑ k : Fin d, fderiv ℝ F x (EuclideanSpace.single k 1) k := by rfl

/-- Strong second-order divergence-form elliptic operator
$u \mapsto -\mathrm{div}(A \nabla u)$ on $\mathbb{R}^d$ built from Mathlib's Riesz `gradient` and
`euclidDivergence` (classical pointwise evaluation requires $u$ to be $C^2$ near $x$ and $A$ to be
differentiable at $x$, as guaranteed for smooth activations such as `Real.tanh`). -/
def ellipticDivFormOp {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -euclidDivergence (fun y ↦ Matrix.toEuclideanLin (A y) (gradient u y)) x

/-- Definitional unfolding of `ellipticDivFormOp`. -/
theorem ellipticDivFormOp_def {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ellipticDivFormOp A u x =
      -euclidDivergence (fun y ↦ Matrix.toEuclideanLin (A y) (gradient u y)) x := by rfl

section EllipticCollocation

variable {d p N_Ω N_bdry : ℕ}
  (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
  (v : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ)
  (f : EuclideanSpace ℝ (Fin d) → ℝ)
  (x_int : Fin N_Ω → EuclideanSpace ℝ (Fin d))
  (s_bdry : Fin N_bdry → EuclideanSpace ℝ (Fin d))

/-- Homogeneous-Dirichlet elliptic collocation PINN loss
$\ell_{\mathrm{pinn}}(\theta) = \frac{1}{N_\Omega} \sum_{i=1}^{N_\Omega}
(-\mathrm{div}(A(x_i) \nabla v_\theta(x_i)) - f(x_i))^2 +
\frac{1}{N_{\partial\Omega}} \sum_{j=1}^{N_{\partial\Omega}} (v_\theta(s_j))^2$ specializing
`pinnCollocationLoss` to `ellipticDivFormOp A`, pointwise trace evaluation, and zero Dirichlet
boundary data (require `[NeZero N_Ω] [NeZero N_bdry]` for non-degenerate sample means; see
`pinnEllipticCollocationLoss_eq_zero_iff`). -/
def pinnEllipticCollocationLoss (θ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  pinnCollocationLoss (ellipticDivFormOp A) (fun u s ↦ u s) v f (fun _ ↦ 0) x_int s_bdry θ

/-- Definitional unfolding of `pinnEllipticCollocationLoss`. -/
theorem pinnEllipticCollocationLoss_def (θ : EuclideanSpace ℝ (Fin p)) :
    pinnEllipticCollocationLoss A v f x_int s_bdry θ =
      pinnCollocationLoss (ellipticDivFormOp A) (fun u s ↦ u s) v f (fun _ ↦ 0) x_int s_bdry θ := by
  rfl

/-- Explicit sum expansion of `pinnEllipticCollocationLoss`. -/
theorem pinnEllipticCollocationLoss_eq (θ : EuclideanSpace ℝ (Fin p)) :
    pinnEllipticCollocationLoss A v f x_int s_bdry θ =
      (1 / (N_Ω : ℝ)) *
          (∑ i : Fin N_Ω, (ellipticDivFormOp A (v θ) (x_int i) - f (x_int i)) ^ 2) +
        (1 / (N_bdry : ℝ)) * (∑ j : Fin N_bdry, (v θ (s_bdry j)) ^ 2) := by
  rw [pinnEllipticCollocationLoss_def, pinnCollocationLoss_def]; simp only [sub_zero]

/-- Nonnegativity of `pinnEllipticCollocationLoss`. -/
theorem pinnEllipticCollocationLoss_nonneg (θ : EuclideanSpace ℝ (Fin p)) :
    0 ≤ pinnEllipticCollocationLoss A v f x_int s_bdry θ :=
  pinnCollocationLoss_nonneg _ _ _ _ _ _ _ _

/-- Pointwise vanishing characterization of `pinnEllipticCollocationLoss` on nonempty interior and
boundary collocation sets (when $v_\theta$ is $C^2$ near each $x_i$ and $A$ is differentiable at
each $x_i$, `ellipticDivFormOp A (v θ) (x_int i)` evaluates the classical strong PDE operator
$-\mathrm{div}(A \nabla v_\theta)(x_i)$). -/
theorem pinnEllipticCollocationLoss_eq_zero_iff [NeZero N_Ω] [NeZero N_bdry]
    (θ : EuclideanSpace ℝ (Fin p)) :
    pinnEllipticCollocationLoss A v f x_int s_bdry θ = 0 ↔
      (∀ i : Fin N_Ω, ellipticDivFormOp A (v θ) (x_int i) = f (x_int i)) ∧
        (∀ j : Fin N_bdry, v θ (s_bdry j) = 0) :=
  pinnCollocationLoss_eq_zero_iff _ _ _ _ _ _ _ _

end EllipticCollocation

end PINNCollocation

end Papers.arxiv_2609_20641
