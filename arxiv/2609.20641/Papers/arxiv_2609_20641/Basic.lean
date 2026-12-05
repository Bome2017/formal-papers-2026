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

public import PaperLib.NumericalAnalysis.FiniteElement.Galerkin
public import TauCeti.Analysis.PDE.DirichletProblem

/-!
# Parametric Models, Petrov--Galerkin Formulations, and Lax--Milgram Green Lifts

This module develops the functional-analytic and variational foundations for
`arXiv:2609.20641v1`:

1. **Parametric models and compound models** (§2.2): parametric manifolds $\mathcal{M}_v$,
   coordinate parameter derivatives $\partial_i v_\theta$, Fréchet differentials expanded in
   coordinate variations, finite-dimensional tangent spaces $T_\theta \mathcal{M}_v$ of dimension
   at most $p$, and chain-rule formulas for compound models $\Gamma^{\mathcal{F}} = \mathcal{F}
   \circ v$.
2. **Linear parametrizations, Galerkin, and Petrov--Galerkin methods** (§2.3): linear parametric
   models $c \mapsto \sum_{i=1}^m c_i \varphi_i$ with parameter-independent tangent space
   $\mathrm{span}\{\varphi_1, \dots, \varphi_m\}$, abstract Galerkin and Petrov--Galerkin
   variational predicates, stiffness-matrix characterization, and equivalence with the coercive
   Lax--Milgram Galerkin solution operator `IsCoercive.galerkinSolution`.
3. **Extended tangent spaces and measurement discretization** (§3.2): functional residuals
   $r_\theta = v_\theta - y$, extended tangent spaces
   $\overline{T_\theta \mathcal{M}_v} = \mathrm{span}\{r_\theta\} + T_\theta \mathcal{M}_v$ of
   dimension at most $p + 1$, and finite-dimensional discrete residual vectors and Jacobians
   induced by linear measurement families $\Lambda_\theta = (\lambda_i^\theta)_{i=1}^N$.
4. **Weak elliptic operators and Lax--Milgram Green lifts** (§3.3): continuous linear weak
   operators $\mathfrak{L}_a : V \to V'$, Lax--Milgram continuous linear isomorphisms
   `weakBilinEquiv`, operator-adapted Green lifts $\mathfrak{g}_\ell = \mathfrak{L}_a^{-1}[\ell]$,
   and concrete Sobolev instantiation on $H_0^1(\Omega)$ (`TauCeti.W1p0 volume Omega 2`) via
   `TauCeti.PDE.energyFormH1L0` for symmetric uniformly elliptic divergence-form PDEs on bounded
   domains inside Euclidean balls.

## Main declarations

* `paramManifold`, `paramDeriv`,
  `paramTangentSpace`, `compoundParamModel`: parametric
  manifolds, coordinate derivatives, tangent spaces, and compound models.
* `linearParamModel`, `linearParamModelCLM`,
  `IsPetrovGalerkinSolution`, `IsGalerkinSolution`: linear
  parametric models and discrete Galerkin / Petrov--Galerkin variational formulations.
* `functionalResidual`, `extendedTangentSpace`,
  `discreteFunctionalResidual`,
  `discreteFunctionalJacobianMatrix`,
  `discreteFunctionalJacobian`: functional residuals, extended tangent spaces,
  and measurement-discretized linearized systems.
* `weakBilinOperator`, `weakBilinEquiv`,
  `greenLift`: weak bilinear operators, Lax--Milgram dual equivalences, and
  Green lifts, instantiated on `TauCeti.W1p0 volume Omega 2` by
  `isCoercive_energyFormH1L0_of_uniformlyEllipticOn_subset_ball` and
  `apply_greenLift_energyFormH1L0_right_of_subset_ball`.

## Source correspondence

* `main.tex` (`arXiv:2609.20641v1`):
  * `\label{subsec:parametric-models}`, `\label{eq:param}`: `paramManifold`.
  * `\label{eq:der}`: `paramDeriv`,
    `fderiv_apply_eq_sum_paramDeriv`.
  * `\label{eq:imSpaces}`: `paramTangentSpace`,
    `paramTangentSpace_eq_span_paramDeriv`,
    `finiteDimensional_paramTangentSpace`,
    `finrank_paramTangentSpace_le`.
  * `\label{eq:compound-parametric-model}`: `compoundParamModel`,
    `fderiv_compoundParamModel`,
    `paramDeriv_compoundParamModel`,
    `paramTangentSpace_compoundParamModel`,
    `fderiv_compoundParamModel_clm`,
    `paramDeriv_compoundParamModel_clm`,
    `paramTangentSpace_compoundParamModel_clm`.
  * `\label{subsec:galerkin-petrov}`, `\label{eq:PetrovGalerkin}`:
    `linearParamModel`, `linearParamModelCLM`,
    `paramManifold_linearParamModel`,
    `paramTangentSpace_linearParamModel`,
    `IsPetrovGalerkinSolution`, `IsGalerkinSolution`,
    `isGalerkinSolution_linearParamModel_iff`,
    `isGalerkinSolution_iff_eq_galerkinSolution`.
  * `\label{subsec:discretized-functional-gn}`, `\label{eq:discrete-functional-system}`:
    `functionalResidual`, `extendedTangentSpace`,
    `finrank_extendedTangentSpace_le`,
    `discreteFunctionalResidual`,
    `discreteFunctionalJacobianMatrix`,
    `discreteFunctionalJacobian`.
  * `\label{ex:pde}`, `\label{subsubsec:general-weak-test-functions}`:
    `weakBilinOperator`, `weakBilinEquiv`,
    `greenLift`,
    `memLp_energyIntegrand_of_uniformlyEllipticOn`,
    `isCoercive_energyFormH1L0_of_uniformlyEllipticOn_subset_ball`,
    `energyFormH1L0_zero_zero_comm`,
    `weakBilinEquiv_energyFormH1L0_apply_eq_setIntegral`,
    `apply_greenLift_energyFormH1L0_right_of_subset_ball`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_20641


/-! ### 1. Parametric Models and Compound Parametric Models -/

section ParamManifold

variable {p : ℕ} {ℋ 𝒴 : Type*}

/-- The subset $\mathcal{M}_v = \{v_\theta \mid \theta \in \mathbb{R}^p\} \subseteq \mathcal{H}$
generated by a parametric map $v : \mathbb{R}^p \to \mathcal{H}$. -/
def paramManifold (v : EuclideanSpace ℝ (Fin p) → ℋ) : Set ℋ :=
  Set.range v

/-- Definitional unfolding of `paramManifold`. -/
theorem paramManifold_def (v : EuclideanSpace ℝ (Fin p) → ℋ) :
    paramManifold v = Set.range v := by
  rfl

/-- Membership characterization for `paramManifold`. -/
@[simp, grind =]
theorem mem_paramManifold_iff {v : EuclideanSpace ℝ (Fin p) → ℋ} {y : ℋ} :
    y ∈ paramManifold v ↔ ∃ θ : EuclideanSpace ℝ (Fin p), v θ = y := by
  rfl

/-- Every parameter evaluation $v_\theta$ belongs to `paramManifold v`. -/
theorem apply_mem_paramManifold (v : EuclideanSpace ℝ (Fin p) → ℋ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    v θ ∈ paramManifold v :=
  ⟨θ, rfl⟩

/-- The compound parametric model $\Gamma^{\mathcal{F}} = \mathcal{F} \circ v : \mathbb{R}^p \to
\mathcal{Y}$ obtained by post-composing a parametric map $v$ with $\mathcal{F} : \mathcal{H} \to
\mathcal{Y}$. -/
def compoundParamModel (ℱ : ℋ → 𝒴) (v : EuclideanSpace ℝ (Fin p) → ℋ) :
    EuclideanSpace ℝ (Fin p) → 𝒴 :=
  ℱ ∘ v

/-- Definitional unfolding of `compoundParamModel`. -/
theorem compoundParamModel_def (ℱ : ℋ → 𝒴) (v : EuclideanSpace ℝ (Fin p) → ℋ) :
    compoundParamModel ℱ v = ℱ ∘ v := by
  rfl

/-- Pointwise evaluation of `compoundParamModel`. -/
@[simp, grind =]
theorem compoundParamModel_apply (ℱ : ℋ → 𝒴) (v : EuclideanSpace ℝ (Fin p) → ℋ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    compoundParamModel ℱ v θ = ℱ (v θ) := by
  rfl

end ParamManifold

section ParamCalculus

variable {p : ℕ} {ℋ 𝒴 : Type*}
  [NormedAddCommGroup ℋ] [NormedSpace ℝ ℋ]
  [NormedAddCommGroup 𝒴] [NormedSpace ℝ 𝒴]

/-- The $i$-th coordinate parameter derivative $\partial_i v_\theta = \mathrm{d}v_\theta(e_i)$ of a
parametric model $v : \mathbb{R}^p \to \mathcal{H}$ at $\theta \in \mathbb{R}^p$. -/
def paramDeriv (v : EuclideanSpace ℝ (Fin p) → ℋ) (θ : EuclideanSpace ℝ (Fin p))
    (i : Fin p) : ℋ :=
  fderiv ℝ v θ (EuclideanSpace.single i 1)

/-- Definitional unfolding of `paramDeriv`. -/
theorem paramDeriv_def (v : EuclideanSpace ℝ (Fin p) → ℋ) (θ : EuclideanSpace ℝ (Fin p))
    (i : Fin p) :
    paramDeriv v θ i = fderiv ℝ v θ (EuclideanSpace.single i 1) := by
  rfl

/-- Coordinate expansion $\mathrm{d}v_\theta[\xi] = \sum_{i=1}^p \xi_i \partial_i v_\theta$ of the
Fréchet derivative of $v$ at $\theta$ along any parameter update $\xi \in \mathbb{R}^p$. -/
theorem fderiv_apply_eq_sum_paramDeriv (v : EuclideanSpace ℝ (Fin p) → ℋ)
    (θ ξ : EuclideanSpace ℝ (Fin p)) :
    fderiv ℝ v θ ξ = ∑ i : Fin p, ξ i • paramDeriv v θ i := by
  have hξ : ξ = ∑ i : Fin p, ξ i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [hξ]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.map_smul, paramDeriv_def]

/-- The tangent space $T_\theta \mathcal{M}_v = \mathrm{Im}(\mathrm{d}v_\theta) \subseteq
\mathcal{H}$ of admissible first-order model variations at parameter $\theta$. -/
def paramTangentSpace (v : EuclideanSpace ℝ (Fin p) → ℋ)
    (θ : EuclideanSpace ℝ (Fin p)) : Submodule ℝ ℋ :=
  LinearMap.range (fderiv ℝ v θ).toLinearMap

/-- Definitional unfolding of `paramTangentSpace`. -/
theorem paramTangentSpace_def (v : EuclideanSpace ℝ (Fin p) → ℋ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    paramTangentSpace v θ = LinearMap.range (fderiv ℝ v θ).toLinearMap := by
  rfl

/-- Membership in `paramTangentSpace v θ` holds if and only if the vector lies in the range of
`fderiv ℝ v θ`. -/
@[simp, grind =]
theorem mem_paramTangentSpace_iff {v : EuclideanSpace ℝ (Fin p) → ℋ}
    {θ : EuclideanSpace ℝ (Fin p)} {w : ℋ} :
    w ∈ paramTangentSpace v θ ↔ ∃ ξ : EuclideanSpace ℝ (Fin p), fderiv ℝ v θ ξ = w := by
  exact LinearMap.mem_range

/-- Every directional variation `fderiv ℝ v θ ξ` belongs to `paramTangentSpace v θ`. -/
theorem fderiv_apply_mem_paramTangentSpace (v : EuclideanSpace ℝ (Fin p) → ℋ)
    (θ ξ : EuclideanSpace ℝ (Fin p)) :
    fderiv ℝ v θ ξ ∈ paramTangentSpace v θ :=
  mem_paramTangentSpace_iff.mpr ⟨ξ, rfl⟩

/-- Every coordinate derivative $\partial_i v_\theta$ belongs to `paramTangentSpace v θ`. -/
theorem paramDeriv_mem_paramTangentSpace (v : EuclideanSpace ℝ (Fin p) → ℋ)
    (θ : EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    paramDeriv v θ i ∈ paramTangentSpace v θ :=
  fderiv_apply_mem_paramTangentSpace v θ (EuclideanSpace.single i 1)

/-- The tangent space $T_\theta \mathcal{M}_v$ equals the linear span of the coordinate parameter
derivatives $\{\partial_i v_\theta \mid i \in \mathrm{Fin}\,p\}$. -/
theorem paramTangentSpace_eq_span_paramDeriv (v : EuclideanSpace ℝ (Fin p) → ℋ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    paramTangentSpace v θ = Submodule.span ℝ (Set.range (paramDeriv v θ)) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro w hw
    obtain ⟨ξ, rfl⟩ := mem_paramTangentSpace_iff.mp hw
    rw [fderiv_apply_eq_sum_paramDeriv]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ (ξ i) (Submodule.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    exact paramDeriv_mem_paramTangentSpace v θ i

/-- The tangent space $T_\theta \mathcal{M}_v$ is finite-dimensional over $\mathbb{R}$. -/
theorem finiteDimensional_paramTangentSpace (v : EuclideanSpace ℝ (Fin p) → ℋ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    FiniteDimensional ℝ (paramTangentSpace v θ) := by
  rw [paramTangentSpace_def]
  exact LinearMap.finiteDimensional_range (fderiv ℝ v θ).toLinearMap

/-- Finite-dimensionality typeclass instance for `paramTangentSpace v θ`. -/
instance instFiniteDimensionalParamTangentSpace (v : EuclideanSpace ℝ (Fin p) → ℋ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    FiniteDimensional ℝ (paramTangentSpace v θ) :=
  finiteDimensional_paramTangentSpace v θ

/-- The dimension of $T_\theta \mathcal{M}_v$ is at most the parameter count $p$. -/
theorem finrank_paramTangentSpace_le (v : EuclideanSpace ℝ (Fin p) → ℋ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    Module.finrank ℝ (paramTangentSpace v θ) ≤ p := by
  rw [paramTangentSpace_def]
  exact (LinearMap.finrank_range_le (fderiv ℝ v θ).toLinearMap).trans_eq
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := p))

/-- Differentiability of `compoundParamModel ℱ v` at `θ` from differentiability of `v` at `θ` and
of `ℱ` at `v θ`. -/
theorem differentiableAt_compoundParamModel {ℱ : ℋ → 𝒴} {v : EuclideanSpace ℝ (Fin p) → ℋ}
    {θ : EuclideanSpace ℝ (Fin p)} (hv : DifferentiableAt ℝ v θ)
    (hℱ : DifferentiableAt ℝ ℱ (v θ)) :
    DifferentiableAt ℝ (compoundParamModel ℱ v) θ :=
  hℱ.comp θ hv

/-- Chain rule for the Fréchet derivative of a compound parametric model $\Gamma^{\mathcal{F}} =
\mathcal{F} \circ v$. -/
theorem fderiv_compoundParamModel {ℱ : ℋ → 𝒴} {v : EuclideanSpace ℝ (Fin p) → ℋ}
    {θ : EuclideanSpace ℝ (Fin p)} (hv : DifferentiableAt ℝ v θ)
    (hℱ : DifferentiableAt ℝ ℱ (v θ)) :
    fderiv ℝ (compoundParamModel ℱ v) θ = (fderiv ℝ ℱ (v θ)).comp (fderiv ℝ v θ) :=
  fderiv_comp θ hℱ hv

/-- Chain rule for the $i$-th coordinate derivative $\partial_i \Gamma_\theta^{\mathcal{F}} =
\mathrm{d}\mathcal{F}(v_\theta)[\partial_i v_\theta]$ of a compound parametric model. -/
theorem paramDeriv_compoundParamModel {ℱ : ℋ → 𝒴} {v : EuclideanSpace ℝ (Fin p) → ℋ}
    {θ : EuclideanSpace ℝ (Fin p)} (hv : DifferentiableAt ℝ v θ)
    (hℱ : DifferentiableAt ℝ ℱ (v θ)) (i : Fin p) :
    paramDeriv (compoundParamModel ℱ v) θ i = fderiv ℝ ℱ (v θ) (paramDeriv v θ i) := by
  rw [paramDeriv_def, fderiv_compoundParamModel hv hℱ, ContinuousLinearMap.comp_apply,
    paramDeriv_def]

/-- The tangent space of a compound parametric model $\Gamma^{\mathcal{F}} = \mathcal{F} \circ v$
is the image of $T_\theta \mathcal{M}_v$ under $\mathrm{d}\mathcal{F}(v_\theta)$. -/
theorem paramTangentSpace_compoundParamModel {ℱ : ℋ → 𝒴} {v : EuclideanSpace ℝ (Fin p) → ℋ}
    {θ : EuclideanSpace ℝ (Fin p)} (hv : DifferentiableAt ℝ v θ)
    (hℱ : DifferentiableAt ℝ ℱ (v θ)) :
    paramTangentSpace (compoundParamModel ℱ v) θ =
      (paramTangentSpace v θ).map (fderiv ℝ ℱ (v θ)).toLinearMap := by
  ext y
  simp [fderiv_compoundParamModel hv hℱ]

/-- Differentiability of `compoundParamModel L v` at `θ` when `L : ℋ →L[ℝ] 𝒴` is a continuous
linear operator. -/
theorem differentiableAt_compoundParamModel_clm (L : ℋ →L[ℝ] 𝒴)
    {v : EuclideanSpace ℝ (Fin p) → ℋ} {θ : EuclideanSpace ℝ (Fin p)}
    (hv : DifferentiableAt ℝ v θ) :
    DifferentiableAt ℝ (compoundParamModel L v) θ :=
  differentiableAt_compoundParamModel hv L.differentiableAt

/-- Fréchet derivative of `compoundParamModel L v` for a continuous linear operator
`L : ℋ →L[ℝ] 𝒴`. -/
theorem fderiv_compoundParamModel_clm (L : ℋ →L[ℝ] 𝒴)
    {v : EuclideanSpace ℝ (Fin p) → ℋ} {θ : EuclideanSpace ℝ (Fin p)}
    (hv : DifferentiableAt ℝ v θ) :
    fderiv ℝ (compoundParamModel L v) θ = L.comp (fderiv ℝ v θ) := by
  rw [fderiv_compoundParamModel hv L.differentiableAt, L.fderiv]

/-- Coordinate parameter derivative of `compoundParamModel L v` for a continuous linear operator
`L : ℋ →L[ℝ] 𝒴`. -/
theorem paramDeriv_compoundParamModel_clm (L : ℋ →L[ℝ] 𝒴)
    {v : EuclideanSpace ℝ (Fin p) → ℋ} {θ : EuclideanSpace ℝ (Fin p)}
    (hv : DifferentiableAt ℝ v θ) (i : Fin p) :
    paramDeriv (compoundParamModel L v) θ i = L (paramDeriv v θ i) := by
  rw [paramDeriv_compoundParamModel hv L.differentiableAt i, L.fderiv]

/-- Tangent space of `compoundParamModel L v` for a continuous linear operator `L : ℋ →L[ℝ] 𝒴`. -/
theorem paramTangentSpace_compoundParamModel_clm (L : ℋ →L[ℝ] 𝒴)
    {v : EuclideanSpace ℝ (Fin p) → ℋ} {θ : EuclideanSpace ℝ (Fin p)}
    (hv : DifferentiableAt ℝ v θ) :
    paramTangentSpace (compoundParamModel L v) θ = (paramTangentSpace v θ).map L.toLinearMap := by
  rw [paramTangentSpace_compoundParamModel hv L.differentiableAt, L.fderiv]

end ParamCalculus

/-! ### 2. Linear Parametrizations, Galerkin, and Petrov--Galerkin Formulations -/

section LinearParam

variable {m : ℕ} {ℋ : Type*} [NormedAddCommGroup ℋ] [NormedSpace ℝ ℋ]

/-- The linear parametric model $c \mapsto \sum_{i=1}^m c_i \varphi_i$ associated with a finite
family of basis or trial vectors $\varphi : \mathrm{Fin}\,m \to \mathcal{H}$. -/
def linearParamModel (φ : Fin m → ℋ) (c : EuclideanSpace ℝ (Fin m)) : ℋ :=
  ∑ i : Fin m, c i • φ i

/-- Definitional unfolding of `linearParamModel`. -/
theorem linearParamModel_def (φ : Fin m → ℋ) (c : EuclideanSpace ℝ (Fin m)) :
    linearParamModel φ c = ∑ i : Fin m, c i • φ i := by
  rfl

/-- `linearParamModel φ` bundled as a continuous linear map $\mathbb{R}^m \to_L \mathcal{H}$. -/
def linearParamModelCLM (φ : Fin m → ℋ) : EuclideanSpace ℝ (Fin m) →L[ℝ] ℋ :=
  ∑ i : Fin m, (EuclideanSpace.proj i).smulRight (φ i)

/-- Definitional unfolding of `linearParamModelCLM`. -/
theorem linearParamModelCLM_def (φ : Fin m → ℋ) :
    linearParamModelCLM φ = ∑ i : Fin m, (EuclideanSpace.proj i).smulRight (φ i) := by
  rfl

/-- Applying `linearParamModelCLM φ` to `c` evaluates `linearParamModel φ c`. -/
@[simp, grind =]
theorem linearParamModelCLM_apply (φ : Fin m → ℋ) (c : EuclideanSpace ℝ (Fin m)) :
    linearParamModelCLM φ c = linearParamModel φ c := by
  simp [linearParamModelCLM_def, linearParamModel_def]

/-- Function-level equality between `linearParamModel φ` and the coercion of
`linearParamModelCLM φ`. -/
theorem linearParamModel_eq_clm (φ : Fin m → ℋ) :
    linearParamModel φ = ⇑(linearParamModelCLM φ) := by
  ext c
  exact (linearParamModelCLM_apply φ c).symm

/-- Every linear parametric model is everywhere Fréchet differentiable over $\mathbb{R}$. -/
theorem differentiable_linearParamModel (φ : Fin m → ℋ) :
    Differentiable ℝ (linearParamModel φ) := by
  rw [linearParamModel_eq_clm]
  exact (linearParamModelCLM φ).differentiable

/-- The parametric manifold generated by `linearParamModel φ` coincides with the linear span of
$\{\varphi_i \mid i \in \mathrm{Fin}\,m\}$. -/
theorem paramManifold_linearParamModel (φ : Fin m → ℋ) :
    paramManifold (linearParamModel φ) = (Submodule.span ℝ (Set.range φ) : Set ℋ) := by
  ext w
  simp only [mem_paramManifold_iff, SetLike.mem_coe]
  constructor
  · rintro ⟨c, rfl⟩
    rw [linearParamModel_def]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ (c i) (Submodule.subset_span ⟨i, rfl⟩)
  · intro hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      refine ⟨EuclideanSpace.single i 1, ?_⟩
      simp [linearParamModel_def]
    | zero =>
      exact ⟨0, by simp [linearParamModel_def]⟩
    | add x y _ _ hx hy =>
      obtain ⟨cx, rfl⟩ := hx
      obtain ⟨cy, rfl⟩ := hy
      refine ⟨cx + cy, ?_⟩
      simp [linearParamModel_def, add_smul, Finset.sum_add_distrib]
    | smul r x _ hx =>
      obtain ⟨cx, rfl⟩ := hx
      refine ⟨r • cx, ?_⟩
      simp [linearParamModel_def, mul_smul, Finset.smul_sum]

/-- The Fréchet derivative of `linearParamModel φ` at every parameter `c` equals
`linearParamModelCLM φ`. -/
@[simp, grind =]
theorem fderiv_linearParamModel (φ : Fin m → ℋ) (c : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (linearParamModel φ) c = linearParamModelCLM φ := by
  rw [linearParamModel_eq_clm]
  exact (linearParamModelCLM φ).fderiv

/-- The $i$-th coordinate derivative of `linearParamModel φ` at any `c` is the $i$-th basis vector
$\varphi_i$. -/
@[simp, grind =]
theorem paramDeriv_linearParamModel (φ : Fin m → ℋ) (c : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    paramDeriv (linearParamModel φ) c i = φ i := by
  simp [paramDeriv_def, linearParamModel_def]

/-- The tangent space of `linearParamModel φ` is independent of the parameter vector `c` and
equals $\mathrm{span}\{\varphi_1, \dots, \varphi_m\}$. -/
@[simp, grind =]
theorem paramTangentSpace_linearParamModel (φ : Fin m → ℋ) (c : EuclideanSpace ℝ (Fin m)) :
    paramTangentSpace (linearParamModel φ) c = Submodule.span ℝ (Set.range φ) := by
  rw [paramTangentSpace_eq_span_paramDeriv]
  have hderiv : paramDeriv (linearParamModel φ) c = φ := by
    ext i
    exact paramDeriv_linearParamModel φ c i
  rw [hderiv]

end LinearParam

section PetrovGalerkin

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Discrete Petrov--Galerkin variational predicate: `u_m ∈ V_m` satisfies `a u_m w_q = f w_q` for
every test vector `w_q ∈ W_q`. -/
def IsPetrovGalerkinSolution (a : V →L[ℝ] V →L[ℝ] ℝ) (f : StrongDual ℝ V)
    (V_m W_q : Submodule ℝ V) (u_m : V) : Prop :=
  u_m ∈ V_m ∧ ∀ w_q ∈ W_q, a u_m w_q = f w_q

/-- Definitional unfolding of `IsPetrovGalerkinSolution`. -/
theorem isPetrovGalerkinSolution_def (a : V →L[ℝ] V →L[ℝ] ℝ) (f : StrongDual ℝ V)
    (V_m W_q : Submodule ℝ V) (u_m : V) :
    IsPetrovGalerkinSolution a f V_m W_q u_m = (u_m ∈ V_m ∧ ∀ w_q ∈ W_q, a u_m w_q = f w_q) := by
  rfl

/-- Logical characterization of `IsPetrovGalerkinSolution`. -/
@[simp, grind =]
theorem isPetrovGalerkinSolution_iff {a : V →L[ℝ] V →L[ℝ] ℝ} {f : StrongDual ℝ V}
    {V_m W_q : Submodule ℝ V} {u_m : V} :
    IsPetrovGalerkinSolution a f V_m W_q u_m ↔ u_m ∈ V_m ∧ ∀ w_q ∈ W_q, a u_m w_q = f w_q := by
  rfl

/-- Discrete Galerkin variational predicate: `u_m ∈ V_m` satisfies `a u_m w_m = f w_m` for every
test vector `w_m ∈ V_m`. -/
def IsGalerkinSolution (a : V →L[ℝ] V →L[ℝ] ℝ) (f : StrongDual ℝ V)
    (V_m : Submodule ℝ V) (u_m : V) : Prop :=
  u_m ∈ V_m ∧ ∀ w_m ∈ V_m, a u_m w_m = f w_m

/-- Definitional unfolding of `IsGalerkinSolution`. -/
theorem isGalerkinSolution_def (a : V →L[ℝ] V →L[ℝ] ℝ) (f : StrongDual ℝ V)
    (V_m : Submodule ℝ V) (u_m : V) :
    IsGalerkinSolution a f V_m u_m = (u_m ∈ V_m ∧ ∀ w_m ∈ V_m, a u_m w_m = f w_m) := by
  rfl

/-- Logical characterization of `IsGalerkinSolution`. -/
@[simp, grind =]
theorem isGalerkinSolution_iff {a : V →L[ℝ] V →L[ℝ] ℝ} {f : StrongDual ℝ V}
    {V_m : Submodule ℝ V} {u_m : V} :
    IsGalerkinSolution a f V_m u_m ↔ u_m ∈ V_m ∧ ∀ w_m ∈ V_m, a u_m w_m = f w_m := by
  rfl

/-- When the test space coincides with the trial space `V_m`, Petrov--Galerkin reduces to the
standard Galerkin method. -/
theorem isPetrovGalerkinSolution_self_iff (a : V →L[ℝ] V →L[ℝ] ℝ) (f : StrongDual ℝ V)
    (V_m : Submodule ℝ V) (u_m : V) :
    IsPetrovGalerkinSolution a f V_m V_m u_m ↔ IsGalerkinSolution a f V_m u_m := by
  rfl

/-- Stiffness-system characterization of the Galerkin variational problem on the span of a finite
spanning family $\varphi : \mathrm{Fin}\,m \to V$: `linearParamModel φ c` is a Galerkin solution if
and only if $\sum_j a(\varphi_j, \varphi_i)\, c_j = f(\varphi_i)$ for every $i$. -/
theorem isGalerkinSolution_linearParamModel_iff (a : V →L[ℝ] V →L[ℝ] ℝ) (f : StrongDual ℝ V)
    {m : ℕ} (φ : Fin m → V) (c : EuclideanSpace ℝ (Fin m)) :
    IsGalerkinSolution a f (Submodule.span ℝ (Set.range φ)) (linearParamModel φ c) ↔
      ∀ i : Fin m, ∑ j : Fin m, a (φ j) (φ i) * c j = f (φ i) := by
  have hmem : linearParamModel φ c ∈ Submodule.span ℝ (Set.range φ) := by
    rw [← SetLike.mem_coe, ← paramManifold_linearParamModel]
    exact apply_mem_paramManifold (linearParamModel φ) c
  have hexpand : ∀ w : V, a (linearParamModel φ c) w = ∑ j : Fin m, a (φ j) w * c j := by
    intro w
    rw [linearParamModel_def, map_sum, sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ContinuousLinearMap.map_smul, smul_apply, smul_eq_mul, mul_comm]
  rw [isGalerkinSolution_iff]
  constructor
  · rintro ⟨-, hgal⟩ i
    rw [← hexpand (φ i)]
    exact hgal (φ i) (Submodule.subset_span ⟨i, rfl⟩)
  · intro hsys
    refine ⟨hmem, fun w_m hw_m ↦ ?_⟩
    induction hw_m using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [hexpand (φ i), hsys i]
    | zero =>
      simp
    | add x y _ _ hx hy =>
      rw [map_add, map_add, hx, hy]
    | smul r x _ hx =>
      rw [ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul, hx]

end PetrovGalerkin

section CoerciveGalerkin

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- For a coercive continuous bilinear form `a` on an inner product space `V` and a complete trial
subspace `V_m`, `IsGalerkinSolution a f V_m u_m` holds if and only if `u_m` equals the unique
Lax--Milgram discrete Galerkin solution `(ha.galerkinSolution V_m f : V)`. -/
theorem isGalerkinSolution_iff_eq_galerkinSolution {a : V →L[ℝ] V →L[ℝ] ℝ} (ha : IsCoercive a)
    (f : StrongDual ℝ V) (V_m : Submodule ℝ V) [CompleteSpace V_m] (u_m : V) :
    IsGalerkinSolution a f V_m u_m ↔ u_m = (ha.galerkinSolution V_m f : V) := by
  rw [isGalerkinSolution_iff]
  constructor
  · rintro ⟨hu_mem, hu_eq⟩
    exact congrArg Subtype.val (ha.eq_galerkinSolution V_m (u_W := ⟨u_m, hu_mem⟩) hu_eq)
  · rintro rfl
    exact ⟨(ha.galerkinSolution V_m f).2, fun w_m hw_m ↦ ha.apply_galerkinSolution_eq V_m f hw_m⟩

end CoerciveGalerkin

/-! ### 3. Extended Tangent Spaces and Measurement Discretization -/

section FunctionalResidual

variable {p : ℕ} {ℋ : Type*} [AddCommGroup ℋ]

/-- The functional residual $r_\theta = v_\theta - y \in \mathcal{H}$ of a parametric model $v$
relative to a target element $y \in \mathcal{H}$. -/
def functionalResidual (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ)
    (θ : EuclideanSpace ℝ (Fin p)) : ℋ :=
  v θ - y

/-- Definitional unfolding of `functionalResidual`. -/
theorem functionalResidual_def (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ) :
    functionalResidual v y = fun θ ↦ v θ - y := by
  rfl

/-- Pointwise evaluation of `functionalResidual`. -/
@[simp, grind =]
theorem functionalResidual_apply (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    functionalResidual v y θ = v θ - y := by
  rfl

end FunctionalResidual

section ExtendedTangentSpace

variable {p N : ℕ} {ℋ : Type*} [NormedAddCommGroup ℋ] [NormedSpace ℝ ℋ]

/-- The extended tangent space $\overline{T_\theta \mathcal{M}_v} = \mathrm{span}\{r_\theta\} +
T_\theta \mathcal{M}_v \subseteq \mathcal{H}$ containing both the current functional residual and
all admissible first-order model variations at $\theta$. -/
def extendedTangentSpace (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ)
    (θ : EuclideanSpace ℝ (Fin p)) : Submodule ℝ ℋ :=
  Submodule.span ℝ {functionalResidual v y θ} ⊔ paramTangentSpace v θ

/-- Definitional unfolding of `extendedTangentSpace`. -/
theorem extendedTangentSpace_def (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    extendedTangentSpace v y θ =
      Submodule.span ℝ {functionalResidual v y θ} ⊔ paramTangentSpace v θ := by
  rfl

/-- The current functional residual $r_\theta$ belongs to `extendedTangentSpace v y θ`. -/
theorem functionalResidual_mem_extendedTangentSpace (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    functionalResidual v y θ ∈ extendedTangentSpace v y θ :=
  Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)

/-- The tangent space `paramTangentSpace v θ` is a submodule of `extendedTangentSpace v y θ`. -/
theorem le_extendedTangentSpace (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    paramTangentSpace v θ ≤ extendedTangentSpace v y θ :=
  le_sup_right

/-- Every coordinate parameter derivative $\partial_i v_\theta$ belongs to
`extendedTangentSpace v y θ`. -/
theorem paramDeriv_mem_extendedTangentSpace (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ)
    (θ : EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    paramDeriv v θ i ∈ extendedTangentSpace v y θ :=
  le_extendedTangentSpace v y θ (paramDeriv_mem_paramTangentSpace v θ i)

/-- Every directional model variation $\mathrm{d}v_\theta[\xi]$ belongs to
`extendedTangentSpace v y θ`. -/
theorem fderiv_apply_mem_extendedTangentSpace (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ)
    (θ ξ : EuclideanSpace ℝ (Fin p)) :
    fderiv ℝ v θ ξ ∈ extendedTangentSpace v y θ :=
  le_extendedTangentSpace v y θ (fderiv_apply_mem_paramTangentSpace v θ ξ)

/-- For every parameter correction $\xi \in \mathbb{R}^p$, the linearized defect
$\mathrm{d}v_\theta[\xi] - r_\theta$ belongs to `extendedTangentSpace v y θ`. -/
theorem sub_mem_extendedTangentSpace (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ)
    (θ ξ : EuclideanSpace ℝ (Fin p)) :
    fderiv ℝ v θ ξ - functionalResidual v y θ ∈ extendedTangentSpace v y θ :=
  Submodule.sub_mem _
    (fderiv_apply_mem_extendedTangentSpace v y θ ξ)
    (functionalResidual_mem_extendedTangentSpace v y θ)

/-- The extended tangent space $\overline{T_\theta \mathcal{M}_v}$ is finite-dimensional over
$\mathbb{R}$. -/
theorem finiteDimensional_extendedTangentSpace (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    FiniteDimensional ℝ (extendedTangentSpace v y θ) := by
  rw [extendedTangentSpace_def]
  infer_instance

/-- Finite-dimensionality typeclass instance for `extendedTangentSpace v y θ`. -/
instance instFiniteDimensionalExtendedTangentSpace (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    FiniteDimensional ℝ (extendedTangentSpace v y θ) :=
  finiteDimensional_extendedTangentSpace v y θ

/-- The dimension of $\overline{T_\theta \mathcal{M}_v}$ is at most $p + 1$. -/
theorem finrank_extendedTangentSpace_le (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    Module.finrank ℝ (extendedTangentSpace v y θ) ≤ p + 1 := by
  rw [extendedTangentSpace_def]
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span ℝ {functionalResidual v y θ}) (paramTangentSpace v θ)
  have hspan : Module.finrank ℝ (Submodule.span ℝ {functionalResidual v y θ}) ≤ 1 :=
    finrank_span_le_card {functionalResidual v y θ}
  have htan : Module.finrank ℝ (paramTangentSpace v θ) ≤ p :=
    finrank_paramTangentSpace_le v θ
  omega

/-- The discretized functional residual vector $r_\theta^{\Lambda_\theta} \in \mathbb{R}^N$ with
entries $(r_\theta^{\Lambda_\theta})_i = \lambda_i^\theta(r_\theta)$ produced by linear
measurements $\Lambda_\theta : \mathrm{Fin}\,N \to (\overline{T_\theta \mathcal{M}_v})'$. -/
def discreteFunctionalResidual (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ)
    (θ : EuclideanSpace ℝ (Fin p))
    (Λ : Fin N → Module.Dual ℝ (extendedTangentSpace v y θ)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i ↦
    Λ i ⟨functionalResidual v y θ, functionalResidual_mem_extendedTangentSpace v y θ⟩

/-- Definitional unfolding of `discreteFunctionalResidual`. -/
theorem discreteFunctionalResidual_def (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ)
    (θ : EuclideanSpace ℝ (Fin p))
    (Λ : Fin N → Module.Dual ℝ (extendedTangentSpace v y θ)) :
    discreteFunctionalResidual v y θ Λ =
      WithLp.toLp 2 fun i ↦
        Λ i ⟨functionalResidual v y θ, functionalResidual_mem_extendedTangentSpace v y θ⟩ := by
  rfl

/-- Coordinate evaluation of `discreteFunctionalResidual`. -/
@[simp, grind =]
theorem discreteFunctionalResidual_apply (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ)
    (θ : EuclideanSpace ℝ (Fin p))
    (Λ : Fin N → Module.Dual ℝ (extendedTangentSpace v y θ)) (i : Fin N) :
    discreteFunctionalResidual v y θ Λ i =
      Λ i ⟨functionalResidual v y θ, functionalResidual_mem_extendedTangentSpace v y θ⟩ := by
  rfl

/-- The $N \times p$ discretized functional Jacobian matrix $J_\theta^{\Lambda_\theta}$ with
entries $(J_\theta^{\Lambda_\theta})_{ij} = \lambda_i^\theta(\partial_j v_\theta)$. -/
def discreteFunctionalJacobianMatrix (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ)
    (θ : EuclideanSpace ℝ (Fin p))
    (Λ : Fin N → Module.Dual ℝ (extendedTangentSpace v y θ)) : Matrix (Fin N) (Fin p) ℝ :=
  Matrix.of fun i j ↦ Λ i ⟨paramDeriv v θ j, paramDeriv_mem_extendedTangentSpace v y θ j⟩

/-- Definitional unfolding of `discreteFunctionalJacobianMatrix`. -/
theorem discreteFunctionalJacobianMatrix_def (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ)
    (θ : EuclideanSpace ℝ (Fin p))
    (Λ : Fin N → Module.Dual ℝ (extendedTangentSpace v y θ)) :
    discreteFunctionalJacobianMatrix v y θ Λ =
      Matrix.of fun i j ↦ Λ i ⟨paramDeriv v θ j, paramDeriv_mem_extendedTangentSpace v y θ j⟩ := by
  rfl

/-- Entrywise evaluation of `discreteFunctionalJacobianMatrix`. -/
@[simp, grind =]
theorem discreteFunctionalJacobianMatrix_apply (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ)
    (θ : EuclideanSpace ℝ (Fin p))
    (Λ : Fin N → Module.Dual ℝ (extendedTangentSpace v y θ)) (i : Fin N) (j : Fin p) :
    discreteFunctionalJacobianMatrix v y θ Λ i j =
      Λ i ⟨paramDeriv v θ j, paramDeriv_mem_extendedTangentSpace v y θ j⟩ := by
  rfl

/-- The discretized functional Jacobian operator $J_\theta^{\Lambda_\theta} : \mathbb{R}^p \to_L
\mathbb{R}^N$ induced by `discreteFunctionalJacobianMatrix v y θ Λ`. -/
def discreteFunctionalJacobian (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ)
    (θ : EuclideanSpace ℝ (Fin p))
    (Λ : Fin N → Module.Dual ℝ (extendedTangentSpace v y θ)) :
    EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  LinearMap.toContinuousLinearMap
    (Matrix.toEuclideanLin (discreteFunctionalJacobianMatrix v y θ Λ))

/-- Definitional unfolding of `discreteFunctionalJacobian`. -/
theorem discreteFunctionalJacobian_def (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ)
    (θ : EuclideanSpace ℝ (Fin p))
    (Λ : Fin N → Module.Dual ℝ (extendedTangentSpace v y θ)) :
    discreteFunctionalJacobian v y θ Λ =
      LinearMap.toContinuousLinearMap
        (Matrix.toEuclideanLin (discreteFunctionalJacobianMatrix v y θ Λ)) := by
  rfl

/-- Action of `discreteFunctionalJacobian` expressed through `Matrix.toEuclideanLin`. -/
theorem discreteFunctionalJacobian_eq_toEuclideanLin_apply (v : EuclideanSpace ℝ (Fin p) → ℋ)
    (y : ℋ) (θ : EuclideanSpace ℝ (Fin p))
    (Λ : Fin N → Module.Dual ℝ (extendedTangentSpace v y θ)) (ξ : EuclideanSpace ℝ (Fin p)) :
    discreteFunctionalJacobian v y θ Λ ξ =
      Matrix.toEuclideanLin (discreteFunctionalJacobianMatrix v y θ Λ) ξ := by
  rfl

/-- Applying `discreteFunctionalJacobian v y θ Λ` to a parameter update $\xi \in \mathbb{R}^p$
evaluates the $i$-th measurement functional $\lambda_i^\theta$ on $\mathrm{d}v_\theta[\xi]$. -/
@[simp, grind =]
theorem discreteFunctionalJacobian_apply (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ)
    (θ : EuclideanSpace ℝ (Fin p))
    (Λ : Fin N → Module.Dual ℝ (extendedTangentSpace v y θ))
    (ξ : EuclideanSpace ℝ (Fin p)) (i : Fin N) :
    discreteFunctionalJacobian v y θ Λ ξ i =
      Λ i ⟨fderiv ℝ v θ ξ, fderiv_apply_mem_extendedTangentSpace v y θ ξ⟩ := by
  rw [discreteFunctionalJacobian_def, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLpLin_apply]
  change Matrix.mulVec (discreteFunctionalJacobianMatrix v y θ Λ) ξ.ofLp i = _
  simp only [Matrix.mulVec, dotProduct, discreteFunctionalJacobianMatrix_apply]
  have hsub :
      (⟨fderiv ℝ v θ ξ, fderiv_apply_mem_extendedTangentSpace v y θ ξ⟩ :
          extendedTangentSpace v y θ) =
        ∑ j : Fin p, ξ j • ⟨paramDeriv v θ j, paramDeriv_mem_extendedTangentSpace v y θ j⟩ := by
    ext
    simp [fderiv_apply_eq_sum_paramDeriv]
  rw [hsub, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [LinearMap.map_smul, smul_eq_mul, mul_comm]

/-- A parameter correction $\xi \in \mathbb{R}^p$ solves the discretized linear system
$J_\theta^{\Lambda_\theta} \xi = r_\theta^{\Lambda_\theta}$ if and only if every measurement
$\lambda_i^\theta$ annihilates $\mathrm{d}v_\theta[\xi] - r_\theta$. -/
theorem discreteFunctionalJacobian_eq_discreteFunctionalResidual_iff
    (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ) (θ : EuclideanSpace ℝ (Fin p))
    (Λ : Fin N → Module.Dual ℝ (extendedTangentSpace v y θ)) (ξ : EuclideanSpace ℝ (Fin p)) :
    discreteFunctionalJacobian v y θ Λ ξ = discreteFunctionalResidual v y θ Λ ↔
      ∀ i : Fin N,
        Λ i ⟨fderiv ℝ v θ ξ - functionalResidual v y θ,
          sub_mem_extendedTangentSpace v y θ ξ⟩ = 0 := by
  rw [PiLp.ext_iff]
  refine forall_congr' fun i ↦ ?_
  have hsub :
      (⟨fderiv ℝ v θ ξ - functionalResidual v y θ,
          sub_mem_extendedTangentSpace v y θ ξ⟩ : extendedTangentSpace v y θ) =
        ⟨fderiv ℝ v θ ξ, fderiv_apply_mem_extendedTangentSpace v y θ ξ⟩ -
          ⟨functionalResidual v y θ, functionalResidual_mem_extendedTangentSpace v y θ⟩ :=
    rfl
  rw [hsub, map_sub, sub_eq_zero, ← discreteFunctionalJacobian_apply,
    ← discreteFunctionalResidual_apply]

end ExtendedTangentSpace

/-! ### 4. Weak Bilinear Operators, Lax--Milgram Green Lifts, and Elliptic Specialization -/

section WeakBilinOperator

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The weak operator $\mathfrak{L}_a : V \to_L V'$ associated with a continuous bilinear form
$a : V \times V \to \mathbb{R}$, sending $w \in V$ to the continuous linear functional
$z \mapsto a(w, z)$. -/
def weakBilinOperator (a : V →L[ℝ] V →L[ℝ] ℝ) : V →L[ℝ] StrongDual ℝ V :=
  a

/-- Definitional unfolding of `weakBilinOperator`. -/
theorem weakBilinOperator_def (a : V →L[ℝ] V →L[ℝ] ℝ) :
    weakBilinOperator a = a := by
  rfl

/-- Duality pairing evaluation $\langle \mathfrak{L}_a w, z \rangle = a(w, z)$ of
`weakBilinOperator`. -/
@[simp, grind =]
theorem weakBilinOperator_apply (a : V →L[ℝ] V →L[ℝ] ℝ) (w z : V) :
    weakBilinOperator a w z = a w z := by
  rfl

end WeakBilinOperator

section GreenLift

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {a : V →L[ℝ] V →L[ℝ] ℝ}

/-- Lax--Milgram continuous linear isomorphism $\mathfrak{L}_a : V \simeq_L V'$ induced by a
coercive continuous bilinear form `a` on a complete real Hilbert space `V`, with inverse given by
`IsCoercive.solutionOfFunctional`. -/
def weakBilinEquiv (ha : IsCoercive a) : V ≃L[ℝ] StrongDual ℝ V :=
  ContinuousLinearEquiv.equivOfInverse (weakBilinOperator a) ha.solutionOfFunctional
    (fun u ↦ (ha.eq_solutionOfFunctional (ℓ := weakBilinOperator a u) fun v ↦ rfl).symm)
    (fun ℓ ↦ by
      ext w
      simp [ha.apply_solutionOfFunctional_eq])

/-- Definitional characterization of `weakBilinEquiv` via its underlying continuous linear map. -/
theorem weakBilinEquiv_def (ha : IsCoercive a) :
    (weakBilinEquiv ha).toContinuousLinearMap = weakBilinOperator a := by
  rfl

/-- Applying `weakBilinEquiv ha` to `w` yields `weakBilinOperator a w`. -/
theorem weakBilinEquiv_eq_weakBilinOperator (ha : IsCoercive a) (w : V) :
    weakBilinEquiv ha w = weakBilinOperator a w := by
  rfl

/-- Duality pairing evaluation $\langle \mathfrak{L}_a w, z \rangle = a(w, z)$ of
`weakBilinEquiv ha`. -/
@[simp, grind =]
theorem weakBilinEquiv_apply (ha : IsCoercive a) (w z : V) :
    weakBilinEquiv ha w z = a w z := by
  rfl

/-- Applying `(weakBilinEquiv ha).symm` evaluates the Lax--Milgram solution operator
`ha.solutionOfFunctional`. -/
@[simp, grind =]
theorem weakBilinEquiv_symm_apply (ha : IsCoercive a) (ℓ : StrongDual ℝ V) :
    (weakBilinEquiv ha).symm ℓ = ha.solutionOfFunctional ℓ := by
  rfl

/-- The Lax--Milgram Green lift $\mathfrak{g}_\ell = \mathfrak{L}_a^{-1}[\ell] \in V$ of a
continuous linear functional $\ell \in V'$. -/
def greenLift (ha : IsCoercive a) (ℓ : StrongDual ℝ V) : V :=
  (weakBilinEquiv ha).symm ℓ

/-- Definitional unfolding of `greenLift`. -/
theorem greenLift_def (ha : IsCoercive a) (ℓ : StrongDual ℝ V) :
    greenLift ha ℓ = (weakBilinEquiv ha).symm ℓ := by
  rfl

/-- Left variational reproducing identity $a(\mathfrak{g}_\ell, w) = \ell(w)$ for
`greenLift`. -/
@[simp, grind =]
theorem apply_greenLift_left (ha : IsCoercive a) (ℓ : StrongDual ℝ V) (w : V) :
    a (greenLift ha ℓ) w = ℓ w := by
  rw [greenLift_def, weakBilinEquiv_symm_apply, ha.apply_solutionOfFunctional_eq]

/-- Applying `weakBilinOperator a` to `greenLift ha ℓ` recovers the functional `ℓ`. -/
@[simp, grind =]
theorem weakBilinOperator_greenLift (ha : IsCoercive a) (ℓ : StrongDual ℝ V) :
    weakBilinOperator a (greenLift ha ℓ) = ℓ := by
  ext w
  rw [weakBilinOperator_apply, apply_greenLift_left]

/-- Taking `greenLift ha` of `weakBilinOperator a u` recovers `u`. -/
@[simp, grind =]
theorem greenLift_weakBilinOperator (ha : IsCoercive a) (u : V) :
    greenLift ha (weakBilinOperator a u) = u := by
  rw [greenLift_def, ← weakBilinEquiv_eq_weakBilinOperator ha u,
    ContinuousLinearEquiv.symm_apply_apply]

/-- Uniqueness characterization of `greenLift ha ℓ`: `u = greenLift ha ℓ` if and only if
`a u w = ℓ w` for all `w : V`. -/
theorem eq_greenLift_iff (ha : IsCoercive a) {ℓ : StrongDual ℝ V} {u : V} :
    u = greenLift ha ℓ ↔ ∀ w : V, a u w = ℓ w := by
  rw [greenLift_def, weakBilinEquiv_symm_apply]
  exact ⟨by rintro rfl; exact ha.apply_solutionOfFunctional_eq ℓ, ha.eq_solutionOfFunctional⟩

/-- Right variational reproducing identity $a(w, \mathfrak{g}_\ell) = \ell(w)$ for symmetric
coercive bilinear forms. -/
theorem apply_greenLift_right (hsymm : ∀ u v : V, a u v = a v u) (ha : IsCoercive a)
    (ℓ : StrongDual ℝ V) (w : V) :
    a w (greenLift ha ℓ) = ℓ w := by
  rw [hsymm w (greenLift ha ℓ), apply_greenLift_left]

end GreenLift

section EllipticSobolev

attribute [local instance] TauCeti.W1p0.instInnerProductSpace TauCeti.W1p0.instNormedAddCommGroup
attribute [local instance] TauCeti.PDE.instSeminormedAddCommGroupW1p TauCeti.PDE.instNormedSpaceW1p

variable {n : ℕ} {Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))}
  {A : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {α β : ℝ}

/-- Essential boundedness of the drift-free, mass-free energy integrand associated with a
measurable uniformly elliptic matrix field $A$ on $\Omega \subseteq \mathbb{R}^{n+1}$. -/
theorem memLp_energyIntegrand_of_uniformlyEllipticOn
    (hA : TauCeti.PDE.UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) A α β)
    (hA_meas : MeasureTheory.AEStronglyMeasurable A (MeasureTheory.volume.restrict Omega)) :
    MeasureTheory.MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (MeasureTheory.volume.restrict Omega) :=
  TauCeti.PDE.memLp_energyIntegrand_of_bounds (b := 0) (c := 0) (beta := 0) (gamma := 0)
    hA.upper_nonneg hA_meas MeasureTheory.aestronglyMeasurable_const
    MeasureTheory.aestronglyMeasurable_const
    (fun _x hx eta xi ↦ hA.upper_bound hx eta xi)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

/-- Coercivity on $H_0^1(\Omega)$ (`TauCeti.W1p0 volume Omega 2`) of the principal divergence-form
energy bilinear form `TauCeti.PDE.energyFormH1L0` for a measurable uniformly elliptic diffusion
matrix $A$ on $\Omega \subseteq B(z, R)$. -/
theorem isCoercive_energyFormH1L0_of_uniformlyEllipticOn_subset_ball
    (hA : TauCeti.PDE.UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) A α β)
    (hA_meas : MeasureTheory.AEStronglyMeasurable A (MeasureTheory.volume.restrict Omega))
    {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball z R)
    (hcoeff : MeasureTheory.MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (MeasureTheory.volume.restrict Omega)) :
    IsCoercive (TauCeti.PDE.energyFormH1L0 (a := A) (b := 0) (c := 0) hcoeff) :=
  hA.isCoercive_energyFormH1L0_of_subset_ball (b := 0) (c := 0) hA_meas
    MeasureTheory.aestronglyMeasurable_const MeasureTheory.aestronglyMeasurable_const
    (beta := 0) (fun _ _ ↦ by simp) (gamma := 0) (fun _ _ ↦ by simp)
    (fun _ _ ↦ le_rfl) hball (by simpa using hA.pos) hcoeff

/-- Symmetry of the bundled $H_0^1(\Omega)$ energy bilinear form `TauCeti.PDE.energyFormH1L0` for
an almost-everywhere symmetric diffusion matrix field $A$. -/
theorem energyFormH1L0_zero_zero_comm
    (hcoeff : MeasureTheory.MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (MeasureTheory.volume.restrict Omega))
    (hA_symm : ∀ᵐ x ∂MeasureTheory.volume.restrict
      (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), (A x).IsSymm)
    (u v : TauCeti.W1p0 MeasureTheory.volume Omega 2) :
    TauCeti.PDE.energyFormH1L0 (a := A) (b := 0) (c := 0) hcoeff u v =
      TauCeti.PDE.energyFormH1L0 (a := A) (b := 0) (c := 0) hcoeff v u :=
  TauCeti.PDE.energyFormH1L0_comm (a := A) (b := 0) (c := 0) hcoeff
    (fun u v ↦ TauCeti.PDE.energyFormH1_comm_of_isSymm_ae hA_symm u v) u v

/-- Concrete instantiation of `weakBilinEquiv` on $H_0^1(\Omega)$ (`TauCeti.W1p0 volume Omega 2`):
for a uniformly elliptic matrix field $A$ on $\Omega \subseteq B(z, R)$, the Lax--Milgram
isomorphism $\mathfrak{L}_A : H_0^1(\Omega) \simeq_L H^{-1}(\Omega)$ acts via the gradient integral
$\int_\Omega \langle A \nabla u, \nabla v \rangle\,\mathrm{d}x$. -/
theorem weakBilinEquiv_energyFormH1L0_apply_eq_setIntegral
    (hA : TauCeti.PDE.UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) A α β)
    (hA_meas : MeasureTheory.AEStronglyMeasurable A (MeasureTheory.volume.restrict Omega))
    {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball z R)
    (hcoeff : MeasureTheory.MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (MeasureTheory.volume.restrict Omega))
    (u v : TauCeti.W1p0 MeasureTheory.volume Omega 2) :
    weakBilinEquiv
      (isCoercive_energyFormH1L0_of_uniformlyEllipticOn_subset_ball hA hA_meas hball hcoeff) u v =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        TauCeti.PDE.matrixBilinearForm (A x)
          (TauCeti.W1p.gradient (v : TauCeti.W1p MeasureTheory.volume Omega 2) x)
          (TauCeti.W1p.gradient (u : TauCeti.W1p MeasureTheory.volume Omega 2) x) :=
  (weakBilinEquiv_apply
    (isCoercive_energyFormH1L0_of_uniformlyEllipticOn_subset_ball hA hA_meas hball hcoeff)
    u v).trans
    ((TauCeti.PDE.energyFormH1L0_apply (a := A) (b := 0) (c := 0) hcoeff u v).trans
      (TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral A
        (u : TauCeti.W1p MeasureTheory.volume Omega 2)
        (v : TauCeti.W1p MeasureTheory.volume Omega 2)))

/-- Concrete instantiation of `greenLift` on $H_0^1(\Omega)$ (`TauCeti.W1p0 volume Omega 2`) for an
almost-everywhere symmetric uniformly elliptic matrix field $A$ on $\Omega \subseteq B(z, R)$:
the Green lift $\mathfrak{g}_\ell = \mathfrak{L}_A^{-1}[\ell] \in H_0^1(\Omega)$ satisfies both
left and right variational reproducing identities against every test function
$w \in H_0^1(\Omega)$. -/
theorem apply_greenLift_energyFormH1L0_right_of_subset_ball
    (hA : TauCeti.PDE.UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) A α β)
    (hA_meas : MeasureTheory.AEStronglyMeasurable A (MeasureTheory.volume.restrict Omega))
    (hA_symm : ∀ᵐ x ∂MeasureTheory.volume.restrict
      (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), (A x).IsSymm)
    {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball z R)
    (hcoeff : MeasureTheory.MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤
      (MeasureTheory.volume.restrict Omega))
    (ℓ : StrongDual ℝ (TauCeti.W1p0 MeasureTheory.volume Omega 2))
    (w : TauCeti.W1p0 MeasureTheory.volume Omega 2) :
    TauCeti.PDE.energyFormH1L0 (a := A) (b := 0) (c := 0) hcoeff w
      (greenLift
        (isCoercive_energyFormH1L0_of_uniformlyEllipticOn_subset_ball hA hA_meas hball hcoeff)
        ℓ) = ℓ w :=
  apply_greenLift_right (energyFormH1L0_zero_zero_comm hcoeff hA_symm)
    (isCoercive_energyFormH1L0_of_uniformlyEllipticOn_subset_ball hA hA_meas hball hcoeff) ℓ w

end EllipticSobolev

end Papers.arxiv_2609_20641
