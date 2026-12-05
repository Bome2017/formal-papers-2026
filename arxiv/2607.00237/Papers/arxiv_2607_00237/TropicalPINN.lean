module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carla Valencia-Negrete, Cristhian
   Garay-Lopez, Marco Favela-Rodriguez, Alonso Andapia-Viveros, "Tropical Geometry as a
   Restricted Architecture for Physics-Informed Neural Networks: Applications in Nonlinear
   Fluid-Structure Examples", arXiv:2607.00237, https://arxiv.org/abs/2607.00237v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Carla Valencia-Negrete, Cristhian Garay-Lopez,
Marco Favela-Rodriguez, and Alonso Andapia-Viveros, "Tropical Geometry as a Restricted
Architecture for Physics-Informed Neural Networks: Applications in Nonlinear Fluid-Structure
Examples", arXiv:2607.00237 (v1), https://arxiv.org/abs/2607.00237v1. Original paper copyright (c)
2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2607_00237/README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Tropical-PINN Architecture, Hypothesis Spaces, and Falkner–Skan Coefficient Recovery

Formalizes Sections 3 and 5 (together with support inclusions and coefficient comparisons from
Section 4) of Carla Valencia-Negrete, Cristhian Garay-Lopez, Marco Favela-Rodriguez, and Alonso
Andapia-Viveros, *Tropical Geometry as a Restricted Architecture for Physics-Informed Neural
Networks: Applications in Nonlinear Fluid-Structure Examples* (`arXiv:2607.00237v1`).

## Main declarations

* `Papers.arxiv_2607_00237.NetworkArchitecture`,
  `Papers.arxiv_2607_00237.NetworkArchitecture.hypothesisSpace`,
  `Papers.arxiv_2607_00237.NetworkArchitecture.IsContinuousInParams`: parameterized network
  architectures `f_𝒜 : 𝒳 × Θ → 𝒴` over `Θ ⊆ ℝ^D`, hypothesis spaces `ℋ_𝒜`, and parameter
  continuity.
* `Papers.arxiv_2607_00237.FeedforwardNet`, `Papers.arxiv_2607_00237.FeedforwardNet.eval`,
  `Papers.arxiv_2607_00237.FeedforwardNet.toArchitecture`,
  `Papers.arxiv_2607_00237.FeedforwardNet.isContinuousInParams`,
  `Papers.arxiv_2607_00237.affineParamsEquiv`: deep feedforward compositions
  `(σ_L ∘ W_L ∘ ⋯ ∘ σ_1 ∘ W_1)` with `AffineMap ℝ (Fin dIn → ℝ) (Fin dOut → ℝ)` and
  coordinatewise activations.
* `Papers.arxiv_2607_00237.tropicalSupportArch`,
  `Papers.arxiv_2607_00237.supportSpanSubmodule`,
  `Papers.arxiv_2607_00237.hypothesisSpace_tropicalSupportArch_eq`,
  `Papers.arxiv_2607_00237.finrank_supportSpanSubmodule`,
  `Papers.arxiv_2607_00237.blasius_hypothesisSpace_ssubset_falknerSkan`: tropical support
  architecture `𝒜_trop`, linear independence and dimension `|S|` of `span {t^k}_{k ∈ S}`, ambient
  inclusion `ℋ_S ⊆ ℋ_𝒜`, and strict subspace inclusion from sparse Blasius to dense Falkner–Skan.
* `Papers.arxiv_2607_00237.tropPINNAnsatz`, `Papers.arxiv_2607_00237.tropPINNArch`,
  `Papers.arxiv_2607_00237.tropPINNAnsatz_zero`,
  `Papers.arxiv_2607_00237.deriv_tropPINNAnsatz_zero`,
  `Papers.arxiv_2607_00237.iteratedDeriv_two_tropPINNAnsatz_zero`,
  `Papers.arxiv_2607_00237.iteratedDeriv_three_tropPINNAnsatz_blasius`: Tropical-PINN ansatz
  `(α / 2) η^2 + ∑_{k ∈ S_trop} w_k η^k`, smoothness, exact wall boundary conditions, and
  vanishing of forbidden Blasius orders `3` and `4`.
* `Papers.arxiv_2607_00237.falknerSkanResidual`, `Papers.arxiv_2607_00237.falknerSkanLoss`,
  `Papers.arxiv_2607_00237.falknerSkanLoss_eq_zero_iff`,
  `Papers.arxiv_2607_00237.hiemenz_stagnation_coeff_iff`,
  `Papers.arxiv_2607_00237.blasius_normalized_coeff_iff`,
  `Papers.arxiv_2607_00237.classicalBlasius_coeff_iff`: Falkner–Skan residual, `L²([0, η_max])`
  physics loss, zero-loss characterization, and exact recovery of `w_3 = -β / 6` (Hiemenz `-1 / 6`)
  and `w_5 = -α^2 / 120` (reconciled against `-α^2 / 240` for `y''' + (1 / 2) y y'' = 0`).

## Source correspondence

* `elsarticle-template-harv.tex` (`arXiv:2607.00237v1`):
  * Section 3 (`\label{sec:method}`, lines 230–240): `NetworkArchitecture`, `hypothesisSpace`,
    `IsContinuousInParams`, `FeedforwardNet`, `tropicalSupportArch`, `supportSpanSubmodule`.
  * Section 4.2 (lines 276–322): `blasiusFullSupport`, `falknerSkanDenseSupport`,
    `blasius_hypothesisSpace_ssubset_falknerSkan`, `blasius_normalized_coeff_iff`.
  * Section 5.1–5.3 (lines 326–347): `tropPINNAnsatz`, `tropPINNArch`, `falknerSkanResidual`,
    `falknerSkanLoss`, `falknerSkanLoss_eq_zero_iff`, `hiemenz_stagnation_coeff_iff`,
    `blasius_normalized_coeff_iff`, `classicalBlasius_coeff_iff`.

## Formalization Notes

In `arXiv:2607.00237v1`, Equation `\label{eq:Falkner-Skan}` at `β = 0` is `y''' + y y'' = 0`,
giving `w_5 = -α^2 / 120` (Section 4, line 297), whereas Section 5.3 (line 345) lists
`w_5 = -α^2 / 240`, which corresponds to Schlichting's normalization `y''' + (1 / 2) y y'' = 0`
(`classicalBlasiusResidual`). Both statements and the mismatch when `α ≠ 0` are formalized below.
-/

@[expose] public section

open scoped ContDiff BigOperators

namespace Papers.arxiv_2607_00237

section Architectures

/-- Parameterized network architecture `f_𝒜 : 𝒳 × Θ → 𝒴` over a parameter domain `Θ ⊆ ℝ^D`. -/
@[ext]
structure NetworkArchitecture (X Y : Type*) (D : ℕ) where
  /-- Admissible parameter domain `Θ ⊆ ℝ^D`. -/
  paramDomain : Set (Fin D → ℝ)
  /-- Realization map `f_𝒜(x; θ)` evaluated at input `x` and parameter vector `θ`. -/
  realize : X → (Fin D → ℝ) → Y

variable {X Y : Type*} {D : ℕ}

/-- Hypothesis space `ℋ_𝒜 = {f_𝒜(·; θ) | θ ∈ Θ}` generated by an architecture `A`. -/
def NetworkArchitecture.hypothesisSpace (A : NetworkArchitecture X Y D) : Set (X → Y) :=
  {g | ∃ θ ∈ A.paramDomain, g = fun x ↦ A.realize x θ}

/-- Unfolding identity for `NetworkArchitecture.hypothesisSpace`. -/
theorem NetworkArchitecture.hypothesisSpace_def (A : NetworkArchitecture X Y D) :
    A.hypothesisSpace = {g | ∃ θ ∈ A.paramDomain, g = fun x ↦ A.realize x θ} := rfl
@[simp, grind =]
theorem NetworkArchitecture.mem_hypothesisSpace_iff (A : NetworkArchitecture X Y D) (g : X → Y) :
    g ∈ A.hypothesisSpace ↔ ∃ θ ∈ A.paramDomain, g = fun x ↦ A.realize x θ := Iff.rfl

/-- Parameter-continuity predicate: `θ ↦ A.realize x θ` is continuous on `Θ` for every `x`. -/
def NetworkArchitecture.IsContinuousInParams [TopologicalSpace Y]
    (A : NetworkArchitecture X Y D) : Prop :=
  ∀ x, ContinuousOn (fun θ ↦ A.realize x θ) A.paramDomain

/-- Unfolding identity for `NetworkArchitecture.IsContinuousInParams`. -/
theorem NetworkArchitecture.isContinuousInParams_def [TopologicalSpace Y]
    (A : NetworkArchitecture X Y D) :
    A.IsContinuousInParams ↔ ∀ x, ContinuousOn (fun θ ↦ A.realize x θ) A.paramDomain := Iff.rfl
@[simp, grind =]
theorem NetworkArchitecture.isContinuousInParams_iff [TopologicalSpace Y]
    (A : NetworkArchitecture X Y D) :
    A.IsContinuousInParams ↔ ∀ x, ContinuousOn (fun θ ↦ A.realize x θ) A.paramDomain := Iff.rfl

end Architectures

section FeedforwardNetworks

/-- Scalar parameter count (weights and biases) of a single affine layer `ℝ^{dIn} → ℝ^{dOut}`. -/
abbrev layerParamDim (dIn dOut : ℕ) : ℕ := dOut * dIn + dOut

/-- Affine map `W(x) = M x + b` from `ℝ^{dIn}` to `ℝ^{dOut}` extracted from a flat parameter
vector `θ : Fin (layerParamDim dIn dOut) → ℝ`. -/
def affineOfParams (dIn dOut : ℕ) (θ : Fin (layerParamDim dIn dOut) → ℝ) :
    (Fin dIn → ℝ) →ᵃ[ℝ] (Fin dOut → ℝ) :=
  (Matrix.mulVecLin (Matrix.of fun i j ↦
    θ (Fin.castAdd dOut (finProdFinEquiv (i, j))))).toAffineMap +
    AffineMap.const ℝ (Fin dIn → ℝ) (fun i ↦ θ (Fin.natAdd (dOut * dIn) i))

@[simp, grind =]
theorem affineOfParams_apply (dIn dOut : ℕ) (θ : Fin (layerParamDim dIn dOut) → ℝ)
    (x : Fin dIn → ℝ) (i : Fin dOut) :
    affineOfParams dIn dOut θ x i =
      (∑ j : Fin dIn, θ (Fin.castAdd dOut (finProdFinEquiv (i, j))) * x j) +
        θ (Fin.natAdd (dOut * dIn) i) := by
  simp [affineOfParams, Matrix.mulVec, dotProduct]

/-- Linear equivalence identifying `ℝ^{dOut * dIn + dOut}` with all affine maps
`(Fin dIn → ℝ) →ᵃ[ℝ] (Fin dOut → ℝ)`. -/
def affineParamsEquiv (dIn dOut : ℕ) :
    (Fin (layerParamDim dIn dOut) → ℝ) ≃ₗ[ℝ] ((Fin dIn → ℝ) →ᵃ[ℝ] (Fin dOut → ℝ)) where
  toFun := affineOfParams dIn dOut
  invFun W := Fin.addCases
    (fun k ↦ W.linear (Pi.single (finProdFinEquiv.symm k).2 1) (finProdFinEquiv.symm k).1)
    (fun i ↦ W 0 i)
  left_inv θ := by
    ext idx
    refine Fin.addCases ?_ ?_ idx
    · intro k; dsimp only; rw [Fin.addCases_left, affineOfParams]
      simp only [AffineMap.add_linear, LinearMap.toAffineMap_linear, AffineMap.const_linear,
        add_zero, Matrix.mulVecLin_apply, Matrix.mulVec_single, Pi.smul_apply, Matrix.col_apply,
        Matrix.of_apply, op_smul_eq_smul, one_smul]
      exact congrArg (fun m ↦ θ (Fin.castAdd dOut m)) (finProdFinEquiv.apply_symm_apply k)
    · intro i; simp [affineOfParams, Matrix.mulVec]
  right_inv W := by
    ext x i; rw [affineOfParams_apply]
    have hlin : W.linear x = ∑ j : Fin dIn, x j • W.linear (Pi.single j 1) := by
      conv_lhs => rw [pi_eq_sum_univ' x]
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ map_smul W.linear _ _
    have hdecomp : W x = W.linear x + W 0 := congrFun W.decomp x
    rw [hdecomp, Pi.add_apply, hlin]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.addCases_left,
      Fin.addCases_right, Equiv.symm_apply_apply]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  map_add' θ₁ θ₂ := by
    ext x i
    simp only [affineOfParams_apply, Pi.add_apply, FunLike.coe_add, add_mul,
      Finset.sum_add_distrib]
    ring
  map_smul' c θ := by
    ext x i
    simp only [affineOfParams_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      FunLike.coe_smul, mul_assoc, ← Finset.mul_sum]
    ring

@[simp]
theorem affineParamsEquiv_apply (dIn dOut : ℕ) (θ : Fin (layerParamDim dIn dOut) → ℝ) :
    affineParamsEquiv dIn dOut θ = affineOfParams dIn dOut θ := rfl

/-- Deep feedforward neural network chain `(σ_L ∘ W_L ∘ ⋯ ∘ σ_1 ∘ W_1)` mapping `ℝ^{dIn}` to
`ℝ^{dOut}` with coordinatewise nonlinear activations `σ_i : ℝ → ℝ`. -/
inductive FeedforwardNet : ℕ → ℕ → Type where
  | id (d : ℕ) : FeedforwardNet d d
  | layer {dIn dMid : ℕ} (dOut : ℕ) (prev : FeedforwardNet dIn dMid)
      (act : ℝ → ℝ) : FeedforwardNet dIn dOut

/-- Number of affine layers in a `FeedforwardNet`. -/
def FeedforwardNet.depth {dIn dOut : ℕ} : FeedforwardNet dIn dOut → ℕ
  | .id _ => 0
  | .layer _ prev _ => prev.depth + 1

/-- Total number of learnable weights and biases in a `FeedforwardNet`. -/
def FeedforwardNet.paramDim {dIn dOut : ℕ} : FeedforwardNet dIn dOut → ℕ
  | .id _ => 0
  | .layer (dMid := dMid) dOut prev _ => prev.paramDim + layerParamDim dMid dOut

/-- Evaluates a `FeedforwardNet` on input `x` and parameter vector `θ`. -/
def FeedforwardNet.eval {dIn dOut : ℕ} :
    (net : FeedforwardNet dIn dOut) → (Fin dIn → ℝ) → (Fin net.paramDim → ℝ) → (Fin dOut → ℝ)
  | .id _, x, _ => x
  | .layer (dMid := dMid) dOut prev act, x, θ =>
      let w := affineOfParams dMid dOut (fun j ↦ θ (Fin.natAdd prev.paramDim j))
      fun i ↦ act (w (prev.eval x (fun i ↦ θ (Fin.castAdd (layerParamDim dMid dOut) i))) i)

/-- Views a `FeedforwardNet` as a `NetworkArchitecture` on parameter domain `Set.univ`. -/
def FeedforwardNet.toArchitecture {dIn dOut : ℕ} (net : FeedforwardNet dIn dOut) :
    NetworkArchitecture (Fin dIn → ℝ) (Fin dOut → ℝ) net.paramDim where
  paramDomain := Set.univ
  realize := net.eval

/-- Predicate asserting that every activation function in `net` is continuous on `ℝ`. -/
def FeedforwardNet.HasContinuousActivations {dIn dOut : ℕ} : FeedforwardNet dIn dOut → Prop
  | .id _ => True
  | .layer _ prev act => Continuous act ∧ prev.HasContinuousActivations

private lemma continuous_affineOfParams_eval {n dIn dOut : ℕ}
    {f : (Fin n → ℝ) → (Fin dIn → ℝ)} {g : (Fin n → ℝ) → (Fin (layerParamDim dIn dOut) → ℝ)}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun θ ↦ affineOfParams dIn dOut (g θ) (f θ)) := by
  refine continuous_pi fun i ↦ ?_; simp only [affineOfParams_apply]
  refine Continuous.add ?_ ((continuous_apply _).comp hg)
  exact continuous_finsetSum Finset.univ fun j _ ↦
    ((continuous_apply _).comp hg).mul ((continuous_apply j).comp hf)

private theorem continuous_feedforward_eval :
    ∀ {dIn dOut : ℕ} (net : FeedforwardNet dIn dOut),
      net.HasContinuousActivations → ∀ x, Continuous (fun θ ↦ net.eval x θ)
  | _, _, .id _, _, _ => continuous_const
  | _, _, .layer (dMid := dMid) dOut prev act, hact, x => by
      simp only [FeedforwardNet.eval]
      have hPrev : Continuous (fun θ : Fin (prev.paramDim + layerParamDim dMid dOut) → ℝ ↦
          prev.eval x (fun i ↦ θ (Fin.castAdd (layerParamDim dMid dOut) i))) :=
        (continuous_feedforward_eval prev hact.2 x).comp (continuous_pi fun i ↦ continuous_apply _)
      have hLast : Continuous (fun θ : Fin (prev.paramDim + layerParamDim dMid dOut) → ℝ ↦
          fun j ↦ θ (Fin.natAdd prev.paramDim j)) := continuous_pi fun j ↦ continuous_apply _
      exact continuous_pi fun i ↦
        hact.1.comp ((continuous_apply i).comp (continuous_affineOfParams_eval hPrev hLast))

/-- Every `FeedforwardNet` with continuous activation functions depends continuously on its
parameters. -/
theorem FeedforwardNet.isContinuousInParams {dIn dOut : ℕ} (net : FeedforwardNet dIn dOut)
    (hact : net.HasContinuousActivations) : net.toArchitecture.IsContinuousInParams := by
  rw [NetworkArchitecture.isContinuousInParams_iff]
  exact fun x ↦ (continuous_feedforward_eval net hact x).continuousOn

/-- Concrete depth-2 ReLU feedforward network `ℝ → ℝ^2 → ℝ`. -/
noncomputable def exampleTwoLayerNet : FeedforwardNet 1 1 :=
  .layer 1 (.layer 2 (.id 1) (fun u ↦ max 0 u)) id

theorem exampleTwoLayerNet_depth : exampleTwoLayerNet.depth = 2 := rfl
theorem exampleTwoLayerNet_paramDim : exampleTwoLayerNet.paramDim = 7 := rfl

/-- `exampleTwoLayerNet` has continuous activations and continuous parameter dependence. -/
theorem exampleTwoLayerNet_isContinuousInParams :
    exampleTwoLayerNet.toArchitecture.IsContinuousInParams :=
  FeedforwardNet.isContinuousInParams exampleTwoLayerNet
    ⟨continuous_id, continuous_const.max continuous_id, trivial⟩

/-- Concrete realization check: `exampleTwoLayerNet` realizes a nonzero piecewise-linear map. -/
theorem exampleTwoLayerNet_realizes_relu :
    ∃ g ∈ exampleTwoLayerNet.toArchitecture.hypothesisSpace,
      g (fun _ ↦ 1) 0 = 1 ∧ g (fun _ ↦ -1) 0 = 0 := by
  let θ : Fin 7 → ℝ := ![(1 : ℝ), 0, 0, 0, 1, 0, 0]
  refine ⟨fun x ↦ exampleTwoLayerNet.eval x θ, ⟨θ, Set.mem_univ _, rfl⟩, ?_⟩
  simp only [exampleTwoLayerNet, FeedforwardNet.eval, affineOfParams_apply, Fin.sum_univ_one,
    Fin.sum_univ_two, id_eq]
  change (θ 4 * max 0 (θ 0 * 1 + θ 2) + θ 5 * max 0 (θ 1 * 1 + θ 3) + θ 6 = 1) ∧
    (θ 4 * max 0 (θ 0 * -1 + θ 2) + θ 5 * max 0 (θ 1 * -1 + θ 3) + θ 6 = 0)
  norm_num [θ]

end FeedforwardNetworks

section TropicalSupportArchitecture

/-- Canonical linear equivalence `(S → ℝ) ≃ₗ[ℝ] (Fin S.card → ℝ)` from the sorted enumeration
of a finite support `S : Finset ℕ`. -/
def supportParamEquiv (S : Finset ℕ) : (S → ℝ) ≃ₗ[ℝ] (Fin S.card → ℝ) :=
  LinearEquiv.funCongrLeft ℝ ℝ (S.orderIsoOfFin rfl).toEquiv

@[simp] theorem supportParamEquiv_apply (S : Finset ℕ) (w : S → ℝ) (i : Fin S.card) :
    supportParamEquiv S w i = w (S.orderIsoOfFin rfl i) := rfl
@[simp] theorem supportParamEquiv_symm_apply (S : Finset ℕ) (θ : Fin S.card → ℝ) (k : S) :
    (supportParamEquiv S).symm θ k = θ ((S.orderIsoOfFin rfl).symm k) := rfl

/-- Tropical support-restricted architecture `𝒜_trop` over parameter space `Θ_trop ≅ ℝ^{|S|}`,
realizing `∑_{k ∈ S} w_k t^k`. -/
def tropicalSupportArch (S : Finset ℕ) : NetworkArchitecture ℝ ℝ S.card where
  paramDomain := Set.univ
  realize t θ := ∑ i : Fin S.card, θ i * t ^ ((S.orderIsoOfFin rfl i : ℕ))

/-- Every tropical support-restricted architecture depends continuously on its parameters. -/
theorem isContinuousInParams_tropicalSupportArch (S : Finset ℕ) :
    (tropicalSupportArch S).IsContinuousInParams := by
  rw [NetworkArchitecture.isContinuousInParams_iff]
  intro t; dsimp only [tropicalSupportArch]
  exact Continuous.continuousOn
    (continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).mul continuous_const)

/-- Evaluation of `tropicalSupportArch S` written directly as a sum over `k : S`. -/
theorem tropicalSupportArch_realize_eq_sum (S : Finset ℕ) (t : ℝ) (θ : Fin S.card → ℝ) :
    (tropicalSupportArch S).realize t θ =
      ∑ k : S, (supportParamEquiv S).symm θ k * t ^ (k : ℕ) :=
  Fintype.sum_equiv (S.orderIsoOfFin rfl).toEquiv
    (fun i ↦ θ i * t ^ ((S.orderIsoOfFin rfl i : ℕ)))
    (fun k ↦ (supportParamEquiv S).symm θ k * t ^ (k : ℕ)) fun i ↦ by simp

/-- Linear span `ℋ_S = span{t^k}_{k ∈ S}` of monomials indexed by `S ⊆ ℕ` inside `ℝ → ℝ`. -/
def supportSpanSubmodule (S : Set ℕ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ ((fun (k : ℕ) (t : ℝ) ↦ t ^ k) '' S)

/-- Monotonicity of `supportSpanSubmodule` under inclusion of exponent sets. -/
theorem supportSpanSubmodule_mono {S₁ S₂ : Set ℕ} (h : S₁ ⊆ S₂) :
    supportSpanSubmodule S₁ ≤ supportSpanSubmodule S₂ :=
  Submodule.span_mono (Set.image_mono h)

/-- Finite-dimensionality of `supportSpanSubmodule` for any finite support `S : Finset ℕ`. -/
instance finite_supportSpanSubmodule (S : Finset ℕ) :
    Module.Finite ℝ (supportSpanSubmodule (S : Set ℕ)) :=
  Module.Finite.span_of_finite ℝ (S.finite_toSet.image _)

private lemma monomial_image_eq_range (S : Finset ℕ) :
    ((fun (k : ℕ) (t : ℝ) ↦ t ^ k) '' (S : Set ℕ)) =
      Set.range (fun k : S ↦ (fun t : ℝ ↦ t ^ (k : ℕ))) := by
  ext f; simp only [Set.mem_image, Finset.mem_coe, Set.mem_range, Subtype.exists]
  exact ⟨fun ⟨k, hk, hkf⟩ ↦ ⟨k, hk, hkf⟩, fun ⟨k, hk, hkf⟩ ↦ ⟨k, hk, hkf⟩⟩

/-- The hypothesis space generated by `tropicalSupportArch S` equals
`supportSpanSubmodule (S : Set ℕ)`. -/
theorem hypothesisSpace_tropicalSupportArch_eq (S : Finset ℕ) :
    (tropicalSupportArch S).hypothesisSpace = (supportSpanSubmodule (S : Set ℕ) : Set (ℝ → ℝ)) := by
  ext g
  simp only [NetworkArchitecture.mem_hypothesisSpace_iff, SetLike.mem_coe, supportSpanSubmodule,
    monomial_image_eq_range]
  constructor
  · rintro ⟨θ, -, rfl⟩
    have hfun : (fun t ↦ (tropicalSupportArch S).realize t θ) =
        ∑ k : S, (supportParamEquiv S).symm θ k • (fun t : ℝ ↦ t ^ (k : ℕ)) := by
      ext t
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
        tropicalSupportArch_realize_eq_sum S t θ
    rw [hfun]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · intro hg; rw [Submodule.mem_span_range_iff_exists_fun] at hg; obtain ⟨c, rfl⟩ := hg
    refine ⟨supportParamEquiv S c, Set.mem_univ _, funext fun t ↦ ?_⟩
    simpa only [LinearEquiv.symm_apply_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      (tropicalSupportArch_realize_eq_sum S t (supportParamEquiv S c)).symm

/-- Monomials `{t ↦ t^k | k ∈ S}` are linearly independent over `ℝ`. -/
theorem linearIndependent_monomial_on_real (S : Finset ℕ) :
    LinearIndependent ℝ (fun k : S ↦ (fun t : ℝ ↦ t ^ (k : ℕ))) := by
  rw [Fintype.linearIndependent_iff]; intro c hc k
  let g : S → Polynomial ℝ := fun j ↦ Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)
  let p : Polynomial ℝ := ∑ j : S, g j
  have heval : ∀ t : ℝ, p.eval t = 0 := fun t ↦ by
    have ht := congrFun hc t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ht
    rw [← ht]; dsimp only [p]; rw [Polynomial.eval_finsetSum Finset.univ g t]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [g]
  have hp0 : p = 0 := Polynomial.funext fun t ↦ by simpa using heval t
  have hcoeff := congrArg (fun q : Polynomial ℝ ↦ q.coeff (k : ℕ)) hp0
  simp only [p, g, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at hcoeff
  have hsum : (∑ j : S, if (k : ℕ) = (j : ℕ) then c j else 0) = c k := by
    rw [Finset.sum_eq_single (a := k) (s := Finset.univ)
      (f := fun j : S ↦ if (k : ℕ) = (j : ℕ) then c j else 0) (fun j _ hj ↦ ?_)
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    · simp
    · exact ite_eq_right_iff.mpr fun hkj ↦ absurd (Subtype.ext hkj.symm) hj
  rwa [hsum] at hcoeff

/-- Exact dimension theorem: `dim ℝ (span {t^k}_{k ∈ S}) = |S|`. -/
theorem finrank_supportSpanSubmodule (S : Finset ℕ) :
    Module.finrank ℝ (supportSpanSubmodule (S : Set ℕ)) = S.card := by
  rw [supportSpanSubmodule, monomial_image_eq_range,
    finrank_span_eq_card (linearIndependent_monomial_on_real S), Fintype.card_coe]

/-- Monotonicity of tropical support-restricted hypothesis spaces under `S₁ ⊆ S₂`. -/
theorem hypothesisSpace_tropicalSupportArch_mono {S₁ S₂ : Finset ℕ} (h : S₁ ⊆ S₂) :
    (tropicalSupportArch S₁).hypothesisSpace ⊆ (tropicalSupportArch S₂).hypothesisSpace := by
  rw [hypothesisSpace_tropicalSupportArch_eq, hypothesisSpace_tropicalSupportArch_eq]
  exact supportSpanSubmodule_mono (Finset.coe_subset.mpr h)

/-- Strict support inclusion `S₁ ⊂ S₂` induces strict inclusion of hypothesis spaces
`ℋ_{S₁} ⊂ ℋ_{S₂}`. -/
theorem hypothesisSpace_tropicalSupportArch_ssubset {S₁ S₂ : Finset ℕ} (h : S₁ ⊂ S₂) :
    (tropicalSupportArch S₁).hypothesisSpace ⊂ (tropicalSupportArch S₂).hypothesisSpace := by
  refine ⟨hypothesisSpace_tropicalSupportArch_mono h.subset, fun hsub ↦ ?_⟩
  have heq : supportSpanSubmodule (S₁ : Set ℕ) = supportSpanSubmodule (S₂ : Set ℕ) := by
    refine le_antisymm (supportSpanSubmodule_mono (Finset.coe_subset.mpr h.subset)) fun f hf ↦ ?_
    have hf' : f ∈ (tropicalSupportArch S₂).hypothesisSpace := by
      rwa [hypothesisSpace_tropicalSupportArch_eq]
    have hf'' := hsub hf'; rwa [hypothesisSpace_tropicalSupportArch_eq, SetLike.mem_coe] at hf''
  have hcard := congrArg (fun M : Submodule ℝ (ℝ → ℝ) ↦ Module.finrank ℝ M) heq
  rw [finrank_supportSpanSubmodule, finrank_supportSpanSubmodule] at hcard
  exact (Finset.card_lt_card h).ne hcard

/-- If an ambient architecture `A` realizes every monomial `t ↦ t^k` for `k ∈ S` inside a
subspace `W ⊆ A.hypothesisSpace`, then `ℋ_S ⊆ ℋ_𝒜`. -/
theorem hypothesisSpace_tropicalSupportArch_subset_of_submodule {D : ℕ}
    (A : NetworkArchitecture ℝ ℝ D) (S : Finset ℕ) (W : Submodule ℝ (ℝ → ℝ))
    (hW : (W : Set (ℝ → ℝ)) ⊆ A.hypothesisSpace)
    (hmono : ∀ k ∈ S, (fun t : ℝ ↦ t ^ k) ∈ W) :
    (tropicalSupportArch S).hypothesisSpace ⊆ A.hypothesisSpace := by
  rw [hypothesisSpace_tropicalSupportArch_eq]
  exact Set.Subset.trans (Submodule.span_le.mpr fun f ⟨k, hk, hkf⟩ ↦ hkf ▸ hmono k hk) hW

/-- Ambient inclusion `ℋ_S ⊆ ℋ_𝒜` assuming `A.hypothesisSpace` contains `0` and all
monomials `t ↦ t^k` (`k ∈ S`) and is closed under `+` and `•`. -/
theorem hypothesisSpace_tropicalSupportArch_subset_of_linear {D : ℕ}
    (A : NetworkArchitecture ℝ ℝ D) (S : Finset ℕ)
    (hzero : (0 : ℝ → ℝ) ∈ A.hypothesisSpace)
    (hadd : ∀ f g, f ∈ A.hypothesisSpace → g ∈ A.hypothesisSpace → f + g ∈ A.hypothesisSpace)
    (hsmul : ∀ (c : ℝ) f, f ∈ A.hypothesisSpace → c • f ∈ A.hypothesisSpace)
    (hmono : ∀ k ∈ S, (fun t : ℝ ↦ t ^ k) ∈ A.hypothesisSpace) :
    (tropicalSupportArch S).hypothesisSpace ⊆ A.hypothesisSpace :=
  hypothesisSpace_tropicalSupportArch_subset_of_submodule A S
    { carrier := A.hypothesisSpace, zero_mem' := hzero, add_mem' := hadd _ _, smul_mem' := hsmul }
    Set.Subset.rfl hmono

/-- Truncated sparse Blasius support `{2, 5, 8, ..., 2 + 3 (M - 1)}`. -/
def blasiusFullSupport (M : ℕ) : Finset ℕ := (Finset.range M).image (fun m ↦ 2 + 3 * m)

/-- Higher-order sparse Blasius support `S_trop = {5, 8, 11, ..., 5 + 3 (M - 1)}`. -/
def blasiusHigherSupport (M : ℕ) : Finset ℕ := (Finset.range M).image (fun m ↦ 5 + 3 * m)

/-- Truncated dense Falkner–Skan support `{2, 3, 4, ..., 2 + (N - 1)}`. -/
def falknerSkanDenseSupport (N : ℕ) : Finset ℕ := (Finset.range N).image (fun n ↦ 2 + n)

/-- Higher-order dense Falkner–Skan support `S_trop = {3, 4, 5, ..., 3 + (N - 1)}`. -/
def falknerSkanHigherSupport (N : ℕ) : Finset ℕ := (Finset.range N).image (fun n ↦ 3 + n)

theorem card_blasiusFullSupport (M : ℕ) : (blasiusFullSupport M).card = M := by
  rw [blasiusFullSupport, Finset.card_image_of_injective _ fun a b hab ↦ by omega,
    Finset.card_range]
theorem card_falknerSkanDenseSupport (N : ℕ) : (falknerSkanDenseSupport N).card = N := by
  rw [falknerSkanDenseSupport, Finset.card_image_of_injective _ fun a b hab ↦ by omega,
    Finset.card_range]

/-- For `M ≥ 2`, the sparse Blasius support `{2, 5, ..., 3M - 1}` is a strict proper subset of
the dense Falkner–Skan support `{2, 3, ..., 3M - 1}` of the same maximal degree. -/
theorem blasiusFullSupport_ssubset_falknerSkanDenseSupport {M : ℕ} (hM : 2 ≤ M) :
    blasiusFullSupport M ⊂ falknerSkanDenseSupport (3 * M - 2) := by
  refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨3, ?_, ?_⟩
  · intro k hk; rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
    rw [Finset.mem_range] at hm
    exact Finset.mem_image.mpr ⟨3 * m, Finset.mem_range.mpr (by omega), by omega⟩
  · exact Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), by norm_num⟩
  · intro hk; rcases Finset.mem_image.mp hk with ⟨m, _, hm⟩; omega

/-- The sparse Blasius hypothesis space is a strict proper subspace of the dense Falkner–Skan
hypothesis space of the same maximal degree whenever `M ≥ 2`. -/
theorem blasius_hypothesisSpace_ssubset_falknerSkan {M : ℕ} (hM : 2 ≤ M) :
    (tropicalSupportArch (blasiusFullSupport M)).hypothesisSpace ⊂
      (tropicalSupportArch (falknerSkanDenseSupport (3 * M - 2))).hypothesisSpace :=
  hypothesisSpace_tropicalSupportArch_ssubset
    (blasiusFullSupport_ssubset_falknerSkanDenseSupport hM)

/-- Dimension reduction from the dense Falkner–Skan support to the sparse Blasius support. -/
theorem blasius_finrank_lt_falknerSkan {M : ℕ} (hM : 2 ≤ M) :
    Module.finrank ℝ (supportSpanSubmodule (blasiusFullSupport M : Set ℕ)) <
      Module.finrank ℝ (supportSpanSubmodule (falknerSkanDenseSupport (3 * M - 2) : Set ℕ)) := by
  rw [finrank_supportSpanSubmodule, finrank_supportSpanSubmodule,
    card_blasiusFullSupport, card_falknerSkanDenseSupport]; omega

end TropicalSupportArchitecture

section TropicalPINNAnsatz

/-- Tropical-PINN output ansatz `y_{Trop-PINN}(η) = (α / 2) η^2 + ∑_{k ∈ S_trop} w_k η^k`. -/
noncomputable def tropPINNAnsatz (α : ℝ) (S_trop : Finset ℕ) (w : ℕ → ℝ) (η : ℝ) : ℝ :=
  (α / 2) * η ^ 2 + ∑ k ∈ S_trop, w k * η ^ k

/-- Polynomial representation of the Tropical-PINN output ansatz. -/
noncomputable def tropPINNPoly (α : ℝ) (S_trop : Finset ℕ) (w : ℕ → ℝ) : Polynomial ℝ :=
  Polynomial.C (α / 2) * Polynomial.X ^ 2 + ∑ k ∈ S_trop, Polynomial.C (w k) * Polynomial.X ^ k

@[simp, grind =]
theorem eval_tropPINNPoly (α : ℝ) (S_trop : Finset ℕ) (w : ℕ → ℝ) (η : ℝ) :
    (tropPINNPoly α S_trop w).eval η = tropPINNAnsatz α S_trop w η := by
  simp [tropPINNPoly, tropPINNAnsatz, Polynomial.eval_finsetSum]

/-- Functional identity `tropPINNAnsatz α S_trop w = (tropPINNPoly α S_trop w).eval`. -/
theorem tropPINNAnsatz_eq_poly_eval (α : ℝ) (S_trop : Finset ℕ) (w : ℕ → ℝ) :
    tropPINNAnsatz α S_trop w = (tropPINNPoly α S_trop w).eval :=
  funext fun η ↦ (eval_tropPINNPoly α S_trop w η).symm

/-- The Tropical-PINN output ansatz is `C^∞` smooth on `ℝ`. -/
theorem contDiff_tropPINNAnsatz (α : ℝ) (S_trop : Finset ℕ) (w : ℕ → ℝ) :
    ContDiff ℝ ⊤ (tropPINNAnsatz α S_trop w) := by
  rw [tropPINNAnsatz_eq_poly_eval]
  simpa using Polynomial.contDiff_aeval (R := ℝ) (𝕜 := ℝ) (tropPINNPoly α S_trop w) ⊤

/-- Tropical-PINN architecture for fixed wall shear `α` and trainable weights `w_k`. -/
noncomputable def tropPINNArch (α : ℝ) (S_trop : Finset ℕ) :
    NetworkArchitecture ℝ ℝ S_trop.card where
  paramDomain := Set.univ
  realize η θ :=
    (α / 2) * η ^ 2 + ∑ i : Fin S_trop.card, θ i * η ^ ((S_trop.orderIsoOfFin rfl i : ℕ))

/-- `tropPINNArch` depends continuously on its trainable support weights. -/
theorem isContinuousInParams_tropPINNArch (α : ℝ) (S_trop : Finset ℕ) :
    (tropPINNArch α S_trop).IsContinuousInParams := by
  rw [NetworkArchitecture.isContinuousInParams_iff]
  intro η; dsimp only [tropPINNArch]
  exact Continuous.continuousOn
    (continuous_const.add (continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_apply i).mul continuous_const))

/-- For any `w : ℕ → ℝ`, `tropPINNAnsatz α S_trop w ∈ (tropPINNArch α S_trop).hypothesisSpace`. -/
theorem tropPINNAnsatz_mem_tropPINNArch_hypothesisSpace (α : ℝ) (S_trop : Finset ℕ)
    (w : ℕ → ℝ) :
    tropPINNAnsatz α S_trop w ∈ (tropPINNArch α S_trop).hypothesisSpace := by
  rw [NetworkArchitecture.mem_hypothesisSpace_iff]
  refine ⟨supportParamEquiv S_trop (fun k ↦ w (k : ℕ)), Set.mem_univ _, funext fun η ↦ ?_⟩
  simp only [tropPINNAnsatz, tropPINNArch, supportParamEquiv_apply]; congr 1; symm
  rw [← Finset.sum_attach (s := S_trop) (f := fun k ↦ w k * η ^ k)]
  exact Fintype.sum_equiv (S_trop.orderIsoOfFin rfl).toEquiv
    (fun i ↦ w (S_trop.orderIsoOfFin rfl i : ℕ) * η ^ ((S_trop.orderIsoOfFin rfl i : ℕ)))
    (fun k ↦ w (k : ℕ) * η ^ (k : ℕ)) fun _ ↦ rfl

/-- Characterization of `(tropPINNArch α S_trop).hypothesisSpace`. -/
theorem hypothesisSpace_tropPINNArch_eq (α : ℝ) (S_trop : Finset ℕ) :
    (tropPINNArch α S_trop).hypothesisSpace =
      {y | ∃ w : ℕ → ℝ, y = tropPINNAnsatz α S_trop w} := by
  ext y
  constructor
  · intro hy; rw [NetworkArchitecture.mem_hypothesisSpace_iff] at hy; obtain ⟨θ, -, rfl⟩ := hy
    let w : ℕ → ℝ := fun k ↦
      if hk : k ∈ S_trop then (supportParamEquiv S_trop).symm θ ⟨k, hk⟩ else 0
    refine ⟨w, funext fun η ↦ ?_⟩; simp only [tropPINNArch, tropPINNAnsatz]; congr 1
    rw [← Finset.sum_attach (s := S_trop) (f := fun k ↦ w k * η ^ k)]
    refine Fintype.sum_equiv (S_trop.orderIsoOfFin rfl).toEquiv
      (fun i ↦ θ i * η ^ ((S_trop.orderIsoOfFin rfl i : ℕ)))
      (fun k ↦ w (k : ℕ) * η ^ (k : ℕ)) fun i ↦ ?_
    dsimp only [w]; split_ifs with hi
    · simp only [supportParamEquiv_symm_apply, Subtype.coe_eta, RelIso.coe_fn_toEquiv,
        OrderIso.symm_apply_apply]
    · exact absurd (S_trop.orderIsoOfFin rfl i).2 hi
  · rintro ⟨w, rfl⟩; exact tropPINNAnsatz_mem_tropPINNArch_hypothesisSpace α S_trop w

/-- Every Tropical-PINN ansatz function lies in the tropical support space on `insert 2 S_trop`. -/
theorem tropPINNAnsatz_mem_tropicalSupportArch (α : ℝ) (S_trop : Finset ℕ) (w : ℕ → ℝ) :
    tropPINNAnsatz α S_trop w ∈ (tropicalSupportArch (insert 2 S_trop)).hypothesisSpace := by
  rw [hypothesisSpace_tropicalSupportArch_eq, SetLike.mem_coe, supportSpanSubmodule]
  let S2 : Set ℕ := ((insert 2 S_trop : Finset ℕ) : Set ℕ)
  have h2 : (fun η : ℝ ↦ (α / 2) * η ^ 2) ∈
      Submodule.span ℝ ((fun (k : ℕ) (t : ℝ) ↦ t ^ k) '' S2) :=
    Submodule.smul_mem _ (α / 2)
      (Submodule.subset_span ⟨2, Finset.mem_coe.mpr (Finset.mem_insert_self 2 S_trop), rfl⟩)
  have hS : (fun η : ℝ ↦ ∑ k ∈ S_trop, w k * η ^ k) ∈
      Submodule.span ℝ ((fun (k : ℕ) (t : ℝ) ↦ t ^ k) '' S2) := by
    have hfun : (fun η : ℝ ↦ ∑ k ∈ S_trop, w k * η ^ k) =
        ∑ k ∈ S_trop, w k • (fun η : ℝ ↦ η ^ k) := by ext η; simp [Finset.sum_apply]
    rw [hfun]; refine Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ (w k) ?_
    exact Submodule.subset_span ⟨k, Finset.mem_coe.mpr (Finset.mem_insert_of_mem hk), rfl⟩
  exact Submodule.add_mem _ h2 hS

/-- Iterated derivative of a real polynomial equals evaluating the iterated formal derivative. -/
theorem iteratedDeriv_poly_eval (p : Polynomial ℝ) (m : ℕ) (η : ℝ) :
    iteratedDeriv m (fun x ↦ p.eval x) η = (Polynomial.derivative^[m] p).eval η := by
  induction m generalizing p with
  | zero => simp
  | succ m ih =>
      rw [iteratedDeriv_succ', Function.iterate_succ_apply]
      have hderiv : deriv (fun x ↦ p.eval x) = fun x ↦ p.derivative.eval x :=
        funext fun x ↦ p.deriv
      rw [hderiv, ih p.derivative]

/-- The `m`-th derivative of a real polynomial at `0` equals `m! * p.coeff m`. -/
theorem iteratedDeriv_poly_eval_zero (p : Polynomial ℝ) (m : ℕ) :
    iteratedDeriv m (fun x ↦ p.eval x) 0 = (m.factorial : ℝ) * p.coeff m := by
  rw [iteratedDeriv_poly_eval, ← Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul]

private lemma coeff_tropPINNPoly_aux (α : ℝ) (S_trop : Finset ℕ) (w : ℕ → ℝ) (m : ℕ) :
    (tropPINNPoly α S_trop w).coeff m =
      (if m = 2 then α / 2 else 0) + (if m ∈ S_trop then w m else 0) := by
  simp only [tropPINNPoly, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
    Polynomial.finsetSum_coeff, Finset.sum_ite_eq]
private lemma coeff_tropPINNPoly_zero (α : ℝ) {S_trop : Finset ℕ} (hS : ∀ k ∈ S_trop, 1 ≤ k)
    (w : ℕ → ℝ) : (tropPINNPoly α S_trop w).coeff 0 = 0 := by
  rw [coeff_tropPINNPoly_aux]
  have h0 : 0 ∉ S_trop := fun h ↦ by linarith [hS 0 h]
  simp [h0]
private lemma coeff_tropPINNPoly_one (α : ℝ) {S_trop : Finset ℕ} (hS : ∀ k ∈ S_trop, 2 ≤ k)
    (w : ℕ → ℝ) : (tropPINNPoly α S_trop w).coeff 1 = 0 := by
  rw [coeff_tropPINNPoly_aux]
  have h1 : 1 ∉ S_trop := fun h ↦ by linarith [hS 1 h]
  simp [h1]
private lemma coeff_tropPINNPoly_two (α : ℝ) {S_trop : Finset ℕ} (hS : ∀ k ∈ S_trop, 3 ≤ k)
    (w : ℕ → ℝ) : (tropPINNPoly α S_trop w).coeff 2 = α / 2 := by
  rw [coeff_tropPINNPoly_aux]
  have h2 : 2 ∉ S_trop := fun h ↦ by linarith [hS 2 h]
  simp [h2]
private lemma coeff_tropPINNPoly_of_three_le (α : ℝ) (S_trop : Finset ℕ) (w : ℕ → ℝ)
    {m : ℕ} (hm : 3 ≤ m) :
    (tropPINNPoly α S_trop w).coeff m = if m ∈ S_trop then w m else 0 := by
  rw [coeff_tropPINNPoly_aux]
  have hm2 : m ≠ 2 := by omega
  simp [hm2]

/-- Exact wall boundary condition `y(0) = 0` when all support exponents are at least `1`. -/
theorem tropPINNAnsatz_zero (α : ℝ) {S_trop : Finset ℕ} (hS : ∀ k ∈ S_trop, 1 ≤ k) (w : ℕ → ℝ) :
    tropPINNAnsatz α S_trop w 0 = 0 := by
  rw [← eval_tropPINNPoly, ← Polynomial.coeff_zero_eq_eval_zero, coeff_tropPINNPoly_zero α hS w]

/-- Exact wall boundary condition `y'(0) = 0` when all support exponents are at least `2`. -/
theorem deriv_tropPINNAnsatz_zero (α : ℝ) {S_trop : Finset ℕ} (hS : ∀ k ∈ S_trop, 2 ≤ k)
    (w : ℕ → ℝ) : deriv (tropPINNAnsatz α S_trop w) 0 = 0 := by
  rw [tropPINNAnsatz_eq_poly_eval, ← iteratedDeriv_one, iteratedDeriv_poly_eval_zero,
    coeff_tropPINNPoly_one α hS w, mul_zero]

/-- Exact wall shear boundary condition `y''(0) = α` when all support exponents are at least `3`. -/
theorem iteratedDeriv_two_tropPINNAnsatz_zero (α : ℝ) {S_trop : Finset ℕ}
    (hS : ∀ k ∈ S_trop, 3 ≤ k) (w : ℕ → ℝ) :
    iteratedDeriv 2 (tropPINNAnsatz α S_trop w) 0 = α := by
  rw [tropPINNAnsatz_eq_poly_eval, iteratedDeriv_poly_eval_zero, coeff_tropPINNPoly_two α hS w]
  norm_num; ring

/-- Higher derivatives of `tropPINNAnsatz` at `0` recover `m! * w_m` on `S_trop` and vanish off
`S_trop` for all `m ≥ 3`. -/
theorem iteratedDeriv_tropPINNAnsatz_zero (α : ℝ) (S_trop : Finset ℕ) (w : ℕ → ℝ)
    {m : ℕ} (hm : 3 ≤ m) :
    iteratedDeriv m (tropPINNAnsatz α S_trop w) 0 =
      if m ∈ S_trop then (m.factorial : ℝ) * w m else 0 := by
  rw [tropPINNAnsatz_eq_poly_eval, iteratedDeriv_poly_eval_zero,
    coeff_tropPINNPoly_of_three_le α S_trop w hm]
  split_ifs <;> simp

/-- Sparse Blasius supports forbid intermediate cubic terms: `y'''(0) = 0`. -/
theorem iteratedDeriv_three_tropPINNAnsatz_blasius (α : ℝ) {S_trop : Finset ℕ}
    (hS : ∀ k ∈ S_trop, k % 3 = 2 ∧ 5 ≤ k) (w : ℕ → ℝ) :
    iteratedDeriv 3 (tropPINNAnsatz α S_trop w) 0 = 0 := by
  rw [iteratedDeriv_tropPINNAnsatz_zero α S_trop w (by norm_num)]
  have h3 : 3 ∉ S_trop := fun h ↦ by have := (hS 3 h).2; omega
  simp [h3]

/-- Sparse Blasius supports forbid intermediate quartic terms: `y⁽⁴⁾(0) = 0`. -/
theorem iteratedDeriv_four_tropPINNAnsatz_blasius (α : ℝ) {S_trop : Finset ℕ}
    (hS : ∀ k ∈ S_trop, k % 3 = 2 ∧ 5 ≤ k) (w : ℕ → ℝ) :
    iteratedDeriv 4 (tropPINNAnsatz α S_trop w) 0 = 0 := by
  rw [iteratedDeriv_tropPINNAnsatz_zero α S_trop w (by norm_num)]
  have h4 : 4 ∉ S_trop := fun h ↦ by have := (hS 4 h).2; omega
  simp [h4]

end TropicalPINNAnsatz

section FalknerSkanLossAndRecovery

/-- Pointwise Falkner–Skan PDE residual `y''' + y y'' + β (1 - (y')^2)`. -/
noncomputable def falknerSkanResidual (β : ℝ) (y : ℝ → ℝ) (η : ℝ) : ℝ :=
  iteratedDeriv 3 y η + y η * iteratedDeriv 2 y η + β * (1 - (deriv y η) ^ 2)

/-- Pointwise classical Schlichting Blasius residual `y''' + (1 / 2) y y''`. -/
noncomputable def classicalBlasiusResidual (y : ℝ → ℝ) (η : ℝ) : ℝ :=
  iteratedDeriv 3 y η + (1 / 2) * y η * iteratedDeriv 2 y η

/-- Polynomial differential operator corresponding to `falknerSkanResidual`. -/
noncomputable def falknerSkanPolyOp (β : ℝ) (p : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.derivative^[3] p + p * Polynomial.derivative^[2] p +
    Polynomial.C β * (1 - (Polynomial.derivative p) ^ 2)

/-- Polynomial differential operator corresponding to `classicalBlasiusResidual`. -/
noncomputable def classicalBlasiusPolyOp (p : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.derivative^[3] p + Polynomial.C (1 / 2) * p * Polynomial.derivative^[2] p

/-- Evaluating `falknerSkanResidual β` on a polynomial equals evaluating `falknerSkanPolyOp β`. -/
theorem falknerSkanResidual_poly_eval (β : ℝ) (p : Polynomial ℝ) (η : ℝ) :
    falknerSkanResidual β (fun x ↦ p.eval x) η = (falknerSkanPolyOp β p).eval η := by
  simp only [falknerSkanResidual, falknerSkanPolyOp, iteratedDeriv_poly_eval,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_pow, p.deriv]

/-- Evaluating `classicalBlasiusResidual` on a polynomial equals evaluating
`classicalBlasiusPolyOp`. -/
theorem classicalBlasiusResidual_poly_eval (p : Polynomial ℝ) (η : ℝ) :
    classicalBlasiusResidual (fun x ↦ p.eval x) η = (classicalBlasiusPolyOp p).eval η := by
  simp only [classicalBlasiusResidual, classicalBlasiusPolyOp, iteratedDeriv_poly_eval,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]

/-- The `L²([0, η_max])` physics loss `∫ η in [0, η_max], (falknerSkanResidual β y η)^2`.
For `η_max ≤ 0`, `Set.Icc 0 η_max` has Lebesgue measure zero so the integral is zero. -/
noncomputable def falknerSkanLoss (β η_max : ℝ) (y : ℝ → ℝ) : ℝ :=
  ∫ η in Set.Icc 0 η_max, (falknerSkanResidual β y η) ^ 2

/-- Continuity of `falknerSkanResidual β y` for any `C³` function `y`. -/
theorem continuous_falknerSkanResidual_of_contDiff {β : ℝ} {y : ℝ → ℝ} (hy : ContDiff ℝ 3 y) :
    Continuous (falknerSkanResidual β y) := by
  have h1 : Continuous (deriv y) := by
    simpa only [iteratedDeriv_one] using hy.continuous_iteratedDeriv 1 (by norm_num)
  exact ((hy.continuous_iteratedDeriv 3 (by norm_num)).add
    (hy.continuous.mul (hy.continuous_iteratedDeriv 2 (by norm_num)))).add
    (continuous_const.mul (continuous_const.sub (h1.pow 2)))

/-- Integrability of `(falknerSkanResidual β y ·)^2` on `[0, η_max]` for any `C³` function `y`. -/
theorem integrableOn_falknerSkanResidual_sq_of_contDiff {β η_max : ℝ} {y : ℝ → ℝ}
    (hy : ContDiff ℝ 3 y) :
    MeasureTheory.IntegrableOn (fun η ↦ (falknerSkanResidual β y η) ^ 2) (Set.Icc 0 η_max) :=
  ((continuous_falknerSkanResidual_of_contDiff hy).pow 2).continuousOn.integrableOn_Icc

/-- Integrability of the squared Falkner–Skan residual on `[0, η_max]` for any Tropical-PINN
ansatz. -/
theorem integrableOn_falknerSkanResidual_sq_tropPINNAnsatz (β α η_max : ℝ)
    (S_trop : Finset ℕ) (w : ℕ → ℝ) :
    MeasureTheory.IntegrableOn
      (fun η ↦ (falknerSkanResidual β (tropPINNAnsatz α S_trop w) η) ^ 2) (Set.Icc 0 η_max) :=
  integrableOn_falknerSkanResidual_sq_of_contDiff
    ((contDiff_tropPINNAnsatz α S_trop w).of_le le_top)

/-- Nonnegativity of `falknerSkanLoss`. -/
theorem falknerSkanLoss_nonneg (β η_max : ℝ) (y : ℝ → ℝ) :
    0 ≤ falknerSkanLoss β η_max y :=
  MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _

/-- Zero-loss characterization on nontrivial domains `0 < η_max`: a `C³` function has zero
`L²([0, η_max])` physics loss if and only if its residual vanishes everywhere on `[0, η_max]`. -/
theorem falknerSkanLoss_eq_zero_iff {β η_max : ℝ} {y : ℝ → ℝ} (hη : 0 < η_max)
    (hy : ContDiff ℝ 3 y) :
    falknerSkanLoss β η_max y = 0 ↔
      ∀ η ∈ Set.Icc 0 η_max, falknerSkanResidual β y η = 0 := by
  constructor
  · intro hloss η hηmem; by_contra hne
    have hcont : ContinuousOn (fun t ↦ (falknerSkanResidual β y t) ^ 2) (Set.Icc 0 η_max) :=
      ((continuous_falknerSkanResidual_of_contDiff hy).pow 2).continuousOn
    have hpos : 0 < ∫ t in (0 : ℝ)..η_max, (falknerSkanResidual β y t) ^ 2 :=
      intervalIntegral.integral_pos hη hcont (fun t _ ↦ sq_nonneg _)
        ⟨η, hηmem, sq_pos_iff.mpr hne⟩
    have hEq : falknerSkanLoss β η_max y =
        ∫ t in (0 : ℝ)..η_max, (falknerSkanResidual β y t) ^ 2 := by
      rw [falknerSkanLoss, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hη.le]
    linarith
  · intro hzero; rw [falknerSkanLoss]
    exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun η hηmem ↦ by
      rw [hzero η hηmem, zero_pow two_ne_zero]

/-- Pointwise Falkner–Skan residual at `η = 0` for any support `S_trop ⊆ {3, 4, ...}`. -/
theorem falknerSkanResidual_tropPINNAnsatz_zero_general (β α : ℝ) {S_trop : Finset ℕ}
    (hS : ∀ k ∈ S_trop, 3 ≤ k) (w : ℕ → ℝ) :
    falknerSkanResidual β (tropPINNAnsatz α S_trop w) 0 =
      6 * (if 3 ∈ S_trop then w 3 else 0) + β := by
  have hS1 : ∀ k ∈ S_trop, 1 ≤ k := fun k hk ↦ le_trans (by norm_num) (hS k hk)
  have hS2 : ∀ k ∈ S_trop, 2 ≤ k := fun k hk ↦ le_trans (by norm_num) (hS k hk)
  rw [falknerSkanResidual, tropPINNAnsatz_zero α hS1 w, deriv_tropPINNAnsatz_zero α hS2 w,
    iteratedDeriv_two_tropPINNAnsatz_zero α hS w,
    iteratedDeriv_tropPINNAnsatz_zero α S_trop w (le_refl 3)]
  split_ifs <;> norm_num

/-- When `3 ∈ S_trop` and `∀ k ∈ S_trop, 3 ≤ k`, the wall residual is `6 w_3 + β`. -/
theorem falknerSkanResidual_tropPINNAnsatz_zero (β α : ℝ) {S_trop : Finset ℕ}
    (h3 : 3 ∈ S_trop) (hS : ∀ k ∈ S_trop, 3 ≤ k) (w : ℕ → ℝ) :
    falknerSkanResidual β (tropPINNAnsatz α S_trop w) 0 = 6 * w 3 + β := by
  simp [falknerSkanResidual_tropPINNAnsatz_zero_general β α hS w, h3]

/-- Exact Falkner–Skan cubic coefficient recovery:
`falknerSkanResidual β ... 0 = 0 ↔ w_3 = -β / 6`. -/
theorem falknerSkanResidual_tropPINNAnsatz_zero_eq_zero_iff (β α : ℝ) {S_trop : Finset ℕ}
    (h3 : 3 ∈ S_trop) (hS : ∀ k ∈ S_trop, 3 ≤ k) (w : ℕ → ℝ) :
    falknerSkanResidual β (tropPINNAnsatz α S_trop w) 0 = 0 ↔ w 3 = -β / 6 := by
  rw [falknerSkanResidual_tropPINNAnsatz_zero β α h3 hS w]
  constructor <;> intro h <;> linarith

/-- Hiemenz stagnation flow (`β = 1`) recovers `w_3 = -1 / 6`. -/
theorem hiemenz_stagnation_coeff_iff (α : ℝ) {S_trop : Finset ℕ}
    (h3 : 3 ∈ S_trop) (hS : ∀ k ∈ S_trop, 3 ≤ k) (w : ℕ → ℝ) :
    falknerSkanResidual 1 (tropPINNAnsatz α S_trop w) 0 = 0 ↔ w 3 = -1 / 6 :=
  falknerSkanResidual_tropPINNAnsatz_zero_eq_zero_iff 1 α h3 hS w

/-- Zero `L²([0, η_max])` Falkner–Skan physics loss forces `w_3 = -β / 6`. -/
theorem falknerSkanLoss_zero_implies_w3 (β α η_max : ℝ) (hη : 0 < η_max)
    {S_trop : Finset ℕ} (h3 : 3 ∈ S_trop) (hS : ∀ k ∈ S_trop, 3 ≤ k) (w : ℕ → ℝ)
    (hloss : falknerSkanLoss β η_max (tropPINNAnsatz α S_trop w) = 0) :
    w 3 = -β / 6 := by
  have hzero := (falknerSkanLoss_eq_zero_iff hη
    ((contDiff_tropPINNAnsatz α S_trop w).of_le (by norm_num))).mp hloss 0 ⟨le_refl 0, hη.le⟩
  exact (falknerSkanResidual_tropPINNAnsatz_zero_eq_zero_iff β α h3 hS w).mp hzero

/-- Topological phase-shift obstruction: whenever `β ≠ 0` and `η_max > 0`, any sparse ansatz
missing `t^3` (`3 ∉ S_trop` with `∀ k ∈ S_trop, 3 ≤ k`) has strictly positive loss. -/
theorem falknerSkanLoss_pos_of_missing_cubic {β η_max : ℝ} (hβ : β ≠ 0) (hη : 0 < η_max)
    (α : ℝ) {S_trop : Finset ℕ} (h3 : 3 ∉ S_trop) (hS : ∀ k ∈ S_trop, 3 ≤ k) (w : ℕ → ℝ) :
    0 < falknerSkanLoss β η_max (tropPINNAnsatz α S_trop w) := by
  refine lt_of_le_of_ne (falknerSkanLoss_nonneg β η_max _) fun hloss ↦ ?_
  have hzero := (falknerSkanLoss_eq_zero_iff hη
    ((contDiff_tropPINNAnsatz α S_trop w).of_le (by norm_num))).mp hloss.symm 0 ⟨le_refl 0, hη.le⟩
  rw [falknerSkanResidual_tropPINNAnsatz_zero_general β α hS w,
    ite_eq_right (fun h ↦ absurd h h3), mul_zero, zero_add] at hzero
  exact hβ hzero

private lemma coeff_falknerSkanPolyOp_zero_of_five_le (α : ℝ) {S_trop : Finset ℕ}
    (hS : ∀ k ∈ S_trop, 5 ≤ k) (w : ℕ → ℝ) :
    (falknerSkanPolyOp 0 (tropPINNPoly α S_trop w)).coeff 0 = 0 := by
  let p := tropPINNPoly α S_trop w
  have hp0 : p.coeff 0 = 0 := coeff_tropPINNPoly_zero α (fun k hk ↦ by linarith [hS k hk]) w
  have hp3 : p.coeff 3 = 0 := by
    rw [coeff_tropPINNPoly_of_three_le α S_trop w (le_refl 3)]
    have h3 : 3 ∉ S_trop := fun h ↦ by linarith [hS 3 h]
    simp [h3]
  simp only [falknerSkanPolyOp, Polynomial.C_0, zero_mul, add_zero, Polynomial.coeff_add,
    Polynomial.coeff_iterate_derivative, zero_add]
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [p, hp0, hp3]

private lemma coeff_falknerSkanPolyOp_zero_one_of_five_le (α : ℝ) {S_trop : Finset ℕ}
    (hS : ∀ k ∈ S_trop, 5 ≤ k) (w : ℕ → ℝ) :
    (falknerSkanPolyOp 0 (tropPINNPoly α S_trop w)).coeff 1 = 0 := by
  let p := tropPINNPoly α S_trop w
  have hp0 : p.coeff 0 = 0 := coeff_tropPINNPoly_zero α (fun k hk ↦ by linarith [hS k hk]) w
  have hp1 : p.coeff 1 = 0 := coeff_tropPINNPoly_one α (fun k hk ↦ by linarith [hS k hk]) w
  have hp4 : p.coeff 4 = 0 := by
    rw [coeff_tropPINNPoly_of_three_le α S_trop w (by norm_num)]
    have h4 : 4 ∉ S_trop := fun h ↦ by linarith [hS 4 h]
    simp [h4]
  simp only [falknerSkanPolyOp, Polynomial.C_0, zero_mul, add_zero, Polynomial.coeff_add,
    Polynomial.coeff_iterate_derivative]
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ, p, hp0, hp1, hp4]

private lemma coeff_falknerSkanPolyOp_zero_two_of_five_le (α : ℝ) {S_trop : Finset ℕ}
    (hS : ∀ k ∈ S_trop, 5 ≤ k) (w : ℕ → ℝ) :
    (falknerSkanPolyOp 0 (tropPINNPoly α S_trop w)).coeff 2 =
      60 * (if 5 ∈ S_trop then w 5 else 0) + α ^ 2 / 2 := by
  let p := tropPINNPoly α S_trop w
  have hp0 : p.coeff 0 = 0 := coeff_tropPINNPoly_zero α (fun k hk ↦ by linarith [hS k hk]) w
  have hp1 : p.coeff 1 = 0 := coeff_tropPINNPoly_one α (fun k hk ↦ by linarith [hS k hk]) w
  have hp2 : p.coeff 2 = α / 2 := coeff_tropPINNPoly_two α (fun k hk ↦ by linarith [hS k hk]) w
  have hp5 : p.coeff 5 = if 5 ∈ S_trop then w 5 else 0 :=
    coeff_tropPINNPoly_of_three_le α S_trop w (by norm_num)
  simp only [falknerSkanPolyOp, Polynomial.C_0, zero_mul, add_zero, Polynomial.coeff_add,
    Polynomial.coeff_iterate_derivative]
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.sub_self,
    zero_add, Polynomial.coeff_iterate_derivative, p, hp0, hp1, hp2, hp5, zero_mul]
  have hd3 : Nat.descFactorial 5 3 = 60 := by decide
  have hd2 : Nat.descFactorial 2 2 = 2 := by decide
  simp only [hd3, hd2, nsmul_eq_mul, Nat.cast_ofNat]; ring

/-- For Blasius flow (`β = 0`) and `S_trop ⊆ {5, 6, ...}`, `R(0) = 0`. -/
theorem falknerSkanResidual_zero_tropPINNAnsatz_zero (α : ℝ) {S_trop : Finset ℕ}
    (hS : ∀ k ∈ S_trop, 5 ≤ k) (w : ℕ → ℝ) :
    falknerSkanResidual 0 (tropPINNAnsatz α S_trop w) 0 = 0 := by
  rw [tropPINNAnsatz_eq_poly_eval, falknerSkanResidual_poly_eval,
    ← Polynomial.coeff_zero_eq_eval_zero, coeff_falknerSkanPolyOp_zero_of_five_le α hS w]

/-- For Blasius flow (`β = 0`) and `S_trop ⊆ {5, 6, ...}`, `R'(0) = 0`. -/
theorem deriv_falknerSkanResidual_zero_tropPINNAnsatz_zero (α : ℝ) {S_trop : Finset ℕ}
    (hS : ∀ k ∈ S_trop, 5 ≤ k) (w : ℕ → ℝ) :
    deriv (falknerSkanResidual 0 (tropPINNAnsatz α S_trop w)) 0 = 0 := by
  have hfun : falknerSkanResidual 0 (tropPINNAnsatz α S_trop w) =
      (falknerSkanPolyOp 0 (tropPINNPoly α S_trop w)).eval :=
    funext fun η ↦ by rw [tropPINNAnsatz_eq_poly_eval, falknerSkanResidual_poly_eval]
  rw [hfun, ← iteratedDeriv_one, iteratedDeriv_poly_eval_zero,
    coeff_falknerSkanPolyOp_zero_one_of_five_le α hS w, mul_zero]

/-- For Blasius flow (`β = 0`) under `y''' + y y'' = 0` and `5 ∈ S_trop ⊆ {5, 6, ...}`,
the second derivative of the residual at `η = 0` is `120 w_5 + α^2`. -/
theorem iteratedDeriv_two_falknerSkanResidual_zero_tropPINNAnsatz_zero (α : ℝ)
    {S_trop : Finset ℕ} (h5 : 5 ∈ S_trop) (hS : ∀ k ∈ S_trop, 5 ≤ k) (w : ℕ → ℝ) :
    iteratedDeriv 2 (falknerSkanResidual 0 (tropPINNAnsatz α S_trop w)) 0 = 120 * w 5 + α ^ 2 := by
  have hfun : falknerSkanResidual 0 (tropPINNAnsatz α S_trop w) =
      (falknerSkanPolyOp 0 (tropPINNPoly α S_trop w)).eval :=
    funext fun η ↦ by rw [tropPINNAnsatz_eq_poly_eval, falknerSkanResidual_poly_eval]
  rw [hfun, iteratedDeriv_poly_eval_zero, coeff_falknerSkanPolyOp_zero_two_of_five_le α hS w]
  simp only [h5, ↓reduceIte, Nat.factorial_two, Nat.cast_ofNat]; ring

/-- Exact `η^2`-order Blasius coefficient recovery under `y''' + y y'' = 0`:
`R''(0) = 0 ↔ w_5 = -α^2 / 120`. -/
theorem blasius_normalized_coeff_iff (α : ℝ) {S_trop : Finset ℕ}
    (h5 : 5 ∈ S_trop) (hS : ∀ k ∈ S_trop, 5 ≤ k) (w : ℕ → ℝ) :
    iteratedDeriv 2 (falknerSkanResidual 0 (tropPINNAnsatz α S_trop w)) 0 = 0 ↔
      w 5 = -α ^ 2 / 120 := by
  rw [iteratedDeriv_two_falknerSkanResidual_zero_tropPINNAnsatz_zero α h5 hS w]
  constructor <;> intro h <;> linarith

/-- Zero `L²([0, η_max])` Blasius physics loss under `y''' + y y'' = 0` forces
`w_5 = -α^2 / 120`. -/
theorem blasius_loss_zero_implies_w5 (α η_max : ℝ) (hη : 0 < η_max)
    {S_trop : Finset ℕ} (h5 : 5 ∈ S_trop) (hS : ∀ k ∈ S_trop, 5 ≤ k) (w : ℕ → ℝ)
    (hloss : falknerSkanLoss 0 η_max (tropPINNAnsatz α S_trop w) = 0) :
    w 5 = -α ^ 2 / 120 := by
  have hzero := (falknerSkanLoss_eq_zero_iff hη
    ((contDiff_tropPINNAnsatz α S_trop w).of_le (by norm_num))).mp hloss
  have hp0 : falknerSkanPolyOp 0 (tropPINNPoly α S_trop w) = 0 := by
    refine Polynomial.eq_of_infinite_eval_eq _ 0
      (Set.Infinite.mono (fun η hηmem ↦ ?_) (Set.Icc_infinite hη))
    have hηz := hzero η hηmem
    rw [tropPINNAnsatz_eq_poly_eval, falknerSkanResidual_poly_eval] at hηz
    simpa using hηz
  have hcoeff := congrArg (fun q : Polynomial ℝ ↦ q.coeff 2) hp0
  rw [coeff_falknerSkanPolyOp_zero_two_of_five_le α hS w, Polynomial.coeff_zero] at hcoeff
  simp only [h5, ↓reduceIte] at hcoeff; linarith

/-- On `y''' + y y'' = 0`, setting `w_5 = -α^2 / 240` yields nonzero `η^2`-order residual
`α^2 / 2` whenever `α ≠ 0`. -/
theorem blasius_half_convection_mismatch_on_normalized {α : ℝ} (hα : α ≠ 0)
    {S_trop : Finset ℕ} (h5 : 5 ∈ S_trop) (hS : ∀ k ∈ S_trop, 5 ≤ k) {w : ℕ → ℝ}
    (hw : w 5 = -α ^ 2 / 240) :
    iteratedDeriv 2 (falknerSkanResidual 0 (tropPINNAnsatz α S_trop w)) 0 = α ^ 2 / 2 ∧
      iteratedDeriv 2 (falknerSkanResidual 0 (tropPINNAnsatz α S_trop w)) 0 ≠ 0 := by
  rw [iteratedDeriv_two_falknerSkanResidual_zero_tropPINNAnsatz_zero α h5 hS w, hw]
  have heq : 120 * (-α ^ 2 / 240) + α ^ 2 = α ^ 2 / 2 := by ring
  rw [heq]; exact ⟨rfl, div_ne_zero (pow_ne_zero 2 hα) two_ne_zero⟩

/-- Consequently, when `α ≠ 0` and `η_max > 0`, `w_5 = -α^2 / 240` yields strictly positive
`falknerSkanLoss 0 η_max`. -/
theorem blasius_loss_pos_of_half_convection_coeff {α η_max : ℝ} (hα : α ≠ 0) (hη : 0 < η_max)
    {S_trop : Finset ℕ} (h5 : 5 ∈ S_trop) (hS : ∀ k ∈ S_trop, 5 ≤ k) {w : ℕ → ℝ}
    (hw : w 5 = -α ^ 2 / 240) :
    0 < falknerSkanLoss 0 η_max (tropPINNAnsatz α S_trop w) := by
  refine lt_of_le_of_ne (falknerSkanLoss_nonneg 0 η_max _) fun hloss ↦ ?_
  have hw120 := blasius_loss_zero_implies_w5 α η_max hη h5 hS w hloss.symm
  rw [hw] at hw120; exact hα (sq_eq_zero_iff.mp (by linarith))

/-- Under Schlichting's half-convection Blasius equation `y''' + (1 / 2) y y'' = 0`, the second
derivative of the residual at `η = 0` is `120 w_5 + α^2 / 2`. -/
theorem iteratedDeriv_two_classicalBlasiusResidual_tropPINNAnsatz_zero (α : ℝ)
    {S_trop : Finset ℕ} (h5 : 5 ∈ S_trop) (hS : ∀ k ∈ S_trop, 5 ≤ k) (w : ℕ → ℝ) :
    iteratedDeriv 2 (classicalBlasiusResidual (tropPINNAnsatz α S_trop w)) 0 =
      120 * w 5 + α ^ 2 / 2 := by
  let p := tropPINNPoly α S_trop w
  have hp0 : p.coeff 0 = 0 := coeff_tropPINNPoly_zero α (fun k hk ↦ by linarith [hS k hk]) w
  have hp1 : p.coeff 1 = 0 := coeff_tropPINNPoly_one α (fun k hk ↦ by linarith [hS k hk]) w
  have hp2 : p.coeff 2 = α / 2 := coeff_tropPINNPoly_two α (fun k hk ↦ by linarith [hS k hk]) w
  have hp5 : p.coeff 5 = w 5 := by
    rw [coeff_tropPINNPoly_of_three_le α S_trop w (by norm_num)]; simp [h5]
  have hfun : classicalBlasiusResidual (tropPINNAnsatz α S_trop w) =
      (classicalBlasiusPolyOp p).eval :=
    funext fun η ↦ by rw [tropPINNAnsatz_eq_poly_eval, classicalBlasiusResidual_poly_eval]
  rw [hfun, iteratedDeriv_poly_eval_zero]
  simp only [classicalBlasiusPolyOp, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul,
    Polynomial.coeff_iterate_derivative]
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.sub_self,
    zero_add, Polynomial.coeff_iterate_derivative, p, hp0, hp1, hp2, hp5, zero_mul]
  have hd3 : Nat.descFactorial 5 3 = 60 := by decide
  have hd2 : Nat.descFactorial 2 2 = 2 := by decide
  simp only [hd3, hd2, nsmul_eq_mul, Nat.cast_ofNat]; ring

/-- Exact `η^2`-order coefficient recovery under Schlichting's half-convection Blasius equation
`y''' + (1 / 2) y y'' = 0`: `R''(0) = 0 ↔ w_5 = -α^2 / 240`. -/
theorem classicalBlasius_coeff_iff (α : ℝ) {S_trop : Finset ℕ}
    (h5 : 5 ∈ S_trop) (hS : ∀ k ∈ S_trop, 5 ≤ k) (w : ℕ → ℝ) :
    iteratedDeriv 2 (classicalBlasiusResidual (tropPINNAnsatz α S_trop w)) 0 = 0 ↔
      w 5 = -α ^ 2 / 240 := by
  rw [iteratedDeriv_two_classicalBlasiusResidual_tropPINNAnsatz_zero α h5 hS w]
  constructor <;> intro h <;> linarith

/-- Instantiation on `blasiusHigherSupport M` (`1 ≤ M`): wall boundary conditions, vanishing of
orders `3` and `4`, positive Falkner–Skan loss for `β ≠ 0`, and `w_5 = -α^2 / 120`. -/
theorem blasiusHigherSupport_recovery (α η_max : ℝ) (hη : 0 < η_max) {M : ℕ} (hM : 1 ≤ M)
    (w : ℕ → ℝ) :
    let y := tropPINNAnsatz α (blasiusHigherSupport M) w
    y 0 = 0 ∧ deriv y 0 = 0 ∧ iteratedDeriv 2 y 0 = α ∧
      iteratedDeriv 3 y 0 = 0 ∧ iteratedDeriv 4 y 0 = 0 ∧
      (∀ β : ℝ, β ≠ 0 → 0 < falknerSkanLoss β η_max y) ∧
      (falknerSkanLoss 0 η_max y = 0 → w 5 = -α ^ 2 / 120) := by
  have h5 : 5 ∈ blasiusHigherSupport M :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hM, by norm_num⟩
  have hS5 : ∀ k ∈ blasiusHigherSupport M, 5 ≤ k := fun k hk ↦ by
    rcases Finset.mem_image.mp hk with ⟨m, _, rfl⟩; omega
  have hSmod : ∀ k ∈ blasiusHigherSupport M, k % 3 = 2 ∧ 5 ≤ k := fun k hk ↦ by
    rcases Finset.mem_image.mp hk with ⟨m, _, rfl⟩; omega
  have h3not : 3 ∉ blasiusHigherSupport M := fun h ↦ by linarith [hS5 3 h]
  refine ⟨tropPINNAnsatz_zero α (fun k hk ↦ by linarith [hS5 k hk]) w,
    deriv_tropPINNAnsatz_zero α (fun k hk ↦ by linarith [hS5 k hk]) w,
    iteratedDeriv_two_tropPINNAnsatz_zero α (fun k hk ↦ by linarith [hS5 k hk]) w,
    iteratedDeriv_three_tropPINNAnsatz_blasius α hSmod w,
    iteratedDeriv_four_tropPINNAnsatz_blasius α hSmod w,
    fun β hβ ↦ falknerSkanLoss_pos_of_missing_cubic hβ hη α h3not
      (fun k hk ↦ by linarith [hS5 k hk]) w,
    fun hloss ↦ blasius_loss_zero_implies_w5 α η_max hη h5 hS5 w hloss⟩
/-- Instantiation on `falknerSkanHigherSupport N` (`1 ≤ N`): wall boundary conditions and
recovery of `w_3 = -β / 6` (and `-1 / 6` for Hiemenz stagnation `β = 1`). -/
theorem falknerSkanHigherSupport_recovery (β α η_max : ℝ) (hη : 0 < η_max) {N : ℕ}
    (hN : 1 ≤ N) (w : ℕ → ℝ) :
    let y := tropPINNAnsatz α (falknerSkanHigherSupport N) w
    y 0 = 0 ∧ deriv y 0 = 0 ∧ iteratedDeriv 2 y 0 = α ∧
      (falknerSkanResidual β y 0 = 0 ↔ w 3 = -β / 6) ∧
      (falknerSkanLoss β η_max y = 0 → w 3 = -β / 6) := by
  have h3 : 3 ∈ falknerSkanHigherSupport N :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hN, by norm_num⟩
  have hS3 : ∀ k ∈ falknerSkanHigherSupport N, 3 ≤ k := fun k hk ↦ by
    rcases Finset.mem_image.mp hk with ⟨n, _, rfl⟩; omega
  refine ⟨tropPINNAnsatz_zero α (fun k hk ↦ by linarith [hS3 k hk]) w,
    deriv_tropPINNAnsatz_zero α (fun k hk ↦ by linarith [hS3 k hk]) w,
    iteratedDeriv_two_tropPINNAnsatz_zero α hS3 w,
    falknerSkanResidual_tropPINNAnsatz_zero_eq_zero_iff β α h3 hS3 w,
    fun hloss ↦ falknerSkanLoss_zero_implies_w3 β α η_max hη h3 hS3 w hloss⟩
end FalknerSkanLossAndRecovery
end Papers.arxiv_2607_00237

end
