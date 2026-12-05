module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony Nouy, Agustín Somacal, "Natural
   gradient descent with momentum", arXiv:2604.15554 (v1), https://arxiv.org/abs/2604.15554.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2604_15554.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Problem Setting, Parametrized Model Classes, and Canonical Loss Functionals

Formalization of the problem setting in `arXiv:2604.15554v1`: linear-subspace and shallow neural
network model classes with explicit tangent-space generators, the Leibniz rule for Fréchet
differentiation of population integral losses, the parameter-gradient identity for weighted
empirical quadrature losses, and all six canonical function-space loss examples ($L^2_\mu$ and
Nemytskii regression, operator-family quadratic losses, $L^2_\nu$ and cross-entropy/KL density
estimation, elliptic variational energy, and minimal PDE residuals). Proved under standard Lean
axioms (`main.tex`, lines 87–226; errata: none in this module).

## Main declarations

- **Model classes**: `modelClass_continuousLinearMap`, `tangentSpace_continuousLinearMap`,
  `shallowNN`, `shallowNNParamEquiv`, `shallowNNMap`, `tangentGen_shallowNNMap_c`,
  `tangentGen_shallowNNMap_a`, `tangentGen_shallowNNMap_b`, `tangentGen_shallowNNMap_A`.
- **Leibniz & empirical calculus**: `hasFDerivAt_integralLoss`, `fderiv_integralLoss_apply`,
  `paramGrad_empiricalLoss_apply`, `paramGrad_empiricalLoss_eq_integral_empiricalMeasure`.
- **Canonical losses**: `l2SqLoss`, `nemytskiiLoss_calculus`, `operatorPointwiseLoss`,
  `operatorFamily_inner_eq_integral`, `l2DensityLoss`, `crossEntropyLoss`,
  `excessLoss_crossEntropyLoss_eq_toReal_klDiv`, `hasDerivAt_crossEntropyLoss`,
  `ellipticEnergyLoss`, `pdeResidualLoss`, `isMinOn_pdeResidualLoss_modelClass_iff`.
-/

public section
namespace Papers.arxiv_2604_15554

open Filter InformationTheory MeasureTheory Matrix Optimization Set Submodule
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Linear Subspace Model Classes -/

section LinearModelClass
variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (D : EuclideanSpace ℝ (Fin d) →L[ℝ] V)

/-- Coordinate expansion `D θ = ∑ j, θ_j • tangentGen D θ₀ j` for a continuous linear map `D`. -/
theorem continuousLinearMap_apply_eq_sum_tangentGen (θ θ₀ : EuclideanSpace ℝ (Fin d)) :
    D θ = ∑ j : Fin d, θ.ofLp j • tangentGen D θ₀ j := by
  have hθ : θ = ∑ j : Fin d, θ.ofLp j • EuclideanSpace.basisFun (Fin d) ℝ j := by
    simpa [EuclideanSpace.basisFun_repr] using ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr θ).symm
  conv_lhs => rw [hθ]
  simp only [map_sum, map_smul, tangentGen_apply, D.fderiv]

/-- For a continuous linear map `D`, `modelClass D` equals `LinearMap.range D.toLinearMap`. -/
theorem modelClass_continuousLinearMap :
    modelClass D = (LinearMap.range D.toLinearMap : Set V) := by
  ext v; simp [modelClass_def, LinearMap.mem_range]

/-- For a continuous linear map `D`, `tangentSpace D θ` equals `LinearMap.range D.toLinearMap`. -/
theorem tangentSpace_continuousLinearMap (θ : EuclideanSpace ℝ (Fin d)) :
    tangentSpace D θ = LinearMap.range D.toLinearMap := by
  ext v; rw [tangentSpace_def, Submodule.mem_span_range_iff_exists_fun ℝ, LinearMap.mem_range]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨WithLp.toLp 2 c,
      (continuousLinearMap_apply_eq_sum_tangentGen D (WithLp.toLp 2 c) θ).trans hc⟩,
    fun ⟨c, hc⟩ ↦ ⟨c.ofLp, (continuousLinearMap_apply_eq_sum_tangentGen D c θ).symm.trans hc⟩⟩

/-- For a continuous linear map `D`, the carrier of `tangentSpace D θ` equals `modelClass D`. -/
theorem coe_tangentSpace_continuousLinearMap (θ : EuclideanSpace ℝ (Fin d)) :
    (tangentSpace D θ : Set V) = modelClass D := by
  rw [tangentSpace_continuousLinearMap, modelClass_continuousLinearMap]
end LinearModelClass

/-! ### Shallow Neural Network Model Class and Partial-Derivative Generators -/

/-- Evaluation `(∑ i, a_i * σ(b_i + ∑ j, A_{ij} x_j)) + c` of a shallow neural network on `ℝ^n`. -/
def shallowNN {n k : ℕ} (σ : ℝ → ℝ) (A : Matrix (Fin k) (Fin n) ℝ) (a b : Fin k → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ i : Fin k, a i * σ (b i + ∑ j : Fin n, A i j * x.ofLp j)) + c
/-- Unapplied definitional unfolding of `shallowNN`. -/
theorem shallowNN_def {n k : ℕ} (σ : ℝ → ℝ) (A : Matrix (Fin k) (Fin n) ℝ) (a b : Fin k → ℝ)
    (c : ℝ) : shallowNN σ A a b c =
      fun x ↦ (∑ i : Fin k, a i * σ (b i + ∑ j : Fin n, A i j * x.ofLp j)) + c := by rfl
/-- Pointwise evaluation of `shallowNN` at `x`. -/
@[simp, grind =] theorem shallowNN_apply {n k : ℕ} (σ : ℝ → ℝ) (A : Matrix (Fin k) (Fin n) ℝ)
    (a b : Fin k → ℝ) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) : shallowNN σ A a b c x =
      (∑ i : Fin k, a i * σ (b i + ∑ j : Fin n, A i j * x.ofLp j)) + c := by rfl

private def shallowNNIdxEquiv (n k : ℕ) :
    ((Fin k × Fin n) ⊕ Fin k ⊕ Fin k ⊕ Unit) ≃ Fin ((n + 2) * k + 1) :=
  ((finProdFinEquiv.sumCongr ((Equiv.refl (Fin k)).sumCongr
      ((Equiv.refl (Fin k)).sumCongr (Equiv.ofUnique Unit (Fin 1))))).trans
    (((Equiv.refl (Fin (k * n))).sumCongr
      (((Equiv.refl (Fin k)).sumCongr finSumFinEquiv).trans finSumFinEquiv)).trans
        finSumFinEquiv)).trans (finCongr (by ring))

/-- Parameter index in `Fin ((n + 2) * k + 1)` for hidden weight `A i j`. -/
def shallowNNWeightAIdx (n k : ℕ) (i : Fin k) (j : Fin n) : Fin ((n + 2) * k + 1) :=
  shallowNNIdxEquiv n k (Sum.inl (i, j))
/-- Parameter index in `Fin ((n + 2) * k + 1)` for output weight `a i`. -/
def shallowNNWeightaIdx (n k : ℕ) (i : Fin k) : Fin ((n + 2) * k + 1) :=
  shallowNNIdxEquiv n k (Sum.inr (Sum.inl i))
/-- Parameter index in `Fin ((n + 2) * k + 1)` for hidden bias `b i`. -/
def shallowNNBiasbIdx (n k : ℕ) (i : Fin k) : Fin ((n + 2) * k + 1) :=
  shallowNNIdxEquiv n k (Sum.inr (Sum.inr (Sum.inl i)))
/-- Parameter index in `Fin ((n + 2) * k + 1)` for scalar output bias `c`. -/
def shallowNNBiascIdx (n k : ℕ) : Fin ((n + 2) * k + 1) :=
  shallowNNIdxEquiv n k (Sum.inr (Sum.inr (Sum.inr ())))

/-- Linear equivalence packing `(A, a, b, c)` into `EuclideanSpace ℝ (Fin ((n + 2) * k + 1))`. -/
def shallowNNParamEquiv (n k : ℕ) :
    (Matrix (Fin k) (Fin n) ℝ × (Fin k → ℝ) × (Fin k → ℝ) × ℝ) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin ((n + 2) * k + 1)) where
  toFun p := WithLp.toLp 2 fun idx ↦ match (shallowNNIdxEquiv n k).symm idx with
    | Sum.inl (i, j) => p.1 i j
    | Sum.inr (Sum.inl i) => p.2.1 i
    | Sum.inr (Sum.inr (Sum.inl i)) => p.2.2.1 i
    | Sum.inr (Sum.inr (Sum.inr ())) => p.2.2.2
  map_add' p q := by
    ext idx; rcases h : (shallowNNIdxEquiv n k).symm idx with ⟨i, j⟩ | i | i | ⟨⟩ <;> simp [h]
  map_smul' r p := by
    ext idx; rcases h : (shallowNNIdxEquiv n k).symm idx with ⟨i, j⟩ | i | i | ⟨⟩ <;> simp [h]
  invFun θ := (Matrix.of (fun i j ↦ θ.ofLp (shallowNNWeightAIdx n k i j)),
    (fun i ↦ θ.ofLp (shallowNNWeightaIdx n k i)), (fun i ↦ θ.ofLp (shallowNNBiasbIdx n k i)),
    θ.ofLp (shallowNNBiascIdx n k))
  left_inv := fun ⟨_, _, _, _⟩ ↦
    Prod.ext (by ext i j; simp [shallowNNWeightAIdx])
      (Prod.ext (by ext i; simp [shallowNNWeightaIdx])
        (Prod.ext (by ext i; simp [shallowNNBiasbIdx]) (by simp [shallowNNBiascIdx])))
  right_inv θ := by
    ext idx; obtain ⟨s, rfl⟩ := (shallowNNIdxEquiv n k).surjective idx
    rcases s with ⟨i, j⟩ | i | i | ⟨⟩ <;>
      simp [shallowNNWeightAIdx, shallowNNWeightaIdx, shallowNNBiasbIdx, shallowNNBiascIdx]

/-- Parametrized shallow neural network map from `ℝ^((n + 2) * k + 1)` to `ℝ^n → ℝ`. -/
def shallowNNMap {n k : ℕ} (σ : ℝ → ℝ) (θ : EuclideanSpace ℝ (Fin ((n + 2) * k + 1))) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  let p := (shallowNNParamEquiv n k).symm θ; shallowNN σ p.1 p.2.1 p.2.2.1 p.2.2.2
/-- Unapplied definitional unfolding of `shallowNNMap`. -/
theorem shallowNNMap_def {n k : ℕ} (σ : ℝ → ℝ) (θ : EuclideanSpace ℝ (Fin ((n + 2) * k + 1))) :
    shallowNNMap σ θ =
      let p := (shallowNNParamEquiv n k).symm θ; shallowNN σ p.1 p.2.1 p.2.2.1 p.2.2.2 := by rfl
/-- Evaluating `shallowNNMap σ` at `shallowNNParamEquiv n k (A, a, b, c)` recovers `shallowNN`. -/
@[simp, grind =] theorem shallowNNMap_paramEquiv {n k : ℕ} (σ : ℝ → ℝ)
    (A : Matrix (Fin k) (Fin n) ℝ) (a b : Fin k → ℝ) (c : ℝ) :
    shallowNNMap σ (shallowNNParamEquiv n k (A, a, b, c)) = shallowNN σ A a b c := by
  rw [shallowNNMap_def, LinearEquiv.symm_apply_apply]

private lemma shallowNN_tangentGen_eq {n k : ℕ} {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (A : Matrix (Fin k) (Fin n) ℝ) (a b : Fin k → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (idx : Fin ((n + 2) * k + 1)) :
    tangentGen (fun θ ↦ shallowNNMap σ θ x) (shallowNNParamEquiv n k (A, a, b, c)) idx =
      (∑ i : Fin k, ((if shallowNNBiasbIdx n k i = idx then
            a i * deriv σ (b i + ∑ j : Fin n, A i j * x.ofLp j) else 0) +
          a i * (deriv σ (b i + ∑ j : Fin n, A i j * x.ofLp j) *
            ∑ j : Fin n, if shallowNNWeightAIdx n k i j = idx then x.ofLp j else 0) +
          if shallowNNWeightaIdx n k i = idx then
            σ (b i + ∑ j : Fin n, A i j * x.ofLp j) else 0)) +
        if shallowNNBiascIdx n k = idx then 1 else 0 := by
  set d := (n + 2) * k + 1; set θ := shallowNNParamEquiv n k (A, a, b, c)
  let πA := fun (i : Fin k) (j : Fin n) ↦
    EuclideanSpace.proj (𝕜 := ℝ) (shallowNNWeightAIdx n k i j)
  let πa := fun i : Fin k ↦ EuclideanSpace.proj (𝕜 := ℝ) (shallowNNWeightaIdx n k i)
  let πb := fun i : Fin k ↦ EuclideanSpace.proj (𝕜 := ℝ) (shallowNNBiasbIdx n k i)
  let πc := EuclideanSpace.proj (𝕜 := ℝ) (shallowNNBiascIdx n k)
  let linArg := fun i : Fin k ↦ πb i + ∑ j : Fin n, x.ofLp j • πA i j
  have hfn : (fun θ' : EuclideanSpace ℝ (Fin d) ↦ shallowNNMap σ θ' x) =
      fun θ' ↦ (∑ i : Fin k, πa i θ' * σ (linArg i θ')) + πc θ' := by
    ext θ'; simp [shallowNNMap_def, shallowNN_apply, shallowNNParamEquiv, πa, πb, πA, πc, linArg,
      mul_comm]
  have hf : HasFDerivAt (fun θ' : EuclideanSpace ℝ (Fin d) ↦ shallowNNMap σ θ' x)
      ((∑ i : Fin k, (πa i θ • (deriv σ (linArg i θ) • linArg i) + σ (linArg i θ) • πa i)) + πc)
      θ := by
    rw [hfn]; refine (HasFDerivAt.fun_sum fun i _ ↦ ?_).add πc.hasFDerivAt
    have hcomp : HasFDerivAt (fun θ' ↦ σ (linArg i θ')) (deriv σ (linArg i θ) • linArg i) θ :=
      ((hσ (linArg i θ)).hasDerivAt.comp_hasFDerivAt θ (linArg i).hasFDerivAt).congr_fderiv
        (by ext w; simp [mul_comm])
    exact ((πa i).hasFDerivAt.mul hcomp).congr_fderiv (by ext w; simp [πa, mul_comm])
  have hlin_θ : ∀ i : Fin k, linArg i θ = b i + ∑ j : Fin n, A i j * x.ofLp j := fun i ↦ by
    simp [linArg, πb, πA, θ, shallowNNParamEquiv, shallowNNBiasbIdx, shallowNNWeightAIdx, mul_comm]
  have ha_θ : ∀ i : Fin k, πa i θ = a i := fun i ↦ by
    simp [πa, θ, shallowNNParamEquiv, shallowNNWeightaIdx]
  rw [tangentGen_apply, hf.fderiv]
  simp [linArg, πA, πa, πb, πc, hlin_θ, ha_θ, sum_apply, EuclideanSpace.basisFun_apply]

/-- Partial derivative of `shallowNNMap σ` with respect to scalar bias `c`: `∂D/∂c (θ)(x) = 1`. -/
theorem tangentGen_shallowNNMap_c {n k : ℕ} {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (A : Matrix (Fin k) (Fin n) ℝ) (a b : Fin k → ℝ) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    tangentGen (fun θ ↦ shallowNNMap σ θ x) (shallowNNParamEquiv n k (A, a, b, c))
        (shallowNNBiascIdx n k) = 1 := by
  rw [shallowNN_tangentGen_eq hσ A a b c x]; simp [shallowNNBiascIdx, shallowNNBiasbIdx,
    shallowNNWeightAIdx, shallowNNWeightaIdx, (shallowNNIdxEquiv n k).injective.eq_iff]

/-- Partial derivative of `shallowNNMap σ` with respect to `a_i`: `σ(b_i + ∑_j A_{ij} x_j)`. -/
theorem tangentGen_shallowNNMap_a {n k : ℕ} {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (A : Matrix (Fin k) (Fin n) ℝ) (a b : Fin k → ℝ) (c : ℝ) (i : Fin k)
    (x : EuclideanSpace ℝ (Fin n)) :
    tangentGen (fun θ ↦ shallowNNMap σ θ x) (shallowNNParamEquiv n k (A, a, b, c))
        (shallowNNWeightaIdx n k i) = σ (b i + ∑ j : Fin n, A i j * x.ofLp j) := by
  rw [shallowNN_tangentGen_eq hσ A a b c x]; simp [shallowNNBiascIdx, shallowNNBiasbIdx,
    shallowNNWeightAIdx, shallowNNWeightaIdx, (shallowNNIdxEquiv n k).injective.eq_iff]

/-- Partial derivative of `shallowNNMap σ` with respect to `b_i`:
`a_i * deriv σ (b_i + ∑_j A_{ij} x_j)`. -/
theorem tangentGen_shallowNNMap_b {n k : ℕ} {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (A : Matrix (Fin k) (Fin n) ℝ) (a b : Fin k → ℝ) (c : ℝ) (i : Fin k)
    (x : EuclideanSpace ℝ (Fin n)) :
    tangentGen (fun θ ↦ shallowNNMap σ θ x) (shallowNNParamEquiv n k (A, a, b, c))
        (shallowNNBiasbIdx n k i) = a i * deriv σ (b i + ∑ j : Fin n, A i j * x.ofLp j) := by
  rw [shallowNN_tangentGen_eq hσ A a b c x]; simp [shallowNNBiascIdx, shallowNNBiasbIdx,
    shallowNNWeightAIdx, shallowNNWeightaIdx, (shallowNNIdxEquiv n k).injective.eq_iff]

/-- Partial derivative of `shallowNNMap σ` with respect to `A_{ij}`:
`a_i * deriv σ (b_i + ∑_{j'} A_{ij'} x_{j'}) * x_j`. -/
theorem tangentGen_shallowNNMap_A {n k : ℕ} {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (A : Matrix (Fin k) (Fin n) ℝ) (a b : Fin k → ℝ) (c : ℝ) (i : Fin k) (j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    tangentGen (fun θ ↦ shallowNNMap σ θ x) (shallowNNParamEquiv n k (A, a, b, c))
        (shallowNNWeightAIdx n k i j) =
      a i * deriv σ (b i + ∑ j' : Fin n, A i j' * x.ofLp j') * x.ofLp j := by
  rw [shallowNN_tangentGen_eq hσ A a b c x]
  simp only [shallowNNBiascIdx, shallowNNBiasbIdx, shallowNNWeightAIdx, shallowNNWeightaIdx,
    (shallowNNIdxEquiv n k).injective.eq_iff, reduceCtorEq, ↓reduceIte, Sum.inl.injEq,
    Prod.mk.injEq, add_zero, zero_add]
  rw [Finset.sum_eq_single i (fun i' _ hi' ↦ by simp [hi'])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp [mul_assoc]

/-! ### Leibniz Rule for Integral Loss and Empirical Parameter-Loss Gradients -/

section IntegralAndEmpiricalCalculus
variable {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Leibniz rule for `HasFDerivAt` of `integralLoss ℓ μ` under dominated differentiability. -/
theorem hasFDerivAt_integralLoss [MeasurableSpace X] {ℓ : V → X → ℝ} {ℓ' : V → X → (V →L[ℝ] ℝ)}
    {μ : Measure X} {v : V} {s : Set V} {bound : X → ℝ} (hs : s ∈ 𝓝 v)
    (hℓ_meas : ∀ᶠ u in 𝓝 v, AEStronglyMeasurable (ℓ u) μ) (hℓ_int : Integrable (ℓ v) μ)
    (hℓ'_meas : AEStronglyMeasurable (ℓ' v) μ) (h_bound : ∀ᵐ x ∂μ, ∀ u ∈ s, ‖ℓ' u x‖ ≤ bound x)
    (h_bound_int : Integrable bound μ)
    (h_diff : ∀ᵐ x ∂μ, ∀ u ∈ s, HasFDerivAt (fun u' ↦ ℓ u' x) (ℓ' u x) u) :
    HasFDerivAt (integralLoss ℓ μ) (∫ x, ℓ' v x ∂μ) v := by
  rw [integralLoss_def]; exact hasFDerivAt_integral_of_dominated_of_fderiv_le hs hℓ_meas hℓ_int
    hℓ'_meas h_bound h_bound_int h_diff

/-- Directional Leibniz identity `fderiv ℝ (integralLoss ℓ μ) v w = ∫ x, fderiv (ℓ · x) v w ∂μ`. -/
theorem fderiv_integralLoss_apply [MeasurableSpace X] {ℓ : V → X → ℝ} {ℓ' : V → X → (V →L[ℝ] ℝ)}
    {μ : Measure X} {v : V} {s : Set V} {bound : X → ℝ} (hs : s ∈ 𝓝 v)
    (hℓ_meas : ∀ᶠ u in 𝓝 v, AEStronglyMeasurable (ℓ u) μ) (hℓ_int : Integrable (ℓ v) μ)
    (hℓ'_meas : AEStronglyMeasurable (ℓ' v) μ) (h_bound : ∀ᵐ x ∂μ, ∀ u ∈ s, ‖ℓ' u x‖ ≤ bound x)
    (h_bound_int : Integrable bound μ)
    (h_diff : ∀ᵐ x ∂μ, ∀ u ∈ s, HasFDerivAt (fun u' ↦ ℓ u' x) (ℓ' u x) u) (w : V) :
    fderiv ℝ (integralLoss ℓ μ) v w = ∫ x, fderiv ℝ (fun u ↦ ℓ u x) v w ∂μ := by
  have hv_mem : v ∈ s := mem_of_mem_nhds hs
  have hf := hasFDerivAt_integralLoss hs hℓ_meas hℓ_int hℓ'_meas h_bound h_bound_int h_diff
  have hℓ'_int := h_bound_int.mono' hℓ'_meas (h_bound.mono fun x hx ↦ hx v hv_mem)
  have heval : (∫ x, ℓ' v x ∂μ) w = ∫ x, ℓ' v x w ∂μ := by
    simpa using ((ContinuousLinearMap.apply ℝ ℝ w).integral_comp_comm hℓ'_int).symm
  rw [hf.fderiv, heval]
  exact integral_congr_ae (h_diff.mono fun x hx ↦ DFunLike.congr_fun (hx v hv_mem).fderiv.symm w)

private lemma hasFDerivAt_empiricalLoss_aux {m : ℕ} {ℓ : V → X → ℝ} (w : Fin m → ℝ)
    (pts : Fin m → X) {v : V} (hℓ : ∀ j : Fin m, DifferentiableAt ℝ (fun u ↦ ℓ u (pts j)) v) :
    HasFDerivAt (empiricalLoss ℓ w pts)
      (∑ j : Fin m, w j • fderiv ℝ (fun u ↦ ℓ u (pts j)) v) v := by
  rw [empiricalLoss_def]; exact HasFDerivAt.fun_sum fun j _ ↦
    ((hℓ j).hasFDerivAt.const_mul (w j)).congr_fderiv (by ext; simp)

/-- Coordinate formula for the parameter gradient of `empiricalLoss ℓ w pts` composed with `D`. -/
theorem paramGrad_empiricalLoss_apply {d m : ℕ} {ℓ : V → X → ℝ} (w : Fin m → ℝ) (pts : Fin m → X)
    {D : EuclideanSpace ℝ (Fin d) → V} {θ : EuclideanSpace ℝ (Fin d)}
    (hℓ : ∀ j : Fin m, DifferentiableAt ℝ (fun v ↦ ℓ v (pts j)) (D θ))
    (hD : DifferentiableAt ℝ D θ) (i : Fin d) :
    (paramGrad (empiricalLoss ℓ w pts) D θ).ofLp i =
      ∑ j : Fin m, w j * fderiv ℝ (fun v ↦ ℓ v (pts j)) (D θ) (tangentGen D θ i) := by
  have hf := hasFDerivAt_empiricalLoss_aux w pts hℓ
  rw [paramGrad_apply hf.differentiableAt hD i, hf.fderiv]; simp [sum_apply]

/-- Integral representation of `(paramGrad (empiricalLoss ℓ w pts) D θ).ofLp i` against
`empiricalMeasure w pts` for nonnegative quadrature weights `w : Fin m → ℝ≥0`. -/
theorem paramGrad_empiricalLoss_eq_integral_empiricalMeasure [MeasurableSpace X] {d m : ℕ}
    {ℓ : V → X → ℝ} (w : Fin m → ℝ≥0) (pts : Fin m → X) {D : EuclideanSpace ℝ (Fin d) → V}
    {θ : EuclideanSpace ℝ (Fin d)}
    (hℓ : ∀ j : Fin m, DifferentiableAt ℝ (fun v ↦ ℓ v (pts j)) (D θ))
    (hD : DifferentiableAt ℝ D θ) (i : Fin d)
    (hmeas : Measurable fun x ↦ fderiv ℝ (fun v ↦ ℓ v x) (D θ) (tangentGen D θ i)) :
    (paramGrad (empiricalLoss ℓ (fun j ↦ (w j : ℝ)) pts) D θ).ofLp i =
      ∫ x, fderiv ℝ (fun v ↦ ℓ v x) (D θ) (tangentGen D θ i) ∂(empiricalMeasure w pts) := by
  rw [paramGrad_empiricalLoss_apply _ pts hℓ hD i]; symm
  simpa [integralLoss_apply, empiricalLoss_apply] using integralLoss_empiricalMeasure_eq
    (fun (_ : Unit) x ↦ fderiv ℝ (fun v ↦ ℓ v x) (D θ) (tangentGen D θ i)) w pts () hmeas
end IntegralAndEmpiricalCalculus

/-! ### Pointwise Nemytskii and $L^2_\mu$ Least-Squares Regression Losses -/

section PointwiseAndL2Regression
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Classical half-squared-norm regression loss `v ↦ (1 / 2) * ‖v - u‖ ^ 2` on `Lp ℝ 2 μ`. -/
noncomputable def l2SqLoss (u v : Lp ℝ 2 μ) : ℝ := (1 / 2 : ℝ) * ‖v - u‖ ^ 2
/-- Unapplied definitional unfolding of `l2SqLoss`. -/
theorem l2SqLoss_def (u : Lp ℝ 2 μ) : l2SqLoss u = fun v ↦ (1 / 2 : ℝ) * ‖v - u‖ ^ 2 := by rfl
/-- Pointwise evaluation of `l2SqLoss`. -/
@[simp, grind =] theorem l2SqLoss_apply (u v : Lp ℝ 2 μ) :
    l2SqLoss u v = (1 / 2 : ℝ) * ‖v - u‖ ^ 2 := by rfl

/-- Integral representation `l2SqLoss u v = (1 / 2) * ∫ x, (v x - u x) ^ 2 ∂μ` on `Lp ℝ 2 μ`. -/
theorem l2SqLoss_eq_integral (u v : Lp ℝ 2 μ) :
    l2SqLoss u v = (1 / 2 : ℝ) * ∫ x, (v x - u x) ^ 2 ∂μ := by
  rw [l2SqLoss_apply, ← real_inner_self_eq_norm_sq, L2.inner_def]; congr 1
  exact integral_congr_ae ((Lp.coeFn_sub v u).mono fun x hx ↦ by
    change ⟪(v - u : Lp ℝ 2 μ) x, (v - u : Lp ℝ 2 μ) x⟫_ℝ = (v x - u x) ^ 2
    rw [hx, Pi.sub_apply, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])

/-- The Hilbert gradient of `l2SqLoss u` at `v` equals `v - u`. -/
theorem hilbertGrad_l2SqLoss (u v : Lp ℝ 2 μ) : hilbertGrad (l2SqLoss u) v = v - u := by
  have hf := (gaussNewtonMatrix_hilbert_half_norm_sq u
    (fun _ : EuclideanSpace ℝ (Fin 0) ↦ (0 : Lp ℝ 2 μ)) 0).2.1 v
  rw [hilbertGrad_def, l2SqLoss_def, hf, LinearIsometryEquiv.symm_apply_apply]

/-- Fréchet differential of `l2SqLoss u` as both an $L^2_\mu$ inner product and an integral. -/
theorem fderiv_l2SqLoss_apply (u v w : Lp ℝ 2 μ) :
    fderiv ℝ (l2SqLoss u) v w = ⟪v - u, w⟫_ℝ ∧
      fderiv ℝ (l2SqLoss u) v w = ∫ x, (v x - u x) * w x ∂μ := by
  have h1 : fderiv ℝ (l2SqLoss u) v w = ⟪v - u, w⟫_ℝ := by
    rw [← inner_hilbertGrad_left, hilbertGrad_l2SqLoss]
  refine ⟨h1, h1.trans ?_⟩; rw [L2.inner_def]
  exact integral_congr_ae ((Lp.coeFn_sub v u).mono fun x hx ↦ by
    change ⟪(v - u : Lp ℝ 2 μ) x, w x⟫_ℝ = (v x - u x) * w x
    rw [hx, Pi.sub_apply]; simp [mul_comm])

private lemma abs_sub_deriv_mul_le_of_lipschitz_deriv {g : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hdiff : ∀ r : ℝ, DifferentiableAt ℝ g r)
    (hlip : ∀ r₁ r₂ : ℝ, |deriv g r₁ - deriv g r₂| ≤ M * |r₁ - r₂|) (a b : ℝ) :
    |g b - g a - deriv g a * (b - a)| ≤ M * (b - a) ^ 2 := by
  let φ : ℝ → ℝ := fun r ↦ g r - r * deriv g a
  have hφ_d : ∀ r ∈ segment ℝ a b,
      HasDerivWithinAt φ (deriv g r - deriv g a) (segment ℝ a b) r := fun r _ ↦ by
    have hd := (hdiff r).hasDerivAt.sub ((hasDerivAt_id r).mul_const (deriv g a))
    rw [one_mul] at hd; exact hd.hasDerivWithinAt
  have hφ_b : ∀ r ∈ segment ℝ a b, ‖deriv g r - deriv g a‖ ≤ M * |b - a| := by
    rintro r ⟨t₁, t₂, _, ht₂, hsum, rfl⟩
    have heq : t₁ • a + t₂ • b - a = t₂ * (b - a) := by
      simp only [smul_eq_mul]; linarith [congr_arg (· * a) hsum]
    have hra : |t₁ • a + t₂ • b - a| ≤ |b - a| := by
      rw [heq, abs_mul, abs_of_nonneg ht₂]; exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
    exact (hlip _ a).trans (mul_le_mul_of_nonneg_left hra hM)
  have hmvt := (convex_segment a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    hφ_d hφ_b (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)
  have heq : φ b - φ a = g b - g a - deriv g a * (b - a) := by simp only [φ]; ring
  rw [heq, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt; exact hmvt.trans_eq (by rw [← sq_abs]; ring)

/-- Hilbert Riesz gradient and directional-derivative integral identity for a Nemytskii pointwise
evaluation loss `u ↦ ∫ x, lTilde (u x) x ∂μ` on `Lp ℝ 2 μ` with Lipschitz scalar derivative. -/
theorem nemytskiiLoss_calculus {lTilde : ℝ → X → ℝ} {v : Lp ℝ 2 μ}
    (hmeas : ∀ u : Lp ℝ 2 μ, AEStronglyMeasurable (fun x ↦ lTilde (u x) x) μ)
    (hint : Integrable (fun x ↦ lTilde (v x) x) μ)
    (hderiv_mem : MemLp (fun x ↦ deriv (fun r ↦ lTilde r x) (v x)) 2 μ)
    (hdiff : ∀ᵐ x ∂μ, ∀ r : ℝ, DifferentiableAt ℝ (fun s ↦ lTilde s x) r)
    (hlip : ∃ M ≥ 0, ∀ᵐ x ∂μ, ∀ r₁ r₂ : ℝ,
      |deriv (fun s ↦ lTilde s x) r₁ - deriv (fun s ↦ lTilde s x) r₂| ≤ M * |r₁ - r₂|) :
    hilbertGrad (integralLoss (fun (u : Lp ℝ 2 μ) x ↦ lTilde (u x) x) μ) v =
        hderiv_mem.toLp (fun x ↦ deriv (fun r ↦ lTilde r x) (v x)) ∧
      ∀ w : Lp ℝ 2 μ, fderiv ℝ (integralLoss (fun (u : Lp ℝ 2 μ) x ↦ lTilde (u x) x) μ) v w =
        ∫ x, deriv (fun r ↦ lTilde r x) (v x) * w x ∂μ := by
  obtain ⟨M, hM, hlip⟩ := hlip; set g := hderiv_mem.toLp fun x ↦ deriv (fun r ↦ lTilde r x) (v x)
  have hfderiv : HasFDerivAt (integralLoss (fun (u : Lp ℝ 2 μ) x ↦ lTilde (u x) x) μ)
      (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ) g) v := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hsq_o : (fun h : Lp ℝ 2 μ ↦ ‖h‖ ^ 2) =o[𝓝 0] fun h ↦ h := by
      rw [Asymptotics.isLittleO_iff]; intro c hc
      filter_upwards [Metric.ball_mem_nhds (0 : Lp ℝ 2 μ) hc] with h hh
      rw [Metric.mem_ball, dist_zero_right] at hh; rw [Real.norm_of_nonneg (sq_nonneg ‖h‖), sq]
      exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
    refine Asymptotics.IsBigO.trans_isLittleO ?_ hsq_o; rw [Asymptotics.isBigO_iff]
    refine ⟨M, Eventually.of_forall fun h ↦ ?_⟩
    have hlin_ae : (fun x ↦ ⟪g x, h x⟫_ℝ) =ᵐ[μ]
        fun x ↦ deriv (fun r ↦ lTilde r x) (v x) * ((v + h) x - v x) := by
      filter_upwards [MemLp.coeFn_toLp hderiv_mem, Lp.coeFn_add v h] with x hxg hxvh
      rw [hxg, hxvh, Pi.add_apply, add_sub_cancel_left]; simp [mul_comm]
    have hsq_ae : (fun x ↦ M * ⟪h x, h x⟫_ℝ) =ᵐ[μ] fun x ↦ M * ((v + h) x - v x) ^ 2 := by
      filter_upwards [Lp.coeFn_add v h] with x hxvh
      rw [hxvh, Pi.add_apply, add_sub_cancel_left]; simp [sq]
    have hlin_int := (L2.integrable_inner (𝕜 := ℝ) g h).congr hlin_ae
    have hsq_int := ((L2.integrable_inner (𝕜 := ℝ) h h).const_mul M).congr hsq_ae
    let rem : X → ℝ := fun x ↦
      lTilde ((v + h) x) x - lTilde (v x) x - deriv (fun r ↦ lTilde r x) (v x) * ((v + h) x - v x)
    have hrem_le : ∀ᵐ x ∂μ, ‖rem x‖ ≤ M * ((v + h) x - v x) ^ 2 := by
      filter_upwards [hdiff, hlip] with x hxd hxl
      rw [Real.norm_eq_abs]; exact abs_sub_deriv_mul_le_of_lipschitz_deriv hM hxd hxl _ _
    have hrem_int :=
      hsq_int.mono' (((hmeas (v + h)).sub (hmeas v)).sub hlin_int.aestronglyMeasurable) hrem_le
    have hvh_int : Integrable (fun x ↦ lTilde ((v + h) x) x) μ :=
      ((hrem_int.add hint).add hlin_int).congr (Eventually.of_forall fun x ↦ by dsimp [rem]; ring)
    have hsub_int : Integrable (fun x ↦ lTilde ((v + h) x) x - lTilde (v x) x) μ := hvh_int.sub hint
    have hdiff_int : integralLoss (fun (u : Lp ℝ 2 μ) x ↦ lTilde (u x) x) μ (v + h) -
        integralLoss (fun (u : Lp ℝ 2 μ) x ↦ lTilde (u x) x) μ v -
        (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ) g) h = ∫ x, rem x ∂μ := by
      rw [integralLoss_apply, integralLoss_apply, InnerProductSpace.toDual_apply_apply,
        L2.inner_def, integral_congr_ae hlin_ae, ← integral_sub hvh_int hint,
        ← integral_sub hsub_int hlin_int]
    have hsq_eq : ∫ x, M * ((v + h) x - v x) ^ 2 ∂μ = M * ‖h‖ ^ 2 := by
      rw [← integral_congr_ae hsq_ae, integral_const_mul, ← real_inner_self_eq_norm_sq,
        L2.inner_def]
    rw [hdiff_int, Real.norm_of_nonneg (sq_nonneg ‖h‖)]
    exact (norm_integral_le_integral_norm rem).trans
      ((integral_mono_ae hrem_int.norm hsq_int hrem_le).trans_eq hsq_eq)
  refine ⟨by rw [hilbertGrad_def, hfderiv.fderiv, LinearIsometryEquiv.symm_apply_apply], fun w ↦ ?_⟩
  rw [hfderiv.fderiv, InnerProductSpace.toDual_apply_apply, L2.inner_def]
  exact integral_congr_ae ((MemLp.coeFn_toLp hderiv_mem).mono fun x hx ↦ by
    change ⟪g x, w x⟫_ℝ = _; rw [hx]; simp [mul_comm])
end PointwiseAndL2Regression

/-! ### Indexed Operator-Family Quadratic Hilbert Losses -/

section OperatorFamilyLoss
variable {V X : Type*} [NormedAddCommGroup V] {p : ℕ}

/-- Pointwise quadratic operator loss `(1 / 2) * ‖Lx x v - Lx x u‖ ^ 2`. -/
noncomputable def operatorPointwiseLoss [NormedSpace ℝ V]
    (Lx : X → (V →L[ℝ] EuclideanSpace ℝ (Fin p))) (u v : V) (x : X) : ℝ :=
  (1 / 2 : ℝ) * ‖Lx x v - Lx x u‖ ^ 2
/-- Unapplied definitional unfolding of `operatorPointwiseLoss`. -/
theorem operatorPointwiseLoss_def [NormedSpace ℝ V]
    (Lx : X → (V →L[ℝ] EuclideanSpace ℝ (Fin p))) (u v : V) :
    operatorPointwiseLoss Lx u v = fun x ↦ (1 / 2 : ℝ) * ‖Lx x v - Lx x u‖ ^ 2 := by rfl
/-- Pointwise evaluation of `operatorPointwiseLoss`. -/
@[simp, grind =] theorem operatorPointwiseLoss_apply [NormedSpace ℝ V]
    (Lx : X → (V →L[ℝ] EuclideanSpace ℝ (Fin p))) (u v : V) (x : X) :
    operatorPointwiseLoss Lx u v x = (1 / 2 : ℝ) * ‖Lx x v - Lx x u‖ ^ 2 := by rfl

/-- Polarization identity `⟪v₁, v₂⟫_ℝ = ∫ x, ⟪Lx x v₁, Lx x v₂⟫_ℝ ∂μ` when
`‖v‖ ^ 2 = ∫ x, ‖Lx x v‖ ^ 2 ∂μ`. -/
theorem operatorFamily_inner_eq_integral [InnerProductSpace ℝ V] [MeasurableSpace X]
    {μ : Measure X} {Lx : X → (V →L[ℝ] EuclideanSpace ℝ (Fin p))}
    (hnorm : ∀ v : V, ‖v‖ ^ 2 = ∫ x, ‖Lx x v‖ ^ 2 ∂μ)
    (hint : ∀ v : V, Integrable (fun x ↦ ‖Lx x v‖ ^ 2) μ) (v₁ v₂ : V) :
    Integrable (fun x ↦ ⟪Lx x v₁, Lx x v₂⟫_ℝ) μ ∧ ⟪v₁, v₂⟫_ℝ = ∫ x, ⟪Lx x v₁, Lx x v₂⟫_ℝ ∂μ := by
  have hpol_pt : ∀ x : X, ⟪Lx x v₁, Lx x v₂⟫_ℝ =
      (1 / 4 : ℝ) * (‖Lx x (v₁ + v₂)‖ ^ 2 - ‖Lx x (v₁ - v₂)‖ ^ 2) := fun x ↦ by
    rw [map_add, map_sub, norm_add_sq_real, norm_sub_sq_real]; ring
  have hint_inner : Integrable (fun x ↦ ⟪Lx x v₁, Lx x v₂⟫_ℝ) μ := by
    simp_rw [hpol_pt]; exact ((hint (v₁ + v₂)).sub (hint (v₁ - v₂))).const_mul (1 / 4 : ℝ)
  have hpol_V : ⟪v₁, v₂⟫_ℝ = (1 / 4 : ℝ) * (‖v₁ + v₂‖ ^ 2 - ‖v₁ - v₂‖ ^ 2) := by
    rw [norm_add_sq_real, norm_sub_sq_real]; ring
  refine ⟨hint_inner, ?_⟩; rw [hpol_V, hnorm (v₁ + v₂), hnorm (v₁ - v₂),
    ← integral_sub (hint (v₁ + v₂)) (hint (v₁ - v₂)), ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ (hpol_pt x).symm)

/-- When `‖v‖ ^ 2 = ∫ x, ‖Lx x v‖ ^ 2 ∂μ`, `integralLoss (operatorPointwiseLoss Lx u) μ v` equals
`(1 / 2) * ‖v - u‖ ^ 2`, vanishes at `u`, and has Hilbert gradient `v - u`. -/
theorem integralLoss_operatorPointwiseLoss [InnerProductSpace ℝ V] [CompleteSpace V]
    [MeasurableSpace X] {μ : Measure X} {Lx : X → (V →L[ℝ] EuclideanSpace ℝ (Fin p))}
    (hnorm : ∀ v : V, ‖v‖ ^ 2 = ∫ x, ‖Lx x v‖ ^ 2 ∂μ) (u : V) :
    (∀ v : V, integralLoss (operatorPointwiseLoss Lx u) μ v = (1 / 2 : ℝ) * ‖v - u‖ ^ 2) ∧
      integralLoss (operatorPointwiseLoss Lx u) μ u = 0 ∧
      (∀ v : V, hilbertGrad (integralLoss (operatorPointwiseLoss Lx u) μ) v = v - u) := by
  have heq : ∀ v : V,
      integralLoss (operatorPointwiseLoss Lx u) μ v = (1 / 2 : ℝ) * ‖v - u‖ ^ 2 := fun v ↦ by
    simp only [integralLoss_apply, operatorPointwiseLoss_apply, ← map_sub]
    rw [integral_const_mul, ← hnorm (v - u)]
  refine ⟨heq, by rw [heq u]; simp, fun v ↦ ?_⟩
  have hf := (gaussNewtonMatrix_hilbert_half_norm_sq u
    (fun _ : EuclideanSpace ℝ (Fin 0) ↦ (0 : V)) 0).2.1 v
  rw [hilbertGrad_def, funext heq, hf, LinearIsometryEquiv.symm_apply_apply]

/-- Fréchet differential `∫ x, ⟪Lx x (v - u), Lx x w⟫_ℝ ∂μ` of the operator-family integral loss. -/
theorem fderiv_integralLoss_operatorPointwiseLoss_apply [InnerProductSpace ℝ V] [CompleteSpace V]
    [MeasurableSpace X] {μ : Measure X} {Lx : X → (V →L[ℝ] EuclideanSpace ℝ (Fin p))}
    (hnorm : ∀ v : V, ‖v‖ ^ 2 = ∫ x, ‖Lx x v‖ ^ 2 ∂μ)
    (hint : ∀ v : V, Integrable (fun x ↦ ‖Lx x v‖ ^ 2) μ) (u v w : V) :
    fderiv ℝ (integralLoss (operatorPointwiseLoss Lx u) μ) v w =
      ∫ x, ⟪Lx x (v - u), Lx x w⟫_ℝ ∂μ := by
  rw [← inner_hilbertGrad_left, (integralLoss_operatorPointwiseLoss hnorm u).2.2 v,
    (operatorFamily_inner_eq_integral hnorm hint (v - u) w).2]
end OperatorFamilyLoss

/-! ### $L^2_\nu$ Least-Squares Density Estimation and Elliptic Variational Energy -/

private lemma hilbertGrad_half_norm_sq_sub_dual {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] (u v : V) :
    hilbertGrad (fun w : V ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2 - InnerProductSpace.toDual ℝ V u w) v =
      v - u := by
  have h1 : HasFDerivAt (fun w : V ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) (InnerProductSpace.toDual ℝ V v) v :=
    (((hasFDerivAt_id v : HasFDerivAt id _ v).norm_sq).const_mul (1 / 2 : ℝ)).congr_fderiv
      (by ext z; simp)
  have hsub : HasFDerivAt (fun w : V ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2 - InnerProductSpace.toDual ℝ V u w)
      (InnerProductSpace.toDual ℝ V (v - u)) v := by
    rw [map_sub]; exact h1.sub (InnerProductSpace.toDual ℝ V u).hasFDerivAt
  rw [hilbertGrad_def, hsub.fderiv, LinearIsometryEquiv.symm_apply_apply]

section L2DensityEstimation
variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

/-- Least-squares density-estimation loss `(1 / 2) * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ` on `Lp ℝ 2 ν`. -/
noncomputable def l2DensityLoss (u v : Lp ℝ 2 ν) : ℝ := (1 / 2 : ℝ) * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ
/-- Unapplied definitional unfolding of `l2DensityLoss`. -/
theorem l2DensityLoss_def (u : Lp ℝ 2 ν) :
    l2DensityLoss u = fun v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ := by rfl
/-- Pointwise evaluation of `l2DensityLoss`. -/
@[simp, grind =] theorem l2DensityLoss_apply (u v : Lp ℝ 2 ν) :
    l2DensityLoss u v = (1 / 2 : ℝ) * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ := by rfl

/-- When `0 ≤ᵐ[ν] u` and `μ = ν.withDensity (ENNReal.ofReal ∘ u)`,
`l2DensityLoss u v = (1 / 2) * ‖v‖ ^ 2 - ∫ x, v x ∂μ`. -/
theorem l2DensityLoss_eq_sub_integral_withDensity {u : Lp ℝ 2 ν} (hu : ∀ᵐ x ∂ν, 0 ≤ u x)
    (v : Lp ℝ 2 ν) : l2DensityLoss u v =
      (1 / 2 : ℝ) * ‖v‖ ^ 2 - ∫ x, v x ∂(ν.withDensity fun x ↦ ENNReal.ofReal (u x)) := by
  rw [l2DensityLoss_apply, integral_withDensity_eq_integral_toReal_smul₀
    (Lp.aestronglyMeasurable u).aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), L2.inner_def]; congr 1
  exact integral_congr_ae (hu.mono fun x hux ↦ by simp [ENNReal.toReal_ofReal hux, mul_comm])

/-- The Hilbert gradient of `l2DensityLoss u` at `v` equals `v - u`. -/
theorem hilbertGrad_l2DensityLoss (u v : Lp ℝ 2 ν) : hilbertGrad (l2DensityLoss u) v = v - u := by
  rw [l2DensityLoss_def]; exact hilbertGrad_half_norm_sq_sub_dual u v

/-- The excess loss of `l2DensityLoss u` relative to `u` equals `(1 / 2) * ‖v - u‖ ^ 2`. -/
theorem excessLoss_l2DensityLoss (u v : Lp ℝ 2 ν) :
    excessLoss (l2DensityLoss u) u v = (1 / 2 : ℝ) * ‖v - u‖ ^ 2 := by
  rw [excessLoss_apply, l2DensityLoss_apply, l2DensityLoss_apply, norm_sub_sq_real,
    real_inner_self_eq_norm_sq, real_inner_comm u v]; ring
end L2DensityEstimation

section EllipticEnergy
variable {V : Type*} [NormedAddCommGroup V]

/-- Elliptic variational energy `(1 / 2) * ‖v‖ ^ 2 - f_lin v` on a normed space `V`. -/
noncomputable def ellipticEnergyLoss [NormedSpace ℝ V] (f_lin : StrongDual ℝ V) (v : V) : ℝ :=
  (1 / 2 : ℝ) * ‖v‖ ^ 2 - f_lin v
/-- Unapplied definitional unfolding of `ellipticEnergyLoss`. -/
theorem ellipticEnergyLoss_def [NormedSpace ℝ V] (f_lin : StrongDual ℝ V) :
    ellipticEnergyLoss f_lin = fun v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2 - f_lin v := by rfl
/-- Pointwise evaluation of `ellipticEnergyLoss`. -/
@[simp, grind =] theorem ellipticEnergyLoss_apply [NormedSpace ℝ V] (f_lin : StrongDual ℝ V)
    (v : V) : ellipticEnergyLoss f_lin v = (1 / 2 : ℝ) * ‖v‖ ^ 2 - f_lin v := by rfl

/-- If `u : V` solves `∀ w, ⟪u, w⟫_ℝ = f_lin w`, then `excessLoss (ellipticEnergyLoss f_lin) u v`
equals `(1 / 2) * ‖u - v‖ ^ 2` and `u` globally minimizes `ellipticEnergyLoss f_lin`. -/
theorem excessLoss_ellipticEnergyLoss [InnerProductSpace ℝ V] {f_lin : StrongDual ℝ V} {u : V}
    (hu : ∀ w : V, ⟪u, w⟫_ℝ = f_lin w) (v : V) :
    excessLoss (ellipticEnergyLoss f_lin) u v = (1 / 2 : ℝ) * ‖u - v‖ ^ 2 ∧
      IsMinOn (ellipticEnergyLoss f_lin) Set.univ u := by
  have hex : ∀ z : V, excessLoss (ellipticEnergyLoss f_lin) u z = (1 / 2 : ℝ) * ‖u - z‖ ^ 2 :=
    fun z ↦ by rw [excessLoss_apply, ellipticEnergyLoss_apply, ellipticEnergyLoss_apply, ← hu z,
      ← hu u, norm_sub_sq_real, real_inner_self_eq_norm_sq]; ring
  refine ⟨hex v, fun z _ ↦ ?_⟩
  have h0 : 0 ≤ excessLoss (ellipticEnergyLoss f_lin) u z := by rw [hex z]; positivity
  rwa [excessLoss_apply, sub_nonneg] at h0

/-- If `u : V` solves `∀ w, ⟪u, w⟫_ℝ = f_lin w` in a Hilbert space `V`, then
`hilbertGrad (ellipticEnergyLoss f_lin) v = v - u`. -/
theorem hilbertGrad_ellipticEnergyLoss [InnerProductSpace ℝ V] [CompleteSpace V]
    {f_lin : StrongDual ℝ V} {u : V} (hu : ∀ w : V, ⟪u, w⟫_ℝ = f_lin w) (v : V) :
    hilbertGrad (ellipticEnergyLoss f_lin) v = v - u := by
  have hf_eq : f_lin = InnerProductSpace.toDual ℝ V u := by ext w; exact (hu w).symm
  rw [ellipticEnergyLoss_def, hf_eq]; exact hilbertGrad_half_norm_sq_sub_dual u v
end EllipticEnergy

/-! ### Cross-Entropy Density Estimation and Kullback–Leibler Divergence -/

section CrossEntropyLoss
variable {X : Type*} [MeasurableSpace X]

/-- Cross-entropy density-estimation loss `-∫ x, Real.log (v x) ∂μ`. -/
noncomputable def crossEntropyLoss (μ : Measure X) (v : X → ℝ) : ℝ := -∫ x, Real.log (v x) ∂μ
/-- Unapplied definitional unfolding of `crossEntropyLoss`. -/
theorem crossEntropyLoss_def (μ : Measure X) :
    crossEntropyLoss μ = fun v ↦ -∫ x, Real.log (v x) ∂μ := by rfl
/-- Pointwise evaluation of `crossEntropyLoss`. -/
@[simp, grind =] theorem crossEntropyLoss_apply (μ : Measure X) (v : X → ℝ) :
    crossEntropyLoss μ v = -∫ x, Real.log (v x) ∂μ := by rfl

private lemma crossEntropyLoss_withDensity_aux {ν : Measure X} {u : X → ℝ}
    (hu_meas : AEMeasurable u ν) (hu_nonneg : ∀ᵐ x ∂ν, 0 ≤ u x) (v : X → ℝ) :
    crossEntropyLoss (ν.withDensity fun x ↦ ENNReal.ofReal (u x)) v =
      -∫ x, Real.log (v x) * u x ∂ν := by
  rw [crossEntropyLoss_apply, integral_withDensity_eq_integral_toReal_smul₀ hu_meas.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]; congr 1
  exact integral_congr_ae (hu_nonneg.mono fun x hux ↦ by simp [ENNReal.toReal_ofReal hux, mul_comm])

/-- Excess cross-entropy loss equals `∫ x, Real.log (u x / v x) * u x ∂ν` for `ν`-almost
everywhere positive densities `u, v`. -/
theorem excessLoss_crossEntropyLoss {ν : Measure X} {u v : X → ℝ} (hu_meas : AEMeasurable u ν)
    (hu_pos : ∀ᵐ x ∂ν, 0 < u x) (hv_pos : ∀ᵐ x ∂ν, 0 < v x)
    (hu_log : Integrable (fun x ↦ Real.log (u x) * u x) ν)
    (hv_log : Integrable (fun x ↦ Real.log (v x) * u x) ν) :
    excessLoss (crossEntropyLoss (ν.withDensity fun x ↦ ENNReal.ofReal (u x))) u v =
      ∫ x, Real.log (u x / v x) * u x ∂ν := by
  have hu_nn : ∀ᵐ x ∂ν, 0 ≤ u x := hu_pos.mono fun _ h ↦ h.le
  rw [excessLoss_apply, crossEntropyLoss_withDensity_aux hu_meas hu_nn v,
    crossEntropyLoss_withDensity_aux hu_meas hu_nn u, neg_sub_neg, ← integral_sub hu_log hv_log]
  exact integral_congr_ae (by
    filter_upwards [hu_pos, hv_pos] with x hux hvx; rw [Real.log_div hux.ne' hvx.ne', sub_mul])

/-- For `ν`-integrable, `ν`-almost everywhere positive densities `u, v` of equal total mass
`∫ u ∂ν = ∫ v ∂ν` (in particular probability densities `∫ u ∂ν = ∫ v ∂ν = 1`), the excess
cross-entropy loss equals `(InformationTheory.klDiv μ ν_v).toReal`. -/
theorem excessLoss_crossEntropyLoss_eq_toReal_klDiv {ν : Measure X} [SigmaFinite ν] {u v : X → ℝ}
    (hu : Integrable u ν) (hv : Integrable v ν) (hu_pos : ∀ᵐ x ∂ν, 0 < u x)
    (hv_pos : ∀ᵐ x ∂ν, 0 < v x) (hu_log : Integrable (fun x ↦ Real.log (u x) * u x) ν)
    (hv_log : Integrable (fun x ↦ Real.log (v x) * u x) ν) (hmass : ∫ x, u x ∂ν = ∫ x, v x ∂ν) :
    let μ := ν.withDensity fun x ↦ ENNReal.ofReal (u x)
    let ν_v := ν.withDensity fun x ↦ ENNReal.ofReal (v x)
    excessLoss (crossEntropyLoss μ) u v = (InformationTheory.klDiv μ ν_v).toReal := by
  intro μ ν_v
  let _ : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hu.hasFiniteIntegral
  let _ : IsFiniteMeasure ν_v := isFiniteMeasure_withDensity_ofReal hv.hasFiniteIntegral
  have hμν : μ ≪ ν := withDensity_absolutelyContinuous ν _
  have hv_ne : ∀ᵐ x ∂ν, ENNReal.ofReal (v x) ≠ 0 :=
    hv_pos.mono fun _ hx ↦ (ENNReal.ofReal_pos.mpr hx).ne'
  have hμν_v := hμν.trans (withDensity_absolutelyContinuous' hv.aemeasurable.ennreal_ofReal hv_ne)
  have h_univ : μ Set.univ = ν_v Set.univ := by
    rw [withDensity_apply _ MeasurableSet.univ, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hu (hu_pos.mono fun _ h ↦ h.le),
      ← ofReal_integral_eq_lintegral_ofReal hv (hv_pos.mono fun _ h ↦ h.le), hmass]
  rw [excessLoss_crossEntropyLoss hu.aemeasurable hu_pos hv_pos hu_log hv_log,
    InformationTheory.toReal_klDiv_of_measure_eq hμν_v h_univ]
  have hllr_ae : llr μ ν_v =ᵐ[ν] fun x ↦ Real.log (u x / v x) := by
    filter_upwards [Measure.rnDeriv_withDensity_right μ ν hv.aemeasurable.ennreal_ofReal hv_ne
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_ne_top),
      Measure.rnDeriv_withDensity_left (μ := ν) (ν := ν) hu.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_ne_top),
      ν.rnDeriv_self, hu_pos, hv_pos] with x h1 h2 h3 hux hvx
    change Real.log (μ.rnDeriv ν_v x).toReal = Real.log (u x / v x)
    rw [h1, h2, h3, mul_one, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hvx.le,
      ENNReal.toReal_ofReal hux.le, inv_mul_eq_div]
  symm; rw [integral_congr_ae (hμν.ae_le hllr_ae), integral_withDensity_eq_integral_toReal_smul₀
    hu.aemeasurable.ennreal_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (hu_pos.mono fun x hux ↦ by simp [ENNReal.toReal_ofReal hux.le, mul_comm])

/-- Gâteaux directional derivative `-∫ x, w x * (u x / v x) ∂ν` of `crossEntropyLoss` along a
perturbation `w` satisfying `|w x| ≤ c * v x` almost everywhere. -/
theorem hasDerivAt_crossEntropyLoss {ν : Measure X} {u v w : X → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hu_meas : AEMeasurable u ν) (hv_meas : AEMeasurable v ν) (hw_meas : AEMeasurable w ν)
    (hu_nonneg : ∀ᵐ x ∂ν, 0 ≤ u x) (hv_pos : ∀ᵐ x ∂ν, 0 < v x)
    (hw_dom : ∀ᵐ x ∂ν, |w x| ≤ c * v x) (hv_log : Integrable (fun x ↦ Real.log (v x) * u x) ν)
    (hw_int : Integrable (fun x ↦ w x * (u x / v x)) ν) :
    HasDerivAt (fun t : ℝ ↦ crossEntropyLoss (ν.withDensity fun x ↦ ENNReal.ofReal (u x))
      (fun x ↦ v x + t * w x)) (-∫ x, w x * (u x / v x) ∂ν) 0 := by
  let r : ℝ := 1 / (2 * (c + 1))
  have hr_pos : 0 < r := div_pos one_pos (mul_pos two_pos (by linarith))
  have hfun : (fun t : ℝ ↦ crossEntropyLoss (ν.withDensity fun x ↦ ENNReal.ofReal (u x))
        (fun x ↦ v x + t * w x)) = fun t ↦ -(∫ x, Real.log (v x + t * w x) * u x ∂ν) :=
    funext fun _ ↦ crossEntropyLoss_withDensity_aux hu_meas hu_nonneg _
  rw [hfun]; refine HasDerivAt.neg ?_
  let F : ℝ → X → ℝ := fun t x ↦ Real.log (v x + t * w x) * u x
  let F' : ℝ → X → ℝ := fun t x ↦ w x / (v x + t * w x) * u x
  have hF0 : F 0 = fun x ↦ Real.log (v x) * u x := by ext x; simp [F]
  have hF'0 : F' 0 = fun x ↦ w x * (u x / v x) := by ext x; dsimp only [F']; ring
  have hpos_ball : ∀ᵐ x ∂ν, ∀ t ∈ Metric.ball (0 : ℝ) r, (1 / 2 : ℝ) * v x ≤ v x + t * w x := by
    filter_upwards [hv_pos, hw_dom] with x hvx hwx t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    have htw : |t * w x| ≤ (1 / 2 : ℝ) * v x :=
      calc |t * w x| = |t| * |w x| := abs_mul t (w x)
        _ ≤ r * (c * v x) := mul_le_mul ht.le hwx (abs_nonneg _) hr_pos.le
        _ = (c / (2 * (c + 1))) * v x := by simp only [r]; ring
        _ ≤ (1 / 2 : ℝ) * v x := mul_le_mul_of_nonneg_right
            ((div_le_div_iff₀ (by linarith) two_pos).mpr (by linarith)) hvx.le
    linarith [neg_abs_le (t * w x)]
  have hmeas_F : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) ν := Eventually.of_forall fun t ↦
    ((hv_meas.add (hw_meas.const_mul t)).log.mul hu_meas).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂ν, ∀ t ∈ Metric.ball (0 : ℝ) r, ‖F' t x‖ ≤ 2 * ‖w x * (u x / v x)‖ := by
    filter_upwards [hpos_ball, hv_pos, hu_nonneg] with x hx_pos hvx hux t ht
    have hden_le := hx_pos t ht; have hden_pos : 0 < v x + t * w x := by linarith
    simp only [F', Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hvx, abs_of_pos hden_pos,
      abs_of_nonneg hux]
    exact (by gcongr : |w x| / (v x + t * w x) * u x ≤ |w x| / ((1 / 2 : ℝ) * v x) * u x).trans_eq
      (by ring)
  have hdiff : ∀ᵐ x ∂ν, ∀ t ∈ Metric.ball (0 : ℝ) r, HasDerivAt (F · x) (F' t x) t := by
    filter_upwards [hpos_ball, hv_pos] with x hx_pos hvx t ht
    have hden_pos : 0 < v x + t * w x := lt_of_lt_of_le (by linarith) (hx_pos t ht)
    have hlin : HasDerivAt (fun s : ℝ ↦ v x + s * w x) (w x) t := by
      simpa using ((hasDerivAt_id t).mul_const (w x)).const_add (v x)
    exact (hlin.log hden_pos.ne').mul_const (u x)
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds 0 hr_pos)
    hmeas_F (hF0 ▸ hv_log) (hF'0 ▸ hw_int.aestronglyMeasurable) hbound
    (hw_int.norm.const_mul 2) hdiff).2
  rwa [hF'0] at key

/-- When `u / v ∈ L^2_ν`, `-∫ x, w x * (u x / v x) ∂ν` equals `⟪-(u / v), w⟫_ℝ` in `Lp ℝ 2 ν`. -/
theorem inner_neg_div_eq_crossEntropyLoss_deriv {ν : Measure X} {u v : X → ℝ}
    (huv : MemLp (fun x ↦ u x / v x) 2 ν) (w : Lp ℝ 2 ν) :
    Integrable (fun x ↦ w x * (u x / v x)) ν ∧
      ⟪-(huv.toLp fun x ↦ u x / v x), w⟫_ℝ = -∫ x, w x * (u x / v x) ∂ν := by
  set q := huv.toLp fun x ↦ u x / v x
  have hq_ae : (q : X → ℝ) =ᵐ[ν] fun x ↦ u x / v x := MemLp.coeFn_toLp huv
  have hint : Integrable (fun x ↦ w x * (u x / v x)) ν := (L2.integrable_inner (𝕜 := ℝ) q w).congr
    (hq_ae.mono fun x hxq ↦ by change ⟪q x, w x⟫_ℝ = _; rw [hxq]; simp)
  refine ⟨hint, ?_⟩; rw [inner_neg_left, L2.inner_def]; congr 1
  exact integral_congr_ae (hq_ae.mono fun x hxq ↦ by change ⟪q x, w x⟫_ℝ = _; rw [hxq]; simp)
end CrossEntropyLoss

/-! ### Minimal PDE Residual Loss and Operator-Induced Manifold -/

section PDEResidualLoss
variable {V X : Type*} [MeasurableSpace X] {ν : Measure X}

/-- Minimal squared-$L^2_\nu$ PDE residual loss `v ↦ ‖A v - f‖ ^ 2` for `A : V → Lp ℝ 2 ν`. -/
noncomputable def pdeResidualLoss (A : V → Lp ℝ 2 ν) (f : Lp ℝ 2 ν) (v : V) : ℝ := ‖A v - f‖ ^ 2
/-- Unapplied definitional unfolding of `pdeResidualLoss`. -/
theorem pdeResidualLoss_def (A : V → Lp ℝ 2 ν) (f : Lp ℝ 2 ν) :
    pdeResidualLoss A f = fun v ↦ ‖A v - f‖ ^ 2 := by rfl
/-- Pointwise evaluation of `pdeResidualLoss`. -/
@[simp, grind =] theorem pdeResidualLoss_apply (A : V → Lp ℝ 2 ν) (f : Lp ℝ 2 ν) (v : V) :
    pdeResidualLoss A f v = ‖A v - f‖ ^ 2 := by rfl

/-- Integral representation `pdeResidualLoss A f v = ∫ x, (A v x - f x) ^ 2 ∂ν`. -/
theorem pdeResidualLoss_eq_integral (A : V → Lp ℝ 2 ν) (f : Lp ℝ 2 ν) (v : V) :
    pdeResidualLoss A f v = ∫ x, (A v x - f x) ^ 2 ∂ν := by
  rw [pdeResidualLoss_apply, ← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae ((Lp.coeFn_sub (A v) f).mono fun x hx ↦ by
    change ⟪(A v - f : Lp ℝ 2 ν) x, (A v - f : Lp ℝ 2 ν) x⟫_ℝ = (A v x - f x) ^ 2
    rw [hx, Pi.sub_apply, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])

/-- Any solution `u : V` of `A u = f` achieves zero residual loss and globally minimizes
`pdeResidualLoss A f` over `V`. -/
theorem isMinOn_pdeResidualLoss {A : V → Lp ℝ 2 ν} {f : Lp ℝ 2 ν} {u : V} (hAu : A u = f) :
    pdeResidualLoss A f u = 0 ∧ IsMinOn (pdeResidualLoss A f) Set.univ u := by
  have hu0 : pdeResidualLoss A f u = 0 := by simp [pdeResidualLoss_apply, hAu]
  refine ⟨hu0, fun v _ ↦ ?_⟩; change pdeResidualLoss A f u ≤ pdeResidualLoss A f v
  rw [hu0, pdeResidualLoss_apply]; exact sq_nonneg _

/-- Composing `D` with `A : V → W` yields `modelClass (A ∘ D) = A '' modelClass D`. -/
theorem modelClass_comp {d : ℕ} {W : Type*} (A : V → W) (D : EuclideanSpace ℝ (Fin d) → V) :
    modelClass (A ∘ D) = A '' modelClass D := by
  rw [modelClass_def, modelClass_def, Set.range_comp]

/-- Minimizing `pdeResidualLoss A f` over `modelClass D` at `D θStar` is equivalent to minimizing
`w ↦ ‖w - f‖ ^ 2` over `modelClass (A ∘ D)` at `A (D θStar)`. -/
theorem isMinOn_pdeResidualLoss_modelClass_iff {d : ℕ} (A : V → Lp ℝ 2 ν) (f : Lp ℝ 2 ν)
    (D : EuclideanSpace ℝ (Fin d) → V) (θStar : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (pdeResidualLoss A f) (modelClass D) (D θStar) ↔
      IsMinOn (fun w : Lp ℝ 2 ν ↦ ‖w - f‖ ^ 2) (modelClass (A ∘ D)) (A (D θStar)) := by
  simp only [isMinOn_iff, mem_modelClass_iff, forall_exists_index, forall_apply_eq_imp_iff,
    Function.comp_apply, pdeResidualLoss_apply]
end PDEResidualLoss

/-! ### Non-Vacuity Witness -/

/-- Non-vacuity witness on a non-degenerate `1`-neuron shallow neural network on `ℝ^1` (`d = 4`)
with smooth quadratic activation `σ(r) = r ^ 2`, verifying all four partial-derivative formulas. -/
theorem shallowNN_partial_deriv_witness :
    let σ : ℝ → ℝ := fun r ↦ r ^ 2; let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
    let a : Fin 1 → ℝ := fun _ ↦ 3; let b : Fin 1 → ℝ := fun _ ↦ 1
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 4)
    let θ := shallowNNParamEquiv 1 1 (A, a, b, 5)
    shallowNNMap σ θ x = 248 ∧
      tangentGen (fun θ' ↦ shallowNNMap σ θ' x) θ (shallowNNBiascIdx 1 1) = 1 ∧
      tangentGen (fun θ' ↦ shallowNNMap σ θ' x) θ (shallowNNWeightaIdx 1 1 0) = 81 ∧
      tangentGen (fun θ' ↦ shallowNNMap σ θ' x) θ (shallowNNBiasbIdx 1 1 0) = 54 ∧
      tangentGen (fun θ' ↦ shallowNNMap σ θ' x) θ (shallowNNWeightAIdx 1 1 0 0) = 216 := by
  intro σ A a b x θ; have hσ : Differentiable ℝ σ := differentiable_id.pow 2
  have hderiv : deriv σ 9 = 18 := by
    have hd : HasDerivAt σ (1 * 9 + 9 * 1) 9 := by
      simpa only [σ, sq, id_eq] using (hasDerivAt_id (9 : ℝ)).fun_mul (hasDerivAt_id (9 : ℝ))
    rw [hd.deriv]; norm_num
  refine ⟨?_, tangentGen_shallowNNMap_c hσ A a b 5 x, ?_, ?_, ?_⟩
  · simp [θ, shallowNNMap_paramEquiv, shallowNN_apply, σ, A, a, b, x]; norm_num
  · rw [tangentGen_shallowNNMap_a hσ A a b 5 0 x]; simp [σ, A, b, x]; norm_num
  · rw [tangentGen_shallowNNMap_b hσ A a b 5 0 x]
    simp only [A, a, b, x, Matrix.of_apply, Fin.sum_univ_one]; norm_num [hderiv]
  · rw [tangentGen_shallowNNMap_A hσ A a b 5 0 0 x]
    simp only [A, a, b, x, Matrix.of_apply, Fin.sum_univ_one]; norm_num [hderiv]
end Papers.arxiv_2604_15554
