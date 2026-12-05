module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boao Kong, Hengrui Zhang, Kun Yuan, "On the
   Convergence of Stochastic Gradient Descent with Perturbed Forward-Backward Passes",
   arXiv:2602.20646 (v1), https://arxiv.org/abs/2602.20646. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_20646.StochasticSetup
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Appendix A Counterexamples: Sigmoid Bias, Perturbed Quadratic GD, and Top-1 Non-Convergence

Formalizes all three counterexamples from Appendix A (`main.tex:1348–1445`) of
`arXiv:2602.20646v1` under standard Lean axioms:

* **Appendix A.1 (`main.tex:1350–1365`)**: Mean-zero symmetric two-point perturbations on
  `Real.sigmoid` yield `E[σ'(ỹ)] = σ'(a) < σ'(0)` for `a > 0`, instantiated in 1D and on a
  2-layer `OperatorChain`.
* **Appendix A.2 (`main.tex:1370–1386`)**: Persistent `O(1)` perturbations `δ ≠ 0` on
  `f(x) = x^2` drive GD `x_{t+1} = x_t - 2 γ (x_t + δ)` (`0 < γ < 1/2`) to `-δ ≠ 0`.
* **Appendix A.3 (`main.tex:1388–1445`)**: On `f₁(x, w₁) = A(x ⊙ w₁)`, `f₂(y₁, w₂) = ⟨y₁, w₂⟩²
  + ‖y₁‖² / 2` with `top1Compress`, exact GD and Momentum SGD converge to `0`, whereas with
  `top1Compress` both diverge in norm to `+∞` for any `s ≠ 0`.
-/

public section

namespace Papers.arxiv_2602_20646

open MeasureTheory Filter
open scoped Topology Matrix InnerProductSpace Matrix.Norms.Frobenius

/-! ### Appendix A.1: Zero-mean noise can lead to biased evaluated gradient -/

/-- Symmetric two-point probability measure `(1/2) δ_{-a} + (1/2) δ_a` on `ℝ`. -/
noncomputable def symmTwoPointDist (a : ℝ) : Measure ℝ :=
  ((2 : ENNReal)⁻¹ • Measure.dirac (-a)) + ((2 : ENNReal)⁻¹ • Measure.dirac a)

/-- Unapplied unfolding equation for `symmTwoPointDist`. -/
theorem symmTwoPointDist_def (a : ℝ) : symmTwoPointDist a =
    ((2 : ENNReal)⁻¹ • Measure.dirac (-a)) + ((2 : ENNReal)⁻¹ • Measure.dirac a) := by rfl

/-- `symmTwoPointDist a` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureSymmTwoPointDist (a : ℝ) :
    IsProbabilityMeasure (symmTwoPointDist a) := by
  refine ⟨?_⟩; rw [symmTwoPointDist_def]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  exact ENNReal.inv_two_add_inv_two

/-- Bochner integral with respect to `symmTwoPointDist a` averages `f (-a)` and `f a`. -/
theorem integral_symmTwoPointDist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (a : ℝ) (f : ℝ → E) :
    ∫ y, f y ∂(symmTwoPointDist a) = (1 / 2 : ℝ) • f (-a) + (1 / 2 : ℝ) • f a := by
  have ht : (2 : ENNReal)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
  rw [symmTwoPointDist_def, integral_add_measure
    ((integrable_dirac (a := -a) (by simp) (f := f)).smul_measure ht)
    ((integrable_dirac (a := a) (by simp) (f := f)).smul_measure ht),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp [ENNReal.toReal_inv]

/-- Explicit derivative formula `deriv Real.sigmoid y = σ(y) * (1 - σ(y))`. -/
theorem deriv_sigmoid_apply (y : ℝ) :
    deriv Real.sigmoid y = Real.sigmoid y * (1 - Real.sigmoid y) :=
  (Real.hasDerivAt_sigmoid y).deriv

private lemma deriv_sigmoid_neg (y : ℝ) : deriv Real.sigmoid (-y) = deriv Real.sigmoid y := by
  rw [deriv_sigmoid_apply, deriv_sigmoid_apply, Real.sigmoid_neg]; ring

/-- Peak value of the sigmoid derivative at `0`: `σ'(0) = 1 / 4`. -/
@[simp] theorem deriv_sigmoid_zero : deriv Real.sigmoid 0 = 1 / 4 := by
  rw [deriv_sigmoid_apply, Real.sigmoid_zero]; norm_num

/-- Strict peak property of `σ'` at `0`: for any `a ≠ 0`, `σ'(a) < σ'(0)`. -/
theorem deriv_sigmoid_lt_zero {a : ℝ} (ha : a ≠ 0) :
    deriv Real.sigmoid a < deriv Real.sigmoid 0 := by
  rw [deriv_sigmoid_apply, deriv_sigmoid_zero]
  have hne : Real.sigmoid a ≠ 1 / 2 := fun h ↦
    ha (Real.sigmoid_injective (by rw [h, Real.sigmoid_zero]; norm_num))
  linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]

/-- The symmetric two-point perturbation `ỹ ~ symmTwoPointDist a` has mean zero. -/
theorem integral_id_symmTwoPointDist (a : ℝ) : ∫ y, y ∂(symmTwoPointDist a) = 0 := by
  rw [integral_symmTwoPointDist]; simp only [smul_eq_mul]; ring

/-- Expected sigmoid derivative under `symmTwoPointDist a` equals `σ'(a)`. -/
theorem integral_deriv_sigmoid_symmTwoPointDist (a : ℝ) :
    ∫ y, deriv Real.sigmoid y ∂(symmTwoPointDist a) = deriv Real.sigmoid a := by
  rw [integral_symmTwoPointDist, deriv_sigmoid_neg]; simp only [smul_eq_mul]; ring

/-- For `a > 0`, `E[σ'(ỹ)] < σ'(0)` and hence `E[σ'(ỹ)] ≠ σ'(0)`. -/
theorem integral_deriv_sigmoid_symmTwoPointDist_lt {a : ℝ} (ha : 0 < a) :
    ∫ y, deriv Real.sigmoid y ∂(symmTwoPointDist a) < deriv Real.sigmoid 0 := by
  rw [integral_deriv_sigmoid_symmTwoPointDist]; exact deriv_sigmoid_lt_zero ha.ne'

/-- Concrete 2-layer `OperatorChain` with scalar sigmoid second layer `f₂(y₁, w₂) = σ(y₁)`. -/
noncomputable def sigmoidChain : OperatorChain 2 (fun _ ↦ 1) (fun _ ↦ 1) where
  op i y w := match i with
    | 0 => WithLp.toLp 2 fun _ : Fin 1 ↦ y.ofLp 0 * w.ofLp 0
    | 1 => WithLp.toLp 2 fun _ : Fin 1 ↦ Real.sigmoid (y.ofLp 0)
  reg _ := 0

/-- Unfolding equation for `sigmoidChain.op 0`. -/
@[simp] theorem sigmoidChain_op_zero (y₀ w₁ : EuclideanSpace ℝ (Fin 1)) :
    sigmoidChain.op 0 y₀ w₁ = WithLp.toLp 2 fun _ : Fin 1 ↦ y₀.ofLp 0 * w₁.ofLp 0 := by rfl

/-- Unfolding equation for `sigmoidChain.op 1`. -/
@[simp] theorem sigmoidChain_op_one (y₁ w₂ : EuclideanSpace ℝ (Fin 1)) :
    sigmoidChain.op 1 y₁ w₂ = WithLp.toLp 2 fun _ : Fin 1 ↦ Real.sigmoid (y₁.ofLp 0) := by rfl

private noncomputable def realToEuc1CLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun r := WithLp.toLp 2 fun _ : Fin 1 ↦ r
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  cont := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.continuous.comp
    (continuous_pi fun _ ↦ continuous_id)

@[simp] private lemma realToEuc1CLM_apply (r : ℝ) (i : Fin 1) :
    (realToEuc1CLM r).ofLp i = r := by rfl

/-- `partialFDeriv₁` of layer `1` of `sigmoidChain` equals `σ'(y₁ 0) • id`. -/
theorem partialFDeriv₁_sigmoidChain_one (y₁ w₂ : EuclideanSpace ℝ (Fin 1)) :
    partialFDeriv₁ sigmoidChain 1 y₁ w₂ =
      deriv Real.sigmoid (y₁.ofLp 0) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  let proj : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).toContinuousLinearMap
  have hsig : HasDerivAt Real.sigmoid (deriv Real.sigmoid (proj y₁)) (proj y₁) := by
    rw [deriv_sigmoid_apply]; exact Real.hasDerivAt_sigmoid _
  have hcomp : HasFDerivAt (fun y' ↦ sigmoidChain.op 1 y' w₂)
      (deriv Real.sigmoid (y₁.ofLp 0) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) y₁ :=
    (realToEuc1CLM.hasFDerivAt.comp y₁ (hsig.hasFDerivAt.comp y₁ proj.hasFDerivAt)).congr_fderiv
      (by ext v i; fin_cases i; simp [proj, smul_eq_mul, mul_comm])
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [partialFDeriv₁_def, hcomp.fderiv]

/-- `jacobian₁` of layer `1` of `sigmoidChain` is the `1 × 1` matrix `σ'(y₁ 0) • 1`. -/
theorem jacobian₁_sigmoidChain_one (y₁ w₂ : EuclideanSpace ℝ (Fin 1)) :
    jacobian₁ sigmoidChain 1 y₁ w₂ =
      deriv Real.sigmoid (y₁.ofLp 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [jacobian₁_def, partialFDeriv₁_sigmoidChain_one]
  ext i j; fin_cases i; fin_cases j; simp [clmToMatrix_apply, smul_eq_mul]

/-- Perturbed intermediate activation `ỹ₁(y) = pertForwardPass sigmoidChain 0 w δ 1`. -/
noncomputable def sigmoidPertState (w : WeightSpace 2 (fun _ ↦ 1)) (y : ℝ) :
    EuclideanSpace ℝ (Fin 1) :=
  pertForwardPass sigmoidChain 0 w (fun _ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ y) 1

/-- Unapplied unfolding equation for `sigmoidPertState`. -/
theorem sigmoidPertState_def (w : WeightSpace 2 (fun _ ↦ 1)) (y : ℝ) :
    sigmoidPertState w y =
      pertForwardPass sigmoidChain 0 w (fun _ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ y) 1 := by rfl

/-- `sigmoidPertState w y` simplifies to `(y)`. -/
@[simp] theorem sigmoidPertState_apply (w : WeightSpace 2 (fun _ ↦ 1)) (y : ℝ) :
    sigmoidPertState w y = WithLp.toLp 2 fun _ : Fin 1 ↦ y := by
  rw [sigmoidPertState_def, show (1 : Fin 3) = (0 : Fin 2).succ by rfl, pertForwardPass_succ,
    Fin.castSucc_zero, pertForwardPass_zero]; ext i; simp

/-- At `x = 0`, the exact intermediate state `forwardPass sigmoidChain 0 w 1` is `0`. -/
@[simp] theorem forwardPass_sigmoidChain_zero_one (w : WeightSpace 2 (fun _ ↦ 1)) :
    forwardPass sigmoidChain 0 w 1 = 0 := by
  rw [show (1 : Fin 3) = (0 : Fin 2).succ by rfl, forwardPass_succ, Fin.castSucc_zero,
    forwardPass_zero]; ext i; simp

/-- The perturbed intermediate activation `ỹ₁` has mean equal to the unperturbed `y₁ = 0`. -/
theorem integral_sigmoidPertState (a : ℝ) (w : WeightSpace 2 (fun _ ↦ 1)) :
    ∫ y, sigmoidPertState w y ∂(symmTwoPointDist a) = forwardPass sigmoidChain 0 w 1 := by
  rw [forwardPass_sigmoidChain_zero_one]; ext i; fin_cases i
  simp only [sigmoidPertState_apply]; rw [integral_symmTwoPointDist]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]; ring

/-- Bias of expected `jacobian₁` of `sigmoidChain` at layer `1` under zero-mean perturbation:
`E[jacobian₁ net 1 ỹ₁ w₂] ≠ jacobian₁ net 1 y₁ w₂` for any `a > 0`. -/
theorem integral_jacobian₁_sigmoidChain_ne {a : ℝ} (ha : 0 < a)
    (w : WeightSpace 2 (fun _ ↦ 1)) :
    ∫ y, jacobian₁ sigmoidChain 1 (sigmoidPertState w y) (w.ofLp 1) ∂(symmTwoPointDist a) ≠
      jacobian₁ sigmoidChain 1 (forwardPass sigmoidChain 0 w 1) (w.ofLp 1) := by
  rw [show (fun y ↦ jacobian₁ sigmoidChain 1 (sigmoidPertState w y) (w.ofLp 1)) =
      fun y ↦ deriv Real.sigmoid y • (1 : Matrix (Fin 1) (Fin 1) ℝ) by
        ext y i j; rw [jacobian₁_sigmoidChain_one, sigmoidPertState_apply],
    integral_smul_const, integral_deriv_sigmoid_symmTwoPointDist,
    forwardPass_sigmoidChain_zero_one, jacobian₁_sigmoidChain_one]
  intro heq; have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) heq
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, PiLp.zero_apply] at h00
  linarith [deriv_sigmoid_lt_zero ha.ne']

/-- Bias of expected `partialFDeriv₁` of `sigmoidChain` at layer `1` under zero-mean
perturbation: `E[partialFDeriv₁ net 1 ỹ₁ w₂] ≠ partialFDeriv₁ net 1 y₁ w₂` for `a > 0`. -/
theorem integral_partialFDeriv₁_sigmoidChain_ne {a : ℝ} (ha : 0 < a)
    (w : WeightSpace 2 (fun _ ↦ 1)) :
    ∫ y, partialFDeriv₁ sigmoidChain 1 (sigmoidPertState w y) (w.ofLp 1) ∂(symmTwoPointDist a) ≠
      partialFDeriv₁ sigmoidChain 1 (forwardPass sigmoidChain 0 w 1) (w.ofLp 1) := by
  rw [show (fun y ↦ partialFDeriv₁ sigmoidChain 1 (sigmoidPertState w y) (w.ofLp 1)) =
      fun y ↦ deriv Real.sigmoid y • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) by
        ext y v i; rw [partialFDeriv₁_sigmoidChain_one, sigmoidPertState_apply],
    integral_smul_const, integral_deriv_sigmoid_symmTwoPointDist,
    forwardPass_sigmoidChain_zero_one, partialFDeriv₁_sigmoidChain_one]
  intro heq
  have hv := congrArg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) ↦
    (L (WithLp.toLp 2 fun _ ↦ 1)).ofLp 0) heq
  simp only [smul_apply, ContinuousLinearMap.coe_id', id_eq, smul_eq_mul, PiLp.smul_apply,
    PiLp.zero_apply, mul_one] at hv
  linarith [deriv_sigmoid_lt_zero ha.ne']

/-! ### Appendix A.2: Non-convergence induced by frequent O(1) perturbations in forward pass -/

/-- Perturbed gradient descent iteration on `f(x) = x^2` with constant forward perturbation `δ`
and learning rate `γ`: `x_{t+1} = x_t - 2 γ (x_t + δ)`. -/
def perturbedQuadIter (γ δ x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | t + 1 => (1 - 2 * γ) * perturbedQuadIter γ δ x₀ t - 2 * γ * δ

/-- Base case `perturbedQuadIter γ δ x₀ 0 = x₀`. -/
@[simp] theorem perturbedQuadIter_zero (γ δ x₀ : ℝ) :
    perturbedQuadIter γ δ x₀ 0 = x₀ := by rfl

/-- Step recurrence `x_{t+1} = (1 - 2γ) x_t - 2γδ`. -/
@[simp] theorem perturbedQuadIter_succ (γ δ x₀ : ℝ) (t : ℕ) :
    perturbedQuadIter γ δ x₀ (t + 1) =
      (1 - 2 * γ) * perturbedQuadIter γ δ x₀ t - 2 * γ * δ := by rfl

/-- Gradient form `x_{t+1} = x_t - 2γ(x_t + δ)` (`main.tex:1380`). -/
theorem perturbedQuadIter_succ_eq (γ δ x₀ : ℝ) (t : ℕ) :
    perturbedQuadIter γ δ x₀ (t + 1) =
      perturbedQuadIter γ δ x₀ t - 2 * γ * (perturbedQuadIter γ δ x₀ t + δ) := by
  rw [perturbedQuadIter_succ]; ring

/-- Exact closed form `x_t + δ = (1 - 2γ)^t (x₀ + δ)`. -/
theorem perturbedQuadIter_add_delta (γ δ x₀ : ℝ) (t : ℕ) :
    perturbedQuadIter γ δ x₀ t + δ = (1 - 2 * γ) ^ t * (x₀ + δ) := by
  induction t with
  | zero => simp
  | succ t ih => rw [perturbedQuadIter_succ]; linear_combination (1 - 2 * γ) * ih

/-- For `0 < γ < 1/2`, `perturbedQuadIter γ δ x₀` converges to `-δ`. -/
theorem tendsto_perturbedQuadIter {γ δ x₀ : ℝ} (hγ0 : 0 < γ) (hγ : γ < 1 / 2) :
    Tendsto (perturbedQuadIter γ δ x₀) atTop (𝓝 (-δ)) := by
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0 ≤ 1 - 2 * γ) (by linarith)
  rw [show perturbedQuadIter γ δ x₀ = fun t : ℕ ↦ (1 - 2 * γ) ^ t * (x₀ + δ) - δ by
    ext t; linarith [perturbedQuadIter_add_delta γ δ x₀ t]]
  simpa using (hpow.mul_const (x₀ + δ)).sub_const δ

/-- `0` is the unique global minimizer of `x ↦ x^2`. -/
theorem sq_min_iff_eq_zero (x : ℝ) : (0 : ℝ) ^ 2 ≤ x ^ 2 ∧ (x ^ 2 = (0 : ℝ) ^ 2 ↔ x = 0) :=
  ⟨by simpa using sq_nonneg x, by simp⟩

/-- If `δ ≠ 0` and `0 < γ < 1/2`, `perturbedQuadIter` fails to converge to the minimizer `0`. -/
theorem not_tendsto_zero_perturbedQuadIter {γ δ x₀ : ℝ} (hγ0 : 0 < γ) (hγ : γ < 1 / 2)
    (hδ : δ ≠ 0) : ¬ Tendsto (perturbedQuadIter γ δ x₀) atTop (𝓝 0) := fun hzero ↦
  hδ (neg_eq_zero.mp (tendsto_nhds_unique hzero (tendsto_perturbedQuadIter hγ0 hγ)).symm)

/-! ### Appendix A.3: Non-convergence with Top-K compressor -/

/-- `2 × 2` matrix `A = [[a, b], [c, d]]` for the Appendix A.3 two-layer example. -/
def a3Mat (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; c, d]

/-- Unapplied unfolding equation for `a3Mat`. -/
theorem a3Mat_def (a b c d : ℝ) : a3Mat a b c d = !![a, b; c, d] := by rfl

/-- Entrywise values of `a3Mat a b c d`. -/
@[simp] theorem a3Mat_apply (a b c d : ℝ) (i j : Fin 2) :
    a3Mat a b c d i j = !![a, b; c, d] i j := by rfl

/-- Concrete 2-layer `OperatorChain` for Appendix A.3 (`main.tex:1398–1399`):
`f₁(x, w₁) = A(x ⊙ w₁)` and `f₂(y₁, w₂) = ⟨y₁, w₂⟩² + (1/2) ‖y₁‖²`. -/
noncomputable def a3Chain (a b c d : ℝ) : OperatorChain 2 ![2, 2, 1] ![2, 2] where
  op i y w := match i with
    | 0 => matrixToCLM (a3Mat a b c d) (WithLp.toLp 2 fun j : Fin 2 ↦ y.ofLp j * w.ofLp j)
    | 1 => WithLp.toLp 2 fun _ : Fin 1 ↦ ⟪y, w⟫_ℝ ^ 2 + (1 / 2 : ℝ) * ‖y‖ ^ 2
  reg _ := 0

/-- Unfolding equation for `a3Chain.op 0`. -/
@[simp] theorem a3Chain_op_zero (a b c d : ℝ) (x w₁ : EuclideanSpace ℝ (Fin 2)) :
    (a3Chain a b c d).op 0 x w₁ =
      matrixToCLM (a3Mat a b c d) (WithLp.toLp 2 fun j : Fin 2 ↦ x.ofLp j * w₁.ofLp j) := by rfl

/-- Unfolding equation for `a3Chain.op 1`. -/
@[simp] theorem a3Chain_op_one (a b c d : ℝ) (y₁ w₂ : EuclideanSpace ℝ (Fin 2)) :
    (a3Chain a b c d).op 1 y₁ w₂ =
      WithLp.toLp 2 fun _ : Fin 1 ↦ ⟪y₁, w₂⟫_ℝ ^ 2 + (1 / 2 : ℝ) * ‖y₁‖ ^ 2 := by rfl

private lemma hasFDerivAt_euc_inner_sq (u v : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪z, v⟫_ℝ ^ 2)
      ((2 * ⟪u, v⟫_ℝ) • innerSL ℝ v) u := by
  simpa [mul_comm] using ((innerSL ℝ v).hasFDerivAt.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ real_inner_comm v z)).pow 2

private lemma fderiv_a3Op1_w (y₁ w₂ : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun w' : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 fun _ : Fin 1 ↦ ⟪y₁, w'⟫_ℝ ^ 2 + (1 / 2 : ℝ) * ‖y₁‖ ^ 2) w₂ =
      realToEuc1CLM.comp ((2 * ⟪w₂, y₁⟫_ℝ) • innerSL ℝ y₁) :=
  ((realToEuc1CLM.hasFDerivAt.comp w₂ ((hasFDerivAt_euc_inner_sq w₂ y₁).add_const
    ((1 / 2 : ℝ) * ‖y₁‖ ^ 2))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by ext i; simp [real_inner_comm])).fderiv

private lemma fderiv_a3Op1_y (y₁ w₂ : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y' : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 fun _ : Fin 1 ↦ ⟪y', w₂⟫_ℝ ^ 2 + (1 / 2 : ℝ) * ‖y'‖ ^ 2) y₁ =
      realToEuc1CLM.comp ((2 * ⟪y₁, w₂⟫_ℝ) • innerSL ℝ w₂ + innerSL ℝ y₁) := by
  have hns : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
      (innerSL ℝ y₁) y₁ :=
    (((hasFDerivAt_id y₁).inner ℝ (hasFDerivAt_id y₁)).const_mul (1 / 2 : ℝ)).congr_fderiv
      (by ext z; simp [real_inner_comm]; ring) |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp)
  exact ((realToEuc1CLM.hasFDerivAt.comp y₁
    ((hasFDerivAt_euc_inner_sq y₁ w₂).add hns)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by ext i; simp)).fderiv

private lemma fderiv_a3Op0_w (a b c d : ℝ) (x w₁ : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun w' : EuclideanSpace ℝ (Fin 2) ↦
      matrixToCLM (a3Mat a b c d) (WithLp.toLp 2 fun j : Fin 2 ↦ x.ofLp j * w'.ofLp j)) w₁ =
      (matrixToCLM (a3Mat a b c d)).comp (matrixToCLM (Matrix.diagonal x.ofLp)) := by
  have hlin : (fun w' : EuclideanSpace ℝ (Fin 2) ↦ matrixToCLM (a3Mat a b c d)
      (WithLp.toLp 2 fun j : Fin 2 ↦ x.ofLp j * w'.ofLp j)) =
      ((matrixToCLM (a3Mat a b c d)).comp (matrixToCLM (Matrix.diagonal x.ofLp))) := by
    ext w' i; simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
    rw [matrixToCLM_apply_ofLp, matrixToCLM_apply_ofLp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [matrixToCLM_apply_ofLp]
    simp [Matrix.diagonal_apply]
  rw [hlin, ContinuousLinearMap.fderiv]

private lemma clmToMatrix_realToEuc1_innerSL (u : EuclideanSpace ℝ (Fin 2)) :
    clmToMatrix (realToEuc1CLM.comp (innerSL ℝ u)) = Matrix.of fun (_ : Fin 1) j ↦ u.ofLp j := by
  ext i j; fin_cases i; simp [clmToMatrix_apply, innerSL_apply_apply, PiLp.inner_apply]

/-- Verification of `jacobian₂` at layer `1` (`u₂ = 2 ⟨y₁, w₂⟩ y₁`, `main.tex:1404`). -/
theorem jacobian₂_a3Chain_one (a b c d : ℝ) (y₁ w₂ : EuclideanSpace ℝ (Fin 2)) :
    jacobian₂ (a3Chain a b c d) 1 y₁ w₂ =
      Matrix.of fun _ j ↦ 2 * ⟪y₁, w₂⟫_ℝ * y₁.ofLp j := by
  have hfd := (partialFDeriv₂_def (a3Chain a b c d) 1 y₁ w₂).trans (fderiv_a3Op1_w y₁ w₂)
  have h1 : clmToMatrix (realToEuc1CLM.comp ((2 * ⟪w₂, y₁⟫_ℝ) • innerSL ℝ y₁)) =
      Matrix.of fun (_ : Fin 1) j ↦ 2 * ⟪y₁, w₂⟫_ℝ * y₁.ofLp j := by
    rw [ContinuousLinearMap.comp_smul, clmToMatrix_smul, clmToMatrix_realToEuc1_innerSL]
    ext i j; simp [real_inner_comm]
  exact ((jacobian₂_def (a3Chain a b c d) 1 y₁ w₂).trans (congrArg clmToMatrix hfd)).trans h1

/-- Verification of `jacobian₁` at layer `1` (`v₁ = 2 ⟨y₁, w₂⟩ w₂ + y₁`, `main.tex:1405`). -/
theorem jacobian₁_a3Chain_one (a b c d : ℝ) (y₁ w₂ : EuclideanSpace ℝ (Fin 2)) :
    jacobian₁ (a3Chain a b c d) 1 y₁ w₂ =
      Matrix.of fun _ j ↦ 2 * ⟪y₁, w₂⟫_ℝ * w₂.ofLp j + y₁.ofLp j := by
  have hfd := (partialFDeriv₁_def (a3Chain a b c d) 1 y₁ w₂).trans (fderiv_a3Op1_y y₁ w₂)
  have h1 : clmToMatrix (realToEuc1CLM.comp ((2 * ⟪y₁, w₂⟫_ℝ) • innerSL ℝ w₂ + innerSL ℝ y₁)) =
      Matrix.of fun (_ : Fin 1) j ↦ 2 * ⟪y₁, w₂⟫_ℝ * w₂.ofLp j + y₁.ofLp j := by
    rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul, clmToMatrix_add,
      clmToMatrix_smul, clmToMatrix_realToEuc1_innerSL, clmToMatrix_realToEuc1_innerSL]
    ext i j; simp
  exact ((jacobian₁_def (a3Chain a b c d) 1 y₁ w₂).trans (congrArg clmToMatrix hfd)).trans h1

/-- Verification of `jacobian₂` at layer `0` (`[[a x₁, b x₂], [c x₁, d x₂]]`, `main.tex:1407`). -/
theorem jacobian₂_a3Chain_zero (a b c d : ℝ) (x w₁ : EuclideanSpace ℝ (Fin 2)) :
    jacobian₂ (a3Chain a b c d) 0 x w₁ = Matrix.of fun i j ↦ a3Mat a b c d i j * x.ofLp j := by
  have hfd := (partialFDeriv₂_def (a3Chain a b c d) 0 x w₁).trans (fderiv_a3Op0_w a b c d x w₁)
  have h1 : clmToMatrix ((matrixToCLM (a3Mat a b c d)).comp
      (matrixToCLM (Matrix.diagonal x.ofLp))) =
      Matrix.of fun i j ↦ a3Mat a b c d i j * x.ofLp j := by
    ext i j; rw [clmToMatrix_apply]; simp [mul_comm]
  exact ((jacobian₂_def (a3Chain a b c d) 0 x w₁).trans (congrArg clmToMatrix hfd)).trans h1

/-- Adjoint of `partialFDeriv₂ (a3Chain a b c d) 0 x w₁` equals
`[[a x₁, b x₂], [c x₁, d x₂]]ᵀ`. -/
theorem adjoint_partialFDeriv₂_a3Chain_zero (a b c d : ℝ) (x w₁ : EuclideanSpace ℝ (Fin 2)) :
    ContinuousLinearMap.adjoint (partialFDeriv₂ (a3Chain a b c d) 0 x w₁) =
      matrixToCLM (Matrix.of fun i j ↦ a3Mat a b c d i j * x.ofLp j)ᵀ := by
  have h1 := clmToMatrix_adjoint (partialFDeriv₂ (a3Chain a b c d) 0 x w₁)
  have h2 := h1.trans (congrArg Matrix.transpose
    ((jacobian₂_def (a3Chain a b c d) 0 x w₁).symm.trans (jacobian₂_a3Chain_zero a b c d x w₁)))
  exact (matrixToCLM_clmToMatrix _).symm.trans (congrArg matrixToCLM h2)

/-- Top-1 compressor `C_G : ℝ² → ℝ²` selecting a coordinate of largest magnitude
(`main.tex:1401`). -/
noncomputable def top1Compress (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if |v.ofLp 1| ≤ |v.ofLp 0| then WithLp.toLp 2 ![v.ofLp 0, 0] else WithLp.toLp 2 ![0, v.ofLp 1]

/-- Unapplied unfolding equation for `top1Compress`. -/
theorem top1Compress_def (v : EuclideanSpace ℝ (Fin 2)) : top1Compress v =
    if |v.ofLp 1| ≤ |v.ofLp 0| then WithLp.toLp 2 ![v.ofLp 0, 0]
    else WithLp.toLp 2 ![0, v.ofLp 1] := by rfl

/-- `top1Compress` when coordinate `0` dominates (`|v 1| ≤ |v 0|`). -/
theorem top1Compress_eq_left {v : EuclideanSpace ℝ (Fin 2)} (h : |v.ofLp 1| ≤ |v.ofLp 0|) :
    top1Compress v = WithLp.toLp 2 ![v.ofLp 0, 0] := by
  rw [top1Compress_def, ite_eq_left_iff.mpr fun hc ↦ absurd h hc]

/-- `top1Compress` when coordinate `1` strictly dominates (`|v 0| < |v 1|`). -/
theorem top1Compress_eq_right {v : EuclideanSpace ℝ (Fin 2)} (h : |v.ofLp 0| < |v.ofLp 1|) :
    top1Compress v = WithLp.toLp 2 ![0, v.ofLp 1] := by
  rw [top1Compress_def, ite_eq_right_iff.mpr fun hc ↦ absurd hc (not_le.mpr h)]

/-- `top1Compress` is homogeneous: `C_G(s v) = s C_G(v)` for all `s`. -/
@[simp] theorem top1Compress_smul (s : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    top1Compress (s • v) = s • top1Compress v := by
  by_cases hs : s = 0
  · subst hs; simp only [zero_smul, top1Compress_def]; split_ifs <;> ext i <;> fin_cases i <;> simp
  · rw [top1Compress_def, top1Compress_def]
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, mul_le_mul_iff_right₀ (abs_pos.mpr hs)]
    split_ifs <;> ext i <;> fin_cases i <;> simp

/-- Exact (uncompressed) GD iterate for `w₁^{(t)}` in Appendix A.3 (`main.tex:1426–1436`). -/
noncomputable def a3ExactIter (a b c d γ s : ℝ) : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![s, s]
  | t + 1 => let w := a3ExactIter a b c d γ s t
    w - γ • matrixToCLM (a3Mat a b c d)ᵀ (matrixToCLM (a3Mat a b c d) w)

/-- Base iterate `a3ExactIter a b c d γ s 0 = (s, s)`. -/
@[simp] theorem a3ExactIter_zero (a b c d γ s : ℝ) :
    a3ExactIter a b c d γ s 0 = WithLp.toLp 2 ![s, s] := by rfl

/-- Step recurrence for `a3ExactIter`. -/
@[simp] theorem a3ExactIter_succ (a b c d γ s : ℝ) (t : ℕ) :
    a3ExactIter a b c d γ s (t + 1) = a3ExactIter a b c d γ s t -
      γ • matrixToCLM (a3Mat a b c d)ᵀ
        (matrixToCLM (a3Mat a b c d) (a3ExactIter a b c d γ s t)) := by rfl

/-- Top-1 compressed GD iterate for `w₁^{(t)}` in Appendix A.3 (`main.tex:1429–1430`). -/
noncomputable def a3Top1Iter (a b c d γ s : ℝ) : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![s, s]
  | t + 1 => let w := a3Top1Iter a b c d γ s t
    w - γ • matrixToCLM (a3Mat a b c d)ᵀ (top1Compress (matrixToCLM (a3Mat a b c d) w))

/-- Base iterate `a3Top1Iter a b c d γ s 0 = (s, s)`. -/
@[simp] theorem a3Top1Iter_zero (a b c d γ s : ℝ) :
    a3Top1Iter a b c d γ s 0 = WithLp.toLp 2 ![s, s] := by rfl

/-- Step recurrence for `a3Top1Iter`. -/
@[simp] theorem a3Top1Iter_succ (a b c d γ s : ℝ) (t : ℕ) :
    a3Top1Iter a b c d γ s (t + 1) = a3Top1Iter a b c d γ s t - γ • matrixToCLM (a3Mat a b c d)ᵀ
      (top1Compress (matrixToCLM (a3Mat a b c d) (a3Top1Iter a b c d γ s t))) := by rfl

private lemma a3Mat_mulVec_coords (a b c d : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    (matrixToCLM (a3Mat a b c d) w).ofLp 0 = a * w.ofLp 0 + b * w.ofLp 1 ∧
      (matrixToCLM (a3Mat a b c d) w).ofLp 1 = c * w.ofLp 0 + d * w.ofLp 1 := by
  constructor <;> · rw [matrixToCLM_apply_ofLp]; simp [Fin.sum_univ_two]

private lemma a3Mat_transpose_mulVec_coords (a b c d : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    (matrixToCLM (a3Mat a b c d)ᵀ v).ofLp 0 = a * v.ofLp 0 + c * v.ofLp 1 ∧
      (matrixToCLM (a3Mat a b c d)ᵀ v).ofLp 1 = b * v.ofLp 0 + d * v.ofLp 1 := by
  constructor <;> · rw [matrixToCLM_apply_ofLp]; simp [Fin.sum_univ_two]

/-- Without compression (`a = -15, b = 13, c = -5, d = 9, γ = 1/10`), `w₁^{(1)} = (0, 0)`. -/
theorem a3ExactIter_one (s : ℝ) : a3ExactIter (-15) 13 (-5) 9 (1 / 10) s 1 = 0 := by
  rw [a3ExactIter_succ, a3ExactIter_zero]
  have hy := a3Mat_mulVec_coords (-15) 13 (-5) 9 (WithLp.toLp 2 ![s, s])
  have hu := a3Mat_transpose_mulVec_coords (-15) 13 (-5) 9
    (matrixToCLM (a3Mat (-15) 13 (-5) 9) (WithLp.toLp 2 ![s, s]))
  ext i; revert i; rw [Fin.forall_fin_two]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
  exact ⟨by rw [hu.1, hy.1, hy.2]; simp; ring, by rw [hu.2, hy.1, hy.2]; simp; ring⟩

/-- Without compression, `a3ExactIter` vanishes for all `t ≥ 1` and converges to `0`. -/
theorem a3ExactIter_eq_zero {t : ℕ} (ht : 1 ≤ t) (s : ℝ) :
    a3ExactIter (-15) 13 (-5) 9 (1 / 10) s t = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  induction k with
  | zero => simpa using a3ExactIter_one s
  | succ k ih => rw [show k + 1 + 1 = (k + 1) + 1 by rfl, a3ExactIter_succ, ih (by omega)]; simp

/-- Uncompressed GD converges to `0` at `a = -15, b = 13, c = -5, d = 9, γ = 1/10`. -/
theorem tendsto_a3ExactIter (s : ℝ) :
    Tendsto (a3ExactIter (-15) 13 (-5) 9 (1 / 10) s) atTop (𝓝 0) :=
  tendsto_atTop_of_eventually_const fun _ ht ↦ a3ExactIter_eq_zero ht s

/-- Scaling homogeneity of `a3Top1Iter` in the initial coefficient `s`. -/
theorem a3Top1Iter_smul (a b c d γ s : ℝ) (t : ℕ) :
    a3Top1Iter a b c d γ s t = s • a3Top1Iter a b c d γ 1 t := by
  induction t with
  | zero => ext i; fin_cases i <;> simp
  | succ t ih =>
    rw [a3Top1Iter_succ, a3Top1Iter_succ, ih, map_smul, top1Compress_smul, map_smul, smul_sub,
      smul_comm]

/-- First Top-1 GD iterate: `w₁^{(1)} = (3s, -(13/5)s)`. -/
theorem a3Top1Iter_one (s : ℝ) :
    a3Top1Iter (-15) 13 (-5) 9 (1 / 10) s 1 = WithLp.toLp 2 ![3 * s, -(13 / 5) * s] := by
  rw [a3Top1Iter_smul, a3Top1Iter_succ, a3Top1Iter_zero]
  have hy := a3Mat_mulVec_coords (-15) 13 (-5) 9 (WithLp.toLp 2 ![(1 : ℝ), 1])
  have hlt : |(matrixToCLM (a3Mat (-15) 13 (-5) 9) (WithLp.toLp 2 ![(1 : ℝ), 1])).ofLp 0| <
      |(matrixToCLM (a3Mat (-15) 13 (-5) 9) (WithLp.toLp 2 ![(1 : ℝ), 1])).ofLp 1| := by
    rw [hy.1, hy.2]; simp; norm_num
  have hu := a3Mat_transpose_mulVec_coords (-15) 13 (-5) 9 (WithLp.toLp 2
    ![0, (matrixToCLM (a3Mat (-15) 13 (-5) 9) (WithLp.toLp 2 ![(1 : ℝ), 1])).ofLp 1])
  rw [top1Compress_eq_right hlt]; ext i; revert i; rw [Fin.forall_fin_two]
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  exact ⟨by rw [hu.1, hy.2]; simp; ring, by rw [hu.2, hy.2]; simp; ring⟩

private noncomputable def a3Top1Step (w : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  w - (1 / 10 : ℝ) • matrixToCLM (a3Mat (-15) 13 (-5) 9)ᵀ
    (top1Compress (matrixToCLM (a3Mat (-15) 13 (-5) 9) w))

private lemma a3Top1_alt_step (k : ℕ) :
    let w := a3Top1Iter (-15) 13 (-5) 9 (1 / 10) 1
    let u := ((-1 : ℝ) ^ k) • w (k + 1)
    0 < u.ofLp 0 ∧ u.ofLp 1 < 0 ∧ 15 * ‖w (k + 1)‖ ≤ ‖w (k + 2)‖ := by
  have hsmul : ∀ (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)),
      c • a3Top1Step v = a3Top1Step (c • v) := fun c v ↦ by
    dsimp only [a3Top1Step]
    simp only [smul_sub, map_smul, top1Compress_smul, smul_comm c (1 / 10 : ℝ)]
  have hstep : ∀ v : EuclideanSpace ℝ (Fin 2), 0 < v.ofLp 0 → v.ofLp 1 < 0 →
      (a3Top1Step v).ofLp 0 < 0 ∧ 0 < (a3Top1Step v).ofLp 1 ∧ 15 * ‖v‖ ≤ ‖a3Top1Step v‖ := by
    intro v h0 h1; have hy := a3Mat_mulVec_coords (-15) 13 (-5) 9 v
    have hle : |(matrixToCLM (a3Mat (-15) 13 (-5) 9) v).ofLp 1| ≤
        |(matrixToCLM (a3Mat (-15) 13 (-5) 9) v).ofLp 0| := by
      rw [hy.1, hy.2, abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
    have hu := a3Mat_transpose_mulVec_coords (-15) 13 (-5) 9
      (WithLp.toLp 2 ![(matrixToCLM (a3Mat (-15) 13 (-5) 9) v).ofLp 0, 0])
    have hs0 : (a3Top1Step v).ofLp 0 = -(43 / 2 : ℝ) * v.ofLp 0 + (39 / 2) * v.ofLp 1 := by
      dsimp only [a3Top1Step]; rw [top1Compress_eq_left hle]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; rw [hu.1, hy.1]; simp; ring
    have hs1 : (a3Top1Step v).ofLp 1 = (39 / 2 : ℝ) * v.ofLp 0 - (159 / 10) * v.ofLp 1 := by
      dsimp only [a3Top1Step]; rw [top1Compress_eq_left hle]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; rw [hu.2, hy.1]; simp; ring
    refine ⟨by linarith, by linarith, ?_⟩
    rw [← sq_le_sq₀ (mul_nonneg (by norm_num) (norm_nonneg _)) (norm_nonneg _), mul_pow,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two,
      hs0, hs1]; simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)]
  have hsigns : ∀ m : ℕ,
      let u := ((-1 : ℝ) ^ m) • a3Top1Iter (-15) 13 (-5) 9 (1 / 10) 1 (m + 1)
      0 < u.ofLp 0 ∧ u.ofLp 1 < 0 := fun m ↦ by
    induction m with
    | zero =>
      have hw1 : a3Top1Iter (-15) 13 (-5) 9 (1 / 10) 1 1 = WithLp.toLp 2 ![3, -(13 / 5)] := by
        simpa using a3Top1Iter_one 1
      simp only [pow_zero, one_smul, hw1, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
    | succ m ih =>
      dsimp only at ih ⊢
      have hu : ((-1 : ℝ) ^ (m + 1)) • a3Top1Iter (-15) 13 (-5) 9 (1 / 10) 1 (m + 2) =
          -a3Top1Step (((-1 : ℝ) ^ m) • a3Top1Iter (-15) 13 (-5) 9 (1 / 10) 1 (m + 1)) := by
        rw [pow_succ, mul_neg_one, neg_smul, ← hsmul]; rfl
      have hp := hstep _ ih.1 ih.2
      rw [hu, PiLp.neg_apply, PiLp.neg_apply]; exact ⟨neg_pos.mpr hp.1, neg_lt_zero.mpr hp.2.1⟩
  have hp := hstep _ (hsigns k).1 (hsigns k).2
  have hn1 : ‖((-1 : ℝ) ^ k) • a3Top1Iter (-15) 13 (-5) 9 (1 / 10) 1 (k + 1)‖ =
      ‖a3Top1Iter (-15) 13 (-5) 9 (1 / 10) 1 (k + 1)‖ := by simp [norm_smul]
  have hn2 : ‖a3Top1Step (((-1 : ℝ) ^ k) • a3Top1Iter (-15) 13 (-5) 9 (1 / 10) 1 (k + 1))‖ =
      ‖a3Top1Iter (-15) 13 (-5) 9 (1 / 10) 1 (k + 2)‖ := by
    rw [← hsmul, norm_smul]; simp [a3Top1Step]
  exact ⟨(hsigns k).1, (hsigns k).2, by rw [hn1, hn2] at hp; exact hp.2.2⟩

/-- For `s = 1`, from `t ≥ 1` onward `a3Top1Iter` keeps alternating opposite signs and grows by a
factor of at least `15` per step. -/
theorem a3Top1Iter_one_signs_and_growth (t : ℕ) (ht : 1 ≤ t) :
    let w := a3Top1Iter (-15) 13 (-5) 9 (1 / 10) 1 t
    let w' := a3Top1Iter (-15) 13 (-5) 9 (1 / 10) 1 (t + 1)
    ((Odd t → 0 < w.ofLp 0 ∧ w.ofLp 1 < 0) ∧ (Even t → w.ofLp 0 < 0 ∧ 0 < w.ofLp 1)) ∧
      15 * ‖w‖ ≤ ‖w'‖ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have h := a3Top1_alt_step k; dsimp only at h
  refine ⟨⟨fun hod ↦ ?_, fun hev ↦ ?_⟩, h.2.2⟩
  · rw [(Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hod)).neg_one_pow, one_smul] at h
    exact ⟨h.1, h.2.1⟩
  · rw [(Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hev)).neg_one_pow, neg_one_smul,
      PiLp.neg_apply, PiLp.neg_apply] at h; exact ⟨neg_pos.mp h.1, neg_lt_zero.mp h.2.1⟩

/-- Exponential lower bound `15^(t-1) ‖w₁^{(1)}‖ ≤ ‖w₁^{(t)}‖` for Top-1 GD (`t ≥ 1`). -/
theorem norm_a3Top1Iter_ge (s : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    15 ^ (t - 1) * ‖a3Top1Iter (-15) 13 (-5) 9 (1 / 10) s 1‖ ≤
      ‖a3Top1Iter (-15) 13 (-5) 9 (1 / 10) s t‖ := by
  rw [a3Top1Iter_smul _ _ _ _ _ s t, a3Top1Iter_smul _ _ _ _ _ s 1, norm_smul, norm_smul]
  have hone : ∀ k : ℕ, 15 ^ k * ‖a3Top1Iter (-15) 13 (-5) 9 (1 / 10) 1 1‖ ≤
      ‖a3Top1Iter (-15) 13 (-5) 9 (1 / 10) 1 (k + 1)‖ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => have hk := (a3Top1_alt_step k).2.2; rw [pow_succ']; nlinarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  simp only [Nat.add_sub_cancel]; nlinarith [hone k, norm_nonneg s]

/-- With Top-1 compression and `s ≠ 0`, `‖w₁^{(t)}‖ → +∞` (`main.tex:1423, 1444`). -/
theorem tendsto_norm_a3Top1Iter {s : ℝ} (hs : s ≠ 0) :
    Tendsto (fun t ↦ ‖a3Top1Iter (-15) 13 (-5) 9 (1 / 10) s t‖) atTop atTop := by
  have hw1 : 0 < ‖a3Top1Iter (-15) 13 (-5) 9 (1 / 10) s 1‖ := by
    rw [norm_pos_iff, a3Top1Iter_one]; intro h0
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
    simp only [PiLp.zero_apply, Matrix.cons_val_zero] at hc; exact hs (by linarith)
  exact tendsto_atTop_mono' atTop (Filter.eventually_atTop.mpr ⟨1, fun _ ht ↦
    norm_a3Top1Iter_ge s ht⟩) (((tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1 : ℝ) < 15)).comp (tendsto_sub_atTop_nat 1)).atTop_mul_const hw1)

/-- Non-convergence of Top-1 GD (`a = -15, b = 13, c = -5, d = 9, γ = 1/10`) for `s ≠ 0`. -/
theorem not_tendsto_zero_a3Top1Iter {s : ℝ} (hs : s ≠ 0) :
    ¬ Tendsto (a3Top1Iter (-15) 13 (-5) 9 (1 / 10) s) atTop (𝓝 0) := fun hlim ↦
  not_tendsto_atTop_of_tendsto_nhds (by simpa using hlim.norm) (tendsto_norm_a3Top1Iter hs)

/-! ### Appendix A.3 (Momentum SGD): Exact convergence vs. Top-1 divergence -/

/-- Exact (uncompressed) Momentum SGD iterate (`main.tex:1438–1443`) with zero initial velocity
`w₁^{(-1)} = w₁^{(0)} = (s, s)`. -/
noncomputable def a3MomentumExactIter (a b c d γ β s : ℝ) : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![s, s]
  | 1 => let w₀ := WithLp.toLp 2 ![s, s]
    w₀ - γ • matrixToCLM (a3Mat a b c d)ᵀ (matrixToCLM (a3Mat a b c d) w₀)
  | t + 2 => let w₁ := a3MomentumExactIter a b c d γ β s (t + 1)
    let w₀ := a3MomentumExactIter a b c d γ β s t
    w₁ - γ • matrixToCLM (a3Mat a b c d)ᵀ (matrixToCLM (a3Mat a b c d) w₁) + β • (w₁ - w₀)

/-- Base case `a3MomentumExactIter ... 0 = (s, s)`. -/
@[simp] theorem a3MomentumExactIter_zero (a b c d γ β s : ℝ) :
    a3MomentumExactIter a b c d γ β s 0 = WithLp.toLp 2 ![s, s] := by rfl

/-- First step `a3MomentumExactIter ... 1 = w₀ - γ Aᵀ A w₀`. -/
@[simp] theorem a3MomentumExactIter_one (a b c d γ β s : ℝ) :
    a3MomentumExactIter a b c d γ β s 1 = WithLp.toLp 2 ![s, s] - γ • matrixToCLM (a3Mat a b c d)ᵀ
      (matrixToCLM (a3Mat a b c d) (WithLp.toLp 2 ![s, s])) := by rfl

/-- Two-step momentum recurrence for `a3MomentumExactIter`. -/
@[simp] theorem a3MomentumExactIter_succ_succ (a b c d γ β s : ℝ) (t : ℕ) :
    a3MomentumExactIter a b c d γ β s (t + 2) = a3MomentumExactIter a b c d γ β s (t + 1) -
      γ • matrixToCLM (a3Mat a b c d)ᵀ
        (matrixToCLM (a3Mat a b c d) (a3MomentumExactIter a b c d γ β s (t + 1))) +
      β • (a3MomentumExactIter a b c d γ β s (t + 1) -
        a3MomentumExactIter a b c d γ β s t) := by rfl

/-- Top-1 compressed Momentum SGD iterate (`main.tex:1438–1444`) with zero initial velocity
`w₁^{(-1)} = w₁^{(0)} = (s, s)`. -/
noncomputable def a3MomentumTop1Iter (a b c d γ β s : ℝ) : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![s, s]
  | 1 => let w₀ := WithLp.toLp 2 ![s, s]
    w₀ - γ • matrixToCLM (a3Mat a b c d)ᵀ (top1Compress (matrixToCLM (a3Mat a b c d) w₀))
  | t + 2 => let w₁ := a3MomentumTop1Iter a b c d γ β s (t + 1)
    let w₀ := a3MomentumTop1Iter a b c d γ β s t
    w₁ - γ • matrixToCLM (a3Mat a b c d)ᵀ
      (top1Compress (matrixToCLM (a3Mat a b c d) w₁)) + β • (w₁ - w₀)

/-- Base case `a3MomentumTop1Iter ... 0 = (s, s)`. -/
@[simp] theorem a3MomentumTop1Iter_zero (a b c d γ β s : ℝ) :
    a3MomentumTop1Iter a b c d γ β s 0 = WithLp.toLp 2 ![s, s] := by rfl

/-- First step `a3MomentumTop1Iter ... 1 = w₀ - γ Aᵀ C_G(A w₀)`. -/
@[simp] theorem a3MomentumTop1Iter_one (a b c d γ β s : ℝ) :
    a3MomentumTop1Iter a b c d γ β s 1 = WithLp.toLp 2 ![s, s] - γ • matrixToCLM (a3Mat a b c d)ᵀ
      (top1Compress (matrixToCLM (a3Mat a b c d) (WithLp.toLp 2 ![s, s]))) := by rfl

/-- Two-step momentum recurrence for `a3MomentumTop1Iter`. -/
@[simp] theorem a3MomentumTop1Iter_succ_succ (a b c d γ β s : ℝ) (t : ℕ) :
    a3MomentumTop1Iter a b c d γ β s (t + 2) = a3MomentumTop1Iter a b c d γ β s (t + 1) -
      γ • matrixToCLM (a3Mat a b c d)ᵀ
        (top1Compress (matrixToCLM (a3Mat a b c d) (a3MomentumTop1Iter a b c d γ β s (t + 1)))) +
      β • (a3MomentumTop1Iter a b c d γ β s (t + 1) -
        a3MomentumTop1Iter a b c d γ β s t) := by rfl

/-- Without compression (`a = -5, b = -4, c = -5, d = 3, γ = 1/20, β = 9/10`), Momentum SGD
converges exponentially to `0` (`main.tex:1442–1443`). -/
theorem tendsto_a3MomentumExactIter (s : ℝ) :
    Tendsto (a3MomentumExactIter (-5) (-4) (-5) 3 (1 / 20) (9 / 10) s) atTop (𝓝 0) := by
  let C : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    matrixToCLM !![-(3 / 5 : ℝ), -(1 / 4 : ℝ); -(1 / 4 : ℝ), (13 / 20 : ℝ)]
  have hC : ∀ v : EuclideanSpace ℝ (Fin 2),
      (C v).ofLp 0 = -(3 / 5 : ℝ) * v.ofLp 0 - (1 / 4) * v.ofLp 1 ∧
        (C v).ofLp 1 = -(1 / 4 : ℝ) * v.ofLp 0 + (13 / 20) * v.ofLp 1 := fun v ↦ by
    constructor <;> · rw [matrixToCLM_apply_ofLp]; simp [Fin.sum_univ_two, sub_eq_add_neg]
  let E : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := fun u v ↦
    ‖u‖ ^ 2 - ⟪u, C v⟫_ℝ + (9 / 10 : ℝ) * ‖v‖ ^ 2
  have hstep : ∀ w₁ w₀, w₁ - (1 / 20 : ℝ) • matrixToCLM (a3Mat (-5) (-4) (-5) 3)ᵀ
      (matrixToCLM (a3Mat (-5) (-4) (-5) 3) w₁) + (9 / 10 : ℝ) • (w₁ - w₀) =
      C w₁ - (9 / 10 : ℝ) • w₀ := fun w₁ w₀ ↦ by
    have hy := a3Mat_mulVec_coords (-5) (-4) (-5) 3 w₁; have hc := hC w₁
    have hu := a3Mat_transpose_mulVec_coords (-5) (-4) (-5) 3
      (matrixToCLM (a3Mat (-5) (-4) (-5) 3) w₁)
    ext i; revert i; rw [Fin.forall_fin_two]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨by rw [hu.1, hy.1, hy.2, hc.1]; ring, by rw [hu.2, hy.1, hy.2, hc.2]; ring⟩
  have hEstep : ∀ u v, E (C u - (9 / 10 : ℝ) • v) u = (9 / 10 : ℝ) * E u v := fun u v ↦ by
    have hsa : ⟪u, C v⟫_ℝ = ⟪C u, v⟫_ℝ := by
      have hu := hC u; have hv := hC v
      simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
      rw [hu.1, hu.2, hv.1, hv.2]; ring
    have h1 : ‖C u - (9 / 10 : ℝ) • v‖ ^ 2 - ⟪C u - (9 / 10 : ℝ) • v, C u⟫_ℝ =
        ⟪C u - (9 / 10 : ℝ) • v, -((9 / 10 : ℝ) • v)⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, ← inner_sub_right]; congr 1; abel
    simp only [E]; rw [h1, inner_neg_right, inner_smul_right, inner_sub_left, inner_smul_left,
      real_inner_self_eq_norm_sq, hsa]; simp only [starRingEnd_apply, star_trivial]; ring
  let w := a3MomentumExactIter (-5) (-4) (-5) 3 (1 / 20) (9 / 10) s
  have henergy : ∀ t : ℕ, E (w (t + 1)) (w t) = (9 / 10 : ℝ) ^ t * E (w 1) (w 0) := fun t ↦ by
    induction t with | zero => simp | succ t ih =>
      have hw : w (t + 2) = C (w (t + 1)) - (9 / 10 : ℝ) • w t := by
        dsimp only [w]; rw [a3MomentumExactIter_succ_succ]; exact hstep _ _
      rw [show t + 1 + 1 = t + 2 by rfl, hw, hEstep, ih]; ring
  have hcoerc : ∀ u v, (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤ E u v := fun u v ↦ by
    have hn : ‖C v‖ ≤ (9 / 10 : ℝ) * ‖v‖ := by
      have hc := hC v
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _)), mul_pow,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two,
        hc.1, hc.2]; simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (v.ofLp 0 + v.ofLp 1), sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)]
    have hle := (abs_le.mp ((abs_real_inner_le_norm u _).trans
      (mul_le_mul_of_nonneg_left hn (norm_nonneg u)))).2
    simp only [E]; nlinarith [sq_nonneg (‖u‖ - (9 / 10 : ℝ) * ‖v‖)]
  have hsq : ∀ t : ℕ, ‖w (t + 1)‖ ^ 2 ≤ 2 * (9 / 10 : ℝ) ^ t * E (w 1) (w 0) := fun t ↦ by
    linarith [hcoerc (w (t + 1)) (w t), henergy t]
  have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 9 / 10) (by norm_num)
  have hnsq := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (h0.const_mul 2).mul_const (E (w 1) (w 0))) (fun _ ↦ sq_nonneg _) hsq
  have hlim : Tendsto (fun t ↦ ‖w (t + 1)‖) atTop (𝓝 0) := by
    simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hnsq.sqrt
  exact (tendsto_add_atTop_iff_nat 1).mp (tendsto_zero_iff_norm_tendsto_zero.mpr hlim)

private noncomputable def a3MomTop1Step (w₁ w₀ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  w₁ - (1 / 20 : ℝ) • matrixToCLM (a3Mat (-5) (-4) (-5) 3)ᵀ
    (top1Compress (matrixToCLM (a3Mat (-5) (-4) (-5) 3) w₁)) + (9 / 10 : ℝ) • (w₁ - w₀)

private lemma a3MomTop1Step_smul (c : ℝ) (w₁ w₀ : EuclideanSpace ℝ (Fin 2)) :
    c • a3MomTop1Step w₁ w₀ = a3MomTop1Step (c • w₁) (c • w₀) := by
  dsimp only [a3MomTop1Step]; simp only [smul_add, smul_sub, map_smul, top1Compress_smul,
    smul_comm c (1 / 20 : ℝ), smul_comm c (9 / 10 : ℝ)]

/-- Scaling homogeneity of `a3MomentumTop1Iter` in `s`. -/
theorem a3MomentumTop1Iter_smul (a b c d γ β s : ℝ) (t : ℕ) :
    a3MomentumTop1Iter a b c d γ β s t = s • a3MomentumTop1Iter a b c d γ β 1 t := by
  induction t using Nat.strong_induction_on with | ind t ih =>
    rcases t with _ | _ | t
    · ext i; fin_cases i <;> simp
    · rw [a3MomentumTop1Iter_one, a3MomentumTop1Iter_one, show WithLp.toLp 2 ![s, s] =
        s • WithLp.toLp 2 ![(1 : ℝ), 1] by ext i; fin_cases i <;> simp, map_smul,
        top1Compress_smul, map_smul, smul_sub, smul_comm]
    · rw [a3MomentumTop1Iter_succ_succ, a3MomentumTop1Iter_succ_succ, ih (t + 1) (by omega),
        ih t (by omega)]
      simp only [smul_add, smul_sub, map_smul, top1Compress_smul, smul_comm s γ, smul_comm s β]

private lemma a3MomTop1Step_of_le {w₁ w₀ : EuclideanSpace ℝ (Fin 2)}
    (hle : |(matrixToCLM (a3Mat (-5) (-4) (-5) 3) w₁).ofLp 1| ≤
      |(matrixToCLM (a3Mat (-5) (-4) (-5) 3) w₁).ofLp 0|) :
    (a3MomTop1Step w₁ w₀).ofLp 0 = (13 / 20 : ℝ) * w₁.ofLp 0 - w₁.ofLp 1 - (9 / 10) * w₀.ofLp 0 ∧
      (a3MomTop1Step w₁ w₀).ofLp 1 =
        -w₁.ofLp 0 + (11 / 10 : ℝ) * w₁.ofLp 1 - (9 / 10) * w₀.ofLp 1 := by
  have hy := a3Mat_mulVec_coords (-5) (-4) (-5) 3 w₁
  have hu := a3Mat_transpose_mulVec_coords (-5) (-4) (-5) 3
    (WithLp.toLp 2 ![(matrixToCLM (a3Mat (-5) (-4) (-5) 3) w₁).ofLp 0, 0])
  dsimp only [a3MomTop1Step]; rw [top1Compress_eq_left hle]
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  exact ⟨by rw [hu.1, hy.1]; simp; ring, by rw [hu.2, hy.1]; simp; ring⟩

private lemma a3MomTop1Step_of_lt {w₁ w₀ : EuclideanSpace ℝ (Fin 2)}
    (hlt : |(matrixToCLM (a3Mat (-5) (-4) (-5) 3) w₁).ofLp 0| <
      |(matrixToCLM (a3Mat (-5) (-4) (-5) 3) w₁).ofLp 1|) :
    (a3MomTop1Step w₁ w₀).ofLp 0 =
        (13 / 20 : ℝ) * w₁.ofLp 0 + (3 / 4) * w₁.ofLp 1 - (9 / 10) * w₀.ofLp 0 ∧
      (a3MomTop1Step w₁ w₀).ofLp 1 =
        (3 / 4 : ℝ) * w₁.ofLp 0 + (29 / 20) * w₁.ofLp 1 - (9 / 10) * w₀.ofLp 1 := by
  have hy := a3Mat_mulVec_coords (-5) (-4) (-5) 3 w₁
  have hu := a3Mat_transpose_mulVec_coords (-5) (-4) (-5) 3
    (WithLp.toLp 2 ![0, (matrixToCLM (a3Mat (-5) (-4) (-5) 3) w₁).ofLp 1])
  dsimp only [a3MomTop1Step]; rw [top1Compress_eq_right hlt]
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  exact ⟨by rw [hu.1, hy.2]; simp; ring, by rw [hu.2, hy.2]; simp; ring⟩

private def intMomStep (st : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  let w0 := st.1; let w1 := st.2.1
  let u := if (-5 * w0 + 3 * w1).natAbs ≤ (-5 * w0 - 4 * w1).natAbs
    then (25 * w0 + 20 * w1, 20 * w0 + 16 * w1) else (25 * w0 - 15 * w1, -15 * w0 + 9 * w1)
  (38 * w0 - u.1 - 360 * st.2.2.1, 38 * w1 - u.2 - 360 * st.2.2.2, w0, w1)

private def intMomState : ℕ → ℤ × ℤ × ℤ × ℤ
  | 0 => (-25, -16, 1, 1)
  | k + 1 => intMomStep (intMomState k)

private lemma a3MomTop1_succ_step (n : ℕ) :
    a3MomentumTop1Iter (-5) (-4) (-5) 3 (1 / 20) (9 / 10) 1 (n + 2) =
      a3MomTop1Step (a3MomentumTop1Iter (-5) (-4) (-5) 3 (1 / 20) (9 / 10) 1 (n + 1))
        (a3MomentumTop1Iter (-5) (-4) (-5) 3 (1 / 20) (9 / 10) 1 n) := by
  rw [a3MomentumTop1Iter_succ_succ]; rfl

private lemma a3MomTop1_intMomState_bridge (k : ℕ) :
    let w := a3MomentumTop1Iter (-5) (-4) (-5) 3 (1 / 20) (9 / 10) 1 (k + 1)
    let wp := a3MomentumTop1Iter (-5) (-4) (-5) 3 (1 / 20) (9 / 10) 1 k
    w.ofLp 0 = ((intMomState k).1 : ℝ) / 20 ^ (k + 1) ∧
      w.ofLp 1 = ((intMomState k).2.1 : ℝ) / 20 ^ (k + 1) ∧
      wp.ofLp 0 = ((intMomState k).2.2.1 : ℝ) / 20 ^ k ∧
      wp.ofLp 1 = ((intMomState k).2.2.2 : ℝ) / 20 ^ k := by
  induction k with
  | zero =>
    let w₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    have hy := a3Mat_mulVec_coords (-5) (-4) (-5) 3 w₀
    have hle : |(matrixToCLM (a3Mat (-5) (-4) (-5) 3) w₀).ofLp 1| ≤
        |(matrixToCLM (a3Mat (-5) (-4) (-5) 3) w₀).ofLp 0| := by
      rw [hy.1, hy.2]; simp [w₀]; norm_num
    have hs := a3MomTop1Step_of_le (w₀ := w₀) hle
    have h1 : a3MomentumTop1Iter (-5) (-4) (-5) 3 (1 / 20) (9 / 10) 1 1 = a3MomTop1Step w₀ w₀ := by
      simp [a3MomTop1Step, w₀]
    simp only [Nat.zero_add, h1, a3MomentumTop1Iter_zero, intMomState, pow_one, pow_zero, div_one,
      hs.1, hs.2]; exact ⟨by simp [w₀]; norm_num, by simp [w₀]; norm_num, by simp, by simp⟩
  | succ k ih =>
    rcases ih with ⟨hw0, hw1, hwp0, hwp1⟩
    dsimp only; rw [show k + 1 + 1 = k + 2 by rfl, a3MomTop1_succ_step, intMomState]
    set w₁ := a3MomentumTop1Iter (-5) (-4) (-5) 3 (1 / 20) (9 / 10) 1 (k + 1)
    set w₀ := a3MomentumTop1Iter (-5) (-4) (-5) 3 (1 / 20) (9 / 10) 1 k
    have h20 : (0 : ℝ) < 20 ^ (k + 1) := by positivity
    have hyc := a3Mat_mulVec_coords (-5) (-4) (-5) 3 w₁
    have hiff : |(matrixToCLM (a3Mat (-5) (-4) (-5) 3) w₁).ofLp 1| ≤
        |(matrixToCLM (a3Mat (-5) (-4) (-5) 3) w₁).ofLp 0| ↔
        (-5 * (intMomState k).1 + 3 * (intMomState k).2.1).natAbs ≤
          (-5 * (intMomState k).1 - 4 * (intMomState k).2.1).natAbs := by
      rw [show (matrixToCLM (a3Mat (-5) (-4) (-5) 3) w₁).ofLp 0 =
          ((-5 * (intMomState k).1 - 4 * (intMomState k).2.1 : ℤ) : ℝ) / 20 ^ (k + 1) by
            rw [hyc.1, hw0, hw1]; push_cast; ring,
        show (matrixToCLM (a3Mat (-5) (-4) (-5) 3) w₁).ofLp 1 =
          ((-5 * (intMomState k).1 + 3 * (intMomState k).2.1 : ℤ) : ℝ) / 20 ^ (k + 1) by
            rw [hyc.2, hw0, hw1]; push_cast; ring,
        abs_div, abs_div, abs_of_pos h20, div_le_div_iff_of_pos_right h20, ← Int.cast_abs,
        ← Int.cast_abs, Int.cast_le, Int.abs_eq_natAbs, Int.abs_eq_natAbs, Int.ofNat_le]
    dsimp only [intMomStep]; split_ifs with hcmp
    · rcases a3MomTop1Step_of_le (w₀ := w₀) (hiff.mpr hcmp) with ⟨hs0, hs1⟩
      exact ⟨by rw [hs0, hw0, hw1, hwp0]; push_cast; field_simp; ring,
        by rw [hs1, hw0, hw1, hwp1]; push_cast; field_simp; ring, hw0, hw1⟩
    · rcases a3MomTop1Step_of_lt (w₀ := w₀) (not_le.mp (mt hiff.mp hcmp)) with ⟨hs0, hs1⟩
      exact ⟨by rw [hs0, hw0, hw1, hwp0]; push_cast; field_simp; ring,
        by rw [hs1, hw0, hw1, hwp1]; push_cast; field_simp; ring, hw0, hw1⟩

private def inMomCone (c : ℝ × ℝ × ℝ × ℝ) : Prop :=
  0 < c.1 ∧ 25 * (c.2.1 ^ 2 + c.2.2.1 ^ 2 + c.2.2.2 ^ 2) ≤ c.1 ^ 2

private lemma cone_linear_pos (a₀ a₁ a₂ a₃ : ℝ) (c : ℝ × ℝ × ℝ × ℝ)
    (ha₀ : 0 < a₀) (ha : a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 < 25 * a₀ ^ 2) (hc : inMomCone c) :
    0 < a₀ * c.1 + a₁ * c.2.1 + a₂ * c.2.2.1 + a₃ * c.2.2.2 := by
  have hcs : (a₁ * c.2.1 + a₂ * c.2.2.1 + a₃ * c.2.2.2) ^ 2 ≤
      (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) * (c.2.1 ^ 2 + c.2.2.1 ^ 2 + c.2.2.2 ^ 2) := by
    nlinarith [sq_nonneg (a₁ * c.2.2.1 - a₂ * c.2.1), sq_nonneg (a₁ * c.2.2.2 - a₃ * c.2.1),
      sq_nonneg (a₂ * c.2.2.2 - a₃ * c.2.2.1)]
  have h1 := mul_lt_mul_of_pos_right ha (sq_pos_of_pos hc.1)
  nlinarith [hc.2, sq_nonneg a₁, sq_nonneg a₂, sq_nonneg a₃, mul_pos ha₀ hc.1]

private noncomputable def momCoords (z : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  ((-1408 / 1755 : ℝ) * z.1 + (-1448 / 1755) * z.2.1 + (160 / 351) * z.2.2.1 +
      (-20 / 351) * z.2.2.2, (2 / 5 : ℝ) * z.1 + (12 / 5) * z.2.1,
    (-502 / 1755 : ℝ) * z.1 + (-2012 / 1755) * z.2.1 + (-980 / 351) * z.2.2.1 +
      (1000 / 351) * z.2.2.2,
    (932 / 585 : ℝ) * z.1 + (892 / 585) * z.2.1 + (160 / 117) * z.2.2.1 + (-20 / 117) * z.2.2.2)

private noncomputable def momVec (c : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  ((-9 / 10 : ℝ) * c.1 + (-1 / 2) * c.2.1 + (3 / 10) * c.2.2.2,
    (3 / 20 : ℝ) * c.1 + (1 / 2) * c.2.1 + (-1 / 20) * c.2.2.2,
    c.1 + (1 / 20 : ℝ) * c.2.1 + (1 / 20) * c.2.2.1 + (1 / 2) * c.2.2.2,
    (19 / 20 : ℝ) * c.1 + (1 / 5) * c.2.1 + (2 / 5) * c.2.2.1 + (1 / 2) * c.2.2.2)

private noncomputable def momStepTwo (c : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  ((200039 / 146250 : ℝ) * c.1 + (2969 / 219375) * c.2.1 + (-197 / 8125) * c.2.2.1 +
      (-2471 / 438750) * c.2.2.2, (57 / 20000 : ℝ) * c.1 + (5299 / 10000) * c.2.1 +
      (7101 / 10000) * c.2.2.1 + (809 / 20000) * c.2.2.2, (53231 / 2340000 : ℝ) * c.1 +
      (-2445049 / 3510000) * c.2.1 + (76987 / 130000) * c.2.2.1 + (-27059 / 7020000) * c.2.2.2,
    (2677 / 390000 : ℝ) * c.1 + (-11933 / 585000) * c.2.1 + (537 / 65000) * c.2.2.1 +
      (693347 / 1170000) * c.2.2.2)

private lemma momStepTwo_cone_step (c : ℝ × ℝ × ℝ × ℝ) (hc : inMomCone c) :
    inMomCone (momStepTwo c) ∧ (5 / 4 : ℝ) * c.1 ≤ (momStepTwo c).1 := by
  have hc0 : (5 / 4 : ℝ) * c.1 ≤ (momStepTwo c).1 := by
    have hlin := cone_linear_pos (200039 / 146250 - 5 / 4) (2969 / 219375) (-197 / 8125)
      (-2471 / 438750) c (by norm_num) (by norm_num) hc; dsimp only [momStepTwo]; linarith
  have hsub : (momStepTwo c).2.1 ^ 2 + (momStepTwo c).2.2.1 ^ 2 + (momStepTwo c).2.2.2 ^ 2 ≤
      (1 / 100 : ℝ) * c.1 ^ 2 + (99 / 100) * (c.2.1 ^ 2 + c.2.2.1 ^ 2 + c.2.2.2 ^ 2) := by
    dsimp only [momStepTwo]
    nlinarith [sq_nonneg (c.1 / 2 + 2 * c.2.1), sq_nonneg (c.1 / 2 - 2 * c.2.2.1),
      sq_nonneg (c.1 / 2 - 2 * c.2.2.2), sq_nonneg (c.2.1 + c.2.2.1), sq_nonneg (c.2.1 - c.2.2.2),
      sq_nonneg (c.2.2.1 - c.2.2.2), sq_nonneg c.1, sq_nonneg c.2.1, sq_nonneg c.2.2.1,
      sq_nonneg c.2.2.2]
  exact ⟨⟨by linarith [hc.1], by nlinarith [hc.1, hc.2, hc0, sq_nonneg c.1]⟩, hc0⟩

private lemma momCone_step_pair (w₁ w₀ : EuclideanSpace ℝ (Fin 2)) (c : ℝ × ℝ × ℝ × ℝ)
    (hc : inMomCone c) (hz : w₁.ofLp 0 = (momVec c).1 ∧ w₁.ofLp 1 = (momVec c).2.1 ∧
      w₀.ofLp 0 = (momVec c).2.2.1 ∧ w₀.ofLp 1 = (momVec c).2.2.2) :
    let w₂ := a3MomTop1Step w₁ w₀; let w₃ := a3MomTop1Step w₂ w₁
    (-w₃.ofLp 0 = (momVec (momStepTwo c)).1 ∧ -w₃.ofLp 1 = (momVec (momStepTwo c)).2.1 ∧
      -w₂.ofLp 0 = (momVec (momStepTwo c)).2.2.1 ∧ -w₂.ofLp 1 = (momVec (momStepTwo c)).2.2.2) ∧
      (1 / 2 : ℝ) * c.1 ≤ ‖w₁‖ ∧ (1 / 2 : ℝ) * c.1 ≤ ‖w₂‖ := by
  rcases hz with ⟨hz0, hz1, hz2, hz3⟩; have hyc1 := a3Mat_mulVec_coords (-5) (-4) (-5) 3 w₁
  have hy1_cmp : |(matrixToCLM (a3Mat (-5) (-4) (-5) 3) w₁).ofLp 0| <
      |(matrixToCLM (a3Mat (-5) (-4) (-5) 3) w₁).ofLp 1| := by
    have hd := cone_linear_pos (21 / 20) (7 / 2) 0 (-7 / 20) c (by norm_num) (by norm_num) hc
    have hs := cone_linear_pos (177 / 20) (9 / 2) 0 (-59 / 20) c (by norm_num) (by norm_num) hc
    rw [hyc1.1, hyc1.2, hz0, hz1]; simp only [momVec]
    exact (abs_lt.mpr ⟨by linarith, by linarith⟩).trans_le (le_abs_self _)
  rcases a3MomTop1Step_of_lt hy1_cmp with ⟨hw20, hw21⟩; let w₂ := a3MomTop1Step w₁ w₀
  have hyc2 := a3Mat_mulVec_coords (-5) (-4) (-5) 3 w₂
  have hy2_cmp : |(matrixToCLM (a3Mat (-5) (-4) (-5) 3) w₂).ofLp 1| ≤
      |(matrixToCLM (a3Mat (-5) (-4) (-5) 3) w₂).ofLp 0| := by
    have hd := cone_linear_pos (147 / 16) (-119 / 100) (63 / 25) (833 / 400) c
      (by norm_num) (by norm_num) hc
    have hs := cone_linear_pos (1203 / 80) (-11 / 50) (81 / 100) (1289 / 400) c
      (by norm_num) (by norm_num) hc
    rw [hyc2.1, hyc2.2, hw20, hw21, hz0, hz1, hz2, hz3]; simp only [momVec]
    exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans (le_abs_self _)
  rcases a3MomTop1Step_of_le (w₀ := w₁) hy2_cmp with ⟨hw30, hw31⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [w₂, hw30, hw20, hw21, hz0, hz1, hz2, hz3, momVec, momStepTwo]; ring
  · simp only [w₂, hw31, hw20, hw21, hz0, hz1, hz2, hz3, momVec, momStepTwo]; ring
  · simp only [hw20, hz0, hz1, hz2, momVec, momStepTwo]; ring
  · simp only [hw21, hz0, hz1, hz3, momVec, momStepTwo]; ring
  · have hp := cone_linear_pos (2 / 5) (1 / 2) 0 (-3 / 10) c (by norm_num) (by norm_num) hc
    exact (le_trans (by rw [hz0, momVec]; linarith) (neg_le_abs (w₁.ofLp 0))).trans
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w₁ 0)
  · have hp := cone_linear_pos (349 / 400) (-1 / 200) (9 / 200) (117 / 400) c
      (by norm_num) (by norm_num) hc
    exact (le_trans (by rw [hw20, hz0, hz1, hz2, momVec]; linarith)
      (neg_le_abs (w₂.ofLp 0))).trans
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w₂ 0)

private lemma intMomState_25_in_cone :
    let st := intMomState 25
    let z26 : ℝ × ℝ × ℝ × ℝ := (-((st.1 : ℝ) / 20 ^ 26),
      -((st.2.1 : ℝ) / 20 ^ 26), -((st.2.2.1 : ℝ) / 20 ^ 25), -((st.2.2.2 : ℝ) / 20 ^ 25))
    inMomCone (momCoords z26) ∧ (1 : ℝ) ≤ (momCoords z26).1 := by
  have heq : ∀ k : ℕ, intMomState k = intMomStep^[k] (-25, -16, 1, 1) := fun k ↦ by
    induction k with | zero => rfl | succ k ih => rw [intMomState, ih, Function.iterate_succ_apply']
  have h1 : intMomStep^[8] (-25, -16, 1, 1) =
      (-551484772345, -338787817876, 1119456715, 6015565372) := by decide
  have h2 : intMomStep^[8] (-551484772345, -338787817876, 1119456715, 6015565372) =
      (-12738120413011832116755, -12017152921772898079713,
        -752130344456330390325, 405952076527939953738) := by decide
  have h3 : intMomStep^[9] (-12738120413011832116755, -12017152921772898079713,
        -752130344456330390325, 405952076527939953738) =
      (19667718259090111726083776027993445, -2344321368091120560759434654514666,
        -1168588696013465472031444054444755, -1158878390819423050905088541666913) := by decide
  have hval : intMomState 25 =
      (19667718259090111726083776027993445, -2344321368091120560759434654514666,
        -1168588696013465472031444054444755, -1158878390819423050905088541666913) := by
    rw [heq, show (25 : ℕ) = 9 + 8 + 8 by rfl]
    simp only [Function.iterate_add_apply, h1, h2, h3]
  dsimp only; let st := intMomState 25
  let L0 : ℤ := 1408 * st.1 + 1448 * st.2.1 - 16000 * st.2.2.1 + 2000 * st.2.2.2
  let L1 : ℤ := -702 * st.1 - 4212 * st.2.1
  let L2 : ℤ := 502 * st.1 + 2012 * st.2.1 + 98000 * st.2.2.1 - 100000 * st.2.2.2
  let L3 : ℤ := -2796 * st.1 - 2676 * st.2.1 - 48000 * st.2.2.1 + 6000 * st.2.2.2
  have hdec : 1755 * (20 : ℤ) ^ 26 ≤ L0 ∧ 25 * (L1 ^ 2 + L2 ^ 2 + L3 ^ 2) ≤ L0 ^ 2 := by
    dsimp only [L0, L1, L2, L3, st]; rw [hval]; decide
  have h0 : (1755 : ℝ) * 20 ^ 26 ≤ L0 := by exact_mod_cast hdec.1
  have hq : 25 * ((L1 : ℝ) ^ 2 + (L2 : ℝ) ^ 2 + (L3 : ℝ) ^ 2) ≤ (L0 : ℝ) ^ 2 := by
    exact_mod_cast hdec.2
  have hD : (0 : ℝ) < 1755 * 20 ^ 26 := by positivity
  rw [show momCoords (-((st.1 : ℝ) / 20 ^ 26), -((st.2.1 : ℝ) / 20 ^ 26),
      -((st.2.2.1 : ℝ) / 20 ^ 25), -((st.2.2.2 : ℝ) / 20 ^ 25)) =
      ((L0 : ℝ) / (1755 * 20 ^ 26), (L1 : ℝ) / (1755 * 20 ^ 26),
        (L2 : ℝ) / (1755 * 20 ^ 26), (L3 : ℝ) / (1755 * 20 ^ 26)) by
      simp only [momCoords, L0, L1, L2, L3]; ext <;> (push_cast; ring)]
  refine ⟨⟨by positivity, ?_⟩, (one_le_div hD).mpr h0⟩; field_simp; exact hq

private lemma a3MomTop1_cone_inv (k : ℕ) :
    let w := a3MomentumTop1Iter (-5) (-4) (-5) 3 (1 / 20) (9 / 10) 1
    let u₁ := ((-1 : ℝ) ^ (k + 1)) • w (26 + 2 * k)
    let u₀ := ((-1 : ℝ) ^ (k + 1)) • w (25 + 2 * k)
    ∃ c : ℝ × ℝ × ℝ × ℝ, inMomCone c ∧ (5 / 4 : ℝ) ^ k ≤ c.1 ∧
      u₁.ofLp 0 = (momVec c).1 ∧ u₁.ofLp 1 = (momVec c).2.1 ∧
      u₀.ofLp 0 = (momVec c).2.2.1 ∧ u₀.ofLp 1 = (momVec c).2.2.2 := by
  dsimp only; induction k with
  | zero =>
    have hbr := a3MomTop1_intMomState_bridge 25; dsimp only at hbr
    rcases intMomState_25_in_cone with ⟨hcone, hone⟩
    refine ⟨_, hcone, by simpa using hone, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    · simp only [Nat.zero_add, pow_one, neg_one_smul, PiLp.neg_apply, hbr.1, hbr.2.1, hbr.2.2.1,
        hbr.2.2.2, momVec, momCoords]; ring
  | succ k ih =>
    rcases ih with ⟨c, hc, hpow, hz0, hz1, hz2, hz3⟩
    let w := a3MomentumTop1Iter (-5) (-4) (-5) 3 (1 / 20) (9 / 10) 1
    let u₁ := ((-1 : ℝ) ^ (k + 1)) • w (26 + 2 * k)
    let u₀ := ((-1 : ℝ) ^ (k + 1)) • w (25 + 2 * k)
    have hstep := momCone_step_pair u₁ u₀ c hc ⟨hz0, hz1, hz2, hz3⟩
    have hinv := momStepTwo_cone_step c hc
    have hw2 : ((-1 : ℝ) ^ (k + 1)) • w (27 + 2 * k) = a3MomTop1Step u₁ u₀ := by
      dsimp only [w, u₁, u₀]
      rw [show 27 + 2 * k = (25 + 2 * k) + 2 by omega, a3MomTop1_succ_step,
        show 25 + 2 * k + 1 = 26 + 2 * k by omega, a3MomTop1Step_smul]
    have hw3 : ((-1 : ℝ) ^ (k + 1)) • w (28 + 2 * k) =
        a3MomTop1Step (a3MomTop1Step u₁ u₀) u₁ := by
      dsimp only [w, u₁, u₀]
      rw [show 28 + 2 * k = (26 + 2 * k) + 2 by omega, a3MomTop1_succ_step,
        show 26 + 2 * k + 1 = 27 + 2 * k by omega, a3MomTop1Step_smul, hw2]
    have hsgn : ∀ n, ((-1 : ℝ) ^ (k + 1 + 1)) • w n = -(((-1 : ℝ) ^ (k + 1)) • w n) := fun n ↦ by
      rw [pow_succ, mul_neg_one, neg_smul]
    refine ⟨momStepTwo c, hinv.1, by rw [pow_succ']; nlinarith [hinv.2], ?_⟩
    rw [show 26 + 2 * (k + 1) = 28 + 2 * k by omega,
      show 25 + 2 * (k + 1) = 27 + 2 * k by omega, hsgn, hsgn, hw3, hw2]
    simpa [PiLp.neg_apply] using hstep.1

/-- Exponential lower bound `(1/2) |s| (5/4)^((t-26)/2) ≤ ‖a3MomentumTop1Iter ... s t‖` for
all `t ≥ 26` (`a = -5, b = -4, c = -5, d = 3, γ = 1/20, β = 9/10`). -/
theorem norm_a3MomentumTop1Iter_ge (s : ℝ) {t : ℕ} (ht : 26 ≤ t) :
    (1 / 2 : ℝ) * |s| * (5 / 4 : ℝ) ^ ((t - 26) / 2) ≤
      ‖a3MomentumTop1Iter (-5) (-4) (-5) 3 (1 / 20) (9 / 10) s t‖ := by
  rw [a3MomentumTop1Iter_smul, norm_smul, Real.norm_eq_abs]
  have hone : (1 / 2 : ℝ) * (5 / 4 : ℝ) ^ ((t - 26) / 2) ≤
      ‖a3MomentumTop1Iter (-5) (-4) (-5) 3 (1 / 20) (9 / 10) 1 t‖ := by
    let k := (t - 26) / 2; let w := a3MomentumTop1Iter (-5) (-4) (-5) 3 (1 / 20) (9 / 10) 1
    rcases a3MomTop1_cone_inv k with ⟨c, hc, hpow, hz0, hz1, hz2, hz3⟩
    have hstep := momCone_step_pair (((-1 : ℝ) ^ (k + 1)) • w (26 + 2 * k))
      (((-1 : ℝ) ^ (k + 1)) • w (25 + 2 * k)) c hc ⟨hz0, hz1, hz2, hz3⟩
    have hnorm : ∀ n, ‖((-1 : ℝ) ^ (k + 1)) • w n‖ = ‖w n‖ := fun n ↦ by simp [norm_smul]
    have hhalf : (1 / 2 : ℝ) * c.1 ≤ ‖w t‖ := by
      rcases Nat.even_or_odd (t - 26) with ⟨m, hm⟩ | ⟨m, hm⟩
      · rw [show t = 26 + 2 * k by dsimp only [k]; omega, ← hnorm]; exact hstep.2.1
      · have hw2 : ((-1 : ℝ) ^ (k + 1)) • w (27 + 2 * k) =
            a3MomTop1Step (((-1 : ℝ) ^ (k + 1)) • w (26 + 2 * k))
              (((-1 : ℝ) ^ (k + 1)) • w (25 + 2 * k)) := by
          dsimp only [w]; rw [show 27 + 2 * k = (25 + 2 * k) + 2 by omega, a3MomTop1_succ_step,
            show 25 + 2 * k + 1 = 26 + 2 * k by omega, a3MomTop1Step_smul]
        rw [show t = 27 + 2 * k by dsimp only [k]; omega, ← hnorm, hw2]; exact hstep.2.2
    nlinarith
  nlinarith [abs_nonneg s]

/-- With Top-1 compression and `s ≠ 0`, Momentum SGD diverges in norm (`‖w₁^{(t)}‖ → +∞`,
`main.tex:1423, 1444`). -/
theorem tendsto_norm_a3MomentumTop1Iter {s : ℝ} (hs : s ≠ 0) :
    Tendsto (fun t ↦ ‖a3MomentumTop1Iter (-5) (-4) (-5) 3 (1 / 20) (9 / 10) s t‖)
      atTop atTop := by
  have hs_pos : 0 < (1 / 2 : ℝ) * |s| := mul_pos (by norm_num) (abs_pos.mpr hs)
  have hdiv : Tendsto (fun t : ℕ ↦ (t - 26) / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨26 + 2 * b, fun t ht ↦ by omega⟩
  exact tendsto_atTop_mono' atTop (Filter.eventually_atTop.mpr ⟨26, fun _ ht ↦
    norm_a3MomentumTop1Iter_ge s ht⟩) (((tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1 : ℝ) < 5 / 4)).comp hdiv).const_mul_atTop hs_pos)

/-- Non-convergence of Top-1 Momentum SGD (`a = -5, b = -4, c = -5, d = 3, γ = 1/20, β = 9/10`)
for any `s ≠ 0`. -/
theorem not_tendsto_zero_a3MomentumTop1Iter {s : ℝ} (hs : s ≠ 0) :
    ¬ Tendsto (a3MomentumTop1Iter (-5) (-4) (-5) 3 (1 / 20) (9 / 10) s) atTop (𝓝 0) :=
  fun hlim ↦
    not_tendsto_atTop_of_tendsto_nhds (by simpa using hlim.norm)
      (tendsto_norm_a3MomentumTop1Iter hs)

end Papers.arxiv_2602_20646
