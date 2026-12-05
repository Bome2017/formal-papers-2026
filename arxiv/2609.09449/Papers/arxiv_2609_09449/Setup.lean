module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shucheng Kang, Heng Yang, "Afterimage Slow
   Regions in First-Order Methods for Linear Conic Programming", arXiv:2609.09449v1,
   https://arxiv.org/abs/2609.09449v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.Duality
public import PaperLib.Optimization.MonotoneOperator.Perturbation
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic

/-!
# Conic-LP Parameter Space, Standing Assumptions, and Slow Region Foundations

Foundational definitions, geometric norm structures, Karush–Kuhn–Tucker (KKT) characterizations,
standing fixed-point assumptions, partial superposition principles, and slow region family APIs
for parameterized first-order methods on linear conic programming (`arXiv:2609.09449v1`), proved
under standard Lean axioms:

1. **Conic-LP parameter space (`ConicLPParam X Y`)**: finite-dimensional real Hilbert product
   $\mathcal{D} = \mathcal{L}(\mathcal{X}, \mathcal{Y}) \times \mathcal{Y} \times \mathcal{X}$
   equipped with the Hilbert–Schmidt Euclidean norm
   $\|\theta\|_{\mathcal{D}}^2 =
   \|A\|_{\mathrm{HS}}^2 + \|b\|_{\mathcal{Y}}^2 + \|c\|_{\mathcal{X}}^2$,
   continuous linear coordinate projections, and componentwise filter convergence.
2. **Conic-LP KKT points and solvable parameter domain**: `IsKKTPoint`, `kktSet`, `kktDomain`,
   and equivalence with primal–dual conic optimality and zero duality gap.
3. **Residual fields, nonnegative affine moduli, standing assumptions, and partial superposition**:
   `residualMap`, `IsNonnegAffineModulus`, `StandingAssumptions`, uniform bounded-set residual
   perturbation bounds, `HasUniformResidualLip`, and `HasConstantResidualDiff`.
4. **Center/petal parameter families and slow region families**: `IsCenterFamily`, `IsPetalFamily`,
   `srRatioSet`, `vanishingModulus`, `IsSlowRegionFamily`, majorant slow-region criteria, and the
   inverse vanishing-modulus lower bound on local error-bound constants.

## Main declarations

- Parameter space: `ConicLPParam`, `ConicLPParam.norm_sq`, `ConicLPParam.norm_eq_sqrt`,
  `ConicLPParam.dist_sq`, `ConicLPParam.hilbertSchmidtNorm_op_le_norm`,
  `ConicLPParam.op_norm_le_norm`, `ConicLPParam.norm_rhs_le_norm`,
  `ConicLPParam.norm_cost_le_norm`, `ConicLPParam.opCLM`, `ConicLPParam.rhsCLM`,
  `ConicLPParam.costCLM`, `ConicLPParam.tendsto_iff`.
- Conic-LP KKT theory: `IsKKTPoint`, `kktSet`, `kktDomain`,
  `IsKKTPoint.primalFeasible`, `IsKKTPoint.dualFeasible`, `IsKKTPoint.inner_cost_eq_inner_rhs`,
  `IsKKTPoint.isPrimalOptimal`, `IsKKTPoint.isDualOptimal`,
  `isKKTPoint_iff_isPrimalOptimal_and_isDualOptimal`,
  `mem_kktDomain_iff_exists_primal_dual_optimal`.
- Residual fields & standing assumptions: `residualMap`, `IsNonnegAffineModulus`,
  `StandingAssumptions`, `StandingAssumptions.sSup_norm_residualMap_sub_le`,
  `HasUniformResidualLip`, `HasConstantResidualDiff`,
  `HasConstantResidualDiff.exists_hasUniformResidualLip`.
- Center/petal & slow region families: `IsCenterFamily`, `IsCenterFamily.of_isClosed`,
  `IsPetalFamily`, `isPetalFamily_const`, `srRatioSet`, `vanishingModulus`,
  `IsSlowRegionFamily`, `norm_residualMap_le_vanishingModulus_mul_infDist`,
  `vanishingModulus_le_of_forall_le`, `isSlowRegionFamily_of_majorant`,
  `inv_vanishingModulus_le_errorBound`.

## Source correspondence

Anchored to `sections/introduction.tex` and
`sections/afterimage.tex`:
- `\label{eq:intro:conic-lp-primal}`, `\label{eq:asr:kkt}`:
  `ConicLPParam`, `IsKKTPoint`, `kktSet`, `kktDomain`, `IsKKTPoint.isPrimalOptimal`,
  `IsKKTPoint.isDualOptimal`, `IsKKTPoint.inner_cost_eq_inner_rhs`,
  `isKKTPoint_iff_isPrimalOptimal_and_isDualOptimal`,
  `mem_kktDomain_iff_exists_primal_dual_optimal`.
- `\label{ass:asr:T}`, `\label{eq:asr:ass-lip-param}`:
  `residualMap`, `IsNonnegAffineModulus`, `StandingAssumptions`,
  `StandingAssumptions.norm_residualMap_sub_le`,
  `StandingAssumptions.sSup_norm_residualMap_sub_le`.
- `\label{eq:asr:ass-lip-strong}`, `\label{eq:asr:ass-const-field}`:
  `HasUniformResidualLip`, `HasConstantResidualDiff`,
  `HasConstantResidualDiff.exists_hasUniformResidualLip`.
- `\label{eq:asr:center-petal-family}`: `IsCenterFamily`, `IsCenterFamily.of_isClosed`,
  `IsPetalFamily`, `isPetalFamily_const`.
- `\label{def:asr:sr-def}`, `\label{eq:asr:sr-def}`: `srRatioSet`, `vanishingModulus`,
  `IsSlowRegionFamily`, `norm_residualMap_le_vanishingModulus_mul_infDist`,
  `vanishingModulus_le_of_forall_le`, `isSlowRegionFamily_of_majorant`,
  `inv_vanishingModulus_le_errorBound`.

## Formalization Notes

None.
-/

@[expose] public section

open Bornology Filter Function Set Topology
open scoped InnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2609_09449

/-! ### 1. Conic-LP Parameter Space `ConicLPParam X Y` -/

/-- Parameter tuple $\theta = (\mathcal{A}, b, c) \in \mathcal{L}(X, Y) \times Y \times X$ of a
primal–dual linear conic program over real inner product spaces $X$ and $Y$. -/
@[ext]
structure ConicLPParam (X Y : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] where
  /-- Primal constraint operator $\mathcal{A} \in \mathcal{L}(X, Y)$. -/
  op : X →L[ℝ] Y
  /-- Primal right-hand side vector $b \in Y$. -/
  rhs : Y
  /-- Primal linear objective vector $c \in X$. -/
  cost : X

namespace ConicLPParam

section Algebra

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Coordinate tuple projection $(\theta.\mathrm{op}, \theta.\mathrm{rhs}, \theta.\mathrm{cost})$.
-/
def toTriple (θ : ConicLPParam X Y) : (X →L[ℝ] Y) × Y × X := (θ.op, θ.rhs, θ.cost)

/-- Injectivity of `ConicLPParam.toTriple`. -/
theorem toTriple_injective : Injective (toTriple (X := X) (Y := Y)) := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h; cases h; rfl

/-- Zero parameter tuple $(0, 0, 0)$. -/
instance instZero : Zero (ConicLPParam X Y) := ⟨⟨0, 0, 0⟩⟩
/-- Componentwise addition on `ConicLPParam X Y`. -/
instance instAdd : Add (ConicLPParam X Y) :=
  ⟨fun θ θ' ↦ ⟨θ.op + θ'.op, θ.rhs + θ'.rhs, θ.cost + θ'.cost⟩⟩
/-- Componentwise negation on `ConicLPParam X Y`. -/
instance instNeg : Neg (ConicLPParam X Y) := ⟨fun θ ↦ ⟨-θ.op, -θ.rhs, -θ.cost⟩⟩
/-- Componentwise subtraction on `ConicLPParam X Y`. -/
instance instSub : Sub (ConicLPParam X Y) :=
  ⟨fun θ θ' ↦ ⟨θ.op - θ'.op, θ.rhs - θ'.rhs, θ.cost - θ'.cost⟩⟩
/-- Componentwise natural-number scalar multiplication on `ConicLPParam X Y`. -/
instance instSMulNat : SMul ℕ (ConicLPParam X Y) := ⟨fun n θ ↦ ⟨n • θ.op, n • θ.rhs, n • θ.cost⟩⟩
/-- Componentwise integer scalar multiplication on `ConicLPParam X Y`. -/
instance instSMulInt : SMul ℤ (ConicLPParam X Y) := ⟨fun z θ ↦ ⟨z • θ.op, z • θ.rhs, z • θ.cost⟩⟩
/-- Componentwise real scalar multiplication on `ConicLPParam X Y`. -/
instance instSMulReal : SMul ℝ (ConicLPParam X Y) := ⟨fun r θ ↦ ⟨r • θ.op, r • θ.rhs, r • θ.cost⟩⟩

@[simp, grind =] theorem zero_op : (0 : ConicLPParam X Y).op = 0 := rfl
@[simp, grind =] theorem zero_rhs : (0 : ConicLPParam X Y).rhs = 0 := rfl
@[simp, grind =] theorem zero_cost : (0 : ConicLPParam X Y).cost = 0 := rfl
@[simp, grind =] theorem add_op (θ θ' : ConicLPParam X Y) : (θ + θ').op = θ.op + θ'.op := rfl
@[simp, grind =] theorem add_rhs (θ θ' : ConicLPParam X Y) : (θ + θ').rhs = θ.rhs + θ'.rhs := rfl
@[simp, grind =]
theorem add_cost (θ θ' : ConicLPParam X Y) : (θ + θ').cost = θ.cost + θ'.cost := rfl
@[simp, grind =] theorem neg_op (θ : ConicLPParam X Y) : (-θ).op = -θ.op := rfl
@[simp, grind =] theorem neg_rhs (θ : ConicLPParam X Y) : (-θ).rhs = -θ.rhs := rfl
@[simp, grind =] theorem neg_cost (θ : ConicLPParam X Y) : (-θ).cost = -θ.cost := rfl
@[simp, grind =] theorem sub_op (θ θ' : ConicLPParam X Y) : (θ - θ').op = θ.op - θ'.op := rfl
@[simp, grind =] theorem sub_rhs (θ θ' : ConicLPParam X Y) : (θ - θ').rhs = θ.rhs - θ'.rhs := rfl
@[simp, grind =]
theorem sub_cost (θ θ' : ConicLPParam X Y) : (θ - θ').cost = θ.cost - θ'.cost := rfl
@[simp, grind =] theorem smul_op (r : ℝ) (θ : ConicLPParam X Y) : (r • θ).op = r • θ.op := rfl
@[simp, grind =] theorem smul_rhs (r : ℝ) (θ : ConicLPParam X Y) : (r • θ).rhs = r • θ.rhs := rfl
@[simp, grind =] theorem smul_cost (r : ℝ) (θ : ConicLPParam X Y) : (r • θ).cost = r • θ.cost := rfl

/-- Componentwise additive commutative group structure on `ConicLPParam X Y`. -/
instance instAddCommGroup : AddCommGroup (ConicLPParam X Y) :=
  Function.Injective.addCommGroup toTriple toTriple_injective
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Componentwise real vector space structure on `ConicLPParam X Y`. -/
instance instModuleReal : Module ℝ (ConicLPParam X Y) :=
  Function.Injective.module ℝ ⟨⟨toTriple, rfl⟩, fun _ _ ↦ rfl⟩ toTriple_injective fun _ _ ↦ rfl

end Algebra

/-- $L^2$ coordinate model `WithLp 2 (PiLp 2 (Fin (finrank ℝ X) → Y) × WithLp 2 (Y × X))`
underlying the Hilbert–Schmidt Euclidean structure on `ConicLPParam X Y`. -/
abbrev ModelLp (X Y : Type*) [AddCommGroup X] [Module ℝ X] :=
  WithLp 2 (PiLp 2 (fun _ : Fin (Module.finrank ℝ X) ↦ Y) × WithLp 2 (Y × X))

section FiniteDimensionalSource

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Linear equivalence encoding $\theta = (\mathcal{A}, b, c)$ into the $L^2$ product of its
orthonormal-basis operator columns and $(b, c)$. -/
noncomputable def modelLinearEquiv : ConicLPParam X Y ≃ₗ[ℝ] ModelLp X Y where
  toFun θ := WithLp.toLp 2
    (WithLp.toLp 2 (fun i ↦ θ.op (stdOrthonormalBasis ℝ X i)), WithLp.toLp 2 (θ.rhs, θ.cost))
  map_add' θ θ' := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext (WithLp.ofLp_injective 2 (funext fun i ↦ by simp)) ?_
    exact WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
  map_smul' r θ := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext (WithLp.ofLp_injective 2 (funext fun i ↦ by simp)) ?_
    exact WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
  invFun w :=
    { op := LinearMap.toContinuousLinearMap <|
        (stdOrthonormalBasis ℝ X).toBasis.constr ℝ fun i ↦ (WithLp.ofLp w).1 i
      rhs := (WithLp.ofLp (WithLp.ofLp w).2).1
      cost := (WithLp.ofLp (WithLp.ofLp w).2).2 }
  left_inv θ := by
    ext x
    · have hlin : ((stdOrthonormalBasis ℝ X).toBasis.constr ℝ fun i ↦
          θ.op (stdOrthonormalBasis ℝ X i)) = θ.op.toLinearMap :=
        Module.Basis.ext (stdOrthonormalBasis ℝ X).toBasis fun i ↦ by simp
      exact DFunLike.congr_fun hlin x
    · rfl
    · rfl
  right_inv w := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext (WithLp.ofLp_injective 2 (funext fun i ↦ ?_)) rfl
    change ((stdOrthonormalBasis ℝ X).toBasis.constr ℝ
      (fun j ↦ (WithLp.ofLp w).1 j)) (stdOrthonormalBasis ℝ X i) = (WithLp.ofLp w).1 i
    simp

/-- Normed additive commutative group structure on `ConicLPParam X Y` induced by
`modelLinearEquiv`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (ConicLPParam X Y) :=
  NormedAddCommGroup.induced (ConicLPParam X Y) (ModelLp X Y)
    (modelLinearEquiv (X := X) (Y := Y)).toLinearMap
    (modelLinearEquiv (X := X) (Y := Y)).injective

/-- Real inner product space structure on `ConicLPParam X Y` induced by `modelLinearEquiv`,
inducing the Hilbert–Schmidt product norm. -/
noncomputable instance instInnerProductSpace : InnerProductSpace ℝ (ConicLPParam X Y) where
  norm_smul_le r θ := by
    change ‖modelLinearEquiv (r • θ)‖ ≤ ‖r‖ * ‖modelLinearEquiv θ‖
    rw [map_smul, norm_smul]
  inner θ θ' := ⟪modelLinearEquiv θ, modelLinearEquiv θ'⟫_ℝ
  norm_sq_eq_re_inner θ := InnerProductSpace.norm_sq_eq_re_inner (modelLinearEquiv θ)
  conj_inner_symm θ θ' :=
    InnerProductSpace.conj_inner_symm (modelLinearEquiv θ) (modelLinearEquiv θ')
  add_left θ₁ θ₂ θ₃ := by
    change ⟪modelLinearEquiv (θ₁ + θ₂), modelLinearEquiv θ₃⟫_ℝ = _
    rw [map_add, inner_add_left]
  smul_left θ₁ θ₂ r := by
    change ⟪modelLinearEquiv (r • θ₁), modelLinearEquiv θ₂⟫_ℝ = _
    rw [map_smul, inner_smul_left]

/-- Linear isometric equivalence between `ConicLPParam X Y` and `ModelLp X Y`. -/
noncomputable def modelLinearIsometryEquiv : ConicLPParam X Y ≃ₗᵢ[ℝ] ModelLp X Y :=
  { modelLinearEquiv with norm_map' _ := rfl }

/-- Finite dimensionality of the conic-LP parameter space `ConicLPParam X Y`. -/
instance instFiniteDimensional [FiniteDimensional ℝ Y] :
    FiniteDimensional ℝ (ConicLPParam X Y) :=
  LinearEquiv.finiteDimensional (modelLinearEquiv (X := X) (Y := Y)).symm

private lemma hilbertSchmidtEnergy_ne_top [CompleteSpace Y] (A : X →L[ℝ] Y) :
    A.hilbertSchmidtEnergy (stdOrthonormalBasis ℝ X).toHilbertBasis ≠ ∞ := by
  rw [A.hilbertSchmidtEnergy_eq_ofReal_sq_frobenius (stdOrthonormalBasis ℝ X).toHilbertBasis]
  exact ENNReal.ofReal_ne_top

private lemma sq_hilbertSchmidtNorm_eq_sum [CompleteSpace Y] (A : X →L[ℝ] Y) :
    A.hilbertSchmidtNorm ^ 2 = ∑ i, ‖A (stdOrthonormalBasis ℝ X i)‖ ^ 2 := by
  have := FiniteDimensional.completeSpace ℝ X
  let b := (stdOrthonormalBasis ℝ X).toHilbertBasis
  rw [A.sq_hilbertSchmidtNorm b, A.hilbertSchmidtEnergy_eq_ofReal_sq_frobenius b,
    ENNReal.toReal_ofReal (sq_nonneg _),
    TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply (stdOrthonormalBasis ℝ X)]
  rfl

/-- Basis-free squared-norm identity on `ConicLPParam X Y`:
$\|\theta\|^2 = \|\mathcal{A}\|_{\mathrm{HS}}^2 + \|b\|^2 + \|c\|^2$. -/
theorem norm_sq [CompleteSpace Y] (θ : ConicLPParam X Y) :
    ‖θ‖ ^ 2 = θ.op.hilbertSchmidtNorm ^ 2 + ‖θ.rhs‖ ^ 2 + ‖θ.cost‖ ^ 2 := by
  change ‖modelLinearEquiv θ‖ ^ 2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2]
  have h1 : ‖WithLp.fst (modelLinearEquiv θ)‖ ^ 2 =
      ∑ i, ‖θ.op (stdOrthonormalBasis ℝ X i)‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ _
  have h2 : ‖WithLp.snd (modelLinearEquiv θ)‖ ^ 2 = ‖θ.rhs‖ ^ 2 + ‖θ.cost‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 _
  rw [h1, h2, ← sq_hilbertSchmidtNorm_eq_sum]
  ring

end FiniteDimensionalSource

section FiniteDimensionalHilbert

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Basis-free norm formula on `ConicLPParam X Y`. -/
theorem norm_eq_sqrt (θ : ConicLPParam X Y) :
    ‖θ‖ = √(θ.op.hilbertSchmidtNorm ^ 2 + ‖θ.rhs‖ ^ 2 + ‖θ.cost‖ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg θ), norm_sq]

/-- Basis-free squared-distance identity on `ConicLPParam X Y`. -/
theorem dist_sq (θ θ' : ConicLPParam X Y) :
    dist θ θ' ^ 2 =
      (θ.op - θ'.op).hilbertSchmidtNorm ^ 2 + ‖θ.rhs - θ'.rhs‖ ^ 2 + ‖θ.cost - θ'.cost‖ ^ 2 := by
  rw [dist_eq_norm, norm_sq, sub_op, sub_rhs, sub_cost]

/-- The Hilbert–Schmidt norm of $\theta.\mathrm{op}$ is bounded by $\|\theta\|$. -/
theorem hilbertSchmidtNorm_op_le_norm (θ : ConicLPParam X Y) :
    θ.op.hilbertSchmidtNorm ≤ ‖θ‖ := by
  have := FiniteDimensional.completeSpace ℝ X
  have hsq : θ.op.hilbertSchmidtNorm ^ 2 ≤ ‖θ‖ ^ 2 := by
    rw [norm_sq]; linarith [sq_nonneg ‖θ.rhs‖, sq_nonneg ‖θ.cost‖]
  nlinarith [norm_nonneg θ, θ.op.hilbertSchmidtNorm_nonneg]

/-- The operator norm of $\theta.\mathrm{op}$ is bounded by $\|\theta\|$. -/
theorem op_norm_le_norm (θ : ConicLPParam X Y) : ‖θ.op‖ ≤ ‖θ‖ := by
  have := FiniteDimensional.completeSpace ℝ X
  exact (θ.op.norm_le_hilbertSchmidtNorm (stdOrthonormalBasis ℝ X).toHilbertBasis
    (hilbertSchmidtEnergy_ne_top θ.op)).trans (hilbertSchmidtNorm_op_le_norm θ)

/-- The norm of $\theta.\mathrm{rhs}$ is bounded by $\|\theta\|$. -/
theorem norm_rhs_le_norm (θ : ConicLPParam X Y) : ‖θ.rhs‖ ≤ ‖θ‖ := by
  have hsq : ‖θ.rhs‖ ^ 2 ≤ ‖θ‖ ^ 2 := by
    rw [norm_sq]; linarith [sq_nonneg θ.op.hilbertSchmidtNorm, sq_nonneg ‖θ.cost‖]
  nlinarith [norm_nonneg θ, norm_nonneg θ.rhs]

/-- The norm of $\theta.\mathrm{cost}$ is bounded by $\|\theta\|$. -/
theorem norm_cost_le_norm (θ : ConicLPParam X Y) : ‖θ.cost‖ ≤ ‖θ‖ := by
  have hsq : ‖θ.cost‖ ^ 2 ≤ ‖θ‖ ^ 2 := by
    rw [norm_sq]; linarith [sq_nonneg θ.op.hilbertSchmidtNorm, sq_nonneg ‖θ.rhs‖]
  nlinarith [norm_nonneg θ, norm_nonneg θ.cost]

/-- Continuous linear projection extracting the operator component $\theta.\mathrm{op}$. -/
noncomputable def opCLM : ConicLPParam X Y →L[ℝ] (X →L[ℝ] Y) :=
  LinearMap.mkContinuous { toFun := op, map_add' := add_op, map_smul' := smul_op }
    1 fun θ ↦ by simpa using op_norm_le_norm θ

/-- Continuous linear projection extracting the right-hand side component $\theta.\mathrm{rhs}$. -/
noncomputable def rhsCLM : ConicLPParam X Y →L[ℝ] Y :=
  LinearMap.mkContinuous { toFun := rhs, map_add' := add_rhs, map_smul' := smul_rhs }
    1 fun θ ↦ by simpa using norm_rhs_le_norm θ

/-- Continuous linear projection extracting the cost component $\theta.\mathrm{cost}$. -/
noncomputable def costCLM : ConicLPParam X Y →L[ℝ] X :=
  LinearMap.mkContinuous { toFun := cost, map_add' := add_cost, map_smul' := smul_cost }
    1 fun θ ↦ by simpa using norm_cost_le_norm θ

@[simp, grind =] theorem opCLM_apply (θ : ConicLPParam X Y) : opCLM θ = θ.op := rfl
@[simp, grind =] theorem rhsCLM_apply (θ : ConicLPParam X Y) : rhsCLM θ = θ.rhs := rfl
@[simp, grind =] theorem costCLM_apply (θ : ConicLPParam X Y) : costCLM θ = θ.cost := rfl

/-- Filter convergence in `ConicLPParam X Y` is equivalent to componentwise convergence of
`op`, `rhs`, and `cost`. -/
theorem tendsto_iff {α : Type*} {l : Filter α} {f : α → ConicLPParam X Y}
    {θ : ConicLPParam X Y} :
    Tendsto f l (𝓝 θ) ↔
      Tendsto (fun a ↦ (f a).op) l (𝓝 θ.op) ∧
        Tendsto (fun a ↦ (f a).rhs) l (𝓝 θ.rhs) ∧
        Tendsto (fun a ↦ (f a).cost) l (𝓝 θ.cost) := by
  refine ⟨fun h ↦ ⟨(opCLM.continuous.tendsto θ).comp h,
    (rhsCLM.continuous.tendsto θ).comp h, (costCLM.continuous.tendsto θ).comp h⟩, ?_⟩
  rintro ⟨hop, hrhs, hcost⟩
  have hpi :
      Tendsto (fun a (i : Fin (Module.finrank ℝ X)) ↦ (f a).op (stdOrthonormalBasis ℝ X i)) l
        (𝓝 fun i ↦ θ.op (stdOrthonormalBasis ℝ X i)) :=
    tendsto_pi_nhds.mpr fun i ↦
      ((ContinuousLinearMap.apply ℝ Y (stdOrthonormalBasis ℝ X i)).continuous.tendsto
        θ.op).comp hop
  have hcol : Tendsto (fun a ↦ WithLp.toLp 2 (fun i ↦ (f a).op (stdOrthonormalBasis ℝ X i))) l
      (𝓝 (WithLp.toLp 2 (fun i ↦ θ.op (stdOrthonormalBasis ℝ X i)))) :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin (Module.finrank ℝ X) ↦ Y)).tendsto _).comp hpi
  have hpair : Tendsto (fun a ↦ WithLp.toLp 2 ((f a).rhs, (f a).cost)) l
      (𝓝 (WithLp.toLp 2 (θ.rhs, θ.cost))) :=
    ((WithLp.prod_continuous_toLp 2 Y X).tendsto (θ.rhs, θ.cost)).comp (hrhs.prodMk_nhds hcost)
  have hmod : Tendsto (fun a ↦ modelLinearIsometryEquiv (f a)) l
      (𝓝 (modelLinearIsometryEquiv θ)) :=
    ((WithLp.prod_continuous_toLp 2 _ _).tendsto _).comp (hcol.prodMk_nhds hpair)
  have hback :=
    (modelLinearIsometryEquiv.symm.continuous.tendsto (modelLinearIsometryEquiv θ)).comp hmod
  simpa only [Function.comp_def, LinearIsometryEquiv.symm_apply_apply] using hback

end FiniteDimensionalHilbert

end ConicLPParam

/-! ### 2. Conic-LP KKT Points and Domain -/

section KKTGeneral

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Karush–Kuhn–Tucker (KKT) optimality predicate for a primal–dual triple $(x, y, s) \in
X \times Y \times X$ of the conic linear program parameterized by $\theta = (\mathcal{A}, b, c)$
over a proper cone $K \subseteq X$:
$\mathcal{A} x = b$, $\mathcal{A}^* y + s = c$, $\langle x, s \rangle = 0$, $x \in K$, and
$s \in K^*$. -/
def IsKKTPoint (K : ProperCone ℝ X) (θ : ConicLPParam X Y) (p : X × Y × X) : Prop :=
  θ.op p.1 = θ.rhs ∧
    ContinuousLinearMap.adjoint θ.op p.2.1 + p.2.2 = θ.cost ∧
    ⟪p.1, p.2.2⟫_ℝ = 0 ∧
    p.1 ∈ K ∧
    p.2.2 ∈ ProperCone.innerDual (K : Set X)

/-- Definitional unfolding of `IsKKTPoint`. -/
theorem isKKTPoint_def (K : ProperCone ℝ X) (θ : ConicLPParam X Y) (p : X × Y × X) :
    IsKKTPoint K θ p =
      (θ.op p.1 = θ.rhs ∧
        ContinuousLinearMap.adjoint θ.op p.2.1 + p.2.2 = θ.cost ∧
        ⟪p.1, p.2.2⟫_ℝ = 0 ∧
        p.1 ∈ K ∧
        p.2.2 ∈ ProperCone.innerDual (K : Set X)) := rfl

@[simp, grind =]
theorem isKKTPoint_iff {K : ProperCone ℝ X} {θ : ConicLPParam X Y} {p : X × Y × X} :
    IsKKTPoint K θ p ↔
      θ.op p.1 = θ.rhs ∧
        ContinuousLinearMap.adjoint θ.op p.2.1 + p.2.2 = θ.cost ∧
        ⟪p.1, p.2.2⟫_ℝ = 0 ∧
        p.1 ∈ K ∧
        p.2.2 ∈ ProperCone.innerDual (K : Set X) := Iff.rfl

/-- Set of all KKT triples $(x, y, s) \in X \times Y \times X$ for parameter $\theta$. -/
def kktSet (K : ProperCone ℝ X) (θ : ConicLPParam X Y) : Set (X × Y × X) := {p | IsKKTPoint K θ p}

/-- Definitional equality for `kktSet`. -/
theorem kktSet_def (K : ProperCone ℝ X) (θ : ConicLPParam X Y) :
    kktSet K θ = {p | IsKKTPoint K θ p} := rfl

@[simp, grind =]
theorem mem_kktSet_iff {K : ProperCone ℝ X} {θ : ConicLPParam X Y} {p : X × Y × X} :
    p ∈ kktSet K θ ↔ IsKKTPoint K θ p := Iff.rfl

/-- Domain of conic-LP parameters $\mathcal{D}_{\mathrm{KKT}} = \{\theta \mid
\mathrm{KKT}(\theta) \ne \emptyset\}$ admitting at least one KKT point. -/
def kktDomain (K : ProperCone ℝ X) : Set (ConicLPParam X Y) := {θ | (kktSet K θ).Nonempty}

/-- Definitional equality for `kktDomain`. -/
theorem kktDomain_def (K : ProperCone ℝ X) :
    kktDomain K = {θ : ConicLPParam X Y | (kktSet K θ).Nonempty} := rfl

@[simp, grind =]
theorem mem_kktDomain_iff {K : ProperCone ℝ X} {θ : ConicLPParam X Y} :
    θ ∈ kktDomain K ↔ (kktSet K θ).Nonempty := Iff.rfl

/-- The primal component $x = p.1$ of a KKT point $p = (x, y, s)$ is primal feasible. -/
theorem IsKKTPoint.primalFeasible {K : ProperCone ℝ X} {θ : ConicLPParam X Y} {p : X × Y × X}
    (hp : IsKKTPoint K θ p) : p.1 ∈ K.primalFeasible θ.op θ.rhs :=
  ProperCone.mem_primalFeasible_iff.mpr ⟨hp.2.2.2.1, hp.1⟩

/-- The dual slack $s = p.2.2$ of a KKT point $p = (x, y, s)$ equals $c - \mathcal{A}^* y$. -/
theorem IsKKTPoint.dualSlack_eq {K : ProperCone ℝ X} {θ : ConicLPParam X Y} {p : X × Y × X}
    (hp : IsKKTPoint K θ p) : p.2.2 = θ.cost - ContinuousLinearMap.adjoint θ.op p.2.1 :=
  eq_sub_of_add_eq' hp.2.1

/-- The dual component $y = p.2.1$ of a KKT point $p = (x, y, s)$ is dual feasible. -/
theorem IsKKTPoint.dualFeasible {K : ProperCone ℝ X} {θ : ConicLPParam X Y} {p : X × Y × X}
    (hp : IsKKTPoint K θ p) : p.2.1 ∈ K.dualFeasible θ.op θ.cost := by
  rw [ProperCone.mem_dualFeasible_iff, ← hp.dualSlack_eq]; exact hp.2.2.2.2

/-- Zero duality gap $\langle c, x \rangle = \langle b, y \rangle$ at every KKT point
$p = (x, y, s)$. -/
theorem IsKKTPoint.inner_cost_eq_inner_rhs {K : ProperCone ℝ X} {θ : ConicLPParam X Y}
    {p : X × Y × X} (hp : IsKKTPoint K θ p) : ⟪θ.cost, p.1⟫_ℝ = ⟪θ.rhs, p.2.1⟫_ℝ := by
  have hgap := ProperCone.sub_inner_eq_inner_dualSlack (y := p.2.1) (c := θ.cost) hp.primalFeasible
  rw [← hp.dualSlack_eq, hp.2.2.1] at hgap; exact sub_eq_zero.mp hgap

/-- Equivalence between `IsKKTPoint K θ (x, y, s)` and primal optimality of $x$, dual optimality
of $y$, zero `EReal` duality gap, and slack definition $s = c - \mathcal{A}^* y$. -/
theorem isKKTPoint_iff_isPrimalOptimal_and_isDualOptimal {K : ProperCone ℝ X}
    {θ : ConicLPParam X Y} {x s : X} {y : Y} :
    IsKKTPoint K θ (x, y, s) ↔
      K.IsPrimalOptimal θ.op θ.rhs θ.cost x ∧ K.IsDualOptimal θ.op θ.rhs θ.cost y ∧
        K.primalOptVal θ.op θ.rhs θ.cost = K.dualOptVal θ.op θ.rhs θ.cost ∧
        s = θ.cost - ContinuousLinearMap.adjoint θ.op y := by
  refine ⟨fun hp ↦ ?_, ?_⟩
  · have hopt := ProperCone.isPrimalOptimal_and_isDualOptimal_and_eq_iff.mpr
      ⟨hp.primalFeasible, hp.dualFeasible, hp.dualSlack_eq ▸ hp.2.2.1⟩
    exact ⟨hopt.1, hopt.2.1, hopt.2.2, hp.dualSlack_eq⟩
  · rintro ⟨hxOpt, hyOpt, hgap, rfl⟩
    obtain ⟨hx, hy, hcompl⟩ :=
      ProperCone.isPrimalOptimal_and_isDualOptimal_and_eq_iff.mp ⟨hxOpt, hyOpt, hgap⟩
    exact ⟨hx.2, add_sub_cancel _ _, hcompl, hx.1, hy⟩

/-- Primal optimality of the $x$-component of any KKT point $p = (x, y, s)$. -/
theorem IsKKTPoint.isPrimalOptimal {K : ProperCone ℝ X} {θ : ConicLPParam X Y} {p : X × Y × X}
    (hp : IsKKTPoint K θ p) : K.IsPrimalOptimal θ.op θ.rhs θ.cost p.1 :=
  (isKKTPoint_iff_isPrimalOptimal_and_isDualOptimal.mp hp).1

/-- Dual optimality of the $y$-component of any KKT point $p = (x, y, s)$. -/
theorem IsKKTPoint.isDualOptimal {K : ProperCone ℝ X} {θ : ConicLPParam X Y} {p : X × Y × X}
    (hp : IsKKTPoint K θ p) : K.IsDualOptimal θ.op θ.rhs θ.cost p.2.1 :=
  (isKKTPoint_iff_isPrimalOptimal_and_isDualOptimal.mp hp).2.1

/-- Membership in `kktDomain K` is equivalent to existence of primal and dual optimal solutions
with zero duality gap. -/
theorem mem_kktDomain_iff_exists_primal_dual_optimal {K : ProperCone ℝ X}
    {θ : ConicLPParam X Y} :
    θ ∈ kktDomain K ↔
      ∃ (x : X) (y : Y), K.IsPrimalOptimal θ.op θ.rhs θ.cost x ∧
        K.IsDualOptimal θ.op θ.rhs θ.cost y ∧
        K.primalOptVal θ.op θ.rhs θ.cost = K.dualOptVal θ.op θ.rhs θ.cost := by
  rw [mem_kktDomain_iff]
  refine ⟨fun ⟨⟨x, y, _⟩, hp⟩ ↦ ?_, fun ⟨x, y, hx, hy, hgap⟩ ↦ ?_⟩
  · obtain ⟨hx, hy, hgap, _⟩ := isKKTPoint_iff_isPrimalOptimal_and_isDualOptimal.mp hp
    exact ⟨x, y, hx, hy, hgap⟩
  · exact ⟨(x, y, θ.cost - ContinuousLinearMap.adjoint θ.op y),
      isKKTPoint_iff_isPrimalOptimal_and_isDualOptimal.mpr ⟨hx, hy, hgap, rfl⟩⟩

end KKTGeneral

/-! ### 3. Residual Field, Nonnegative Affine Moduli, Standing Assumptions, and Superposition -/

section ResidualAndModulus

/-- Spatial residual map (or residual field) $\delta_\theta(z) = T_\theta(z) - z$ of a
parameterized operator family $T$. -/
def residualMap {D H : Type*} [AddGroup H] (T : D → H → H) (θ : D) (z : H) : H := T θ z - z

/-- Definitional equality for `residualMap`. -/
theorem residualMap_def {D H : Type*} [AddGroup H] (T : D → H → H) (θ : D) (z : H) :
    residualMap T θ z = T θ z - z := rfl

@[simp, grind =]
theorem residualMap_apply {D H : Type*} [AddGroup H] (T : D → H → H) (θ : D) (z : H) :
    residualMap T θ z = T θ z - z := rfl

/-- The residual vanishes at $z$ if and only if $z$ is a fixed point of $T_\theta$. -/
theorem residualMap_eq_zero_iff_mem_fixedPoints {D H : Type*} [AddGroup H]
    (T : D → H → H) (θ : D) (z : H) :
    residualMap T θ z = 0 ↔ z ∈ fixedPoints (T θ) := sub_eq_zero

/-- Cancellation of the identity term between two residual fields:
$\delta_\theta(z) - \delta_{\theta'}(z) = T_\theta(z) - T_{\theta'}(z)$. -/
theorem residualMap_sub_residualMap {D H : Type*} [AddCommGroup H]
    (T : D → H → H) (θ θ' : D) (z : H) :
    residualMap T θ z - residualMap T θ' z = T θ z - T θ' z :=
  sub_sub_sub_cancel_right (T θ z) (T θ' z) z

/-- Predicate characterizing nonnegative affine moduli $L \in \mathrm{Aff}_+$, i.e., functions
$L(r) = a + b r$ with $a, b \ge 0$. -/
def IsNonnegAffineModulus (L : ℝ → ℝ) : Prop := ∃ a ≥ 0, ∃ b ≥ 0, ∀ r : ℝ, L r = a + b * r

/-- Definitional equality for `IsNonnegAffineModulus`. -/
theorem isNonnegAffineModulus_def (L : ℝ → ℝ) :
    IsNonnegAffineModulus L = (∃ a ≥ 0, ∃ b ≥ 0, ∀ r : ℝ, L r = a + b * r) := rfl

@[simp, grind =]
theorem isNonnegAffineModulus_iff {L : ℝ → ℝ} :
    IsNonnegAffineModulus L ↔ ∃ a ≥ 0, ∃ b ≥ 0, ∀ r : ℝ, L r = a + b * r := Iff.rfl

/-- Every nonnegative affine modulus takes nonnegative values on $[0, \infty)$. -/
theorem IsNonnegAffineModulus.nonneg_of_nonneg {L : ℝ → ℝ} (hL : IsNonnegAffineModulus L)
    {r : ℝ} (hr : 0 ≤ r) : 0 ≤ L r := by
  obtain ⟨a, ha, b, hb, hform⟩ := hL; rw [hform r]; positivity

/-- Every nonnegative affine modulus is monotone nondecreasing on $\mathbb{R}$. -/
theorem IsNonnegAffineModulus.mono {L : ℝ → ℝ} (hL : IsNonnegAffineModulus L)
    {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) : L r₁ ≤ L r₂ := by
  obtain ⟨a, _, b, hb, hform⟩ := hL; rw [hform r₁, hform r₂]; nlinarith

/-- Monotonicity of a nonnegative affine modulus on nonnegative arguments
(`MonotoneOn L (Set.Ici 0)`). -/
theorem IsNonnegAffineModulus.mono_of_nonneg {L : ℝ → ℝ} (hL : IsNonnegAffineModulus L) :
    MonotoneOn L (Set.Ici 0) := fun _ _ _ _ hr ↦ hL.mono hr

end ResidualAndModulus

section StandingAssumptionsSection

variable {X Y H : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Standing regularity assumptions on a parameterized fixed-point operator family
$\{T_\theta\}_{\theta \in U}$ over a state space $H$:
1. Fixed-point / KKT consistency: $\mathrm{Fix}(T_\theta) \ne \emptyset \iff
   \theta \in \mathcal{D}_{\mathrm{KKT}}$ for all $\theta \in U$.
2. Dynamic-metric averagedness: $T_\theta$ is $\alpha_\theta$-averaged in the $G_\theta$-metric.
3. Uniform spectral equivalence: $0 < m_U \le G_\theta \le M_U$ for all $\theta \in U$.
4. Parameter Lipschitz continuity with nonnegative affine state modulus $L_U \in \mathrm{Aff}_+$. -/
structure StandingAssumptions (K : ProperCone ℝ X) (U : Set (ConicLPParam X Y))
    (T : ConicLPParam X Y → H → H) (G : ConicLPParam X Y → H →L[ℝ] H)
    (α : ConicLPParam X Y → ℝ) (m_U M_U : ℝ) (L_U : ℝ → ℝ) : Prop where
  /-- Fixed points of $T_\theta$ exist iff $\theta$ admits a KKT point. -/
  fix_nonempty_iff : ∀ θ ∈ U, (fixedPoints (T θ)).Nonempty ↔ θ ∈ kktDomain K
  /-- Each $T_\theta$ is $\alpha_\theta$-averaged in the inner product induced by $G_\theta$. -/
  metric_averaged : ∀ θ ∈ U, MonotoneOperator.IsMetricAveraged (G θ) (α θ) (T θ)
  /-- Strict positivity of the uniform lower spectral bound $m_U > 0$. -/
  pos_m_U : 0 < m_U
  /-- Ordering $m_U \le M_U$ of the uniform spectral bounds. -/
  le_metric_bounds : m_U ≤ M_U
  /-- Each $G_\theta$ is a self-adjoint metric operator with spectral bounds $(m_U, M_U)$. -/
  metric_op : ∀ θ ∈ U, MonotoneOperator.IsMetricOperator (G θ) m_U M_U
  /-- Nonnegative affine form $L_U(r) = a + b r$ ($a, b \ge 0$) of the parameter modulus. -/
  affine_modulus : IsNonnegAffineModulus L_U
  /-- Parameter Lipschitz bound $\|T_\theta z - T_{\theta'} z\| \le L_U(\|z\|) \|\theta - \theta'\|$
  on $U \times H$. -/
  param_lipschitz : ∀ θ ∈ U, ∀ θ' ∈ U, ∀ z : H, ‖T θ z - T θ' z‖ ≤ L_U ‖z‖ * ‖θ - θ'‖

/-- Strict positivity $0 < M_U$ of the upper spectral bound under `StandingAssumptions`. -/
theorem StandingAssumptions.pos_M_U {K : ProperCone ℝ X} {U : Set (ConicLPParam X Y)}
    {T : ConicLPParam X Y → H → H} {G : ConicLPParam X Y → H →L[ℝ] H}
    {α : ConicLPParam X Y → ℝ} {m_U M_U : ℝ} {L_U : ℝ → ℝ}
    (h : StandingAssumptions K U T G α m_U M_U L_U) : 0 < M_U :=
  h.pos_m_U.trans_le h.le_metric_bounds

/-- Pointwise residual-field Lipschitz estimate
$\|\delta_\theta(z) - \delta_{\theta'}(z)\| \le L_U(\|z\|) \|\theta - \theta'\|$. -/
theorem StandingAssumptions.norm_residualMap_sub_le {K : ProperCone ℝ X}
    {U : Set (ConicLPParam X Y)} {T : ConicLPParam X Y → H → H}
    {G : ConicLPParam X Y → H →L[ℝ] H} {α : ConicLPParam X Y → ℝ} {m_U M_U : ℝ} {L_U : ℝ → ℝ}
    (h : StandingAssumptions K U T G α m_U M_U L_U) {θ θ' : ConicLPParam X Y}
    (hθ : θ ∈ U) (hθ' : θ' ∈ U) (z : H) :
    ‖residualMap T θ z - residualMap T θ' z‖ ≤ L_U ‖z‖ * ‖θ - θ'‖ := by
  rw [residualMap_sub_residualMap]; exact h.param_lipschitz θ hθ θ' hθ' z

/-- Uniform residual-field perturbation bound over any bounded state set $S \subseteq H$:
$\sup_{z \in S} \|\delta_\theta(z) - \delta_{\theta'}(z)\| \le
L_U(\sup_{z \in S} \|z\|) \|\theta - \theta'\|$. -/
theorem StandingAssumptions.sSup_norm_residualMap_sub_le {K : ProperCone ℝ X}
    {U : Set (ConicLPParam X Y)} {T : ConicLPParam X Y → H → H}
    {G : ConicLPParam X Y → H →L[ℝ] H} {α : ConicLPParam X Y → ℝ} {m_U M_U : ℝ} {L_U : ℝ → ℝ}
    (h : StandingAssumptions K U T G α m_U M_U L_U) {θ θ' : ConicLPParam X Y}
    (hθ : θ ∈ U) (hθ' : θ' ∈ U) {S : Set H} (hS : IsBounded S) :
    sSup ((fun z ↦ ‖residualMap T θ z - residualMap T θ' z‖) '' S) ≤
      L_U (sSup (norm '' S)) * ‖θ - θ'‖ := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [image_empty, Real.sSup_empty]
    exact mul_nonneg (h.affine_modulus.nonneg_of_nonneg le_rfl) (norm_nonneg _)
  · obtain ⟨R, hR⟩ := hS.subset_closedBall (0 : H)
    have hbdd : BddAbove (norm '' S) :=
      ⟨R, by rintro _ ⟨z, hz, rfl⟩; simpa [Metric.mem_closedBall, dist_zero_right] using hR hz⟩
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact (h.norm_residualMap_sub_le hθ hθ' z).trans
      (mul_le_mul_of_nonneg_right (h.affine_modulus.mono (le_csSup hbdd ⟨z, hz, rfl⟩))
        (norm_nonneg _))

/-- Each $T_\theta$ ($\theta \in U$) is nonexpansive in the weighted $G_\theta$-norm. -/
theorem StandingAssumptions.metricNorm_map_sub_le {K : ProperCone ℝ X}
    {U : Set (ConicLPParam X Y)} {T : ConicLPParam X Y → H → H}
    {G : ConicLPParam X Y → H →L[ℝ] H} {α : ConicLPParam X Y → ℝ} {m_U M_U : ℝ} {L_U : ℝ → ℝ}
    (h : StandingAssumptions K U T G α m_U M_U L_U) {θ : ConicLPParam X Y} (hθ : θ ∈ U)
    (x y : H) :
    MonotoneOperator.metricNorm (G θ) (T θ x - T θ y) ≤
      MonotoneOperator.metricNorm (G θ) (x - y) := by
  obtain ⟨⟨hα0, hα1⟩, R, hR, hT⟩ :=
    MonotoneOperator.isMetricAveraged_iff.mp (h.metric_averaged θ hθ)
  have hdiff : T θ x - T θ y = (1 - α θ) • (x - y) + α θ • (R x - R y) := by
    rw [hT x, hT y, smul_sub, smul_sub]; abel
  rw [hdiff]
  calc
    MonotoneOperator.metricNorm (G θ) ((1 - α θ) • (x - y) + α θ • (R x - R y))
      ≤ MonotoneOperator.metricNorm (G θ) ((1 - α θ) • (x - y)) +
          MonotoneOperator.metricNorm (G θ) (α θ • (R x - R y)) :=
        MonotoneOperator.metricNorm_add_le (h.metric_op θ hθ) _ _
    _ = (1 - α θ) * MonotoneOperator.metricNorm (G θ) (x - y) +
          α θ * MonotoneOperator.metricNorm (G θ) (R x - R y) := by
        rw [MonotoneOperator.metricNorm_smul, MonotoneOperator.metricNorm_smul,
          abs_of_pos (sub_pos.mpr hα1), abs_of_pos hα0]
    _ ≤ (1 - α θ) * MonotoneOperator.metricNorm (G θ) (x - y) +
          α θ * MonotoneOperator.metricNorm (G θ) (x - y) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (hR x y) hα0.le)
    _ = MonotoneOperator.metricNorm (G θ) (x - y) := by ring

/-- Ambient Lipschitz bound $\|T_\theta x - T_\theta y\| \le \sqrt{M_U / m_U} \|x - y\|$ for
$\theta \in U$. -/
theorem StandingAssumptions.norm_map_sub_le {K : ProperCone ℝ X}
    {U : Set (ConicLPParam X Y)} {T : ConicLPParam X Y → H → H}
    {G : ConicLPParam X Y → H →L[ℝ] H} {α : ConicLPParam X Y → ℝ} {m_U M_U : ℝ} {L_U : ℝ → ℝ}
    (h : StandingAssumptions K U T G α m_U M_U L_U) {θ : ConicLPParam X Y} (hθ : θ ∈ U)
    (x y : H) : ‖T θ x - T θ y‖ ≤ √(M_U / m_U) * ‖x - y‖ := by
  have hG := h.metric_op θ hθ
  have h1 : √m_U * ‖T θ x - T θ y‖ ≤ √M_U * ‖x - y‖ :=
    (MonotoneOperator.sqrt_lower_mul_norm_le_metricNorm hG _).trans <|
      (h.metricNorm_map_sub_le hθ x y).trans
        (MonotoneOperator.metricNorm_le_sqrt_upper_mul_norm hG _)
  rwa [Real.sqrt_div h.pos_M_U.le, div_mul_eq_mul_div, le_div_iff₀' (Real.sqrt_pos.mpr h.pos_m_U)]

/-- Continuity of $T_\theta$ for every $\theta \in U$. -/
theorem StandingAssumptions.continuous_map {K : ProperCone ℝ X}
    {U : Set (ConicLPParam X Y)} {T : ConicLPParam X Y → H → H}
    {G : ConicLPParam X Y → H →L[ℝ] H} {α : ConicLPParam X Y → ℝ} {m_U M_U : ℝ} {L_U : ℝ → ℝ}
    (h : StandingAssumptions K U T G α m_U M_U L_U) {θ : ConicLPParam X Y} (hθ : θ ∈ U) :
    Continuous (T θ) := by
  refine (LipschitzWith.of_dist_le_mul
    (K := ⟨√(M_U / m_U), Real.sqrt_nonneg _⟩) fun x y ↦ ?_).continuous
  rw [dist_eq_norm, dist_eq_norm]; exact h.norm_map_sub_le hθ x y

/-- Closedness of the fixed-point set $\mathrm{Fix}(T_\theta)$ for every $\theta \in U$. -/
theorem StandingAssumptions.isClosed_fixedPoints {K : ProperCone ℝ X}
    {U : Set (ConicLPParam X Y)} {T : ConicLPParam X Y → H → H}
    {G : ConicLPParam X Y → H →L[ℝ] H} {α : ConicLPParam X Y → ℝ} {m_U M_U : ℝ} {L_U : ℝ → ℝ}
    (h : StandingAssumptions K U T G α m_U M_U L_U) {θ : ConicLPParam X Y} (hθ : θ ∈ U) :
    IsClosed (fixedPoints (T θ)) :=
  isClosed_eq (h.continuous_map hθ) continuous_id

end StandingAssumptionsSection

section PartialSuperposition

variable {X Y H : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [NormedAddCommGroup H]

/-- State-uniform residual Lipschitz property (first partial superposition proposition):
$\|\delta_\theta(z) - \delta_{\theta'}(z)\| \le l_U \|\theta - \theta'\|$ for all
$\theta, \theta' \in U$ and $z \in H$. -/
def HasUniformResidualLip (U : Set (ConicLPParam X Y)) (T : ConicLPParam X Y → H → H)
    (l_U : ℝ) : Prop :=
  0 ≤ l_U ∧ ∀ θ ∈ U, ∀ θ' ∈ U, ∀ z : H, ‖residualMap T θ z - residualMap T θ' z‖ ≤ l_U * ‖θ - θ'‖

/-- Definitional equality for `HasUniformResidualLip`. -/
theorem hasUniformResidualLip_def (U : Set (ConicLPParam X Y)) (T : ConicLPParam X Y → H → H)
    (l_U : ℝ) :
    HasUniformResidualLip U T l_U =
      (0 ≤ l_U ∧ ∀ θ ∈ U, ∀ θ' ∈ U, ∀ z : H,
        ‖residualMap T θ z - residualMap T θ' z‖ ≤ l_U * ‖θ - θ'‖) := rfl

@[simp, grind =]
theorem hasUniformResidualLip_iff {U : Set (ConicLPParam X Y)} {T : ConicLPParam X Y → H → H}
    {l_U : ℝ} :
    HasUniformResidualLip U T l_U ↔
      0 ≤ l_U ∧ ∀ θ ∈ U, ∀ θ' ∈ U, ∀ z : H,
        ‖residualMap T θ z - residualMap T θ' z‖ ≤ l_U * ‖θ - θ'‖ := Iff.rfl

section ConstantResidualDiff

variable [NormedSpace ℝ H]

/-- State-independent linear residual difference property (second partial superposition
proposition): there exists a continuous linear operator $B : \mathcal{D} \to H$ such that
$\delta_\theta(z) - \delta_{\theta'}(z) = B(\theta - \theta')$ on $U \times H$. -/
def HasConstantResidualDiff (U : Set (ConicLPParam X Y)) (T : ConicLPParam X Y → H → H) : Prop :=
  ∃ B : ConicLPParam X Y →L[ℝ] H,
    ∀ θ ∈ U, ∀ θ' ∈ U, ∀ z : H, residualMap T θ z - residualMap T θ' z = B (θ - θ')

/-- Definitional equality for `HasConstantResidualDiff`. -/
theorem hasConstantResidualDiff_def (U : Set (ConicLPParam X Y))
    (T : ConicLPParam X Y → H → H) :
    HasConstantResidualDiff U T =
      (∃ B : ConicLPParam X Y →L[ℝ] H,
        ∀ θ ∈ U, ∀ θ' ∈ U, ∀ z : H, residualMap T θ z - residualMap T θ' z = B (θ - θ')) := rfl

@[simp, grind =]
theorem hasConstantResidualDiff_iff {U : Set (ConicLPParam X Y)}
    {T : ConicLPParam X Y → H → H} :
    HasConstantResidualDiff U T ↔
      ∃ B : ConicLPParam X Y →L[ℝ] H,
        ∀ θ ∈ U, ∀ θ' ∈ U, ∀ z : H, residualMap T θ z - residualMap T θ' z = B (θ - θ') :=
  Iff.rfl

/-- State-independent linear residual differences imply state-uniform residual Lipschitz
continuity with constant $l_U = \|B\|$. -/
theorem HasConstantResidualDiff.exists_hasUniformResidualLip {U : Set (ConicLPParam X Y)}
    {T : ConicLPParam X Y → H → H} (h : HasConstantResidualDiff U T) :
    ∃ l_U : ℝ, HasUniformResidualLip U T l_U := by
  obtain ⟨B, hB⟩ := h
  exact ⟨‖B‖, norm_nonneg B, fun θ hθ θ' hθ' z ↦ (hB θ hθ θ' hθ' z) ▸ B.le_opNorm (θ - θ')⟩

end ConstantResidualDiff

end PartialSuperposition

/-! ### 4. Center & Petal Families and Slow Region Families -/

section PetalFamily

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Petal parameter family $\{\theta_\varepsilon^{\mathrm{p}}\}$ in $U$ converging to
$\bar{\theta} \in U$ as $\varepsilon \downarrow 0$. -/
structure IsPetalFamily (U : Set (ConicLPParam X Y)) (θbar : ConicLPParam X Y)
    (θp : ℝ → ConicLPParam X Y) : Prop where
  /-- Membership $\bar{\theta} \in U$ of the limit parameter. -/
  mem_limit : θbar ∈ U
  /-- Eventual membership $\theta_\varepsilon^{\mathrm{p}} \in U$ for $\varepsilon \downarrow 0$. -/
  eventually_mem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), θp ε ∈ U
  /-- Right-hand convergence $\theta_\varepsilon^{\mathrm{p}} \to \bar{\theta}$ as
  $\varepsilon \downarrow 0$. -/
  tendsto_limit : Tendsto θp (𝓝[>] (0 : ℝ)) (𝓝 θbar)

/-- Constructor for `IsPetalFamily` deducing $\bar{\theta} \in U$ when $U$ is closed. -/
theorem IsPetalFamily.of_isClosed {U : Set (ConicLPParam X Y)} {θbar : ConicLPParam X Y}
    {θp : ℝ → ConicLPParam X Y} (hU : IsClosed U) (hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), θp ε ∈ U)
    (htend : Tendsto θp (𝓝[>] (0 : ℝ)) (𝓝 θbar)) : IsPetalFamily U θbar θp :=
  ⟨hU.mem_of_tendsto htend hev, hev, htend⟩

/-- The constant family $\varepsilon \mapsto \bar{\theta}$ is a petal family whenever
$\bar{\theta} \in U$. -/
theorem isPetalFamily_const {U : Set (ConicLPParam X Y)} {θbar : ConicLPParam X Y}
    (hθ : θbar ∈ U) : IsPetalFamily U θbar (fun _ ↦ θbar) :=
  ⟨hθ, Eventually.of_forall fun _ ↦ hθ, tendsto_const_nhds⟩

end PetalFamily

section CenterFamily

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Center parameter family $\{\theta_\varepsilon^{\mathrm{c}}\}$ in $U \cap
\mathcal{D}_{\mathrm{KKT}}$ converging to $\bar{\theta} \in U \cap
\overline{\mathcal{D}_{\mathrm{KKT}}}$ as $\varepsilon \downarrow 0$. -/
structure IsCenterFamily (K : ProperCone ℝ X) (U : Set (ConicLPParam X Y))
    (θbar : ConicLPParam X Y) (θc : ℝ → ConicLPParam X Y) : Prop where
  /-- Membership $\bar{\theta} \in U$ of the limit parameter. -/
  mem_limit : θbar ∈ U
  /-- Membership $\bar{\theta} \in \overline{\mathcal{D}_{\mathrm{KKT}}}$ of the limit parameter. -/
  mem_closure_kkt : θbar ∈ closure (kktDomain K)
  /-- Eventual membership $\theta_\varepsilon^{\mathrm{c}} \in U \cap \mathcal{D}_{\mathrm{KKT}}$
  for $\varepsilon \downarrow 0$. -/
  eventually_mem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), θc ε ∈ U ∧ θc ε ∈ kktDomain K
  /-- Right-hand convergence $\theta_\varepsilon^{\mathrm{c}} \to \bar{\theta}$ as
  $\varepsilon \downarrow 0$. -/
  tendsto_limit : Tendsto θc (𝓝[>] (0 : ℝ)) (𝓝 θbar)

/-- Constructor for `IsCenterFamily` deducing $\bar{\theta} \in U$ and
$\bar{\theta} \in \overline{\mathcal{D}_{\mathrm{KKT}}}$ automatically when $U$ is closed. -/
theorem IsCenterFamily.of_isClosed {K : ProperCone ℝ X} {U : Set (ConicLPParam X Y)}
    {θbar : ConicLPParam X Y} {θc : ℝ → ConicLPParam X Y} (hU : IsClosed U)
    (hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), θc ε ∈ U ∧ θc ε ∈ kktDomain K)
    (htend : Tendsto θc (𝓝[>] (0 : ℝ)) (𝓝 θbar)) : IsCenterFamily K U θbar θc :=
  ⟨hU.mem_of_tendsto htend (hev.mono fun _ h ↦ h.1),
    isClosed_closure.mem_of_tendsto htend (hev.mono fun _ h ↦ subset_closure h.2), hev, htend⟩

/-- Every center family is in particular a petal family in $U$ with the same limit $\bar{\theta}$.
-/
theorem IsCenterFamily.toIsPetalFamily {K : ProperCone ℝ X} {U : Set (ConicLPParam X Y)}
    {θbar : ConicLPParam X Y} {θc : ℝ → ConicLPParam X Y}
    (hc : IsCenterFamily K U θbar θc) : IsPetalFamily U θbar θc :=
  ⟨hc.mem_limit, hc.eventually_mem.mono fun _ h ↦ h.1, hc.tendsto_limit⟩

end CenterFamily

section SlowRegionFamily

variable {D H : Type*} [NormedAddCommGroup H]

/-- Set of residual-to-distance ratios
$\{\|\delta_\theta(z)\| / \mathrm{dist}(z, \mathrm{Fix}(T_\theta)) \mid z \in S\}$. -/
noncomputable def srRatioSet (T : D → H → H) (θ : D) (S : Set H) : Set ℝ :=
  (fun z ↦ ‖residualMap T θ z‖ / Metric.infDist z (fixedPoints (T θ))) '' S

/-- Definitional equality for `srRatioSet`. -/
theorem srRatioSet_def (T : D → H → H) (θ : D) (S : Set H) :
    srRatioSet T θ S =
      (fun z ↦ ‖residualMap T θ z‖ / Metric.infDist z (fixedPoints (T θ))) '' S := rfl

@[simp, grind =]
theorem mem_srRatioSet_iff {T : D → H → H} {θ : D} {S : Set H} {r : ℝ} :
    r ∈ srRatioSet T θ S ↔
      ∃ z ∈ S, ‖residualMap T θ z‖ / Metric.infDist z (fixedPoints (T θ)) = r := Iff.rfl

/-- Vanishing modulus $\rho_\varepsilon = \sup_{z \in \mathcal{S}_\varepsilon}
\|\delta_{\theta_\varepsilon^{\mathrm{c}}}(z)\| /
\mathrm{dist}(z, \mathrm{Fix}(T_{\theta_\varepsilon^{\mathrm{c}}}))$ of a state-set family
$\{\mathcal{S}_\varepsilon\}$ along $\{\theta_\varepsilon^{\mathrm{c}}\}$. -/
noncomputable def vanishingModulus (T : D → H → H) (θc : ℝ → D) (S : ℝ → Set H) (ε : ℝ) : ℝ :=
  sSup (srRatioSet T (θc ε) (S ε))

/-- Definitional equality for `vanishingModulus`. -/
theorem vanishingModulus_def (T : D → H → H) (θc : ℝ → D) (S : ℝ → Set H) :
    vanishingModulus T θc S = fun ε ↦ sSup (srRatioSet T (θc ε) (S ε)) := rfl

/-- Evaluation formula for `vanishingModulus`. -/
theorem vanishingModulus_apply (T : D → H → H) (θc : ℝ → D) (S : ℝ → Set H) (ε : ℝ) :
    vanishingModulus T θc S ε = sSup (srRatioSet T (θc ε) (S ε)) := rfl

/-- Nonnegativity of `vanishingModulus` at every $\varepsilon \in \mathbb{R}$. -/
theorem vanishingModulus_nonneg (T : D → H → H) (θc : ℝ → D) (S : ℝ → Set H) (ε : ℝ) :
    0 ≤ vanishingModulus T θc S ε :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ div_nonneg (norm_nonneg _) Metric.infDist_nonneg

/-- Slow region (SR) family $\{\mathcal{S}_\varepsilon\}$ of a parameter family
$\{\theta_\varepsilon^{\mathrm{c}}\}$ as $\varepsilon \downarrow 0$:
1. Eventually $\mathcal{S}_\varepsilon \ne \emptyset$ and
   $\mathcal{S}_\varepsilon \cap \mathrm{Fix}(T_{\theta_\varepsilon^{\mathrm{c}}}) = \emptyset$.
2. Eventually the ratio set `srRatioSet` is bounded above.
3. The vanishing modulus $\rho_\varepsilon$ tends to $0$ as $\varepsilon \downarrow 0$. -/
structure IsSlowRegionFamily (T : D → H → H) (θc : ℝ → D) (S : ℝ → Set H) : Prop where
  /-- Eventual nonemptiness of $\mathcal{S}_\varepsilon$ and disjointness from fixed points. -/
  eventually_nonempty_disjoint :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (S ε).Nonempty ∧ Disjoint (S ε) (fixedPoints (T (θc ε)))
  /-- Eventual upper boundedness of the residual-to-distance ratio set. -/
  eventually_bddAbove : ∀ᶠ ε in 𝓝[>] (0 : ℝ), BddAbove (srRatioSet T (θc ε) (S ε))
  /-- Vanishing of $\rho_\varepsilon \to 0$ as $\varepsilon \downarrow 0$. -/
  tendsto_vanishingModulus : Tendsto (vanishingModulus T θc S) (𝓝[>] (0 : ℝ)) (𝓝 0)

/-- Pointwise residual upper bound
$\|\delta_{\theta_\varepsilon^{\mathrm{c}}}(z)\| \le \rho_\varepsilon \cdot
\mathrm{dist}(z, \mathrm{Fix}(T_{\theta_\varepsilon^{\mathrm{c}}}))$ for
$z \in \mathcal{S}_\varepsilon$ with positive distance to
$\mathrm{Fix}(T_{\theta_\varepsilon^{\mathrm{c}}})$. -/
theorem norm_residualMap_le_vanishingModulus_mul_infDist {T : D → H → H} {θc : ℝ → D}
    {S : ℝ → Set H} {ε : ℝ} {z : H}
    (hbdd : BddAbove (srRatioSet T (θc ε) (S ε))) (hz : z ∈ S ε)
    (hpos : 0 < Metric.infDist z (fixedPoints (T (θc ε)))) :
    ‖residualMap T (θc ε) z‖ ≤
      vanishingModulus T θc S ε * Metric.infDist z (fixedPoints (T (θc ε))) :=
  (div_le_iff₀ hpos).mp (le_csSup hbdd ⟨z, hz, rfl⟩)

/-- Pointwise residual upper bound $\|\delta_{\theta_\varepsilon^{\mathrm{c}}}(z)\| \le
L \cdot \mathrm{dist}(z, \mathrm{Fix}(T_{\theta_\varepsilon^{\mathrm{c}}}))$ with $L \ge 0$
certifies both `BddAbove (srRatioSet ...)` and $\rho_\varepsilon \le L$. -/
theorem vanishingModulus_le_of_forall_le {T : D → H → H} {θc : ℝ → D} {S : ℝ → Set H}
    {ε L : ℝ} (hL : 0 ≤ L)
    (hbound : ∀ z ∈ S ε,
      ‖residualMap T (θc ε) z‖ ≤ L * Metric.infDist z (fixedPoints (T (θc ε)))) :
    BddAbove (srRatioSet T (θc ε) (S ε)) ∧ vanishingModulus T θc S ε ≤ L := by
  have hmem_le : ∀ r ∈ srRatioSet T (θc ε) (S ε), r ≤ L := by
    rintro _ ⟨z, hz, rfl⟩; dsimp only
    rcases eq_or_lt_of_le (Metric.infDist_nonneg (x := z) (s := fixedPoints (T (θc ε)))) with
      hd0 | hd_pos
    · rw [← hd0, div_zero]; exact hL
    · exact (div_le_iff₀ hd_pos).mpr (hbound z hz)
  refine ⟨⟨L, hmem_le⟩, ?_⟩
  rcases (S ε).eq_empty_or_nonempty with hEmpty | hne
  · simp [vanishingModulus_apply, srRatioSet_def, hEmpty, hL]
  · exact csSup_le (hne.image _) hmem_le

/-- Majorant criterion for slow region families: if eventually $\mathcal{S}_\varepsilon \ne
\emptyset$ is disjoint from $\mathrm{Fix}(T_{\theta_\varepsilon^{\mathrm{c}}})$ and
$\|\delta_{\theta_\varepsilon^{\mathrm{c}}}(z)\| \le \hat{\rho}_\varepsilon \,
\mathrm{dist}(z, \mathrm{Fix}(T_{\theta_\varepsilon^{\mathrm{c}}}))$ with $\hat{\rho}_\varepsilon
\ge 0$ and $\hat{\rho}_\varepsilon \to 0$, then $\{\mathcal{S}_\varepsilon\}$ is a slow region
family with $\rho_\varepsilon \le \hat{\rho}_\varepsilon$ eventually. -/
theorem isSlowRegionFamily_of_majorant {T : D → H → H} {θc : ℝ → D} {S : ℝ → Set H}
    {ρ_hat : ℝ → ℝ}
    (hS : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (S ε).Nonempty ∧ Disjoint (S ε) (fixedPoints (T (θc ε))))
    (hρ_nonneg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ ρ_hat ε)
    (hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z ∈ S ε,
      ‖residualMap T (θc ε) z‖ ≤ ρ_hat ε * Metric.infDist z (fixedPoints (T (θc ε))))
    (htend : Tendsto ρ_hat (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    IsSlowRegionFamily T θc S ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), vanishingModulus T θc S ε ≤ ρ_hat ε := by
  have hcomb : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      BddAbove (srRatioSet T (θc ε) (S ε)) ∧ vanishingModulus T θc S ε ≤ ρ_hat ε :=
    (hρ_nonneg.and hbound).mono fun _ ⟨h1, h2⟩ ↦ vanishingModulus_le_of_forall_le h1 h2
  have hle : ∀ᶠ ε in 𝓝[>] (0 : ℝ), vanishingModulus T θc S ε ≤ ρ_hat ε := hcomb.mono fun _ h ↦ h.2
  have hvan : Tendsto (vanishingModulus T θc S) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
      (Eventually.of_forall (vanishingModulus_nonneg T θc S)) hle
  exact ⟨⟨hS, hcomb.mono fun _ h ↦ h.1, hvan⟩, hle⟩

/-- Error-bound blowup inequality: if $\rho_\varepsilon > 0$ and $\kappa$ is an error-bound
constant satisfying $\mathrm{dist}(z, \mathrm{Fix}(T_{\theta_\varepsilon^{\mathrm{c}}})) \le
\kappa \|\delta_{\theta_\varepsilon^{\mathrm{c}}}(z)\|$ on $\mathcal{S}_\varepsilon$, then
$\rho_\varepsilon^{-1} \le \kappa$. -/
theorem inv_vanishingModulus_le_errorBound {T : D → H → H} {θc : ℝ → D} {S : ℝ → Set H}
    {ε κ : ℝ} (hpos : 0 < vanishingModulus T θc S ε)
    (herr : ∀ z ∈ S ε,
      Metric.infDist z (fixedPoints (T (θc ε))) ≤ κ * ‖residualMap T (θc ε) z‖) :
    (vanishingModulus T θc S ε)⁻¹ ≤ κ := by
  have hne_bdd : (srRatioSet T (θc ε) (S ε)).Nonempty ∧ BddAbove (srRatioSet T (θc ε) (S ε)) := by
    by_contra hnot; rw [not_and_or] at hnot; rcases hnot with hne | hbdd
    · rw [Set.not_nonempty_iff_eq_empty] at hne; simp [vanishingModulus_apply, hne] at hpos
    · simp [vanishingModulus_apply, csSup_of_not_bddAbove hbdd] at hpos
  obtain ⟨r, ⟨z₀, hz₀, rfl⟩, hr_pos⟩ := (lt_csSup_iff hne_bdd.2 hne_bdd.1).mp hpos
  have hd₀_pos : 0 < Metric.infDist z₀ (fixedPoints (T (θc ε))) := by
    by_contra hd; push Not at hd
    simp [le_antisymm hd Metric.infDist_nonneg] at hr_pos
  have hκ_pos : 0 < κ := by
    by_contra hκ; push Not at hκ
    linarith [herr z₀ hz₀,
      mul_nonpos_of_nonpos_of_nonneg hκ (norm_nonneg (residualMap T (θc ε) z₀))]
  have hmem : ‖residualMap T (θc ε) z₀‖ ≤
      vanishingModulus T θc S ε * Metric.infDist z₀ (fixedPoints (T (θc ε))) :=
    (div_le_iff₀ hd₀_pos).mp (le_csSup hne_bdd.2 ⟨z₀, hz₀, rfl⟩)
  have herr₀ : Metric.infDist z₀ (fixedPoints (T (θc ε))) ≤
      Metric.infDist z₀ (fixedPoints (T (θc ε))) * (vanishingModulus T θc S ε * κ) := by
    calc
      Metric.infDist z₀ (fixedPoints (T (θc ε)))
        ≤ κ * ‖residualMap T (θc ε) z₀‖ := herr z₀ hz₀
      _ ≤ κ * (vanishingModulus T θc S ε * Metric.infDist z₀ (fixedPoints (T (θc ε)))) :=
          mul_le_mul_of_nonneg_left hmem hκ_pos.le
      _ = Metric.infDist z₀ (fixedPoints (T (θc ε))) * (vanishingModulus T θc S ε * κ) := by ring
  exact (inv_le_iff_one_le_mul₀' hpos).mpr
    (le_of_mul_le_mul_left (by simpa using herr₀) hd₀_pos)

end SlowRegionFamily

section SlowRegionStandingHelpers

variable {X Y H : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Under `StandingAssumptions`, every state outside the nonempty fixed-point set of $T_\theta$
($\theta \in U \cap \mathcal{D}_{\mathrm{KKT}}$) has strictly positive Euclidean distance to
$\mathrm{Fix}(T_\theta)$. -/
theorem StandingAssumptions.infDist_fixedPoints_pos {K : ProperCone ℝ X}
    {U : Set (ConicLPParam X Y)} {T : ConicLPParam X Y → H → H}
    {G : ConicLPParam X Y → H →L[ℝ] H} {α : ConicLPParam X Y → ℝ} {m_U M_U : ℝ} {L_U : ℝ → ℝ}
    (h : StandingAssumptions K U T G α m_U M_U L_U) {θ : ConicLPParam X Y}
    (hθU : θ ∈ U) (hθK : θ ∈ kktDomain K) {z : H} (hz : z ∉ fixedPoints (T θ)) :
    0 < Metric.infDist z (fixedPoints (T θ)) :=
  ((h.isClosed_fixedPoints hθU).notMem_iff_infDist_pos
    ((h.fix_nonempty_iff θ hθU).mpr hθK)).mp hz

/-- Under `StandingAssumptions` and `IsCenterFamily`, the vanishing modulus $\rho_\varepsilon$ of
any slow region family is eventually strictly positive. -/
theorem IsSlowRegionFamily.eventually_vanishingModulus_pos {K : ProperCone ℝ X}
    {U : Set (ConicLPParam X Y)} {T : ConicLPParam X Y → H → H}
    {G : ConicLPParam X Y → H →L[ℝ] H} {α : ConicLPParam X Y → ℝ} {m_U M_U : ℝ} {L_U : ℝ → ℝ}
    {θbar : ConicLPParam X Y} {θc : ℝ → ConicLPParam X Y} {S : ℝ → Set H}
    (hAss : StandingAssumptions K U T G α m_U M_U L_U)
    (hCenter : IsCenterFamily K U θbar θc)
    (hSR : IsSlowRegionFamily T θc S) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < vanishingModulus T θc S ε := by
  filter_upwards [hCenter.eventually_mem, hSR.eventually_nonempty_disjoint,
    hSR.eventually_bddAbove] with ε ⟨hθU, hθK⟩ ⟨⟨z, hzS⟩, hdisj⟩ hbdd
  have hz_not_fix : z ∉ fixedPoints (T (θc ε)) := hdisj.notMem_of_mem_left hzS
  have hres_ne : residualMap T (θc ε) z ≠ 0 :=
    mt (residualMap_eq_zero_iff_mem_fixedPoints T (θc ε) z).mp hz_not_fix
  have hd_pos : 0 < Metric.infDist z (fixedPoints (T (θc ε))) :=
    hAss.infDist_fixedPoints_pos hθU hθK hz_not_fix
  exact (div_pos (norm_pos_iff.mpr hres_ne) hd_pos).trans_le (le_csSup hbdd ⟨z, hzS, rfl⟩)

end SlowRegionStandingHelpers

end Papers.arxiv_2609_09449
