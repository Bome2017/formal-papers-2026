module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Aksamit, Małgorzata M. O'Reilly,
   Zbigniew Palmowski, "Sensitivity analysis of Stochastic Fluid Models: Stationary and
   transient quantities with applications", arXiv:2605.21209, https://arxiv.org/abs/2605.21209.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ParametricDeriv
public import PaperLib.Probability.Queueing.StochasticFluid.FluidBlocks

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# Sensitivity Analysis of Stochastic Fluid Models: Definitions and Matrix Calculus Review

Paper-level composite block partitions (`T_⊖⊖`, `T_⊖+`, `T_⊖-`, `T_±0`, selector `[I_- | 0]`),
Section 2.1 matrix derivative calculus instantiations (`eq:mproduct`, `eq:minverse`, matrix power
recursion and closed form, exponential series derivatives, and `eq:exptrick`), and parametric
differentiability and derivative formulas for the fluid generator blocks `Q_{++}`, `Q_{+-}`,
`Q_{--}`, `Q_{-+}` and zero-rate resolvents `(-T_{00} + s I)⁻¹`.

## Main declarations

* Section 2.1 matrix calculus instantiations (`matrixProductDeriv`, `matrixTripleProductDeriv`,
  `matrixInverseDeriv`, `matrixPowDeriv_succ`, `matrixPowDeriv_closed`,
  `coordMatrixDeriv_matrixPow`, `coordMatrixDeriv_exp_smul_series`, `laplace_expDeriv_eq`,
  `laplace_expDeriv_eq_paramDeriv_inv`).
* Composite generator subblocks (`sfmBlockThetaTheta`, `sfmBlockThetaPos`, `sfmBlockThetaNeg`,
  `sfmBlockPosNegZero`, `sfmZeroRowSelector`) with `@[simp]` evaluation APIs.
* Parametric derivative rules for `C_+(θ)⁻¹`, `|C_-(θ)|⁻¹`, zero-rate resolvents
  `(-T_{00}(θ) + s I)⁻¹`, and the complex and real fluid generator blocks
  `Q_{++}`, `Q_{+-}`, `Q_{--}`, `Q_{-+}`.

## Source correspondence

`sens_sfms_2024_v32.tex` (`arXiv:2605.21209`):
* Section 2.1 (`L151-326`): `eq:mproduct`, `eq:minverse`, matrix power and exponential series
  derivatives, `eq:exptrick`.
* Section 2.2 (`L335-428`): partitioned rates `C_+`, `|C_-|`, generator blocks, fluid generator
  blocks `Q_{++}`, `Q_{+-}`, `Q_{--}`, `Q_{-+}`, and zero-rate resolvent derivatives.
* Section 3 (`L719-758`, `L947-986`, `L1337-1361`): `T_{⊖⊖}`, `T_{⊖+}`, `T_{⊖-}`, `T_{±0}`,
  and selector `[I_- | 0]`.

## Formalization notes

Section 2.2 displays `[Q_{++}, Q_{+-}; Q_{++}, Q_{+-}]` instead of
`[Q_{++}, Q_{+-}; Q_{-+}, Q_{--}]` (`L340-348`, repeated on `∂_θ Q` at `L4848-4855`); we use the
standard `2 × 2` generator block layout (`Matrix.fromBlocks Qpp Qpm Qmp Qmm`).
-/

public section

noncomputable section

open Filter Matrix MeasureTheory NormedSpace ProbabilityTheory Topology
open scoped BigOperators Kronecker Matrix Topology

namespace Papers.arxiv_2605_21209

/-! ### 1. Matrix Derivative Calculus Review (Section 2.1) -/

section MatrixCalculusReview

variable {ι m n p 𝕂 : Type*} [RCLike 𝕂] [DecidableEq ι]

/-- `(eq:mproduct)`: parametric product rule
`∂_θ (A(θ) B(θ)) = ∂_θ A(θ) (I ⊗ B(θ)) + A(θ) ∂_θ B(θ)`. -/
theorem matrixProductDeriv [Fintype ι] [Fintype n] {A : (ι → ℝ) → Matrix m n 𝕂}
    {B : (ι → ℝ) → Matrix n p 𝕂} {θ : ι → ℝ} (hA : IsParamDiffAt A θ)
    (hB : IsParamDiffAt B θ) :
    paramDeriv (fun θ' ↦ A θ' * B θ') θ =
      paramDeriv A θ * ((1 : Matrix ι ι 𝕂) ⊗ₖ B θ) + A θ * paramDeriv B θ :=
  paramDeriv_mul hA hB

/-- Triple matrix product rule for `A(θ) B(θ) C(θ)` in block-concatenated Kronecker form. -/
theorem matrixTripleProductDeriv [Fintype ι] [Fintype n] [Fintype p] {q : Type*}
    {A : (ι → ℝ) → Matrix m n 𝕂} {B : (ι → ℝ) → Matrix n p 𝕂}
    {C : (ι → ℝ) → Matrix p q 𝕂} {θ : ι → ℝ}
    (hA : IsParamDiffAt A θ) (hB : IsParamDiffAt B θ) (hC : IsParamDiffAt C θ) :
    paramDeriv (fun θ' ↦ A θ' * B θ' * C θ') θ =
      paramDeriv A θ * ((1 : Matrix ι ι 𝕂) ⊗ₖ (B θ * C θ)) +
        A θ * paramDeriv B θ * ((1 : Matrix ι ι 𝕂) ⊗ₖ C θ) +
        A θ * B θ * paramDeriv C θ := by
  have hAB : IsParamDiffAt (fun θ' ↦ A θ' * B θ') θ := hA.mul hB
  rw [paramDeriv_mul hAB hC, paramDeriv_mul hA hB, Matrix.add_mul,
    mul_one_kronecker_assoc_right, Matrix.mul_assoc]

/-- `(eq:minverse)`: parametric matrix inverse rule
`∂_θ (A(θ)⁻¹) = -(A(θ)⁻¹) (∂_θ A(θ)) (I ⊗ A(θ)⁻¹)`. -/
theorem matrixInverseDeriv [Fintype ι] [Fintype n] [DecidableEq n]
    {A : (ι → ℝ) → Matrix n n 𝕂} {θ : ι → ℝ}
    (hA : IsParamDiffAt A θ) (hu : IsUnit (A θ)) :
    paramDeriv (fun θ' ↦ (A θ')⁻¹) θ =
      -(A θ)⁻¹ * paramDeriv A θ * ((1 : Matrix ι ι 𝕂) ⊗ₖ (A θ)⁻¹) :=
  paramDeriv_inv hA hu

/-- Recursive matrix power rule (`L207-233`):
`∂_θ (A^{r+1}) = ∂_θ (A^r) (I ⊗ A) + A^r ∂_θ A`. -/
theorem matrixPowDeriv_succ [Fintype ι] [Fintype n] [DecidableEq n]
    {A : (ι → ℝ) → Matrix n n 𝕂} {θ : ι → ℝ} (hA : IsParamDiffAt A θ) (r : ℕ) :
    paramDeriv (fun θ' ↦ A θ' ^ (r + 1)) θ =
      paramDeriv (fun θ' ↦ A θ' ^ r) θ * ((1 : Matrix ι ι 𝕂) ⊗ₖ A θ) +
        A θ ^ r * paramDeriv A θ :=
  (hA.hasParamDerivAt.pow_succ r (hA.pow r).hasParamDerivAt).paramDeriv_eq

/-- Closed-form matrix power rule (`L235-255`) in block-concatenated form. -/
theorem matrixPowDeriv_closed [Fintype ι] [Fintype n] [DecidableEq n]
    {A : (ι → ℝ) → Matrix n n 𝕂} {θ : ι → ℝ} (hA : IsParamDiffAt A θ) (r : ℕ) :
    paramDeriv (fun θ' ↦ A θ' ^ r) θ =
      ∑ q ∈ Finset.range r,
        A θ ^ q * paramDeriv A θ * ((1 : Matrix ι ι 𝕂) ⊗ₖ (A θ ^ (r - 1 - q))) :=
  paramDeriv_pow hA r

/-- Coordinate-slice form of the closed-form matrix power derivative (`L235-255`). -/
theorem coordMatrixDeriv_matrixPow [Fintype n] [DecidableEq n]
    {A : (ι → ℝ) → Matrix n n 𝕂} {θ : ι → ℝ} (hA : IsParamDiffAt A θ) (r : ℕ) (k : ι) :
    coordMatrixDeriv (fun θ' ↦ A θ' ^ r) θ k =
      ∑ q ∈ Finset.range r, A θ ^ q * coordMatrixDeriv A θ k * A θ ^ (r - 1 - q) :=
  coordMatrixDeriv_pow hA r k

open scoped Matrix.Norms.L2Operator in
/-- Series representation of the parametric matrix exponential derivative (`L257-278`):
`∂_{θ_k} exp(x • A θ) =
  ∑' r ≥ 0, (x^(r+1)/(r+1)!) • ∑ q ≤ r, A(θ)^q (∂_{θ_k} A θ) A(θ)^{r - q}`. -/
theorem coordMatrixDeriv_exp_smul_series [Fintype n] [DecidableEq n]
    {A : (ι → ℝ) → Matrix n n 𝕂} {θ : ι → ℝ} (hA : IsParamDiffAt A θ)
    (k : ι) (x : ℝ) (i j : n) :
    coordMatrixDeriv (fun θ' ↦ NormedSpace.exp (x • A θ')) θ k i j =
      ∑' r : ℕ, (x ^ (r + 1) / ((r + 1).factorial : ℝ)) •
        ((∑ q ∈ Finset.range (r + 1),
          A θ ^ q * coordMatrixDeriv A θ k * A θ ^ (r - q)) i j) := by
  let : NormedAlgebra ℝ (Matrix n n 𝕂) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ (Matrix n n 𝕂) := TauCeti.normedAlgebraRatOfReal
  classical
  let entryCLM (a b : n) : Matrix n n 𝕂 →L[ℝ] 𝕂 :=
    (Matrix.entryLinearMap ℝ 𝕂 a b).mkContinuous 1 fun M ↦ by
      simpa only [one_mul, Matrix.entryLinearMap_apply] using Matrix.norm_apply_le_l2_opNorm M a b
  let B : (Unit → ℝ) → Matrix n n 𝕂 := fun u ↦ x • A (Function.update θ k (u ()))
  have hB_diff : IsParamDiffAt B (fun _ ↦ θ k) := fun _ a b ↦ by
    have hupd : (fun t : ℝ ↦ B (Function.update (fun _ ↦ θ k) () t) a b) =
        fun t : ℝ ↦ x • A (Function.update θ k t) a b := by
      funext t; simp [B]
    rw [hupd]
    exact (hA k a b).const_smul x
  have hB_eq : B (fun _ ↦ θ k) = x • A θ := by simp [B]
  have hDB_eq : coordMatrixDeriv B (fun _ ↦ θ k) () = x • coordMatrixDeriv A θ k := by
    ext a b
    have hupd : (fun t : ℝ ↦ B (Function.update (fun _ ↦ θ k) () t) a b) =
        fun t : ℝ ↦ x • A (Function.update θ k t) a b := by
      funext t; simp [B]
    rw [coordMatrixDeriv_apply, hupd]
    have hda : HasDerivAt (fun t : ℝ ↦ x • A (Function.update θ k t) a b)
        (x • coordMatrixDeriv A θ k a b) (θ k) :=
      ((hA k a b).hasDerivAt).const_smul x
    exact hda.deriv
  have hB_deriv : ∀ a b : n, HasDerivAt (fun t : ℝ ↦ B (Function.update (fun _ ↦ θ k) () t) a b)
      (coordMatrixDeriv B (fun _ ↦ θ k) () a b) (θ k) := fun a b ↦
    (hB_diff () a b).hasDerivAt
  have hmat : HasDerivAt (fun t : ℝ ↦ B (Function.update (fun _ ↦ θ k) () t))
      (x • coordMatrixDeriv A θ k) (θ k) := by
    rw [← hDB_eq]
    have hsum : HasDerivAt
        (fun t : ℝ ↦ ∑ a : n, ∑ b : n,
          B (Function.update (fun _ ↦ θ k) () t) a b • Matrix.single a b (1 : 𝕂))
        (∑ a : n, ∑ b : n,
          coordMatrixDeriv B (fun _ ↦ θ k) () a b • Matrix.single a b (1 : 𝕂)) (θ k) := by
      refine HasDerivAt.fun_sum fun a _ ↦ HasDerivAt.fun_sum fun b _ ↦ ?_
      let sCLM : 𝕂 →L[ℝ] Matrix n n 𝕂 :=
        LinearMap.mkContinuous
          { toFun := fun c ↦ c • Matrix.single a b (1 : 𝕂)
            map_add' := fun u v ↦ add_smul u v _
            map_smul' := fun r c ↦ by simp [RCLike.real_smul_eq_coe_mul, mul_smul] }
          ‖Matrix.single a b (1 : 𝕂)‖
          fun c ↦ (norm_smul_le c _).trans_eq (mul_comm _ _)
      exact sCLM.hasFDerivAt.comp_hasDerivAt (θ k) (hB_deriv a b)
    refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
    · ext u v; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
    · ext u v; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  have hd : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (x • A (Function.update θ k t)))
      (TauCeti.expFDeriv ℝ (x • A θ) (x • coordMatrixDeriv A θ k)) (θ k) := by
    have h1 := ((TauCeti.hasFDerivAt_exp (𝕂 := ℝ) (x • A θ)).comp_hasDerivAt_of_eq (θ k) hmat
      hB_eq.symm).congr_deriv rfl
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
    simp [B]
  have hentry : coordMatrixDeriv (fun θ' ↦ NormedSpace.exp (x • A θ')) θ k i j =
      entryCLM i j (TauCeti.expFDeriv ℝ (x • A θ) (x • coordMatrixDeriv A θ k)) := by
    rw [coordMatrixDeriv_apply]
    change deriv (fun t ↦ entryCLM i j (NormedSpace.exp (x • A (Function.update θ k t)))) (θ k) = _
    exact ((entryCLM i j).hasFDerivAt.comp_hasDerivAt (θ k) hd).deriv
  have hsum := (entryCLM i j).hasSum
    ((TauCeti.summable_expFDerivTerm_apply (𝕂 := ℝ) (x • A θ)
      (x • coordMatrixDeriv A θ k)).hasSum)
  rw [← TauCeti.expFDeriv_apply (𝕂 := ℝ)] at hsum
  rw [hentry, ← hsum.tsum_eq]
  refine tsum_congr fun r ↦ ?_
  rw [TauCeti.expFDerivTerm_apply]
  have hpow : ∀ q ≤ r, (x • A θ) ^ (r - q) * (x • coordMatrixDeriv A θ k) * (x • A θ) ^ q =
      (x ^ (r + 1) : ℝ) • (A θ ^ (r - q) * coordMatrixDeriv A θ k * A θ ^ q) := fun q hq ↦ by
    simp only [smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    rw [← pow_succ', ← pow_add]
    congr 1
    omega
  have hsum_eq : ∑ q ∈ Finset.range (r + 1),
        (x • A θ) ^ (r - q) * (x • coordMatrixDeriv A θ k) * (x • A θ) ^ q =
      (x ^ (r + 1) : ℝ) • ∑ q ∈ Finset.range (r + 1),
        A θ ^ q * coordMatrixDeriv A θ k * A θ ^ (r - q) := by
    calc ∑ q ∈ Finset.range (r + 1),
          (x • A θ) ^ (r - q) * (x • coordMatrixDeriv A θ k) * (x • A θ) ^ q
        = ∑ q ∈ Finset.range (r + 1),
            (x ^ (r + 1) : ℝ) • (A θ ^ (r - q) * coordMatrixDeriv A θ k * A θ ^ q) :=
          Finset.sum_congr rfl fun q hq ↦ hpow q (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq))
      _ = (x ^ (r + 1) : ℝ) • ∑ q ∈ Finset.range (r + 1),
            A θ ^ (r - q) * coordMatrixDeriv A θ k * A θ ^ q := Finset.smul_sum.symm
      _ = (x ^ (r + 1) : ℝ) • ∑ q ∈ Finset.range (r + 1),
            A θ ^ q * coordMatrixDeriv A θ k * A θ ^ (r - q) := by
          congr 1
          rw [← Finset.sum_range_reflect (fun q ↦ A θ ^ q * coordMatrixDeriv A θ k * A θ ^ (r - q))
            (r + 1)]
          exact Finset.sum_congr rfl fun q hq ↦ by
            have hqr : q ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
            simp only [Nat.add_sub_cancel, Nat.sub_sub_self hqr]
  rw [hsum_eq, smul_smul]
  change entryCLM i j (((↑(r + 1).factorial)⁻¹ * x ^ (r + 1) : ℝ) •
      ∑ q ∈ Finset.range (r + 1), A θ ^ q * coordMatrixDeriv A θ k * A θ ^ (r - q)) = _
  rw [map_smul]
  simp only [entryCLM, LinearMap.mkContinuous_apply, Matrix.entryLinearMap_apply,
    div_eq_mul_inv, mul_comm]

/-- `(eq:exptrick)` (`L286-325`): Laplace transform of `∂_θ exp(x • A θ)` at rate `v > M`,
where `HasExpGrowthBound (A θ) C M`. -/
theorem laplace_expDeriv_eq [Fintype ι] [Fintype n] [DecidableEq n]
    {A : (ι → ℝ) → Matrix n n 𝕂} {θ : ι → ℝ} (hA : IsParamDiffAt A θ)
    {C M v : ℝ} (hg : HasExpGrowthBound (A θ) C M) (hv : M < v) (i j : n) (k : ι) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-v * x) •
        paramDeriv (fun θ' ↦ NormedSpace.exp (x • A θ')) θ i (k, j) =
      ((A θ - (v : 𝕂) • (1 : Matrix n n 𝕂))⁻¹ * paramDeriv A θ *
        ((1 : Matrix ι ι 𝕂) ⊗ₖ (A θ - (v : 𝕂) • (1 : Matrix n n 𝕂))⁻¹)) i (k, j) :=
  laplace_paramDeriv_exp_smul_eq hA hg hv i j k

/-- Resolvent-derivative form of `(eq:exptrick)`:
`∫₀^∞ e^{-vx} ∂_θ exp(x • A θ) dx = ∂_θ ((v I - A)⁻¹)(θ)`. -/
theorem laplace_expDeriv_eq_paramDeriv_inv [Fintype n] [DecidableEq n]
    {A : (ι → ℝ) → Matrix n n 𝕂} {θ : ι → ℝ} (hA : IsParamDiffAt A θ)
    {C M v : ℝ} (hg : HasExpGrowthBound (A θ) C M) (hv : M < v) (i j : n) (k : ι) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-v * x) •
        paramDeriv (fun θ' ↦ NormedSpace.exp (x • A θ')) θ i (k, j) =
      paramDeriv (fun θ' ↦ ((v : 𝕂) • (1 : Matrix n n 𝕂) - A θ')⁻¹) θ i (k, j) :=
  laplace_paramDeriv_exp_smul_eq_paramDeriv_inv hA hg hv i j k

end MatrixCalculusReview

/-! ### 2. Composite Generator Subblocks and Fluid Block Parametric Derivatives -/

section CompositeBlocks

variable {Spos Sneg Szero R : Type*}

/-- Non-positive generator subblock `T_{⊖⊖} = [[T_{--}, T_{-0}], [T_{0-}, T_{00}]]`. -/
def sfmBlockThetaTheta (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) R) :
    Matrix (Sneg ⊕ Szero) (Sneg ⊕ Szero) R :=
  sfmBlockNonpos T

/-- Transition block from non-positive to positive phases:
`T_{⊖+} = [T_{-+}; T_{0+}]`. -/
def sfmBlockThetaPos (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) R) :
    Matrix (Sneg ⊕ Szero) Spos R :=
  sfmBlockNonposToPos T

/-- Transition block from non-positive to negative phases:
`T_{⊖-} = [T_{--}; T_{0-}]`. -/
def sfmBlockThetaNeg (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) R) :
    Matrix (Sneg ⊕ Szero) Sneg R :=
  Matrix.fromRows (sfmBlockMM T) (sfmBlock0M T)

/-- Transition block from active phases to zero-rate phases:
`T_{±0} = [T_{+0}; T_{-0}]`. -/
def sfmBlockPosNegZero (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) R) :
    Matrix (Spos ⊕ Sneg) Szero R :=
  sfmBlockActiveToZero T

/-- Selector matrix `[I_- | 0]` projecting rows of `Sneg ⊕ Szero` to `Sneg`. -/
def sfmZeroRowSelector (Sneg Szero R : Type*) [Zero R] [One R] [DecidableEq Sneg] :
    Matrix Sneg (Sneg ⊕ Szero) R :=
  Matrix.fromCols (1 : Matrix Sneg Sneg R) (0 : Matrix Sneg Szero R)

lemma sfmBlockThetaTheta_def (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) R) :
    sfmBlockThetaTheta T = sfmBlockNonpos T := by unfold sfmBlockThetaTheta; rfl
lemma sfmBlockThetaPos_def (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) R) :
    sfmBlockThetaPos T = sfmBlockNonposToPos T := by unfold sfmBlockThetaPos; rfl
lemma sfmBlockThetaNeg_def (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) R) :
    sfmBlockThetaNeg T = Matrix.fromRows (sfmBlockMM T) (sfmBlock0M T) := by
  unfold sfmBlockThetaNeg; rfl
lemma sfmBlockPosNegZero_def (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) R) :
    sfmBlockPosNegZero T = sfmBlockActiveToZero T := by unfold sfmBlockPosNegZero; rfl
lemma sfmZeroRowSelector_def [Zero R] [One R] [DecidableEq Sneg] :
    sfmZeroRowSelector Sneg Szero R =
      Matrix.fromCols (1 : Matrix Sneg Sneg R) (0 : Matrix Sneg Szero R) := by
  unfold sfmZeroRowSelector; rfl

@[simp] lemma sfmBlockThetaTheta_apply_inl_inl (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero)
    ((Spos ⊕ Sneg) ⊕ Szero) R) (j₁ j₂ : Sneg) :
    sfmBlockThetaTheta T (.inl j₁) (.inl j₂) = sfmBlockMM T j₁ j₂ := by
  rw [sfmBlockThetaTheta_def, sfmBlockNonpos_apply_inl_inl, sfmBlockMM_apply]
@[simp] lemma sfmBlockThetaTheta_apply_inl_inr (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero)
    ((Spos ⊕ Sneg) ⊕ Szero) R) (j : Sneg) (k : Szero) :
    sfmBlockThetaTheta T (.inl j) (.inr k) = sfmBlockM0 T j k := by
  rw [sfmBlockThetaTheta_def, sfmBlockNonpos_apply_inl_inr, sfmBlockM0_apply]
@[simp] lemma sfmBlockThetaTheta_apply_inr_inl (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero)
    ((Spos ⊕ Sneg) ⊕ Szero) R) (k : Szero) (j : Sneg) :
    sfmBlockThetaTheta T (.inr k) (.inl j) = sfmBlock0M T k j := by
  rw [sfmBlockThetaTheta_def, sfmBlockNonpos_apply_inr_inl, sfmBlock0M_apply]
@[simp] lemma sfmBlockThetaTheta_apply_inr_inr (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero)
    ((Spos ⊕ Sneg) ⊕ Szero) R) (k l : Szero) :
    sfmBlockThetaTheta T (.inr k) (.inr l) = sfmBlock00 T k l := by
  rw [sfmBlockThetaTheta_def, sfmBlockNonpos_apply_inr_inr, sfmBlock00_apply]
@[simp] lemma sfmBlockThetaPos_apply_inl (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero)
    ((Spos ⊕ Sneg) ⊕ Szero) R) (j : Sneg) (i : Spos) :
    sfmBlockThetaPos T (.inl j) i = sfmBlockMP T j i := by
  rw [sfmBlockThetaPos_def, sfmBlockNonposToPos_apply_inl, sfmBlockMP_apply]
@[simp] lemma sfmBlockThetaPos_apply_inr (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero)
    ((Spos ⊕ Sneg) ⊕ Szero) R) (k : Szero) (i : Spos) :
    sfmBlockThetaPos T (.inr k) i = sfmBlock0P T k i := by
  rw [sfmBlockThetaPos_def, sfmBlockNonposToPos_apply_inr, sfmBlock0P_apply]
@[simp] lemma sfmBlockThetaNeg_apply_inl (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero)
    ((Spos ⊕ Sneg) ⊕ Szero) R) (j₁ j₂ : Sneg) :
    sfmBlockThetaNeg T (.inl j₁) j₂ = sfmBlockMM T j₁ j₂ := by
  rw [sfmBlockThetaNeg_def, Matrix.fromRows_apply_inl]
@[simp] lemma sfmBlockThetaNeg_apply_inr (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero)
    ((Spos ⊕ Sneg) ⊕ Szero) R) (k : Szero) (j : Sneg) :
    sfmBlockThetaNeg T (.inr k) j = sfmBlock0M T k j := by
  rw [sfmBlockThetaNeg_def, Matrix.fromRows_apply_inr]
@[simp] lemma sfmBlockPosNegZero_apply_inl (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero)
    ((Spos ⊕ Sneg) ⊕ Szero) R) (i : Spos) (k : Szero) :
    sfmBlockPosNegZero T (.inl i) k = sfmBlockP0 T i k := by
  rw [sfmBlockPosNegZero_def, sfmBlockActiveToZero_apply_inl, sfmBlockP0_apply]
@[simp] lemma sfmBlockPosNegZero_apply_inr (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero)
    ((Spos ⊕ Sneg) ⊕ Szero) R) (j : Sneg) (k : Szero) :
    sfmBlockPosNegZero T (.inr j) k = sfmBlockM0 T j k := by
  rw [sfmBlockPosNegZero_def, sfmBlockActiveToZero_apply_inr, sfmBlockM0_apply]

@[simp] lemma sfmZeroRowSelector_apply_inl [Zero R] [One R] [DecidableEq Sneg] (j₁ j₂ : Sneg) :
    sfmZeroRowSelector Sneg Szero R j₁ (.inl j₂) = if j₁ = j₂ then 1 else 0 := by
  rw [sfmZeroRowSelector_def, Matrix.fromCols_apply_inl, Matrix.one_apply]
@[simp] lemma sfmZeroRowSelector_apply_inr [Zero R] [One R] [DecidableEq Sneg]
    (j : Sneg) (k : Szero) :
    sfmZeroRowSelector Sneg Szero R j (.inr k) = 0 := by
  rw [sfmZeroRowSelector_def, Matrix.fromCols_apply_inr, Matrix.zero_apply]

@[simp] lemma sfmBlockThetaTheta_map {R' : Type*} (f : R → R')
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) R) :
    sfmBlockThetaTheta (T.map f) = (sfmBlockThetaTheta T).map f := by
  rw [sfmBlockThetaTheta_def, sfmBlockNonpos_map, sfmBlockThetaTheta_def]
@[simp] lemma sfmBlockThetaPos_map {R' : Type*} (f : R → R')
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) R) :
    sfmBlockThetaPos (T.map f) = (sfmBlockThetaPos T).map f := by
  rw [sfmBlockThetaPos_def, sfmBlockNonposToPos_map, sfmBlockThetaPos_def]
@[simp] lemma sfmBlockThetaNeg_map {R' : Type*} (f : R → R')
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) R) :
    sfmBlockThetaNeg (T.map f) = (sfmBlockThetaNeg T).map f := by
  ext (j | k) j' <;> simp
@[simp] lemma sfmBlockPosNegZero_map {R' : Type*} (f : R → R')
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) R) :
    sfmBlockPosNegZero (T.map f) = (sfmBlockPosNegZero T).map f := by
  rw [sfmBlockPosNegZero_def, sfmBlockActiveToZero_map, sfmBlockPosNegZero_def]

lemma sfmZeroRowSelector_mul_col [NonAssocSemiring R]
    [DecidableEq Sneg] [Fintype Sneg] [Fintype Szero] {R' : Type*}
    (M : Matrix (Sneg ⊕ Szero) R' R) :
    (sfmZeroRowSelector Sneg Szero R * M) = fun j k ↦ M (.inl j) k := by
  ext j k
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp [sfmZeroRowSelector_apply_inl, sfmZeroRowSelector_apply_inr]

end CompositeBlocks

/-! ### 3. Parametric Block Derivatives and Fluid Block Derivatives -/

section BlockParamDeriv

variable {ι Spos Sneg Szero : Type*} [DecidableEq ι]

section SubblockDiff

variable {T : (ι → ℝ) → Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ} {θ : ι → ℝ}

/-- Generator blocks `sfmBlock{PP,PM,P0,MP,MM,M0,0P,0M,00}` and composite blocks are
parametrically differentiable whenever `T` is. -/
theorem isParamDiffAt_sfmBlockPP (hT : IsParamDiffAt T θ) :
    IsParamDiffAt (fun θ' ↦ sfmBlockPP (T θ')) θ := fun k i j ↦ hT k (.inl (.inl i)) (.inl (.inl j))
theorem isParamDiffAt_sfmBlockPM (hT : IsParamDiffAt T θ) :
    IsParamDiffAt (fun θ' ↦ sfmBlockPM (T θ')) θ := fun k i j ↦ hT k (.inl (.inl i)) (.inl (.inr j))
theorem isParamDiffAt_sfmBlockP0 (hT : IsParamDiffAt T θ) :
    IsParamDiffAt (fun θ' ↦ sfmBlockP0 (T θ')) θ := fun k i j ↦ hT k (.inl (.inl i)) (.inr j)
theorem isParamDiffAt_sfmBlockMP (hT : IsParamDiffAt T θ) :
    IsParamDiffAt (fun θ' ↦ sfmBlockMP (T θ')) θ := fun k i j ↦ hT k (.inl (.inr i)) (.inl (.inl j))
theorem isParamDiffAt_sfmBlockMM (hT : IsParamDiffAt T θ) :
    IsParamDiffAt (fun θ' ↦ sfmBlockMM (T θ')) θ := fun k i j ↦ hT k (.inl (.inr i)) (.inl (.inr j))
theorem isParamDiffAt_sfmBlockM0 (hT : IsParamDiffAt T θ) :
    IsParamDiffAt (fun θ' ↦ sfmBlockM0 (T θ')) θ := fun k i j ↦ hT k (.inl (.inr i)) (.inr j)
theorem isParamDiffAt_sfmBlock0P (hT : IsParamDiffAt T θ) :
    IsParamDiffAt (fun θ' ↦ sfmBlock0P (T θ')) θ := fun k i j ↦ hT k (.inr i) (.inl (.inl j))
theorem isParamDiffAt_sfmBlock0M (hT : IsParamDiffAt T θ) :
    IsParamDiffAt (fun θ' ↦ sfmBlock0M (T θ')) θ := fun k i j ↦ hT k (.inr i) (.inl (.inr j))
theorem isParamDiffAt_sfmBlock00 (hT : IsParamDiffAt T θ) :
    IsParamDiffAt (fun θ' ↦ sfmBlock00 (T θ')) θ := fun k i j ↦ hT k (.inr i) (.inr j)
theorem isParamDiffAt_sfmBlockThetaTheta (hT : IsParamDiffAt T θ) :
    IsParamDiffAt (fun θ' ↦ sfmBlockThetaTheta (T θ')) θ := by
  rintro k (i | i) (j | j) <;>
    simp only [sfmBlockThetaTheta_apply_inl_inl, sfmBlockThetaTheta_apply_inl_inr,
      sfmBlockThetaTheta_apply_inr_inl, sfmBlockThetaTheta_apply_inr_inr] <;>
    exact hT k _ _
theorem isParamDiffAt_sfmBlockThetaPos (hT : IsParamDiffAt T θ) :
    IsParamDiffAt (fun θ' ↦ sfmBlockThetaPos (T θ')) θ := by
  rintro k (i | i) j <;>
    simp only [sfmBlockThetaPos_apply_inl, sfmBlockThetaPos_apply_inr] <;>
    exact hT k _ _
theorem isParamDiffAt_sfmBlockPosNegZero (hT : IsParamDiffAt T θ) :
    IsParamDiffAt (fun θ' ↦ sfmBlockPosNegZero (T θ')) θ := by
  rintro k (i | i) j <;>
    simp only [sfmBlockPosNegZero_apply_inl, sfmBlockPosNegZero_apply_inr] <;>
    exact hT k _ _

end SubblockDiff

section RateAndResolventDeriv

/-- `C_+` and `|C_-|` are parametrically differentiable when entrywise rate functions are. -/
theorem isParamDiffAt_fluidCPos [DecidableEq Spos] {cPos : (ι → ℝ) → Spos → ℝ} {θ : ι → ℝ}
    (hc : ∀ k i, DifferentiableAt ℝ (fun t ↦ cPos (Function.update θ k t) i) (θ k)) :
    IsParamDiffAt (fun θ' ↦ fluidCPos (cPos θ')) θ := fun k i j ↦ by
  by_cases hij : i = j
  · subst hij; simpa [fluidCPos_def] using hc k i
  · simp [hij]

theorem isParamDiffAt_fluidAbsCNeg [DecidableEq Sneg] {cNeg : (ι → ℝ) → Sneg → ℝ} {θ : ι → ℝ}
    (hcn : ∀ θ' j, cNeg θ' j < 0)
    (hc : ∀ k j, DifferentiableAt ℝ (fun t ↦ cNeg (Function.update θ k t) j) (θ k)) :
    IsParamDiffAt (fun θ' ↦ fluidAbsCNeg (cNeg θ')) θ := fun k i j ↦ by
  by_cases hij : i = j
  · subst hij
    have hneg : (fun t ↦ fluidAbsCNeg (cNeg (Function.update θ k t)) i i) =
        fun t ↦ -(cNeg (Function.update θ k t) i) := by
      funext t; simp [fluidAbsCNeg_diag, abs_of_neg (hcn _ i)]
    rw [hneg]; exact (hc k i).neg
  · simp [hij]

/-- Inverse positive-rate derivative (`L957-964`):
`∂_θ (C_+(θ)⁻¹) = -C_+(θ)⁻¹ (∂_θ C_+(θ)) (I ⊗ C_+(θ)⁻¹)`. -/
theorem paramDeriv_fluidCPos_inv [Fintype ι] [Fintype Spos] [DecidableEq Spos]
    {cPos : (ι → ℝ) → Spos → ℝ} {θ : ι → ℝ}
    (hc : IsParamDiffAt (fun θ' ↦ fluidCPos (cPos θ')) θ) (hpos : ∀ i, cPos θ i ≠ 0) :
    paramDeriv (fun θ' ↦ (fluidCPos (cPos θ'))⁻¹) θ =
      -(fluidCPos (cPos θ))⁻¹ * paramDeriv (fun θ' ↦ fluidCPos (cPos θ')) θ *
        ((1 : Matrix ι ι ℝ) ⊗ₖ (fluidCPos (cPos θ))⁻¹) :=
  paramDeriv_inv hc (isUnit_fluidCPos hpos)

/-- Inverse negative-rate magnitude derivative (`L966-974`):
`∂_θ (|C_-(θ)|⁻¹) = -|C_-(θ)|⁻¹ (∂_θ |C_-(θ)|) (I ⊗ |C_-(θ)|⁻¹)`. -/
theorem paramDeriv_fluidAbsCNeg_inv [Fintype ι] [Fintype Sneg] [DecidableEq Sneg]
    {cNeg : (ι → ℝ) → Sneg → ℝ} {θ : ι → ℝ}
    (hc : IsParamDiffAt (fun θ' ↦ fluidAbsCNeg (cNeg θ')) θ) (hneg : ∀ j, cNeg θ j ≠ 0) :
    paramDeriv (fun θ' ↦ (fluidAbsCNeg (cNeg θ'))⁻¹) θ =
      -(fluidAbsCNeg (cNeg θ))⁻¹ * paramDeriv (fun θ' ↦ fluidAbsCNeg (cNeg θ')) θ *
        ((1 : Matrix ι ι ℝ) ⊗ₖ (fluidAbsCNeg (cNeg θ))⁻¹) :=
  paramDeriv_inv hc (isUnit_fluidAbsCNeg hneg)

/-- Complex inverse positive-rate derivative (`C_+(θ)⁻¹` over `ℂ`). -/
theorem paramDeriv_fluidCPos_inv_complex [Fintype ι] [Fintype Spos] [DecidableEq Spos]
    {cPos : (ι → ℝ) → Spos → ℝ} {θ : ι → ℝ}
    (hc : IsParamDiffAt (fun θ' ↦ fluidCPos (cPos θ')) θ) (hpos : ∀ i, cPos θ i ≠ 0) :
    paramDeriv (fun θ' ↦ ((fluidCPos (cPos θ')).map Complex.ofRealHom)⁻¹) θ =
      -((fluidCPos (cPos θ)).map Complex.ofRealHom)⁻¹ *
        paramDeriv (fun θ' ↦ (fluidCPos (cPos θ')).map Complex.ofRealHom) θ *
        ((1 : Matrix ι ι ℂ) ⊗ₖ ((fluidCPos (cPos θ)).map Complex.ofRealHom)⁻¹) :=
  paramDeriv_inv hc.map_ofReal (isUnit_map_ofReal_fluidCPos hpos)

/-- Complex inverse negative-rate magnitude derivative (`|C_-(θ)|⁻¹` over `ℂ`). -/
theorem paramDeriv_fluidAbsCNeg_inv_complex [Fintype ι] [Fintype Sneg] [DecidableEq Sneg]
    {cNeg : (ι → ℝ) → Sneg → ℝ} {θ : ι → ℝ}
    (hc : IsParamDiffAt (fun θ' ↦ fluidAbsCNeg (cNeg θ')) θ) (hneg : ∀ j, cNeg θ j ≠ 0) :
    paramDeriv (fun θ' ↦ ((fluidAbsCNeg (cNeg θ')).map Complex.ofRealHom)⁻¹) θ =
      -((fluidAbsCNeg (cNeg θ)).map Complex.ofRealHom)⁻¹ *
        paramDeriv (fun θ' ↦ (fluidAbsCNeg (cNeg θ')).map Complex.ofRealHom) θ *
        ((1 : Matrix ι ι ℂ) ⊗ₖ ((fluidAbsCNeg (cNeg θ)).map Complex.ofRealHom)⁻¹) :=
  paramDeriv_inv hc.map_ofReal (isUnit_map_ofReal_fluidAbsCNeg hneg)

/-- Parametric derivative of `(-T_{00}(θ) + sI)⁻¹ = (sI - T_{00}(θ))⁻¹` (`L2737-2747`):
`∂_θ (sI - T_{00}(θ))⁻¹ = (sI - T_{00}(θ))⁻¹ (∂_θ T_{00}(θ)) (I ⊗ (sI - T_{00}(θ))⁻¹)`. -/
theorem paramDeriv_zeroResolvent [Fintype ι] [Fintype Szero] [DecidableEq Szero]
    {T : (ι → ℝ) → Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ}
    {θ : ι → ℝ} (hT : IsParamDiffAt T θ) {s : ℂ}
    (hs : IsUnit (s • (1 : Matrix Szero Szero ℂ) - (sfmBlock00 (T θ)).map Complex.ofRealHom)) :
    paramDeriv (fun θ' ↦
        (s • (1 : Matrix Szero Szero ℂ) - (sfmBlock00 (T θ')).map Complex.ofRealHom)⁻¹) θ =
      (s • (1 : Matrix Szero Szero ℂ) - (sfmBlock00 (T θ)).map Complex.ofRealHom)⁻¹ *
        paramDeriv (fun θ' ↦ (sfmBlock00 (T θ')).map Complex.ofRealHom) θ *
        ((1 : Matrix ι ι ℂ) ⊗ₖ
          (s • (1 : Matrix Szero Szero ℂ) - (sfmBlock00 (T θ)).map Complex.ofRealHom)⁻¹) :=
  paramDeriv_inv_smul_one_sub s (isParamDiffAt_sfmBlock00 hT).map_ofReal hs

/-- Real `s = 0` specialization (`L976-985`):
`∂_θ ((-T_{00}(θ))⁻¹) = (-T_{00}(θ))⁻¹ (∂_θ T_{00}(θ)) (I ⊗ (-T_{00}(θ))⁻¹)`. -/
theorem paramDeriv_neg_sfmBlock00_inv [Fintype ι] [Fintype Szero] [DecidableEq Szero]
    {T : (ι → ℝ) → Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ}
    {θ : ι → ℝ} (hT : IsParamDiffAt T θ) (hu : IsUnit (-sfmBlock00 (T θ))) :
    paramDeriv (fun θ' ↦ (-sfmBlock00 (T θ'))⁻¹) θ =
      (-sfmBlock00 (T θ))⁻¹ * paramDeriv (fun θ' ↦ sfmBlock00 (T θ')) θ *
        ((1 : Matrix ι ι ℝ) ⊗ₖ (-sfmBlock00 (T θ))⁻¹) := by
  have h := paramDeriv_inv_smul_one_sub (0 : ℝ) (isParamDiffAt_sfmBlock00 hT)
    (by simpa only [zero_smul, zero_sub] using hu)
  simpa only [zero_smul, zero_sub] using h

/-- Parametric derivative of `(-T_{⊖⊖}(θ) + sI)⁻¹ = (sI - T_{⊖⊖}(θ))⁻¹` (`L1337-1361`). -/
theorem paramDeriv_thetaThetaResolvent [Fintype ι] [Fintype Sneg] [DecidableEq Sneg]
    [Fintype Szero] [DecidableEq Szero]
    {T : (ι → ℝ) → Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ}
    {θ : ι → ℝ} (hT : IsParamDiffAt T θ) {s : ℂ}
    (hs : IsUnit (s • (1 : Matrix (Sneg ⊕ Szero) (Sneg ⊕ Szero) ℂ) -
      (sfmBlockThetaTheta (T θ)).map Complex.ofRealHom)) :
    paramDeriv (fun θ' ↦
        (s • (1 : Matrix (Sneg ⊕ Szero) (Sneg ⊕ Szero) ℂ) -
          (sfmBlockThetaTheta (T θ')).map Complex.ofRealHom)⁻¹) θ =
      (s • (1 : Matrix (Sneg ⊕ Szero) (Sneg ⊕ Szero) ℂ) -
          (sfmBlockThetaTheta (T θ)).map Complex.ofRealHom)⁻¹ *
        paramDeriv (fun θ' ↦ (sfmBlockThetaTheta (T θ')).map Complex.ofRealHom) θ *
        ((1 : Matrix ι ι ℂ) ⊗ₖ
          (s • (1 : Matrix (Sneg ⊕ Szero) (Sneg ⊕ Szero) ℂ) -
            (sfmBlockThetaTheta (T θ)).map Complex.ofRealHom)⁻¹) :=
  paramDeriv_inv_smul_one_sub s (isParamDiffAt_sfmBlockThetaTheta hT).map_ofReal hs

/-- Real `s = 0` specialization (`L1337-1361`):
`∂_θ ((-T_{⊖⊖}(θ))⁻¹) = (-T_{⊖⊖}(θ))⁻¹ (∂_θ T_{⊖⊖}(θ)) (I ⊗ (-T_{⊖⊖}(θ))⁻¹)`. -/
theorem paramDeriv_neg_sfmBlockThetaTheta_inv [Fintype ι] [Fintype Sneg] [DecidableEq Sneg]
    [Fintype Szero] [DecidableEq Szero]
    {T : (ι → ℝ) → Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ}
    {θ : ι → ℝ} (hT : IsParamDiffAt T θ) (hu : IsUnit (-sfmBlockThetaTheta (T θ))) :
    paramDeriv (fun θ' ↦ (-sfmBlockThetaTheta (T θ'))⁻¹) θ =
      (-sfmBlockThetaTheta (T θ))⁻¹ * paramDeriv (fun θ' ↦ sfmBlockThetaTheta (T θ')) θ *
        ((1 : Matrix ι ι ℝ) ⊗ₖ (-sfmBlockThetaTheta (T θ))⁻¹) := by
  have h := paramDeriv_inv_smul_one_sub (0 : ℝ) (isParamDiffAt_sfmBlockThetaTheta hT)
    (by simpa only [zero_smul, zero_sub] using hu)
  simpa only [zero_smul, zero_sub] using h

end RateAndResolventDeriv

section FluidBlockDeriv

variable {T : (ι → ℝ) → Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ}
  {cPos : (ι → ℝ) → Spos → ℝ} {cNeg : (ι → ℝ) → Sneg → ℝ} {θ : ι → ℝ}

private lemma isParamDiffAt_zeroRes [Fintype Szero] [DecidableEq Szero] (hT : IsParamDiffAt T θ)
    {s : ℂ}
    (hs : IsUnit (s • (1 : Matrix Szero Szero ℂ) - (sfmBlock00 (T θ)).map Complex.ofRealHom)) :
    IsParamDiffAt (fun θ' ↦
      (s • (1 : Matrix Szero Szero ℂ) - (sfmBlock00 (T θ')).map Complex.ofRealHom)⁻¹) θ :=
  (isParamDiffAt_sfmBlock00 hT).map_ofReal.inv_smul_one_sub s hs

/-- Parametric differentiability of `Q_{++}(s; θ)` and `Q_{+-}(s; θ)`. -/
theorem isParamDiffAt_fluidQpp [Fintype Spos] [DecidableEq Spos] [Fintype Szero] [DecidableEq Szero]
    (hT : IsParamDiffAt T θ) (hc : IsParamDiffAt (fun θ' ↦ fluidCPos (cPos θ')) θ)
    (hpos : ∀ i, cPos θ i ≠ 0) {s : ℂ}
    (hs : IsUnit (s • (1 : Matrix Szero Szero ℂ) - (sfmBlock00 (T θ)).map Complex.ofRealHom)) :
    IsParamDiffAt (fun θ' ↦ fluidQpp (T θ') (cPos θ') s) θ := by
  have hinv := hc.map_ofReal.inv (isUnit_map_ofReal_fluidCPos hpos)
  have h1 := (isParamDiffAt_sfmBlockPP hT).map_ofReal.sub
    (isParamDiffAt_const (s • (1 : Matrix Spos Spos ℂ)) θ)
  have h2 := ((isParamDiffAt_sfmBlockP0 hT).map_ofReal.mul
    (isParamDiffAt_zeroRes hT hs)).mul (isParamDiffAt_sfmBlock0P hT).map_ofReal
  have heq : (fun θ' ↦ fluidQpp (T θ') (cPos θ') s) = fun θ' ↦
      ((fluidCPos (cPos θ')).map Complex.ofRealHom)⁻¹ *
        (((sfmBlockPP (T θ')).map Complex.ofRealHom - s • (1 : Matrix Spos Spos ℂ)) +
          (sfmBlockP0 (T θ')).map Complex.ofRealHom *
            (s • (1 : Matrix Szero Szero ℂ) - (sfmBlock00 (T θ')).map Complex.ofRealHom)⁻¹ *
            (sfmBlock0P (T θ')).map Complex.ofRealHom) := by
    funext θ'; exact fluidQpp_def (T θ') (cPos θ') s
  rw [heq]; exact hinv.mul (h1.add h2)

theorem isParamDiffAt_fluidQpm [Fintype Spos] [DecidableEq Spos] [Fintype Szero] [DecidableEq Szero]
    (hT : IsParamDiffAt T θ) (hc : IsParamDiffAt (fun θ' ↦ fluidCPos (cPos θ')) θ)
    (hpos : ∀ i, cPos θ i ≠ 0) {s : ℂ}
    (hs : IsUnit (s • (1 : Matrix Szero Szero ℂ) - (sfmBlock00 (T θ)).map Complex.ofRealHom)) :
    IsParamDiffAt (fun θ' ↦ fluidQpm (T θ') (cPos θ') s) θ := by
  have hinv := hc.map_ofReal.inv (isUnit_map_ofReal_fluidCPos hpos)
  have h1 := (isParamDiffAt_sfmBlockPM hT).map_ofReal
  have h2 := ((isParamDiffAt_sfmBlockP0 hT).map_ofReal.mul
    (isParamDiffAt_zeroRes hT hs)).mul (isParamDiffAt_sfmBlock0M hT).map_ofReal
  have heq : (fun θ' ↦ fluidQpm (T θ') (cPos θ') s) = fun θ' ↦
      ((fluidCPos (cPos θ')).map Complex.ofRealHom)⁻¹ *
        ((sfmBlockPM (T θ')).map Complex.ofRealHom +
          (sfmBlockP0 (T θ')).map Complex.ofRealHom *
            (s • (1 : Matrix Szero Szero ℂ) - (sfmBlock00 (T θ')).map Complex.ofRealHom)⁻¹ *
            (sfmBlock0M (T θ')).map Complex.ofRealHom) := by
    funext θ'; exact fluidQpm_def (T θ') (cPos θ') s
  rw [heq]; exact hinv.mul (h1.add h2)

/-- Parametric differentiability of `Q_{--}(s; θ)` and `Q_{-+}(s; θ)`. -/
theorem isParamDiffAt_fluidQmm [Fintype Sneg] [DecidableEq Sneg] [Fintype Szero] [DecidableEq Szero]
    (hT : IsParamDiffAt T θ) (hc : IsParamDiffAt (fun θ' ↦ fluidAbsCNeg (cNeg θ')) θ)
    (hneg : ∀ j, cNeg θ j ≠ 0) {s : ℂ}
    (hs : IsUnit (s • (1 : Matrix Szero Szero ℂ) - (sfmBlock00 (T θ)).map Complex.ofRealHom)) :
    IsParamDiffAt (fun θ' ↦ fluidQmm (T θ') (cNeg θ') s) θ := by
  have hinv := hc.map_ofReal.inv (isUnit_map_ofReal_fluidAbsCNeg hneg)
  have h1 := (isParamDiffAt_sfmBlockMM hT).map_ofReal.sub
    (isParamDiffAt_const (s • (1 : Matrix Sneg Sneg ℂ)) θ)
  have h2 := ((isParamDiffAt_sfmBlockM0 hT).map_ofReal.mul
    (isParamDiffAt_zeroRes hT hs)).mul (isParamDiffAt_sfmBlock0M hT).map_ofReal
  have heq : (fun θ' ↦ fluidQmm (T θ') (cNeg θ') s) = fun θ' ↦
      ((fluidAbsCNeg (cNeg θ')).map Complex.ofRealHom)⁻¹ *
        (((sfmBlockMM (T θ')).map Complex.ofRealHom - s • (1 : Matrix Sneg Sneg ℂ)) +
          (sfmBlockM0 (T θ')).map Complex.ofRealHom *
            (s • (1 : Matrix Szero Szero ℂ) - (sfmBlock00 (T θ')).map Complex.ofRealHom)⁻¹ *
            (sfmBlock0M (T θ')).map Complex.ofRealHom) := by
    funext θ'; exact fluidQmm_def (T θ') (cNeg θ') s
  rw [heq]; exact hinv.mul (h1.add h2)

theorem isParamDiffAt_fluidQmp [Fintype Sneg] [DecidableEq Sneg] [Fintype Szero] [DecidableEq Szero]
    (hT : IsParamDiffAt T θ) (hc : IsParamDiffAt (fun θ' ↦ fluidAbsCNeg (cNeg θ')) θ)
    (hneg : ∀ j, cNeg θ j ≠ 0) {s : ℂ}
    (hs : IsUnit (s • (1 : Matrix Szero Szero ℂ) - (sfmBlock00 (T θ)).map Complex.ofRealHom)) :
    IsParamDiffAt (fun θ' ↦ fluidQmp (T θ') (cNeg θ') s) θ := by
  have hinv := hc.map_ofReal.inv (isUnit_map_ofReal_fluidAbsCNeg hneg)
  have h1 := (isParamDiffAt_sfmBlockMP hT).map_ofReal
  have h2 := ((isParamDiffAt_sfmBlockM0 hT).map_ofReal.mul
    (isParamDiffAt_zeroRes hT hs)).mul (isParamDiffAt_sfmBlock0P hT).map_ofReal
  have heq : (fun θ' ↦ fluidQmp (T θ') (cNeg θ') s) = fun θ' ↦
      ((fluidAbsCNeg (cNeg θ')).map Complex.ofRealHom)⁻¹ *
        ((sfmBlockMP (T θ')).map Complex.ofRealHom +
          (sfmBlockM0 (T θ')).map Complex.ofRealHom *
            (s • (1 : Matrix Szero Szero ℂ) - (sfmBlock00 (T θ')).map Complex.ofRealHom)⁻¹ *
            (sfmBlock0P (T θ')).map Complex.ofRealHom) := by
    funext θ'; exact fluidQmp_def (T θ') (cNeg θ') s
  rw [heq]; exact hinv.mul (h1.add h2)

/-- Expanded derivative of `Q_{++}(s; θ)` when `Szero` is empty (`L4857-4866`):
`∂_θ Q_{++} = (∂_θ C_+⁻¹)(I ⊗ (T_{++} - sI)) + C_+⁻¹ (∂_θ T_{++})`. -/
theorem paramDeriv_fluidQpp_of_isEmpty [Fintype ι] [Fintype Spos] [DecidableEq Spos]
    [Fintype Szero] [DecidableEq Szero] [IsEmpty Szero] (hT : IsParamDiffAt T θ)
    (hc : IsParamDiffAt (fun θ' ↦ fluidCPos (cPos θ')) θ) (hpos : ∀ i, cPos θ i ≠ 0) (s : ℂ) :
    paramDeriv (fun θ' ↦ fluidQpp (T θ') (cPos θ') s) θ =
      paramDeriv (fun θ' ↦ ((fluidCPos (cPos θ')).map Complex.ofRealHom)⁻¹) θ *
          ((1 : Matrix ι ι ℂ) ⊗ₖ
            ((sfmBlockPP (T θ)).map Complex.ofRealHom - s • (1 : Matrix Spos Spos ℂ))) +
        ((fluidCPos (cPos θ)).map Complex.ofRealHom)⁻¹ *
          paramDeriv (fun θ' ↦ (sfmBlockPP (T θ')).map Complex.ofRealHom) θ := by
  have heq : (fun θ' ↦ fluidQpp (T θ') (cPos θ') s) = fun θ' ↦
      ((fluidCPos (cPos θ')).map Complex.ofRealHom)⁻¹ *
        ((sfmBlockPP (T θ')).map Complex.ofRealHom - s • (1 : Matrix Spos Spos ℂ)) := by
    funext θ'; exact fluidQpp_of_isEmpty (T θ') (cPos θ') s
  rw [heq, paramDeriv_mul (hc.map_ofReal.inv (isUnit_map_ofReal_fluidCPos hpos))
    ((isParamDiffAt_sfmBlockPP hT).map_ofReal.sub
      (isParamDiffAt_const (s • (1 : Matrix Spos Spos ℂ)) θ))]
  rw [paramDeriv_sub (isParamDiffAt_sfmBlockPP hT).map_ofReal
      (isParamDiffAt_const (s • (1 : Matrix Spos Spos ℂ)) θ),
    paramDeriv_const, sub_zero]

/-- Expanded derivative of `Q_{+-}(s; θ)` when `Szero` is empty (`L4868-4875`). -/
theorem paramDeriv_fluidQpm_of_isEmpty [Fintype ι] [Fintype Spos] [DecidableEq Spos]
    [Fintype Szero] [DecidableEq Szero] [IsEmpty Szero] (hT : IsParamDiffAt T θ)
    (hc : IsParamDiffAt (fun θ' ↦ fluidCPos (cPos θ')) θ) (hpos : ∀ i, cPos θ i ≠ 0) (s : ℂ) :
    paramDeriv (fun θ' ↦ fluidQpm (T θ') (cPos θ') s) θ =
      paramDeriv (fun θ' ↦ ((fluidCPos (cPos θ')).map Complex.ofRealHom)⁻¹) θ *
          ((1 : Matrix ι ι ℂ) ⊗ₖ (sfmBlockPM (T θ)).map Complex.ofRealHom) +
        ((fluidCPos (cPos θ)).map Complex.ofRealHom)⁻¹ *
          paramDeriv (fun θ' ↦ (sfmBlockPM (T θ')).map Complex.ofRealHom) θ := by
  have heq : (fun θ' ↦ fluidQpm (T θ') (cPos θ') s) = fun θ' ↦
      ((fluidCPos (cPos θ')).map Complex.ofRealHom)⁻¹ *
        (sfmBlockPM (T θ')).map Complex.ofRealHom := by
    funext θ'; exact fluidQpm_of_isEmpty (T θ') (cPos θ') s
  rw [heq, paramDeriv_mul (hc.map_ofReal.inv (isUnit_map_ofReal_fluidCPos hpos))
    (isParamDiffAt_sfmBlockPM hT).map_ofReal]

/-- Expanded derivative of `Q_{--}(s; θ)` when `Szero` is empty (`L4877-4886`). -/
theorem paramDeriv_fluidQmm_of_isEmpty [Fintype ι] [Fintype Sneg] [DecidableEq Sneg]
    [Fintype Szero] [DecidableEq Szero] [IsEmpty Szero] (hT : IsParamDiffAt T θ)
    (hc : IsParamDiffAt (fun θ' ↦ fluidAbsCNeg (cNeg θ')) θ) (hneg : ∀ j, cNeg θ j ≠ 0) (s : ℂ) :
    paramDeriv (fun θ' ↦ fluidQmm (T θ') (cNeg θ') s) θ =
      paramDeriv (fun θ' ↦ ((fluidAbsCNeg (cNeg θ')).map Complex.ofRealHom)⁻¹) θ *
          ((1 : Matrix ι ι ℂ) ⊗ₖ
            ((sfmBlockMM (T θ)).map Complex.ofRealHom - s • (1 : Matrix Sneg Sneg ℂ))) +
        ((fluidAbsCNeg (cNeg θ)).map Complex.ofRealHom)⁻¹ *
          paramDeriv (fun θ' ↦ (sfmBlockMM (T θ')).map Complex.ofRealHom) θ := by
  have heq : (fun θ' ↦ fluidQmm (T θ') (cNeg θ') s) = fun θ' ↦
      ((fluidAbsCNeg (cNeg θ')).map Complex.ofRealHom)⁻¹ *
        ((sfmBlockMM (T θ')).map Complex.ofRealHom - s • (1 : Matrix Sneg Sneg ℂ)) := by
    funext θ'; exact fluidQmm_of_isEmpty (T θ') (cNeg θ') s
  rw [heq, paramDeriv_mul (hc.map_ofReal.inv (isUnit_map_ofReal_fluidAbsCNeg hneg))
    ((isParamDiffAt_sfmBlockMM hT).map_ofReal.sub
      (isParamDiffAt_const (s • (1 : Matrix Sneg Sneg ℂ)) θ))]
  rw [paramDeriv_sub (isParamDiffAt_sfmBlockMM hT).map_ofReal
      (isParamDiffAt_const (s • (1 : Matrix Sneg Sneg ℂ)) θ),
    paramDeriv_const, sub_zero]

/-- Expanded derivative of `Q_{-+}(s; θ)` when `Szero` is empty (`L4888-4895`). -/
theorem paramDeriv_fluidQmp_of_isEmpty [Fintype ι] [Fintype Sneg] [DecidableEq Sneg]
    [Fintype Szero] [DecidableEq Szero] [IsEmpty Szero] (hT : IsParamDiffAt T θ)
    (hc : IsParamDiffAt (fun θ' ↦ fluidAbsCNeg (cNeg θ')) θ) (hneg : ∀ j, cNeg θ j ≠ 0) (s : ℂ) :
    paramDeriv (fun θ' ↦ fluidQmp (T θ') (cNeg θ') s) θ =
      paramDeriv (fun θ' ↦ ((fluidAbsCNeg (cNeg θ')).map Complex.ofRealHom)⁻¹) θ *
          ((1 : Matrix ι ι ℂ) ⊗ₖ (sfmBlockMP (T θ)).map Complex.ofRealHom) +
        ((fluidAbsCNeg (cNeg θ)).map Complex.ofRealHom)⁻¹ *
          paramDeriv (fun θ' ↦ (sfmBlockMP (T θ')).map Complex.ofRealHom) θ := by
  have heq : (fun θ' ↦ fluidQmp (T θ') (cNeg θ') s) = fun θ' ↦
      ((fluidAbsCNeg (cNeg θ')).map Complex.ofRealHom)⁻¹ *
        (sfmBlockMP (T θ')).map Complex.ofRealHom := by
    funext θ'; exact fluidQmp_of_isEmpty (T θ') (cNeg θ') s
  rw [heq, paramDeriv_mul (hc.map_ofReal.inv (isUnit_map_ofReal_fluidAbsCNeg hneg))
    (isParamDiffAt_sfmBlockMP hT).map_ofReal]

end FluidBlockDeriv

end BlockParamDeriv

end Papers.arxiv_2605_21209
