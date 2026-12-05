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

public import Papers.arxiv_2605_21209.TransientLemmas

/-!
# Transient Laplace Transforms and Boundary Probability Sensitivity (Theorem 4, Part 1)

Laplace transforms of the transient boundary probability vector `\tilde{p}(s; θ)` and
transient level density vectors `\tilde{f}_+(x, s; θ)`, `\tilde{f}_-(x, s; θ)`,
`\tilde{f}_0(x, s; θ)` starting from level `X(0) = z > 0` in `S_-`, together with the
boundary-probability and return-operator sensitivity formulas of `Theorem 4`.

## Main declarations

* `transientThetaThetaResolvent`, `transientZeroResolvent`, `transientBoundaryReturnMat`,
  `transientBoundaryProb`: Laplace transform `\tilde{p}(s; θ)` of the boundary probability vector
  at level `0` (`L3362-3397`).
* `transientDensityPos`, `transientDensityNeg`, `transientDensityZero`, `transientDensity`:
  Laplace transforms `\tilde{f}_+`, `\tilde{f}_-`, `\tilde{f}_0`, and `\tilde{f}` of the
  transient densities at level `x > 0` (`L3461-3597`, `L4285-4313`).
* `paramDeriv_transientZeroResolvent`, `paramDeriv_transientBoundaryReturnMat_inv`,
  `paramDeriv_transientBoundaryProb`, `paramDeriv_inv_sub_Hmp_mul_psi`,
  `paramDeriv_inv_sub_psi_mul_Hmp`: boundary-probability, zero-rate resolvent, and first-passage
  loop inverse sensitivities (`L2497-2747`, `L3264-3349`).
* `transient_twoPhase_witness`: non-vacuous witness on a two-phase SFM with `Szero = Empty`.

## Source correspondence

`sens_sfms_2024_v32.tex` (`arXiv:2605.21209`):
* Section 4 (`L1869-1901`, `L2497-2747`, `L3264-3601`): `Theorem 4` boundary-probability and
  return-loop sensitivities and transform definitions.
* Section 5 (`L4285-4313`): Example 1 confirmation of `H_{-+}^{(x,x)}` in `\tilde{f}_-`.

## Formalization Notes

1. `Theorem 4` (`L3286`, `L3329`): writes direct sum `I ⊕ ...` instead of Kronecker product
   `I ⊗ ...` (`(1 : Matrix ι ι ℂ) ⊗ₖ ...`).
2. `Theorem 4` (`L3272`, `L3313`): retains an outer minus sign on
   `-(I - H_{-+}^{(x,x)} Ψ)⁻¹ (∂_θ (H_{-+}^{(x,x)} Ψ)) (I ⊗ ...)` despite
   `∂_θ (I - H_{-+}^{(x,x)} Ψ) = -∂_θ (H_{-+}^{(x,x)} Ψ)` cancelling the minus sign from
   `eq:minverse` (contrast `L2648`, where the two minus signs are cancelled); we state the
   positive sign `+((1 - ...)⁻¹ * ...)`.
3. `Theorem 4` (`L2822`, `L3532`, `L3565`): writes `H_{-+}^{(z,z)}` instead of `H_{-+}^{(x,x)}` in
   the `1{x ≤ z}` term of `\tilde{f}_-` (contrast `L4298`).
-/

public section

noncomputable section

open Filter Matrix MeasureTheory NormedSpace ProbabilityTheory Topology
open scoped BigOperators Kronecker Matrix Topology

namespace Papers.arxiv_2605_21209

/-! ### 1. Multi-Factor Product Helpers -/

section MultiProduct

variable {ι m n p q r 𝕂 : Type*} [RCLike 𝕂] [DecidableEq ι]

/-- Four-factor matrix product rule in block-concatenated Kronecker form. -/
theorem matrixQuadProductDeriv [Fintype ι] [Fintype n] [Fintype p] [Fintype q]
    {A : (ι → ℝ) → Matrix m n 𝕂} {B : (ι → ℝ) → Matrix n p 𝕂}
    {C : (ι → ℝ) → Matrix p q 𝕂} {E : (ι → ℝ) → Matrix q r 𝕂} {θ : ι → ℝ}
    (hA : IsParamDiffAt A θ) (hB : IsParamDiffAt B θ)
    (hC : IsParamDiffAt C θ) (hE : IsParamDiffAt E θ) :
    paramDeriv (fun θ' ↦ A θ' * B θ' * C θ' * E θ') θ =
      paramDeriv A θ * ((1 : Matrix ι ι 𝕂) ⊗ₖ (B θ * C θ * E θ)) +
        A θ * paramDeriv B θ * ((1 : Matrix ι ι 𝕂) ⊗ₖ (C θ * E θ)) +
        A θ * B θ * paramDeriv C θ * ((1 : Matrix ι ι 𝕂) ⊗ₖ E θ) +
        A θ * B θ * C θ * paramDeriv E θ := by
  have hABC : IsParamDiffAt (fun θ' ↦ A θ' * B θ' * C θ') θ := (hA.mul hB).mul hC
  rw [paramDeriv_mul hABC hE, matrixTripleProductDeriv hA hB hC,
    Matrix.add_mul, Matrix.add_mul, mul_one_kronecker_assoc_right,
    mul_one_kronecker_assoc_right, Matrix.mul_assoc, Matrix.mul_assoc]

/-- Parametric derivative commutes with a parameter-independent `if-then-else` branch. -/
theorem paramDeriv_ite {P : Prop} [Decidable P] (A B : (ι → ℝ) → Matrix m n 𝕂) (θ : ι → ℝ) :
    paramDeriv (fun θ' ↦ if P then A θ' else B θ') θ =
      if P then paramDeriv A θ else paramDeriv B θ := by
  by_cases hP : P <;> simp [hP]

end MultiProduct

/-! ### 2. Transient Laplace Transforms (`L3362-3597`, `L4285-4313`) -/

section TransientTransforms

variable {Spos Sneg Szero : Type*}

/-- Non-positive generator resolvent `(-T_{⊖⊖} + sI)⁻¹ = (sI - T_{⊖⊖})⁻¹` (`L3394`). -/
def transientThetaThetaResolvent [Fintype Sneg] [DecidableEq Sneg]
    [Fintype Szero] [DecidableEq Szero]
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ) (s : ℂ) :
    Matrix (Sneg ⊕ Szero) (Sneg ⊕ Szero) ℂ :=
  (s • (1 : Matrix (Sneg ⊕ Szero) (Sneg ⊕ Szero) ℂ) -
    (sfmBlockThetaTheta T).map Complex.ofRealHom)⁻¹

/-- Zero-rate generator resolvent `(-T_{00} + sI)⁻¹ = (sI - T_{00})⁻¹` (`L2739`). -/
def transientZeroResolvent [Fintype Szero] [DecidableEq Szero]
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ) (s : ℂ) :
    Matrix Szero Szero ℂ :=
  (s • (1 : Matrix Szero Szero ℂ) - (sfmBlock00 T).map Complex.ofRealHom)⁻¹

/-- Return operator `I - [I_- | 0] (-T_{⊖⊖} + sI)⁻¹ T_{⊖+} Ψ(s; θ)` at level `0` (`L3374`). -/
def transientBoundaryReturnMat [Fintype Spos] [Fintype Sneg] [DecidableEq Sneg]
    [Fintype Szero] [DecidableEq Szero]
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (Ψ : Matrix Spos Sneg ℂ) (s : ℂ) : Matrix Sneg Sneg ℂ :=
  (1 : Matrix Sneg Sneg ℂ) -
    sfmZeroRowSelector Sneg Szero ℂ * transientThetaThetaResolvent T s *
      (sfmBlockThetaPos T).map Complex.ofRealHom * Ψ

/-- Laplace transform `\tilde{p}(s; θ)` of the boundary probability vector at level `0` given
start at `X(0) = z > 0` in `S_-` with distribution `g_-` (`L3362-3397`). -/
def transientBoundaryProb [Fintype Spos] [Fintype Sneg] [DecidableEq Sneg]
    [Fintype Szero] [DecidableEq Szero]
    (gNeg : Matrix Unit Sneg ℂ)
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (D : Matrix Sneg Sneg ℂ) (Ψ : Matrix Spos Sneg ℂ) (z : ℝ) (s : ℂ) :
    Matrix Unit (Sneg ⊕ Szero) ℂ :=
  gNeg * NormedSpace.exp (z • D) * (transientBoundaryReturnMat T Ψ s)⁻¹ *
    sfmZeroRowSelector Sneg Szero ℂ * transientThetaThetaResolvent T s

/-- Laplace transform `\tilde{f}_+(x, s; θ)` of the transient density on `S_+` given start at
`X(0) = z > 0` in `S_-` with distribution `g_-` (`L3461-3490`). -/
def transientDensityPos [Fintype Spos] [DecidableEq Spos] [Fintype Sneg] [DecidableEq Sneg]
    [Fintype Szero] [DecidableEq Szero]
    (gNeg : Matrix Unit Sneg ℂ)
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (D : Matrix Sneg Sneg ℂ) (U : Matrix Spos Spos ℂ)
    (Ψ : Matrix Spos Sneg ℂ) (Ξ : Matrix Sneg Spos ℂ) (K : Matrix Spos Spos ℂ)
    (z x : ℝ) (s : ℂ) : Matrix Unit Spos ℂ :=
  transientBoundaryProb gNeg T D Ψ z s * (sfmBlockThetaPos T).map Complex.ofRealHom *
      NormedSpace.exp (x • K) * ((fluidCPos cPos).map Complex.ofRealHom)⁻¹ +
    if x ≤ z then
      gNeg * NormedSpace.exp ((z - x) • D) *
        ((1 : Matrix Sneg Sneg ℂ) - sfmFirstPassageHmp D U Ψ Ξ x x * Ψ)⁻¹ *
        sfmFirstPassageHmp D U Ψ Ξ x x * ((fluidCPos cPos).map Complex.ofRealHom)⁻¹
    else
      gNeg * sfmFirstPassageHmp D U Ψ Ξ z z * sfmFirstPassageHpp D U Ψ Ξ z x *
        ((1 : Matrix Spos Spos ℂ) - Ψ * sfmFirstPassageHmp D U Ψ Ξ x x)⁻¹ *
        ((fluidCPos cPos).map Complex.ofRealHom)⁻¹

/-- Laplace transform `\tilde{f}_-(x, s; θ)` of the transient density on `S_-` given start at
`X(0) = z > 0` in `S_-` with distribution `g_-` (`L4285-4313`, with `H_{-+}^{(x,x)}` in
`1{x ≤ z}`). -/
def transientDensityNeg [Fintype Spos] [DecidableEq Spos] [Fintype Sneg] [DecidableEq Sneg]
    [Fintype Szero] [DecidableEq Szero]
    (gNeg : Matrix Unit Sneg ℂ)
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cNeg : Sneg → ℝ) (D : Matrix Sneg Sneg ℂ) (U : Matrix Spos Spos ℂ)
    (Ψ : Matrix Spos Sneg ℂ) (Ξ : Matrix Sneg Spos ℂ) (K : Matrix Spos Spos ℂ)
    (z x : ℝ) (s : ℂ) : Matrix Unit Sneg ℂ :=
  transientBoundaryProb gNeg T D Ψ z s * (sfmBlockThetaPos T).map Complex.ofRealHom *
      NormedSpace.exp (x • K) * Ψ * ((fluidAbsCNeg cNeg).map Complex.ofRealHom)⁻¹ +
    if x ≤ z then
      gNeg * NormedSpace.exp ((z - x) • D) *
        ((1 : Matrix Sneg Sneg ℂ) - sfmFirstPassageHmp D U Ψ Ξ x x * Ψ)⁻¹ *
        ((fluidAbsCNeg cNeg).map Complex.ofRealHom)⁻¹
    else
      gNeg * sfmFirstPassageHmp D U Ψ Ξ z z * sfmFirstPassageHpp D U Ψ Ξ z x *
        ((1 : Matrix Spos Spos ℂ) - Ψ * sfmFirstPassageHmp D U Ψ Ξ x x)⁻¹ * Ψ *
        ((fluidAbsCNeg cNeg).map Complex.ofRealHom)⁻¹

/-- Laplace transform `\tilde{f}_0(x, s; θ)` of the transient density on `S_0` (`L3586-3597`). -/
def transientDensityZero [Fintype Spos] [DecidableEq Spos] [Fintype Sneg] [DecidableEq Sneg]
    [Fintype Szero] [DecidableEq Szero]
    (gNeg : Matrix Unit Sneg ℂ)
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (D : Matrix Sneg Sneg ℂ) (U : Matrix Spos Spos ℂ)
    (Ψ : Matrix Spos Sneg ℂ) (Ξ : Matrix Sneg Spos ℂ) (K : Matrix Spos Spos ℂ)
    (z x : ℝ) (s : ℂ) : Matrix Unit Szero ℂ :=
  Matrix.fromCols
      (transientDensityPos gNeg T cPos D U Ψ Ξ K z x s)
      (transientDensityNeg gNeg T cNeg D U Ψ Ξ K z x s) *
    (sfmBlockPosNegZero T).map Complex.ofRealHom * transientZeroResolvent T s

/-- Full partitioned Laplace transform `\tilde{f}(x, s; θ) = [\tilde{f}_+ | \tilde{f}_- |
\tilde{f}_0]` (`L1875-1880`). -/
def transientDensity [Fintype Spos] [DecidableEq Spos] [Fintype Sneg] [DecidableEq Sneg]
    [Fintype Szero] [DecidableEq Szero]
    (gNeg : Matrix Unit Sneg ℂ)
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (D : Matrix Sneg Sneg ℂ) (U : Matrix Spos Spos ℂ)
    (Ψ : Matrix Spos Sneg ℂ) (Ξ : Matrix Sneg Spos ℂ) (K : Matrix Spos Spos ℂ)
    (z x : ℝ) (s : ℂ) : Matrix Unit ((Spos ⊕ Sneg) ⊕ Szero) ℂ :=
  Matrix.fromCols
    (Matrix.fromCols
      (transientDensityPos gNeg T cPos D U Ψ Ξ K z x s)
      (transientDensityNeg gNeg T cNeg D U Ψ Ξ K z x s))
    (transientDensityZero gNeg T cPos cNeg D U Ψ Ξ K z x s)

lemma transientThetaThetaResolvent_def [Fintype Sneg] [DecidableEq Sneg]
    [Fintype Szero] [DecidableEq Szero]
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ) (s : ℂ) :
    transientThetaThetaResolvent T s =
      (s • (1 : Matrix (Sneg ⊕ Szero) (Sneg ⊕ Szero) ℂ) -
        (sfmBlockThetaTheta T).map Complex.ofRealHom)⁻¹ := by
  unfold transientThetaThetaResolvent; rfl

lemma transientZeroResolvent_def [Fintype Szero] [DecidableEq Szero]
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ) (s : ℂ) :
    transientZeroResolvent T s =
      (s • (1 : Matrix Szero Szero ℂ) - (sfmBlock00 T).map Complex.ofRealHom)⁻¹ := by
  unfold transientZeroResolvent; rfl

lemma transientBoundaryReturnMat_def [Fintype Spos] [Fintype Sneg] [DecidableEq Sneg]
    [Fintype Szero] [DecidableEq Szero]
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (Ψ : Matrix Spos Sneg ℂ) (s : ℂ) :
    transientBoundaryReturnMat T Ψ s =
      (1 : Matrix Sneg Sneg ℂ) -
        sfmZeroRowSelector Sneg Szero ℂ * transientThetaThetaResolvent T s *
          (sfmBlockThetaPos T).map Complex.ofRealHom * Ψ := by
  unfold transientBoundaryReturnMat; rfl

lemma transientBoundaryProb_def [Fintype Spos] [Fintype Sneg] [DecidableEq Sneg]
    [Fintype Szero] [DecidableEq Szero]
    (gNeg : Matrix Unit Sneg ℂ)
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (D : Matrix Sneg Sneg ℂ) (Ψ : Matrix Spos Sneg ℂ) (z : ℝ) (s : ℂ) :
    transientBoundaryProb gNeg T D Ψ z s =
      gNeg * NormedSpace.exp (z • D) * (transientBoundaryReturnMat T Ψ s)⁻¹ *
        sfmZeroRowSelector Sneg Szero ℂ * transientThetaThetaResolvent T s := by
  unfold transientBoundaryProb; rfl

lemma transientDensityPos_def [Fintype Spos] [DecidableEq Spos] [Fintype Sneg] [DecidableEq Sneg]
    [Fintype Szero] [DecidableEq Szero]
    (gNeg : Matrix Unit Sneg ℂ)
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (D : Matrix Sneg Sneg ℂ) (U : Matrix Spos Spos ℂ)
    (Ψ : Matrix Spos Sneg ℂ) (Ξ : Matrix Sneg Spos ℂ) (K : Matrix Spos Spos ℂ)
    (z x : ℝ) (s : ℂ) :
    transientDensityPos gNeg T cPos D U Ψ Ξ K z x s =
      transientBoundaryProb gNeg T D Ψ z s * (sfmBlockThetaPos T).map Complex.ofRealHom *
          NormedSpace.exp (x • K) * ((fluidCPos cPos).map Complex.ofRealHom)⁻¹ +
        if x ≤ z then
          gNeg * NormedSpace.exp ((z - x) • D) *
            ((1 : Matrix Sneg Sneg ℂ) - sfmFirstPassageHmp D U Ψ Ξ x x * Ψ)⁻¹ *
            sfmFirstPassageHmp D U Ψ Ξ x x * ((fluidCPos cPos).map Complex.ofRealHom)⁻¹
        else
          gNeg * sfmFirstPassageHmp D U Ψ Ξ z z * sfmFirstPassageHpp D U Ψ Ξ z x *
            ((1 : Matrix Spos Spos ℂ) - Ψ * sfmFirstPassageHmp D U Ψ Ξ x x)⁻¹ *
            ((fluidCPos cPos).map Complex.ofRealHom)⁻¹ := by
  unfold transientDensityPos; rfl

lemma transientDensityNeg_def [Fintype Spos] [DecidableEq Spos] [Fintype Sneg] [DecidableEq Sneg]
    [Fintype Szero] [DecidableEq Szero]
    (gNeg : Matrix Unit Sneg ℂ)
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cNeg : Sneg → ℝ) (D : Matrix Sneg Sneg ℂ) (U : Matrix Spos Spos ℂ)
    (Ψ : Matrix Spos Sneg ℂ) (Ξ : Matrix Sneg Spos ℂ) (K : Matrix Spos Spos ℂ)
    (z x : ℝ) (s : ℂ) :
    transientDensityNeg gNeg T cNeg D U Ψ Ξ K z x s =
      transientBoundaryProb gNeg T D Ψ z s * (sfmBlockThetaPos T).map Complex.ofRealHom *
          NormedSpace.exp (x • K) * Ψ * ((fluidAbsCNeg cNeg).map Complex.ofRealHom)⁻¹ +
        if x ≤ z then
          gNeg * NormedSpace.exp ((z - x) • D) *
            ((1 : Matrix Sneg Sneg ℂ) - sfmFirstPassageHmp D U Ψ Ξ x x * Ψ)⁻¹ *
            ((fluidAbsCNeg cNeg).map Complex.ofRealHom)⁻¹
        else
          gNeg * sfmFirstPassageHmp D U Ψ Ξ z z * sfmFirstPassageHpp D U Ψ Ξ z x *
            ((1 : Matrix Spos Spos ℂ) - Ψ * sfmFirstPassageHmp D U Ψ Ξ x x)⁻¹ * Ψ *
            ((fluidAbsCNeg cNeg).map Complex.ofRealHom)⁻¹ := by
  unfold transientDensityNeg; rfl

lemma transientDensityZero_def [Fintype Spos] [DecidableEq Spos] [Fintype Sneg] [DecidableEq Sneg]
    [Fintype Szero] [DecidableEq Szero]
    (gNeg : Matrix Unit Sneg ℂ)
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (D : Matrix Sneg Sneg ℂ) (U : Matrix Spos Spos ℂ)
    (Ψ : Matrix Spos Sneg ℂ) (Ξ : Matrix Sneg Spos ℂ) (K : Matrix Spos Spos ℂ)
    (z x : ℝ) (s : ℂ) :
    transientDensityZero gNeg T cPos cNeg D U Ψ Ξ K z x s =
      Matrix.fromCols
          (transientDensityPos gNeg T cPos D U Ψ Ξ K z x s)
          (transientDensityNeg gNeg T cNeg D U Ψ Ξ K z x s) *
        (sfmBlockPosNegZero T).map Complex.ofRealHom * transientZeroResolvent T s := by
  unfold transientDensityZero; rfl

lemma transientDensity_def [Fintype Spos] [DecidableEq Spos] [Fintype Sneg] [DecidableEq Sneg]
    [Fintype Szero] [DecidableEq Szero]
    (gNeg : Matrix Unit Sneg ℂ)
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (D : Matrix Sneg Sneg ℂ) (U : Matrix Spos Spos ℂ)
    (Ψ : Matrix Spos Sneg ℂ) (Ξ : Matrix Sneg Spos ℂ) (K : Matrix Spos Spos ℂ)
    (z x : ℝ) (s : ℂ) :
    transientDensity gNeg T cPos cNeg D U Ψ Ξ K z x s =
      Matrix.fromCols
        (Matrix.fromCols
          (transientDensityPos gNeg T cPos D U Ψ Ξ K z x s)
          (transientDensityNeg gNeg T cNeg D U Ψ Ξ K z x s))
        (transientDensityZero gNeg T cPos cNeg D U Ψ Ξ K z x s) := by
  unfold transientDensity; rfl

end TransientTransforms

/-! ### 3. Boundary Probability and Loop-Inverse Sensitivities (`Theorem 4`, Part 1) -/

section BoundarySensitivity

variable {ι Spos Sneg Szero : Type*} [DecidableEq ι]
  [Fintype Spos] [DecidableEq Spos] [Fintype Sneg] [DecidableEq Sneg]
  [Fintype Szero] [DecidableEq Szero]
  {T : (ι → ℝ) → Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ}
  {D : (ι → ℝ) → Matrix Sneg Sneg ℂ} {U : (ι → ℝ) → Matrix Spos Spos ℂ}
  {Ψ : (ι → ℝ) → Matrix Spos Sneg ℂ} {Ξ : (ι → ℝ) → Matrix Sneg Spos ℂ}
  {θ : ι → ℝ}

omit [Fintype Spos] [DecidableEq Spos] in
/-- Parametric differentiability of `transientThetaThetaResolvent`. -/
theorem isParamDiffAt_transientThetaThetaResolvent (hT : IsParamDiffAt T θ) {s : ℂ}
    (hs : IsUnit (s • (1 : Matrix (Sneg ⊕ Szero) (Sneg ⊕ Szero) ℂ) -
      (sfmBlockThetaTheta (T θ)).map Complex.ofRealHom)) :
    IsParamDiffAt (fun θ' ↦ transientThetaThetaResolvent (T θ') s) θ :=
  (isParamDiffAt_sfmBlockThetaTheta hT).map_ofReal.inv_smul_one_sub s hs

omit [Fintype Spos] [DecidableEq Spos] [Fintype Sneg] [DecidableEq Sneg] in
/-- Parametric differentiability of `transientZeroResolvent`. -/
theorem isParamDiffAt_transientZeroResolvent (hT : IsParamDiffAt T θ) {s : ℂ}
    (hs : IsUnit (s • (1 : Matrix Szero Szero ℂ) - (sfmBlock00 (T θ)).map Complex.ofRealHom)) :
    IsParamDiffAt (fun θ' ↦ transientZeroResolvent (T θ') s) θ :=
  (isParamDiffAt_sfmBlock00 hT).map_ofReal.inv_smul_one_sub s hs

omit [DecidableEq Spos] in
/-- Parametric differentiability of `transientBoundaryReturnMat`. -/
theorem isParamDiffAt_transientBoundaryReturnMat (hT : IsParamDiffAt T θ)
    (hΨ : IsParamDiffAt Ψ θ) {s : ℂ}
    (hs : IsUnit (s • (1 : Matrix (Sneg ⊕ Szero) (Sneg ⊕ Szero) ℂ) -
      (sfmBlockThetaTheta (T θ)).map Complex.ofRealHom)) :
    IsParamDiffAt (fun θ' ↦ transientBoundaryReturnMat (T θ') (Ψ θ') s) θ := by
  have heq : (fun θ' ↦ transientBoundaryReturnMat (T θ') (Ψ θ') s) = fun θ' ↦
      (1 : Matrix Sneg Sneg ℂ) -
        sfmZeroRowSelector Sneg Szero ℂ * transientThetaThetaResolvent (T θ') s *
          (sfmBlockThetaPos (T θ')).map Complex.ofRealHom * Ψ θ' := by
    funext θ'; exact transientBoundaryReturnMat_def (T θ') (Ψ θ') s
  rw [heq]
  exact (isParamDiffAt_const 1 θ).sub
    ((((isParamDiffAt_const _ θ).mul (isParamDiffAt_transientThetaThetaResolvent hT hs)).mul
      (isParamDiffAt_sfmBlockThetaPos hT).map_ofReal).mul hΨ)

omit [DecidableEq Spos] in
/-- Parametric differentiability of `transientBoundaryProb`. -/
theorem isParamDiffAt_transientBoundaryProb (gNeg : Matrix Unit Sneg ℂ)
    (hT : IsParamDiffAt T θ) (hD : IsParamDiffAt D θ) (hΨ : IsParamDiffAt Ψ θ)
    (z : ℝ) {s : ℂ}
    (hs : IsUnit (s • (1 : Matrix (Sneg ⊕ Szero) (Sneg ⊕ Szero) ℂ) -
      (sfmBlockThetaTheta (T θ)).map Complex.ofRealHom))
    (hr : IsUnit (transientBoundaryReturnMat (T θ) (Ψ θ) s)) :
    IsParamDiffAt (fun θ' ↦ transientBoundaryProb gNeg (T θ') (D θ') (Ψ θ') z s) θ := by
  have heq : (fun θ' ↦ transientBoundaryProb gNeg (T θ') (D θ') (Ψ θ') z s) = fun θ' ↦
      gNeg * NormedSpace.exp (z • D θ') * (transientBoundaryReturnMat (T θ') (Ψ θ') s)⁻¹ *
        sfmZeroRowSelector Sneg Szero ℂ * transientThetaThetaResolvent (T θ') s := by
    funext θ'; exact transientBoundaryProb_def gNeg (T θ') (D θ') (Ψ θ') z s
  rw [heq]
  exact (((((isParamDiffAt_const gNeg θ).mul (hD.exp_smul z)).mul
    ((isParamDiffAt_transientBoundaryReturnMat hT hΨ hs).inv hr)).mul
    (isParamDiffAt_const _ θ)).mul (isParamDiffAt_transientThetaThetaResolvent hT hs))

omit [Fintype Spos] [DecidableEq Spos] [Fintype Sneg] [DecidableEq Sneg] in
/-- Zero-rate resolvent sensitivity (`L2738-2747`):
`∂_θ (-T_{00}(θ) + sI)⁻¹ = (-T_{00}(θ) + sI)⁻¹ (∂_θ T_{00}(θ)) (I ⊗ (-T_{00}(θ) + sI)⁻¹)`. -/
theorem paramDeriv_transientZeroResolvent [Fintype ι] (hT : IsParamDiffAt T θ) {s : ℂ}
    (hs : IsUnit (s • (1 : Matrix Szero Szero ℂ) - (sfmBlock00 (T θ)).map Complex.ofRealHom)) :
    paramDeriv (fun θ' ↦ transientZeroResolvent (T θ') s) θ =
      transientZeroResolvent (T θ) s *
        paramDeriv (fun θ' ↦ (sfmBlock00 (T θ')).map Complex.ofRealHom) θ *
        ((1 : Matrix ι ι ℂ) ⊗ₖ transientZeroResolvent (T θ) s) :=
  paramDeriv_zeroResolvent hT hs

omit [DecidableEq Spos] in
/-- Return-matrix inverse sensitivity (`L2626-2735`):
`∂_θ (I - [I_- | 0] (-T_{⊖⊖} + sI)⁻¹ T_{⊖+} Ψ)⁻¹`. -/
theorem paramDeriv_transientBoundaryReturnMat_inv [Fintype ι]
    (hT : IsParamDiffAt T θ) (hΨ : IsParamDiffAt Ψ θ) {s : ℂ}
    (hs : IsUnit (s • (1 : Matrix (Sneg ⊕ Szero) (Sneg ⊕ Szero) ℂ) -
      (sfmBlockThetaTheta (T θ)).map Complex.ofRealHom))
    (hr : IsUnit (transientBoundaryReturnMat (T θ) (Ψ θ) s)) :
    paramDeriv (fun θ' ↦ (transientBoundaryReturnMat (T θ') (Ψ θ') s)⁻¹) θ =
      (transientBoundaryReturnMat (T θ) (Ψ θ) s)⁻¹ *
        sfmZeroRowSelector Sneg Szero ℂ *
        (paramDeriv (fun θ' ↦ transientThetaThetaResolvent (T θ') s) θ *
            ((1 : Matrix ι ι ℂ) ⊗ₖ
              ((sfmBlockThetaPos (T θ)).map Complex.ofRealHom * Ψ θ)) +
          transientThetaThetaResolvent (T θ) s *
            (paramDeriv (fun θ' ↦ (sfmBlockThetaPos (T θ')).map Complex.ofRealHom) θ *
                ((1 : Matrix ι ι ℂ) ⊗ₖ Ψ θ) +
              (sfmBlockThetaPos (T θ)).map Complex.ofRealHom * paramDeriv Ψ θ)) *
        ((1 : Matrix ι ι ℂ) ⊗ₖ (transientBoundaryReturnMat (T θ) (Ψ θ) s)⁻¹) := by
  let Sel := sfmZeroRowSelector Sneg Szero ℂ
  let Res := fun θ' ↦ transientThetaThetaResolvent (T θ') s
  let Ttp := fun θ' ↦ (sfmBlockThetaPos (T θ')).map Complex.ofRealHom
  have hRes : IsParamDiffAt Res θ := isParamDiffAt_transientThetaThetaResolvent hT hs
  have hTtp : IsParamDiffAt Ttp θ := (isParamDiffAt_sfmBlockThetaPos hT).map_ofReal
  have heq : (fun θ' ↦ transientBoundaryReturnMat (T θ') (Ψ θ') s) = fun θ' ↦
      (1 : Matrix Sneg Sneg ℂ) - Sel * Res θ' * (Ttp θ' * Ψ θ') := by
    funext θ'; rw [transientBoundaryReturnMat_def, Matrix.mul_assoc]
  have hR_deriv : paramDeriv (fun θ' ↦ transientBoundaryReturnMat (T θ') (Ψ θ') s) θ =
      -(Sel * (paramDeriv Res θ * ((1 : Matrix ι ι ℂ) ⊗ₖ (Ttp θ * Ψ θ)) +
        Res θ * (paramDeriv Ttp θ * ((1 : Matrix ι ι ℂ) ⊗ₖ Ψ θ) +
          Ttp θ * paramDeriv Ψ θ))) := by
    rw [heq, paramDeriv_sub (isParamDiffAt_const 1 θ)
        (((isParamDiffAt_const Sel θ).mul hRes).mul (hTtp.mul hΨ)),
      paramDeriv_const, zero_sub,
      matrixTripleProductDeriv (isParamDiffAt_const Sel θ) hRes (hTtp.mul hΨ),
      paramDeriv_const, Matrix.zero_mul, zero_add, matrixProductDeriv hTtp hΨ, Matrix.mul_assoc]
    congr 1
    rw [Matrix.mul_assoc Sel (Res θ)]
    exact (Matrix.mul_add Sel _ _).symm
  rw [matrixInverseDeriv (isParamDiffAt_transientBoundaryReturnMat hT hΨ hs) hr, hR_deriv]
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  rfl

omit [DecidableEq Spos] in
/-- `Theorem 4` part 1 (`L2497-2620`): parametric sensitivity `∂_θ \tilde{p}(s; θ)` of the
boundary probability Laplace transform. -/
theorem paramDeriv_transientBoundaryProb [Fintype ι] (gNeg : Matrix Unit Sneg ℂ)
    (hT : IsParamDiffAt T θ) (hD : IsParamDiffAt D θ) (hΨ : IsParamDiffAt Ψ θ)
    (z : ℝ) {s : ℂ}
    (hs : IsUnit (s • (1 : Matrix (Sneg ⊕ Szero) (Sneg ⊕ Szero) ℂ) -
      (sfmBlockThetaTheta (T θ)).map Complex.ofRealHom))
    (hr : IsUnit (transientBoundaryReturnMat (T θ) (Ψ θ) s)) :
    paramDeriv (fun θ' ↦ transientBoundaryProb gNeg (T θ') (D θ') (Ψ θ') z s) θ =
      gNeg * paramDeriv (fun θ' ↦ NormedSpace.exp (z • D θ')) θ *
          ((1 : Matrix ι ι ℂ) ⊗ₖ
            ((transientBoundaryReturnMat (T θ) (Ψ θ) s)⁻¹ *
              sfmZeroRowSelector Sneg Szero ℂ * transientThetaThetaResolvent (T θ) s)) +
        gNeg * NormedSpace.exp (z • D θ) *
          (paramDeriv (fun θ' ↦ (transientBoundaryReturnMat (T θ') (Ψ θ') s)⁻¹) θ *
              ((1 : Matrix ι ι ℂ) ⊗ₖ
                (sfmZeroRowSelector Sneg Szero ℂ * transientThetaThetaResolvent (T θ) s)) +
            (transientBoundaryReturnMat (T θ) (Ψ θ) s)⁻¹ *
              sfmZeroRowSelector Sneg Szero ℂ *
              paramDeriv (fun θ' ↦ transientThetaThetaResolvent (T θ') s) θ) := by
  let Sel := sfmZeroRowSelector Sneg Szero ℂ
  let Rinv := fun θ' ↦ (transientBoundaryReturnMat (T θ') (Ψ θ') s)⁻¹
  let Res := fun θ' ↦ transientThetaThetaResolvent (T θ') s
  have hRinv : IsParamDiffAt Rinv θ :=
    (isParamDiffAt_transientBoundaryReturnMat hT hΨ hs).inv hr
  have hRes : IsParamDiffAt Res θ := isParamDiffAt_transientThetaThetaResolvent hT hs
  have heq : (fun θ' ↦ transientBoundaryProb gNeg (T θ') (D θ') (Ψ θ') z s) = fun θ' ↦
      (gNeg * NormedSpace.exp (z • D θ')) * (Rinv θ' * Sel * Res θ') := by
    funext θ'; simp only [transientBoundaryProb_def, Rinv, Res, Sel, Matrix.mul_assoc]
  rw [heq,
    matrixProductDeriv ((isParamDiffAt_const gNeg θ).mul (hD.exp_smul z))
      ((hRinv.mul (isParamDiffAt_const Sel θ)).mul hRes),
    matrixProductDeriv (isParamDiffAt_const gNeg θ) (hD.exp_smul z),
    paramDeriv_const, Matrix.zero_mul, zero_add,
    matrixTripleProductDeriv hRinv (isParamDiffAt_const Sel θ) hRes,
    paramDeriv_const, Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.mul_assoc]

/-- Inverse-loop sensitivity `∂_θ ((I - H_{-+}^{(x,x)} Ψ)⁻¹)` (`L3264-3303`, with `I ⊗ ...`
and cancelled minus sign). -/
theorem paramDeriv_inv_sub_Hmp_mul_psi [Fintype ι]
    (hD : IsParamDiffAt D θ) (hU : IsParamDiffAt U θ)
    (hΨ : IsParamDiffAt Ψ θ) (hΞ : IsParamDiffAt Ξ θ) (x : ℝ)
    (hux : IsUnit (sfmFirstPassageDen (D θ) (U θ) (Ψ θ) (Ξ θ) x))
    (hinv : IsUnit
      ((1 : Matrix Sneg Sneg ℂ) - sfmFirstPassageHmp (D θ) (U θ) (Ψ θ) (Ξ θ) x x * Ψ θ)) :
    paramDeriv (fun θ' ↦
        ((1 : Matrix Sneg Sneg ℂ) -
          sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') x x * Ψ θ')⁻¹) θ =
      ((1 : Matrix Sneg Sneg ℂ) - sfmFirstPassageHmp (D θ) (U θ) (Ψ θ) (Ξ θ) x x * Ψ θ)⁻¹ *
        (paramDeriv (fun θ' ↦ sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') x x) θ *
            ((1 : Matrix ι ι ℂ) ⊗ₖ Ψ θ) +
          sfmFirstPassageHmp (D θ) (U θ) (Ψ θ) (Ξ θ) x x * paramDeriv Ψ θ) *
        ((1 : Matrix ι ι ℂ) ⊗ₖ
          ((1 : Matrix Sneg Sneg ℂ) - sfmFirstPassageHmp (D θ) (U θ) (Ψ θ) (Ξ θ) x x * Ψ θ)⁻¹) := by
  have hH := isParamDiffAt_sfmFirstPassageHmp hD hU hΨ hΞ hux (x := x) (y := x)
  rw [matrixInverseDeriv ((isParamDiffAt_const 1 θ).sub (hH.mul hΨ)) hinv,
    paramDeriv_sub (isParamDiffAt_const 1 θ) (hH.mul hΨ), paramDeriv_const, zero_sub,
    matrixProductDeriv hH hΨ]
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg]

/-- Inverse-loop sensitivity `∂_θ ((I - Ψ H_{-+}^{(x,x)})⁻¹)` (`L3305-3349`, with `I ⊗ ...`
and cancelled minus sign). -/
theorem paramDeriv_inv_sub_psi_mul_Hmp [Fintype ι]
    (hD : IsParamDiffAt D θ) (hU : IsParamDiffAt U θ)
    (hΨ : IsParamDiffAt Ψ θ) (hΞ : IsParamDiffAt Ξ θ) (x : ℝ)
    (hux : IsUnit (sfmFirstPassageDen (D θ) (U θ) (Ψ θ) (Ξ θ) x))
    (hinv : IsUnit
      ((1 : Matrix Spos Spos ℂ) - Ψ θ * sfmFirstPassageHmp (D θ) (U θ) (Ψ θ) (Ξ θ) x x)) :
    paramDeriv (fun θ' ↦
        ((1 : Matrix Spos Spos ℂ) -
          Ψ θ' * sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') x x)⁻¹) θ =
      ((1 : Matrix Spos Spos ℂ) - Ψ θ * sfmFirstPassageHmp (D θ) (U θ) (Ψ θ) (Ξ θ) x x)⁻¹ *
        (paramDeriv Ψ θ *
            ((1 : Matrix ι ι ℂ) ⊗ₖ sfmFirstPassageHmp (D θ) (U θ) (Ψ θ) (Ξ θ) x x) +
          Ψ θ * paramDeriv (fun θ' ↦ sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') x x) θ) *
        ((1 : Matrix ι ι ℂ) ⊗ₖ
          ((1 : Matrix Spos Spos ℂ) - Ψ θ * sfmFirstPassageHmp (D θ) (U θ) (Ψ θ) (Ξ θ) x x)⁻¹) := by
  have hH := isParamDiffAt_sfmFirstPassageHmp hD hU hΨ hΞ hux (x := x) (y := x)
  rw [matrixInverseDeriv ((isParamDiffAt_const 1 θ).sub (hΨ.mul hH)) hinv,
    paramDeriv_sub (isParamDiffAt_const 1 θ) (hΨ.mul hH), paramDeriv_const, zero_sub,
    matrixProductDeriv hΨ hH]
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg]

end BoundarySensitivity

/-! ### 4. Non-Vacuous Two-Phase Witness -/

section Witness

/-- Non-vacuous witness on `Spos = Unit`, `Sneg = Unit`, `Szero = Empty` with `T_{--} = -3`,
`T_{-+} = 3`, `D = -2`, `Ψ = 1/2`, `g_- = 1`, `s = 1`, `z = 1`: `transientBoundaryReturnMat`
is invertible (`5/8`), `sI - T_{⊖⊖}` is invertible (`4`), and
`\tilde{p}(1) = (2/5) * exp(-2)`. -/
theorem transient_twoPhase_witness :
    let T : Matrix ((Unit ⊕ Unit) ⊕ Empty) ((Unit ⊕ Unit) ⊕ Empty) ℝ :=
      Matrix.fromBlocks
        (Matrix.fromBlocks (Matrix.of fun _ _ ↦ (-2 : ℝ)) (Matrix.of fun _ _ ↦ (2 : ℝ))
          (Matrix.of fun _ _ ↦ (3 : ℝ)) (Matrix.of fun _ _ ↦ (-3 : ℝ)))
        0 0 0
    let gNeg : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ (1 : ℂ)
    let D : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ (-2 : ℂ)
    let Ψ : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ (1 / 2 : ℂ)
    IsUnit (transientBoundaryReturnMat T Ψ 1) ∧
      transientBoundaryProb gNeg T D Ψ 1 1 () (.inl ()) =
        ((2 / 5 : ℂ) * Complex.exp (-2 : ℂ)) := by
  intro T gNeg D Ψ
  have hres_inv :
      transientThetaThetaResolvent T 1 =
        Matrix.fromBlocks (Matrix.of fun _ _ ↦ (1 / 4 : ℂ)) 0 0 0 := by
    rw [transientThetaThetaResolvent_def]
    refine Matrix.inv_eq_right_inv ?_
    ext (u | e) (v | e')
    · cases u; cases v
      simp [T, Matrix.mul_apply, Fintype.sum_sum_type]
      norm_num
    · cases e'
    · cases e
    · cases e
  have hret_eq :
      transientBoundaryReturnMat T Ψ 1 = Matrix.of fun _ _ ↦ (5 / 8 : ℂ) := by
    rw [transientBoundaryReturnMat_def, hres_inv]
    ext u v; cases u; cases v
    simp [T, Ψ, Matrix.mul_apply, Fintype.sum_sum_type]
    norm_num
  have hret_inv :
      (transientBoundaryReturnMat T Ψ 1)⁻¹ = Matrix.of fun _ _ ↦ (8 / 5 : ℂ) := by
    rw [hret_eq]
    refine Matrix.inv_eq_right_inv ?_
    ext u v; cases u; cases v
    simp [Matrix.mul_apply]
  have hu : IsUnit (transientBoundaryReturnMat T Ψ 1) := by
    rw [hret_eq]
    refine ⟨⟨Matrix.of fun _ _ ↦ (5 / 8 : ℂ), Matrix.of fun _ _ ↦ (8 / 5 : ℂ), ?_, ?_⟩, rfl⟩
    all_goals
      ext u v; cases u; cases v
      simp [Matrix.mul_apply]
  refine ⟨hu, ?_⟩
  have hexp : NormedSpace.exp ((1 : ℝ) • D) = Matrix.of fun _ _ ↦ Complex.exp (-2 : ℂ) := by
    have hsmul : ((1 : ℝ) • D) = Matrix.diagonal (fun _ : Unit ↦ (-2 : ℂ)) := by
      ext u v; cases u; cases v; simp [D]
    rw [hsmul, Matrix.exp_diagonal]
    ext u v; cases u; cases v; simp [Complex.exp_eq_exp_ℂ]
  simp only [transientBoundaryProb_def, hret_inv, hres_inv, hexp]
  simp [gNeg, Matrix.mul_apply, Fintype.sum_sum_type]
  ring

end Witness

end Papers.arxiv_2605_21209
