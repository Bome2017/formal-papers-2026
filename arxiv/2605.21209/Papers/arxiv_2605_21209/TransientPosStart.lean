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

public import Papers.arxiv_2605_21209.TransientDensities

/-!
# Transient Laplace Transforms and Sensitivities for Positive-Phase Starts

Laplace transforms and parametric sensitivity formulas for the transient boundary probability
vector `\tilde{p}(s; θ)` and transient level density vectors `\tilde{f}_+(x, s; θ)`,
`\tilde{f}_-(x, s; θ)`, `\tilde{f}_0(x, s; θ)` when the SFM starts at level `X(0) = z > 0` in
a positive-rate phase `\varphi(0) \in \mathcal{S}_+` with initial distribution
`\mathbf{g}_+ = [g_i]_{i \in \mathcal{S}_+}` (`L3604-3718`).

## Main declarations

* `transientBoundaryProbPos`, `transientDensityPosStartPos`, `transientDensityPosStartNeg`,
  `transientDensityPosStartZero`: Laplace transforms starting in `S_+` (`L3607-3718`).
* `transientBoundaryProbPos_eq_transientBoundaryProb`: reduction
  `\tilde{p}_{S_+}(s; θ) = \tilde{p}_{S_-}(s; θ)|_{g_- = g_+ Ψ}` (`L3610`).
* `isParamDiffAt_transientBoundaryProbPos`, `isParamDiffAt_transientDensityPosStartPos`,
  `isParamDiffAt_transientDensityPosStartNeg`, `paramDeriv_transientBoundaryProbPos`,
  `paramDeriv_transientDensityPosStartPos`, `paramDeriv_transientDensityPosStartNeg`,
  `paramDeriv_transientDensityPosStartZero`: parametric sensitivities (`L3604-3718`).

## Source correspondence

`sens_sfms_2024_v32.tex` (`arXiv:2605.21209`):
* Section 4 (`L3604-3718`): transient Laplace transforms given start in `S_+`.

## Formalization Notes

1. `L3610`, `L3659`, `L3697`: denotes the first-hitting-of-`0` transform by `\tilde{\Psi}(s; θ)`
   (written `\Psi(s; θ)` elsewhere in the paper).
2. `L3701`: writes `H_{-+}^{(z,z)}` instead of `H_{-+}^{(x,x)}` in the `1{x ≤ z}` term of
   `\tilde{f}_-` (contrast `L4298`).
-/

public section

noncomputable section

open Filter Matrix MeasureTheory NormedSpace ProbabilityTheory Topology
open scoped BigOperators Kronecker Matrix Topology

namespace Papers.arxiv_2605_21209

/-! ### 1. Transient Laplace Transforms for Start in `S_+` (`L3607-3718`) -/

section PosStartTransforms

variable {Spos Sneg Szero : Type*}

/-- Laplace transform `\tilde{p}(s; θ)` of the boundary probability vector at level `0` given
start at `X(0) = z > 0` in `S_+` with distribution `g_+` (`L3607-3642`). -/
def transientBoundaryProbPos [Fintype Spos] [Fintype Sneg] [DecidableEq Sneg]
    [Fintype Szero] [DecidableEq Szero]
    (gPos : Matrix Unit Spos ℂ)
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (D : Matrix Sneg Sneg ℂ) (Ψ : Matrix Spos Sneg ℂ) (z : ℝ) (s : ℂ) :
    Matrix Unit (Sneg ⊕ Szero) ℂ :=
  gPos * Ψ * NormedSpace.exp (z • D) * (transientBoundaryReturnMat T Ψ s)⁻¹ *
    sfmZeroRowSelector Sneg Szero ℂ * transientThetaThetaResolvent T s

/-- Laplace transform `\tilde{f}_+(x, s; θ)` given start at `X(0) = z > 0` in `S_+` with
distribution `g_+` (`L3645-3679`). -/
def transientDensityPosStartPos [Fintype Spos] [DecidableEq Spos] [Fintype Sneg] [DecidableEq Sneg]
    [Fintype Szero] [DecidableEq Szero]
    (gPos : Matrix Unit Spos ℂ)
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (D : Matrix Sneg Sneg ℂ) (U : Matrix Spos Spos ℂ)
    (Ψ : Matrix Spos Sneg ℂ) (Ξ : Matrix Sneg Spos ℂ) (K : Matrix Spos Spos ℂ)
    (z x : ℝ) (s : ℂ) : Matrix Unit Spos ℂ :=
  transientBoundaryProbPos gPos T D Ψ z s * (sfmBlockThetaPos T).map Complex.ofRealHom *
      NormedSpace.exp (x • K) * ((fluidCPos cPos).map Complex.ofRealHom)⁻¹ +
    if x ≤ z then
      gPos * Ψ * NormedSpace.exp ((z - x) • D) *
        ((1 : Matrix Sneg Sneg ℂ) - sfmFirstPassageHmp D U Ψ Ξ x x * Ψ)⁻¹ *
        sfmFirstPassageHmp D U Ψ Ξ x x * ((fluidCPos cPos).map Complex.ofRealHom)⁻¹
    else
      gPos * sfmFirstPassageHpp D U Ψ Ξ z x *
        ((1 : Matrix Spos Spos ℂ) - Ψ * sfmFirstPassageHmp D U Ψ Ξ x x)⁻¹ *
        ((fluidCPos cPos).map Complex.ofRealHom)⁻¹

/-- Laplace transform `\tilde{f}_-(x, s; θ)` given start at `X(0) = z > 0` in `S_+` with
distribution `g_+` (`L3682-3717`, with `H_{-+}^{(x,x)}` in `1{x ≤ z}`). -/
def transientDensityPosStartNeg [Fintype Spos] [DecidableEq Spos] [Fintype Sneg] [DecidableEq Sneg]
    [Fintype Szero] [DecidableEq Szero]
    (gPos : Matrix Unit Spos ℂ)
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cNeg : Sneg → ℝ) (D : Matrix Sneg Sneg ℂ) (U : Matrix Spos Spos ℂ)
    (Ψ : Matrix Spos Sneg ℂ) (Ξ : Matrix Sneg Spos ℂ) (K : Matrix Spos Spos ℂ)
    (z x : ℝ) (s : ℂ) : Matrix Unit Sneg ℂ :=
  transientBoundaryProbPos gPos T D Ψ z s * (sfmBlockThetaPos T).map Complex.ofRealHom *
      NormedSpace.exp (x • K) * Ψ * ((fluidAbsCNeg cNeg).map Complex.ofRealHom)⁻¹ +
    if x ≤ z then
      gPos * Ψ * NormedSpace.exp ((z - x) • D) *
        ((1 : Matrix Sneg Sneg ℂ) - sfmFirstPassageHmp D U Ψ Ξ x x * Ψ)⁻¹ *
        ((fluidAbsCNeg cNeg).map Complex.ofRealHom)⁻¹
    else
      gPos * sfmFirstPassageHpp D U Ψ Ξ z x *
        ((1 : Matrix Spos Spos ℂ) - Ψ * sfmFirstPassageHmp D U Ψ Ξ x x)⁻¹ * Ψ *
        ((fluidAbsCNeg cNeg).map Complex.ofRealHom)⁻¹

/-- Laplace transform `\tilde{f}_0(x, s; θ)` given start at `X(0) = z > 0` in `S_+`. -/
def transientDensityPosStartZero [Fintype Spos] [DecidableEq Spos] [Fintype Sneg] [DecidableEq Sneg]
    [Fintype Szero] [DecidableEq Szero]
    (gPos : Matrix Unit Spos ℂ)
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (D : Matrix Sneg Sneg ℂ) (U : Matrix Spos Spos ℂ)
    (Ψ : Matrix Spos Sneg ℂ) (Ξ : Matrix Sneg Spos ℂ) (K : Matrix Spos Spos ℂ)
    (z x : ℝ) (s : ℂ) : Matrix Unit Szero ℂ :=
  Matrix.fromCols
      (transientDensityPosStartPos gPos T cPos D U Ψ Ξ K z x s)
      (transientDensityPosStartNeg gPos T cNeg D U Ψ Ξ K z x s) *
    (sfmBlockPosNegZero T).map Complex.ofRealHom * transientZeroResolvent T s

lemma transientBoundaryProbPos_def [Fintype Spos] [Fintype Sneg] [DecidableEq Sneg]
    [Fintype Szero] [DecidableEq Szero]
    (gPos : Matrix Unit Spos ℂ)
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (D : Matrix Sneg Sneg ℂ) (Ψ : Matrix Spos Sneg ℂ) (z : ℝ) (s : ℂ) :
    transientBoundaryProbPos gPos T D Ψ z s =
      gPos * Ψ * NormedSpace.exp (z • D) * (transientBoundaryReturnMat T Ψ s)⁻¹ *
        sfmZeroRowSelector Sneg Szero ℂ * transientThetaThetaResolvent T s := by
  unfold transientBoundaryProbPos; rfl

/-- Algebraic reduction: `\tilde{p}(s; θ)` from `S_+` with initial distribution `g_+` equals
`\tilde{p}(s; θ)` from `S_-` with induced hitting distribution `g_+ Ψ(s; θ)` (`L3610`). -/
theorem transientBoundaryProbPos_eq_transientBoundaryProb [Fintype Spos] [Fintype Sneg]
    [DecidableEq Sneg] [Fintype Szero] [DecidableEq Szero]
    (gPos : Matrix Unit Spos ℂ)
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (D : Matrix Sneg Sneg ℂ) (Ψ : Matrix Spos Sneg ℂ) (z : ℝ) (s : ℂ) :
    transientBoundaryProbPos gPos T D Ψ z s =
      transientBoundaryProb (gPos * Ψ) T D Ψ z s := by
  rw [transientBoundaryProbPos_def, transientBoundaryProb_def]

lemma transientDensityPosStartPos_def [Fintype Spos] [DecidableEq Spos] [Fintype Sneg]
    [DecidableEq Sneg] [Fintype Szero] [DecidableEq Szero]
    (gPos : Matrix Unit Spos ℂ)
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (D : Matrix Sneg Sneg ℂ) (U : Matrix Spos Spos ℂ)
    (Ψ : Matrix Spos Sneg ℂ) (Ξ : Matrix Sneg Spos ℂ) (K : Matrix Spos Spos ℂ)
    (z x : ℝ) (s : ℂ) :
    transientDensityPosStartPos gPos T cPos D U Ψ Ξ K z x s =
      transientBoundaryProbPos gPos T D Ψ z s * (sfmBlockThetaPos T).map Complex.ofRealHom *
          NormedSpace.exp (x • K) * ((fluidCPos cPos).map Complex.ofRealHom)⁻¹ +
        if x ≤ z then
          gPos * Ψ * NormedSpace.exp ((z - x) • D) *
            ((1 : Matrix Sneg Sneg ℂ) - sfmFirstPassageHmp D U Ψ Ξ x x * Ψ)⁻¹ *
            sfmFirstPassageHmp D U Ψ Ξ x x * ((fluidCPos cPos).map Complex.ofRealHom)⁻¹
        else
          gPos * sfmFirstPassageHpp D U Ψ Ξ z x *
            ((1 : Matrix Spos Spos ℂ) - Ψ * sfmFirstPassageHmp D U Ψ Ξ x x)⁻¹ *
            ((fluidCPos cPos).map Complex.ofRealHom)⁻¹ := by
  unfold transientDensityPosStartPos; rfl

lemma transientDensityPosStartNeg_def [Fintype Spos] [DecidableEq Spos] [Fintype Sneg]
    [DecidableEq Sneg] [Fintype Szero] [DecidableEq Szero]
    (gPos : Matrix Unit Spos ℂ)
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cNeg : Sneg → ℝ) (D : Matrix Sneg Sneg ℂ) (U : Matrix Spos Spos ℂ)
    (Ψ : Matrix Spos Sneg ℂ) (Ξ : Matrix Sneg Spos ℂ) (K : Matrix Spos Spos ℂ)
    (z x : ℝ) (s : ℂ) :
    transientDensityPosStartNeg gPos T cNeg D U Ψ Ξ K z x s =
      transientBoundaryProbPos gPos T D Ψ z s * (sfmBlockThetaPos T).map Complex.ofRealHom *
          NormedSpace.exp (x • K) * Ψ * ((fluidAbsCNeg cNeg).map Complex.ofRealHom)⁻¹ +
        if x ≤ z then
          gPos * Ψ * NormedSpace.exp ((z - x) • D) *
            ((1 : Matrix Sneg Sneg ℂ) - sfmFirstPassageHmp D U Ψ Ξ x x * Ψ)⁻¹ *
            ((fluidAbsCNeg cNeg).map Complex.ofRealHom)⁻¹
        else
          gPos * sfmFirstPassageHpp D U Ψ Ξ z x *
            ((1 : Matrix Spos Spos ℂ) - Ψ * sfmFirstPassageHmp D U Ψ Ξ x x)⁻¹ * Ψ *
            ((fluidAbsCNeg cNeg).map Complex.ofRealHom)⁻¹ := by
  unfold transientDensityPosStartNeg; rfl

lemma transientDensityPosStartZero_def [Fintype Spos] [DecidableEq Spos] [Fintype Sneg]
    [DecidableEq Sneg] [Fintype Szero] [DecidableEq Szero]
    (gPos : Matrix Unit Spos ℂ)
    (T : Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : Spos → ℝ) (cNeg : Sneg → ℝ) (D : Matrix Sneg Sneg ℂ) (U : Matrix Spos Spos ℂ)
    (Ψ : Matrix Spos Sneg ℂ) (Ξ : Matrix Sneg Spos ℂ) (K : Matrix Spos Spos ℂ)
    (z x : ℝ) (s : ℂ) :
    transientDensityPosStartZero gPos T cPos cNeg D U Ψ Ξ K z x s =
      Matrix.fromCols
          (transientDensityPosStartPos gPos T cPos D U Ψ Ξ K z x s)
          (transientDensityPosStartNeg gPos T cNeg D U Ψ Ξ K z x s) *
        (sfmBlockPosNegZero T).map Complex.ofRealHom * transientZeroResolvent T s := by
  unfold transientDensityPosStartZero; rfl

end PosStartTransforms

/-! ### 2. Parametric Sensitivities for Start in `S_+` (`L3604-3718`) -/

section PosStartSensitivity

variable {ι Spos Sneg Szero : Type*} [DecidableEq ι]
  [Fintype Spos] [DecidableEq Spos] [Fintype Sneg] [DecidableEq Sneg]
  [Fintype Szero] [DecidableEq Szero]
  {T : (ι → ℝ) → Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ}
  {cPos : (ι → ℝ) → Spos → ℝ} {cNeg : (ι → ℝ) → Sneg → ℝ}
  {D : (ι → ℝ) → Matrix Sneg Sneg ℂ} {U : (ι → ℝ) → Matrix Spos Spos ℂ}
  {Ψ : (ι → ℝ) → Matrix Spos Sneg ℂ} {Ξ : (ι → ℝ) → Matrix Sneg Spos ℂ}
  {K : (ι → ℝ) → Matrix Spos Spos ℂ} {θ : ι → ℝ}

omit [DecidableEq Spos] in
/-- Parametric differentiability of `transientBoundaryProbPos`. -/
theorem isParamDiffAt_transientBoundaryProbPos (gPos : Matrix Unit Spos ℂ)
    (hT : IsParamDiffAt T θ) (hD : IsParamDiffAt D θ) (hΨ : IsParamDiffAt Ψ θ)
    (z : ℝ) {s : ℂ}
    (hs : IsUnit (s • (1 : Matrix (Sneg ⊕ Szero) (Sneg ⊕ Szero) ℂ) -
      (sfmBlockThetaTheta (T θ)).map Complex.ofRealHom))
    (hr : IsUnit (transientBoundaryReturnMat (T θ) (Ψ θ) s)) :
    IsParamDiffAt (fun θ' ↦ transientBoundaryProbPos gPos (T θ') (D θ') (Ψ θ') z s) θ := by
  have heq : (fun θ' ↦ transientBoundaryProbPos gPos (T θ') (D θ') (Ψ θ') z s) = fun θ' ↦
      gPos * Ψ θ' * NormedSpace.exp (z • D θ') * (transientBoundaryReturnMat (T θ') (Ψ θ') s)⁻¹ *
        sfmZeroRowSelector Sneg Szero ℂ * transientThetaThetaResolvent (T θ') s := by
    funext θ'; exact transientBoundaryProbPos_def gPos (T θ') (D θ') (Ψ θ') z s
  rw [heq]
  exact ((((((isParamDiffAt_const gPos θ).mul hΨ).mul (hD.exp_smul z)).mul
    ((isParamDiffAt_transientBoundaryReturnMat hT hΨ hs).inv hr)).mul
    (isParamDiffAt_const _ θ)).mul (isParamDiffAt_transientThetaThetaResolvent hT hs))

omit [DecidableEq Spos] in
/-- Boundary probability sensitivity for start in `S_+` (`L3607-3642`):
`∂_θ \tilde{p}_{S_+}(s; θ)` via
`\tilde{p}_{S_+}(s; θ) = (g_+ Ψ(s; θ)) e^{Dz} R_ret⁻¹ [I|0] (-T_{⊖⊖}+sI)⁻¹`. -/
theorem paramDeriv_transientBoundaryProbPos [Fintype ι] (gPos : Matrix Unit Spos ℂ)
    (hT : IsParamDiffAt T θ) (hD : IsParamDiffAt D θ) (hΨ : IsParamDiffAt Ψ θ)
    (z : ℝ) {s : ℂ}
    (hs : IsUnit (s • (1 : Matrix (Sneg ⊕ Szero) (Sneg ⊕ Szero) ℂ) -
      (sfmBlockThetaTheta (T θ)).map Complex.ofRealHom))
    (hr : IsUnit (transientBoundaryReturnMat (T θ) (Ψ θ) s)) :
    paramDeriv (fun θ' ↦ transientBoundaryProbPos gPos (T θ') (D θ') (Ψ θ') z s) θ =
      gPos * paramDeriv Ψ θ *
          ((1 : Matrix ι ι ℂ) ⊗ₖ
            (NormedSpace.exp (z • D θ) * (transientBoundaryReturnMat (T θ) (Ψ θ) s)⁻¹ *
              sfmZeroRowSelector Sneg Szero ℂ * transientThetaThetaResolvent (T θ) s)) +
        gPos * Ψ θ *
          paramDeriv (fun θ' ↦
            NormedSpace.exp (z • D θ') * (transientBoundaryReturnMat (T θ') (Ψ θ') s)⁻¹ *
              sfmZeroRowSelector Sneg Szero ℂ * transientThetaThetaResolvent (T θ') s) θ := by
  let Tail := fun θ' ↦
    NormedSpace.exp (z • D θ') * (transientBoundaryReturnMat (T θ') (Ψ θ') s)⁻¹ *
      sfmZeroRowSelector Sneg Szero ℂ * transientThetaThetaResolvent (T θ') s
  have hTail : IsParamDiffAt Tail θ :=
    (((hD.exp_smul z).mul ((isParamDiffAt_transientBoundaryReturnMat hT hΨ hs).inv hr)).mul
      (isParamDiffAt_const _ θ)).mul (isParamDiffAt_transientThetaThetaResolvent hT hs)
  have heq : (fun θ' ↦ transientBoundaryProbPos gPos (T θ') (D θ') (Ψ θ') z s) = fun θ' ↦
      (gPos * Ψ θ') * Tail θ' := by
    funext θ'; simp only [transientBoundaryProbPos_def, Tail, Matrix.mul_assoc]
  rw [heq, matrixProductDeriv ((isParamDiffAt_const gPos θ).mul hΨ) hTail,
    matrixProductDeriv (isParamDiffAt_const gPos θ) hΨ, paramDeriv_const, Matrix.zero_mul,
    zero_add]

/-- Parametric differentiability of `transientDensityPosStartPos` and
`transientDensityPosStartNeg`. -/
theorem isParamDiffAt_transientDensityPosStartPos (gPos : Matrix Unit Spos ℂ)
    (hT : IsParamDiffAt T θ) (hcPos : IsParamDiffAt (fun θ' ↦ fluidCPos (cPos θ')) θ)
    (hpos : ∀ i, cPos θ i ≠ 0) (hD : IsParamDiffAt D θ) (hU : IsParamDiffAt U θ)
    (hΨ : IsParamDiffAt Ψ θ) (hΞ : IsParamDiffAt Ξ θ) (hK : IsParamDiffAt K θ)
    (z x : ℝ) {s : ℂ}
    (hs : IsUnit (s • (1 : Matrix (Sneg ⊕ Szero) (Sneg ⊕ Szero) ℂ) -
      (sfmBlockThetaTheta (T θ)).map Complex.ofRealHom))
    (hr : IsUnit (transientBoundaryReturnMat (T θ) (Ψ θ) s))
    (hux : IsUnit (sfmFirstPassageDen (D θ) (U θ) (Ψ θ) (Ξ θ) x))
    (hinvNeg : IsUnit
      ((1 : Matrix Sneg Sneg ℂ) - sfmFirstPassageHmp (D θ) (U θ) (Ψ θ) (Ξ θ) x x * Ψ θ))
    (hinvPos : IsUnit
      ((1 : Matrix Spos Spos ℂ) - Ψ θ * sfmFirstPassageHmp (D θ) (U θ) (Ψ θ) (Ξ θ) x x)) :
    IsParamDiffAt (fun θ' ↦
      transientDensityPosStartPos gPos (T θ') (cPos θ') (D θ') (U θ') (Ψ θ') (Ξ θ')
        (K θ') z x s) θ := by
  have heq : (fun θ' ↦
      transientDensityPosStartPos gPos (T θ') (cPos θ') (D θ') (U θ') (Ψ θ') (Ξ θ')
        (K θ') z x s) =
      fun θ' ↦ transientBoundaryProbPos gPos (T θ') (D θ') (Ψ θ') z s *
          (sfmBlockThetaPos (T θ')).map Complex.ofRealHom *
          NormedSpace.exp (x • K θ') * ((fluidCPos (cPos θ')).map Complex.ofRealHom)⁻¹ +
        if x ≤ z then
          gPos * (Ψ θ' * NormedSpace.exp ((z - x) • D θ') *
            ((1 : Matrix Sneg Sneg ℂ) -
              sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') x x * Ψ θ')⁻¹ *
            sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') x x *
            ((fluidCPos (cPos θ')).map Complex.ofRealHom)⁻¹)
        else
          gPos * (sfmFirstPassageHpp (D θ') (U θ') (Ψ θ') (Ξ θ') z x *
            ((1 : Matrix Spos Spos ℂ) -
              Ψ θ' * sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') x x)⁻¹ *
            ((fluidCPos (cPos θ')).map Complex.ofRealHom)⁻¹) := by
    funext θ'; simp only [transientDensityPosStartPos_def, Matrix.mul_assoc]
  have hP := isParamDiffAt_transientBoundaryProbPos gPos hT hD hΨ z hs hr
  have hTtp := (isParamDiffAt_sfmBlockThetaPos hT).map_ofReal
  have hC := hcPos.map_ofReal.inv (isUnit_map_ofReal_fluidCPos hpos)
  have hHx := isParamDiffAt_sfmFirstPassageHmp hD hU hΨ hΞ hux (x := x) (y := x)
  have hHzx := isParamDiffAt_sfmFirstPassageHpp hD hU hΨ hΞ hux (x := z) (y := x)
  rw [heq]
  refine (((hP.mul hTtp).mul (hK.exp_smul x)).mul hC).add ?_
  by_cases hxz : x ≤ z <;> simp only [hxz, ↓reduceIte]
  · exact (isParamDiffAt_const gPos θ).mul
      (((((hΨ.mul (hD.exp_smul (z - x))).mul
        (((isParamDiffAt_const 1 θ).sub (hHx.mul hΨ)).inv hinvNeg)).mul hHx).mul hC))
  · exact (isParamDiffAt_const gPos θ).mul
      ((hHzx.mul (((isParamDiffAt_const 1 θ).sub (hΨ.mul hHx)).inv hinvPos)).mul hC)

theorem isParamDiffAt_transientDensityPosStartNeg (gPos : Matrix Unit Spos ℂ)
    (hT : IsParamDiffAt T θ) (hcNeg : IsParamDiffAt (fun θ' ↦ fluidAbsCNeg (cNeg θ')) θ)
    (hneg : ∀ j, cNeg θ j ≠ 0) (hD : IsParamDiffAt D θ) (hU : IsParamDiffAt U θ)
    (hΨ : IsParamDiffAt Ψ θ) (hΞ : IsParamDiffAt Ξ θ) (hK : IsParamDiffAt K θ)
    (z x : ℝ) {s : ℂ}
    (hs : IsUnit (s • (1 : Matrix (Sneg ⊕ Szero) (Sneg ⊕ Szero) ℂ) -
      (sfmBlockThetaTheta (T θ)).map Complex.ofRealHom))
    (hr : IsUnit (transientBoundaryReturnMat (T θ) (Ψ θ) s))
    (hux : IsUnit (sfmFirstPassageDen (D θ) (U θ) (Ψ θ) (Ξ θ) x))
    (hinvNeg : IsUnit
      ((1 : Matrix Sneg Sneg ℂ) - sfmFirstPassageHmp (D θ) (U θ) (Ψ θ) (Ξ θ) x x * Ψ θ))
    (hinvPos : IsUnit
      ((1 : Matrix Spos Spos ℂ) - Ψ θ * sfmFirstPassageHmp (D θ) (U θ) (Ψ θ) (Ξ θ) x x)) :
    IsParamDiffAt (fun θ' ↦
      transientDensityPosStartNeg gPos (T θ') (cNeg θ') (D θ') (U θ') (Ψ θ') (Ξ θ')
        (K θ') z x s) θ := by
  have heq : (fun θ' ↦
      transientDensityPosStartNeg gPos (T θ') (cNeg θ') (D θ') (U θ') (Ψ θ') (Ξ θ')
        (K θ') z x s) =
      fun θ' ↦ transientBoundaryProbPos gPos (T θ') (D θ') (Ψ θ') z s *
          (sfmBlockThetaPos (T θ')).map Complex.ofRealHom *
          NormedSpace.exp (x • K θ') * Ψ θ' *
          ((fluidAbsCNeg (cNeg θ')).map Complex.ofRealHom)⁻¹ +
        if x ≤ z then
          gPos * (Ψ θ' * NormedSpace.exp ((z - x) • D θ') *
            ((1 : Matrix Sneg Sneg ℂ) -
              sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') x x * Ψ θ')⁻¹ *
            ((fluidAbsCNeg (cNeg θ')).map Complex.ofRealHom)⁻¹)
        else
          gPos * (sfmFirstPassageHpp (D θ') (U θ') (Ψ θ') (Ξ θ') z x *
            ((1 : Matrix Spos Spos ℂ) -
              Ψ θ' * sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') x x)⁻¹ *
            Ψ θ' * ((fluidAbsCNeg (cNeg θ')).map Complex.ofRealHom)⁻¹) := by
    funext θ'; simp only [transientDensityPosStartNeg_def, Matrix.mul_assoc]
  have hP := isParamDiffAt_transientBoundaryProbPos gPos hT hD hΨ z hs hr
  have hTtp := (isParamDiffAt_sfmBlockThetaPos hT).map_ofReal
  have hC := hcNeg.map_ofReal.inv (isUnit_map_ofReal_fluidAbsCNeg hneg)
  have hHx := isParamDiffAt_sfmFirstPassageHmp hD hU hΨ hΞ hux (x := x) (y := x)
  have hHzx := isParamDiffAt_sfmFirstPassageHpp hD hU hΨ hΞ hux (x := z) (y := x)
  rw [heq]
  refine ((((hP.mul hTtp).mul (hK.exp_smul x)).mul hΨ).mul hC).add ?_
  by_cases hxz : x ≤ z <;> simp only [hxz, ↓reduceIte]
  · exact (isParamDiffAt_const gPos θ).mul
      ((((hΨ.mul (hD.exp_smul (z - x))).mul
        (((isParamDiffAt_const 1 θ).sub (hHx.mul hΨ)).inv hinvNeg)).mul hC))
  · exact (isParamDiffAt_const gPos θ).mul
      (((hHzx.mul (((isParamDiffAt_const 1 θ).sub (hΨ.mul hHx)).inv hinvPos)).mul hΨ).mul hC)

/-- Transient density sensitivity `∂_θ \tilde{f}_+(x, s; θ)` for start in `S_+` (`L3645-3679`). -/
theorem paramDeriv_transientDensityPosStartPos [Finite ι] (gPos : Matrix Unit Spos ℂ)
    (hT : IsParamDiffAt T θ) (hcPos : IsParamDiffAt (fun θ' ↦ fluidCPos (cPos θ')) θ)
    (hpos : ∀ i, cPos θ i ≠ 0) (hD : IsParamDiffAt D θ) (hU : IsParamDiffAt U θ)
    (hΨ : IsParamDiffAt Ψ θ) (hΞ : IsParamDiffAt Ξ θ) (hK : IsParamDiffAt K θ)
    (z x : ℝ) {s : ℂ}
    (hs : IsUnit (s • (1 : Matrix (Sneg ⊕ Szero) (Sneg ⊕ Szero) ℂ) -
      (sfmBlockThetaTheta (T θ)).map Complex.ofRealHom))
    (hr : IsUnit (transientBoundaryReturnMat (T θ) (Ψ θ) s))
    (hux : IsUnit (sfmFirstPassageDen (D θ) (U θ) (Ψ θ) (Ξ θ) x))
    (hinvNeg : IsUnit
      ((1 : Matrix Sneg Sneg ℂ) - sfmFirstPassageHmp (D θ) (U θ) (Ψ θ) (Ξ θ) x x * Ψ θ))
    (hinvPos : IsUnit
      ((1 : Matrix Spos Spos ℂ) - Ψ θ * sfmFirstPassageHmp (D θ) (U θ) (Ψ θ) (Ξ θ) x x)) :
    paramDeriv (fun θ' ↦
        transientDensityPosStartPos gPos (T θ') (cPos θ') (D θ') (U θ') (Ψ θ') (Ξ θ')
          (K θ') z x s) θ =
      paramDeriv (fun θ' ↦
          transientBoundaryProbPos gPos (T θ') (D θ') (Ψ θ') z s *
            (sfmBlockThetaPos (T θ')).map Complex.ofRealHom *
            NormedSpace.exp (x • K θ') * ((fluidCPos (cPos θ')).map Complex.ofRealHom)⁻¹) θ +
        if x ≤ z then
          gPos * paramDeriv (fun θ' ↦
            Ψ θ' * NormedSpace.exp ((z - x) • D θ') *
              ((1 : Matrix Sneg Sneg ℂ) -
                sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') x x * Ψ θ')⁻¹ *
              sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') x x *
              ((fluidCPos (cPos θ')).map Complex.ofRealHom)⁻¹) θ
        else
          gPos * paramDeriv (fun θ' ↦
            sfmFirstPassageHpp (D θ') (U θ') (Ψ θ') (Ξ θ') z x *
              ((1 : Matrix Spos Spos ℂ) -
                Ψ θ' * sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') x x)⁻¹ *
              ((fluidCPos (cPos θ')).map Complex.ofRealHom)⁻¹) θ := by
  have : Fintype ι := Fintype.ofFinite ι
  have heq : (fun θ' ↦
      transientDensityPosStartPos gPos (T θ') (cPos θ') (D θ') (U θ') (Ψ θ') (Ξ θ')
        (K θ') z x s) =
      fun θ' ↦ transientBoundaryProbPos gPos (T θ') (D θ') (Ψ θ') z s *
          (sfmBlockThetaPos (T θ')).map Complex.ofRealHom *
          NormedSpace.exp (x • K θ') * ((fluidCPos (cPos θ')).map Complex.ofRealHom)⁻¹ +
        if x ≤ z then
          gPos * (Ψ θ' * NormedSpace.exp ((z - x) • D θ') *
            ((1 : Matrix Sneg Sneg ℂ) -
              sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') x x * Ψ θ')⁻¹ *
            sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') x x *
            ((fluidCPos (cPos θ')).map Complex.ofRealHom)⁻¹)
        else
          gPos * (sfmFirstPassageHpp (D θ') (U θ') (Ψ θ') (Ξ θ') z x *
            ((1 : Matrix Spos Spos ℂ) -
              Ψ θ' * sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') x x)⁻¹ *
            ((fluidCPos (cPos θ')).map Complex.ofRealHom)⁻¹) := by
    funext θ'; simp only [transientDensityPosStartPos_def, Matrix.mul_assoc]
  have hP := isParamDiffAt_transientBoundaryProbPos gPos hT hD hΨ z hs hr
  have hTtp := (isParamDiffAt_sfmBlockThetaPos hT).map_ofReal
  have hC := hcPos.map_ofReal.inv (isUnit_map_ofReal_fluidCPos hpos)
  have hHx := isParamDiffAt_sfmFirstPassageHmp hD hU hΨ hΞ hux (x := x) (y := x)
  have hHzx := isParamDiffAt_sfmFirstPassageHpp hD hU hΨ hΞ hux (x := z) (y := x)
  rw [heq, paramDeriv_add (((hP.mul hTtp).mul (hK.exp_smul x)).mul hC), paramDeriv_ite]
  · congr 1
    by_cases hxz : x ≤ z <;> simp only [hxz, ↓reduceIte]
    · rw [matrixProductDeriv (isParamDiffAt_const gPos θ)
          (((((hΨ.mul (hD.exp_smul (z - x))).mul
            (((isParamDiffAt_const 1 θ).sub (hHx.mul hΨ)).inv hinvNeg)).mul hHx).mul hC)),
        paramDeriv_const, Matrix.zero_mul, zero_add]
    · rw [matrixProductDeriv (isParamDiffAt_const gPos θ)
          ((hHzx.mul (((isParamDiffAt_const 1 θ).sub (hΨ.mul hHx)).inv hinvPos)).mul hC),
        paramDeriv_const, Matrix.zero_mul, zero_add]
  · by_cases hxz : x ≤ z <;> simp only [hxz, ↓reduceIte]
    · exact (isParamDiffAt_const gPos θ).mul
        (((((hΨ.mul (hD.exp_smul (z - x))).mul
          (((isParamDiffAt_const 1 θ).sub (hHx.mul hΨ)).inv hinvNeg)).mul hHx).mul hC))
    · exact (isParamDiffAt_const gPos θ).mul
        ((hHzx.mul (((isParamDiffAt_const 1 θ).sub (hΨ.mul hHx)).inv hinvPos)).mul hC)

/-- Transient density sensitivity `∂_θ \tilde{f}_-(x, s; θ)` for start in `S_+` (`L3682-3717`). -/
theorem paramDeriv_transientDensityPosStartNeg [Finite ι] (gPos : Matrix Unit Spos ℂ)
    (hT : IsParamDiffAt T θ) (hcNeg : IsParamDiffAt (fun θ' ↦ fluidAbsCNeg (cNeg θ')) θ)
    (hneg : ∀ j, cNeg θ j ≠ 0) (hD : IsParamDiffAt D θ) (hU : IsParamDiffAt U θ)
    (hΨ : IsParamDiffAt Ψ θ) (hΞ : IsParamDiffAt Ξ θ) (hK : IsParamDiffAt K θ)
    (z x : ℝ) {s : ℂ}
    (hs : IsUnit (s • (1 : Matrix (Sneg ⊕ Szero) (Sneg ⊕ Szero) ℂ) -
      (sfmBlockThetaTheta (T θ)).map Complex.ofRealHom))
    (hr : IsUnit (transientBoundaryReturnMat (T θ) (Ψ θ) s))
    (hux : IsUnit (sfmFirstPassageDen (D θ) (U θ) (Ψ θ) (Ξ θ) x))
    (hinvNeg : IsUnit
      ((1 : Matrix Sneg Sneg ℂ) - sfmFirstPassageHmp (D θ) (U θ) (Ψ θ) (Ξ θ) x x * Ψ θ))
    (hinvPos : IsUnit
      ((1 : Matrix Spos Spos ℂ) - Ψ θ * sfmFirstPassageHmp (D θ) (U θ) (Ψ θ) (Ξ θ) x x)) :
    paramDeriv (fun θ' ↦
        transientDensityPosStartNeg gPos (T θ') (cNeg θ') (D θ') (U θ') (Ψ θ') (Ξ θ')
          (K θ') z x s) θ =
      paramDeriv (fun θ' ↦
          transientBoundaryProbPos gPos (T θ') (D θ') (Ψ θ') z s *
            (sfmBlockThetaPos (T θ')).map Complex.ofRealHom *
            NormedSpace.exp (x • K θ') * Ψ θ' *
            ((fluidAbsCNeg (cNeg θ')).map Complex.ofRealHom)⁻¹) θ +
        if x ≤ z then
          gPos * paramDeriv (fun θ' ↦
            Ψ θ' * NormedSpace.exp ((z - x) • D θ') *
              ((1 : Matrix Sneg Sneg ℂ) -
                sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') x x * Ψ θ')⁻¹ *
              ((fluidAbsCNeg (cNeg θ')).map Complex.ofRealHom)⁻¹) θ
        else
          gPos * paramDeriv (fun θ' ↦
            sfmFirstPassageHpp (D θ') (U θ') (Ψ θ') (Ξ θ') z x *
              ((1 : Matrix Spos Spos ℂ) -
                Ψ θ' * sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') x x)⁻¹ *
              Ψ θ' * ((fluidAbsCNeg (cNeg θ')).map Complex.ofRealHom)⁻¹) θ := by
  have : Fintype ι := Fintype.ofFinite ι
  have heq : (fun θ' ↦
      transientDensityPosStartNeg gPos (T θ') (cNeg θ') (D θ') (U θ') (Ψ θ') (Ξ θ')
        (K θ') z x s) =
      fun θ' ↦ transientBoundaryProbPos gPos (T θ') (D θ') (Ψ θ') z s *
          (sfmBlockThetaPos (T θ')).map Complex.ofRealHom *
          NormedSpace.exp (x • K θ') * Ψ θ' *
          ((fluidAbsCNeg (cNeg θ')).map Complex.ofRealHom)⁻¹ +
        if x ≤ z then
          gPos * (Ψ θ' * NormedSpace.exp ((z - x) • D θ') *
            ((1 : Matrix Sneg Sneg ℂ) -
              sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') x x * Ψ θ')⁻¹ *
            ((fluidAbsCNeg (cNeg θ')).map Complex.ofRealHom)⁻¹)
        else
          gPos * (sfmFirstPassageHpp (D θ') (U θ') (Ψ θ') (Ξ θ') z x *
            ((1 : Matrix Spos Spos ℂ) -
              Ψ θ' * sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') x x)⁻¹ *
            Ψ θ' * ((fluidAbsCNeg (cNeg θ')).map Complex.ofRealHom)⁻¹) := by
    funext θ'; simp only [transientDensityPosStartNeg_def, Matrix.mul_assoc]
  have hP := isParamDiffAt_transientBoundaryProbPos gPos hT hD hΨ z hs hr
  have hTtp := (isParamDiffAt_sfmBlockThetaPos hT).map_ofReal
  have hC := hcNeg.map_ofReal.inv (isUnit_map_ofReal_fluidAbsCNeg hneg)
  have hHx := isParamDiffAt_sfmFirstPassageHmp hD hU hΨ hΞ hux (x := x) (y := x)
  have hHzx := isParamDiffAt_sfmFirstPassageHpp hD hU hΨ hΞ hux (x := z) (y := x)
  rw [heq, paramDeriv_add ((((hP.mul hTtp).mul (hK.exp_smul x)).mul hΨ).mul hC), paramDeriv_ite]
  · congr 1
    by_cases hxz : x ≤ z <;> simp only [hxz, ↓reduceIte]
    · rw [matrixProductDeriv (isParamDiffAt_const gPos θ)
          ((((hΨ.mul (hD.exp_smul (z - x))).mul
            (((isParamDiffAt_const 1 θ).sub (hHx.mul hΨ)).inv hinvNeg)).mul hC)),
        paramDeriv_const, Matrix.zero_mul, zero_add]
    · rw [matrixProductDeriv (isParamDiffAt_const gPos θ)
          (((hHzx.mul (((isParamDiffAt_const 1 θ).sub (hΨ.mul hHx)).inv hinvPos)).mul hΨ).mul
            hC),
        paramDeriv_const, Matrix.zero_mul, zero_add]
  · by_cases hxz : x ≤ z <;> simp only [hxz, ↓reduceIte]
    · exact (isParamDiffAt_const gPos θ).mul
        ((((hΨ.mul (hD.exp_smul (z - x))).mul
          (((isParamDiffAt_const 1 θ).sub (hHx.mul hΨ)).inv hinvNeg)).mul hC))
    · exact (isParamDiffAt_const gPos θ).mul
        (((hHzx.mul (((isParamDiffAt_const 1 θ).sub (hΨ.mul hHx)).inv hinvPos)).mul hΨ).mul hC)

/-- Transient density sensitivity `∂_θ \tilde{f}_0(x, s; θ)` for start in `S_+`. -/
theorem paramDeriv_transientDensityPosStartZero [Fintype ι] (gPos : Matrix Unit Spos ℂ)
    (hT : IsParamDiffAt T θ)
    (hcPos : IsParamDiffAt (fun θ' ↦ fluidCPos (cPos θ')) θ) (hpos : ∀ i, cPos θ i ≠ 0)
    (hcNeg : IsParamDiffAt (fun θ' ↦ fluidAbsCNeg (cNeg θ')) θ) (hneg : ∀ j, cNeg θ j ≠ 0)
    (hD : IsParamDiffAt D θ) (hU : IsParamDiffAt U θ)
    (hΨ : IsParamDiffAt Ψ θ) (hΞ : IsParamDiffAt Ξ θ) (hK : IsParamDiffAt K θ)
    (z x : ℝ) {s : ℂ}
    (hs0 : IsUnit (s • (1 : Matrix Szero Szero ℂ) - (sfmBlock00 (T θ)).map Complex.ofRealHom))
    (hs : IsUnit (s • (1 : Matrix (Sneg ⊕ Szero) (Sneg ⊕ Szero) ℂ) -
      (sfmBlockThetaTheta (T θ)).map Complex.ofRealHom))
    (hr : IsUnit (transientBoundaryReturnMat (T θ) (Ψ θ) s))
    (hux : IsUnit (sfmFirstPassageDen (D θ) (U θ) (Ψ θ) (Ξ θ) x))
    (hinvNeg : IsUnit
      ((1 : Matrix Sneg Sneg ℂ) - sfmFirstPassageHmp (D θ) (U θ) (Ψ θ) (Ξ θ) x x * Ψ θ))
    (hinvPos : IsUnit
      ((1 : Matrix Spos Spos ℂ) - Ψ θ * sfmFirstPassageHmp (D θ) (U θ) (Ψ θ) (Ξ θ) x x)) :
    paramDeriv (fun θ' ↦
        transientDensityPosStartZero gPos (T θ') (cPos θ') (cNeg θ') (D θ') (U θ') (Ψ θ') (Ξ θ')
          (K θ') z x s) θ =
      paramDeriv (fun θ' ↦ Matrix.fromCols
          (transientDensityPosStartPos gPos (T θ') (cPos θ') (D θ') (U θ') (Ψ θ') (Ξ θ')
            (K θ') z x s)
          (transientDensityPosStartNeg gPos (T θ') (cNeg θ') (D θ') (U θ') (Ψ θ') (Ξ θ')
            (K θ') z x s)) θ *
        ((1 : Matrix ι ι ℂ) ⊗ₖ
          ((sfmBlockPosNegZero (T θ)).map Complex.ofRealHom * transientZeroResolvent (T θ) s)) +
      Matrix.fromCols
          (transientDensityPosStartPos gPos (T θ) (cPos θ) (D θ) (U θ) (Ψ θ) (Ξ θ) (K θ) z x s)
          (transientDensityPosStartNeg gPos (T θ) (cNeg θ) (D θ) (U θ) (Ψ θ) (Ξ θ) (K θ) z x s) *
        (paramDeriv (fun θ' ↦ (sfmBlockPosNegZero (T θ')).map Complex.ofRealHom) θ *
            ((1 : Matrix ι ι ℂ) ⊗ₖ transientZeroResolvent (T θ) s) +
          (sfmBlockPosNegZero (T θ)).map Complex.ofRealHom *
            paramDeriv (fun θ' ↦ transientZeroResolvent (T θ') s) θ) := by
  let Fpm := fun θ' ↦ Matrix.fromCols
    (transientDensityPosStartPos gPos (T θ') (cPos θ') (D θ') (U θ') (Ψ θ') (Ξ θ')
      (K θ') z x s)
    (transientDensityPosStartNeg gPos (T θ') (cNeg θ') (D θ') (U θ') (Ψ θ') (Ξ θ')
      (K θ') z x s)
  let Tpn0 := fun θ' ↦ (sfmBlockPosNegZero (T θ')).map Complex.ofRealHom
  let Res0 := fun θ' ↦ transientZeroResolvent (T θ') s
  have hPos := isParamDiffAt_transientDensityPosStartPos gPos hT hcPos hpos hD hU hΨ hΞ hK z x
    hs hr hux hinvNeg hinvPos
  have hNeg := isParamDiffAt_transientDensityPosStartNeg gPos hT hcNeg hneg hD hU hΨ hΞ hK z x
    hs hr hux hinvNeg hinvPos
  have hFpm : IsParamDiffAt Fpm θ := fun k i j ↦ by
    rcases j with j | j
    · exact hPos k i j
    · exact hNeg k i j
  have hTpn0 := (isParamDiffAt_sfmBlockPosNegZero hT).map_ofReal
  have hRes0 := isParamDiffAt_transientZeroResolvent hT hs0
  have heq : (fun θ' ↦
      transientDensityPosStartZero gPos (T θ') (cPos θ') (cNeg θ') (D θ') (U θ') (Ψ θ') (Ξ θ')
        (K θ') z x s) =
      fun θ' ↦ Fpm θ' * (Tpn0 θ' * Res0 θ') := by
    funext θ'; simp only [transientDensityPosStartZero_def, Fpm, Tpn0, Res0, Matrix.mul_assoc]
  rw [heq, matrixProductDeriv hFpm (hTpn0.mul hRes0), matrixProductDeriv hTpn0 hRes0]

end PosStartSensitivity

end Papers.arxiv_2605_21209
