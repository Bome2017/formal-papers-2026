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

public import Papers.arxiv_2605_21209.Transient

/-!
# Transient Density Sensitivities (Theorem 4, Part 2)

Parametric sensitivity formulas for the transient level density Laplace transforms
`\tilde{f}_+(x, s; θ)`, `\tilde{f}_-(x, s; θ)`, `\tilde{f}_0(x, s; θ)`, and
`\tilde{f}(x, s; θ) = [\tilde{f}_+ | \tilde{f}_- | \tilde{f}_0]` given start at
`X(0) = z > 0` in `S_-` (`Theorem 4`, `L2751-3260`).

## Main declarations

* `paramDeriv_boundaryProb_thetaPos_expK_psi_cNegInv`, `paramDeriv_subLevel_posTerm`,
  `paramDeriv_superLevel_posTerm`, `paramDeriv_subLevel_negTerm_gen`,
  `paramDeriv_superLevel_negTerm`: sub-formula sensitivities (`L2898-3260`).
* `isParamDiffAt_transientDensityPos`, `isParamDiffAt_transientDensityNeg`,
  `isParamDiffAt_transientDensityZero`, `paramDeriv_transientDensityPos`,
  `paramDeriv_transientDensityNeg`, `paramDeriv_transientDensityZero`,
  `paramDeriv_transientDensity`: `Theorem 4` density sensitivities (`L2751-2895`).

## Source correspondence

`sens_sfms_2024_v32.tex` (`arXiv:2605.21209`):
* Section 4 (`L2751-3260`): `Theorem 4` density sensitivity formulas.
* Section 5 (`L4285-4313`): Example 1 confirmation of `H_{-+}^{(x,x)}` in `\tilde{f}_-`.

## Formalization Notes

1. `Theorem 4` (`L2995`, `L3017`, `L3042`, `L3074`, `L3097`, `L3125`, `L3155`, `L3176`, `L3218`,
   `L3241`): writes direct sum `I ⊕ ...` instead of Kronecker product `I ⊗ ...`.
2. `Theorem 4` (`L2927`): repeats `T_{⊖+}` inside `(I ⊗ T_{⊖+} e^{Kx} Ψ |C_-|⁻¹)` although
   `\tilde{p} T_{⊖+}` was already differentiated on the left (`L2912-2924`).
3. `Theorem 4` (`L3080-3133`): copy-pastes `Ψ |C_-|⁻¹` instead of `(C_+)⁻¹` in the `1{x > z}`
   sub-formula of `∂_θ \tilde{f}_+` (contrast `L2793` and `L3063`).
4. `Theorem 4` (`L2822`, `L3143`): writes `H_{-+}^{(z,z)}` instead of `H_{-+}^{(x,x)}` in
   `1{x ≤ z}` of `\tilde{f}_-` (contrast `L4298`). `paramDeriv_subLevel_negTerm_gen` covers any
   differentiable return block `Hret`, and `paramDeriv_transientDensityNeg` instantiates
   `H_{-+}^{(x,x)}`.
5. `Theorem 4` (`L2890`): omits `T_{±0}` before `∂_θ (-T_{00} + sI)⁻¹` in `∂_θ \tilde{f}_0`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory NormedSpace ProbabilityTheory Topology
open scoped BigOperators Kronecker Matrix Topology

namespace Papers.arxiv_2605_21209

/-! ### 1. Sub-Formula Sensitivities (`L2898-3260`) -/

section DensitySubFormulas

variable {ι Spos Sneg Szero : Type*} [DecidableEq ι]
  [Fintype Spos] [DecidableEq Spos] [Fintype Sneg] [DecidableEq Sneg]
  [Fintype Szero] [DecidableEq Szero]
  {T : (ι → ℝ) → Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ}
  {cPos : (ι → ℝ) → Spos → ℝ} {cNeg : (ι → ℝ) → Sneg → ℝ}
  {D : (ι → ℝ) → Matrix Sneg Sneg ℂ} {U : (ι → ℝ) → Matrix Spos Spos ℂ}
  {Ψ : (ι → ℝ) → Matrix Spos Sneg ℂ} {Ξ : (ι → ℝ) → Matrix Sneg Spos ℂ}
  {K : (ι → ℝ) → Matrix Spos Spos ℂ} {θ : ι → ℝ}

/-- Boundary-exit term sensitivity for `\tilde{f}_-` (`L2898-2971`, with duplicate `T_{⊖+}` at
`L2927` removed). -/
theorem paramDeriv_boundaryProb_thetaPos_expK_psi_cNegInv [Fintype ι]
    (gNeg : Matrix Unit Sneg ℂ) (hT : IsParamDiffAt T θ)
    (hcNeg : IsParamDiffAt (fun θ' ↦ fluidAbsCNeg (cNeg θ')) θ) (hneg : ∀ j, cNeg θ j ≠ 0)
    (hD : IsParamDiffAt D θ) (hΨ : IsParamDiffAt Ψ θ) (hK : IsParamDiffAt K θ)
    (z x : ℝ) {s : ℂ}
    (hs : IsUnit (s • (1 : Matrix (Sneg ⊕ Szero) (Sneg ⊕ Szero) ℂ) -
      (sfmBlockThetaTheta (T θ)).map Complex.ofRealHom))
    (hr : IsUnit (transientBoundaryReturnMat (T θ) (Ψ θ) s)) :
    paramDeriv (fun θ' ↦
        transientBoundaryProb gNeg (T θ') (D θ') (Ψ θ') z s *
          (sfmBlockThetaPos (T θ')).map Complex.ofRealHom *
          NormedSpace.exp (x • K θ') * Ψ θ' *
          ((fluidAbsCNeg (cNeg θ')).map Complex.ofRealHom)⁻¹) θ =
      (paramDeriv (fun θ' ↦ transientBoundaryProb gNeg (T θ') (D θ') (Ψ θ') z s) θ *
            ((1 : Matrix ι ι ℂ) ⊗ₖ (sfmBlockThetaPos (T θ)).map Complex.ofRealHom) +
          transientBoundaryProb gNeg (T θ) (D θ) (Ψ θ) z s *
            paramDeriv (fun θ' ↦ (sfmBlockThetaPos (T θ')).map Complex.ofRealHom) θ) *
          ((1 : Matrix ι ι ℂ) ⊗ₖ
            (NormedSpace.exp (x • K θ) * Ψ θ *
              ((fluidAbsCNeg (cNeg θ)).map Complex.ofRealHom)⁻¹)) +
        transientBoundaryProb gNeg (T θ) (D θ) (Ψ θ) z s *
          (sfmBlockThetaPos (T θ)).map Complex.ofRealHom *
          (paramDeriv (fun θ' ↦ NormedSpace.exp (x • K θ')) θ *
              ((1 : Matrix ι ι ℂ) ⊗ₖ
                (Ψ θ * ((fluidAbsCNeg (cNeg θ)).map Complex.ofRealHom)⁻¹)) +
            NormedSpace.exp (x • K θ) *
              (paramDeriv Ψ θ *
                  ((1 : Matrix ι ι ℂ) ⊗ₖ ((fluidAbsCNeg (cNeg θ)).map Complex.ofRealHom)⁻¹) +
                Ψ θ * paramDeriv (fun θ' ↦
                  ((fluidAbsCNeg (cNeg θ')).map Complex.ofRealHom)⁻¹) θ)) := by
  let P := fun θ' ↦ transientBoundaryProb gNeg (T θ') (D θ') (Ψ θ') z s
  let Ttp := fun θ' ↦ (sfmBlockThetaPos (T θ')).map Complex.ofRealHom
  let E := fun θ' ↦ NormedSpace.exp (x • K θ')
  let Cinv := fun θ' ↦ ((fluidAbsCNeg (cNeg θ')).map Complex.ofRealHom)⁻¹
  have hP := isParamDiffAt_transientBoundaryProb gNeg hT hD hΨ z hs hr
  have hTtp := (isParamDiffAt_sfmBlockThetaPos hT).map_ofReal
  have hE := hK.exp_smul x
  have hC := hcNeg.map_ofReal.inv (isUnit_map_ofReal_fluidAbsCNeg hneg)
  have heq : (fun θ' ↦ P θ' * Ttp θ' * E θ' * Ψ θ' * Cinv θ') = fun θ' ↦
      (P θ' * Ttp θ') * (E θ' * (Ψ θ' * Cinv θ')) := by
    funext θ'; simp only [Matrix.mul_assoc]
  rw [heq, matrixProductDeriv (hP.mul hTtp) (hE.mul (hΨ.mul hC)),
    matrixProductDeriv hP hTtp, matrixProductDeriv hE (hΨ.mul hC), matrixProductDeriv hΨ hC,
    Matrix.mul_assoc, Matrix.mul_assoc]

omit [Fintype Szero] [DecidableEq Szero] in
/-- Sub-level (`x ≤ z`) sensitivity in `\tilde{f}_+` (`L2975-3051`, with `I ⊗ ...`). -/
theorem paramDeriv_subLevel_posTerm [Fintype ι]
    (hcPos : IsParamDiffAt (fun θ' ↦ fluidCPos (cPos θ')) θ) (hpos : ∀ i, cPos θ i ≠ 0)
    (hD : IsParamDiffAt D θ) (hU : IsParamDiffAt U θ)
    (hΨ : IsParamDiffAt Ψ θ) (hΞ : IsParamDiffAt Ξ θ) (z x : ℝ)
    (hux : IsUnit (sfmFirstPassageDen (D θ) (U θ) (Ψ θ) (Ξ θ) x))
    (hinv : IsUnit
      ((1 : Matrix Sneg Sneg ℂ) - sfmFirstPassageHmp (D θ) (U θ) (Ψ θ) (Ξ θ) x x * Ψ θ)) :
    paramDeriv (fun θ' ↦
        NormedSpace.exp ((z - x) • D θ') *
          ((1 : Matrix Sneg Sneg ℂ) -
            sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') x x * Ψ θ')⁻¹ *
          sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') x x *
          ((fluidCPos (cPos θ')).map Complex.ofRealHom)⁻¹) θ =
      paramDeriv (fun θ' ↦ NormedSpace.exp ((z - x) • D θ')) θ *
          ((1 : Matrix ι ι ℂ) ⊗ₖ
            (((1 : Matrix Sneg Sneg ℂ) -
                sfmFirstPassageHmp (D θ) (U θ) (Ψ θ) (Ξ θ) x x * Ψ θ)⁻¹ *
              sfmFirstPassageHmp (D θ) (U θ) (Ψ θ) (Ξ θ) x x *
              ((fluidCPos (cPos θ)).map Complex.ofRealHom)⁻¹)) +
        NormedSpace.exp ((z - x) • D θ) *
          paramDeriv (fun θ' ↦
            ((1 : Matrix Sneg Sneg ℂ) -
              sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') x x * Ψ θ')⁻¹) θ *
          ((1 : Matrix ι ι ℂ) ⊗ₖ
            (sfmFirstPassageHmp (D θ) (U θ) (Ψ θ) (Ξ θ) x x *
              ((fluidCPos (cPos θ)).map Complex.ofRealHom)⁻¹)) +
        NormedSpace.exp ((z - x) • D θ) *
          ((1 : Matrix Sneg Sneg ℂ) -
            sfmFirstPassageHmp (D θ) (U θ) (Ψ θ) (Ξ θ) x x * Ψ θ)⁻¹ *
          (paramDeriv (fun θ' ↦ sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') x x) θ *
              ((1 : Matrix ι ι ℂ) ⊗ₖ ((fluidCPos (cPos θ)).map Complex.ofRealHom)⁻¹) +
            sfmFirstPassageHmp (D θ) (U θ) (Ψ θ) (Ξ θ) x x *
              paramDeriv (fun θ' ↦ ((fluidCPos (cPos θ')).map Complex.ofRealHom)⁻¹) θ) := by
  let E := fun θ' ↦ NormedSpace.exp ((z - x) • D θ')
  let L := fun θ' ↦
    ((1 : Matrix Sneg Sneg ℂ) - sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') x x * Ψ θ')⁻¹
  let H := fun θ' ↦ sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') x x
  let C := fun θ' ↦ ((fluidCPos (cPos θ')).map Complex.ofRealHom)⁻¹
  have hH := isParamDiffAt_sfmFirstPassageHmp hD hU hΨ hΞ hux (x := x) (y := x)
  have hL := ((isParamDiffAt_const 1 θ).sub (hH.mul hΨ)).inv hinv
  have hC := hcPos.map_ofReal.inv (isUnit_map_ofReal_fluidCPos hpos)
  have heq : (fun θ' ↦ E θ' * L θ' * H θ' * C θ') = fun θ' ↦ E θ' * L θ' * (H θ' * C θ') := by
    funext θ'; simp only [Matrix.mul_assoc]
  rw [heq, matrixTripleProductDeriv (hD.exp_smul (z - x)) hL (hH.mul hC), matrixProductDeriv hH hC]
  simp only [Matrix.mul_assoc]

omit [Fintype Szero] [DecidableEq Szero] in
/-- Super-level (`x > z`) sensitivity in `\tilde{f}_+` (`L3055-3134`, with `I ⊗ ...` and
repaired `(C_+)⁻¹` factor matching `L3063`). -/
theorem paramDeriv_superLevel_posTerm [Fintype ι]
    (hcPos : IsParamDiffAt (fun θ' ↦ fluidCPos (cPos θ')) θ) (hpos : ∀ i, cPos θ i ≠ 0)
    (hD : IsParamDiffAt D θ) (hU : IsParamDiffAt U θ)
    (hΨ : IsParamDiffAt Ψ θ) (hΞ : IsParamDiffAt Ξ θ) (z x : ℝ)
    (huz : IsUnit (sfmFirstPassageDen (D θ) (U θ) (Ψ θ) (Ξ θ) z))
    (hux : IsUnit (sfmFirstPassageDen (D θ) (U θ) (Ψ θ) (Ξ θ) x))
    (hinv : IsUnit
      ((1 : Matrix Spos Spos ℂ) - Ψ θ * sfmFirstPassageHmp (D θ) (U θ) (Ψ θ) (Ξ θ) x x)) :
    paramDeriv (fun θ' ↦
        sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') z z *
          sfmFirstPassageHpp (D θ') (U θ') (Ψ θ') (Ξ θ') z x *
          ((1 : Matrix Spos Spos ℂ) -
            Ψ θ' * sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') x x)⁻¹ *
          ((fluidCPos (cPos θ')).map Complex.ofRealHom)⁻¹) θ =
      paramDeriv (fun θ' ↦
            sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') z z *
              sfmFirstPassageHpp (D θ') (U θ') (Ψ θ') (Ξ θ') z x) θ *
          ((1 : Matrix ι ι ℂ) ⊗ₖ
            (((1 : Matrix Spos Spos ℂ) -
                Ψ θ * sfmFirstPassageHmp (D θ) (U θ) (Ψ θ) (Ξ θ) x x)⁻¹ *
              ((fluidCPos (cPos θ)).map Complex.ofRealHom)⁻¹)) +
        sfmFirstPassageHmp (D θ) (U θ) (Ψ θ) (Ξ θ) z z *
          sfmFirstPassageHpp (D θ) (U θ) (Ψ θ) (Ξ θ) z x *
          paramDeriv (fun θ' ↦
            ((1 : Matrix Spos Spos ℂ) -
              Ψ θ' * sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') x x)⁻¹) θ *
          ((1 : Matrix ι ι ℂ) ⊗ₖ ((fluidCPos (cPos θ)).map Complex.ofRealHom)⁻¹) +
        sfmFirstPassageHmp (D θ) (U θ) (Ψ θ) (Ξ θ) z z *
          sfmFirstPassageHpp (D θ) (U θ) (Ψ θ) (Ξ θ) z x *
          ((1 : Matrix Spos Spos ℂ) -
            Ψ θ * sfmFirstPassageHmp (D θ) (U θ) (Ψ θ) (Ξ θ) x x)⁻¹ *
          paramDeriv (fun θ' ↦ ((fluidCPos (cPos θ')).map Complex.ofRealHom)⁻¹) θ := by
  let HH := fun θ' ↦
    sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') z z *
      sfmFirstPassageHpp (D θ') (U θ') (Ψ θ') (Ξ θ') z x
  let L := fun θ' ↦
    ((1 : Matrix Spos Spos ℂ) - Ψ θ' * sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') x x)⁻¹
  let C := fun θ' ↦ ((fluidCPos (cPos θ')).map Complex.ofRealHom)⁻¹
  have hHH := (isParamDiffAt_sfmFirstPassageHmp hD hU hΨ hΞ huz (x := z) (y := z)).mul
    (isParamDiffAt_sfmFirstPassageHpp hD hU hΨ hΞ hux (x := z) (y := x))
  have hH := isParamDiffAt_sfmFirstPassageHmp hD hU hΨ hΞ hux (x := x) (y := x)
  have hL := ((isParamDiffAt_const 1 θ).sub (hΨ.mul hH)).inv hinv
  have hC := hcPos.map_ofReal.inv (isUnit_map_ofReal_fluidCPos hpos)
  exact matrixTripleProductDeriv hHH hL hC

omit [DecidableEq Spos] [Fintype Szero] [DecidableEq Szero] in
/-- General sub-level (`x ≤ z`) sensitivity in `\tilde{f}_-` parameterized by any differentiable
return block `Hret : (ι → ℝ) → Matrix Sneg Spos ℂ` (`L3138-3193`, covering both
`H_{-+}^{(x,x)}` at `L4298` and `H_{-+}^{(z,z)}` at `L3143`). -/
theorem paramDeriv_subLevel_negTerm_gen [Fintype ι]
    (hcNeg : IsParamDiffAt (fun θ' ↦ fluidAbsCNeg (cNeg θ')) θ) (hneg : ∀ j, cNeg θ j ≠ 0)
    (hD : IsParamDiffAt D θ) (hΨ : IsParamDiffAt Ψ θ)
    {Hret : (ι → ℝ) → Matrix Sneg Spos ℂ} (hHret : IsParamDiffAt Hret θ) (z x : ℝ)
    (hinv : IsUnit ((1 : Matrix Sneg Sneg ℂ) - Hret θ * Ψ θ)) :
    paramDeriv (fun θ' ↦
        NormedSpace.exp ((z - x) • D θ') *
          ((1 : Matrix Sneg Sneg ℂ) - Hret θ' * Ψ θ')⁻¹ *
          ((fluidAbsCNeg (cNeg θ')).map Complex.ofRealHom)⁻¹) θ =
      paramDeriv (fun θ' ↦ NormedSpace.exp ((z - x) • D θ')) θ *
          ((1 : Matrix ι ι ℂ) ⊗ₖ
            (((1 : Matrix Sneg Sneg ℂ) - Hret θ * Ψ θ)⁻¹ *
              ((fluidAbsCNeg (cNeg θ)).map Complex.ofRealHom)⁻¹)) +
        NormedSpace.exp ((z - x) • D θ) *
          paramDeriv (fun θ' ↦ ((1 : Matrix Sneg Sneg ℂ) - Hret θ' * Ψ θ')⁻¹) θ *
          ((1 : Matrix ι ι ℂ) ⊗ₖ ((fluidAbsCNeg (cNeg θ)).map Complex.ofRealHom)⁻¹) +
        NormedSpace.exp ((z - x) • D θ) *
          ((1 : Matrix Sneg Sneg ℂ) - Hret θ * Ψ θ)⁻¹ *
          paramDeriv (fun θ' ↦ ((fluidAbsCNeg (cNeg θ')).map Complex.ofRealHom)⁻¹) θ :=
  matrixTripleProductDeriv (hD.exp_smul (z - x))
    (((isParamDiffAt_const 1 θ).sub (hHret.mul hΨ)).inv hinv)
    (hcNeg.map_ofReal.inv (isUnit_map_ofReal_fluidAbsCNeg hneg))

omit [Fintype Szero] [DecidableEq Szero] in
/-- Super-level (`x > z`) sensitivity in `\tilde{f}_-` (`L3196-3260`, with `I ⊗ ...`). -/
theorem paramDeriv_superLevel_negTerm [Fintype ι]
    (hcNeg : IsParamDiffAt (fun θ' ↦ fluidAbsCNeg (cNeg θ')) θ) (hneg : ∀ j, cNeg θ j ≠ 0)
    (hD : IsParamDiffAt D θ) (hU : IsParamDiffAt U θ)
    (hΨ : IsParamDiffAt Ψ θ) (hΞ : IsParamDiffAt Ξ θ) (z x : ℝ)
    (huz : IsUnit (sfmFirstPassageDen (D θ) (U θ) (Ψ θ) (Ξ θ) z))
    (hux : IsUnit (sfmFirstPassageDen (D θ) (U θ) (Ψ θ) (Ξ θ) x))
    (hinv : IsUnit
      ((1 : Matrix Spos Spos ℂ) - Ψ θ * sfmFirstPassageHmp (D θ) (U θ) (Ψ θ) (Ξ θ) x x)) :
    paramDeriv (fun θ' ↦
        sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') z z *
          sfmFirstPassageHpp (D θ') (U θ') (Ψ θ') (Ξ θ') z x *
          ((1 : Matrix Spos Spos ℂ) -
            Ψ θ' * sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') x x)⁻¹ *
          Ψ θ' * ((fluidAbsCNeg (cNeg θ')).map Complex.ofRealHom)⁻¹) θ =
      paramDeriv (fun θ' ↦
            sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') z z *
              sfmFirstPassageHpp (D θ') (U θ') (Ψ θ') (Ξ θ') z x) θ *
          ((1 : Matrix ι ι ℂ) ⊗ₖ
            (((1 : Matrix Spos Spos ℂ) -
                Ψ θ * sfmFirstPassageHmp (D θ) (U θ) (Ψ θ) (Ξ θ) x x)⁻¹ *
              Ψ θ * ((fluidAbsCNeg (cNeg θ)).map Complex.ofRealHom)⁻¹)) +
        sfmFirstPassageHmp (D θ) (U θ) (Ψ θ) (Ξ θ) z z *
          sfmFirstPassageHpp (D θ) (U θ) (Ψ θ) (Ξ θ) z x *
          paramDeriv (fun θ' ↦
            ((1 : Matrix Spos Spos ℂ) -
              Ψ θ' * sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') x x)⁻¹) θ *
          ((1 : Matrix ι ι ℂ) ⊗ₖ
            (Ψ θ * ((fluidAbsCNeg (cNeg θ)).map Complex.ofRealHom)⁻¹)) +
        sfmFirstPassageHmp (D θ) (U θ) (Ψ θ) (Ξ θ) z z *
          sfmFirstPassageHpp (D θ) (U θ) (Ψ θ) (Ξ θ) z x *
          ((1 : Matrix Spos Spos ℂ) -
            Ψ θ * sfmFirstPassageHmp (D θ) (U θ) (Ψ θ) (Ξ θ) x x)⁻¹ *
          paramDeriv (fun θ' ↦
            Ψ θ' * ((fluidAbsCNeg (cNeg θ')).map Complex.ofRealHom)⁻¹) θ := by
  let HH := fun θ' ↦
    sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') z z *
      sfmFirstPassageHpp (D θ') (U θ') (Ψ θ') (Ξ θ') z x
  let L := fun θ' ↦
    ((1 : Matrix Spos Spos ℂ) - Ψ θ' * sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') x x)⁻¹
  let PC := fun θ' ↦ Ψ θ' * ((fluidAbsCNeg (cNeg θ')).map Complex.ofRealHom)⁻¹
  have hHH := (isParamDiffAt_sfmFirstPassageHmp hD hU hΨ hΞ huz (x := z) (y := z)).mul
    (isParamDiffAt_sfmFirstPassageHpp hD hU hΨ hΞ hux (x := z) (y := x))
  have hH := isParamDiffAt_sfmFirstPassageHmp hD hU hΨ hΞ hux (x := x) (y := x)
  have hL := ((isParamDiffAt_const 1 θ).sub (hΨ.mul hH)).inv hinv
  have hPC := hΨ.mul (hcNeg.map_ofReal.inv (isUnit_map_ofReal_fluidAbsCNeg hneg))
  have heq : (fun θ' ↦ HH θ' * L θ' * Ψ θ' * ((fluidAbsCNeg (cNeg θ')).map Complex.ofRealHom)⁻¹) =
      fun θ' ↦ HH θ' * L θ' * PC θ' := by
    funext θ'; simp only [PC, Matrix.mul_assoc]
  rw [heq, matrixTripleProductDeriv hHH hL hPC]
  simp only [Matrix.mul_assoc]

end DensitySubFormulas

/-! ### 2. Full Transient Density Sensitivities (`Theorem 4`, Part 2, `L2751-2895`) -/

section DensitySensitivities

variable {ι Spos Sneg Szero : Type*} [DecidableEq ι]
  [Fintype Spos] [DecidableEq Spos] [Fintype Sneg] [DecidableEq Sneg]
  [Fintype Szero] [DecidableEq Szero]
  {T : (ι → ℝ) → Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ}
  {cPos : (ι → ℝ) → Spos → ℝ} {cNeg : (ι → ℝ) → Sneg → ℝ}
  {D : (ι → ℝ) → Matrix Sneg Sneg ℂ} {U : (ι → ℝ) → Matrix Spos Spos ℂ}
  {Ψ : (ι → ℝ) → Matrix Spos Sneg ℂ} {Ξ : (ι → ℝ) → Matrix Sneg Spos ℂ}
  {K : (ι → ℝ) → Matrix Spos Spos ℂ} {θ : ι → ℝ}

/-- Parametric differentiability of `transientDensityPos` and `transientDensityNeg`. -/
theorem isParamDiffAt_transientDensityPos (gNeg : Matrix Unit Sneg ℂ)
    (hT : IsParamDiffAt T θ) (hcPos : IsParamDiffAt (fun θ' ↦ fluidCPos (cPos θ')) θ)
    (hpos : ∀ i, cPos θ i ≠ 0) (hD : IsParamDiffAt D θ) (hU : IsParamDiffAt U θ)
    (hΨ : IsParamDiffAt Ψ θ) (hΞ : IsParamDiffAt Ξ θ) (hK : IsParamDiffAt K θ)
    (z x : ℝ) {s : ℂ}
    (hs : IsUnit (s • (1 : Matrix (Sneg ⊕ Szero) (Sneg ⊕ Szero) ℂ) -
      (sfmBlockThetaTheta (T θ)).map Complex.ofRealHom))
    (hr : IsUnit (transientBoundaryReturnMat (T θ) (Ψ θ) s))
    (huz : IsUnit (sfmFirstPassageDen (D θ) (U θ) (Ψ θ) (Ξ θ) z))
    (hux : IsUnit (sfmFirstPassageDen (D θ) (U θ) (Ψ θ) (Ξ θ) x))
    (hinvNeg : IsUnit
      ((1 : Matrix Sneg Sneg ℂ) - sfmFirstPassageHmp (D θ) (U θ) (Ψ θ) (Ξ θ) x x * Ψ θ))
    (hinvPos : IsUnit
      ((1 : Matrix Spos Spos ℂ) - Ψ θ * sfmFirstPassageHmp (D θ) (U θ) (Ψ θ) (Ξ θ) x x)) :
    IsParamDiffAt (fun θ' ↦
      transientDensityPos gNeg (T θ') (cPos θ') (D θ') (U θ') (Ψ θ') (Ξ θ') (K θ') z x s) θ := by
  have heq : (fun θ' ↦
      transientDensityPos gNeg (T θ') (cPos θ') (D θ') (U θ') (Ψ θ') (Ξ θ') (K θ') z x s) =
      fun θ' ↦ transientBoundaryProb gNeg (T θ') (D θ') (Ψ θ') z s *
          (sfmBlockThetaPos (T θ')).map Complex.ofRealHom *
          NormedSpace.exp (x • K θ') * ((fluidCPos (cPos θ')).map Complex.ofRealHom)⁻¹ +
        if x ≤ z then
          gNeg * (NormedSpace.exp ((z - x) • D θ') *
            ((1 : Matrix Sneg Sneg ℂ) -
              sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') x x * Ψ θ')⁻¹ *
            sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') x x *
            ((fluidCPos (cPos θ')).map Complex.ofRealHom)⁻¹)
        else
          gNeg * (sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') z z *
            sfmFirstPassageHpp (D θ') (U θ') (Ψ θ') (Ξ θ') z x *
            ((1 : Matrix Spos Spos ℂ) -
              Ψ θ' * sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') x x)⁻¹ *
            ((fluidCPos (cPos θ')).map Complex.ofRealHom)⁻¹) := by
    funext θ'; simp only [transientDensityPos_def, Matrix.mul_assoc]
  have hP := isParamDiffAt_transientBoundaryProb gNeg hT hD hΨ z hs hr
  have hTtp := (isParamDiffAt_sfmBlockThetaPos hT).map_ofReal
  have hC := hcPos.map_ofReal.inv (isUnit_map_ofReal_fluidCPos hpos)
  have hHx := isParamDiffAt_sfmFirstPassageHmp hD hU hΨ hΞ hux (x := x) (y := x)
  have hHz := isParamDiffAt_sfmFirstPassageHmp hD hU hΨ hΞ huz (x := z) (y := z)
  have hHzx := isParamDiffAt_sfmFirstPassageHpp hD hU hΨ hΞ hux (x := z) (y := x)
  rw [heq]
  refine (((hP.mul hTtp).mul (hK.exp_smul x)).mul hC).add ?_
  by_cases hxz : x ≤ z <;> simp only [hxz, ↓reduceIte]
  · exact (isParamDiffAt_const gNeg θ).mul
      ((((hD.exp_smul (z - x)).mul (((isParamDiffAt_const 1 θ).sub (hHx.mul hΨ)).inv hinvNeg)).mul
        hHx).mul hC)
  · exact (isParamDiffAt_const gNeg θ).mul
      (((hHz.mul hHzx).mul (((isParamDiffAt_const 1 θ).sub (hΨ.mul hHx)).inv hinvPos)).mul hC)

theorem isParamDiffAt_transientDensityNeg (gNeg : Matrix Unit Sneg ℂ)
    (hT : IsParamDiffAt T θ) (hcNeg : IsParamDiffAt (fun θ' ↦ fluidAbsCNeg (cNeg θ')) θ)
    (hneg : ∀ j, cNeg θ j ≠ 0) (hD : IsParamDiffAt D θ) (hU : IsParamDiffAt U θ)
    (hΨ : IsParamDiffAt Ψ θ) (hΞ : IsParamDiffAt Ξ θ) (hK : IsParamDiffAt K θ)
    (z x : ℝ) {s : ℂ}
    (hs : IsUnit (s • (1 : Matrix (Sneg ⊕ Szero) (Sneg ⊕ Szero) ℂ) -
      (sfmBlockThetaTheta (T θ)).map Complex.ofRealHom))
    (hr : IsUnit (transientBoundaryReturnMat (T θ) (Ψ θ) s))
    (huz : IsUnit (sfmFirstPassageDen (D θ) (U θ) (Ψ θ) (Ξ θ) z))
    (hux : IsUnit (sfmFirstPassageDen (D θ) (U θ) (Ψ θ) (Ξ θ) x))
    (hinvNeg : IsUnit
      ((1 : Matrix Sneg Sneg ℂ) - sfmFirstPassageHmp (D θ) (U θ) (Ψ θ) (Ξ θ) x x * Ψ θ))
    (hinvPos : IsUnit
      ((1 : Matrix Spos Spos ℂ) - Ψ θ * sfmFirstPassageHmp (D θ) (U θ) (Ψ θ) (Ξ θ) x x)) :
    IsParamDiffAt (fun θ' ↦
      transientDensityNeg gNeg (T θ') (cNeg θ') (D θ') (U θ') (Ψ θ') (Ξ θ') (K θ') z x s) θ := by
  have heq : (fun θ' ↦
      transientDensityNeg gNeg (T θ') (cNeg θ') (D θ') (U θ') (Ψ θ') (Ξ θ') (K θ') z x s) =
      fun θ' ↦ transientBoundaryProb gNeg (T θ') (D θ') (Ψ θ') z s *
          (sfmBlockThetaPos (T θ')).map Complex.ofRealHom *
          NormedSpace.exp (x • K θ') * Ψ θ' *
          ((fluidAbsCNeg (cNeg θ')).map Complex.ofRealHom)⁻¹ +
        if x ≤ z then
          gNeg * (NormedSpace.exp ((z - x) • D θ') *
            ((1 : Matrix Sneg Sneg ℂ) -
              sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') x x * Ψ θ')⁻¹ *
            ((fluidAbsCNeg (cNeg θ')).map Complex.ofRealHom)⁻¹)
        else
          gNeg * (sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') z z *
            sfmFirstPassageHpp (D θ') (U θ') (Ψ θ') (Ξ θ') z x *
            ((1 : Matrix Spos Spos ℂ) -
              Ψ θ' * sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') x x)⁻¹ *
            Ψ θ' * ((fluidAbsCNeg (cNeg θ')).map Complex.ofRealHom)⁻¹) := by
    funext θ'; simp only [transientDensityNeg_def, Matrix.mul_assoc]
  have hP := isParamDiffAt_transientBoundaryProb gNeg hT hD hΨ z hs hr
  have hTtp := (isParamDiffAt_sfmBlockThetaPos hT).map_ofReal
  have hC := hcNeg.map_ofReal.inv (isUnit_map_ofReal_fluidAbsCNeg hneg)
  have hHx := isParamDiffAt_sfmFirstPassageHmp hD hU hΨ hΞ hux (x := x) (y := x)
  have hHz := isParamDiffAt_sfmFirstPassageHmp hD hU hΨ hΞ huz (x := z) (y := z)
  have hHzx := isParamDiffAt_sfmFirstPassageHpp hD hU hΨ hΞ hux (x := z) (y := x)
  rw [heq]
  refine ((((hP.mul hTtp).mul (hK.exp_smul x)).mul hΨ).mul hC).add ?_
  by_cases hxz : x ≤ z <;> simp only [hxz, ↓reduceIte]
  · exact (isParamDiffAt_const gNeg θ).mul
      (((hD.exp_smul (z - x)).mul
        (((isParamDiffAt_const 1 θ).sub (hHx.mul hΨ)).inv hinvNeg)).mul hC)
  · exact (isParamDiffAt_const gNeg θ).mul
      ((((hHz.mul hHzx).mul (((isParamDiffAt_const 1 θ).sub (hΨ.mul hHx)).inv hinvPos)).mul hΨ).mul
        hC)

/-- `Theorem 4` part 2 (`L2751-2795`): parametric sensitivity `∂_θ \tilde{f}_+(x, s; θ)`. -/
theorem paramDeriv_transientDensityPos [Finite ι] (gNeg : Matrix Unit Sneg ℂ)
    (hT : IsParamDiffAt T θ) (hcPos : IsParamDiffAt (fun θ' ↦ fluidCPos (cPos θ')) θ)
    (hpos : ∀ i, cPos θ i ≠ 0) (hD : IsParamDiffAt D θ) (hU : IsParamDiffAt U θ)
    (hΨ : IsParamDiffAt Ψ θ) (hΞ : IsParamDiffAt Ξ θ) (hK : IsParamDiffAt K θ)
    (z x : ℝ) {s : ℂ}
    (hs : IsUnit (s • (1 : Matrix (Sneg ⊕ Szero) (Sneg ⊕ Szero) ℂ) -
      (sfmBlockThetaTheta (T θ)).map Complex.ofRealHom))
    (hr : IsUnit (transientBoundaryReturnMat (T θ) (Ψ θ) s))
    (huz : IsUnit (sfmFirstPassageDen (D θ) (U θ) (Ψ θ) (Ξ θ) z))
    (hux : IsUnit (sfmFirstPassageDen (D θ) (U θ) (Ψ θ) (Ξ θ) x))
    (hinvNeg : IsUnit
      ((1 : Matrix Sneg Sneg ℂ) - sfmFirstPassageHmp (D θ) (U θ) (Ψ θ) (Ξ θ) x x * Ψ θ))
    (hinvPos : IsUnit
      ((1 : Matrix Spos Spos ℂ) - Ψ θ * sfmFirstPassageHmp (D θ) (U θ) (Ψ θ) (Ξ θ) x x)) :
    paramDeriv (fun θ' ↦
        transientDensityPos gNeg (T θ') (cPos θ') (D θ') (U θ') (Ψ θ') (Ξ θ') (K θ') z x s) θ =
      paramDeriv (fun θ' ↦
          transientBoundaryProb gNeg (T θ') (D θ') (Ψ θ') z s *
            (sfmBlockThetaPos (T θ')).map Complex.ofRealHom *
            NormedSpace.exp (x • K θ') * ((fluidCPos (cPos θ')).map Complex.ofRealHom)⁻¹) θ +
        if x ≤ z then
          gNeg * paramDeriv (fun θ' ↦
            NormedSpace.exp ((z - x) • D θ') *
              ((1 : Matrix Sneg Sneg ℂ) -
                sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') x x * Ψ θ')⁻¹ *
              sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') x x *
              ((fluidCPos (cPos θ')).map Complex.ofRealHom)⁻¹) θ
        else
          gNeg * paramDeriv (fun θ' ↦
            sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') z z *
              sfmFirstPassageHpp (D θ') (U θ') (Ψ θ') (Ξ θ') z x *
              ((1 : Matrix Spos Spos ℂ) -
                Ψ θ' * sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') x x)⁻¹ *
              ((fluidCPos (cPos θ')).map Complex.ofRealHom)⁻¹) θ := by
  have : Fintype ι := Fintype.ofFinite ι
  have heq : (fun θ' ↦
      transientDensityPos gNeg (T θ') (cPos θ') (D θ') (U θ') (Ψ θ') (Ξ θ') (K θ') z x s) =
      fun θ' ↦ transientBoundaryProb gNeg (T θ') (D θ') (Ψ θ') z s *
          (sfmBlockThetaPos (T θ')).map Complex.ofRealHom *
          NormedSpace.exp (x • K θ') * ((fluidCPos (cPos θ')).map Complex.ofRealHom)⁻¹ +
        if x ≤ z then
          gNeg * (NormedSpace.exp ((z - x) • D θ') *
            ((1 : Matrix Sneg Sneg ℂ) -
              sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') x x * Ψ θ')⁻¹ *
            sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') x x *
            ((fluidCPos (cPos θ')).map Complex.ofRealHom)⁻¹)
        else
          gNeg * (sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') z z *
            sfmFirstPassageHpp (D θ') (U θ') (Ψ θ') (Ξ θ') z x *
            ((1 : Matrix Spos Spos ℂ) -
              Ψ θ' * sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') x x)⁻¹ *
            ((fluidCPos (cPos θ')).map Complex.ofRealHom)⁻¹) := by
    funext θ'; simp only [transientDensityPos_def, Matrix.mul_assoc]
  have hP := isParamDiffAt_transientBoundaryProb gNeg hT hD hΨ z hs hr
  have hTtp := (isParamDiffAt_sfmBlockThetaPos hT).map_ofReal
  have hC := hcPos.map_ofReal.inv (isUnit_map_ofReal_fluidCPos hpos)
  have hHx := isParamDiffAt_sfmFirstPassageHmp hD hU hΨ hΞ hux (x := x) (y := x)
  have hHz := isParamDiffAt_sfmFirstPassageHmp hD hU hΨ hΞ huz (x := z) (y := z)
  have hHzx := isParamDiffAt_sfmFirstPassageHpp hD hU hΨ hΞ hux (x := z) (y := x)
  rw [heq, paramDeriv_add (((hP.mul hTtp).mul (hK.exp_smul x)).mul hC), paramDeriv_ite]
  · congr 1
    by_cases hxz : x ≤ z <;> simp only [hxz, ↓reduceIte]
    · rw [matrixProductDeriv (isParamDiffAt_const gNeg θ)
          ((((hD.exp_smul (z - x)).mul
            (((isParamDiffAt_const 1 θ).sub (hHx.mul hΨ)).inv hinvNeg)).mul hHx).mul hC),
        paramDeriv_const, Matrix.zero_mul, zero_add]
    · rw [matrixProductDeriv (isParamDiffAt_const gNeg θ)
          (((hHz.mul hHzx).mul (((isParamDiffAt_const 1 θ).sub (hΨ.mul hHx)).inv hinvPos)).mul hC),
        paramDeriv_const, Matrix.zero_mul, zero_add]
  · by_cases hxz : x ≤ z <;> simp only [hxz, ↓reduceIte]
    · exact (isParamDiffAt_const gNeg θ).mul
        ((((hD.exp_smul (z - x)).mul (((isParamDiffAt_const 1 θ).sub (hHx.mul hΨ)).inv hinvNeg)).mul
          hHx).mul hC)
    · exact (isParamDiffAt_const gNeg θ).mul
        (((hHz.mul hHzx).mul (((isParamDiffAt_const 1 θ).sub (hΨ.mul hHx)).inv hinvPos)).mul hC)

/-- `Theorem 4` part 3 (`L2799-2844`, `L4298`): parametric sensitivity
`∂_θ \tilde{f}_-(x, s; θ)`. -/
theorem paramDeriv_transientDensityNeg [Finite ι] (gNeg : Matrix Unit Sneg ℂ)
    (hT : IsParamDiffAt T θ) (hcNeg : IsParamDiffAt (fun θ' ↦ fluidAbsCNeg (cNeg θ')) θ)
    (hneg : ∀ j, cNeg θ j ≠ 0) (hD : IsParamDiffAt D θ) (hU : IsParamDiffAt U θ)
    (hΨ : IsParamDiffAt Ψ θ) (hΞ : IsParamDiffAt Ξ θ) (hK : IsParamDiffAt K θ)
    (z x : ℝ) {s : ℂ}
    (hs : IsUnit (s • (1 : Matrix (Sneg ⊕ Szero) (Sneg ⊕ Szero) ℂ) -
      (sfmBlockThetaTheta (T θ)).map Complex.ofRealHom))
    (hr : IsUnit (transientBoundaryReturnMat (T θ) (Ψ θ) s))
    (huz : IsUnit (sfmFirstPassageDen (D θ) (U θ) (Ψ θ) (Ξ θ) z))
    (hux : IsUnit (sfmFirstPassageDen (D θ) (U θ) (Ψ θ) (Ξ θ) x))
    (hinvNeg : IsUnit
      ((1 : Matrix Sneg Sneg ℂ) - sfmFirstPassageHmp (D θ) (U θ) (Ψ θ) (Ξ θ) x x * Ψ θ))
    (hinvPos : IsUnit
      ((1 : Matrix Spos Spos ℂ) - Ψ θ * sfmFirstPassageHmp (D θ) (U θ) (Ψ θ) (Ξ θ) x x)) :
    paramDeriv (fun θ' ↦
        transientDensityNeg gNeg (T θ') (cNeg θ') (D θ') (U θ') (Ψ θ') (Ξ θ') (K θ') z x s) θ =
      paramDeriv (fun θ' ↦
          transientBoundaryProb gNeg (T θ') (D θ') (Ψ θ') z s *
            (sfmBlockThetaPos (T θ')).map Complex.ofRealHom *
            NormedSpace.exp (x • K θ') * Ψ θ' *
            ((fluidAbsCNeg (cNeg θ')).map Complex.ofRealHom)⁻¹) θ +
        if x ≤ z then
          gNeg * paramDeriv (fun θ' ↦
            NormedSpace.exp ((z - x) • D θ') *
              ((1 : Matrix Sneg Sneg ℂ) -
                sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') x x * Ψ θ')⁻¹ *
              ((fluidAbsCNeg (cNeg θ')).map Complex.ofRealHom)⁻¹) θ
        else
          gNeg * paramDeriv (fun θ' ↦
            sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') z z *
              sfmFirstPassageHpp (D θ') (U θ') (Ψ θ') (Ξ θ') z x *
              ((1 : Matrix Spos Spos ℂ) -
                Ψ θ' * sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') x x)⁻¹ *
              Ψ θ' * ((fluidAbsCNeg (cNeg θ')).map Complex.ofRealHom)⁻¹) θ := by
  have : Fintype ι := Fintype.ofFinite ι
  have heq : (fun θ' ↦
      transientDensityNeg gNeg (T θ') (cNeg θ') (D θ') (U θ') (Ψ θ') (Ξ θ') (K θ') z x s) =
      fun θ' ↦ transientBoundaryProb gNeg (T θ') (D θ') (Ψ θ') z s *
          (sfmBlockThetaPos (T θ')).map Complex.ofRealHom *
          NormedSpace.exp (x • K θ') * Ψ θ' *
          ((fluidAbsCNeg (cNeg θ')).map Complex.ofRealHom)⁻¹ +
        if x ≤ z then
          gNeg * (NormedSpace.exp ((z - x) • D θ') *
            ((1 : Matrix Sneg Sneg ℂ) -
              sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') x x * Ψ θ')⁻¹ *
            ((fluidAbsCNeg (cNeg θ')).map Complex.ofRealHom)⁻¹)
        else
          gNeg * (sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') z z *
            sfmFirstPassageHpp (D θ') (U θ') (Ψ θ') (Ξ θ') z x *
            ((1 : Matrix Spos Spos ℂ) -
              Ψ θ' * sfmFirstPassageHmp (D θ') (U θ') (Ψ θ') (Ξ θ') x x)⁻¹ *
            Ψ θ' * ((fluidAbsCNeg (cNeg θ')).map Complex.ofRealHom)⁻¹) := by
    funext θ'; simp only [transientDensityNeg_def, Matrix.mul_assoc]
  have hP := isParamDiffAt_transientBoundaryProb gNeg hT hD hΨ z hs hr
  have hTtp := (isParamDiffAt_sfmBlockThetaPos hT).map_ofReal
  have hC := hcNeg.map_ofReal.inv (isUnit_map_ofReal_fluidAbsCNeg hneg)
  have hHx := isParamDiffAt_sfmFirstPassageHmp hD hU hΨ hΞ hux (x := x) (y := x)
  have hHz := isParamDiffAt_sfmFirstPassageHmp hD hU hΨ hΞ huz (x := z) (y := z)
  have hHzx := isParamDiffAt_sfmFirstPassageHpp hD hU hΨ hΞ hux (x := z) (y := x)
  rw [heq, paramDeriv_add ((((hP.mul hTtp).mul (hK.exp_smul x)).mul hΨ).mul hC), paramDeriv_ite]
  · congr 1
    by_cases hxz : x ≤ z <;> simp only [hxz, ↓reduceIte]
    · rw [matrixProductDeriv (isParamDiffAt_const gNeg θ)
          (((hD.exp_smul (z - x)).mul
            (((isParamDiffAt_const 1 θ).sub (hHx.mul hΨ)).inv hinvNeg)).mul hC),
        paramDeriv_const, Matrix.zero_mul, zero_add]
    · rw [matrixProductDeriv (isParamDiffAt_const gNeg θ)
          ((((hHz.mul hHzx).mul (((isParamDiffAt_const 1 θ).sub (hΨ.mul hHx)).inv hinvPos)).mul
            hΨ).mul hC),
        paramDeriv_const, Matrix.zero_mul, zero_add]
  · by_cases hxz : x ≤ z <;> simp only [hxz, ↓reduceIte]
    · exact (isParamDiffAt_const gNeg θ).mul
        (((hD.exp_smul (z - x)).mul (((isParamDiffAt_const 1 θ).sub (hHx.mul hΨ)).inv hinvNeg)).mul
          hC)
    · exact (isParamDiffAt_const gNeg θ).mul
        ((((hHz.mul hHzx).mul (((isParamDiffAt_const 1 θ).sub (hΨ.mul hHx)).inv hinvPos)).mul
          hΨ).mul hC)

/-- `Theorem 4` part 4 (`L2848-2894`): parametric sensitivity `∂_θ \tilde{f}_0(x, s; θ)` with
the repaired `T_{±0}` factor before `∂_θ (-T_{00} + sI)⁻¹`. -/
theorem paramDeriv_transientDensityZero [Fintype ι] (gNeg : Matrix Unit Sneg ℂ)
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
    (huz : IsUnit (sfmFirstPassageDen (D θ) (U θ) (Ψ θ) (Ξ θ) z))
    (hux : IsUnit (sfmFirstPassageDen (D θ) (U θ) (Ψ θ) (Ξ θ) x))
    (hinvNeg : IsUnit
      ((1 : Matrix Sneg Sneg ℂ) - sfmFirstPassageHmp (D θ) (U θ) (Ψ θ) (Ξ θ) x x * Ψ θ))
    (hinvPos : IsUnit
      ((1 : Matrix Spos Spos ℂ) - Ψ θ * sfmFirstPassageHmp (D θ) (U θ) (Ψ θ) (Ξ θ) x x)) :
    paramDeriv (fun θ' ↦
        transientDensityZero gNeg (T θ') (cPos θ') (cNeg θ') (D θ') (U θ') (Ψ θ') (Ξ θ')
          (K θ') z x s) θ =
      paramDeriv (fun θ' ↦ Matrix.fromCols
          (transientDensityPos gNeg (T θ') (cPos θ') (D θ') (U θ') (Ψ θ') (Ξ θ') (K θ') z x s)
          (transientDensityNeg gNeg (T θ') (cNeg θ') (D θ') (U θ') (Ψ θ') (Ξ θ') (K θ') z x s)) θ *
        ((1 : Matrix ι ι ℂ) ⊗ₖ
          ((sfmBlockPosNegZero (T θ)).map Complex.ofRealHom * transientZeroResolvent (T θ) s)) +
      Matrix.fromCols
          (transientDensityPos gNeg (T θ) (cPos θ) (D θ) (U θ) (Ψ θ) (Ξ θ) (K θ) z x s)
          (transientDensityNeg gNeg (T θ) (cNeg θ) (D θ) (U θ) (Ψ θ) (Ξ θ) (K θ) z x s) *
        (paramDeriv (fun θ' ↦ (sfmBlockPosNegZero (T θ')).map Complex.ofRealHom) θ *
            ((1 : Matrix ι ι ℂ) ⊗ₖ transientZeroResolvent (T θ) s) +
          (sfmBlockPosNegZero (T θ)).map Complex.ofRealHom *
            paramDeriv (fun θ' ↦ transientZeroResolvent (T θ') s) θ) := by
  let Fpm := fun θ' ↦ Matrix.fromCols
    (transientDensityPos gNeg (T θ') (cPos θ') (D θ') (U θ') (Ψ θ') (Ξ θ') (K θ') z x s)
    (transientDensityNeg gNeg (T θ') (cNeg θ') (D θ') (U θ') (Ψ θ') (Ξ θ') (K θ') z x s)
  let Tpn0 := fun θ' ↦ (sfmBlockPosNegZero (T θ')).map Complex.ofRealHom
  let Res0 := fun θ' ↦ transientZeroResolvent (T θ') s
  have hPos := isParamDiffAt_transientDensityPos gNeg hT hcPos hpos hD hU hΨ hΞ hK z x hs hr
    huz hux hinvNeg hinvPos
  have hNeg := isParamDiffAt_transientDensityNeg gNeg hT hcNeg hneg hD hU hΨ hΞ hK z x hs hr
    huz hux hinvNeg hinvPos
  have hFpm : IsParamDiffAt Fpm θ := fun k i j ↦ by
    rcases j with j | j
    · exact hPos k i j
    · exact hNeg k i j
  have hTpn0 := (isParamDiffAt_sfmBlockPosNegZero hT).map_ofReal
  have hRes0 := isParamDiffAt_transientZeroResolvent hT hs0
  have heq : (fun θ' ↦
      transientDensityZero gNeg (T θ') (cPos θ') (cNeg θ') (D θ') (U θ') (Ψ θ') (Ξ θ')
        (K θ') z x s) =
      fun θ' ↦ Fpm θ' * (Tpn0 θ' * Res0 θ') := by
    funext θ'; simp only [transientDensityZero_def, Fpm, Tpn0, Res0, Matrix.mul_assoc]
  rw [heq, matrixProductDeriv hFpm (hTpn0.mul hRes0), matrixProductDeriv hTpn0 hRes0]

/-- `Theorem 4` part 5 (`L1875-1880`, `L3599-3601`): block-concatenated sensitivity
`∂_θ \tilde{f}(x, s; θ) = ∂_θ [[ \tilde{f}_+ | \tilde{f}_- ] | \tilde{f}_0 ]`. -/
theorem paramDeriv_transientDensity (gNeg : Matrix Unit Sneg ℂ) (z x : ℝ) {s : ℂ} :
    paramDeriv (fun θ' ↦
        transientDensity gNeg (T θ') (cPos θ') (cNeg θ') (D θ') (U θ') (Ψ θ') (Ξ θ')
          (K θ') z x s) θ =
      paramDeriv (fun θ' ↦ Matrix.fromCols
        (Matrix.fromCols
          (transientDensityPos gNeg (T θ') (cPos θ') (D θ') (U θ') (Ψ θ') (Ξ θ') (K θ') z x s)
          (transientDensityNeg gNeg (T θ') (cNeg θ') (D θ') (U θ') (Ψ θ') (Ξ θ') (K θ') z x s))
        (transientDensityZero gNeg (T θ') (cPos θ') (cNeg θ') (D θ') (U θ') (Ψ θ') (Ξ θ')
          (K θ') z x s)) θ := by
  have heq : (fun θ' ↦
      transientDensity gNeg (T θ') (cPos θ') (cNeg θ') (D θ') (U θ') (Ψ θ') (Ξ θ')
        (K θ') z x s) =
      fun θ' ↦ Matrix.fromCols
        (Matrix.fromCols
          (transientDensityPos gNeg (T θ') (cPos θ') (D θ') (U θ') (Ψ θ') (Ξ θ') (K θ') z x s)
          (transientDensityNeg gNeg (T θ') (cNeg θ') (D θ') (U θ') (Ψ θ') (Ξ θ') (K θ') z x s))
        (transientDensityZero gNeg (T θ') (cPos θ') (cNeg θ') (D θ') (U θ') (Ψ θ') (Ξ θ')
          (K θ') z x s) := by
    funext θ'; exact transientDensity_def _ _ _ _ _ _ _ _ _ z x s
  rw [heq]

end DensitySensitivities

end Papers.arxiv_2605_21209
