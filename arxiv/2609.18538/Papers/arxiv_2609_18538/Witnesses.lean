module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Meiling Wang and Yong Xia, "The Projected Hessian Quantification Theorem: An Exact Duality for
Constrained Eigenvalues", arXiv:2609.18538, https://arxiv.org/abs/2609.18538. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2609_18538.Convergence
public import Papers.arxiv_2609_18538.PenaltySM

/-!
# Intended-Domain Non-Vacuity and Regime-Separation Witnesses

Concrete two-dimensional constrained eigenvalue instances realizing both regimes of Meiling Wang
and Yong Xia's *The Projected Hessian Quantification Theorem: An Exact Duality for Constrained
Eigenvalues* (`arXiv:2609.18538`), together with a certified Penalty--Split--Merge outer step:

1. **Attainable regime (`attainableWitnessH`)**: `H₀ = diag(1, 2)`, `A = [0, 1]`, `Z = [1, 0]ᵀ`,
   `W = [1]`, where `λ_* = 1`, `c = 0`, and `f(ρ) = 1` for every `ρ ≥ 0`.
2. **Strictly asymptotic regime (`asymptoticWitnessH`)**: `H₁ = [[1, 1], [1, 0]]`, `A = [0, 1]`,
   `Z = [1, 0]ᵀ`, `W = [1]`, where `λ_* = 1`, `c = 1 > 0`, `f(ρ) < 1` for every `ρ ∈ ℝ`,
   `StrictMono f`, and `f(ρ) - (1 - 1 / ρ) = O(1 / ρ²)` as `ρ → +∞`.
3. **Certified PSM step (`psmStep_witness_certified`)**: explicit instantiation of `PSMParams`
   and `PSMState 2` terminating with `.certified` on `H₀, A`.

## Main declarations

- `Papers.arxiv_2609_18538.witnessConstraint`, `Papers.arxiv_2609_18538.witnessNullBasis`,
  `Papers.arxiv_2609_18538.witnessEigenspaceBasis`,
  `Papers.arxiv_2609_18538.attainableWitnessH`, `Papers.arxiv_2609_18538.asymptoticWitnessH`.
- `Papers.arxiv_2609_18538.attainable_regime_witness`,
  `Papers.arxiv_2609_18538.asymptotic_regime_witness`,
  `Papers.arxiv_2609_18538.psmStep_witness_certified`.

## Source correspondence

- `main5.tex`:
  - `thm:attainability`, `thm:main_convergence`, `cor:convergence_patterns` (Section 3)
  - `alg:penalty_sm` (Section 4.4)
  - Exact two-dimensional test model in Sections 5.1--5.2 (`subsec:numerical_setup`,
    `subsec:theory_validation`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix
open scoped Matrix

namespace Papers.arxiv_2609_18538

section Witnesses

/-- Constraint row vector `A = [0, 1] : Matrix (Fin 1) (Fin 2) ℝ`. -/
def witnessConstraint : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then 0 else 1

/-- Orthonormal null-space basis `Z = [1, 0]ᵀ : Matrix (Fin 2) (Fin 1) ℝ` of `witnessConstraint`. -/
def witnessNullBasis : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else 0

/-- Orthonormal eigenspace basis `W = [1] : Matrix (Fin 1) (Fin 1) ℝ`. -/
def witnessEigenspaceBasis : Matrix (Fin 1) (Fin 1) ℝ := 1

/-- Attainable symmetric matrix `H₀ = diag(1, 2) : Matrix (Fin 2) (Fin 2) ℝ`. -/
def attainableWitnessH : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else 2) else 0

/-- Nonattainable coupled symmetric matrix `H₁ = [[1, 1], [1, 0]] : Matrix (Fin 2) (Fin 2) ℝ`. -/
def asymptoticWitnessH : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i ≠ j then 1 else 0

lemma witnessConstraint_hasFullRowRank : witnessConstraint.HasFullRowRank := by
  rw [Matrix.hasFullRowRank_iff_transpose_mulVec_injective]
  intro y₁ y₂ hy
  ext i
  fin_cases i
  have h1 := congrFun hy 1
  simpa [witnessConstraint, Matrix.mulVec, dotProduct] using h1

lemma witnessNullBasis_isOrthoBasis :
    IsOrthoBasis witnessNullBasis (LinearMap.ker witnessConstraint.mulVecLin) := by
  rw [isOrthoBasis_iff, Matrix.isOrthonormalCols_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i; fin_cases j
    simp [witnessNullBasis, Matrix.mul_apply]
  · ext x
    simp only [LinearMap.mem_range, mulVecLin_apply, LinearMap.mem_ker]
    constructor
    · rintro ⟨w, rfl⟩
      ext i
      fin_cases i
      simp [witnessConstraint, witnessNullBasis, Matrix.mulVec, dotProduct]
    · intro hx
      refine ⟨fun _ ↦ x 0, ?_⟩
      have hx1 : x 1 = 0 := by
        have h0 := congrFun hx 0
        simpa [witnessConstraint, Matrix.mulVec, dotProduct] using h0
      ext i
      fin_cases i <;> simp [witnessNullBasis, Matrix.mulVec, dotProduct, hx1]

lemma attainableWitnessH_isSymm : attainableWitnessH.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [attainableWitnessH]

lemma asymptoticWitnessH_isSymm : asymptoticWitnessH.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [asymptoticWitnessH]

private lemma witness_reduced_eq_one (H : Matrix (Fin 2) (Fin 2) ℝ)
    (h00 : H 0 0 = 1) :
    witnessNullBasisᵀ * H * witnessNullBasis = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  fin_cases i; fin_cases j
  simp [witnessNullBasis, Matrix.mul_apply, h00]

private lemma witnessEigenspaceBasis_isOrthoBasis_of_reduced_one
    {H : Matrix (Fin 2) (Fin 2) ℝ}
    (hred : witnessNullBasisᵀ * H * witnessNullBasis = (1 : Matrix (Fin 1) (Fin 1) ℝ)) :
    IsOrthoBasis witnessEigenspaceBasis
      (minEigenspace (witnessNullBasisᵀ * H * witnessNullBasis)) := by
  rw [hred, isOrthoBasis_iff, Matrix.isOrthonormalCols_iff]
  refine ⟨by simp [witnessEigenspaceBasis], ?_⟩
  ext w
  simp [witnessEigenspaceBasis, minEigenspace_def, eigenspace_def]

/-- **Attainable-Regime Non-Vacuity Witness**: for `H₀ = diag(1, 2)` and `A = [0, 1]`,
`λ_* = 1`, `c = 0`, and `penaltyPath H₀ A ρ = 1` for every `ρ ≥ 0`. -/
theorem attainable_regime_witness :
    Matrix.minEigenvalue (witnessNullBasisᵀ * attainableWitnessH * witnessNullBasis) = 1 ∧
      couplingCoeff attainableWitnessH witnessConstraint witnessNullBasis
        witnessEigenspaceBasis = 0 ∧
      ∀ ρ : ℝ, 0 ≤ ρ → penaltyPath attainableWitnessH witnessConstraint ρ = 1 := by
  have hred : witnessNullBasisᵀ * attainableWitnessH * witnessNullBasis = 1 :=
    witness_reduced_eq_one attainableWitnessH (by simp [attainableWitnessH])
  have hlam :
      Matrix.minEigenvalue (witnessNullBasisᵀ * attainableWitnessH * witnessNullBasis) = 1 := by
    rw [hred, Matrix.minEigenvalue_one]
  have hW := witnessEigenspaceBasis_isOrthoBasis_of_reduced_one hred
  have hc0 : couplingCoeff attainableWitnessH witnessConstraint witnessNullBasis
      witnessEigenspaceBasis = 0 := by
    rw [couplingCoeff_eq_zero_iff attainableWitnessH_isSymm witnessConstraint_hasFullRowRank
      (by omega : 1 < 2) witnessNullBasis_isOrthoBasis hW, hlam]
    intro w _
    ext i
    fin_cases i <;>
      simp [attainableWitnessH, witnessNullBasis, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  refine ⟨hlam, hc0, fun ρ hρ ↦ ?_⟩
  rw [← hlam, penaltyPath_eq_minEigenvalue_iff_posSemidef attainableWitnessH_isSymm
    (by omega : 1 < 2) witnessNullBasis_isOrthoBasis ρ, hlam]
  have hdiag : attainableWitnessH - (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      ρ • (witnessConstraintᵀ * witnessConstraint) = Matrix.diagonal ![0, 1 + ρ] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [attainableWitnessH, witnessConstraint, Matrix.mul_apply]; ring
  rw [hdiag]
  exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp; linarith

/-- **Strictly-Asymptotic-Regime Non-Vacuity Witness**: for `H₁ = [[1, 1], [1, 0]]` and
`A = [0, 1]`, `λ_* = 1`, `c = 1 > 0`, `penaltyPath H₁ A ρ < 1` for every `ρ ∈ ℝ`,
`StrictMono (penaltyPath H₁ A)`, and `penaltyPath H₁ A ρ - (1 - 1 / ρ) = O(1 / ρ²)`. -/
theorem asymptotic_regime_witness :
    Matrix.minEigenvalue (witnessNullBasisᵀ * asymptoticWitnessH * witnessNullBasis) = 1 ∧
      couplingCoeff asymptoticWitnessH witnessConstraint witnessNullBasis
        witnessEigenspaceBasis = 1 ∧
      (∀ ρ : ℝ, penaltyPath asymptoticWitnessH witnessConstraint ρ < 1) ∧
      StrictMono (penaltyPath asymptoticWitnessH witnessConstraint) ∧
      Asymptotics.IsBigO Filter.atTop
        (fun ρ : ℝ ↦ penaltyPath asymptoticWitnessH witnessConstraint ρ - (1 - 1 / ρ))
        (fun ρ : ℝ ↦ (1 / ρ) ^ 2) := by
  have hred : witnessNullBasisᵀ * asymptoticWitnessH * witnessNullBasis = 1 :=
    witness_reduced_eq_one asymptoticWitnessH (by simp [asymptoticWitnessH])
  have hlam :
      Matrix.minEigenvalue (witnessNullBasisᵀ * asymptoticWitnessH * witnessNullBasis) = 1 := by
    rw [hred, Matrix.minEigenvalue_one]
  have hW := witnessEigenspaceBasis_isOrthoBasis_of_reduced_one hred
  have hno_att : ¬ ∃ ρStar : ℝ, penaltyPath asymptoticWitnessH witnessConstraint ρStar = 1 := by
    rintro ⟨ρStar, hρ⟩
    rw [← hlam, penaltyPath_eq_minEigenvalue_iff_posSemidef asymptoticWitnessH_isSymm
      (by omega : 1 < 2) witnessNullBasis_isOrthoBasis ρStar, hlam] at hρ
    let v : Fin 2 → ℝ := ![-ρStar / 2, 1]
    have hquad := hρ.dotProduct_mulVec_nonneg v
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, Matrix.mulVec,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      asymptoticWitnessH, witnessConstraint, Matrix.mul_apply, v, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hquad
    norm_num at hquad
    linarith
  have hatt := thm_attainability asymptoticWitnessH_isSymm witnessConstraint_hasFullRowRank
    (by omega : 1 < 2) witnessNullBasis_isOrthoBasis
  dsimp only at hatt
  rw [hlam] at hatt
  obtain ⟨hlt, hstrict, _⟩ := hatt.2.2.2 hno_att
  have hc1 : couplingCoeff asymptoticWitnessH witnessConstraint witnessNullBasis
      witnessEigenspaceBasis = 1 := by
    have hAAt : witnessConstraint * witnessConstraintᵀ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j
      fin_cases i; fin_cases j
      simp [witnessConstraint, Matrix.mul_apply]
    have hmat : witnessEigenspaceBasisᵀ * witnessNullBasisᵀ * asymptoticWitnessH *
        witnessConstraintᵀ * (witnessConstraint * witnessConstraintᵀ)⁻¹ *
        (witnessConstraint * witnessConstraintᵀ)⁻¹ * witnessConstraint * asymptoticWitnessH *
        witnessNullBasis * witnessEigenspaceBasis = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [hAAt, inv_one, Matrix.mul_one, Matrix.mul_one]
      ext i j
      fin_cases i; fin_cases j
      simp [witnessEigenspaceBasis, witnessNullBasis, asymptoticWitnessH, witnessConstraint,
        Matrix.mul_apply]
    rw [couplingCoeff_def, hmat, maxEigenvalue_one]
  have hconv := (thm_main_convergence asymptoticWitnessH_isSymm witnessConstraint_hasFullRowRank
    (by omega : 1 < 2) witnessNullBasis_isOrthoBasis hW).1
  rw [hlam, hc1] at hconv
  exact ⟨hlam, hc1, hlt, hstrict, hconv⟩

/-- **Certified PSM Outer-Step Witness**: on `H₀ = diag(1, 2)` and `A = [0, 1]` with `s = 0`
deflated vectors, an exact inner eigenvector `(μ, [1, 0]ᵀ)` certifies immediately at `iter = 1`
when `prevProjTheta = some 1`. -/
theorem psmStep_witness_certified :
    let X0 : Matrix (Fin 2) (Fin 0) ℝ := 0
    let p : PSMParams :=
      { lamMinLB := 0, lamMaxUB := 2, nuBarA := 1, rho0 := 1, q := 2, qMax := 4,
        rhoMax := 10, jMax := 5, epsIn := 1 / 10, epsFeas := 1 / 10, epsKKT := 1 / 10,
        epsOut := 1 / 10, epsPred := 1 / 10, tauProj := 1 / 2, cMin := 1 / 10,
        tauHF := 1 / 10, tauMon := 1 / 10 }
    let u : Fin 2 → ℝ := ![1, 0]
    let st : PSMState 2 :=
      { iter := 1, penalty := 1, warmStart := u, prevPenTheta := some 1,
        prevHF := some 0, prevProjTheta := some 1 }
    psmStep attainableWitnessH witnessConstraint X0 p st (2 / 3, u) =
      .certified 1 u 1 1 := by
  intro X0 p u st
  have hP : deflatedProjector witnessConstraint X0 *ᵥ u = u := by
    have hAAt : witnessConstraint * witnessConstraintᵀ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j
      fin_cases i; fin_cases j
      simp [witnessConstraint, Matrix.mul_apply]
    rw [deflatedProjector_def, hAAt, inv_one, Matrix.mul_one]
    ext i
    fin_cases i <;> simp [witnessConstraint, X0, u, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  have huNorm : euclidNorm u = 1 := by
    rw [euclidNorm_eq_one_iff_dotProduct]
    simp [u, dotProduct]
  have hMu : (2 / 3 : ℝ) =
      u ⬝ᵥ (scaledOperator attainableWitnessH witnessConstraint X0
        (nuBound 0 p.nuBarA) p.lamMinLB p.lamMaxUB st.penalty *ᵥ u) := by
    simp [scaledOperator_def, deflatedPenaltyMatrix_def, nuBound_def, shiftParam_def,
      scaleParam_def, attainableWitnessH, witnessConstraint, X0, p, st, u, Matrix.mulVec,
      dotProduct, Matrix.mul_apply]
    norm_num
  have hspec := innerResidual_scaledOperator_eq attainableWitnessH witnessConstraint X0
    p.nuBarA p.lamMinLB p.lamMaxUB st.penalty (u := u) (by simp [u, dotProduct])
  have hθPen : scaleParam (nuBound 0 p.nuBarA) p.lamMinLB p.lamMaxUB st.penalty * (2 / 3 : ℝ) -
      shiftParam (nuBound 0 p.nuBarA) p.lamMinLB st.penalty = 1 := by
    rw [hMu, hspec.1]
    simp [deflatedPenaltyMatrix_def, attainableWitnessH, witnessConstraint, X0, st, u,
      Matrix.mulVec, dotProduct, Matrix.mul_apply]
  have hrM :
      innerResidual (deflatedPenaltyMatrix attainableWitnessH witnessConstraint X0 st.penalty)
        u 1 = 0 := by
    rw [innerResidual_def]
    have hvec : deflatedPenaltyMatrix attainableWitnessH witnessConstraint X0 st.penalty *ᵥ u -
        (1 : ℝ) • u = 0 := by
      ext i
      fin_cases i <;> simp [deflatedPenaltyMatrix_def, attainableWitnessH, witnessConstraint,
        X0, st, u, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    rw [hvec, euclidNorm_zero, zero_div]
  have hθHat : u ⬝ᵥ (attainableWitnessH *ᵥ u) = 1 := by
    simp [attainableWitnessH, u, Matrix.mulVec, dotProduct]
  have hrFeas : feasResidual witnessConstraint X0 u = 0 := by
    rw [feasResidual_def, constraintViolation_def]
    have hAu : witnessConstraint *ᵥ u = 0 := by
      ext i; fin_cases i; simp [witnessConstraint, u, Matrix.mulVec, dotProduct]
    have hXtu : X0ᵀ *ᵥ u = 0 := by ext i; exact Fin.elim0 i
    rw [hAu, hXtu, euclidNorm_zero, euclidNorm_zero]
    norm_num
  have hrKKT : kktResidual attainableWitnessH (deflatedProjector witnessConstraint X0) u 1 = 0 := by
    rw [kktResidual_def]
    have hHu : attainableWitnessH *ᵥ u - (1 : ℝ) • u = 0 := by
      ext i
      fin_cases i <;> simp [attainableWitnessH, u, Matrix.vecHead]
    rw [hHu, mulVec_zero, euclidNorm_zero, zero_div]
  have hrOut : outerResidual 1 1 = 0 := by
    simp [outerResidual_def]
  rw [psmStep_def]
  dsimp only [p, st]
  rw [hθPen, hrM, hP, huNorm]
  have hinv1 : (1 : ℝ)⁻¹ • u = u := by simp
  rw [hinv1, hθHat, hrFeas, hrKKT, hrOut]
  norm_num

end Witnesses

end Papers.arxiv_2609_18538
