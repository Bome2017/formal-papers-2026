module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Rogers, Adriana C. Briozzo, "Hybrid
   Ermakov-Ray-Reid/Painlevé II Symmetry Reduction: Application to a Class of Moving Boundary
   Problems", arXiv:2605.26939, https://arxiv.org/abs/2605.26939. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_26939.SymmetryReduction
public import Papers.arxiv_2605_26939.SymmetryReductionODE
public import Papers.arxiv_2605_26939.MovingBoundary
public import Papers.arxiv_2605_26939.HamiltonianInvariant

/-!
# Hybrid Ermakov-Ray-Reid/Painlevé II Symmetry Reduction: Application to Moving Boundary Problems

This umbrella module re-exports the formalization under standard Lean axioms of
Colin Rogers and Adriana C. Briozzo, *"Hybrid Ermakov-Ray-Reid/Painlevé II Symmetry Reduction:
Application to a Class of Moving Boundary Problems"*, `arXiv:2605.26939` (`arXiv math.AP (2026)`,
`https://arxiv.org/abs/2605.26939`).

Every result in the compiled source (`Roger_Briozzo_2026.tex`,
lines 1–379) is formalized unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) and zero external megatheorems, together with a closed-form
joint intended-domain witness combining the Hamiltonian hybrid Ermakov--Ray--Reid / Painlevé II
reduction, its Ermakov-type first integral, and the Stefan-type moving boundary problem.

## Module Overview and Source Correspondence

* `Papers.arxiv_2605_26939.SymmetryReduction` (`Roger_Briozzo_2026.tex`, Section 2,
  `\eqref{2.1}`--`\eqref{2.4}`, lines 102--141):
  coupled two-component extended mKdV PDE residuals and open-domain classical solution predicate
  (`coupledFluxFirst`, `coupledFluxSecond`, `mkdvCoupledFirstResidual`,
  `mkdvCoupledSecondResidual`, `IsCoupledMKdVSolutionOn`), similarity coordinate and scaling
  ansatz (`similarityVar`, `similarityAnsatz`, `similarityDomain`), spatial and temporal chain-rule
  identities, general-exponent insertion expansion (`mkdvCoupledFirstResidual_similarityAnsatz`,
  `mkdvCoupledFirstResidual_similarityAnsatz_of_ne_zero`,
  `mkdvCoupledSecondResidual_similarityAnsatz`), and unique exponent matching
  `(m, n, μ) = (-1 / 3, 1 / 3, -2)` (`scaling_exponents_iff`, `matched_scaling_exponent`).
* `Papers.arxiv_2605_26939.SymmetryReductionODE` (`Roger_Briozzo_2026.tex`, Section 2,
  `\eqref{2.5}`--`\eqref{2.9}`, lines 136--159, and Section 3 concluding specialization,
  lines 253--254):
  reduced third-order ODE residuals (`reducedThirdOrderGenResidual`,
  `reducedThirdOrderFirstResidual`, `reducedThirdOrderSecondResidual`), matched PDE-to-ODE
  factorizations (`mkdvCoupledFirstResidual_matched_similarityAnsatz`,
  `mkdvCoupledSecondResidual_matched_similarityAnsatz`), integration to the second-order hybrid
  Ermakov--Ray--Reid / Painlevé II system (`errPainleveFirstLHS`, `errPainleveSecondLHS`,
  `IsERRPainleveIISolutionOn`, `exists_isERRPainleveIISolutionOn_of_reducedThirdOrder`), lifting
  and bidirectional PDE--ODE equivalence on the similarity cone
  (`IsERRPainleveIISolutionOn.isCoupledMKdVSolutionOn`,
  `isCoupledMKdVSolutionOn_similarityAnsatz_iff`), comparison and counterexample for the printed
  `\eqref{2.5}` leading term (`printedEq25Residual`,
  `printedEq25Residual_sub_reducedThirdOrderGenResidual`,
  `exists_solution_printedEq25Residual_ne_zero`), and the temporal-modulation specialization
  (`temporalModulationCoupling`, `temporalModulationInverseCoupling`).
* `Papers.arxiv_2605_26939.MovingBoundary` (`Roger_Briozzo_2026.tex`, Section 3,
  `\eqref{3.1}`--`\eqref{3.11}`, lines 160--238):
  moving boundary curves `Σ₁(t) = γ₁ (t + a)^(1 / 3)` and `Σ₂(t) = γ₂ (t + a)^(1 / 3)`
  (`movingBoundaryCurve`, `movingBoundaryRegion`), Stefan-type flux operators and moving boundary
  problem predicate (`movingBoundaryFirstFlux`, `movingBoundarySecondFlux`,
  `reducedBoundaryFirstFlux`, `reducedBoundarySecondFlux`, `SatisfiesMovingBoundaryProblem`),
  individual derivations I--IV (`constraint_I_of_errPainleve`, `constraint_II_of_errPainleve`,
  `constraint_III_exponent_of_ne_zero`, `constraint_III_eq_Lm`,
  `constraint_IV_exponent_of_ne_zero`, `constraint_IV_eq_Mm`), and bidirectional master
  characterizations (`satisfiesMovingBoundaryProblem_matched_iff`,
  `satisfiesMovingBoundaryProblem_of_isERRPainleveIISolutionOn`,
  `satisfiesMovingBoundaryProblem_similarityAnsatz_iff`).
* `Papers.arxiv_2605_26939.HamiltonianInvariant` (`Roger_Briozzo_2026.tex`, Section 3,
  `\eqref{3.12}`--`\eqref{3.13}`, lines 239--252):
  Rogers--Schief Hamiltonian coupling parametrization and potential structure
  (`hamiltonianFirstCoupling`, `hamiltonianSecondCoupling`, `hamiltonianPotential`,
  `hamiltonianFullPotential`), Wronskian and conserved Ermakov-type first integral
  (`profileWronskian`, `ermakovInvariant`, `hasDerivAt_ermakovInvariant`,
  `ermakovInvariant_deriv_eq_zero`, `ermakovInvariant_const_of_isERRPainleveIISolutionOn`), and
  closed-form smooth witness and counterexample for the printed `\eqref{3.13}` expression
  (`printedErmakovInvariant`, `witnessPhi`, `witnessPsi`, `witnessHamiltonianJ`,
  `isERRPainleveIISolutionOn_witness`, `isCoupledMKdVSolutionOn_witness`,
  `ermakovInvariant_witness_eq`, `not_const_printedErmakovInvariant_witness`,
  `exists_solution_printedErmakovInvariant_not_const`).
* Joint synthesis (`Papers/arxiv_2605_26939.lean`):
  `satisfiesMovingBoundaryProblem_hamiltonian_witness` and
  `exists_hamiltonian_movingBoundary_with_invariant` combine the Hamiltonian parameterizations
  `\eqref{3.12}`, homogeneous hybrid Ermakov--Ray--Reid / Painlevé II reduction `\eqref{2.8}`--
  `\eqref{2.9}`, constant Ermakov-type invariant, and exact moving boundary problem `\eqref{2.1}` +
  `\eqref{3.1}`--`\eqref{3.4}` on a single non-degenerate closed-form solution family.

## Formalization Notes

See `README.md#formalization-notes` for two statement discrepancies in `arXiv:2605.26939`
(`Roger_Briozzo_2026.tex`), together with their repaired formulations and smooth nonvanishing
counterexamples:
1. Equation `\eqref{2.5}` (line 139): leading third-derivative term printed as `\Psi'''` rather
   than `\Phi'''` (restored in `\eqref{2.6}` on line 144).
2. Equation `\eqref{3.13}` (line 248): Ermakov-type invariant printed without the coupling factor
   `-\lambda` and with inhomogeneous numerator `(\Phi^2 + \Psi)^2` in place of `\Phi^2 + \Psi^2`.
-/

@[expose] public section

noncomputable section

open Real Set

namespace Papers.arxiv_2605_26939

/-- The closed-form Hamiltonian witness `(witnessPhi, witnessPsi)` with coupling potential
`witnessHamiltonianJ lam` (`lam ≠ 0`) generates via the similarity ansatz an exact classical
solution of the Stefan-type moving boundary problem on `[Σ₁(t), Σ₂(t)]` for any `0 < γ₁ < γ₂` and
any time shift `a` satisfying `∀ t > 0, 0 < t + a`, simultaneously admitting the constant
Ermakov-type invariant `-1 / 8`. -/
theorem satisfiesMovingBoundaryProblem_hamiltonian_witness
    {lam a γ₁ γ₂ : ℝ} (hlam : lam ≠ 0) (hγ₁ : 0 < γ₁) (hγ : γ₁ < γ₂)
    (ha : ∀ t > 0, 0 < t + a) :
    SatisfiesMovingBoundaryProblem (1 / 3 : ℝ) lam a γ₁ γ₂ (-1) (-1) (-1)
        (γ₁ * witnessPhi γ₁) (γ₂ * witnessPsi γ₂)
        (γ₁ * witnessPhi γ₁) (γ₂ * witnessPsi γ₂)
        (hamiltonianFirstCoupling (witnessHamiltonianJ lam))
        (hamiltonianSecondCoupling (witnessHamiltonianJ lam))
        (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) witnessPhi)
        (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) witnessPsi) ∧
      ∀ ξ ∈ Icc γ₁ γ₂,
        ermakovInvariant lam (witnessHamiltonianJ lam) witnessPhi witnessPsi ξ = -1 / 8 := by
  have hU : Icc γ₁ γ₂ ⊆ Ioi (0 : ℝ) := fun ξ hξ ↦ lt_of_lt_of_le hγ₁ hξ.1
  have hγ₂ : 0 < γ₂ := hγ₁.trans hγ
  have hS : Differentiable ℝ (hamiltonianFirstCoupling (witnessHamiltonianJ lam)) := by
    rw [show hamiltonianFirstCoupling (witnessHamiltonianJ lam) =
        fun w ↦ w * (4 * w ^ 2 + 1) / (4 * lam * (1 + w ^ 2) ^ 4) from
      funext (hamiltonianFirstCoupling_witnessHamiltonianJ hlam)]
    have hden : ∀ w : ℝ, 4 * lam * (1 + w ^ 2) ^ 4 ≠ 0 := fun w ↦
      mul_ne_zero (mul_ne_zero (by norm_num) hlam)
        (pow_ne_zero 4 (by positivity : 0 < 1 + w ^ 2).ne')
    fun_prop (disch := exact hden _)
  have hT : ∀ z : ℝ, z ≠ 0 →
      DifferentiableAt ℝ (hamiltonianSecondCoupling (witnessHamiltonianJ lam)) z := fun z hz ↦ by
    rw [show hamiltonianSecondCoupling (witnessHamiltonianJ lam) =
        fun r ↦ (r⁻¹) ^ 5 * ((r⁻¹) ^ 2 + 4) / (4 * lam * (1 + (r⁻¹) ^ 2) ^ 4) from
      funext (hamiltonianSecondCoupling_witnessHamiltonianJ hlam)]
    have hden : 4 * lam * (1 + (z⁻¹) ^ 2) ^ 4 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hlam)
        (pow_ne_zero 4 (by positivity : 0 < 1 + (z⁻¹) ^ 2).ne')
    have hinv : DifferentiableAt ℝ Inv.inv z := differentiableAt_inv hz
    fun_prop (disch := exact hden)
  have hST : ∀ ξ ∈ Ioi (0 : ℝ),
      DifferentiableAt ℝ (hamiltonianFirstCoupling (witnessHamiltonianJ lam))
        (witnessPsi ξ / witnessPhi ξ) ∧
      DifferentiableAt ℝ (hamiltonianSecondCoupling (witnessHamiltonianJ lam))
        (witnessPhi ξ / witnessPsi ξ) := fun ξ hξ ↦
    ⟨hS _, hT _ (div_ne_zero (witnessPhi_ne_zero hξ) (witnessPsi_ne_zero hξ))⟩
  refine ⟨satisfiesMovingBoundaryProblem_of_isERRPainleveIISolutionOn
    hU hγ hγ₁.ne' hγ₂.ne' ha contDiffOn_witnessPhi contDiffOn_witnessPsi hST
    (isERRPainleveIISolutionOn_witness hlam), fun ξ hξ ↦ ?_⟩
  exact ermakovInvariant_witness_eq hlam (hU hξ)

/-- Joint non-vacuity synthesis on the intended domain: for any `lam ≠ 0`, `0 < γ₁ < γ₂`, and
`a ≥ 0`, there exist a smooth Hamiltonian potential `J` and smooth nonvanishing similarity profiles
`(Φ, Ψ)` on `(0, ∞)` that simultaneously satisfy the homogeneous hybrid Ermakov--Ray--Reid /
Painlevé II system, possess a constant Ermakov-type invariant on `(0, ∞)`, and generate via the
similarity ansatz an exact classical solution of the coupled mKdV moving boundary problem on
`[Σ₁(t), Σ₂(t)]` for all `t > 0`. -/
theorem exists_hamiltonian_movingBoundary_with_invariant
    {lam a γ₁ γ₂ : ℝ} (hlam : lam ≠ 0) (hγ₁ : 0 < γ₁) (hγ : γ₁ < γ₂) (ha : 0 ≤ a) :
    ∃ (J Φ Ψ : ℝ → ℝ) (Lm Mm : ℝ),
      ContDiff ℝ 3 J ∧
      IsERRPainleveIISolutionOn (1 / 3 : ℝ) lam 0 0
        (hamiltonianFirstCoupling J) (hamiltonianSecondCoupling J) Φ Ψ (Ioi 0) ∧
      SatisfiesMovingBoundaryProblem (1 / 3 : ℝ) lam a γ₁ γ₂ (-1) (-1) (-1)
        Lm Mm Lm Mm
        (hamiltonianFirstCoupling J) (hamiltonianSecondCoupling J)
        (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Φ)
        (similarityAnsatz a (-1 / 3 : ℝ) (1 / 3 : ℝ) Ψ) ∧
      ∃ I₀ : ℝ, ∀ ξ ∈ Ioi (0 : ℝ), ermakovInvariant lam J Φ Ψ ξ = I₀ := by
  have hta : ∀ t > (0 : ℝ), 0 < t + a := fun t ht ↦ by linarith
  obtain ⟨hmb, _⟩ := satisfiesMovingBoundaryProblem_hamiltonian_witness hlam hγ₁ hγ hta
  refine ⟨witnessHamiltonianJ lam, witnessPhi, witnessPsi,
    γ₁ * witnessPhi γ₁, γ₂ * witnessPsi γ₂,
    contDiff_witnessHamiltonianJ hlam,
    isERRPainleveIISolutionOn_witness hlam, hmb, -1 / 8, fun ξ hξ ↦ ?_⟩
  exact ermakovInvariant_witness_eq hlam hξ

end Papers.arxiv_2605_26939
