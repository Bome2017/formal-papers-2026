module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Honghao Fu, Nengkun Yu, Tianrun Zhao, "The
   Low-Individual-Degree Test Without the Diagonal-Lines Test Is Not Quantum-Sound",
   arXiv:2609.12346, https://arxiv.org/abs/2609.12346. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.PCP.TwoProverGame.LowIndividualDegree.VerticalAxis
public import Papers.arxiv_2609_12346.CommutatorObstruction
public import Papers.arxiv_2609_12346.PerfectAcceptance

/-!
# Main Result: Failure of Quantum Soundness Without the Diagonal-Lines Test

This module formalizes Section 3 (`FormalLargeQ.tex:473-488`, Theorem 1) of `arXiv:2609.12346`,
combining the perfect-acceptance theorems of Section 5 and the commutator / global-measurement
obstruction theorems of Section 6 to prove that for every odd prime `q`, there exists a two-prover
projective strategy for the `(m, d) = (2, 2)` reduced low-individual-degree test over `𝔽_q^2` that
is accepted with probability `1` while bounded away by at least `(1/16)(1 - 1/q)^3 ≥ 1/54` from
every global function-valued projective measurement (and in particular from every
low-individual-degree polynomial projective measurement in `Cslib.PCP.LowIndividualDegree`).

It also provides concrete unconditional non-vacuity theorems at `q = 3` (`dim ℋ = 27`) and `q = 5`
(`dim ℋ = 125`) simultaneously instantiating the strategy and multi-outcome projective global
measurements on genuine Hilbert spaces.

## Main results

* `failure_without_diagonal_lines_test` (`FormalLargeQ.tex:473-488`, Main Theorem).
* `no_projective_polynomial_soundness_without_diagonal`: direct formulation in terms of
  `Cslib.PCP.QuantumStrategy`, `Cslib.PCP.LowIndividualDegree.decodedPoint`,
  `Cslib.PCP.LowIndividualDegree.BoundedPolynomial`, and `Cslib.Quantum.Measurement.agreement`.
* `nonvacuity_q3` and `nonvacuity_q5`: unconditional joint non-vacuity witnesses on `𝔽_3^2`
  (`ℂ^{27}`) and `𝔽_5^2` (`ℂ^{125}`).
-/

public section

namespace Papers.arxiv_2609_12346

open Cslib.PCP Cslib.PCP.LowIndividualDegree Cslib.Quantum Matrix Finset
open scoped BigOperators Kronecker MatrixOrder ComplexOrder

/-- **Failure without the diagonal-lines test** (`FormalLargeQ.tex:473-488`, Theorem 1):
for every odd prime `q`, there exists a two-prover projective strategy `S` for the `(m, d) = (2, 2)`
reduced low-individual-degree test over `𝔽_q^2` that is accepted with probability `1` (both on the
combined reduced test and on each of the axis-parallel and self-consistency subtests), while every
projective measurement `G = {G_g}_g` on Bob's Hilbert space whose outcomes are functions
`g : 𝔽_q^2 → 𝔽_q` satisfies
`𝔼_{u ∼ 𝔽_q^2} ∑_{a ∈ 𝔽_q} ∑_{g : g(u) = a} Re ⟨ψ| A_a^u ⊗ G_g |ψ⟩ ≤ 1 - (1/16)(1 - 1/q)^3`
and `1 - (1/16)(1 - 1/q)^3 ≤ 1 - 1/54`. -/
theorem failure_without_diagonal_lines_test (q : ℕ) [Fact q.Prime] (hq : Odd q) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
      (S : ProjectiveStrategy (ZMod q) 2 2 ι ι),
      (reducedLowIndividualDegreeTest (ZMod q) 1 2).quantumWinProb S.toQuantumStrategy = 1 ∧
      (axisParallelLinesTest (ZMod q) 1 2).quantumWinProb S.toQuantumStrategy = 1 ∧
      (selfConsistencyTest (ZMod q) 1 2).quantumWinProb S.toQuantumStrategy = 1 ∧
      ∀ (G : POVM (Point (ZMod q) 2 → ZMod q) ι),
        G.toMeasurement.IsProjective →
        (𝔼 u : Point (ZMod q) 2,
          ∑ a : ZMod q, ∑ g : (Point (ZMod q) 2 → ZMod q) with g u = a,
            (star S.state.ofLp ⬝ᵥ
              ((((S.alicePoint u).effect a ⊗ₖ G.effect g) *ᵥ S.state.ofLp))).re) ≤
          1 - (1 / 16 : ℝ) * (1 - 1 / (q : ℝ)) ^ 3 ∧
        1 - (1 / 16 : ℝ) * (1 - 1 / (q : ℝ)) ^ 3 ≤ 1 - (1 / 54 : ℝ) := by
  refine ⟨BasisIdx q, inferInstance, inferInstance, constructedStrategy q hq,
    quantumWinProb_reducedLowIndividualDegreeTest hq,
    quantumWinProb_axisParallelLinesTest hq,
    quantumWinProb_selfConsistencyTest hq,
    fun G hG ↦ ?_⟩
  have hgc :
      (𝔼 u : Point (ZMod q) 2,
        ∑ a : ZMod q, ∑ g : (Point (ZMod q) 2 → ZMod q) with g u = a,
          (star (constructedStrategy q hq).state.ofLp ⬝ᵥ
            (((((constructedStrategy q hq).alicePoint u).effect a ⊗ₖ G.effect g) *ᵥ
              (constructedStrategy q hq).state.ofLp))).re) =
      globalConsistency G := by
    rw [globalConsistency_eq_expect]
    simp only [constructedStrategy_state, constructedStrategy_alicePoint_effect]
  rw [hgc]
  exact explicit_constant_separation hq G hG

/-- Direct contrast with `Cslib.PCP.LowIndividualDegree.exists_projective_polynomial_POVMs`:
for every odd prime `q`, there exists a projective `QuantumStrategy` winning the axis-parallel
branch, self-consistency branch, and reduced low-individual-degree test with probability `1`
(`ε = δ = 0`), yet every projective `BoundedPolynomial (ZMod q) 2 d` measurement on Bob's space has
expected point-evaluation disagreement with `decodedPoint S.toCommuting.alice` at least
`(1/16)(1 - 1/q)^3 ≥ 1/54`. -/
theorem no_projective_polynomial_soundness_without_diagonal (q d : ℕ) [Fact q.Prime] (hq : Odd q) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
      (S : QuantumStrategy (Question (ZMod q) 2) (Question (ZMod q) 2)
        (Answer (ZMod q) 2) (Answer (ZMod q) 2) ι ι),
      (∀ qst, (S.alice qst).toMeasurement.IsProjective) ∧
      (∀ qst, (S.bob qst).toMeasurement.IsProjective) ∧
      (branchGame (F := ZMod q) 1 2 .axis).quantumWinProb S = 1 ∧
      (branchGame (F := ZMod q) 1 2 .consistency).quantumWinProb S = 1 ∧
      (reducedLowIndividualDegreeTest (ZMod q) 1 2).quantumWinProb S = 1 ∧
      ∀ (Pᵦ : POVM (BoundedPolynomial (ZMod q) 2 d) ι),
        Pᵦ.toMeasurement.IsProjective →
        (1 / 54 : ℝ) ≤ (1 / 16 : ℝ) * (1 - 1 / (q : ℝ)) ^ 3 ∧
        (1 / 16 : ℝ) * (1 - 1 / (q : ℝ)) ^ 3 ≤
          𝔼 u : Point (ZMod q) 2,
            (1 - Measurement.agreement S.toCommuting.state (decodedPoint S.toCommuting.alice u)
              ((QuantumStrategy.rightMeasurement (ι := ι) Pᵦ).map
                fun g ↦ MvPolynomial.eval u g.val)) := by
  let S₀ := constructedStrategy q hq
  let S := S₀.toQuantumStrategy
  refine ⟨BasisIdx q, inferInstance, inferInstance, S,
    S₀.toQuantumStrategy_alice_isProjective,
    S₀.toQuantumStrategy_bob_isProjective,
    quantumWinProb_axisParallelLinesTest hq,
    quantumWinProb_selfConsistencyTest hq,
    quantumWinProb_reducedLowIndividualDegreeTest hq,
    fun Pᵦ hPᵦ ↦ ⟨by linarith [one_sub_sixteenth_cube_le hq], ?_⟩⟩
  -- Identify Cslib's Measurement.agreement with the Born sum in Theorem 3
  have hagree (u : Point (ZMod q) 2) :
      Measurement.agreement S.toCommuting.state (decodedPoint S.toCommuting.alice u)
        ((QuantumStrategy.rightMeasurement (ι := BasisIdx q) Pᵦ).map
          fun g ↦ MvPolynomial.eval u g.val) =
      ∑ a : ZMod q, ∑ g : BoundedPolynomial (ZMod q) 2 d with MvPolynomial.eval u g.val = a,
        (star (maxEntangledState q).ofLp ⬝ᵥ
          (((pointProj u a ⊗ₖ Pᵦ.effect g) *ᵥ (maxEntangledState q).ofLp))).re := by
    have hdec (a : ZMod q) :
        (decodedPoint S.toCommuting.alice u).effect a =
          pointProj u a ⊗ₖ (1 : Matrix (BasisIdx q) (BasisIdx q) ℂ) := by
      dsimp only [decodedPoint, QuantumStrategy.toCommuting, QuantumStrategy.leftMeasurement]
      rw [Measurement.map_effect]
      have hsplit :
          (∑ ans : Answer (ZMod q) 2 with decodePoint ans = a,
            (S.alice (.point u)).effect ans ⊗ₖ (1 : Matrix (BasisIdx q) (BasisIdx q) ℂ)) =
          (∑ b : ZMod q, if decodePoint (m := 2) (Sum.inl b) = a then
              (S.alice (.point u)).effect (Sum.inl b) ⊗ₖ
                (1 : Matrix (BasisIdx q) (BasisIdx q) ℂ) else 0) +
            ∑ g : (Σ L : Finset (Point (ZMod q) 2), ↥L → ZMod q),
              if decodePoint (Sum.inr g) = a then
                (S.alice (.point u)).effect (Sum.inr g) ⊗ₖ
                  (1 : Matrix (BasisIdx q) (BasisIdx q) ℂ) else 0 := by
        rw [Finset.sum_filter, Fintype.sum_sum_type]
      rw [hsplit]
      have hinr :
          (∑ g : (Σ L : Finset (Point (ZMod q) 2), ↥L → ZMod q),
            if decodePoint (Sum.inr g) = a then
              (S.alice (.point u)).effect (Sum.inr g) ⊗ₖ
                (1 : Matrix (BasisIdx q) (BasisIdx q) ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun g _ ↦ ?_
        rw [ProjectiveStrategy.toQuantumStrategy_alice_point_effect_inr]
        have hz : (0 : Matrix (BasisIdx q) (BasisIdx q) ℂ) ⊗ₖ
            (1 : Matrix (BasisIdx q) (BasisIdx q) ℂ) = 0 := by
          ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp
        rw [hz, ite_self]
      rw [hinr, add_zero]
      dsimp only [S, S₀]
      simp_rw [decodePoint_inl, ProjectiveStrategy.toQuantumStrategy_alice_point_effect,
        constructedStrategy_alicePoint_effect]
      simp
    simp only [Measurement.agreement]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hdec a, Measurement.map_effect, Matrix.mul_sum, map_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    dsimp only [QuantumStrategy.toCommuting, QuantumStrategy.rightMeasurement]
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      AlgState.vector_apply]
    simp [S, S₀]
  simp_rw [hagree]
  rw [Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty]
  have hob := boundedPolynomial_measurement_obstruction hq Pᵦ hPᵦ
  rw [expect_pointwiseCommutator hq] at hob
  linarith

/-! ### Unconditional non-vacuity witnesses (`q = 3` and `q = 5`) -/

/-- Explicit 27-outcome affine-function projective measurement on `ℂ^{𝔽_3^3}` pushing forward the
computational-basis measurement `POVM.basis` along `(c₀, c₁, c₂) ↦ ((x, y) ↦ c₀ + c₁ x + c₂ y)`. -/
noncomputable def affineBasisGlobalPOVM (q : ℕ) [Fact q.Prime] :
    POVM (Point (ZMod q) 2 → ZMod q) (BasisIdx q) :=
  ((POVM.basis : POVM (BasisIdx q) (BasisIdx q)).toMeasurement.map
    (fun z : BasisIdx q ↦ fun u : Point (ZMod q) 2 ↦ z 0 + z 1 * u 0 + z 2 * u 1)).toPOVM

theorem affineBasisGlobalPOVM_isProjective (q : ℕ) [Fact q.Prime] :
    (affineBasisGlobalPOVM q).toMeasurement.IsProjective := by
  have hbasis_proj : (POVM.basis : POVM (BasisIdx q) (BasisIdx q)).toMeasurement.IsProjective := by
    intro z
    simp [POVM.basis_effect]
  intro f
  simp only [affineBasisGlobalPOVM, POVM.toMeasurement_effect, Measurement.toPOVM_effect,
    Measurement.map_effect, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [Finset.sum_eq_single z]
  · exact hbasis_proj z
  · intro z' _ hne
    exact povm_isProjective_mul_eq_zero POVM.basis hbasis_proj hne
  · intro hnot
    exact absurd hz hnot

/-- **Unconditional joint non-vacuity witness at `q = 3`** (`dim ℋ = 27`):
instantiates `constructedStrategy 3` together with the 27-outcome affine computational-basis
projective measurement `affineBasisGlobalPOVM 3`, proving simultaneously that `dim ℋ = 27`,
`quantumWinProb = 1` on the reduced test, `𝔼_{u, v} Γ(u, v) = 16 / 27`, and
`globalConsistency ≤ 53 / 54`. -/
theorem nonvacuity_q3 :
    Fintype.card (BasisIdx 3) = 27 ∧
      TwoProverGame.quantumWinProb
        (@reducedLowIndividualDegreeTest (ZMod 3) (@ZMod.instField 3 ⟨by decide⟩) _ _ 1 2)
        (@constructedStrategy 3 ⟨by decide⟩ (by decide)).toQuantumStrategy = 1 ∧
      (𝔼 u : Point (ZMod 3) 2, 𝔼 v : Point (ZMod 3) 2, pointwiseCommutator u v) = 16 / 27 ∧
      (@affineBasisGlobalPOVM 3 ⟨by decide⟩).toMeasurement.IsProjective ∧
      globalConsistency (@affineBasisGlobalPOVM 3 ⟨by decide⟩) ≤ 53 / 54 := by
  have hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hq3 : Odd 3 := by decide
  refine ⟨by simp,
    @quantumWinProb_reducedLowIndividualDegreeTest 3 hp3 hq3,
    ?_,
    @affineBasisGlobalPOVM_isProjective 3 hp3,
    ?_⟩
  · rw [@expect_pointwiseCommutator 3 hp3 hq3]
    norm_num
  · have hsep := (@explicit_constant_separation 3 hp3 hq3 (@affineBasisGlobalPOVM 3 hp3)
      (@affineBasisGlobalPOVM_isProjective 3 hp3)).1
    linarith [show 1 - (1 / 16 : ℝ) * (1 - 1 / (3 : ℝ)) ^ 3 = 53 / 54 by norm_num]

/-- **Unconditional joint non-vacuity witness at `q = 5`** (`dim ℋ = 125`):
instantiates `constructedStrategy 5` together with the 125-outcome affine computational-basis
projective measurement `affineBasisGlobalPOVM 5`, proving `dim ℋ = 125`, `quantumWinProb = 1`,
`𝔼_{u, v} Γ(u, v) = 128 / 125 > 1`, and `globalConsistency ≤ 121 / 125 ≤ 53 / 54`. -/
theorem nonvacuity_q5 :
    Fintype.card (BasisIdx 5) = 125 ∧
      TwoProverGame.quantumWinProb
        (@reducedLowIndividualDegreeTest (ZMod 5) (@ZMod.instField 5 ⟨by decide⟩) _ _ 1 2)
        (@ProjectiveStrategy.toQuantumStrategy (ZMod 5) (@ZMod.instField 5 ⟨by decide⟩) _ _
          2 2 (BasisIdx 5) (BasisIdx 5) _ _ _ _
          (@constructedStrategy 5 ⟨by decide⟩ (by decide))) = 1 ∧
      (𝔼 u : Point (ZMod 5) 2, 𝔼 v : Point (ZMod 5) 2, pointwiseCommutator u v) = 128 / 125 ∧
      (@affineBasisGlobalPOVM 5 ⟨by decide⟩).toMeasurement.IsProjective ∧
      globalConsistency (@affineBasisGlobalPOVM 5 ⟨by decide⟩) ≤ 121 / 125 := by
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hq5 : Odd 5 := by decide
  refine ⟨by simp,
    @quantumWinProb_reducedLowIndividualDegreeTest 5 hp5 hq5,
    ?_,
    @affineBasisGlobalPOVM_isProjective 5 hp5,
    ?_⟩
  · rw [@expect_pointwiseCommutator 5 hp5 hq5]
    norm_num
  · have hsep := (@explicit_constant_separation 5 hp5 hq5 (@affineBasisGlobalPOVM 5 hp5)
      (@affineBasisGlobalPOVM_isProjective 5 hp5)).1
    linarith [show 1 - (1 / 16 : ℝ) * (1 - 1 / (5 : ℝ)) ^ 3 = 121 / 125 by norm_num]

end Papers.arxiv_2609_12346
