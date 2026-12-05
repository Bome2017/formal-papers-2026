module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiva Sheybani, Hamid Reza Moradi, Mohammad
   Sababheh, "Integral Numerical Radius and Operator Matrix Bounds", arXiv:2602.14460,
   https://arxiv.org/abs/2602.14460. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_14460.BlockOperatorBounds

/-!
# Formalization Notes and Repaired Operator-Matrix Integral Bounds for `arXiv:2602.14460`

This module formalizes under standard Lean axioms both the counterexamples refuting the
erroneous printed lower-left block entries in `w_Integral_Block.tex`
and the repaired inequalities together with non-degenerate `2 × 2` witnesses.

## Mathematical summary

In `w_Integral_Block.tex` (Section 1, lines 121–125; Section 2, proof of Corollary `\label{11}`,
lines 441–452), applying Theorem `\label{10}` to `(S, i T)` requires the lower-left block
`t S^* + (1 - t) (i T)^* = t S^* - i (1 - t) T^*` rather than `t S^* + i (1 - t) T^*`.
When `S = ℜ A` and `T = ℑ A`, the printed block
`blockOp 0 ((1 - t) • ℜ A + i t • ℑ A) (t • ℜ A + i (1 - t) • ℑ A) 0` makes both the
printed Corollary `\label{11}` and the printed final square-zero Corollary false, as witnessed by
the nilpotent `2 × 2` Jordan shift `ContinuousLinearMap.jordanShiftFinTwo`. Replacing `+` with
`-` in the lower-left block repairs both corollaries for all bounded linear operators on any
complete complex Hilbert space.

## Main declarations

- `Papers.arxiv_2602_14460.errata_block_adjoint_identity_false`: disproof of the sign error
  `(i T)† = i (T†)` in the block substitution `(S, i T)`.
- `Papers.arxiv_2602_14460.jordanShiftFinTwo_printed_corollary11_counterexample`: exact
  `Fin 2` evaluation on `J = ContinuousLinearMap.jordanShiftFinTwo` showing `9 / 16 > 1 / 2`
  for the printed Corollary `\label{11}` and `3 / 8 ≠ 1 / 2` for the printed square-zero
  corollary.
- `Papers.arxiv_2602_14460.errata_printed_corollary11_false`,
  `Papers.arxiv_2602_14460.errata_printed_sq_zero_corollary_false`: formal negations of both
  printed universal statements.
- `Papers.arxiv_2602_14460.norm_add_I_smul_integral_block_repaired`: repaired `(S, i T)`
  chain obtained by substituting `(S, i • T)` into Theorem `\label{10}`.
- `Papers.arxiv_2602_14460.norm_add_integral_block_realPart_imaginaryPart_repaired`,
  `Papers.arxiv_2602_14460.lowerBound_numericalRadius_integral_block_repaired`: repaired
  Cartesian chain and repaired Corollary `\label{11}`.
- `Papers.arxiv_2602_14460.integral_block_eq_integral_norm_of_sq_eq_zero_repaired`: repaired
  final square-zero corollary.
- `Papers.arxiv_2602_14460.diagOneIFinTwo_repaired_corollary11_strict_refinement`,
  `Papers.arxiv_2602_14460.jordanShiftFinTwo_repaired_sq_zero_witness`: non-degenerate `2 × 2`
  strict-refinement and square-zero equality witnesses for the repaired corollaries.

## Source correspondence

- `w_Integral_Block.tex`:
  - Section 1 (lines 121–125) and `\label{11}` (lines 431–467):
    `errata_block_adjoint_identity_false`, `jordanShiftFinTwo_printed_corollary11_counterexample`,
    `errata_printed_corollary11_false`, `norm_add_I_smul_integral_block_repaired`,
    `norm_add_integral_block_realPart_imaginaryPart_repaired`,
    `lowerBound_numericalRadius_integral_block_repaired`.
  - Final unnumbered Corollary (lines 470–479):
    `errata_printed_sq_zero_corollary_false`,
    `integral_block_eq_integral_norm_of_sq_eq_zero_repaired`,
    `jordanShiftFinTwo_repaired_sq_zero_witness`.

## Formalization Notes

See the declarations above and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2602_14460

open scoped InnerProduct InnerProductSpace ComplexConjugate ComplexStarModule

/-! ### Repaired Operator-Matrix Integral Bounds -/

section RepairedBounds

private lemma realPart_coe_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →L[ℂ] H) :
    (ℜ A : H →L[ℂ] H) = (1 / 2 : ℂ) • (A + A†) := by
  rw [realPart_apply_coe, ContinuousLinearMap.star_eq_adjoint, ← Complex.coe_smul]
  simp [one_div]

private lemma I_smul_imaginaryPart_coe_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) :
    Complex.I • (ℑ A : H →L[ℂ] H) = (1 / 2 : ℂ) • (A - A†) := by
  have hA : (ℜ A : H →L[ℂ] H) + Complex.I • (ℑ A : H →L[ℂ] H) = A :=
    realPart_add_I_smul_imaginaryPart A
  have hAstar : (ℜ A : H →L[ℂ] H) - Complex.I • (ℑ A : H →L[ℂ] H) = A† := by
    have hstar : star ((ℜ A : H →L[ℂ] H) + Complex.I • (ℑ A : H →L[ℂ] H)) = star A :=
      congrArg star hA
    simpa [ContinuousLinearMap.star_eq_adjoint, (ℜ A).2.star_eq, (ℑ A).2.star_eq,
      star_smul, Complex.star_def, sub_eq_add_neg] using hstar
  have hdiff : (2 : ℂ) • (Complex.I • (ℑ A : H →L[ℂ] H)) =
      ((ℜ A : H →L[ℂ] H) + Complex.I • (ℑ A : H →L[ℂ] H)) -
        ((ℜ A : H →L[ℂ] H) - Complex.I • (ℑ A : H →L[ℂ] H)) := by
    rw [two_smul]
    abel
  rw [hA, hAstar] at hdiff
  rw [← hdiff, smul_smul]
  norm_num

private lemma pair_I_upperRight_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (S T : H →L[ℂ] H) (t : ℝ) :
    (1 - t) • S + t • (Complex.I • T) = (1 - t) • S + (Complex.I * t) • T := by
  rw [← Complex.coe_smul t, smul_smul, mul_comm (t : ℂ) Complex.I]

private lemma pair_I_lowerLeft_repaired_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S T : H →L[ℂ] H) (t : ℝ) :
    t • (S†) + (1 - t) • ((Complex.I • T)†) =
      t • (S†) - (Complex.I * (1 - t)) • (T†) := by
  have hTadj : (Complex.I • T)† = (-Complex.I) • (T†) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, star_smul, ContinuousLinearMap.star_eq_adjoint,
      Complex.star_def, Complex.conj_I]
  rw [hTadj, ← Complex.coe_smul (1 - t), smul_smul, Complex.ofReal_sub, Complex.ofReal_one,
    mul_neg, mul_comm (1 - (t : ℂ)) Complex.I, neg_smul, ← sub_eq_add_neg]

private lemma cartesian_upperRight_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (t : ℝ) :
    (1 - t) • (ℜ A : H →L[ℂ] H) + t • (Complex.I • (ℑ A : H →L[ℂ] H)) =
      (1 - t) • (ℜ A : H →L[ℂ] H) + (Complex.I * t) • (ℑ A : H →L[ℂ] H) :=
  pair_I_upperRight_eq (ℜ A : H →L[ℂ] H) (ℑ A : H →L[ℂ] H) t

private lemma cartesian_lowerLeft_repaired_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) (t : ℝ) :
    t • ((ℜ A : H →L[ℂ] H)†) + (1 - t) • ((Complex.I • (ℑ A : H →L[ℂ] H))†) =
      t • (ℜ A : H →L[ℂ] H) - (Complex.I * (1 - t)) • (ℑ A : H →L[ℂ] H) := by
  rw [pair_I_lowerLeft_repaired_eq, (ℜ A).2.adjoint_eq, (ℑ A).2.adjoint_eq]

/-- **Repaired `(S, i • T)` block-operator integral chain**:
substituting `(S, i • T)` into `norm_add_add_abs_integral_sub_le_integral_add_le_norm_add`
(Theorem `\label{10}`) yields the lower-left block `t • S† - i (1 - t) • T†` and bounds
`‖S + i • T‖ + |∫ (ω - ‖·‖)| ≤ ∫ (ω + ‖·‖) ≤ ‖S‖ + ‖T‖`. -/
theorem norm_add_I_smul_integral_block_repaired {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (S T : H →L[ℂ] H) :
    ‖S + Complex.I • T‖ + |∫ t in (0 : ℝ)..1,
        ((ContinuousLinearMap.blockOp (0 : H →L[ℂ] H)
          ((1 - t) • S + (Complex.I * t) • T)
          (t • (S†) - (Complex.I * (1 - t)) • (T†)) 0).numericalRadius -
          ‖(1 - t) • S + (Complex.I * t) • T‖)| ≤
      ∫ t in (0 : ℝ)..1,
        ((ContinuousLinearMap.blockOp (0 : H →L[ℂ] H)
          ((1 - t) • S + (Complex.I * t) • T)
          (t • (S†) - (Complex.I * (1 - t)) • (T†)) 0).numericalRadius +
          ‖(1 - t) • S + (Complex.I * t) • T‖) ∧
      ∫ t in (0 : ℝ)..1,
        ((ContinuousLinearMap.blockOp (0 : H →L[ℂ] H)
          ((1 - t) • S + (Complex.I * t) • T)
          (t • (S†) - (Complex.I * (1 - t)) • (T†)) 0).numericalRadius +
          ‖(1 - t) • S + (Complex.I * t) • T‖) ≤
        ‖S‖ + ‖T‖ := by
  have hST := norm_add_add_abs_integral_sub_le_integral_add_le_norm_add S (Complex.I • T)
  have hnormT : ‖Complex.I • T‖ = ‖T‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  simpa only [hnormT, pair_I_upperRight_eq S T, pair_I_lowerLeft_repaired_eq S T] using hST

/-- **Repaired integral norm-and-block chain for the Cartesian decomposition**:
for any bounded linear operator `A` on a complete complex Hilbert space, substituting
`(ℜ A, ℑ A)` into `norm_add_I_smul_integral_block_repaired` yields `- i (1 - t) ℑ A` in the
lower-left block entry and bounds the sum by `‖ℜ A‖ + ‖ℑ A‖ ≤ 2 * A.numericalRadius`. -/
theorem norm_add_integral_block_realPart_imaginaryPart_repaired {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) :
    ‖A‖ + |∫ t in (0 : ℝ)..1,
        ((ContinuousLinearMap.blockOp (0 : H →L[ℂ] H)
          ((1 - t) • (ℜ A : H →L[ℂ] H) + (Complex.I * t) • (ℑ A : H →L[ℂ] H))
          (t • (ℜ A : H →L[ℂ] H) - (Complex.I * (1 - t)) • (ℑ A : H →L[ℂ] H)) 0).numericalRadius -
          ‖(1 - t) • (ℜ A : H →L[ℂ] H) + (Complex.I * t) • (ℑ A : H →L[ℂ] H)‖)| ≤
      ∫ t in (0 : ℝ)..1,
        ((ContinuousLinearMap.blockOp (0 : H →L[ℂ] H)
          ((1 - t) • (ℜ A : H →L[ℂ] H) + (Complex.I * t) • (ℑ A : H →L[ℂ] H))
          (t • (ℜ A : H →L[ℂ] H) - (Complex.I * (1 - t)) • (ℑ A : H →L[ℂ] H)) 0).numericalRadius +
          ‖(1 - t) • (ℜ A : H →L[ℂ] H) + (Complex.I * t) • (ℑ A : H →L[ℂ] H)‖) ∧
      ∫ t in (0 : ℝ)..1,
        ((ContinuousLinearMap.blockOp (0 : H →L[ℂ] H)
          ((1 - t) • (ℜ A : H →L[ℂ] H) + (Complex.I * t) • (ℑ A : H →L[ℂ] H))
          (t • (ℜ A : H →L[ℂ] H) - (Complex.I * (1 - t)) • (ℑ A : H →L[ℂ] H)) 0).numericalRadius +
          ‖(1 - t) • (ℜ A : H →L[ℂ] H) + (Complex.I * t) • (ℑ A : H →L[ℂ] H)‖) ≤
        ‖(ℜ A : H →L[ℂ] H)‖ + ‖(ℑ A : H →L[ℂ] H)‖ ∧
      ‖(ℜ A : H →L[ℂ] H)‖ + ‖(ℑ A : H →L[ℂ] H)‖ ≤ 2 * A.numericalRadius := by
  have hST := norm_add_I_smul_integral_block_repaired (ℜ A : H →L[ℂ] H) (ℑ A : H →L[ℂ] H)
  have hsum : (ℜ A : H →L[ℂ] H) + Complex.I • (ℑ A : H →L[ℂ] H) = A :=
    realPart_add_I_smul_imaginaryPart A
  rw [hsum, (ℜ A).2.adjoint_eq, (ℑ A).2.adjoint_eq] at hST
  have hre_le : ‖(ℜ A : H →L[ℂ] H)‖ ≤ A.numericalRadius := by
    have h := PaperLib.ContinuousLinearMap.norm_cartesianSlice_le_numericalRadius A 0
    simp only [PaperLib.ContinuousLinearMap.cartesianSlice_def, Real.cos_zero, Real.sin_zero,
      one_smul, zero_smul, add_zero] at h
    exact h
  have him_le : ‖(ℑ A : H →L[ℂ] H)‖ ≤ A.numericalRadius := by
    have h :=
      PaperLib.ContinuousLinearMap.norm_cartesianSlice_le_numericalRadius A (Real.pi / 2)
    simp only [PaperLib.ContinuousLinearMap.cartesianSlice_def, Real.cos_pi_div_two,
      Real.sin_pi_div_two, zero_smul, one_smul, zero_add] at h
    exact h
  exact ⟨hST.1, hST.2, by linarith⟩

/-- **Repaired integral lower bound for the numerical radius**:
for every bounded linear operator `A` on a complete complex Hilbert space,
`(1 / 2) * ‖A‖ + (1 / 2) * |∫ t in 0..1, (ω(M t) - ‖B t‖)| ≤ A.numericalRadius`,
where `B t = (1 - t) • ℜ A + i t • ℑ A` and `M t = blockOp 0 (B t) (t • ℜ A - i (1 - t) • ℑ A) 0`.
-/
theorem lowerBound_numericalRadius_integral_block_repaired {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) :
    (1 / 2 : ℝ) * ‖A‖ + (1 / 2 : ℝ) * |∫ t in (0 : ℝ)..1,
        ((ContinuousLinearMap.blockOp (0 : H →L[ℂ] H)
          ((1 - t) • (ℜ A : H →L[ℂ] H) + (Complex.I * t) • (ℑ A : H →L[ℂ] H))
          (t • (ℜ A : H →L[ℂ] H) - (Complex.I * (1 - t)) • (ℑ A : H →L[ℂ] H)) 0).numericalRadius -
          ‖(1 - t) • (ℜ A : H →L[ℂ] H) + (Complex.I * t) • (ℑ A : H →L[ℂ] H)‖)| ≤
      A.numericalRadius := by
  obtain ⟨h1, h2, h3⟩ := norm_add_integral_block_realPart_imaginaryPart_repaired A
  linarith

/-- **Repaired square-zero integral equality**:
if `A ^ 2 = 0` on a complete complex Hilbert space, then the integral of the numerical radius of
the corrected off-diagonal Cartesian block equals the integral of the upper-right norm. -/
theorem integral_block_eq_integral_norm_of_sq_eq_zero_repaired {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H}
    (hA : A ^ 2 = 0) :
    ∫ t in (0 : ℝ)..1,
        (ContinuousLinearMap.blockOp (0 : H →L[ℂ] H)
          ((1 - t) • (ℜ A : H →L[ℂ] H) + (Complex.I * t) • (ℑ A : H →L[ℂ] H))
          (t • (ℜ A : H →L[ℂ] H) - (Complex.I * (1 - t)) • (ℑ A : H →L[ℂ] H)) 0).numericalRadius =
      ∫ t in (0 : ℝ)..1, ‖(1 - t) • (ℜ A : H →L[ℂ] H) + (Complex.I * t) • (ℑ A : H →L[ℂ] H)‖ := by
  have hbound := lowerBound_numericalRadius_integral_block_repaired A
  have hnr : A.numericalRadius = ‖A‖ / 2 :=
    PaperLib.ContinuousLinearMap.numericalRadius_eq_half_opNorm_of_sq_eq_zero hA
  have habs_zero : |∫ t in (0 : ℝ)..1,
      ((ContinuousLinearMap.blockOp (0 : H →L[ℂ] H)
        ((1 - t) • (ℜ A : H →L[ℂ] H) + (Complex.I * t) • (ℑ A : H →L[ℂ] H))
        (t • (ℜ A : H →L[ℂ] H) - (Complex.I * (1 - t)) • (ℑ A : H →L[ℂ] H)) 0).numericalRadius -
        ‖(1 - t) • (ℜ A : H →L[ℂ] H) + (Complex.I * t) • (ℑ A : H →L[ℂ] H)‖)| = 0 := by
    have hnonneg : 0 ≤ |∫ t in (0 : ℝ)..1,
        ((ContinuousLinearMap.blockOp (0 : H →L[ℂ] H)
          ((1 - t) • (ℜ A : H →L[ℂ] H) + (Complex.I * t) • (ℑ A : H →L[ℂ] H))
          (t • (ℜ A : H →L[ℂ] H) - (Complex.I * (1 - t)) • (ℑ A : H →L[ℂ] H)) 0).numericalRadius -
          ‖(1 - t) • (ℜ A : H →L[ℂ] H) + (Complex.I * t) • (ℑ A : H →L[ℂ] H)‖)| :=
      abs_nonneg _
    linarith
  have hint_zero : (∫ t in (0 : ℝ)..1,
      ((ContinuousLinearMap.blockOp (0 : H →L[ℂ] H)
        ((1 - t) • (ℜ A : H →L[ℂ] H) + (Complex.I * t) • (ℑ A : H →L[ℂ] H))
        (t • (ℜ A : H →L[ℂ] H) - (Complex.I * (1 - t)) • (ℑ A : H →L[ℂ] H)) 0).numericalRadius -
        ‖(1 - t) • (ℜ A : H →L[ℂ] H) + (Complex.I * t) • (ℑ A : H →L[ℂ] H)‖)) = 0 :=
    abs_eq_zero.mp habs_zero
  let S : H →L[ℂ] H := (ℜ A : H →L[ℂ] H)
  let T : H →L[ℂ] H := Complex.I • (ℑ A : H →L[ℂ] H)
  have hf_int : IntervalIntegrable (fun t : ℝ ↦
      (ContinuousLinearMap.blockOp (0 : H →L[ℂ] H)
        ((1 - t) • (ℜ A : H →L[ℂ] H) + (Complex.I * t) • (ℑ A : H →L[ℂ] H))
        (t • (ℜ A : H →L[ℂ] H) - (Complex.I * (1 - t)) • (ℑ A : H →L[ℂ] H)) 0).numericalRadius)
      MeasureTheory.volume 0 1 := by
    have hM_eq : (fun t : ℝ ↦
        (ContinuousLinearMap.blockOp (0 : H →L[ℂ] H)
          ((1 - t) • (ℜ A : H →L[ℂ] H) + (Complex.I * t) • (ℑ A : H →L[ℂ] H))
          (t • (ℜ A : H →L[ℂ] H) - (Complex.I * (1 - t)) • (ℑ A : H →L[ℂ] H)) 0).numericalRadius) =
        fun t : ℝ ↦
          (ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) ((1 - t) • S + t • T)
            (t • (S†) + (1 - t) • (T†)) 0).numericalRadius := funext fun t ↦ by
      rw [cartesian_upperRight_eq A t, cartesian_lowerLeft_repaired_eq A t]
    rw [hM_eq]
    exact intervalIntegrable_numericalRadius_blockOp_convex S T 0 1
  have hg_int : IntervalIntegrable (fun t : ℝ ↦
      ‖(1 - t) • (ℜ A : H →L[ℂ] H) + (Complex.I * t) • (ℑ A : H →L[ℂ] H)‖)
      MeasureTheory.volume 0 1 := by
    have h12 : (fun t : ℝ ↦ ‖(1 - t) • (ℜ A : H →L[ℂ] H) + (Complex.I * t) • (ℑ A : H →L[ℂ] H)‖) =
        fun t : ℝ ↦ ‖(1 - t) • S + t • T‖ := funext fun t ↦ by
      rw [cartesian_upperRight_eq A t]
    rw [h12]
    exact intervalIntegrable_norm_convex S T 0 1
  rw [intervalIntegral.integral_sub hf_int hg_int] at hint_zero
  exact sub_eq_zero.mp hint_zero

end RepairedBounds

/-! ### Shared `Fin 2` Helpers and Integral Identities -/

section FinTwoHelpers

private noncomputable def e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
private noncomputable def e1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1

private lemma e0_ofLp_0 : e0.ofLp 0 = 1 := by simp [e0]
private lemma e0_ofLp_1 : e0.ofLp 1 = 0 := by simp [e0]
private lemma e1_ofLp_0 : e1.ofLp 0 = 0 := by simp [e1]
private lemma e1_ofLp_1 : e1.ofLp 1 = 1 := by simp [e1]

private lemma norm_e0 : ‖e0‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 0

private lemma norm_e1 : ‖e1‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 1

private lemma inner_e0_apply (x : EuclideanSpace ℂ (Fin 2)) : ⟪e0, x⟫_ℂ = x.ofLp 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [e0]

private lemma inner_e1_apply (x : EuclideanSpace ℂ (Fin 2)) : ⟪e1, x⟫_ℂ = x.ofLp 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [e1]

private lemma inner_finTwo (a b : EuclideanSpace ℂ (Fin 2)) :
    ⟪a, b⟫_ℂ = conj (a.ofLp 0) * b.ofLp 0 + conj (a.ofLp 1) * b.ofLp 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [starRingEnd_apply, Pi.star_apply]; ring

private lemma norm_sq_finTwo (x : EuclideanSpace ℂ (Fin 2)) :
    ‖x‖ ^ 2 = ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

private lemma norm_sq_prod_finTwo
    (z : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))) :
    ‖z‖ ^ 2 =
      ‖z.fst.ofLp 0‖ ^ 2 + ‖z.fst.ofLp 1‖ ^ 2 + ‖z.snd.ofLp 0‖ ^ 2 + ‖z.snd.ofLp 1‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, norm_sq_finTwo z.fst, norm_sq_finTwo z.snd]
  ring

private lemma unit_half_pair_norm (u v : EuclideanSpace ℂ (Fin 2)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖((1 / Real.sqrt 2 : ℝ) : ℂ) • WithLp.toLp 2 (u, v)‖ = 1 := by
  have hsq : ‖((1 / Real.sqrt 2 : ℝ) : ℂ) • WithLp.toLp 2 (u, v)‖ ^ 2 = 1 := by
    rw [norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg 2)),
      mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, hu, hv]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [hsq, one_pow])

private lemma integral_id_zero_one : (∫ t in (0 : ℝ)..1, t) = 1 / 2 := by
  have hsymm : (∫ t in (0 : ℝ)..1, (1 - t)) = ∫ t in (0 : ℝ)..1, t := by
    simpa only [sub_self, sub_zero] using
      intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t) 1 (a := 0) (b := 1)
  have h1 : IntervalIntegrable (fun t : ℝ ↦ 1 - t) MeasureTheory.volume 0 1 :=
    (continuous_const.sub continuous_id).intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun t : ℝ ↦ t) MeasureTheory.volume 0 1 :=
    continuous_id.intervalIntegrable 0 1
  have hsum : (∫ t in (0 : ℝ)..1, (1 - t)) + (∫ t in (0 : ℝ)..1, t) = 1 := by
    rw [← intervalIntegral.integral_add h1 h2]
    simp
  linarith

private lemma integral_max_sub_id_zero_one :
    (∫ t in (0 : ℝ)..1, max (1 - t) t) = 3 / 4 := by
  have hid_half : (∫ t in (0 : ℝ)..(1 / 2), t) = 1 / 8 := by
    have hcomp := intervalIntegral.smul_integral_comp_mul_left (f := fun u : ℝ ↦ u)
      (a := 0) (b := 1 / 2) 2
    have hmul : (∫ t in (0 : ℝ)..(1 / 2), 2 * t) = 2 * ∫ t in (0 : ℝ)..(1 / 2), t :=
      intervalIntegral.integral_const_mul 2 (fun t : ℝ ↦ t)
    norm_num [hmul, integral_id_zero_one] at hcomp
    linarith
  have hleft : (∫ t in (0 : ℝ)..(1 / 2), max (1 - t) t) = 3 / 8 := by
    have hcongr : (∫ t in (0 : ℝ)..(1 / 2), max (1 - t) t) =
        ∫ t in (0 : ℝ)..(1 / 2), (1 - t) := by
      refine intervalIntegral.integral_congr ?_
      rw [Set.uIcc_of_le (by norm_num)]
      intro t ht
      exact max_eq_left (by linarith [ht.2])
    have hc1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) MeasureTheory.volume 0 (1 / 2) :=
      intervalIntegrable_const
    have hct : IntervalIntegrable (fun t : ℝ ↦ t) MeasureTheory.volume 0 (1 / 2) :=
      continuous_id.intervalIntegrable 0 (1 / 2)
    rw [hcongr, intervalIntegral.integral_sub hc1 hct, intervalIntegral.integral_const, hid_half]
    norm_num
  have hright : (∫ t in (1 / 2 : ℝ)..1, max (1 - t) t) = 3 / 8 := by
    have hsymm := intervalIntegral.integral_comp_sub_left
      (fun t : ℝ ↦ max (1 - t) t) 1 (a := 1 / 2) (b := 1)
    simp only [sub_sub_cancel, sub_self] at hsymm
    norm_num at hsymm
    have hcomm : (fun x : ℝ ↦ max x (1 - x)) = fun x : ℝ ↦ max (1 - x) x :=
      funext fun x ↦ max_comm x (1 - x)
    rw [hcomm] at hsymm
    rw [hsymm, hleft]
  have hcont : Continuous (fun t : ℝ ↦ max (1 - t) t) :=
    (continuous_const.sub continuous_id).max continuous_id
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable (1 / 2) 1), hleft, hright]
  norm_num

end FinTwoHelpers

/-! ### `Fin 2` Counterexamples to the Printed Corollaries -/

section FinTwoErrata

private lemma jordanShiftFinTwo_apply (x : EuclideanSpace ℂ (Fin 2)) :
    ContinuousLinearMap.jordanShiftFinTwo x = x.ofLp 1 • e0 := by
  rw [ContinuousLinearMap.jordanShiftFinTwo_def, InnerProductSpace.rankOne_apply]
  exact congrArg (· • e0) (inner_e1_apply x)

private lemma jordanShiftFinTwo_adjoint_apply (x : EuclideanSpace ℂ (Fin 2)) :
    (ContinuousLinearMap.jordanShiftFinTwo†) x = x.ofLp 0 • e1 := by
  rw [ContinuousLinearMap.jordanShiftFinTwo_def, InnerProductSpace.adjoint_rankOne,
    InnerProductSpace.rankOne_apply]
  exact congrArg (· • e1) (inner_e0_apply x)

private noncomputable def jordanB (t : ℝ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (1 - t) • (ℜ ContinuousLinearMap.jordanShiftFinTwo :
      EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
    (Complex.I * t) • (ℑ ContinuousLinearMap.jordanShiftFinTwo :
      EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))

private noncomputable def jordanCerr (t : ℝ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  t • (ℜ ContinuousLinearMap.jordanShiftFinTwo :
      EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
    (Complex.I * (1 - t)) • (ℑ ContinuousLinearMap.jordanShiftFinTwo :
      EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))

private noncomputable def jordanMerr (t : ℝ) :
    WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) →L[ℂ]
      WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) :=
  ContinuousLinearMap.blockOp 0 (jordanB t) (jordanCerr t) 0

private lemma jordanB_eq (t : ℝ) :
    jordanB t =
      (1 / 2 : ℂ) • ContinuousLinearMap.jordanShiftFinTwo +
        (((1 - 2 * t) / 2 : ℝ) : ℂ) • (ContinuousLinearMap.jordanShiftFinTwo†) := by
  let J := ContinuousLinearMap.jordanShiftFinTwo
  have h1 : (ℜ J : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      (1 / 2 : ℂ) • (J + J†) := realPart_coe_eq J
  have h2 : Complex.I • (ℑ J : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      (1 / 2 : ℂ) • (J - J†) := I_smul_imaginaryPart_coe_eq J
  dsimp only [jordanB]
  rw [← Complex.coe_smul (1 - t), h1,
    show (Complex.I * (t : ℂ)) • (ℑ J : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      (t : ℂ) • (Complex.I • (ℑ J : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) by
      rw [smul_smul, mul_comm],
    h2]
  have hc1 : ((1 - t : ℝ) : ℂ) * (1 / 2 : ℂ) + (t : ℂ) * (1 / 2 : ℂ) = 1 / 2 := by
    push_cast; ring
  have hc2 : ((1 - t : ℝ) : ℂ) * (1 / 2 : ℂ) - (t : ℂ) * (1 / 2 : ℂ) =
      (((1 - 2 * t) / 2 : ℝ) : ℂ) := by
    push_cast; ring
  calc ((1 - t : ℝ) : ℂ) • ((1 / 2 : ℂ) • (J + J†)) + (t : ℂ) • ((1 / 2 : ℂ) • (J - J†))
      = (((1 - t : ℝ) : ℂ) * (1 / 2 : ℂ)) • J + (((1 - t : ℝ) : ℂ) * (1 / 2 : ℂ)) • (J†) +
          (((t : ℂ) * (1 / 2 : ℂ)) • J - ((t : ℂ) * (1 / 2 : ℂ)) • (J†)) := by
        simp only [smul_add, smul_sub, smul_smul]
    _ = (((1 - t : ℝ) : ℂ) * (1 / 2 : ℂ) + (t : ℂ) * (1 / 2 : ℂ)) • J +
          (((1 - t : ℝ) : ℂ) * (1 / 2 : ℂ) - (t : ℂ) * (1 / 2 : ℂ)) • (J†) := by
        rw [add_smul, sub_smul]; abel
    _ = (1 / 2 : ℂ) • J + (((1 - 2 * t) / 2 : ℝ) : ℂ) • (J†) := by rw [hc1, hc2]

private lemma jordanCerr_eq (t : ℝ) :
    jordanCerr t =
      (1 / 2 : ℂ) • ContinuousLinearMap.jordanShiftFinTwo +
        (((2 * t - 1) / 2 : ℝ) : ℂ) • (ContinuousLinearMap.jordanShiftFinTwo†) := by
  let J := ContinuousLinearMap.jordanShiftFinTwo
  have h1 : (ℜ J : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      (1 / 2 : ℂ) • (J + J†) := realPart_coe_eq J
  have h2 : Complex.I • (ℑ J : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      (1 / 2 : ℂ) • (J - J†) := I_smul_imaginaryPart_coe_eq J
  dsimp only [jordanCerr]
  rw [← Complex.coe_smul t, h1,
    show (Complex.I * (1 - (t : ℂ))) •
        (ℑ J : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      (1 - (t : ℂ)) • (Complex.I •
        (ℑ J : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) by
      rw [smul_smul, mul_comm],
    h2]
  have hc1 : (t : ℂ) * (1 / 2 : ℂ) + (1 - (t : ℂ)) * (1 / 2 : ℂ) = 1 / 2 := by ring
  have hc2 : (t : ℂ) * (1 / 2 : ℂ) - (1 - (t : ℂ)) * (1 / 2 : ℂ) =
      (((2 * t - 1) / 2 : ℝ) : ℂ) := by
    push_cast; ring
  calc (t : ℂ) • ((1 / 2 : ℂ) • (J + J†)) + (1 - (t : ℂ)) • ((1 / 2 : ℂ) • (J - J†))
      = ((t : ℂ) * (1 / 2 : ℂ)) • J + ((t : ℂ) * (1 / 2 : ℂ)) • (J†) +
          (((1 - (t : ℂ)) * (1 / 2 : ℂ)) • J - ((1 - (t : ℂ)) * (1 / 2 : ℂ)) • (J†)) := by
        simp only [smul_add, smul_sub, smul_smul]
    _ = ((t : ℂ) * (1 / 2 : ℂ) + (1 - (t : ℂ)) * (1 / 2 : ℂ)) • J +
          ((t : ℂ) * (1 / 2 : ℂ) - (1 - (t : ℂ)) * (1 / 2 : ℂ)) • (J†) := by
        rw [add_smul, sub_smul]; abel
    _ = (1 / 2 : ℂ) • J + (((2 * t - 1) / 2 : ℝ) : ℂ) • (J†) := by rw [hc1, hc2]

private lemma jordanB_apply_coord (t : ℝ) (x : EuclideanSpace ℂ (Fin 2)) :
    (jordanB t x).ofLp 0 = (1 / 2 : ℂ) * x.ofLp 1 ∧
      (jordanB t x).ofLp 1 = (((1 - 2 * t) / 2 : ℝ) : ℂ) * x.ofLp 0 := by
  rw [jordanB_eq t, add_apply, smul_apply, smul_apply,
    jordanShiftFinTwo_apply, jordanShiftFinTwo_adjoint_apply, smul_smul, smul_smul]
  constructor
  · simp [e0_ofLp_0, e1_ofLp_0]
  · simp [e0_ofLp_1, e1_ofLp_1]

private lemma jordanCerr_apply_coord (t : ℝ) (x : EuclideanSpace ℂ (Fin 2)) :
    (jordanCerr t x).ofLp 0 = (1 / 2 : ℂ) * x.ofLp 1 ∧
      (jordanCerr t x).ofLp 1 = (((2 * t - 1) / 2 : ℝ) : ℂ) * x.ofLp 0 := by
  rw [jordanCerr_eq t, add_apply, smul_apply, smul_apply,
    jordanShiftFinTwo_apply, jordanShiftFinTwo_adjoint_apply, smul_smul, smul_smul]
  constructor
  · simp [e0_ofLp_0, e1_ofLp_0]
  · simp [e0_ofLp_1, e1_ofLp_1]

private lemma norm_jordanB {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖jordanB t‖ = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound (jordanB t) (by norm_num) fun x ↦ ?_
    have hsq : ‖jordanB t x‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖x‖) ^ 2 := by
      have h01 := jordanB_apply_coord t x
      rw [norm_sq_finTwo, h01.1, h01.2, norm_mul, norm_mul,
        show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, Complex.norm_real, Real.norm_eq_abs, mul_pow,
        mul_pow, mul_pow, norm_sq_finTwo]
      have hcoef : |(1 - 2 * t) / 2| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        rw [sq_abs]
        have hlo : -1 ≤ 1 - 2 * t := by linarith [ht.2]
        have hhi : 1 - 2 * t ≤ 1 := by linarith [ht.1]
        nlinarith
      have hn0 := sq_nonneg ‖x.ofLp 0‖
      have hn1 := sq_nonneg ‖x.ofLp 1‖
      nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp hsq
  · have hle := (jordanB t).le_opNorm e1
    have h01 := jordanB_apply_coord t e1
    have hnorm_be1 : ‖jordanB t e1‖ = 1 / 2 := by
      have hsq : ‖jordanB t e1‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
        rw [norm_sq_finTwo, h01.1, h01.2, e1_ofLp_1, e1_ofLp_0]
        norm_num
      exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    rwa [hnorm_be1, norm_e1, mul_one] at hle

private lemma inner_jordanMerr_apply (t : ℝ)
    (z : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))) :
    ⟪z, jordanMerr t z⟫_ℂ =
      ((1 / 2 : ℂ) * (conj (z.fst.ofLp 0) * z.snd.ofLp 1) +
        (((2 * t - 1) / 2 : ℝ) : ℂ) * (conj (z.snd.ofLp 1) * z.fst.ofLp 0)) +
      ((((1 - 2 * t) / 2 : ℝ) : ℂ) * (conj (z.fst.ofLp 1) * z.snd.ofLp 0) +
        (1 / 2 : ℂ) * (conj (z.snd.ofLp 0) * z.fst.ofLp 1)) := by
  dsimp only [jordanMerr]
  rw [ContinuousLinearMap.inner_blockOp_apply]
  simp only [zero_apply, inner_zero_right, zero_add, add_zero]
  rw [inner_finTwo z.fst (jordanB t z.snd), inner_finTwo z.snd (jordanCerr t z.fst)]
  have hb := jordanB_apply_coord t z.snd
  have hc := jordanCerr_apply_coord t z.fst
  rw [hb.1, hb.2, hc.1, hc.2]
  ring

private lemma numericalRadius_jordanMerr (t : ℝ) :
    (jordanMerr t).numericalRadius = (1 + |2 * t - 1|) / 4 := by
  refine le_antisymm ?_ ?_
  · rw [ContinuousLinearMap.numericalRadius_le_iff (by positivity)]
    intro z hz
    rw [inner_jordanMerr_apply]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have hc1 : ‖(((2 * t - 1) / 2 : ℝ) : ℂ)‖ = |2 * t - 1| / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    have hc2 : ‖(((1 - 2 * t) / 2 : ℝ) : ℂ)‖ = |2 * t - 1| / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, show |(2 : ℝ)| = 2 by norm_num,
        abs_sub_comm 1 (2 * t)]
    have hp1 : ‖(1 / 2 : ℂ) * (conj (z.fst.ofLp 0) * z.snd.ofLp 1) +
          (((2 * t - 1) / 2 : ℝ) : ℂ) * (conj (z.snd.ofLp 1) * z.fst.ofLp 0)‖ ≤
        ((1 + |2 * t - 1|) / 2) * (‖z.fst.ofLp 0‖ * ‖z.snd.ofLp 1‖) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, norm_mul, hhalf, hc1, RCLike.norm_conj, RCLike.norm_conj]
      nlinarith
    have hp2 : ‖(((1 - 2 * t) / 2 : ℝ) : ℂ) * (conj (z.fst.ofLp 1) * z.snd.ofLp 0) +
          (1 / 2 : ℂ) * (conj (z.snd.ofLp 0) * z.fst.ofLp 1)‖ ≤
        ((1 + |2 * t - 1|) / 2) * (‖z.fst.ofLp 1‖ * ‖z.snd.ofLp 0‖) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, norm_mul, hhalf, hc2, RCLike.norm_conj, RCLike.norm_conj]
      nlinarith
    have hsum_sq : ‖z.fst.ofLp 0‖ ^ 2 + ‖z.fst.ofLp 1‖ ^ 2 +
        ‖z.snd.ofLp 0‖ ^ 2 + ‖z.snd.ofLp 1‖ ^ 2 = 1 := by
      rw [← norm_sq_prod_finTwo z, hz, one_pow]
    have ham : ‖z.fst.ofLp 0‖ * ‖z.snd.ofLp 1‖ + ‖z.fst.ofLp 1‖ * ‖z.snd.ofLp 0‖ ≤ 1 / 2 := by
      nlinarith [sq_nonneg (‖z.fst.ofLp 0‖ - ‖z.snd.ofLp 1‖),
        sq_nonneg (‖z.fst.ofLp 1‖ - ‖z.snd.ofLp 0‖)]
    calc ‖((1 / 2 : ℂ) * (conj (z.fst.ofLp 0) * z.snd.ofLp 1) +
            (((2 * t - 1) / 2 : ℝ) : ℂ) * (conj (z.snd.ofLp 1) * z.fst.ofLp 0)) +
          ((((1 - 2 * t) / 2 : ℝ) : ℂ) * (conj (z.fst.ofLp 1) * z.snd.ofLp 0) +
            (1 / 2 : ℂ) * (conj (z.snd.ofLp 0) * z.fst.ofLp 1))‖
        ≤ ‖(1 / 2 : ℂ) * (conj (z.fst.ofLp 0) * z.snd.ofLp 1) +
            (((2 * t - 1) / 2 : ℝ) : ℂ) * (conj (z.snd.ofLp 1) * z.fst.ofLp 0)‖ +
          ‖(((1 - 2 * t) / 2 : ℝ) : ℂ) * (conj (z.fst.ofLp 1) * z.snd.ofLp 0) +
            (1 / 2 : ℂ) * (conj (z.snd.ofLp 0) * z.fst.ofLp 1)‖ := norm_add_le _ _
      _ ≤ ((1 + |2 * t - 1|) / 2) * (‖z.fst.ofLp 0‖ * ‖z.snd.ofLp 1‖) +
          ((1 + |2 * t - 1|) / 2) * (‖z.fst.ofLp 1‖ * ‖z.snd.ofLp 0‖) := add_le_add hp1 hp2
      _ = ((1 + |2 * t - 1|) / 2) *
          (‖z.fst.ofLp 0‖ * ‖z.snd.ofLp 1‖ + ‖z.fst.ofLp 1‖ * ‖z.snd.ofLp 0‖) := by ring
      _ ≤ ((1 + |2 * t - 1|) / 2) * (1 / 2) :=
          mul_le_mul_of_nonneg_left ham (by positivity)
      _ = (1 + |2 * t - 1|) / 4 := by ring
  · have hcoef_sq : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 / 2 := by
      rw [← Complex.ofReal_mul, ← sq, div_pow, one_pow, Real.sq_sqrt zero_le_two]
      push_cast; ring
    rcases le_total (1 / 2 : ℝ) t with ht_ge | ht_le
    · let z₁ : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) :=
        ((1 / Real.sqrt 2 : ℝ) : ℂ) • WithLp.toLp 2 (e0, e1)
      have hz₁ : ‖z₁‖ = 1 := unit_half_pair_norm e0 e1 norm_e0 norm_e1
      have hinner₁ : ⟪z₁, jordanMerr t z₁⟫_ℂ = ((t / 2 : ℝ) : ℂ) := by
        rw [inner_jordanMerr_apply]
        simp only [z₁, WithLp.smul_fst, WithLp.smul_snd, WithLp.toLp_fst, WithLp.toLp_snd,
          PiLp.smul_apply, smul_eq_mul, e0_ofLp_0, e0_ofLp_1, e1_ofLp_0, e1_ofLp_1, mul_one,
          mul_zero, map_zero, add_zero, Complex.conj_ofReal]
        have hc := hcoef_sq
        push_cast at hc ⊢
        linear_combination (1 / 2 + (2 * (t : ℂ) - 1) / 2) * hc
      have hbound := (jordanMerr t).norm_inner_apply_self_le_numericalRadius z₁
      rw [hz₁, one_pow, mul_one, hinner₁, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        at hbound
      have habs : |2 * t - 1| = 2 * t - 1 := abs_of_nonneg (by linarith)
      linarith
    · let z₂ : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) :=
        ((1 / Real.sqrt 2 : ℝ) : ℂ) • WithLp.toLp 2 (e1, e0)
      have hz₂ : ‖z₂‖ = 1 := unit_half_pair_norm e1 e0 norm_e1 norm_e0
      have hinner₂ : ⟪z₂, jordanMerr t z₂⟫_ℂ = (((1 - t) / 2 : ℝ) : ℂ) := by
        rw [inner_jordanMerr_apply]
        simp only [z₂, WithLp.smul_fst, WithLp.smul_snd, WithLp.toLp_fst, WithLp.toLp_snd,
          PiLp.smul_apply, smul_eq_mul, e0_ofLp_0, e0_ofLp_1, e1_ofLp_0, e1_ofLp_1, mul_one,
          mul_zero, map_zero, add_zero, zero_add, Complex.conj_ofReal]
        have hc := hcoef_sq
        push_cast at hc ⊢
        linear_combination ((1 - 2 * (t : ℂ)) / 2 + 1 / 2) * hc
      have hbound := (jordanMerr t).norm_inner_apply_self_le_numericalRadius z₂
      rw [hz₂, one_pow, mul_one, hinner₂, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        at hbound
      have habs : |2 * t - 1| = 1 - 2 * t := by
        rw [abs_sub_comm]
        exact abs_of_nonneg (by linarith)
      linarith

private lemma integral_jordanMerr_zero_one :
    (∫ t in (0 : ℝ)..1, (jordanMerr t).numericalRadius) = 3 / 8 := by
  have hpoint : ∀ t : ℝ, (jordanMerr t).numericalRadius = max (1 - t) t / 2 := fun t ↦ by
    rw [numericalRadius_jordanMerr t]
    rcases le_total t (1 / 2) with h | h
    · rw [max_eq_left (by linarith), abs_sub_comm (2 * t) 1, abs_of_nonneg (by linarith)]
      ring
    · rw [max_eq_right (by linarith), abs_of_nonneg (by linarith)]
      ring
  simp_rw [hpoint, intervalIntegral.integral_div, integral_max_sub_id_zero_one]
  norm_num

private lemma integral_jordanB_zero_one :
    (∫ t in (0 : ℝ)..1, ‖jordanB t‖) = 1 / 2 := by
  have hcongr : (∫ t in (0 : ℝ)..1, ‖jordanB t‖) = ∫ _ in (0 : ℝ)..1, (1 / 2 : ℝ) := by
    refine intervalIntegral.integral_congr ?_
    rw [Set.uIcc_of_le zero_le_one]
    exact fun t ht ↦ norm_jordanB ht
  rw [hcongr]
  simp

/-- **Disproof of the erroneous adjoint-of-`i T` identity in the printed Cartesian substitution**:
for `S = ℜ J` and `T = ℑ J` (`J = ContinuousLinearMap.jordanShiftFinTwo`) at `t = 0`, the printed
lower-left block `t • (S†) + (i * (1 - t)) • (T†)` fails to equal
`t • (S†) + (1 - t) • ((i • T)†)` because `(i • T)† = -i • (T†)`. -/
theorem errata_block_adjoint_identity_false :
    ¬ (∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (S T : H →L[ℂ] H) {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 →
        t • (S†) + (Complex.I * (1 - t)) • (T†) = t • (S†) + (1 - t) • ((Complex.I • T)†)) := by
  intro hall
  let J := ContinuousLinearMap.jordanShiftFinTwo
  have h0 := hall (ℜ J : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
    (ℑ J : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
    (t := 0) (Set.left_mem_Icc.mpr zero_le_one)
  have hadj : (Complex.I • (ℑ J : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))† =
      (-Complex.I) • (ℑ J : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, star_smul, ContinuousLinearMap.star_eq_adjoint,
      (ℑ J).2.adjoint_eq, Complex.star_def, Complex.conj_I]
  rw [zero_smul, zero_add, sub_zero, one_smul, hadj, (ℑ J).2.adjoint_eq] at h0
  have hdiff : (2 : ℂ) • (Complex.I • (ℑ J : EuclideanSpace ℂ (Fin 2) →L[ℂ]
      EuclideanSpace ℂ (Fin 2))) = 0 := by
    simp only [Complex.ofReal_zero, sub_zero, mul_one, zero_add, neg_smul] at h0
    rw [two_smul]
    conv_lhs => rhs; rw [h0]
    abel
  have heval := congrArg (fun M : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
    (M e1).ofLp 0) hdiff
  have him : Complex.I • (ℑ J : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      (1 / 2 : ℂ) • (J - J†) := I_smul_imaginaryPart_coe_eq J
  rw [him, smul_apply, smul_apply, sub_apply, jordanShiftFinTwo_apply,
    jordanShiftFinTwo_adjoint_apply, e1_ofLp_1, e1_ofLp_0, one_smul, zero_smul, sub_zero,
    PiLp.smul_apply, PiLp.smul_apply, e0_ofLp_0, smul_eq_mul, smul_eq_mul, mul_one,
    zero_apply, PiLp.zero_apply] at heval
  norm_num at heval

/-- **Concrete `Fin 2` counterexample on `J = ContinuousLinearMap.jordanShiftFinTwo`**:
`J ^ 2 = 0`, `‖J‖ = 1`, `J.numericalRadius = 1 / 2`, while the printed off-diagonal block
integral evaluates to `3 / 8` and the upper-right norm integral evaluates to `1 / 2`, making the
printed lower bound equal `9 / 16 > 1 / 2 = J.numericalRadius` and refuting both the printed
lower-bound corollary and the printed square-zero integral equality. -/
theorem jordanShiftFinTwo_printed_corollary11_counterexample :
    let J := ContinuousLinearMap.jordanShiftFinTwo
    J ^ 2 = 0 ∧
      ‖J‖ = 1 ∧
      J.numericalRadius = 1 / 2 ∧
      (∫ t in (0 : ℝ)..1,
        (ContinuousLinearMap.blockOp (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
          ((1 - t) • (ℜ J : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
            (Complex.I * t) • (ℑ J : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
          (t • (ℜ J : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
            (Complex.I * (1 - t)) •
              (ℑ J : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) 0).numericalRadius) =
        3 / 8 ∧
      (∫ t in (0 : ℝ)..1,
        ‖(1 - t) • (ℜ J : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
          (Complex.I * t) • (ℑ J : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖) =
        1 / 2 ∧
      (1 / 2 : ℝ) * ‖J‖ + (1 / 2 : ℝ) * |∫ t in (0 : ℝ)..1,
        ((ContinuousLinearMap.blockOp (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
          ((1 - t) • (ℜ J : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
            (Complex.I * t) • (ℑ J : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
          (t • (ℜ J : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
            (Complex.I * (1 - t)) •
              (ℑ J : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) 0).numericalRadius -
          ‖(1 - t) • (ℜ J : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
            (Complex.I * t) •
              (ℑ J : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖)| = 9 / 16 ∧
      J.numericalRadius < (1 / 2 : ℝ) * ‖J‖ + (1 / 2 : ℝ) * |∫ t in (0 : ℝ)..1,
        ((ContinuousLinearMap.blockOp (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
          ((1 - t) • (ℜ J : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
            (Complex.I * t) • (ℑ J : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
          (t • (ℜ J : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
            (Complex.I * (1 - t)) •
              (ℑ J : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) 0).numericalRadius -
          ‖(1 - t) • (ℜ J : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
            (Complex.I * t) •
              (ℑ J : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖)| := by
  intro J
  have hsq : J ^ 2 = 0 := PaperLib.ContinuousLinearMap.jordanShiftFinTwo_sq_eq_zero.1
  have hnorm : ‖J‖ = 1 := ContinuousLinearMap.norm_jordanShiftFinTwo
  have hnr : J.numericalRadius = 1 / 2 := ContinuousLinearMap.numericalRadius_jordanShiftFinTwo
  have hM : (∫ t in (0 : ℝ)..1, (jordanMerr t).numericalRadius) = 3 / 8 :=
    integral_jordanMerr_zero_one
  have hB : (∫ t in (0 : ℝ)..1, ‖jordanB t‖) = 1 / 2 :=
    integral_jordanB_zero_one
  let N₀ := ContinuousLinearMap.blockOp 0
    (ℜ J : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
    (Complex.I • (ℑ J : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) 0
  let N₁ := ContinuousLinearMap.blockOp 0
    (Complex.I • (ℑ J : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
    (ℜ J : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) 0
  have hf_eq : (fun t : ℝ ↦ (jordanMerr t).numericalRadius) =
      fun t : ℝ ↦ ((1 - t) • N₀ + t • N₁).numericalRadius := funext fun t ↦ by
    congr 1
    dsimp only [jordanMerr, N₀, N₁]
    conv_rhs =>
      rw [← Complex.coe_smul (1 - t), ← Complex.coe_smul t,
        ← ContinuousLinearMap.blockOp_smul, ← ContinuousLinearMap.blockOp_smul,
        ← ContinuousLinearMap.blockOp_add]
    simp only [smul_zero, add_zero, Complex.coe_smul, jordanB, jordanCerr]
    congr 1
    · rw [← Complex.coe_smul t, smul_smul, mul_comm (t : ℂ) Complex.I]
    · rw [← Complex.coe_smul (1 - t), smul_smul, mul_comm ((1 - t : ℝ) : ℂ) Complex.I,
        Complex.ofReal_sub, Complex.ofReal_one, add_comm]
  have hf_int : IntervalIntegrable (fun t : ℝ ↦ (jordanMerr t).numericalRadius)
      MeasureTheory.volume 0 1 := by
    rw [hf_eq]
    exact intervalIntegrable_numericalRadius_convex N₀ N₁ 0 1
  have hg_int : IntervalIntegrable (fun t : ℝ ↦ ‖jordanB t‖) MeasureTheory.volume 0 1 := by
    have hbg : (fun t : ℝ ↦ ‖jordanB t‖) = fun t : ℝ ↦
        ‖(1 - t) • (ℜ J : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
          t • (Complex.I • (ℑ J : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))‖ :=
      funext fun t ↦ by rw [cartesian_upperRight_eq J t]; rfl
    rw [hbg]
    exact intervalIntegrable_norm_convex _ _ 0 1
  have hlhs : (1 / 2 : ℝ) * ‖J‖ +
      (1 / 2 : ℝ) * |∫ t in (0 : ℝ)..1, ((jordanMerr t).numericalRadius - ‖jordanB t‖)| =
      9 / 16 := by
    rw [intervalIntegral.integral_sub hf_int hg_int, hM, hB, hnorm]
    norm_num
  refine ⟨hsq, hnorm, hnr, hM, hB, hlhs, ?_⟩
  change J.numericalRadius < (1 / 2 : ℝ) * ‖J‖ +
    (1 / 2 : ℝ) * |∫ t in (0 : ℝ)..1, ((jordanMerr t).numericalRadius - ‖jordanB t‖)|
  rw [hlhs, hnr]
  norm_num

/-- **Disproof of the printed numerical-radius lower-bound corollary**:
there exists a bounded linear operator (namely `ContinuousLinearMap.jordanShiftFinTwo` on
`EuclideanSpace ℂ (Fin 2)`) violating the printed inequality with `+ i (1 - t) • ℑ A` in the
lower-left block. -/
theorem errata_printed_corollary11_false :
    ¬ (∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (A : H →L[ℂ] H),
        (1 / 2 : ℝ) * ‖A‖ + (1 / 2 : ℝ) * |∫ t in (0 : ℝ)..1,
          ((ContinuousLinearMap.blockOp (0 : H →L[ℂ] H)
            ((1 - t) • (ℜ A : H →L[ℂ] H) + (Complex.I * t) • (ℑ A : H →L[ℂ] H))
            (t • (ℜ A : H →L[ℂ] H) + (Complex.I * (1 - t)) • (ℑ A : H →L[ℂ] H)) 0).numericalRadius -
            ‖(1 - t) • (ℜ A : H →L[ℂ] H) + (Complex.I * t) • (ℑ A : H →L[ℂ] H)‖)| ≤
          A.numericalRadius) := by
  intro hall
  have hJ := hall ContinuousLinearMap.jordanShiftFinTwo
  linarith [jordanShiftFinTwo_printed_corollary11_counterexample.2.2.2.2.2.2]

/-- **Disproof of the printed square-zero integral equality corollary**:
`ContinuousLinearMap.jordanShiftFinTwo` satisfies `J ^ 2 = 0`, yet the printed off-diagonal
block integral evaluates to `3 / 8 ≠ 1 / 2`. -/
theorem errata_printed_sq_zero_corollary_false :
    ¬ (∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (A : H →L[ℂ] H), A ^ 2 = 0 →
        ∫ t in (0 : ℝ)..1,
          (ContinuousLinearMap.blockOp (0 : H →L[ℂ] H)
            ((1 - t) • (ℜ A : H →L[ℂ] H) + (Complex.I * t) • (ℑ A : H →L[ℂ] H))
            (t • (ℜ A : H →L[ℂ] H) + (Complex.I * (1 - t)) • (ℑ A : H →L[ℂ] H)) 0).numericalRadius =
          ∫ t in (0 : ℝ)..1,
            ‖(1 - t) • (ℜ A : H →L[ℂ] H) + (Complex.I * t) • (ℑ A : H →L[ℂ] H)‖) := by
  intro hall
  have h := jordanShiftFinTwo_printed_corollary11_counterexample
  have heq := hall ContinuousLinearMap.jordanShiftFinTwo h.1
  linarith [h.2.2.2.1, h.2.2.2.2.1]

end FinTwoErrata

/-! ### Non-Degenerate `Fin 2` Strictness Witness for the Repaired Lower Bound -/

section FinTwoStrictnessWitness

private noncomputable def diagA0 :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  InnerProductSpace.rankOne ℂ e0 e0 + Complex.I • InnerProductSpace.rankOne ℂ e1 e1

private lemma diagA0_apply_coord (x : EuclideanSpace ℂ (Fin 2)) :
    (diagA0 x).ofLp 0 = x.ofLp 0 ∧ (diagA0 x).ofLp 1 = Complex.I * x.ofLp 1 := by
  rw [diagA0, add_apply, smul_apply, InnerProductSpace.rankOne_apply,
    InnerProductSpace.rankOne_apply, inner_e0_apply, inner_e1_apply, smul_smul]
  constructor
  · simp [e0_ofLp_0, e1_ofLp_0]
  · simp [e0_ofLp_1, e1_ofLp_1]

private lemma diagA0_adjoint :
    diagA0† =
      InnerProductSpace.rankOne ℂ e0 e0 - Complex.I • InnerProductSpace.rankOne ℂ e1 e1 := by
  rw [diagA0, map_add, map_smulₛₗ, starRingEnd_apply, Complex.star_def, Complex.conj_I,
    InnerProductSpace.adjoint_rankOne, InnerProductSpace.adjoint_rankOne, neg_smul,
    sub_eq_add_neg]

private lemma realPart_diagA0 :
    (ℜ diagA0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      InnerProductSpace.rankOne ℂ e0 e0 := by
  rw [realPart_coe_eq, diagA0_adjoint, diagA0]
  have hsum : (InnerProductSpace.rankOne ℂ e0 e0 +
        Complex.I • InnerProductSpace.rankOne ℂ e1 e1) +
      (InnerProductSpace.rankOne ℂ e0 e0 -
        Complex.I • InnerProductSpace.rankOne ℂ e1 e1) =
      (2 : ℂ) • InnerProductSpace.rankOne ℂ e0 e0 := by
    rw [two_smul]
    abel
  rw [hsum, smul_smul]
  norm_num

private lemma imaginaryPart_diagA0 :
    (ℑ diagA0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      InnerProductSpace.rankOne ℂ e1 e1 := by
  have h1 := I_smul_imaginaryPart_coe_eq diagA0
  have hsub : diagA0 - diagA0† = (2 * Complex.I) • InnerProductSpace.rankOne ℂ e1 e1 := by
    rw [diagA0_adjoint, diagA0, ← smul_smul, two_smul]
    abel
  rw [hsub, smul_smul,
    show (1 / 2 : ℂ) * (2 * Complex.I) = Complex.I by ring] at h1
  have h2 := congrArg ((-Complex.I) • ·) h1
  simpa [smul_smul, Complex.I_mul_I] using h2

private lemma norm_diagA0 : ‖diagA0‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound diagA0 zero_le_one fun x ↦ ?_
    have hsq : ‖diagA0 x‖ ^ 2 = ‖x‖ ^ 2 := by
      have h01 := diagA0_apply_coord x
      rw [norm_sq_finTwo, h01.1, h01.2, norm_mul, Complex.norm_I, one_mul, norm_sq_finTwo]
    rw [one_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq |>.le
  · have hle := diagA0.le_opNorm e0
    have hnorm_e0 : ‖diagA0 e0‖ = 1 := by
      have h01 := diagA0_apply_coord e0
      have hsq : ‖diagA0 e0‖ ^ 2 = 1 := by
        rw [norm_sq_finTwo, h01.1, h01.2, e0_ofLp_0, e0_ofLp_1]
        norm_num
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [hsq, one_pow])
    rwa [hnorm_e0, norm_e0, mul_one] at hle

private lemma numericalRadius_diagA0 : diagA0.numericalRadius = 1 := by
  refine le_antisymm (diagA0.numericalRadius_le_opNorm.trans_eq norm_diagA0) ?_
  have hle := diagA0.norm_inner_apply_self_le_numericalRadius e0
  have hinner : ⟪e0, diagA0 e0⟫_ℂ = 1 := by
    have h01 := diagA0_apply_coord e0
    rw [inner_finTwo, h01.1, h01.2, e0_ofLp_0, e0_ofLp_1]
    norm_num
  rwa [norm_e0, one_pow, mul_one, hinner, norm_one] at hle

private noncomputable def diagB (t : ℝ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (1 - t) • (ℜ diagA0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
    (Complex.I * t) • (ℑ diagA0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))

private noncomputable def diagCrep (t : ℝ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  t • (ℜ diagA0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) -
    (Complex.I * (1 - t)) • (ℑ diagA0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))

private noncomputable def diagMrep (t : ℝ) :
    WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) →L[ℂ]
      WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) :=
  ContinuousLinearMap.blockOp 0 (diagB t) (diagCrep t) 0

private lemma diagB_apply_coord (t : ℝ) (x : EuclideanSpace ℂ (Fin 2)) :
    (diagB t x).ofLp 0 = ((1 - t : ℝ) : ℂ) * x.ofLp 0 ∧
      (diagB t x).ofLp 1 = (Complex.I * (t : ℂ)) * x.ofLp 1 := by
  rw [diagB, realPart_diagA0, imaginaryPart_diagA0, add_apply, smul_apply, smul_apply,
    ← Complex.coe_smul (1 - t), InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
    inner_e0_apply, inner_e1_apply, smul_smul, smul_smul]
  constructor
  · simp [e0_ofLp_0, e1_ofLp_0]
  · simp [e0_ofLp_1, e1_ofLp_1]

private lemma diagCrep_apply_coord (t : ℝ) (x : EuclideanSpace ℂ (Fin 2)) :
    (diagCrep t x).ofLp 0 = (t : ℂ) * x.ofLp 0 ∧
      (diagCrep t x).ofLp 1 = (-Complex.I * (1 - (t : ℂ))) * x.ofLp 1 := by
  rw [diagCrep, realPart_diagA0, imaginaryPart_diagA0, sub_apply, smul_apply, smul_apply,
    ← Complex.coe_smul t, InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
    inner_e0_apply, inner_e1_apply, smul_smul, smul_smul]
  constructor
  · simp [e0_ofLp_0, e1_ofLp_0]
  · simp [e0_ofLp_1, e1_ofLp_1]

private lemma norm_diagB {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖diagB t‖ = max (1 - t) t := by
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  refine le_antisymm ?_ (max_le ?_ ?_)
  · refine ContinuousLinearMap.opNorm_le_bound (diagB t)
        (le_trans ht0 (le_max_right _ _)) fun x ↦ ?_
    have hsq : ‖diagB t x‖ ^ 2 ≤ (max (1 - t) t * ‖x‖) ^ 2 := by
      have h01 := diagB_apply_coord t x
      rw [norm_sq_finTwo, h01.1, h01.2, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ht1, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg ht0, mul_pow, mul_pow, mul_pow, norm_sq_finTwo]
      have hm1 : (1 - t) ^ 2 ≤ (max (1 - t) t) ^ 2 := pow_le_pow_left₀ ht1 (le_max_left _ _) 2
      have hm2 : t ^ 2 ≤ (max (1 - t) t) ^ 2 := pow_le_pow_left₀ ht0 (le_max_right _ _) 2
      nlinarith [sq_nonneg ‖x.ofLp 0‖, sq_nonneg ‖x.ofLp 1‖]
    exact (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (le_trans ht0 (le_max_right _ _)) (norm_nonneg _))).mp hsq
  · have hle := (diagB t).le_opNorm e0
    have h01 := diagB_apply_coord t e0
    have hnorm0 : ‖diagB t e0‖ = 1 - t := by
      have hsq : ‖diagB t e0‖ ^ 2 = (1 - t) ^ 2 := by
        rw [norm_sq_finTwo, h01.1, h01.2, e0_ofLp_0, e0_ofLp_1, mul_one, mul_zero, norm_zero,
          zero_pow two_ne_zero, add_zero, Complex.norm_real, Real.norm_of_nonneg ht1]
      exact (sq_eq_sq₀ (norm_nonneg _) ht1).mp hsq
    rwa [hnorm0, norm_e0, mul_one] at hle
  · have hle := (diagB t).le_opNorm e1
    have h01 := diagB_apply_coord t e1
    have hnorm1 : ‖diagB t e1‖ = t := by
      have hsq : ‖diagB t e1‖ ^ 2 = t ^ 2 := by
        rw [norm_sq_finTwo, h01.1, h01.2, e1_ofLp_0, e1_ofLp_1, mul_zero, norm_zero,
          zero_pow two_ne_zero, zero_add, mul_one, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_of_nonneg ht0]
      exact (sq_eq_sq₀ (norm_nonneg _) ht0).mp hsq
    rwa [hnorm1, norm_e1, mul_one] at hle

private lemma inner_diagMrep_apply (t : ℝ)
    (z : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))) :
    ⟪z, diagMrep t z⟫_ℂ =
      (((1 - t : ℝ) : ℂ) * (conj (z.fst.ofLp 0) * z.snd.ofLp 0) +
        (t : ℂ) * (conj (z.snd.ofLp 0) * z.fst.ofLp 0)) +
      ((Complex.I * (t : ℂ)) * (conj (z.fst.ofLp 1) * z.snd.ofLp 1) +
        (-Complex.I * (1 - (t : ℂ))) * (conj (z.snd.ofLp 1) * z.fst.ofLp 1)) := by
  dsimp only [diagMrep]
  rw [ContinuousLinearMap.inner_blockOp_apply]
  simp only [zero_apply, inner_zero_right, zero_add, add_zero]
  rw [inner_finTwo z.fst (diagB t z.snd), inner_finTwo z.snd (diagCrep t z.fst)]
  have hb := diagB_apply_coord t z.snd
  have hc := diagCrep_apply_coord t z.fst
  rw [hb.1, hb.2, hc.1, hc.2]
  ring

private lemma numericalRadius_diagMrep {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (diagMrep t).numericalRadius = 1 / 2 := by
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  refine le_antisymm ?_ ?_
  · rw [ContinuousLinearMap.numericalRadius_le_iff (by norm_num)]
    intro z hz
    rw [inner_diagMrep_apply]
    have hc1 : ‖((1 - t : ℝ) : ℂ)‖ = 1 - t := by
      rw [Complex.norm_real, Real.norm_of_nonneg ht1]
    have hc2 : ‖(t : ℂ)‖ = t := by
      rw [Complex.norm_real, Real.norm_of_nonneg ht0]
    have hc3 : ‖Complex.I * (t : ℂ)‖ = t := by
      rw [norm_mul, Complex.norm_I, one_mul, hc2]
    have hc4 : ‖-Complex.I * (1 - (t : ℂ))‖ = 1 - t := by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul,
        show 1 - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; rfl, hc1]
    have hp0 : ‖((1 - t : ℝ) : ℂ) * (conj (z.fst.ofLp 0) * z.snd.ofLp 0) +
          (t : ℂ) * (conj (z.snd.ofLp 0) * z.fst.ofLp 0)‖ ≤
        ‖z.fst.ofLp 0‖ * ‖z.snd.ofLp 0‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, norm_mul, hc1, hc2, RCLike.norm_conj, RCLike.norm_conj]
      nlinarith
    have hp1 : ‖(Complex.I * (t : ℂ)) * (conj (z.fst.ofLp 1) * z.snd.ofLp 1) +
          (-Complex.I * (1 - (t : ℂ))) * (conj (z.snd.ofLp 1) * z.fst.ofLp 1)‖ ≤
        ‖z.fst.ofLp 1‖ * ‖z.snd.ofLp 1‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul (Complex.I * (t : ℂ)), norm_mul (-Complex.I * (1 - (t : ℂ))), hc3, hc4,
        norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]
      nlinarith
    have hsum_sq : ‖z.fst.ofLp 0‖ ^ 2 + ‖z.fst.ofLp 1‖ ^ 2 +
        ‖z.snd.ofLp 0‖ ^ 2 + ‖z.snd.ofLp 1‖ ^ 2 = 1 := by
      rw [← norm_sq_prod_finTwo z, hz, one_pow]
    have ham : ‖z.fst.ofLp 0‖ * ‖z.snd.ofLp 0‖ + ‖z.fst.ofLp 1‖ * ‖z.snd.ofLp 1‖ ≤ 1 / 2 := by
      nlinarith [sq_nonneg (‖z.fst.ofLp 0‖ - ‖z.snd.ofLp 0‖),
        sq_nonneg (‖z.fst.ofLp 1‖ - ‖z.snd.ofLp 1‖)]
    exact (norm_add_le _ _).trans ((add_le_add hp0 hp1).trans ham)
  · let z₀ : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) :=
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • WithLp.toLp 2 (e0, e0)
    have hz₀ : ‖z₀‖ = 1 := unit_half_pair_norm e0 e0 norm_e0 norm_e0
    have hcoef_sq : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 / 2 := by
      rw [← Complex.ofReal_mul, ← sq, div_pow, one_pow, Real.sq_sqrt zero_le_two]
      push_cast; ring
    have hinner : ⟪z₀, diagMrep t z₀⟫_ℂ = (1 / 2 : ℂ) := by
      rw [inner_diagMrep_apply]
      simp only [z₀, WithLp.smul_fst, WithLp.smul_snd, WithLp.toLp_fst, WithLp.toLp_snd,
        PiLp.smul_apply, smul_eq_mul, e0_ofLp_0, e0_ofLp_1, mul_one, mul_zero, map_zero,
        add_zero, Complex.conj_ofReal]
      calc ((1 - t : ℝ) : ℂ) * (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) +
            (t : ℂ) * (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ))
          = (((1 - t : ℝ) : ℂ) + (t : ℂ)) * (1 / 2 : ℂ) := by rw [hcoef_sq]; ring
        _ = 1 / 2 := by push_cast; ring
    have hbound := (diagMrep t).norm_inner_apply_self_le_numericalRadius z₀
    rw [hz₀, one_pow, mul_one, hinner, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at hbound
    exact hbound

/-- **Non-degenerate `Fin 2` strict-refinement witness for the repaired lower bound**:
for `A = e₀ ⊗ e₀^* + i (e₁ ⊗ e₁^*)` on `EuclideanSpace ℂ (Fin 2)`, the repaired block integral
equals `1 / 2`, the upper-right norm integral equals `3 / 4`, the gap term is `1 / 4 > 0`, and
`(1 / 2) * ‖A‖ = 1 / 2 < 5 / 8 = (1 / 2) * ‖A‖ + (1 / 2) * |∫ ...| < 1 = A.numericalRadius`. -/
theorem diagOneIFinTwo_repaired_corollary11_strict_refinement :
    let A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      InnerProductSpace.rankOne ℂ (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
        Complex.I •
          InnerProductSpace.rankOne ℂ (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1)
    ‖A‖ = 1 ∧
      A.numericalRadius = 1 ∧
      (∫ t in (0 : ℝ)..1,
        (ContinuousLinearMap.blockOp (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
          ((1 - t) • (ℜ A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
            (Complex.I * t) • (ℑ A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
          (t • (ℜ A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) -
            (Complex.I * (1 - t)) •
              (ℑ A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) 0).numericalRadius) =
        1 / 2 ∧
      (∫ t in (0 : ℝ)..1,
        ‖(1 - t) • (ℜ A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
          (Complex.I * t) • (ℑ A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖) =
        3 / 4 ∧
      |∫ t in (0 : ℝ)..1,
        ((ContinuousLinearMap.blockOp (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
          ((1 - t) • (ℜ A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
            (Complex.I * t) • (ℑ A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
          (t • (ℜ A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) -
            (Complex.I * (1 - t)) •
              (ℑ A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) 0).numericalRadius -
          ‖(1 - t) • (ℜ A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
            (Complex.I * t) •
              (ℑ A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖)| = 1 / 4 ∧
      (1 / 2 : ℝ) * ‖A‖ < (1 / 2 : ℝ) * ‖A‖ + (1 / 2 : ℝ) * |∫ t in (0 : ℝ)..1,
        ((ContinuousLinearMap.blockOp (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
          ((1 - t) • (ℜ A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
            (Complex.I * t) • (ℑ A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
          (t • (ℜ A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) -
            (Complex.I * (1 - t)) •
              (ℑ A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) 0).numericalRadius -
          ‖(1 - t) • (ℜ A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
            (Complex.I * t) •
              (ℑ A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖)| ∧
      (1 / 2 : ℝ) * ‖A‖ + (1 / 2 : ℝ) * |∫ t in (0 : ℝ)..1,
        ((ContinuousLinearMap.blockOp (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
          ((1 - t) • (ℜ A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
            (Complex.I * t) • (ℑ A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
          (t • (ℜ A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) -
            (Complex.I * (1 - t)) •
              (ℑ A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) 0).numericalRadius -
          ‖(1 - t) • (ℜ A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
            (Complex.I * t) •
              (ℑ A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖)| <
        A.numericalRadius := by
  change ‖diagA0‖ = 1 ∧ diagA0.numericalRadius = 1 ∧
    (∫ t in (0 : ℝ)..1, (diagMrep t).numericalRadius) = 1 / 2 ∧
    (∫ t in (0 : ℝ)..1, ‖diagB t‖) = 3 / 4 ∧
    |∫ t in (0 : ℝ)..1, ((diagMrep t).numericalRadius - ‖diagB t‖)| = 1 / 4 ∧
    (1 / 2 : ℝ) * ‖diagA0‖ < (1 / 2 : ℝ) * ‖diagA0‖ +
      (1 / 2 : ℝ) * |∫ t in (0 : ℝ)..1, ((diagMrep t).numericalRadius - ‖diagB t‖)| ∧
    (1 / 2 : ℝ) * ‖diagA0‖ +
      (1 / 2 : ℝ) * |∫ t in (0 : ℝ)..1, ((diagMrep t).numericalRadius - ‖diagB t‖)| <
      diagA0.numericalRadius
  have hM : (∫ t in (0 : ℝ)..1, (diagMrep t).numericalRadius) = 1 / 2 := by
    have hcongr : (∫ t in (0 : ℝ)..1, (diagMrep t).numericalRadius) =
        ∫ _ in (0 : ℝ)..1, (1 / 2 : ℝ) := by
      refine intervalIntegral.integral_congr ?_
      rw [Set.uIcc_of_le zero_le_one]
      exact fun t ht ↦ numericalRadius_diagMrep ht
    rw [hcongr]
    simp
  have hB : (∫ t in (0 : ℝ)..1, ‖diagB t‖) = 3 / 4 := by
    have hcongr : (∫ t in (0 : ℝ)..1, ‖diagB t‖) = ∫ t in (0 : ℝ)..1, max (1 - t) t := by
      refine intervalIntegral.integral_congr ?_
      rw [Set.uIcc_of_le zero_le_one]
      exact fun t ht ↦ norm_diagB ht
    rw [hcongr, integral_max_sub_id_zero_one]
  let S := (ℜ diagA0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
  let T := Complex.I • (ℑ diagA0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
  have hf_int : IntervalIntegrable (fun t : ℝ ↦ (diagMrep t).numericalRadius)
      MeasureTheory.volume 0 1 := by
    have hM_eq : (fun t : ℝ ↦ (diagMrep t).numericalRadius) =
        fun t : ℝ ↦
          (ContinuousLinearMap.blockOp (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ]
            EuclideanSpace ℂ (Fin 2)) ((1 - t) • S + t • T)
            (t • (S†) + (1 - t) • (T†)) 0).numericalRadius := funext fun t ↦ by
      dsimp only [diagMrep, diagB, diagCrep]
      rw [cartesian_upperRight_eq diagA0 t, cartesian_lowerLeft_repaired_eq diagA0 t]
    rw [hM_eq]
    exact intervalIntegrable_numericalRadius_blockOp_convex S T 0 1
  have hg_int : IntervalIntegrable (fun t : ℝ ↦ ‖diagB t‖) MeasureTheory.volume 0 1 := by
    have hB_eq : (fun t : ℝ ↦ ‖diagB t‖) = fun t : ℝ ↦ ‖(1 - t) • S + t • T‖ := funext fun t ↦ by
      dsimp only [diagB]
      rw [cartesian_upperRight_eq diagA0 t]
    rw [hB_eq]
    exact intervalIntegrable_norm_convex S T 0 1
  have hgap : |∫ t in (0 : ℝ)..1, ((diagMrep t).numericalRadius - ‖diagB t‖)| = 1 / 4 := by
    rw [intervalIntegral.integral_sub hf_int hg_int, hM, hB]
    norm_num
  refine ⟨norm_diagA0, numericalRadius_diagA0, hM, hB, hgap, ?_, ?_⟩
  · rw [norm_diagA0, hgap]; norm_num
  · rw [norm_diagA0, numericalRadius_diagA0, hgap]; norm_num

/-- **Non-degenerate `Fin 2` witness for the repaired square-zero integral equality**:
the nonzero nilpotent Jordan shift `J = ContinuousLinearMap.jordanShiftFinTwo` satisfies
`J ≠ 0` and `J ^ 2 = 0`, and both integrals in
`integral_block_eq_integral_norm_of_sq_eq_zero_repaired` evaluate to `1 / 2`. -/
theorem jordanShiftFinTwo_repaired_sq_zero_witness :
    let J := ContinuousLinearMap.jordanShiftFinTwo
    J ≠ 0 ∧
      J ^ 2 = 0 ∧
      (∫ t in (0 : ℝ)..1,
        (ContinuousLinearMap.blockOp (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
          ((1 - t) • (ℜ J : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
            (Complex.I * t) • (ℑ J : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
          (t • (ℜ J : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) -
            (Complex.I * (1 - t)) •
              (ℑ J : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) 0).numericalRadius) =
        ∫ t in (0 : ℝ)..1,
          ‖(1 - t) • (ℜ J : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
            (Complex.I * t) • (ℑ J : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ ∧
      (∫ t in (0 : ℝ)..1,
        ‖(1 - t) • (ℜ J : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
          (Complex.I * t) • (ℑ J : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖) =
        1 / 2 := by
  intro J
  have hne : J ≠ 0 := ContinuousLinearMap.jordanShiftFinTwo_ne_zero
  have hsq : J ^ 2 = 0 := PaperLib.ContinuousLinearMap.jordanShiftFinTwo_sq_eq_zero.1
  have heq := integral_block_eq_integral_norm_of_sq_eq_zero_repaired hsq
  have hB : (∫ t in (0 : ℝ)..1, ‖jordanB t‖) = 1 / 2 := integral_jordanB_zero_one
  exact ⟨hne, hsq, heq, hB⟩

end FinTwoStrictnessWitness

end Papers.arxiv_2602_14460
