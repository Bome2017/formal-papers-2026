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

public import Papers.arxiv_2602_14460.IntegralBounds

/-!
# Off-Diagonal Block Integral Bounds and Cartesian Identities

This module formalizes the off-diagonal `2 × 2` block operator integral inequalities, rotated
Cartesian integral identities, and combined norm–numerical-radius gap estimates from
`arXiv:2602.14460` under standard Lean axioms, together with general nontrivial-Hilbert-space
and `EuclideanSpace ℂ (Fin 2)` strict-refinement and equality witnesses.

## Main declarations

- `Papers.arxiv_2602_14460.continuous_numericalRadius_blockOp_convex`,
  `Papers.arxiv_2602_14460.intervalIntegrable_numericalRadius_blockOp_convex`,
  `Papers.arxiv_2602_14460.continuous_numericalRadius_blockOp_self_convex`,
  `Papers.arxiv_2602_14460.intervalIntegrable_numericalRadius_blockOp_self_convex`: continuity and
  interval integrability of convex off-diagonal block numerical-radius paths.
- `Papers.arxiv_2602_14460.norm_add_le_two_mul_integral_numericalRadius_blockOp`: two-sided
  off-diagonal block integral refinement of `‖S + T‖ ≤ 2 * (blockOp 0 S (T†) 0).numericalRadius`.
- `Papers.arxiv_2602_14460.numericalRadius_le_two_mul_integral_numericalRadius_blockOp`,
  `Papers.arxiv_2602_14460.two_mul_integral_numericalRadius_blockOp_eq_opNorm_of_isStarNormal`:
  block integral lower bound for `A.numericalRadius` and exact collapse to `‖A‖` for normal `A`.
- `Papers.arxiv_2602_14460.numericalRadius_eq_sSup_integral_convex_exp`,
  `Papers.arxiv_2602_14460.opNorm_eq_sSup_integral_convex_exp_of_isStarNormal`: rotated convex
  integral supremum formula for `A.numericalRadius` and `‖A‖` when `A` is normal.
- `Papers.arxiv_2602_14460.norm_imaginaryPart_le_integral_numericalRadius`,
  `Papers.arxiv_2602_14460.max_integral_numericalRadius_sub_add_adjoint_le`: imaginary-part
  integral refinement and unified symmetric/skew-symmetric bound by `A.numericalRadius`.
- `Papers.arxiv_2602_14460.norm_add_le_two_mul_min_integral_blockOp_norm`: minimum integral
  bound combining off-diagonal block numerical radii and convex operator norms.
- `Papers.arxiv_2602_14460.norm_add_add_abs_integral_sub_le_integral_add_le_norm_add`: two-sided
  sum–difference integral refinement connecting `‖S + T‖`, `|∫ (ω - ‖·‖)|`, `∫ (ω + ‖·‖)`, and
  `‖S‖ + ‖T‖`.
- `Papers.arxiv_2602_14460.nontrivial_normal_blockOp_integral_equality`,
  `Papers.arxiv_2602_14460.nontrivial_blockOp_integral_strict_two_sided`,
  `Papers.arxiv_2602_14460.jordanShiftFinTwo_blockOp_integral_strict_refinement`,
  `Papers.arxiv_2602_14460.jordanShiftFinTwo_blockOp_gap_strict_witness`: concrete equality,
  non-zero gap, and strict two-sided refinement witnesses.

## Source correspondence

- `w_Integral_Block.tex`:
  - `\label{Thm_S_T_Main}` (Section 2):
    `norm_add_le_two_mul_integral_numericalRadius_blockOp`.
  - `\label{4}` (Section 2):
    `numericalRadius_le_two_mul_integral_numericalRadius_blockOp`,
    `two_mul_integral_numericalRadius_blockOp_eq_opNorm_of_isStarNormal`.
  - Unnumbered Corollary (lines 288–293, Section 2):
    `numericalRadius_eq_sSup_integral_convex_exp`,
    `opNorm_eq_sSup_integral_convex_exp_of_isStarNormal`.
  - Unnumbered Corollary (lines 305–341, Section 2):
    `norm_imaginaryPart_le_integral_numericalRadius`,
    `max_integral_numericalRadius_sub_add_adjoint_le`.
  - `\label{5}` (Section 2):
    `norm_add_le_two_mul_min_integral_blockOp_norm`.
  - `\label{10}` (Section 2):
    `norm_add_add_abs_integral_sub_le_integral_add_le_norm_add`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_14460

open scoped InnerProduct InnerProductSpace ComplexConjugate ComplexStarModule

section BlockSelfContinuity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma blockOp_self_convex_eq_convex (A : H →L[ℂ] H) (t : ℝ) :
    ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) ((1 - t) • A) (t • A) 0 =
      (1 - t) • ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) A 0 0 +
        t • ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) 0 A 0 := by
  conv_rhs =>
    rw [← Complex.coe_smul, ← Complex.coe_smul, ← ContinuousLinearMap.blockOp_smul,
      ← ContinuousLinearMap.blockOp_smul, ← ContinuousLinearMap.blockOp_add]
  simp only [smul_zero, add_zero, zero_add, Complex.coe_smul]

/-- For a bounded operator `A : H →L[ℂ] H` on a complex inner product space, the off-diagonal block
numerical-radius path `t ↦ (blockOp 0 ((1 - t) • A) (t • A) 0).numericalRadius` is continuous on
`ℝ`. -/
lemma continuous_numericalRadius_blockOp_self_convex (A : H →L[ℂ] H) :
    Continuous (fun t : ℝ ↦
      (ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) ((1 - t) • A) (t • A) 0).numericalRadius) := by
  have hfun : (fun t : ℝ ↦
      (ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) ((1 - t) • A) (t • A) 0).numericalRadius) =
      fun t : ℝ ↦
        ((1 - t) • ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) A 0 0 +
          t • ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) 0 A 0).numericalRadius :=
    funext fun t ↦ congrArg ContinuousLinearMap.numericalRadius
      (blockOp_self_convex_eq_convex A t)
  rw [hfun]
  exact continuous_numericalRadius_convex _ _

/-- For a bounded operator `A : H →L[ℂ] H` on a complex inner product space, the off-diagonal block
numerical-radius path `t ↦ (blockOp 0 ((1 - t) • A) (t • A) 0).numericalRadius` is interval
integrable on every interval `a..b`. -/
lemma intervalIntegrable_numericalRadius_blockOp_self_convex (A : H →L[ℂ] H) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦
      (ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) ((1 - t) • A) (t • A) 0).numericalRadius)
      MeasureTheory.volume a b :=
  (continuous_numericalRadius_blockOp_self_convex A).intervalIntegrable a b

end BlockSelfContinuity

section BlockContinuity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma blockOp_convex_eq_convex_adjoint (S T : H →L[ℂ] H) (t : ℝ) :
    ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) ((1 - t) • S + t • T)
        (t • (S†) + (1 - t) • (T†)) 0 =
      (1 - t) • ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) S (T†) 0 +
        t • (ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) S (T†) 0)† := by
  conv_rhs =>
    rw [ContinuousLinearMap.adjoint_blockOp, LinearIsometryEquiv.map_zero,
      ContinuousLinearMap.adjoint_adjoint, ← Complex.coe_smul, ← Complex.coe_smul,
      ← ContinuousLinearMap.blockOp_smul, ← ContinuousLinearMap.blockOp_smul,
      ← ContinuousLinearMap.blockOp_add]
  simp only [smul_zero, add_zero, Complex.coe_smul]
  rw [add_comm (t • (S†)) ((1 - t) • (T†))]

/-- For bounded operators `S, T : H →L[ℂ] H` on a complex Hilbert space, the convex off-diagonal
block numerical-radius path
`t ↦ (blockOp 0 ((1 - t) • S + t • T) (t • (S†) + (1 - t) • (T†)) 0).numericalRadius`
is continuous on `ℝ`. -/
lemma continuous_numericalRadius_blockOp_convex (S T : H →L[ℂ] H) :
    Continuous (fun t : ℝ ↦
      (ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) ((1 - t) • S + t • T)
        (t • (S†) + (1 - t) • (T†)) 0).numericalRadius) := by
  have hfun : (fun t : ℝ ↦
      (ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) ((1 - t) • S + t • T)
        (t • (S†) + (1 - t) • (T†)) 0).numericalRadius) =
      fun t : ℝ ↦
        ((1 - t) • ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) S (T†) 0 +
          t • (ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) S (T†) 0)†).numericalRadius :=
    funext fun t ↦ congrArg ContinuousLinearMap.numericalRadius
      (blockOp_convex_eq_convex_adjoint S T t)
  rw [hfun]
  exact continuous_numericalRadius_convex _ _

/-- For bounded operators `S, T : H →L[ℂ] H` on a complex Hilbert space, the convex off-diagonal
block numerical-radius path is interval integrable on every interval `a..b`. -/
lemma intervalIntegrable_numericalRadius_blockOp_convex (S T : H →L[ℂ] H) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦
      (ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) ((1 - t) • S + t • T)
        (t • (S†) + (1 - t) • (T†)) 0).numericalRadius) MeasureTheory.volume a b :=
  (continuous_numericalRadius_blockOp_convex S T).intervalIntegrable a b

end BlockContinuity

section BlockOperatorBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Integral refinement of the off-diagonal block operator bound**: for all `S, T : H →L[ℂ] H` on
a complex Hilbert space,
`‖S + T‖ ≤ 2 * ∫ t in 0..1, M(S, T, t).numericalRadius ≤ 2 * (blockOp 0 S (T†) 0).numericalRadius`
where `M(S, T, t) = blockOp 0 ((1 - t) • S + t • T) (t • S† + (1 - t) • T†) 0`. -/
theorem norm_add_le_two_mul_integral_numericalRadius_blockOp (S T : H →L[ℂ] H) :
    ‖S + T‖ ≤
        2 * ∫ t in (0 : ℝ)..1,
          (ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) ((1 - t) • S + t • T)
            (t • (S†) + (1 - t) • (T†)) 0).numericalRadius ∧
      2 * ∫ t in (0 : ℝ)..1,
          (ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) ((1 - t) • S + t • T)
            (t • (S†) + (1 - t) • (T†)) 0).numericalRadius ≤
        2 * (ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) S (T†) 0).numericalRadius := by
  let M : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
    ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) S (T†) 0
  have hre : ‖(ℜ M : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H))‖ = (1 / 2) * ‖S + T‖ := by
    have hre_eq : (ℜ M : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) =
        (1 / 2 : ℝ) • ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) (S + T) ((S + T)†) 0 := by
      rw [realPart_apply_coe, ContinuousLinearMap.star_eq_adjoint, one_div]
      congr 1
      rw [show M = ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) S (T†) 0 from rfl,
        ContinuousLinearMap.adjoint_blockOp, LinearIsometryEquiv.map_zero,
        ContinuousLinearMap.adjoint_adjoint, ← ContinuousLinearMap.blockOp_add, add_zero,
        map_add, add_comm (T†) (S†)]
    rw [hre_eq, norm_smul, Real.norm_of_nonneg (by positivity),
      PaperLib.ContinuousLinearMap.opNorm_blockOp_offDiag_adjoint]
  have hint_eq :
      (∫ t in (0 : ℝ)..1, ((1 - t) • M + t • (M†)).numericalRadius) =
        ∫ t in (0 : ℝ)..1,
          (ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) ((1 - t) • S + t • T)
            (t • (S†) + (1 - t) • (T†)) 0).numericalRadius :=
    intervalIntegral.integral_congr fun t _ ↦
      congrArg ContinuousLinearMap.numericalRadius
        (blockOp_convex_eq_convex_adjoint S T t).symm
  obtain ⟨hlo, hhi⟩ := norm_realPart_le_integral_numericalRadius M
  rw [hre, hint_eq] at hlo
  rw [hint_eq] at hhi
  exact ⟨by linarith, by linarith⟩

private lemma two_mul_integral_numericalRadius_blockOp_self_le_opNorm (A : H →L[ℂ] H) :
    2 * ∫ t in (0 : ℝ)..1,
        (ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) ((1 - t) • A) (t • A) 0).numericalRadius ≤
      ‖A‖ := by
  have hint_eq :
      2 * ∫ t in (0 : ℝ)..1,
          (ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) ((1 - t) • A) (t • A) 0).numericalRadius =
        ∫ t in (0 : ℝ)..1,
          2 * (ContinuousLinearMap.blockOp (0 : H →L[ℂ] H)
            ((1 - t) • A) (t • A) 0).numericalRadius :=
    (intervalIntegral.integral_const_mul 2 _).symm
  rw [hint_eq]
  have hconst : (∫ _ in (0 : ℝ)..1, ‖A‖) = ‖A‖ := by simp
  rw [← hconst]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((intervalIntegrable_numericalRadius_blockOp_self_convex A 0 1).const_mul 2)
    intervalIntegrable_const fun t ht ↦ ?_
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hblock := PaperLib.ContinuousLinearMap.two_mul_numericalRadius_blockOp_le_norm_add_norm
    ((1 - t) • A) ((t • A)†)
  rw [ContinuousLinearMap.adjoint_adjoint, LinearIsometryEquiv.norm_map, norm_smul, norm_smul,
    Real.norm_of_nonneg ht1, Real.norm_of_nonneg ht0] at hblock
  linarith

/-- **Off-diagonal block integral lower bound for the numerical radius**: for any bounded operator
`A : H →L[ℂ] H` on a complex Hilbert space,
`A.numericalRadius ≤ 2 * ∫ t in 0..1, (blockOp 0 ((1 - t) • A) (t • A) 0).numericalRadius`. -/
theorem numericalRadius_le_two_mul_integral_numericalRadius_blockOp (A : H →L[ℂ] H) :
    A.numericalRadius ≤
      2 * ∫ t in (0 : ℝ)..1,
        (ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) ((1 - t) • A) (t • A) 0).numericalRadius := by
  let rhs : ℝ :=
    2 * ∫ t in (0 : ℝ)..1,
      (ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) ((1 - t) • A) (t • A) 0).numericalRadius
  have hrhs_nonneg : 0 ≤ rhs := by
    refine mul_nonneg zero_le_two ?_
    exact intervalIntegral.integral_nonneg zero_le_one fun t _ ↦
      ContinuousLinearMap.numericalRadius_nonneg _
  rw [PaperLib.ContinuousLinearMap.numericalRadius_eq_sSup_norm_cartesianSlice A]
  refine Real.sSup_le ?_ hrhs_nonneg
  rintro _ ⟨θ, rfl⟩
  let c : ℂ := Complex.exp (-(θ * Complex.I))
  have hc_norm : ‖c‖ = 1 := by
    have hexp : -(↑θ * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    change ‖Complex.exp (-(↑θ * Complex.I))‖ = 1
    rw [hexp, Complex.norm_exp_ofReal_mul_I]
  let Tθ : H →L[ℂ] H := c • A
  have hre_slice :
      ‖(ℜ Tθ : H →L[ℂ] H)‖ = ‖PaperLib.ContinuousLinearMap.cartesianSlice A θ‖ := by
    rw [show Tθ = Complex.exp (-(θ * Complex.I)) • A from rfl,
      PaperLib.ContinuousLinearMap.realPart_exp_neg_mul_I_smul A θ]
  have hle_int := (norm_realPart_le_integral_numericalRadius Tθ).1
  have hpt : ∀ t : ℝ, ((1 - t) • Tθ + t • (Tθ†)).numericalRadius ≤
      2 * (ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) ((1 - t) • A) (t • A) 0).numericalRadius :=
    fun t ↦ by
      have hadj_t : ((t • (Tθ†))†) = c • (t • A) := by
        rw [← Complex.coe_smul, map_smulₛₗ, ContinuousLinearMap.adjoint_adjoint,
          starRingEnd_apply, Complex.star_def, Complex.conj_ofReal, Complex.coe_smul,
          smul_comm]
      have hblock_smul :
          ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) ((1 - t) • Tθ) ((t • (Tθ†))†) 0 =
            c • ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) ((1 - t) • A) (t • A) 0 := by
        rw [hadj_t, show (1 - t) • Tθ = c • ((1 - t) • A) from smul_comm _ _ _,
          ← Complex.coe_smul, ← Complex.coe_smul]
        conv_lhs =>
          rw [show (0 : H →L[ℂ] H) = c • 0 from (smul_zero c).symm]
        rw [ContinuousLinearMap.blockOp_smul, Complex.coe_smul]
      calc ((1 - t) • Tθ + t • (Tθ†)).numericalRadius
          ≤ ‖(1 - t) • Tθ + t • (Tθ†)‖ := ContinuousLinearMap.numericalRadius_le_opNorm _
        _ ≤ 2 * (ContinuousLinearMap.blockOp (0 : H →L[ℂ] H)
              ((1 - t) • Tθ) ((t • (Tθ†))†) 0).numericalRadius :=
            PaperLib.ContinuousLinearMap.norm_add_le_two_mul_numericalRadius_blockOp
              ((1 - t) • Tθ) (t • (Tθ†))
        _ = 2 * (c • ContinuousLinearMap.blockOp (0 : H →L[ℂ] H)
              ((1 - t) • A) (t • A) 0).numericalRadius := by
            rw [hblock_smul]
        _ = 2 * (ContinuousLinearMap.blockOp (0 : H →L[ℂ] H)
              ((1 - t) • A) (t • A) 0).numericalRadius := by
            rw [ContinuousLinearMap.numericalRadius_smul, hc_norm, one_mul]
  have hint_mono :
      (∫ t in (0 : ℝ)..1, ((1 - t) • Tθ + t • (Tθ†)).numericalRadius) ≤ rhs := by
    rw [show rhs = ∫ t in (0 : ℝ)..1,
        2 * (ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) ((1 - t) • A) (t • A) 0).numericalRadius
      from (intervalIntegral.integral_const_mul 2 _).symm]
    exact intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_numericalRadius_convex Tθ (Tθ†) 0 1)
      ((intervalIntegrable_numericalRadius_blockOp_self_convex A 0 1).const_mul 2)
      fun t _ ↦ hpt t
  linarith

/-- **Normal operator equality for the off-diagonal block integral**: if `A : H →L[ℂ] H` is normal
on a complex Hilbert space, then
`2 * ∫ t in 0..1, (blockOp 0 ((1 - t) • A) (t • A) 0).numericalRadius = ‖A‖`. -/
theorem two_mul_integral_numericalRadius_blockOp_eq_opNorm_of_isStarNormal (A : H →L[ℂ] H)
    (hA : IsStarNormal A) :
    2 * ∫ t in (0 : ℝ)..1,
        (ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) ((1 - t) • A) (t • A) 0).numericalRadius =
      ‖A‖ := by
  have hlo := numericalRadius_le_two_mul_integral_numericalRadius_blockOp A
  have hhi := two_mul_integral_numericalRadius_blockOp_self_le_opNorm A
  have hnr : A.numericalRadius = ‖A‖ :=
    @PaperLib.IsStarNormal.numericalRadius_eq_opNorm _ _ _ _ A hA
  linarith

private lemma exp_mul_I_smul_adjoint (A : H →L[ℂ] H) (θ : ℝ) :
    (Complex.exp ((θ : ℂ) * Complex.I) • A)† =
      Complex.exp (-(θ : ℂ) * Complex.I) • (A†) := by
  have hconj : star (Complex.exp ((θ : ℂ) * Complex.I)) =
      Complex.exp (-(θ : ℂ) * Complex.I) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [map_smulₛₗ, starRingEnd_apply, hconj]

private lemma bddAbove_range_integral_convex_exp (A : H →L[ℂ] H) :
    BddAbove (Set.range fun θ : ℝ ↦ ∫ t in (0 : ℝ)..1,
      ((1 - t) • (Complex.exp ((θ : ℂ) * Complex.I) • A) +
        t • (Complex.exp (-(θ : ℂ) * Complex.I) • (A†))).numericalRadius) := by
  refine ⟨A.numericalRadius, ?_⟩
  rintro _ ⟨θ, rfl⟩
  let Tθ : H →L[ℂ] H := Complex.exp ((θ : ℂ) * Complex.I) • A
  have hint :
      (∫ t in (0 : ℝ)..1,
        ((1 - t) • Tθ + t • (Complex.exp (-(θ : ℂ) * Complex.I) • (A†))).numericalRadius) =
        ∫ t in (0 : ℝ)..1, ((1 - t) • Tθ + t • (Tθ†)).numericalRadius := by
    simp only [Tθ, exp_mul_I_smul_adjoint]
  have hhi := (norm_realPart_le_integral_numericalRadius Tθ).2
  have hnr : Tθ.numericalRadius = A.numericalRadius := by
    rw [show Tθ = Complex.exp ((θ : ℂ) * Complex.I) • A from rfl,
      ContinuousLinearMap.numericalRadius_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  linarith

/-- **Rotated convex integral representation of the numerical radius**: for any bounded operator
`A : H →L[ℂ] H` on a complex Hilbert space, `A.numericalRadius` equals the supremum over `θ : ℝ`
of `∫ t in 0..1, ((1 - t) • (exp (θ * I) • A) + t • (exp (-θ * I) • A†)).numericalRadius`. -/
theorem numericalRadius_eq_sSup_integral_convex_exp (A : H →L[ℂ] H) :
    A.numericalRadius =
      sSup (Set.range fun θ : ℝ ↦ ∫ t in (0 : ℝ)..1,
        ((1 - t) • (Complex.exp ((θ : ℂ) * Complex.I) • A) +
          t • (Complex.exp (-(θ : ℂ) * Complex.I) • (A†))).numericalRadius) := by
  let f : ℝ → ℝ := fun θ ↦ ∫ t in (0 : ℝ)..1,
    ((1 - t) • (Complex.exp ((θ : ℂ) * Complex.I) • A) +
      t • (Complex.exp (-(θ : ℂ) * Complex.I) • (A†))).numericalRadius
  have hbdd : BddAbove (Set.range f) := bddAbove_range_integral_convex_exp A
  have hs_nonneg : 0 ≤ sSup (Set.range f) := by
    have hf0 : 0 ≤ f 0 := intervalIntegral.integral_nonneg zero_le_one fun t _ ↦
      ContinuousLinearMap.numericalRadius_nonneg _
    exact hf0.trans (le_csSup hbdd ⟨0, rfl⟩)
  refine le_antisymm ?_ ?_
  · rw [PaperLib.ContinuousLinearMap.numericalRadius_eq_sSup_norm_cartesianSlice A]
    refine Real.sSup_le ?_ hs_nonneg
    rintro _ ⟨φ, rfl⟩
    let Tneg : H →L[ℂ] H := Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) • A
    have hre_eq :
        (ℜ Tneg : H →L[ℂ] H) = PaperLib.ContinuousLinearMap.cartesianSlice A φ := by
      have hexp : ((-φ : ℝ) : ℂ) * Complex.I = -(φ * Complex.I) := by push_cast; ring
      rw [show Tneg = Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) • A from rfl, hexp,
        PaperLib.ContinuousLinearMap.realPart_exp_neg_mul_I_smul A φ]
    have hlo := (norm_realPart_le_integral_numericalRadius Tneg).1
    have hf_neg : f (-φ) = ∫ t in (0 : ℝ)..1, ((1 - t) • Tneg + t • (Tneg†)).numericalRadius := by
      simp only [f, Tneg, exp_mul_I_smul_adjoint]
    rw [hre_eq, ← hf_neg] at hlo
    exact hlo.trans (le_csSup hbdd ⟨-φ, rfl⟩)
  · refine Real.sSup_le ?_ A.numericalRadius_nonneg
    rintro _ ⟨θ, rfl⟩
    let Tθ : H →L[ℂ] H := Complex.exp ((θ : ℂ) * Complex.I) • A
    have hhi := (norm_realPart_le_integral_numericalRadius Tθ).2
    have hf_eq : f θ = ∫ t in (0 : ℝ)..1, ((1 - t) • Tθ + t • (Tθ†)).numericalRadius := by
      simp only [f, Tθ, exp_mul_I_smul_adjoint]
    have hnr : Tθ.numericalRadius = A.numericalRadius := by
      rw [show Tθ = Complex.exp ((θ : ℂ) * Complex.I) • A from rfl,
        ContinuousLinearMap.numericalRadius_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    linarith

/-- **Rotated convex integral representation of the operator norm for normal operators**: if
`A : H →L[ℂ] H` is normal on a complex Hilbert space, then `‖A‖` equals the supremum over `θ : ℝ`
of `∫ t in 0..1, ((1 - t) • (exp (θ * I) • A) + t • (exp (-θ * I) • A†)).numericalRadius`. -/
theorem opNorm_eq_sSup_integral_convex_exp_of_isStarNormal (A : H →L[ℂ] H) (hA : IsStarNormal A) :
    ‖A‖ =
      sSup (Set.range fun θ : ℝ ↦ ∫ t in (0 : ℝ)..1,
        ((1 - t) • (Complex.exp ((θ : ℂ) * Complex.I) • A) +
          t • (Complex.exp (-(θ : ℂ) * Complex.I) • (A†))).numericalRadius) := by
  have hnr : A.numericalRadius = ‖A‖ :=
    @PaperLib.IsStarNormal.numericalRadius_eq_opNorm _ _ _ _ A hA
  rw [← hnr]
  exact numericalRadius_eq_sSup_integral_convex_exp A

/-- **Integral refinement of the imaginary-part numerical-radius bound**: for any bounded operator
`A : H →L[ℂ] H` on a complex Hilbert space,
`‖(ℑ A : H →L[ℂ] H)‖ ≤ ∫ t in 0..1, ((1 - t) • A - t • A†).numericalRadius ≤ A.numericalRadius`. -/
theorem norm_imaginaryPart_le_integral_numericalRadius (A : H →L[ℂ] H) :
    ‖(ℑ A : H →L[ℂ] H)‖ ≤
        ∫ t in (0 : ℝ)..1, ((1 - t) • A - t • (A†)).numericalRadius ∧
      ∫ t in (0 : ℝ)..1, ((1 - t) • A - t • (A†)).numericalRadius ≤ A.numericalRadius := by
  obtain ⟨hlo, hhi⟩ := norm_add_le_two_mul_integral_numericalRadius_blockOp A (-(A†))
  have hlhs : ‖A + -(A†)‖ = 2 * ‖(ℑ A : H →L[ℂ] H)‖ := by
    have him : A + -(A†) = (2 * Complex.I) • (ℑ A : H →L[ℂ] H) := by
      have hA : A = (ℜ A : H →L[ℂ] H) + Complex.I • (ℑ A : H →L[ℂ] H) :=
        (realPart_add_I_smul_imaginaryPart A).symm
      have hAstar : A† = (ℜ A : H →L[ℂ] H) - Complex.I • (ℑ A : H →L[ℂ] H) := by
        have h1 : star A = star ((ℜ A : H →L[ℂ] H) + Complex.I • (ℑ A : H →L[ℂ] H)) :=
          congrArg star hA
        simpa [ContinuousLinearMap.star_eq_adjoint, (ℜ A).2.star_eq, (ℑ A).2.star_eq,
          star_smul, Complex.star_def, sub_eq_add_neg] using h1
      rw [hAstar]
      nth_rw 1 [hA]
      rw [mul_smul, two_smul]
      abel
    rw [him, norm_smul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
  have hint_eq :
      (∫ t in (0 : ℝ)..1,
        (ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) ((1 - t) • A + t • (-(A†)))
          (t • (A†) + (1 - t) • ((-(A†))†)) 0).numericalRadius) =
        ∫ t in (0 : ℝ)..1, ((1 - t) • A - t • (A†)).numericalRadius := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have h12 : (1 - t) • A + t • (-(A†)) = (1 - t) • A - t • (A†) := by
      rw [smul_neg, ← sub_eq_add_neg]
    have h21 : t • (A†) + (1 - t) • ((-(A†))†) = -((1 - t) • A - t • (A†)) := by
      rw [map_neg, ContinuousLinearMap.adjoint_adjoint, smul_neg, ← sub_eq_add_neg, neg_sub]
    rw [h12, h21, PaperLib.ContinuousLinearMap.numericalRadius_blockOp_offDiag_neg]
  have hrhs : (ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) A ((-(A†))†) 0).numericalRadius =
      A.numericalRadius := by
    rw [map_neg, ContinuousLinearMap.adjoint_adjoint,
      PaperLib.ContinuousLinearMap.numericalRadius_blockOp_offDiag_neg]
  rw [hlhs, hint_eq] at hlo
  rw [hint_eq, hrhs] at hhi
  exact ⟨by linarith, by linarith⟩

/-- **Unified symmetric/skew-symmetric integral bound**: for any bounded operator `A : H →L[ℂ] H`
on a complex Hilbert space, the maximum of
`∫ t in 0..1, ((1 - t) • A - t • A†).numericalRadius` and
`∫ t in 0..1, ((1 - t) • A + t • A†).numericalRadius` is at most `A.numericalRadius`. -/
theorem max_integral_numericalRadius_sub_add_adjoint_le (A : H →L[ℂ] H) :
    max (∫ t in (0 : ℝ)..1, ((1 - t) • A - t • (A†)).numericalRadius)
        (∫ t in (0 : ℝ)..1, ((1 - t) • A + t • (A†)).numericalRadius) ≤
      A.numericalRadius :=
  max_le (norm_imaginaryPart_le_integral_numericalRadius A).2
    (norm_realPart_le_integral_numericalRadius A).2

/-- **Minimum integral bound for sums of operators**: for all `S, T : H →L[ℂ] H` on a complex
Hilbert space, `‖S + T‖` is at most twice the minimum of
`∫ t in 0..1, (blockOp 0 ((1 - t) • S + t • T) (t • S† + (1 - t) • T†) 0).numericalRadius` and
`∫ t in 0..1, ‖(1 - t) • S + t • T‖`. -/
theorem norm_add_le_two_mul_min_integral_blockOp_norm (S T : H →L[ℂ] H) :
    ‖S + T‖ ≤
      2 * min
        (∫ t in (0 : ℝ)..1,
          (ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) ((1 - t) • S + t • T)
            (t • (S†) + (1 - t) • (T†)) 0).numericalRadius)
        (∫ t in (0 : ℝ)..1, ‖(1 - t) • S + t • T‖) := by
  rw [mul_min_of_nonneg _ _ (zero_le_two : (0 : ℝ) ≤ 2)]
  exact le_min (norm_add_le_two_mul_integral_numericalRadius_blockOp S T).1
    (norm_op_add_le_two_mul_integral S T)

/-- **Combined block numerical-radius and operator-norm integral refinement**: for all
`S, T : H →L[ℂ] H` on a complex Hilbert space,
`‖S + T‖ + |∫ t in 0..1, (ω(M(S, T, t)) - ‖(1 - t) • S + t • T‖)| ≤`
`∫ t in 0..1, (ω(M(S, T, t)) + ‖(1 - t) • S + t • T‖) ≤ ‖S‖ + ‖T‖`, where
`M(S, T, t) = blockOp 0 ((1 - t) • S + t • T) (t • S† + (1 - t) • T†) 0`. -/
theorem norm_add_add_abs_integral_sub_le_integral_add_le_norm_add (S T : H →L[ℂ] H) :
    ‖S + T‖ +
        |∫ t in (0 : ℝ)..1,
          ((ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) ((1 - t) • S + t • T)
              (t • (S†) + (1 - t) • (T†)) 0).numericalRadius -
            ‖(1 - t) • S + t • T‖)| ≤
      ∫ t in (0 : ℝ)..1,
        ((ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) ((1 - t) • S + t • T)
            (t • (S†) + (1 - t) • (T†)) 0).numericalRadius +
          ‖(1 - t) • S + t • T‖) ∧
      ∫ t in (0 : ℝ)..1,
        ((ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) ((1 - t) • S + t • T)
            (t • (S†) + (1 - t) • (T†)) 0).numericalRadius +
          ‖(1 - t) • S + t • T‖) ≤
        ‖S‖ + ‖T‖ := by
  let f : ℝ → ℝ := fun t ↦
    (ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) ((1 - t) • S + t • T)
      (t • (S†) + (1 - t) • (T†)) 0).numericalRadius
  let g : ℝ → ℝ := fun t ↦ ‖(1 - t) • S + t • T‖
  have hf_int : IntervalIntegrable f MeasureTheory.volume 0 1 :=
    intervalIntegrable_numericalRadius_blockOp_convex S T 0 1
  have hg_int : IntervalIntegrable g MeasureTheory.volume 0 1 :=
    intervalIntegrable_norm_convex S T 0 1
  have hsub : (∫ t in (0 : ℝ)..1, (f t - g t)) =
      (∫ t in (0 : ℝ)..1, f t) - ∫ t in (0 : ℝ)..1, g t :=
    intervalIntegral.integral_sub hf_int hg_int
  have hadd : (∫ t in (0 : ℝ)..1, (f t + g t)) =
      (∫ t in (0 : ℝ)..1, f t) + ∫ t in (0 : ℝ)..1, g t :=
    intervalIntegral.integral_add hf_int hg_int
  change ‖S + T‖ + |∫ t in (0 : ℝ)..1, (f t - g t)| ≤ ∫ t in (0 : ℝ)..1, (f t + g t) ∧
    ∫ t in (0 : ℝ)..1, (f t + g t) ≤ ‖S‖ + ‖T‖
  rw [hsub, hadd]
  constructor
  · have hmin := norm_add_le_two_mul_min_integral_blockOp_norm S T
    change ‖S + T‖ ≤ 2 * min (∫ t in (0 : ℝ)..1, f t) (∫ t in (0 : ℝ)..1, g t) at hmin
    rcases le_total (∫ t in (0 : ℝ)..1, f t) (∫ t in (0 : ℝ)..1, g t) with hle | hle
    · have habs : |(∫ t in (0 : ℝ)..1, f t) - ∫ t in (0 : ℝ)..1, g t| =
          (∫ t in (0 : ℝ)..1, g t) - ∫ t in (0 : ℝ)..1, f t := by
        rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      rw [min_eq_left hle] at hmin
      linarith
    · have habs : |(∫ t in (0 : ℝ)..1, f t) - ∫ t in (0 : ℝ)..1, g t| =
          (∫ t in (0 : ℝ)..1, f t) - ∫ t in (0 : ℝ)..1, g t :=
        abs_of_nonneg (sub_nonneg.mpr hle)
      rw [min_eq_right hle] at hmin
      linarith
  · have hf_le : 2 * ∫ t in (0 : ℝ)..1, f t ≤ ‖S‖ + ‖T‖ := by
      have h1 := (norm_add_le_two_mul_integral_numericalRadius_blockOp S T).2
      have h2 := PaperLib.ContinuousLinearMap.two_mul_numericalRadius_blockOp_le_norm_add_norm S T
      exact h1.trans h2
    have hg_le : 2 * ∫ t in (0 : ℝ)..1, g t ≤ ‖S‖ + ‖T‖ :=
      two_mul_integral_norm_op_le_norm_add_norm S T
    linarith

end BlockOperatorBounds

section Witnesses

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

private lemma jordanShiftFinTwo_adjoint_eq :
    ContinuousLinearMap.jordanShiftFinTwo† =
      InnerProductSpace.rankOne ℂ
        (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))
        (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.jordanShiftFinTwo_def,
    InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
    inner_smul_left, inner_smul_right, ← inner_conj_symm y e₁, mul_comm]

private lemma finTwo_basis_props :
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    ‖e₀‖ = 1 ∧ ‖e₁‖ = 1 ∧ ⟪e₀, e₁⟫_ℂ = 0 ∧ ⟪e₁, e₀⟫_ℂ = 0 ∧
      ⟪e₀, e₀⟫_ℂ = 1 ∧ ⟪e₁, e₁⟫_ℂ = 1 := by
  intro e₀ e₁
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  have he₀ : ‖e₀‖ = 1 := horth.1 0
  have he₁ : ‖e₁‖ = 1 := horth.1 1
  exact ⟨he₀, he₁, horth.2 (by decide), horth.2 (by decide),
    by rw [inner_self_eq_norm_sq_to_K, he₀]; simp,
    by rw [inner_self_eq_norm_sq_to_K, he₁]; simp⟩

private lemma norm_convex_jordanShiftFinTwo_adjoint {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖(1 - t) • ContinuousLinearMap.jordanShiftFinTwo +
        t • (ContinuousLinearMap.jordanShiftFinTwo†)‖ = max (1 - t) t := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  obtain ⟨he₀, he₁, h01, h10, h00, h11⟩ := finTwo_basis_props
  let M : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (1 - t) • ContinuousLinearMap.jordanShiftFinTwo +
      t • (ContinuousLinearMap.jordanShiftFinTwo†)
  have hM_apply : ∀ x : EuclideanSpace ℂ (Fin 2),
      M x = (((1 - t : ℝ) : ℂ) * ⟪e₁, x⟫_ℂ) • e₀ + (((t : ℝ) : ℂ) * ⟪e₀, x⟫_ℂ) • e₁ := by
    intro x
    change ((1 - t) • ContinuousLinearMap.jordanShiftFinTwo +
        t • (ContinuousLinearMap.jordanShiftFinTwo†)) x =
      (((1 - t : ℝ) : ℂ) * ⟪e₁, x⟫_ℂ) • e₀ + (((t : ℝ) : ℂ) * ⟪e₀, x⟫_ℂ) • e₁
    rw [add_apply, smul_apply, smul_apply, jordanShiftFinTwo_adjoint_eq,
      ContinuousLinearMap.jordanShiftFinTwo_def, InnerProductSpace.rankOne_apply,
      InnerProductSpace.rankOne_apply, ← Complex.coe_smul, ← Complex.coe_smul,
      smul_smul, smul_smul]
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  refine le_antisymm ?_ (max_le ?_ ?_)
  · refine M.opNorm_le_bound (le_trans ht0 (le_max_right _ _)) fun x ↦ ?_
    have hperp : ⟪(((1 - t : ℝ) : ℂ) * ⟪e₁, x⟫_ℂ) • e₀,
        (((t : ℝ) : ℂ) * ⟪e₀, x⟫_ℂ) • e₁⟫_ℂ = 0 := by
      rw [inner_smul_left, inner_smul_right, h01, mul_zero, mul_zero]
    have hnorm_sq : ‖M x‖ ^ 2 =
        (1 - t) ^ 2 * ‖⟪e₁, x⟫_ℂ‖ ^ 2 + t ^ 2 * ‖⟪e₀, x⟫_ℂ‖ ^ 2 := by
      rw [hM_apply x]
      have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hperp
      calc ‖(((1 - t : ℝ) : ℂ) * ⟪e₁, x⟫_ℂ) • e₀ + (((t : ℝ) : ℂ) * ⟪e₀, x⟫_ℂ) • e₁‖ ^ 2
          = ‖(((1 - t : ℝ) : ℂ) * ⟪e₁, x⟫_ℂ) • e₀‖ ^ 2 +
              ‖(((t : ℝ) : ℂ) * ⟪e₀, x⟫_ℂ) • e₁‖ ^ 2 := by simpa [sq] using hpyth
        _ = (1 - t) ^ 2 * ‖⟪e₁, x⟫_ℂ‖ ^ 2 + t ^ 2 * ‖⟪e₀, x⟫_ℂ‖ ^ 2 := by
            rw [norm_smul, norm_smul, he₀, he₁, mul_one, mul_one, norm_mul, norm_mul,
              Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht1,
              Real.norm_of_nonneg ht0, mul_pow, mul_pow]
    have hbessel : ‖⟪e₀, x⟫_ℂ‖ ^ 2 + ‖⟪e₁, x⟫_ℂ‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      have hsum := horth.sum_inner_products_le (s := Finset.univ) x
      simpa [Fin.sum_univ_two, e₀, e₁] using hsum
    have hm1 : (1 - t) ^ 2 ≤ (max (1 - t) t) ^ 2 :=
      pow_le_pow_left₀ ht1 (le_max_left _ _) 2
    have hm2 : t ^ 2 ≤ (max (1 - t) t) ^ 2 :=
      pow_le_pow_left₀ ht0 (le_max_right _ _) 2
    have hsq_le : ‖M x‖ ^ 2 ≤ (max (1 - t) t * ‖x‖) ^ 2 := by
      rw [hnorm_sq, mul_pow]
      nlinarith [sq_nonneg ‖⟪e₀, x⟫_ℂ‖, sq_nonneg ‖⟪e₁, x⟫_ℂ‖,
        sq_nonneg (max (1 - t) t)]
    exact (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (le_trans ht0 (le_max_right _ _)) (norm_nonneg _))).mp hsq_le
  · have hle := M.le_opNorm e₁
    rw [hM_apply e₁, h11, h01, mul_one, mul_zero, zero_smul, add_zero, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg ht1, he₀, he₁, mul_one, mul_one] at hle
    exact hle
  · have hle := M.le_opNorm e₀
    rw [hM_apply e₀, h10, h00, mul_zero, zero_smul, zero_add, mul_one, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg ht0, he₁, he₀, mul_one, mul_one] at hle
    exact hle

/-- **General nontrivial-Hilbert-space normal equality witness**: on any nontrivial complex Hilbert
space `H`, the non-self-adjoint normal operator `A = I • 1` realizes exact equality in the
off-diagonal block integral norm identity (`2 * ∫ ... = ‖A‖ = 1`). -/
theorem nontrivial_normal_blockOp_integral_equality
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] :
    let A : H →L[ℂ] H := Complex.I • (1 : H →L[ℂ] H)
    IsStarNormal A ∧ ¬ IsSelfAdjoint A ∧
      2 * ∫ t in (0 : ℝ)..1,
          (ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) ((1 - t) • A) (t • A) 0).numericalRadius =
        ‖A‖ ∧
      ‖A‖ = 1 := by
  intro A
  have hnorm : IsStarNormal A := by
    refine ⟨?_⟩
    rw [Commute, SemiconjBy, ContinuousLinearMap.star_eq_adjoint, map_smulₛₗ,
      ContinuousLinearMap.adjoint_one, starRingEnd_apply, Complex.star_def, Complex.conj_I]
    simp [A]
  have hnsa : ¬ IsSelfAdjoint A := by
    intro hsa
    obtain ⟨v, hv⟩ := exists_ne (0 : H)
    have hv' := DFunLike.congr_fun hsa.adjoint_eq v
    have hadj : A.adjoint = (-Complex.I) • (1 : H →L[ℂ] H) := by
      rw [show A = Complex.I • (1 : H →L[ℂ] H) from rfl, map_smulₛₗ,
        ContinuousLinearMap.adjoint_one, starRingEnd_apply, Complex.star_def,
        Complex.conj_I, neg_smul]
    rw [hadj] at hv'
    simp only [A, smul_apply, one_apply_eq_self] at hv'
    have h2 : (2 * Complex.I) • v = 0 := by
      have : Complex.I • v + Complex.I • v = 0 := by
        calc Complex.I • v + Complex.I • v
            = -((-Complex.I) • v) + Complex.I • v := by rw [neg_smul, neg_neg]
          _ = -(Complex.I • v) + Complex.I • v := by rw [← hv']
          _ = 0 := neg_add_cancel _
      rwa [← two_smul ℂ, smul_smul] at this
    rcases smul_eq_zero.mp h2 with hI | hv0
    · exact Complex.I_ne_zero (by simp at hI)
    · exact hv hv0
  have hAnorm : ‖A‖ = 1 := by simp [A, norm_smul]
  exact ⟨hnorm, hnsa,
    two_mul_integral_numericalRadius_blockOp_eq_opNorm_of_isStarNormal A hnorm, hAnorm⟩

/-- **General nontrivial-Hilbert-space strict two-sided witness**: on any nontrivial complex
Hilbert space `H`, taking `S = 1` and `T = I • 1` makes both inequalities in the off-diagonal
block integral refinement and in the combined sum–difference refinement strictly hold, with
`‖S + T‖ = √2 < 2 * ∫ ... < 2 = 2 * ω([[0, S], [T†, 0]]) = ‖S‖ + ‖T‖`. -/
theorem nontrivial_blockOp_integral_strict_two_sided
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] :
    let S : H →L[ℂ] H := 1
    let T : H →L[ℂ] H := Complex.I • (1 : H →L[ℂ] H)
    ‖S + T‖ <
        2 * ∫ t in (0 : ℝ)..1,
          (ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) ((1 - t) • S + t • T)
            (t • (S†) + (1 - t) • (T†)) 0).numericalRadius ∧
      2 * ∫ t in (0 : ℝ)..1,
          (ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) ((1 - t) • S + t • T)
            (t • (S†) + (1 - t) • (T†)) 0).numericalRadius <
        2 * (ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) S (T†) 0).numericalRadius ∧
      ‖S + T‖ +
          |∫ t in (0 : ℝ)..1,
            ((ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) ((1 - t) • S + t • T)
                (t • (S†) + (1 - t) • (T†)) 0).numericalRadius -
              ‖(1 - t) • S + t • T‖)| <
        ∫ t in (0 : ℝ)..1,
          ((ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) ((1 - t) • S + t • T)
              (t • (S†) + (1 - t) • (T†)) 0).numericalRadius +
            ‖(1 - t) • S + t • T‖) ∧
      ∫ t in (0 : ℝ)..1,
          ((ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) ((1 - t) • S + t • T)
              (t • (S†) + (1 - t) • (T†)) 0).numericalRadius +
            ‖(1 - t) • S + t • T‖) <
        ‖S‖ + ‖T‖ := by
  intro S T
  let z : ℝ → ℂ := fun t ↦ ((1 - t : ℝ) : ℂ) + (t : ℂ) * Complex.I
  have hST_t : ∀ t : ℝ, (1 - t) • S + t • T = z t • (1 : H →L[ℂ] H) := fun t ↦ by
    change (1 - t) • (1 : H →L[ℂ] H) + t • (Complex.I • (1 : H →L[ℂ] H)) =
      (((1 - t : ℝ) : ℂ) + (t : ℂ) * Complex.I) • (1 : H →L[ℂ] H)
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul]
  have hST_adj_t : ∀ t : ℝ,
      t • (S†) + (1 - t) • (T†) = (-Complex.I * z t) • (1 : H →L[ℂ] H) := fun t ↦ by
    have hSadj : S† = (1 : H →L[ℂ] H) := ContinuousLinearMap.adjoint_one
    have hTadj : T† = (-Complex.I) • (1 : H →L[ℂ] H) := by
      rw [show T = Complex.I • (1 : H →L[ℂ] H) from rfl, map_smulₛₗ,
        ContinuousLinearMap.adjoint_one, starRingEnd_apply, Complex.star_def,
        Complex.conj_I, neg_smul]
    rw [hSadj, hTadj, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul]
    congr 1
    simp only [z]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hnorm_z : ∀ t : ℝ, ‖z t‖ = √((1 - t) ^ 2 + t ^ 2) := fun t ↦ by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [z, sq]
  have hnorm_t : ∀ t : ℝ, ‖(1 - t) • S + t • T‖ = √((1 - t) ^ 2 + t ^ 2) := fun t ↦ by
    rw [hST_t t, norm_smul, norm_one, mul_one, hnorm_z t]
  have hnr_t : ∀ t : ℝ,
      (ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) ((1 - t) • S + t • T)
        (t • (S†) + (1 - t) • (T†)) 0).numericalRadius = √((1 - t) ^ 2 + t ^ 2) := fun t ↦ by
    let M : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
      ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) ((1 - t) • S + t • T)
        (t • (S†) + (1 - t) • (T†)) 0
    refine le_antisymm ?_ ?_
    · have hupper := PaperLib.ContinuousLinearMap.two_mul_numericalRadius_blockOp_le_norm_add_norm
        ((1 - t) • S + t • T) ((t • (S†) + (1 - t) • (T†))†)
      rw [ContinuousLinearMap.adjoint_adjoint, LinearIsometryEquiv.norm_map, hST_t t, hST_adj_t t,
        norm_smul, norm_smul, norm_one, mul_one, mul_one, norm_mul, norm_neg, Complex.norm_I,
        one_mul, hnorm_z t] at hupper
      rw [hST_t t, hST_adj_t t]
      linarith
    · obtain ⟨w, hw0⟩ := exists_ne (0 : H)
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      let v : H := ((‖w‖⁻¹ : ℝ) : ℂ) • w
      have hv : ‖v‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
          inv_mul_cancel₀ hw_pos.ne']
      let α : ℂ := ((1 / √2 : ℝ) : ℂ) * (1 - Complex.I)
      have hα_norm : ‖α‖ = 1 := by
        have h1I : ‖(1 : ℂ) - Complex.I‖ = √2 := by
          rw [Complex.norm_def, Complex.normSq_apply]
          norm_num
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), h1I,
          one_div, inv_mul_cancel₀ (Real.sqrt_pos.mpr zero_lt_two).ne']
      have hv_norm : ‖α • v‖ = 1 := by rw [norm_smul, hα_norm, hv, mul_one]
      let u : WithLp 2 (H × H) := ((1 / √2 : ℝ) : ℂ) • WithLp.toLp 2 (v, α • v)
      have hu : ‖u‖ = 1 := by
        have hsq : ‖u‖ ^ 2 = 1 := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
            WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]
          dsimp only
          rw [hv, hv_norm]
          norm_num
        exact (sq_eq_sq₀ (norm_nonneg u) zero_le_one).mp (by rw [hsq, one_pow])
      have hquad : ⟪u, M u⟫_ℂ = z t * α := by
        have hM_eq : M = ContinuousLinearMap.blockOp (0 : H →L[ℂ] H)
            (z t • (1 : H →L[ℂ] H)) ((-Complex.I * z t) • (1 : H →L[ℂ] H)) 0 := by
          change ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) ((1 - t) • S + t • T)
              (t • (S†) + (1 - t) • (T†)) 0 = _
          rw [hST_t t, hST_adj_t t]
        have hvv : ⟪v, v⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; simp
        have hinner0 : ⟪WithLp.toLp 2 (v, α • v), M (WithLp.toLp 2 (v, α • v))⟫_ℂ =
            2 * z t * α := by
          rw [hM_eq, ContinuousLinearMap.inner_blockOp_apply]
          simp only [WithLp.toLp_fst, WithLp.toLp_snd, zero_apply, inner_zero_right, zero_add,
            add_zero, smul_apply, one_apply_eq_self, inner_smul_left, inner_smul_right]
          have hconj_α : conj α = ((1 / √2 : ℝ) : ℂ) * (1 + Complex.I) := by
            simp only [α, map_mul, Complex.conj_ofReal, map_sub, map_one, Complex.conj_I]
            ring
          rw [hvv, mul_one, hconj_α]
          dsimp only [α]
          simp only [one_div, Complex.ofReal_inv]
          ring_nf
          rw [Complex.I_sq]
          ring
        have hcoef : ((1 / √2 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) * 2 = 1 := by
          rw [← Complex.ofReal_mul, ← sq, div_pow, one_pow, Real.sq_sqrt zero_le_two]
          push_cast
          ring
        rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, hinner0]
        calc ((1 / √2 : ℝ) : ℂ) * (((1 / √2 : ℝ) : ℂ) * (2 * z t * α))
            = (((1 / √2 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) * 2) * (z t * α) := by ring
          _ = z t * α := by rw [hcoef, one_mul]
      have hle := M.norm_inner_apply_self_le_numericalRadius u
      rw [hu, one_pow, mul_one, hquad, norm_mul, hα_norm, mul_one, hnorm_z t] at hle
      exact hle
  have hsum_norm : ‖S + T‖ = √2 := by
    have hcomb : S + T = (1 + Complex.I) • (1 : H →L[ℂ] H) := by
      change (1 : H →L[ℂ] H) + Complex.I • (1 : H →L[ℂ] H) =
        (1 + Complex.I) • (1 : H →L[ℂ] H)
      rw [add_smul, one_smul]
    have hnorm1I : ‖(1 : ℂ) + Complex.I‖ = √2 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      norm_num
    rw [hcomb, norm_smul, norm_one, mul_one, hnorm1I]
  have hblock0_nr : (ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) S (T†) 0).numericalRadius = 1 := by
    have h0 := hnr_t 0
    have heq : ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) S (T†) 0 =
        ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) ((1 - (0 : ℝ)) • S + (0 : ℝ) • T)
          ((0 : ℝ) • (S†) + (1 - (0 : ℝ)) • (T†)) 0 := by
      simp
    rw [heq, h0]
    norm_num
  have hint_eq_nr :
      (∫ t in (0 : ℝ)..1,
        (ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) ((1 - t) • S + t • T)
          (t • (S†) + (1 - t) • (T†)) 0).numericalRadius) =
        ∫ t in (0 : ℝ)..1, √((1 - t) ^ 2 + t ^ 2) :=
    intervalIntegral.integral_congr fun t _ ↦ hnr_t t
  have hint_eq_norm :
      (∫ t in (0 : ℝ)..1, ‖(1 - t) • S + t • T‖) =
        ∫ t in (0 : ℝ)..1, √((1 - t) ^ 2 + t ^ 2) :=
    intervalIntegral.integral_congr fun t _ ↦ hnorm_t t
  have hint_sub :
      (∫ t in (0 : ℝ)..1,
        ((ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) ((1 - t) • S + t • T)
            (t • (S†) + (1 - t) • (T†)) 0).numericalRadius -
          ‖(1 - t) • S + t • T‖)) = 0 := by
    have hzero :
        (∫ t in (0 : ℝ)..1,
          ((ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) ((1 - t) • S + t • T)
              (t • (S†) + (1 - t) • (T†)) 0).numericalRadius -
            ‖(1 - t) • S + t • T‖)) =
          ∫ _ in (0 : ℝ)..1, (0 : ℝ) :=
      intervalIntegral.integral_congr fun t _ ↦ by rw [hnr_t t, hnorm_t t, sub_self]
    rw [hzero]
    simp
  have hint_add :
      (∫ t in (0 : ℝ)..1,
        ((ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) ((1 - t) • S + t • T)
            (t • (S†) + (1 - t) • (T†)) 0).numericalRadius +
          ‖(1 - t) • S + t • T‖)) =
        2 * ∫ t in (0 : ℝ)..1, √((1 - t) ^ 2 + t ^ 2) := by
    rw [intervalIntegral.integral_add (intervalIntegrable_numericalRadius_blockOp_convex S T 0 1)
        (intervalIntegrable_norm_convex S T 0 1),
      hint_eq_nr, hint_eq_norm, ← two_mul]
  have hsqrt_cont : ContinuousOn (fun t : ℝ ↦ √((1 - t) ^ 2 + t ^ 2)) (Set.Icc 0 1) :=
    (((continuous_const.sub continuous_id).pow 2).add (continuous_id.pow 2)).sqrt.continuousOn
  have hlt_lo : √2 < 2 * ∫ t in (0 : ℝ)..1, √((1 - t) ^ 2 + t ^ 2) := by
    have hconst : (∫ _ in (0 : ℝ)..1, (√2 / 2 : ℝ)) = √2 / 2 := by simp
    have hlt : (∫ _ in (0 : ℝ)..1, (√2 / 2 : ℝ)) <
        ∫ t in (0 : ℝ)..1, √((1 - t) ^ 2 + t ^ 2) :=
      intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        zero_lt_one continuousOn_const hsqrt_cont ?_ ⟨0, Set.left_mem_Icc.mpr zero_le_one, ?_⟩
    · rw [hconst] at hlt
      linarith
    · intro t _
      have hsq : (1 / 2 : ℝ) ≤ (1 - t) ^ 2 + t ^ 2 := by nlinarith [sq_nonneg (t - 1 / 2)]
      have hsqrt : √(1 / 2 : ℝ) ≤ √((1 - t) ^ 2 + t ^ 2) := Real.sqrt_le_sqrt hsq
      have hsqrt_half : √2 / 2 = √(1 / 2 : ℝ) := by
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one,
          show (1 : ℝ) / √2 = √2 / 2 by
            rw [div_eq_div_iff (ne_of_gt (Real.sqrt_pos.mpr zero_lt_two)) two_ne_zero,
              one_mul, ← sq, Real.sq_sqrt zero_le_two]]
      linarith
    · norm_num
      have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      nlinarith [Real.sqrt_nonneg 2]
  have hlt_hi : 2 * ∫ t in (0 : ℝ)..1, √((1 - t) ^ 2 + t ^ 2) < 2 := by
    have hconst : (∫ _ in (0 : ℝ)..1, (1 : ℝ)) = 1 := by simp
    have hlt : (∫ t in (0 : ℝ)..1, √((1 - t) ^ 2 + t ^ 2)) <
        ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
      intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        zero_lt_one hsqrt_cont continuousOn_const ?_ ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    · rw [hconst] at hlt
      linarith
    · intro t ht
      have hsq : (1 - t) ^ 2 + t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      simpa using Real.sqrt_le_sqrt hsq
    · rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have hST_sum : ‖S‖ + ‖T‖ = 2 := by
    simp [S, T, norm_smul]
    norm_num
  rw [hint_eq_nr, hint_sub, abs_zero, add_zero, hint_add, hsum_norm, hblock0_nr, hST_sum]
  exact ⟨hlt_lo, by linarith, hlt_lo, hlt_hi⟩

/-- **Concrete strict two-sided witness for the block lower bound on `EuclideanSpace ℂ (Fin 2)`**:
for `J = ContinuousLinearMap.jordanShiftFinTwo`,
`J.numericalRadius = 1 / 2 < 3 / 4 < 1 = ‖J‖`, where `3 / 4` is the off-diagonal block integral
`2 * ∫ t in 0..1, (blockOp 0 ((1 - t) • J) (t • J) 0).numericalRadius`. -/
theorem jordanShiftFinTwo_blockOp_integral_strict_refinement :
    let J := ContinuousLinearMap.jordanShiftFinTwo
    J.numericalRadius = 1 / 2 ∧
      2 * ∫ t in (0 : ℝ)..1,
          (ContinuousLinearMap.blockOp (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ]
            EuclideanSpace ℂ (Fin 2)) ((1 - t) • J) (t • J) 0).numericalRadius = 3 / 4 ∧
      ‖J‖ = 1 ∧
      J.numericalRadius <
        2 * ∫ t in (0 : ℝ)..1,
          (ContinuousLinearMap.blockOp (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ]
            EuclideanSpace ℂ (Fin 2)) ((1 - t) • J) (t • J) 0).numericalRadius ∧
      2 * ∫ t in (0 : ℝ)..1,
          (ContinuousLinearMap.blockOp (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ]
            EuclideanSpace ℂ (Fin 2)) ((1 - t) • J) (t • J) 0).numericalRadius < ‖J‖ := by
  intro J
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  obtain ⟨he₀, he₁, h01, h10, h00, h11⟩ := finTwo_basis_props
  have hnr_t : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (ContinuousLinearMap.blockOp (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ]
        EuclideanSpace ℂ (Fin 2)) ((1 - t) • J) (t • J) 0).numericalRadius =
        max (1 - t) t / 2 := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    let M : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) →L[ℂ]
        WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) :=
      ContinuousLinearMap.blockOp 0 ((1 - t) • J) (t • J) 0
    have hJ_inner : ∀ u v : EuclideanSpace ℂ (Fin 2), ⟪u, J v⟫_ℂ = ⟪u, e₀⟫_ℂ * ⟪e₁, v⟫_ℂ :=
      fun u v ↦ by
        rw [show J = ContinuousLinearMap.jordanShiftFinTwo from rfl,
          ContinuousLinearMap.jordanShiftFinTwo_def, InnerProductSpace.rankOne_apply,
          inner_smul_right, mul_comm]
    refine le_antisymm ?_ ?_
    · rw [ContinuousLinearMap.numericalRadius_le_iff (by positivity)]
      intro z hz
      have hzsq : ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 = 1 := by
        rw [← WithLp.prod_norm_sq_eq_of_L2, hz, one_pow]
      have hbx : ‖⟪e₀, z.fst⟫_ℂ‖ ^ 2 + ‖⟪e₁, z.fst⟫_ℂ‖ ^ 2 ≤ ‖z.fst‖ ^ 2 := by
        simpa [Fin.sum_univ_two, e₀, e₁] using
          horth.sum_inner_products_le (s := Finset.univ) z.fst
      have hby : ‖⟪e₀, z.snd⟫_ℂ‖ ^ 2 + ‖⟪e₁, z.snd⟫_ℂ‖ ^ 2 ≤ ‖z.snd‖ ^ 2 := by
        simpa [Fin.sum_univ_two, e₀, e₁] using
          horth.sum_inner_products_le (s := Finset.univ) z.snd
      have hquad : ⟪z, M z⟫_ℂ =
          (((1 - t : ℝ) : ℂ) * (⟪z.fst, e₀⟫_ℂ * ⟪e₁, z.snd⟫_ℂ)) +
            (((t : ℝ) : ℂ) * (⟪z.snd, e₀⟫_ℂ * ⟪e₁, z.fst⟫_ℂ)) := by
        rw [ContinuousLinearMap.inner_blockOp_apply]
        simp only [zero_apply, inner_zero_right, zero_add, add_zero, smul_apply,
          ← Complex.coe_smul, inner_smul_right, hJ_inner]
      calc ‖⟪z, M z⟫_ℂ‖
          ≤ ‖(((1 - t : ℝ) : ℂ) * (⟪z.fst, e₀⟫_ℂ * ⟪e₁, z.snd⟫_ℂ))‖ +
              ‖(((t : ℝ) : ℂ) * (⟪z.snd, e₀⟫_ℂ * ⟪e₁, z.fst⟫_ℂ))‖ := by
              rw [hquad]; exact norm_add_le _ _
        _ = (1 - t) * (‖⟪e₀, z.fst⟫_ℂ‖ * ‖⟪e₁, z.snd⟫_ℂ‖) +
              t * (‖⟪e₀, z.snd⟫_ℂ‖ * ‖⟪e₁, z.fst⟫_ℂ‖) := by
              rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_of_nonneg ht1, Real.norm_of_nonneg ht0,
                norm_inner_symm z.fst e₀, norm_inner_symm z.snd e₀]
        _ ≤ max (1 - t) t * (‖⟪e₀, z.fst⟫_ℂ‖ * ‖⟪e₁, z.snd⟫_ℂ‖ +
              ‖⟪e₀, z.snd⟫_ℂ‖ * ‖⟪e₁, z.fst⟫_ℂ‖) := by
              have h1 : (1 - t) * (‖⟪e₀, z.fst⟫_ℂ‖ * ‖⟪e₁, z.snd⟫_ℂ‖) ≤
                  max (1 - t) t * (‖⟪e₀, z.fst⟫_ℂ‖ * ‖⟪e₁, z.snd⟫_ℂ‖) :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
              have h2 : t * (‖⟪e₀, z.snd⟫_ℂ‖ * ‖⟪e₁, z.fst⟫_ℂ‖) ≤
                  max (1 - t) t * (‖⟪e₀, z.snd⟫_ℂ‖ * ‖⟪e₁, z.fst⟫_ℂ‖) :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
              linarith
        _ ≤ max (1 - t) t * (1 / 2) := by
              refine mul_le_mul_of_nonneg_left ?_ (le_trans ht0 (le_max_right _ _))
              nlinarith [sq_nonneg (‖⟪e₀, z.fst⟫_ℂ‖ - ‖⟪e₁, z.snd⟫_ℂ‖),
                sq_nonneg (‖⟪e₀, z.snd⟫_ℂ‖ - ‖⟪e₁, z.fst⟫_ℂ‖), hbx, hby, hzsq]
        _ = max (1 - t) t / 2 := by ring
    · have hu_norm : ∀ a b : EuclideanSpace ℂ (Fin 2), ‖a‖ = 1 → ‖b‖ = 1 →
          ‖((1 / √2 : ℝ) : ℂ) • WithLp.toLp 2 (a, b)‖ = 1 := fun a b ha hb ↦ by
        have hsq : ‖((1 / √2 : ℝ) : ℂ) • WithLp.toLp 2 (a, b)‖ ^ 2 = 1 := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
            WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, ha, hb]
          norm_num
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [hsq, one_pow])
      have hcoef : ((1 / √2 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) = 1 / 2 := by
        rw [← Complex.ofReal_mul, ← sq, div_pow, one_pow, Real.sq_sqrt zero_le_two]
        push_cast
        ring
      let u₁ : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) :=
        ((1 / √2 : ℝ) : ℂ) • WithLp.toLp 2 (e₀, e₁)
      let u₂ : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) :=
        ((1 / √2 : ℝ) : ℂ) • WithLp.toLp 2 (e₁, e₀)
      have hq1 : ⟪u₁, M u₁⟫_ℂ = (((1 - t) / 2 : ℝ) : ℂ) := by
        rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
          ContinuousLinearMap.inner_blockOp_apply]
        simp only [WithLp.toLp_fst, WithLp.toLp_snd, zero_apply, inner_zero_right, zero_add,
          add_zero, smul_apply, ← Complex.coe_smul, inner_smul_right, hJ_inner]
        dsimp only [e₀, e₁]
        rw [h00, h11, h10, ← mul_assoc, hcoef]
        push_cast
        ring
      have hq2 : ⟪u₂, M u₂⟫_ℂ = ((t / 2 : ℝ) : ℂ) := by
        rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
          ContinuousLinearMap.inner_blockOp_apply]
        simp only [WithLp.toLp_fst, WithLp.toLp_snd, zero_apply, inner_zero_right, zero_add,
          add_zero, smul_apply, ← Complex.coe_smul, inner_smul_right, hJ_inner]
        dsimp only [e₀, e₁]
        rw [h00, h11, h10, ← mul_assoc, hcoef]
        push_cast
        ring
      have hb1 := M.norm_inner_apply_self_le_numericalRadius u₁
      rw [hu_norm e₀ e₁ he₀ he₁, one_pow, mul_one, hq1, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)] at hb1
      have hb2 := M.norm_inner_apply_self_le_numericalRadius u₂
      rw [hu_norm e₁ e₀ he₁ he₀, one_pow, mul_one, hq2, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)] at hb2
      rw [div_le_iff₀ zero_lt_two]
      exact max_le (by linarith) (by linarith)
  have hint_eq :
      2 * ∫ t in (0 : ℝ)..1,
          (ContinuousLinearMap.blockOp (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ]
            EuclideanSpace ℂ (Fin 2)) ((1 - t) • J) (t • J) 0).numericalRadius = 3 / 4 := by
    have hcongr :
        (∫ t in (0 : ℝ)..1,
          (ContinuousLinearMap.blockOp (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ]
            EuclideanSpace ℂ (Fin 2)) ((1 - t) • J) (t • J) 0).numericalRadius) =
          ∫ t in (0 : ℝ)..1, max (1 - t) t / 2 := by
      refine intervalIntegral.integral_congr ?_
      rw [Set.uIcc_of_le zero_le_one]
      exact fun t ht ↦ hnr_t t ht
    rw [hcongr]
    have hdiv : (∫ t in (0 : ℝ)..1, max (1 - t) t / 2) =
        (∫ t in (0 : ℝ)..1, max (1 - t) t) / 2 :=
      intervalIntegral.integral_div 2 (fun t : ℝ ↦ max (1 - t) t)
    rw [hdiv, integral_max_sub_id_zero_one]
    norm_num
  have hJ_nr : J.numericalRadius = 1 / 2 := ContinuousLinearMap.numericalRadius_jordanShiftFinTwo
  have hJ_norm : ‖J‖ = 1 := ContinuousLinearMap.norm_jordanShiftFinTwo
  exact ⟨hJ_nr, hint_eq, hJ_norm, by linarith, by linarith⟩

private lemma numericalRadius_blockOp_offDiag_self
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (A : H →L[ℂ] H) :
    (ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) A A 0).numericalRadius =
      A.numericalRadius := by
  let M : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
    ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) A A 0
  refine le_antisymm ?_ ?_
  · rw [ContinuousLinearMap.numericalRadius_le_iff
      (ContinuousLinearMap.numericalRadius_nonneg A)]
    intro z hz
    have hpol : 2 * ⟪z, M z⟫_ℂ =
        ⟪z.fst + z.snd, A (z.fst + z.snd)⟫_ℂ - ⟪z.fst - z.snd, A (z.fst - z.snd)⟫_ℂ := by
      dsimp only [M]
      rw [ContinuousLinearMap.inner_blockOp_apply]
      simp only [zero_apply, inner_zero_right, zero_add, add_zero,
        map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
      ring
    have hnorm_pol : 2 * ‖⟪z, M z⟫_ℂ‖ ≤
        A.numericalRadius * (‖z.fst + z.snd‖ ^ 2 + ‖z.fst - z.snd‖ ^ 2) := by
      calc 2 * ‖⟪z, M z⟫_ℂ‖
          = ‖(2 : ℂ) * ⟪z, M z⟫_ℂ‖ := by
              rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
        _ = ‖⟪z.fst + z.snd, A (z.fst + z.snd)⟫_ℂ - ⟪z.fst - z.snd, A (z.fst - z.snd)⟫_ℂ‖ := by
              rw [hpol]
        _ ≤ ‖⟪z.fst + z.snd, A (z.fst + z.snd)⟫_ℂ‖ + ‖⟪z.fst - z.snd, A (z.fst - z.snd)⟫_ℂ‖ :=
              norm_sub_le _ _
        _ ≤ A.numericalRadius * ‖z.fst + z.snd‖ ^ 2 +
              A.numericalRadius * ‖z.fst - z.snd‖ ^ 2 :=
              add_le_add (A.norm_inner_apply_self_le_numericalRadius _)
                (A.norm_inner_apply_self_le_numericalRadius _)
        _ = A.numericalRadius * (‖z.fst + z.snd‖ ^ 2 + ‖z.fst - z.snd‖ ^ 2) := by ring
    have hpar : ‖z.fst + z.snd‖ ^ 2 + ‖z.fst - z.snd‖ ^ 2 = 2 := by
      have hp := parallelogram_law_with_norm ℂ z.fst z.snd
      have hsq : ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 = 1 := by
        rw [← WithLp.prod_norm_sq_eq_of_L2, hz, one_pow]
      linarith
    rw [hpar] at hnorm_pol
    linarith
  · rw [ContinuousLinearMap.numericalRadius_le_iff
      (ContinuousLinearMap.numericalRadius_nonneg M)]
    intro x hx
    let z : WithLp 2 (H × H) := ((1 / √2 : ℝ) : ℂ) • WithLp.toLp 2 (x, x)
    have hz : ‖z‖ = 1 := by
      have hsq : ‖z‖ ^ 2 = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
          WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, hx,
          div_pow, one_pow, Real.sq_sqrt zero_le_two]
        norm_num
      exact (sq_eq_sq₀ (norm_nonneg z) zero_le_one).mp (by rw [hsq, one_pow])
    have hquad : ⟪z, M z⟫_ℂ = ⟪x, A x⟫_ℂ := by
      dsimp only [z, M]
      rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
        ContinuousLinearMap.inner_blockOp_apply]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, zero_apply,
        inner_zero_right, zero_add, add_zero]
      have hcoef : ((1 / √2 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) * 2 = 1 := by
        rw [← Complex.ofReal_mul, ← sq, div_pow, one_pow, Real.sq_sqrt zero_le_two]
        push_cast
        ring
      calc ((1 / √2 : ℝ) : ℂ) * (((1 / √2 : ℝ) : ℂ) * (⟪x, A x⟫_ℂ + ⟪x, A x⟫_ℂ))
          = (((1 / √2 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) * 2) * ⟪x, A x⟫_ℂ := by ring
        _ = ⟪x, A x⟫_ℂ := by rw [hcoef, one_mul]
    have hle := M.norm_inner_apply_self_le_numericalRadius z
    rw [hz, one_pow, mul_one, hquad] at hle
    exact hle

/-- **Concrete nonzero-gap and strict upper-bound witness on `EuclideanSpace ℂ (Fin 2)`**:
taking `S = jordanShiftFinTwo` and `T = jordanShiftFinTwo†` yields a strictly positive gap
`|∫ (ω(M(t)) - ‖(1 - t) • S + t • T‖)| = 1 / 4 > 0`, strict improvement in the minimum
integral bound (`∫ ω = 1 / 2 < 3 / 4 = ∫ ‖·‖`), and strict upper inequality
`∫ (ω(M(t)) + ‖(1 - t) • S + t • T‖) = 5 / 4 < 2 = ‖S‖ + ‖T‖`. -/
theorem jordanShiftFinTwo_blockOp_gap_strict_witness :
    let S := ContinuousLinearMap.jordanShiftFinTwo
    let T := ContinuousLinearMap.jordanShiftFinTwo†
    ‖S + T‖ = 1 ∧
      (∫ t in (0 : ℝ)..1,
        (ContinuousLinearMap.blockOp (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ]
          EuclideanSpace ℂ (Fin 2)) ((1 - t) • S + t • T)
          (t • (S†) + (1 - t) • (T†)) 0).numericalRadius) = 1 / 2 ∧
      (∫ t in (0 : ℝ)..1, ‖(1 - t) • S + t • T‖) = 3 / 4 ∧
      |∫ t in (0 : ℝ)..1,
        ((ContinuousLinearMap.blockOp (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ]
            EuclideanSpace ℂ (Fin 2)) ((1 - t) • S + t • T)
            (t • (S†) + (1 - t) • (T†)) 0).numericalRadius -
          ‖(1 - t) • S + t • T‖)| = 1 / 4 ∧
      ∫ t in (0 : ℝ)..1,
        ((ContinuousLinearMap.blockOp (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ]
            EuclideanSpace ℂ (Fin 2)) ((1 - t) • S + t • T)
            (t • (S†) + (1 - t) • (T†)) 0).numericalRadius +
          ‖(1 - t) • S + t • T‖) = 5 / 4 ∧
      ‖S‖ + ‖T‖ = 2 := by
  intro S T
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  obtain ⟨he₀, he₁, h01, h10, h00, h11⟩ := finTwo_basis_props
  have hsum_norm : ‖S + T‖ = 1 := by
    have hhalf := norm_convex_jordanShiftFinTwo_adjoint (t := 1 / 2) (by constructor <;> norm_num)
    have hrew : (1 - (1 / 2 : ℝ)) • S + (1 / 2 : ℝ) • T = (1 / 2 : ℝ) • (S + T) := by
      rw [smul_add]
      norm_num
    rw [hrew, norm_smul, Real.norm_of_nonneg (by positivity)] at hhalf
    norm_num at hhalf
    linarith
  have hnr_t : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (ContinuousLinearMap.blockOp (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ]
        EuclideanSpace ℂ (Fin 2)) ((1 - t) • S + t • T)
        (t • (S†) + (1 - t) • (T†)) 0).numericalRadius = 1 / 2 := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have h21 : t • (S†) + (1 - t) • (T†) = (1 - t) • S + t • T := by
      rw [show T = S† from rfl, ContinuousLinearMap.adjoint_adjoint, add_comm]
    rw [h21, numericalRadius_blockOp_offDiag_self]
    refine le_antisymm ?_ ?_
    · calc ((1 - t) • S + t • T).numericalRadius
          ≤ ((1 - t) • S).numericalRadius + (t • T).numericalRadius :=
            ContinuousLinearMap.numericalRadius_add_le _ _
        _ = (1 - t) * S.numericalRadius + t * T.numericalRadius := by
            rw [← Complex.coe_smul, ← Complex.coe_smul,
              ContinuousLinearMap.numericalRadius_smul, ContinuousLinearMap.numericalRadius_smul,
              Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht1,
              Real.norm_of_nonneg ht0]
        _ = 1 / 2 := by
            rw [show T = S† from rfl, ContinuousLinearMap.numericalRadius_adjoint,
              show S = ContinuousLinearMap.jordanShiftFinTwo from rfl,
              ContinuousLinearMap.numericalRadius_jordanShiftFinTwo]
            ring
    · let u : EuclideanSpace ℂ (Fin 2) := ((1 / √2 : ℝ) : ℂ) • (e₀ + e₁)
      have hu : ‖u‖ = 1 := by
        have hperp : ⟪e₀, e₁⟫_ℂ = 0 := h01
        have hsq : ‖u‖ ^ 2 = 1 := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
          have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero e₀ e₁ hperp
          have hsum_sq : ‖e₀ + e₁‖ ^ 2 = 2 := by
            calc ‖e₀ + e₁‖ ^ 2
                = ‖e₀‖ ^ 2 + ‖e₁‖ ^ 2 := by simpa [sq] using hpyth
              _ = 2 := by rw [he₀, he₁]; norm_num
          rw [hsum_sq, div_pow, one_pow, Real.sq_sqrt zero_le_two]
          norm_num
        exact (sq_eq_sq₀ (norm_nonneg u) zero_le_one).mp (by rw [hsq, one_pow])
      have hquad : ⟪u, ((1 - t) • S + t • T) u⟫_ℂ = (1 / 2 : ℂ) := by
        have hSu : S u = ((1 / √2 : ℝ) : ℂ) • e₀ := by
          change ContinuousLinearMap.jordanShiftFinTwo u = ((1 / √2 : ℝ) : ℂ) • e₀
          rw [ContinuousLinearMap.jordanShiftFinTwo_def, InnerProductSpace.rankOne_apply]
          change ⟪e₁, ((1 / √2 : ℝ) : ℂ) • (e₀ + e₁)⟫_ℂ • e₀ = ((1 / √2 : ℝ) : ℂ) • e₀
          rw [inner_smul_right, inner_add_right, h10, h11, zero_add, mul_one]
        have hTu : T u = ((1 / √2 : ℝ) : ℂ) • e₁ := by
          change (ContinuousLinearMap.jordanShiftFinTwo†) u = ((1 / √2 : ℝ) : ℂ) • e₁
          rw [jordanShiftFinTwo_adjoint_eq, InnerProductSpace.rankOne_apply]
          change ⟪e₀, ((1 / √2 : ℝ) : ℂ) • (e₀ + e₁)⟫_ℂ • e₁ = ((1 / √2 : ℝ) : ℂ) • e₁
          rw [inner_smul_right, inner_add_right, h00, h01, add_zero, mul_one]
        have hue₀ : ⟪u, e₀⟫_ℂ = ((1 / √2 : ℝ) : ℂ) := by
          dsimp only [u]
          rw [inner_smul_left, inner_add_left, h00, h10, add_zero, mul_one, Complex.conj_ofReal]
        have hue₁ : ⟪u, e₁⟫_ℂ = ((1 / √2 : ℝ) : ℂ) := by
          dsimp only [u]
          rw [inner_smul_left, inner_add_left, h01, h11, zero_add, mul_one, Complex.conj_ofReal]
        have hsq2 : ((1 / √2 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) = 1 / 2 := by
          rw [← Complex.ofReal_mul, ← sq, div_pow, one_pow, Real.sq_sqrt zero_le_two]
          push_cast
          ring
        rw [add_apply, smul_apply, smul_apply, hSu, hTu, inner_add_right,
          ← Complex.coe_smul, ← Complex.coe_smul, inner_smul_right, inner_smul_right,
          inner_smul_right, inner_smul_right, hue₀, hue₁]
        calc (((1 - t : ℝ) : ℂ) * (((1 / √2 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ))) +
              (((t : ℝ) : ℂ) * (((1 / √2 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ)))
            = (((1 - t : ℝ) : ℂ) + (t : ℂ)) * (((1 / √2 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ)) := by
              ring
          _ = 1 / 2 := by rw [hsq2]; push_cast; ring
      have hle := ((1 - t) • S + t • T).norm_inner_apply_self_le_numericalRadius u
      rw [hu, one_pow, mul_one, hquad, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at hle
      exact hle
  have hint_nr :
      (∫ t in (0 : ℝ)..1,
        (ContinuousLinearMap.blockOp (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ]
          EuclideanSpace ℂ (Fin 2)) ((1 - t) • S + t • T)
          (t • (S†) + (1 - t) • (T†)) 0).numericalRadius) = 1 / 2 := by
    have hcongr :
        (∫ t in (0 : ℝ)..1,
          (ContinuousLinearMap.blockOp (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ]
            EuclideanSpace ℂ (Fin 2)) ((1 - t) • S + t • T)
            (t • (S†) + (1 - t) • (T†)) 0).numericalRadius) =
          ∫ _ in (0 : ℝ)..1, (1 / 2 : ℝ) := by
      refine intervalIntegral.integral_congr ?_
      rw [Set.uIcc_of_le zero_le_one]
      exact fun t ht ↦ hnr_t t ht
    rw [hcongr]
    simp
  have hint_norm : (∫ t in (0 : ℝ)..1, ‖(1 - t) • S + t • T‖) = 3 / 4 := by
    rw [← integral_max_sub_id_zero_one]
    refine intervalIntegral.integral_congr ?_
    rw [Set.uIcc_of_le zero_le_one]
    exact fun t ht ↦ norm_convex_jordanShiftFinTwo_adjoint ht
  have hint_sub :
      (∫ t in (0 : ℝ)..1,
        ((ContinuousLinearMap.blockOp (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ]
            EuclideanSpace ℂ (Fin 2)) ((1 - t) • S + t • T)
            (t • (S†) + (1 - t) • (T†)) 0).numericalRadius -
          ‖(1 - t) • S + t • T‖)) = -(1 / 4) := by
    rw [intervalIntegral.integral_sub (intervalIntegrable_numericalRadius_blockOp_convex S T 0 1)
        (intervalIntegrable_norm_convex S T 0 1),
      hint_nr, hint_norm]
    norm_num
  have hint_add :
      (∫ t in (0 : ℝ)..1,
        ((ContinuousLinearMap.blockOp (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ]
            EuclideanSpace ℂ (Fin 2)) ((1 - t) • S + t • T)
            (t • (S†) + (1 - t) • (T†)) 0).numericalRadius +
          ‖(1 - t) • S + t • T‖)) = 5 / 4 := by
    rw [intervalIntegral.integral_add (intervalIntegrable_numericalRadius_blockOp_convex S T 0 1)
        (intervalIntegrable_norm_convex S T 0 1),
      hint_nr, hint_norm]
    norm_num
  have hnorm_sum : ‖S‖ + ‖T‖ = 2 := by
    rw [show T = S† from rfl, LinearIsometryEquiv.norm_map,
      show S = ContinuousLinearMap.jordanShiftFinTwo from rfl,
      ContinuousLinearMap.norm_jordanShiftFinTwo]
    norm_num
  refine ⟨hsum_norm, hint_nr, hint_norm, ?_, hint_add, hnorm_sum⟩
  rw [hint_sub]
  norm_num

end Witnesses

end Papers.arxiv_2602_14460
