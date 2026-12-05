module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wasim Audeh, Fuad Kittaneh, and Hamid Reza
Moradi, "Integral Representations and Sharp Numerical Radius Inequalities for Hilbert Space
Operators", arXiv:2610.15242 (arXiv:2610.15242v1), https://arxiv.org/abs/2610.15242.
Original paper copyright (c) 2026 Wasim Audeh, Fuad Kittaneh, and Hamid Reza Moradi, licensed
under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2610_15242/README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.ContractiveExtension
public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import PaperLib.Analysis.InnerProductSpace.OrthogonalSum
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Exact Numerical Radii of Off-Diagonal and Alternating Path Block Operator Matrices

This module formalizes the block-operator numerical radius results from `arXiv:2610.15242v1`:
exact unit-sphere supremum and self-adjoint norm formulas for `2 × 2` off-diagonal block operator
matrices, exact numerical radius identities and integral weight formulas comparing the `3 × 3`
nilpotent superdiagonal block matrix `[[0, T, 0], [0, 0, T†], [0, 0, 0]]` with the interpolated
`2 × 2` family `M_t = [[0, t • T], [(1 - t) • T†, 0]]`, the cosine formula
`w(𝕋_m) = ‖T‖ cos(π / (m + 1))` for `m × m` alternating superdiagonal path block operator matrices
and its `m → ∞` operator-norm limit, and an infinite-dimensional non-vacuity witness on
`lp (fun _ : ℕ ↦ ℂ) 2` via the unilateral right shift.

## Main declarations

* `NumericalRadiusIntegral.offDiagBlockOp`, `NumericalRadiusIntegral.opNorm_offDiagBlockOp`,
  `NumericalRadiusIntegral.opNorm_offDiagBlockOp_adjoint`,
  `NumericalRadiusIntegral.numericalRadius_offDiagBlockOp`,
  `NumericalRadiusIntegral.numericalRadius_offDiagBlockOp_paperOrder`,
  `NumericalRadiusIntegral.numericalRadius_offDiagBlockOp_adjoint`: `2 × 2` off-diagonal block
  operators and exact norm / numerical radius identities.
* `NumericalRadiusIntegral.nilpotentThreeBlockOp`, `NumericalRadiusIntegral.interpOffDiagBlockOp`,
  `NumericalRadiusIntegral.numericalRadius_nilpotentThreeBlockOp`,
  `NumericalRadiusIntegral.numericalRadius_interpOffDiagBlockOp`,
  `NumericalRadiusIntegral.numericalRadius_sq_nilpotentThreeBlockOp_eq_two_mul`,
  `NumericalRadiusIntegral.numericalRadius_sq_nilpotentThreeBlockOp_eq_two_mul_integral`,
  `NumericalRadiusIntegral.interpOffDiagDefect`,
  `NumericalRadiusIntegral.two_le_of_numericalRadius_sq_nilpotentThreeBlockOp_le`: the `3 × 3`
  nilpotent block operator, interpolated `2 × 2` family, vanishing defect, and sharp constant `2`.
* `NumericalRadiusIntegral.tridiagCosMatrix`, `NumericalRadiusIntegral.tridiagCosEigenvec`,
  `NumericalRadiusIntegral.quadForm_tridiagCosMatrix_le`,
  `NumericalRadiusIntegral.alternatingPathEntry`, `NumericalRadiusIntegral.alternatingPathOp`,
  `NumericalRadiusIntegral.numericalRadius_alternatingPathOp`,
  `NumericalRadiusIntegral.piLpTwoEquivWithLp`, `NumericalRadiusIntegral.piLpThreeEquivWithLp`,
  `NumericalRadiusIntegral.tendsto_numericalRadius_alternatingPathOp`: tridiagonal cosine matrix
  spectral bound, alternating path block operator matrices, `m = 2, 3` specializations, and
  asymptotic limit.
* `NumericalRadiusIntegral.unilateralShiftL2`, `NumericalRadiusIntegral.opNorm_unilateralShiftL2`,
  `NumericalRadiusIntegral.numericalRadius_nilpotentThreeBlockOp_unilateralShiftL2`,
  `NumericalRadiusIntegral.numericalRadius_alternatingPathOp_unilateralShiftL2`:
  infinite-dimensional `ℓ²(ℕ, ℂ)` unilateral shift non-vacuity witness.

## Source correspondence

* `1__17_.tex` (`arXiv:2610.15242v1`):
  * Introduction display (line 119): `NumericalRadiusIntegral.opNorm_offDiagBlockOp_adjoint`.
  * `\label{lem:offdiag-exact}` (`\eqref{eq:offdiag-exact}`, `\eqref{eq:offdiag-selfadjoint}`):
    `NumericalRadiusIntegral.offDiagBlockOp`,
    `NumericalRadiusIntegral.numericalRadius_offDiagBlockOp`,
    `NumericalRadiusIntegral.numericalRadius_offDiagBlockOp_paperOrder`,
    `NumericalRadiusIntegral.numericalRadius_offDiagBlockOp_adjoint`.
  * `\label{thm:deep_3x3_operator_matrix}`: `NumericalRadiusIntegral.nilpotentThreeBlockOp`,
    `NumericalRadiusIntegral.nilpotentThreeBlockOp_pow_three`,
    `NumericalRadiusIntegral.interpOffDiagBlockOp`,
    `NumericalRadiusIntegral.numericalRadius_nilpotentThreeBlockOp`,
    `NumericalRadiusIntegral.numericalRadius_interpOffDiagBlockOp_eq_sSup`,
    `NumericalRadiusIntegral.numericalRadius_interpOffDiagBlockOp_eq_sSup_inner`,
    `NumericalRadiusIntegral.numericalRadius_interpOffDiagBlockOp`,
    `NumericalRadiusIntegral.sSup_numericalRadius_interpOffDiagBlockOp`,
    `NumericalRadiusIntegral.numericalRadius_sq_nilpotentThreeBlockOp_eq_two_mul`,
    `NumericalRadiusIntegral.numericalRadius_sq_nilpotentThreeBlockOp_eq_two_mul_integral`.
  * `\label{rem:3x3-strengthened}`: `NumericalRadiusIntegral.interpOffDiagDefect`,
    `NumericalRadiusIntegral.interpOffDiagDefect_eq_zero`,
    `NumericalRadiusIntegral.numericalRadius_interpOffDiagBlockOp_smul_one`,
    `NumericalRadiusIntegral.two_le_of_numericalRadius_sq_nilpotentThreeBlockOp_le`.
  * `\label{cor:alternating-path}` (`\eqref{eq:alternating-path-radius}`):
    `NumericalRadiusIntegral.tridiagCosMatrix`, `NumericalRadiusIntegral.tridiagCosEigenvec`,
    `NumericalRadiusIntegral.tridiagCosMatrix_isSymm`,
    `NumericalRadiusIntegral.sum_tridiagCosEigenvec_sq`,
    `NumericalRadiusIntegral.tridiagCosMatrix_mulVec_eigenvec`,
    `NumericalRadiusIntegral.quadForm_tridiagCosMatrix_le`,
    `NumericalRadiusIntegral.alternatingPathEntry`, `NumericalRadiusIntegral.alternatingPathOp`,
    `NumericalRadiusIntegral.numericalRadius_alternatingPathOp`,
    `NumericalRadiusIntegral.piLpTwoEquivWithLp`,
    `NumericalRadiusIntegral.conj_piLpTwoEquivWithLp_alternatingPathOp`,
    `NumericalRadiusIntegral.numericalRadius_alternatingPathOp_two`,
    `NumericalRadiusIntegral.piLpThreeEquivWithLp`,
    `NumericalRadiusIntegral.conj_piLpThreeEquivWithLp_alternatingPathOp`,
    `NumericalRadiusIntegral.numericalRadius_alternatingPathOp_three`.
  * `\label{rem:path-structure}`:
    `NumericalRadiusIntegral.tendsto_numericalRadius_alternatingPathOp`.
-/

@[expose] public section
noncomputable section

open scoped ContinuousLinearMap ENNReal InnerProduct InnerProductSpace Topology

namespace Papers.arxiv_2610_15242.NumericalRadiusIntegral

/-! ### Section 1: Off-Diagonal `2 × 2` Block Operators -/

section OffDiagNormed

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private def unitVec (x : H) : H := ((‖x‖ : ℂ)⁻¹) • x

private lemma norm_unitVec {x : H} (hx : x ≠ 0) : ‖unitVec x‖ = 1 := by
  rw [unitVec, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private lemma smul_unitVec {x : H} (hx : x ≠ 0) : (‖x‖ : ℂ) • unitVec x = x := by
  have hne : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hx
  rw [unitVec, smul_smul, mul_inv_cancel₀ hne, one_smul]

private lemma inner_unitVec_self_apply (T : H →L[ℂ] H) {e : H} (hTe : T e ≠ 0) :
    ⟪unitVec (T e), T e⟫_ℂ = (‖T e‖ : ℂ) := by
  have hne : (‖T e‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hTe
  rw [unitVec, inner_smul_left, map_inv₀, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, sq, inv_mul_cancel_left₀ hne]

/-- The `2 × 2` off-diagonal block operator `[[0, A], [B, 0]]` on `WithLp 2 (H × H)`. -/
def offDiagBlockOp (A B : H →L[ℂ] H) : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
  ContinuousLinearMap.blockOp 0 A B 0

lemma offDiagBlockOp_def (A B : H →L[ℂ] H) :
    offDiagBlockOp A B = ContinuousLinearMap.blockOp 0 A B 0 := rfl

@[simp, grind =]
lemma offDiagBlockOp_apply (A B : H →L[ℂ] H) (x : WithLp 2 (H × H)) :
    offDiagBlockOp A B x = WithLp.toLp 2 (A x.snd, B x.fst) := by
  simp [offDiagBlockOp_def]

private lemma inner_offDiagBlockOp_self (A B : H →L[ℂ] H) (z : WithLp 2 (H × H)) :
    ⟪z, offDiagBlockOp A B z⟫_ℂ = ⟪z.fst, A z.snd⟫_ℂ + ⟪z.snd, B z.fst⟫_ℂ := by
  rw [offDiagBlockOp_def, ContinuousLinearMap.inner_blockOp_apply]
  simp

/-- The operator norm of `offDiagBlockOp A B` equals `max ‖A‖ ‖B‖`. -/
theorem opNorm_offDiagBlockOp (A B : H →L[ℂ] H) :
    ‖offDiagBlockOp A B‖ = max ‖A‖ ‖B‖ := by
  refine le_antisymm ?_ (max_le ?_ ?_)
  · refine (offDiagBlockOp A B).opNorm_le_bound (by positivity) fun x ↦ ?_
    set M : ℝ := max ‖A‖ ‖B‖
    have hA : ‖A x.snd‖ ^ 2 ≤ (M * ‖x.snd‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr <|
        (A.le_opNorm x.snd).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    have hB : ‖B x.fst‖ ^ 2 ≤ (M * ‖x.fst‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr <|
        (B.le_opNorm x.fst).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), offDiagBlockOp_apply,
      WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
    change ‖A x.snd‖ ^ 2 + ‖B x.fst‖ ^ 2 ≤ M ^ 2 * (‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2)
    nlinarith
  · simpa [offDiagBlockOp_def] using
      ContinuousLinearMap.opNorm_blockEntry12_le (offDiagBlockOp A B)
  · simpa [offDiagBlockOp_def] using
      ContinuousLinearMap.opNorm_blockEntry21_le (offDiagBlockOp A B)

/-- Exact unit-sphere supremum formula for the numerical radius of the `2 × 2` off-diagonal block
operator `[[0, A], [B, 0]]` on `WithLp 2 (H × H)`. -/
theorem numericalRadius_offDiagBlockOp (A B : H →L[ℂ] H) :
    (offDiagBlockOp A B).numericalRadius =
      (1 / 2) * sSup ((fun p : H × H ↦ ‖⟪p.1, A p.2⟫_ℂ + ⟪p.2, B p.1⟫_ℂ‖) ''
        (Metric.sphere (0 : H) 1 ×ˢ Metric.sphere (0 : H) 1)) := by
  set S : Set ℝ := (fun p : H × H ↦ ‖⟪p.1, A p.2⟫_ℂ + ⟪p.2, B p.1⟫_ℂ‖) ''
    (Metric.sphere (0 : H) 1 ×ˢ Metric.sphere (0 : H) 1)
  by_cases hsub : Subsingleton H
  · have : Subsingleton (WithLp 2 (H × H)) := (WithLp.ofLp_injective 2).subsingleton
    have hsph : Metric.sphere (0 : H) 1 = ∅ := by
      ext u; simp only [Metric.mem_sphere, dist_zero_right, Set.mem_empty_iff_false, iff_false]
      rw [Subsingleton.elim u 0, norm_zero]; exact zero_ne_one
    simp [S, hsph, ContinuousLinearMap.numericalRadius_eq_zero_of_subsingleton]
  · have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H)
    have he₀ : ‖unitVec v₀‖ = 1 := norm_unitVec hv₀
    have hSne : S.Nonempty :=
      ⟨_, ⟨(unitVec v₀, unitVec v₀), ⟨by simp [he₀], by simp [he₀]⟩, rfl⟩⟩
    have hSbdd : BddAbove S := ⟨‖A‖ + ‖B‖, by
      rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      simp only [Metric.mem_sphere, dist_zero_right] at hu hv
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (norm_inner_le_norm u (A v)).trans (by simpa [hu, hv] using A.le_opNorm v)
      · exact (norm_inner_le_norm v (B u)).trans (by simpa [hu, hv] using B.le_opNorm u)⟩
    have hSnonneg : 0 ≤ sSup S :=
      Real.sSup_nonneg (by rintro _ ⟨_, -, rfl⟩; exact norm_nonneg _)
    refine le_antisymm ?_ ?_
    · rw [(offDiagBlockOp A B).numericalRadius_le_iff (by positivity)]
      intro z hz
      rw [inner_offDiagBlockOp_self]
      by_cases hx : z.fst = 0
      · simp only [hx, inner_zero_left, map_zero, inner_zero_right, add_zero, norm_zero]
        positivity
      · by_cases hy : z.snd = 0
        · simp only [hy, map_zero, inner_zero_right, inner_zero_left, add_zero, norm_zero]
          positivity
        · have hz_sq : ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 = 1 := by
            simpa [hz] using (WithLp.prod_norm_sq_eq_of_L2 z).symm
          have hprod : ‖z.fst‖ * ‖z.snd‖ ≤ 1 / 2 := by nlinarith [sq_nonneg (‖z.fst‖ - ‖z.snd‖)]
          have hexp : ⟪z.fst, A z.snd⟫_ℂ + ⟪z.snd, B z.fst⟫_ℂ =
              ((‖z.fst‖ * ‖z.snd‖ : ℝ) : ℂ) *
                (⟪unitVec z.fst, A (unitVec z.snd)⟫_ℂ + ⟪unitVec z.snd, B (unitVec z.fst)⟫_ℂ) := by
            conv_lhs => rw [← smul_unitVec hx, ← smul_unitVec hy]
            simp only [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
              Complex.ofReal_mul]
            ring
          have hmem : ‖⟪unitVec z.fst, A (unitVec z.snd)⟫_ℂ +
              ⟪unitVec z.snd, B (unitVec z.fst)⟫_ℂ‖ ∈ S :=
            ⟨(unitVec z.fst, unitVec z.snd),
              ⟨by simp [norm_unitVec hx], by simp [norm_unitVec hy]⟩, rfl⟩
          rw [hexp, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul hprod (le_csSup hSbdd hmem) (norm_nonneg _) (by positivity)
    · have hle : sSup S ≤ 2 * (offDiagBlockOp A B).numericalRadius := by
        refine csSup_le hSne ?_
        rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
        simp only [Metric.mem_sphere, dist_zero_right] at hu hv
        set s : ℝ := (√2)⁻¹
        have hs_sq : s ^ 2 = 1 / 2 := by
          rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
        set z : WithLp 2 (H × H) := WithLp.toLp 2 ((s : ℂ) • u, (s : ℂ) • v)
        have hz : ‖z‖ = 1 := by
          refine (sq_eq_sq₀ (norm_nonneg z) zero_le_one).mp ?_
          rw [WithLp.prod_norm_sq_eq_of_L2]
          simp only [z, WithLp.toLp_fst, WithLp.toLp_snd, norm_smul, Complex.norm_real,
            Real.norm_of_nonneg (by positivity : 0 ≤ s), hu, hv, mul_one, hs_sq]
          norm_num
        have hval : ‖⟪z, offDiagBlockOp A B z⟫_ℂ‖ =
            (1 / 2) * ‖⟪u, A v⟫_ℂ + ⟪v, B u⟫_ℂ‖ := by
          rw [inner_offDiagBlockOp_self]
          simp only [z, WithLp.toLp_fst, WithLp.toLp_snd, map_smul, inner_smul_left,
            inner_smul_right, Complex.conj_ofReal]
          have hfactor : (s : ℂ) * ((s : ℂ) * ⟪u, A v⟫_ℂ) + (s : ℂ) * ((s : ℂ) * ⟪v, B u⟫_ℂ) =
              ((s ^ 2 : ℝ) : ℂ) * (⟪u, A v⟫_ℂ + ⟪v, B u⟫_ℂ) := by
            push_cast; ring
          rw [hfactor, hs_sq, norm_mul]
          norm_num
        have hb := (offDiagBlockOp A B).norm_inner_apply_self_le_numericalRadius z
        rw [hz, one_pow, mul_one, hval] at hb
        linarith
      linarith

/-- Exact unit-sphere supremum formula for `(offDiagBlockOp A B).numericalRadius` written with the
first-argument-linear ordering `‖⟪A p.2, p.1⟫_ℂ + ⟪B p.1, p.2⟫_ℂ‖`. -/
theorem numericalRadius_offDiagBlockOp_paperOrder (A B : H →L[ℂ] H) :
    (offDiagBlockOp A B).numericalRadius =
      (1 / 2) * sSup ((fun p : H × H ↦ ‖⟪A p.2, p.1⟫_ℂ + ⟪B p.1, p.2⟫_ℂ‖) ''
        (Metric.sphere (0 : H) 1 ×ˢ Metric.sphere (0 : H) 1)) := by
  rw [numericalRadius_offDiagBlockOp]
  congr 3
  ext p
  rw [← norm_star, star_add, RCLike.star_def, inner_conj_symm, inner_conj_symm]

/-- The strictly upper-triangular `2 × 2` block operator `[[0, T], [0, 0]]` has numerical radius
`(1 / 2) * ‖T‖`. -/
theorem numericalRadius_offDiagBlockOp_zero_right (T : H →L[ℂ] H) :
    (offDiagBlockOp T 0).numericalRadius = (1 / 2) * ‖T‖ := by
  refine le_antisymm ?_ ?_
  · rw [(offDiagBlockOp T 0).numericalRadius_le_iff (by positivity)]
    intro z hz
    rw [inner_offDiagBlockOp_self]
    simp only [zero_apply, inner_zero_right, add_zero]
    have hz_sq : ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 = 1 := by
      simpa [hz] using (WithLp.prod_norm_sq_eq_of_L2 z).symm
    have hprod : ‖z.fst‖ * ‖z.snd‖ ≤ 1 / 2 := by nlinarith [sq_nonneg (‖z.fst‖ - ‖z.snd‖)]
    calc ‖⟪z.fst, T z.snd⟫_ℂ‖ ≤ ‖z.fst‖ * ‖T z.snd‖ := norm_inner_le_norm _ _
      _ ≤ ‖z.fst‖ * (‖T‖ * ‖z.snd‖) :=
        mul_le_mul_of_nonneg_left (T.le_opNorm z.snd) (norm_nonneg _)
      _ = (‖z.fst‖ * ‖z.snd‖) * ‖T‖ := by ring
      _ ≤ (1 / 2) * ‖T‖ := mul_le_mul_of_nonneg_right hprod (norm_nonneg T)
  · have hle : ‖T‖ ≤ 2 * (offDiagBlockOp T 0).numericalRadius := by
      calc ‖T‖ ≤ ‖offDiagBlockOp T 0‖ := by simp [opNorm_offDiagBlockOp]
        _ ≤ 2 * (offDiagBlockOp T 0).numericalRadius :=
          (offDiagBlockOp T 0).opNorm_le_two_mul_numericalRadius
    linarith

end OffDiagNormed

section OffDiagHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

@[simp, grind =]
theorem adjoint_offDiagBlockOp (A B : H →L[ℂ] H) :
    (offDiagBlockOp A B)† = offDiagBlockOp (B†) (A†) := by
  rw [offDiagBlockOp_def, offDiagBlockOp_def, ContinuousLinearMap.adjoint_blockOp, map_zero]

/-- For every `A : H →L[ℂ] H`, the off-diagonal block operator `[[0, A], [A†, 0]]` is
self-adjoint. -/
theorem isSelfAdjoint_offDiagBlockOp_adjoint (A : H →L[ℂ] H) :
    IsSelfAdjoint (offDiagBlockOp A (A†)) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_offDiagBlockOp,
    ContinuousLinearMap.adjoint_adjoint]

/-- The self-adjoint off-diagonal block operator `[[0, A], [A†, 0]]` has operator norm `‖A‖`. -/
theorem opNorm_offDiagBlockOp_adjoint (A : H →L[ℂ] H) :
    ‖offDiagBlockOp A (A†)‖ = ‖A‖ := by
  rw [opNorm_offDiagBlockOp, ContinuousLinearMap.adjoint.norm_map, max_self]

/-- The self-adjoint off-diagonal block operator `[[0, A], [A†, 0]]` has numerical radius `‖A‖`. -/
theorem numericalRadius_offDiagBlockOp_adjoint (A : H →L[ℂ] H) :
    (offDiagBlockOp A (A†)).numericalRadius = ‖A‖ :=
  (isSelfAdjoint_offDiagBlockOp_adjoint A).numericalRadius_eq_opNorm.trans
    (opNorm_offDiagBlockOp_adjoint A)

end OffDiagHilbert

/-! ### Section 2: Nilpotent `3 × 3` Block Operator and Interpolated `2 × 2` Family -/

section NilpotentThreeAndInterp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The `3 × 3` nilpotent superdiagonal block operator `[[0, T, 0], [0, 0, T†], [0, 0, 0]]` on
`WithLp 2 (H × WithLp 2 (H × H))`. -/
def nilpotentThreeBlockOp (T : H →L[ℂ] H) :
    WithLp 2 (H × WithLp 2 (H × H)) →L[ℂ] WithLp 2 (H × WithLp 2 (H × H)) :=
  ContinuousLinearMap.blockOp3 0 T 0 0 0 (T†) 0 0 0

lemma nilpotentThreeBlockOp_def (T : H →L[ℂ] H) :
    nilpotentThreeBlockOp T = ContinuousLinearMap.blockOp3 0 T 0 0 0 (T†) 0 0 0 := rfl

@[simp, grind =]
lemma nilpotentThreeBlockOp_apply (T : H →L[ℂ] H) (w : WithLp 2 (H × WithLp 2 (H × H))) :
    nilpotentThreeBlockOp T w =
      WithLp.toLp 2 (T w.snd.fst, WithLp.toLp 2 ((T†) w.snd.snd, 0)) := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))) <;>
    simp [nilpotentThreeBlockOp_def]

/-- The `3 × 3` superdiagonal block operator `nilpotentThreeBlockOp T` is nilpotent of index at
most `3`: `nilpotentThreeBlockOp T ^ 3 = 0`. -/
theorem nilpotentThreeBlockOp_pow_three (T : H →L[ℂ] H) :
    nilpotentThreeBlockOp T ^ 3 = 0 := by
  rw [pow_succ, pow_two, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
    nilpotentThreeBlockOp_def, ContinuousLinearMap.blockOp3_comp_blockOp3,
    ContinuousLinearMap.blockOp3_comp_blockOp3]
  simp

/-- The interpolated `2 × 2` off-diagonal block operator family
`M_t = [[0, t • T], [(1 - t) • T†, 0]]` on `WithLp 2 (H × H)`. -/
def interpOffDiagBlockOp (T : H →L[ℂ] H) (t : ℝ) :
    WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
  offDiagBlockOp (t • T) ((1 - t) • (T†))

lemma interpOffDiagBlockOp_def (T : H →L[ℂ] H) (t : ℝ) :
    interpOffDiagBlockOp T t = offDiagBlockOp (t • T) ((1 - t) • (T†)) := rfl

@[simp, grind =]
lemma interpOffDiagBlockOp_apply (T : H →L[ℂ] H) (t : ℝ) (x : WithLp 2 (H × H)) :
    interpOffDiagBlockOp T t x = WithLp.toLp 2 (t • T x.snd, (1 - t) • (T†) x.fst) := by
  simp [interpOffDiagBlockOp_def]

/-- The `3 × 3` nilpotent block operator `nilpotentThreeBlockOp T` has numerical radius
`(1 / √2) * ‖T‖`. -/
theorem numericalRadius_nilpotentThreeBlockOp (T : H →L[ℂ] H) :
    (nilpotentThreeBlockOp T).numericalRadius = (1 / √2) * ‖T‖ := by
  have hsqrt2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr zero_lt_two
  have hinv_sq : (1 / √2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  refine le_antisymm ?_ ?_
  · rw [(nilpotentThreeBlockOp T).numericalRadius_le_iff (by positivity)]
    intro w hw
    have hw_sq : ‖w.fst‖ ^ 2 + ‖w.snd.fst‖ ^ 2 + ‖w.snd.snd‖ ^ 2 = 1 := by
      have h1 : ‖w‖ ^ 2 = ‖w.fst‖ ^ 2 + ‖w.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 w
      have h2 : ‖w.snd‖ ^ 2 = ‖w.snd.fst‖ ^ 2 + ‖w.snd.snd‖ ^ 2 :=
        WithLp.prod_norm_sq_eq_of_L2 w.snd
      rw [hw, one_pow, h2, ← add_assoc] at h1
      exact h1.symm
    have hinner : ⟪w, nilpotentThreeBlockOp T w⟫_ℂ =
        ⟪w.fst, T w.snd.fst⟫_ℂ + ⟪T w.snd.fst, w.snd.snd⟫_ℂ := by
      rw [nilpotentThreeBlockOp_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
      simp [ContinuousLinearMap.adjoint_inner_right]
    have hgeom : ‖w.snd.fst‖ * (‖w.fst‖ + ‖w.snd.snd‖) ≤ 1 / √2 := by
      refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
      rw [hinv_sq]
      nlinarith [sq_nonneg (‖w.fst‖ - ‖w.snd.snd‖), sq_nonneg (‖w.snd.fst‖ ^ 2 - 1 / 2),
        sq_nonneg ‖w.snd.fst‖]
    rw [hinner]
    calc ‖⟪w.fst, T w.snd.fst⟫_ℂ + ⟪T w.snd.fst, w.snd.snd⟫_ℂ‖
        ≤ ‖⟪w.fst, T w.snd.fst⟫_ℂ‖ + ‖⟪T w.snd.fst, w.snd.snd⟫_ℂ‖ := norm_add_le _ _
      _ ≤ ‖w.fst‖ * ‖T w.snd.fst‖ + ‖T w.snd.fst‖ * ‖w.snd.snd‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
      _ = ‖T w.snd.fst‖ * (‖w.fst‖ + ‖w.snd.snd‖) := by ring
      _ ≤ (‖T‖ * ‖w.snd.fst‖) * (‖w.fst‖ + ‖w.snd.snd‖) :=
        mul_le_mul_of_nonneg_right (T.le_opNorm w.snd.fst) (by positivity)
      _ = (‖w.snd.fst‖ * (‖w.fst‖ + ‖w.snd.snd‖)) * ‖T‖ := by ring
      _ ≤ (1 / √2) * ‖T‖ := mul_le_mul_of_nonneg_right hgeom (norm_nonneg T)
  · suffices h : ‖T‖ ≤ √2 * (nilpotentThreeBlockOp T).numericalRadius by
      rw [div_mul_eq_mul_div, div_le_iff₀ hsqrt2_pos, one_mul]
      linarith
    have hw_nn : 0 ≤ (nilpotentThreeBlockOp T).numericalRadius :=
      (nilpotentThreeBlockOp T).numericalRadius_nonneg
    refine T.opNorm_le_bound (mul_nonneg hsqrt2_pos.le hw_nn) fun v ↦ ?_
    by_cases hv : v = 0
    · simp [hv]
    · by_cases hTv : T v = 0
      · rw [hTv, norm_zero]; exact mul_nonneg (mul_nonneg hsqrt2_pos.le hw_nn) (norm_nonneg v)
      · set e : H := unitVec v
        have he : ‖e‖ = 1 := norm_unitVec hv
        have hTe_eq : (‖v‖ : ℂ) • T e = T v := by rw [← map_smul, smul_unitVec hv]
        have hTe_norm : ‖v‖ * ‖T e‖ = ‖T v‖ := by
          simpa [norm_smul] using congrArg norm hTe_eq
        have hTe : T e ≠ 0 := fun h0 ↦ hTv (by rw [← hTe_eq, h0, smul_zero])
        set u : H := unitVec (T e)
        have hu : ‖u‖ = 1 := norm_unitVec hTe
        set x : H := ((1 / 2 : ℝ) : ℂ) • u
        set y : H := ((1 / √2 : ℝ) : ℂ) • e
        have hx_norm : ‖x‖ = 1 / 2 := by simp [x, norm_smul, hu]
        have hy_norm : ‖y‖ = 1 / √2 := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), he, mul_one]
        set w : WithLp 2 (H × WithLp 2 (H × H)) := WithLp.toLp 2 (x, WithLp.toLp 2 (y, x))
        have hw : ‖w‖ = 1 := by
          refine (sq_eq_sq₀ (norm_nonneg w) zero_le_one).mp ?_
          rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
          simp only [w, WithLp.toLp_fst, WithLp.toLp_snd, hx_norm, hy_norm, hinv_sq]
          norm_num
        have hval : ⟪w, nilpotentThreeBlockOp T w⟫_ℂ = ((‖T e‖ / √2 : ℝ) : ℂ) := by
          rw [nilpotentThreeBlockOp_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
          simp only [w, WithLp.toLp_fst, WithLp.toLp_snd, inner_zero_right, add_zero,
            ContinuousLinearMap.adjoint_inner_right, x, y, map_smul, inner_smul_left,
            inner_smul_right, Complex.conj_ofReal]
          have huTe : ⟪u, T e⟫_ℂ = (‖T e‖ : ℂ) := inner_unitVec_self_apply T hTe
          have hTeu : ⟪T e, u⟫_ℂ = (‖T e‖ : ℂ) := by
            rw [← inner_conj_symm, huTe, Complex.conj_ofReal]
          rw [huTe, hTeu]
          push_cast; ring
        have hb := (nilpotentThreeBlockOp T).norm_inner_apply_self_le_numericalRadius w
        rw [hw, one_pow, mul_one, hval, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)] at hb
        have h1 : ‖T e‖ ≤ √2 * (nilpotentThreeBlockOp T).numericalRadius := by
          linarith [(div_le_iff₀ hsqrt2_pos).mp hb]
        calc ‖T v‖ = ‖T e‖ * ‖v‖ := by rw [← hTe_norm, mul_comm]
          _ ≤ (√2 * (nilpotentThreeBlockOp T).numericalRadius) * ‖v‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg v)

/-- Unit-sphere supremum representation for `(interpOffDiagBlockOp T t).numericalRadius` written in
the paper's inner-product argument order `⟪T p.2, p.1⟫_ℂ`. -/
theorem numericalRadius_interpOffDiagBlockOp_eq_sSup (T : H →L[ℂ] H) (t : ℝ) :
    (interpOffDiagBlockOp T t).numericalRadius =
      (1 / 2) * sSup ((fun p : H × H ↦
        ‖(t : ℂ) * ⟪T p.2, p.1⟫_ℂ + (1 - (t : ℂ)) * star ⟪T p.2, p.1⟫_ℂ‖) ''
        (Metric.sphere (0 : H) 1 ×ˢ Metric.sphere (0 : H) 1)) := by
  rw [interpOffDiagBlockOp_def, numericalRadius_offDiagBlockOp_paperOrder]
  congr 3
  ext p
  congr 1
  rw [smul_apply, smul_apply, ← Complex.coe_smul (t : ℝ), ← Complex.coe_smul (1 - t : ℝ),
    inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal,
    ContinuousLinearMap.adjoint_inner_left, RCLike.star_def, inner_conj_symm]
  push_cast; ring

/-- Unit-sphere supremum representation for `(interpOffDiagBlockOp T t).numericalRadius` written in
the standard conjugate-linear-first inner-product order `⟪p.1, T p.2⟫_ℂ`. -/
theorem numericalRadius_interpOffDiagBlockOp_eq_sSup_inner (T : H →L[ℂ] H) (t : ℝ) :
    (interpOffDiagBlockOp T t).numericalRadius =
      (1 / 2) * sSup ((fun p : H × H ↦
        ‖(t : ℂ) * ⟪p.1, T p.2⟫_ℂ + (1 - (t : ℂ)) * star ⟪p.1, T p.2⟫_ℂ‖) ''
        (Metric.sphere (0 : H) 1 ×ˢ Metric.sphere (0 : H) 1)) := by
  rw [interpOffDiagBlockOp_def, numericalRadius_offDiagBlockOp]
  congr 3
  ext p
  congr 1
  rw [smul_apply, smul_apply, ← Complex.coe_smul (t : ℝ), ← Complex.coe_smul (1 - t : ℝ),
    inner_smul_right, inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
    RCLike.star_def, inner_conj_symm]
  push_cast; ring

private lemma norm_convex_conj_le {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (w : ℂ) :
    ‖(t : ℂ) * w + (1 - (t : ℂ)) * star w‖ ≤ ‖w‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  have hre : ((t : ℂ) * w + (1 - (t : ℂ)) * star w).re = w.re := by
    simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, RCLike.star_def, Complex.conj_re,
      Complex.conj_im]
    ring
  have him : ((t : ℂ) * w + (1 - (t : ℂ)) * star w).im = (2 * t - 1) * w.im := by
    simp only [Complex.add_im, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, RCLike.star_def, Complex.conj_re,
      Complex.conj_im]
    ring
  rw [hre, him]
  have ht_sq : (2 * t - 1) ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  nlinarith [sq_nonneg w.im]

/-- For every `t ∈ Set.Icc (0 : ℝ) 1`, the interpolated `2 × 2` off-diagonal block operator
`interpOffDiagBlockOp T t` has numerical radius `‖T‖ / 2`. -/
theorem numericalRadius_interpOffDiagBlockOp (T : H →L[ℂ] H) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (interpOffDiagBlockOp T t).numericalRadius = ‖T‖ / 2 := by
  refine le_antisymm ?_ ?_
  · rw [(interpOffDiagBlockOp T t).numericalRadius_le_iff (by positivity)]
    intro z hz
    rw [interpOffDiagBlockOp_def, inner_offDiagBlockOp_self]
    have hrewrite : ⟪z.fst, (t • T) z.snd⟫_ℂ + ⟪z.snd, ((1 - t) • (T†)) z.fst⟫_ℂ =
        (t : ℂ) * ⟪z.fst, T z.snd⟫_ℂ + (1 - (t : ℂ)) * star ⟪z.fst, T z.snd⟫_ℂ := by
      rw [smul_apply, smul_apply, ← Complex.coe_smul (t : ℝ), ← Complex.coe_smul (1 - t : ℝ),
        inner_smul_right, inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
        RCLike.star_def, inner_conj_symm]
      push_cast; ring
    have hz_sq : ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 = 1 := by
      simpa [hz] using (WithLp.prod_norm_sq_eq_of_L2 z).symm
    have hprod : ‖z.fst‖ * ‖z.snd‖ ≤ 1 / 2 := by nlinarith [sq_nonneg (‖z.fst‖ - ‖z.snd‖)]
    rw [hrewrite]
    calc ‖(t : ℂ) * ⟪z.fst, T z.snd⟫_ℂ + (1 - (t : ℂ)) * star ⟪z.fst, T z.snd⟫_ℂ‖
        ≤ ‖⟪z.fst, T z.snd⟫_ℂ‖ := norm_convex_conj_le ht _
      _ ≤ ‖z.fst‖ * ‖T z.snd‖ := norm_inner_le_norm _ _
      _ ≤ ‖z.fst‖ * (‖T‖ * ‖z.snd‖) :=
        mul_le_mul_of_nonneg_left (T.le_opNorm z.snd) (norm_nonneg _)
      _ = ‖T‖ * (‖z.fst‖ * ‖z.snd‖) := by ring
      _ ≤ ‖T‖ / 2 := by linarith [mul_le_mul_of_nonneg_left hprod (norm_nonneg T)]
  · suffices h : ‖T‖ ≤ 2 * (interpOffDiagBlockOp T t).numericalRadius by linarith
    have hw_nn : 0 ≤ (interpOffDiagBlockOp T t).numericalRadius :=
      (interpOffDiagBlockOp T t).numericalRadius_nonneg
    refine T.opNorm_le_bound (mul_nonneg zero_le_two hw_nn) fun v ↦ ?_
    by_cases hv : v = 0
    · simp [hv]
    · by_cases hTv : T v = 0
      · rw [hTv, norm_zero]; exact mul_nonneg (mul_nonneg zero_le_two hw_nn) (norm_nonneg v)
      · set e : H := unitVec v
        have he : ‖e‖ = 1 := norm_unitVec hv
        have hTe_eq : (‖v‖ : ℂ) • T e = T v := by rw [← map_smul, smul_unitVec hv]
        have hTe_norm : ‖v‖ * ‖T e‖ = ‖T v‖ := by
          simpa [norm_smul] using congrArg norm hTe_eq
        have hTe : T e ≠ 0 := fun h0 ↦ hTv (by rw [← hTe_eq, h0, smul_zero])
        set u : H := unitVec (T e)
        have hu : ‖u‖ = 1 := norm_unitVec hTe
        set s : ℝ := (√2)⁻¹
        have hs_sq : s ^ 2 = 1 / 2 := by
          rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
        set z : WithLp 2 (H × H) := WithLp.toLp 2 ((s : ℂ) • u, (s : ℂ) • e)
        have hz : ‖z‖ = 1 := by
          refine (sq_eq_sq₀ (norm_nonneg z) zero_le_one).mp ?_
          rw [WithLp.prod_norm_sq_eq_of_L2]
          simp only [z, WithLp.toLp_fst, WithLp.toLp_snd, norm_smul, Complex.norm_real,
            Real.norm_of_nonneg (by positivity : 0 ≤ s), hu, he, mul_one, hs_sq]
          norm_num
        have hval : ⟪z, interpOffDiagBlockOp T t z⟫_ℂ = ((‖T e‖ / 2 : ℝ) : ℂ) := by
          rw [interpOffDiagBlockOp_def, inner_offDiagBlockOp_self]
          simp only [z, WithLp.toLp_fst, WithLp.toLp_snd, smul_apply, map_smul, inner_smul_left,
            inner_smul_right, Complex.conj_ofReal]
          rw [← Complex.coe_smul (t : ℝ), ← Complex.coe_smul (1 - t : ℝ),
            inner_smul_right, inner_smul_right, ContinuousLinearMap.adjoint_inner_right]
          have huTe : ⟪u, T e⟫_ℂ = (‖T e‖ : ℂ) := inner_unitVec_self_apply T hTe
          have hTeu : ⟪T e, u⟫_ℂ = (‖T e‖ : ℂ) := by
            rw [← inner_conj_symm, huTe, Complex.conj_ofReal]
          rw [huTe, hTeu]
          have hfactor : (s : ℂ) * ((s : ℂ) * ((t : ℂ) * (‖T e‖ : ℂ))) +
              (s : ℂ) * ((s : ℂ) * (((1 - t : ℝ) : ℂ) * (‖T e‖ : ℂ))) =
              ((s ^ 2 * ‖T e‖ : ℝ) : ℂ) := by
            push_cast; ring
          rw [hfactor, hs_sq]
          push_cast; ring
        have hb := (interpOffDiagBlockOp T t).norm_inner_apply_self_le_numericalRadius z
        rw [hz, one_pow, mul_one, hval, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)] at hb
        calc ‖T v‖ = ‖T e‖ * ‖v‖ := by rw [← hTe_norm, mul_comm]
          _ ≤ (2 * (interpOffDiagBlockOp T t).numericalRadius) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v)

/-- The supremum of `(interpOffDiagBlockOp T t).numericalRadius` over `t ∈ Set.Icc (0 : ℝ) 1`
equals `‖T‖ / 2`. -/
theorem sSup_numericalRadius_interpOffDiagBlockOp (T : H →L[ℂ] H) :
    sSup ((fun t : ℝ ↦ (interpOffDiagBlockOp T t).numericalRadius) '' Set.Icc (0 : ℝ) 1) =
      ‖T‖ / 2 := by
  have himg : (fun t : ℝ ↦ (interpOffDiagBlockOp T t).numericalRadius) '' Set.Icc (0 : ℝ) 1 =
      {‖T‖ / 2} := by
    ext r
    simp only [Set.mem_image, Set.mem_singleton_iff]
    exact ⟨fun ⟨t, ht, hr⟩ ↦ hr.symm.trans (numericalRadius_interpOffDiagBlockOp T ht),
      fun hr ↦ ⟨0, ⟨le_rfl, zero_le_one⟩, (numericalRadius_interpOffDiagBlockOp T
        ⟨le_rfl, zero_le_one⟩).trans hr.symm⟩⟩
  rw [himg, csSup_singleton]

/-- Exact squared numerical radius identity comparing `nilpotentThreeBlockOp T` with
`interpOffDiagBlockOp T t` for every `t ∈ Set.Icc (0 : ℝ) 1`. -/
theorem numericalRadius_sq_nilpotentThreeBlockOp_eq_two_mul (T : H →L[ℂ] H) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (nilpotentThreeBlockOp T).numericalRadius ^ 2 =
      2 * (interpOffDiagBlockOp T t).numericalRadius ^ 2 := by
  rw [numericalRadius_nilpotentThreeBlockOp, numericalRadius_interpOffDiagBlockOp T ht,
    mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

private lemma integral_mul_numericalRadius_sq_interpOffDiagBlockOp (T : H →L[ℂ] H) (f : ℝ → ℝ) :
    ∫ t in (0 : ℝ)..1, f t * (interpOffDiagBlockOp T t).numericalRadius ^ 2 =
      (∫ t in (0 : ℝ)..1, f t) * (‖T‖ / 2) ^ 2 := by
  have hcongr : ∫ t in (0 : ℝ)..1, f t * (interpOffDiagBlockOp T t).numericalRadius ^ 2 =
      ∫ t in (0 : ℝ)..1, f t * (‖T‖ / 2) ^ 2 := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [numericalRadius_interpOffDiagBlockOp T ht]
  rw [hcongr, intervalIntegral.integral_mul_const]

/-- Weighted integral identity: for every `f : ℝ → ℝ` normalized by `∫ t in 0..1, f t = 1`,
`(nilpotentThreeBlockOp T).numericalRadius ^ 2` equals twice the `f`-weighted integral of
`(interpOffDiagBlockOp T t).numericalRadius ^ 2` on `[0, 1]`. -/
theorem numericalRadius_sq_nilpotentThreeBlockOp_eq_two_mul_integral (T : H →L[ℂ] H)
    {f : ℝ → ℝ} (hf_int : ∫ t in (0 : ℝ)..1, f t = 1) :
    (nilpotentThreeBlockOp T).numericalRadius ^ 2 =
      2 * ∫ t in (0 : ℝ)..1, f t * (interpOffDiagBlockOp T t).numericalRadius ^ 2 := by
  rw [integral_mul_numericalRadius_sq_interpOffDiagBlockOp, hf_int, one_mul,
    numericalRadius_nilpotentThreeBlockOp, mul_pow, div_pow, one_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- The numerical radius defect `D(t) = ‖T‖ / 2 - (interpOffDiagBlockOp T t).numericalRadius` of
the interpolated `2 × 2` off-diagonal family. -/
def interpOffDiagDefect (T : H →L[ℂ] H) (t : ℝ) : ℝ :=
  ‖T‖ / 2 - (interpOffDiagBlockOp T t).numericalRadius

lemma interpOffDiagDefect_def (T : H →L[ℂ] H) (t : ℝ) :
    interpOffDiagDefect T t = ‖T‖ / 2 - (interpOffDiagBlockOp T t).numericalRadius := rfl

/-- The defect `interpOffDiagDefect T t` vanishes identically on `Set.Icc (0 : ℝ) 1`. -/
theorem interpOffDiagDefect_eq_zero (T : H →L[ℂ] H) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    interpOffDiagDefect T t = 0 := by
  rw [interpOffDiagDefect_def, numericalRadius_interpOffDiagBlockOp T ht, sub_self]

/-- On a nontrivial Hilbert space, the interpolated `2 × 2` off-diagonal block operator associated
to a scalar multiple `c • 1` of the identity has numerical radius `‖c‖ / 2` for all
`t ∈ Set.Icc (0 : ℝ) 1`. -/
theorem numericalRadius_interpOffDiagBlockOp_smul_one [Nontrivial H] (c : ℂ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (interpOffDiagBlockOp (c • (1 : H →L[ℂ] H)) t).numericalRadius = ‖c‖ / 2 := by
  rw [numericalRadius_interpOffDiagBlockOp _ ht, norm_smul, norm_one, mul_one]

/-- Sharpness of the constant `2` in the weighted integral relation: if `T ≠ 0` and
`∫ t in 0..1, f t = 1`, any constant `C` bounding `(nilpotentThreeBlockOp T).numericalRadius ^ 2`
above by `C * ∫ t in 0..1, f t * (interpOffDiagBlockOp T t).numericalRadius ^ 2` satisfies
`2 ≤ C`. -/
theorem two_le_of_numericalRadius_sq_nilpotentThreeBlockOp_le {T : H →L[ℂ] H} (hT : T ≠ 0)
    {f : ℝ → ℝ} (hf_int : ∫ t in (0 : ℝ)..1, f t = 1) {C : ℝ}
    (hC : (nilpotentThreeBlockOp T).numericalRadius ^ 2 ≤
      C * ∫ t in (0 : ℝ)..1, f t * (interpOffDiagBlockOp T t).numericalRadius ^ 2) :
    2 ≤ C := by
  have hpos : 0 < ‖T‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hT)
  rw [integral_mul_numericalRadius_sq_interpOffDiagBlockOp, hf_int, one_mul,
    numericalRadius_nilpotentThreeBlockOp, mul_pow, div_pow, one_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hC
  nlinarith

end NilpotentThreeAndInterp

/-! ### Section 3: Tridiagonal Cosine Matrix and Alternating Path Block Operator Matrices -/

section TridiagCosMatrix

/-- The `m × m` symmetric tridiagonal real matrix `C_m` with zero diagonal and `1 / 2` on the
first subdiagonal and first superdiagonal. -/
def tridiagCosMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i k ↦ if k.1 = i.1 + 1 ∨ i.1 = k.1 + 1 then (1 / 2 : ℝ) else 0

lemma tridiagCosMatrix_def (m : ℕ) :
    tridiagCosMatrix m =
      Matrix.of fun i k ↦ if k.1 = i.1 + 1 ∨ i.1 = k.1 + 1 then (1 / 2 : ℝ) else 0 := rfl

@[simp, grind =]
lemma tridiagCosMatrix_apply (m : ℕ) (i k : Fin m) :
    tridiagCosMatrix m i k = if k.1 = i.1 + 1 ∨ i.1 = k.1 + 1 then (1 / 2 : ℝ) else 0 := rfl

/-- The normalized principal eigenvector `c_j = √(2 / (m + 1)) sin((j + 1) π / (m + 1))` of
`tridiagCosMatrix m`. -/
def tridiagCosEigenvec (m : ℕ) : Fin m → ℝ :=
  fun i ↦ √(2 / (m + 1 : ℝ)) * Real.sin (((i.1 + 1 : ℝ) * Real.pi) / (m + 1 : ℝ))

lemma tridiagCosEigenvec_def (m : ℕ) :
    tridiagCosEigenvec m =
      fun i ↦ √(2 / (m + 1 : ℝ)) * Real.sin (((i.1 + 1 : ℝ) * Real.pi) / (m + 1 : ℝ)) := rfl

@[simp, grind =]
lemma tridiagCosEigenvec_apply (m : ℕ) (i : Fin m) :
    tridiagCosEigenvec m i =
      √(2 / (m + 1 : ℝ)) * Real.sin (((i.1 + 1 : ℝ) * Real.pi) / (m + 1 : ℝ)) := rfl

/-- The tridiagonal matrix `tridiagCosMatrix m` is symmetric. -/
theorem tridiagCosMatrix_isSymm (m : ℕ) : (tridiagCosMatrix m).IsSymm := by
  ext i k
  simp [Matrix.transpose_apply, or_comm]

private lemma tridiagCosEigenvec_pos {m : ℕ} (i : Fin m) : 0 < tridiagCosEigenvec m i := by
  rw [tridiagCosEigenvec_apply]
  have hm1 : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have hang_pos : 0 < ((i.1 + 1 : ℝ) * Real.pi) / (m + 1 : ℝ) :=
    div_pos (mul_pos (by positivity) Real.pi_pos) hm1
  have hang_lt : ((i.1 + 1 : ℝ) * Real.pi) / (m + 1 : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hm1]
    have hi : (i.1 + 1 : ℝ) < (m + 1 : ℝ) := by exact_mod_cast Nat.add_lt_add_right i.isLt 1
    nlinarith [Real.pi_pos]
  exact mul_pos (Real.sqrt_pos.mpr (div_pos zero_lt_two hm1))
    (Real.sin_pos_of_pos_of_lt_pi hang_pos hang_lt)

private lemma tridiagCosMatrix_apply_split (m : ℕ) (i k : Fin m) :
    tridiagCosMatrix m i k =
      (if k.1 = i.1 + 1 then (1 / 2 : ℝ) else 0) +
        (if i.1 = k.1 + 1 then (1 / 2 : ℝ) else 0) := by
  rw [tridiagCosMatrix_apply]
  by_cases h1 : k.1 = i.1 + 1
  · have h2 : i.1 ≠ k.1 + 1 := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl h1) h,
      ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
      ite_eq_right_iff.mpr fun h ↦ absurd h h2, add_zero]
  · by_cases h2 : i.1 = k.1 + 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr h2) h,
        ite_eq_right_iff.mpr fun h ↦ absurd h h1,
        ite_eq_left_iff.mpr fun h ↦ absurd h2 h, zero_add]
    · simp [h1, h2]

/-- For `2 ≤ m`, the principal eigenvector `tridiagCosEigenvec m` has unit `ℓ²` norm:
`∑ i : Fin m, tridiagCosEigenvec m i ^ 2 = 1`. -/
theorem sum_tridiagCosEigenvec_sq {m : ℕ} (hm : 2 ≤ m) :
    ∑ i : Fin m, tridiagCosEigenvec m i ^ 2 = 1 := by
  set θ : ℝ := Real.pi / (m + 1 : ℝ)
  have hm1_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have hm1_gt : (1 : ℝ) < (m + 1 : ℝ) := by exact_mod_cast (by omega : 1 < m + 1)
  have hθ_pos : 0 < θ := div_pos Real.pi_pos hm1_pos
  have hθ_lt : θ < Real.pi := div_lt_self Real.pi_pos hm1_gt
  have hsin_ne : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt).ne'
  have hstep : ∀ k : ℕ, 4 * Real.sin θ * Real.sin (((k + 1 : ℝ) * θ)) ^ 2 =
      2 * Real.sin θ -
        (Real.sin (((2 * ((k + 1 : ℕ) : ℝ) + 1) * θ)) -
          Real.sin (((2 * (k : ℝ) + 1) * θ))) := fun k ↦ by
    set B : ℝ := (k + 1 : ℝ) * θ
    have h1 : (2 * ((k + 1 : ℕ) : ℝ) + 1) * θ = 2 * B + θ := by push_cast; ring
    have h2 : (2 * (k : ℝ) + 1) * θ = 2 * B - θ := by simp only [B]; ring
    rw [h1, h2, Real.sin_add, Real.sin_sub, Real.cos_two_mul, Real.cos_sq']
    ring
  have hsum_sin : ∑ k ∈ Finset.range m, Real.sin (((k + 1 : ℝ) * θ)) ^ 2 = (m + 1 : ℝ) / 2 := by
    have h4 : 4 * Real.sin θ * ∑ k ∈ Finset.range m, Real.sin (((k + 1 : ℝ) * θ)) ^ 2 =
        4 * Real.sin θ * ((m + 1 : ℝ) / 2) := by
      rw [Finset.mul_sum]
      simp_rw [hstep]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Finset.sum_range_sub (fun k : ℕ ↦ Real.sin (((2 * (k : ℝ) + 1) * θ)))]
      have hmθ : (m + 1 : ℝ) * θ = Real.pi := mul_div_cancel₀ Real.pi hm1_pos.ne'
      have hend : (2 * (m : ℝ) + 1) * θ = 2 * Real.pi - θ := by linear_combination 2 * hmθ
      have hstart : (2 * ((0 : ℕ) : ℝ) + 1) * θ = θ := by push_cast; ring
      rw [hend, hstart, Real.sin_two_pi_sub]
      ring
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num) hsin_ne) h4
  have hrewrite : ∑ i : Fin m, tridiagCosEigenvec m i ^ 2 =
      (2 / (m + 1 : ℝ)) * ∑ k ∈ Finset.range m, Real.sin (((k + 1 : ℝ) * θ)) ^ 2 := by
    simp_rw [tridiagCosEigenvec_apply]
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
      (√(2 / (m + 1 : ℝ)) * Real.sin (((k + 1 : ℝ) * Real.pi) / (m + 1 : ℝ))) ^ 2),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_div_assoc]
  rw [hrewrite, hsum_sin]
  field_simp

/-- Eigenvalue equation `(tridiagCosMatrix m).mulVec (tridiagCosEigenvec m) =
cos(π / (m + 1)) • tridiagCosEigenvec m`. -/
theorem tridiagCosMatrix_mulVec_eigenvec (m : ℕ) :
    (tridiagCosMatrix m).mulVec (tridiagCosEigenvec m) =
      Real.cos (Real.pi / (m + 1 : ℝ)) • tridiagCosEigenvec m := by
  ext i
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  set θ : ℝ := Real.pi / (m + 1 : ℝ)
  set c : ℝ := √(2 / (m + 1 : ℝ))
  set g : ℕ → ℝ := fun n ↦ c * Real.sin ((n : ℝ) * θ)
  have hg0 : g 0 = 0 := by simp [g]
  have hgm1 : g (m + 1) = 0 := by
    have hm1_ne : (m + 1 : ℝ) ≠ 0 := by positivity
    have hmul : ((m + 1 : ℕ) : ℝ) * θ = Real.pi := by
      simp only [θ, Nat.cast_add, Nat.cast_one]
      exact mul_div_cancel₀ Real.pi hm1_ne
    change c * Real.sin (((m + 1 : ℕ) : ℝ) * θ) = 0
    rw [hmul, Real.sin_pi, mul_zero]
  have hgeig : ∀ k : Fin m, tridiagCosEigenvec m k = g (k.1 + 1) := fun k ↦ by
    simp only [tridiagCosEigenvec_apply, g, θ, c, Nat.cast_add, Nat.cast_one, mul_div_assoc]
  simp_rw [tridiagCosMatrix_apply_split, hgeig, add_mul, Finset.sum_add_distrib]
  have hsup : ∑ k : Fin m, (if k.1 = i.1 + 1 then (1 / 2 : ℝ) else 0) * g (k.1 + 1) =
      (1 / 2) * g (i.1 + 2) := by
    by_cases hi : i.1 + 1 < m
    · rw [Finset.sum_eq_single ⟨i.1 + 1, hi⟩]
      · simp
      · intro k _ hk
        have hne : k.1 ≠ i.1 + 1 := fun hval ↦ hk (Fin.ext hval)
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · have him : i.1 + 2 = m + 1 := by omega
      have hzero : ∑ k : Fin m, (if k.1 = i.1 + 1 then (1 / 2 : ℝ) else 0) * g (k.1 + 1) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          have hne : k.1 ≠ i.1 + 1 := by omega
          simp [hne]
      rw [hzero, him, hgm1, mul_zero]
  have hsub : ∑ k : Fin m, (if i.1 = k.1 + 1 then (1 / 2 : ℝ) else 0) * g (k.1 + 1) =
      (1 / 2) * g i.1 := by
    by_cases hi : 0 < i.1
    · rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
      · have h1 : i.1 - 1 + 1 = i.1 := by omega
        simp [h1]
      · intro k _ hk
        have hne : i.1 ≠ k.1 + 1 := fun hval ↦ hk (Fin.ext (show k.1 = i.1 - 1 by omega))
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · have hi0 : i.1 = 0 := by omega
      have hzero : ∑ k : Fin m, (if i.1 = k.1 + 1 then (1 / 2 : ℝ) else 0) * g (k.1 + 1) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          have hne : i.1 ≠ k.1 + 1 := by omega
          simp [hne]
      rw [hzero, hi0, hg0, mul_zero]
  rw [hsup, hsub]
  have htrig : g (i.1 + 2) + g i.1 = 2 * Real.cos θ * g (i.1 + 1) := by
    simp only [g]
    have ha : ((i.1 + 2 : ℕ) : ℝ) * θ = ((i.1 + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
    have hb : (i.1 : ℝ) * θ = ((i.1 + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
    rw [ha, hb, Real.sin_add, Real.sin_sub]
    ring
  linarith

/-- Quadratic form upper bound for `tridiagCosMatrix m`: for every `a : Fin m → ℝ`,
`∑ i, ∑ k, a i * tridiagCosMatrix m i k * a k ≤ cos(π / (m + 1)) * ∑ i, a i ^ 2`. -/
theorem quadForm_tridiagCosMatrix_le (m : ℕ) (a : Fin m → ℝ) :
    ∑ i : Fin m, ∑ k : Fin m, a i * tridiagCosMatrix m i k * a k ≤
      Real.cos (Real.pi / (m + 1 : ℝ)) * ∑ i : Fin m, a i ^ 2 := by
  set C := tridiagCosMatrix m
  set v := tridiagCosEigenvec m
  set μ : ℝ := Real.cos (Real.pi / (m + 1 : ℝ))
  have hC_nonneg : ∀ i k : Fin m, 0 ≤ C i k := fun i k ↦ by
    simp only [C, tridiagCosMatrix_apply]
    split_ifs <;> norm_num
  have hv_pos : ∀ i : Fin m, 0 < v i := tridiagCosEigenvec_pos
  have heig : ∀ i : Fin m, ∑ k : Fin m, C i k * v k = μ * v i := fun i ↦ by
    simpa [C, v, μ, Matrix.mulVec, dotProduct] using congrFun (tridiagCosMatrix_mulVec_eigenvec m) i
  have hC_symm : ∀ i k : Fin m, C i k = C k i := fun i k ↦ by
    simpa [C, Matrix.transpose_apply] using congrFun (congrFun (tridiagCosMatrix_isSymm m) k) i
  have hsos_nonneg : 0 ≤ ∑ i : Fin m, ∑ k : Fin m,
      C i k * v i * v k * (a i / v i - a k / v k) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg (hC_nonneg i k) (hv_pos i).le) (hv_pos k).le)
        (sq_nonneg _)
  have hterm : ∀ i k : Fin m,
      C i k * v i * v k * (a i / v i - a k / v k) ^ 2 =
        (a i ^ 2 / v i) * (C i k * v k) - 2 * (a i * C i k * a k) +
          (a k ^ 2 / v k) * (C k i * v i) := fun i k ↦ by
    have hvi : v i ≠ 0 := (hv_pos i).ne'
    have hvk : v k ≠ 0 := (hv_pos k).ne'
    rw [hC_symm i k]
    field_simp
    ring
  have hsos_eq : (∑ i : Fin m, ∑ k : Fin m, C i k * v i * v k * (a i / v i - a k / v k) ^ 2) =
      2 * (μ * ∑ i : Fin m, a i ^ 2) - 2 * ∑ i : Fin m, ∑ k : Fin m, a i * C i k * a k := by
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hsum1 : ∑ i : Fin m, ∑ k : Fin m, (a i ^ 2 / v i) * (C i k * v k) =
        μ * ∑ i : Fin m, a i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.mul_sum, heig i]
      have hvi : v i ≠ 0 := (hv_pos i).ne'
      field_simp
    have hsum3 : ∑ i : Fin m, ∑ k : Fin m, (a k ^ 2 / v k) * (C k i * v i) =
        μ * ∑ k : Fin m, a k ^ 2 := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.mul_sum, heig k]
      have hvk : v k ≠ 0 := (hv_pos k).ne'
      field_simp
    have hsum2 : ∑ x : Fin m, ∑ y : Fin m, 2 * (a x * C x y * a y) =
        2 * ∑ x : Fin m, ∑ y : Fin m, a x * C x y * a y := by
      simp_rw [← Finset.mul_sum]
    rw [hsum1, hsum2, hsum3]
    ring
  linarith

private lemma sum_superdiag_eq_quadForm_tridiagCosMatrix (m : ℕ) (a : Fin m → ℝ) :
    ∑ i : Fin m, ∑ k : Fin m, (if k.1 = i.1 + 1 then a i * a k else 0) =
      ∑ i : Fin m, ∑ k : Fin m, a i * tridiagCosMatrix m i k * a k := by
  have hpoint : ∀ i k : Fin m, a i * tridiagCosMatrix m i k * a k =
      (1 / 2) * (if k.1 = i.1 + 1 then a i * a k else 0) +
        (1 / 2) * (if i.1 = k.1 + 1 then a i * a k else 0) := fun i k ↦ by
    rw [tridiagCosMatrix_apply_split]
    split_ifs <;> ring
  simp_rw [hpoint, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hswap : ∑ i : Fin m, ∑ k : Fin m, (if i.1 = k.1 + 1 then a i * a k else 0) =
      ∑ k : Fin m, ∑ i : Fin m, (if i.1 = k.1 + 1 then a k * a i else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm]
  linarith

end TridiagCosMatrix

section AlternatingPath

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The `(i, k)` block entry of the `m × m` alternating superdiagonal path operator matrix, equal
to `T` when `k.1 = i.1 + 1` with `Even i.1`, `T†` when `k.1 = i.1 + 1` with `¬ Even i.1`, and `0`
otherwise. -/
def alternatingPathEntry (T : H →L[ℂ] H) (m : ℕ) (i k : Fin m) : H →L[ℂ] H :=
  if k.1 = i.1 + 1 then (if Even i.1 then T else T†) else 0

lemma alternatingPathEntry_def (T : H →L[ℂ] H) (m : ℕ) (i k : Fin m) :
    alternatingPathEntry T m i k =
      if k.1 = i.1 + 1 then (if Even i.1 then T else T†) else 0 := rfl

@[simp, grind =]
lemma alternatingPathEntry_of_ne (T : H →L[ℂ] H) {m : ℕ} {i k : Fin m} (h : k.1 ≠ i.1 + 1) :
    alternatingPathEntry T m i k = 0 := by
  simp [alternatingPathEntry_def, h]

@[simp, grind =]
lemma alternatingPathEntry_of_even (T : H →L[ℂ] H) {m : ℕ} {i k : Fin m}
    (hk : k.1 = i.1 + 1) (hi : Even i.1) :
    alternatingPathEntry T m i k = T := by
  simp [alternatingPathEntry_def, hk, hi]

@[simp, grind =]
lemma alternatingPathEntry_of_not_even (T : H →L[ℂ] H) {m : ℕ} {i k : Fin m}
    (hk : k.1 = i.1 + 1) (hi : ¬ Even i.1) :
    alternatingPathEntry T m i k = T† := by
  simp [alternatingPathEntry_def, hk, hi]

/-- For `m = 3`, the `(0, 1)` superdiagonal block of `alternatingPathOp T 3` equals `T`. -/
lemma alternatingPathEntry_three_zero_one (T : H →L[ℂ] H) :
    alternatingPathEntry T 3 0 1 = T := by
  simp

/-- For `m = 3`, the `(1, 2)` superdiagonal block of `alternatingPathOp T 3` equals `T†`. -/
lemma alternatingPathEntry_three_one_two (T : H →L[ℂ] H) :
    alternatingPathEntry T 3 1 2 = T† := by
  simp

/-- The `m × m` alternating superdiagonal path block operator matrix `𝕋_m` on
`PiLp 2 (fun _ : Fin m ↦ H)`. -/
def alternatingPathOp (T : H →L[ℂ] H) (m : ℕ) :
    PiLp 2 (fun _ : Fin m ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin m ↦ H) :=
  ContinuousLinearMap.piBlockOp (alternatingPathEntry T m)

lemma alternatingPathOp_def (T : H →L[ℂ] H) (m : ℕ) :
    alternatingPathOp T m = ContinuousLinearMap.piBlockOp (alternatingPathEntry T m) := rfl

@[simp, grind =]
lemma alternatingPathOp_apply (T : H →L[ℂ] H) (m : ℕ) (x : PiLp 2 (fun _ : Fin m ↦ H))
    (i : Fin m) :
    alternatingPathOp T m x i = ∑ k : Fin m, alternatingPathEntry T m i k (x k) := by
  rw [alternatingPathOp_def, ContinuousLinearMap.piBlockOp_apply]

/-- For every `2 ≤ m` and `T : H →L[ℂ] H`, the `m × m` alternating superdiagonal path block
operator matrix `alternatingPathOp T m` has numerical radius `‖T‖ * cos(π / (m + 1))`. -/
theorem numericalRadius_alternatingPathOp (T : H →L[ℂ] H) {m : ℕ} (hm : 2 ≤ m) :
    (alternatingPathOp T m).numericalRadius = ‖T‖ * Real.cos (Real.pi / (m + 1 : ℝ)) := by
  set θ : ℝ := Real.pi / (m + 1 : ℝ)
  have hm1_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have hθ_lt_half : θ < Real.pi / 2 := by
    rw [div_lt_div_iff₀ hm1_pos zero_lt_two]
    have hm3 : (2 : ℝ) < (m + 1 : ℝ) := by exact_mod_cast (by omega : 2 < m + 1)
    nlinarith [Real.pi_pos]
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos hm1_pos], hθ_lt_half⟩
  refine le_antisymm ?_ ?_
  · rw [(alternatingPathOp T m).numericalRadius_le_iff (mul_nonneg (norm_nonneg T) hcos_pos.le)]
    intro x hx
    have hx_sq : ∑ i : Fin m, ‖x i‖ ^ 2 = 1 := by
      have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin m ↦ H) x
      rw [hx, one_pow] at h
      exact h.symm
    have hinner : ⟪x, alternatingPathOp T m x⟫_ℂ =
        ∑ i : Fin m, ∑ k : Fin m, ⟪x i, alternatingPathEntry T m i k (x k)⟫_ℂ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [alternatingPathOp_apply, inner_sum]
    have hterm_le : ∀ i k : Fin m, ‖⟪x i, alternatingPathEntry T m i k (x k)⟫_ℂ‖ ≤
        ‖T‖ * (if k.1 = i.1 + 1 then ‖x i‖ * ‖x k‖ else 0) := fun i k ↦ by
      by_cases hk : k.1 = i.1 + 1
      · simp only [alternatingPathEntry_def, hk, ↓reduceIte]
        set E : H →L[ℂ] H := if Even i.1 then T else T†
        have hnorm_E : ‖E‖ = ‖T‖ := by
          dsimp only [E]; split_ifs <;> simp
        calc ‖⟪x i, E (x k)⟫_ℂ‖
            ≤ ‖x i‖ * ‖E (x k)‖ := norm_inner_le_norm _ _
          _ ≤ ‖x i‖ * (‖E‖ * ‖x k‖) :=
            mul_le_mul_of_nonneg_left (E.le_opNorm (x k)) (norm_nonneg _)
          _ = ‖T‖ * (‖x i‖ * ‖x k‖) := by rw [hnorm_E]; ring
      · simp [hk]
    rw [hinner]
    calc ‖∑ i : Fin m, ∑ k : Fin m, ⟪x i, alternatingPathEntry T m i k (x k)⟫_ℂ‖
        ≤ ∑ i : Fin m, ‖∑ k : Fin m, ⟪x i, alternatingPathEntry T m i k (x k)⟫_ℂ‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i : Fin m, ∑ k : Fin m, ‖⟪x i, alternatingPathEntry T m i k (x k)⟫_ℂ‖ :=
          Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _
      _ ≤ ∑ i : Fin m, ∑ k : Fin m, ‖T‖ * (if k.1 = i.1 + 1 then ‖x i‖ * ‖x k‖ else 0) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ hterm_le i k
      _ = ‖T‖ * ∑ i : Fin m, ∑ k : Fin m, (if k.1 = i.1 + 1 then ‖x i‖ * ‖x k‖ else 0) := by
          simp_rw [← Finset.mul_sum]
      _ = ‖T‖ * ∑ i : Fin m, ∑ k : Fin m, ‖x i‖ * tridiagCosMatrix m i k * ‖x k‖ := by
          rw [sum_superdiag_eq_quadForm_tridiagCosMatrix]
      _ ≤ ‖T‖ * (Real.cos θ * ∑ i : Fin m, ‖x i‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (quadForm_tridiagCosMatrix_le m (fun i ↦ ‖x i‖))
            (norm_nonneg T)
      _ = ‖T‖ * Real.cos θ := by rw [hx_sq, mul_one]
  · suffices h : ‖T‖ ≤ ((Real.cos θ)⁻¹ * (alternatingPathOp T m).numericalRadius) by
      linarith [(le_inv_mul_iff₀ hcos_pos).mp h]
    have hw_nn : 0 ≤ (alternatingPathOp T m).numericalRadius :=
      (alternatingPathOp T m).numericalRadius_nonneg
    refine T.opNorm_le_bound (mul_nonneg (inv_nonneg.mpr hcos_pos.le) hw_nn) fun y ↦ ?_
    by_cases hy : y = 0
    · simp [hy]
    · by_cases hTy : T y = 0
      · rw [hTy, norm_zero]
        exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hcos_pos.le) hw_nn) (norm_nonneg y)
      · set e : H := unitVec y
        have he : ‖e‖ = 1 := norm_unitVec hy
        have hTe_eq : (‖y‖ : ℂ) • T e = T y := by rw [← map_smul, smul_unitVec hy]
        have hTe_norm : ‖y‖ * ‖T e‖ = ‖T y‖ := by
          simpa [norm_smul] using congrArg norm hTe_eq
        have hTe : T e ≠ 0 := fun h0 ↦ hTy (by rw [← hTe_eq, h0, smul_zero])
        set u : H := unitVec (T e)
        have hu : ‖u‖ = 1 := norm_unitVec hTe
        set v : Fin m → ℝ := tridiagCosEigenvec m
        set x : PiLp 2 (fun _ : Fin m ↦ H) :=
          WithLp.toLp 2 fun i : Fin m ↦ (v i : ℂ) • (if Even i.1 then u else e)
        have hx_coord : ∀ i : Fin m, x i = (v i : ℂ) • (if Even i.1 then u else e) := fun _ ↦ rfl
        have hx : ‖x‖ = 1 := by
          refine (sq_eq_sq₀ (norm_nonneg x) zero_le_one).mp ?_
          rw [PiLp.norm_sq_eq_of_L2]
          have hcoord : ∀ i : Fin m, ‖x i‖ ^ 2 = v i ^ 2 := fun i ↦ by
            have hv_nn : 0 ≤ v i := (tridiagCosEigenvec_pos i).le
            have hnorm_ue : ‖(if Even i.1 then u else e)‖ = 1 := by
              split_ifs <;> assumption
            rw [hx_coord i, norm_smul, Complex.norm_real, Real.norm_of_nonneg hv_nn, hnorm_ue,
              mul_one]
          simp_rw [hcoord]
          rw [sum_tridiagCosEigenvec_sq hm, one_pow]
        have hterm : ∀ i k : Fin m, ⟪x i, alternatingPathEntry T m i k (x k)⟫_ℂ =
            (((if k.1 = i.1 + 1 then v i * v k else 0) * ‖T e‖ : ℝ) : ℂ) := fun i k ↦ by
          by_cases hk : k.1 = i.1 + 1
          · have huTe : ⟪u, T e⟫_ℂ = (‖T e‖ : ℂ) := inner_unitVec_self_apply T hTe
            have hTeu : ⟪T e, u⟫_ℂ = (‖T e‖ : ℂ) := by
              rw [← inner_conj_symm, huTe, Complex.conj_ofReal]
            by_cases hi : Even i.1
            · have hk_not : ¬ Even k.1 := by
                rw [hk, Nat.even_add_one, not_not]
                exact hi
              have hxi : x i = (v i : ℂ) • u := by simp [hx_coord i, hi]
              have hxk : x k = (v k : ℂ) • e := by simp [hx_coord k, hk_not]
              rw [alternatingPathEntry_of_even T hk hi, hxi, hxk,
                ite_eq_left_iff.mpr fun h ↦ absurd hk h]
              simp only [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, huTe]
              push_cast; ring
            · have hk_even : Even k.1 := by rwa [hk, Nat.even_add_one]
              have hxi : x i = (v i : ℂ) • e := by simp [hx_coord i, hi]
              have hxk : x k = (v k : ℂ) • u := by simp [hx_coord k, hk_even]
              rw [alternatingPathEntry_of_not_even T hk hi, hxi, hxk,
                ite_eq_left_iff.mpr fun h ↦ absurd hk h]
              simp only [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
                ContinuousLinearMap.adjoint_inner_right, hTeu]
              push_cast; ring
          · simp [hk]
        have hsum_v : ∑ i : Fin m, ∑ k : Fin m, (if k.1 = i.1 + 1 then v i * v k else 0) =
            Real.cos θ := by
          rw [sum_superdiag_eq_quadForm_tridiagCosMatrix]
          have hmulv : ∀ i : Fin m, ∑ k : Fin m, v i * tridiagCosMatrix m i k * v k =
              Real.cos θ * v i ^ 2 := fun i ↦ by
            have heig_i := congrFun (tridiagCosMatrix_mulVec_eigenvec m) i
            simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at heig_i
            calc ∑ k : Fin m, v i * tridiagCosMatrix m i k * v k
                = v i * ∑ k : Fin m, tridiagCosMatrix m i k * v k := by
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun k _ ↦ by ring
              _ = v i * (Real.cos θ * v i) := by rw [heig_i]
              _ = Real.cos θ * v i ^ 2 := by ring
          simp_rw [hmulv]
          rw [← Finset.mul_sum, sum_tridiagCosEigenvec_sq hm, mul_one]
        have hval : ⟪x, alternatingPathOp T m x⟫_ℂ = ((‖T e‖ * Real.cos θ : ℝ) : ℂ) := by
          rw [PiLp.inner_apply]
          simp_rw [alternatingPathOp_apply, inner_sum, hterm, ← Complex.ofReal_sum]
          congr 1
          simp_rw [← Finset.sum_mul]
          rw [hsum_v, mul_comm]
        have hb := (alternatingPathOp T m).norm_inner_apply_self_le_numericalRadius x
        rw [hx, one_pow, mul_one, hval, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)] at hb
        have h1 : ‖T e‖ ≤ (Real.cos θ)⁻¹ * (alternatingPathOp T m).numericalRadius :=
          (le_inv_mul_iff₀ hcos_pos).mpr (by linarith)
        calc ‖T y‖ = ‖T e‖ * ‖y‖ := by rw [← hTe_norm, mul_comm]
          _ ≤ ((Real.cos θ)⁻¹ * (alternatingPathOp T m).numericalRadius) * ‖y‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg y)

end AlternatingPath

/-! ### Specializations `m = 2` and `m = 3` and Path-Length Limit -/

section PiLpEquiv

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Linear isometric equivalence identifying `PiLp 2 (fun _ : Fin 2 ↦ H)` with
`WithLp 2 (H × H)`. -/
def piLpTwoEquivWithLp : PiLp 2 (fun _ : Fin 2 ↦ H) ≃ₗᵢ[ℂ] WithLp 2 (H × H) where
  toFun x := WithLp.toLp 2 (x 0, x 1)
  invFun p := WithLp.toLp 2 ![p.fst, p.snd]
  map_add' x y := WithLp.ofLp_injective 2 <| Prod.ext rfl rfl
  map_smul' c x := WithLp.ofLp_injective 2 <| Prod.ext rfl rfl
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv p := WithLp.ofLp_injective 2 <| Prod.ext rfl rfl
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    rfl

lemma piLpTwoEquivWithLp_def (x : PiLp 2 (fun _ : Fin 2 ↦ H)) :
    piLpTwoEquivWithLp x = WithLp.toLp 2 (x 0, x 1) := rfl

@[simp, grind =]
lemma piLpTwoEquivWithLp_apply (x : PiLp 2 (fun _ : Fin 2 ↦ H)) :
    piLpTwoEquivWithLp x = WithLp.toLp 2 (x 0, x 1) := rfl

@[simp, grind =]
lemma piLpTwoEquivWithLp_symm_apply (p : WithLp 2 (H × H)) :
    piLpTwoEquivWithLp.symm p = WithLp.toLp 2 ![p.fst, p.snd] := rfl

/-- Linear isometric equivalence identifying `PiLp 2 (fun _ : Fin 3 ↦ H)` with
`WithLp 2 (H × WithLp 2 (H × H))`. -/
def piLpThreeEquivWithLp :
    PiLp 2 (fun _ : Fin 3 ↦ H) ≃ₗᵢ[ℂ] WithLp 2 (H × WithLp 2 (H × H)) where
  toFun x := WithLp.toLp 2 (x 0, WithLp.toLp 2 (x 1, x 2))
  invFun p := WithLp.toLp 2 ![p.fst, p.snd.fst, p.snd.snd]
  map_add' x y := WithLp.ofLp_injective 2 <| Prod.ext rfl <|
    WithLp.ofLp_injective 2 <| Prod.ext rfl rfl
  map_smul' c x := WithLp.ofLp_injective 2 <| Prod.ext rfl <|
    WithLp.ofLp_injective 2 <| Prod.ext rfl rfl
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv p := WithLp.ofLp_injective 2 <| Prod.ext rfl <|
    WithLp.ofLp_injective 2 <| Prod.ext rfl rfl
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      Fin.sum_univ_three]
    change ‖x 0‖ ^ 2 + (‖x 1‖ ^ 2 + ‖x 2‖ ^ 2) = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2
    ring

lemma piLpThreeEquivWithLp_def (x : PiLp 2 (fun _ : Fin 3 ↦ H)) :
    piLpThreeEquivWithLp x = WithLp.toLp 2 (x 0, WithLp.toLp 2 (x 1, x 2)) := rfl

@[simp, grind =]
lemma piLpThreeEquivWithLp_apply (x : PiLp 2 (fun _ : Fin 3 ↦ H)) :
    piLpThreeEquivWithLp x = WithLp.toLp 2 (x 0, WithLp.toLp 2 (x 1, x 2)) := rfl

@[simp, grind =]
lemma piLpThreeEquivWithLp_symm_apply (p : WithLp 2 (H × WithLp 2 (H × H))) :
    piLpThreeEquivWithLp.symm p = WithLp.toLp 2 ![p.fst, p.snd.fst, p.snd.snd] := rfl

end PiLpEquiv

section PathSpecializationsAndLimit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Conjugating `alternatingPathOp T 2` by `piLpTwoEquivWithLp` produces `offDiagBlockOp T 0`. -/
theorem conj_piLpTwoEquivWithLp_alternatingPathOp (T : H →L[ℂ] H) :
    ((piLpTwoEquivWithLp (H := H)) : PiLp 2 (fun _ : Fin 2 ↦ H) →L[ℂ] WithLp 2 (H × H)) ∘L
        alternatingPathOp T 2 ∘L
        ((piLpTwoEquivWithLp (H := H)).symm :
          WithLp 2 (H × H) →L[ℂ] PiLp 2 (fun _ : Fin 2 ↦ H)) =
      offDiagBlockOp T 0 := by
  ext p
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · simp [Fin.sum_univ_two, alternatingPathEntry_def]
  · simp [Fin.sum_univ_two, alternatingPathEntry_def]

/-- For `m = 2`, `(alternatingPathOp T 2).numericalRadius = (1 / 2) * ‖T‖`. -/
theorem numericalRadius_alternatingPathOp_two (T : H →L[ℂ] H) :
    (alternatingPathOp T 2).numericalRadius = (1 / 2) * ‖T‖ := by
  rw [numericalRadius_alternatingPathOp T (by omega : 2 ≤ 2)]
  norm_num [Real.cos_pi_div_three]
  ring

/-- Isometric conjugation equates `(offDiagBlockOp T 0).numericalRadius` with
`(alternatingPathOp T 2).numericalRadius = (1 / 2) * ‖T‖`. -/
theorem numericalRadius_offDiagBlockOp_zero_eq_alternatingPathOp (T : H →L[ℂ] H) :
    (offDiagBlockOp T 0).numericalRadius = (alternatingPathOp T 2).numericalRadius := by
  rw [← conj_piLpTwoEquivWithLp_alternatingPathOp T]
  exact ContinuousLinearMap.numericalRadius_linearIsometryEquiv_conj
    (piLpTwoEquivWithLp (H := H)).symm (alternatingPathOp T 2)

/-- Conjugating `alternatingPathOp T 3` by `piLpThreeEquivWithLp` produces
`nilpotentThreeBlockOp T`. -/
theorem conj_piLpThreeEquivWithLp_alternatingPathOp (T : H →L[ℂ] H) :
    ((piLpThreeEquivWithLp (H := H)) :
        PiLp 2 (fun _ : Fin 3 ↦ H) →L[ℂ] WithLp 2 (H × WithLp 2 (H × H))) ∘L
        alternatingPathOp T 3 ∘L
        ((piLpThreeEquivWithLp (H := H)).symm :
          WithLp 2 (H × WithLp 2 (H × H)) →L[ℂ] PiLp 2 (fun _ : Fin 3 ↦ H)) =
      nilpotentThreeBlockOp T := by
  ext p
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)))
  · simp [Fin.sum_univ_three, alternatingPathEntry_def]
  · simp [Fin.sum_univ_three, alternatingPathEntry_def]
  · simp [Fin.sum_univ_three, alternatingPathEntry_def]

/-- For `m = 3`, `(alternatingPathOp T 3).numericalRadius = (1 / √2) * ‖T‖`. -/
theorem numericalRadius_alternatingPathOp_three (T : H →L[ℂ] H) :
    (alternatingPathOp T 3).numericalRadius = (1 / √2) * ‖T‖ := by
  rw [numericalRadius_alternatingPathOp T (by omega : 2 ≤ 3)]
  have h4 : ((3 : ℕ) + 1 : ℝ) = 4 := by norm_num
  rw [h4, Real.cos_pi_div_four]
  have hsqrt : √2 / 2 = 1 / √2 := by
    rw [div_eq_div_iff (by norm_num) (Real.sqrt_pos.mpr zero_lt_two).ne',
      mul_self_eq_mul_self_iff.mpr (Or.inl rfl)]
    simp
  rw [hsqrt, mul_comm]

/-- Isometric conjugation equates `(nilpotentThreeBlockOp T).numericalRadius` with
`(alternatingPathOp T 3).numericalRadius`, recovering `(1 / √2) * ‖T‖` as the `m = 3` member of the
alternating path family. -/
theorem numericalRadius_nilpotentThreeBlockOp_eq_alternatingPathOp (T : H →L[ℂ] H) :
    (nilpotentThreeBlockOp T).numericalRadius = (alternatingPathOp T 3).numericalRadius := by
  rw [← conj_piLpThreeEquivWithLp_alternatingPathOp T]
  exact ContinuousLinearMap.numericalRadius_linearIsometryEquiv_conj
    (piLpThreeEquivWithLp (H := H)).symm (alternatingPathOp T 3)

/-- As `m → ∞`, the numerical radius `(alternatingPathOp T m).numericalRadius` converges to the
operator norm `‖T‖`. -/
theorem tendsto_numericalRadius_alternatingPathOp (T : H →L[ℂ] H) :
    Filter.Tendsto (fun m : ℕ ↦ (alternatingPathOp T m).numericalRadius)
      Filter.atTop (nhds ‖T‖) := by
  have hev : (fun m : ℕ ↦ ‖T‖ * Real.cos (Real.pi / (m + 1 : ℝ))) =ᶠ[Filter.atTop]
      fun m : ℕ ↦ (alternatingPathOp T m).numericalRadius := by
    filter_upwards [Filter.eventually_ge_atTop 2] with m hm
    exact (numericalRadius_alternatingPathOp T hm).symm
  refine Filter.Tendsto.congr' hev ?_
  have hdiv : Filter.Tendsto (fun m : ℕ ↦ Real.pi / (m + 1 : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hcos : Filter.Tendsto (fun m : ℕ ↦ Real.cos (Real.pi / (m + 1 : ℝ)))
      Filter.atTop (nhds 1) := by
    simpa [Function.comp_def, Real.cos_zero] using (Real.continuous_cos.tendsto 0).comp hdiv
  simpa using tendsto_const_nhds.mul hcos

end PathSpecializationsAndLimit

/-! ### Section 4: Infinite-Dimensional `ℓ²(ℕ, ℂ)` Unilateral Shift Witness -/

section UnilateralShiftWitness

/-- Linear isometric unilateral right shift on `lp (fun _ : ℕ ↦ ℂ) 2`, sending each standard
orthonormal basis vector `e_n` to `e_{n + 1}`. -/
def unilateralShiftLi : lp (fun _ : ℕ ↦ ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  ((HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (lp (fun _ : ℕ ↦ ℂ) 2))).orthonormal.comp
    Nat.succ Nat.succ_injective).orthogonalFamily.linearIsometry

lemma unilateralShiftLi_def :
    unilateralShiftLi =
      ((HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (lp (fun _ : ℕ ↦ ℂ) 2))).orthonormal.comp
        Nat.succ Nat.succ_injective).orthogonalFamily.linearIsometry := rfl

/-- The unilateral right shift bounded operator on the infinite-dimensional Hilbert space
`lp (fun _ : ℕ ↦ ℂ) 2`. -/
def unilateralShiftL2 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  unilateralShiftLi.toContinuousLinearMap

lemma unilateralShiftL2_def :
    unilateralShiftL2 = unilateralShiftLi.toContinuousLinearMap := rfl

/-- The unilateral right shift on `lp (fun _ : ℕ ↦ ℂ) 2` has operator norm `1`. -/
@[simp]
theorem opNorm_unilateralShiftL2 : ‖unilateralShiftL2‖ = 1 := by
  have he₀ : lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 1 ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun f : lp (fun _ : ℕ ↦ ℂ) 2 ↦ f 0) h
    simp only [lp.single_apply_self, lp.coeFn_zero, Pi.zero_apply, one_ne_zero] at h0
  have : Nontrivial (lp (fun _ : ℕ ↦ ℂ) 2) := ⟨_, 0, he₀⟩
  exact unilateralShiftLi.norm_toContinuousLinearMap

/-- On `lp (fun _ : ℕ ↦ ℂ) 2`, the `3 × 3` nilpotent block operator built from `unilateralShiftL2`
has numerical radius `1 / √2`. -/
theorem numericalRadius_nilpotentThreeBlockOp_unilateralShiftL2 :
    (nilpotentThreeBlockOp unilateralShiftL2).numericalRadius = 1 / √2 := by
  rw [numericalRadius_nilpotentThreeBlockOp, opNorm_unilateralShiftL2, mul_one]

/-- On `lp (fun _ : ℕ ↦ ℂ) 2`, for every `2 ≤ m`, the `m × m` alternating path block operator built
from `unilateralShiftL2` has numerical radius `cos(π / (m + 1))`. -/
theorem numericalRadius_alternatingPathOp_unilateralShiftL2 {m : ℕ} (hm : 2 ≤ m) :
    (alternatingPathOp unilateralShiftL2 m).numericalRadius =
      Real.cos (Real.pi / (m + 1 : ℝ)) := by
  rw [numericalRadius_alternatingPathOp unilateralShiftL2 hm, opNorm_unilateralShiftL2, one_mul]

end UnilateralShiftWitness

end Papers.arxiv_2610_15242.NumericalRadiusIntegral
