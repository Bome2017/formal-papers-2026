module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Benner, Martin Köhler, Xiaobo Liu,
   Eda Oktay, "Reduced and Mixed-Precision Block Householder QR Factorization",
   arXiv:2610.38537, https://arxiv.org/abs/2610.38537. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FloatingPoint.Binade
public import PaperLib.NumericalAnalysis.FloatingPoint.MixedPrecision
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Householder

/-!
# Definitions, Mixed-Precision Reflectors, WY Representation, and Cost Identities

Core definitions and exact algebraic identities for the mixed-precision block Householder QR
algorithm (`mpWYQR`) in Lean with standard axioms, matching Sections 1–4 of Benner, Köhler, Liu,
and Oktay (*Reduced and Mixed-Precision Block Householder QR Factorization*, `arXiv:2610.38537`):

1. **IEEE-754 fp16 and fp32 constants**: `fp16Precision`, `fp32Precision`, `fp16UnitRoundoff`,
   `fp32UnitRoundoff`, ordering, and tight decimal enclosures.
2. **Exact Householder reflectors and tail-norm decomposition**: `signNonzero`, `tailNormSq`,
   `householderAlpha`, `householderUnnormVec`, `householderUnitVec`, `householderBeta`, and
   `householderReflector`, bridged to `Matrix.householder`.
3. **Mixed-precision rounding schedules and computed reflectors**: `ReflectorRound`,
   `flNormHighToLow`, `mpHouseholderAlpha`, `mpHouseholderUnnormVec`, `mpHouseholderVec`,
   `mpHouseholderBeta`, `ApplyRound`, `mpApplyReflector`, and `epsilonMp`, with exact-arithmetic
   recovery and non-vacuity/non-tautology witnesses.
4. **WY representation and cost/conversion identities**: explicit Bischof–Van Loan WY factors
   `wyW`, `wyY`, Schreiber–Van Loan compact WY factor `wyT`, and exact flop and conversion sums
   (`mpwyqrHighFlops`, `qrLeadingFlops`, `mpBqr3ConversionEntries`).

## Main declarations

In `namespace Papers.arxiv_2610_38537`:
- Precision constants: `fp16Precision`, `fp32Precision`, `fp16UnitRoundoff`, `fp32UnitRoundoff`,
  `fp32_lt_fp16_unitRoundoff`, `fp16UnitRoundoff_bounds`, `fp32UnitRoundoff_bounds`.
- Exact Householder: `signNonzero`, `tailNormSq`, `householderAlpha`, `householderUnnormVec`,
  `householderUnitVec`, `householderBeta`, `householderReflector`,
  `householderReflector_eq_householder`, `householderReflector_unitVec_mulVec`.
- Mixed-precision reflectors: `ReflectorRound`, `flNormHighToLow`, `mpHouseholderAlpha`,
  `mpHouseholderUnnormVec`, `mpHouseholderVec`, `mpHouseholderBeta`, `ApplyRound`,
  `mpApplyReflector`, `epsilonMp`.
- WY representation and costs: `wyY`, `wyW`, `wyT`, `prod_householderReflector_eq_wy`,
  `reverse_prod_householderReflector_eq_wy`, `wyW_eq_wyY_mul_wyT`, `mpwyqrHighFlops`,
  `qrLeadingFlops`, `mpwyqr_relative_highFlops_eq`, `mpwyqr_relative_qrLeadingFlops_le`,
  `mpBqr3ConversionEntries`.

## Source correspondence

- `{intro,background}.tex`: IEEE-754 fp16/fp32 constants and
  general WY representation (`I + W Y^T`, `I + Y W^T`, trailing update `C + Y (W^T C)`).
- `reduced_mixed_house.tex`: tail-norm decomposition, mixed
  Householder reflector construction, compact WY factor `W = Y T`, high-precision flop count
  `4 m n - 2 n^2`, relative work against `2 m n^2` and `qrLeadingFlops`, and conversion sum
  `m n - (1 / 2) n (n - b)`.
- `error.tex`: exact Householder notation, computed reflector
  quantities, reflector application, and all-orders constant `epsilonMp`.

## Formalization Notes

None.
-/

public section

open Matrix

namespace Papers.arxiv_2610_38537

/-! ### 1. IEEE-754 fp16 and fp32 precision constants -/

section PrecisionConstants

/-- IEEE-754 half-precision (binary16) significand precision `p = 11`. -/
def fp16Precision : ℕ := 11
/-- Unfolding lemma for `fp16Precision`. -/
theorem fp16Precision_def : fp16Precision = 11 := by rfl

/-- IEEE-754 single-precision (binary32) significand precision `p = 24`. -/
def fp32Precision : ℕ := 24
/-- Unfolding lemma for `fp32Precision`. -/
theorem fp32Precision_def : fp32Precision = 24 := by rfl

/-- Unit roundoff `u_fp16 = 2 ^ (-11)` of IEEE-754 binary16. -/
noncomputable def fp16UnitRoundoff : ℝ := FloatingPoint.unitRoundoff 11
/-- Unfolding lemma for `fp16UnitRoundoff`. -/
theorem fp16UnitRoundoff_def : fp16UnitRoundoff = FloatingPoint.unitRoundoff 11 := by rfl

/-- Unit roundoff `u_fp32 = 2 ^ (-24)` of IEEE-754 binary32. -/
noncomputable def fp32UnitRoundoff : ℝ := FloatingPoint.unitRoundoff 24
/-- Unfolding lemma for `fp32UnitRoundoff`. -/
theorem fp32UnitRoundoff_def : fp32UnitRoundoff = FloatingPoint.unitRoundoff 24 := by rfl

/-- Exact value `fp16UnitRoundoff = 2 ^ (-11)`. -/
theorem fp16UnitRoundoff_eq : fp16UnitRoundoff = (2 : ℝ) ^ (-11 : ℤ) := by
  rw [fp16UnitRoundoff_def, FloatingPoint.unitRoundoff_def]; norm_num

/-- Exact value `fp32UnitRoundoff = 2 ^ (-24)`. -/
theorem fp32UnitRoundoff_eq : fp32UnitRoundoff = (2 : ℝ) ^ (-24 : ℤ) := by
  rw [fp32UnitRoundoff_def, FloatingPoint.unitRoundoff_def]; norm_num

/-- Ordering `0 < fp32UnitRoundoff < fp16UnitRoundoff < 1`. -/
theorem fp32_lt_fp16_unitRoundoff :
    0 < fp32UnitRoundoff ∧ fp32UnitRoundoff < fp16UnitRoundoff ∧ fp16UnitRoundoff < 1 := by
  rw [fp32UnitRoundoff_eq, fp16UnitRoundoff_eq]; norm_num

/-- Positivity of `fp32UnitRoundoff`. -/
theorem fp32UnitRoundoff_pos : 0 < fp32UnitRoundoff := fp32_lt_fp16_unitRoundoff.1
/-- Nonnegativity of `fp32UnitRoundoff`. -/
theorem fp32UnitRoundoff_nonneg : 0 ≤ fp32UnitRoundoff := fp32UnitRoundoff_pos.le
/-- Positivity of `fp16UnitRoundoff`. -/
theorem fp16UnitRoundoff_pos : 0 < fp16UnitRoundoff :=
  lt_trans fp32_lt_fp16_unitRoundoff.1 fp32_lt_fp16_unitRoundoff.2.1
/-- Nonnegativity of `fp16UnitRoundoff`. -/
theorem fp16UnitRoundoff_nonneg : 0 ≤ fp16UnitRoundoff := fp16UnitRoundoff_pos.le
/-- Strict upper bound `fp16UnitRoundoff < 1`. -/
theorem fp16UnitRoundoff_lt_one : fp16UnitRoundoff < 1 := fp32_lt_fp16_unitRoundoff.2.2
/-- Strict upper bound `fp32UnitRoundoff < 1`. -/
theorem fp32UnitRoundoff_lt_one : fp32UnitRoundoff < 1 :=
  lt_trans fp32_lt_fp16_unitRoundoff.2.1 fp16UnitRoundoff_lt_one

/-- Tight decimal enclosure `4.88 * 10 ^ (-4) < fp16UnitRoundoff < 4.89 * 10 ^ (-4)`. -/
theorem fp16UnitRoundoff_bounds :
    (4.88 : ℝ) * 10 ^ (-4 : ℤ) < fp16UnitRoundoff ∧
      fp16UnitRoundoff < (4.89 : ℝ) * 10 ^ (-4 : ℤ) := by
  rw [fp16UnitRoundoff_eq]; norm_num

/-- Tight decimal enclosure `5.96 * 10 ^ (-8) < fp32UnitRoundoff < 5.97 * 10 ^ (-8)`. -/
theorem fp32UnitRoundoff_bounds :
    (5.96 : ℝ) * 10 ^ (-8 : ℤ) < fp32UnitRoundoff ∧
      fp32UnitRoundoff < (5.97 : ℝ) * 10 ^ (-8 : ℤ) := by
  rw [fp32UnitRoundoff_eq]; norm_num

end PrecisionConstants

/-! ### 2. Exact Householder reflectors and tail-norm decomposition -/

section ExactHouseholder

/-- Nonzero-convention sign function with `signNonzero 0 = 1`, `1` for `0 ≤ t`, `-1` for `t < 0`. -/
noncomputable def signNonzero (t : ℝ) : ℝ := if 0 ≤ t then 1 else -1
/-- Unfolding lemma for `signNonzero`. -/
theorem signNonzero_def (t : ℝ) : signNonzero t = if 0 ≤ t then 1 else -1 := by rfl

@[simp, grind =] theorem signNonzero_zero : signNonzero 0 = 1 := by simp [signNonzero_def]
/-- `signNonzero t = 1` whenever `0 ≤ t`. -/
theorem signNonzero_of_nonneg {t : ℝ} (ht : 0 ≤ t) : signNonzero t = 1 := by
  simp [signNonzero_def, ht]
/-- `signNonzero t = -1` whenever `t < 0`. -/
theorem signNonzero_of_neg {t : ℝ} (ht : t < 0) : signNonzero t = -1 := by
  simp [signNonzero_def, not_le.mpr ht]
@[simp, grind =] theorem signNonzero_sq (t : ℝ) : signNonzero t ^ 2 = 1 := by
  rw [signNonzero_def]; split_ifs <;> norm_num
@[simp, grind =] theorem abs_signNonzero (t : ℝ) : |signNonzero t| = 1 := by
  rw [signNonzero_def]; split_ifs <;> norm_num
@[simp, grind =] theorem mul_signNonzero (t : ℝ) : t * signNonzero t = |t| := by
  rw [signNonzero_def]; split_ifs with ht
  · rw [mul_one, abs_of_nonneg ht]
  · rw [mul_neg_one, abs_of_neg (not_le.mp ht)]
@[simp, grind =] theorem signNonzero_mul_abs (t : ℝ) : signNonzero t * |t| = t := by
  rw [signNonzero_def]; split_ifs with ht
  · rw [one_mul, abs_of_nonneg ht]
  · rw [neg_one_mul, abs_of_neg (not_le.mp ht), neg_neg]
/-- `signNonzero t` is always nonzero. -/
theorem signNonzero_ne_zero (t : ℝ) : signNonzero t ≠ 0 := by
  rw [signNonzero_def]; split_ifs <;> norm_num

/-- Bridge to `Matrix.householderPhase`: on `ℝ`, `signNonzero t = Matrix.householderPhase t`. -/
theorem signNonzero_eq_householderPhase (t : ℝ) : signNonzero t = Matrix.householderPhase t := by
  rw [signNonzero_def, Matrix.householderPhase_def]
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · simp [not_le.mpr ht, ht.ne, Real.norm_eq_abs, abs_of_neg ht]
  · simp
  · simp [ht.le, ht.ne', Real.norm_eq_abs, abs_of_pos ht]

/-- Squared tail Euclidean norm `∑ i : Fin m, (x i.succ) ^ 2` of `x : Fin (m + 1) → ℝ`. -/
def tailNormSq {m : ℕ} (x : Fin (m + 1) → ℝ) : ℝ := ∑ i : Fin m, x i.succ ^ 2
/-- Unfolding lemma for `tailNormSq`. -/
theorem tailNormSq_def {m : ℕ} (x : Fin (m + 1) → ℝ) :
    tailNormSq x = ∑ i : Fin m, x i.succ ^ 2 := by rfl
/-- Nonnegativity of `tailNormSq x`. -/
theorem tailNormSq_nonneg {m : ℕ} (x : Fin (m + 1) → ℝ) : 0 ≤ tailNormSq x := by
  rw [tailNormSq_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Squared Euclidean norm decomposition `‖WithLp.toLp 2 x‖ ^ 2 = x 0 ^ 2 + tailNormSq x`. -/
theorem norm_toLp_sq_eq_sq_add_tailNormSq {m : ℕ} (x : Fin (m + 1) → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = x 0 ^ 2 + tailNormSq x := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, tailNormSq_def]; simp [Real.norm_eq_abs]

/-- Tail-norm formula `‖WithLp.toLp 2 x‖ = √(x 0 ^ 2 + tailNormSq x)`. -/
theorem norm_toLp_eq_sqrt_sq_add_tailNormSq {m : ℕ} (x : Fin (m + 1) → ℝ) :
    ‖WithLp.toLp 2 x‖ = Real.sqrt (x 0 ^ 2 + tailNormSq x) := by
  rw [← norm_toLp_sq_eq_sq_add_tailNormSq x, Real.sqrt_sq (norm_nonneg _)]

/-- Cancellation-free Householder target scalar `α = -signNonzero (x 0) * ‖x‖₂`. -/
noncomputable def householderAlpha {m : ℕ} [NeZero m] (x : Fin m → ℝ) : ℝ :=
  -signNonzero (x 0) * ‖WithLp.toLp 2 x‖
/-- Unfolding lemma for `householderAlpha`. -/
theorem householderAlpha_def {m : ℕ} [NeZero m] (x : Fin m → ℝ) :
    householderAlpha x = -signNonzero (x 0) * ‖WithLp.toLp 2 x‖ := by rfl

/-- Bridge showing `householderAlpha x = Matrix.householderTarget 0 (WithLp.toLp 2 x)`. -/
theorem householderAlpha_eq_householderTarget {m : ℕ} [NeZero m] (x : Fin m → ℝ) :
    householderAlpha x = Matrix.householderTarget 0 (WithLp.toLp 2 x) := by
  rw [householderAlpha_def, Matrix.householderTarget_def, WithLp.ofLp_toLp,
    signNonzero_eq_householderPhase]; simp

/-- Unnormalized Householder vector `z = x - α e₁`. -/
noncomputable def householderUnnormVec {m : ℕ} [NeZero m] (x : Fin m → ℝ) : Fin m → ℝ :=
  x - householderAlpha x • Pi.single 0 1
/-- Unfolding lemma for `householderUnnormVec`. -/
theorem householderUnnormVec_def {m : ℕ} [NeZero m] (x : Fin m → ℝ) :
    householderUnnormVec x = x - householderAlpha x • Pi.single 0 1 := by rfl
@[simp, grind =] theorem householderUnnormVec_apply_zero {m : ℕ} [NeZero m] (x : Fin m → ℝ) :
    householderUnnormVec x 0 = x 0 - householderAlpha x := by simp [householderUnnormVec_def]
/-- Tail coordinates `i ≠ 0` of `householderUnnormVec x` agree with `x i`. -/
theorem householderUnnormVec_apply_ne {m : ℕ} [NeZero m] (x : Fin m → ℝ) {i : Fin m}
    (hi : i ≠ 0) : householderUnnormVec x i = x i := by simp [householderUnnormVec_def, hi]

/-- Bridge showing `householderUnnormVec x` equals
`(Matrix.householderElimVec 0 (WithLp.toLp 2 x)).ofLp`. -/
theorem householderUnnormVec_eq_householderElimVec {m : ℕ} [NeZero m] (x : Fin m → ℝ) :
    householderUnnormVec x = (Matrix.householderElimVec 0 (WithLp.toLp 2 x)).ofLp := by
  rw [householderUnnormVec_def, Matrix.householderElimVec_def,
    householderAlpha_eq_householderTarget]; rfl

/-- Normalized Householder vector `v = z / ‖z‖₂`. -/
noncomputable def householderUnitVec {m : ℕ} [NeZero m] (x : Fin m → ℝ) : Fin m → ℝ :=
  (‖WithLp.toLp 2 (householderUnnormVec x)‖)⁻¹ • householderUnnormVec x
/-- Unfolding lemma for `householderUnitVec`. -/
theorem householderUnitVec_def {m : ℕ} [NeZero m] (x : Fin m → ℝ) :
    householderUnitVec x =
      (‖WithLp.toLp 2 (householderUnnormVec x)‖)⁻¹ • householderUnnormVec x := by rfl

/-- Householder scaling factor `β = 2 / (v ⬝ᵥ v)`. -/
noncomputable def householderBeta {m : ℕ} (v : Fin m → ℝ) : ℝ := 2 / (v ⬝ᵥ v)
/-- Unfolding lemma for `householderBeta`. -/
theorem householderBeta_def {m : ℕ} (v : Fin m → ℝ) : householderBeta v = 2 / (v ⬝ᵥ v) := by rfl

/-- Householder reflector matrix `H(β, v) = I - β v vᵀ`. -/
def householderReflector {m : ℕ} (β : ℝ) (v : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  1 - β • Matrix.vecMulVec v v
/-- Unfolding lemma for `householderReflector`. -/
theorem householderReflector_def {m : ℕ} (β : ℝ) (v : Fin m → ℝ) :
    householderReflector β v = 1 - β • Matrix.vecMulVec v v := by rfl

@[simp, grind =] theorem householderReflector_apply {m : ℕ} (β : ℝ) (v : Fin m → ℝ)
    (i j : Fin m) :
    householderReflector β v i j = (1 : Matrix (Fin m) (Fin m) ℝ) i j - β * (v i * v j) := by
  simp [householderReflector_def, vecMulVec_apply]

@[simp, grind =] theorem householderReflector_transpose {m : ℕ} (β : ℝ) (v : Fin m → ℝ) :
    (householderReflector β v)ᵀ = householderReflector β v := by
  ext i j; simp [Matrix.one_apply, eq_comm, mul_comm]

/-- Every `householderReflector β v` is symmetric. -/
theorem householderReflector_isSymm {m : ℕ} (β : ℝ) (v : Fin m → ℝ) :
    (householderReflector β v).IsSymm := householderReflector_transpose β v

/-- Vector action `H(β, v) *ᵥ b = b - (β * (v ⬝ᵥ b)) • v`. -/
theorem householderReflector_mulVec {m : ℕ} (β : ℝ) (v b : Fin m → ℝ) :
    householderReflector β v *ᵥ b = b - (β * (v ⬝ᵥ b)) • v := by
  ext i
  simp only [householderReflector_def, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  ring

/-- Orthogonality criterion for `householderReflector β v` under `β * β * (v ⬝ᵥ v) = 2 * β`. -/
theorem householderReflector_mem_unitaryGroup_of_dot {m : ℕ} {β : ℝ} {v : Fin m → ℝ}
    (hβ : β * β * (v ⬝ᵥ v) = 2 * β) :
    householderReflector β v ∈ Matrix.unitaryGroup (Fin m) ℝ := by
  rw [householderReflector_def]; exact Matrix.one_sub_smul_vecMulVec_mem_unitary (by simp) hβ

/-- Involution identity `H(β, v) * H(β, v) = 1` under `β * β * (v ⬝ᵥ v) = 2 * β`. -/
theorem householderReflector_mul_self_of_dot {m : ℕ} {β : ℝ} {v : Fin m → ℝ}
    (hβ : β * β * (v ⬝ᵥ v) = 2 * β) :
    householderReflector β v * householderReflector β v = 1 := by
  have hmem := mem_unitaryGroup_iff'.mp (householderReflector_mem_unitaryGroup_of_dot hβ)
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
    householderReflector_transpose] using hmem

/-- Exact cancellation-free magnitude `|z 0| = |x 0| + ‖WithLp.toLp 2 x‖`. -/
theorem abs_householderUnnormVec_zero {m : ℕ} [NeZero m] (x : Fin m → ℝ) :
    |householderUnnormVec x 0| = |x 0| + ‖WithLp.toLp 2 x‖ := by
  have h0 : householderUnnormVec x 0 = signNonzero (x 0) * (|x 0| + ‖WithLp.toLp 2 x‖) := by
    rw [householderUnnormVec_apply_zero, householderAlpha_def]
    calc x 0 - -signNonzero (x 0) * ‖WithLp.toLp 2 x‖
        = signNonzero (x 0) * |x 0| + signNonzero (x 0) * ‖WithLp.toLp 2 x‖ := by
          rw [signNonzero_mul_abs]; ring
      _ = signNonzero (x 0) * (|x 0| + ‖WithLp.toLp 2 x‖) := by ring
  rw [h0, abs_mul, abs_signNonzero, one_mul,
    abs_of_nonneg (add_nonneg (abs_nonneg _) (norm_nonneg _))]

/-- When `x ≠ 0`, the leading entry of `householderUnnormVec x` has strictly positive magnitude. -/
theorem pos_abs_householderUnnormVec_zero {m : ℕ} [NeZero m] {x : Fin m → ℝ} (hx : x ≠ 0) :
    0 < |householderUnnormVec x 0| := by
  rw [abs_householderUnnormVec_zero]
  exact add_pos_of_nonneg_of_pos (abs_nonneg _)
    (norm_pos_iff.mpr fun h ↦ hx (congrArg WithLp.ofLp h))

/-- When `x ≠ 0`, `householderUnnormVec x` is nonzero. -/
theorem householderUnnormVec_ne_zero {m : ℕ} [NeZero m] {x : Fin m → ℝ} (hx : x ≠ 0) :
    householderUnnormVec x ≠ 0 := by
  intro hz; have hpos := pos_abs_householderUnnormVec_zero hx; rw [hz] at hpos; simp at hpos

/-- When `x ≠ 0`, `householderUnitVec x` has unit Euclidean norm. -/
theorem norm_householderUnitVec {m : ℕ} [NeZero m] {x : Fin m → ℝ} (hx : x ≠ 0) :
    ‖WithLp.toLp 2 (householderUnitVec x)‖ = 1 := by
  have hz : WithLp.toLp 2 (householderUnnormVec x) ≠ 0 :=
    fun h ↦ householderUnnormVec_ne_zero hx (congrArg WithLp.ofLp h)
  have hnorm_pos : 0 < ‖WithLp.toLp 2 (householderUnnormVec x)‖ := norm_pos_iff.mpr hz
  change ‖(‖WithLp.toLp 2 (householderUnnormVec x)‖)⁻¹ • WithLp.toLp 2 (householderUnnormVec x)‖ = 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
    inv_mul_cancel₀ hnorm_pos.ne']

/-- When `x ≠ 0`, `householderUnitVec x` is nonzero. -/
theorem householderUnitVec_ne_zero {m : ℕ} [NeZero m] {x : Fin m → ℝ} (hx : x ≠ 0) :
    householderUnitVec x ≠ 0 := by
  intro hv; have h1 := norm_householderUnitVec hx; rw [hv] at h1; simp at h1

private lemma dotProduct_self_eq_norm_toLp_sq {m : ℕ} (v : Fin m → ℝ) :
    v ⬝ᵥ v = ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq, Real.norm_eq_abs]

/-- When `x ≠ 0`, `householderBeta (householderUnitVec x) = 2`. -/
theorem householderBeta_householderUnitVec {m : ℕ} [NeZero m] {x : Fin m → ℝ} (hx : x ≠ 0) :
    householderBeta (householderUnitVec x) = 2 := by
  rw [householderBeta_def, dotProduct_self_eq_norm_toLp_sq, norm_householderUnitVec hx]; norm_num

/-- Bridge to `Matrix.householder`: when `x ≠ 0`, `householderReflector 2 (householderUnitVec x)`
equals `Matrix.householder (WithLp.toLp 2 (householderUnitVec x))`. -/
theorem householderReflector_eq_householder {m : ℕ} [NeZero m] {x : Fin m → ℝ} (hx : x ≠ 0) :
    householderReflector 2 (householderUnitVec x) =
      Matrix.householder (WithLp.toLp 2 (householderUnitVec x)) := by
  have hv : WithLp.toLp 2 (householderUnitVec x) ≠ 0 :=
    fun h ↦ householderUnitVec_ne_zero hx (congrArg WithLp.ofLp h)
  rw [Matrix.householder_of_ne_zero hv, householderReflector_def, norm_householderUnitVec hx]; simp

private theorem householder_unitVec_eq_elim {m : ℕ} [NeZero m] {x : Fin m → ℝ} (hx : x ≠ 0) :
    Matrix.householder (WithLp.toLp 2 (householderUnitVec x)) =
      Matrix.householder (Matrix.householderElimVec 0 (WithLp.toLp 2 x)) := by
  have hz : WithLp.toLp 2 (householderUnnormVec x) ≠ 0 :=
    fun h ↦ householderUnnormVec_ne_zero hx (congrArg WithLp.ofLp h)
  have hsmul : WithLp.toLp 2 (householderUnitVec x) =
      (‖WithLp.toLp 2 (householderUnnormVec x)‖)⁻¹ • WithLp.toLp 2 (householderUnnormVec x) := by
    rw [householderUnitVec_def]; rfl
  rw [hsmul, Matrix.householder_smul (inv_ne_zero (norm_ne_zero_iff.mpr hz)),
    householderUnnormVec_eq_householderElimVec]

/-- Symmetry of `householderReflector 2 (householderUnitVec x)`. -/
theorem householderReflector_unitVec_isSymm {m : ℕ} [NeZero m] (x : Fin m → ℝ) :
    (householderReflector 2 (householderUnitVec x)).IsSymm :=
  householderReflector_isSymm 2 (householderUnitVec x)

/-- When `x ≠ 0`, `householderReflector 2 (householderUnitVec x)` is involutive. -/
theorem householderReflector_unitVec_mul_self {m : ℕ} [NeZero m] {x : Fin m → ℝ} (hx : x ≠ 0) :
    householderReflector 2 (householderUnitVec x) *
      householderReflector 2 (householderUnitVec x) = 1 := by
  rw [householderReflector_eq_householder hx, Matrix.householder_mul_self]

/-- When `x ≠ 0`, `householderReflector 2 (householderUnitVec x)` belongs to `unitaryGroup`. -/
theorem householderReflector_unitVec_mem_unitaryGroup {m : ℕ} [NeZero m] {x : Fin m → ℝ}
    (hx : x ≠ 0) :
    householderReflector 2 (householderUnitVec x) ∈ Matrix.unitaryGroup (Fin m) ℝ := by
  rw [householderReflector_eq_householder hx]; exact Matrix.householder_mem_unitaryGroup _

/-- Exact coordinate elimination: when `x ≠ 0`,
`householderReflector 2 (householderUnitVec x) *ᵥ x = householderAlpha x • Pi.single 0 1`. -/
theorem householderReflector_unitVec_mulVec {m : ℕ} [NeZero m] {x : Fin m → ℝ} (hx : x ≠ 0) :
    householderReflector 2 (householderUnitVec x) *ᵥ x = householderAlpha x • Pi.single 0 1 := by
  rw [householderReflector_eq_householder hx, householder_unitVec_eq_elim hx]
  have helim := congrArg WithLp.ofLp
    (Matrix.householder_householderElimVec_toEuclideanLin (0 : Fin m) (WithLp.toLp 2 x))
  simpa [Matrix.toLpLin_apply, householderAlpha_eq_householderTarget] using helim

end ExactHouseholder

/-! ### 3. Mixed-precision rounding schedules and computed reflectors -/

section MixedReflector

/-- Rounding-perturbation schedule for mixed-precision Householder reflector construction:
high-precision perturbations `(dotXMul, dotXAdd, sqrtX)` and `(dotZMul, dotZAdd, sqrtZ)` for the
two norm evaluations, and low-precision perturbations `(convX, subZ0, convZ, divV, dotVMul,
dotVAdd, divBeta)` for conversions, leading subtraction, normalization, and `β`. -/
@[ext]
structure ReflectorRound (m : ℕ) where
  /-- High-precision multiplication rounding errors in the self-inner product of `x`. -/
  dotXMul : Fin m → ℝ
  /-- High-precision addition rounding errors in the self-inner product of `x`. -/
  dotXAdd : Fin m → ℝ
  /-- High-precision square-root rounding error when evaluating `‖x‖₂`. -/
  sqrtX : ℝ
  /-- Low-precision conversion rounding error for the evaluated norm of `x`. -/
  convX : ℝ
  /-- Low-precision subtraction rounding error for the leading coordinate `x 0 - α_hat`. -/
  subZ0 : ℝ
  /-- High-precision multiplication rounding errors in the self-inner product of `z_hat`. -/
  dotZMul : Fin m → ℝ
  /-- High-precision addition rounding errors in the self-inner product of `z_hat`. -/
  dotZAdd : Fin m → ℝ
  /-- High-precision square-root rounding error when evaluating `‖z_hat‖₂`. -/
  sqrtZ : ℝ
  /-- Low-precision conversion rounding error for the evaluated norm of `z_hat`. -/
  convZ : ℝ
  /-- Low-precision division rounding errors when normalizing `z_hat` to `v_hat`. -/
  divV : Fin m → ℝ
  /-- Low-precision multiplication rounding errors in the self-inner product of `v_hat`. -/
  dotVMul : Fin m → ℝ
  /-- Low-precision addition rounding errors in the self-inner product of `v_hat`. -/
  dotVAdd : Fin m → ℝ
  /-- Low-precision division rounding error when evaluating `2 / (v_hat^T v_hat)`. -/
  divBeta : ℝ

namespace ReflectorRound

/-- Uniform mixed-precision perturbation schedule assigning `δ_h` to high-precision operations
and `δ_l` to low-precision operations and conversions. -/
def uniform (m : ℕ) (δ_h δ_l : ℝ) : ReflectorRound m where
  dotXMul := fun _ ↦ δ_h
  dotXAdd := fun _ ↦ δ_h
  sqrtX := δ_h
  convX := δ_l
  subZ0 := δ_l
  dotZMul := fun _ ↦ δ_h
  dotZAdd := fun _ ↦ δ_h
  sqrtZ := δ_h
  convZ := δ_l
  divV := fun _ ↦ δ_l
  dotVMul := fun _ ↦ δ_l
  dotVAdd := fun _ ↦ δ_l
  divBeta := δ_l

/-- Exact-arithmetic (`0`-perturbation) reflector rounding schedule. -/
def zero (m : ℕ) : ReflectorRound m := uniform m 0 0

/-- `ReflectorRound.zero m` agrees with `ReflectorRound.uniform m 0 0`. -/
theorem zero_eq_uniform (m : ℕ) : zero m = uniform m 0 0 := by rfl

@[simp] theorem uniform_dotXMul (m : ℕ) (a b : ℝ) : (uniform m a b).dotXMul = fun _ ↦ a := by rfl
@[simp] theorem uniform_dotXAdd (m : ℕ) (a b : ℝ) : (uniform m a b).dotXAdd = fun _ ↦ a := by rfl
@[simp] theorem uniform_sqrtX (m : ℕ) (a b : ℝ) : (uniform m a b).sqrtX = a := by rfl
@[simp] theorem uniform_convX (m : ℕ) (a b : ℝ) : (uniform m a b).convX = b := by rfl
@[simp] theorem uniform_subZ0 (m : ℕ) (a b : ℝ) : (uniform m a b).subZ0 = b := by rfl
@[simp] theorem uniform_dotZMul (m : ℕ) (a b : ℝ) : (uniform m a b).dotZMul = fun _ ↦ a := by rfl
@[simp] theorem uniform_dotZAdd (m : ℕ) (a b : ℝ) : (uniform m a b).dotZAdd = fun _ ↦ a := by rfl
@[simp] theorem uniform_sqrtZ (m : ℕ) (a b : ℝ) : (uniform m a b).sqrtZ = a := by rfl
@[simp] theorem uniform_convZ (m : ℕ) (a b : ℝ) : (uniform m a b).convZ = b := by rfl
@[simp] theorem uniform_divV (m : ℕ) (a b : ℝ) : (uniform m a b).divV = fun _ ↦ b := by rfl
@[simp] theorem uniform_dotVMul (m : ℕ) (a b : ℝ) : (uniform m a b).dotVMul = fun _ ↦ b := by rfl
@[simp] theorem uniform_dotVAdd (m : ℕ) (a b : ℝ) : (uniform m a b).dotVAdd = fun _ ↦ b := by rfl
@[simp] theorem uniform_divBeta (m : ℕ) (a b : ℝ) : (uniform m a b).divBeta = b := by rfl

@[simp] theorem zero_dotXMul (m : ℕ) : (zero m).dotXMul = 0 := by rfl
@[simp] theorem zero_dotXAdd (m : ℕ) : (zero m).dotXAdd = 0 := by rfl
@[simp] theorem zero_sqrtX (m : ℕ) : (zero m).sqrtX = 0 := by rfl
@[simp] theorem zero_convX (m : ℕ) : (zero m).convX = 0 := by rfl
@[simp] theorem zero_subZ0 (m : ℕ) : (zero m).subZ0 = 0 := by rfl
@[simp] theorem zero_dotZMul (m : ℕ) : (zero m).dotZMul = 0 := by rfl
@[simp] theorem zero_dotZAdd (m : ℕ) : (zero m).dotZAdd = 0 := by rfl
@[simp] theorem zero_sqrtZ (m : ℕ) : (zero m).sqrtZ = 0 := by rfl
@[simp] theorem zero_convZ (m : ℕ) : (zero m).convZ = 0 := by rfl
@[simp] theorem zero_divV (m : ℕ) : (zero m).divV = 0 := by rfl
@[simp] theorem zero_dotVMul (m : ℕ) : (zero m).dotVMul = 0 := by rfl
@[simp] theorem zero_dotVAdd (m : ℕ) : (zero m).dotVAdd = 0 := by rfl
@[simp] theorem zero_divBeta (m : ℕ) : (zero m).divBeta = 0 := by rfl

/-- Unit-roundoff bound predicate on `ReflectorRound m`. -/
def BoundedBy {m : ℕ} (ρ : ReflectorRound m) (u_h u_l : ℝ) : Prop :=
  (∀ i, |ρ.dotXMul i| ≤ u_h) ∧ (∀ i, |ρ.dotXAdd i| ≤ u_h) ∧
  |ρ.sqrtX| ≤ u_h ∧ |ρ.convX| ≤ u_l ∧ |ρ.subZ0| ≤ u_l ∧
  (∀ i, |ρ.dotZMul i| ≤ u_h) ∧ (∀ i, |ρ.dotZAdd i| ≤ u_h) ∧
  |ρ.sqrtZ| ≤ u_h ∧ |ρ.convZ| ≤ u_l ∧ (∀ i, |ρ.divV i| ≤ u_l) ∧
  (∀ i, |ρ.dotVMul i| ≤ u_l) ∧ (∀ i, |ρ.dotVAdd i| ≤ u_l) ∧ |ρ.divBeta| ≤ u_l

/-- Unfolding lemma for `ReflectorRound.BoundedBy`. -/
theorem boundedBy_def {m : ℕ} (ρ : ReflectorRound m) (u_h u_l : ℝ) :
    ρ.BoundedBy u_h u_l =
      ((∀ i, |ρ.dotXMul i| ≤ u_h) ∧ (∀ i, |ρ.dotXAdd i| ≤ u_h) ∧
      |ρ.sqrtX| ≤ u_h ∧ |ρ.convX| ≤ u_l ∧ |ρ.subZ0| ≤ u_l ∧
      (∀ i, |ρ.dotZMul i| ≤ u_h) ∧ (∀ i, |ρ.dotZAdd i| ≤ u_h) ∧
      |ρ.sqrtZ| ≤ u_h ∧ |ρ.convZ| ≤ u_l ∧ (∀ i, |ρ.divV i| ≤ u_l) ∧
      (∀ i, |ρ.dotVMul i| ≤ u_l) ∧ (∀ i, |ρ.dotVAdd i| ≤ u_l) ∧ |ρ.divBeta| ≤ u_l) := by rfl

/-- Equational characterization of `ReflectorRound.BoundedBy`. -/
@[grind =] theorem boundedBy_iff {m : ℕ} (ρ : ReflectorRound m) (u_h u_l : ℝ) :
    ρ.BoundedBy u_h u_l ↔
      (∀ i, |ρ.dotXMul i| ≤ u_h) ∧ (∀ i, |ρ.dotXAdd i| ≤ u_h) ∧
      |ρ.sqrtX| ≤ u_h ∧ |ρ.convX| ≤ u_l ∧ |ρ.subZ0| ≤ u_l ∧
      (∀ i, |ρ.dotZMul i| ≤ u_h) ∧ (∀ i, |ρ.dotZAdd i| ≤ u_h) ∧
      |ρ.sqrtZ| ≤ u_h ∧ |ρ.convZ| ≤ u_l ∧ (∀ i, |ρ.divV i| ≤ u_l) ∧
      (∀ i, |ρ.dotVMul i| ≤ u_l) ∧ (∀ i, |ρ.dotVAdd i| ≤ u_l) ∧ |ρ.divBeta| ≤ u_l := by rfl

section BoundedByProps
variable {m : ℕ} {ρ : ReflectorRound m} {u_h u_l : ℝ}
/-- Component bound on `dotXMul` extracted from `ReflectorRound.BoundedBy`. -/
theorem BoundedBy.dotXMul_le (h : ρ.BoundedBy u_h u_l) (i : Fin m) : |ρ.dotXMul i| ≤ u_h := h.1 i
/-- Component bound on `dotXAdd` extracted from `ReflectorRound.BoundedBy`. -/
theorem BoundedBy.dotXAdd_le (h : ρ.BoundedBy u_h u_l) (i : Fin m) : |ρ.dotXAdd i| ≤ u_h := h.2.1 i
/-- Component bound on `sqrtX` extracted from `ReflectorRound.BoundedBy`. -/
theorem BoundedBy.sqrtX_le (h : ρ.BoundedBy u_h u_l) : |ρ.sqrtX| ≤ u_h := h.2.2.1
/-- Component bound on `convX` extracted from `ReflectorRound.BoundedBy`. -/
theorem BoundedBy.convX_le (h : ρ.BoundedBy u_h u_l) : |ρ.convX| ≤ u_l := h.2.2.2.1
/-- Component bound on `subZ0` extracted from `ReflectorRound.BoundedBy`. -/
theorem BoundedBy.subZ0_le (h : ρ.BoundedBy u_h u_l) : |ρ.subZ0| ≤ u_l := h.2.2.2.2.1
/-- Component bound on `dotZMul` extracted from `ReflectorRound.BoundedBy`. -/
theorem BoundedBy.dotZMul_le (h : ρ.BoundedBy u_h u_l) (i : Fin m) : |ρ.dotZMul i| ≤ u_h :=
  h.2.2.2.2.2.1 i
/-- Component bound on `dotZAdd` extracted from `ReflectorRound.BoundedBy`. -/
theorem BoundedBy.dotZAdd_le (h : ρ.BoundedBy u_h u_l) (i : Fin m) : |ρ.dotZAdd i| ≤ u_h :=
  h.2.2.2.2.2.2.1 i
/-- Component bound on `sqrtZ` extracted from `ReflectorRound.BoundedBy`. -/
theorem BoundedBy.sqrtZ_le (h : ρ.BoundedBy u_h u_l) : |ρ.sqrtZ| ≤ u_h := h.2.2.2.2.2.2.2.1
/-- Component bound on `convZ` extracted from `ReflectorRound.BoundedBy`. -/
theorem BoundedBy.convZ_le (h : ρ.BoundedBy u_h u_l) : |ρ.convZ| ≤ u_l := h.2.2.2.2.2.2.2.2.1
/-- Component bound on `divV` extracted from `ReflectorRound.BoundedBy`. -/
theorem BoundedBy.divV_le (h : ρ.BoundedBy u_h u_l) (i : Fin m) : |ρ.divV i| ≤ u_l :=
  h.2.2.2.2.2.2.2.2.2.1 i
/-- Component bound on `dotVMul` extracted from `ReflectorRound.BoundedBy`. -/
theorem BoundedBy.dotVMul_le (h : ρ.BoundedBy u_h u_l) (i : Fin m) : |ρ.dotVMul i| ≤ u_l :=
  h.2.2.2.2.2.2.2.2.2.2.1 i
/-- Component bound on `dotVAdd` extracted from `ReflectorRound.BoundedBy`. -/
theorem BoundedBy.dotVAdd_le (h : ρ.BoundedBy u_h u_l) (i : Fin m) : |ρ.dotVAdd i| ≤ u_l :=
  h.2.2.2.2.2.2.2.2.2.2.2.1 i
/-- Component bound on `divBeta` extracted from `ReflectorRound.BoundedBy`. -/
theorem BoundedBy.divBeta_le (h : ρ.BoundedBy u_h u_l) : |ρ.divBeta| ≤ u_l :=
  h.2.2.2.2.2.2.2.2.2.2.2.2
end BoundedByProps

/-- Monotonicity of `ReflectorRound.BoundedBy` in the roundoff bounds `(u_h, u_l)`. -/
theorem BoundedBy.mono {m : ℕ} {ρ : ReflectorRound m} {u_h u_h' u_l u_l' : ℝ}
    (h : ρ.BoundedBy u_h u_l) (huh : u_h ≤ u_h') (hul : u_l ≤ u_l') : ρ.BoundedBy u_h' u_l' :=
  ⟨fun i ↦ (h.dotXMul_le i).trans huh, fun i ↦ (h.dotXAdd_le i).trans huh,
    h.sqrtX_le.trans huh, h.convX_le.trans hul, h.subZ0_le.trans hul,
    fun i ↦ (h.dotZMul_le i).trans huh, fun i ↦ (h.dotZAdd_le i).trans huh,
    h.sqrtZ_le.trans huh, h.convZ_le.trans hul, fun i ↦ (h.divV_le i).trans hul,
    fun i ↦ (h.dotVMul_le i).trans hul, fun i ↦ (h.dotVAdd_le i).trans hul,
    h.divBeta_le.trans hul⟩

/-- Uniform schedules satisfy `ReflectorRound.BoundedBy` when `|δ_h| ≤ u_h` and `|δ_l| ≤ u_l`. -/
theorem boundedBy_uniform {m : ℕ} {δ_h δ_l u_h u_l : ℝ}
    (hh : |δ_h| ≤ u_h) (hl : |δ_l| ≤ u_l) : (uniform m δ_h δ_l).BoundedBy u_h u_l := by
  rw [boundedBy_iff]
  exact ⟨fun _ ↦ hh, fun _ ↦ hh, hh, hl, hl, fun _ ↦ hh, fun _ ↦ hh, hh, hl, fun _ ↦ hl,
    fun _ ↦ hl, fun _ ↦ hl, hl⟩

/-- Exact-arithmetic schedule `ReflectorRound.zero m` satisfies `BoundedBy` for `0 ≤ u_h, u_l`. -/
theorem boundedBy_zero {m : ℕ} {u_h u_l : ℝ} (huh : 0 ≤ u_h) (hul : 0 ≤ u_l) :
    (zero m).BoundedBy u_h u_l := by
  rw [zero_eq_uniform]; exact boundedBy_uniform (by simpa using huh) (by simpa using hul)

end ReflectorRound

/-- Non-vacuity witness: there exists a nontrivial mixed-precision rounding schedule bounded by
`(fp32UnitRoundoff, fp16UnitRoundoff)`. -/
theorem exists_reflectorRound_boundedBy (m : ℕ) :
    ∃ ρ : ReflectorRound m,
      ρ.BoundedBy fp32UnitRoundoff fp16UnitRoundoff ∧ ρ ≠ ReflectorRound.zero m := by
  have hord := fp32_lt_fp16_unitRoundoff
  refine ⟨ReflectorRound.uniform m fp32UnitRoundoff fp16UnitRoundoff,
    ReflectorRound.boundedBy_uniform
      (by rw [abs_of_pos hord.1]) (by rw [abs_of_pos (lt_trans hord.1 hord.2.1)]), fun hzero ↦ ?_⟩
  have hsqrt : fp32UnitRoundoff = 0 := congrArg ReflectorRound.sqrtX hzero
  linarith [hord.1]

/-- Non-tautology witness: there exists a `ReflectorRound m` failing
`BoundedBy fp32UnitRoundoff fp16UnitRoundoff`. -/
theorem exists_not_reflectorRound_boundedBy (m : ℕ) :
    ∃ ρ : ReflectorRound m, ¬ ρ.BoundedBy fp32UnitRoundoff fp16UnitRoundoff := by
  refine ⟨ReflectorRound.uniform m 1 1, fun h ↦ ?_⟩
  have hsqrt := h.sqrtX_le; simp only [ReflectorRound.uniform_sqrtX, abs_one] at hsqrt
  linarith [fp32_lt_fp16_unitRoundoff.1, fp32_lt_fp16_unitRoundoff.2.1,
    fp32_lt_fp16_unitRoundoff.2.2]

/-- Mixed-precision Euclidean norm evaluation: high-precision self-dot product and square root,
followed by conversion to low precision. -/
noncomputable def flNormHighToLow {m : ℕ} (x δMul δAdd : Fin m → ℝ) (δSqrt δConv : ℝ) : ℝ :=
  FloatingPoint.flSqrt (FloatingPoint.flDot x x δMul δAdd) δSqrt * (1 + δConv)
/-- Unfolding lemma for `flNormHighToLow`. -/
theorem flNormHighToLow_def {m : ℕ} (x δMul δAdd : Fin m → ℝ) (δSqrt δConv : ℝ) :
    flNormHighToLow x δMul δAdd δSqrt δConv =
      FloatingPoint.flSqrt (FloatingPoint.flDot x x δMul δAdd) δSqrt * (1 + δConv) := by rfl

@[simp] theorem flNormHighToLow_zero_round {m : ℕ} (x : Fin m → ℝ) :
    flNormHighToLow x 0 0 0 0 = ‖WithLp.toLp 2 x‖ := by
  rw [flNormHighToLow_def, FloatingPoint.flSqrt_def, FloatingPoint.flDot_zero_pert,
    EuclideanSpace.norm_eq]
  simp [sq, Real.norm_eq_abs]

/-- Computed Householder target scalar `α_hat = -signNonzero (x 0) * flNormHighToLow x`. -/
noncomputable def mpHouseholderAlpha {m : ℕ} [NeZero m] (x : Fin m → ℝ)
    (ρ : ReflectorRound m) : ℝ :=
  -signNonzero (x 0) * flNormHighToLow x ρ.dotXMul ρ.dotXAdd ρ.sqrtX ρ.convX
/-- Unfolding lemma for `mpHouseholderAlpha`. -/
theorem mpHouseholderAlpha_def {m : ℕ} [NeZero m] (x : Fin m → ℝ) (ρ : ReflectorRound m) :
    mpHouseholderAlpha x ρ =
      -signNonzero (x 0) * flNormHighToLow x ρ.dotXMul ρ.dotXAdd ρ.sqrtX ρ.convX := by rfl

@[simp] theorem mpHouseholderAlpha_zero {m : ℕ} [NeZero m] (x : Fin m → ℝ) :
    mpHouseholderAlpha x (ReflectorRound.zero m) = householderAlpha x := by
  rw [mpHouseholderAlpha_def, householderAlpha_def]; simp

/-- Computed unnormalized Householder vector `z_hat`: leading entry `flSub (x 0) α_hat` and exact
tail entries `x i` for `i ≠ 0`. -/
noncomputable def mpHouseholderUnnormVec {m : ℕ} [NeZero m] (x : Fin m → ℝ)
    (ρ : ReflectorRound m) : Fin m → ℝ :=
  Function.update x 0 (FloatingPoint.flSub (x 0) (mpHouseholderAlpha x ρ) ρ.subZ0)
/-- Unfolding lemma for `mpHouseholderUnnormVec`. -/
theorem mpHouseholderUnnormVec_def {m : ℕ} [NeZero m] (x : Fin m → ℝ) (ρ : ReflectorRound m) :
    mpHouseholderUnnormVec x ρ =
      Function.update x 0 (FloatingPoint.flSub (x 0) (mpHouseholderAlpha x ρ) ρ.subZ0) := by rfl

@[simp, grind =] theorem mpHouseholderUnnormVec_apply_zero {m : ℕ} [NeZero m] (x : Fin m → ℝ)
    (ρ : ReflectorRound m) :
    mpHouseholderUnnormVec x ρ 0 =
      FloatingPoint.flSub (x 0) (mpHouseholderAlpha x ρ) ρ.subZ0 := by
  simp [mpHouseholderUnnormVec_def]

/-- Tail coordinates `i ≠ 0` of `mpHouseholderUnnormVec x ρ` agree with `x i`. -/
theorem mpHouseholderUnnormVec_apply_ne {m : ℕ} [NeZero m] (x : Fin m → ℝ)
    (ρ : ReflectorRound m) {i : Fin m} (hi : i ≠ 0) :
    mpHouseholderUnnormVec x ρ i = x i := by simp [mpHouseholderUnnormVec_def, hi]

@[simp] theorem mpHouseholderUnnormVec_zero {m : ℕ} [NeZero m] (x : Fin m → ℝ) :
    mpHouseholderUnnormVec x (ReflectorRound.zero m) = householderUnnormVec x := by
  ext i; by_cases hi : i = 0
  · subst hi; simp [FloatingPoint.flSub_def]
  · simp [mpHouseholderUnnormVec_apply_ne _ _ hi, householderUnnormVec_apply_ne _ hi]

/-- Computed normalized Householder vector `v_hat_i = (z_hat_i / r_hat(z_hat)) * (1 + δ_v_i)`. -/
noncomputable def mpHouseholderVec {m : ℕ} [NeZero m] (x : Fin m → ℝ)
    (ρ : ReflectorRound m) : Fin m → ℝ :=
  fun i ↦ (mpHouseholderUnnormVec x ρ i /
    flNormHighToLow (mpHouseholderUnnormVec x ρ) ρ.dotZMul ρ.dotZAdd ρ.sqrtZ ρ.convZ) *
    (1 + ρ.divV i)
/-- Unfolding lemma for `mpHouseholderVec`. -/
theorem mpHouseholderVec_def {m : ℕ} [NeZero m] (x : Fin m → ℝ) (ρ : ReflectorRound m) :
    mpHouseholderVec x ρ =
      fun i ↦ (mpHouseholderUnnormVec x ρ i /
        flNormHighToLow (mpHouseholderUnnormVec x ρ) ρ.dotZMul ρ.dotZAdd ρ.sqrtZ ρ.convZ) *
        (1 + ρ.divV i) := by rfl

@[simp, grind =] theorem mpHouseholderVec_apply {m : ℕ} [NeZero m] (x : Fin m → ℝ)
    (ρ : ReflectorRound m) (i : Fin m) :
    mpHouseholderVec x ρ i =
      (mpHouseholderUnnormVec x ρ i /
        flNormHighToLow (mpHouseholderUnnormVec x ρ) ρ.dotZMul ρ.dotZAdd ρ.sqrtZ ρ.convZ) *
        (1 + ρ.divV i) := by rfl

@[simp] theorem mpHouseholderVec_zero {m : ℕ} [NeZero m] (x : Fin m → ℝ) :
    mpHouseholderVec x (ReflectorRound.zero m) = householderUnitVec x := by
  ext i
  rw [mpHouseholderVec_apply, ReflectorRound.zero_dotZMul, ReflectorRound.zero_dotZAdd,
    ReflectorRound.zero_sqrtZ, ReflectorRound.zero_convZ, ReflectorRound.zero_divV,
    mpHouseholderUnnormVec_zero, flNormHighToLow_zero_round,
    householderUnitVec_def, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, add_zero, mul_one,
    div_eq_mul_inv, mul_comm]

/-- Computed Householder scaling factor `β_hat = (2 / flDot v_hat v_hat) * (1 + δ_β)`. -/
noncomputable def mpHouseholderBeta {m : ℕ} [NeZero m] (x : Fin m → ℝ)
    (ρ : ReflectorRound m) : ℝ :=
  (2 / FloatingPoint.flDot (mpHouseholderVec x ρ) (mpHouseholderVec x ρ) ρ.dotVMul ρ.dotVAdd) *
    (1 + ρ.divBeta)
/-- Unfolding lemma for `mpHouseholderBeta`. -/
theorem mpHouseholderBeta_def {m : ℕ} [NeZero m] (x : Fin m → ℝ) (ρ : ReflectorRound m) :
    mpHouseholderBeta x ρ =
      (2 / FloatingPoint.flDot (mpHouseholderVec x ρ) (mpHouseholderVec x ρ) ρ.dotVMul ρ.dotVAdd) *
        (1 + ρ.divBeta) := by rfl

/-- Exact-arithmetic recovery for `mpHouseholderBeta` when `x ≠ 0`: `mpHouseholderBeta x 0 = 2`. -/
theorem mpHouseholderBeta_zero {m : ℕ} [NeZero m] {x : Fin m → ℝ} (hx : x ≠ 0) :
    mpHouseholderBeta x (ReflectorRound.zero m) = 2 := by
  rw [mpHouseholderBeta_def, ReflectorRound.zero_dotVMul, ReflectorRound.zero_dotVAdd,
    ReflectorRound.zero_divBeta, mpHouseholderVec_zero,
    FloatingPoint.flDot_zero_pert, add_zero, mul_one]
  change householderBeta (householderUnitVec x) = 2
  exact householderBeta_householderUnitVec hx

/-- Low-precision rounding schedule for applying a Householder reflector to a vector `b`. -/
@[ext]
structure ApplyRound (m : ℕ) where
  /-- Low-precision multiplication rounding errors in the inner product `v_hat^T b`. -/
  dotMul : Fin m → ℝ
  /-- Low-precision addition rounding errors in the inner product `v_hat^T b`. -/
  dotAdd : Fin m → ℝ
  /-- Low-precision multiplication rounding errors when scaling by `β_hat`. -/
  mulScale : Fin m → ℝ
  /-- Low-precision multiplication rounding errors when scaling `v_hat` by `d_hat`. -/
  mulVec : Fin m → ℝ
  /-- Low-precision subtraction rounding errors when subtracting from `b`. -/
  subVec : Fin m → ℝ

namespace ApplyRound

/-- Uniform low-precision rounding schedule for reflector application. -/
def uniform (m : ℕ) (δ_l : ℝ) : ApplyRound m where
  dotMul := fun _ ↦ δ_l
  dotAdd := fun _ ↦ δ_l
  mulScale := fun _ ↦ δ_l
  mulVec := fun _ ↦ δ_l
  subVec := fun _ ↦ δ_l

/-- Exact-arithmetic (`0`-perturbation) reflector application rounding schedule. -/
def zero (m : ℕ) : ApplyRound m := uniform m 0

/-- `ApplyRound.zero m` agrees with `ApplyRound.uniform m 0`. -/
theorem zero_eq_uniform (m : ℕ) : zero m = uniform m 0 := by rfl

@[simp] theorem uniform_dotMul (m : ℕ) (a : ℝ) : (uniform m a).dotMul = fun _ ↦ a := by rfl
@[simp] theorem uniform_dotAdd (m : ℕ) (a : ℝ) : (uniform m a).dotAdd = fun _ ↦ a := by rfl
@[simp] theorem uniform_mulScale (m : ℕ) (a : ℝ) : (uniform m a).mulScale = fun _ ↦ a := by rfl
@[simp] theorem uniform_mulVec (m : ℕ) (a : ℝ) : (uniform m a).mulVec = fun _ ↦ a := by rfl
@[simp] theorem uniform_subVec (m : ℕ) (a : ℝ) : (uniform m a).subVec = fun _ ↦ a := by rfl

@[simp] theorem zero_dotMul (m : ℕ) : (zero m).dotMul = 0 := by rfl
@[simp] theorem zero_dotAdd (m : ℕ) : (zero m).dotAdd = 0 := by rfl
@[simp] theorem zero_mulScale (m : ℕ) : (zero m).mulScale = 0 := by rfl
@[simp] theorem zero_mulVec (m : ℕ) : (zero m).mulVec = 0 := by rfl
@[simp] theorem zero_subVec (m : ℕ) : (zero m).subVec = 0 := by rfl

/-- Unit-roundoff bound predicate on `ApplyRound m`. -/
def BoundedBy {m : ℕ} (ρ : ApplyRound m) (u_l : ℝ) : Prop :=
  (∀ i, |ρ.dotMul i| ≤ u_l) ∧ (∀ i, |ρ.dotAdd i| ≤ u_l) ∧
  (∀ i, |ρ.mulScale i| ≤ u_l) ∧ (∀ i, |ρ.mulVec i| ≤ u_l) ∧ (∀ i, |ρ.subVec i| ≤ u_l)

/-- Unfolding lemma for `ApplyRound.BoundedBy`. -/
theorem boundedBy_def {m : ℕ} (ρ : ApplyRound m) (u_l : ℝ) :
    ρ.BoundedBy u_l =
      ((∀ i, |ρ.dotMul i| ≤ u_l) ∧ (∀ i, |ρ.dotAdd i| ≤ u_l) ∧
      (∀ i, |ρ.mulScale i| ≤ u_l) ∧ (∀ i, |ρ.mulVec i| ≤ u_l) ∧ (∀ i, |ρ.subVec i| ≤ u_l)) := by
  rfl

/-- Equational characterization of `ApplyRound.BoundedBy`. -/
@[grind =] theorem boundedBy_iff {m : ℕ} (ρ : ApplyRound m) (u_l : ℝ) :
    ρ.BoundedBy u_l ↔
      (∀ i, |ρ.dotMul i| ≤ u_l) ∧ (∀ i, |ρ.dotAdd i| ≤ u_l) ∧
      (∀ i, |ρ.mulScale i| ≤ u_l) ∧ (∀ i, |ρ.mulVec i| ≤ u_l) ∧ (∀ i, |ρ.subVec i| ≤ u_l) := by
  rfl

section BoundedByProps
variable {m : ℕ} {ρ : ApplyRound m} {u_l : ℝ}
/-- Component bound on `dotMul` extracted from `ApplyRound.BoundedBy`. -/
theorem BoundedBy.dotMul_le (h : ρ.BoundedBy u_l) (i : Fin m) : |ρ.dotMul i| ≤ u_l := h.1 i
/-- Component bound on `dotAdd` extracted from `ApplyRound.BoundedBy`. -/
theorem BoundedBy.dotAdd_le (h : ρ.BoundedBy u_l) (i : Fin m) : |ρ.dotAdd i| ≤ u_l := h.2.1 i
/-- Component bound on `mulScale` extracted from `ApplyRound.BoundedBy`. -/
theorem BoundedBy.mulScale_le (h : ρ.BoundedBy u_l) (i : Fin m) : |ρ.mulScale i| ≤ u_l := h.2.2.1 i
/-- Component bound on `mulVec` extracted from `ApplyRound.BoundedBy`. -/
theorem BoundedBy.mulVec_le (h : ρ.BoundedBy u_l) (i : Fin m) : |ρ.mulVec i| ≤ u_l := h.2.2.2.1 i
/-- Component bound on `subVec` extracted from `ApplyRound.BoundedBy`. -/
theorem BoundedBy.subVec_le (h : ρ.BoundedBy u_l) (i : Fin m) : |ρ.subVec i| ≤ u_l := h.2.2.2.2 i
end BoundedByProps

/-- Monotonicity of `ApplyRound.BoundedBy` in the roundoff bound `u_l`. -/
theorem BoundedBy.mono {m : ℕ} {ρ : ApplyRound m} {u_l u_l' : ℝ}
    (h : ρ.BoundedBy u_l) (hul : u_l ≤ u_l') : ρ.BoundedBy u_l' :=
  ⟨fun i ↦ (h.dotMul_le i).trans hul, fun i ↦ (h.dotAdd_le i).trans hul,
    fun i ↦ (h.mulScale_le i).trans hul, fun i ↦ (h.mulVec_le i).trans hul,
    fun i ↦ (h.subVec_le i).trans hul⟩

/-- Uniform schedules satisfy `ApplyRound.BoundedBy` when `|δ_l| ≤ u_l`. -/
theorem boundedBy_uniform {m : ℕ} {δ_l u_l : ℝ} (hl : |δ_l| ≤ u_l) :
    (uniform m δ_l).BoundedBy u_l := by
  rw [boundedBy_iff]; exact ⟨fun _ ↦ hl, fun _ ↦ hl, fun _ ↦ hl, fun _ ↦ hl, fun _ ↦ hl⟩

/-- Exact-arithmetic schedule `ApplyRound.zero m` satisfies `BoundedBy` for `0 ≤ u_l`. -/
theorem boundedBy_zero {m : ℕ} {u_l : ℝ} (hul : 0 ≤ u_l) : (zero m).BoundedBy u_l := by
  rw [zero_eq_uniform]; exact boundedBy_uniform (by simpa using hul)

end ApplyRound

/-- Non-vacuity witness for `ApplyRound.BoundedBy fp16UnitRoundoff`. -/
theorem exists_applyRound_boundedBy (m : ℕ) [NeZero m] :
    ∃ ρ : ApplyRound m, ρ.BoundedBy fp16UnitRoundoff ∧ ρ ≠ ApplyRound.zero m := by
  have hpos : 0 < fp16UnitRoundoff :=
    lt_trans fp32_lt_fp16_unitRoundoff.1 fp32_lt_fp16_unitRoundoff.2.1
  refine ⟨ApplyRound.uniform m fp16UnitRoundoff,
    ApplyRound.boundedBy_uniform (by rw [abs_of_pos hpos]), fun hzero ↦ ?_⟩
  have h0 : fp16UnitRoundoff = 0 := congrFun (congrArg ApplyRound.dotMul hzero) 0
  linarith

/-- Non-tautology witness for `ApplyRound.BoundedBy fp16UnitRoundoff`. -/
theorem exists_not_applyRound_boundedBy (m : ℕ) [NeZero m] :
    ∃ ρ : ApplyRound m, ¬ ρ.BoundedBy fp16UnitRoundoff := by
  refine ⟨ApplyRound.uniform m 1, fun h ↦ ?_⟩
  have h0 := h.dotMul_le 0; simp only [ApplyRound.uniform_dotMul, abs_one] at h0
  linarith [fp32_lt_fp16_unitRoundoff.2.2]

/-- Low-precision application `y_hat = fl_l(b - β_hat * v_hat * (v_hat^T b))`. -/
noncomputable def mpApplyReflector {m : ℕ} (β_hat : ℝ) (v_hat b : Fin m → ℝ)
    (ρ : ApplyRound m) : Fin m → ℝ :=
  let d_hat := FloatingPoint.flDot v_hat b ρ.dotMul ρ.dotAdd
  fun i ↦ FloatingPoint.flSub (b i)
    (FloatingPoint.flMul β_hat (FloatingPoint.flMul (v_hat i) d_hat (ρ.mulVec i)) (ρ.mulScale i))
    (ρ.subVec i)
/-- Unfolding lemma for `mpApplyReflector`. -/
theorem mpApplyReflector_def {m : ℕ} (β_hat : ℝ) (v_hat b : Fin m → ℝ) (ρ : ApplyRound m) :
    mpApplyReflector β_hat v_hat b ρ =
      let d_hat := FloatingPoint.flDot v_hat b ρ.dotMul ρ.dotAdd
      fun i ↦ FloatingPoint.flSub (b i)
        (FloatingPoint.flMul β_hat (FloatingPoint.flMul (v_hat i) d_hat (ρ.mulVec i))
          (ρ.mulScale i)) (ρ.subVec i) := by rfl

@[simp, grind =] theorem mpApplyReflector_apply {m : ℕ} (β_hat : ℝ) (v_hat b : Fin m → ℝ)
    (ρ : ApplyRound m) (i : Fin m) :
    mpApplyReflector β_hat v_hat b ρ i =
      FloatingPoint.flSub (b i) (FloatingPoint.flMul β_hat (FloatingPoint.flMul (v_hat i)
        (FloatingPoint.flDot v_hat b ρ.dotMul ρ.dotAdd) (ρ.mulVec i)) (ρ.mulScale i))
        (ρ.subVec i) := by rfl

@[simp] theorem mpApplyReflector_zero {m : ℕ} (β : ℝ) (v b : Fin m → ℝ) :
    mpApplyReflector β v b (ApplyRound.zero m) = householderReflector β v *ᵥ b := by
  ext i
  rw [mpApplyReflector_apply, ApplyRound.zero_dotMul, ApplyRound.zero_dotAdd,
    ApplyRound.zero_mulVec, ApplyRound.zero_mulScale, ApplyRound.zero_subVec,
    FloatingPoint.flSub_def, FloatingPoint.flMul_def, FloatingPoint.flMul_def,
    FloatingPoint.flDot_zero_pert, householderReflector_mulVec, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Pi.zero_apply]
  simp [dotProduct]; ring

/-- All-orders mixed-precision Householder reflector application constant `ε_m(u_h, u_l)`. -/
noncomputable def epsilonMp (u_h u_l : ℝ) (m : ℕ) : ℝ :=
  2 * FloatingPoint.etaMixed u_h u_l 0 (m + 1) + 4 * FloatingPoint.etaMixed u_h u_l (m + 1) 4 +
    FloatingPoint.etaMixed u_h u_l 0 1 +
    2 * (1 + FloatingPoint.etaMixed u_h u_l 0 (m + 1)) * FloatingPoint.etaMixed u_h u_l 0 (m + 3)
/-- Unfolding lemma for `epsilonMp`. -/
theorem epsilonMp_def (u_h u_l : ℝ) (m : ℕ) :
    epsilonMp u_h u_l m =
      2 * FloatingPoint.etaMixed u_h u_l 0 (m + 1) + 4 * FloatingPoint.etaMixed u_h u_l (m + 1) 4 +
        FloatingPoint.etaMixed u_h u_l 0 1 +
        2 * (1 + FloatingPoint.etaMixed u_h u_l 0 (m + 1)) *
          FloatingPoint.etaMixed u_h u_l 0 (m + 3) := by rfl

@[simp, grind =] theorem epsilonMp_zero_roundoffs (m : ℕ) : epsilonMp 0 0 m = 0 := by
  simp [epsilonMp_def]

/-- Nonnegativity of `epsilonMp u_h u_l m` for `0 ≤ u_h < 1` and `0 ≤ u_l < 1`. -/
theorem epsilonMp_nonneg {u_h u_l : ℝ} (huh0 : 0 ≤ u_h) (huh1 : u_h < 1)
    (hul0 : 0 ≤ u_l) (hul1 : u_l < 1) (m : ℕ) : 0 ≤ epsilonMp u_h u_l m := by
  rw [epsilonMp_def]
  have h1 := FloatingPoint.etaMixed_nonneg huh0 huh1 hul0 hul1 0 (m + 1)
  have h2 := FloatingPoint.etaMixed_nonneg huh0 huh1 hul0 hul1 (m + 1) 4
  have h3 := FloatingPoint.etaMixed_nonneg huh0 huh1 hul0 hul1 0 1
  have h4 := FloatingPoint.etaMixed_nonneg huh0 huh1 hul0 hul1 0 (m + 3)
  positivity

/-- Monotonicity of `epsilonMp u_h u_l m` in the roundoffs `u_h`, `u_l` and dimension `m`. -/
theorem epsilonMp_mono {u_h u_h' u_l u_l' : ℝ} {m₁ m₂ : ℕ}
    (huh0 : 0 ≤ u_h) (huh' : u_h ≤ u_h') (huh1 : u_h' < 1)
    (hul0 : 0 ≤ u_l) (hul' : u_l ≤ u_l') (hul1 : u_l' < 1) (hm : m₁ ≤ m₂) :
    epsilonMp u_h u_l m₁ ≤ epsilonMp u_h' u_l' m₂ := by
  rw [epsilonMp_def, epsilonMp_def]
  have h0a := FloatingPoint.etaMixed_nonneg (le_trans huh0 huh') huh1
    (le_trans hul0 hul') hul1 0 (m₂ + 1)
  have h0b := FloatingPoint.etaMixed_nonneg huh0 (lt_of_le_of_lt huh' huh1)
    hul0 (lt_of_le_of_lt hul' hul1) 0 (m₁ + 3)
  have h1 := FloatingPoint.etaMixed_mono huh0 huh' huh1 hul0 hul' hul1 (le_refl 0)
    (by omega : m₁ + 1 ≤ m₂ + 1)
  have h2 := FloatingPoint.etaMixed_mono huh0 huh' huh1 hul0 hul' hul1
    (by omega : m₁ + 1 ≤ m₂ + 1) (le_refl 4)
  have h3 := FloatingPoint.etaMixed_mono huh0 huh' huh1 hul0 hul' hul1 (le_refl 0) (le_refl 1)
  have h4 := FloatingPoint.etaMixed_mono huh0 huh' huh1 hul0 hul' hul1 (le_refl 0)
    (by omega : m₁ + 3 ≤ m₂ + 3)
  have hmul : (1 + FloatingPoint.etaMixed u_h u_l 0 (m₁ + 1)) *
        FloatingPoint.etaMixed u_h u_l 0 (m₁ + 3) ≤
      (1 + FloatingPoint.etaMixed u_h' u_l' 0 (m₂ + 1)) *
        FloatingPoint.etaMixed u_h' u_l' 0 (m₂ + 3) :=
    mul_le_mul (by linarith) h4 h0b (by linarith)
  linarith

end MixedReflector

/-! ### 4. WY representation and flop / conversion-traffic identities -/

section WYAndCosts

/-- WY basis matrix `Y ∈ ℝ^{m × r}` whose `k`-th column is the Householder vector `V k`. -/
def wyY {m r : ℕ} (V : Fin r → Fin m → ℝ) : Matrix (Fin m) (Fin r) ℝ :=
  Matrix.of fun i k ↦ V k i
/-- Unfolding lemma for `wyY`. -/
theorem wyY_def {m r : ℕ} (V : Fin r → Fin m → ℝ) : wyY V = Matrix.of fun i k ↦ V k i := by rfl
@[simp, grind =] theorem wyY_apply {m r : ℕ} (V : Fin r → Fin m → ℝ) (i : Fin m) (k : Fin r) :
    wyY V i k = V k i := by rfl

/-- Recursive Bischof–Van Loan WY factor `W ∈ ℝ^{m × r}` associated to Householder scalars
`β : Fin r → ℝ` and vectors `V : Fin r → Fin m → ℝ`. -/
def wyW {m : ℕ} : {r : ℕ} → (Fin r → ℝ) → (Fin r → Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ
  | 0, _, _ => 0
  | r + 1, β, V =>
      let W' := wyW (Fin.init β) (Fin.init V)
      let Y' := wyY (Fin.init V)
      let v := V (Fin.last r)
      let z := -(β (Fin.last r)) • (v + W' *ᵥ (Y'ᵀ *ᵥ v))
      Matrix.of fun i k ↦ Fin.lastCases (z i) (fun j ↦ W' i j) k

@[simp] theorem wyW_zero {m : ℕ} (β : Fin 0 → ℝ) (V : Fin 0 → Fin m → ℝ) : wyW β V = 0 := by rfl
@[simp] theorem wyW_succ_apply_castSucc {m r : ℕ} (β : Fin (r + 1) → ℝ)
    (V : Fin (r + 1) → Fin m → ℝ) (i : Fin m) (j : Fin r) :
    wyW β V i j.castSucc = wyW (Fin.init β) (Fin.init V) i j := by simp [wyW]
@[simp] theorem wyW_succ_apply_last {m r : ℕ} (β : Fin (r + 1) → ℝ)
    (V : Fin (r + 1) → Fin m → ℝ) (i : Fin m) :
    wyW β V i (Fin.last r) =
      -(β (Fin.last r) *
        (V (Fin.last r) i +
          (wyW (Fin.init β) (Fin.init V) *ᵥ ((wyY (Fin.init V))ᵀ *ᵥ V (Fin.last r))) i)) := by
  simp [wyW]

/-- Recursive Schreiber–Van Loan compact WY upper-triangular factor `T ∈ ℝ^{r × r}` satisfying
`wyW β V = wyY V * wyT β V`. -/
def wyT {m : ℕ} : {r : ℕ} → (Fin r → ℝ) → (Fin r → Fin m → ℝ) → Matrix (Fin r) (Fin r) ℝ
  | 0, _, _ => 0
  | r + 1, β, V =>
      let T' := wyT (Fin.init β) (Fin.init V)
      let Y' := wyY (Fin.init V)
      let v := V (Fin.last r)
      let tCol := -(β (Fin.last r)) • (T' *ᵥ (Y'ᵀ *ᵥ v))
      Matrix.of fun i j ↦
        Fin.lastCases (Fin.lastCases (-(β (Fin.last r))) (fun _ ↦ 0) j)
          (fun i' ↦ Fin.lastCases (tCol i') (fun j' ↦ T' i' j') j) i

@[simp] theorem wyT_zero {m : ℕ} (β : Fin 0 → ℝ) (V : Fin 0 → Fin m → ℝ) : wyT β V = 0 := by rfl
@[simp] theorem wyT_succ_apply_cast_cast {m r : ℕ} (β : Fin (r + 1) → ℝ)
    (V : Fin (r + 1) → Fin m → ℝ) (i j : Fin r) :
    wyT β V i.castSucc j.castSucc = wyT (Fin.init β) (Fin.init V) i j := by simp [wyT]
@[simp] theorem wyT_succ_apply_last_cast {m r : ℕ} (β : Fin (r + 1) → ℝ)
    (V : Fin (r + 1) → Fin m → ℝ) (j : Fin r) :
    wyT β V (Fin.last r) j.castSucc = 0 := by simp [wyT]
@[simp] theorem wyT_succ_apply_last_last {m r : ℕ} (β : Fin (r + 1) → ℝ)
    (V : Fin (r + 1) → Fin m → ℝ) :
    wyT β V (Fin.last r) (Fin.last r) = -(β (Fin.last r)) := by simp [wyT]
@[simp] theorem wyT_succ_apply_cast_last {m r : ℕ} (β : Fin (r + 1) → ℝ)
    (V : Fin (r + 1) → Fin m → ℝ) (i : Fin r) :
    wyT β V i.castSucc (Fin.last r) =
      -(β (Fin.last r)) *
        (wyT (Fin.init β) (Fin.init V) *ᵥ ((wyY (Fin.init V))ᵀ *ᵥ V (Fin.last r))) i := by
  simp [wyT]

private lemma matrix_mul_vecMulVec {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (v w : Fin m → ℝ) :
    Q * Matrix.vecMulVec v w = Matrix.vecMulVec (Q *ᵥ v) w := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, Finset.sum_mul, mul_assoc]

/-- **Bischof–Van Loan WY representation**: the forward product `H_0 H_1 ⋯ H_{r-1}` equals
`1 + wyW β V * (wyY V)ᵀ`. -/
theorem prod_householderReflector_eq_wy {m r : ℕ} (β : Fin r → ℝ) (V : Fin r → Fin m → ℝ) :
    (List.ofFn fun k ↦ householderReflector (β k) (V k)).prod = 1 + wyW β V * (wyY V)ᵀ := by
  induction r with
  | zero => simp
  | succ k ih =>
    let β' : Fin k → ℝ := Fin.init β
    let V' : Fin k → Fin m → ℝ := Fin.init V
    let Q' : Matrix (Fin m) (Fin m) ℝ :=
      (List.ofFn fun j ↦ householderReflector (β' j) (V' j)).prod
    have hQ' : Q' = 1 + wyW β' V' * (wyY V')ᵀ := ih β' V'
    have hlist :
        (List.ofFn fun j : Fin (k + 1) ↦ householderReflector (β j) (V j)) =
          (List.ofFn fun j : Fin k ↦ householderReflector (β' j) (V' j)) ++
            [householderReflector (β (Fin.last k)) (V (Fin.last k))] := by
      simpa [β', V', Fin.init] using
        List.ofFn_succ' (f := fun j : Fin (k + 1) ↦ householderReflector (β j) (V j))
    rw [hlist, List.prod_append, List.prod_singleton]
    change Q' * householderReflector (β (Fin.last k)) (V (Fin.last k)) = _
    set v := V (Fin.last k); set βk := β (Fin.last k)
    have hmul : Q' * householderReflector βk v =
        Q' + Matrix.vecMulVec (-(βk • (Q' *ᵥ v))) v := by
      rw [householderReflector_def, mul_sub, Matrix.mul_one, Matrix.mul_smul,
        matrix_mul_vecMulVec, sub_eq_add_neg, ← neg_smul, ← smul_vecMulVec, neg_smul]
    have hQv : Q' *ᵥ v = v + wyW β' V' *ᵥ ((wyY V')ᵀ *ᵥ v) := by
      rw [hQ', add_mulVec, one_mulVec, mulVec_mulVec]
    have hWY : wyW β V * (wyY V)ᵀ =
        wyW β' V' * (wyY V')ᵀ + Matrix.vecMulVec (-(βk • (Q' *ᵥ v))) v := by
      ext i₁ i₂
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.add_apply, Matrix.mul_apply]
      have hsum :
          ∑ j : Fin k, wyW β V i₁ j.castSucc * (wyY V)ᵀ j.castSucc i₂ =
            ∑ j : Fin k, wyW β' V' i₁ j * (wyY V')ᵀ j i₂ :=
        Finset.sum_congr rfl fun j _ ↦ by simp [β', V', Fin.init]
      rw [hsum]; congr 1
      simp only [transpose_apply, wyY_apply, wyW_succ_apply_last, vecMulVec_apply, Pi.smul_apply,
        Pi.neg_apply, Pi.add_apply, smul_eq_mul, hQv, βk, v, β', V']
    rw [hmul, hWY, hQ', add_assoc]

/-- **Transposed WY representation**: the reversed product `H_{r-1} ⋯ H_1 H_0` equals
`1 + wyY V * (wyW β V)ᵀ`. -/
theorem reverse_prod_householderReflector_eq_wy {m r : ℕ} (β : Fin r → ℝ)
    (V : Fin r → Fin m → ℝ) :
    (List.ofFn fun k ↦ householderReflector (β k) (V k)).reverse.prod =
      1 + wyY V * (wyW β V)ᵀ := by
  let L := List.ofFn fun k : Fin r ↦ householderReflector (β k) (V k)
  have hL : L.map transpose = L := by
    simp only [L, List.map_ofFn]
    exact congrArg List.ofFn (funext fun k ↦ householderReflector_transpose (β k) (V k))
  have hprod : L.reverse.prod = (L.prod)ᵀ := by
    rw [Matrix.transpose_list_prod, hL]
  rw [hprod, prod_householderReflector_eq_wy, transpose_add, transpose_one, transpose_mul,
    transpose_transpose]

/-- Block trailing-matrix update identity (`C ← C + Y (Wᵀ C)`). -/
theorem wy_trailing_update_eq {m r p : ℕ} (β : Fin r → ℝ) (V : Fin r → Fin m → ℝ)
    (C : Matrix (Fin m) (Fin p) ℝ) :
    (List.ofFn fun k ↦ householderReflector (β k) (V k)).reverse.prod * C =
      C + wyY V * ((wyW β V)ᵀ * C) := by
  rw [reverse_prod_householderReflector_eq_wy, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]

/-- The WY matrix `1 + wyW β V * (wyY V)ᵀ` is orthogonal whenever every reflector is orthogonal. -/
theorem wy_mem_unitaryGroup {m r : ℕ} {β : Fin r → ℝ} {V : Fin r → Fin m → ℝ}
    (hH : ∀ k, householderReflector (β k) (V k) ∈ Matrix.unitaryGroup (Fin m) ℝ) :
    1 + wyW β V * (wyY V)ᵀ ∈ Matrix.unitaryGroup (Fin m) ℝ := by
  rw [← prod_householderReflector_eq_wy]
  induction r with
  | zero => simp [one_mem]
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons]; exact Submonoid.mul_mem _ (hH 0) (ih fun j ↦ hH j.succ)

/-- Compact WY factorization: `wyT β V` is upper triangular. -/
theorem isUpperTriangular_wyT {m : ℕ} :
    ∀ {r : ℕ} (β : Fin r → ℝ) (V : Fin r → Fin m → ℝ), (wyT β V).IsUpperTriangular
  | 0, _, _ => fun i ↦ Fin.elim0 i
  | r + 1, β, V => by
    intro i j hij
    cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last => simp at hij
      | cast j' => exact wyT_succ_apply_last_cast β V j'
    | cast i' =>
      cases j using Fin.lastCases with
      | last =>
        have hi := i'.isLt
        rw [Fin.lt_def] at hij
        simp only [id_eq, Fin.val_last, Fin.val_castSucc] at hij
        omega
      | cast j' =>
        rw [wyT_succ_apply_cast_cast]
        exact isUpperTriangular_wyT (Fin.init β) (Fin.init V) (by simpa using hij)

/-- Compact WY identity `wyW β V = wyY V * wyT β V` (Schreiber–Van Loan 1989). -/
theorem wyW_eq_wyY_mul_wyT {m : ℕ} :
    ∀ {r : ℕ} (β : Fin r → ℝ) (V : Fin r → Fin m → ℝ), wyW β V = wyY V * wyT β V
  | 0, β, V => by ext i j; exact Fin.elim0 j
  | r + 1, β, V => by
    have ih := wyW_eq_wyY_mul_wyT (Fin.init β) (Fin.init V)
    ext i j
    cases j using Fin.lastCases with
    | cast j' =>
      rw [wyW_succ_apply_castSucc, Matrix.mul_apply, Fin.sum_univ_castSucc,
        wyT_succ_apply_last_cast, mul_zero, add_zero, ih, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [wyT_succ_apply_cast_cast]; simp [Fin.init]
    | last =>
      rw [wyW_succ_apply_last, Matrix.mul_apply, Fin.sum_univ_castSucc, wyT_succ_apply_last_last]
      have hterm :
          ∑ k : Fin r, wyY V i k.castSucc * wyT β V k.castSucc (Fin.last r) =
            -(β (Fin.last r)) *
              (wyW (Fin.init β) (Fin.init V) *ᵥ
                ((wyY (Fin.init V))ᵀ *ᵥ V (Fin.last r))) i := by
        rw [ih, ← mulVec_mulVec]
        simp only [wyT_succ_apply_cast_last, mulVec, dotProduct, wyY_apply, Fin.init]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      rw [hterm, wyY_apply]; ring

/-- Existential Bischof–Van Loan WY representation theorem. -/
theorem exists_wy_representation {m r : ℕ} (β : Fin r → ℝ) (V : Fin r → Fin m → ℝ) :
    ∃ W Y : Matrix (Fin m) (Fin r) ℝ,
      (∀ i k, Y i k = V k i) ∧
      (List.ofFn fun k ↦ householderReflector (β k) (V k)).prod = 1 + W * Yᵀ ∧
      (List.ofFn fun k ↦ householderReflector (β k) (V k)).reverse.prod = 1 + Y * Wᵀ :=
  ⟨wyW β V, wyY V, fun _ _ ↦ rfl, prod_householderReflector_eq_wy β V,
    reverse_prod_householderReflector_eq_wy β V⟩

/-- High-precision arithmetic flop count `2 ∑_{j=0}^{n-1} (2(m - j) - 1)` of `mpWYQR`. -/
def mpwyqrHighFlops (m n : ℕ) : ℕ := 2 * ∑ j ∈ Finset.range n, (2 * (m - j) - 1)
/-- Unfolding lemma for `mpwyqrHighFlops`. -/
theorem mpwyqrHighFlops_def (m n : ℕ) :
    mpwyqrHighFlops m n = 2 * ∑ j ∈ Finset.range n, (2 * (m - j) - 1) := by rfl

/-- Closed-form high-precision flop count `(mpwyqrHighFlops m n : ℝ) = 4 m n - 2 n ^ 2`. -/
theorem mpwyqrHighFlops_cast_eq {m n : ℕ} (hnm : n ≤ m) :
    (mpwyqrHighFlops m n : ℝ) = 4 * (m : ℝ) * (n : ℝ) - 2 * (n : ℝ) ^ 2 := by
  induction n with
  | zero => simp [mpwyqrHighFlops_def]
  | succ k ih =>
    have hk_le : k ≤ m := Nat.le_of_succ_le hnm
    have hstep : mpwyqrHighFlops m (k + 1) = mpwyqrHighFlops m k + 2 * (2 * (m - k) - 1) := by
      rw [mpwyqrHighFlops_def, mpwyqrHighFlops_def, Finset.sum_range_succ, mul_add]
    have hsub1 : (m - k : ℕ) = (m : ℝ) - (k : ℝ) := by rw [Nat.cast_sub hk_le]
    have hsub2 : ((2 * (m - k) - 1 : ℕ) : ℝ) = 2 * ((m : ℝ) - (k : ℝ)) - 1 := by
      have hge1 : 1 ≤ 2 * (m - k) := by omega
      rw [Nat.cast_sub hge1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, hsub1]
    rw [hstep, Nat.cast_add, ih hk_le, Nat.cast_mul, Nat.cast_ofNat, hsub2, Nat.cast_succ]; ring

/-- Leading QR factorization flop count `F(m, n) = 2 m n ^ 2 - (2 / 3) n ^ 3`. -/
noncomputable def qrLeadingFlops (m n : ℝ) : ℝ := 2 * m * n ^ 2 - (2 / 3) * n ^ 3
/-- Unfolding lemma for `qrLeadingFlops`. -/
theorem qrLeadingFlops_def (m n : ℝ) :
    qrLeadingFlops m n = 2 * m * n ^ 2 - (2 / 3) * n ^ 3 := by rfl

/-- For `0 < n ≤ m`, `qrLeadingFlops m n ≥ (4 / 3) m n ^ 2 > 0`. -/
theorem qrLeadingFlops_lower_bound {m n : ℝ} (hn : 0 < n) (hnm : n ≤ m) :
    (4 / 3) * m * n ^ 2 ≤ qrLeadingFlops m n ∧ 0 < qrLeadingFlops m n := by
  have hm : 0 < m := lt_of_lt_of_le hn hnm
  have hle : n ^ 3 ≤ m * n ^ 2 := by
    rw [show n ^ 3 = n * n ^ 2 by ring]; exact mul_le_mul_of_nonneg_right hnm (sq_nonneg n)
  have hlow : (4 / 3) * m * n ^ 2 ≤ qrLeadingFlops m n := by rw [qrLeadingFlops_def]; linarith
  exact ⟨hlow, lt_of_lt_of_le (by positivity) hlow⟩

/-- Relative high-precision flop ratio `(4 m n - 2 n ^ 2) / (2 m n ^ 2) = 2 / n - 1 / m ≤ 2 / n`. -/
theorem mpwyqr_relative_highFlops_eq {m n : ℝ} (hn : 0 < n) (hnm : n ≤ m) :
    (4 * m * n - 2 * n ^ 2) / (2 * m * n ^ 2) = 2 / n - 1 / m ∧
      (4 * m * n - 2 * n ^ 2) / (2 * m * n ^ 2) ≤ 2 / n := by
  have hm : 0 < m := lt_of_lt_of_le hn hnm
  have heq : (4 * m * n - 2 * n ^ 2) / (2 * m * n ^ 2) = 2 / n - 1 / m := by field_simp; ring
  have hle : (4 * m * n - 2 * n ^ 2) / (2 * m * n ^ 2) ≤ 2 / n := by
    rw [heq]; linarith [one_div_pos.mpr hm]
  exact ⟨heq, hle⟩

/-- Relative high-precision flop ratio directly on `mpwyqrHighFlops m n` for `1 ≤ n ≤ m`. -/
theorem mpwyqr_relative_highFlops_cast_eq {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    (mpwyqrHighFlops m n : ℝ) / (2 * (m : ℝ) * (n : ℝ) ^ 2) = 2 / (n : ℝ) - 1 / (m : ℝ) ∧
      (mpwyqrHighFlops m n : ℝ) / (2 * (m : ℝ) * (n : ℝ) ^ 2) ≤ 2 / (n : ℝ) := by
  rw [mpwyqrHighFlops_cast_eq hnm]
  exact mpwyqr_relative_highFlops_eq (by exact_mod_cast hn) (by exact_mod_cast hnm)

/-- Relative high-precision flop bound against `qrLeadingFlops m n`: for `0 < n ≤ m`,
`(4 m n - 2 n ^ 2) / qrLeadingFlops m n ≤ 3 / n`. -/
theorem mpwyqr_relative_qrLeadingFlops_le {m n : ℝ} (hn : 0 < n) (hnm : n ≤ m) :
    (4 * m * n - 2 * n ^ 2) / qrLeadingFlops m n ≤ 3 / n := by
  obtain ⟨hlow, hpos⟩ := qrLeadingFlops_lower_bound hn hnm
  have hm : 0 < m := lt_of_lt_of_le hn hnm
  calc (4 * m * n - 2 * n ^ 2) / qrLeadingFlops m n
      ≤ (4 * m * n) / qrLeadingFlops m n := by
        gcongr; linarith [sq_nonneg n]
    _ ≤ (4 * m * n) / ((4 / 3) * m * n ^ 2) := by
        gcongr
    _ = 3 / n := by
        field_simp [hm.ne', hn.ne']

/-- Relative high-precision flop bound directly on `mpwyqrHighFlops m n` against
`qrLeadingFlops m n` for `1 ≤ n ≤ m`. -/
theorem mpwyqr_relative_qrLeadingFlops_cast_le {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    (mpwyqrHighFlops m n : ℝ) / qrLeadingFlops m n ≤ 3 / (n : ℝ) := by
  rw [mpwyqrHighFlops_cast_eq hnm]
  exact mpwyqr_relative_qrLeadingFlops_le (by exact_mod_cast hn) (by exact_mod_cast hnm)

/-- Natural-number active-panel conversion entry count `b ∑_{k=0}^{N-1} (m - k b)` in `mpBQR3`. -/
def mpBqr3ConversionEntries (m N b : ℕ) : ℕ := b * ∑ k ∈ Finset.range N, (m - k * b)
/-- Unfolding lemma for `mpBqr3ConversionEntries`. -/
theorem mpBqr3ConversionEntries_def (m N b : ℕ) :
    mpBqr3ConversionEntries m N b = b * ∑ k ∈ Finset.range N, (m - k * b) := by rfl

/-- Active-panel conversion sum identity `b ∑_{k=0}^{N-1} (m - k b) = m n - (1 / 2) n (n - b)`
for `n = N b`. -/
theorem mpBqr3_conversion_sum_real (m N b n : ℕ) (hn : n = N * b) :
    (b : ℝ) * ∑ k ∈ Finset.range N, ((m : ℝ) - (k : ℝ) * (b : ℝ)) =
      (m : ℝ) * (n : ℝ) - (1 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - (b : ℝ)) := by
  induction N generalizing n with
  | zero =>
    have hn0 : (n : ℝ) = 0 := by exact_mod_cast (by simpa using hn)
    simp [hn0]
  | succ K ih =>
    have hK := ih (K * b) rfl
    have hnR : (n : ℝ) = ((K : ℝ) + 1) * (b : ℝ) := by exact_mod_cast hn
    rw [Finset.sum_range_succ, mul_add, hK, hnR, Nat.cast_mul]; ring

/-- Cast of `mpBqr3ConversionEntries` for `n = N b ≤ m`. -/
theorem mpBqr3ConversionEntries_cast_eq {m N b n : ℕ} (hn : n = N * b) (hnm : N * b ≤ m) :
    (mpBqr3ConversionEntries m N b : ℝ) =
      (m : ℝ) * (n : ℝ) - (1 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - (b : ℝ)) := by
  have hsum : ∑ k ∈ Finset.range N, ((m - k * b : ℕ) : ℝ) =
      ∑ k ∈ Finset.range N, ((m : ℝ) - (k : ℝ) * (b : ℝ)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkb : k * b ≤ m := (Nat.mul_le_mul_right b (Finset.mem_range.mp hk).le).trans hnm
    rw [Nat.cast_sub hkb, Nat.cast_mul]
  rw [mpBqr3ConversionEntries_def, Nat.cast_mul, Nat.cast_sum, hsum]
  exact mpBqr3_conversion_sum_real m N b n hn

end WYAndCosts

end Papers.arxiv_2610_38537
