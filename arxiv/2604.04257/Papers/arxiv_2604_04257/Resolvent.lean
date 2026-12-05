module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Bernoulli cylinder frame
   operators: filtration, Haar structure, and self-similarity", arXiv:2604.04257,
   https://arxiv.org/abs/2604.04257. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Papers.arxiv_2604_04257.SelfSimilar

import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Scalar Resolvent Renormalization and Rooted Moment Recursion (`arxiv-2604.04257`)

Formalization of the first half of Section 7 of `arXiv:2604.04257` under standard Lean axioms for
Bernoulli Cantor parameters `0 < p < 1`: the rooted scalar resolvent
`m(z) = ⟪φ, (z I - K_∞)⁻¹ φ⟫` and its nonlinear renormalization identity via `2 × 2` operator
Schur complements and Sherman-Morrison rank-one resolvent perturbations; the Neumann moment
expansion of `m(z)` at infinity and uniqueness of its moment coefficients; the explicit universal
polynomial recurrence `P_n ∈ ℚ[p][X_0, ..., X_{n-1}]` for the rooted moments
`μ_n = ⟪φ, K_∞^n φ⟫`, strict positivity of `1 - p^{n+1} - (1 - p)^{n+1}`, recursive uniqueness,
closed-form formulas for `μ_0, μ_1, μ_2, μ_3`, consistency with `⟪φ, K_∞ φ⟫ = 1 / (1 - q)`, and
symmetric checks `μ_1 = 2, μ_2 = 4, μ_3 = 8` at `p = 1 / 2`.

The companion module `Papers.arxiv_2604_04257.SpectralMeasure` formalizes the second half of
Section 7 (`cor:7-4`, `cor:7-5`, and `thm:7-6`).

## Main declarations

* `Papers.arxiv_2604_04257.cantorRootResolvent`,
  `Papers.arxiv_2604_04257.cantorRootMoment`,
  `Papers.arxiv_2604_04257.cantorRootMomentReal`: rooted scalar resolvent `m(z)` and rooted
  moments `μ_n` (complex and real-valued).
* `Papers.arxiv_2604_04257.norm_cantorRootResolvent_le`,
  `Papers.arxiv_2604_04257.norm_cantorRootResolvent_div_left_lt`,
  `Papers.arxiv_2604_04257.norm_cantorRootResolvent_div_right_lt`,
  `Papers.arxiv_2604_04257.one_sub_cantorRootResolvent_div_ne_zero`,
  `Papers.arxiv_2604_04257.one_sub_cantorRootResolvent_div_sub_ne_zero`,
  `Papers.arxiv_2604_04257.cantorRootResolvent_renorm`: norm bounds, denominator nonvanishing,
  and nonlinear scalar resolvent renormalization formula for `‖K_∞‖ + 1 < ‖z‖`.
* `Papers.arxiv_2604_04257.hasSum_cantorRootResolvent`,
  `Papers.arxiv_2604_04257.cantorRootMoment_eq_of_hasSum_cantorRootResolvent`,
  `Papers.arxiv_2604_04257.evalRatPolyMv`,
  `Papers.arxiv_2604_04257.evalRatPolyMvReal`,
  `Papers.arxiv_2604_04257.cantorMomentRecurrencePoly`,
  `Papers.arxiv_2604_04257.cantorRootMoment_recurrence`,
  `Papers.arxiv_2604_04257.cantorRootMomentReal_recurrence`,
  `Papers.arxiv_2604_04257.one_sub_pow_sub_one_sub_pow_pos`,
  `Papers.arxiv_2604_04257.cantorRootMoment_unique_of_recurrence`,
  `Papers.arxiv_2604_04257.cantorRootMoment_zero`,
  `Papers.arxiv_2604_04257.cantorRootMoment_one`,
  `Papers.arxiv_2604_04257.cantorRootMoment_one_eq_sqWeightParam`,
  `Papers.arxiv_2604_04257.cantorRootMoment_two`,
  `Papers.arxiv_2604_04257.cantorRootMoment_three`: Neumann moment series, universal polynomial
  recursion over `ℚ[p]`, recursive uniqueness, and closed forms of `μ_0, μ_1, μ_2, μ_3`.
* `Papers.arxiv_2604_04257.cantorRootMoment_one_eq_inner_cantorLimitOp`,
  `Papers.arxiv_2604_04257.cantorRootMoment_half_one`,
  `Papers.arxiv_2604_04257.cantorRootMoment_half_two`,
  `Papers.arxiv_2604_04257.cantorRootMoment_half_three`: consistency with `⟪φ, K_∞ φ⟫` and
  symmetric evaluations `μ_1 = 2, μ_2 = 4, μ_3 = 8`.

## Source correspondence

* Source: `cantor.tex` (`arXiv:2604.04257`), Section 7:
  `thm:7-1` (`eq:7-1`--`eq:7-8`), `prop:7-2`, and `cor:7-3`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2604_04257

section DefinitionsAndResolventBounds

/-- The rooted scalar resolvent `m(z) = ⟪φ, (z I - K_∞)⁻¹ φ⟫` of `cantorLimitOp p` at the root
indicator vector `φ = rootVector p`. -/
noncomputable def cantorRootResolvent (p : ℝ) (z : ℂ) : ℂ :=
  ⟪rootVector p, resolvent (cantorLimitOp p) z (rootVector p)⟫_ℂ

/-- Definitional formula for `cantorRootResolvent`. -/
lemma cantorRootResolvent_def (p : ℝ) (z : ℂ) :
    cantorRootResolvent p z =
      ⟪rootVector p, resolvent (cantorLimitOp p) z (rootVector p)⟫_ℂ := by rfl

/-- The `n`-th rooted moment `μ_n = ⟪φ, K_∞^n φ⟫` of `cantorLimitOp p` at `φ = rootVector p`. -/
noncomputable def cantorRootMoment (p : ℝ) (n : ℕ) : ℂ :=
  ⟪rootVector p, ((cantorLimitOp p) ^ n) (rootVector p)⟫_ℂ

/-- Definitional formula for `cantorRootMoment`. -/
lemma cantorRootMoment_def (p : ℝ) (n : ℕ) :
    cantorRootMoment p n = ⟪rootVector p, ((cantorLimitOp p) ^ n) (rootVector p)⟫_ℂ := by rfl

/-- Real part `re μ_n` of the `n`-th rooted moment of `cantorLimitOp p`. -/
noncomputable def cantorRootMomentReal (p : ℝ) (n : ℕ) : ℝ :=
  RCLike.re (cantorRootMoment p n)

/-- Definitional formula for `cantorRootMomentReal`. -/
lemma cantorRootMomentReal_def (p : ℝ) (n : ℕ) :
    cantorRootMomentReal p n = RCLike.re (cantorRootMoment p n) := by rfl

/-- Every rooted moment `cantorRootMoment p n` has zero imaginary part for `0 < p < 1`. -/
theorem cantorRootMoment_im_eq_zero {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) :
    (cantorRootMoment p n).im = 0 := by
  have hsa : IsSelfAdjoint ((cantorLimitOp p) ^ n) :=
    (isSelfAdjoint_cantorLimitOp hp0 hp1).pow n
  have hsymm : ⟪((cantorLimitOp p) ^ n) (rootVector p), rootVector p⟫_ℂ =
      ⟪rootVector p, ((cantorLimitOp p) ^ n) (rootVector p)⟫_ℂ := by
    simpa only [ContinuousLinearMap.coe_coe] using hsa.isSymmetric (rootVector p) (rootVector p)
  have hconj : starRingEnd ℂ (cantorRootMoment p n) = cantorRootMoment p n := by
    rw [cantorRootMoment_def, inner_conj_symm, hsymm]
  have him := congrArg Complex.im hconj
  simp only [Complex.conj_im] at him
  linarith

/-- Coercion identity `(cantorRootMomentReal p n : ℂ) = cantorRootMoment p n` for `0 < p < 1`. -/
theorem ofReal_cantorRootMomentReal {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) :
    (cantorRootMomentReal p n : ℂ) = cantorRootMoment p n := by
  apply Complex.ext
  · simp [cantorRootMomentReal_def]
  · simp [cantorRootMoment_im_eq_zero hp0 hp1 n]

private lemma ringInverse_eq_of_mul_eq_one {R : Type*} [Ring R] {x y : R}
    (hxy : x * y = 1) (hyx : y * x = 1) : Ring.inverse x = y := by
  let u : Rˣ := ⟨x, y, hxy, hyx⟩
  exact Ring.inverse_unit u

private lemma resolvent_eq_of_mul_eq_one {A : Type*} [Ring A] [Algebra ℂ A] {T R : A} {z : ℂ}
    (h1 : (algebraMap ℂ A z - T) * R = 1) (h2 : R * (algebraMap ℂ A z - T) = 1) :
    z ∈ resolventSet ℂ T ∧ resolvent T z = R :=
  ⟨Units.isUnit ⟨algebraMap ℂ A z - T, R, h1, h2⟩, ringInverse_eq_of_mul_eq_one h1 h2⟩

private lemma resolvent_mul_right {A : Type*} [Ring A] [Algebra ℂ A] {T : A} {z : ℂ}
    (hz : z ∈ resolventSet ℂ T) :
    (algebraMap ℂ A z - T) * resolvent T z = 1 := by
  rw [spectrum.resolvent_eq hz]
  exact hz.mul_val_inv

private lemma resolvent_mul_left {A : Type*} [Ring A] [Algebra ℂ A] {T : A} {z : ℂ}
    (hz : z ∈ resolventSet ℂ T) :
    resolvent T z * (algebraMap ℂ A z - T) = 1 := by
  rw [spectrum.resolvent_eq hz]
  exact hz.val_inv_mul

private lemma norm_pow_clm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E) (n : ℕ) : ‖T ^ n‖ ≤ ‖T‖ ^ n := by
  cases n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ContinuousLinearMap.opNorm_le_bound 1 zero_le_one fun x ↦ by
      rw [one_apply_eq_self, one_mul]
  | succ k =>
    exact norm_pow_le' T (Nat.succ_pos k)

private lemma hasSum_neumann_resolvent {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (T : E →L[ℂ] E) {z : ℂ} (hz : ‖T‖ < ‖z‖) :
    HasSum (fun n : ℕ ↦ (z ^ (n + 1))⁻¹ • (T ^ n)) (resolvent T z) := by
  have hz_pos : 0 < ‖z‖ := (norm_nonneg T).trans_lt hz
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp hz_pos.ne'
  have hlt : ‖z⁻¹ • T‖ < 1 := by
    rw [norm_smul, norm_inv]
    exact (inv_mul_lt_iff₀ hz_pos).mpr (by simpa using hz)
  have hgeom : HasSum (fun n : ℕ ↦ (z⁻¹ • T) ^ n) (Ring.inverse (1 - z⁻¹ • T)) :=
    hasSum_geom_series_inverse (z⁻¹ • T) hlt
  let u : (E →L[ℂ] E)ˣ := Units.oneSub (z⁻¹ • T) hlt
  have hsub : algebraMap ℂ (E →L[ℂ] E) z - T = z • (u : E →L[ℂ] E) := by
    rw [Algebra.algebraMap_eq_smul_one, Units.val_oneSub, smul_sub, smul_inv_smul₀ hz0]
  have hinv1 : (algebraMap ℂ (E →L[ℂ] E) z - T) * (z⁻¹ • (↑u⁻¹ : E →L[ℂ] E)) = 1 := by
    rw [hsub, smul_mul_smul_comm, mul_inv_cancel₀ hz0, one_smul, u.mul_inv]
  have hinv2 : (z⁻¹ • (↑u⁻¹ : E →L[ℂ] E)) * (algebraMap ℂ (E →L[ℂ] E) z - T) = 1 := by
    rw [hsub, smul_mul_smul_comm, inv_mul_cancel₀ hz0, one_smul, u.inv_mul]
  have hres : resolvent T z = z⁻¹ • Ring.inverse (1 - z⁻¹ • T) := by
    rw [NormedRing.inverse_one_sub (z⁻¹ • T) hlt]
    exact (resolvent_eq_of_mul_eq_one hinv1 hinv2).2
  rw [hres]
  refine (hgeom.const_smul z⁻¹).congr_fun fun n ↦ ?_
  rw [smul_pow, smul_smul, pow_succ', inv_pow, ← mul_inv]

private lemma norm_resolvent_le_inv_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (T : E →L[ℂ] E) {z : ℂ} (hz : ‖T‖ < ‖z‖) :
    ‖resolvent T z‖ ≤ (‖z‖ - ‖T‖)⁻¹ := by
  have hz_pos : 0 < ‖z‖ := (norm_nonneg T).trans_lt hz
  have hr0 : 0 ≤ ‖T‖ / ‖z‖ := div_nonneg (norm_nonneg T) hz_pos.le
  have hr1 : ‖T‖ / ‖z‖ < 1 := (div_lt_one hz_pos).mpr hz
  have hdom : Summable (fun n : ℕ ↦ ‖z‖⁻¹ * (‖T‖ / ‖z‖) ^ n) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left ‖z‖⁻¹
  have hterm : ∀ n : ℕ, ‖(z ^ (n + 1))⁻¹ • (T ^ n)‖ ≤ ‖z‖⁻¹ * (‖T‖ / ‖z‖) ^ n := fun n ↦ by
    rw [norm_smul, norm_inv, norm_pow, pow_succ', mul_inv, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hz_pos.le)
    rw [div_pow, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (norm_pow_clm_le T n) (pow_nonneg hz_pos.le n)
  have hnorm_sum : Summable (fun n : ℕ ↦ ‖(z ^ (n + 1))⁻¹ • (T ^ n)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hdom
  rw [← (hasSum_neumann_resolvent T hz).tsum_eq]
  calc ‖∑' n : ℕ, (z ^ (n + 1))⁻¹ • (T ^ n)‖
      ≤ ∑' n : ℕ, ‖(z ^ (n + 1))⁻¹ • (T ^ n)‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, ‖z‖⁻¹ * (‖T‖ / ‖z‖) ^ n := hnorm_sum.tsum_le_tsum hterm hdom
    _ = ‖z‖⁻¹ * (1 - ‖T‖ / ‖z‖)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
    _ = (‖z‖ - ‖T‖)⁻¹ := by
        have hzne : ‖z‖ ≠ 0 := hz_pos.ne'
        have hsub : ‖z‖ - ‖T‖ ≠ 0 := (sub_pos.mpr hz).ne'
        field_simp

/-- Norm bound `‖cantorRootResolvent p z‖ ≤ (‖z‖ - ‖cantorLimitOp p‖)⁻¹` when
`‖cantorLimitOp p‖ < ‖z‖`. -/
theorem norm_cantorRootResolvent_le {p : ℝ} {z : ℂ} (hz : ‖cantorLimitOp p‖ < ‖z‖) :
    ‖cantorRootResolvent p z‖ ≤ (‖z‖ - ‖cantorLimitOp p‖)⁻¹ := by
  rw [cantorRootResolvent_def]
  calc ‖⟪rootVector p, resolvent (cantorLimitOp p) z (rootVector p)⟫_ℂ‖
      ≤ ‖rootVector p‖ * ‖resolvent (cantorLimitOp p) z (rootVector p)‖ :=
        norm_inner_le_norm _ _
    _ ≤ ‖rootVector p‖ * (‖resolvent (cantorLimitOp p) z‖ * ‖rootVector p‖) :=
        mul_le_mul_of_nonneg_left ((resolvent (cantorLimitOp p) z).le_opNorm _)
          (norm_nonneg _)
    _ = ‖resolvent (cantorLimitOp p) z‖ := by rw [norm_rootVector, one_mul, mul_one]
    _ ≤ (‖z‖ - ‖cantorLimitOp p‖)⁻¹ := norm_resolvent_le_inv_sub (cantorLimitOp p) hz

private lemma norm_div_real_pos {z : ℂ} {c : ℝ} (hc : 0 < c) : ‖z / (c : ℂ)‖ = ‖z‖ / c := by
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le]

private lemma norm_cantorRootResolvent_div_lt_of_pos_le_one {p c : ℝ} (hc0 : 0 < c)
    (hc1 : c ≤ 1) {z : ℂ} (hz : ‖cantorLimitOp p‖ + 1 < ‖z‖) :
    ‖cantorRootResolvent p (z / (c : ℂ))‖ < c := by
  have hK0 : 0 ≤ ‖cantorLimitOp p‖ := norm_nonneg _
  have hcK : c * ‖cantorLimitOp p‖ + 1 < ‖z‖ := by nlinarith
  have hdiv : ‖cantorLimitOp p‖ + 1 / c < ‖z / (c : ℂ)‖ := by
    rw [norm_div_real_pos hc0]
    have h1 : (c * ‖cantorLimitOp p‖ + 1) / c < ‖z‖ / c := div_lt_div_of_pos_right hcK hc0
    have h2 : (c * ‖cantorLimitOp p‖ + 1) / c = ‖cantorLimitOp p‖ + 1 / c := by
      field_simp
    linarith
  have hKc : ‖cantorLimitOp p‖ < ‖z / (c : ℂ)‖ := by
    have : 0 < 1 / c := one_div_pos.mpr hc0
    linarith
  have hsub : 1 / c < ‖z / (c : ℂ)‖ - ‖cantorLimitOp p‖ := by linarith
  calc ‖cantorRootResolvent p (z / (c : ℂ))‖
      ≤ (‖z / (c : ℂ)‖ - ‖cantorLimitOp p‖)⁻¹ := norm_cantorRootResolvent_le hKc
    _ < (1 / c)⁻¹ := inv_strictAnti₀ (one_div_pos.mpr hc0) hsub
    _ = c := by rw [one_div, inv_inv]

/-- For `0 < p < 1` and `‖cantorLimitOp p‖ + 1 < ‖z‖`, `‖m(z / p)‖ < p`. -/
theorem norm_cantorRootResolvent_div_left_lt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {z : ℂ}
    (hz : ‖cantorLimitOp p‖ + 1 < ‖z‖) :
    ‖cantorRootResolvent p (z / (p : ℂ))‖ < p :=
  norm_cantorRootResolvent_div_lt_of_pos_le_one hp0 hp1.le hz

/-- For `0 < p < 1` and `‖cantorLimitOp p‖ + 1 < ‖z‖`, `‖m(z / (1 - p))‖ < 1 - p`. -/
theorem norm_cantorRootResolvent_div_right_lt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {z : ℂ}
    (hz : ‖cantorLimitOp p‖ + 1 < ‖z‖) :
    ‖cantorRootResolvent p (z / ((1 - p : ℝ) : ℂ))‖ < 1 - p :=
  norm_cantorRootResolvent_div_lt_of_pos_le_one (sub_pos.mpr hp1) (by linarith) hz

/-- Nonvanishing of `1 - m(z / p)` for `0 < p < 1` and `‖cantorLimitOp p‖ + 1 < ‖z‖`. -/
theorem one_sub_cantorRootResolvent_div_ne_zero {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {z : ℂ}
    (hz : ‖cantorLimitOp p‖ + 1 < ‖z‖) :
    1 - cantorRootResolvent p (z / (p : ℂ)) ≠ 0 := by
  intro h0
  have heq : cantorRootResolvent p (z / (p : ℂ)) = 1 := (sub_eq_zero.mp h0).symm
  have hlt := norm_cantorRootResolvent_div_left_lt hp0 hp1 hz
  rw [heq, norm_one] at hlt
  linarith

/-- Nonvanishing of `1 - m(z / p) - m(z / (1 - p))` for `0 < p < 1` and
`‖cantorLimitOp p‖ + 1 < ‖z‖`. -/
theorem one_sub_cantorRootResolvent_div_sub_ne_zero {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {z : ℂ}
    (hz : ‖cantorLimitOp p‖ + 1 < ‖z‖) :
    1 - cantorRootResolvent p (z / (p : ℂ)) -
      cantorRootResolvent p (z / ((1 - p : ℝ) : ℂ)) ≠ 0 := by
  intro h0
  have heq : cantorRootResolvent p (z / (p : ℂ)) +
      cantorRootResolvent p (z / ((1 - p : ℝ) : ℂ)) = 1 := by
    linear_combination -h0
  have h1 := norm_cantorRootResolvent_div_left_lt hp0 hp1 hz
  have h2 := norm_cantorRootResolvent_div_right_lt hp0 hp1 hz
  have htri : ‖cantorRootResolvent p (z / (p : ℂ)) +
      cantorRootResolvent p (z / ((1 - p : ℝ) : ℂ))‖ ≤
      ‖cantorRootResolvent p (z / (p : ℂ))‖ +
        ‖cantorRootResolvent p (z / ((1 - p : ℝ) : ℂ))‖ := norm_add_le _ _
  rw [heq, norm_one] at htri
  linarith

private lemma resolvent_smul_eq {A : Type*} [Ring A] [Algebra ℂ A] (T : A) {c : ℂ} (hc : c ≠ 0)
    (z : ℂ) :
    resolvent (c • T) z = c⁻¹ • resolvent T (z / c) := by
  let u : ℂˣ := (Units.mk0 c hc)⁻¹
  have hu : (u : ℂ) = c⁻¹ := rfl
  have hu_inv : (↑u⁻¹ : ℂ) = c := by simp [u]
  have h := @spectrum.units_smul_resolvent ℂ A _ _ _ u (z / c) T
  have hcz : c * (z / c) = z := mul_div_cancel₀ z hc
  simpa only [Units.smul_def, hu, hu_inv, smul_eq_mul, hcz] using h.symm

end DefinitionsAndResolventBounds

section ResolventRenormalization

private lemma rankOne_comp_comp_rankOne {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {v : E} (T : E →L[ℂ] E) :
    (InnerProductSpace.rankOne ℂ v v) ∘L T ∘L (InnerProductSpace.rankOne ℂ v v) =
      ⟪v, T v⟫_ℂ • InnerProductSpace.rankOne ℂ v v := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.rankOne_apply, map_smul,
    smul_apply, smul_smul, mul_comm]

private lemma inner_comp_rankOne_comp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : E) (X Y : E →L[ℂ] E) :
    ⟪v, (X ∘L InnerProductSpace.rankOne ℂ v v ∘L Y) v⟫_ℂ = ⟪v, Y v⟫_ℂ * ⟪v, X v⟫_ℂ := by
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.rankOne_apply, map_smul,
    inner_smul_right]

private lemma sherman_morrison_rankOne {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E) (v : E) {z γ : ℂ} (hz : z ∈ resolventSet ℂ T)
    (hden : 1 - γ * ⟪v, resolvent T z v⟫_ℂ ≠ 0) :
    let R := resolvent T z
    let P := InnerProductSpace.rankOne ℂ v v
    let M := R + (γ / (1 - γ * ⟪v, R v⟫_ℂ)) • (R ∘L P ∘L R)
    (algebraMap ℂ (E →L[ℂ] E) z - (T + γ • P)) ∘L M = 1 ∧
      M ∘L (algebraMap ℂ (E →L[ℂ] E) z - (T + γ • P)) = 1 ∧
      ⟪v, M v⟫_ℂ = ⟪v, R v⟫_ℂ / (1 - γ * ⟪v, R v⟫_ℂ) := by
  intro R P M
  set q : ℂ := ⟪v, R v⟫_ℂ
  set d : ℂ := γ / (1 - γ * q)
  have hZR : (algebraMap ℂ (E →L[ℂ] E) z - T) * R = 1 := resolvent_mul_right hz
  have hRZ : R * (algebraMap ℂ (E →L[ℂ] E) z - T) = 1 := resolvent_mul_left hz
  have hPRP : P * R * P = q • P := rankOne_comp_comp_rankOne R
  have hscalar : d - γ - γ * d * q = 0 := by
    dsimp only [d]
    field_simp
    ring
  have hleft : (algebraMap ℂ (E →L[ℂ] E) z - (T + γ • P)) ∘L M = 1 := by
    change (algebraMap ℂ (E →L[ℂ] E) z - (T + γ • P)) * M = 1
    set Z : E →L[ℂ] E := algebraMap ℂ (E →L[ℂ] E) z - T
    have hM_eq : M = R + d • (R * P * R) := rfl
    have hZ_eq : algebraMap ℂ (E →L[ℂ] E) z - (T + γ • P) = Z - γ • P :=
      sub_add_eq_sub_sub _ _ _
    have ht1 : Z * (R * P * R) = P * R := by
      rw [← mul_assoc, ← mul_assoc, hZR, one_mul]
    have ht2 : P * (R * P * R) = q • (P * R) := by
      calc P * (R * P * R) = (P * R * P) * R := by simp only [mul_assoc]
        _ = (q • P) * R := by rw [hPRP]
        _ = q • (P * R) := smul_mul_assoc q P R
    rw [hZ_eq, hM_eq, sub_mul, mul_add, mul_smul_comm, hZR, ht1, mul_add, smul_mul_assoc,
      smul_mul_assoc, mul_smul_comm, ht2, smul_smul, smul_smul]
    calc (1 : E →L[ℂ] E) + d • (P * R) - (γ • (P * R) + (γ * d * q) • (P * R))
        = 1 + (d - γ - γ * d * q) • (P * R) := by
          rw [sub_smul, sub_smul]
          abel
      _ = 1 := by rw [hscalar, zero_smul, add_zero]
  have hright : M ∘L (algebraMap ℂ (E →L[ℂ] E) z - (T + γ • P)) = 1 := by
    change M * (algebraMap ℂ (E →L[ℂ] E) z - (T + γ • P)) = 1
    set Z : E →L[ℂ] E := algebraMap ℂ (E →L[ℂ] E) z - T
    have hM_eq : M = R + d • (R * P * R) := rfl
    have hZ_eq : algebraMap ℂ (E →L[ℂ] E) z - (T + γ • P) = Z - γ • P :=
      sub_add_eq_sub_sub _ _ _
    have ht1 : (R * P * R) * Z = R * P := by
      rw [mul_assoc (R * P) R Z, hRZ, mul_one]
    have ht2 : (R * P * R) * P = q • (R * P) := by
      calc (R * P * R) * P = R * (P * R * P) := by simp only [mul_assoc]
        _ = R * (q • P) := by rw [hPRP]
        _ = q • (R * P) := mul_smul_comm q R P
    rw [hZ_eq, hM_eq, mul_sub, add_mul, smul_mul_assoc, hRZ, ht1, add_mul, mul_smul_comm,
      smul_mul_assoc, mul_smul_comm, ht2, smul_smul, smul_smul]
    calc (1 : E →L[ℂ] E) + d • (R * P) - (γ • (R * P) + (d * γ * q) • (R * P))
        = 1 + (d - γ - γ * d * q) • (R * P) := by
          rw [show d * γ * q = γ * d * q by ring, sub_smul, sub_smul]
          abel
      _ = 1 := by rw [hscalar, zero_smul, add_zero]
  have hinner : ⟪v, M v⟫_ℂ = q / (1 - γ * q) := by
    dsimp only [M]
    rw [add_apply, smul_apply, inner_add_right, inner_smul_right, inner_comp_rankOne_comp]
    change q + d * (q * q) = q / (1 - γ * q)
    dsimp only [d]
    have hden' : 1 - q * γ ≠ 0 := by rwa [mul_comm]
    field_simp
    ring
  exact ⟨hleft, hright, hinner⟩

private lemma resolvent_unitary_conj {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℂ E₁] [CompleteSpace E₁] [NormedAddCommGroup E₂]
    [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    (U : E₁ ≃ₗᵢ[ℂ] E₂) (T : E₂ →L[ℂ] E₂) {A : E₁ →L[ℂ] E₁}
    (hA : (U : E₁ →L[ℂ] E₂).adjoint ∘L T ∘L (U : E₁ →L[ℂ] E₂) = A)
    {z : ℂ} {A_res : E₁ →L[ℂ] E₁}
    (h1 : (algebraMap ℂ (E₁ →L[ℂ] E₁) z - A) ∘L A_res = 1)
    (h2 : A_res ∘L (algebraMap ℂ (E₁ →L[ℂ] E₁) z - A) = 1) :
    resolvent T z = (U : E₁ →L[ℂ] E₂) ∘L A_res ∘L (U.symm : E₂ →L[ℂ] E₁) := by
  have hadj : (U : E₁ →L[ℂ] E₂).adjoint = (U.symm : E₂ →L[ℂ] E₁) :=
    LinearIsometryEquiv.adjoint_eq_symm U
  have hUAU : (U : E₁ →L[ℂ] E₂) ∘L A ∘L (U.symm : E₂ →L[ℂ] E₁) = T := by
    rw [← hA, hadj]
    refine ContinuousLinearMap.ext fun y ↦ ?_
    simp
  have hZ : algebraMap ℂ (E₂ →L[ℂ] E₂) z - T =
      (U : E₁ →L[ℂ] E₂) ∘L (algebraMap ℂ (E₁ →L[ℂ] E₁) z - A) ∘L (U.symm : E₂ →L[ℂ] E₁) := by
    rw [← hUAU]
    refine ContinuousLinearMap.ext fun y ↦ ?_
    simp [Algebra.algebraMap_eq_smul_one]
  let R : E₂ →L[ℂ] E₂ := (U : E₁ →L[ℂ] E₂) ∘L A_res ∘L (U.symm : E₂ →L[ℂ] E₁)
  have hmul1 : (algebraMap ℂ (E₂ →L[ℂ] E₂) z - T) * R = 1 := by
    change (algebraMap ℂ (E₂ →L[ℂ] E₂) z - T) ∘L R = 1
    rw [hZ]
    refine ContinuousLinearMap.ext fun y ↦ ?_
    dsimp only [R, ContinuousLinearMap.comp_apply]
    change U ((algebraMap ℂ (E₁ →L[ℂ] E₁) z - A) (U.symm (U (A_res (U.symm y))))) = y
    rw [U.symm_apply_apply]
    have h1x := DFunLike.congr_fun h1 (U.symm y)
    simp only [ContinuousLinearMap.comp_apply, one_apply_eq_self] at h1x
    rw [h1x, U.apply_symm_apply]
  have hmul2 : R * (algebraMap ℂ (E₂ →L[ℂ] E₂) z - T) = 1 := by
    change R ∘L (algebraMap ℂ (E₂ →L[ℂ] E₂) z - T) = 1
    rw [hZ]
    refine ContinuousLinearMap.ext fun y ↦ ?_
    dsimp only [R, ContinuousLinearMap.comp_apply]
    change U (A_res (U.symm (U ((algebraMap ℂ (E₁ →L[ℂ] E₁) z - A) (U.symm y))))) = y
    rw [U.symm_apply_apply]
    have h2x := DFunLike.congr_fun h2 (U.symm y)
    simp only [ContinuousLinearMap.comp_apply, one_apply_eq_self] at h2x
    rw [h2x, U.apply_symm_apply]
  exact (resolvent_eq_of_mul_eq_one hmul1 hmul2).2

/-- Nonlinear scalar resolvent renormalization formula for `cantorRootResolvent` on
`‖cantorLimitOp p‖ + 1 < ‖z‖` (`0 < p < 1`). -/
theorem cantorRootResolvent_renorm {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {z : ℂ}
    (hz : ‖cantorLimitOp p‖ + 1 < ‖z‖) :
    cantorRootResolvent p z =
      cantorRootResolvent p (z / (p : ℂ)) /
          (1 - cantorRootResolvent p (z / (p : ℂ))) +
        cantorRootResolvent p (z / ((1 - p : ℝ) : ℂ)) /
          ((1 - cantorRootResolvent p (z / (p : ℂ))) *
            (1 - cantorRootResolvent p (z / (p : ℂ)) -
              cantorRootResolvent p (z / ((1 - p : ℝ) : ℂ)))) := by
  set K : CantorL2 p →L[ℂ] CantorL2 p := cantorLimitOp p
  set φ : CantorL2 p := rootVector p
  set P : CantorL2 p →L[ℂ] CantorL2 p := rootProj p
  set q : ℝ := 1 - p
  have hq0 : 0 < q := sub_pos.mpr hp1
  have hpC : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0.ne'
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  set a : ℂ := cantorRootResolvent p (z / (p : ℂ))
  set m2 : ℂ := cantorRootResolvent p (z / (q : ℂ))
  have ha1 : 1 - a ≠ 0 := one_sub_cantorRootResolvent_div_ne_zero hp0 hp1 hz
  have hab1 : 1 - a - m2 ≠ 0 := one_sub_cantorRootResolvent_div_sub_ne_zero hp0 hp1 hz
  have hKz_p : ‖(p : ℂ) • K‖ < ‖z‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hp0.le]
    have hK0 : 0 ≤ ‖K‖ := norm_nonneg K
    nlinarith
  have hKz_q : ‖(q : ℂ) • K‖ < ‖z‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hq0.le]
    have hK0 : 0 ≤ ‖K‖ := norm_nonneg K
    nlinarith
  have hres_p : z ∈ resolventSet ℂ ((p : ℂ) • K) := spectrum.mem_resolventSet_of_norm_lt hKz_p
  have hres_q : z ∈ resolventSet ℂ ((q : ℂ) • K) := spectrum.mem_resolventSet_of_norm_lt hKz_q
  have hRp_eq : resolvent ((p : ℂ) • K) z = (p : ℂ)⁻¹ • resolvent K (z / (p : ℂ)) :=
    resolvent_smul_eq K hpC z
  have hRq_eq : resolvent ((q : ℂ) • K) z = (q : ℂ)⁻¹ • resolvent K (z / (q : ℂ)) :=
    resolvent_smul_eq K hqC z
  have hRp_inner : ⟪φ, resolvent ((p : ℂ) • K) z φ⟫_ℂ = (p : ℂ)⁻¹ * a := by
    rw [hRp_eq, smul_apply, inner_smul_right]; rfl
  have hRq_inner : ⟪φ, resolvent ((q : ℂ) • K) z φ⟫_ℂ = (q : ℂ)⁻¹ * m2 := by
    rw [hRq_eq, smul_apply, inner_smul_right]; rfl
  -- Step 1: Invert `A_{11} = z I - p K_∞ - p P_φ` via Sherman-Morrison (`eq:7-6`).
  have hden1 : 1 - (p : ℂ) * ⟪φ, resolvent ((p : ℂ) • K) z φ⟫_ℂ ≠ 0 := by
    rw [hRp_inner, mul_inv_cancel_left₀ hpC]; exact ha1
  have hP_def : P = InnerProductSpace.rankOne ℂ φ φ := rootProj_def p
  obtain ⟨hA11_r, hA11_l, hg_eq⟩ := sherman_morrison_rankOne ((p : ℂ) • K) φ hres_p hden1
  set A11 : CantorL2 p →L[ℂ] CantorL2 p :=
    algebraMap ℂ (CantorL2 p →L[ℂ] CantorL2 p) z - ((p : ℂ) • K + (p : ℂ) • P)
  set A11_inv : CantorL2 p →L[ℂ] CantorL2 p :=
    resolvent ((p : ℂ) • K) z +
      ((p : ℂ) / (1 - (p : ℂ) * ⟪φ, resolvent ((p : ℂ) • K) z φ⟫_ℂ)) •
        (resolvent ((p : ℂ) • K) z ∘L InnerProductSpace.rankOne ℂ φ φ ∘L
          resolvent ((p : ℂ) • K) z)
  have hA11_r' : A11 ∘L A11_inv = 1 := by simpa only [A11, A11_inv, hP_def] using hA11_r
  have hA11_l' : A11_inv ∘L A11 = 1 := by simpa only [A11, A11_inv, hP_def] using hA11_l
  set gp : ℂ := ⟪φ, A11_inv φ⟫_ℂ
  have hpgp : (p : ℂ) * gp = a / (1 - a) := by
    rw [hg_eq, hRp_inner, mul_inv_cancel_left₀ hpC]
    field_simp
  -- Step 2: Schur complement `S = A_{22} - B A_{11}⁻¹ B` and Sherman-Morrison (`eq:7-7`).
  set cR : ℝ := Real.sqrt (p * q)
  set B : CantorL2 p →L[ℂ] CantorL2 p := -((cR : ℂ) • P)
  set A22 : CantorL2 p →L[ℂ] CantorL2 p :=
    algebraMap ℂ (CantorL2 p →L[ℂ] CantorL2 p) z - ((q : ℂ) • K + (q : ℂ) • P)
  set β : ℂ := (q : ℂ) * (1 + (p : ℂ) * gp)
  have hc_sq : (cR : ℂ) * (cR : ℂ) = (p : ℂ) * (q : ℂ) := by
    have hsqR : cR * cR = p * q := Real.mul_self_sqrt (mul_nonneg hp0.le hq0.le)
    exact_mod_cast hsqR
  have hBA11B : B ∘L A11_inv ∘L B = ((p : ℂ) * (q : ℂ) * gp) • P := by
    have hPAP : P ∘L A11_inv ∘L P = gp • P := by
      rw [hP_def]; exact rankOne_comp_comp_rankOne A11_inv
    have hB : B ∘L A11_inv ∘L B = ((cR : ℂ) * (cR : ℂ)) • (P ∘L A11_inv ∘L P) := by
      refine ContinuousLinearMap.ext fun x ↦ ?_
      simp only [B, ContinuousLinearMap.comp_apply, neg_apply, map_neg, smul_neg, neg_neg,
        smul_apply, map_smul, smul_smul]
    rw [hB, hPAP, hc_sq, smul_smul]
  have hSchur_eq : ContinuousLinearMap.opSchurComplement11 A11_inv B B A22 =
      algebraMap ℂ (CantorL2 p →L[ℂ] CantorL2 p) z - ((q : ℂ) • K + β • P) := by
    rw [ContinuousLinearMap.opSchurComplement11_def, hBA11B]
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp only [A22, β, sub_apply, add_apply, smul_apply]
    rw [show ((q : ℂ) * (1 + (p : ℂ) * gp)) • P x =
        (q : ℂ) • P x + ((p : ℂ) * (q : ℂ) * gp) • P x by
      rw [← add_smul]; congr 1; ring]
    abel
  have h1_pgp : 1 + (p : ℂ) * gp = (1 - a)⁻¹ := by
    rw [hpgp]
    field_simp
    ring
  have hden2 : 1 - β * ⟪φ, resolvent ((q : ℂ) • K) z φ⟫_ℂ ≠ 0 := by
    rw [hRq_inner]
    have hβq : β * ((q : ℂ)⁻¹ * m2) = m2 / (1 - a) := by
      dsimp only [β]
      rw [h1_pgp]
      field_simp
    rw [hβq]
    intro h0
    apply hab1
    have hclear : (1 - a) * (1 - m2 / (1 - a)) = 0 := by rw [h0, mul_zero]
    have hexp : (1 - a) * (1 - m2 / (1 - a)) = 1 - a - m2 := by field_simp
    rwa [hexp] at hclear
  obtain ⟨hS_r, hS_l, hs_eq⟩ := sherman_morrison_rankOne ((q : ℂ) • K) φ hres_q hden2
  set S_inv : CantorL2 p →L[ℂ] CantorL2 p :=
    resolvent ((q : ℂ) • K) z +
      (β / (1 - β * ⟪φ, resolvent ((q : ℂ) • K) z φ⟫_ℂ)) •
        (resolvent ((q : ℂ) • K) z ∘L InnerProductSpace.rankOne ℂ φ φ ∘L
          resolvent ((q : ℂ) • K) z)
  have hS_r' : ContinuousLinearMap.opSchurComplement11 A11_inv B B A22 ∘L S_inv = 1 := by
    rw [hSchur_eq]; simpa only [S_inv, hP_def] using hS_r
  have hS_l' : S_inv ∘L ContinuousLinearMap.opSchurComplement11 A11_inv B B A22 = 1 := by
    rw [hSchur_eq]; simpa only [S_inv, hP_def] using hS_l
  set sVal : ℂ := ⟪φ, S_inv φ⟫_ℂ
  have hqs : (q : ℂ) * sVal = m2 * (1 - a) / (1 - a - m2) := by
    rw [hs_eq, hRq_inner]
    dsimp only [β]
    rw [h1_pgp]
    field_simp
  -- Step 3: Invert `z I - A` via `opSchurInv11` and pair against `b` (`eq:7-8`).
  set A : WithLp 2 (CantorL2 p × CantorL2 p) →L[ℂ] WithLp 2 (CantorL2 p × CantorL2 p) :=
    ContinuousLinearMap.blockOp ((p : ℂ) • K + (p : ℂ) • P) ((cR : ℂ) • P)
      ((cR : ℂ) • P) ((q : ℂ) • K + (q : ℂ) • P)
  have hconjA : (cantorBranchUnitary hp0 hp1 :
      WithLp 2 (CantorL2 p × CantorL2 p) →L[ℂ] CantorL2 p).adjoint ∘L K ∘L
      (cantorBranchUnitary hp0 hp1 :
        WithLp 2 (CantorL2 p × CantorL2 p) →L[ℂ] CantorL2 p) = A :=
    cantorBranchUnitary_conj_cantorLimitOp hp0 hp1
  have hzSubA : algebraMap ℂ _ z - A = ContinuousLinearMap.blockOp A11 B B A22 := by
    refine ContinuousLinearMap.ext fun x ↦ WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · simp only [A, A11, B, Algebra.algebraMap_eq_smul_one, sub_apply, smul_apply,
        one_apply_eq_self, ContinuousLinearMap.blockOp_apply, WithLp.ofLp_fst, WithLp.sub_fst,
        WithLp.smul_fst, WithLp.toLp_fst, add_apply, neg_apply]
      abel
    · simp only [A, A22, B, Algebra.algebraMap_eq_smul_one, sub_apply, smul_apply,
        one_apply_eq_self, ContinuousLinearMap.blockOp_apply, WithLp.ofLp_snd, WithLp.sub_snd,
        WithLp.smul_snd, WithLp.toLp_snd, add_apply, neg_apply]
      abel
  set A_res := ContinuousLinearMap.opSchurInv11 A11_inv B B S_inv
  have hA_res_r : (algebraMap ℂ _ z - A) ∘L A_res = 1 := by
    rw [hzSubA]; exact ContinuousLinearMap.blockOp_comp_opSchurInv11 hA11_r' hS_r'
  have hA_res_l : A_res ∘L (algebraMap ℂ _ z - A) = 1 := by
    rw [hzSubA]; exact ContinuousLinearMap.opSchurInv11_comp_blockOp hA11_l' hS_l'
  have hresK : resolvent K z =
      (cantorBranchUnitary hp0 hp1 :
        WithLp 2 (CantorL2 p × CantorL2 p) →L[ℂ] CantorL2 p) ∘L A_res ∘L
        ((cantorBranchUnitary hp0 hp1).symm :
          CantorL2 p →L[ℂ] WithLp 2 (CantorL2 p × CantorL2 p)) :=
    resolvent_unitary_conj (cantorBranchUnitary hp0 hp1) K hconjA hA_res_r hA_res_l
  have hm_eq_b : cantorRootResolvent p z =
      ⟪cantorRootSplitVec p, A_res (cantorRootSplitVec p)⟫_ℂ := by
    rw [cantorRootResolvent_def]
    change ⟪φ, resolvent K z φ⟫_ℂ = _
    rw [hresK, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    change ⟪rootVector p, cantorBranchUnitary hp0 hp1
      (A_res ((cantorBranchUnitary hp0 hp1).symm (rootVector p)))⟫_ℂ = _
    rw [cantorBranchUnitary_symm_rootVector hp0 hp1]
    have hiso := (cantorBranchUnitary hp0 hp1).inner_map_map (cantorRootSplitVec p)
      (A_res (cantorRootSplitVec p))
    rw [cantorBranchUnitary_cantorRootSplitVec hp0 hp1] at hiso
    exact hiso
  -- Evaluate `⟪b, opSchurInv11 A11_inv B B S_inv b⟫_ℂ`.
  have hsqrt_mul : (Real.sqrt p : ℂ) * (Real.sqrt q : ℂ) = (cR : ℂ) := by
    exact_mod_cast (Real.sqrt_mul hp0.le q).symm
  have hsqrt_p : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hp0.le
  have hsqrt_q : (Real.sqrt q : ℂ) * (Real.sqrt q : ℂ) = (q : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hq0.le
  have h11 : ⟪φ, (A11_inv ∘L B ∘L S_inv ∘L B ∘L A11_inv) φ⟫_ℂ =
      (p : ℂ) * (q : ℂ) * sVal * gp * gp := by
    have hBSB : B ∘L S_inv ∘L B = ((p : ℂ) * (q : ℂ) * sVal) • P := by
      have hPSP : P ∘L S_inv ∘L P = sVal • P := by
        rw [hP_def]; exact rankOne_comp_comp_rankOne S_inv
      have hB : B ∘L S_inv ∘L B = ((cR : ℂ) * (cR : ℂ)) • (P ∘L S_inv ∘L P) := by
        refine ContinuousLinearMap.ext fun x ↦ ?_
        simp only [B, ContinuousLinearMap.comp_apply, neg_apply, map_neg, smul_neg, neg_neg,
          smul_apply, map_smul, smul_smul]
      rw [hB, hPSP, hc_sq, smul_smul]
    have hassoc : A11_inv ∘L B ∘L S_inv ∘L B ∘L A11_inv =
        A11_inv ∘L (B ∘L S_inv ∘L B) ∘L A11_inv := by
      refine ContinuousLinearMap.ext fun x ↦ ?_; simp
    rw [hassoc, hBSB]
    have hsmul : A11_inv ∘L (((p : ℂ) * (q : ℂ) * sVal) • P) ∘L A11_inv =
        ((p : ℂ) * (q : ℂ) * sVal) • (A11_inv ∘L P ∘L A11_inv) := by
      refine ContinuousLinearMap.ext fun x ↦ ?_; simp
    rw [hsmul, smul_apply, inner_smul_right, hP_def, inner_comp_rankOne_comp]
    change ((p : ℂ) * (q : ℂ) * sVal) * (gp * gp) = _
    ring
  have h12 : ⟪φ, (-(A11_inv ∘L B ∘L S_inv)) φ⟫_ℂ = (cR : ℂ) * sVal * gp := by
    have heq : -(A11_inv ∘L B ∘L S_inv) = (cR : ℂ) • (A11_inv ∘L P ∘L S_inv) := by
      refine ContinuousLinearMap.ext fun x ↦ ?_
      simp only [B, ContinuousLinearMap.comp_apply, neg_apply, map_neg, neg_neg, smul_apply,
        map_smul]
    rw [heq, smul_apply, inner_smul_right, hP_def, inner_comp_rankOne_comp]
    change (cR : ℂ) * (sVal * gp) = _
    ring
  have h21 : ⟪φ, (-(S_inv ∘L B ∘L A11_inv)) φ⟫_ℂ = (cR : ℂ) * gp * sVal := by
    have heq : -(S_inv ∘L B ∘L A11_inv) = (cR : ℂ) • (S_inv ∘L P ∘L A11_inv) := by
      refine ContinuousLinearMap.ext fun x ↦ ?_
      simp only [B, ContinuousLinearMap.comp_apply, neg_apply, map_neg, neg_neg, smul_apply,
        map_smul]
    rw [heq, smul_apply, inner_smul_right, hP_def, inner_comp_rankOne_comp]
    change (cR : ℂ) * (gp * sVal) = _
    ring
  have heq78 : cantorRootResolvent p z =
      (p : ℂ) * gp + (q : ℂ) * sVal * (1 + (p : ℂ) * gp) ^ 2 := by
    rw [hm_eq_b]
    dsimp only [A_res]
    rw [ContinuousLinearMap.opSchurInv11_def, ContinuousLinearMap.blockOp_apply,
      WithLp.prod_inner_apply]
    simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, cantorRootSplitVec_fst, cantorRootSplitVec_snd,
      map_smul, add_apply, inner_add_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal]
    dsimp only [φ] at h11 h12 h21
    rw [h11, h12, h21]
    change (Real.sqrt p : ℂ) * ((Real.sqrt p : ℂ) * gp +
        (Real.sqrt p : ℂ) * ((p : ℂ) * (q : ℂ) * sVal * gp * gp)) +
      (Real.sqrt q : ℂ) * ((Real.sqrt p : ℂ) * ((cR : ℂ) * sVal * gp)) +
      ((Real.sqrt p : ℂ) * ((Real.sqrt q : ℂ) * ((cR : ℂ) * gp * sVal)) +
        (Real.sqrt q : ℂ) * ((Real.sqrt q : ℂ) * sVal)) = _
    calc (Real.sqrt p : ℂ) * ((Real.sqrt p : ℂ) * gp +
            (Real.sqrt p : ℂ) * ((p : ℂ) * (q : ℂ) * sVal * gp * gp)) +
          (Real.sqrt q : ℂ) * ((Real.sqrt p : ℂ) * ((cR : ℂ) * sVal * gp)) +
          ((Real.sqrt p : ℂ) * ((Real.sqrt q : ℂ) * ((cR : ℂ) * gp * sVal)) +
            (Real.sqrt q : ℂ) * ((Real.sqrt q : ℂ) * sVal))
        = ((Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)) * gp +
            ((Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)) * ((p : ℂ) * (q : ℂ) * sVal * gp ^ 2) +
            (((Real.sqrt p : ℂ) * (Real.sqrt q : ℂ)) * (cR : ℂ)) * (2 * sVal * gp) +
            ((Real.sqrt q : ℂ) * (Real.sqrt q : ℂ)) * sVal := by ring
      _ = (p : ℂ) * gp + (q : ℂ) * sVal * (1 + (p : ℂ) * gp) ^ 2 := by
          rw [hsqrt_p, hsqrt_q, hsqrt_mul, hc_sq]; ring
  rw [heq78, hpgp, hqs]
  have hgp_sub : 1 + a / (1 - a) = (1 - a)⁻¹ := by field_simp; ring
  rw [hgp_sub]
  change a / (1 - a) + m2 * (1 - a) / (1 - a - m2) * (1 - a)⁻¹ ^ 2 =
    a / (1 - a) + m2 / ((1 - a) * (1 - a - m2))
  field_simp

end ResolventRenormalization

section MomentsAndPolynomialRecurrence

/-- Neumann moment expansion `m(z) = ∑_{n=0}^∞ μ_n / z^{n + 1}` for `‖cantorLimitOp p‖ < ‖z‖`. -/
theorem hasSum_cantorRootResolvent {p : ℝ} {z : ℂ} (hz : ‖cantorLimitOp p‖ < ‖z‖) :
    HasSum (fun n : ℕ ↦ cantorRootMoment p n / z ^ (n + 1)) (cantorRootResolvent p z) := by
  have hop := hasSum_neumann_resolvent (cantorLimitOp p) hz
  have happ : HasSum (fun n : ℕ ↦ (z ^ (n + 1))⁻¹ • ((cantorLimitOp p) ^ n) (rootVector p))
      (resolvent (cantorLimitOp p) z (rootVector p)) :=
    ((ContinuousLinearMap.apply ℂ (CantorL2 p) (rootVector p)).hasSum hop).congr_fun fun n ↦ rfl
  let L : CantorL2 p →L[ℂ] ℂ := innerSL ℂ (rootVector p)
  have hinner := L.hasSum happ
  rw [cantorRootResolvent_def]
  refine hinner.congr_fun fun n ↦ ?_
  simp only [L, innerSL_apply_apply, inner_smul_right, cantorRootMoment_def, div_eq_inv_mul]

/-- Evaluation of a polynomial `P ∈ ℚ[p][X_0, ..., X_{n - 1}]` (represented as
`MvPolynomial (Fin n) (Polynomial ℚ)`) at parameter `p : ℝ` and tuple `x : Fin n → ℂ`. -/
noncomputable def evalRatPolyMv {n : ℕ} (P : MvPolynomial (Fin n) (Polynomial ℚ))
    (p : ℝ) (x : Fin n → ℂ) : ℂ :=
  MvPolynomial.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ ℂ) (p : ℂ)) x P

/-- Definitional formula for `evalRatPolyMv`. -/
lemma evalRatPolyMv_def {n : ℕ} (P : MvPolynomial (Fin n) (Polynomial ℚ))
    (p : ℝ) (x : Fin n → ℂ) :
    evalRatPolyMv P p x =
      MvPolynomial.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ ℂ) (p : ℂ)) x P := by rfl

/-- Real-valued evaluation of `P ∈ ℚ[p][X_0, ..., X_{n - 1}]` at `p : ℝ` and `x : Fin n → ℝ`. -/
noncomputable def evalRatPolyMvReal {n : ℕ} (P : MvPolynomial (Fin n) (Polynomial ℚ))
    (p : ℝ) (x : Fin n → ℝ) : ℝ :=
  MvPolynomial.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ ℝ) p) x P

/-- Definitional formula for `evalRatPolyMvReal`. -/
lemma evalRatPolyMvReal_def {n : ℕ} (P : MvPolynomial (Fin n) (Polynomial ℚ))
    (p : ℝ) (x : Fin n → ℝ) :
    evalRatPolyMvReal P p x =
      MvPolynomial.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ ℝ) p) x P := by rfl

/-- Compatibility `(evalRatPolyMvReal P p x : ℂ) = evalRatPolyMv P p (fun i ↦ (x i : ℂ))`. -/
theorem ofReal_evalRatPolyMvReal {n : ℕ} (P : MvPolynomial (Fin n) (Polynomial ℚ))
    (p : ℝ) (x : Fin n → ℝ) :
    (evalRatPolyMvReal P p x : ℂ) = evalRatPolyMv P p (fun i ↦ (x i : ℂ)) := by
  rw [evalRatPolyMvReal_def, evalRatPolyMv_def]
  let f1 : MvPolynomial (Fin n) (Polynomial ℚ) →+* ℂ :=
    Complex.ofRealHom.comp (MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom (algebraMap ℚ ℝ) p) x)
  let f2 : MvPolynomial (Fin n) (Polynomial ℚ) →+* ℂ :=
    MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom (algebraMap ℚ ℂ) (p : ℂ))
      (fun i ↦ (x i : ℂ))
  have hhom : f1 = f2 := by
    apply MvPolynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · ext r; simp [f1, f2]
      · simp [f1, f2]
    · intro i; simp [f1, f2]
  exact DFunLike.congr_fun hhom P

/-- Universal recurrence polynomial `P_n ∈ ℚ[p][X_0, ..., X_{n - 1}]` determining the `n`-th
rooted moment `μ_n` from `μ_0, ..., μ_{n - 1}` via `(1 - p^{n+1} - (1 - p)^{n+1}) μ_n = P_n`. -/
noncomputable def cantorMomentRecurrencePoly (n : ℕ) : MvPolynomial (Fin n) (Polynomial ℚ) :=
  let α : Fin n → MvPolynomial (Fin n) (Polynomial ℚ) := fun i ↦
    MvPolynomial.C (Polynomial.X ^ (i.1 + 1)) * MvPolynomial.X i
  let β : Fin n → MvPolynomial (Fin n) (Polynomial ℚ) := fun i ↦
    MvPolynomial.C ((1 - Polynomial.X) ^ (i.1 + 1)) * MvPolynomial.X i
  let μ : Fin n → MvPolynomial (Fin n) (Polynomial ℚ) := fun i ↦ MvPolynomial.X i
  let conv2 (F G : Fin n → MvPolynomial (Fin n) (Polynomial ℚ)) :
      MvPolynomial (Fin n) (Polynomial ℚ) :=
    ∑ i : Fin n, F i * G ⟨n - 1 - i.1, by omega⟩
  let conv3 (F G H : Fin n → MvPolynomial (Fin n) (Polynomial ℚ)) :
      MvPolynomial (Fin n) (Polynomial ℚ) :=
    ∑ k : Fin n,
      (∑ i : Fin k.1, F ⟨i.1, by omega⟩ * G ⟨k.1 - 1 - i.1, by omega⟩) *
        H ⟨n - 1 - k.1, by omega⟩
  2 * conv2 α μ + conv2 β μ - conv2 α α - conv2 α β - conv3 α α μ - conv3 α β μ

private def shiftedCauchy (f g : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ Finset.range n, f i * g (n - 1 - i)

private lemma summable_shiftedCauchy_pow {f g : ℕ → ℂ} {w : ℝ} (hw : 0 ≤ w)
    (hf : Summable (fun n : ℕ ↦ ‖f n‖ * w ^ (n + 1)))
    (hg : Summable (fun n : ℕ ↦ ‖g n‖ * w ^ (n + 1))) :
    Summable (fun n : ℕ ↦ ‖shiftedCauchy f g n‖ * w ^ (n + 1)) := by
  rw [← summable_nat_add_iff 1]
  have hprod := summable_norm_sum_mul_range_of_summable_norm
    (f := fun n ↦ ‖f n‖ * w ^ (n + 1)) (g := fun n ↦ ‖g n‖ * w ^ (n + 1))
    (by simpa [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hw _))] using hf)
    (by simpa [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hw _))] using hg)
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hw _))
    (fun m ↦ ?_) hprod
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range (m + 1),
      (‖f k‖ * w ^ (k + 1)) * (‖g (m - k)‖ * w ^ (m - k + 1)) :=
    Finset.sum_nonneg fun k _ ↦
      mul_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hw _))
        (mul_nonneg (norm_nonneg _) (pow_nonneg hw _))
  rw [Real.norm_of_nonneg hsum_nonneg]
  calc ‖shiftedCauchy f g (m + 1)‖ * w ^ (m + 1 + 1)
      = ‖∑ k ∈ Finset.range (m + 1), f k * g (m - k)‖ * w ^ (m + 2) := by
          simp [shiftedCauchy]
    _ ≤ (∑ k ∈ Finset.range (m + 1), ‖f k * g (m - k)‖) * w ^ (m + 2) :=
          mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hw _)
    _ = ∑ k ∈ Finset.range (m + 1),
          (‖f k‖ * w ^ (k + 1)) * (‖g (m - k)‖ * w ^ (m - k + 1)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hexp : (k + 1) + (m - k + 1) = m + 2 := by omega
          rw [norm_mul, ← hexp, pow_add]
          ring

private lemma hasSum_shiftedCauchy_pow {f g : ℕ → ℂ} {w : ℝ} (hw : 0 ≤ w) {sf sg : ℂ}
    (hf_norm : Summable (fun n : ℕ ↦ ‖f n‖ * w ^ (n + 1)))
    (hg_norm : Summable (fun n : ℕ ↦ ‖g n‖ * w ^ (n + 1)))
    (hf : HasSum (fun n : ℕ ↦ f n * (w : ℂ) ^ (n + 1)) sf)
    (hg : HasSum (fun n : ℕ ↦ g n * (w : ℂ) ^ (n + 1)) sg) :
    HasSum (fun n : ℕ ↦ shiftedCauchy f g n * (w : ℂ) ^ (n + 1)) (sf * sg) := by
  have hFn : Summable (fun n : ℕ ↦ ‖f n * (w : ℂ) ^ (n + 1)‖) := by
    refine hf_norm.congr fun n ↦ ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hw]
  have hGn : Summable (fun n : ℕ ↦ ‖g n * (w : ℂ) ^ (n + 1)‖) := by
    refine hg_norm.congr fun n ↦ ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hw]
  have hcauchy := hasSum_sum_range_mul_of_summable_norm hFn hGn
  rw [hf.tsum_eq, hg.tsum_eq] at hcauchy
  have hshift : HasSum (fun m : ℕ ↦ shiftedCauchy f g (m + 1) * (w : ℂ) ^ (m + 1 + 1))
      (sf * sg) := by
    refine hcauchy.congr_fun fun m ↦ ?_
    simp only [shiftedCauchy, Nat.add_sub_cancel, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hexp : (k + 1) + (m - k + 1) = m + 1 + 1 := by omega
    rw [← hexp, pow_add]
    ring
  rw [← hasSum_nat_add_iff' 1]
  simpa [shiftedCauchy] using hshift

private lemma coeff_eq_zero_of_hasSum_zero {c : ℕ → ℂ} {w₀ : ℝ} (hw₀ : 0 < w₀)
    (hs : Summable (fun n : ℕ ↦ ‖c n‖ * w₀ ^ (n + 1)))
    (hzero : ∀ w : ℝ, 0 < w → w < w₀ → HasSum (fun n : ℕ ↦ c n * (w : ℂ) ^ (n + 1)) 0) :
    ∀ n : ℕ, c n = 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    have hbound : ∀ w : ℝ, 0 < w → w < w₀ →
        ‖c N‖ ≤ (w / w₀ ^ (N + 2)) *
          (∑' k : ℕ, ‖c (k + 1 + N)‖ * w₀ ^ (k + 1 + N + 1)) := by
      intro w hw0 hww0
      have hpre : ∑ m ∈ Finset.range N, c m * (w : ℂ) ^ (m + 1) = 0 :=
        Finset.sum_eq_zero fun m hm ↦ by rw [ih m (Finset.mem_range.mp hm), zero_mul]
      have h1 : HasSum (fun k : ℕ ↦ c (k + N) * (w : ℂ) ^ (k + N + 1)) 0 := by
        simpa [hpre] using (hasSum_nat_add_iff' N).mpr (hzero w hw0 hww0)
      have h2 : HasSum (fun k : ℕ ↦ c (k + 1 + N) * (w : ℂ) ^ (k + 1 + N + 1))
          (-(c N * (w : ℂ) ^ (N + 1))) := by
        have hstep := (hasSum_nat_add_iff' 1).mpr h1
        simpa [Finset.sum_range_one, Nat.add_assoc, Nat.add_comm 1 N] using hstep
      have hsN : Summable (fun k : ℕ ↦ ‖c (k + 1 + N)‖ * w₀ ^ (k + 1 + N + 1)) := by
        refine ((summable_nat_add_iff (N + 1)).mpr hs).congr fun k ↦ ?_
        have hk : k + (N + 1) = k + 1 + N := by omega
        rw [hk]
      have hterm_le : ∀ k : ℕ, ‖c (k + 1 + N) * (w : ℂ) ^ (k + 1 + N + 1)‖ ≤
          (w ^ (N + 2) / w₀ ^ (N + 2)) * (‖c (k + 1 + N)‖ * w₀ ^ (k + 1 + N + 1)) := fun k ↦ by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hw0.le]
        have hwk : w ^ k ≤ w₀ ^ k := pow_le_pow_left₀ hw0.le hww0.le k
        have hw0_pos : 0 < w₀ ^ (N + 2) := pow_pos hw₀ (N + 2)
        have hexp1 : w ^ (k + 1 + N + 1) = w ^ (N + 2) * w ^ k := by
          rw [← pow_add]; congr 1; omega
        have hexp2 : (w ^ (N + 2) / w₀ ^ (N + 2)) * w₀ ^ (k + 1 + N + 1) =
            w ^ (N + 2) * w₀ ^ k := by
          have hkexp : w₀ ^ (k + 1 + N + 1) = w₀ ^ (N + 2) * w₀ ^ k := by
            rw [← pow_add]; congr 1; omega
          have hne0 : w₀ ^ (N + 2) ≠ 0 := hw0_pos.ne'
          rw [hkexp]
          field_simp
        calc ‖c (k + 1 + N)‖ * w ^ (k + 1 + N + 1)
            = ‖c (k + 1 + N)‖ * (w ^ (N + 2) * w ^ k) := by rw [hexp1]
          _ ≤ ‖c (k + 1 + N)‖ * (w ^ (N + 2) * w₀ ^ k) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hwk (pow_nonneg hw0.le _)) (norm_nonneg _)
          _ = (w ^ (N + 2) / w₀ ^ (N + 2)) * (‖c (k + 1 + N)‖ * w₀ ^ (k + 1 + N + 1)) := by
              rw [← hexp2]; ring
      have hdom : Summable (fun k : ℕ ↦ (w ^ (N + 2) / w₀ ^ (N + 2)) *
          (‖c (k + 1 + N)‖ * w₀ ^ (k + 1 + N + 1))) := hsN.mul_left _
      have hnorm_sum : Summable (fun k : ℕ ↦ ‖c (k + 1 + N) * (w : ℂ) ^ (k + 1 + N + 1)‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hdom
      have hnorm_eq : ‖-(c N * (w : ℂ) ^ (N + 1))‖ = ‖c N‖ * w ^ (N + 1) := by
        rw [norm_neg, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hw0.le]
      have hineq : ‖c N‖ * w ^ (N + 1) ≤ (w ^ (N + 2) / w₀ ^ (N + 2)) *
          (∑' k : ℕ, ‖c (k + 1 + N)‖ * w₀ ^ (k + 1 + N + 1)) := by
        rw [← hnorm_eq, ← h2.tsum_eq]
        calc ‖∑' k : ℕ, c (k + 1 + N) * (w : ℂ) ^ (k + 1 + N + 1)‖
            ≤ ∑' k : ℕ, ‖c (k + 1 + N) * (w : ℂ) ^ (k + 1 + N + 1)‖ :=
              norm_tsum_le_tsum_norm hnorm_sum
          _ ≤ ∑' k : ℕ, (w ^ (N + 2) / w₀ ^ (N + 2)) *
              (‖c (k + 1 + N)‖ * w₀ ^ (k + 1 + N + 1)) := hnorm_sum.tsum_le_tsum hterm_le hdom
          _ = (w ^ (N + 2) / w₀ ^ (N + 2)) *
              (∑' k : ℕ, ‖c (k + 1 + N)‖ * w₀ ^ (k + 1 + N + 1)) := tsum_mul_left
      have hwN_pos : 0 < w ^ (N + 1) := pow_pos hw0 (N + 1)
      refine le_of_mul_le_mul_right ?_ hwN_pos
      calc ‖c N‖ * w ^ (N + 1)
          ≤ (w ^ (N + 2) / w₀ ^ (N + 2)) *
              (∑' k : ℕ, ‖c (k + 1 + N)‖ * w₀ ^ (k + 1 + N + 1)) := hineq
        _ = ((w / w₀ ^ (N + 2)) *
              (∑' k : ℕ, ‖c (k + 1 + N)‖ * w₀ ^ (k + 1 + N + 1))) * w ^ (N + 1) := by
            rw [pow_succ]; ring
    by_contra hc_ne
    have hc_pos : 0 < ‖c N‖ := norm_pos_iff.mpr hc_ne
    set S : ℝ := ∑' k : ℕ, ‖c (k + 1 + N)‖ * w₀ ^ (k + 1 + N + 1)
    have hS_nonneg : 0 ≤ S :=
      tsum_nonneg fun k ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hw₀.le _)
    have hw0_pow : 0 < w₀ ^ (N + 2) := pow_pos hw₀ (N + 2)
    set w : ℝ := min (w₀ / 2) (‖c N‖ * w₀ ^ (N + 2) / (2 * (S + 1)))
    have hw_pos : 0 < w := lt_min (by positivity) (by positivity)
    have hw_lt : w < w₀ := (min_le_left _ _).trans_lt (by linarith)
    have hle := hbound w hw_pos hw_lt
    have hw_le2 : w ≤ ‖c N‖ * w₀ ^ (N + 2) / (2 * (S + 1)) := min_le_right _ _
    have hS1_pos : 0 < S + 1 := by linarith
    have hstrict : (w / w₀ ^ (N + 2)) * S < ‖c N‖ := by
      calc (w / w₀ ^ (N + 2)) * S
          ≤ (w / w₀ ^ (N + 2)) * (S + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hw_pos.le hw0_pow.le)
        _ ≤ ((‖c N‖ * w₀ ^ (N + 2) / (2 * (S + 1))) / w₀ ^ (N + 2)) * (S + 1) :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right hw_le2 hw0_pow.le) hS1_pos.le
        _ = ‖c N‖ / 2 := by
            have h1 : w₀ ^ (N + 2) ≠ 0 := hw0_pow.ne'
            have h2 : S + 1 ≠ 0 := hS1_pos.ne'
            field_simp
        _ < ‖c N‖ := by linarith
    linarith

private lemma evalRatPolyMv_cantorMomentRecurrencePoly (n : ℕ) (p : ℝ) (μ : ℕ → ℂ) :
    evalRatPolyMv (cantorMomentRecurrencePoly n) p (fun i : Fin n ↦ μ i.1) =
      2 * shiftedCauchy (fun k ↦ (p : ℂ) ^ (k + 1) * μ k) μ n +
        shiftedCauchy (fun k ↦ ((1 - p : ℝ) : ℂ) ^ (k + 1) * μ k) μ n -
        shiftedCauchy (fun k ↦ (p : ℂ) ^ (k + 1) * μ k)
          (fun k ↦ (p : ℂ) ^ (k + 1) * μ k) n -
        shiftedCauchy (fun k ↦ (p : ℂ) ^ (k + 1) * μ k)
          (fun k ↦ ((1 - p : ℝ) : ℂ) ^ (k + 1) * μ k) n -
        shiftedCauchy (shiftedCauchy (fun k ↦ (p : ℂ) ^ (k + 1) * μ k)
          (fun k ↦ (p : ℂ) ^ (k + 1) * μ k)) μ n -
        shiftedCauchy (shiftedCauchy (fun k ↦ (p : ℂ) ^ (k + 1) * μ k)
          (fun k ↦ ((1 - p : ℝ) : ℂ) ^ (k + 1) * μ k)) μ n := by
  set α : ℕ → ℂ := fun k ↦ (p : ℂ) ^ (k + 1) * μ k
  set β : ℕ → ℂ := fun k ↦ ((1 - p : ℝ) : ℂ) ^ (k + 1) * μ k
  rw [evalRatPolyMv_def, ← MvPolynomial.coe_eval₂Hom, cantorMomentRecurrencePoly]
  simp only [map_sub, map_add, map_mul, map_ofNat, map_sum, map_pow, map_one,
    MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_X]
  have h1m : (1 - (p : ℂ)) = ((1 - p : ℝ) : ℂ) := by push_cast; rfl
  simp_rw [h1m]
  have h2 (f g : ℕ → ℂ) :
      (∑ i : Fin n, f i.1 * g (n - 1 - i.1)) = shiftedCauchy f g n :=
    Fin.sum_univ_eq_sum_range (fun i ↦ f i * g (n - 1 - i)) n
  have h3 (f g h : ℕ → ℂ) :
      (∑ k : Fin n, (∑ i : Fin k.1, f i.1 * g (k.1 - 1 - i.1)) * h (n - 1 - k.1)) =
        shiftedCauchy (shiftedCauchy f g) h n := by
    have hk : ∀ k : Fin n, (∑ i : Fin k.1, f i.1 * g (k.1 - 1 - i.1)) = shiftedCauchy f g k.1 :=
      fun k ↦ Fin.sum_univ_eq_sum_range (fun i ↦ f i * g (k.1 - 1 - i)) k.1
    simp_rw [hk]
    exact Fin.sum_univ_eq_sum_range (fun k ↦ shiftedCauchy f g k * h (n - 1 - k)) n
  exact congrArg₂ (· - ·)
    (congrArg₂ (· - ·)
      (congrArg₂ (· - ·)
        (congrArg₂ (· - ·)
          (congrArg₂ (· + ·) (congrArg (2 * ·) (h2 α μ)) (h2 β μ))
          (h2 α α))
        (h2 α β))
      (h3 α α μ))
    (h3 α β μ)

private lemma norm_cantorRootMoment_le (p : ℝ) (n : ℕ) :
    ‖cantorRootMoment p n‖ ≤ ‖cantorLimitOp p‖ ^ n := by
  rw [cantorRootMoment_def]
  calc ‖⟪rootVector p, ((cantorLimitOp p) ^ n) (rootVector p)⟫_ℂ‖
      ≤ ‖rootVector p‖ * ‖((cantorLimitOp p) ^ n) (rootVector p)‖ := norm_inner_le_norm _ _
    _ ≤ ‖rootVector p‖ * (‖(cantorLimitOp p) ^ n‖ * ‖rootVector p‖) :=
        mul_le_mul_of_nonneg_left (((cantorLimitOp p) ^ n).le_opNorm _) (norm_nonneg _)
    _ = ‖(cantorLimitOp p) ^ n‖ := by rw [norm_rootVector, one_mul, mul_one]
    _ ≤ ‖cantorLimitOp p‖ ^ n := norm_pow_clm_le (cantorLimitOp p) n

/-- Universal polynomial recursion `(1 - p^{n+1} - (1 - p)^{n+1}) μ_n = P_n(μ_0, ..., μ_{n-1})`
for the rooted moments of `cantorLimitOp p` (`0 < p < 1`, `n : ℕ`). -/
theorem cantorRootMoment_recurrence {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) :
    ((1 - p ^ (n + 1) - (1 - p) ^ (n + 1) : ℝ) : ℂ) * cantorRootMoment p n =
      evalRatPolyMv (cantorMomentRecurrencePoly n) p
        (fun i : Fin n ↦ cantorRootMoment p i.1) := by
  set K : CantorL2 p →L[ℂ] CantorL2 p := cantorLimitOp p
  set μ : ℕ → ℂ := cantorRootMoment p
  set α : ℕ → ℂ := fun k ↦ (p : ℂ) ^ (k + 1) * μ k
  set β : ℕ → ℂ := fun k ↦ ((1 - p : ℝ) : ℂ) ^ (k + 1) * μ k
  set rhs : ℕ → ℂ := fun k ↦
    2 * shiftedCauchy α μ k + shiftedCauchy β μ k - shiftedCauchy α α k -
      shiftedCauchy α β k - shiftedCauchy (shiftedCauchy α α) μ k -
      shiftedCauchy (shiftedCauchy α β) μ k
  set lhs : ℕ → ℂ := fun k ↦ ((1 - p ^ (k + 1) - (1 - p) ^ (k + 1) : ℝ) : ℂ) * μ k
  rw [evalRatPolyMv_cantorMomentRecurrencePoly]
  change lhs n = rhs n
  suffices hdiff : ∀ k : ℕ, lhs k - rhs k = 0 from sub_eq_zero.mp (hdiff n)
  set w₀ : ℝ := (2 * (‖K‖ + 1))⁻¹
  have hK1_pos : 0 < ‖K‖ + 1 := by linarith [norm_nonneg K]
  have hw₀_pos : 0 < w₀ := by positivity
  have hKw₀ : ‖K‖ * w₀ < 1 := by
    dsimp only [w₀]
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]
    linarith [norm_nonneg K]
  have hsumm_μ : ∀ w : ℝ, 0 ≤ w → w ≤ w₀ → Summable (fun k : ℕ ↦ ‖μ k‖ * w ^ (k + 1)) := by
    intro w hw0 hww0
    have hKw : ‖K‖ * w < 1 := by
      calc ‖K‖ * w ≤ ‖K‖ * w₀ := mul_le_mul_of_nonneg_left hww0 (norm_nonneg K)
        _ < 1 := hKw₀
    have hdom : Summable (fun k : ℕ ↦ w * (‖K‖ * w) ^ k) :=
      (summable_geometric_of_lt_one (mul_nonneg (norm_nonneg K) hw0) hKw).mul_left w
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hw0 _))
      (fun k ↦ ?_) hdom
    calc ‖μ k‖ * w ^ (k + 1)
        ≤ ‖K‖ ^ k * w ^ (k + 1) :=
          mul_le_mul_of_nonneg_right (norm_cantorRootMoment_le p k) (pow_nonneg hw0 _)
      _ = w * (‖K‖ * w) ^ k := by rw [pow_succ, mul_pow]; ring
  have hsumm_α : ∀ w : ℝ, 0 ≤ w → w ≤ w₀ → Summable (fun k : ℕ ↦ ‖α k‖ * w ^ (k + 1)) := by
    intro w hw0 hww0
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hw0 _))
      (fun k ↦ ?_) (hsumm_μ w hw0 hww0)
    dsimp only [α]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hp0.le]
    calc p ^ (k + 1) * ‖μ k‖ * w ^ (k + 1)
        ≤ 1 * ‖μ k‖ * w ^ (k + 1) := by
          gcongr
          exact pow_le_one₀ hp0.le hp1.le
      _ = ‖μ k‖ * w ^ (k + 1) := by ring
  have hsumm_β : ∀ w : ℝ, 0 ≤ w → w ≤ w₀ → Summable (fun k : ℕ ↦ ‖β k‖ * w ^ (k + 1)) := by
    intro w hw0 hww0
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hw0 _))
      (fun k ↦ ?_) (hsumm_μ w hw0 hww0)
    dsimp only [β]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hp1.le)]
    calc (1 - p) ^ (k + 1) * ‖μ k‖ * w ^ (k + 1)
        ≤ 1 * ‖μ k‖ * w ^ (k + 1) := by
          gcongr
          exact pow_le_one₀ (sub_nonneg.mpr hp1.le) (by linarith)
      _ = ‖μ k‖ * w ^ (k + 1) := by ring
  have hsumm_diff : Summable (fun k : ℕ ↦ ‖lhs k - rhs k‖ * w₀ ^ (k + 1)) := by
    have hsμ := hsumm_μ w₀ hw₀_pos.le le_rfl
    have hsα := hsumm_α w₀ hw₀_pos.le le_rfl
    have hsβ := hsumm_β w₀ hw₀_pos.le le_rfl
    have hs_αμ := summable_shiftedCauchy_pow hw₀_pos.le hsα hsμ
    have hs_βμ := summable_shiftedCauchy_pow hw₀_pos.le hsβ hsμ
    have hs_αα := summable_shiftedCauchy_pow hw₀_pos.le hsα hsα
    have hs_αβ := summable_shiftedCauchy_pow hw₀_pos.le hsα hsβ
    have hs_ααμ := summable_shiftedCauchy_pow hw₀_pos.le hs_αα hsμ
    have hs_αβμ := summable_shiftedCauchy_pow hw₀_pos.le hs_αβ hsμ
    have hs_lhs : Summable (fun k : ℕ ↦ ‖lhs k‖ * w₀ ^ (k + 1)) := by
      refine Summable.of_nonneg_of_le
        (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hw₀_pos.le _)) (fun k ↦ ?_) hsμ
      have h1 : |1 - p ^ (k + 1) - (1 - p) ^ (k + 1)| ≤ 1 := by
        have hp_pow : 0 ≤ p ^ (k + 1) ∧ p ^ (k + 1) ≤ 1 :=
          ⟨pow_nonneg hp0.le _, pow_le_one₀ hp0.le hp1.le⟩
        have hq_pow : 0 ≤ (1 - p) ^ (k + 1) ∧ (1 - p) ^ (k + 1) ≤ 1 :=
          ⟨pow_nonneg (sub_nonneg.mpr hp1.le) _,
            pow_le_one₀ (sub_nonneg.mpr hp1.le) (by linarith)⟩
        rw [abs_le]
        constructor <;> linarith
      dsimp only [lhs]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |1 - p ^ (k + 1) - (1 - p) ^ (k + 1)| * ‖μ k‖ * w₀ ^ (k + 1)
          ≤ 1 * ‖μ k‖ * w₀ ^ (k + 1) := by gcongr
        _ = ‖μ k‖ * w₀ ^ (k + 1) := by ring
    have hdom := ((((((hs_lhs.add (hs_αμ.mul_left 2)).add hs_βμ).add hs_αα).add hs_αβ).add
      hs_ααμ).add hs_αβμ)
    refine Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hw₀_pos.le _)) (fun k ↦ ?_) hdom
    dsimp only [rhs, Pi.add_apply]
    have hnorm2 : ‖2 * shiftedCauchy α μ k‖ = 2 * ‖shiftedCauchy α μ k‖ := by
      rw [norm_mul, Complex.norm_ofNat]
    have htri : ‖lhs k - (2 * shiftedCauchy α μ k + shiftedCauchy β μ k - shiftedCauchy α α k -
        shiftedCauchy α β k - shiftedCauchy (shiftedCauchy α α) μ k -
        shiftedCauchy (shiftedCauchy α β) μ k)‖ ≤
        ‖lhs k‖ + 2 * ‖shiftedCauchy α μ k‖ + ‖shiftedCauchy β μ k‖ + ‖shiftedCauchy α α k‖ +
          ‖shiftedCauchy α β k‖ + ‖shiftedCauchy (shiftedCauchy α α) μ k‖ +
          ‖shiftedCauchy (shiftedCauchy α β) μ k‖ := by
      calc ‖lhs k - (2 * shiftedCauchy α μ k + shiftedCauchy β μ k - shiftedCauchy α α k -
              shiftedCauchy α β k - shiftedCauchy (shiftedCauchy α α) μ k -
              shiftedCauchy (shiftedCauchy α β) μ k)‖
          = ‖lhs k + -(2 * shiftedCauchy α μ k) + -(shiftedCauchy β μ k) + shiftedCauchy α α k +
              shiftedCauchy α β k + shiftedCauchy (shiftedCauchy α α) μ k +
              shiftedCauchy (shiftedCauchy α β) μ k‖ := by congr 1; abel
        _ ≤ ‖lhs k‖ + ‖-(2 * shiftedCauchy α μ k)‖ + ‖-(shiftedCauchy β μ k)‖ +
              ‖shiftedCauchy α α k‖ + ‖shiftedCauchy α β k‖ +
              ‖shiftedCauchy (shiftedCauchy α α) μ k‖ +
              ‖shiftedCauchy (shiftedCauchy α β) μ k‖ := by
            linarith [norm_add_le (lhs k + -(2 * shiftedCauchy α μ k) + -(shiftedCauchy β μ k) +
                shiftedCauchy α α k + shiftedCauchy α β k +
                shiftedCauchy (shiftedCauchy α α) μ k) (shiftedCauchy (shiftedCauchy α β) μ k),
              norm_add_le (lhs k + -(2 * shiftedCauchy α μ k) + -(shiftedCauchy β μ k) +
                shiftedCauchy α α k + shiftedCauchy α β k)
                (shiftedCauchy (shiftedCauchy α α) μ k),
              norm_add_le (lhs k + -(2 * shiftedCauchy α μ k) + -(shiftedCauchy β μ k) +
                shiftedCauchy α α k) (shiftedCauchy α β k),
              norm_add_le (lhs k + -(2 * shiftedCauchy α μ k) + -(shiftedCauchy β μ k))
                (shiftedCauchy α α k),
              norm_add_le (lhs k + -(2 * shiftedCauchy α μ k)) (-(shiftedCauchy β μ k)),
              norm_add_le (lhs k) (-(2 * shiftedCauchy α μ k))]
        _ = ‖lhs k‖ + 2 * ‖shiftedCauchy α μ k‖ + ‖shiftedCauchy β μ k‖ +
              ‖shiftedCauchy α α k‖ + ‖shiftedCauchy α β k‖ +
              ‖shiftedCauchy (shiftedCauchy α α) μ k‖ +
              ‖shiftedCauchy (shiftedCauchy α β) μ k‖ := by
            rw [norm_neg, norm_neg, hnorm2]
    calc ‖lhs k - (2 * shiftedCauchy α μ k + shiftedCauchy β μ k - shiftedCauchy α α k -
            shiftedCauchy α β k - shiftedCauchy (shiftedCauchy α α) μ k -
            shiftedCauchy (shiftedCauchy α β) μ k)‖ * w₀ ^ (k + 1)
        ≤ (‖lhs k‖ + 2 * ‖shiftedCauchy α μ k‖ + ‖shiftedCauchy β μ k‖ +
            ‖shiftedCauchy α α k‖ + ‖shiftedCauchy α β k‖ +
            ‖shiftedCauchy (shiftedCauchy α α) μ k‖ +
            ‖shiftedCauchy (shiftedCauchy α β) μ k‖) * w₀ ^ (k + 1) :=
          mul_le_mul_of_nonneg_right htri (pow_nonneg hw₀_pos.le _)
      _ = _ := by ring
  refine coeff_eq_zero_of_hasSum_zero hw₀_pos hsumm_diff fun w hw_pos hw_lt ↦ ?_
  set z : ℂ := (w : ℂ)⁻¹
  have hwC : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_pos.ne'
  have hz_norm : ‖z‖ = w⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hw_pos.le]
  have hz_gt1 : ‖K‖ + 1 < ‖z‖ := by
    rw [hz_norm]
    have hw_lt' : w < (‖K‖ + 1)⁻¹ := by
      refine hw_lt.trans ?_
      dsimp only [w₀]
      exact inv_strictAnti₀ hK1_pos (by linarith)
    exact (lt_inv_comm₀ hK1_pos hw_pos).mpr hw_lt'
  have hz_gt : ‖K‖ < ‖z‖ := by linarith
  have hz_p_gt : ‖K‖ < ‖z / (p : ℂ)‖ := by
    rw [norm_div_real_pos hp0]
    exact hz_gt.trans_le (le_div_self (norm_nonneg z) hp0 hp1.le)
  have hz_q_gt : ‖K‖ < ‖z / ((1 - p : ℝ) : ℂ)‖ := by
    rw [norm_div_real_pos (sub_pos.mpr hp1)]
    exact hz_gt.trans_le (le_div_self (norm_nonneg z) (sub_pos.mpr hp1) (by linarith))
  have hm_sum : HasSum (fun k : ℕ ↦ μ k * (w : ℂ) ^ (k + 1)) (cantorRootResolvent p z) := by
    refine (hasSum_cantorRootResolvent hz_gt).congr_fun fun k ↦ ?_
    dsimp only [z, μ]
    rw [inv_pow, div_inv_eq_mul]
  have ha_sum : HasSum (fun k : ℕ ↦ α k * (w : ℂ) ^ (k + 1))
      (cantorRootResolvent p (z / (p : ℂ))) := by
    refine (hasSum_cantorRootResolvent hz_p_gt).congr_fun fun k ↦ ?_
    dsimp only [z, α, μ]
    rw [div_pow, inv_pow]
    have hpC : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0.ne'
    field_simp
  have hb_sum : HasSum (fun k : ℕ ↦ β k * (w : ℂ) ^ (k + 1))
      (cantorRootResolvent p (z / ((1 - p : ℝ) : ℂ))) := by
    refine (hasSum_cantorRootResolvent hz_q_gt).congr_fun fun k ↦ ?_
    dsimp only [z, β, μ]
    rw [div_pow, inv_pow]
    have hqC : ((1 - p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hp1).ne'
    field_simp
  have hsμ := hsumm_μ w hw_pos.le hw_lt.le
  have hsα := hsumm_α w hw_pos.le hw_lt.le
  have hsβ := hsumm_β w hw_pos.le hw_lt.le
  have hs_αα := summable_shiftedCauchy_pow hw_pos.le hsα hsα
  have hs_αβ := summable_shiftedCauchy_pow hw_pos.le hsα hsβ
  have h_αμ := hasSum_shiftedCauchy_pow hw_pos.le hsα hsμ ha_sum hm_sum
  have h_βμ := hasSum_shiftedCauchy_pow hw_pos.le hsβ hsμ hb_sum hm_sum
  have h_αα := hasSum_shiftedCauchy_pow hw_pos.le hsα hsα ha_sum ha_sum
  have h_αβ := hasSum_shiftedCauchy_pow hw_pos.le hsα hsβ ha_sum hb_sum
  have h_ααμ := hasSum_shiftedCauchy_pow hw_pos.le hs_αα hsμ h_αα hm_sum
  have h_αβμ := hasSum_shiftedCauchy_pow hw_pos.le hs_αβ hsμ h_αβ hm_sum
  have hlhs_sum : HasSum (fun k : ℕ ↦ lhs k * (w : ℂ) ^ (k + 1))
      (cantorRootResolvent p z - cantorRootResolvent p (z / (p : ℂ)) -
        cantorRootResolvent p (z / ((1 - p : ℝ) : ℂ))) := by
    refine ((hm_sum.sub ha_sum).sub hb_sum).congr_fun fun k ↦ ?_
    dsimp only [lhs, α, β]
    push_cast
    ring
  have hrhs_sum : HasSum (fun k : ℕ ↦ rhs k * (w : ℂ) ^ (k + 1))
      (2 * (cantorRootResolvent p (z / (p : ℂ)) * cantorRootResolvent p z) +
        cantorRootResolvent p (z / ((1 - p : ℝ) : ℂ)) * cantorRootResolvent p z -
        cantorRootResolvent p (z / (p : ℂ)) * cantorRootResolvent p (z / (p : ℂ)) -
        cantorRootResolvent p (z / (p : ℂ)) * cantorRootResolvent p (z / ((1 - p : ℝ) : ℂ)) -
        cantorRootResolvent p (z / (p : ℂ)) * cantorRootResolvent p (z / (p : ℂ)) *
          cantorRootResolvent p z -
        cantorRootResolvent p (z / (p : ℂ)) * cantorRootResolvent p (z / ((1 - p : ℝ) : ℂ)) *
          cantorRootResolvent p z) := by
    refine ((((((h_αμ.const_smul (2 : ℂ)).add h_βμ).sub h_αα).sub h_αβ).sub h_ααμ).sub
      h_αβμ).congr_fun fun k ↦ ?_
    dsimp only [rhs]
    simp only [smul_eq_mul]
    ring
  have hrenorm := cantorRootResolvent_renorm hp0 hp1 hz_gt1
  have ha1 := one_sub_cantorRootResolvent_div_ne_zero hp0 hp1 hz_gt1
  have hab1 := one_sub_cantorRootResolvent_div_sub_ne_zero hp0 hp1 hz_gt1
  have halg : (cantorRootResolvent p z - cantorRootResolvent p (z / (p : ℂ)) -
        cantorRootResolvent p (z / ((1 - p : ℝ) : ℂ))) -
      (2 * (cantorRootResolvent p (z / (p : ℂ)) * cantorRootResolvent p z) +
        cantorRootResolvent p (z / ((1 - p : ℝ) : ℂ)) * cantorRootResolvent p z -
        cantorRootResolvent p (z / (p : ℂ)) * cantorRootResolvent p (z / (p : ℂ)) -
        cantorRootResolvent p (z / (p : ℂ)) * cantorRootResolvent p (z / ((1 - p : ℝ) : ℂ)) -
        cantorRootResolvent p (z / (p : ℂ)) * cantorRootResolvent p (z / (p : ℂ)) *
          cantorRootResolvent p z -
        cantorRootResolvent p (z / (p : ℂ)) * cantorRootResolvent p (z / ((1 - p : ℝ) : ℂ)) *
          cantorRootResolvent p z) = 0 := by
    rw [hrenorm]
    field_simp
    ring
  rw [← halg]
  exact (hlhs_sum.sub hrhs_sum).congr_fun fun k ↦ by ring

/-- Real-valued form of the universal polynomial recursion for `cantorRootMomentReal`
(`0 < p < 1`, `n : ℕ`). -/
theorem cantorRootMomentReal_recurrence {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) :
    (1 - p ^ (n + 1) - (1 - p) ^ (n + 1)) * cantorRootMomentReal p n =
      evalRatPolyMvReal (cantorMomentRecurrencePoly n) p
        (fun i : Fin n ↦ cantorRootMomentReal p i.1) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, ofReal_cantorRootMomentReal hp0 hp1 n, ofReal_evalRatPolyMvReal]
  simp_rw [ofReal_cantorRootMomentReal hp0 hp1]
  exact cantorRootMoment_recurrence hp0 hp1 n

/-- Strict positivity `0 < 1 - p^{n+1} - (1 - p)^{n+1}` for `0 < p < 1` and `1 ≤ n`. -/
theorem one_sub_pow_sub_one_sub_pow_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {n : ℕ}
    (hn : 1 ≤ n) :
    0 < 1 - p ^ (n + 1) - (1 - p) ^ (n + 1) := by
  have hq0 : 0 < 1 - p := sub_pos.mpr hp1
  have h1 : p ^ (n + 1) < p := by
    calc p ^ (n + 1) ≤ p ^ 2 := pow_le_pow_of_le_one hp0.le hp1.le (by omega)
      _ = p * p := sq p
      _ < 1 * p := mul_lt_mul_of_pos_right hp1 hp0
      _ = p := one_mul p
  have h2 : (1 - p) ^ (n + 1) < 1 - p := by
    calc (1 - p) ^ (n + 1) ≤ (1 - p) ^ 2 :=
          pow_le_pow_of_le_one hq0.le (by linarith) (by omega)
      _ = (1 - p) * (1 - p) := sq (1 - p)
      _ < 1 * (1 - p) := mul_lt_mul_of_pos_right (by linarith) hq0
      _ = 1 - p := one_mul (1 - p)
  linarith

/-- Zeroth rooted moment `μ_0 = 1`. -/
@[simp]
theorem cantorRootMoment_zero (p : ℝ) : cantorRootMoment p 0 = 1 := by
  rw [cantorRootMoment_def, pow_zero, one_apply_eq_self,
    inner_self_eq_norm_sq_to_K, norm_rootVector]
  simp

/-- Recursive uniqueness of the rooted moment sequence: any sequence `ν : ℕ → ℂ` with `ν 0 = 1`
satisfying the polynomial recurrence for all `1 ≤ n` equals `cantorRootMoment p` (`0 < p < 1`). -/
theorem cantorRootMoment_unique_of_recurrence {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {ν : ℕ → ℂ}
    (h0 : ν 0 = 1)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      ((1 - p ^ (n + 1) - (1 - p) ^ (n + 1) : ℝ) : ℂ) * ν n =
        evalRatPolyMv (cantorMomentRecurrencePoly n) p (fun i : Fin n ↦ ν i.1)) :
    ν = cantorRootMoment p := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0; rw [h0, cantorRootMoment_zero]
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have hpos := one_sub_pow_sub_one_sub_pow_pos hp0 hp1 hn1
      have hne : ((1 - p ^ (n + 1) - (1 - p) ^ (n + 1) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hpos.ne'
      apply mul_left_cancel₀ hne
      rw [hrec n hn1, cantorRootMoment_recurrence hp0 hp1 n]
      congr 1
      ext i
      exact ih i.1 i.2

/-- Closed-form first moment `μ_1 = 1 / (2 p (1 - p))` for `0 < p < 1`. -/
theorem cantorRootMoment_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    cantorRootMoment p 1 = ((1 / (2 * p * (1 - p)) : ℝ) : ℂ) := by
  have hpos := one_sub_pow_sub_one_sub_pow_pos hp0 hp1 (le_refl 1)
  have hne : ((1 - p ^ 2 - (1 - p) ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hrec := cantorRootMoment_recurrence hp0 hp1 1
  rw [evalRatPolyMv_cantorMomentRecurrencePoly] at hrec
  simp only [shiftedCauchy, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, zero_mul,
    Nat.reduceSub, cantorRootMoment_zero p] at hrec
  have hpC : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0.ne'
  have hqC : (1 - (p : ℂ)) ≠ 0 := by
    have : ((1 - p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hp1).ne'
    simpa using this
  apply mul_left_cancel₀ hne
  rw [hrec]
  push_cast
  field_simp
  ring

/-- Identification `μ_1 = 1 / (1 - q)` where `q = cantorSqWeightParam p = p^2 + (1 - p)^2`
(`0 < p < 1`). -/
theorem cantorRootMoment_one_eq_sqWeightParam {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    cantorRootMoment p 1 = ((1 / (1 - cantorSqWeightParam p) : ℝ) : ℂ) := by
  rw [cantorRootMoment_one hp0 hp1, one_sub_cantorSqWeightParam]

/-- Closed-form second moment `μ_2 = (p^2 - p + 1) / (3 p^2 (1 - p)^2)` for `0 < p < 1`. -/
theorem cantorRootMoment_two {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    cantorRootMoment p 2 = (((p ^ 2 - p + 1) / (3 * p ^ 2 * (1 - p) ^ 2) : ℝ) : ℂ) := by
  have hpos := one_sub_pow_sub_one_sub_pow_pos hp0 hp1 (by omega : 1 ≤ 2)
  have hne : ((1 - p ^ 3 - (1 - p) ^ 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hrec := cantorRootMoment_recurrence hp0 hp1 2
  rw [evalRatPolyMv_cantorMomentRecurrencePoly] at hrec
  simp only [shiftedCauchy, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, zero_mul,
    Nat.reduceSub, cantorRootMoment_zero p, cantorRootMoment_one hp0 hp1] at hrec
  have hpC : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0.ne'
  have hqC : (1 - (p : ℂ)) ≠ 0 := by
    have : ((1 - p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hp1).ne'
    simpa using this
  apply mul_left_cancel₀ hne
  rw [hrec]
  push_cast
  field_simp
  ring

/-- Uniqueness of the Neumann moment coefficients of `cantorRootResolvent p`: any exponentially
bounded sequence `(c_n)_{n ≥ 0}` satisfying `∑_{n=0}^∞ c_n / z^{n + 1} = m(z)` for sufficiently
large `|z|` equals `cantorRootMoment p`. -/
theorem cantorRootMoment_eq_of_hasSum_cantorRootResolvent {p : ℝ} {c : ℕ → ℂ} {B M : ℝ}
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hc : ∀ n : ℕ, ‖c n‖ ≤ B * M ^ n)
    (hsum : ∀ z : ℂ, max ‖cantorLimitOp p‖ M < ‖z‖ →
      HasSum (fun n : ℕ ↦ c n / z ^ (n + 1)) (cantorRootResolvent p z)) :
    c = cantorRootMoment p := by
  set R : ℝ := max ‖cantorLimitOp p‖ M
  have hR_nonneg : 0 ≤ R := le_trans (norm_nonneg _) (le_max_left _ _)
  have hR1_pos : 0 < R + 1 := by linarith
  set w₀ : ℝ := (2 * (R + 1))⁻¹
  have hw₀_pos : 0 < w₀ := by positivity
  have hRw₀ : R * w₀ < 1 := by
    dsimp only [w₀]
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]
    linarith
  have hs_diff : Summable (fun n : ℕ ↦ ‖c n - cantorRootMoment p n‖ * w₀ ^ (n + 1)) := by
    have hdom : Summable (fun n : ℕ ↦ (B + 1) * w₀ * (R * w₀) ^ n) :=
      (summable_geometric_of_lt_one (mul_nonneg hR_nonneg hw₀_pos.le) hRw₀).mul_left _
    refine Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hw₀_pos.le _)) (fun n ↦ ?_) hdom
    have hcn : ‖c n‖ ≤ B * R ^ n :=
      (hc n).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM (le_max_right _ _) n) hB)
    have hμn : ‖cantorRootMoment p n‖ ≤ R ^ n :=
      (norm_cantorRootMoment_le p n).trans
        (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) n)
    have hsub : ‖c n - cantorRootMoment p n‖ ≤ (B + 1) * R ^ n := by
      calc ‖c n - cantorRootMoment p n‖
          ≤ ‖c n‖ + ‖cantorRootMoment p n‖ := norm_sub_le _ _
        _ ≤ B * R ^ n + R ^ n := add_le_add hcn hμn
        _ = (B + 1) * R ^ n := by ring
    calc ‖c n - cantorRootMoment p n‖ * w₀ ^ (n + 1)
        ≤ ((B + 1) * R ^ n) * w₀ ^ (n + 1) :=
          mul_le_mul_of_nonneg_right hsub (pow_nonneg hw₀_pos.le _)
      _ = (B + 1) * w₀ * (R * w₀) ^ n := by rw [pow_succ, mul_pow]; ring
  have hzero := coeff_eq_zero_of_hasSum_zero hw₀_pos hs_diff fun w hw_pos hw_lt ↦ ?_
  · funext n
    exact sub_eq_zero.mp (hzero n)
  · set z : ℂ := (w : ℂ)⁻¹
    have hz_norm : ‖z‖ = w⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hw_pos.le]
    have hRz : R < ‖z‖ := by
      rw [hz_norm]
      have hw_lt' : w < (R + 1)⁻¹ :=
        hw_lt.trans (inv_strictAnti₀ hR1_pos (by linarith))
      have h1 : R + 1 < w⁻¹ := (lt_inv_comm₀ hR1_pos hw_pos).mpr hw_lt'
      linarith
    have hKz : ‖cantorLimitOp p‖ < ‖z‖ := (le_max_left _ _).trans_lt hRz
    have hc_w : HasSum (fun n : ℕ ↦ c n * (w : ℂ) ^ (n + 1)) (cantorRootResolvent p z) := by
      refine (hsum z hRz).congr_fun fun n ↦ ?_
      dsimp only [z]; rw [inv_pow, div_inv_eq_mul]
    have hμ_w : HasSum (fun n : ℕ ↦ cantorRootMoment p n * (w : ℂ) ^ (n + 1))
        (cantorRootResolvent p z) := by
      refine (hasSum_cantorRootResolvent hKz).congr_fun fun n ↦ ?_
      dsimp only [z]; rw [inv_pow, div_inv_eq_mul]
    simpa [sub_mul] using hc_w.sub hμ_w

/-- Closed-form third moment
`μ_3 = (12 p^4 - 24 p^3 + 38 p^2 - 26 p + 11) / (24 p^3 (1 - p)^3 (p^2 - p + 2))`
for `0 < p < 1`. -/
theorem cantorRootMoment_three {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    cantorRootMoment p 3 =
      (((12 * p ^ 4 - 24 * p ^ 3 + 38 * p ^ 2 - 26 * p + 11) /
        (24 * p ^ 3 * (1 - p) ^ 3 * (p ^ 2 - p + 2)) : ℝ) : ℂ) := by
  have hpos := one_sub_pow_sub_one_sub_pow_pos hp0 hp1 (by omega : 1 ≤ 3)
  have hne : ((1 - p ^ 4 - (1 - p) ^ 4 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hrec := cantorRootMoment_recurrence hp0 hp1 3
  rw [evalRatPolyMv_cantorMomentRecurrencePoly] at hrec
  simp only [shiftedCauchy, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, zero_mul,
    Nat.reduceSub, cantorRootMoment_zero p, cantorRootMoment_one hp0 hp1,
    cantorRootMoment_two hp0 hp1] at hrec
  have hpC : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0.ne'
  have hqC : (1 - (p : ℂ)) ≠ 0 := by
    have : ((1 - p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hp1).ne'
    simpa using this
  have hquadR : 0 < p ^ 2 - p + 2 := by nlinarith [sq_nonneg (p - 1 / 2)]
  set den : ℝ := 24 * p ^ 3 * (1 - p) ^ 3 * (p ^ 2 - p + 2)
  have hden_pos : 0 < den :=
    mul_pos (mul_pos (by positivity) (pow_pos (sub_pos.mpr hp1) 3)) hquadR
  have hdenC : (den : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_pos.ne'
  apply mul_left_cancel₀ hne
  rw [hrec]
  apply mul_right_cancel₀ hdenC
  have hrhs :
      ((1 - p ^ (3 + 1) - (1 - p) ^ (3 + 1) : ℝ) : ℂ) *
          (((12 * p ^ 4 - 24 * p ^ 3 + 38 * p ^ 2 - 26 * p + 11) / den : ℝ) : ℂ) *
        (den : ℂ) =
      (((1 - p ^ (3 + 1) - (1 - p) ^ (3 + 1)) *
        (12 * p ^ 4 - 24 * p ^ 3 + 38 * p ^ 2 - 26 * p + 11) : ℝ) : ℂ) := by
    rw [mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hden_pos.ne', ← Complex.ofReal_mul]
  rw [hrhs]
  dsimp only [den]
  push_cast
  field_simp
  ring

end MomentsAndPolynomialRecurrence

section FirstMomentAndSymmetricChecks

/-- Agreement of the first rooted moment `cantorRootMoment p 1` with `⟪φ, K_∞ φ⟫ = 1 / (1 - q)`
(`0 < p < 1`). -/
theorem cantorRootMoment_one_eq_inner_cantorLimitOp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    cantorRootMoment p 1 = ⟪rootVector p, cantorLimitOp p (rootVector p)⟫_ℂ ∧
      ⟪rootVector p, cantorLimitOp p (rootVector p)⟫_ℂ =
        ((1 / (1 - cantorSqWeightParam p) : ℝ) : ℂ) :=
  ⟨by rw [cantorRootMoment_def, pow_one], inner_rootVector_cantorLimitOp_rootVector hp0 hp1⟩

/-- Symmetric evaluation `μ_1 = 2` at `p = 1 / 2`. -/
theorem cantorRootMoment_half_one : cantorRootMoment (1 / 2) 1 = 2 := by
  rw [cantorRootMoment_one (by norm_num) (by norm_num)]
  norm_num

/-- Symmetric evaluation `μ_2 = 4` at `p = 1 / 2`. -/
theorem cantorRootMoment_half_two : cantorRootMoment (1 / 2) 2 = 4 := by
  rw [cantorRootMoment_two (by norm_num) (by norm_num)]
  norm_num

/-- Symmetric evaluation `μ_3 = 8` at `p = 1 / 2`. -/
theorem cantorRootMoment_half_three : cantorRootMoment (1 / 2) 3 = 8 := by
  rw [cantorRootMoment_three (by norm_num) (by norm_num)]
  norm_num

end FirstMomentAndSymmetricChecks

end Papers.arxiv_2604_04257
