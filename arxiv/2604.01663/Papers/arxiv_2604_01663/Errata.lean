module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Khare, Avadh Saxena, "One-Parameter
   Family of Elliptic Sine-Gordon Equations", arXiv:2604.01663 (v1),
   https://arxiv.org/abs/2604.01663. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_01663.KinkHalf
public import Papers.arxiv_2604_01663.KinkSubHalf
public import Papers.arxiv_2604_01663.KinkSuperHalf
public import Papers.arxiv_2604_01663.Potential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Static Field Equation Assembly and Source Discrepancy Counterexamples

Assembles `IsStaticEllipticSineGordon` across all three modulus regimes (`0 < m < 1/2`, `m = 1/2`,
`1/2 < m < 1`) and provides compiling counterexamples on genuine carriers for the printed formula
discrepancies in `arXiv:2604.01663v1` (`sghg4.tex`).

## Main declarations

* `Papers.arxiv_2604_01663.isStaticEllipticSineGordon_kinkSubHalf` and
  `Papers.arxiv_2604_01663.isStaticEllipticSineGordon_antikinkSubHalf`: static field equation
  for `0 < m < 1/2`.
* `Papers.arxiv_2604_01663.isStaticEllipticSineGordon_kinkHalf` and
  `Papers.arxiv_2604_01663.isStaticEllipticSineGordon_antikinkHalf`: static field equation at
  `m = 1/2`.
* `Papers.arxiv_2604_01663.isStaticEllipticSineGordon_kinkSuperHalf` and
  `Papers.arxiv_2604_01663.isStaticEllipticSineGordon_antikinkSuperHalf`: static field equation
  for `1/2 < m < 1`.
* `Papers.arxiv_2604_01663.erratum_eq_1_7_counterexample`: counterexample at `m = 1/4` to the
  printed formula for `V'(φ)` in Eq. (14).
* `Papers.arxiv_2604_01663.erratum_eq_1_18c_counterexample`: counterexample at `m = 1/4, x = 0`
  to the printed stability potential in Eq. (28).
* `Papers.arxiv_2604_01663.erratum_eq_1_21c_counterexample`: counterexample at `m = 1/2, x = 1/2`
  to the printed stability potential in Eq. (33).
* `Papers.arxiv_2604_01663.erratum_eq_1_28_counterexample`: counterexample at `m = 3/4, x = 1`
  to the printed scale factor in Eq. (41).
* `Papers.arxiv_2604_01663.erratum_eq_1_29b_counterexample`: counterexample at `m = 3/4, x = 0`
  to the printed numerator of the stability potential in Eq. (44).

## Source correspondence

* Equations (14), (28), (33), (41), and (44) in `sghg4.tex` (`arXiv:2604.01663v1`). Full
  statements and repairs are documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2604_01663

open Real TauCeti.Real

/-! ### Unified Static Elliptic Sine-Gordon Solutions Across `0 < m < 1` -/

/-- For `0 < m < 1/2`, the kink profile `kinkSubHalf m` solves `φ''(x) = V'(φ(x), m)`. -/
theorem isStaticEllipticSineGordon_kinkSubHalf {m : ℝ} (hm0 : 0 < m) (hmh : m < 1 / 2) :
    IsStaticEllipticSineGordon m (kinkSubHalf m) :=
  (isStaticEllipticSineGordon_iff m _).mpr
    ⟨differentiable_kinkSubHalf hm0 hmh, differentiable_deriv_kinkSubHalf hm0 hmh,
      deriv_deriv_kinkSubHalf hm0 hmh⟩

/-- For `0 < m < 1/2`, the antikink profile `antikinkSubHalf m` solves `φ''(x) = V'(φ(x), m)`. -/
theorem isStaticEllipticSineGordon_antikinkSubHalf {m : ℝ} (hm0 : 0 < m) (hmh : m < 1 / 2) :
    IsStaticEllipticSineGordon m (antikinkSubHalf m) :=
  (isStaticEllipticSineGordon_iff m _).mpr
    ⟨differentiable_antikinkSubHalf hm0 hmh, differentiable_deriv_antikinkSubHalf hm0 hmh,
      deriv_deriv_antikinkSubHalf hm0 hmh⟩

/-- At `m = 1/2`, the power-law kink `kinkHalf` solves `φ''(x) = V'(φ(x), 1/2)`. -/
theorem isStaticEllipticSineGordon_kinkHalf :
    IsStaticEllipticSineGordon (1 / 2) kinkHalf :=
  (isStaticEllipticSineGordon_iff (1 / 2) _).mpr
    ⟨differentiable_kinkHalf, differentiable_deriv_kinkHalf,
      deriv_deriv_kinkHalf_eq_ellipticPotentialDeriv⟩

/-- At `m = 1/2`, the power-law antikink `antikinkHalf` solves `φ''(x) = V'(φ(x), 1/2)`. -/
theorem isStaticEllipticSineGordon_antikinkHalf :
    IsStaticEllipticSineGordon (1 / 2) antikinkHalf :=
  (isStaticEllipticSineGordon_iff (1 / 2) _).mpr
    ⟨differentiable_antikinkHalf, differentiable_deriv_antikinkHalf,
      deriv_deriv_antikinkHalf_eq_ellipticPotentialDeriv⟩

/-- For `1/2 < m < 1`, the kink profile `kinkSuperHalf m` solves `φ''(x) = V'(φ(x), m)`. -/
theorem isStaticEllipticSineGordon_kinkSuperHalf {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) :
    IsStaticEllipticSineGordon m (kinkSuperHalf m) :=
  (isStaticEllipticSineGordon_iff m _).mpr
    ⟨differentiable_kinkSuperHalf hmh hm1, differentiable_deriv_kinkSuperHalf hmh hm1,
      deriv_deriv_kinkSuperHalf_eq hmh hm1⟩

/-- For `1/2 < m < 1`, the antikink profile `antikinkSuperHalf m` solves `φ''(x) = V'(φ(x), m)`. -/
theorem isStaticEllipticSineGordon_antikinkSuperHalf {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) :
    IsStaticEllipticSineGordon m (antikinkSuperHalf m) :=
  (isStaticEllipticSineGordon_iff m _).mpr
    ⟨differentiable_antikinkSuperHalf hmh hm1, differentiable_deriv_antikinkSuperHalf hmh hm1,
      deriv_deriv_antikinkSuperHalf_eq hmh hm1⟩

/-! ### Source Discrepancy Counterexamples (`arXiv:2604.01663v1`) -/

/-- Counterexample to Eq. (14) (`sghg4.tex:161`): at `m = 1/4` and `φ = K(1/2)` (with
`β = 1`), `V'(φ, 1/4) = -1 / (3 √3 / 8) = -8 / (3 √3)`, whereas the printed formula
`sn(φ, m) / dn⁴(φ, m) * (dn²(φ, m) - 2(1 - m))` evaluates to `-1 / (9 / 16) = -16 / 9`. -/
theorem erratum_eq_1_7_counterexample :
    let m : ℝ := 1 / 4
    let φ : ℝ := legendreK (√m)
    let printed : ℝ := jacobiSn (√m) φ / jacobiDn (√m) φ ^ 4 *
      (jacobiDn (√m) φ ^ 2 - 2 * (1 - m))
    ellipticPotentialDeriv m φ ≠ printed := by
  intro m φ printed
  have hm0 : (0 : ℝ) ≤ m := by norm_num [m]
  have hm1 : m < 1 := by norm_num [m]
  have hk := sqrt_param_sq_lt_one hm0 hm1
  have hsn : jacobiSn (√m) φ = 1 := jacobiSn_legendreK hk
  have hdn : jacobiDn (√m) φ = √(3 / 4) := by
    rw [jacobiDn_legendreK hk, sq_sqrt hm0]
    norm_num [m]
  have hdn_pos : 0 < jacobiDn (√m) φ := jacobiDn_param_pos hm0 hm1 φ
  have hdn_ne1 : jacobiDn (√m) φ ≠ 1 := by
    intro h
    have hsq : jacobiDn (√m) φ ^ 2 = 1 := by rw [h, one_pow]
    rw [hdn, sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  rw [ellipticPotentialDeriv_of_ne_one hm1.ne]
  dsimp [printed]
  rw [hsn]
  intro heq
  have hfactor : jacobiDn (√m) φ ^ 2 - 2 * (1 - m) ≠ 0 := by
    rw [hdn, sq_sqrt (by norm_num)]
    norm_num [m]
  have hcancel := mul_right_cancel₀ hfactor heq
  have h1 : 1 / jacobiDn (√m) φ ^ 3 = 1 / jacobiDn (√m) φ ^ 4 := hcancel
  field_simp at h1
  exact hdn_ne1 h1

/-- Counterexample to Eq. (28) (`sghg4.tex:292-293`): at `m = 1/4, x = 0`, the true
stability potential is `V''(0, 1/4) = -1/2`, whereas the printed formula evaluates to `-1/6`. -/
theorem erratum_eq_1_18c_counterexample :
    let m : ℝ := 1 / 4
    let t : ℝ := 2 * √(1 - 2 * m) * 0
    let s : ℝ := (cosh t)⁻¹
    let printed : ℝ :=
      (1 - 2 * m) * (1 - (3 - 4 * m) * s) * (1 + (1 - 4 * m) * s) *
        (1 + 8 * (5 - 4 * m) * m ^ 2 * s * (1 - s)) /
        (1 - 2 * (1 - 8 * m + 8 * m ^ 2) * s + s ^ 2)
    kinkSubHalfStabPotential m 0 = -(1 / 2) ∧ printed = -(1 / 6) ∧
      kinkSubHalfStabPotential m 0 ≠ printed := by
  intro m t s printed
  have htrue : kinkSubHalfStabPotential m 0 = -(1 / 2) := by
    rw [kinkSubHalfStabPotential_def, kinkSubHalf_zero,
      ellipticPotentialSecondDeriv_at_zero (by norm_num [m])]
    norm_num [m]
  have hprint : printed = -(1 / 6) := by
    dsimp [printed, s, t, m]
    norm_num
  refine ⟨htrue, hprint, ?_⟩
  rw [htrue, hprint]
  norm_num

/-- Counterexample to Eq. (33) (`sghg4.tex:344`): at `m = 1/2, x = 1/2`, the true
stability potential is `-360 / 289`, whereas the printed formula `6 x² (1 - x²) / (1 + x⁴)²`
evaluates to `+288 / 289`. -/
theorem erratum_eq_1_21c_counterexample :
    let x : ℝ := 1 / 2
    let printed : ℝ := 6 * x ^ 2 * (1 - x ^ 2) / (1 + x ^ 4) ^ 2
    kinkHalfStabPotential x = -(360 / 289) ∧ printed = 288 / 289 ∧
      kinkHalfStabPotential x ≠ printed := by
  intro x printed
  have htrue : kinkHalfStabPotential x = -(360 / 289) := by
    rw [kinkHalfStabPotential_eq]
    dsimp [x]
    norm_num
  have hprint : printed = 288 / 289 := by
    dsimp [printed, x]
    norm_num
  refine ⟨htrue, hprint, ?_⟩
  rw [htrue, hprint]
  norm_num

/-- Counterexample to Eq. (41) (`sghg4.tex:398`): at `m = 3/4, x = 1`, the true scale
factor is `((2m - 1)² / (m(1 - m)))^(1/4) = (4/3)^(1/4)`, whereas the printed expression
`((2m - 1) / (m(1 - m)))^(1/4)` evaluates to `(8/3)^(1/4)`. -/
theorem erratum_eq_1_28_counterexample :
    let m : ℝ := 3 / 4
    let printedScale : ℝ := ((2 * m - 1) / (m * (1 - m))) ^ ((1 : ℝ) / 4) * 1
    kinkSuperHalfScale m 1 = (4 / 3 : ℝ) ^ ((1 : ℝ) / 4) ∧
      printedScale = (8 / 3 : ℝ) ^ ((1 : ℝ) / 4) ∧
      kinkSuperHalfScale m 1 ≠ printedScale := by
  intro m printedScale
  have htrue : kinkSuperHalfScale m 1 = (4 / 3 : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [kinkSuperHalfScale_def]
    dsimp [m]
    norm_num
  have hprint : printedScale = (8 / 3 : ℝ) ^ ((1 : ℝ) / 4) := by
    dsimp [printedScale, m]
    norm_num
  refine ⟨htrue, hprint, ?_⟩
  rw [htrue, hprint]
  intro h
  have h4 : ((4 / 3 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = ((8 / 3 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 :=
    congrArg (fun z : ℝ ↦ z ^ 4) h
  rw [← rpow_natCast ((4 / 3 : ℝ) ^ ((1 : ℝ) / 4)) 4, ← rpow_mul (by norm_num),
    ← rpow_natCast ((8 / 3 : ℝ) ^ ((1 : ℝ) / 4)) 4, ← rpow_mul (by norm_num)] at h4
  norm_num at h4

/-- Counterexample to Eq. (44) (`sghg4.tex:426`): at `m = 3/4, x = 0`, the true
stability potential is `V''(0, 3/4) = 1/2 > 0`, whereas the printed formula gives a negative
value because `+(4m(1 - m) - 1) sech²(t)` has the wrong sign on the `sech²(t)` term. -/
theorem erratum_eq_1_29b_counterexample :
    let m : ℝ := 3 / 4
    let s : ℝ := (cosh (kinkSuperHalfScale m 0))⁻¹
    let printedNum : ℝ :=
      (2 * m - 1) * (√(m * (1 - m)) * (1 + s ^ 2) - s) *
        (4 * m * (1 - m) + 2 * √(m * (1 - m)) * s + (4 * m * (1 - m) - 1) * s ^ 2)
    let printedDen : ℝ :=
      (2 * m * (1 - m) - 2 * √(m * (1 - m)) * s + (1 - 2 * m + 2 * m ^ 2) * s ^ 2) ^ 2
    kinkSuperHalfStabPotential m 0 = 1 / 2 ∧ printedNum / printedDen < 0 := by
  intro m s printedNum printedDen
  have htrue : kinkSuperHalfStabPotential m 0 = 1 / 2 := by
    rw [kinkSuperHalfStabPotential_zero (by norm_num [m])]
    norm_num [m]
  have hs1 : s = 1 := by
    dsimp [s]
    rw [kinkSuperHalfScale_zero, cosh_zero, inv_one]
  have hsqrt_pos : 0 < √(m * (1 - m)) := by
    dsimp [m]
    positivity
  have hsq : (2 * √(m * (1 - m))) ^ 2 = 3 / 4 := by
    rw [mul_pow, sq_sqrt (by norm_num [m])]
    norm_num [m]
  dsimp [m] at hsq ⊢
  have hsq_diff : 0 ≤ (2 * √(3 / 4 * (1 - 3 / 4)) - 1) ^ 2 := sq_nonneg _
  have hlin : (2 * √(3 / 4 * (1 - 3 / 4)) - 1) ^ 2 =
      (2 * √(3 / 4 * (1 - 3 / 4))) ^ 2 - 4 * √(3 / 4 * (1 - 3 / 4)) + 1 := by ring
  have hlt : 2 * √(3 / 4 * (1 - 3 / 4)) < 1 := by linarith
  have hnum_neg : printedNum < 0 := by
    dsimp [printedNum]
    rw [hs1]
    have h1 : 2 * m - 1 = 1 / 2 := by norm_num [m]
    have h2 : √(m * (1 - m)) * (1 + 1 ^ 2) - 1 = 2 * √(m * (1 - m)) - 1 := by ring
    have h3 : 4 * m * (1 - m) + 2 * √(m * (1 - m)) * 1 + (4 * m * (1 - m) - 1) * 1 ^ 2 =
        2 * √(m * (1 - m)) + 1 / 2 := by
      dsimp [m]
      ring
    rw [h1, h2, h3]
    exact mul_neg_of_neg_of_pos (by nlinarith) (by positivity)
  have hden_pos : 0 < printedDen := by
    dsimp [printedDen]
    rw [hs1]
    have hne : 2 * m * (1 - m) - 2 * √(m * (1 - m)) * 1 + (1 - 2 * m + 2 * m ^ 2) * 1 ^ 2 ≠ 0 := by
      intro hz
      have h1 : 2 * m * (1 - m) - 2 * √(m * (1 - m)) * 1 + (1 - 2 * m + 2 * m ^ 2) * 1 ^ 2 =
          1 - 2 * √(m * (1 - m)) := by
        dsimp [m]
        ring
      dsimp [m] at hz h1
      linarith
    exact sq_pos_of_ne_zero hne
  exact ⟨htrue, div_neg_of_neg_of_pos hnum_neg hden_pos⟩

end Papers.arxiv_2604_01663
