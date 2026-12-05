module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Johannes Hagel,
"Algebraic Detection of Tube Rupture via a Cubic Discriminant Criterion",
arXiv:2601.10736 (v1), https://arxiv.org/abs/2601.10736.
Original paper copyright (c) 2026 Johannes Hagel, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Data.Rat.Interval
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Six-Digit Elementary Bounds and Scaled Interval Transcendental Enclosures

Formalization of six-digit decimal bounds for `π` and `√2` together with rational scaling and
certified Taylor-enclosure operations (`sin`, `cos`, `exp`) built on canonical
`PaperLib.Data.Rat.Interval.ScaledInterval` at fixed-point scale `ivScale = 10⁶`, supporting
the benchmark numerical/analytical regime evaluations in Section 3 ("Results", `paper4.tex`,
lines 415--438 and 532--595; Figures 3--6) of Johannes Hagel,
*Algebraic Detection of Tube Rupture via a Cubic Discriminant Criterion* (`arXiv:2601.10736v1`).
All theorems are proved under standard Lean axioms.

## Main declarations

- **Six-digit bounds on `π` and `√2`**:
  `Papers.arxiv_2601_10736.Dynamics.pi_bounds_d6`,
  `Papers.arxiv_2601_10736.Dynamics.sqrt_two_bounds_d6`.
- **Fixed-point grid scale and rational scaling**:
  `Papers.arxiv_2601_10736.Dynamics.ivScale`,
  `Papers.arxiv_2601_10736.Dynamics.ivScale_pos`,
  `Papers.arxiv_2601_10736.Dynamics.sivScale`,
  `Papers.arxiv_2601_10736.Dynamics.mem_sivScale`.
- **Transcendental Taylor-enclosure interval operations (`sin`, `cos`, `exp`)**:
  `Papers.arxiv_2601_10736.Dynamics.sivSinSmall`,
  `Papers.arxiv_2601_10736.Dynamics.mem_sivSinSmall`,
  `Papers.arxiv_2601_10736.Dynamics.sivCosSmall`,
  `Papers.arxiv_2601_10736.Dynamics.mem_sivCosSmall`,
  `Papers.arxiv_2601_10736.Dynamics.sivExp`,
  `Papers.arxiv_2601_10736.Dynamics.mem_sivExp`.

## Source correspondence

From `paper4.tex` (`arXiv:2601.10736v1`, Section 3):
- Six-digit enclosures of `π` and `√2` used in the benchmark numerical evaluations
  (`Section 3`, lines 415--438 and 532--595): `pi_bounds_d6`, `sqrt_two_bounds_d6`.
- Rational scaling and sound Taylor enclosures of elementary transcendental functions
  (`sin`, `cos`, `exp`) at `10⁻⁶` grid resolution supporting the regime proofs in
  `BenchmarkRegimes`: `ivScale`, `sivScale`, `sivSinSmall`, `sivCosSmall`, `sivExp`, and their
  soundness theorems.
-/

public section

namespace Papers.arxiv_2601_10736.Dynamics

/-! ### 1. Six-Digit Decimal Enclosures for `π` and `√2` -/

/-- Six-digit decimal enclosure `3.141592 < π < 3.141593` (`paper4.tex`, Section 3). -/
theorem pi_bounds_d6 :
    (3141592 / 1000000 : ℝ) < Real.pi ∧ Real.pi < (3141593 / 1000000 : ℝ) :=
  ⟨by linarith [Real.pi_gt_d6], by linarith [Real.pi_lt_d6]⟩

/-- Six-digit decimal enclosure `1.414213 < √2 < 1.414214` (`paper4.tex`, Section 3). -/
theorem sqrt_two_bounds_d6 :
    (1414213 / 1000000 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < (1414214 / 1000000 : ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-! ### 2. Fixed-Point Scale and Rational Scaling on `ScaledInterval` -/

/-- Fixed-point decimal grid scale `10⁶` for `ScaledInterval` arithmetic. -/
@[expose]
def ivScale : ℕ := 1000000

/-- Positivity of the fixed-point grid scale `ivScale`. -/
theorem ivScale_pos : 0 < ivScale := by decide

private lemma ivScale_real_pos : (0 : ℝ) < (ivScale : ℝ) := Nat.cast_pos.mpr ivScale_pos

private lemma mem_ivScale_iff {I : ScaledInterval} {x : ℝ} :
    I.mem ivScale x ↔ (I.lo : ℝ) ≤ (ivScale : ℝ) * x ∧ (ivScale : ℝ) * x ≤ (I.hi : ℝ) := by
  rw [ScaledInterval.mem_def, div_le_iff₀ ivScale_real_pos, le_div_iff₀ ivScale_real_pos,
    mul_comm x]

/-- Sign-aware rational scaling of a `ScaledInterval` by `p / q` (`q > 0`). -/
@[expose]
def sivScale (p : ℤ) (q : ℕ) (A : ScaledInterval) : ScaledInterval :=
  if 0 ≤ p then
    ⟨ScaledInterval.floorDiv (p * A.lo) q, ScaledInterval.ceilDiv (p * A.hi) q⟩
  else
    ⟨ScaledInterval.floorDiv (p * A.hi) q, ScaledInterval.ceilDiv (p * A.lo) q⟩

/-- Soundness of `sivScale p q A` for `((p : ℝ) / (q : ℝ)) * x` when `0 < q`. -/
theorem mem_sivScale (p : ℤ) {q : ℕ} (hq : 0 < q) {x : ℝ} {A : ScaledInterval}
    (hx : A.mem ivScale x) :
    (sivScale p q A).mem ivScale (((p : ℝ) / (q : ℝ)) * x) := by
  have hq' : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hx' := mem_ivScale_iff.mp hx
  have hS : (ivScale : ℝ) * (((p : ℝ) / (q : ℝ)) * x) =
      ((p : ℝ) * ((ivScale : ℝ) * x)) / (q : ℝ) := by ring
  rw [mem_ivScale_iff, hS, le_div_iff₀ hq', div_le_iff₀ hq']
  dsimp only [sivScale]
  split_ifs with hp
  · have hp' : (0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have h1 := (le_div_iff₀ hq').mp (ScaledInterval.floorDiv_le_div (a := p * A.lo) hq)
    have h2 := (div_le_iff₀ hq').mp (ScaledInterval.div_le_ceilDiv (a := p * A.hi) hq)
    push_cast at h1 h2
    exact ⟨le_trans h1 (mul_le_mul_of_nonneg_left hx'.1 hp'),
      le_trans (mul_le_mul_of_nonneg_left hx'.2 hp') h2⟩
  · have hp' : (p : ℝ) ≤ 0 := by exact_mod_cast (lt_of_not_ge hp).le
    have h1 := (le_div_iff₀ hq').mp (ScaledInterval.floorDiv_le_div (a := p * A.hi) hq)
    have h2 := (div_le_iff₀ hq').mp (ScaledInterval.div_le_ceilDiv (a := p * A.lo) hq)
    push_cast at h1 h2
    exact ⟨le_trans h1 (mul_le_mul_of_nonpos_left hx'.2 hp'),
      le_trans (mul_le_mul_of_nonpos_left hx'.1 hp') h2⟩

/-! ### 3. Transcendental Taylor Enclosures (`sin`, `cos`, `exp`) -/

private lemma abs_mul_ivScale_le {x : ℝ} {X : ScaledInterval} (hx : X.mem ivScale x) :
    (ivScale : ℝ) * |x| ≤ (max |X.lo| |X.hi| : ℝ) := by
  have hx' := mem_ivScale_iff.mp hx
  rw [← abs_of_pos ivScale_real_pos, ← abs_mul, abs_le]
  exact ⟨le_trans (neg_le_neg (le_max_left _ _)) ((neg_abs_le (X.lo : ℝ)).trans hx'.1),
    le_trans hx'.2 ((le_abs_self (X.hi : ℝ)).trans (le_max_right _ _))⟩

private lemma cubic_sin_mono {S a b : ℝ} (hS : 0 < S) (ha : |a| ≤ S) (hb : |b| ≤ S)
    (hab : a ≤ b) :
    a - a ^ 3 / (6 * S ^ 2) ≤ b - b ^ 3 / (6 * S ^ 2) := by
  have h1 : 0 ≤ b - a := sub_nonneg.mpr hab
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  have hsqa : a ^ 2 ≤ S ^ 2 := by nlinarith
  have hsqb : b ^ 2 ≤ S ^ 2 := by nlinarith
  have hmul : a * b ≤ S ^ 2 := by nlinarith
  have hden : 0 < 6 * S ^ 2 := by positivity
  have h2 : 0 ≤ 1 - (b ^ 2 + b * a + a ^ 2) / (6 * S ^ 2) := by
    rw [sub_nonneg, div_le_one hden]
    nlinarith
  have hdiff : (b - b ^ 3 / (6 * S ^ 2)) - (a - a ^ 3 / (6 * S ^ 2)) =
      (b - a) * (1 - (b ^ 2 + b * a + a ^ 2) / (6 * S ^ 2)) := by ring
  linarith [mul_nonneg h1 h2]

/-- Degree-3 Taylor interval enclosure of `Real.sin x` for `|x| ≤ 1` with remainder
bound `|x|⁵ / 100`. -/
@[expose]
def sivSinSmall (X : ScaledInterval) : ScaledInterval :=
  let M := max |X.lo| |X.hi|
  let err := ScaledInterval.ceilDiv (M ^ 5) (100 * ivScale ^ 4)
  ⟨X.lo - ScaledInterval.ceilDiv (X.lo ^ 3) (6 * ivScale ^ 2) - err,
    X.hi - ScaledInterval.floorDiv (X.hi ^ 3) (6 * ivScale ^ 2) + err⟩

/-- Soundness of `sivSinSmall X` for `Real.sin x` when `X.mem ivScale x` and
`max |X.lo| |X.hi| ≤ ivScale` (so `|x| ≤ 1`). -/
theorem mem_sivSinSmall {x : ℝ} {X : ScaledInterval} (hx : X.mem ivScale x)
    (hM : max |X.lo| |X.hi| ≤ (ivScale : ℤ)) :
    (sivSinSmall X).mem ivScale (Real.sin x) := by
  have hS' := ivScale_real_pos
  have h6S2_pos : 0 < 6 * ivScale ^ 2 := by decide
  have h100S4_pos : 0 < 100 * ivScale ^ 4 := by decide
  have hx' := mem_ivScale_iff.mp hx
  have hM' : (max |X.lo| |X.hi| : ℝ) ≤ (ivScale : ℝ) := by exact_mod_cast hM
  have hx_abs := abs_mul_ivScale_le hx
  have hsb := Real.sin_bound (by have h1 := hx_abs.trans hM'; nlinarith [hS'])
  have herr_le : (ivScale : ℝ) * (|x| ^ 5 / 100) ≤
      (ScaledInterval.ceilDiv ((max |X.lo| |X.hi|) ^ 5) (100 * ivScale ^ 4) : ℝ) := by
    have hpow : ((ivScale : ℝ) * |x|) ^ 5 ≤ (max |X.lo| |X.hi| : ℝ) ^ 5 :=
      pow_le_pow_left₀ (by positivity) hx_abs 5
    have he := ScaledInterval.div_le_ceilDiv (a := (max |X.lo| |X.hi|) ^ 5) h100S4_pos
    push_cast at he
    have hscale : (ivScale : ℝ) * (|x| ^ 5 / 100) = ((ivScale : ℝ) * |x|) ^ 5 /
        (100 * (ivScale : ℝ) ^ 4) := by field_simp [hS'.ne']
    have hden_pos : (0 : ℝ) < 100 * (ivScale : ℝ) ^ 4 := by positivity
    rw [hscale]
    exact (div_le_div_of_nonneg_right hpow hden_pos.le).trans he
  have hXlo_le : |(X.lo : ℝ)| ≤ (ivScale : ℝ) := by
    have h1 : |(X.lo : ℝ)| ≤ max |(X.lo : ℝ)| |(X.hi : ℝ)| := le_max_left _ _
    have hM'' : max |(X.lo : ℝ)| |(X.hi : ℝ)| ≤ (ivScale : ℝ) := by exact_mod_cast hM
    exact h1.trans hM''
  have hXhi_le : |(X.hi : ℝ)| ≤ (ivScale : ℝ) := by
    have h1 : |(X.hi : ℝ)| ≤ max |(X.lo : ℝ)| |(X.hi : ℝ)| := le_max_right _ _
    have hM'' : max |(X.lo : ℝ)| |(X.hi : ℝ)| ≤ (ivScale : ℝ) := by exact_mod_cast hM
    exact h1.trans hM''
  have hx_bound : |(ivScale : ℝ) * x| ≤ (ivScale : ℝ) :=
    abs_le.mpr ⟨by linarith [(abs_le.mp hXlo_le).1, hx'.1],
      by linarith [(abs_le.mp hXhi_le).2, hx'.2]⟩
  have hmono_lo := cubic_sin_mono hS' hXlo_le hx_bound hx'.1
  have hmono_hi := cubic_sin_mono hS' hx_bound hXhi_le hx'.2
  have hdiv_lo : (X.lo : ℝ) ^ 3 / (6 * (ivScale : ℝ) ^ 2) ≤
      (ScaledInterval.ceilDiv (X.lo ^ 3) (6 * ivScale ^ 2) : ℝ) := by
    have h := ScaledInterval.div_le_ceilDiv (a := X.lo ^ 3) h6S2_pos
    push_cast at h
    exact h
  have hdiv_hi : (ScaledInterval.floorDiv (X.hi ^ 3) (6 * ivScale ^ 2) : ℝ) ≤
      (X.hi : ℝ) ^ 3 / (6 * (ivScale : ℝ) ^ 2) := by
    have h := ScaledInterval.floorDiv_le_div (a := X.hi ^ 3) h6S2_pos
    push_cast at h
    exact h
  have hs_lo := mul_le_mul_of_nonneg_left (abs_le.mp hsb).1 hS'.le
  have hs_hi := mul_le_mul_of_nonneg_left (abs_le.mp hsb).2 hS'.le
  have hid : (ivScale : ℝ) * (x - x ^ 3 / 6) =
      (ivScale : ℝ) * x - ((ivScale : ℝ) * x) ^ 3 / (6 * (ivScale : ℝ) ^ 2) := by
    field_simp [hS'.ne']
  rw [mem_ivScale_iff]
  dsimp only [sivSinSmall]
  push_cast
  exact ⟨by nlinarith, by nlinarith⟩

/-- Degree-2 Taylor interval enclosure of `Real.cos x` for `|x| ≤ 1` with remainder
bound `5 |x|⁴ / 96`. -/
@[expose]
def sivCosSmall (X : ScaledInterval) : ScaledInterval :=
  let M := max |X.lo| |X.hi|
  let err := ScaledInterval.ceilDiv (5 * M ^ 4) (96 * ivScale ^ 3)
  let X2 := X.sq ivScale
  ⟨(ivScale : ℤ) - ScaledInterval.ceilDiv X2.hi 2 - err,
    (ivScale : ℤ) - ScaledInterval.floorDiv X2.lo 2 + err⟩

/-- Soundness of `sivCosSmall X` for `Real.cos x` when `X.mem ivScale x` and
`max |X.lo| |X.hi| ≤ ivScale` (so `|x| ≤ 1`). -/
theorem mem_sivCosSmall {x : ℝ} {X : ScaledInterval} (hx : X.mem ivScale x)
    (hM : max |X.lo| |X.hi| ≤ (ivScale : ℤ)) :
    (sivCosSmall X).mem ivScale (Real.cos x) := by
  have hS' := ivScale_real_pos
  have h2_pos : 0 < 2 := by decide
  have h96S3_pos : 0 < 96 * ivScale ^ 3 := by decide
  have hM' : (max |X.lo| |X.hi| : ℝ) ≤ (ivScale : ℝ) := by exact_mod_cast hM
  have hx_abs := abs_mul_ivScale_le hx
  have hcb := Real.cos_bound (by have h1 := hx_abs.trans hM'; nlinarith [hS'])
  have herr_le : (ivScale : ℝ) * (|x| ^ 4 * (5 / 96)) ≤
      (ScaledInterval.ceilDiv (5 * (max |X.lo| |X.hi|) ^ 4) (96 * ivScale ^ 3) : ℝ) := by
    have hpow : ((ivScale : ℝ) * |x|) ^ 4 ≤ (max |X.lo| |X.hi| : ℝ) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hx_abs 4
    have he := ScaledInterval.div_le_ceilDiv (a := 5 * (max |X.lo| |X.hi|) ^ 4) h96S3_pos
    push_cast at he
    have hscale : (ivScale : ℝ) * (|x| ^ 4 * (5 / 96)) =
        5 * ((ivScale : ℝ) * |x|) ^ 4 / (96 * (ivScale : ℝ) ^ 3) := by
      field_simp [hS'.ne']
    have hden_pos : (0 : ℝ) < 96 * (ivScale : ℝ) ^ 3 := by positivity
    rw [hscale]
    exact (div_le_div_of_nonneg_right (by linarith) hden_pos.le).trans he
  have hx2 := mem_ivScale_iff.mp (X.mem_sq ivScale_pos hx)
  have h2lo : (ScaledInterval.floorDiv (X.sq ivScale).lo 2 : ℝ) ≤
      ((X.sq ivScale).lo : ℝ) / 2 := by
    simpa using ScaledInterval.floorDiv_le_div (a := (X.sq ivScale).lo) h2_pos
  have h2hi : ((X.sq ivScale).hi : ℝ) / 2 ≤
      (ScaledInterval.ceilDiv (X.sq ivScale).hi 2 : ℝ) := by
    simpa using ScaledInterval.div_le_ceilDiv (a := (X.sq ivScale).hi) h2_pos
  have hc_lo := mul_le_mul_of_nonneg_left (abs_le.mp hcb).1 hS'.le
  have hc_hi := mul_le_mul_of_nonneg_left (abs_le.mp hcb).2 hS'.le
  rw [mem_ivScale_iff]
  dsimp only [sivCosSmall]
  push_cast
  exact ⟨by nlinarith [hx2.2], by nlinarith [hx2.1]⟩

/-- Degree-4 Taylor interval enclosure of `Real.exp y` for `|y| ≤ 1 / 4` using monotonicity
of `Real.exp` and a uniform remainder bound `10⁻⁵`. -/
@[expose]
def sivExp (Y : ScaledInterval) : ScaledInterval :=
  let pLo (y : ℤ) : ℤ :=
    (ivScale : ℤ) + y + ScaledInterval.floorDiv (y ^ 2) (2 * ivScale) +
      ScaledInterval.floorDiv (y ^ 3) (6 * ivScale ^ 2) +
      ScaledInterval.floorDiv (y ^ 4) (24 * ivScale ^ 3)
  let pHi (y : ℤ) : ℤ :=
    (ivScale : ℤ) + y + ScaledInterval.ceilDiv (y ^ 2) (2 * ivScale) +
      ScaledInterval.ceilDiv (y ^ 3) (6 * ivScale ^ 2) +
      ScaledInterval.ceilDiv (y ^ 4) (24 * ivScale ^ 3)
  let err := ScaledInterval.ceilDiv (ivScale : ℤ) 100000
  ⟨pLo Y.lo - err, pHi Y.hi + err⟩

/-- Soundness of `sivExp Y` for `Real.exp y` when `Y.mem ivScale y` and
`-(ivScale / 4) ≤ Y.lo` and `Y.hi ≤ ivScale / 4` (so `|y| ≤ 1 / 4`). -/
theorem mem_sivExp {y : ℝ} {Y : ScaledInterval} (hy : Y.mem ivScale y)
    (hY1 : -((ivScale : ℤ) / 4) ≤ Y.lo) (hY2 : Y.hi ≤ (ivScale : ℤ) / 4) :
    (sivExp Y).mem ivScale (Real.exp y) := by
  have hS' := ivScale_real_pos
  have h2S_pos : 0 < 2 * ivScale := by decide
  have h6S2_pos : 0 < 6 * ivScale ^ 2 := by decide
  have h24S3_pos : 0 < 24 * ivScale ^ 3 := by decide
  have h100k_pos : 0 < 100000 := by decide
  have hy' := mem_ivScale_iff.mp hy
  have hY1' : -((ivScale : ℝ) / 4) ≤ (Y.lo : ℝ) := by
    have : -((ivScale : ℤ) / 4) = -250000 := by decide
    have hY1'' : (-250000 : ℤ) ≤ Y.lo := by linarith
    have h1 : (-250000 : ℝ) ≤ (Y.lo : ℝ) := by exact_mod_cast hY1''
    have h2 : (ivScale : ℝ) = 1000000 := by norm_num [ivScale]
    linarith
  have hY2' : (Y.hi : ℝ) ≤ (ivScale : ℝ) / 4 := by
    have : (ivScale : ℤ) / 4 = 250000 := by decide
    have hY2'' : Y.hi ≤ (250000 : ℤ) := by linarith
    have h1 : (Y.hi : ℝ) ≤ (250000 : ℝ) := by exact_mod_cast hY2''
    have h2 : (ivScale : ℝ) = 1000000 := by norm_num [ivScale]
    linarith
  have hle : (Y.lo : ℝ) ≤ Y.hi := hy'.1.trans hy'.2
  have htaylor : ∀ z : ℝ, |z| ≤ 1 / 4 →
      |Real.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24)| ≤ 1 / 100000 := by
    intro z hz
    have hb := Real.exp_bound (hz.trans (by norm_num)) (n := 5) (by decide)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
      div_one] at hb
    have hpow5 :
        |z| ^ 5 * ((Nat.succ 5 : ℝ) / ((Nat.factorial 5 : ℝ) * 5)) ≤ 1 / 100000 := by
      have h5 : |z| ^ 5 ≤ (1 / 4 : ℝ) ^ 5 := pow_le_pow_left₀ (abs_nonneg z) hz 5
      have hfac : (Nat.succ 5 : ℝ) / ((Nat.factorial 5 : ℝ) * 5) = 1 / 100 := by
        simp [Nat.factorial]; norm_num
      rw [hfac]; linarith
    exact hb.trans hpow5
  have hz1 : |(Y.lo : ℝ) / (ivScale : ℝ)| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos hS', div_le_iff₀ hS', abs_le]
    exact ⟨by linarith, by linarith⟩
  have hz2 : |(Y.hi : ℝ) / (ivScale : ℝ)| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos hS', div_le_iff₀ hS', abs_le]
    exact ⟨by linarith, by linarith⟩
  have h1 := mul_le_mul_of_nonneg_left (abs_le.mp (htaylor _ hz1)).1 hS'.le
  have h2 := mul_le_mul_of_nonneg_left (abs_le.mp (htaylor _ hz2)).2 hS'.le
  have hm1 : Real.exp ((Y.lo : ℝ) / (ivScale : ℝ)) ≤ Real.exp y :=
    Real.exp_le_exp.mpr hy.1
  have hm2 : Real.exp y ≤ Real.exp ((Y.hi : ℝ) / (ivScale : ℝ)) :=
    Real.exp_le_exp.mpr hy.2
  have hp1_eq : (ivScale : ℝ) * (1 + (Y.lo : ℝ) / (ivScale : ℝ) +
      ((Y.lo : ℝ) / (ivScale : ℝ)) ^ 2 / 2 + ((Y.lo : ℝ) / (ivScale : ℝ)) ^ 3 / 6 +
      ((Y.lo : ℝ) / (ivScale : ℝ)) ^ 4 / 24) =
      (ivScale : ℝ) + (Y.lo : ℝ) + (Y.lo : ℝ) ^ 2 / (2 * (ivScale : ℝ)) +
      (Y.lo : ℝ) ^ 3 / (6 * (ivScale : ℝ) ^ 2) + (Y.lo : ℝ) ^ 4 / (24 * (ivScale : ℝ) ^ 3) := by
    field_simp [hS'.ne']
  have hp2_eq : (ivScale : ℝ) * (1 + (Y.hi : ℝ) / (ivScale : ℝ) +
      ((Y.hi : ℝ) / (ivScale : ℝ)) ^ 2 / 2 + ((Y.hi : ℝ) / (ivScale : ℝ)) ^ 3 / 6 +
      ((Y.hi : ℝ) / (ivScale : ℝ)) ^ 4 / 24) =
      (ivScale : ℝ) + (Y.hi : ℝ) + (Y.hi : ℝ) ^ 2 / (2 * (ivScale : ℝ)) +
      (Y.hi : ℝ) ^ 3 / (6 * (ivScale : ℝ) ^ 2) + (Y.hi : ℝ) ^ 4 / (24 * (ivScale : ℝ) ^ 3) := by
    field_simp [hS'.ne']
  have hlo2 : (ScaledInterval.floorDiv (Y.lo ^ 2) (2 * ivScale) : ℝ) ≤
      (Y.lo : ℝ) ^ 2 / (2 * (ivScale : ℝ)) := by
    have h := ScaledInterval.floorDiv_le_div (a := Y.lo ^ 2) h2S_pos
    push_cast at h; exact h
  have hlo3 : (ScaledInterval.floorDiv (Y.lo ^ 3) (6 * ivScale ^ 2) : ℝ) ≤
      (Y.lo : ℝ) ^ 3 / (6 * (ivScale : ℝ) ^ 2) := by
    have h := ScaledInterval.floorDiv_le_div (a := Y.lo ^ 3) h6S2_pos
    push_cast at h; exact h
  have hlo4 : (ScaledInterval.floorDiv (Y.lo ^ 4) (24 * ivScale ^ 3) : ℝ) ≤
      (Y.lo : ℝ) ^ 4 / (24 * (ivScale : ℝ) ^ 3) := by
    have h := ScaledInterval.floorDiv_le_div (a := Y.lo ^ 4) h24S3_pos
    push_cast at h; exact h
  have hhi2 : (Y.hi : ℝ) ^ 2 / (2 * (ivScale : ℝ)) ≤
      (ScaledInterval.ceilDiv (Y.hi ^ 2) (2 * ivScale) : ℝ) := by
    have h := ScaledInterval.div_le_ceilDiv (a := Y.hi ^ 2) h2S_pos
    push_cast at h; exact h
  have hhi3 : (Y.hi : ℝ) ^ 3 / (6 * (ivScale : ℝ) ^ 2) ≤
      (ScaledInterval.ceilDiv (Y.hi ^ 3) (6 * ivScale ^ 2) : ℝ) := by
    have h := ScaledInterval.div_le_ceilDiv (a := Y.hi ^ 3) h6S2_pos
    push_cast at h; exact h
  have hhi4 : (Y.hi : ℝ) ^ 4 / (24 * (ivScale : ℝ) ^ 3) ≤
      (ScaledInterval.ceilDiv (Y.hi ^ 4) (24 * ivScale ^ 3) : ℝ) := by
    have h := ScaledInterval.div_le_ceilDiv (a := Y.hi ^ 4) h24S3_pos
    push_cast at h; exact h
  have herr : (ivScale : ℝ) * (1 / 100000) ≤
      (ScaledInterval.ceilDiv (ivScale : ℤ) 100000 : ℝ) := by
    have he := ScaledInterval.div_le_ceilDiv (a := (ivScale : ℤ)) h100k_pos
    push_cast at he
    linarith
  rw [mem_ivScale_iff]
  dsimp only [sivExp]
  push_cast
  exact ⟨by nlinarith, by nlinarith⟩

end Papers.arxiv_2601_10736.Dynamics

end
