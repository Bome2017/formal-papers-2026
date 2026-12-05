module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin R. Albrecht, Benjamin Benčina,
   Russell W. F. Lai, "Algorithms for Sampling Self-Orthogonal and Totally Self-Orthogonal Codes
   in Odd Characteristic", arXiv:2610.08664 (v1), https://arxiv.org/abs/2610.08664. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_08664.TotalOrthogonality
public import Papers.arxiv_2610_08664.GaloisSquareClasses
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rate Limits of Permutation Code Equivalence over Extension Fields

Formalizes Section 5.2 (`\label{sec:totalhollow:limits}`) and the concluding distinguishability
remark of Section 5.3 (`\label{sec:total:arith}`) of Albrecht–Benčina–Lai (`arXiv:2610.08664v1`),
under standard Lean axioms:

1. **Battagliola–Mora–Santini attack threshold (`\label{cor:attack}`)**: For `1 ≤ d`, `h ≤ k`,
   `2 * d * k ≤ n`, and `n < Nat.choose (k + 1) 2`, proves `4 * d * k < k * (k + 1)`,
   `(2 * d : ℤ) ^ 2 - d < d * k`, `2 * d * (4 * d - 1) < n`, `8 * d ^ 2 ≤ n`, and
   `(d : ℝ) ≤ Real.sqrt ((n : ℝ) / 8)`, plus `(d : ℝ) < √(n / 8) → 2 * d * (4 * d - 1) < n` and
   sharpness witnesses at `(2, 8, 32)` and `(2, 7, 28)`.
2. **Frobenius sample amplification rate bound (`\label{cor:rate}`)**: Defines
   `amplificationSamples r = 1 / (r * (1 - r))`, proves `r ∈ Set.Ioo 0 1`,
   `4 ≤ amplificationSamples r`, and `d < ⌊amplificationSamples r⌋ + 1 ↔ (d : ℝ) ≤
   amplificationSamples r` for `0 < k < n`, `r = k / n` (also implied by `r ≤ 1 / (2 * d)`).
3. **Tightness and slack of `1 / (2d)` (`\label{lem:tight}`, `\label{fig:tight}`)**: Defines
   `tightSampleBound r = 1 / (2 * r * (1 - r))` and `tightSlackPoly d r = r ^ 2 - r + 1 / (2d)`,
   proves strict convexity and the unique minimum at `r = 1 / 2`,
   `(d : ℝ) < tightSampleBound r ↔ 0 < tightSlackPoly d r` on `(0, 1)`, positivity at `1 / (2d)`,
   the slack bound `n > 2d(d - 1) + 2d * √(d^2 - 2d)` for `1 / (2d) + 1 / n`, and exact
   curves/intervals for `d ∈ {3, 5, 7}`.
4. **Non-tightness and Galois square-class distinguishers**: Shows `2 * d * (4 * d - 1) < n`
   implies the slack bound of `\label{lem:tight}`, and links
   `f27_galoisSquareClass_distinguisher_witness` (`d = 3`) vs.
   `galoisSquareClass_half_finrank_eq_one` (`d = 2`).

## Source correspondence

* `self-orthogonal.tex` (`arXiv:2610.08664v1`):
  `\label{cor:attack}`, `\label{cor:rate}`, `\label{lem:tight}`, `\label{fig:tight}`, non-tightness
  remark, and Galois square-class distinguishability remark.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_08664

open TauCeti (LinearCode)

/-! ### 1. Battagliola–Mora–Santini Rate Attack Bound (`cor:attack`) -/

section AttackBound

/-- Under `h ≤ k`, the hull-level non-linearizability condition `n < Nat.choose (h + 1) 2` implies
`n < Nat.choose (k + 1) 2`, formalizing the `h = k` reduction in `\label{cor:attack}`. -/
theorem cor_attack_hull_reduction {n k h : ℕ} (hhk : h ≤ k)
    (hbms : n < Nat.choose (h + 1) 2) : n < Nat.choose (k + 1) 2 :=
  lt_of_lt_of_le hbms (Nat.choose_le_choose 2 (Nat.add_le_add_right hhk 1))

/-- Necessary degree/length condition from `\label{cor:attack}`: for `1 ≤ d`, `h ≤ k`,
`2 * d * k ≤ n`, and `n < Nat.choose (k + 1) 2`, proves `2 * d * h ≤ n`,
`Nat.choose (h + 1) 2 ≤ Nat.choose (k + 1) 2`, `4 * d * k < k * (k + 1)`, `4 * d ≤ k`,
`(2 * d : ℤ) ^ 2 - d < d * k`, `2 * d * (4 * d - 1) < n`, `8 * d ^ 2 ≤ n`, and
`(d : ℝ) ≤ Real.sqrt ((n : ℝ) / 8)`. -/
theorem cor_attack {n k h d : ℕ} (hd : 1 ≤ d) (hhk : h ≤ k) (hn : 2 * d * k ≤ n)
    (hbms : n < Nat.choose (k + 1) 2) :
    2 * d * h ≤ n ∧ Nat.choose (h + 1) 2 ≤ Nat.choose (k + 1) 2 ∧
      4 * d * k < k * (k + 1) ∧ 4 * d ≤ k ∧
      (2 * d : ℤ) ^ 2 - (d : ℤ) < (d : ℤ) * (k : ℤ) ∧
      2 * d * (4 * d - 1) < n ∧ 8 * d ^ 2 ≤ n ∧ (d : ℝ) ≤ Real.sqrt ((n : ℝ) / 8) := by
  have h2dh : 2 * d * h ≤ n := le_trans (Nat.mul_le_mul_left (2 * d) hhk) hn
  have hch_le : Nat.choose (h + 1) 2 ≤ Nat.choose (k + 1) 2 :=
    Nat.choose_le_choose 2 (Nat.add_le_add_right hhk 1)
  have hch_eq : Nat.choose (k + 1) 2 = k * (k + 1) / 2 := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]
  have h2n : 2 * n < k * (k + 1) := by
    have hlt : n < k * (k + 1) / 2 := hch_eq ▸ hbms
    omega
  have h4dk : 4 * d * k < k * (k + 1) := lt_of_le_of_lt (by linarith) h2n
  have h4d_le_k : 4 * d ≤ k := by
    have h4dk' : 4 * d * k < (k + 1) * k := by rw [mul_comm (k + 1)]; exact h4dk
    exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right h4dk')
  have hz_ineq : (2 * d : ℤ) ^ 2 - (d : ℤ) < (d : ℤ) * (k : ℤ) := by
    have hd_pos : (0 : ℤ) < d := by exact_mod_cast hd
    have hk_ge : (4 * d : ℤ) ≤ k := by exact_mod_cast h4d_le_k
    nlinarith
  have h8d2 : 8 * d ^ 2 ≤ n :=
    calc
      8 * d ^ 2 = 2 * d * (4 * d) := by ring
      _ ≤ 2 * d * k := Nat.mul_le_mul_left (2 * d) h4d_le_k
      _ ≤ n := hn
  have hnat_bound : 2 * d * (4 * d - 1) < n := by
    have hsub : 4 * d - 1 < 4 * d := Nat.sub_lt (by omega) one_pos
    have hle : 2 * d * (4 * d) ≤ n := by linarith
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hsub (by omega)) hle
  have hsqrt : (d : ℝ) ≤ Real.sqrt ((n : ℝ) / 8) := by
    have hcast : ((8 * d ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h8d2
    push_cast at hcast
    exact Real.le_sqrt_of_sq_le (by linarith)
  exact ⟨h2dh, hch_le, h4dk, h4d_le_k, hz_ineq, hnat_bound, h8d2, hsqrt⟩

/-- Equivalence between `(d : ℝ) < Real.sqrt ((n : ℝ) / 8)` and `8 * d ^ 2 < n`. -/
theorem lt_sqrt_div_eight_iff (d n : ℕ) :
    (d : ℝ) < Real.sqrt ((n : ℝ) / 8) ↔ 8 * d ^ 2 < n := by
  rw [Real.lt_sqrt (Nat.cast_nonneg d)]
  constructor
  · intro h
    have hcast : ((8 * d ^ 2 : ℕ) : ℝ) < (n : ℝ) := by push_cast; linarith
    exact_mod_cast hcast
  · intro h
    have hcast : ((8 * d ^ 2 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast h
    push_cast at hcast; linarith

/-- Replacing `4 * d - 1` by `4 * d` shows that `(d : ℝ) < Real.sqrt ((n : ℝ) / 8)` implies
`2 * d * (4 * d - 1) < n`, matching the final step of `\label{cor:attack}`. -/
theorem cor_attack_of_lt_sqrt_div_eight {d n : ℕ} (hsqrt : (d : ℝ) < Real.sqrt ((n : ℝ) / 8)) :
    2 * d * (4 * d - 1) < n := by
  have hle : 2 * d * (4 * d - 1) ≤ 8 * d ^ 2 :=
    (Nat.mul_le_mul_left (2 * d) (Nat.sub_le _ 1)).trans_eq (by ring)
  exact lt_of_le_of_lt hle ((lt_sqrt_div_eight_iff d n).mp hsqrt)

/-- Under the strict rate bound `2 * d * k < n` (and `1 ≤ d`, `n < Nat.choose (k + 1) 2`), the
strict square-root estimate `(d : ℝ) < Real.sqrt ((n : ℝ) / 8)` holds. -/
theorem cor_attack_strict_sqrt {n k h d : ℕ} (hd : 1 ≤ d) (hhk : h ≤ k) (hn : 2 * d * k < n)
    (hbms : n < Nat.choose (k + 1) 2) : (d : ℝ) < Real.sqrt ((n : ℝ) / 8) := by
  have h4dk : 4 * d ≤ k := (cor_attack hd hhk hn.le hbms).2.2.2.1
  have h8d2 : 8 * d ^ 2 < n :=
    lt_of_le_of_lt ((show 8 * d ^ 2 = 2 * d * (4 * d) by ring) ▸
      Nat.mul_le_mul_left (2 * d) h4dk) hn
  exact (lt_sqrt_div_eight_iff d n).mpr h8d2

/-- Sharpness witnesses for `\label{cor:attack}`: `(2, 8, 32)` satisfies `2 * d * k ≤ n`,
`n < Nat.choose (k + 1) 2`, and `2 * d * (4 * d - 1) < n` with `(2 : ℝ) = √(32 / 8)`, while
`(2, 7, 28)` satisfies `2 * d * k ≤ n` and fails both `n < Nat.choose (k + 1) 2` and
`2 * d * (4 * d - 1) < n`. -/
theorem cor_attack_sharpness :
    (1 ≤ 2 ∧ 2 * 2 * 8 ≤ 32 ∧ 32 < Nat.choose (8 + 1) 2 ∧ 2 * 2 * (4 * 2 - 1) < 32 ∧
      (2 : ℝ) = Real.sqrt ((32 : ℝ) / 8)) ∧
    (2 * 2 * 7 ≤ 28 ∧ ¬ (28 < Nat.choose (7 + 1) 2) ∧ ¬ (2 * 2 * (4 * 2 - 1) < 28)) := by
  refine ⟨⟨by decide, by decide, by decide, by decide, ?_⟩, by decide, by decide, by decide⟩
  rw [show (32 : ℝ) / 8 = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

end AttackBound

/-! ### 2. Frobenius Sample Amplification Rate Bound (`cor:rate`) -/

section AmplificationRate

/-- Number of samples `1 / (r * (1 - r))` required by the linearization attack at rate `r`. -/
def amplificationSamples (r : ℝ) : ℝ :=
  1 / (r * (1 - r))

/-- Explicit unfolding of `amplificationSamples`. -/
theorem amplificationSamples_def :
    amplificationSamples = fun r : ℝ ↦ 1 / (r * (1 - r)) := by rfl

/-- Evaluation of `amplificationSamples` at `r : ℝ`. -/
@[simp, grind =] theorem amplificationSamples_apply (r : ℝ) :
    amplificationSamples r = 1 / (r * (1 - r)) := by rfl

/-- Tighter asymptotic sample threshold `t(r) = 1 / (2 * r * (1 - r))` from `\label{lem:tight}`. -/
def tightSampleBound (r : ℝ) : ℝ :=
  1 / (2 * r * (1 - r))

/-- Explicit unfolding of `tightSampleBound`. -/
theorem tightSampleBound_def :
    tightSampleBound = fun r : ℝ ↦ 1 / (2 * r * (1 - r)) := by rfl

/-- Evaluation of `tightSampleBound` at `r : ℝ`. -/
@[simp, grind =] theorem tightSampleBound_apply (r : ℝ) :
    tightSampleBound r = 1 / (2 * r * (1 - r)) := by rfl

/-- For every `r ∈ (0, 1)`, `0 < amplificationSamples r` and `4 ≤ amplificationSamples r`. -/
theorem four_le_amplificationSamples {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    0 < amplificationSamples r ∧ 4 ≤ amplificationSamples r := by
  have hprod_pos : 0 < r * (1 - r) := mul_pos hr.1 (sub_pos.mpr hr.2)
  have hprod_le : r * (1 - r) ≤ 1 / 4 := by linarith [sq_nonneg (r - 1 / 2)]
  rw [amplificationSamples_apply]
  exact ⟨one_div_pos.mpr hprod_pos, (le_div_iff₀ hprod_pos).mpr (by linarith)⟩

/-- For `r ∈ (0, 1)`, `d < Nat.floor (amplificationSamples r) + 1 ↔ (d : ℝ) ≤ amplificationSamples
r`. -/
theorem lt_floor_add_one_amplificationSamples_iff {r : ℝ} (hr : r ∈ Set.Ioo 0 1) (d : ℕ) :
    d < Nat.floor (amplificationSamples r) + 1 ↔ (d : ℝ) ≤ amplificationSamples r := by
  rw [Nat.lt_succ_iff, Nat.le_floor_iff (four_le_amplificationSamples hr).1.le]

/-- **Frobenius sample amplification rate bound (`\label{cor:rate}`)**: for `0 < k < n`,
`r = k / n`, and `d : ℕ`, `r ∈ (0, 1)` with `4 ≤ amplificationSamples r`,
`d < ⌊amplificationSamples r⌋ + 1 ↔ (d : ℝ) < ⌊amplificationSamples r⌋ + 1`, and either
`(d : ℝ) ≤ amplificationSamples r` or `(d : ℝ) ≤ tightSampleBound r` suffices for
`d < ⌊amplificationSamples r⌋ + 1`. -/
theorem cor_rate {k n : ℕ} (hk : 0 < k) (hkn : k < n) (d : ℕ) :
    let r : ℝ := (k : ℝ) / (n : ℝ)
    (r ∈ Set.Ioo 0 1 ∧ 0 < amplificationSamples r ∧ 4 ≤ amplificationSamples r) ∧
    (d < Nat.floor (amplificationSamples r) + 1 ↔
      (d : ℝ) < (Nat.floor (amplificationSamples r) : ℝ) + 1) ∧
    ((d : ℝ) ≤ amplificationSamples r → d < Nat.floor (amplificationSamples r) + 1) ∧
    ((d : ℝ) ≤ tightSampleBound r →
      d < Nat.floor (amplificationSamples r) + 1 ∧
      d < Nat.floor (tightSampleBound r) + 1) := by
  intro r
  have hk_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_trans hk hkn)
  have hr : r ∈ Set.Ioo 0 1 :=
    ⟨div_pos hk_real hn_real, (div_lt_one hn_real).mpr (Nat.cast_lt.mpr hkn)⟩
  have h4 := four_le_amplificationSamples hr
  refine ⟨⟨hr, h4.1, h4.2⟩, by exact_mod_cast Iff.rfl,
    (lt_floor_add_one_amplificationSamples_iff hr d).mpr, fun hd_tight ↦ ?_⟩
  have hpos1 : 0 < r * (1 - r) := mul_pos hr.1 (sub_pos.mpr hr.2)
  have hpos2 : 0 < 2 * r * (1 - r) := by linarith
  have htight_nn : 0 ≤ tightSampleBound r := by
    rw [tightSampleBound_apply]; exact (one_div_pos.mpr hpos2).le
  have htight_le : tightSampleBound r ≤ amplificationSamples r := by
    rw [tightSampleBound_apply, amplificationSamples_apply]
    exact one_div_le_one_div_of_le hpos1 (by linarith)
  exact ⟨(lt_floor_add_one_amplificationSamples_iff hr d).mpr (hd_tight.trans htight_le),
    Nat.lt_succ_iff.mpr ((Nat.le_floor_iff htight_nn).mpr hd_tight)⟩

/-- Limiting the rate by `0 < r ≤ 1 / (2 * d)` (with `1 ≤ d`) ensures `r ∈ (0, 1)`,
`(d : ℝ) < tightSampleBound r`, and `d < Nat.floor (amplificationSamples r) + 1`. -/
theorem lt_tightSampleBound_of_rate_le_half_inv {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr0 : 0 < r)
    (hr_le : r ≤ 1 / (2 * (d : ℝ))) :
    r ∈ Set.Ioo 0 1 ∧ (d : ℝ) < tightSampleBound r ∧
      d < Nat.floor (amplificationSamples r) + 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hr_half : r ≤ 1 / 2 := le_trans hr_le (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hr : r ∈ Set.Ioo 0 1 := ⟨hr0, by linarith⟩
  have hprod_pos : 0 < 2 * r * (1 - r) := by nlinarith
  have h2r_le : 2 * (d : ℝ) * r ≤ 1 := by
    calc 2 * (d : ℝ) * r ≤ 2 * (d : ℝ) * (1 / (2 * (d : ℝ))) :=
          mul_le_mul_of_nonneg_left hr_le (by positivity)
      _ = 1 := by field_simp
  have h2d_prod_lt : 2 * (d : ℝ) * r * (1 - r) < 1 := by
    have hmul :=
      mul_lt_mul_of_pos_left (by linarith : 1 - r < 1) (by positivity : 0 < 2 * (d : ℝ) * r)
    linarith
  have hlt_tight : (d : ℝ) < tightSampleBound r := by
    rw [tightSampleBound_apply, lt_div_iff₀ hprod_pos]; linarith
  have hlt_amp : (d : ℝ) ≤ amplificationSamples r := by
    rw [amplificationSamples_apply]; refine hlt_tight.le.trans ?_
    rw [tightSampleBound_apply]
    exact one_div_le_one_div_of_le (mul_pos hr0 (sub_pos.mpr hr.2)) (by linarith)
  exact ⟨hr, hlt_tight, (lt_floor_add_one_amplificationSamples_iff hr d).mpr hlt_amp⟩

end AmplificationRate

/-! ### 3. Tightness and Slack of the `1 / (2 * d)` Rate Bound (`lem:tight`, `fig:tight`) -/

section Tightness

/-- The quadratic slack polynomial `f_d(r) = r^2 - r + 1 / (2d)` from `\label{lem:tight}` and
`\label{fig:tight}`. -/
def tightSlackPoly (d : ℕ) (r : ℝ) : ℝ :=
  r ^ 2 - r + 1 / (2 * (d : ℝ))

/-- Explicit unfolding of `tightSlackPoly`. -/
theorem tightSlackPoly_def (d : ℕ) :
    tightSlackPoly d = fun r : ℝ ↦ r ^ 2 - r + 1 / (2 * (d : ℝ)) := by rfl

/-- Evaluation of `tightSlackPoly d` at `r : ℝ`. -/
@[simp, grind =] theorem tightSlackPoly_apply (d : ℕ) (r : ℝ) :
    tightSlackPoly d r = r ^ 2 - r + 1 / (2 * (d : ℝ)) := by rfl

/-- Completion-of-squares and unique global minimum of `tightSlackPoly d` at `r = 1 / 2`. -/
theorem tightSlackPoly_strictMin (d : ℕ) (r : ℝ) :
    tightSlackPoly d r = (r - 1 / 2) ^ 2 + (1 / (2 * (d : ℝ)) - 1 / 4) ∧
      tightSlackPoly d (1 / 2) ≤ tightSlackPoly d r ∧
      (r ≠ 1 / 2 → tightSlackPoly d (1 / 2) < tightSlackPoly d r) := by
  have hsq : tightSlackPoly d r = (r - 1 / 2) ^ 2 + (1 / (2 * (d : ℝ)) - 1 / 4) := by
    rw [tightSlackPoly_apply]; ring
  have hhalf : tightSlackPoly d (1 / 2) = 1 / (2 * (d : ℝ)) - 1 / 4 := by
    rw [tightSlackPoly_apply]; ring
  refine ⟨hsq, by rw [hsq, hhalf]; linarith [sq_nonneg (r - 1 / 2)], fun hr ↦ ?_⟩
  rw [hsq, hhalf]; linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hr)]

/-- Strict convexity of `tightSlackPoly d` on `ℝ`. -/
theorem tightSlackPoly_strictConvex (d : ℕ) {x y a b : ℝ} (hxy : x ≠ y) (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) :
    tightSlackPoly d (a * x + b * y) < a * tightSlackPoly d x + b * tightSlackPoly d y := by
  simp only [tightSlackPoly_apply]
  have ha' : a = 1 - b := by linarith
  subst ha'
  have hdiff :
      (1 - b) * (x ^ 2 - x + 1 / (2 * (d : ℝ))) + b * (y ^ 2 - y + 1 / (2 * (d : ℝ))) -
        (((1 - b) * x + b * y) ^ 2 - ((1 - b) * x + b * y) + 1 / (2 * (d : ℝ))) =
        (1 - b) * b * (x - y) ^ 2 := by ring
  linarith [mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))]

/-- Strict convexity of `tightSampleBound` on `(0, 1)`. -/
theorem tightSampleBound_strictConvex {x y : ℝ} (hx : x ∈ Set.Ioo 0 1) (hy : y ∈ Set.Ioo 0 1)
    (hxy : x ≠ y) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    tightSampleBound (a * x + b * y) < a * tightSampleBound x + b * tightSampleBound y := by
  have inv_convex : ∀ {u v : ℝ}, 0 < u → 0 < v → u ≠ v →
      (a * u + b * v)⁻¹ < a * u⁻¹ + b * v⁻¹ := fun {u v} hu hv huv ↦ by
    have hden : 0 < u * v * (a * u + b * v) := by positivity
    have hpos : 0 < a * b * (u - v) ^ 2 :=
      mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr huv))
    have hdiff : a * u⁻¹ + b * v⁻¹ - (a * u + b * v)⁻¹ =
        (a * b * (u - v) ^ 2) / (u * v * (a * u + b * v)) := by
      have ha' : a = 1 - b := by linarith
      subst ha'; field_simp; ring
    linarith [div_pos hpos hden]
  have h1 := inv_convex hx.1 hy.1 hxy
  have h2 := inv_convex (sub_pos.mpr hx.2) (sub_pos.mpr hy.2) (fun h ↦ hxy (by linarith))
  have hpf : ∀ {r : ℝ}, r ∈ Set.Ioo 0 1 → tightSampleBound r = (1 / 2) * (r⁻¹ + (1 - r)⁻¹) :=
    fun {r} hr ↦ by
      have hr0 : r ≠ 0 := hr.1.ne'
      have hr1 : 1 - r ≠ 0 := (sub_pos.mpr hr.2).ne'
      rw [tightSampleBound_apply]; field_simp; ring
  have hcomb : a * x + b * y ∈ Set.Ioo 0 1 := ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩
  rw [hpf hcomb, hpf hx, hpf hy]
  have h1m : 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) := by
    calc 1 - (a * x + b * y) = (a + b) - (a * x + b * y) := by rw [hab]
      _ = a * (1 - x) + b * (1 - y) := by ring
  rw [h1m]; linarith

/-- On `r ∈ (0, 1)`, `tightSampleBound r` attains its unique global minimum `2` at `r = 1 / 2`. -/
theorem tightSampleBound_strictMin {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    tightSampleBound (1 / 2) = 2 ∧
      tightSampleBound (1 / 2) ≤ tightSampleBound r ∧
      (r ≠ 1 / 2 → tightSampleBound (1 / 2) < tightSampleBound r) := by
  have hhalf : tightSampleBound (1 / 2) = 2 := by rw [tightSampleBound_apply]; norm_num
  have hprod : 0 < 2 * r * (1 - r) := mul_pos (mul_pos two_pos hr.1) (sub_pos.mpr hr.2)
  have hle : 2 ≤ tightSampleBound r := by
    rw [tightSampleBound_apply, le_div_iff₀ hprod]; linarith [sq_nonneg (r - 1 / 2)]
  refine ⟨hhalf, by rw [hhalf]; exact hle, fun hne ↦ ?_⟩
  rw [hhalf, tightSampleBound_apply, lt_div_iff₀ hprod]
  linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]

/-- Equivalence `(d : ℝ) < tightSampleBound r ↔ 0 < tightSlackPoly d r` for `1 ≤ d` and
`r ∈ (0, 1)`. -/
theorem lt_tightSampleBound_iff {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    (d : ℝ) < tightSampleBound r ↔ 0 < tightSlackPoly d r := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hden : 0 < 2 * r * (1 - r) := mul_pos (mul_pos two_pos hr.1) (sub_pos.mpr hr.2)
  rw [tightSampleBound_apply, tightSlackPoly_apply, lt_div_iff₀ hden]
  have hid : 2 * (d : ℝ) * (r ^ 2 - r + 1 / (2 * (d : ℝ))) = 1 - (d : ℝ) * (2 * r * (1 - r)) := by
    field_simp; ring
  constructor
  · intro h; nlinarith [show 0 < 2 * (d : ℝ) * (r ^ 2 - r + 1 / (2 * (d : ℝ))) by linarith [hid]]
  · intro h
    have hpos : 0 < 2 * (d : ℝ) * (r ^ 2 - r + 1 / (2 * (d : ℝ))) := mul_pos (by positivity) h
    linarith [hid]

/-- First claim of `\label{lem:tight}`: for `2 ≤ d`, `1 / (2 * d) ∈ (0, 1)`,
`tightSlackPoly d (1 / (2 * d)) = 1 / (4 * d ^ 2) > 0`, and
`(d : ℝ) < tightSampleBound (1 / (2d))`. -/
theorem lem_tight_at_half_inv {d : ℕ} (hd : 2 ≤ d) :
    1 / (2 * (d : ℝ)) ∈ Set.Ioo 0 1 ∧
      tightSlackPoly d (1 / (2 * (d : ℝ))) = 1 / (4 * (d : ℝ) ^ 2) ∧
      0 < tightSlackPoly d (1 / (2 * (d : ℝ))) ∧
      (d : ℝ) < tightSampleBound (1 / (2 * (d : ℝ))) := by
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hr_mem : 1 / (2 * (d : ℝ)) ∈ Set.Ioo 0 1 :=
    ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
  have heval : tightSlackPoly d (1 / (2 * (d : ℝ))) = 1 / (4 * (d : ℝ) ^ 2) := by
    rw [tightSlackPoly_apply]; field_simp; ring
  have hpos : 0 < tightSlackPoly d (1 / (2 * (d : ℝ))) := by rw [heval]; positivity
  exact ⟨hr_mem, heval, hpos, (lt_tightSampleBound_iff (by omega) hr_mem).mpr hpos⟩

/-- Exact algebraic reduction of `tightSlackPoly d (1 / (2d) + 1 / n)` from `\label{lem:tight}`. -/
theorem tightSlackPoly_add_inv_eq {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    tightSlackPoly d (1 / (2 * (d : ℝ)) + 1 / (n : ℝ)) =
      ((n : ℝ) ^ 2 - 4 * (d : ℝ) * ((d : ℝ) - 1) * (n : ℝ) + 4 * (d : ℝ) ^ 2) /
        (4 * (d : ℝ) ^ 2 * (n : ℝ) ^ 2) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [tightSlackPoly_apply]; field_simp; ring

/-- Second claim of `\label{lem:tight}`: for `2 ≤ d` and
`2 * d * (d - 1) + 2 * d * Real.sqrt (d ^ 2 - 2 * d) < n`, we have `5 ≤ n`,
`1 / (2 * d) + 1 / n ∈ (0, 1)`, `0 < tightSlackPoly d (1 / (2 * d) + 1 / n)`, and hence
`(d : ℝ) < tightSampleBound (1 / (2 * d) + 1 / n)`. -/
theorem lem_tight_slack {d n : ℕ} (hd : 2 ≤ d)
    (hbound : 2 * (d : ℝ) * ((d : ℝ) - 1) +
      2 * (d : ℝ) * Real.sqrt ((d : ℝ) ^ 2 - 2 * (d : ℝ)) < (n : ℝ)) :
    5 ≤ n ∧ 1 / (2 * (d : ℝ)) + 1 / (n : ℝ) ∈ Set.Ioo 0 1 ∧
      0 < tightSlackPoly d (1 / (2 * (d : ℝ)) + 1 / (n : ℝ)) ∧
      (d : ℝ) < tightSampleBound (1 / (2 * (d : ℝ)) + 1 / (n : ℝ)) := by
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hsqrt_nn : 0 ≤ Real.sqrt ((d : ℝ) ^ 2 - 2 * (d : ℝ)) := Real.sqrt_nonneg _
  have hrad_nn : 0 ≤ (d : ℝ) ^ 2 - 2 * (d : ℝ) := by nlinarith
  have hn_gt4 : (4 : ℝ) < (n : ℝ) := by
    have h4le : (4 : ℝ) ≤ 2 * (d : ℝ) * ((d : ℝ) - 1) := by nlinarith
    nlinarith
  have hn5 : 5 ≤ n := by
    have hn4 : 4 < n := by exact_mod_cast hn_gt4
    omega
  have hr_mem : 1 / (2 * (d : ℝ)) + 1 / (n : ℝ) ∈ Set.Ioo 0 1 := by
    refine ⟨by positivity, ?_⟩
    have h1 : 1 / (2 * (d : ℝ)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h2 : 1 / (n : ℝ) < 1 / 4 := one_div_lt_one_div_of_lt (by norm_num) hn_gt4
    linarith
  have hdiff_gt : 2 * (d : ℝ) * Real.sqrt ((d : ℝ) ^ 2 - 2 * (d : ℝ)) <
      (n : ℝ) - 2 * (d : ℝ) * ((d : ℝ) - 1) := by linarith
  have hsq_gt : (2 * (d : ℝ) * Real.sqrt ((d : ℝ) ^ 2 - 2 * (d : ℝ))) ^ 2 <
      ((n : ℝ) - 2 * (d : ℝ) * ((d : ℝ) - 1)) ^ 2 := by
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (d : ℝ)) hsqrt_nn]
  have hsqrt_sq : (Real.sqrt ((d : ℝ) ^ 2 - 2 * (d : ℝ))) ^ 2 = (d : ℝ) ^ 2 - 2 * (d : ℝ) :=
    Real.sq_sqrt hrad_nn
  have hpoly_pos :
      0 < (n : ℝ) ^ 2 - 4 * (d : ℝ) * ((d : ℝ) - 1) * (n : ℝ) + 4 * (d : ℝ) ^ 2 := by
    have hexp : ((n : ℝ) - 2 * (d : ℝ) * ((d : ℝ) - 1)) ^ 2 -
        4 * (d : ℝ) ^ 2 * (Real.sqrt ((d : ℝ) ^ 2 - 2 * (d : ℝ))) ^ 2 =
        (n : ℝ) ^ 2 - 4 * (d : ℝ) * ((d : ℝ) - 1) * (n : ℝ) + 4 * (d : ℝ) ^ 2 := by
      rw [hsqrt_sq]; ring
    linarith [show (2 * (d : ℝ) * Real.sqrt ((d : ℝ) ^ 2 - 2 * (d : ℝ))) ^ 2 =
      4 * (d : ℝ) ^ 2 * (Real.sqrt ((d : ℝ) ^ 2 - 2 * (d : ℝ))) ^ 2 by ring]
  have hslack_pos : 0 < tightSlackPoly d (1 / (2 * (d : ℝ)) + 1 / (n : ℝ)) := by
    rw [tightSlackPoly_add_inv_eq (by omega) (by omega)]
    exact div_pos hpoly_pos (by positivity)
  exact ⟨hn5, hr_mem, hslack_pos, (lt_tightSampleBound_iff (by omega) hr_mem).mpr hslack_pos⟩

/-- `tightSlackPoly d` is antitone on `(-∞, 1 / 2]`. -/
theorem tightSlackPoly_antitoneOn_Iic_half (d : ℕ) :
    AntitoneOn (tightSlackPoly d) (Set.Iic (1 / 2 : ℝ)) := by
  intro r₁ hr₁ r₂ hr₂ hle
  rw [tightSlackPoly_apply, tightSlackPoly_apply]
  have h1 : (r₂ - 1 / 2) ^ 2 ≤ (r₁ - 1 / 2) ^ 2 := by
    have : 0 ≤ (r₁ + r₂ - 1) * (r₁ - r₂) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith [hr₁.out, hr₂.out]) (by linarith)
    linarith
  linarith

/-- Exact values and slack intervals from `\label{fig:tight}` for `d ∈ {3, 5, 7}`:
marked points `(1/6, 1/36)`, `(1/10, 1/100)`, `(1/14, 1/196)`, positivity on `[1/6, 21/100]`
(`d = 3`), `[1/10, 1/9]` (`d = 5`), `[1/14, 1/13]` (`d = 7`), and exact values at `21 / 100`. -/
theorem fig_tight_curves :
    (tightSlackPoly 3 (1 / 6) = 1 / 36 ∧
      tightSlackPoly 5 (1 / 10) = 1 / 100 ∧
      tightSlackPoly 7 (1 / 14) = 1 / 196) ∧
    (∀ r ∈ Set.Icc (1 / 6 : ℝ) (21 / 100),
      0 < tightSlackPoly 3 r ∧ (3 : ℝ) < tightSampleBound r) ∧
    (∀ r ∈ Set.Icc (1 / 10 : ℝ) (1 / 9),
      0 < tightSlackPoly 5 r ∧ (5 : ℝ) < tightSampleBound r) ∧
    tightSlackPoly 5 (21 / 100) = -659 / 10000 ∧
    (∀ r ∈ Set.Icc (1 / 14 : ℝ) (1 / 13),
      0 < tightSlackPoly 7 r ∧ (7 : ℝ) < tightSampleBound r) ∧
    tightSlackPoly 7 (21 / 100) = -6613 / 70000 := by
  have hpts : tightSlackPoly 3 (1 / 6) = 1 / 36 ∧ tightSlackPoly 5 (1 / 10) = 1 / 100 ∧
      tightSlackPoly 7 (1 / 14) = 1 / 196 := by simp only [tightSlackPoly_apply]; norm_num
  have hpos_on : ∀ {d : ℕ} {a b : ℝ}, 1 ≤ d → 0 < a → b ≤ 1 / 2 → 0 < tightSlackPoly d b →
      ∀ r ∈ Set.Icc a b, 0 < tightSlackPoly d r ∧ (d : ℝ) < tightSampleBound r := by
    intro d a b hd ha hb hval r hr
    have hpos : 0 < tightSlackPoly d r :=
      lt_of_lt_of_le hval (tightSlackPoly_antitoneOn_Iic_half d (hr.2.trans hb) hb hr.2)
    exact ⟨hpos, (lt_tightSampleBound_iff hd ⟨by linarith [hr.1], by linarith [hr.2]⟩).mpr hpos⟩
  refine ⟨hpts,
    hpos_on (by decide) (by norm_num) (by norm_num) (by rw [tightSlackPoly_apply]; norm_num),
    hpos_on (by decide) (by norm_num) (by norm_num) (by rw [tightSlackPoly_apply]; norm_num),
    by rw [tightSlackPoly_apply]; norm_num,
    hpos_on (by decide) (by norm_num) (by norm_num) (by rw [tightSlackPoly_apply]; norm_num),
    by rw [tightSlackPoly_apply]; norm_num⟩

end Tightness

/-! ### 4. Remark on Non-Tightness and Galois Square-Class Distinguishability -/

section Remarks

/-- Remark on non-tightness following `\label{lem:tight}`: for every `2 ≤ d` and `n : ℕ`,
`2 * d * (4 * d - 1) < n` strictly implies the slack condition
`2 * d * (d - 1) + 2 * d * √(d ^ 2 - 2 * d) < n`. -/
theorem rem_attack_implies_tight {d n : ℕ} (hd : 2 ≤ d) (h : 2 * d * (4 * d - 1) < n) :
    2 * (d : ℝ) * ((d : ℝ) - 1) +
      2 * (d : ℝ) * Real.sqrt ((d : ℝ) ^ 2 - 2 * (d : ℝ)) < (n : ℝ) := by
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hsqrt_lt : Real.sqrt ((d : ℝ) ^ 2 - 2 * (d : ℝ)) < (d : ℝ) := by
    rw [Real.sqrt_lt' hd_pos]; linarith
  have hnat_cast : ((2 * d * (4 * d - 1) : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast h
  have hsub_cast : ((4 * d - 1 : ℕ) : ℝ) = 4 * (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hnat_real : 2 * (d : ℝ) * (4 * (d : ℝ) - 1) < (n : ℝ) := by
    push_cast at hnat_cast; rwa [hsub_cast] at hnat_cast
  have h4_le_8 : 4 * (d : ℝ) ^ 2 - 2 * (d : ℝ) ≤ 2 * (d : ℝ) * (4 * (d : ℝ) - 1) := by nlinarith
  nlinarith

/-- Combining `\label{cor:attack}`, `rem_attack_implies_tight`, and `\label{lem:tight}`: whenever
`2 ≤ d`, `h ≤ k`, `2 * d * k ≤ n`, and `n < Nat.choose (k + 1) 2`, the rate `1 / (2 * d) + 1 / n`
lies in `(0, 1)` and remains strictly below `tightSampleBound`. -/
theorem rem_sampleTotal_not_tight {n k h d : ℕ} (hd : 2 ≤ d) (hhk : h ≤ k)
    (hn : 2 * d * k ≤ n) (hbms : n < Nat.choose (k + 1) 2) :
    1 / (2 * (d : ℝ)) + 1 / (n : ℝ) ∈ Set.Ioo 0 1 ∧
      (d : ℝ) < tightSampleBound (1 / (2 * (d : ℝ)) + 1 / (n : ℝ)) := by
  have h_att := (cor_attack (by omega) hhk hn hbms).2.2.2.2.2.1
  have h_tight := lem_tight_slack hd (rem_attack_implies_tight hd h_att)
  exact ⟨h_tight.2.1, h_tight.2.2.2⟩

/-- Galois square-class distinguishability remark (`\label{sec:total:arith}`): over `𝔽₂₇ / 𝔽₃`,
there exist two `[2, 1]` linear codes `C₁, C₂` that are Euclidean LCD (with trivial total hull
`totalHull = ⊥`) and `ϕ₁`-Galois LCD, share the Euclidean square class `1`, yet have distinct
`ϕ₁`-Galois square classes `1 ≠ -1` and therefore are neither signed-permutation equivalent nor
permutation equivalent. -/
theorem rem_galois_sqclass_distinguisher_exists :
    let _ : Fintype (GaloisField 3 3) := Fintype.ofFinite (GaloisField 3 3)
    ∃ C₁ C₂ : LinearCode (GaloisField 3 3) (Fin 2),
      Module.finrank (GaloisField 3 3) C₁ = 1 ∧
      Module.finrank (GaloisField 3 3) C₂ = 1 ∧
      totalHull (ZMod 3) (GaloisField 3 3) C₁ = ⊥ ∧
      totalHull (ZMod 3) (GaloisField 3 3) C₂ = ⊥ ∧
      IsGaloisLCD (ZMod 3) (GaloisField 3 3) 0 C₁ ∧
      IsGaloisLCD (ZMod 3) (GaloisField 3 3) 0 C₂ ∧
      galoisSquareClass (ZMod 3) (GaloisField 3 3) 0 C₁ =
        galoisSquareClass (ZMod 3) (GaloisField 3 3) 0 C₂ ∧
      galoisSquareClass (ZMod 3) (GaloisField 3 3) 0 C₁ = 1 ∧
      galoisSquareClass (ZMod 3) (GaloisField 3 3) 1 C₁ = 1 ∧
      galoisSquareClass (ZMod 3) (GaloisField 3 3) 1 C₂ = -1 ∧
      galoisSquareClass (ZMod 3) (GaloisField 3 3) 1 C₁ ≠
        galoisSquareClass (ZMod 3) (GaloisField 3 3) 1 C₂ ∧
      ¬ (∃ (u : Fin 2 → ℤˣ) (σ : Equiv.Perm (Fin 2)),
        C₂ = C₁.map (TauCeti.signedEquiv u σ).toLinearMap) ∧
      ¬ TauCeti.IsPermutationEquivalent C₁ C₂ := by
  let _ : Fintype (GaloisField 3 3) := Fintype.ofFinite (GaloisField 3 3)
  obtain ⟨C₁, C₂, h1, h2, h01, h02, _, _, hsq01, hsq02, hsq11, hsq12, hne⟩ :=
    f27_galoisSquareClass_distinguisher_witness
  have hth1 : totalHull (ZMod 3) (GaloisField 3 3) C₁ = ⊥ := by
    rw [totalHull_def, ← le_bot_iff]
    exact (iInf_le (fun i ↦ galoisHullCode (ZMod 3) (GaloisField 3 3) i C₁) 0).trans
      ((isGaloisLCD_iff_galoisHullCode_eq_bot (ZMod 3) (GaloisField 3 3) 0 C₁).mp h01).le
  have hth2 : totalHull (ZMod 3) (GaloisField 3 3) C₂ = ⊥ := by
    rw [totalHull_def, ← le_bot_iff]
    exact (iInf_le (fun i ↦ galoisHullCode (ZMod 3) (GaloisField 3 3) i C₂) 0).trans
      ((isGaloisLCD_iff_galoisHullCode_eq_bot (ZMod 3) (GaloisField 3 3) 0 C₂).mp h02).le
  have hperm : ¬ TauCeti.IsPermutationEquivalent C₁ C₂ := fun hp ↦ by
    obtain ⟨σ, hσ⟩ := TauCeti.isPermutationEquivalent_iff.mp hp
    exact hne ⟨1, σ, by rw [TauCeti.signedEquiv_one]; exact hσ.symm⟩
  exact ⟨C₁, C₂, h1, h2, hth1, hth2, h01, h02, hsq01.trans hsq02.symm, hsq01, hsq11, hsq12,
    by rw [hsq11, hsq12]; omega, hne, hperm⟩

/-- Over a quadratic extension `K / F` (`Module.finrank F K = 2`) in odd characteristic, every
non-Euclidean index `i ≠ 0` is the Hermitian index `d / 2 = 1`, where `galoisSquareClass` is
identically `1`; hence matching Euclidean square classes forces all Galois square classes to
match. -/
theorem rem_degree_two_galois_sqclass (F K : Type*) [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra F K] [Invertible (2 : K)] (hd : Module.finrank F K = 2) {n : ℕ}
    {C₁ C₂ : LinearCode K (Fin n)}
    (h0 : galoisSquareClass F K 0 C₁ = galoisSquareClass F K 0 C₂) :
    ∀ i : ZMod (Module.finrank F K),
      galoisSquareClass F K i C₁ = galoisSquareClass F K i C₂ := by
  intro i
  have _ : NeZero (Module.finrank F K) := ⟨by omega⟩
  have hi_cases : i = 0 ∨ i = ((Module.finrank F K / 2 : ℕ) : ZMod (Module.finrank F K)) := by
    have hlt : i.val < 2 := hd ▸ ZMod.val_lt i
    have hcast : ((i.val : ℕ) : ZMod (Module.finrank F K)) = i := ZMod.natCast_zmod_val i
    have hval : i.val = 0 ∨ i.val = Module.finrank F K / 2 := by omega
    rcases hval with hv | hv
    · left; rw [← hcast, hv, Nat.cast_zero]
    · right; rw [← hcast, hv]
  rcases hi_cases with rfl | rfl
  · exact h0
  · have heven : Even (Module.finrank F K) := by rw [hd]; exact even_two
    rw [galoisSquareClass_half_finrank_eq_one F K heven C₁,
      galoisSquareClass_half_finrank_eq_one F K heven C₂]

end Remarks

end Papers.arxiv_2610_08664
