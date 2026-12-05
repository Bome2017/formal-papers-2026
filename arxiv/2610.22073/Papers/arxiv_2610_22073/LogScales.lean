module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zemer Kosloff, Dalibor Volny, "Strong
   invariance principles in deterministic systems", arXiv:2610.22073v1,
   https://arxiv.org/abs/2610.22073v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logarithmic Scales, Scale Parameters, and Appendix Lemma A.1

Defines the base-2 logarithm `log2`, the iterated triple logarithm `lg3`, the construction scale
sequences `pSeq k = ⌊2 ^ √k⌋₊`, `dSeq k = 2 ^ k`, `alphaSeq k`, `aSeq k = pSeq k * alphaSeq k`,
and the limiting variance `sigmaSq = 2 * (Real.log 2) ^ 2` (`sigma = √2 * Real.log 2`), and
proves Appendix Lemma A.1 (`triple_log_bound_Icc_sq`, `triple_log_bound_Icc_loglog`), the scale
index equivalences (`j_le_dSeq_iff`, `pSeq_le_iff`), and the sum-vs-integral bounds for
`∑_{k ∈ Icc A B} 1 / (k * log2 k)`.

## Main declarations

- `Papers.«arxiv-2610.22073».log2`, `Papers.«arxiv-2610.22073».lg3`
- `Papers.«arxiv-2610.22073».pSeq`, `Papers.«arxiv-2610.22073».dSeq`,
  `Papers.«arxiv-2610.22073».alphaSeq`, `Papers.«arxiv-2610.22073».aSeq`
- `Papers.«arxiv-2610.22073».sigmaSq`, `Papers.«arxiv-2610.22073».sigma`
- `Papers.«arxiv-2610.22073».triple_log_bound_Icc_sq`,
  `Papers.«arxiv-2610.22073».triple_log_bound_Icc_loglog`
- `Papers.«arxiv-2610.22073».sum_Icc_inv_mul_log2_le`,
  `Papers.«arxiv-2610.22073».le_sum_Icc_inv_mul_log2`.

## Source correspondence

`Strong_invariance_principle-2.tex` (`arXiv:2610.22073`):
- Section 1.2 (Notation): `log2`, `lg3`, `log_two_pos`.
- Section 2 (Construction parameters): `pSeq`, `dSeq`, `alphaSeq`, `aSeq`, `sigmaSq`, `sigma`.
- Appendix A (`\label{lem: triple log}`): `triple_log_bound_Icc_sq`,
  `triple_log_bound_Icc_loglog`.
-/

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory
open scoped BigOperators Topology

namespace Papers.arxiv_2610_22073

/-! ### 1. Base-2 Logarithm and Iterated Triple Logarithm -/

section Logarithms

/-- Base-2 logarithm `log₂ x = ln x / ln 2`. -/
def log2 (x : ℝ) : ℝ := Real.log x / Real.log 2

/-- Iterated base-2 triple logarithm `lg₃ x = log₂ (log₂ (log₂ x))`. -/
def lg3 (x : ℝ) : ℝ := log2 (log2 (log2 x))

lemma log2_def (x : ℝ) : log2 x = Real.log x / Real.log 2 := rfl

lemma lg3_def (x : ℝ) : lg3 x = log2 (log2 (log2 x)) := rfl

lemma log_two_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)

lemma log_two_ne_zero : Real.log 2 ≠ 0 := log_two_pos.ne'

@[simp] lemma log2_one : log2 1 = 0 := by simp [log2]

@[simp] lemma log2_two : log2 2 = 1 := by simp [log2, div_self log_two_ne_zero]

lemma log2_rpow {x : ℝ} : log2 ((2 : ℝ) ^ x) = x := by
  rw [log2, Real.log_rpow (by norm_num), mul_div_cancel_right₀ _ log_two_ne_zero]

lemma log2_pow (n : ℕ) : log2 ((2 : ℝ) ^ n) = n := by
  simpa using log2_rpow (x := (n : ℝ))

lemma two_rpow_log2 {x : ℝ} (hx : 0 < x) : (2 : ℝ) ^ log2 x = x := by
  rw [log2, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_div_cancel₀ _ log_two_ne_zero,
    Real.exp_log hx]

lemma log2_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : log2 (x * y) = log2 x + log2 y := by
  simp only [log2, Real.log_mul hx.ne' hy.ne', add_div]

lemma log2_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : log2 (x / y) = log2 x - log2 y := by
  simp only [log2, Real.log_div hx.ne' hy.ne', sub_div]

lemma log2_rpow_base {x : ℝ} (hx : 0 < x) (y : ℝ) : log2 (x ^ y) = y * log2 x := by
  simp only [log2, Real.log_rpow hx, mul_div_assoc]

lemma log2_pow_base {x : ℝ} (hx : 0 < x) (n : ℕ) : log2 (x ^ n) = n * log2 x := by
  simpa [Real.rpow_natCast] using log2_rpow_base hx (n : ℝ)

lemma log2_strictMonoOn : StrictMonoOn log2 (Ioi 0) := fun _ hx _ _ hxy ↦
  div_lt_div_of_pos_right (Real.log_lt_log hx hxy) log_two_pos

lemma log2_monotoneOn : MonotoneOn log2 (Ioi 0) := log2_strictMonoOn.monotoneOn

lemma log2_le_log2 {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log2 x ≤ log2 y :=
  log2_monotoneOn hx (hx.trans_le hxy) hxy

lemma log2_lt_log2 {x y : ℝ} (hx : 0 < x) (hxy : x < y) : log2 x < log2 y :=
  log2_strictMonoOn hx (hx.trans hxy) hxy

lemma log2_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ log2 x :=
  div_nonneg (Real.log_nonneg hx) log_two_pos.le

lemma log2_pos {x : ℝ} (hx : 1 < x) : 0 < log2 x :=
  div_pos (Real.log_pos hx) log_two_pos

lemma log2_four : log2 4 = 2 := by
  have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [this, log2_pow]; norm_num

lemma log2_sixteen : log2 16 = 4 := by
  have : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
  rw [this, log2_pow]; norm_num

@[simp] lemma lg3_four : lg3 4 = 0 := by
  rw [lg3, log2_four, log2_two, log2_one]

@[simp] lemma lg3_sixteen : lg3 16 = 1 := by
  rw [lg3, log2_sixteen, log2_four, log2_two]

lemma lg3_monotoneOn : MonotoneOn lg3 (Ici 4) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := by linarith [mem_Ici.mp hx]
  have h1x : 2 ≤ log2 x := by
    rw [← log2_four]; exact log2_le_log2 (by norm_num) (mem_Ici.mp hx)
  have h1y : 2 ≤ log2 y := h1x.trans (log2_le_log2 hx0 hxy)
  have h2x : 1 ≤ log2 (log2 x) := by
    rw [← log2_two]; exact log2_le_log2 (by norm_num) h1x
  have h2y : 1 ≤ log2 (log2 y) := h2x.trans (log2_le_log2 (by linarith) (log2_le_log2 hx0 hxy))
  exact log2_le_log2 (by linarith)
    (log2_le_log2 (by linarith) (log2_le_log2 hx0 hxy))

lemma lg3_nonneg {x : ℝ} (hx : 4 ≤ x) : 0 ≤ lg3 x := by
  rw [← lg3_four]
  exact lg3_monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx

lemma lg3_pos {x : ℝ} (hx : 16 ≤ x) : 0 < lg3 x := by
  have h1 : (1 : ℝ) ≤ lg3 x := by
    rw [← lg3_sixteen]
    exact lg3_monotoneOn (mem_Ici.mpr (by norm_num)) (mem_Ici.mpr (by linarith)) hx
  linarith

end Logarithms

/-! ### 2. Appendix Lemma A.1: Triple Logarithm Difference Bounds -/

section TripleLogBounds

lemma two_thirds_lt_log_two : (2 : ℝ) / 3 < Real.log 2 := by
  have h := Real.add_one_lt_exp (by norm_num : -((1 : ℝ) / 15) ≠ 0)
  have h1 : (14 : ℝ) / 15 < Real.exp (-((1 : ℝ) / 15)) := by linarith
  have h2 : ((14 : ℝ) / 15) ^ 10 < (Real.exp (-((1 : ℝ) / 15))) ^ 10 :=
    pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  have h3 : (Real.exp (-((1 : ℝ) / 15))) ^ 10 = Real.exp (-((2 : ℝ) / 3)) := by
    rw [← Real.exp_nat_mul]; norm_num
  have h4 : (1 : ℝ) / 2 < Real.exp (-((2 : ℝ) / 3)) := by
    rw [h3] at h2
    have hnum : (1 : ℝ) / 2 < ((14 : ℝ) / 15) ^ 10 := by norm_num
    exact hnum.trans h2
  have h5 : (1 : ℝ) / 2 * Real.exp ((2 : ℝ) / 3) < 1 := by
    calc (1 : ℝ) / 2 * Real.exp ((2 : ℝ) / 3)
        < Real.exp (-((2 : ℝ) / 3)) * Real.exp ((2 : ℝ) / 3) :=
          mul_lt_mul_of_pos_right h4 (Real.exp_pos _)
      _ = Real.exp 0 := by rw [← Real.exp_add]; ring_nf
      _ = 1 := Real.exp_zero
  have h6 : Real.exp ((2 : ℝ) / 3) < 2 := by linarith
  have h7 := Real.log_lt_log (Real.exp_pos _) h6
  rwa [Real.log_exp] at h7

lemma log_two_lt_one : Real.log 2 < 1 := by
  have h1 : (1 : ℝ) + 1 ≤ Real.exp 1 := by
    simpa using Real.add_one_le_exp (1 : ℝ)
  have h2 : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  have h3 := Real.log_lt_log (by norm_num) h2
  rwa [Real.log_exp] at h3

private lemma neg_log_one_sub_le {u : ℝ} (hu1 : u < 1) :
    -Real.log (1 - u) ≤ u / (1 - u) := by
  have hpos : 0 < 1 - u := sub_pos.mpr hu1
  have hinv : 0 < (1 - u)⁻¹ := inv_pos.mpr hpos
  have hlog : Real.log ((1 - u)⁻¹) ≤ (1 - u)⁻¹ - 1 := Real.log_le_sub_one_of_pos hinv
  rw [Real.log_inv] at hlog
  have heq : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp [hpos.ne']; ring
  linarith

/-- General triple-logarithm difference bound on `[x / θ, x]`. -/
lemma lg3_sub_le_of_div_le {x j θ : ℝ} (hx : 256 ≤ x) (hθ1 : 1 ≤ θ)
    (hθx : log2 θ ≤ log2 x / 2) (hj_lo : x / θ ≤ j) (hj_hi : j ≤ x) :
    0 ≤ lg3 x - lg3 j ∧
      lg3 x - lg3 j ≤ (8 / (Real.log 2) ^ 2) * (log2 θ / (log2 x * log2 (log2 x))) := by
  have hlog2_256 : log2 256 = 8 := by
    have : (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by norm_num
    rw [this, log2_pow]; norm_num
  have hL : 8 ≤ log2 x := by
    rw [← hlog2_256]; exact log2_le_log2 (by norm_num) hx
  have hLL : 3 ≤ log2 (log2 x) := by
    have hlog2_8 : log2 8 = 3 := by
      have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [this, log2_pow]; norm_num
    rw [← hlog2_8]; exact log2_le_log2 (by norm_num) hL
  have hθ_pos : 0 < θ := by linarith
  have hlogθ_nn : 0 ≤ log2 θ := log2_nonneg hθ1
  set u : ℝ := log2 θ / log2 x
  have hu0 : 0 ≤ u := div_nonneg hlogθ_nn (by linarith)
  have hu_half : u ≤ 1 / 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hlog_div : log2 (x / θ) = log2 x - log2 θ := log2_div (by linarith) hθ_pos
  have hlogxθ : 4 ≤ log2 (x / θ) := by linarith
  have hxθ_ge_four : 4 ≤ x / θ := by
    have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [this, ← two_rpow_log2 (div_pos (by linarith) hθ_pos)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hj4 : 4 ≤ j := hxθ_ge_four.trans hj_lo
  refine ⟨sub_nonneg.mpr (lg3_monotoneOn (mem_Ici.mpr hj4) (mem_Ici.mpr (by linarith)) hj_hi), ?_⟩
  have h_mono : lg3 x - lg3 j ≤ lg3 x - lg3 (x / θ) :=
    sub_le_sub_left (lg3_monotoneOn (mem_Ici.mpr hxθ_ge_four) (mem_Ici.mpr hj4) hj_lo) _
  have h_logj_eq : log2 (x / θ) = log2 x * (1 - u) := by
    rw [hlog_div]; dsimp [u]; field_simp [(by linarith : log2 x ≠ 0)]
  have h1u_pos : 0 < 1 - u := by linarith
  have h_llj : log2 (log2 (x / θ)) = log2 (log2 x) + log2 (1 - u) := by
    rw [h_logj_eq, log2_mul (by linarith) h1u_pos]
  have h_neg_log2_u : -log2 (1 - u) ≤ 2 * u / Real.log 2 := by
    rw [log2, ← neg_div]
    refine div_le_div_of_nonneg_right ?_ log_two_pos.le
    exact (neg_log_one_sub_le (by linarith)).trans
      ((div_le_iff₀ h1u_pos).mpr (by nlinarith))
  set w : ℝ := -log2 (1 - u) / log2 (log2 x)
  have hw0 : 0 ≤ w := div_nonneg (by
    have : log2 (1 - u) ≤ 0 := by
      have : Real.log (1 - u) ≤ 0 := Real.log_nonpos h1u_pos.le (by linarith)
      rw [log2]; exact div_nonpos_of_nonpos_of_nonneg this log_two_pos.le
    linarith) (by linarith)
  have hw_le : w ≤ 2 * u / (Real.log 2 * log2 (log2 x)) := by
    dsimp [w]
    rw [div_le_div_iff₀ (by linarith) (mul_pos log_two_pos (by linarith))]
    have hmul : -log2 (1 - u) * Real.log 2 ≤ 2 * u := by
      rw [log2, neg_mul, div_mul_cancel₀ _ log_two_ne_zero]
      have h' := h_neg_log2_u
      rw [log2, ← neg_div, div_le_iff₀ log_two_pos] at h'
      rwa [div_mul_cancel₀ _ log_two_ne_zero] at h'
    calc -log2 (1 - u) * (Real.log 2 * log2 (log2 x))
        = (-log2 (1 - u) * Real.log 2) * log2 (log2 x) := by ring
      _ ≤ (2 * u) * log2 (log2 x) := by gcongr
  have hw_half : w ≤ 1 / 2 := by
    have hlog2_gt : 2 / 3 < Real.log 2 := two_thirds_lt_log_two
    calc w ≤ 2 * u / (Real.log 2 * log2 (log2 x)) := hw_le
      _ ≤ 2 * (1 / 2) / ((2 / 3) * 3) := by gcongr
      _ = 1 / 2 := by norm_num
  have h1w_pos : 0 < 1 - w := by linarith
  have h_llj_eq : log2 (log2 (x / θ)) = log2 (log2 x) * (1 - w) := by
    rw [h_llj]; dsimp [w]; field_simp [(by linarith : log2 (log2 x) ≠ 0)]; ring
  have h_lg3_eq : lg3 (x / θ) = lg3 x + log2 (1 - w) := by
    rw [lg3, h_llj_eq, log2_mul (by linarith) h1w_pos, lg3]
  have h_diff_eq : lg3 x - lg3 (x / θ) = -log2 (1 - w) := by linarith
  have h_neg_log2_w : -log2 (1 - w) ≤ 2 * w / Real.log 2 := by
    rw [log2, ← neg_div]
    refine div_le_div_of_nonneg_right ?_ log_two_pos.le
    exact (neg_log_one_sub_le (by linarith)).trans
      ((div_le_iff₀ h1w_pos).mpr (by nlinarith))
  have h48 : 4 / (Real.log 2) ^ 2 ≤ 8 / (Real.log 2) ^ 2 := by gcongr; norm_num
  calc lg3 x - lg3 j ≤ lg3 x - lg3 (x / θ) := h_mono
    _ = -log2 (1 - w) := h_diff_eq
    _ ≤ 2 * w / Real.log 2 := h_neg_log2_w
    _ ≤ 2 * (2 * u / (Real.log 2 * log2 (log2 x))) / Real.log 2 := by gcongr
    _ = (4 / (Real.log 2) ^ 2) * (log2 θ / (log2 x * log2 (log2 x))) := by
        dsimp [u]; field_simp [log_two_ne_zero]; ring
    _ ≤ (8 / (Real.log 2) ^ 2) * (log2 θ / (log2 x * log2 (log2 x))) := by
        have : 0 ≤ log2 θ / (log2 x * log2 (log2 x)) := by positivity
        nlinarith [h48]

/-- **Appendix Lemma A.1(a)** (`\label{lem: triple log}`):
For `n ≥ 1048576` (`2^20`) and `n / (log₂ n)^2 ≤ j ≤ n`,
`0 ≤ lg₃ n - lg₃ j ≤ (16 / (ln 2)^2) / log₂ n`. -/
theorem triple_log_bound_Icc_sq {n : ℕ} (hn : 1048576 ≤ n) {j : ℕ}
    (hj_lo : (n : ℝ) / (log2 n) ^ 2 ≤ j) (hj_hi : j ≤ n) :
    0 ≤ lg3 n - lg3 j ∧ lg3 n - lg3 j ≤ (16 / (Real.log 2) ^ 2) / log2 n := by
  have hx : (1048576 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2_base : log2 1048576 = 20 := by
    have : (1048576 : ℝ) = (2 : ℝ) ^ (20 : ℕ) := by norm_num
    rw [this, log2_pow]; norm_num
  have hL : 20 ≤ log2 n := by rw [← hlog2_base]; exact log2_le_log2 (by norm_num) hx
  have hLL : 4 ≤ log2 (log2 n) := by
    have hlog2_16 : log2 16 = 4 := by
      have : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [this, log2_pow]; norm_num
    rw [← hlog2_16]; exact log2_le_log2 (by norm_num) (by linarith)
  have hlogθ : log2 ((log2 n) ^ 2) = 2 * log2 (log2 n) := by
    rw [log2_pow_base (by linarith)]; norm_num
  have hθx : log2 ((log2 n) ^ 2) ≤ log2 n / 2 := by
    rw [hlogθ]
    have hpow : (log2 n) ^ 4 ≤ (2 : ℝ) ^ (log2 n) := by
      have hstep : ∀ m : ℕ, 20 ≤ m → (m + 1 : ℝ) ^ 4 ≤ (2 : ℝ) ^ m := by
        intro m hm
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
        clear hm
        induction d with
        | zero => simp; norm_num
        | succ d ih =>
          push_cast at ih
          set t : ℝ := 20 + (d : ℝ)
          have ht20 : (20 : ℝ) ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) d]
          have hdiff : 2 * (t + 1) ^ 4 - (t + 2) ^ 4 =
              ((t ^ 2 - 12) * t - 24) * t - 14 := by ring
          have hpoly : (t + 2) ^ 4 ≤ 2 * (t + 1) ^ 4 := by
            have h1 : (388 : ℝ) ≤ t ^ 2 - 12 := by nlinarith
            have h2 : 388 * t ^ 2 ≤ (t ^ 2 - 12) * t ^ 2 := by gcongr
            nlinarith
          calc (((20 + (d + 1) : ℕ) : ℝ) + 1) ^ 4
              = (t + 2) ^ 4 := by dsimp [t]; push_cast; ring
            _ ≤ 2 * (t + 1) ^ 4 := hpoly
            _ ≤ 2 * (2 : ℝ) ^ (20 + d) := by gcongr
            _ = (2 : ℝ) ^ (20 + (d + 1)) := by
                rw [show 20 + (d + 1) = (20 + d) + 1 by omega, pow_succ', mul_comm]
      set m : ℕ := Nat.floor (log2 n)
      have hm20 : 20 ≤ m := Nat.le_floor hL
      have hlt : log2 n < m + 1 := Nat.lt_floor_add_one (log2 n)
      have hmle : (m : ℝ) ≤ log2 n := Nat.floor_le (by linarith)
      calc (log2 n) ^ 4 ≤ (m + 1 : ℝ) ^ 4 := by gcongr
        _ ≤ (2 : ℝ) ^ m := hstep m hm20
        _ = (2 : ℝ) ^ (m : ℝ) := by norm_cast
        _ ≤ (2 : ℝ) ^ (log2 n) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hmle
    rw [two_rpow_log2 (by linarith)] at hpow
    have hlog4 := log2_le_log2 (by positivity) hpow
    rw [log2_pow_base (by linarith)] at hlog4
    push_cast at hlog4
    linarith
  obtain ⟨h0, h1⟩ := lg3_sub_le_of_div_le (by linarith : (256 : ℝ) ≤ (n : ℝ))
    (by nlinarith : (1 : ℝ) ≤ (log2 n) ^ 2) hθx hj_lo (by exact_mod_cast hj_hi)
  refine ⟨h0, h1.trans ?_⟩
  rw [hlogθ]
  have hposL : 0 < log2 n := by linarith
  have hposLL : 0 < log2 (log2 n) := by linarith
  have h_eq : (8 / (Real.log 2) ^ 2) * (2 * log2 (log2 n) / (log2 n * log2 (log2 n))) =
      (16 / (Real.log 2) ^ 2) / log2 n := by
    field_simp [log_two_ne_zero, hposL.ne', hposLL.ne']; ring
  exact le_of_eq h_eq

/-- **Appendix Lemma A.1(b)** (`\label{lem: triple log}`):
For `n ≥ 1048576` (`2^20`) and `n / log₂ (log₂ n) ≤ j ≤ n`,
`0 ≤ lg₃ n - lg₃ j ≤ (8 / (ln 2)^2) * lg₃ n / (log₂ n * log₂ (log₂ n))`. -/
theorem triple_log_bound_Icc_loglog {n : ℕ} (hn : 1048576 ≤ n) {j : ℕ}
    (hj_lo : (n : ℝ) / log2 (log2 n) ≤ j) (hj_hi : j ≤ n) :
    0 ≤ lg3 n - lg3 j ∧
      lg3 n - lg3 j ≤ (8 / (Real.log 2) ^ 2) * (lg3 n / (log2 n * log2 (log2 n))) := by
  have hx : (1048576 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2_base : log2 1048576 = 20 := by
    have : (1048576 : ℝ) = (2 : ℝ) ^ (20 : ℕ) := by norm_num
    rw [this, log2_pow]; norm_num
  have hL : 20 ≤ log2 n := by rw [← hlog2_base]; exact log2_le_log2 (by norm_num) hx
  have hLL : 4 ≤ log2 (log2 n) := by
    have hlog2_16 : log2 16 = 4 := by
      have : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [this, log2_pow]; norm_num
    rw [← hlog2_16]; exact log2_le_log2 (by norm_num) (by linarith)
  have hθx : lg3 n ≤ log2 n / 2 := by
    have hposLL : 0 < log2 (log2 n) := by linarith
    have h2 : log2 (log2 n) ≤ log2 n / 2 := by
      have hpow : (log2 n) ^ 2 ≤ (2 : ℝ) ^ (log2 n) := by
        have hstep : ∀ m : ℕ, 20 ≤ m → (m + 1 : ℝ) ^ 2 ≤ (2 : ℝ) ^ m := by
          intro m hm
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
          clear hm
          induction d with
          | zero => simp; norm_num
          | succ d ih =>
            push_cast at ih
            set t : ℝ := 20 + (d : ℝ)
            have ht20 : (20 : ℝ) ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) d]
            have hpoly : (t + 2) ^ 2 ≤ 2 * (t + 1) ^ 2 := by nlinarith
            calc (((20 + (d + 1) : ℕ) : ℝ) + 1) ^ 2
                = (t + 2) ^ 2 := by dsimp [t]; push_cast; ring
              _ ≤ 2 * (t + 1) ^ 2 := hpoly
              _ ≤ 2 * (2 : ℝ) ^ (20 + d) := by gcongr
              _ = (2 : ℝ) ^ (20 + (d + 1)) := by
                  rw [show 20 + (d + 1) = (20 + d) + 1 by omega, pow_succ', mul_comm]
        set m : ℕ := Nat.floor (log2 n)
        have hm20 : 20 ≤ m := Nat.le_floor hL
        have hlt : log2 n < m + 1 := Nat.lt_floor_add_one (log2 n)
        have hmle : (m : ℝ) ≤ log2 n := Nat.floor_le (by linarith)
        calc (log2 n) ^ 2 ≤ (m + 1 : ℝ) ^ 2 := by gcongr
          _ ≤ (2 : ℝ) ^ m := hstep m hm20
          _ = (2 : ℝ) ^ (m : ℝ) := by norm_cast
          _ ≤ (2 : ℝ) ^ (log2 n) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hmle
      rw [two_rpow_log2 (by linarith)] at hpow
      have hlog2 := log2_le_log2 (by positivity) hpow
      rw [log2_pow_base (by linarith)] at hlog2
      push_cast at hlog2
      linarith
    have h1 : lg3 n ≤ log2 (log2 n) := by
      have hpow : log2 (log2 n) ≤ (2 : ℝ) ^ log2 (log2 n) := by
        rw [two_rpow_log2 (by linarith)]
        linarith
      have := log2_le_log2 hposLL hpow
      rwa [log2_rpow] at this
    linarith
  exact lg3_sub_le_of_div_le (by linarith : (256 : ℝ) ≤ (n : ℝ))
    (by linarith : (1 : ℝ) ≤ log2 (log2 n)) hθx hj_lo (by exact_mod_cast hj_hi)

end TripleLogBounds

/-! ### 3. Scale Sequences and Limiting Variance -/

section ScaleParameters

/-- Block length `p_k = ⌊2 ^ √k⌋₊` (Section 2). -/
def pSeq (k : ℕ) : ℕ := Nat.floor ((2 : ℝ) ^ Real.sqrt k)

/-- Delay separation `d_k = 2 ^ k` (Section 2). -/
def dSeq (k : ℕ) : ℕ := 2 ^ k

/-- Amplitude `α_k = (p_k * √(k * log₂ k))⁻¹` for `k ≥ 2`, and `0` for `k < 2`. -/
def alphaSeq (k : ℕ) : ℝ :=
  if 2 ≤ k then 1 / ((pSeq k : ℝ) * Real.sqrt ((k : ℝ) * log2 k)) else 0

/-- Normalized weight `a_k = p_k * α_k = (√(k * log₂ k))⁻¹` for `k ≥ 2`. -/
def aSeq (k : ℕ) : ℝ := (pSeq k : ℝ) * alphaSeq k

/-- Limiting variance `σ² = 2 * (ln 2)²`. -/
def sigmaSq : ℝ := 2 * (Real.log 2) ^ 2

/-- Limiting standard deviation `σ = √2 * ln 2`. -/
def sigma : ℝ := Real.sqrt 2 * Real.log 2

lemma pSeq_def (k : ℕ) : pSeq k = Nat.floor ((2 : ℝ) ^ Real.sqrt k) := rfl

lemma dSeq_def (k : ℕ) : dSeq k = 2 ^ k := rfl

lemma alphaSeq_def (k : ℕ) :
    alphaSeq k = if 2 ≤ k then 1 / ((pSeq k : ℝ) * Real.sqrt ((k : ℝ) * log2 k)) else 0 := rfl

lemma aSeq_def (k : ℕ) : aSeq k = (pSeq k : ℝ) * alphaSeq k := rfl

lemma sigmaSq_def : sigmaSq = 2 * (Real.log 2) ^ 2 := rfl

lemma sigma_def : sigma = Real.sqrt 2 * Real.log 2 := rfl

lemma sigma_sq : sigma ^ 2 = sigmaSq := by
  rw [sigma, sigmaSq, mul_pow, Real.sq_sqrt (by norm_num)]

lemma sigma_pos : 0 < sigma := mul_pos (Real.sqrt_pos.mpr (by norm_num)) log_two_pos

lemma sigmaSq_pos : 0 < sigmaSq := by
  rw [← sigma_sq]; exact sq_pos_of_pos sigma_pos

/-- Since `2 (ln 2)² < 1`, we have `σ < 1` (needed to analyze the `1 / σ` normalization). -/
lemma sigma_lt_one : sigma < 1 := by
  have hlog2_lt : Real.log 2 < 7 / 10 := by
    have hexp : (2 : ℝ) < Real.exp ((7 : ℝ) / 10) := by
      have h2 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 10) 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h2
      norm_num at h2
      linarith
    have hlog := Real.log_lt_log (by norm_num) hexp
    rwa [Real.log_exp] at hlog
  have hsq : sigmaSq < 1 := by
    rw [sigmaSq]
    nlinarith [log_two_pos]
  nlinarith [sigma_pos, sigma_sq]

lemma two_le_pSeq {k : ℕ} (hk : 2 ≤ k) : 2 ≤ pSeq k := by
  rw [pSeq, Nat.le_floor_iff (by positivity)]
  have h1 : (1 : ℝ) ≤ Real.sqrt k := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ((by norm_num : (1 : ℝ) ≤ 2).trans (by exact_mod_cast hk))
  calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
    _ ≤ (2 : ℝ) ^ Real.sqrt k := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1

lemma pSeq_pos {k : ℕ} (hk : 2 ≤ k) : 0 < pSeq k := by
  linarith [two_le_pSeq hk]

lemma pSeq_lt_dSeq {k : ℕ} (hk : 2 ≤ k) : pSeq k < dSeq k := by
  rw [pSeq, dSeq, Nat.floor_lt (by positivity)]
  have hsqrt : Real.sqrt k < (k : ℝ) := by
    rw [Real.sqrt_lt' (by positivity)]
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  calc (2 : ℝ) ^ Real.sqrt k < (2 : ℝ) ^ (k : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hsqrt
    _ = ((2 ^ k : ℕ) : ℝ) := by norm_cast

lemma dSeq_pos (k : ℕ) : 0 < dSeq k := pow_pos (by norm_num) k

lemma alphaSeq_pos {k : ℕ} (hk : 2 ≤ k) : 0 < alphaSeq k := by
  rw [alphaSeq, ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
  have hp : (0 : ℝ) < pSeq k := Nat.cast_pos.mpr (pSeq_pos hk)
  have hlogk : 0 < log2 k := log2_pos (by exact_mod_cast hk)
  have hkpos : (0 : ℝ) < k := by positivity
  positivity

lemma aSeq_eq {k : ℕ} (hk : 2 ≤ k) : aSeq k = 1 / Real.sqrt ((k : ℝ) * log2 k) := by
  rw [aSeq, alphaSeq, ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
  have hp : (pSeq k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (pSeq_pos hk)).ne'
  field_simp [hp]

lemma aSeq_pos {k : ℕ} (hk : 2 ≤ k) : 0 < aSeq k := by
  rw [aSeq_eq hk]
  have hlogk : 0 < log2 k := log2_pos (by exact_mod_cast hk)
  have hkpos : (0 : ℝ) < k := by positivity
  positivity

lemma aSeq_sq {k : ℕ} (hk : 2 ≤ k) : aSeq k ^ 2 = 1 / ((k : ℝ) * log2 k) := by
  rw [aSeq_eq hk, one_div, inv_pow, Real.sq_sqrt]
  · rw [one_div]
  · have hlogk : 0 < log2 k := log2_pos (by exact_mod_cast hk)
    positivity

lemma j_le_dSeq_iff {j k : ℕ} (hj : 1 ≤ j) : j ≤ dSeq k ↔ log2 j ≤ (k : ℝ) := by
  rw [dSeq]
  have hjpos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  constructor
  · intro h
    have h' : (j : ℝ) ≤ (2 : ℝ) ^ (k : ℝ) := by exact_mod_cast h
    have := log2_le_log2 hjpos h'
    rwa [log2_rpow] at this
  · intro h
    have h' : (2 : ℝ) ^ log2 j ≤ (2 : ℝ) ^ (k : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) h
    rw [two_rpow_log2 hjpos] at h'
    exact_mod_cast h'

lemma dSeq_lt_iff {j k : ℕ} (hj : 1 ≤ j) : dSeq k < j ↔ (k : ℝ) < log2 j := by
  rw [← not_le, j_le_dSeq_iff hj, not_le]

lemma pSeq_le_iff {j k : ℕ} : pSeq k ≤ j ↔ (k : ℝ) < (log2 ((j : ℝ) + 1)) ^ 2 := by
  rw [pSeq, ← Nat.lt_succ_iff, Nat.floor_lt (by positivity), Nat.cast_succ]
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  constructor
  · intro h
    have hlog := log2_lt_log2 (by positivity) h
    rw [log2_rpow] at hlog
    have hlog_nn : 0 ≤ log2 ((j : ℝ) + 1) := log2_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j])
    calc (k : ℝ) = (Real.sqrt k) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg k)).symm
      _ < (log2 ((j : ℝ) + 1)) ^ 2 := sq_lt_sq.mpr (by
          rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hlog_nn]; exact hlog)
  · intro h
    have hlog_nn : 0 ≤ log2 ((j : ℝ) + 1) := log2_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j])
    have hlog_pos : 0 < log2 ((j : ℝ) + 1) :=
      lt_of_le_of_ne hlog_nn (by
        intro h0; rw [← h0] at h; linarith [Nat.cast_nonneg (α := ℝ) k])
    have hsqrt : Real.sqrt k < log2 ((j : ℝ) + 1) := by
      rw [Real.sqrt_lt' hlog_pos]; exact h
    calc (2 : ℝ) ^ Real.sqrt k < (2 : ℝ) ^ log2 ((j : ℝ) + 1) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hsqrt
      _ = (j : ℝ) + 1 := two_rpow_log2 hj1

lemma lt_pSeq_iff {j k : ℕ} : j < pSeq k ↔ (log2 ((j : ℝ) + 1)) ^ 2 ≤ (k : ℝ) := by
  rw [← not_le, pSeq_le_iff, not_lt]

end ScaleParameters

/-! ### 4. Sum-vs-Integral Comparison for `1 / (k * log₂ k)` -/

section SumIntegralComparison

private lemma hasDerivAt_log_log {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun t ↦ Real.log 2 * Real.log (Real.log t)) (1 / (x * log2 x)) x := by
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have hx0 : x ≠ 0 := by linarith
  have h1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0
  have h2 : HasDerivAt (fun t ↦ Real.log (Real.log t)) ((Real.log x)⁻¹ * x⁻¹) x :=
    (Real.hasDerivAt_log hlogx.ne').comp x h1
  convert h2.const_mul (Real.log 2) using 1
  rw [log2]
  field_simp [hlogx.ne', hx0, log_two_ne_zero]

private lemma continuousOn_inv_mul_log2 {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ContinuousOn (fun x ↦ 1 / (x * log2 x)) (uIcc a b) := by
  rw [uIcc_of_le hab]
  simp only [log2, one_div]
  refine ContinuousOn.inv₀
    (continuousOn_id.mul ((Real.continuousOn_log.mono ?_).div_const _)) ?_
  · intro x hx
    exact (by linarith [ha.trans_le hx.1] : x ≠ 0)
  · intro x hx
    have hx1 : 1 < x := ha.trans_le hx.1
    exact mul_ne_zero (by linarith) (div_ne_zero (Real.log_pos hx1).ne' log_two_ne_zero)

private lemma integral_inv_mul_log2 {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ∫ x in a..b, 1 / (x * log2 x) =
      Real.log 2 * (Real.log (Real.log b) - Real.log (Real.log a)) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx ↦ hasDerivAt_log_log (ha.trans_le (uIcc_of_le hab ▸ hx).1))
    (continuousOn_inv_mul_log2 ha hab).intervalIntegrable]
  ring

private lemma inv_mul_log2_antiOn : AntitoneOn (fun x ↦ 1 / (x * log2 x)) (Ioi 1) := by
  intro x hx y hy hxy
  have h1 : 0 < x * log2 x := mul_pos (by linarith [mem_Ioi.mp hx]) (log2_pos hx)
  exact one_div_le_one_div_of_le h1 (mul_le_mul hxy (log2_le_log2 (by linarith [mem_Ioi.mp hx]) hxy)
    (log2_pos hx).le (by linarith [mem_Ioi.mp hy]))

/-- Upper sum-vs-integral bound for `∑_{k ∈ Icc A B} 1 / (k * log₂ k)`. -/
lemma sum_Icc_inv_mul_log2_le {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    ∑ k ∈ Finset.Icc A B, 1 / ((k : ℝ) * log2 k) ≤
      1 / ((A : ℝ) * log2 A) +
        Real.log 2 * (Real.log (Real.log B) - Real.log (Real.log A)) := by
  induction hAB with
  | refl => simp [Finset.Icc_self]
  | @step m hm ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hm)]
    have hm1 : (1 : ℝ) < m := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast (hA.trans hm)
      linarith
    have hstep : 1 / (((m + 1 : ℕ) : ℝ) * log2 (m + 1)) ≤
        ∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ), 1 / (x * log2 x) := by
      have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
      calc 1 / (((m + 1 : ℕ) : ℝ) * log2 (m + 1))
          = ∫ _ in (m : ℝ)..((m + 1 : ℕ) : ℝ), 1 / (((m + 1 : ℕ) : ℝ) * log2 (m + 1)) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
        _ ≤ ∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ), 1 / (x * log2 x) := by
              refine intervalIntegral.integral_mono_on hle intervalIntegrable_const
                (continuousOn_inv_mul_log2 hm1 hle).intervalIntegrable ?_
              intro x hx
              have hanti := inv_mul_log2_antiOn (mem_Ioi.mpr (hm1.trans_le hx.1))
                (mem_Ioi.mpr (by linarith)) hx.2
              dsimp only at hanti
              push_cast at hanti ⊢
              exact hanti
    rw [integral_inv_mul_log2 hm1 (by exact_mod_cast Nat.le_succ m)] at hstep
    push_cast at ih hstep ⊢
    linarith

/-- Lower sum-vs-integral bound for `∑_{k ∈ Icc A B} 1 / (k * log₂ k)`. -/
lemma le_sum_Icc_inv_mul_log2 {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    Real.log 2 * (Real.log (Real.log ((B + 1 : ℕ) : ℝ)) - Real.log (Real.log A)) ≤
      ∑ k ∈ Finset.Icc A B, 1 / ((k : ℝ) * log2 k) := by
  induction hAB with
  | refl =>
    simp only [Finset.Icc_self, Finset.sum_singleton]
    have hA1 : (1 : ℝ) < A := by
      have : (2 : ℝ) ≤ A := by exact_mod_cast hA
      linarith
    have hle : (A : ℝ) ≤ ((A + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ A
    rw [← integral_inv_mul_log2 hA1 hle]
    calc ∫ x in (A : ℝ)..((A + 1 : ℕ) : ℝ), 1 / (x * log2 x)
        ≤ ∫ _ in (A : ℝ)..((A + 1 : ℕ) : ℝ), 1 / ((A : ℝ) * log2 A) := by
            refine intervalIntegral.integral_mono_on hle
              (continuousOn_inv_mul_log2 hA1 hle).intervalIntegrable intervalIntegrable_const ?_
            intro x hx
            exact inv_mul_log2_antiOn (mem_Ioi.mpr hA1) (mem_Ioi.mpr (hA1.trans_le hx.1)) hx.1
      _ = 1 / ((A : ℝ) * log2 A) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
  | @step m hm ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hm)]
    have hm1 : (1 : ℝ) < ((m + 1 : ℕ) : ℝ) := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast (hA.trans hm)
      push_cast; linarith
    have hle : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (m + 1)
    have hstep : Real.log 2 *
        (Real.log (Real.log ((m + 1 + 1 : ℕ) : ℝ)) - Real.log (Real.log ((m + 1 : ℕ) : ℝ))) ≤
        1 / (((m + 1 : ℕ) : ℝ) * log2 (m + 1)) := by
      rw [← integral_inv_mul_log2 hm1 hle]
      calc ∫ x in ((m + 1 : ℕ) : ℝ)..((m + 1 + 1 : ℕ) : ℝ), 1 / (x * log2 x)
          ≤ ∫ _ in ((m + 1 : ℕ) : ℝ)..((m + 1 + 1 : ℕ) : ℝ),
              1 / (((m + 1 : ℕ) : ℝ) * log2 (m + 1)) := by
              refine intervalIntegral.integral_mono_on hle
                (continuousOn_inv_mul_log2 hm1 hle).intervalIntegrable intervalIntegrable_const ?_
              intro x hx
              have hanti := inv_mul_log2_antiOn (mem_Ioi.mpr hm1)
                (mem_Ioi.mpr (hm1.trans_le hx.1)) hx.1
              dsimp only at hanti
              push_cast at hanti ⊢
              exact hanti
        _ = 1 / (((m + 1 : ℕ) : ℝ) * log2 (m + 1)) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
    push_cast at ih hstep ⊢
    linarith

/-- Expresses `Real.log 2 * (Real.log (Real.log b) - Real.log (Real.log a))` via `log2 (log2 ·)`. -/
lemma log_two_mul_log_log_sub_eq_lg3 {a b : ℝ} (ha : 2 < a) (hb : 2 < b) :
    Real.log 2 * (Real.log (Real.log b) - Real.log (Real.log a)) =
      (Real.log 2) ^ 2 * (log2 (log2 b) - log2 (log2 a)) := by
  have hloga : 0 < Real.log a := Real.log_pos (by linarith)
  have hlogb : 0 < Real.log b := Real.log_pos (by linarith)
  have ha_eq : log2 (log2 a) = (Real.log (Real.log a) - Real.log (Real.log 2)) / Real.log 2 := by
    rw [log2, log2, Real.log_div hloga.ne' log_two_ne_zero]
  have hb_eq : log2 (log2 b) = (Real.log (Real.log b) - Real.log (Real.log 2)) / Real.log 2 := by
    rw [log2, log2, Real.log_div hlogb.ne' log_two_ne_zero]
  rw [ha_eq, hb_eq]
  field_simp [log_two_ne_zero]
  ring

end SumIntegralComparison

end Papers.arxiv_2610_22073
