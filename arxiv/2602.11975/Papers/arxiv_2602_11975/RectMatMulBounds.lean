module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornelius Brand, Radu Curticapean, Petteri
   Kaski, Baitian Li, Ian Orzel, Tim Seppelt, Jiaheng Wang, "Beyond Bilinear Complexity: What
   Works and What Breaks with Many Modes?", arXiv:2602.11975, https://arxiv.org/abs/2602.11975.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_11975.Defs
import Papers.arxiv_2602_11975.RectMatMulCW4
import Papers.arxiv_2602_11975.LogBounds
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Certified Bounds on Rectangular and Square Matrix Multiplication Exponents

This module proves self-contained, field-independent upper bounds on the rectangular and square
matrix multiplication exponents over every field `F`, using the fourth-power Coppersmith–Winograd
three-stage Laser Method (`rectMatMulExp_le_of_cw4_intGibbs` at `q = 5`) and a pure-`ℕ`/`ℤ`
kernel-decidable (`decide`) certificate checker backed by degree-3 `atanh` logarithm bounds:

* `rectMatMulExp_half_le`: `ω(1/2) ≤ 2.046681`
* `matMulExp_le_2374`: `ω ≤ 2.374` (and `matMulExp_le_23755`: `ω ≤ 2.3755`)
* `rectMatMulExp_two_le`: `ω(2) ≤ 3.256689`
-/

namespace Papers.arxiv_2602_11975

public section

/-! ### Section 1: Pure-`ℕ` Logarithm & Entropy Bounds -/

private def logScale : ℕ := 1000000
private def wScale : ℕ := 1000000000
private def l2Lo : ℕ := 6931471803
private def l2Hi : ℕ := 6931471808
private def d10 : ℕ := 10000000000

private def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

/-- Structural-recursion base-2 logarithm with explicit fuel (zero `WellFounded.fix` overhead in
kernel reduction). -/
private def fastLog2 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, m => if m < 2 then 0 else 1 + fastLog2 fuel (m / 2)

private lemma nat_div_le_div_real (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hb' : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [le_div_iff₀ hb']
  exact_mod_cast Nat.div_mul_le_self a b

private lemma div_real_le_ceilDiv (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (ceilDiv a b : ℝ) := by
  have hb' : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [div_le_iff₀ hb']
  have hlt : a + b - 1 < ((a + b - 1) / b + 1) * b := by
    have h1 := Nat.div_add_mod (a + b - 1) b
    have h2 := Nat.mod_lt (a + b - 1) hb
    have h3 : ((a + b - 1) / b + 1) * b = b * ((a + b - 1) / b) + b := by ring
    omega
  have hle : a ≤ ((a + b - 1) / b) * b := by
    have h3 : ((a + b - 1) / b + 1) * b = ((a + b - 1) / b) * b + b := by ring
    omega
  exact_mod_cast hle

private def atanh3LoNat (u v : ℕ) : ℕ :=
  (2 * logScale * (3 * u * v * v + u ^ 3)) / (3 * v ^ 3)

private def atanh3HiNat (u v : ℕ) : ℕ :=
  ceilDiv (2 * logScale * (15 * u * v * v * (v * v - u * u) +
    5 * u ^ 3 * (v * v - u * u) + 3 * u ^ 5)) (15 * v ^ 3 * (v * v - u * u))

private lemma atanh3LoNat_le {a b : ℕ} (hb : 0 < b) (hba : b ≤ a) :
    (atanh3LoNat (a - b) (a + b) : ℝ) ≤ (logScale : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) := by
  have hb' : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have ha' : (b : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr hba
  have hx : (1 : ℝ) ≤ (a : ℝ) / (b : ℝ) := (one_le_div hb').mpr ha'
  have h3 := log_ge_atanh3 hx
  let u := a - b; let v := a + b
  have hv_pos : 0 < v := by omega
  have hv' : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv_pos
  have hu_cast : (u : ℝ) = (a : ℝ) - (b : ℝ) := Nat.cast_sub hba
  have hv_cast : (v : ℝ) = (a : ℝ) + (b : ℝ) := Nat.cast_add a b
  have ht : ((a : ℝ) / (b : ℝ) - 1) / ((a : ℝ) / (b : ℝ) + 1) = (u : ℝ) / (v : ℝ) := by
    rw [hu_cast, hv_cast]; field_simp [hb'.ne', hv'.ne']
  have halg : (logScale : ℝ) * (2 * ((u : ℝ) / (v : ℝ) + ((u : ℝ) / (v : ℝ)) ^ 3 / 3)) =
      ((2 * logScale * (3 * u * v * v + u ^ 3) : ℕ) : ℝ) / ((3 * v ^ 3 : ℕ) : ℝ) := by
    push_cast; field_simp [hv'.ne']
  calc (atanh3LoNat u v : ℝ)
      ≤ ((2 * logScale * (3 * u * v * v + u ^ 3) : ℕ) : ℝ) / ((3 * v ^ 3 : ℕ) : ℝ) :=
        nat_div_le_div_real _ _ (Nat.mul_pos (by decide) (pow_pos hv_pos 3))
    _ = (logScale : ℝ) * (2 * ((u : ℝ) / (v : ℝ) + ((u : ℝ) / (v : ℝ)) ^ 3 / 3)) := halg.symm
    _ ≤ (logScale : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) := by
        rw [← ht]; exact mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)

private lemma halg_atanh3Hi {u v : ℕ} (hv_pos : 0 < v) (huv_sq : u * u < v * v) :
    (logScale : ℝ) * (2 * ((u : ℝ) / (v : ℝ) + ((u : ℝ) / (v : ℝ)) ^ 3 / 3 +
      ((u : ℝ) / (v : ℝ)) ^ 5 / (5 * (1 - ((u : ℝ) / (v : ℝ)) ^ 2)))) =
    ((2 * logScale * (15 * u * v * v * (v * v - u * u) +
        5 * u ^ 3 * (v * v - u * u) + 3 * u ^ 5) : ℕ) : ℝ) /
      ((15 * v ^ 3 * (v * v - u * u) : ℕ) : ℝ) := by
  have hv' : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv_pos
  have hdiff_pos : 0 < v * v - u * u := Nat.sub_pos_of_lt huv_sq
  have hdiff_cast : ((v * v - u * u : ℕ) : ℝ) = (v : ℝ) ^ 2 - (u : ℝ) ^ 2 := by
    rw [Nat.cast_sub huv_sq.le, Nat.cast_mul, Nat.cast_mul, sq, sq]
  have hdiff_ne : (v : ℝ) ^ 2 - (u : ℝ) ^ 2 ≠ 0 := by
    rw [← hdiff_cast]; exact (Nat.cast_pos.mpr hdiff_pos).ne'
  have h1mt : 1 - ((u : ℝ) / (v : ℝ)) ^ 2 = ((v : ℝ) ^ 2 - (u : ℝ) ^ 2) / (v : ℝ) ^ 2 := by
    field_simp [hv'.ne']
  rw [h1mt]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, hdiff_cast]
  field_simp [hv'.ne', hdiff_ne]; ring

private lemma le_atanh3HiNat {a b : ℕ} (hb : 0 < b) (hba : b ≤ a) :
    (logScale : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) ≤ (atanh3HiNat (a - b) (a + b) : ℝ) := by
  have hb' : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have ha' : (b : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr hba
  have hx : (1 : ℝ) ≤ (a : ℝ) / (b : ℝ) := (one_le_div hb').mpr ha'
  have h3 := log_le_atanh3 hx
  let u := a - b; let v := a + b
  have hv_pos : 0 < v := by omega
  have huv_lt : u < v := by omega
  have huv_sq : u * u < v * v := Nat.mul_lt_mul_of_lt_of_lt huv_lt huv_lt
  have hdiff_pos : 0 < v * v - u * u := Nat.sub_pos_of_lt huv_sq
  have hv' : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv_pos
  have hu_cast : (u : ℝ) = (a : ℝ) - (b : ℝ) := Nat.cast_sub hba
  have hv_cast : (v : ℝ) = (a : ℝ) + (b : ℝ) := Nat.cast_add a b
  have ht : ((a : ℝ) / (b : ℝ) - 1) / ((a : ℝ) / (b : ℝ) + 1) = (u : ℝ) / (v : ℝ) := by
    rw [hu_cast, hv_cast]; field_simp [hb'.ne', hv'.ne']
  calc (logScale : ℝ) * Real.log ((a : ℝ) / (b : ℝ))
      ≤ (logScale : ℝ) * (2 * ((u : ℝ) / (v : ℝ) + ((u : ℝ) / (v : ℝ)) ^ 3 / 3 +
          ((u : ℝ) / (v : ℝ)) ^ 5 / (5 * (1 - ((u : ℝ) / (v : ℝ)) ^ 2)))) := by
        rw [← ht]; exact mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
    _ = ((2 * logScale * (15 * u * v * v * (v * v - u * u) +
          5 * u ^ 3 * (v * v - u * u) + 3 * u ^ 5) : ℕ) : ℝ) /
        ((15 * v ^ 3 * (v * v - u * u) : ℕ) : ℝ) := halg_atanh3Hi hv_pos huv_sq
    _ ≤ (atanh3HiNat u v : ℝ) :=
        div_real_le_ceilDiv _ _ (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hv_pos 3)) hdiff_pos)

private def logLoNat (m : ℕ) : ℕ :=
  if m ≤ 1 then 0
  else
    let k := fastLog2 48 m
    let p2 := 2 ^ k
    if p2 ≤ m ∧ m < 2 * p2 then
      if 2 * m ≤ 3 * p2 then
        (k * l2Lo * logScale) / d10 + atanh3LoNat (m - p2) (m + p2)
      else
        ((k + 1) * l2Lo * logScale) / d10 - atanh3HiNat (2 * p2 - m) (2 * p2 + m)
    else 0

private def logHiNat (m : ℕ) : ℕ :=
  if m ≤ 1 then 0
  else
    let k := fastLog2 48 m
    let p2 := 2 ^ k
    if p2 ≤ m ∧ m < 2 * p2 then
      if 2 * m ≤ 3 * p2 then
        ceilDiv (k * l2Hi * logScale) d10 + atanh3HiNat (m - p2) (m + p2)
      else
        ceilDiv ((k + 1) * l2Hi * logScale) d10 - atanh3LoNat (2 * p2 - m) (2 * p2 + m)
    else logScale * m

private lemma logLoNat_le {m : ℕ} (hm : 0 < m) :
    (logLoNat m : ℝ) ≤ (logScale : ℝ) * Real.log (m : ℝ) := by
  unfold logLoNat
  by_cases h1 : m ≤ 1
  · simp only [h1, ↓reduceIte, Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hm))
  · simp only [h1, ↓reduceIte]
    set k := fastLog2 48 m
    set p2 := 2 ^ k
    by_cases hrng : p2 ≤ m ∧ m < 2 * p2
    · simp only [hrng, and_self, ↓reduceIte]
      have hp2_pos : 0 < p2 := pow_pos (by decide) k
      have hlo2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
      by_cases hmid : 2 * m ≤ 3 * p2
      · simp only [hmid, ↓reduceIte]
        have hlog_eq : Real.log (m : ℝ) = (k : ℝ) * Real.log 2 + Real.log ((m : ℝ) / (p2 : ℝ)) := by
          rw [Real.log_div (Nat.cast_pos.mpr hm).ne' (Nat.cast_pos.mpr hp2_pos).ne']
          have hp2_cast : (p2 : ℝ) = (2 : ℝ) ^ k := by dsimp only [p2]; push_cast; rfl
          rw [hp2_cast, Real.log_pow]; ring
        have hk_bd : (((k * l2Lo * logScale) / d10 : ℕ) : ℝ) ≤
            (logScale : ℝ) * ((k : ℝ) * Real.log 2) := by
          have hdiv := nat_div_le_div_real (k * l2Lo * logScale) d10 (by decide)
          have hnum : ((k * l2Lo * logScale : ℕ) : ℝ) / (d10 : ℝ) =
              (logScale : ℝ) * ((k : ℝ) * (0.6931471803 : ℝ)) := by
            dsimp only [l2Lo, d10]; push_cast; ring
          have hmul : (logScale : ℝ) * ((k : ℝ) * (0.6931471803 : ℝ)) ≤
              (logScale : ℝ) * ((k : ℝ) * Real.log 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlo2.le (Nat.cast_nonneg k))
              (Nat.cast_nonneg _)
          exact hdiv.trans (hnum.le.trans hmul)
        have ha := atanh3LoNat_le hp2_pos hrng.1
        rw [Nat.cast_add, hlog_eq, mul_add]
        exact add_le_add hk_bd ha
      · simp only [hmid, ↓reduceIte]
        have hlog_eq : Real.log (m : ℝ) =
            ((k + 1 : ℕ) : ℝ) * Real.log 2 - Real.log (((2 * p2 : ℕ) : ℝ) / (m : ℝ)) := by
          rw [Real.log_div (Nat.cast_pos.mpr (by omega)).ne' (Nat.cast_pos.mpr hm).ne']
          have hp2_cast : ((2 * p2 : ℕ) : ℝ) = (2 : ℝ) ^ (k + 1) := by
            dsimp only [p2]; rw [pow_succ']; push_cast; rfl
          rw [hp2_cast, Real.log_pow]; ring
        have hk_bd : ((((k + 1) * l2Lo * logScale) / d10 : ℕ) : ℝ) ≤
            (logScale : ℝ) * (((k + 1 : ℕ) : ℝ) * Real.log 2) := by
          have hdiv := nat_div_le_div_real ((k + 1) * l2Lo * logScale) d10 (by decide)
          have hnum : (((k + 1) * l2Lo * logScale : ℕ) : ℝ) / (d10 : ℝ) =
              (logScale : ℝ) * (((k + 1 : ℕ) : ℝ) * (0.6931471803 : ℝ)) := by
            dsimp only [l2Lo, d10]; push_cast; ring
          have hmul : (logScale : ℝ) * (((k + 1 : ℕ) : ℝ) * (0.6931471803 : ℝ)) ≤
              (logScale : ℝ) * (((k + 1 : ℕ) : ℝ) * Real.log 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlo2.le (Nat.cast_nonneg _))
              (Nat.cast_nonneg _)
          exact hdiv.trans (hnum.le.trans hmul)
        have ha := le_atanh3HiNat hm hrng.2.le
        by_cases hsub : atanh3HiNat (2 * p2 - m) (2 * p2 + m) ≤ ((k + 1) * l2Lo * logScale) / d10
        · rw [Nat.cast_sub hsub, hlog_eq, mul_sub]
          exact sub_le_sub hk_bd ha
        · have h0 : ((k + 1) * l2Lo * logScale) / d10 -
              atanh3HiNat (2 * p2 - m) (2 * p2 + m) = 0 :=
            Nat.sub_eq_zero_of_le (le_of_not_ge hsub)
          rw [h0, Nat.cast_zero]
          exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hm))
    · simp only [hrng, ↓reduceIte, Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hm))

private lemma le_logHiNat {m : ℕ} (hm : 0 < m) :
    (logScale : ℝ) * Real.log (m : ℝ) ≤ (logHiNat m : ℝ) := by
  unfold logHiNat
  by_cases h1 : m ≤ 1
  · have hm1 : m = 1 := by omega
    subst hm1; simp
  · simp only [h1, ↓reduceIte]
    set k := fastLog2 48 m
    set p2 := 2 ^ k
    by_cases hrng : p2 ≤ m ∧ m < 2 * p2
    · simp only [hrng, and_self, ↓reduceIte]
      have hp2_pos : 0 < p2 := pow_pos (by decide) k
      have hhi2 : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
      by_cases hmid : 2 * m ≤ 3 * p2
      · simp only [hmid, ↓reduceIte]
        have hlog_eq : Real.log (m : ℝ) = (k : ℝ) * Real.log 2 + Real.log ((m : ℝ) / (p2 : ℝ)) := by
          rw [Real.log_div (Nat.cast_pos.mpr hm).ne' (Nat.cast_pos.mpr hp2_pos).ne']
          have hp2_cast : (p2 : ℝ) = (2 : ℝ) ^ k := by dsimp only [p2]; push_cast; rfl
          rw [hp2_cast, Real.log_pow]; ring
        have hk_bd : (logScale : ℝ) * ((k : ℝ) * Real.log 2) ≤
            (ceilDiv (k * l2Hi * logScale) d10 : ℝ) := by
          have hdiv := div_real_le_ceilDiv (k * l2Hi * logScale) d10 (by decide)
          have hnum : ((k * l2Hi * logScale : ℕ) : ℝ) / (d10 : ℝ) =
              (logScale : ℝ) * ((k : ℝ) * (0.6931471808 : ℝ)) := by
            dsimp only [l2Hi, d10]; push_cast; ring
          have hmul : (logScale : ℝ) * ((k : ℝ) * Real.log 2) ≤
              (logScale : ℝ) * ((k : ℝ) * (0.6931471808 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhi2.le (Nat.cast_nonneg k))
              (Nat.cast_nonneg _)
          exact hmul.trans (hnum.symm.le.trans hdiv)
        have ha := le_atanh3HiNat hp2_pos hrng.1
        rw [Nat.cast_add, hlog_eq, mul_add]
        exact add_le_add hk_bd ha
      · simp only [hmid, ↓reduceIte]
        have hlog_eq : Real.log (m : ℝ) =
            ((k + 1 : ℕ) : ℝ) * Real.log 2 - Real.log (((2 * p2 : ℕ) : ℝ) / (m : ℝ)) := by
          rw [Real.log_div (Nat.cast_pos.mpr (by omega)).ne' (Nat.cast_pos.mpr hm).ne']
          have hp2_cast : ((2 * p2 : ℕ) : ℝ) = (2 : ℝ) ^ (k + 1) := by
            dsimp only [p2]; rw [pow_succ']; push_cast; rfl
          rw [hp2_cast, Real.log_pow]; ring
        have hk_bd : (logScale : ℝ) * (((k + 1 : ℕ) : ℝ) * Real.log 2) ≤
            (ceilDiv ((k + 1) * l2Hi * logScale) d10 : ℝ) := by
          have hdiv := div_real_le_ceilDiv ((k + 1) * l2Hi * logScale) d10 (by decide)
          have hnum : (((k + 1) * l2Hi * logScale : ℕ) : ℝ) / (d10 : ℝ) =
              (logScale : ℝ) * (((k + 1 : ℕ) : ℝ) * (0.6931471808 : ℝ)) := by
            dsimp only [l2Hi, d10]; push_cast; ring
          have hmul : (logScale : ℝ) * (((k + 1 : ℕ) : ℝ) * Real.log 2) ≤
              (logScale : ℝ) * (((k + 1 : ℕ) : ℝ) * (0.6931471808 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhi2.le (Nat.cast_nonneg _))
              (Nat.cast_nonneg _)
          exact hmul.trans (hnum.symm.le.trans hdiv)
        have ha := atanh3LoNat_le hm hrng.2.le
        have hsub_le : (ceilDiv ((k + 1) * l2Hi * logScale) d10 : ℝ) -
            (atanh3LoNat (2 * p2 - m) (2 * p2 + m) : ℝ) ≤
            ((ceilDiv ((k + 1) * l2Hi * logScale) d10 -
              atanh3LoNat (2 * p2 - m) (2 * p2 + m) : ℕ) : ℝ) := by
          by_cases hle : atanh3LoNat (2 * p2 - m) (2 * p2 + m) ≤
              ceilDiv ((k + 1) * l2Hi * logScale) d10
          · rw [Nat.cast_sub hle]
          · have hlt : (ceilDiv ((k + 1) * l2Hi * logScale) d10 : ℝ) <
                (atanh3LoNat (2 * p2 - m) (2 * p2 + m) : ℝ) := Nat.cast_lt.mpr (lt_of_not_ge hle)
            linarith [Nat.cast_nonneg (α := ℝ)
              (ceilDiv ((k + 1) * l2Hi * logScale) d10 - atanh3LoNat (2 * p2 - m) (2 * p2 + m))]
        rw [hlog_eq, mul_sub]
        exact (sub_le_sub hk_bd ha).trans hsub_le
    · simp only [hrng, ↓reduceIte, Nat.cast_mul]
      have hlog_le : Real.log (m : ℝ) ≤ (m : ℝ) :=
        (Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr hm)).trans (by linarith)
      exact mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg _)

/-- Pure-integer lower bound (in units of `1 / logScale`) on `H(P) * log 2` for a discrete
distribution given by nonnegative integer counts `l` summing to `D`. -/
private def entNatsLo (l : List ℕ) (D : ℕ) : ℕ :=
  if D = 0 then 0
  else
    let logD := logLoNat D
    let z : ℤ := (l.map fun (ci : ℕ) =>
      if ci = 0 then (0 : ℤ) else (ci : ℤ) * ((logD : ℤ) - (logHiNat ci : ℤ))).sum
    if z ≤ 0 then 0 else z.toNat / D

private lemma entNatsLo_le {n : ℕ} (c : Fin n → ℕ) (D : ℕ) (hD_pos : 0 < D)
    (hD_eq : ∑ i : Fin n, c i = D) :
    (entNatsLo ((List.finRange n).map c) D : ℝ) ≤
      (logScale : ℝ) * (shannonEntropy (fun i => (c i : ℝ) / (D : ℝ)) * Real.log 2) := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hD_rpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
  have hProb : IsProbDist (fun i : Fin n => (c i : ℝ) / (D : ℝ)) := by
    refine ⟨fun i => div_nonneg (Nat.cast_nonneg _) hD_rpos.le, ?_⟩
    rw [← Finset.sum_div, ← Nat.cast_sum, hD_eq, div_self hD_rpos.ne']
  have hent_eq : (logScale : ℝ) * (D : ℝ) *
      (shannonEntropy (fun i => (c i : ℝ) / (D : ℝ)) * Real.log 2) =
      ∑ i : Fin n, if c i = 0 then (0 : ℝ)
        else (c i : ℝ) * ((logScale : ℝ) * Real.log (D : ℝ) -
          (logScale : ℝ) * Real.log (c i : ℝ)) := by
    rw [shannonEntropy_eq_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h0 : c i = 0
    · simp [h0]
    · have hci_pos : (0 : ℝ) < (c i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      simp only [h0, ↓reduceIte, Real.logb, Real.log_div hci_pos.ne' hD_rpos.ne']
      field_simp [hlog2_pos.ne', hD_rpos.ne']; ring
  unfold entNatsLo
  simp only [hD_pos.ne', ↓reduceIte]
  set z : ℤ := (((List.finRange n).map c).map fun (ci : ℕ) =>
    if ci = 0 then (0 : ℤ) else (ci : ℤ) * ((logLoNat D : ℤ) - (logHiNat ci : ℤ))).sum
  split_ifs with hz
  · rw [Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (shannonEntropy_nonneg hProb) hlog2_pos.le)
  · have hz_pos : 0 < z := lt_of_not_ge hz
    have hz_sum : (z : ℝ) = ∑ i : Fin n, if c i = 0 then (0 : ℝ)
        else (c i : ℝ) * ((logLoNat D : ℝ) - (logHiNat (c i) : ℝ)) := by
      have hz_eq : z = ∑ i : Fin n,
          if c i = 0 then (0 : ℤ) else (c i : ℤ) * ((logLoNat D : ℤ) - (logHiNat (c i) : ℤ)) := by
        dsimp only [z]; rw [List.map_map, Fin.sum_univ_def]; rfl
      rw [hz_eq, Int.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> push_cast <;> rfl
    have hz_le : (z : ℝ) ≤ (logScale : ℝ) * (D : ℝ) *
        (shannonEntropy (fun i => (c i : ℝ) / (D : ℝ)) * Real.log 2) := by
      rw [hz_sum, hent_eq]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases h0 : c i = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        exact mul_le_mul_of_nonneg_left
          (sub_le_sub (logLoNat_le hD_pos) (le_logHiNat (Nat.pos_of_ne_zero h0)))
          (Nat.cast_nonneg _)
    have hdiv := nat_div_le_div_real z.toNat D hD_pos
    have htoNat : (z.toNat : ℝ) = (z : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hz_pos.le
    rw [htoNat] at hdiv
    have hle' : (z : ℝ) / (D : ℝ) ≤
        (logScale : ℝ) * (shannonEntropy (fun i => (c i : ℝ) / (D : ℝ)) * Real.log 2) := by
      rw [div_le_iff₀ hD_rpos]
      linarith [hz_le]
    exact hdiv.trans hle'

/-! ### Section 2: Computable Support Lists & Pure-`ℕ` CW4 Certificate Checker -/

private def cw4SupList : List (Fin 3 → Fin 9) :=
  (List.finRange 9).flatMap fun a =>
    (List.finRange 9).filterMap fun b =>
      if h : a.1 + b.1 ≤ 8 then some ![a, b, ⟨8 - a.1 - b.1, by omega⟩] else none

private def cw4IntList : List (Fin 3 → Fin 9) :=
  cw4SupList.filter fun v => (v 0).1 != 0 && (v 1).1 != 0 && (v 2).1 != 0

private def cw2SupList : List (Fin 3 → Fin 5) :=
  (List.finRange 5).flatMap fun a =>
    (List.finRange 5).filterMap fun b =>
      if h : a.1 + b.1 ≤ 4 then some ![a, b, ⟨4 - a.1 - b.1, by omega⟩] else none

private def cw4SplitsList (v : Fin 3 → Fin 9) : List (Fin 3 → Fin 5) :=
  cw2SupList.filter fun w =>
    (w 0).1 ≤ (v 0).1 && (w 1).1 ≤ (v 1).1 && (w 2).1 ≤ (v 2).1 &&
      (v 0).1 - (w 0).1 ≤ 4 && (v 1).1 - (w 1).1 ≤ 4 && (v 2).1 - (w 2).1 ≤ 4

private lemma cw4SupList_nodup : cw4SupList.Nodup := by decide

private lemma cw4SupList_toFinset : cw4SupList.toFinset = cw4Support := by
  ext v
  simp only [List.mem_toFinset, cw4SupList, mem_cw4Support,
    List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨a, b, h⟩
    by_cases hle : a.1 + b.1 ≤ 8
    · simp only [hle, ↓reduceDIte, Option.some.injEq] at h
      subst h
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      omega
    · simp only [hle, ↓reduceDIte, reduceCtorEq] at h
  · intro hsum
    refine ⟨v 0, v 1, ?_⟩
    have hle : (v 0).1 + (v 1).1 ≤ 8 := by omega
    simp only [hle, ↓reduceDIte, Option.some.injEq]
    funext j
    match j with
    | 0 => rfl
    | 1 => rfl
    | 2 =>
      apply Fin.ext
      simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      omega

private lemma cw4IntList_nodup : cw4IntList.Nodup := cw4SupList_nodup.filter _

private lemma cw4IntList_toFinset : cw4IntList.toFinset = cw4IntSupport := by
  ext v
  simp only [List.mem_toFinset, cw4IntList, List.mem_filter, Bool.and_eq_true, bne_iff_ne,
    Fin.val_ne_zero_iff, mem_cw4IntSupport, ← cw4SupList_toFinset]
  tauto

private lemma cw2SupList_nodup : cw2SupList.Nodup := by decide

private lemma cw2SupList_toFinset : cw2SupList.toFinset = cw2Support := by
  ext v
  simp only [List.mem_toFinset, cw2SupList, mem_cw2Support,
    List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨a, b, h⟩
    by_cases hle : a.1 + b.1 ≤ 4
    · simp only [hle, ↓reduceDIte, Option.some.injEq] at h
      subst h
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      omega
    · simp only [hle, ↓reduceDIte, reduceCtorEq] at h
  · intro hsum
    refine ⟨v 0, v 1, ?_⟩
    have hle : (v 0).1 + (v 1).1 ≤ 4 := by omega
    simp only [hle, ↓reduceDIte, Option.some.injEq]
    funext j
    match j with
    | 0 => rfl
    | 1 => rfl
    | 2 =>
      apply Fin.ext
      simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      omega

private lemma cw4SplitsList_nodup (v : Fin 3 → Fin 9) : (cw4SplitsList v).Nodup :=
  cw2SupList_nodup.filter _

private lemma cw4SplitsList_toFinset (v : Fin 3 → Fin 9) :
    (cw4SplitsList v).toFinset = cw4Splits v := by
  ext w
  simp only [List.mem_toFinset, cw4SplitsList, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq, mem_cw4Splits, ← cw2SupList_toFinset]
  tauto

private lemma sum_subtype_eq_list_sum {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    {l : List α} {S : Finset α} (hn : l.Nodup) (hS : l.toFinset = S) (f : α → β) :
    (∑ x : S, f x.1) = (l.map f).sum := by
  rw [← Finset.sum_subtype S (fun _ => Iff.rfl) f, ← hS, List.sum_toFinset f hn]

private lemma sum_subtype_filter_eq_list_sum {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    {l : List α} {S : Finset α} (hn : l.Nodup) (hS : l.toFinset = S)
    (P : α → Prop) [DecidablePred P] (p : α → Bool) (hp : ∀ x, p x = true ↔ P x) (f : α → β) :
    (∑ x : S with P x.1, f x.1) = ((l.filter p).map f).sum := by
  have h1 : (∑ x : S with P x.1, f x.1) = ∑ x ∈ S.filter P, f x := by
    rw [Finset.sum_filter,
      ← Finset.sum_subtype S (fun _ => Iff.rfl) (fun x => if P x then f x else 0),
      ← Finset.sum_filter]
  rw [h1, ← hS]
  have hflt : (l.filter p).toFinset = l.toFinset.filter P := by
    ext x; simp [hp]
  rw [← hflt, List.sum_toFinset f (hn.filter _)]

private def vec3Eq5 (a b : Fin 3 → Fin 5) : Bool :=
  (a 0).1 == (b 0).1 && (a 1).1 == (b 1).1 && (a 2).1 == (b 2).1

private lemma vec3Eq5_iff (a b : Fin 3 → Fin 5) : vec3Eq5 a b = true ↔ a = b := by
  unfold vec3Eq5
  simp only [Bool.and_eq_true, beq_iff_eq, Fin.val_inj]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩
    funext j; match j with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2
  · intro h; subst h; exact ⟨⟨rfl, rfl⟩, rfl⟩

private def cw4W1 (a4 : Fin 3 → Fin 9 → ℕ) (v : Fin 3 → Fin 9) : ℕ :=
  a4 0 (v 0) * a4 1 (v 1) * a4 2 (v 2)

private def cw4W2 (amid : (Fin 3 → Fin 9) → Fin 3 → Fin 5 → ℕ)
    (v : Fin 3 → Fin 9) (w : Fin 3 → Fin 5) : ℕ :=
  amid v 0 (w 0) * amid v 1 (w 1) * amid v 2 (w 2)

private def cw4D4 (a4 : Fin 3 → Fin 9 → ℕ) : ℕ :=
  (cw4SupList.map (cw4W1 a4)).sum

private def cw4Dmid (amid : (Fin 3 → Fin 9) → Fin 3 → Fin 5 → ℕ) (v : Fin 3 → Fin 9) : ℕ :=
  ((cw4SplitsList v).map (cw4W2 amid v)).sum

private def cw4H1Lo (a4 : Fin 3 → Fin 9 → ℕ) (j : Fin 3) : ℕ :=
  let D4 := cw4D4 a4
  entNatsLo ((List.finRange 9).map fun b =>
    ((cw4SupList.filter fun v => (v j).1 == b.1).map (cw4W1 a4)).sum) D4

private def cw4H2Lo (a4 : Fin 3 → Fin 9 → ℕ)
    (amid : (Fin 3 → Fin 9) → Fin 3 → Fin 5 → ℕ) (j : Fin 3) : ℕ :=
  let D4 := cw4D4 a4
  (cw4IntList.map fun v =>
    cw4W1 a4 v * entNatsLo ((List.finRange 5).map fun b =>
      (((cw4SplitsList v).filter fun w => (w j).1 == b.1).map (cw4W2 amid v)).sum)
      (cw4Dmid amid v)).sum / D4

private def cw4W2Hit (amid : (Fin 3 → Fin 9) → Fin 3 → Fin 5 → ℕ)
    (v : Fin 3 → Fin 9) (u : Fin 3 → Fin 5) : ℕ :=
  ((cw4SplitsList v).map fun w =>
    cw4W2 amid v w *
      ((if vec3Eq5 w u then 1 else 0) +
        (if vec3Eq5 (cw4SplitRem v w) u then 1 else 0))).sum

private def cw4Lvl2Lo (a4 : Fin 3 → Fin 9 → ℕ)
    (amid : (Fin 3 → Fin 9) → Fin 3 → Fin 5 → ℕ) (u : Fin 3 → Fin 5) : ℕ :=
  let D4 := cw4D4 a4
  (cw4IntList.map fun v =>
    (cw4W1 a4 v * cw4W2Hit amid v u * wScale) / (D4 * cw4Dmid amid v)).sum

private def cw4Lvl2Hi (a4 : Fin 3 → Fin 9 → ℕ)
    (amid : (Fin 3 → Fin 9) → Fin 3 → Fin 5 → ℕ) (u : Fin 3 → Fin 5) : ℕ :=
  let D4 := cw4D4 a4
  (cw4IntList.map fun v =>
    ceilDiv (cw4W1 a4 v * cw4W2Hit amid v u * wScale) (D4 * cw4Dmid amid v)).sum

private def cw4H3Lo (a4 : Fin 3 → Fin 9 → ℕ)
    (amid : (Fin 3 → Fin 9) → Fin 3 → Fin 5 → ℕ) (pa pb ra rb : ℕ) (j : Fin 3) : ℕ :=
  let w0 := cw4Lvl2Lo a4 amid (cw2IntVec 0)
  let w1 := cw4Lvl2Lo a4 amid (cw2IntVec 1)
  let w2 := cw4Lvl2Lo a4 amid (cw2IntVec 2)
  let eP := entNatsLo [pa, 2 * pb, pa] (2 * (pa + pb))
  let eR := entNatsLo [ra, 2 * rb, ra] (2 * (ra + rb))
  let l2 := logLoNat 2
  match j with
  | 0 => (w0 * l2 + w1 * eR + w2 * l2) / wScale
  | 1 => (w0 * l2 + w1 * l2 + w2 * eR) / wScale
  | 2 => (w0 * eP + w1 * l2 + w2 * l2) / wScale

private def cw4LnALo (q : ℕ) (a4 : Fin 3 → Fin 9 → ℕ)
    (amid : (Fin 3 → Fin 9) → Fin 3 → Fin 5 → ℕ) (pa pb ra rb : ℕ) : ℕ :=
  let D4 := cw4D4 a4
  let lq := logLoNat q
  let w0 := cw4Lvl2Lo a4 amid (cw2IntVec 0)
  let w1 := cw4Lvl2Lo a4 amid (cw2IntVec 1)
  let w2 := cw4Lvl2Lo a4 amid (cw2IntVec 2)
  (((cw4SupList.filter fun v => (v 2).1 == 0).map fun v =>
      cw4W1 a4 v * logLoNat (cw4Coeff q (v 0).1)).sum / D4) +
  (((cw2SupList.filter fun u => (u 2).1 == 0).map fun u =>
      cw4Lvl2Lo a4 amid u * logLoNat (cw2Coeff q (u 0).1)).sum / wScale) +
  ((w0 * pa * lq) / (wScale * (pa + pb)) +
    ((w1 + w2) * rb * lq) / (wScale * (ra + rb)))

private def cw4LnBLo (q : ℕ) (a4 : Fin 3 → Fin 9 → ℕ)
    (amid : (Fin 3 → Fin 9) → Fin 3 → Fin 5 → ℕ) (pa pb ra rb : ℕ) : ℕ :=
  let D4 := cw4D4 a4
  let lq := logLoNat q
  let w0 := cw4Lvl2Lo a4 amid (cw2IntVec 0)
  let w1 := cw4Lvl2Lo a4 amid (cw2IntVec 1)
  let w2 := cw4Lvl2Lo a4 amid (cw2IntVec 2)
  (((cw4SupList.filter fun v => (v 1).1 == 0 && (v 2).1 != 0).map fun v =>
      cw4W1 a4 v * logLoNat (cw4Coeff q (v 0).1)).sum / D4) +
  (((cw2SupList.filter fun u => (u 1).1 == 0 && (u 2).1 != 0).map fun u =>
      cw4Lvl2Lo a4 amid u * logLoNat (cw2Coeff q (u 0).1)).sum / wScale) +
  ((w0 * pb * lq) / (wScale * (pa + pb)) +
    (w1 * rb * lq) / (wScale * (ra + rb)) +
    (w2 * ra * lq) / (wScale * (ra + rb)))

private def cw4LnBHi (q : ℕ) (a4 : Fin 3 → Fin 9 → ℕ)
    (amid : (Fin 3 → Fin 9) → Fin 3 → Fin 5 → ℕ) (pa pb ra rb : ℕ) : ℕ :=
  let D4 := cw4D4 a4
  let lq := logHiNat q
  let w0 := cw4Lvl2Hi a4 amid (cw2IntVec 0)
  let w1 := cw4Lvl2Hi a4 amid (cw2IntVec 1)
  let w2 := cw4Lvl2Hi a4 amid (cw2IntVec 2)
  ceilDiv (((cw4SupList.filter fun v => (v 1).1 == 0 && (v 2).1 != 0).map fun v =>
      cw4W1 a4 v * logHiNat (cw4Coeff q (v 0).1)).sum) D4 +
  ceilDiv (((cw2SupList.filter fun u => (u 1).1 == 0 && (u 2).1 != 0).map fun u =>
      cw4Lvl2Hi a4 amid u * logHiNat (cw2Coeff q (u 0).1)).sum) wScale +
  (ceilDiv (w0 * pb * lq) (wScale * (pa + pb)) +
    ceilDiv (w1 * rb * lq) (wScale * (ra + rb)) +
    ceilDiv (w2 * ra * lq) (wScale * (ra + rb)))

private def cw4CertCheck (q r s numT denT : ℕ) (a4 : Fin 3 → Fin 9 → ℕ)
    (amid : (Fin 3 → Fin 9) → Fin 3 → Fin 5 → ℕ) (pa pb ra rb : ℕ) : Bool :=
  let lnBLo := cw4LnBLo q a4 amid pa pb ra rb
  let lnBHi := cw4LnBHi q a4 amid pa pb ra rb
  let lnALo := cw4LnALo q a4 amid pa pb ra rb
  let hTot := min (cw4H1Lo a4 0) (cw4H1Lo a4 2) +
    min (cw4H2Lo a4 amid 0) (cw4H2Lo a4 amid 2) +
    min (cw4H3Lo a4 amid pa pb ra rb 0) (cw4H3Lo a4 amid pa pb ra rb 2)
  let rhs := 4 * logHiNat (q + 2)
  (0 < lnBLo) && (r * lnBHi ≤ s * lnALo) && (hTot ≤ rhs) &&
    ((rhs - hTot) * denT ≤ numT * lnBLo)

/-! ### Section 3: Soundness of `cw4CertCheck` -/

private lemma cw4Level2Weight_nonneg (a4 : Fin 3 → Fin 9 → ℕ)
    (amid : cw4IntSupport → Fin 3 → Fin 5 → ℕ) (u : cw2Support) :
    0 ≤ cw4Level2Weight a4 amid u :=
  Finset.sum_nonneg fun _ _ =>
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

private lemma cw4D4_eq (a4 : Fin 3 → Fin 9 → ℕ) :
    cw4D4 a4 = cw4Weight1Tot a4 :=
  (sum_subtype_eq_list_sum cw4SupList_nodup cw4SupList_toFinset (cw4W1 a4)).symm

private lemma cw4Dmid_eq (amid : (Fin 3 → Fin 9) → Fin 3 → Fin 5 → ℕ) (v : cw4IntSupport) :
    cw4Dmid amid v.1 = cw4Weight2Tot (fun x => amid x.1) v :=
  (sum_subtype_eq_list_sum (cw4SplitsList_nodup v.1) (cw4SplitsList_toFinset v.1)
    (cw4W2 amid v.1)).symm

private lemma cw4W2Hit_eq (amid : (Fin 3 → Fin 9) → Fin 3 → Fin 5 → ℕ)
    (v : cw4IntSupport) (u : cw2Support) :
    cw4W2Hit amid v.1 u.1 =
      ∑ w : cw4Splits v.1, cw4Weight2 (fun x => amid x.1) v w *
        ((if w.1 = u.1 then 1 else 0) + (if cw4SplitRem v.1 w.1 = u.1 then 1 else 0)) := by
  dsimp only [cw4W2Hit]
  rw [← sum_subtype_eq_list_sum (cw4SplitsList_nodup v.1) (cw4SplitsList_toFinset v.1)]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [vec3Eq5_iff, cw4W2, cw4Weight2_eq]

private lemma cw4H1Lo_le (a4 : Fin 3 → Fin 9 → ℕ) (hD4 : 0 < cw4Weight1Tot a4) (j : Fin 3) :
    (cw4H1Lo a4 j : ℝ) ≤ (logScale : ℝ) * (cw4H1 a4 j * Real.log 2) := by
  let c : Fin 9 → ℕ := fun b =>
    ((cw4SupList.filter fun v => (v j).1 == b.1).map (cw4W1 a4)).sum
  have hc_eq : ∀ b : Fin 9, c b = ∑ v : cw4Support with v.1 j = b, cw4Weight1 a4 v := fun b =>
    (sum_subtype_filter_eq_list_sum cw4SupList_nodup cw4SupList_toFinset
      (fun v => v j = b) (fun v => (v j).1 == b.1)
      (fun v => by simp [Fin.val_inj]) (cw4W1 a4)).symm
  have hsum : ∑ b : Fin 9, c b = cw4Weight1Tot a4 := by
    simp_rw [hc_eq]
    exact Finset.sum_fiberwise (Finset.univ : Finset cw4Support) (fun v => v.1 j) (cw4Weight1 a4)
  have hmarg : (fun b : Fin 9 => (c b : ℝ) / (cw4Weight1Tot a4 : ℝ)) = cw4Marg1 a4 j := by
    funext b; simp only [cw4Marg1_eq]; rw [hc_eq b]
  have h := entNatsLo_le c (cw4Weight1Tot a4) hD4 hsum
  rw [hmarg, ← cw4D4_eq a4] at h
  exact h

private lemma cw4H2Lo_le (a4 : Fin 3 → Fin 9 → ℕ)
    (amid : (Fin 3 → Fin 9) → Fin 3 → Fin 5 → ℕ)
    (hD4 : 0 < cw4Weight1Tot a4)
    (hDmid : ∀ v : cw4IntSupport, 0 < cw4Weight2Tot (fun x => amid x.1) v) (j : Fin 3) :
    (cw4H2Lo a4 amid j : ℝ) ≤
      (logScale : ℝ) * (cw4H2 a4 (fun x => amid x.1) j * Real.log 2) := by
  have hD4_rpos : (0 : ℝ) < (cw4Weight1Tot a4 : ℝ) := Nat.cast_pos.mpr hD4
  let e2 : (Fin 3 → Fin 9) → ℕ := fun v =>
    entNatsLo ((List.finRange 5).map fun b =>
      (((cw4SplitsList v).filter fun w => (w j).1 == b.1).map (cw4W2 amid v)).sum)
      (cw4Dmid amid v)
  have he2_le : ∀ v : cw4IntSupport,
      (e2 v.1 : ℝ) ≤ (logScale : ℝ) *
        (shannonEntropy (cw4Marg2 (fun x => amid x.1) v j) * Real.log 2) := fun v => by
    let c : Fin 5 → ℕ := fun b =>
      (((cw4SplitsList v.1).filter fun w => (w j).1 == b.1).map (cw4W2 amid v.1)).sum
    have hc_eq : ∀ b : Fin 5, c b =
        ∑ w : cw4Splits v.1 with w.1 j = b, cw4Weight2 (fun x => amid x.1) v w := fun b =>
      (sum_subtype_filter_eq_list_sum (cw4SplitsList_nodup v.1) (cw4SplitsList_toFinset v.1)
        (fun w => w j = b) (fun w => (w j).1 == b.1)
        (fun w => by simp [Fin.val_inj]) (cw4W2 amid v.1)).symm
    have hsum : ∑ b : Fin 5, c b = cw4Weight2Tot (fun x => amid x.1) v := by
      simp_rw [hc_eq]
      exact Finset.sum_fiberwise (Finset.univ : Finset (cw4Splits v.1))
        (fun w => w.1 j) (cw4Weight2 (fun x => amid x.1) v)
    have hmarg : (fun b : Fin 5 => (c b : ℝ) / (cw4Weight2Tot (fun x => amid x.1) v : ℝ)) =
        cw4Marg2 (fun x => amid x.1) v j := by
      funext b; simp only [cw4Marg2_eq]; rw [hc_eq b]
    have h := entNatsLo_le c (cw4Weight2Tot (fun x => amid x.1) v) (hDmid v) hsum
    rw [hmarg, ← cw4Dmid_eq amid v] at h
    exact h
  have hdiv := nat_div_le_div_real ((cw4IntList.map fun v => cw4W1 a4 v * e2 v).sum)
    (cw4D4 a4) (by rw [cw4D4_eq]; exact hD4)
  have hsum_eq : (cw4IntList.map fun v => cw4W1 a4 v * e2 v).sum =
      ∑ v : cw4IntSupport, cw4Weight1 a4 ⟨v.1, (Finset.mem_filter.mp v.2).1⟩ * e2 v.1 :=
    (sum_subtype_eq_list_sum cw4IntList_nodup cw4IntList_toFinset
      (fun v => cw4W1 a4 v * e2 v)).symm
  dsimp only [cw4H2Lo]
  refine hdiv.trans ?_
  rw [hsum_eq, cw4D4_eq, Nat.cast_sum, Finset.sum_div]
  simp only [cw4H2_eq, cw4Prob1_eq]
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [Nat.cast_mul, mul_div_right_comm]
  have hle := mul_le_mul_of_nonneg_left (he2_le v)
    (div_nonneg (Nat.cast_nonneg (cw4Weight1 a4 ⟨v.1, (Finset.mem_filter.mp v.2).1⟩)) hD4_rpos.le)
  linarith only [hle]

private lemma cw4Lvl2Lo_le (a4 : Fin 3 → Fin 9 → ℕ)
    (amid : (Fin 3 → Fin 9) → Fin 3 → Fin 5 → ℕ)
    (hD4 : 0 < cw4Weight1Tot a4)
    (hDmid : ∀ v : cw4IntSupport, 0 < cw4Weight2Tot (fun x => amid x.1) v) (u : cw2Support) :
    (cw4Lvl2Lo a4 amid u.1 : ℝ) ≤ (wScale : ℝ) * cw4Level2Weight a4 (fun x => amid x.1) u := by
  simp only [cw4Lvl2Lo, cw4Level2Weight_eq, cw4Prob1_eq]
  rw [← sum_subtype_eq_list_sum cw4IntList_nodup cw4IntList_toFinset, Nat.cast_sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have hden_pos : 0 < cw4D4 a4 * cw4Dmid amid v.1 := by
    rw [cw4D4_eq, cw4Dmid_eq]; exact Nat.mul_pos hD4 (hDmid v)
  have hdiv := nat_div_le_div_real (cw4W1 a4 v.1 * cw4W2Hit amid v.1 u.1 * wScale)
    (cw4D4 a4 * cw4Dmid amid v.1) hden_pos
  refine hdiv.trans (le_of_eq ?_)
  rw [cw4D4_eq, cw4Dmid_eq, cw4W2Hit_eq]
  simp only [cw4W1, cw4Weight1_eq]
  push_cast; ring

private lemma le_cw4Lvl2Hi (a4 : Fin 3 → Fin 9 → ℕ)
    (amid : (Fin 3 → Fin 9) → Fin 3 → Fin 5 → ℕ)
    (hD4 : 0 < cw4Weight1Tot a4)
    (hDmid : ∀ v : cw4IntSupport, 0 < cw4Weight2Tot (fun x => amid x.1) v) (u : cw2Support) :
    (wScale : ℝ) * cw4Level2Weight a4 (fun x => amid x.1) u ≤ (cw4Lvl2Hi a4 amid u.1 : ℝ) := by
  simp only [cw4Lvl2Hi, cw4Level2Weight_eq, cw4Prob1_eq]
  rw [← sum_subtype_eq_list_sum cw4IntList_nodup cw4IntList_toFinset, Nat.cast_sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have hden_pos : 0 < cw4D4 a4 * cw4Dmid amid v.1 := by
    rw [cw4D4_eq, cw4Dmid_eq]; exact Nat.mul_pos hD4 (hDmid v)
  have hdiv := div_real_le_ceilDiv (cw4W1 a4 v.1 * cw4W2Hit amid v.1 u.1 * wScale)
    (cw4D4 a4 * cw4Dmid amid v.1) hden_pos
  refine (le_of_eq ?_).trans hdiv
  rw [cw4D4_eq, cw4Dmid_eq, cw4W2Hit_eq]
  simp only [cw4W1, cw4Weight1_eq]
  push_cast; ring

private lemma entNatsLo_stage3_le (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (entNatsLo [a, 2 * b, a] (2 * (a + b)) : ℝ) ≤
      (logScale : ℝ) * (shannonEntropy (cw4Stage3Dist a b) * Real.log 2) := by
  let c : Fin 3 → ℕ := ![a, 2 * b, a]
  have hlist : (List.finRange 3).map c = [a, 2 * b, a] := rfl
  have hsum : ∑ i : Fin 3, c i = 2 * (a + b) := by
    rw [Fin.sum_univ_three]
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  have hdist : (fun i : Fin 3 => (c i : ℝ) / ((2 * (a + b) : ℕ) : ℝ)) = cw4Stage3Dist a b := by
    funext i
    match i with
    | 0 =>
      simp only [c, cw4Stage3Dist_eq, Matrix.cons_val_zero]; push_cast; ring
    | 1 =>
      simp only [c, cw4Stage3Dist_eq, Matrix.cons_val_one]
      have hab : (a : ℝ) + (b : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hab]
    | 2 =>
      simp only [c, cw4Stage3Dist_eq, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      push_cast; ring
  have h := entNatsLo_le c (2 * (a + b)) (by omega) hsum
  rwa [hlist, hdist] at h

private lemma cw4H3Lo_le (a4 : Fin 3 → Fin 9 → ℕ)
    (amid : (Fin 3 → Fin 9) → Fin 3 → Fin 5 → ℕ)
    (hD4 : 0 < cw4Weight1Tot a4)
    (hDmid : ∀ v : cw4IntSupport, 0 < cw4Weight2Tot (fun x => amid x.1) v)
    {pa pb ra rb : ℕ} (hpa : 0 < pa) (hpb : 0 < pb) (hra : 0 < ra) (hrb : 0 < rb) (j : Fin 3) :
    (cw4H3Lo a4 amid pa pb ra rb j : ℝ) ≤
      (logScale : ℝ) * (cw4H3 a4 (fun x => amid x.1) pa pb ra rb j * Real.log 2) := by
  have hwS_pos : (0 : ℝ) < (wScale : ℝ) := by norm_num [wScale]
  have hw0 := cw4Lvl2Lo_le a4 amid hD4 hDmid ⟨cw2IntVec 0, cw2IntVec_mem 0⟩
  have hw1 := cw4Lvl2Lo_le a4 amid hD4 hDmid ⟨cw2IntVec 1, cw2IntVec_mem 1⟩
  have hw2 := cw4Lvl2Lo_le a4 amid hD4 hDmid ⟨cw2IntVec 2, cw2IntVec_mem 2⟩
  have hw0_nn := mul_nonneg hwS_pos.le
    (cw4Level2Weight_nonneg a4 (fun x => amid x.1) ⟨cw2IntVec 0, cw2IntVec_mem 0⟩)
  have hw1_nn := mul_nonneg hwS_pos.le
    (cw4Level2Weight_nonneg a4 (fun x => amid x.1) ⟨cw2IntVec 1, cw2IntVec_mem 1⟩)
  have hw2_nn := mul_nonneg hwS_pos.le
    (cw4Level2Weight_nonneg a4 (fun x => amid x.1) ⟨cw2IntVec 2, cw2IntVec_mem 2⟩)
  have hl2 : (logLoNat 2 : ℝ) ≤ (logScale : ℝ) * Real.log 2 := by
    simpa only [Nat.cast_ofNat] using logLoNat_le (by decide : 0 < 2)
  have heP := entNatsLo_stage3_le pa pb hpa hpb
  have heR := entNatsLo_stage3_le ra rb hra hrb
  match j with
  | 0 =>
    simp only [cw4H3Lo, cw4H3_zero]
    refine (nat_div_le_div_real _ wScale (by decide)).trans ?_
    rw [div_le_iff₀ hwS_pos]; push_cast
    have h0 := mul_le_mul hw0 hl2 (Nat.cast_nonneg _) hw0_nn
    have h1 := mul_le_mul hw1 heR (Nat.cast_nonneg _) hw1_nn
    have h2 := mul_le_mul hw2 hl2 (Nat.cast_nonneg _) hw2_nn
    have hsum := add_le_add (add_le_add h0 h1) h2
    exact hsum.trans (le_of_eq (by ring))
  | 1 =>
    simp only [cw4H3Lo, cw4H3_one]
    refine (nat_div_le_div_real _ wScale (by decide)).trans ?_
    rw [div_le_iff₀ hwS_pos]; push_cast
    have h0 := mul_le_mul hw0 hl2 (Nat.cast_nonneg _) hw0_nn
    have h1 := mul_le_mul hw1 hl2 (Nat.cast_nonneg _) hw1_nn
    have h2 := mul_le_mul hw2 heR (Nat.cast_nonneg _) hw2_nn
    have hsum := add_le_add (add_le_add h0 h1) h2
    exact hsum.trans (le_of_eq (by ring))
  | 2 =>
    simp only [cw4H3Lo, cw4H3_two]
    refine (nat_div_le_div_real _ wScale (by decide)).trans ?_
    rw [div_le_iff₀ hwS_pos]; push_cast
    have h0 := mul_le_mul hw0 heP (Nat.cast_nonneg _) hw0_nn
    have h1 := mul_le_mul hw1 hl2 (Nat.cast_nonneg _) hw1_nn
    have h2 := mul_le_mul hw2 hl2 (Nat.cast_nonneg _) hw2_nn
    have hsum := add_le_add (add_le_add h0 h1) h2
    exact hsum.trans (le_of_eq (by ring))

private lemma cw4LnALo_le {q : ℕ} (hq : 2 ≤ q) (a4 : Fin 3 → Fin 9 → ℕ)
    (amid : (Fin 3 → Fin 9) → Fin 3 → Fin 5 → ℕ)
    (hD4 : 0 < cw4Weight1Tot a4)
    (hDmid : ∀ v : cw4IntSupport, 0 < cw4Weight2Tot (fun x => amid x.1) v)
    {pa pb ra rb : ℕ} (hpa : 0 < pa) (hpb : 0 < pb) (hra : 0 < ra) (hrb : 0 < rb) :
    (cw4LnALo q a4 amid pa pb ra rb : ℝ) ≤
      (logScale : ℝ) * cw4LnA q a4 (fun x => amid x.1) pa pb ra rb := by
  have hD4_rpos : (0 : ℝ) < (cw4Weight1Tot a4 : ℝ) := Nat.cast_pos.mpr hD4
  have hwS_pos : (0 : ℝ) < (wScale : ℝ) := by norm_num [wScale]
  have hlq := logLoNat_le (by omega : 0 < q)
  have h1 : ((((cw4SupList.filter fun v => (v 2).1 == 0).map fun v =>
      cw4W1 a4 v * logLoNat (cw4Coeff q (v 0).1)).sum / cw4D4 a4 : ℕ) : ℝ) ≤
      (logScale : ℝ) * ∑ v : cw4Support with v.1 2 = 0,
        cw4Prob1 a4 v * Real.log (cw4Coeff q (v.1 0).1 : ℝ) := by
    have hdiv := nat_div_le_div_real
      (((cw4SupList.filter fun v => (v 2).1 == 0).map fun v =>
        cw4W1 a4 v * logLoNat (cw4Coeff q (v 0).1)).sum)
      (cw4D4 a4) (by rw [cw4D4_eq]; exact hD4)
    refine hdiv.trans ?_
    rw [← sum_subtype_filter_eq_list_sum cw4SupList_nodup cw4SupList_toFinset
      (fun v => v 2 = 0) (fun v => (v 2).1 == 0) (fun v => by simp [Fin.val_eq_zero_iff]),
      cw4D4_eq, Nat.cast_sum, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    simp only [cw4Prob1_eq, cw4W1, cw4Weight1_eq]
    rw [Nat.cast_mul, mul_div_right_comm]
    have hlog := logLoNat_le (cw4Coeff_pos (q := q) (by omega) (Nat.lt_succ_iff.mp (v.1 0).2))
    have hmul := mul_le_mul_of_nonneg_left hlog
      (div_nonneg (Nat.cast_nonneg (cw4Weight1 a4 v)) hD4_rpos.le)
    exact hmul.trans (le_of_eq (by simp only [cw4Weight1_eq]; ring))
  have h2 : ((((cw2SupList.filter fun u => (u 2).1 == 0).map fun u =>
      cw4Lvl2Lo a4 amid u * logLoNat (cw2Coeff q (u 0).1)).sum / wScale : ℕ) : ℝ) ≤
      (logScale : ℝ) * ∑ u : cw2Support with u.1 2 = 0,
        cw4Level2Weight a4 (fun x => amid x.1) u * Real.log (cw2Coeff q (u.1 0).1 : ℝ) := by
    have hdiv := nat_div_le_div_real
      (((cw2SupList.filter fun u => (u 2).1 == 0).map fun u =>
        cw4Lvl2Lo a4 amid u * logLoNat (cw2Coeff q (u 0).1)).sum) wScale (by decide)
    refine hdiv.trans ?_
    rw [← sum_subtype_filter_eq_list_sum cw2SupList_nodup cw2SupList_toFinset
      (fun u => u 2 = 0) (fun u => (u 2).1 == 0) (fun u => by simp [Fin.val_eq_zero_iff]),
      Nat.cast_sum, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Nat.cast_mul, div_le_iff₀ hwS_pos]
    have hw := cw4Lvl2Lo_le a4 amid hD4 hDmid u
    have hw_nn := mul_nonneg hwS_pos.le (cw4Level2Weight_nonneg a4 (fun x => amid x.1) u)
    have hlog := logLoNat_le (cw2Coeff_pos (q := q) (by omega) (Nat.lt_succ_iff.mp (u.1 0).2))
    have hmul := mul_le_mul hw hlog (Nat.cast_nonneg _) hw_nn
    exact hmul.trans (le_of_eq (by ring))
  have h3a : ((cw4Lvl2Lo a4 amid (cw2IntVec 0) * pa * logLoNat q / (wScale * (pa + pb)) : ℕ) : ℝ) ≤
      (logScale : ℝ) * (cw4Level2Weight a4 (fun x => amid x.1) ⟨cw2IntVec 0, cw2IntVec_mem 0⟩ *
        ((pa : ℝ) / ((pa : ℝ) + (pb : ℝ))) * Real.log (q : ℝ)) := by
    have hdiv := nat_div_le_div_real (cw4Lvl2Lo a4 amid (cw2IntVec 0) * pa * logLoNat q)
      (wScale * (pa + pb)) (Nat.mul_pos (by decide) (by omega))
    refine hdiv.trans ?_
    have hden_pos : (0 : ℝ) < (wScale : ℝ) * ((pa : ℝ) + (pb : ℝ)) := by positivity
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, div_le_iff₀ hden_pos]
    have hw := cw4Lvl2Lo_le a4 amid hD4 hDmid ⟨cw2IntVec 0, cw2IntVec_mem 0⟩
    have hw_nn := mul_nonneg (mul_nonneg hwS_pos.le
      (cw4Level2Weight_nonneg a4 (fun x => amid x.1) ⟨cw2IntVec 0, cw2IntVec_mem 0⟩))
      (Nat.cast_nonneg pa)
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg pa)) hlq
      (Nat.cast_nonneg _) hw_nn
    have hEq : (logScale : ℝ) *
        (cw4Level2Weight a4 (fun x => amid x.1) ⟨cw2IntVec 0, cw2IntVec_mem 0⟩ *
          ((pa : ℝ) / ((pa : ℝ) + (pb : ℝ))) * Real.log (q : ℝ)) *
        ((wScale : ℝ) * ((pa : ℝ) + (pb : ℝ))) =
        (wScale : ℝ) * cw4Level2Weight a4 (fun x => amid x.1) ⟨cw2IntVec 0, cw2IntVec_mem 0⟩ *
          (pa : ℝ) * ((logScale : ℝ) * Real.log (q : ℝ)) := by
      have hab : (pa : ℝ) + (pb : ℝ) ≠ 0 := by positivity
      field_simp [hab]
    linarith only [hmul, hEq]
  have h3b : (((cw4Lvl2Lo a4 amid (cw2IntVec 1) + cw4Lvl2Lo a4 amid (cw2IntVec 2)) *
        rb * logLoNat q / (wScale * (ra + rb)) : ℕ) : ℝ) ≤
      (logScale : ℝ) * ((cw4Level2Weight a4 (fun x => amid x.1) ⟨cw2IntVec 1, cw2IntVec_mem 1⟩ +
        cw4Level2Weight a4 (fun x => amid x.1) ⟨cw2IntVec 2, cw2IntVec_mem 2⟩) *
        ((rb : ℝ) / ((ra : ℝ) + (rb : ℝ))) * Real.log (q : ℝ)) := by
    have hdiv := nat_div_le_div_real
      ((cw4Lvl2Lo a4 amid (cw2IntVec 1) + cw4Lvl2Lo a4 amid (cw2IntVec 2)) * rb * logLoNat q)
      (wScale * (ra + rb)) (Nat.mul_pos (by decide) (by omega))
    refine hdiv.trans ?_
    have hden_pos : (0 : ℝ) < (wScale : ℝ) * ((ra : ℝ) + (rb : ℝ)) := by positivity
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_add, div_le_iff₀ hden_pos]
    have hw1 := cw4Lvl2Lo_le a4 amid hD4 hDmid ⟨cw2IntVec 1, cw2IntVec_mem 1⟩
    have hw2 := cw4Lvl2Lo_le a4 amid hD4 hDmid ⟨cw2IntVec 2, cw2IntVec_mem 2⟩
    have hw12 : (cw4Lvl2Lo a4 amid (cw2IntVec 1) : ℝ) + (cw4Lvl2Lo a4 amid (cw2IntVec 2) : ℝ) ≤
        (wScale : ℝ) * (cw4Level2Weight a4 (fun x => amid x.1) ⟨cw2IntVec 1, cw2IntVec_mem 1⟩ +
          cw4Level2Weight a4 (fun x => amid x.1) ⟨cw2IntVec 2, cw2IntVec_mem 2⟩) := by
      linarith only [hw1, hw2]
    have hw12_nn : (0 : ℝ) ≤ (wScale : ℝ) *
        (cw4Level2Weight a4 (fun x => amid x.1) ⟨cw2IntVec 1, cw2IntVec_mem 1⟩ +
          cw4Level2Weight a4 (fun x => amid x.1) ⟨cw2IntVec 2, cw2IntVec_mem 2⟩) * (rb : ℝ) :=
      mul_nonneg (mul_nonneg hwS_pos.le
        (add_nonneg (cw4Level2Weight_nonneg a4 (fun x => amid x.1) ⟨cw2IntVec 1, cw2IntVec_mem 1⟩)
          (cw4Level2Weight_nonneg a4 (fun x => amid x.1) ⟨cw2IntVec 2, cw2IntVec_mem 2⟩)))
        (Nat.cast_nonneg rb)
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_right hw12 (Nat.cast_nonneg rb)) hlq
      (Nat.cast_nonneg _) hw12_nn
    have hEq : (logScale : ℝ) *
        ((cw4Level2Weight a4 (fun x => amid x.1) ⟨cw2IntVec 1, cw2IntVec_mem 1⟩ +
          cw4Level2Weight a4 (fun x => amid x.1) ⟨cw2IntVec 2, cw2IntVec_mem 2⟩) *
          ((rb : ℝ) / ((ra : ℝ) + (rb : ℝ))) * Real.log (q : ℝ)) *
        ((wScale : ℝ) * ((ra : ℝ) + (rb : ℝ))) =
        (wScale : ℝ) * (cw4Level2Weight a4 (fun x => amid x.1) ⟨cw2IntVec 1, cw2IntVec_mem 1⟩ +
          cw4Level2Weight a4 (fun x => amid x.1) ⟨cw2IntVec 2, cw2IntVec_mem 2⟩) *
          (rb : ℝ) * ((logScale : ℝ) * Real.log (q : ℝ)) := by
      have hab : (ra : ℝ) + (rb : ℝ) ≠ 0 := by positivity
      field_simp [hab]
    linarith only [hmul, hEq]
  simp only [cw4LnALo, cw4LnA_eq]
  push_cast; linarith only [h1, h2, h3a, h3b]

private lemma cw4LnBLo_le {q : ℕ} (hq : 2 ≤ q) (a4 : Fin 3 → Fin 9 → ℕ)
    (amid : (Fin 3 → Fin 9) → Fin 3 → Fin 5 → ℕ)
    (hD4 : 0 < cw4Weight1Tot a4)
    (hDmid : ∀ v : cw4IntSupport, 0 < cw4Weight2Tot (fun x => amid x.1) v)
    {pa pb ra rb : ℕ} (hpa : 0 < pa) (hpb : 0 < pb) (hra : 0 < ra) (hrb : 0 < rb) :
    (cw4LnBLo q a4 amid pa pb ra rb : ℝ) ≤
      (logScale : ℝ) * cw4LnB q a4 (fun x => amid x.1) pa pb ra rb := by
  have hD4_rpos : (0 : ℝ) < (cw4Weight1Tot a4 : ℝ) := Nat.cast_pos.mpr hD4
  have hwS_pos : (0 : ℝ) < (wScale : ℝ) := by norm_num [wScale]
  have hlq := logLoNat_le (by omega : 0 < q)
  have h1 : ((((cw4SupList.filter fun v => (v 1).1 == 0 && (v 2).1 != 0).map fun v =>
      cw4W1 a4 v * logLoNat (cw4Coeff q (v 0).1)).sum / cw4D4 a4 : ℕ) : ℝ) ≤
      (logScale : ℝ) * ∑ v : cw4Support with v.1 1 = 0 ∧ v.1 2 ≠ 0,
        cw4Prob1 a4 v * Real.log (cw4Coeff q (v.1 0).1 : ℝ) := by
    have hdiv := nat_div_le_div_real
      (((cw4SupList.filter fun v => (v 1).1 == 0 && (v 2).1 != 0).map fun v =>
        cw4W1 a4 v * logLoNat (cw4Coeff q (v 0).1)).sum)
      (cw4D4 a4) (by rw [cw4D4_eq]; exact hD4)
    refine hdiv.trans ?_
    rw [← sum_subtype_filter_eq_list_sum cw4SupList_nodup cw4SupList_toFinset
      (fun v => v 1 = 0 ∧ v 2 ≠ 0) (fun v => (v 1).1 == 0 && (v 2).1 != 0)
      (fun v => by simp [Fin.val_eq_zero_iff]),
      cw4D4_eq, Nat.cast_sum, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    simp only [cw4Prob1_eq, cw4W1, cw4Weight1_eq]
    rw [Nat.cast_mul, mul_div_right_comm]
    have hlog := logLoNat_le (cw4Coeff_pos (q := q) (by omega) (Nat.lt_succ_iff.mp (v.1 0).2))
    have hmul := mul_le_mul_of_nonneg_left hlog
      (div_nonneg (Nat.cast_nonneg (cw4Weight1 a4 v)) hD4_rpos.le)
    exact hmul.trans (le_of_eq (by simp only [cw4Weight1_eq]; ring))
  have h2 : ((((cw2SupList.filter fun u => (u 1).1 == 0 && (u 2).1 != 0).map fun u =>
      cw4Lvl2Lo a4 amid u * logLoNat (cw2Coeff q (u 0).1)).sum / wScale : ℕ) : ℝ) ≤
      (logScale : ℝ) * ∑ u : cw2Support with u.1 1 = 0 ∧ u.1 2 ≠ 0,
        cw4Level2Weight a4 (fun x => amid x.1) u * Real.log (cw2Coeff q (u.1 0).1 : ℝ) := by
    have hdiv := nat_div_le_div_real
      (((cw2SupList.filter fun u => (u 1).1 == 0 && (u 2).1 != 0).map fun u =>
        cw4Lvl2Lo a4 amid u * logLoNat (cw2Coeff q (u 0).1)).sum) wScale (by decide)
    refine hdiv.trans ?_
    rw [← sum_subtype_filter_eq_list_sum cw2SupList_nodup cw2SupList_toFinset
      (fun u => u 1 = 0 ∧ u 2 ≠ 0) (fun u => (u 1).1 == 0 && (u 2).1 != 0)
      (fun u => by simp [Fin.val_eq_zero_iff]),
      Nat.cast_sum, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Nat.cast_mul, div_le_iff₀ hwS_pos]
    have hw := cw4Lvl2Lo_le a4 amid hD4 hDmid u
    have hw_nn := mul_nonneg hwS_pos.le (cw4Level2Weight_nonneg a4 (fun x => amid x.1) u)
    have hlog := logLoNat_le (cw2Coeff_pos (q := q) (by omega) (Nat.lt_succ_iff.mp (u.1 0).2))
    have hmul := mul_le_mul hw hlog (Nat.cast_nonneg _) hw_nn
    exact hmul.trans (le_of_eq (by ring))
  have h3_item : ∀ (k : Fin 3) (num den : ℕ) (hden : 0 < den),
      ((cw4Lvl2Lo a4 amid (cw2IntVec k) * num * logLoNat q / (wScale * den) : ℕ) : ℝ) ≤
        (logScale : ℝ) * (cw4Level2Weight a4 (fun x => amid x.1) ⟨cw2IntVec k, cw2IntVec_mem k⟩ *
          ((num : ℝ) / (den : ℝ)) * Real.log (q : ℝ)) := fun k num den hden => by
    have hdiv := nat_div_le_div_real (cw4Lvl2Lo a4 amid (cw2IntVec k) * num * logLoNat q)
      (wScale * den) (Nat.mul_pos (by decide) hden)
    refine hdiv.trans ?_
    have hden_r : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
    have hden_pos : (0 : ℝ) < (wScale : ℝ) * (den : ℝ) := mul_pos hwS_pos hden_r
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, div_le_iff₀ hden_pos]
    have hw := cw4Lvl2Lo_le a4 amid hD4 hDmid ⟨cw2IntVec k, cw2IntVec_mem k⟩
    have hw_nn := mul_nonneg (mul_nonneg hwS_pos.le
      (cw4Level2Weight_nonneg a4 (fun x => amid x.1) ⟨cw2IntVec k, cw2IntVec_mem k⟩))
      (Nat.cast_nonneg num)
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg num)) hlq
      (Nat.cast_nonneg _) hw_nn
    have hEq : (logScale : ℝ) *
        (cw4Level2Weight a4 (fun x => amid x.1) ⟨cw2IntVec k, cw2IntVec_mem k⟩ *
          ((num : ℝ) / (den : ℝ)) * Real.log (q : ℝ)) * ((wScale : ℝ) * (den : ℝ)) =
        (wScale : ℝ) * cw4Level2Weight a4 (fun x => amid x.1) ⟨cw2IntVec k, cw2IntVec_mem k⟩ *
          (num : ℝ) * ((logScale : ℝ) * Real.log (q : ℝ)) := by
      field_simp [hden_r.ne']
    linarith only [hmul, hEq]
  have h30 := h3_item 0 pb (pa + pb) (by omega)
  have h31 := h3_item 1 rb (ra + rb) (by omega)
  have h32 := h3_item 2 ra (ra + rb) (by omega)
  simp only [cw4LnBLo, cw4LnB_eq]
  push_cast at h30 h31 h32 ⊢; linarith only [h1, h2, h30, h31, h32]

private lemma le_cw4LnBHi {q : ℕ} (hq : 2 ≤ q) (a4 : Fin 3 → Fin 9 → ℕ)
    (amid : (Fin 3 → Fin 9) → Fin 3 → Fin 5 → ℕ)
    (hD4 : 0 < cw4Weight1Tot a4)
    (hDmid : ∀ v : cw4IntSupport, 0 < cw4Weight2Tot (fun x => amid x.1) v)
    {pa pb ra rb : ℕ} (hpa : 0 < pa) (hpb : 0 < pb) (hra : 0 < ra) (hrb : 0 < rb) :
    (logScale : ℝ) * cw4LnB q a4 (fun x => amid x.1) pa pb ra rb ≤
      (cw4LnBHi q a4 amid pa pb ra rb : ℝ) := by
  have hD4_rpos : (0 : ℝ) < (cw4Weight1Tot a4 : ℝ) := Nat.cast_pos.mpr hD4
  have hwS_pos : (0 : ℝ) < (wScale : ℝ) := by norm_num [wScale]
  have hlq := le_logHiNat (by omega : 0 < q)
  have h1 : (logScale : ℝ) * ∑ v : cw4Support with v.1 1 = 0 ∧ v.1 2 ≠ 0,
        cw4Prob1 a4 v * Real.log (cw4Coeff q (v.1 0).1 : ℝ) ≤
      (ceilDiv (((cw4SupList.filter fun v => (v 1).1 == 0 && (v 2).1 != 0).map fun v =>
        cw4W1 a4 v * logHiNat (cw4Coeff q (v 0).1)).sum) (cw4D4 a4) : ℝ) := by
    refine le_trans ?_ (div_real_le_ceilDiv _ (cw4D4 a4) (by rw [cw4D4_eq]; exact hD4))
    rw [← sum_subtype_filter_eq_list_sum cw4SupList_nodup cw4SupList_toFinset
      (fun v => v 1 = 0 ∧ v 2 ≠ 0) (fun v => (v 1).1 == 0 && (v 2).1 != 0)
      (fun v => by simp [Fin.val_eq_zero_iff]),
      cw4D4_eq, Nat.cast_sum, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    simp only [cw4Prob1_eq, cw4W1, cw4Weight1_eq]
    rw [Nat.cast_mul, mul_div_right_comm]
    have hlog := le_logHiNat (cw4Coeff_pos (q := q) (by omega) (Nat.lt_succ_iff.mp (v.1 0).2))
    have hmul := mul_le_mul_of_nonneg_left hlog
      (div_nonneg (Nat.cast_nonneg (cw4Weight1 a4 v)) hD4_rpos.le)
    refine (le_of_eq ?_).trans (hmul.trans (le_of_eq ?_))
    · simp only [cw4Weight1_eq]; push_cast; ring
    · simp only [cw4Weight1_eq]; push_cast; ring
  have h2 : (logScale : ℝ) * ∑ u : cw2Support with u.1 1 = 0 ∧ u.1 2 ≠ 0,
        cw4Level2Weight a4 (fun x => amid x.1) u * Real.log (cw2Coeff q (u.1 0).1 : ℝ) ≤
      (ceilDiv (((cw2SupList.filter fun u => (u 1).1 == 0 && (u 2).1 != 0).map fun u =>
        cw4Lvl2Hi a4 amid u * logHiNat (cw2Coeff q (u 0).1)).sum) wScale : ℝ) := by
    refine le_trans ?_ (div_real_le_ceilDiv _ wScale (by decide))
    rw [← sum_subtype_filter_eq_list_sum cw2SupList_nodup cw2SupList_toFinset
      (fun u => u 1 = 0 ∧ u 2 ≠ 0) (fun u => (u 1).1 == 0 && (u 2).1 != 0)
      (fun u => by simp [Fin.val_eq_zero_iff]),
      Nat.cast_sum, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Nat.cast_mul, le_div_iff₀ hwS_pos]
    have hw := le_cw4Lvl2Hi a4 amid hD4 hDmid u
    have hcpos : 0 < cw2Coeff q (u.1 0).1 :=
      cw2Coeff_pos (q := q) (by omega) (Nat.lt_succ_iff.mp (u.1 0).2)
    have hlog := le_logHiNat hcpos
    have hlog_nn : (0 : ℝ) ≤ (logScale : ℝ) * Real.log (cw2Coeff q (u.1 0).1 : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hcpos))
    have hmul := mul_le_mul hw hlog hlog_nn (Nat.cast_nonneg _)
    exact (le_of_eq (by ring)).trans hmul
  have h3_item : ∀ (k : Fin 3) (num den : ℕ) (hden : 0 < den),
      (logScale : ℝ) * (cw4Level2Weight a4 (fun x => amid x.1) ⟨cw2IntVec k, cw2IntVec_mem k⟩ *
          ((num : ℝ) / (den : ℝ)) * Real.log (q : ℝ)) ≤
        (ceilDiv (cw4Lvl2Hi a4 amid (cw2IntVec k) * num * logHiNat q) (wScale * den) : ℝ) :=
    fun k num den hden => by
      refine le_trans ?_ (div_real_le_ceilDiv _ (wScale * den) (Nat.mul_pos (by decide) hden))
      have hden_r : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
      have hden_pos : (0 : ℝ) < (wScale : ℝ) * (den : ℝ) := mul_pos hwS_pos hden_r
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, le_div_iff₀ hden_pos]
      have hw := le_cw4Lvl2Hi a4 amid hD4 hDmid ⟨cw2IntVec k, cw2IntVec_mem k⟩
      have hlq_nn : (0 : ℝ) ≤ (logScale : ℝ) * Real.log (q : ℝ) :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q)))
      have hmul := mul_le_mul (mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg num)) hlq
        hlq_nn (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      have hEq : (logScale : ℝ) *
          (cw4Level2Weight a4 (fun x => amid x.1) ⟨cw2IntVec k, cw2IntVec_mem k⟩ *
            ((num : ℝ) / (den : ℝ)) * Real.log (q : ℝ)) * ((wScale : ℝ) * (den : ℝ)) =
          (wScale : ℝ) * cw4Level2Weight a4 (fun x => amid x.1) ⟨cw2IntVec k, cw2IntVec_mem k⟩ *
            (num : ℝ) * ((logScale : ℝ) * Real.log (q : ℝ)) := by
        field_simp [hden_r.ne']
      linarith only [hmul, hEq]
  have h30 := h3_item 0 pb (pa + pb) (by omega)
  have h31 := h3_item 1 rb (ra + rb) (by omega)
  have h32 := h3_item 2 ra (ra + rb) (by omega)
  simp only [cw4LnBHi, cw4LnB_eq]
  push_cast at h30 h31 h32 ⊢; linarith only [h1, h2, h30, h31, h32]

/-- Master soundness theorem for the pure-`ℕ` certificate checker `cw4CertCheck`: any
passing symmetric positive certificate yields `rectMatMulExp F (r / s) ≤ numT / denT` over
every field `F`. -/
private theorem rectMatMulExp_le_of_cw4CertCheck (F : Type*) [Field F]
    {q r s numT denT : ℕ} (hq : 2 ≤ q) (hs : 1 ≤ s) (hdenT : 0 < denT)
    (a4 : Fin 3 → Fin 9 → ℕ) (ha4_pos : ∀ j b, 0 < a4 j b) (ha4_sym : a4 1 = a4 0)
    (amid : (Fin 3 → Fin 9) → Fin 3 → Fin 5 → ℕ) (hamid_pos : ∀ v j b, 0 < amid v j b)
    (hamid_sym : ∀ v : cw4IntSupport,
      amid (swap01 v.1) 0 = amid v.1 1 ∧
      amid (swap01 v.1) 1 = amid v.1 0 ∧
      amid (swap01 v.1) 2 = amid v.1 2)
    (pa pb ra rb : ℕ) (hpa : 0 < pa) (hpb : 0 < pb) (hra : 0 < ra) (hrb : 0 < rb)
    (hcheck : cw4CertCheck q r s numT denT a4 amid pa pb ra rb = true) :
    rectMatMulExp F ((r : ℝ) / (s : ℝ)) ≤ (numT : ℝ) / (denT : ℝ) := by
  unfold cw4CertCheck at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨⟨hlnB_nat_pos, hrat_nat⟩, hsub_nat⟩, hmul_nat⟩ := hcheck
  let amid' : cw4IntSupport → Fin 3 → Fin 5 → ℕ := fun v => amid v.1
  have hD4_pos : 0 < cw4Weight1Tot a4 := by
    obtain ⟨v₀, hv₀⟩ := cw4Support_nonempty
    exact lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (ha4_pos 0 _) (ha4_pos 1 _)) (ha4_pos 2 _))
      (Finset.single_le_sum (f := cw4Weight1 a4) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (⟨v₀, hv₀⟩ : cw4Support)))
  have hDmid_pos : ∀ v : cw4IntSupport, 0 < cw4Weight2Tot amid' v := fun v => by
    obtain ⟨w₀, hw₀⟩ := cw4Splits_nonempty (Finset.mem_filter.mp v.2).1
    exact lt_of_lt_of_le
      (Nat.mul_pos (Nat.mul_pos (hamid_pos v.1 0 _) (hamid_pos v.1 1 _)) (hamid_pos v.1 2 _))
      (Finset.single_le_sum (f := cw4Weight2 amid' v) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (⟨w₀, hw₀⟩ : cw4Splits v.1)))
  have hS_pos : (0 : ℝ) < (logScale : ℝ) := by norm_num [logScale]
  have hlnALo := cw4LnALo_le hq a4 amid hD4_pos hDmid_pos hpa hpb hra hrb
  have hlnBLo := cw4LnBLo_le hq a4 amid hD4_pos hDmid_pos hpa hpb hra hrb
  have hlnBHi := le_cw4LnBHi hq a4 amid hD4_pos hDmid_pos hpa hpb hra hrb
  have hlnB_pos : 0 < cw4LnB q a4 amid' pa pb ra rb := by
    have hpos : (0 : ℝ) < (cw4LnBLo q a4 amid pa pb ra rb : ℝ) := Nat.cast_pos.mpr hlnB_nat_pos
    exact pos_of_mul_pos_right (lt_of_lt_of_le hpos hlnBLo) hS_pos.le
  have hratio : (r : ℝ) * cw4LnB q a4 amid' pa pb ra rb ≤
      (s : ℝ) * cw4LnA q a4 amid' pa pb ra rb := by
    have hr_cast : (r : ℝ) * (cw4LnBHi q a4 amid pa pb ra rb : ℝ) ≤
        (s : ℝ) * (cw4LnALo q a4 amid pa pb ra rb : ℝ) := by exact_mod_cast hrat_nat
    have h1 : (logScale : ℝ) * ((r : ℝ) * cw4LnB q a4 amid' pa pb ra rb) ≤
        (logScale : ℝ) * ((s : ℝ) * cw4LnA q a4 amid' pa pb ra rb) := by
      have ha : (r : ℝ) * ((logScale : ℝ) * cw4LnB q a4 amid' pa pb ra rb) ≤
          (r : ℝ) * (cw4LnBHi q a4 amid pa pb ra rb : ℝ) :=
        mul_le_mul_of_nonneg_left hlnBHi (Nat.cast_nonneg r)
      have hb : (s : ℝ) * (cw4LnALo q a4 amid pa pb ra rb : ℝ) ≤
          (s : ℝ) * ((logScale : ℝ) * cw4LnA q a4 amid' pa pb ra rb) :=
        mul_le_mul_of_nonneg_left hlnALo (Nat.cast_nonneg s)
      linarith only [ha, hr_cast, hb]
    exact le_of_mul_le_mul_left h1 hS_pos
  have hmain := rectMatMulExp_le_of_cw4_intGibbs F hq hs a4 ha4_pos ha4_sym amid'
    (fun v j b => hamid_pos v.1 j b) hamid_sym pa pb ra rb hpa hpb hra hrb hlnB_pos hratio
  refine hmain.trans ?_
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hH1 : ((min (cw4H1Lo a4 0) (cw4H1Lo a4 2) : ℕ) : ℝ) ≤
      (logScale : ℝ) * (min (cw4H1 a4 0) (cw4H1 a4 2) * Real.log 2) := by
    rw [Nat.cast_min, min_mul_of_nonneg _ _ hlog2_pos.le, mul_min_of_nonneg _ _ hS_pos.le]
    exact min_le_min (cw4H1Lo_le a4 hD4_pos 0) (cw4H1Lo_le a4 hD4_pos 2)
  have hH2 : ((min (cw4H2Lo a4 amid 0) (cw4H2Lo a4 amid 2) : ℕ) : ℝ) ≤
      (logScale : ℝ) * (min (cw4H2 a4 amid' 0) (cw4H2 a4 amid' 2) * Real.log 2) := by
    rw [Nat.cast_min, min_mul_of_nonneg _ _ hlog2_pos.le, mul_min_of_nonneg _ _ hS_pos.le]
    exact min_le_min (cw4H2Lo_le a4 amid hD4_pos hDmid_pos 0)
      (cw4H2Lo_le a4 amid hD4_pos hDmid_pos 2)
  have hH3 : ((min (cw4H3Lo a4 amid pa pb ra rb 0) (cw4H3Lo a4 amid pa pb ra rb 2) : ℕ) : ℝ) ≤
      (logScale : ℝ) *
        (min (cw4H3 a4 amid' pa pb ra rb 0) (cw4H3 a4 amid' pa pb ra rb 2) * Real.log 2) := by
    rw [Nat.cast_min, min_mul_of_nonneg _ _ hlog2_pos.le, mul_min_of_nonneg _ _ hS_pos.le]
    exact min_le_min (cw4H3Lo_le a4 amid hD4_pos hDmid_pos hpa hpb hra hrb 0)
      (cw4H3Lo_le a4 amid hD4_pos hDmid_pos hpa hpb hra hrb 2)
  have hlogq2 : (logScale : ℝ) * Real.log (q + 2 : ℝ) ≤ (logHiNat (q + 2) : ℝ) := by
    have h := le_logHiNat (by omega : 0 < q + 2)
    simpa [Nat.cast_add, Nat.cast_ofNat] using h
  have hdenT_pos : (0 : ℝ) < (denT : ℝ) := Nat.cast_pos.mpr hdenT
  have hmul_r : ((4 * logHiNat (q + 2) : ℕ) : ℝ) -
        ((min (cw4H1Lo a4 0) (cw4H1Lo a4 2) + min (cw4H2Lo a4 amid 0) (cw4H2Lo a4 amid 2) +
          min (cw4H3Lo a4 amid pa pb ra rb 0) (cw4H3Lo a4 amid pa pb ra rb 2) : ℕ) : ℝ) ≤
      ((numT : ℝ) / (denT : ℝ)) * (cw4LnBLo q a4 amid pa pb ra rb : ℝ) := by
    rw [← Nat.cast_sub hsub_nat, div_mul_eq_mul_div, le_div_iff₀ hdenT_pos]
    have h1 : (((4 * logHiNat (q + 2) - (min (cw4H1Lo a4 0) (cw4H1Lo a4 2) +
          min (cw4H2Lo a4 amid 0) (cw4H2Lo a4 amid 2) +
          min (cw4H3Lo a4 amid pa pb ra rb 0) (cw4H3Lo a4 amid pa pb ra rb 2)) : ℕ) : ℝ) *
          (denT : ℝ)) ≤ (numT : ℝ) * (cw4LnBLo q a4 amid pa pb ra rb : ℝ) := by
      exact_mod_cast hmul_nat
    exact h1
  rw [div_le_iff₀ hlnB_pos]
  have hS_step : (logScale : ℝ) * (4 * Real.log (q + 2 : ℝ) -
        (min (cw4H1 a4 0) (cw4H1 a4 2) + min (cw4H2 a4 amid' 0) (cw4H2 a4 amid' 2) +
          min (cw4H3 a4 amid' pa pb ra rb 0) (cw4H3 a4 amid' pa pb ra rb 2)) * Real.log 2) ≤
      (logScale : ℝ) * (((numT : ℝ) / (denT : ℝ)) * cw4LnB q a4 amid' pa pb ra rb) := by
    have hnum_nn : (0 : ℝ) ≤ (numT : ℝ) / (denT : ℝ) := div_nonneg (Nat.cast_nonneg _) hdenT_pos.le
    have hB_mul : ((numT : ℝ) / (denT : ℝ)) * (cw4LnBLo q a4 amid pa pb ra rb : ℝ) ≤
        ((numT : ℝ) / (denT : ℝ)) * ((logScale : ℝ) * cw4LnB q a4 amid' pa pb ra rb) :=
      mul_le_mul_of_nonneg_left hlnBLo hnum_nn
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_add] at hmul_r
    linarith only [hH1, hH2, hH3, hlogq2, hmul_r, hB_mul]
  exact le_of_mul_le_mul_left hS_step hS_pos

/-! ### Section 4: Orbit Helper & Certified Bounds for `ω(1/2)`, `ω`, and `ω(2)` -/

private def fin5Vec (x0 x1 x2 x3 x4 : ℕ) : Fin 5 → ℕ := ![x0, x1, x2, x3, x4]

private def amidFromOrbits
    (orb : ℕ → ℕ → (Fin 5 → ℕ) × (Fin 5 → ℕ) × (Fin 5 → ℕ))
    (v : Fin 3 → Fin 9) : Fin 3 → Fin 5 → ℕ :=
  if (v 0).1 ≤ (v 1).1 then
    let p := orb (v 0).1 (v 1).1
    ![p.1, p.2.1, p.2.2]
  else
    let p := orb (v 1).1 (v 0).1
    ![p.2.1, p.1, p.2.2]

private lemma amidFromOrbits_sym
    (orb : ℕ → ℕ → (Fin 5 → ℕ) × (Fin 5 → ℕ) × (Fin 5 → ℕ))
    (hdiag : ∀ i : ℕ, (orb i i).1 = (orb i i).2.1) (v : cw4IntSupport) :
    amidFromOrbits orb (swap01 v.1) 0 = amidFromOrbits orb v.1 1 ∧
    amidFromOrbits orb (swap01 v.1) 1 = amidFromOrbits orb v.1 0 ∧
    amidFromOrbits orb (swap01 v.1) 2 = amidFromOrbits orb v.1 2 := by
  have hsw0 : (swap01 v.1 0).1 = (v.1 1).1 := rfl
  have hsw1 : (swap01 v.1 1).1 = (v.1 0).1 := rfl
  unfold amidFromOrbits
  rcases lt_trichotomy (v.1 0).1 (v.1 1).1 with hlt | heq | hgt
  · have h1 : (v.1 0).1 ≤ (v.1 1).1 := hlt.le
    have h2 : ¬ ((v.1 1).1 ≤ (v.1 0).1) := not_le.mpr hlt
    simp only [hsw0, hsw1]
    simp only [h1, h2, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, and_self]
  · simp only [hsw0, hsw1, heq, le_refl, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hdiag, and_self]
  · have h1 : ¬ ((v.1 0).1 ≤ (v.1 1).1) := not_le.mpr hgt
    have h2 : (v.1 1).1 ≤ (v.1 0).1 := hgt.le
    simp only [hsw0, hsw1]
    simp only [h1, h2, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, and_self]

private def certHalfA4 : Fin 3 → Fin 9 → ℕ :=
  let a0 : Fin 9 → ℕ := ![151, 300, 489, 500, 284, 42, 3, 1, 1]
  let a2 : Fin 9 → ℕ := ![18, 76, 223, 432, 500, 277, 90, 18, 2]
  ![a0, a0, a2]

private def certHalfOrb : ℕ → ℕ → (Fin 5 → ℕ) × (Fin 5 → ℕ) × (Fin 5 → ℕ)
  | 1, 1 => (fin5Vec 200 200 1 1 1, fin5Vec 200 200 1 1 1, fin5Vec 1 1 89 200 89)
  | 1, 2 => (fin5Vec 200 200 1 1 1, fin5Vec 120 200 120 1 1, fin5Vec 1 16 200 200 16)
  | 1, 3 => (fin5Vec 200 200 1 1 1, fin5Vec 15 200 200 15 1, fin5Vec 6 51 200 51 6)
  | 1, 4 => (fin5Vec 200 200 1 1 1, fin5Vec 1 13 200 13 1, fin5Vec 123 200 200 123 1)
  | 1, 5 => (fin5Vec 200 200 1 1 1, fin5Vec 1 4 200 200 4, fin5Vec 109 200 109 1 1)
  | 1, 6 => (fin5Vec 200 200 1 1 1, fin5Vec 1 1 52 200 52, fin5Vec 200 200 1 1 1)
  | 2, 2 => (fin5Vec 107 200 107 1 1, fin5Vec 107 200 107 1 1, fin5Vec 1 40 200 40 1)
  | 2, 3 => (fin5Vec 114 200 114 1 1, fin5Vec 11 200 200 11 1, fin5Vec 18 200 200 18 1)
  | 2, 4 => (fin5Vec 110 200 110 1 1, fin5Vec 1 18 200 18 1, fin5Vec 92 200 92 1 1)
  | 2, 5 => (fin5Vec 94 200 94 1 1, fin5Vec 1 6 200 200 6, fin5Vec 200 200 1 1 1)
  | 3, 3 => (fin5Vec 13 200 200 13 1, fin5Vec 13 200 200 13 1, fin5Vec 92 200 92 1 1)
  | 3, 4 => (fin5Vec 31 200 200 31 1, fin5Vec 1 25 200 25 1, fin5Vec 200 200 1 1 1)
  | _, _ => (fin5Vec 1 1 1 1 1, fin5Vec 1 1 1 1 1, fin5Vec 1 1 1 1 1)

private def certOneA4 : Fin 3 → Fin 9 → ℕ :=
  let a0 : Fin 9 → ℕ := ![73, 191, 385, 500, 373, 101, 14, 1, 1]
  let a2 : Fin 9 → ℕ := ![73, 191, 386, 500, 373, 101, 14, 1, 1]
  ![a0, a0, a2]

private def certOneOrb : ℕ → ℕ → (Fin 5 → ℕ) × (Fin 5 → ℕ) × (Fin 5 → ℕ)
  | 1, 1 => (fin5Vec 200 200 1 1 1, fin5Vec 200 200 1 1 1, fin5Vec 1 1 62 200 62)
  | 1, 2 => (fin5Vec 200 200 1 1 1, fin5Vec 110 200 110 1 1, fin5Vec 1 8 200 200 8)
  | 1, 3 => (fin5Vec 200 200 1 1 1, fin5Vec 39 200 200 39 1, fin5Vec 1 32 200 32 1)
  | 1, 4 => (fin5Vec 200 200 1 1 1, fin5Vec 1 32 200 32 1, fin5Vec 39 200 200 39 1)
  | 1, 5 => (fin5Vec 200 200 1 1 1, fin5Vec 1 8 200 200 8, fin5Vec 110 200 110 1 1)
  | 1, 6 => (fin5Vec 200 200 1 1 1, fin5Vec 1 1 62 200 62, fin5Vec 200 200 1 1 1)
  | 2, 2 => (fin5Vec 101 200 101 1 1, fin5Vec 101 200 101 1 1, fin5Vec 1 28 200 28 1)
  | 2, 3 => (fin5Vec 101 200 101 1 1, fin5Vec 15 200 200 15 1, fin5Vec 15 200 200 15 1)
  | 2, 4 => (fin5Vec 101 200 101 1 1, fin5Vec 1 28 200 28 1, fin5Vec 101 200 101 1 1)
  | 2, 5 => (fin5Vec 110 200 110 1 1, fin5Vec 1 8 200 200 8, fin5Vec 200 200 1 1 1)
  | 3, 3 => (fin5Vec 15 200 200 15 1, fin5Vec 15 200 200 15 1, fin5Vec 101 200 101 1 1)
  | 3, 4 => (fin5Vec 39 200 200 39 1, fin5Vec 1 32 200 32 1, fin5Vec 200 200 1 1 1)
  | _, _ => (fin5Vec 1 1 1 1 1, fin5Vec 1 1 1 1 1, fin5Vec 1 1 1 1 1)

private def certTwoA4 : Fin 3 → Fin 9 → ℕ :=
  let a0 : Fin 9 → ℕ := ![31, 114, 299, 500, 484, 206, 50, 7, 1]
  let a2 : Fin 9 → ℕ := ![201, 344, 500, 455, 239, 20, 1, 1, 1]
  ![a0, a0, a2]

private def certTwoOrb : ℕ → ℕ → (Fin 5 → ℕ) × (Fin 5 → ℕ) × (Fin 5 → ℕ)
  | 1, 1 => (fin5Vec 200 200 1 1 1, fin5Vec 200 200 1 1 1, fin5Vec 1 1 41 200 41)
  | 1, 2 => (fin5Vec 200 200 1 1 1, fin5Vec 106 200 106 1 1, fin5Vec 1 2 200 200 2)
  | 1, 3 => (fin5Vec 200 200 1 1 1, fin5Vec 171 200 200 171 1, fin5Vec 1 8 200 8 1)
  | 1, 4 => (fin5Vec 200 200 1 1 1, fin5Vec 7 48 200 48 7, fin5Vec 9 200 200 9 1)
  | 1, 5 => (fin5Vec 200 200 1 1 1, fin5Vec 1 14 200 200 14, fin5Vec 103 200 103 1 1)
  | 1, 6 => (fin5Vec 200 200 1 1 1, fin5Vec 1 1 74 200 74, fin5Vec 200 200 1 1 1)
  | 2, 2 => (fin5Vec 101 200 101 1 1, fin5Vec 101 200 101 1 1, fin5Vec 1 11 200 11 1)
  | 2, 3 => (fin5Vec 94 200 94 1 1, fin5Vec 20 200 200 20 1, fin5Vec 8 200 200 8 1)
  | 2, 4 => (fin5Vec 88 200 88 1 1, fin5Vec 1 35 200 35 1, fin5Vec 121 200 121 1 1)
  | 2, 5 => (fin5Vec 114 200 114 1 1, fin5Vec 1 11 200 200 11, fin5Vec 200 200 1 1 1)
  | 3, 3 => (fin5Vec 16 200 200 16 1, fin5Vec 16 200 200 16 1, fin5Vec 132 200 132 1 1)
  | 3, 4 => (fin5Vec 42 200 200 42 1, fin5Vec 1 37 200 37 1, fin5Vec 200 200 1 1 1)
  | _, _ => (fin5Vec 1 1 1 1 1, fin5Vec 1 1 1 1 1, fin5Vec 1 1 1 1 1)

private lemma orb_pos_aux (orb : ℕ → ℕ → (Fin 5 → ℕ) × (Fin 5 → ℕ) × (Fin 5 → ℕ))
    (h : ∀ i j : Fin 9, ∀ b : Fin 5,
      0 < (orb i.1 j.1).1 b ∧ 0 < (orb i.1 j.1).2.1 b ∧ 0 < (orb i.1 j.1).2.2 b)
    (v : Fin 3 → Fin 9) (j : Fin 3) (b : Fin 5) :
    0 < amidFromOrbits orb v j b := by
  unfold amidFromOrbits
  split_ifs
  · have hp := h (v 0) (v 1) b
    fin_cases j <;> simp [hp]
  · have hp := h (v 1) (v 0) b
    fin_cases j <;> simp [hp]

private lemma certHalf_check :
    cw4CertCheck 5 1 2 2046681 1000000 certHalfA4 (amidFromOrbits certHalfOrb) 82 918 13 987 =
      true := by
  decide

private lemma certOne_check :
    cw4CertCheck 5 1 1 2374000 1000000 certOneA4 (amidFromOrbits certOneOrb) 42 958 42 958 =
      true := by
  decide

private lemma certTwo_check :
    cw4CertCheck 5 2 1 3256689 1000000 certTwoA4 (amidFromOrbits certTwoOrb) 4 996 63 937 =
      true := by
  decide

/-- Rectangular matrix multiplication bound `ω(1/2) ≤ 2.046681` over every field `F`, proved
unconditionally under standard Lean axioms via the fourth-power Coppersmith–Winograd three-stage
Laser Method at `q = 5`. -/
theorem rectMatMulExp_half_le (F : Type*) [Field F] :
    rectMatMulExp F ((1 : ℝ) / 2) ≤ (2.046681 : ℝ) := by
  have h := rectMatMulExp_le_of_cw4CertCheck F (q := 5) (r := 1) (s := 2) (numT := 2046681)
    (denT := 1000000) (by decide) (by decide) (by decide)
    certHalfA4 (by decide) rfl (amidFromOrbits certHalfOrb)
    (orb_pos_aux certHalfOrb (by decide))
    (amidFromOrbits_sym certHalfOrb (fun i => by rcases i with _ | _ | _ | _ | _ <;> rfl))
    82 918 13 987 (by decide) (by decide) (by decide) (by decide) certHalf_check
  norm_num at h ⊢
  exact h

/-- Square matrix multiplication exponent bound `ω ≤ 2.374` over every field `F`, proved
unconditionally under standard Lean axioms via the fourth-power Coppersmith–Winograd three-stage
Laser Method at `q = 5`. -/
theorem matMulExp_le_2374 (F : Type*) [Field F] :
    matMulExp F ≤ (2.374 : ℝ) := by
  have h := rectMatMulExp_le_of_cw4CertCheck F (q := 5) (r := 1) (s := 1) (numT := 2374000)
    (denT := 1000000) (by decide) (by decide) (by decide)
    certOneA4 (by decide) rfl (amidFromOrbits certOneOrb)
    (orb_pos_aux certOneOrb (by decide))
    (amidFromOrbits_sym certOneOrb (fun i => by rcases i with _ | _ | _ | _ | _ <;> rfl))
    42 958 42 958 (by decide) (by decide) (by decide) (by decide) certOne_check
  simp only [matMulExp_eq_rectMatMulExp]
  norm_num at h ⊢
  exact h

/-- Square matrix multiplication exponent bound `ω ≤ 2.3755` over every field `F`. -/
theorem matMulExp_le_23755 (F : Type*) [Field F] :
    matMulExp F ≤ (2.3755 : ℝ) :=
  (matMulExp_le_2374 F).trans (by norm_num)

/-- Rectangular matrix multiplication bound `ω(2) ≤ 3.256689` over every field `F`, proved
unconditionally under standard Lean axioms via the fourth-power Coppersmith–Winograd three-stage
Laser Method at `q = 5`. -/
theorem rectMatMulExp_two_le (F : Type*) [Field F] :
    rectMatMulExp F 2 ≤ (3.256689 : ℝ) := by
  have h := rectMatMulExp_le_of_cw4CertCheck F (q := 5) (r := 2) (s := 1) (numT := 3256689)
    (denT := 1000000) (by decide) (by decide) (by decide)
    certTwoA4 (by decide) rfl (amidFromOrbits certTwoOrb)
    (orb_pos_aux certTwoOrb (by decide))
    (amidFromOrbits_sym certTwoOrb (fun i => by rcases i with _ | _ | _ | _ | _ <;> rfl))
    4 996 63 937 (by decide) (by decide) (by decide) (by decide) certTwo_check
  norm_num at h ⊢
  exact h

end

end Papers.arxiv_2602_11975
