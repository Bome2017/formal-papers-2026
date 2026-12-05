module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Kramer, "Adaptive Search in Collatz
   Exponent-Code Space via 2-adic and 3-adic Constraints", arXiv:2607.10041 (v1),
   https://arxiv.org/abs/2607.10041v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Collatz.Accelerated
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Exponent-Code 2-3-∞ Diagnostics

This module formalizes the $2$-$3$-$\infty$ symbolic diagnostics for accelerated Collatz exponent
codes and the finite-code score embedding from `paper.tex`:

1. **Real drift (Section 3.1)**: `criticalExponent` ($\alpha = \log_2 3$), threshold comparisons
   between $A / k$ and $\alpha$ versus $3^k / 2^A$ and $1$, and `realDrift`
   ($d_k = |S_k(a) / k - \alpha|$).
2. **The $2$-adic start representative (Section 3.2)**: `startResidue` modulo $2^{S_k(a)}$, its
   least nonnegative representative `startRep` ($r_k \in [0, 2^{S_k(a)})$), characterization via
   $3^k x_0 + C_k(a) \equiv 0 \pmod{2^{S_k(a)}}$, agreement with truncations of the $2$-adic start
   `Nat.collatzStartPadic`, and the start residue rate `startRate` ($\rho_r(k) = \log(1 + r_k)/k$).
3. **The $3$-adic endpoint representative (Section 3.3)**: `endpointResidue` modulo $3^k$, its
   shifted representative `endpointRep` ($M_k \in [1, 3^k]$), characterization via
   $2^{S_k(a)} x_k \equiv C_k(a) \pmod{3^k}$, non-divisibility $3 \nmid M_k$ for $k \ge 1$, and
   the endpoint residue rate `endpointRate` ($\rho_M(k) = \log(1 + M_k / (3/2)^k) / k$).
4. **Combined diagnostic score and finite code embedding (Sections 3.3 and 4)**: `diagnosticScore`
   ($S = d_k + \rho_r(k) + \rho_M(k)$) and the zero-padded embedding `extendFinCode` of finite
   codes `Fin k → ℕ` into `ℕ → ℕ`.

Every declaration in this module is proved under standard Lean axioms.

## Main declarations

- `criticalExponent`, `criticalExponent_def`, `criticalExponent_eq_log_div_log`,
  `one_lt_criticalExponent`, `criticalExponent_lt_two`, `zero_lt_criticalExponent`,
  `two_rpow_criticalExponent`, `div_eq_criticalExponent_iff`, `criticalExponent_lt_div_iff`,
  `div_lt_criticalExponent_iff`.
- `realDrift`, `realDrift_def`, `realDrift_nonneg`, `realDrift_eq_zero_iff`, `realDrift_congr`.
- `startResidue`, `startResidue_def`, `startRep`, `startRep_def`, `startRep_zero`, `startRep_lt`,
  `natCast_startRep`, `three_pow_mul_startRep_add_offset_modEq`, `startRep_eq_iff_modEq`,
  `startRep_eq_of_modEq`, `startResidue_eq_toZModPow_collatzStartPadic`, `startRep_congr`,
  `startRate`, `startRate_def`, `startRate_nonneg`, `startRate_le_exponentSum_div_mul_log_two`,
  `startRate_congr`.
- `endpointResidue`, `endpointResidue_def`, `endpointRep`, `endpointRep_def`, `endpointRep_zero`,
  `one_le_endpointRep`, `endpointRep_le`, `natCast_endpointRep`,
  `two_pow_mul_endpointRep_modEq`, `endpointRep_eq_iff_modEq`, `endpointRep_eq_of_modEq`,
  `not_three_dvd_endpointRep`, `endpointRep_lt_of_pos`, `endpointRep_congr`, `endpointRate`,
  `endpointRate_def`, `endpointRate_nonneg`, `endpointRate_pos`,
  `endpointRate_le_log_one_add_two_pow_div`, `endpointRate_congr`.
- `diagnosticScore`, `diagnosticScore_def`, `diagnosticScore_nonneg`, `diagnosticScore_congr`,
  `extendFinCode`, `extendFinCode_def`, `extendFinCode_lt`, `extendFinCode_ge`,
  `collatzExponentSum_extendFinCode`, `diagnosticScore_extendFinCode_eq`.

## Source correspondence

- `paper.tex`, Section 3.1: `criticalExponent`, `realDrift`, and
  their threshold equivalences.
- `paper.tex`, Section 3.2: `startResidue`, `startRep`,
  `startRate`, modular characterization, and truncation identity for `Nat.collatzStartPadic`.
- `paper.tex`, Section 3.3: `endpointResidue`, `endpointRep`,
  `endpointRate`, modular characterization, and upper bounds.
- `paper.tex`, Sections 3.3 and 4: `diagnosticScore` and
  `extendFinCode`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_10041

/-! ### 1. Real Drift -/

/-- The critical average exponent $\alpha := \log_2 3$. -/
noncomputable def criticalExponent : ℝ :=
  Real.logb 2 3

/-- Definitional unfolding of `criticalExponent`. -/
lemma criticalExponent_def : criticalExponent = Real.logb 2 3 :=
  rfl

/-- Ratio expression for the critical exponent: $\log_2 3 = \log 3 / \log 2$. -/
theorem criticalExponent_eq_log_div_log :
    criticalExponent = Real.log 3 / Real.log 2 := by
  rw [criticalExponent_def, Real.log_div_log]

/-- Lower bound on the critical exponent: $1 < \log_2 3$. -/
theorem one_lt_criticalExponent : 1 < criticalExponent := by
  rw [criticalExponent_def, Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
  norm_num

/-- Upper bound on the critical exponent: $\log_2 3 < 2$. -/
theorem criticalExponent_lt_two : criticalExponent < 2 := by
  rw [criticalExponent_def, Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
  norm_num

/-- Strict positivity of the critical exponent: $0 < \log_2 3$. -/
theorem zero_lt_criticalExponent : 0 < criticalExponent := by
  linarith [one_lt_criticalExponent]

/-- Exponential identity for the critical exponent: $2^{\log_2 3} = 3$. -/
theorem two_rpow_criticalExponent : (2 : ℝ) ^ criticalExponent = 3 := by
  rw [criticalExponent_def]
  exact Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)

private lemma two_rpow_criticalExponent_mul_cast (k : ℕ) :
    (2 : ℝ) ^ (criticalExponent * (k : ℝ)) = (3 : ℝ) ^ k := by
  rw [Real.rpow_mul (by norm_num), two_rpow_criticalExponent, Real.rpow_natCast]

/-- Exact criticality equivalence for $k \ge 1$: $A / k = \log_2 3 \iff 3^k / 2^A = 1$. -/
theorem div_eq_criticalExponent_iff {A k : ℕ} (hk : 1 ≤ k) :
    (A : ℝ) / (k : ℝ) = criticalExponent ↔ (3 : ℝ) ^ k / (2 : ℝ) ^ A = 1 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h2A_ne : (2 : ℝ) ^ A ≠ 0 := by positivity
  have hinj := (Real.strictMono_rpow_of_base_gt_one (by norm_num : (1 : ℝ) < 2)).injective
  rw [div_eq_iff hk_pos.ne', ← hinj.eq_iff, Real.rpow_natCast,
    two_rpow_criticalExponent_mul_cast, eq_comm, div_eq_one_iff_eq h2A_ne]

/-- Contracting regime equivalence for $k \ge 1$:
$\log_2 3 < A / k \iff 3^k / 2^A < 1$. -/
theorem criticalExponent_lt_div_iff {A k : ℕ} (hk : 1 ≤ k) :
    criticalExponent < (A : ℝ) / (k : ℝ) ↔ (3 : ℝ) ^ k / (2 : ℝ) ^ A < 1 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h2A_pos : (0 : ℝ) < (2 : ℝ) ^ A := by positivity
  have hmono := Real.strictMono_rpow_of_base_gt_one (by norm_num : (1 : ℝ) < 2)
  rw [lt_div_iff₀ hk_pos, ← hmono.lt_iff_lt, Real.rpow_natCast,
    two_rpow_criticalExponent_mul_cast, div_lt_one h2A_pos]

/-- Expanding regime equivalence for $k \ge 1$:
$A / k < \log_2 3 \iff 1 < 3^k / 2^A$. -/
theorem div_lt_criticalExponent_iff {A k : ℕ} (hk : 1 ≤ k) :
    (A : ℝ) / (k : ℝ) < criticalExponent ↔ 1 < (3 : ℝ) ^ k / (2 : ℝ) ^ A := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h2A_pos : (0 : ℝ) < (2 : ℝ) ^ A := by positivity
  have hmono := Real.strictMono_rpow_of_base_gt_one (by norm_num : (1 : ℝ) < 2)
  rw [div_lt_iff₀ hk_pos, ← hmono.lt_iff_lt, Real.rpow_natCast,
    two_rpow_criticalExponent_mul_cast, one_lt_div h2A_pos]

/-- The real drift diagnostic $d_k(a) := |S_k(a) / k - \log_2 3|$. -/
noncomputable def realDrift (a : ℕ → ℕ) (k : ℕ) : ℝ :=
  |(Nat.collatzExponentSum a k : ℝ) / (k : ℝ) - criticalExponent|

/-- Definitional unfolding of `realDrift`. -/
lemma realDrift_def (a : ℕ → ℕ) (k : ℕ) :
    realDrift a k = |(Nat.collatzExponentSum a k : ℝ) / (k : ℝ) - criticalExponent| :=
  rfl

/-- Nonnegativity of `realDrift`. -/
theorem realDrift_nonneg (a : ℕ → ℕ) (k : ℕ) : 0 ≤ realDrift a k := by
  rw [realDrift_def]
  exact abs_nonneg _

/-- Zero-drift characterization for $k \ge 1$: $d_k(a) = 0 \iff 3^k / 2^{S_k(a)} = 1$. -/
theorem realDrift_eq_zero_iff {a : ℕ → ℕ} {k : ℕ} (hk : 1 ≤ k) :
    realDrift a k = 0 ↔ (3 : ℝ) ^ k / (2 : ℝ) ^ Nat.collatzExponentSum a k = 1 := by
  rw [realDrift_def, abs_eq_zero, sub_eq_zero]
  exact div_eq_criticalExponent_iff hk

/-- Prefix congruence for `realDrift`: $d_k(a)$ depends only on $a_i$ for $i < k$. -/
theorem realDrift_congr {a b : ℕ → ℕ} {k : ℕ} (h : ∀ i < k, a i = b i) :
    realDrift a k = realDrift b k := by
  rw [realDrift_def, realDrift_def, Nat.collatzExponentSum_congr h]

/-! ### 2. The 2-adic Start Representative -/

private lemma zmod_three_mul_inv_two_pow (m : ℕ) :
    (3 : ZMod (2 ^ m)) * (3 : ZMod (2 ^ m))⁻¹ = 1 := by
  have hcop : Nat.Coprime 3 (2 ^ m) := (by decide : Nat.Coprime 3 2).pow_right m
  simpa [Nat.cast_ofNat] using ZMod.coe_mul_inv_eq_one 3 hcop

private lemma zmod_inv_mul_three_two_pow (m : ℕ) :
    (3 : ZMod (2 ^ m))⁻¹ * (3 : ZMod (2 ^ m)) = 1 := by
  rw [mul_comm, zmod_three_mul_inv_two_pow]

/-- The $2$-adic start residue class modulo $2^{S_k(a)}$, defined by
$-\sum_{j = 0}^{k - 1} 3^{-(j + 1)} 2^{S_j(a)} \in \mathrm{ZMod}(2^{S_k(a)})$. -/
def startResidue (a : ℕ → ℕ) (k : ℕ) : ZMod (2 ^ Nat.collatzExponentSum a k) :=
  -∑ j ∈ Finset.range k,
    ((3 : ZMod (2 ^ Nat.collatzExponentSum a k))⁻¹ ^ (j + 1)) *
      ((2 ^ Nat.collatzExponentSum a j : ℕ) : ZMod (2 ^ Nat.collatzExponentSum a k))

/-- Definitional unfolding of `startResidue`. -/
lemma startResidue_def (a : ℕ → ℕ) (k : ℕ) :
    startResidue a k =
      -∑ j ∈ Finset.range k,
        ((3 : ZMod (2 ^ Nat.collatzExponentSum a k))⁻¹ ^ (j + 1)) *
          ((2 ^ Nat.collatzExponentSum a j : ℕ) : ZMod (2 ^ Nat.collatzExponentSum a k)) :=
  rfl

/-- The least nonnegative $2$-adic start representative $r_k(a) \in [0, 2^{S_k(a)})$. -/
def startRep (a : ℕ → ℕ) (k : ℕ) : ℕ :=
  (startResidue a k).val

/-- Definitional unfolding of `startRep`. -/
lemma startRep_def (a : ℕ → ℕ) (k : ℕ) : startRep a k = (startResidue a k).val :=
  rfl

/-- Empty prefix start representative: $r_0(a) = 0$. -/
@[simp, grind =]
theorem startRep_zero (a : ℕ → ℕ) : startRep a 0 = 0 := by
  rw [startRep_def, startResidue_def, Finset.range_zero, Finset.sum_empty, neg_zero,
    ZMod.val_zero]

/-- Strict upper bound on `startRep`: $r_k(a) < 2^{S_k(a)}$. -/
theorem startRep_lt (a : ℕ → ℕ) (k : ℕ) : startRep a k < 2 ^ Nat.collatzExponentSum a k := by
  rw [startRep_def]
  exact ZMod.val_lt _

/-- Casting `startRep` into $\mathrm{ZMod}(2^{S_k(a)})$ recovers `startResidue`. -/
theorem natCast_startRep (a : ℕ → ℕ) (k : ℕ) :
    (startRep a k : ZMod (2 ^ Nat.collatzExponentSum a k)) = startResidue a k := by
  rw [startRep_def, ZMod.natCast_zmod_val]

private lemma three_pow_mul_startResidue_add_offset (a : ℕ → ℕ) (k : ℕ) :
    (3 : ZMod (2 ^ Nat.collatzExponentSum a k)) ^ k * startResidue a k +
      (Nat.collatzAffineOffset a k : ZMod (2 ^ Nat.collatzExponentSum a k)) = 0 := by
  rw [startResidue_def, mul_neg, Finset.mul_sum]
  have hsum :
      ∑ j ∈ Finset.range k,
          (3 : ZMod (2 ^ Nat.collatzExponentSum a k)) ^ k *
            (((3 : ZMod (2 ^ Nat.collatzExponentSum a k))⁻¹ ^ (j + 1)) *
              ((2 ^ Nat.collatzExponentSum a j : ℕ) :
                ZMod (2 ^ Nat.collatzExponentSum a k))) =
        (Nat.collatzAffineOffset a k : ZMod (2 ^ Nat.collatzExponentSum a k)) := by
    rw [Nat.collatzAffineOffset_def, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < k := Finset.mem_range.mp hj
    have hsplit : k = (k - 1 - j) + (j + 1) := by omega
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc]
    congr 1
    have hpow : (3 : ZMod (2 ^ Nat.collatzExponentSum a k)) ^ k =
        (3 : ZMod (2 ^ Nat.collatzExponentSum a k)) ^ (k - 1 - j) *
          (3 : ZMod (2 ^ Nat.collatzExponentSum a k)) ^ (j + 1) := by
      have h := congrArg ((3 : ZMod (2 ^ Nat.collatzExponentSum a k)) ^ ·) hsplit
      simpa [pow_add] using h
    calc
      (3 : ZMod (2 ^ Nat.collatzExponentSum a k)) ^ k *
          ((3 : ZMod (2 ^ Nat.collatzExponentSum a k))⁻¹ ^ (j + 1))
          = (3 : ZMod (2 ^ Nat.collatzExponentSum a k)) ^ (k - 1 - j) *
              ((3 : ZMod (2 ^ Nat.collatzExponentSum a k)) *
                (3 : ZMod (2 ^ Nat.collatzExponentSum a k))⁻¹) ^ (j + 1) := by
            rw [hpow, mul_assoc, ← mul_pow]
      _ = (3 : ZMod (2 ^ Nat.collatzExponentSum a k)) ^ (k - 1 - j) := by
            rw [zmod_three_mul_inv_two_pow, one_pow, mul_one]
  rw [hsum, neg_add_cancel]

/-- Modular affine equation satisfied by `startRep`:
$3^k r_k(a) + C_k(a) \equiv 0 \pmod{2^{S_k(a)}}$. -/
theorem three_pow_mul_startRep_add_offset_modEq (a : ℕ → ℕ) (k : ℕ) :
    3 ^ k * startRep a k + Nat.collatzAffineOffset a k ≡
      0 [MOD 2 ^ Nat.collatzExponentSum a k] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  rw [natCast_startRep]
  exact three_pow_mul_startResidue_add_offset a k

/-- Uniqueness characterization of `startRep` in $[0, 2^{S_k(a)})$:
$r_k(a) = x_0 \iff 3^k x_0 + C_k(a) \equiv 0 \pmod{2^{S_k(a)}}$ whenever $x_0 < 2^{S_k(a)}$. -/
theorem startRep_eq_iff_modEq {a : ℕ → ℕ} {k x₀ : ℕ}
    (hx₀ : x₀ < 2 ^ Nat.collatzExponentSum a k) :
    startRep a k = x₀ ↔
      3 ^ k * x₀ + Nat.collatzAffineOffset a k ≡ 0 [MOD 2 ^ Nat.collatzExponentSum a k] := by
  constructor
  · rintro rfl
    exact three_pow_mul_startRep_add_offset_modEq a k
  · intro hmod
    have h1 := three_pow_mul_startResidue_add_offset a k
    have h2 : (3 : ZMod (2 ^ Nat.collatzExponentSum a k)) ^ k *
          (x₀ : ZMod (2 ^ Nat.collatzExponentSum a k)) +
        (Nat.collatzAffineOffset a k : ZMod (2 ^ Nat.collatzExponentSum a k)) = 0 := by
      have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
      simpa using hcast
    have hmul : (3 : ZMod (2 ^ Nat.collatzExponentSum a k)) ^ k * startResidue a k =
        (3 : ZMod (2 ^ Nat.collatzExponentSum a k)) ^ k *
          (x₀ : ZMod (2 ^ Nat.collatzExponentSum a k)) := by
      have hsub := congrArg₂ (· - ·) h1 h2
      simpa only [sub_zero, add_sub_add_right_eq_sub, sub_eq_zero] using hsub
    have hres : startResidue a k = (x₀ : ZMod (2 ^ Nat.collatzExponentSum a k)) := by
      have hmul' :=
        congrArg (((3 : ZMod (2 ^ Nat.collatzExponentSum a k))⁻¹) ^ k * ·) hmul
      simpa only [← mul_assoc, ← mul_pow, zmod_inv_mul_three_two_pow, one_pow, one_mul] using
        hmul'
    have hval := congrArg ZMod.val hres
    rw [← startRep_def, ZMod.val_natCast, Nat.mod_eq_of_lt hx₀] at hval
    exact hval

/-- Identification criterion for `startRep` from $x_0 < 2^{S_k(a)}$ and the start congruence. -/
theorem startRep_eq_of_modEq {a : ℕ → ℕ} {k x₀ : ℕ}
    (hx₀ : x₀ < 2 ^ Nat.collatzExponentSum a k)
    (h : 3 ^ k * x₀ + Nat.collatzAffineOffset a k ≡ 0 [MOD 2 ^ Nat.collatzExponentSum a k]) :
    startRep a k = x₀ :=
  (startRep_eq_iff_modEq hx₀).mpr h

/-- Agreement between `startResidue` and the $2^{S_k(a)}$-modular truncation of
`Nat.collatzStartPadic` whenever $S_k(a) \to +\infty$. -/
theorem startResidue_eq_toZModPow_collatzStartPadic {a : ℕ → ℕ}
    (ha : Filter.Tendsto (Nat.collatzExponentSum a) Filter.atTop Filter.atTop) (k : ℕ) :
    startResidue a k =
      PadicInt.toZModPow (Nat.collatzExponentSum a k) (Nat.collatzStartPadic a) := by
  rw [startResidue_def]
  exact (Nat.toZModPow_collatzStartPadic_eq ha k).symm

/-- Prefix congruence for `startRep`: $r_k(a)$ depends only on $a_i$ for $i < k$. -/
theorem startRep_congr {a b : ℕ → ℕ} {k : ℕ} (h : ∀ i < k, a i = b i) :
    startRep a k = startRep b k := by
  have hsum : Nat.collatzExponentSum a k = Nat.collatzExponentSum b k :=
    Nat.collatzExponentSum_congr h
  have hoff : Nat.collatzAffineOffset a k = Nat.collatzAffineOffset b k :=
    Nat.collatzAffineOffset_congr fun i hi ↦ h i (by omega)
  have hlt : startRep a k < 2 ^ Nat.collatzExponentSum b k := by
    rw [← hsum]
    exact startRep_lt a k
  have hmod : 3 ^ k * startRep a k + Nat.collatzAffineOffset b k ≡
      0 [MOD 2 ^ Nat.collatzExponentSum b k] := by
    rw [← hsum, ← hoff]
    exact three_pow_mul_startRep_add_offset_modEq a k
  exact (startRep_eq_of_modEq hlt hmod).symm

/-- The $2$-adic start residue rate $\rho_r(k) := \log(1 + r_k(a)) / k$. -/
noncomputable def startRate (a : ℕ → ℕ) (k : ℕ) : ℝ :=
  Real.log (1 + (startRep a k : ℝ)) / (k : ℝ)

/-- Definitional unfolding of `startRate`. -/
lemma startRate_def (a : ℕ → ℕ) (k : ℕ) :
    startRate a k = Real.log (1 + (startRep a k : ℝ)) / (k : ℝ) :=
  rfl

/-- Nonnegativity of `startRate`. -/
theorem startRate_nonneg (a : ℕ → ℕ) (k : ℕ) : 0 ≤ startRate a k := by
  rw [startRate_def]
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg k)
  linarith [Nat.cast_nonneg (α := ℝ) (startRep a k)]

/-- Upper bound on `startRate` for $k \ge 1$: $\rho_r(k) \le (S_k(a) / k) \log 2$. -/
theorem startRate_le_exponentSum_div_mul_log_two {a : ℕ → ℕ} {k : ℕ} (hk : 1 ≤ k) :
    startRate a k ≤ (Nat.collatzExponentSum a k : ℝ) / (k : ℝ) * Real.log 2 := by
  rw [startRate_def]
  have hlt_nat : startRep a k + 1 ≤ 2 ^ Nat.collatzExponentSum a k := startRep_lt a k
  have hle_real : 1 + (startRep a k : ℝ) ≤ (2 : ℝ) ^ Nat.collatzExponentSum a k := by
    have h := (Nat.cast_le (α := ℝ)).mpr hlt_nat
    push_cast at h
    linarith
  have hlog : Real.log (1 + (startRep a k : ℝ)) ≤
      (Nat.collatzExponentSum a k : ℝ) * Real.log 2 := by
    calc
      Real.log (1 + (startRep a k : ℝ))
          ≤ Real.log ((2 : ℝ) ^ Nat.collatzExponentSum a k) :=
            Real.log_le_log (by positivity) hle_real
      _ = (Nat.collatzExponentSum a k : ℝ) * Real.log 2 := Real.log_pow 2 _
  have hk_nonneg : (0 : ℝ) ≤ k := (Nat.cast_pos.mpr hk).le
  calc
    Real.log (1 + (startRep a k : ℝ)) / (k : ℝ)
        ≤ ((Nat.collatzExponentSum a k : ℝ) * Real.log 2) / (k : ℝ) :=
          div_le_div_of_nonneg_right hlog hk_nonneg
    _ = (Nat.collatzExponentSum a k : ℝ) / (k : ℝ) * Real.log 2 := div_mul_eq_mul_div _ _ _ |>.symm

/-- Prefix congruence for `startRate`: $\rho_r(k)$ depends only on $a_i$ for $i < k$. -/
theorem startRate_congr {a b : ℕ → ℕ} {k : ℕ} (h : ∀ i < k, a i = b i) :
    startRate a k = startRate b k := by
  rw [startRate_def, startRate_def, startRep_congr h]

/-! ### 3. The 3-adic Endpoint Representative -/

private lemma zmod_two_mul_inv_three_pow (k : ℕ) :
    (2 : ZMod (3 ^ k)) * (2 : ZMod (3 ^ k))⁻¹ = 1 := by
  have hcop : Nat.Coprime 2 (3 ^ k) := (by decide : Nat.Coprime 2 3).pow_right k
  simpa [Nat.cast_ofNat] using ZMod.coe_mul_inv_eq_one 2 hcop

private lemma zmod_inv_mul_two_three_pow (k : ℕ) :
    (2 : ZMod (3 ^ k))⁻¹ * (2 : ZMod (3 ^ k)) = 1 := by
  rw [mul_comm, zmod_two_mul_inv_three_pow]

/-- The $3$-adic endpoint residue class modulo $3^k$, defined by
$2^{-S_k(a)} C_k(a) \in \mathrm{ZMod}(3^k)$. -/
def endpointResidue (a : ℕ → ℕ) (k : ℕ) : ZMod (3 ^ k) :=
  ((2 : ZMod (3 ^ k))⁻¹ ^ Nat.collatzExponentSum a k) *
    (Nat.collatzAffineOffset a k : ZMod (3 ^ k))

/-- Definitional unfolding of `endpointResidue`. -/
lemma endpointResidue_def (a : ℕ → ℕ) (k : ℕ) :
    endpointResidue a k =
      ((2 : ZMod (3 ^ k))⁻¹ ^ Nat.collatzExponentSum a k) *
        (Nat.collatzAffineOffset a k : ZMod (3 ^ k)) :=
  rfl

/-- The shifted $3$-adic endpoint representative $M_k(a) \in [1, 3^k]$. -/
def endpointRep (a : ℕ → ℕ) (k : ℕ) : ℕ :=
  (endpointResidue a k - 1).val + 1

/-- Definitional unfolding of `endpointRep`. -/
lemma endpointRep_def (a : ℕ → ℕ) (k : ℕ) :
    endpointRep a k = (endpointResidue a k - 1).val + 1 :=
  rfl

/-- Empty prefix endpoint representative: $M_0(a) = 1$. -/
@[simp, grind =]
theorem endpointRep_zero (a : ℕ → ℕ) : endpointRep a 0 = 1 := by
  rw [endpointRep_def]
  have hlt : (endpointResidue a 0 - 1).val < 3 ^ 0 := ZMod.val_lt _
  change (endpointResidue a 0 - 1).val < 1 at hlt
  omega

/-- Lower bound on `endpointRep`: $1 \le M_k(a)$. -/
theorem one_le_endpointRep (a : ℕ → ℕ) (k : ℕ) : 1 ≤ endpointRep a k := by
  rw [endpointRep_def]
  omega

/-- Upper bound on `endpointRep`: $M_k(a) \le 3^k$. -/
theorem endpointRep_le (a : ℕ → ℕ) (k : ℕ) : endpointRep a k ≤ 3 ^ k := by
  rw [endpointRep_def]
  exact ZMod.val_lt _

/-- Casting `endpointRep` into $\mathrm{ZMod}(3^k)$ recovers `endpointResidue`. -/
theorem natCast_endpointRep (a : ℕ → ℕ) (k : ℕ) :
    (endpointRep a k : ZMod (3 ^ k)) = endpointResidue a k := by
  rw [endpointRep_def, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val, sub_add_cancel]

/-- Modular affine equation satisfied by `endpointRep`:
$2^{S_k(a)} M_k(a) \equiv C_k(a) \pmod{3^k}$. -/
theorem two_pow_mul_endpointRep_modEq (a : ℕ → ℕ) (k : ℕ) :
    2 ^ Nat.collatzExponentSum a k * endpointRep a k ≡
      Nat.collatzAffineOffset a k [MOD 3 ^ k] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  rw [natCast_endpointRep, endpointResidue_def, ← mul_assoc, ← mul_pow,
    zmod_two_mul_inv_three_pow, one_pow, one_mul]

/-- Uniqueness characterization of `endpointRep` in $[1, 3^k]$:
$M_k(a) = x_k \iff 2^{S_k(a)} x_k \equiv C_k(a) \pmod{3^k}$ whenever $1 \le x_k \le 3^k$. -/
theorem endpointRep_eq_iff_modEq {a : ℕ → ℕ} {k xₖ : ℕ} (hx1 : 1 ≤ xₖ) (hx2 : xₖ ≤ 3 ^ k) :
    endpointRep a k = xₖ ↔
      2 ^ Nat.collatzExponentSum a k * xₖ ≡ Nat.collatzAffineOffset a k [MOD 3 ^ k] := by
  constructor
  · rintro rfl
    exact two_pow_mul_endpointRep_modEq a k
  · intro hmod
    have hz : (2 : ZMod (3 ^ k)) ^ Nat.collatzExponentSum a k * (xₖ : ZMod (3 ^ k)) =
        (Nat.collatzAffineOffset a k : ZMod (3 ^ k)) := by
      have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
      simpa using hcast
    have hres : (xₖ : ZMod (3 ^ k)) = endpointResidue a k := by
      have hmul := congrArg (((2 : ZMod (3 ^ k))⁻¹) ^ Nat.collatzExponentSum a k * ·) hz
      simpa only [← mul_assoc, ← mul_pow, zmod_inv_mul_two_three_pow, one_pow, one_mul,
        ← endpointResidue_def] using hmul
    have hsub : ((xₖ - 1 : ℕ) : ZMod (3 ^ k)) = endpointResidue a k - 1 := by
      rw [Nat.cast_sub hx1, Nat.cast_one, hres]
    have hval := congrArg ZMod.val hsub
    have hxlt : xₖ - 1 < 3 ^ k := by omega
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hxlt, ← add_left_inj 1, ← endpointRep_def] at hval
    omega

/-- Identification criterion for `endpointRep` from $1 \le x_k \le 3^k$ and the endpoint
congruence. -/
theorem endpointRep_eq_of_modEq {a : ℕ → ℕ} {k xₖ : ℕ} (hx1 : 1 ≤ xₖ) (hx2 : xₖ ≤ 3 ^ k)
    (h : 2 ^ Nat.collatzExponentSum a k * xₖ ≡ Nat.collatzAffineOffset a k [MOD 3 ^ k]) :
    endpointRep a k = xₖ :=
  (endpointRep_eq_iff_modEq hx1 hx2).mpr h

/-- Non-divisibility of `endpointRep` by $3$ for $k \ge 1$. -/
theorem not_three_dvd_endpointRep {a : ℕ → ℕ} {k : ℕ} (hk : 1 ≤ k) :
    ¬ 3 ∣ endpointRep a k := by
  intro h3
  have hdvd : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega : k ≠ 0)
  have hmod : 2 ^ Nat.collatzExponentSum a k * endpointRep a k ≡
      Nat.collatzAffineOffset a k [MOD 3] :=
    (two_pow_mul_endpointRep_modEq a k).of_dvd hdvd
  have hlhs : 3 ∣ 2 ^ Nat.collatzExponentSum a k * endpointRep a k := dvd_mul_of_dvd_right h3 _
  have hrhs : 3 ∣ Nat.collatzAffineOffset a k :=
    Nat.dvd_iff_mod_eq_zero.mpr (Eq.trans hmod.symm (Nat.dvd_iff_mod_eq_zero.mp hlhs))
  exact Nat.not_three_dvd_collatzAffineOffset a hk hrhs

/-- Strict upper bound on `endpointRep` for $k \ge 1$: $M_k(a) < 3^k$. -/
theorem endpointRep_lt_of_pos {a : ℕ → ℕ} {k : ℕ} (hk : 1 ≤ k) :
    endpointRep a k < 3 ^ k := by
  have hle : endpointRep a k ≤ 3 ^ k := endpointRep_le a k
  have hne : endpointRep a k ≠ 3 ^ k := by
    intro heq
    have hdvd : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega : k ≠ 0)
    rw [← heq] at hdvd
    exact not_three_dvd_endpointRep hk hdvd
  exact lt_of_le_of_ne hle hne

/-- Prefix congruence for `endpointRep`: $M_k(a)$ depends only on $a_i$ for $i < k$. -/
theorem endpointRep_congr {a b : ℕ → ℕ} {k : ℕ} (h : ∀ i < k, a i = b i) :
    endpointRep a k = endpointRep b k := by
  rw [endpointRep_def, endpointRep_def, endpointResidue_def, endpointResidue_def,
    Nat.collatzExponentSum_congr h, Nat.collatzAffineOffset_congr fun i hi ↦ h i (by omega)]

/-- The $3$-adic endpoint residue rate $\rho_M(k) := \log(1 + M_k(a) / (3/2)^k) / k$. -/
noncomputable def endpointRate (a : ℕ → ℕ) (k : ℕ) : ℝ :=
  Real.log (1 + (endpointRep a k : ℝ) / ((3 / 2 : ℝ) ^ k)) / (k : ℝ)

/-- Definitional unfolding of `endpointRate`. -/
lemma endpointRate_def (a : ℕ → ℕ) (k : ℕ) :
    endpointRate a k = Real.log (1 + (endpointRep a k : ℝ) / ((3 / 2 : ℝ) ^ k)) / (k : ℝ) :=
  rfl

/-- Nonnegativity of `endpointRate`. -/
theorem endpointRate_nonneg (a : ℕ → ℕ) (k : ℕ) : 0 ≤ endpointRate a k := by
  rw [endpointRate_def]
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg k)
  exact le_add_of_nonneg_right (by positivity)

/-- Strict positivity of `endpointRate` for $k \ge 1$. -/
theorem endpointRate_pos {a : ℕ → ℕ} {k : ℕ} (hk : 1 ≤ k) : 0 < endpointRate a k := by
  rw [endpointRate_def]
  have h1 : (1 : ℝ) ≤ endpointRep a k := by exact_mod_cast one_le_endpointRep a k
  have hpos : 0 < (endpointRep a k : ℝ) / (3 / 2 : ℝ) ^ k := by positivity
  have hgt : 1 < 1 + (endpointRep a k : ℝ) / (3 / 2 : ℝ) ^ k := by linarith
  exact div_pos (Real.log_pos hgt) (Nat.cast_pos.mpr hk)

/-- Upper bound on `endpointRate` for $k \ge 1$: $\rho_M(k) \le \log(1 + 2^k) / k$. -/
theorem endpointRate_le_log_one_add_two_pow_div {a : ℕ → ℕ} {k : ℕ} (hk : 1 ≤ k) :
    endpointRate a k ≤ Real.log (1 + (2 : ℝ) ^ k) / (k : ℝ) := by
  rw [endpointRate_def]
  have hle_real : (endpointRep a k : ℝ) ≤ (3 : ℝ) ^ k := by exact_mod_cast endpointRep_le a k
  have hdiv : (endpointRep a k : ℝ) / (3 / 2 : ℝ) ^ k ≤ (2 : ℝ) ^ k := by
    calc
      (endpointRep a k : ℝ) / (3 / 2 : ℝ) ^ k
          ≤ (3 : ℝ) ^ k / (3 / 2 : ℝ) ^ k := div_le_div_of_nonneg_right hle_real (by positivity)
      _ = ((3 : ℝ) / (3 / 2 : ℝ)) ^ k := (div_pow 3 (3 / 2) k).symm
      _ = (2 : ℝ) ^ k := by norm_num
  have hlog : Real.log (1 + (endpointRep a k : ℝ) / (3 / 2 : ℝ) ^ k) ≤
      Real.log (1 + (2 : ℝ) ^ k) :=
    Real.log_le_log (by positivity) (by linarith)
  exact div_le_div_of_nonneg_right hlog (Nat.cast_pos.mpr hk).le

/-- Prefix congruence for `endpointRate`: $\rho_M(k)$ depends only on $a_i$ for $i < k$. -/
theorem endpointRate_congr {a b : ℕ → ℕ} {k : ℕ} (h : ∀ i < k, a i = b i) :
    endpointRate a k = endpointRate b k := by
  rw [endpointRate_def, endpointRate_def, endpointRep_congr h]

/-! ### 4. Combined Score and Finite Code Embedding -/

/-- The combined $2$-$3$-$\infty$ diagnostic score
$S_k(a) := d_k(a) + \rho_r(k) + \rho_M(k)$. -/
noncomputable def diagnosticScore (a : ℕ → ℕ) (k : ℕ) : ℝ :=
  realDrift a k + startRate a k + endpointRate a k

/-- Definitional unfolding of `diagnosticScore`. -/
lemma diagnosticScore_def (a : ℕ → ℕ) (k : ℕ) :
    diagnosticScore a k = realDrift a k + startRate a k + endpointRate a k :=
  rfl

/-- Nonnegativity of `diagnosticScore`. -/
theorem diagnosticScore_nonneg (a : ℕ → ℕ) (k : ℕ) : 0 ≤ diagnosticScore a k := by
  rw [diagnosticScore_def]
  exact add_nonneg (add_nonneg (realDrift_nonneg a k) (startRate_nonneg a k))
    (endpointRate_nonneg a k)

/-- Prefix congruence for `diagnosticScore`: $S_k(a)$ depends only on $a_i$ for $i < k$. -/
theorem diagnosticScore_congr {a b : ℕ → ℕ} {k : ℕ} (h : ∀ i < k, a i = b i) :
    diagnosticScore a k = diagnosticScore b k := by
  rw [diagnosticScore_def, diagnosticScore_def, realDrift_congr h, startRate_congr h,
    endpointRate_congr h]

/-- Zero-padded embedding of a finite exponent code `c : Fin k → ℕ` into `ℕ → ℕ`. -/
def extendFinCode {k : ℕ} (c : Fin k → ℕ) : ℕ → ℕ :=
  fun i ↦ if h : i < k then c ⟨i, h⟩ else 0

/-- Definitional unfolding of `extendFinCode`. -/
lemma extendFinCode_def {k : ℕ} (c : Fin k → ℕ) (i : ℕ) :
    extendFinCode c i = if h : i < k then c ⟨i, h⟩ else 0 :=
  rfl

/-- Evaluation of `extendFinCode` inside the prefix `i < k`. -/
theorem extendFinCode_lt {k : ℕ} (c : Fin k → ℕ) {i : ℕ} (hi : i < k) :
    extendFinCode c i = c ⟨i, hi⟩ := by
  rw [extendFinCode_def]
  split_ifs
  rfl

/-- Evaluation of `extendFinCode` outside the prefix `k ≤ i`. -/
theorem extendFinCode_ge {k : ℕ} (c : Fin k → ℕ) {i : ℕ} (hi : k ≤ i) :
    extendFinCode c i = 0 := by
  rw [extendFinCode_def]
  split_ifs with h
  · omega
  · rfl

/-- Cumulative sum of a zero-padded finite exponent code equals its finite sum over `Fin k`. -/
theorem collatzExponentSum_extendFinCode {k : ℕ} (c : Fin k → ℕ) :
    Nat.collatzExponentSum (extendFinCode c) k = ∑ i : Fin k, c i := by
  rw [Nat.collatzExponentSum_def, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa using extendFinCode_lt c i.isLt

/-- Embedding the $k$-prefix of an infinite exponent sequence preserves `diagnosticScore`. -/
theorem diagnosticScore_extendFinCode_eq (a : ℕ → ℕ) (k : ℕ) :
    diagnosticScore (extendFinCode fun i : Fin k ↦ a i) k = diagnosticScore a k :=
  diagnosticScore_congr fun _ hi ↦ extendFinCode_lt (fun j : Fin k ↦ a j) hi

end Papers.arxiv_2607_10041
