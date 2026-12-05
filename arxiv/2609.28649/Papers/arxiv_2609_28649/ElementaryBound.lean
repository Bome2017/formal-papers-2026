module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bogdan Dumitru and Mihai Prunescu, "Straight-line programs for the solutions of Pell's equation",
arXiv:2609.28649, https://arxiv.org/abs/2609.28649. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2609_28649.ArithSLP
public import Papers.arxiv_2609_28649.Reconstruction

import PaperLib.NumberTheory.QuadraticOrder.HuaBound
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary Continued-Fraction Bound and Parameter Validity for Pell's Equation

This module formalizes the self-contained elementary continued-fraction proof of the exponential
upper bound `ε < e ^ (4 * d) < 64 ^ d` (and hence `X_1 < 64 ^ d`) for the fundamental unit of
`x ^ 2 - d * y ^ 2 = 1` on nonsquare `d ≥ 2`, together with all parameter-validity and bit-length
lemmas for both the elementary parameter choice (`K = 64 ^ d`) and Hua's parameter choice
(`K = (32 * d) ^ ⌊4 ^ d / C(2d, d)⌋`).

## Main declarations

- **Continued-fraction state machine and periodicity**: `cfStep`, `cfInvStep`,
  `IsReduced`, `isReduced_one`, `isReduced_init`, `cfStep_one_eq`,
  `isReduced_cfStep`, `cfInvStep_cfStep`, `cfStep_injOn`,
  `isReduced_mem_box`, `finite_isReduced`, `cfPair`, `cfOrbit`,
  `cfOrbit_eq_cfPair_succ`, `cfPair_isReduced`, `exists_cfPair_eq_zero`,
  `cfPeriod`, `one_le_cfPeriod`, `cfPair_cfPeriod`, `cfOrbit_period_sub_one`,
  `cfOrbit_periodic`, `cfPair_periodic`, `cfOrbit_injOn`, `cfPair_injOn`,
  `cfOrbit_cfPeriod`, `cfOrbit_ne_init_of_pos_lt`.
- **Convergents and Pell identities**: `cfQuot`, `cfZeta`, `cfConvAux`, `cfP`,
  `cfQ`, `cfP_sq_sub_mul_cfQ_sq`, `cfP_sub_cfQ_mul_sqrt`,
  `cfP_sq_sub_mul_cfQ_sq_period`, `cfP_add_cfQ_mul_sqrt_period`.
- **Elementary upper bound on the fundamental unit**: `pellEps_le_sq_prod_cfZeta`,
  `prod_cfZeta_lt_pow_div_factorial`, `prod_cfZeta_lt_exp_two_mul`,
  `pellEps_lt_exp_four_mul`, `pellEps_lt_sixty_four_pow`,
  `pellX_one_lt_sixty_four_pow`.
- **Elementary parameter validity**: `elemParam_K_gt`, `elemParam_K_ge`,
  `elemParam_sq_w_valid`.
- **Hua parameter validity**: `huaRootParam`, `huaBoxParam`, `huaParam_K_gt`,
  `huaParam_K_ge`, `huaParam_sq_w_valid`, `bitLen_huaBoxParam_le`,
  `bitLen_huaBoxParam_real_le`.

## Source correspondence

`mainnew_3.tex` (`arXiv:2609.28649`):
- `\label{prop:elementary}` (lines 1205–1246): `pellEps_lt_exp_four_mul`,
  `pellEps_lt_sixty_four_pow`, `pellX_one_lt_sixty_four_pow` via the continued-fraction
  state machine `cfStep`, `IsReduced`, `cfPeriod`, `cfP`, `cfQ`, and
  `cfZeta`.
- Elementary parameter validity (lines 1278–1286): `elemParam_K_gt`,
  `elemParam_K_ge`, `elemParam_sq_w_valid`.
- Hua parameter validity (lines 1340–1342, 1371–1376): `huaRootParam`, `huaBoxParam`,
  `huaParam_K_gt`, `huaParam_K_ge`, `huaParam_sq_w_valid`,
  `bitLen_huaBoxParam_le`, `bitLen_huaBoxParam_real_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_28649

/-! ### Continued-fraction state machine and reduced invariant -/

/-- One step of the integer continued-fraction state recurrence for `√d` on a pair `(a, b)`,
returning `(a', b')` with `a' = ⌊(⌊√d⌋ + a) / b⌋ * b - a` and `b' = (d - a' ^ 2) / b`. -/
def cfStep (d : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  let q := (Nat.sqrt d + p.1) / p.2
  let a' := q * p.2 - p.1
  (a', (d - a' ^ 2) / p.2)

/-- Definitional expansion of `cfStep`. -/
theorem cfStep_def (d : ℕ) (p : ℕ × ℕ) :
    cfStep d p =
      (let q := (Nat.sqrt d + p.1) / p.2
       let a' := q * p.2 - p.1
       (a', (d - a' ^ 2) / p.2)) := rfl

/-- Explicit left inverse to `cfStep d` on reduced pairs: recovers `b = (d - a' ^ 2) / b'`,
`q = (⌊√d⌋ + a') / b`, and `(q * b - a', b)`. -/
def cfInvStep (d : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  let b := (d - p.1 ^ 2) / p.2
  let q := (Nat.sqrt d + p.1) / b
  (q * b - p.1, b)

/-- Definitional expansion of `cfInvStep`. -/
theorem cfInvStep_def (d : ℕ) (p : ℕ × ℕ) :
    cfInvStep d p =
      (let b := (d - p.1 ^ 2) / p.2
       let q := (Nat.sqrt d + p.1) / b
       (q * b - p.1, b)) := rfl

/-- Reduced invariant for integer continued-fraction pairs `(a, b)` of `√d`:
`1 ≤ a ≤ ⌊√d⌋`, `1 ≤ b`, `b ∣ d - a ^ 2`, `⌊√d⌋ < a + b`, and `b ≤ ⌊√d⌋ + a`. -/
def IsReduced (d : ℕ) (p : ℕ × ℕ) : Prop :=
  1 ≤ p.1 ∧ p.1 ≤ Nat.sqrt d ∧ 1 ≤ p.2 ∧ p.2 ∣ (d - p.1 ^ 2) ∧
    Nat.sqrt d < p.1 + p.2 ∧ p.2 ≤ Nat.sqrt d + p.1

/-- Unfolding lemma for `IsReduced`. -/
theorem isReduced_iff (d : ℕ) (p : ℕ × ℕ) :
    IsReduced d p ↔
      1 ≤ p.1 ∧ p.1 ≤ Nat.sqrt d ∧ 1 ≤ p.2 ∧ p.2 ∣ (d - p.1 ^ 2) ∧
        Nat.sqrt d < p.1 + p.2 ∧ p.2 ≤ Nat.sqrt d + p.1 := Iff.rfl

/-- Applying `cfStep d` to `(Nat.sqrt d, 1)` produces `(Nat.sqrt d, d - Nat.sqrt d ^ 2)`. -/
theorem cfStep_one_eq (d : ℕ) :
    cfStep d (Nat.sqrt d, 1) = (Nat.sqrt d, d - Nat.sqrt d ^ 2) := by
  simp only [cfStep, Nat.div_one, mul_one, Nat.add_sub_cancel]

private lemma one_le_sqrt_of_two_le {d : ℕ} (hd : 2 ≤ d) : 1 ≤ Nat.sqrt d := by
  by_contra hlt
  have h0 : Nat.sqrt d = 0 := by omega
  have hlt1 := Nat.lt_succ_sqrt' d
  rw [h0] at hlt1
  norm_num at hlt1
  omega

private lemma sqrt_sq_lt_of_not_isSquare {d : ℕ} (hns : ¬ IsSquare d) :
    Nat.sqrt d ^ 2 < d := by
  have hle := Nat.sqrt_le' d
  refine lt_of_le_of_ne hle ?_
  intro heq
  exact hns ⟨Nat.sqrt d, by linarith⟩

private lemma sqrt_lt_real_sqrt {d : ℕ} (hns : ¬ IsSquare d) :
    (Nat.sqrt d : ℝ) < Real.sqrt (d : ℝ) := by
  have hsq : ((Nat.sqrt d : ℝ) ^ 2) < (d : ℝ) := by
    exact_mod_cast sqrt_sq_lt_of_not_isSquare hns
  have hlt := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  rwa [Real.sqrt_sq (Nat.cast_nonneg _)] at hlt

/-- The starting pair `(Nat.sqrt d, 1)` is reduced for every `d ≥ 2`. -/
theorem isReduced_one {d : ℕ} (hd : 2 ≤ d) : IsReduced d (Nat.sqrt d, 1) := by
  have hm := one_le_sqrt_of_two_le hd
  refine ⟨hm, le_rfl, le_rfl, one_dvd _, by omega, by omega⟩

/-- The initial state `(Nat.sqrt d, d - Nat.sqrt d ^ 2)` is reduced for nonsquare `d ≥ 2`. -/
theorem isReduced_init {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    IsReduced d (Nat.sqrt d, d - Nat.sqrt d ^ 2) := by
  have hm := one_le_sqrt_of_two_le hd
  have hsq := sqrt_sq_lt_of_not_isSquare hns
  have hlt := Nat.lt_succ_sqrt' d
  refine ⟨hm, le_rfl, by omega, dvd_refl _, by omega, ?_⟩
  have hbound : d ≤ Nat.sqrt d ^ 2 + 2 * Nat.sqrt d := by nlinarith
  omega

private lemma cfStep_aux {d : ℕ} (hns : ¬ IsSquare d) {p : ℕ × ℕ}
    (hp : IsReduced d p) :
    let m₀ := Nat.sqrt d
    let q := (m₀ + p.1) / p.2
    let a' := q * p.2 - p.1
    let b' := (d - a' ^ 2) / p.2
    1 ≤ q ∧ a' + p.1 = q * p.2 ∧ 1 ≤ a' ∧ a' ≤ m₀ ∧
      p.2 ∣ (d - a' ^ 2) ∧ p.2 * b' = d - a' ^ 2 ∧ 1 ≤ b' ∧
      m₀ < a' + b' ∧ b' ≤ m₀ + a' := by
  rcases p with ⟨a, b⟩
  rcases hp with ⟨ha1, ham, hb1, hbdvd, hm_lt, hb_le⟩
  dsimp only
  set m₀ := Nat.sqrt d
  set q := (m₀ + a) / b
  set r := (m₀ + a) % b
  set a' := q * b - a
  set b' := (d - a' ^ 2) / b
  have hdiv : q * b + r = m₀ + a := by rw [mul_comm]; exact Nat.div_add_mod (m₀ + a) b
  have hr_lt : r < b := Nat.mod_lt (m₀ + a) (by omega)
  have hq1 : 1 ≤ q := Nat.div_pos hb_le (by omega)
  have hr_lt_m : r < m₀ := by
    by_contra hge
    push Not at hge
    have hqb_le : q * b ≤ a := by omega
    have hb_le_qb : b ≤ q * b := Nat.le_mul_of_pos_left b hq1
    omega
  have ha_lt_qb : a < q * b := by omega
  have ha'_eq : a' = m₀ - r := by omega
  have ha'1 : 1 ≤ a' := by omega
  have ha'm : a' ≤ m₀ := by omega
  have ha'_add : a' + a = q * b := by omega
  have hsq_lt : m₀ ^ 2 < d := sqrt_sq_lt_of_not_isSquare hns
  have hasq_lt : a ^ 2 < d := by nlinarith
  have ha'sq_lt : a' ^ 2 < d := by nlinarith
  have hbdvd' : b ∣ (d - a' ^ 2) := by
    have hzdvd : (b : ℤ) ∣ ((d : ℤ) - (a : ℤ) ^ 2) := by
      have hnat : ((d - a ^ 2 : ℕ) : ℤ) = (d : ℤ) - (a : ℤ) ^ 2 := by
        rw [Nat.cast_sub hasq_lt.le]; push_cast; rfl
      rw [← hnat]
      exact Int.natCast_dvd_natCast.mpr hbdvd
    have hza' : (a' : ℤ) = (q : ℤ) * (b : ℤ) - (a : ℤ) := by
      have : (a' : ℤ) + (a : ℤ) = (q : ℤ) * (b : ℤ) := by exact_mod_cast ha'_add
      linarith
    have hzeq : (d : ℤ) - (a' : ℤ) ^ 2 =
        ((d : ℤ) - (a : ℤ) ^ 2) - (b : ℤ) * ((q : ℤ) ^ 2 * (b : ℤ) - 2 * (q : ℤ) * (a : ℤ)) := by
      rw [hza']; ring
    have hzdvd' : (b : ℤ) ∣ ((d - a' ^ 2 : ℕ) : ℤ) := by
      rw [Nat.cast_sub ha'sq_lt.le, Nat.cast_pow, hzeq]
      exact dvd_sub hzdvd (dvd_mul_right _ _)
    exact Int.natCast_dvd_natCast.mp hzdvd'
  have hb'_mul : b * b' = d - a' ^ 2 := Nat.mul_div_cancel' hbdvd'
  have hb'1 : 1 ≤ b' := by
    have hb'ne : b' ≠ 0 := fun h ↦ by
      rw [h, mul_zero] at hb'_mul
      exact (Nat.sub_pos_of_lt ha'sq_lt).ne' hb'_mul.symm
    exact Nat.pos_of_ne_zero hb'ne
  have hmul_z : (b : ℤ) * (b' : ℤ) = (d : ℤ) - (a' : ℤ) ^ 2 := by
    have h1 : ((b * b' : ℕ) : ℤ) = ((d - a' ^ 2 : ℕ) : ℤ) := by exact_mod_cast hb'_mul
    rw [Nat.cast_sub ha'sq_lt.le] at h1; push_cast at h1 ⊢; exact h1
  have hm_lt' : m₀ < a' + b' := by
    have hb_le_ma' : b ≤ m₀ + a' := by
      have hqb : b ≤ q * b := Nat.le_mul_of_pos_left b hq1; omega
    have hrb : (b : ℤ) * (r : ℤ) < (b : ℤ) * (b' : ℤ) := by
      have hr_z : (r : ℤ) = (m₀ : ℤ) - (a' : ℤ) := by omega
      have h1 : (m₀ : ℤ) ^ 2 + 1 ≤ (d : ℤ) := by exact_mod_cast hsq_lt
      have h2 : (b : ℤ) ≤ (m₀ : ℤ) + (a' : ℤ) := by exact_mod_cast hb_le_ma'
      have h3 : (0 : ℤ) ≤ (r : ℤ) := Nat.cast_nonneg r
      nlinarith
    have hlt_b : r < b' := by
      exact_mod_cast lt_of_mul_lt_mul_left hrb (by exact_mod_cast hb1 : (0 : ℤ) < (b : ℤ)).le
    omega
  have hb'_le : b' ≤ m₀ + a' := by
    have h1 : (d : ℤ) < ((m₀ : ℤ) + 1) ^ 2 := by exact_mod_cast Nat.lt_succ_sqrt' d
    have h2 : (m₀ : ℤ) + 1 - (a' : ℤ) ≤ (b : ℤ) := by omega
    have h3 : (0 : ℤ) ≤ (m₀ : ℤ) + (a' : ℤ) + 1 := by omega
    have h4 : (b : ℤ) * (b' : ℤ) < (b : ℤ) * ((m₀ : ℤ) + (a' : ℤ) + 1) := by
      have hdiff : (d : ℤ) - (a' : ℤ) ^ 2 <
          ((m₀ : ℤ) + 1 - (a' : ℤ)) * ((m₀ : ℤ) + 1 + (a' : ℤ)) := by linear_combination h1
      have hprod : ((m₀ : ℤ) + 1 - (a' : ℤ)) * ((m₀ : ℤ) + 1 + (a' : ℤ)) ≤
          (b : ℤ) * ((m₀ : ℤ) + (a' : ℤ) + 1) := by
        have := mul_le_mul_of_nonneg_right h2 h3; linarith
      linarith
    have hlt_z : (b' : ℤ) < (m₀ : ℤ) + (a' : ℤ) + 1 :=
      lt_of_mul_lt_mul_left h4 (by exact_mod_cast hb1 : (0 : ℤ) < (b : ℤ)).le
    omega
  exact ⟨hq1, ha'_add, ha'1, ha'm, hbdvd', hb'_mul, hb'1, hm_lt', hb'_le⟩

/-- `cfStep d` preserves the reduced invariant `IsReduced d` when `d` is nonsquare. -/
theorem isReduced_cfStep {d : ℕ} (hns : ¬ IsSquare d) {p : ℕ × ℕ}
    (hp : IsReduced d p) : IsReduced d (cfStep d p) := by
  have h := cfStep_aux hns hp
  dsimp only at h
  rcases h with ⟨-, -, ha'1, ha'm, -, hb'_mul, hb'1, hm_lt', hb'_le⟩
  rw [cfStep_def]
  dsimp only
  exact ⟨ha'1, ha'm, hb'1, ⟨p.2, hb'_mul.symm.trans (mul_comm _ _)⟩, hm_lt', hb'_le⟩

/-- `cfInvStep d` is a left inverse to `cfStep d` on reduced pairs. -/
theorem cfInvStep_cfStep {d : ℕ} (hns : ¬ IsSquare d) {p : ℕ × ℕ}
    (hp : IsReduced d p) : cfInvStep d (cfStep d p) = p := by
  have h := cfStep_aux hns hp
  rcases p with ⟨a, b⟩
  rcases hp with ⟨-, ham, hb1, -, hm_lt, -⟩
  dsimp only at ham hb1 hm_lt
  rcases h with ⟨-, ha'_add, -, -, -, hb'_mul, hb'1, -, -⟩
  dsimp only at ha'_add hb'_mul hb'1
  simp only [cfStep, cfInvStep]
  set m₀ := Nat.sqrt d
  set q := (m₀ + a) / b
  set a' := q * b - a
  set b' := (d - a' ^ 2) / b
  have hb_rec : (d - a' ^ 2) / b' = b := by
    rw [← hb'_mul, Nat.mul_div_cancel _ (by omega)]
  have hma : m₀ + a' = q * b + (m₀ - a) := by omega
  have hq_rec : (m₀ + a') / b = q := by
    rw [hma, mul_comm q b, Nat.mul_add_div hb1, Nat.div_eq_of_lt (by omega), add_zero]
  rw [hb_rec, hq_rec]
  exact Prod.ext (by omega) rfl

/-- `cfStep d` is injective on the set of reduced pairs for nonsquare `d`. -/
theorem cfStep_injOn {d : ℕ} (hns : ¬ IsSquare d) :
    Set.InjOn (cfStep d) {p | IsReduced d p} := by
  intro p₁ hp₁ p₂ hp₂ heq
  have h := congrArg (cfInvStep d) heq
  rwa [cfInvStep_cfStep hns hp₁, cfInvStep_cfStep hns hp₂] at h

/-- Every reduced pair lies in the finite box `Icc 1 (Nat.sqrt d) ×ˢ Icc 1 (2 * Nat.sqrt d)`. -/
theorem isReduced_mem_box {d : ℕ} {p : ℕ × ℕ} (hp : IsReduced d p) :
    p ∈ Finset.Icc 1 (Nat.sqrt d) ×ˢ Finset.Icc 1 (2 * Nat.sqrt d) := by
  rcases hp with ⟨ha1, ham, hb1, -, -, hb_le⟩
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, ham⟩, Finset.mem_Icc.mpr ⟨hb1, by omega⟩⟩

/-- The set of reduced pairs for any `d` is finite. -/
theorem finite_isReduced (d : ℕ) : {p : ℕ × ℕ | IsReduced d p}.Finite :=
  (Finset.Icc 1 (Nat.sqrt d) ×ˢ Finset.Icc 1 (2 * Nat.sqrt d)).finite_toSet.subset
    fun _ hp ↦ isReduced_mem_box hp

/-! ### Orbit periodicity and least period -/

/-- The `k`-th continued-fraction state starting from `(Nat.sqrt d, 1)`.
Here `cfPair d 0 = (Nat.sqrt d, 1)`, `cfPair d 1 = (Nat.sqrt d, d - Nat.sqrt d ^ 2)`, and for
`1 ≤ i ≤ cfPeriod d`, `cfPair d i = (a_i, b_i)` are the reduced parameters of the `i`-th complete
quotient. -/
def cfPair (d k : ℕ) : ℕ × ℕ := (cfStep d)^[k] (Nat.sqrt d, 1)

/-- Definitional expansion of `cfPair`. -/
theorem cfPair_def (d k : ℕ) : cfPair d k = (cfStep d)^[k] (Nat.sqrt d, 1) := rfl

/-- At `k = 0`, `cfPair d 0 = (Nat.sqrt d, 1)`. -/
@[simp] theorem cfPair_zero (d : ℕ) : cfPair d 0 = (Nat.sqrt d, 1) := rfl

/-- At `k = 1`, `cfPair d 1 = (Nat.sqrt d, d - Nat.sqrt d ^ 2)`. -/
@[simp] theorem cfPair_one (d : ℕ) : cfPair d 1 = (Nat.sqrt d, d - Nat.sqrt d ^ 2) := by
  simp [cfPair, cfStep_one_eq]

/-- Step equation `cfPair d (k + 1) = cfStep d (cfPair d k)`. -/
theorem cfPair_succ (d k : ℕ) : cfPair d (k + 1) = cfStep d (cfPair d k) :=
  Function.iterate_succ_apply' (cfStep d) k (Nat.sqrt d, 1)

/-- The orbit of the initial reduced pair `(Nat.sqrt d, d - Nat.sqrt d ^ 2)` under `cfStep d`. -/
def cfOrbit (d k : ℕ) : ℕ × ℕ := (cfStep d)^[k] (Nat.sqrt d, d - Nat.sqrt d ^ 2)

/-- The orbit of `(Nat.sqrt d, d - Nat.sqrt d ^ 2)` is the shifted sequence `cfPair d (k + 1)`. -/
theorem cfOrbit_eq_cfPair_succ (d k : ℕ) : cfOrbit d k = cfPair d (k + 1) := by
  induction k with
  | zero => simp [cfOrbit]
  | succ k ih => rw [cfOrbit, Function.iterate_succ_apply', ← cfOrbit, ih, ← cfPair_succ]

/-- Every state `cfPair d k` is reduced when `d ≥ 2` is nonsquare. -/
theorem cfPair_isReduced {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) (k : ℕ) :
    IsReduced d (cfPair d k) := by
  induction k with
  | zero => exact isReduced_one hd
  | succ k ih => rw [cfPair_succ]; exact isReduced_cfStep hns ih

private lemma cfPair_descent {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    ∀ i j : ℕ, i ≤ j → cfPair d i = cfPair d j → cfPair d 0 = cfPair d (j - i) := by
  intro i
  induction i with
  | zero => intro j _ h; simpa using h
  | succ i ih =>
    intro j hij h
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [cfPair_succ, cfPair_succ] at h
    have hinj := cfStep_injOn hns (cfPair_isReduced hd hns i) (cfPair_isReduced hd hns j') h
    simpa [Nat.succ_sub_succ_eq_sub] using ih j' (by omega) hinj

/-- For nonsquare `d ≥ 2`, the continued-fraction sequence `cfPair d` returns to `(Nat.sqrt d, 1)`
at some positive index. -/
theorem exists_cfPair_eq_zero {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧ cfPair d ℓ = (Nat.sqrt d, 1) := by
  let box := Finset.Icc 1 (Nat.sqrt d) ×ˢ Finset.Icc 1 (2 * Nat.sqrt d)
  have hmaps : ∀ k ∈ Finset.range (box.card + 1), cfPair d k ∈ box := fun k _ ↦
    isReduced_mem_box (cfPair_isReduced hd hns k)
  obtain ⟨i, _, j, _, hij, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simp) hmaps
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact ⟨j - i, by omega, (cfPair_descent hd hns i j hlt.le heq).symm⟩
  · exact ⟨i - j, by omega, (cfPair_descent hd hns j i hlt.le heq.symm).symm⟩

/-- The least period `ℓ ≥ 1` of the continued fraction of `√d` for nonsquare `d ≥ 2`, and `0`
otherwise. -/
noncomputable def cfPeriod (d : ℕ) : ℕ := by
  classical
  exact if h : 2 ≤ d ∧ ¬ IsSquare d then
    Nat.find (exists_cfPair_eq_zero h.1 h.2)
  else 0

section Periodicity

variable {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
include hd hns

/-- For nonsquare `d ≥ 2`, the continued-fraction period satisfies `1 ≤ cfPeriod d`. -/
theorem one_le_cfPeriod : 1 ≤ cfPeriod d := by
  classical
  have hcond : 2 ≤ d ∧ ¬ IsSquare d := ⟨hd, hns⟩
  rw [cfPeriod, dite_eq_left_of_eq_true (eq_true hcond)]
  exact (Nat.find_spec (exists_cfPair_eq_zero hd hns)).1

/-- At the period `ℓ = cfPeriod d`, the state returns to `(Nat.sqrt d, 1)`. -/
theorem cfPair_cfPeriod : cfPair d (cfPeriod d) = (Nat.sqrt d, 1) := by
  classical
  have hcond : 2 ≤ d ∧ ¬ IsSquare d := ⟨hd, hns⟩
  rw [cfPeriod, dite_eq_left_of_eq_true (eq_true hcond)]
  exact (Nat.find_spec (exists_cfPair_eq_zero hd hns)).2

/-- At index `cfPeriod d - 1`, the orbit of `(Nat.sqrt d, d - Nat.sqrt d ^ 2)` equals
`(Nat.sqrt d, 1)`. -/
theorem cfOrbit_period_sub_one : cfOrbit d (cfPeriod d - 1) = (Nat.sqrt d, 1) := by
  rw [cfOrbit_eq_cfPair_succ, Nat.sub_add_cancel (one_le_cfPeriod hd hns),
    cfPair_cfPeriod hd hns]

/-- The sequence `cfPair d` is periodic with period `cfPeriod d`. -/
theorem cfPair_periodic (k : ℕ) : cfPair d (k + cfPeriod d) = cfPair d k := by
  induction k with
  | zero => simpa using cfPair_cfPeriod hd hns
  | succ k ih =>
    rw [show k + 1 + cfPeriod d = k + cfPeriod d + 1 by omega, cfPair_succ, ih, cfPair_succ]

/-- The orbit `cfOrbit d` is periodic with period `cfPeriod d`. -/
theorem cfOrbit_periodic (k : ℕ) : cfOrbit d (k + cfPeriod d) = cfOrbit d k := by
  rw [cfOrbit_eq_cfPair_succ, cfOrbit_eq_cfPair_succ,
    show k + cfPeriod d + 1 = k + 1 + cfPeriod d by omega, cfPair_periodic hd hns]

/-- At `cfPeriod d`, `cfOrbit d (cfPeriod d) = cfOrbit d 0`. -/
theorem cfOrbit_cfPeriod : cfOrbit d (cfPeriod d) = cfOrbit d 0 := by
  simpa using cfOrbit_periodic hd hns 0

/-- No positive index strictly below `cfPeriod d` returns `cfOrbit d` to its starting state. -/
theorem cfOrbit_ne_init_of_pos_lt {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < cfPeriod d) :
    cfOrbit d k ≠ cfOrbit d 0 := by
  classical
  intro heq
  rw [cfOrbit_eq_cfPair_succ, cfOrbit_eq_cfPair_succ] at heq
  have h0 : cfPair d 0 = cfPair d k := by
    simpa using cfPair_descent hd hns 1 (k + 1) (by omega) heq.symm
  have hcond : 2 ≤ d ∧ ¬ IsSquare d := ⟨hd, hns⟩
  rw [cfPeriod, dite_eq_left_of_eq_true (eq_true hcond)] at hk2
  exact Nat.find_min (exists_cfPair_eq_zero hd hns) hk2 ⟨hk1, h0.symm⟩

/-- The states `cfOrbit d k` for `0 ≤ k < cfPeriod d` are pairwise distinct. -/
theorem cfOrbit_injOn : Set.InjOn (cfOrbit d) (Finset.range (cfPeriod d)) := by
  classical
  intro i hi j hj heq
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  rw [cfOrbit_eq_cfPair_succ, cfOrbit_eq_cfPair_succ] at heq
  have hlt_contra {a b : ℕ} (hb : b < cfPeriod d) (hab : a < b)
      (h : cfPair d (a + 1) = cfPair d (b + 1)) : False := by
    have h0 := (cfPair_descent hd hns (a + 1) (b + 1) (by omega) h).symm
    rw [Nat.succ_sub_succ_eq_sub] at h0
    have hcond : 2 ≤ d ∧ ¬ IsSquare d := ⟨hd, hns⟩
    have hlt' : b - a < Nat.find (exists_cfPair_eq_zero hd hns) := by
      rw [cfPeriod, dite_eq_left_of_eq_true (eq_true hcond)] at hb; omega
    exact Nat.find_min (exists_cfPair_eq_zero hd hns) hlt' ⟨by omega, h0⟩
  rcases lt_trichotomy i j with hlt | rfl | hlt
  · exact False.elim (hlt_contra hj hlt heq)
  · rfl
  · exact False.elim (hlt_contra hi hlt heq.symm)

/-- The states `cfPair d i` for `1 ≤ i ≤ cfPeriod d` are pairwise distinct. -/
theorem cfPair_injOn : Set.InjOn (cfPair d) (Finset.Icc 1 (cfPeriod d)) := by
  intro i hi j hj heq
  simp only [Finset.coe_Icc, Set.mem_Icc] at hi hj
  have hi' : i - 1 ∈ (Finset.range (cfPeriod d) : Set ℕ) := by
    simp only [Finset.coe_range, Set.mem_Iio]; omega
  have hj' : j - 1 ∈ (Finset.range (cfPeriod d) : Set ℕ) := by
    simp only [Finset.coe_range, Set.mem_Iio]; omega
  have heq' : cfOrbit d (i - 1) = cfOrbit d (j - 1) := by
    rw [cfOrbit_eq_cfPair_succ, cfOrbit_eq_cfPair_succ, Nat.sub_add_cancel hi.1,
      Nat.sub_add_cancel hj.1]
    exact heq
  have hsub := cfOrbit_injOn hd hns hi' hj' heq'
  omega

end Periodicity

/-! ### Partial quotients, complete quotients, and convergents -/

/-- The `i`-th partial quotient `⌊(⌊√d⌋ + a_i) / b_i⌋` of the continued fraction of `√d`. -/
def cfQuot (d i : ℕ) : ℕ :=
  (Nat.sqrt d + (cfPair d i).1) / (cfPair d i).2

/-- Definitional expansion of `cfQuot`. -/
theorem cfQuot_def (d i : ℕ) :
    cfQuot d i = (Nat.sqrt d + (cfPair d i).1) / (cfPair d i).2 := rfl

/-- The `i`-th complete quotient `ζ_i = (√d + a_i) / b_i` in `ℝ`. -/
noncomputable def cfZeta (d i : ℕ) : ℝ :=
  (Real.sqrt (d : ℝ) + ((cfPair d i).1 : ℝ)) / ((cfPair d i).2 : ℝ)

/-- Definitional expansion of `cfZeta`. -/
theorem cfZeta_def (d i : ℕ) :
    cfZeta d i = (Real.sqrt (d : ℝ) + ((cfPair d i).1 : ℝ)) / ((cfPair d i).2 : ℝ) := rfl

/-- Shifted convergent recurrence for `√d`: `cfConvAux d 0 = (1, 0)` (`(p_{-1}, q_{-1})`),
`cfConvAux d 1 = (Nat.sqrt d, 1)` (`(p_0, q_0)`), and
`cfConvAux d (n + 2) = cfQuot d (n + 1) * cfConvAux d (n + 1) + cfConvAux d n`. -/
def cfConvAux (d : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | 1 => (Nat.sqrt d, 1)
  | n + 2 =>
    let q := cfQuot d (n + 1)
    let c₁ := cfConvAux d (n + 1)
    let c₀ := cfConvAux d n
    (q * c₁.1 + c₀.1, q * c₁.2 + c₀.2)

/-- Numerator `p_k` of the `k`-th convergent to `√d`, starting with `p_0 = Nat.sqrt d`. -/
def cfP (d k : ℕ) : ℕ := (cfConvAux d (k + 1)).1

/-- Denominator `q_k` of the `k`-th convergent to `√d`, starting with `q_0 = 1`. -/
def cfQ (d k : ℕ) : ℕ := (cfConvAux d (k + 1)).2

/-- Zeroth convergent numerator `p_0 = Nat.sqrt d`. -/
@[simp] theorem cfP_zero (d : ℕ) : cfP d 0 = Nat.sqrt d := rfl

/-- Zeroth convergent denominator `q_0 = 1`. -/
@[simp] theorem cfQ_zero (d : ℕ) : cfQ d 0 = 1 := rfl

/-- First convergent numerator `p_1 = cfQuot d 1 * Nat.sqrt d + 1`. -/
theorem cfP_one (d : ℕ) : cfP d 1 = cfQuot d 1 * Nat.sqrt d + 1 := rfl

/-- First convergent denominator `q_1 = cfQuot d 1`. -/
theorem cfQ_one (d : ℕ) : cfQ d 1 = cfQuot d 1 := by
  simp [cfQ, cfConvAux]

/-- Two-term recurrence `p_{k + 2} = cfQuot d (k + 2) * p_{k + 1} + p_k`. -/
theorem cfP_add_two (d k : ℕ) :
    cfP d (k + 2) = cfQuot d (k + 2) * cfP d (k + 1) + cfP d k := rfl

/-- Two-term recurrence `q_{k + 2} = cfQuot d (k + 2) * q_{k + 1} + q_k`. -/
theorem cfQ_add_two (d k : ℕ) :
    cfQ d (k + 2) = cfQuot d (k + 2) * cfQ d (k + 1) + cfQ d k := rfl

private lemma prod_Icc_one_nat (L : ℕ) : (∏ Q ∈ Finset.Icc 1 L, Q) = Nat.factorial L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ L + 1), ih, Nat.factorial_succ, mul_comm]

section Convergents

variable {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d)
include hd hns

private lemma cfPair_step_rel (n : ℕ) :
    (cfPair d (n + 1)).1 + (cfPair d n).1 = cfQuot d n * (cfPair d n).2 ∧
      (cfPair d n).2 * (cfPair d (n + 1)).2 = d - (cfPair d (n + 1)).1 ^ 2 ∧
      (cfPair d (n + 1)).1 ^ 2 < d ∧
      1 ≤ (cfPair d n).2 := by
  have hp := cfPair_isReduced hd hns n
  have hp1 := cfPair_isReduced hd hns (n + 1)
  have haux := cfStep_aux hns hp
  have hq : (Nat.sqrt d + (cfPair d n).1) / (cfPair d n).2 = cfQuot d n := rfl
  have hsucc1 : (cfPair d (n + 1)).1 = cfQuot d n * (cfPair d n).2 - (cfPair d n).1 := by
    rw [cfPair_succ]; rfl
  have hsucc2 : (cfPair d (n + 1)).2 = (d - (cfPair d (n + 1)).1 ^ 2) / (cfPair d n).2 := by
    conv_lhs => rw [cfPair_succ]; dsimp only [cfStep]
    rw [show (Nat.sqrt d + (cfPair d n).1) / (cfPair d n).2 = cfQuot d n from rfl, ← hsucc1]
  dsimp only at haux
  rw [hq, ← hsucc1, ← hsucc2] at haux
  have hsq : Nat.sqrt d ^ 2 < d := sqrt_sq_lt_of_not_isSquare hns
  have ha1sq : (cfPair d (n + 1)).1 ^ 2 < d := by
    have := hp1.2.1
    nlinarith
  exact ⟨haux.2.1, haux.2.2.2.2.2.1, ha1sq, hp.2.2.1⟩

private lemma cfPair_mul_cast (k : ℕ) :
    ((cfPair d k).2 : ℤ) * ((cfPair d (k + 1)).2 : ℤ) =
      (d : ℤ) - ((cfPair d (k + 1)).1 : ℤ) ^ 2 := by
  obtain ⟨-, hmul_b, ha1sq, -⟩ := cfPair_step_rel hd hns k
  have h' : (((cfPair d k).2 * (cfPair d (k + 1)).2 : ℕ) : ℤ) =
      ((d - (cfPair d (k + 1)).1 ^ 2 : ℕ) : ℤ) := by exact_mod_cast hmul_b
  rw [Nat.cast_sub ha1sq.le] at h'; push_cast at h'; exact h'

private lemma cfConvAux_invariants (n : ℕ) :
    let P₀ := (cfConvAux d n).1
    let Q₀ := (cfConvAux d n).2
    let P₁ := (cfConvAux d (n + 1)).1
    let Q₁ := (cfConvAux d (n + 1)).2
    ((P₀ : ℤ) ^ 2 - (d : ℤ) * (Q₀ : ℤ) ^ 2 = (-1 : ℤ) ^ n * ((cfPair d n).2 : ℤ)) ∧
      ((P₁ : ℤ) ^ 2 - (d : ℤ) * (Q₁ : ℤ) ^ 2 =
        (-1 : ℤ) ^ (n + 1) * ((cfPair d (n + 1)).2 : ℤ)) ∧
      ((P₁ : ℤ) * (P₀ : ℤ) - (d : ℤ) * (Q₁ : ℤ) * (Q₀ : ℤ) =
        (-1 : ℤ) ^ n * ((cfPair d (n + 1)).1 : ℤ)) ∧
      ((P₁ : ℤ) * (Q₀ : ℤ) - (Q₁ : ℤ) * (P₀ : ℤ) = (-1 : ℤ) ^ (n + 1)) := by
  induction n with
  | zero =>
    have hsq : Nat.sqrt d ^ 2 < d := sqrt_sq_lt_of_not_isSquare hns
    simp only [cfConvAux, cfPair_zero, zero_add, cfPair_one]
    refine ⟨by norm_num, ?_, by norm_num, by norm_num⟩
    rw [Nat.cast_sub hsq.le]; push_cast; ring
  | succ n ih =>
    rcases ih with ⟨ih0, ih1, ih2, ih3⟩
    dsimp only at ih0 ih1 ih2 ih3 ⊢
    set P₀ := (cfConvAux d n).1; set Q₀ := (cfConvAux d n).2
    set P₁ := (cfConvAux d (n + 1)).1; set Q₁ := (cfConvAux d (n + 1)).2
    set c := cfQuot d (n + 1); set P₂ := c * P₁ + P₀; set Q₂ := c * Q₁ + Q₀
    have hP₂ : (cfConvAux d (n + 2)).1 = P₂ := rfl
    have hQ₂ : (cfConvAux d (n + 2)).2 = Q₂ := rfl
    rw [hP₂, hQ₂]
    obtain ⟨hadd, -, -, hb1_pos⟩ := cfPair_step_rel hd hns (n + 1)
    have hadd_z : ((cfPair d (n + 2)).1 : ℤ) + ((cfPair d (n + 1)).1 : ℤ) =
        (c : ℤ) * ((cfPair d (n + 1)).2 : ℤ) := by exact_mod_cast hadd
    have hmul0_z := cfPair_mul_cast hd hns n
    have hmul1_z := cfPair_mul_cast hd hns (n + 1)
    have hP₂_z : (P₂ : ℤ) = (c : ℤ) * (P₁ : ℤ) + (P₀ : ℤ) := by push_cast [P₂]; rfl
    have hQ₂_z : (Q₂ : ℤ) = (c : ℤ) * (Q₁ : ℤ) + (Q₀ : ℤ) := by push_cast [Q₂]; rfl
    have ha₂ : ((cfPair d (n + 2)).1 : ℤ) =
        (c : ℤ) * ((cfPair d (n + 1)).2 : ℤ) - ((cfPair d (n + 1)).1 : ℤ) := by linarith [hadd_z]
    refine ⟨ih1, ?_, ?_, ?_⟩
    · have hb1_ne : ((cfPair d (n + 1)).2 : ℤ) ≠ 0 := by
        exact_mod_cast (by omega : (cfPair d (n + 1)).2 ≠ 0)
      apply mul_left_cancel₀ hb1_ne
      have hexpand : (P₂ : ℤ) ^ 2 - (d : ℤ) * (Q₂ : ℤ) ^ 2 =
          (c : ℤ) ^ 2 * ((P₁ : ℤ) ^ 2 - (d : ℤ) * (Q₁ : ℤ) ^ 2) +
          2 * (c : ℤ) * ((P₁ : ℤ) * (P₀ : ℤ) - (d : ℤ) * (Q₁ : ℤ) * (Q₀ : ℤ)) +
          ((P₀ : ℤ) ^ 2 - (d : ℤ) * (Q₀ : ℤ) ^ 2) := by rw [hP₂_z, hQ₂_z]; ring
      rw [hexpand, ih1, ih2, ih0]
      have hpow1 : (-1 : ℤ) ^ (n + 2) = -((-1 : ℤ) ^ (n + 1)) := by ring
      have hpow0 : (-1 : ℤ) ^ n = -((-1 : ℤ) ^ (n + 1)) := by
        rw [pow_succ (-1 : ℤ) n]; ring
      rw [hpow1, hpow0]
      have hlhs : ((cfPair d (n + 1)).2 : ℤ) *
          ((c : ℤ) ^ 2 * ((-1 : ℤ) ^ (n + 1) * ((cfPair d (n + 1)).2 : ℤ)) +
            2 * (c : ℤ) * (-((-1 : ℤ) ^ (n + 1)) * ((cfPair d (n + 1)).1 : ℤ)) +
            -((-1 : ℤ) ^ (n + 1)) * ((cfPair d n).2 : ℤ)) =
          (-1 : ℤ) ^ (n + 1) * (((c : ℤ) * ((cfPair d (n + 1)).2 : ℤ)) ^ 2 -
            2 * ((cfPair d (n + 1)).1 : ℤ) * ((c : ℤ) * ((cfPair d (n + 1)).2 : ℤ)) -
            ((cfPair d n).2 : ℤ) * ((cfPair d (n + 1)).2 : ℤ)) := by ring
      have hrhs : ((cfPair d (n + 1)).2 : ℤ) *
          (-((-1 : ℤ) ^ (n + 1)) * ((cfPair d (n + 2)).2 : ℤ)) =
          -((-1 : ℤ) ^ (n + 1)) *
            (((cfPair d (n + 1)).2 : ℤ) * ((cfPair d (n + 2)).2 : ℤ)) := by ring
      rw [hlhs, hrhs, hmul0_z, hmul1_z, ← hadd_z]
      ring
    · rw [hP₂_z, hQ₂_z]
      have hstep : ((c : ℤ) * (P₁ : ℤ) + (P₀ : ℤ)) * (P₁ : ℤ) -
          (d : ℤ) * ((c : ℤ) * (Q₁ : ℤ) + (Q₀ : ℤ)) * (Q₁ : ℤ) =
          (c : ℤ) * ((P₁ : ℤ) ^ 2 - (d : ℤ) * (Q₁ : ℤ) ^ 2) +
          ((P₁ : ℤ) * (P₀ : ℤ) - (d : ℤ) * (Q₁ : ℤ) * (Q₀ : ℤ)) := by ring
      rw [hstep, ih1, ih2, ha₂, pow_succ (-1 : ℤ) n]
      ring
    · rw [hP₂_z, hQ₂_z, pow_succ (-1 : ℤ) (n + 1)]
      linear_combination -ih3

/-- Pell-type identity for the `k`-th convergent `(p_k, q_k)`:
`p_k ^ 2 - d * q_k ^ 2 = (-1) ^ (k + 1) * b_{k + 1}`. -/
theorem cfP_sq_sub_mul_cfQ_sq (k : ℕ) :
    (cfP d k : ℤ) ^ 2 - (d : ℤ) * (cfQ d k : ℤ) ^ 2 =
      (-1 : ℤ) ^ (k + 1) * ((cfPair d (k + 1)).2 : ℤ) :=
  (cfConvAux_invariants hd hns k).2.1

private lemma cfConvAux_step_linear (n : ℕ) :
    let P₀ := (cfConvAux d n).1
    let Q₀ := (cfConvAux d n).2
    let P₁ := (cfConvAux d (n + 1)).1
    let Q₁ := (cfConvAux d (n + 1)).2
    ((P₁ : ℤ) * ((cfPair d n).2 : ℤ) =
        (d : ℤ) * (Q₀ : ℤ) + ((cfPair d (n + 1)).1 : ℤ) * (P₀ : ℤ)) ∧
      ((Q₁ : ℤ) * ((cfPair d n).2 : ℤ) =
        (P₀ : ℤ) + ((cfPair d (n + 1)).1 : ℤ) * (Q₀ : ℤ)) := by
  obtain ⟨h0, -, h2, h3⟩ := cfConvAux_invariants hd hns n
  dsimp only at h0 h2 h3 ⊢
  set P₀ := (cfConvAux d n).1
  set Q₀ := (cfConvAux d n).2
  set P₁ := (cfConvAux d (n + 1)).1
  set Q₁ := (cfConvAux d (n + 1)).2
  have hsign_ne : (-1 : ℤ) ^ n ≠ 0 := pow_ne_zero n (by decide)
  have hpow : (-1 : ℤ) ^ (n + 1) = -((-1 : ℤ) ^ n) := by ring
  rw [hpow] at h3
  constructor
  · apply mul_left_cancel₀ hsign_ne
    have hzero : (P₁ : ℤ) * ((P₀ : ℤ) ^ 2 - (d : ℤ) * (Q₀ : ℤ) ^ 2) -
        (P₀ : ℤ) * ((P₁ : ℤ) * (P₀ : ℤ) - (d : ℤ) * (Q₁ : ℤ) * (Q₀ : ℤ)) +
        (d : ℤ) * (Q₀ : ℤ) * ((P₁ : ℤ) * (Q₀ : ℤ) - (Q₁ : ℤ) * (P₀ : ℤ)) = 0 := by ring
    rw [h0, h2, h3] at hzero
    linear_combination hzero
  · apply mul_left_cancel₀ hsign_ne
    have hzero : (Q₁ : ℤ) * ((P₀ : ℤ) ^ 2 - (d : ℤ) * (Q₀ : ℤ) ^ 2) -
        (Q₀ : ℤ) * ((P₁ : ℤ) * (P₀ : ℤ) - (d : ℤ) * (Q₁ : ℤ) * (Q₀ : ℤ)) +
        (P₀ : ℤ) * ((P₁ : ℤ) * (Q₀ : ℤ) - (Q₁ : ℤ) * (P₀ : ℤ)) = 0 := by ring
    rw [h0, h2, h3] at hzero
    linear_combination hzero

private lemma cfZeta_pos (i : ℕ) : 0 < cfZeta d i := by
  rw [cfZeta]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hb_pos : (0 : ℝ) < ((cfPair d i).2 : ℝ) := by
    exact_mod_cast (cfPair_isReduced hd hns i).2.2.1
  positivity

private lemma cfConvAux_sub_mul_sqrt (n : ℕ) :
    ((cfConvAux d n).1 : ℝ) - ((cfConvAux d n).2 : ℝ) * Real.sqrt (d : ℝ) =
      (-1 : ℝ) ^ n / ∏ i ∈ Finset.Icc 1 n, cfZeta d i := by
  induction n with
  | zero => simp [cfConvAux]
  | succ n ih =>
    obtain ⟨hlinP, hlinQ⟩ := cfConvAux_step_linear hd hns n
    obtain ⟨-, hmul_b, ha1sq, hb0_pos⟩ := cfPair_step_rel hd hns n
    have hb0_r_pos : (0 : ℝ) < ((cfPair d n).2 : ℝ) := by exact_mod_cast hb0_pos
    have hb1_r_pos : (0 : ℝ) < ((cfPair d (n + 1)).2 : ℝ) := by
      exact_mod_cast (cfPair_isReduced hd hns (n + 1)).2.2.1
    have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have hdsq : (Real.sqrt (d : ℝ)) ^ 2 = (d : ℝ) := Real.sq_sqrt hd_nonneg
    have hlinP_r : ((cfConvAux d (n + 1)).1 : ℝ) * ((cfPair d n).2 : ℝ) =
        (d : ℝ) * ((cfConvAux d n).2 : ℝ) +
          ((cfPair d (n + 1)).1 : ℝ) * ((cfConvAux d n).1 : ℝ) := by exact_mod_cast hlinP
    have hlinQ_r : ((cfConvAux d (n + 1)).2 : ℝ) * ((cfPair d n).2 : ℝ) =
        ((cfConvAux d n).1 : ℝ) +
          ((cfPair d (n + 1)).1 : ℝ) * ((cfConvAux d n).2 : ℝ) := by exact_mod_cast hlinQ
    have hmul_b_r : ((cfPair d n).2 : ℝ) * ((cfPair d (n + 1)).2 : ℝ) =
        (d : ℝ) - ((cfPair d (n + 1)).1 : ℝ) ^ 2 := by
      have h' : (((cfPair d n).2 * (cfPair d (n + 1)).2 : ℕ) : ℝ) =
          ((d - (cfPair d (n + 1)).1 ^ 2 : ℕ) : ℝ) := by exact_mod_cast hmul_b
      rw [Nat.cast_sub ha1sq.le] at h'
      push_cast at h'
      exact h'
    have hzeta_ne : cfZeta d (n + 1) ≠ 0 := (cfZeta_pos hd hns (n + 1)).ne'
    have hstep_r :
        (((cfConvAux d (n + 1)).1 : ℝ) - ((cfConvAux d (n + 1)).2 : ℝ) * Real.sqrt (d : ℝ)) *
          cfZeta d (n + 1) =
        -(((cfConvAux d n).1 : ℝ) - ((cfConvAux d n).2 : ℝ) * Real.sqrt (d : ℝ)) := by
      rw [cfZeta]
      have hb0_ne : ((cfPair d n).2 : ℝ) ≠ 0 := hb0_r_pos.ne'
      have hb1_ne : ((cfPair d (n + 1)).2 : ℝ) ≠ 0 := hb1_r_pos.ne'
      apply mul_left_cancel₀ hb0_ne
      apply mul_right_cancel₀ hb1_ne
      have h1 : ((cfPair d n).2 : ℝ) *
          ((((cfConvAux d (n + 1)).1 : ℝ) - ((cfConvAux d (n + 1)).2 : ℝ) * Real.sqrt (d : ℝ)) *
            ((Real.sqrt (d : ℝ) + ((cfPair d (n + 1)).1 : ℝ)) / ((cfPair d (n + 1)).2 : ℝ))) *
          ((cfPair d (n + 1)).2 : ℝ) =
          (((cfConvAux d (n + 1)).1 : ℝ) * ((cfPair d n).2 : ℝ) -
            ((cfConvAux d (n + 1)).2 : ℝ) * ((cfPair d n).2 : ℝ) * Real.sqrt (d : ℝ)) *
            (Real.sqrt (d : ℝ) + ((cfPair d (n + 1)).1 : ℝ)) := by
        field_simp [hb1_ne]
      have hrhs : ((cfPair d n).2 : ℝ) *
          -(((cfConvAux d n).1 : ℝ) - ((cfConvAux d n).2 : ℝ) * Real.sqrt (d : ℝ)) *
            ((cfPair d (n + 1)).2 : ℝ) =
          -(((cfConvAux d n).1 : ℝ) - ((cfConvAux d n).2 : ℝ) * Real.sqrt (d : ℝ)) *
            (((cfPair d n).2 : ℝ) * ((cfPair d (n + 1)).2 : ℝ)) := by ring
      rw [h1, hlinP_r, hlinQ_r, hrhs, hmul_b_r]
      linear_combination
        -(((cfConvAux d n).1 : ℝ) +
          ((cfPair d (n + 1)).1 : ℝ) * ((cfConvAux d n).2 : ℝ)) * hdsq
    have hsplit : ∏ i ∈ Finset.Icc 1 (n + 1), cfZeta d i =
        (∏ i ∈ Finset.Icc 1 n, cfZeta d i) * cfZeta d (n + 1) :=
      Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1) _
    have hprod_ne : ∏ i ∈ Finset.Icc 1 n, cfZeta d i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ (cfZeta_pos hd hns i).ne'
    rw [hsplit, eq_div_iff (mul_ne_zero hprod_ne hzeta_ne), ← mul_assoc,
      mul_comm (((cfConvAux d (n + 1)).1 : ℝ) - ((cfConvAux d (n + 1)).2 : ℝ) * Real.sqrt (d : ℝ)),
      mul_assoc, hstep_r, ih]
    field_simp [hprod_ne]
    rw [pow_succ (-1 : ℝ) n]
    ring

/-- Convergent approximation error formula:
`p_k - q_k * √d = (-1) ^ (k + 1) / ∏_{i = 1}^{k + 1} ζ_i`. -/
theorem cfP_sub_cfQ_mul_sqrt (k : ℕ) :
    (cfP d k : ℝ) - (cfQ d k : ℝ) * Real.sqrt (d : ℝ) =
      (-1 : ℝ) ^ (k + 1) / ∏ i ∈ Finset.Icc 1 (k + 1), cfZeta d i :=
  cfConvAux_sub_mul_sqrt hd hns (k + 1)

/-- At `k = cfPeriod d - 1`, the convergent satisfies
`p_{ℓ - 1} ^ 2 - d * q_{ℓ - 1} ^ 2 = (-1) ^ ℓ`. -/
theorem cfP_sq_sub_mul_cfQ_sq_period :
    (cfP d (cfPeriod d - 1) : ℤ) ^ 2 - (d : ℤ) * (cfQ d (cfPeriod d - 1) : ℤ) ^ 2 =
      (-1 : ℤ) ^ cfPeriod d := by
  have h1 := cfP_sq_sub_mul_cfQ_sq hd hns (cfPeriod d - 1)
  rw [Nat.sub_add_cancel (one_le_cfPeriod hd hns), cfPair_cfPeriod hd hns] at h1
  simpa using h1

/-- At `k = cfPeriod d - 1`, `p_{ℓ - 1} + q_{ℓ - 1} * √d = ∏_{i = 1}^ℓ ζ_i`. -/
theorem cfP_add_cfQ_mul_sqrt_period :
    (cfP d (cfPeriod d - 1) : ℝ) + (cfQ d (cfPeriod d - 1) : ℝ) * Real.sqrt (d : ℝ) =
      ∏ i ∈ Finset.Icc 1 (cfPeriod d), cfZeta d i := by
  set ℓ := cfPeriod d
  have hℓ : 1 ≤ ℓ := one_le_cfPeriod hd hns
  have hsub := cfP_sub_cfQ_mul_sqrt hd hns (ℓ - 1)
  rw [Nat.sub_add_cancel hℓ] at hsub
  have hnorm : ((cfP d (ℓ - 1) : ℝ) + (cfQ d (ℓ - 1) : ℝ) * Real.sqrt (d : ℝ)) *
      ((cfP d (ℓ - 1) : ℝ) - (cfQ d (ℓ - 1) : ℝ) * Real.sqrt (d : ℝ)) = (-1 : ℝ) ^ ℓ := by
    have hnorm_r : (cfP d (ℓ - 1) : ℝ) ^ 2 - (d : ℝ) * (cfQ d (ℓ - 1) : ℝ) ^ 2 =
        (-1 : ℝ) ^ ℓ := by
      exact_mod_cast cfP_sq_sub_mul_cfQ_sq_period hd hns
    have hdsq : (Real.sqrt (d : ℝ)) ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
    linear_combination hnorm_r - (cfQ d (ℓ - 1) : ℝ) ^ 2 * hdsq
  have hsign_ne : (-1 : ℝ) ^ ℓ ≠ 0 := pow_ne_zero ℓ (by norm_num)
  have hprod_ne : ∏ i ∈ Finset.Icc 1 ℓ, cfZeta d i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ (cfZeta_pos hd hns i).ne'
  rw [hsub] at hnorm
  apply mul_right_cancel₀ hsign_ne
  calc
    ((cfP d (ℓ - 1) : ℝ) + (cfQ d (ℓ - 1) : ℝ) * Real.sqrt (d : ℝ)) * (-1 : ℝ) ^ ℓ
      = (((cfP d (ℓ - 1) : ℝ) + (cfQ d (ℓ - 1) : ℝ) * Real.sqrt (d : ℝ)) *
          ((-1 : ℝ) ^ ℓ / ∏ i ∈ Finset.Icc 1 ℓ, cfZeta d i)) *
          ∏ i ∈ Finset.Icc 1 ℓ, cfZeta d i := by field_simp [hprod_ne]
    _ = (∏ i ∈ Finset.Icc 1 ℓ, cfZeta d i) * (-1 : ℝ) ^ ℓ := by rw [hnorm]; ring

private lemma one_le_cfP_and_cfQ (k : ℕ) : 1 ≤ cfP d k ∧ 1 ≤ cfQ d k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · exact ⟨one_le_sqrt_of_two_le hd, le_rfl⟩
    · have hq1 : 1 ≤ cfQuot d 1 := (cfStep_aux hns (cfPair_isReduced hd hns 1)).1
      rw [cfP_one, cfQ_one]
      exact ⟨by nlinarith [one_le_sqrt_of_two_le hd], hq1⟩
    · have ih1 := ih (k + 1) (by omega)
      have hq : 1 ≤ cfQuot d (k + 2) :=
        (cfStep_aux hns (cfPair_isReduced hd hns (k + 2))).1
      rw [cfP_add_two, cfQ_add_two]
      exact ⟨by nlinarith, by nlinarith⟩

/-! ### Elementary bound on the fundamental Pell unit -/

/-- Squaring `u₀ = ∏_{i = 1}^ℓ ζ_i` produces a nontrivial positive-norm Pell unit, yielding
`pellEps d ≤ (∏_{i = 1}^ℓ ζ_i) ^ 2`. -/
theorem pellEps_le_sq_prod_cfZeta :
    pellEps d ≤ (∏ i ∈ Finset.Icc 1 (cfPeriod d), cfZeta d i) ^ 2 := by
  set ℓ := cfPeriod d
  set p := cfP d (ℓ - 1)
  set q := cfQ d (ℓ - 1)
  obtain ⟨hp1, hq1⟩ := one_le_cfP_and_cfQ hd hns (ℓ - 1)
  set x' : ℤ := (p : ℤ) ^ 2 + (d : ℤ) * (q : ℤ) ^ 2
  set y' : ℤ := 2 * (p : ℤ) * (q : ℤ)
  have hsol : x' ^ 2 - (d : ℤ) * y' ^ 2 = 1 := by
    have hsq_eq : x' ^ 2 - (d : ℤ) * y' ^ 2 =
        ((p : ℤ) ^ 2 - (d : ℤ) * (q : ℤ) ^ 2) ^ 2 := by dsimp only [x', y']; ring
    rw [hsq_eq, cfP_sq_sub_mul_cfQ_sq_period hd hns, ← pow_mul, mul_comm, pow_mul]; simp
  have hx'1 : 1 < x' := by
    have hpz : (1 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp1
    have hqz : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq1
    have hdz : (2 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
    dsimp only [x']; nlinarith
  let sol : Pell.Solution₁ (d : ℤ) := Pell.Solution₁.mk x' y' hsol
  obtain ⟨n, hn⟩ := (isFundamental_pellFund hd hns).eq_pow_of_nonneg (a := sol)
    (show 0 < sol.x from by simp only [sol, Pell.Solution₁.x_mk]; omega)
    (show 0 ≤ sol.y from by simp only [sol, Pell.Solution₁.y_mk]; dsimp only [y']; positivity)
  have hn1 : 1 ≤ n := by
    by_contra hn0
    rw [show n = 0 by omega, pow_zero] at hn
    have hx_eq : sol.x = (1 : Pell.Solution₁ (d : ℤ)).x := congrArg Pell.Solution₁.x hn
    change x' = 1 at hx_eq; omega
  have hpow_eq : (pellEps d) ^ n = (x' : ℝ) + (y' : ℝ) * Real.sqrt (d : ℝ) := by
    have hx_r : (pellX d n : ℝ) = (x' : ℝ) := by
      exact_mod_cast (by rw [pellX_cast hd hns n, ← hn]; rfl : (pellX d n : ℤ) = x')
    have hy_r : (pellY d n : ℝ) = (y' : ℝ) := by
      exact_mod_cast (by rw [pellY_cast hd hns n, ← hn]; rfl : (pellY d n : ℤ) = y')
    rw [pellEps_pow_eq hd hns n, hx_r, hy_r]
  have heps_le : pellEps d ≤ (pellEps d) ^ n := by
    simpa only [pow_one] using pow_le_pow_right₀ (pellEps_gt_one hd hns).le hn1
  have hsq_u : (x' : ℝ) + (y' : ℝ) * Real.sqrt (d : ℝ) =
      ((p : ℝ) + (q : ℝ) * Real.sqrt (d : ℝ)) ^ 2 := by
    have hdsq : (Real.sqrt (d : ℝ)) ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
    have hx'r : (x' : ℝ) = (p : ℝ) ^ 2 + (d : ℝ) * (q : ℝ) ^ 2 := by simp only [x']; push_cast; ring
    have hy'r : (y' : ℝ) = 2 * (p : ℝ) * (q : ℝ) := by simp only [y']; push_cast; ring
    rw [hx'r, hy'r]; linear_combination -(q : ℝ) ^ 2 * hdsq
  rw [← cfP_add_cfQ_mul_sqrt_period hd hns, ← hsq_u, ← hpow_eq]
  exact heps_le

/-- Grouping the period product by distinct denominators `b_i ∈ {1, ..., ⌊2√d⌋}` yields
`∏_{i = 1}^ℓ ζ_i < ((2 √d) ^ L₀ / L₀!) ^ m₀`, where `m₀ = Nat.sqrt d` and `L₀ = ⌊2 √d⌋`. -/
theorem prod_cfZeta_lt_pow_div_factorial :
    let m₀ := Nat.sqrt d
    let L₀ := Nat.floor (2 * Real.sqrt (d : ℝ))
    ∏ i ∈ Finset.Icc 1 (cfPeriod d), cfZeta d i <
      ((2 * Real.sqrt (d : ℝ)) ^ L₀ / (Nat.factorial L₀ : ℝ)) ^ m₀ := by
  intro m₀ L₀
  set ℓ := cfPeriod d
  have hm_lt_sqrt : (m₀ : ℝ) < Real.sqrt (d : ℝ) := sqrt_lt_real_sqrt hns
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
  have hne : (Finset.Icc 1 ℓ).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, one_le_cfPeriod hd hns⟩⟩
  have hlt_terms : ∀ i ∈ Finset.Icc 1 ℓ,
      0 < cfZeta d i ∧ cfZeta d i < 2 * Real.sqrt (d : ℝ) / ((cfPair d i).2 : ℝ) := by
    intro i _
    have hred := cfPair_isReduced hd hns i
    have hb_pos : (0 : ℝ) < ((cfPair d i).2 : ℝ) := by exact_mod_cast hred.2.2.1
    have ha_lt : ((cfPair d i).1 : ℝ) < Real.sqrt (d : ℝ) :=
      lt_of_le_of_lt (by exact_mod_cast hred.2.1) hm_lt_sqrt
    exact ⟨cfZeta_pos hd hns i, by rw [cfZeta]; exact div_lt_div_of_pos_right (by linarith) hb_pos⟩
  have hprod_lt := Finset.prod_lt_prod_of_nonempty₀ (fun i hi ↦ (hlt_terms i hi).1)
    (fun i hi ↦ (hlt_terms i hi).2) hne
  have hmaps : ∀ i ∈ Finset.Icc 1 ℓ, (cfPair d i).2 ∈ Finset.Icc 1 L₀ := by
    intro i _
    have hred := cfPair_isReduced hd hns i
    have hb_le : (cfPair d i).2 ≤ 2 * m₀ := by
      have := hred.2.1; have := hred.2.2.2.2.2; omega
    have hb_le_r : ((cfPair d i).2 : ℝ) ≤ 2 * Real.sqrt (d : ℝ) := by
      linarith [show ((cfPair d i).2 : ℝ) ≤ 2 * (m₀ : ℝ) from by exact_mod_cast hb_le]
    exact Finset.mem_Icc.mpr ⟨hred.2.2.1, Nat.le_floor hb_le_r⟩
  have hgroup :
      ∏ i ∈ Finset.Icc 1 ℓ, (2 * Real.sqrt (d : ℝ) / ((cfPair d i).2 : ℝ)) =
        ∏ Q ∈ Finset.Icc 1 L₀,
          (2 * Real.sqrt (d : ℝ) / (Q : ℝ)) ^
            ((Finset.Icc 1 ℓ).filter (fun i ↦ (cfPair d i).2 = Q)).card := by
    rw [← Finset.prod_fiberwise_of_maps_to' hmaps (fun Q ↦ 2 * Real.sqrt (d : ℝ) / (Q : ℝ))]
    refine Finset.prod_congr rfl fun Q _ ↦ ?_
    rw [Finset.prod_const]
  have hfiber_card : ∀ Q : ℕ,
      ((Finset.Icc 1 ℓ).filter (fun i ↦ (cfPair d i).2 = Q)).card ≤ m₀ := by
    intro Q
    rw [← show (Finset.Icc 1 m₀).card = m₀ by rw [Nat.card_Icc]; omega]
    refine Finset.card_le_card_of_injOn (fun i ↦ (cfPair d i).1) ?_ ?_
    · intro i hi
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hi
      have hred := cfPair_isReduced hd hns i
      exact Finset.mem_Icc.mpr ⟨hred.1, hred.2.1⟩
    · intro i hi j hj heq
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hi hj
      exact cfPair_injOn hd hns hi.1 hj.1 (Prod.ext heq (hi.2.trans hj.2.symm))
  have hpow_le :
      ∏ Q ∈ Finset.Icc 1 L₀,
          (2 * Real.sqrt (d : ℝ) / (Q : ℝ)) ^
            ((Finset.Icc 1 ℓ).filter (fun i ↦ (cfPair d i).2 = Q)).card ≤
        ∏ Q ∈ Finset.Icc 1 L₀, (2 * Real.sqrt (d : ℝ) / (Q : ℝ)) ^ m₀ := by
    refine Finset.prod_le_prod₀ (fun Q _ ↦ by positivity) fun Q hQ ↦ ?_
    simp only [Finset.mem_Icc] at hQ
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ.1
    have hQ_le : (Q : ℝ) ≤ 2 * Real.sqrt (d : ℝ) :=
      (by exact_mod_cast hQ.2 : (Q : ℝ) ≤ (L₀ : ℝ)).trans (Nat.floor_le (by positivity))
    exact pow_le_pow_right₀ ((one_le_div hQ_pos).mpr hQ_le) (hfiber_card Q)
  have hprod_eq :
      ∏ Q ∈ Finset.Icc 1 L₀, (2 * Real.sqrt (d : ℝ) / (Q : ℝ)) ^ m₀ =
        ((2 * Real.sqrt (d : ℝ)) ^ L₀ / (Nat.factorial L₀ : ℝ)) ^ m₀ := by
    have hpow_comm :=
      Finset.prod_pow (Finset.Icc 1 L₀) m₀ (fun Q : ℕ ↦ 2 * Real.sqrt (d : ℝ) / (Q : ℝ))
    rw [hpow_comm, Finset.prod_div_distrib, Finset.prod_const]
    have hcard_L : (Finset.Icc 1 L₀).card = L₀ := by rw [Nat.card_Icc]; omega
    have hfac : (∏ Q ∈ Finset.Icc 1 L₀, (Q : ℝ)) = (Nat.factorial L₀ : ℝ) := by
      rw [← Nat.cast_prod, prod_Icc_one_nat]
    rw [hcard_L, hfac]
  exact hprod_lt.trans_le (hgroup.symm ▸ hpow_le.trans_eq hprod_eq)

/-- Period product bound `∏_{i = 1}^ℓ ζ_i < Real.exp (2 * d)` for nonsquare `d ≥ 2`. -/
theorem prod_cfZeta_lt_exp_two_mul :
    ∏ i ∈ Finset.Icc 1 (cfPeriod d), cfZeta d i < Real.exp (2 * (d : ℝ)) := by
  set m₀ := Nat.sqrt d
  set θ := Real.sqrt (d : ℝ)
  set L₀ := Nat.floor (2 * θ)
  have hm1 : 1 ≤ m₀ := one_le_sqrt_of_two_le hd
  have hm_lt : (m₀ : ℝ) < θ := sqrt_lt_real_sqrt hns
  have hθ_pos : 0 < θ := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
  have hterm_lt : (2 * θ) ^ L₀ / (Nat.factorial L₀ : ℝ) < Real.exp (2 * θ) := by
    have hexp := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 2 * θ) (L₀ + 2)
    rw [Finset.sum_range_succ] at hexp
    have hsingle : (2 * θ) ^ L₀ / (Nat.factorial L₀ : ℝ) ≤
        ∑ i ∈ Finset.range (L₀ + 1), (2 * θ) ^ i / (Nat.factorial i : ℝ) :=
      Finset.single_le_sum (f := fun i : ℕ ↦ (2 * θ) ^ i / (Nat.factorial i : ℝ))
        (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self L₀))
    have hpos_next : 0 < (2 * θ) ^ (L₀ + 1) / (Nat.factorial (L₀ + 1) : ℝ) := by positivity
    linarith
  have hpow_lt : ((2 * θ) ^ L₀ / (Nat.factorial L₀ : ℝ)) ^ m₀ < (Real.exp (2 * θ)) ^ m₀ :=
    pow_lt_pow_left₀ hterm_lt (by positivity) (by omega)
  have hexp_eq : (Real.exp (2 * θ)) ^ m₀ = Real.exp ((m₀ : ℝ) * (2 * θ)) :=
    (Real.exp_nat_mul (2 * θ) m₀).symm
  have hexp_lt : Real.exp ((m₀ : ℝ) * (2 * θ)) < Real.exp (2 * (d : ℝ)) := by
    refine Real.exp_lt_exp.mpr ?_
    have hdsq : θ * θ = (d : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg d)
    nlinarith
  exact (prod_cfZeta_lt_pow_div_factorial hd hns).trans (hpow_lt.trans (hexp_eq ▸ hexp_lt))

/-- Proposition `\label{prop:elementary}` (first bound): for nonsquare `d ≥ 2`,
`pellEps d < Real.exp (4 * d)`. -/
theorem pellEps_lt_exp_four_mul : pellEps d < Real.exp (4 * (d : ℝ)) := by
  have hprod := prod_cfZeta_lt_exp_two_mul hd hns
  have hprod_pos : 0 < ∏ i ∈ Finset.Icc 1 (cfPeriod d), cfZeta d i :=
    Finset.prod_pos fun i _ ↦ cfZeta_pos hd hns i
  have hsq : (∏ i ∈ Finset.Icc 1 (cfPeriod d), cfZeta d i) ^ 2 < (Real.exp (2 * (d : ℝ))) ^ 2 :=
    pow_lt_pow_left₀ hprod hprod_pos.le (by decide)
  have hexp : (Real.exp (2 * (d : ℝ))) ^ 2 = Real.exp (4 * (d : ℝ)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  exact (pellEps_le_sq_prod_cfZeta hd hns).trans_lt (hexp ▸ hsq)

end Convergents

private lemma exp_four_lt_sixty_four : Real.exp 4 < 64 := by
  have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  rw [show Real.exp 4 = (Real.exp 1) ^ 4 by simp [← Real.exp_nat_mul]]
  exact lt_trans (pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by decide)) (by norm_num)

/-- Proposition `\label{prop:elementary}` (second bound): for nonsquare `d ≥ 2`,
`pellEps d < (64 : ℝ) ^ d`. -/
theorem pellEps_lt_sixty_four_pow {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    pellEps d < (64 : ℝ) ^ d := by
  have hexp : Real.exp (4 * (d : ℝ)) = (Real.exp 4) ^ d := by
    simpa [mul_comm] using Real.exp_nat_mul (4 : ℝ) d
  have hpow : (Real.exp 4) ^ d < (64 : ℝ) ^ d :=
    pow_lt_pow_left₀ exp_four_lt_sixty_four (Real.exp_pos 4).le (by omega)
  exact (pellEps_lt_exp_four_mul hd hns).trans (hexp ▸ hpow)

/-- Elementary upper bound on the fundamental `x`-coordinate: for nonsquare `d ≥ 2`,
`pellX d 1 < 64 ^ d`. -/
theorem pellX_one_lt_sixty_four_pow {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    pellX d 1 < 64 ^ d := by
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
  have hy_pos : (0 : ℝ) < (pellY d 1 : ℝ) := by exact_mod_cast one_le_pellY_one hd hns
  have hx_lt_eps : (pellX d 1 : ℝ) < pellEps d := by rw [pellEps_def]; nlinarith
  exact_mod_cast show (pellX d 1 : ℝ) < ((64 ^ d : ℕ) : ℝ) by
    push_cast; exact hx_lt_eps.trans (pellEps_lt_sixty_four_pow hd hns)

/-! ### Elementary parameter validity -/

/-- Elementary box parameter `K = 64 ^ d` strictly exceeds `pellX d 1` for nonsquare `d ≥ 2`. -/
theorem elemParam_K_gt {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) : pellX d 1 < 64 ^ d :=
  pellX_one_lt_sixty_four_pow hd hns

/-- Elementary box parameter `K = 64 ^ d` satisfies `4096 ≤ K`, `64 ≤ K`, and `d ≤ K` for all
`d ≥ 2`. -/
theorem elemParam_K_ge {d : ℕ} (hd : 2 ≤ d) :
    4096 ≤ 64 ^ d ∧ 64 ≤ 64 ^ d ∧ d ≤ 64 ^ d := by
  have h4096 : 4096 ≤ 64 ^ d :=
    (show 4096 = 64 ^ 2 by norm_num).le.trans (Nat.pow_le_pow_right (by decide) hd)
  exact ⟨h4096, le_trans (by decide) h4096,
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) d)⟩

/-- Elementary squared-program width `w = 26 * d` satisfies `d ^ 2 * (64 ^ d) ^ 4 ≤ 2 ^ w` and
`d ≤ w` for every `d : ℕ`. -/
theorem elemParam_sq_w_valid (d : ℕ) :
    d ^ 2 * (64 ^ d) ^ 4 ≤ 2 ^ (26 * d) ∧ d ≤ 26 * d := by
  have hd2 : d ^ 2 ≤ 2 ^ (2 * d) :=
    (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2).trans_eq (by rw [← Nat.pow_mul, mul_comm])
  have h64 : (64 ^ d) ^ 4 = 2 ^ (24 * d) := by
    rw [show 64 = 2 ^ 6 by norm_num, ← Nat.pow_mul, ← Nat.pow_mul]; congr 1; ring
  have hle : d ^ 2 * (64 ^ d) ^ 4 ≤ 2 ^ (26 * d) :=
    (by rw [h64]; gcongr : d ^ 2 * (64 ^ d) ^ 4 ≤ 2 ^ (2 * d) * 2 ^ (24 * d)).trans_eq
      (by rw [← Nat.pow_add]; congr 1; ring)
  exact ⟨hle, by omega⟩

/-! ### Hua parameter validity -/

/-- The integer root-parameter upper bound `r = ⌊4 ^ d / C(2d, d)⌋` for `√d`. -/
def huaRootParam (d : ℕ) : ℕ := 4 ^ d / Nat.choose (2 * d) d

/-- Definitional expansion of `huaRootParam`. -/
theorem huaRootParam_def (d : ℕ) : huaRootParam d = 4 ^ d / Nat.choose (2 * d) d := rfl

/-- Hua's box-size parameter `K = (32 * d) ^ huaRootParam d`. -/
def huaBoxParam (d : ℕ) : ℕ := (32 * d) ^ huaRootParam d

/-- Definitional expansion of `huaBoxParam`. -/
theorem huaBoxParam_def (d : ℕ) : huaBoxParam d = (32 * d) ^ huaRootParam d := rfl

private lemma four_mul_exp_two_lt_thirty_two : 4 * Real.exp 2 < 32 := by
  have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  rw [show Real.exp 2 = (Real.exp 1) ^ 2 by simp [← Real.exp_nat_mul]]
  have hsq : (Real.exp 1) ^ 2 < 2.72 ^ 2 := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by decide)
  linarith [show (4 : ℝ) * 2.72 ^ 2 < 32 by norm_num]

/-- Hua's box-size parameter `K = (32 * d) ^ huaRootParam d` strictly exceeds `pellX d 1` for
every nonsquare `d ≥ 2`. -/
theorem huaParam_K_gt {d : ℕ} (hd : 2 ≤ d) (hns : ¬ IsSquare d) :
    pellX d 1 < huaBoxParam d := by
  have hhua := (isFundamental_pellFund hd hns).x_lt_hua
  have hx_eq : ((pellFund d).x : ℝ) = (pellX d 1 : ℝ) := by
    have hcast := pellX_cast hd hns 1
    rw [pow_one] at hcast; exact_mod_cast hcast.symm
  rw [hx_eq] at hhua; push_cast at hhua
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hbase_lt : 4 * Real.exp 2 * (d : ℝ) < 32 * (d : ℝ) := by
    have h32 := four_mul_exp_two_lt_thirty_two; nlinarith
  have hbase_step := Real.rpow_lt_rpow (by positivity) hbase_lt hsqrt_pos
  have h32d_gt1 : 1 < 32 * (d : ℝ) := by linarith [show (2 : ℝ) ≤ (d : ℝ) from by exact_mod_cast hd]
  have hexp_step := Real.rpow_lt_rpow_of_exponent_lt h32d_gt1 (rootParameter_bounds hd).1
  have hrpow_cast : (32 * (d : ℝ)) ^ (huaRootParam d : ℝ) = ((huaBoxParam d : ℕ) : ℝ) := by
    rw [Real.rpow_natCast, huaBoxParam]; push_cast; rfl
  exact_mod_cast hhua.trans (hbase_step.trans (hexp_step.trans_eq hrpow_cast))

/-- Hua's box-size parameter `K = (32 * d) ^ huaRootParam d` satisfies `4096 ≤ K`, `64 ≤ K`, and
`d ≤ K` for all `d ≥ 2`. -/
theorem huaParam_K_ge {d : ℕ} (hd : 2 ≤ d) :
    4096 ≤ huaBoxParam d ∧ 64 ≤ huaBoxParam d ∧ d ≤ huaBoxParam d := by
  have hr2 : 2 ≤ huaRootParam d := two_le_rootParameter hd
  have h4096 : 4096 ≤ huaBoxParam d :=
    (show 4096 = 64 ^ 2 by norm_num).le.trans <|
      (Nat.pow_le_pow_left (by omega : 64 ≤ 32 * d) 2).trans
        (Nat.pow_le_pow_right (by omega) hr2)
  have hd_le : d ≤ huaBoxParam d :=
    (by omega : d ≤ 32 * d).trans <| by
      rw [huaBoxParam]
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ huaRootParam d)
  exact ⟨h4096, le_trans (by decide) h4096, hd_le⟩

private lemma one_le_huaRootParam (d : ℕ) : 1 ≤ huaRootParam d := by
  have hle_sum : Nat.choose (2 * d) d ≤ ∑ k ∈ Finset.range (2 * d + 1), Nat.choose (2 * d) k :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  rw [Nat.sum_range_choose (2 * d), show 2 ^ (2 * d) = 4 ^ d by
    rw [Nat.pow_mul, show (2 ^ 2 : ℕ) = 4 by norm_num]] at hle_sum
  exact Nat.div_pos hle_sum (Nat.choose_pos (by omega))

/-- Hua's squared-program width `w = (4 * huaRootParam d + 2) * (d + 5)` satisfies
`d ^ 2 * (huaBoxParam d) ^ 4 ≤ 2 ^ w` and `d ≤ w` for every `d : ℕ`. -/
theorem huaParam_sq_w_valid (d : ℕ) :
    d ^ 2 * (huaBoxParam d) ^ 4 ≤ 2 ^ ((4 * huaRootParam d + 2) * (d + 5)) ∧
      d ≤ (4 * huaRootParam d + 2) * (d + 5) := by
  have h32d_le : 32 * d ≤ 2 ^ (d + 5) := by
    calc 32 * d = 2 ^ 5 * d := by norm_num
      _ ≤ 2 ^ 5 * 2 ^ d := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
      _ = 2 ^ (d + 5) := by rw [← Nat.pow_add]; congr 1; omega
  have hbox_le : d ^ 2 * (huaBoxParam d) ^ 4 ≤ (32 * d) ^ (4 * huaRootParam d + 2) := by
    rw [huaBoxParam, ← Nat.pow_mul, mul_comm (huaRootParam d) 4]
    exact (by gcongr; omega : d ^ 2 * (32 * d) ^ (4 * huaRootParam d) ≤
        (32 * d) ^ 2 * (32 * d) ^ (4 * huaRootParam d)).trans_eq
      (by rw [← Nat.pow_add, add_comm])
  have hpow_le : (32 * d) ^ (4 * huaRootParam d + 2) ≤
      2 ^ ((4 * huaRootParam d + 2) * (d + 5)) :=
    (Nat.pow_le_pow_left h32d_le _).trans_eq (by rw [← Nat.pow_mul, mul_comm])
  exact ⟨hbox_le.trans hpow_le,
    (by omega : d ≤ 2 * (d + 5)).trans (Nat.mul_le_mul_right _ (by omega))⟩

/-- Binary digit-length bound for Hua's box-size parameter:
`bitLen (huaBoxParam d) ≤ huaRootParam d * (bitLen d + 6)`. -/
theorem bitLen_huaBoxParam_le (d : ℕ) :
    SLP.bitLen (huaBoxParam d) ≤ huaRootParam d * (SLP.bitLen d + 6) := by
  have hpow := SLP.bitLen_pow_le (a := 32 * d) (one_le_huaRootParam d)
  have hmul := SLP.bitLen_mul_le 32 d
  rw [show SLP.bitLen 32 = 6 by simpa using SLP.bitLen_two_pow 5, add_comm 6 (SLP.bitLen d)] at hmul
  exact hpow.trans (Nat.mul_le_mul_left (huaRootParam d) hmul)

/-- Real logarithmic binary digit-length bound for Hua's box-size parameter on `d ≥ 2`:
`(bitLen (huaBoxParam d) : ℝ) ≤ 2 * √d * (log₂ (32 * d) + 1)`. -/
theorem bitLen_huaBoxParam_real_le {d : ℕ} (hd : 2 ≤ d) :
    (SLP.bitLen (huaBoxParam d) : ℝ) ≤
      2 * Real.sqrt (d : ℝ) * (Real.logb 2 (32 * (d : ℝ)) + 1) := by
  have hbox_pos : 0 < huaBoxParam d := Nat.pow_pos (by omega : 0 < 32 * d)
  have hbit_eq : SLP.bitLen (huaBoxParam d) = Nat.log 2 (huaBoxParam d) + 1 := by
    simp [SLP.bitLen_def, hbox_pos.ne']
  have hlog_le : (Nat.log 2 (huaBoxParam d) : ℝ) ≤ Real.logb 2 (huaBoxParam d : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast hbox_pos), Real.rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self 2 hbox_pos.ne'
  have hlogb_eq : Real.logb 2 (huaBoxParam d : ℝ) =
      (huaRootParam d : ℝ) * Real.logb 2 (32 * (d : ℝ)) := by
    rw [huaBoxParam]; push_cast; exact Real.logb_pow 2 (32 * (d : ℝ)) (huaRootParam d)
  have hr_ub : (huaRootParam d : ℝ) ≤ 2 * Real.sqrt (d : ℝ) := (rootParameter_bounds hd).2
  have hlogb_nn : 0 ≤ Real.logb 2 (32 * (d : ℝ)) :=
    Real.logb_nonneg (by norm_num) (by linarith [show (2 : ℝ) ≤ (d : ℝ) from by exact_mod_cast hd])
  have h1_le_sqrt : (1 : ℝ) ≤ 2 * Real.sqrt (d : ℝ) := by
    have h1 : (1 : ℝ) < Real.sqrt (d : ℝ) := by
      rw [Real.lt_sqrt (by norm_num)]; linarith [show (2 : ℝ) ≤ (d : ℝ) from by exact_mod_cast hd]
    linarith
  have hcast : (SLP.bitLen (huaBoxParam d) : ℝ) = (Nat.log 2 (huaBoxParam d) : ℝ) + 1 := by
    rw [hbit_eq]; push_cast; rfl
  calc
    (SLP.bitLen (huaBoxParam d) : ℝ)
      = (Nat.log 2 (huaBoxParam d) : ℝ) + 1 := hcast
    _ ≤ (huaRootParam d : ℝ) * Real.logb 2 (32 * (d : ℝ)) + 1 := by linarith [hlog_le, hlogb_eq]
    _ ≤ (2 * Real.sqrt (d : ℝ)) * Real.logb 2 (32 * (d : ℝ)) + 2 * Real.sqrt (d : ℝ) := by gcongr
    _ = 2 * Real.sqrt (d : ℝ) * (Real.logb 2 (32 * (d : ℝ)) + 1) := by ring

end Papers.arxiv_2609_28649
