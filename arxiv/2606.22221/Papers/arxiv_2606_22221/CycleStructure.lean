module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Koshkin, Jaeho Lee, "Panmagic
   permutations and N-ary groups", arXiv:2606.22221, https://arxiv.org/abs/2606.22221, DOI:
   https://doi.org/10.46787/pump.v8i.4862. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Subgroup.NarySubgroup
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.Perm.Sign
public import Papers.arxiv_2606_22221.Affine
public import Papers.arxiv_2606_22221.Permutations
public import Papers.arxiv_2606_22221.PrimeArity
public import TauCeti.GroupTheory.Perm.Partition

import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Panmagic Cycle Types in Prime Dimensions

Formalization of Section 6.2 ("Panmagic cycle types") of Sergiy Koshkin and Jaeho Lee,
"Panmagic permutations and N-ary groups", arXiv:2606.22221, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_22221.affPerm_eq_conj_linPerm`,
  `Papers.arxiv_2606_22221.affPerm_eq_conj_linPerm_nat`,
  `Papers.arxiv_2606_22221.isConj_affPerm_linPerm`,
  `Papers.arxiv_2606_22221.cycleType_affPerm`,
  `Papers.arxiv_2606_22221.fullCycleType_affPerm`:
  conjugacy of affine permutations `affPerm a b` with unit `a - 1` to linear permutations
  `linPerm a` via `shiftPerm`, preserving `cycleType` and `fullCycleType`.
* `Papers.arxiv_2606_22221.IsPanmagicUnit.neg`,
  `Papers.arxiv_2606_22221.fixedPoints_linPerm_eq_singleton`,
  `Papers.arxiv_2606_22221.card_fixedPoints_linPerm`,
  `Papers.arxiv_2606_22221.support_linPerm_eq_erase_zero`:
  negation invariance of panmagic units, uniqueness of the fixed point `0`, and support of
  `linPerm a`.
* `Papers.arxiv_2606_22221.mem_cycleType_linPerm_eq`,
  `Papers.arxiv_2606_22221.cycleType_linPerm`,
  `Papers.arxiv_2606_22221.fullCycleType_linPerm`,
  `Papers.arxiv_2606_22221.cycleType_mem_leftCoset_linPerm_dihedral`,
  `Papers.arxiv_2606_22221.primeCycleTypes`:
  uniform cycle decomposition of `linPerm a` into one fixed point and `(p - 1) / orderOf a`
  cycles of length `orderOf a`, and the two-type bound on `linPerm a * D_p`.
* `Papers.arxiv_2606_22221.orderOf_eq_two_mul_orderOf_sq_of_even`,
  `Papers.arxiv_2606_22221.orderOf_neg_of_odd_orderOf_sq`,
  `Papers.arxiv_2606_22221.orderOf_neg_of_odd_orderOf_sq_prime`,
  `Papers.arxiv_2606_22221.orderOf_neg_eq_iff_even_orderOf_sq`:
  exact relationship between `orderOf a`, `orderOf (-a)`, and `orderOf (a ^ 2)`, together with
  counterexamples in composite and characteristic-`2` dimensions.
* `Papers.arxiv_2606_22221.oneCycle_of_odd`, `Papers.arxiv_2606_22221.oneCycle_of_even`,
  `Papers.arxiv_2606_22221.oneCycle`,
  `Papers.arxiv_2606_22221.not_two_mem_cycleType_of_isPanmagicPerm_of_mem_affine`,
  `Papers.arxiv_2606_22221.not_isSwap_of_isPanmagicPerm_of_mem_affine`:
  one-or-two cycle-type dichotomy on panmagic cosets of `D_p` according to the parity of the
  strict arity `N = orderOf (a ^ 2) + 1`, and absence of transpositions among affine panmagic
  permutations in prime dimensions.
* `Papers.arxiv_2606_22221.sign_flipPerm_of_odd`,
  `Papers.arxiv_2606_22221.cycleType_of_strictlyTernary_panmagicCoset`,
  `Papers.arxiv_2606_22221.four_k_add_one_tfae`,
  `Papers.arxiv_2606_22221.four_k_add_one_tfae_affine`:
  parity of `flipPerm n` for odd `n`, `4`-cycle structure of strictly ternary panmagic cosets,
  and the `p = 4 * k + 1` equivalence for unrestricted and affine panmagic cosets of `D_p`, with
  concrete witnesses at `p = 5` and `p = 7`.

## Source correspondence

* Section 6.2 (affine conjugacy and fixed points): `affPerm_eq_conj_linPerm`,
  `affPerm_eq_conj_linPerm_nat`, `isConj_affPerm_linPerm`, `cycleType_affPerm`,
  `fullCycleType_affPerm`, `IsPanmagicUnit.neg`, `fixedPoints_linPerm_eq_singleton`,
  `card_fixedPoints_linPerm`, `support_linPerm_eq_erase_zero`,
  `affPerm_conj_sign_counterexample_five`.
* Section 6.2, Corollary 4: `mem_cycleType_linPerm_eq`,
  `cycleType_linPerm`, `fullCycleType_linPerm`, `cycleType_mem_leftCoset_linPerm_dihedral`,
  `primeCycleTypes`.
* Section 6.2, Lemma 1: `orderOf_eq_two_mul_orderOf_sq_of_even`,
  `orderOf_neg_of_odd_orderOf_sq`, `orderOf_neg_of_odd_orderOf_sq_prime`,
  `orderOf_neg_eq_iff_even_orderOf_sq`, `ord_neg_counterexample_two`,
  `ord_neg_counterexample_thirtyfive`, `ord_neg_counterexample_ninetyone`.
* Section 6.2, Theorem 6 and transposition remark: `oneCycle_of_odd`,
  `oneCycle_of_even`, `oneCycle`, `not_two_mem_cycleType_of_isPanmagicPerm_of_mem_affine`,
  `not_isSwap_of_isPanmagicPerm_of_mem_affine`.
* Section 6.2, Corollary 5 and dimension `5`/`7` examples:
  `sign_flipPerm_of_odd`, `cycleType_of_strictlyTernary_panmagicCoset`, `four_k_add_one_tfae`,
  `four_k_add_one_tfae_int`, `four_k_add_one_tfae_affine`, `witness_cycleType_five`,
  `witness_cycleType_seven`, `not_exists_same_cycleType_panmagicCoset_seven`.

## Formalization Notes

* In Section 6.2 of `arXiv:2606.22221`, the conjugacy formula for `π_{a,b}` with `a ≠ 1`
  states `σ = κ^{-t} π_a κ^t` with `t ≡ -(a - 1)^{-1} b (mod p)`. Since
  `(κ^{-t} π_a κ^t)(i) = a (i + t) - t = a i + (a - 1) t`, the shift exponent matching `π_{a,b}`
  is `t ≡ +(a - 1)^{-1} b` rather than `-(a - 1)^{-1} b` (`affPerm_eq_conj_linPerm` proves the
  positive-sign identity, and `affPerm_conj_sign_counterexample_five` exhibits `p = 5`, `a = 3`,
  `b = 1`, where `t_paper = 2` yields `affPerm 3 (-1) ≠ affPerm 3 1` while `t = 3` yields
  `affPerm 3 1`). The qualitative conjugacy `IsConj (affPerm a b) (linPerm a)` and all downstream
  cycle-type statements remain unaffected.
* In Section 6.2 of `arXiv:2606.22221`, Lemma 1 is introduced "for any `n`", and its odd-order
  clause asserts that whenever `ord_n(a^2)` is odd, one of `ord_n(a)` and `ord_n(-a)` equals
  `ord_n(a^2)` and the other equals `2 * ord_n(a^2)`. While the even-order clause holds for
  every `n : ℕ` (`orderOf_eq_two_mul_orderOf_sq_of_even`), the odd-order clause requires `-1 ≠ 1`
  and that `1` and `-1` be the only solutions to `x^2 = 1` in `(ZMod n)ˣ`
  (`orderOf_neg_of_odd_orderOf_sq`). Both conditions hold for odd primes
  (`orderOf_neg_of_odd_orderOf_sq_prime`), but fail in general: for `n = 2` (`a = 1`,
  `ord_2(a^2) = 1`, `ord_2(a) = ord_2(-a) = 1`, `ord_neg_counterexample_two`), for `n = 35`
  (`a = 6`, `ord_{35}(a^2) = 1`, `ord_{35}(a) = ord_{35}(-a) = 2`,
  `ord_neg_counterexample_thirtyfive`), and even for a panmagic unit in a Polya dimension at
  `n = 91` (`a = 23`, `IsPanmagicUnit a`, `ord_{91}(a^2) = 3`, `ord_{91}(a) = ord_{91}(-a) = 6`,
  `ord_neg_counterexample_ninetyone`). Because Section 6.2 applies this lemma only for primes
  `p ≥ 5`, all subsequent theorems and corollaries in Section 6.2 remain valid.
-/

public section

namespace Papers.arxiv_2606_22221

open Equiv
open scoped Pointwise

/-! ### 1. Affine conjugacy and fixed points -/

/-- Every affine permutation `affPerm a b` with `IsUnit ((a : ZMod n) - 1)` is conjugate to the
linear permutation `linPerm a` via `shiftPerm n ^ (ZMod.cast t : ℤ)` with
`t = (a - 1)⁻¹ * b`. -/
theorem affPerm_eq_conj_linPerm {n : ℕ} (a : (ZMod n)ˣ) (b : ZMod n)
    (hu : IsUnit ((a : ZMod n) - 1)) :
    let t : ZMod n := ((hu.unit⁻¹ : (ZMod n)ˣ) : ZMod n) * b
    affPerm a b =
      shiftPerm n ^ (-(ZMod.cast t : ℤ)) * linPerm a * shiftPerm n ^ (ZMod.cast t : ℤ) := by
  intro t
  have htu : ((a : ZMod n) - 1) * t = b := by
    have hspec : (hu.unit : ZMod n) = (a : ZMod n) - 1 := hu.unit_spec
    calc
      ((a : ZMod n) - 1) * t = (hu.unit : ZMod n) * (((hu.unit⁻¹ : (ZMod n)ˣ) : ZMod n) * b) := by
        rw [hspec]
      _ = ((hu.unit * hu.unit⁻¹ : (ZMod n)ˣ) : ZMod n) * b := by
        rw [← mul_assoc, Units.val_mul]
      _ = b := by simp
  ext i
  simp only [affPerm_apply, Equiv.Perm.mul_apply, shiftPerm_zpow_apply, linPerm_apply,
    ZMod.intCast_zmod_cast, Int.cast_neg]
  calc
    (a : ZMod n) * i + b = (a : ZMod n) * i + ((a : ZMod n) - 1) * t := by rw [htu]
    _ = (a : ZMod n) * (i + t) + -t := by ring

/-- Natural-exponent conjugacy of `affPerm a b` to `linPerm a` via `shiftPerm n ^ t.val` for
`[NeZero n]`. -/
theorem affPerm_eq_conj_linPerm_nat {n : ℕ} [NeZero n] (a : (ZMod n)ˣ) (b : ZMod n)
    (hu : IsUnit ((a : ZMod n) - 1)) :
    let t : ZMod n := ((hu.unit⁻¹ : (ZMod n)ˣ) : ZMod n) * b
    affPerm a b = (shiftPerm n ^ t.val)⁻¹ * linPerm a * shiftPerm n ^ t.val := by
  intro t
  have hconj := affPerm_eq_conj_linPerm a b hu
  dsimp only at hconj
  rw [hconj]
  have hpow : shiftPerm n ^ (ZMod.cast t : ℤ) = shiftPerm n ^ t.val := by
    ext i
    simp
  have hneg : shiftPerm n ^ (-(ZMod.cast t : ℤ)) = (shiftPerm n ^ t.val)⁻¹ := by
    rw [zpow_neg, hpow]
  rw [hpow, hneg]

/-- Every affine permutation `affPerm a b` with `IsUnit ((a : ZMod n) - 1)` is conjugate to
`linPerm a` in `Equiv.Perm (ZMod n)`. -/
theorem isConj_affPerm_linPerm {n : ℕ} {a : (ZMod n)ˣ} (b : ZMod n)
    (hu : IsUnit ((a : ZMod n) - 1)) : IsConj (affPerm a b) (linPerm a) := by
  let t : ZMod n := ((hu.unit⁻¹ : (ZMod n)ˣ) : ZMod n) * b
  have hconj := affPerm_eq_conj_linPerm a b hu
  dsimp only at hconj
  refine (isConj_iff.mpr ⟨shiftPerm n ^ (-(ZMod.cast t : ℤ)), ?_⟩).symm
  rw [← zpow_neg, neg_neg, ← hconj]

/-- For `[NeZero n]` and `IsUnit ((a : ZMod n) - 1)`, `affPerm a b` and `linPerm a` have the same
`cycleType`. -/
theorem cycleType_affPerm {n : ℕ} [NeZero n] {a : (ZMod n)ˣ} (b : ZMod n)
    (hu : IsUnit ((a : ZMod n) - 1)) : (affPerm a b).cycleType = (linPerm a).cycleType :=
  Equiv.Perm.isConj_iff_cycleType_eq.mp (isConj_affPerm_linPerm b hu)

/-- For `[NeZero n]` and `IsUnit ((a : ZMod n) - 1)`, `affPerm a b` and `linPerm a` have the same
`fullCycleType`. -/
theorem fullCycleType_affPerm {n : ℕ} [NeZero n] {a : (ZMod n)ˣ} (b : ZMod n)
    (hu : IsUnit ((a : ZMod n) - 1)) :
    (affPerm a b).fullCycleType = (linPerm a).fullCycleType :=
  Equiv.Perm.fullCycleType_eq_of_isConj (isConj_affPerm_linPerm b hu)

/-- Negating a panmagic unit yields a panmagic unit. -/
theorem IsPanmagicUnit.neg {n : ℕ} {a : (ZMod n)ˣ} (ha : IsPanmagicUnit a) :
    IsPanmagicUnit (-a) := by
  rw [isPanmagicUnit_iff] at ha ⊢
  have h1 : ((-a : (ZMod n)ˣ) : ZMod n) - 1 = -((a : ZMod n) + 1) := by
    rw [Units.val_neg]
    ring
  have h2 : ((-a : (ZMod n)ˣ) : ZMod n) + 1 = -((a : ZMod n) - 1) := by
    rw [Units.val_neg]
    ring
  rw [h1, h2]
  exact ⟨ha.2.neg, ha.1.neg⟩

/-- If `IsUnit ((a : ZMod n) - 1)`, then `0` is the unique fixed point of `linPerm a`. -/
theorem fixedPoints_linPerm_eq_singleton {n : ℕ} {a : (ZMod n)ˣ}
    (hu : IsUnit ((a : ZMod n) - 1)) : Function.fixedPoints (linPerm a) = {0} := by
  ext x
  simp only [Function.mem_fixedPoints_iff, linPerm_apply, Set.mem_singleton_iff]
  constructor
  · intro hx
    have hmul : (hu.unit : ZMod n) * x = 0 := by
      rw [hu.unit_spec]
      calc
        ((a : ZMod n) - 1) * x = (a : ZMod n) * x - x := by ring
        _ = 0 := sub_eq_zero.mpr hx
    have hmul' := congrArg (fun y ↦ ((hu.unit⁻¹ : (ZMod n)ˣ) : ZMod n) * y) hmul
    rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, mul_zero] at hmul'
    exact hmul'
  · rintro rfl
    exact mul_zero _

/-- For `[NeZero n]` and `IsUnit ((a : ZMod n) - 1)`, `linPerm a` has exactly one fixed point. -/
theorem card_fixedPoints_linPerm {n : ℕ} [NeZero n] {a : (ZMod n)ˣ}
    (hu : IsUnit ((a : ZMod n) - 1)) :
    Fintype.card (Function.fixedPoints (linPerm a)) = 1 := by
  rw [Fintype.card_eq_one_iff]
  refine ⟨⟨0, ?_⟩, fun ⟨y, hy⟩ ↦ Subtype.ext ?_⟩
  · rw [fixedPoints_linPerm_eq_singleton hu, Set.mem_singleton_iff]
  · have hmem : y ∈ Function.fixedPoints (linPerm a) := hy
    rw [fixedPoints_linPerm_eq_singleton hu, Set.mem_singleton_iff] at hmem
    exact hmem

/-- For `[NeZero n]` and `IsUnit ((a : ZMod n) - 1)`, the support of `linPerm a` is
`Finset.univ.erase 0`. -/
theorem support_linPerm_eq_erase_zero {n : ℕ} [NeZero n] {a : (ZMod n)ˣ}
    (hu : IsUnit ((a : ZMod n) - 1)) :
    (linPerm a).support = Finset.univ.erase 0 := by
  ext x
  simp only [Equiv.Perm.mem_support, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · intro hx h0
    subst h0
    exact hx (by simp)
  · intro hx hfix
    have hmem : x ∈ Function.fixedPoints (linPerm a) := hfix
    rw [fixedPoints_linPerm_eq_singleton hu, Set.mem_singleton_iff] at hmem
    exact hx hmem

/-- For `[NeZero n]` and `IsUnit ((a : ZMod n) - 1)`, the support of `linPerm a` has cardinality
`n - 1`. -/
theorem card_support_linPerm {n : ℕ} [NeZero n] {a : (ZMod n)ˣ}
    (hu : IsUnit ((a : ZMod n) - 1)) : (linPerm a).support.card = n - 1 := by
  rw [support_linPerm_eq_erase_zero hu, Finset.card_erase_of_mem (Finset.mem_univ 0),
    Finset.card_univ, ZMod.card]

/-- For `[NeZero n]` and `IsUnit ((a : ZMod n) - 1)`, `affPerm a b` has exactly one fixed point. -/
theorem card_fixedPoints_affPerm {n : ℕ} [NeZero n] {a : (ZMod n)ˣ} (b : ZMod n)
    (hu : IsUnit ((a : ZMod n) - 1)) :
    Fintype.card (Function.fixedPoints (affPerm a b)) = 1 := by
  rw [Equiv.Perm.card_fixedPoints, cycleType_affPerm b hu, Equiv.Perm.sum_cycleType,
    card_support_linPerm hu, ZMod.card]
  have hn : 1 ≤ n := NeZero.pos n
  omega

/-- Concrete counterexample to the negative-sign shift conjugacy formula at `p = 5`,
`a = 3`, `b = 1`: using `t_paper = -(2⁻¹ * 1) = 2` gives `affPerm 3 (-1) ≠ affPerm 3 1`, whereas
`t = 2⁻¹ * 1 = 3` gives `affPerm 3 1`. -/
theorem affPerm_conj_sign_counterexample_five :
    let a : (ZMod 5)ˣ := ZMod.unitOfCoprime 3 (by decide)
    let u : (ZMod 5)ˣ := ZMod.unitOfCoprime 2 (by decide)
    let b : ZMod 5 := 1
    let t_paper : ZMod 5 := -(((u⁻¹ : (ZMod 5)ˣ) : ZMod 5) * b)
    let t_corr : ZMod 5 := ((u⁻¹ : (ZMod 5)ˣ) : ZMod 5) * b
    (a : ZMod 5) - 1 = (u : ZMod 5) ∧
      t_paper = 2 ∧
      t_corr = 3 ∧
      shiftPerm 5 ^ (-(ZMod.cast t_paper : ℤ)) * linPerm a * shiftPerm 5 ^ (ZMod.cast t_paper : ℤ) =
        affPerm a (-1) ∧
      affPerm a (-1) ≠ affPerm a b ∧
      shiftPerm 5 ^ (-(ZMod.cast t_corr : ℤ)) * linPerm a * shiftPerm 5 ^ (ZMod.cast t_corr : ℤ) =
        affPerm a b := by
  intro a u b t_paper t_corr
  have huval : (u : ZMod 5) = 2 := ZMod.coe_unitOfCoprime 2 (by decide)
  have haval : (a : ZMod 5) = 3 := ZMod.coe_unitOfCoprime 3 (by decide)
  have hau : (a : ZMod 5) - 1 = (u : ZMod 5) := by
    rw [haval, huval]
    decide
  have huinv : ((u⁻¹ : (ZMod 5)ˣ) : ZMod 5) = 3 := by
    have hmul : (u : ZMod 5) * 3 = 1 := by
      rw [huval]
      decide
    calc
      ((u⁻¹ : (ZMod 5)ˣ) : ZMod 5) = ((u⁻¹ : (ZMod 5)ˣ) : ZMod 5) * ((u : ZMod 5) * 3) := by
        rw [hmul, mul_one]
      _ = ((u⁻¹ * u : (ZMod 5)ˣ) : ZMod 5) * 3 := by
        rw [← mul_assoc, Units.val_mul]
      _ = 3 := by simp
  have htp : t_paper = 2 := by
    dsimp only [t_paper, b]
    rw [huinv]
    decide
  have htc : t_corr = 3 := by
    dsimp only [t_corr, b]
    rw [huinv]
    decide
  have hne : affPerm a (-1) ≠ affPerm a b := by
    intro h
    have h0 := DFunLike.congr_fun h 0
    simp only [affPerm_apply, mul_zero, zero_add, b] at h0
    exact absurd h0 (by decide)
  have hpaper :
      shiftPerm 5 ^ (-(ZMod.cast t_paper : ℤ)) * linPerm a *
          shiftPerm 5 ^ (ZMod.cast t_paper : ℤ) = affPerm a (-1) := by
    rw [htp]
    ext i
    simp only [Equiv.Perm.mul_apply, shiftPerm_zpow_apply, linPerm_apply, affPerm_apply, haval]
    fin_cases i <;> decide
  have hcorr :
      shiftPerm 5 ^ (-(ZMod.cast t_corr : ℤ)) * linPerm a *
          shiftPerm 5 ^ (ZMod.cast t_corr : ℤ) = affPerm a b := by
    rw [htc]
    ext i
    simp only [Equiv.Perm.mul_apply, shiftPerm_zpow_apply, linPerm_apply, affPerm_apply, haval, b]
    fin_cases i <;> decide
  exact ⟨hau, htp, htc, hpaper, hne, hcorr⟩

/-! ### 2. Cycle type of `linPerm a` and panmagic cosets -/

/-- Pointwise evaluation of `linPerm a ^ m`. -/
theorem linPerm_pow_apply {n : ℕ} (a : (ZMod n)ˣ) (m : ℕ) (x : ZMod n) :
    ((linPerm a) ^ m) x = (a : ZMod n) ^ m * x := by
  rw [linPerm_pow, linPerm_apply, Units.val_pow_eq_pow_val]

/-- For a prime `p` and unit `a : (ZMod p)ˣ`, `orderOf a` divides `p - 1`. -/
theorem orderOf_dvd_sub_one {p : ℕ} [Fact p.Prime] (a : (ZMod p)ˣ) : orderOf a ∣ p - 1 := by
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
  rw [← hcard]
  exact orderOf_dvd_card

/-- Every cycle length in `(linPerm a).cycleType` for a unit `a : (ZMod p)ˣ` (`p` prime) equals
`orderOf a`. -/
theorem mem_cycleType_linPerm_eq {p : ℕ} [Fact p.Prime] {a : (ZMod p)ˣ} {c : ℕ}
    (hc : c ∈ (linPerm a).cycleType) : c = orderOf a := by
  rw [Equiv.Perm.cycleType_def] at hc
  simp only [← Finset.mem_def, Function.comp_apply, Multiset.mem_map,
    Equiv.Perm.mem_cycleFactorsFinset_iff] at hc
  obtain ⟨f, ⟨hf_cyc, hf_eq⟩, rfl⟩ := hc
  obtain ⟨x, hx⟩ := hf_cyc.nonempty_support
  have hxf : f x ≠ x := Equiv.Perm.mem_support.mp hx
  have hxs : x ∈ (linPerm a).support := by
    rw [Equiv.Perm.mem_support, ← hf_eq x hx]
    exact hxf
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [Equiv.Perm.mem_support] at hxs
  have hpow_iff : ∀ m : ℕ, f ^ m = 1 ↔ a ^ m = 1 := by
    intro m
    rw [hf_cyc.pow_eq_one_iff' hxf]
    have hcyc_eq : f = (linPerm a).cycleOf x :=
      Equiv.Perm.cycle_is_cycleOf hx
        (Equiv.Perm.mem_cycleFactorsFinset_iff.mpr ⟨hf_cyc, hf_eq⟩)
    rw [hcyc_eq, Equiv.Perm.cycleOf_pow_apply_self, linPerm_pow_apply]
    constructor
    · intro hmx
      have hmul : ((a : ZMod p) ^ m - 1) * x = 0 := by
        calc
          ((a : ZMod p) ^ m - 1) * x = (a : ZMod p) ^ m * x - x := by ring
          _ = 0 := sub_eq_zero.mpr hmx
      have h1 : (a : ZMod p) ^ m - 1 = 0 := (mul_eq_zero.mp hmul).resolve_right hx0
      exact Units.ext (by simpa [Units.val_pow_eq_pow_val] using sub_eq_zero.mp h1)
    · intro ham
      have hval : (a : ZMod p) ^ m = 1 := by
        simpa [Units.val_pow_eq_pow_val] using congrArg (Units.val : (ZMod p)ˣ → ZMod p) ham
      rw [hval, one_mul]
  have hord : orderOf f = orderOf a := orderOf_eq_orderOf_iff.mpr hpow_iff
  rw [← hf_cyc.orderOf, hord]

/-- Number of nontrivial cycles in `(linPerm a).cycleType` for a panmagic unit `a : (ZMod p)ˣ`
(`p` prime). -/
theorem card_cycleType_linPerm {p : ℕ} [Fact p.Prime] {a : (ZMod p)ˣ} (ha : IsPanmagicUnit a) :
    (linPerm a).cycleType.card = (p - 1) / orderOf a := by
  have hrep : (linPerm a).cycleType =
      Multiset.replicate (linPerm a).cycleType.card (orderOf a) :=
    Multiset.eq_replicate.mpr ⟨rfl, fun c hc ↦ mem_cycleType_linPerm_eq hc⟩
  have hsum : (linPerm a).cycleType.sum = p - 1 := by
    rw [Equiv.Perm.sum_cycleType, card_support_linPerm ha.1]
  rw [hrep, Multiset.sum_replicate, smul_eq_mul] at hsum
  have hpos : 0 < orderOf a := orderOf_pos a
  exact Nat.eq_div_of_mul_eq_left hpos.ne' hsum

/-- Cycle type of `linPerm a` for a panmagic unit `a : (ZMod p)ˣ` (`p` prime): `(p - 1) / orderOf a`
cycles of length `orderOf a`. -/
theorem cycleType_linPerm {p : ℕ} [Fact p.Prime] {a : (ZMod p)ˣ} (ha : IsPanmagicUnit a) :
    (linPerm a).cycleType = Multiset.replicate ((p - 1) / orderOf a) (orderOf a) := by
  rw [← card_cycleType_linPerm ha]
  exact Multiset.eq_replicate.mpr ⟨rfl, fun c hc ↦ mem_cycleType_linPerm_eq hc⟩

/-- Full cycle type of `linPerm a` for a panmagic unit `a : (ZMod p)ˣ` (`p` prime): `(p - 1) /
orderOf a` cycles of length `orderOf a` together with one fixed point `1`. -/
theorem fullCycleType_linPerm {p : ℕ} [Fact p.Prime] {a : (ZMod p)ˣ} (ha : IsPanmagicUnit a) :
    (linPerm a).fullCycleType =
      Multiset.replicate ((p - 1) / orderOf a) (orderOf a) + {1} := by
  rw [Equiv.Perm.fullCycleType_def, Equiv.Perm.parts_partition, cycleType_linPerm ha,
    card_support_linPerm ha.1, ZMod.card]
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hsub : p - (p - 1) = 1 := by omega
  rw [hsub, Multiset.replicate_one]

/-- Every element in `linPerm a * D_n` (for `[NeZero n]` and `ha : IsPanmagicUnit a`) has the
cycle type of `linPerm a` or of `linPerm (-a)`. -/
theorem cycleType_mem_leftCoset_linPerm_dihedral {n : ℕ} [NeZero n] {a : (ZMod n)ˣ}
    (ha : IsPanmagicUnit a) {σ : Equiv.Perm (ZMod n)}
    (hσ : σ ∈ (fun δ ↦ linPerm a * δ) ''
      (dihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))) :
    σ.cycleType = (linPerm a).cycleType ∨ σ.cycleType = (linPerm (-a)).cycleType := by
  obtain ⟨δ, hδ, rfl⟩ := hσ
  dsimp only
  obtain ⟨e, b, hδ_eq⟩ :=
    mem_affinePermSubgroup_iff.mp (dihedralPermSubgroup_le_affinePermSubgroup n hδ)
  rw [hδ_eq] at hδ ⊢
  rcases (affPerm_mem_dihedralPermSubgroup_iff e b).mp hδ with rfl | rfl
  · rw [linPerm_def, affPerm_mul, mul_one]
    exact Or.inl (cycleType_affPerm _ ha.1)
  · rw [linPerm_def, affPerm_mul, mul_neg, mul_one]
    exact Or.inr (cycleType_affPerm _ ha.neg.1)

/-- Full cycle type version of `cycleType_mem_leftCoset_linPerm_dihedral`. -/
theorem fullCycleType_mem_leftCoset_linPerm_dihedral {n : ℕ} [NeZero n] {a : (ZMod n)ˣ}
    (ha : IsPanmagicUnit a) {σ : Equiv.Perm (ZMod n)}
    (hσ : σ ∈ (fun δ ↦ linPerm a * δ) ''
      (dihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))) :
    σ.fullCycleType = (linPerm a).fullCycleType ∨
      σ.fullCycleType = (linPerm (-a)).fullCycleType := by
  obtain ⟨δ, hδ, rfl⟩ := hσ
  dsimp only
  obtain ⟨e, b, hδ_eq⟩ :=
    mem_affinePermSubgroup_iff.mp (dihedralPermSubgroup_le_affinePermSubgroup n hδ)
  rw [hδ_eq] at hδ ⊢
  rcases (affPerm_mem_dihedralPermSubgroup_iff e b).mp hδ with rfl | rfl
  · rw [linPerm_def, affPerm_mul, mul_one]
    exact Or.inl (fullCycleType_affPerm _ ha.1)
  · rw [linPerm_def, affPerm_mul, mul_neg, mul_one]
    exact Or.inr (fullCycleType_affPerm _ ha.neg.1)

/-- Every permutation in `linPerm a * D_n` (`[NeZero n]`, `ha : IsPanmagicUnit a`) has a unique
fixed point. -/
theorem card_fixedPoints_mem_leftCoset_linPerm_dihedral {n : ℕ} [NeZero n] {a : (ZMod n)ˣ}
    (ha : IsPanmagicUnit a) {σ : Equiv.Perm (ZMod n)}
    (hσ : σ ∈ (fun δ ↦ linPerm a * δ) ''
      (dihedralPermSubgroup n : Set (Equiv.Perm (ZMod n)))) :
    Fintype.card (Function.fixedPoints σ) = 1 := by
  rw [Equiv.Perm.card_fixedPoints, ZMod.card]
  have hn : 1 ≤ n := NeZero.pos n
  rcases cycleType_mem_leftCoset_linPerm_dihedral ha hσ with h | h
  · rw [h, Equiv.Perm.sum_cycleType, card_support_linPerm ha.1]
    omega
  · rw [h, Equiv.Perm.sum_cycleType, card_support_linPerm ha.neg.1]
    omega

/-- `linPerm a` belongs to the coset `linPerm a * D_n`. -/
theorem linPerm_mem_leftCoset_linPerm_dihedral (n : ℕ) (a : (ZMod n)ˣ) :
    linPerm a ∈ (fun δ ↦ linPerm a * δ) ''
      (dihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))) :=
  ⟨1, one_mem _, mul_one _⟩

/-- `linPerm (-a)` belongs to the coset `linPerm a * D_n`. -/
theorem linPerm_neg_mem_leftCoset_linPerm_dihedral (n : ℕ) (a : (ZMod n)ˣ) :
    linPerm (-a) ∈ (fun δ ↦ linPerm a * δ) ''
      (dihedralPermSubgroup n : Set (Equiv.Perm (ZMod n))) := by
  refine ⟨linPerm (-1), ?_, ?_⟩
  · rw [linPerm_def, SetLike.mem_coe, affPerm_mem_dihedralPermSubgroup_iff]
    exact Or.inr rfl
  · dsimp only
    rw [linPerm_mul, mul_neg, mul_one]

/-- Cycle structure of `linPerm a` and its left coset `linPerm a * D_p` for a panmagic unit
`a : (ZMod p)ˣ` (`p` prime). -/
theorem primeCycleTypes {p : ℕ} [Fact p.Prime] {a : (ZMod p)ˣ} (ha : IsPanmagicUnit a) :
    Function.fixedPoints (linPerm a) = {0} ∧
      Fintype.card (Function.fixedPoints (linPerm a)) = 1 ∧
      orderOf a ∣ p - 1 ∧
      (linPerm a).cycleType = Multiset.replicate ((p - 1) / orderOf a) (orderOf a) ∧
      (linPerm a).fullCycleType =
        Multiset.replicate ((p - 1) / orderOf a) (orderOf a) + {1} ∧
      ∀ σ ∈ (fun δ ↦ linPerm a * δ) ''
        (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p))),
        σ.cycleType = (linPerm a).cycleType ∨ σ.cycleType = (linPerm (-a)).cycleType :=
  ⟨fixedPoints_linPerm_eq_singleton ha.1, card_fixedPoints_linPerm ha.1, orderOf_dvd_sub_one a,
    cycleType_linPerm ha, fullCycleType_linPerm ha,
    fun _ hσ ↦ cycleType_mem_leftCoset_linPerm_dihedral ha hσ⟩

/-! ### 3. Orders of `a`, `-a`, and `a^2`, and composite counterexamples -/

private lemma orderOf_eq_or_eq_two_mul_orderOf_sq {n : ℕ} (x : (ZMod n)ˣ) :
    orderOf x = orderOf (x ^ 2) ∨ orderOf x = 2 * orderOf (x ^ 2) := by
  have hord : orderOf (x ^ 2) = orderOf x / Nat.gcd (orderOf x) 2 :=
    orderOf_pow' x (by decide)
  have hdvd : Nat.gcd (orderOf x) 2 ∣ 2 := Nat.gcd_dvd_right (orderOf x) 2
  have hle : Nat.gcd (orderOf x) 2 ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hpos : 0 < Nat.gcd (orderOf x) 2 := Nat.gcd_pos_of_pos_right (orderOf x) (by decide)
  interval_cases hgcd : Nat.gcd (orderOf x) 2
  · rw [Nat.div_one] at hord
    exact Or.inl hord.symm
  · have h2 : 2 ∣ orderOf x := hgcd ▸ Nat.gcd_dvd_left (orderOf x) 2
    exact Or.inr (by omega)

/-- For any `n : ℕ` and `a : (ZMod n)ˣ`, if `Even (orderOf (a ^ 2))`, then
`orderOf a = 2 * orderOf (a ^ 2)` and `orderOf (-a) = 2 * orderOf (a ^ 2)`. -/
theorem orderOf_eq_two_mul_orderOf_sq_of_even {n : ℕ} (a : (ZMod n)ˣ)
    (heven : Even (orderOf (a ^ 2))) :
    orderOf a = 2 * orderOf (a ^ 2) ∧ orderOf (-a) = 2 * orderOf (a ^ 2) := by
  have hsingle : ∀ x : (ZMod n)ˣ, Even (orderOf (x ^ 2)) →
      orderOf x = 2 * orderOf (x ^ 2) := by
    intro x hx
    have hord : orderOf (x ^ 2) = orderOf x / Nat.gcd (orderOf x) 2 :=
      orderOf_pow' x (by decide)
    have hdvd : Nat.gcd (orderOf x) 2 ∣ 2 := Nat.gcd_dvd_right (orderOf x) 2
    have hle : Nat.gcd (orderOf x) 2 ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hpos : 0 < Nat.gcd (orderOf x) 2 := Nat.gcd_pos_of_pos_right (orderOf x) (by decide)
    interval_cases hgcd : Nat.gcd (orderOf x) 2
    · exfalso
      have hnot : ¬ 2 ∣ orderOf x := by
        intro h2d
        have h2g : 2 ∣ Nat.gcd (orderOf x) 2 := Nat.dvd_gcd h2d (dvd_refl 2)
        omega
      rw [Nat.div_one] at hord
      rw [hord, Nat.even_iff] at hx
      omega
    · have h2 : 2 ∣ orderOf x := hgcd ▸ Nat.gcd_dvd_left (orderOf x) 2
      omega
  have heven_neg : Even (orderOf ((-a) ^ 2)) := by
    simpa [neg_sq] using heven
  refine ⟨hsingle a heven, ?_⟩
  simpa [neg_sq] using hsingle (-a) heven_neg

/-- Under the hypotheses `(-1 : (ZMod n)ˣ) ≠ 1` and `∀ x : (ZMod n)ˣ, x ^ 2 = 1 → x = 1 ∨ x = -1`,
if `Odd (orderOf (a ^ 2))`, then one of `orderOf a` and `orderOf (-a)` equals `orderOf (a ^ 2)`
and the other equals `2 * orderOf (a ^ 2)`. -/
theorem orderOf_neg_of_odd_orderOf_sq {n : ℕ} (a : (ZMod n)ˣ)
    (hneg : (-1 : (ZMod n)ˣ) ≠ 1)
    (hsq : ∀ x : (ZMod n)ˣ, x ^ 2 = 1 → x = 1 ∨ x = -1)
    (hodd : Odd (orderOf (a ^ 2))) :
    (orderOf a = orderOf (a ^ 2) ∧ orderOf (-a) = 2 * orderOf (a ^ 2)) ∨
      (orderOf (-a) = orderOf (a ^ 2) ∧ orderOf a = 2 * orderOf (a ^ 2)) := by
  set m := orderOf (a ^ 2)
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0] at hodd
    exact Nat.not_odd_zero hodd
  have hsq_m : (a ^ m) ^ 2 = 1 := by
    rw [pow_right_comm, pow_orderOf_eq_one]
  have heq_of_pow_eq_one : ∀ x : (ZMod n)ˣ, orderOf (x ^ 2) = m → x ^ m = 1 → orderOf x = m := by
    intro x hx hxm
    rcases orderOf_eq_or_eq_two_mul_orderOf_sq x with h1 | h2
    · rwa [hx] at h1
    · exfalso
      have hdvd : orderOf x ∣ m := orderOf_dvd_of_pow_eq_one hxm
      rw [hx] at h2
      rw [h2] at hdvd
      have hle := Nat.le_of_dvd hm_pos hdvd
      omega
  have heq_of_pow_ne_one : ∀ x : (ZMod n)ˣ, orderOf (x ^ 2) = m → x ^ m ≠ 1 →
      orderOf x = 2 * m := by
    intro x hx hxm
    rcases orderOf_eq_or_eq_two_mul_orderOf_sq x with h1 | h2
    · exfalso
      rw [hx] at h1
      exact hxm (h1 ▸ pow_orderOf_eq_one x)
    · rwa [hx] at h2
  rcases hsq (a ^ m) hsq_m with h1 | hneg1
  · refine Or.inl ⟨heq_of_pow_eq_one a rfl h1, heq_of_pow_ne_one (-a) (by rw [neg_sq]) ?_⟩
    rw [hodd.neg_pow, h1]
    exact hneg
  · refine Or.inr ⟨heq_of_pow_eq_one (-a) (by rw [neg_sq]) ?_, heq_of_pow_ne_one a rfl ?_⟩
    · rw [hodd.neg_pow, hneg1, neg_neg]
    · rw [hneg1]
      exact hneg

private lemma units_zmod_prime_neg_one_ne_one {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    (-1 : (ZMod p)ˣ) ≠ 1 := by
  have : Fact (2 < p) := ⟨by omega⟩
  intro h
  exact ZMod.neg_one_ne_one (congrArg (Units.val : (ZMod p)ˣ → ZMod p) h)

private lemma units_zmod_prime_sq_eq_one_iff {p : ℕ} [Fact p.Prime] (x : (ZMod p)ˣ) :
    x ^ 2 = 1 → x = 1 ∨ x = -1 := by
  intro hx
  have hval : (x : ZMod p) ^ 2 = 1 := by
    simpa [Units.val_pow_eq_pow_val] using congrArg (Units.val : (ZMod p)ˣ → ZMod p) hx
  rcases sq_eq_one_iff.mp hval with h1 | hneg1
  · exact Or.inl (Units.ext h1)
  · exact Or.inr (Units.ext hneg1)

/-- For an odd prime `p` (`3 ≤ p`) and `a : (ZMod p)ˣ` with `Odd (orderOf (a ^ 2))`, one of
`orderOf a` and `orderOf (-a)` equals `orderOf (a ^ 2)` and the other equals
`2 * orderOf (a ^ 2)`. -/
theorem orderOf_neg_of_odd_orderOf_sq_prime {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (a : (ZMod p)ˣ)
    (hodd : Odd (orderOf (a ^ 2))) :
    (orderOf a = orderOf (a ^ 2) ∧ orderOf (-a) = 2 * orderOf (a ^ 2)) ∨
      (orderOf (-a) = orderOf (a ^ 2) ∧ orderOf a = 2 * orderOf (a ^ 2)) :=
  orderOf_neg_of_odd_orderOf_sq a (units_zmod_prime_neg_one_ne_one hp3)
    units_zmod_prime_sq_eq_one_iff hodd

/-- For an odd prime `p` (`3 ≤ p`) and `a : (ZMod p)ˣ`, `orderOf (-a) = orderOf a` if and only if
`Even (orderOf (a ^ 2))`. -/
theorem orderOf_neg_eq_iff_even_orderOf_sq {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (a : (ZMod p)ˣ) :
    orderOf (-a) = orderOf a ↔ Even (orderOf (a ^ 2)) := by
  constructor
  · intro heq
    rcases Nat.even_or_odd (orderOf (a ^ 2)) with heven | hodd
    · exact heven
    · exfalso
      have hm_pos : 0 < orderOf (a ^ 2) := by
        by_contra h0
        have h0' : orderOf (a ^ 2) = 0 := by omega
        rw [h0'] at hodd
        exact Nat.not_odd_zero hodd
      rcases orderOf_neg_of_odd_orderOf_sq_prime hp3 a hodd with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · omega
      · omega
  · intro heven
    obtain ⟨h1, h2⟩ := orderOf_eq_two_mul_orderOf_sq_of_even a heven
    rw [h1, h2]

/-- Counterexample in dimension `n = 2` to the unrestricted odd-order claim of the order lemma:
for `a = 1 : (ZMod 2)ˣ`, `orderOf (a ^ 2) = 1` is odd, yet `orderOf a = 1` and `orderOf (-a) = 1`.
-/
theorem ord_neg_counterexample_two :
    let a : (ZMod 2)ˣ := 1
    Odd (orderOf (a ^ 2)) ∧
      orderOf (a ^ 2) = 1 ∧
      orderOf a = 1 ∧
      orderOf (-a) = 1 ∧
      ¬ ((orderOf a = orderOf (a ^ 2) ∧ orderOf (-a) = 2 * orderOf (a ^ 2)) ∨
        (orderOf (-a) = orderOf (a ^ 2) ∧ orderOf a = 2 * orderOf (a ^ 2))) := by
  intro a
  have h1 : orderOf (a ^ 2) = 1 := by simp [a]
  have h2 : orderOf a = 1 := by simp [a]
  have h3 : orderOf (-a) = 1 := by
    have hneg : (-a : (ZMod 2)ˣ) = 1 := by decide
    rw [hneg, orderOf_one]
  refine ⟨h1 ▸ odd_one, h1, h2, h3, ?_⟩
  omega

/-- Counterexample in the Polya dimension `n = 35` to the unrestricted odd-order claim of the
order lemma: for `a = 6 : (ZMod 35)ˣ`, `orderOf (a ^ 2) = 1` is odd, yet
`orderOf a = 2` and `orderOf (-a) = 2`. -/
theorem ord_neg_counterexample_thirtyfive :
    let a : (ZMod 35)ˣ := ZMod.unitOfCoprime 6 (by decide)
    IsPolyaDim 35 ∧
      Odd (orderOf (a ^ 2)) ∧
      orderOf (a ^ 2) = 1 ∧
      orderOf a = 2 ∧
      orderOf (-a) = 2 ∧
      ¬ ((orderOf a = orderOf (a ^ 2) ∧ orderOf (-a) = 2 * orderOf (a ^ 2)) ∨
        (orderOf (-a) = orderOf (a ^ 2) ∧ orderOf a = 2 * orderOf (a ^ 2))) := by
  intro a
  have hpol : IsPolyaDim 35 := ⟨by decide, by decide, by decide⟩
  have hsq : orderOf (a ^ 2) = 1 := by
    rw [orderOf_eq_one_iff]
    decide
  have ha : orderOf a = 2 := by
    rw [orderOf_eq_iff (by decide)]
    refine ⟨by decide, fun m hm hpos hpow ↦ ?_⟩
    interval_cases m
    exact absurd hpow (by decide)
  have hnega : orderOf (-a) = 2 := by
    rw [orderOf_eq_iff (by decide)]
    refine ⟨by decide, fun m hm hpos hpow ↦ ?_⟩
    interval_cases m
    exact absurd hpow (by decide)
  refine ⟨hpol, hsq ▸ odd_one, hsq, ha, hnega, ?_⟩
  omega

/-- Counterexample with a **panmagic unit** in the Polya dimension `n = 91` to the unrestricted
odd-order claim of the order lemma: for `a = 23 : (ZMod 91)ˣ`, `IsPanmagicUnit a` holds and
`orderOf (a ^ 2) = 3` is odd, yet `orderOf a = 6` and `orderOf (-a) = 6`. -/
theorem ord_neg_counterexample_ninetyone :
    let a : (ZMod 91)ˣ := ZMod.unitOfCoprime 23 (by decide)
    IsPolyaDim 91 ∧
      IsPanmagicUnit a ∧
      Odd (orderOf (a ^ 2)) ∧
      orderOf (a ^ 2) = 3 ∧
      orderOf a = 6 ∧
      orderOf (-a) = 6 ∧
      ¬ ((orderOf a = orderOf (a ^ 2) ∧ orderOf (-a) = 2 * orderOf (a ^ 2)) ∨
        (orderOf (-a) = orderOf (a ^ 2) ∧ orderOf a = 2 * orderOf (a ^ 2))) := by
  intro a
  have hpol : IsPolyaDim 91 := ⟨by decide, by decide, by decide⟩
  have hpan : IsPanmagicUnit a := by
    rw [isPanmagicUnit_iff]
    have hm : (a : ZMod 91) - 1 = (22 : ℕ) := by decide
    have hp : (a : ZMod 91) + 1 = (24 : ℕ) := by decide
    rw [hm, hp, ZMod.isUnit_iff_coprime, ZMod.isUnit_iff_coprime]
    exact ⟨by decide, by decide⟩
  have hsq : orderOf (a ^ 2) = 3 := by
    rw [orderOf_eq_iff (by decide)]
    refine ⟨by decide, fun m hm hpos hpow ↦ ?_⟩
    interval_cases m
    · exact absurd hpow (by decide)
    · exact absurd hpow (by decide)
  have ha : orderOf a = 6 := by
    rw [orderOf_eq_iff (by decide)]
    refine ⟨by decide, fun m hm hpos hpow ↦ ?_⟩
    interval_cases m
    · exact absurd hpow (by decide)
    · exact absurd hpow (by decide)
    · exact absurd hpow (by decide)
    · exact absurd hpow (by decide)
    · exact absurd hpow (by decide)
  have hnega : orderOf (-a) = 6 := by
    rw [orderOf_eq_iff (by decide)]
    refine ⟨by decide, fun m hm hpos hpow ↦ ?_⟩
    interval_cases m
    · exact absurd hpow (by decide)
    · exact absurd hpow (by decide)
    · exact absurd hpow (by decide)
    · exact absurd hpow (by decide)
    · exact absurd hpow (by decide)
  refine ⟨hpol, hpan, hsq ▸ (by decide : Odd 3), hsq, ha, hnega, ?_⟩
  omega

/-! ### 4. One or two cycle types per coset, and no transpositions -/

/-- Odd-arity case of the panmagic coset cycle-type theorem: when `N = orderOf (a ^ 2) + 1` is odd,
every permutation in `linPerm a * D_p` has one fixed point and cycle type
`Multiset.replicate ((p - 1) / (2 * (N - 1))) (2 * (N - 1))`. -/
theorem oneCycle_of_odd {p : ℕ} [Fact p.Prime] {a : (ZMod p)ˣ}
    (ha : IsPanmagicUnit a) (hodd : Odd (orderOf (a ^ 2) + 1)) :
    let N := orderOf (a ^ 2) + 1
    let C : Set (Equiv.Perm (ZMod p)) :=
      (fun δ ↦ linPerm a * δ) '' (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p)))
    (∀ σ ∈ C, Fintype.card (Function.fixedPoints σ) = 1 ∧
        σ.cycleType = Multiset.replicate ((p - 1) / (2 * (N - 1))) (2 * (N - 1))) ∧
      (∀ σ₁ ∈ C, ∀ σ₂ ∈ C, σ₁.cycleType = σ₂.cycleType) := by
  intro N C
  have heven : Even (orderOf (a ^ 2)) := by
    rw [Nat.odd_add_one] at hodd
    exact Nat.not_odd_iff_even.mp hodd
  obtain ⟨horda, hordneg⟩ := orderOf_eq_two_mul_orderOf_sq_of_even a heven
  have hN1 : N - 1 = orderOf (a ^ 2) := Nat.add_sub_cancel (orderOf (a ^ 2)) 1
  have hca : (linPerm a).cycleType =
      Multiset.replicate ((p - 1) / (2 * (N - 1))) (2 * (N - 1)) := by
    rw [cycleType_linPerm ha, horda, hN1]
  have hcneg : (linPerm (-a)).cycleType =
      Multiset.replicate ((p - 1) / (2 * (N - 1))) (2 * (N - 1)) := by
    rw [cycleType_linPerm ha.neg, hordneg, hN1]
  have hall : ∀ σ ∈ C, Fintype.card (Function.fixedPoints σ) = 1 ∧
      σ.cycleType = Multiset.replicate ((p - 1) / (2 * (N - 1))) (2 * (N - 1)) := by
    intro σ hσ
    refine ⟨card_fixedPoints_mem_leftCoset_linPerm_dihedral ha hσ, ?_⟩
    rcases cycleType_mem_leftCoset_linPerm_dihedral ha hσ with h | h
    · exact h.trans hca
    · exact h.trans hcneg
  refine ⟨hall, fun σ₁ hσ₁ σ₂ hσ₂ ↦ ?_⟩
  rw [(hall σ₁ hσ₁).2, (hall σ₂ hσ₂).2]

/-- Even-arity case of the panmagic coset cycle-type theorem: when `N = orderOf (a ^ 2) + 1` is
even, permutations in `linPerm a * D_p` realize exactly two distinct cycle types, with nontrivial
cycle lengths `N - 1` and `2 * (N - 1)`. -/
theorem oneCycle_of_even {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) {a : (ZMod p)ˣ}
    (ha : IsPanmagicUnit a) (heven : Even (orderOf (a ^ 2) + 1)) :
    let N := orderOf (a ^ 2) + 1
    let C : Set (Equiv.Perm (ZMod p)) :=
      (fun δ ↦ linPerm a * δ) '' (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p)))
    let c₁ := Multiset.replicate ((p - 1) / (N - 1)) (N - 1)
    let c₂ := Multiset.replicate ((p - 1) / (2 * (N - 1))) (2 * (N - 1))
    c₁ ≠ c₂ ∧
      (∀ σ ∈ C, Fintype.card (Function.fixedPoints σ) = 1 ∧
        (σ.cycleType = c₁ ∨ σ.cycleType = c₂)) ∧
      (∃ σ₁ ∈ C, σ₁.cycleType = c₁) ∧
      (∃ σ₂ ∈ C, σ₂.cycleType = c₂) := by
  intro N C c₁ c₂
  have hodd : Odd (orderOf (a ^ 2)) := by
    rw [Nat.even_add_one] at heven
    exact Nat.not_even_iff_odd.mp heven
  have hN3 : 3 ≤ N := three_le_orderOf_sq_add_one ha
  have hN1 : N - 1 = orderOf (a ^ 2) := Nat.add_sub_cancel (orderOf (a ^ 2)) 1
  have h2N1_dvd : 2 * (N - 1) ∣ p - 1 := by
    rcases orderOf_neg_of_odd_orderOf_sq_prime (by omega) a hodd with ⟨_, h2⟩ | ⟨_, h2⟩
    · rw [hN1, ← h2]
      exact orderOf_dvd_sub_one (-a)
    · rw [hN1, ← h2]
      exact orderOf_dvd_sub_one a
  have hN1_dvd : N - 1 ∣ p - 1 := dvd_trans (dvd_mul_left (N - 1) 2) h2N1_dvd
  have hpos1 : 0 < (p - 1) / (N - 1) := by
    refine Nat.div_pos (Nat.le_of_dvd (by omega) hN1_dvd) (by omega)
  have hne : c₁ ≠ c₂ := by
    intro h
    have hmem : N - 1 ∈ c₁ := Multiset.mem_replicate.mpr ⟨hpos1.ne', rfl⟩
    rw [h] at hmem
    have heq := (Multiset.mem_replicate.mp hmem).2
    omega
  have hlin_mem : linPerm a ∈ C := linPerm_mem_leftCoset_linPerm_dihedral p a
  have hneg_mem : linPerm (-a) ∈ C := linPerm_neg_mem_leftCoset_linPerm_dihedral p a
  rcases orderOf_neg_of_odd_orderOf_sq_prime (by omega) a hodd with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hca : (linPerm a).cycleType = c₁ := by
      rw [cycleType_linPerm ha, h1, ← hN1]
    have hcneg : (linPerm (-a)).cycleType = c₂ := by
      rw [cycleType_linPerm ha.neg, h2, ← hN1]
    refine ⟨hne, fun σ hσ ↦ ⟨card_fixedPoints_mem_leftCoset_linPerm_dihedral ha hσ, ?_⟩,
      ⟨linPerm a, hlin_mem, hca⟩, ⟨linPerm (-a), hneg_mem, hcneg⟩⟩
    rcases cycleType_mem_leftCoset_linPerm_dihedral ha hσ with h | h
    · exact Or.inl (h.trans hca)
    · exact Or.inr (h.trans hcneg)
  · have hca : (linPerm a).cycleType = c₂ := by
      rw [cycleType_linPerm ha, h2, ← hN1]
    have hcneg : (linPerm (-a)).cycleType = c₁ := by
      rw [cycleType_linPerm ha.neg, h1, ← hN1]
    refine ⟨hne, fun σ hσ ↦ ⟨card_fixedPoints_mem_leftCoset_linPerm_dihedral ha hσ, ?_⟩,
      ⟨linPerm (-a), hneg_mem, hcneg⟩, ⟨linPerm a, hlin_mem, hca⟩⟩
    rcases cycleType_mem_leftCoset_linPerm_dihedral ha hσ with h | h
    · exact Or.inr (h.trans hca)
    · exact Or.inl (h.trans hcneg)

/-- Cycle-type dichotomy for panmagic cosets in prime dimensions: every permutation in
`linPerm a * D_p` has one fixed point and either a single uniform cycle type of length `2 * (N - 1)`
when the strict arity `N = orderOf (a ^ 2) + 1` is odd, or two distinct uniform cycle types of
lengths `N - 1` and `2 * (N - 1)` when `N` is even. -/
theorem oneCycle {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) {a : (ZMod p)ˣ} (ha : IsPanmagicUnit a) :
    let N := orderOf (a ^ 2) + 1
    let C : Set (Equiv.Perm (ZMod p)) :=
      (fun δ ↦ linPerm a * δ) '' (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p)))
    (Odd N →
      (∀ σ ∈ C, Fintype.card (Function.fixedPoints σ) = 1 ∧
          σ.cycleType = Multiset.replicate ((p - 1) / (2 * (N - 1))) (2 * (N - 1))) ∧
        (∀ σ₁ ∈ C, ∀ σ₂ ∈ C, σ₁.cycleType = σ₂.cycleType)) ∧
    (Even N →
      let c₁ := Multiset.replicate ((p - 1) / (N - 1)) (N - 1)
      let c₂ := Multiset.replicate ((p - 1) / (2 * (N - 1))) (2 * (N - 1))
      c₁ ≠ c₂ ∧
        (∀ σ ∈ C, Fintype.card (Function.fixedPoints σ) = 1 ∧
          (σ.cycleType = c₁ ∨ σ.cycleType = c₂)) ∧
        (∃ σ₁ ∈ C, σ₁.cycleType = c₁) ∧
        (∃ σ₂ ∈ C, σ₂.cycleType = c₂)) :=
  ⟨fun hodd ↦ oneCycle_of_odd ha hodd, fun heven ↦ oneCycle_of_even hp5 ha heven⟩

/-- Every nontrivial cycle of a panmagic affine permutation over a prime `p` has length at least
`3`. -/
theorem three_le_of_mem_cycleType_of_isPanmagicPerm_of_mem_affine {p : ℕ} [Fact p.Prime]
    {σ : Equiv.Perm (ZMod p)} (hσ : σ ∈ affinePermSubgroup p) (hpan : IsPanmagicPerm σ)
    {c : ℕ} (hc : c ∈ σ.cycleType) : 3 ≤ c := by
  obtain ⟨a, b, rfl⟩ := mem_affinePermSubgroup_iff.mp hσ
  have ha : IsPanmagicUnit a := (isPanmagicPerm_affPerm_iff a b).mp hpan
  rw [cycleType_affPerm b ha.1] at hc
  rw [mem_cycleType_linPerm_eq hc]
  have hsq : a ^ 2 ≠ 1 := (isPanmagicUnit_iff_sq_ne_one a).mp ha
  have h1 : a ≠ 1 := ((isPanmagicUnit_iff_ne_one_and_ne_neg_one a).mp ha).1
  have hpos : 0 < orderOf a := orderOf_pos a
  have hne1 : orderOf a ≠ 1 := mt orderOf_eq_one_iff.mp h1
  have hne2 : orderOf a ≠ 2 := fun h2 ↦ hsq (h2 ▸ pow_orderOf_eq_one a)
  omega

/-- No panmagic affine permutation over a prime `p` has a `2`-cycle in its cycle type. -/
theorem not_two_mem_cycleType_of_isPanmagicPerm_of_mem_affine {p : ℕ} [Fact p.Prime]
    {σ : Equiv.Perm (ZMod p)} (hσ : σ ∈ affinePermSubgroup p) (hpan : IsPanmagicPerm σ) :
    2 ∉ σ.cycleType := fun h2 ↦ by
  have h3 := three_le_of_mem_cycleType_of_isPanmagicPerm_of_mem_affine hσ hpan h2
  omega

/-- No panmagic affine permutation over a prime `p` is a transposition. -/
theorem not_isSwap_of_isPanmagicPerm_of_mem_affine {p : ℕ} [Fact p.Prime]
    {σ : Equiv.Perm (ZMod p)} (hσ : σ ∈ affinePermSubgroup p) (hpan : IsPanmagicPerm σ) :
    ¬ σ.IsSwap := by
  rw [Equiv.Perm.isSwap_iff_cycleType]
  intro hswap
  have h2 : 2 ∈ σ.cycleType := by
    rw [hswap]
    exact Multiset.mem_singleton_self 2
  exact not_two_mem_cycleType_of_isPanmagicPerm_of_mem_affine hσ hpan h2

/-! ### 5. Parity of `flipPerm`, ternary panmagic cosets, and `4k + 1` TFAE -/

/-- For any odd `n : ℕ` (`[NeZero n]`), the sign of `flipPerm n` is `(-1 : ℤˣ) ^ ((n - 1) / 2)`.
-/
theorem sign_flipPerm_of_odd {n : ℕ} [NeZero n] (hn : Odd n) :
    Equiv.Perm.sign (flipPerm n) = (-1 : ℤˣ) ^ ((n - 1) / 2) := by
  have hsq : flipPerm n ^ 2 = 1 := by
    rw [sq, flipPerm_sq]
  rw [Equiv.Perm.sign_of_pow_two_eq_one hsq, ZMod.card]
  have hnot2 : ¬ 2 ∣ n := by
    obtain ⟨k, rfl⟩ := hn
    omega
  have hcop : Nat.Coprime 2 n := Nat.prime_two.coprime_iff_not_dvd.mpr hnot2
  let u2 : (ZMod n)ˣ := ZMod.unitOfCoprime 2 hcop
  have hfix : Function.fixedPoints (flipPerm n) = {((u2⁻¹ : (ZMod n)ˣ) : ZMod n)} := by
    ext x
    simp only [Function.mem_fixedPoints_iff, flipPerm_apply, Set.mem_singleton_iff]
    have h2 : (u2 : ZMod n) = 2 := ZMod.coe_unitOfCoprime 2 hcop
    constructor
    · intro hx
      have hmul : (u2 : ZMod n) * x = 1 := by
        rw [h2]
        calc
          (2 : ZMod n) * x = (1 - x) + x := by rw [hx]; ring
          _ = 1 := by ring
      have hmul' := congrArg (fun y ↦ ((u2⁻¹ : (ZMod n)ˣ) : ZMod n) * y) hmul
      rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, mul_one] at hmul'
      exact hmul'
    · rintro rfl
      have hmul : (2 : ZMod n) * ((u2⁻¹ : (ZMod n)ˣ) : ZMod n) = 1 := by
        rw [← h2, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      calc
        1 - ((u2⁻¹ : (ZMod n)ˣ) : ZMod n) =
            2 * ((u2⁻¹ : (ZMod n)ˣ) : ZMod n) - ((u2⁻¹ : (ZMod n)ˣ) : ZMod n) := by rw [hmul]
        _ = ((u2⁻¹ : (ZMod n)ˣ) : ZMod n) := by ring
  have hcard : Fintype.card (Function.fixedPoints (flipPerm n)) = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨((u2⁻¹ : (ZMod n)ˣ) : ZMod n), ?_⟩, fun ⟨y, hy⟩ ↦ Subtype.ext ?_⟩
    · rw [hfix, Set.mem_singleton_iff]
    · have hy' : y ∈ Function.fixedPoints (flipPerm n) := hy
      rw [hfix, Set.mem_singleton_iff] at hy'
      exact hy'
  rw [hcard]

private lemma neg_one_zunits_pow_eq_one_iff (m : ℕ) : ((-1 : ℤˣ) ^ m = 1) ↔ Even m := by
  constructor
  · intro hm
    rcases Nat.even_or_odd m with heven | hodd
    · exact heven
    · exfalso
      rw [hodd.neg_one_pow] at hm
      exact absurd hm (by decide)
  · intro hm
    exact hm.neg_one_pow

/-- Any strictly `N`-ary left coset `τ * D_p` (`p` prime) consisting of panmagic permutations must
be an affine panmagic coset (forcing `5 ≤ p` and `τ ∈ affinePermSubgroup p`). -/
theorem mem_affinePermSubgroup_of_isStrictlyNary_leftCoset_dihedral {p : ℕ} [Fact p.Prime]
    {τ : Equiv.Perm (ZMod p)} {N : ℕ}
    (hpan : ∀ σ ∈ (fun δ ↦ τ * δ) ''
      (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p))), IsPanmagicPerm σ)
    (hstrict : ((fun δ ↦ τ * δ) ''
      (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p)))).IsStrictlyNary N) :
    5 ≤ p ∧ τ ∈ affinePermSubgroup p ∧
      IsAffinePanmagicCoset p ((fun δ ↦ τ * δ) ''
        (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p)))) := by
  let C : Set (Equiv.Perm (ZMod p)) :=
    (fun δ ↦ τ * δ) '' (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p)))
  have hτ_mem : τ ∈ C := ⟨1, one_mem _, mul_one _⟩
  have hτ_pan : IsPanmagicPerm τ := hpan τ hτ_mem
  have h23 : ¬ 2 ∣ p ∧ ¬ 3 ∣ p := (exists_isPanmagicPerm_iff p).mp ⟨τ, hτ_pan⟩
  have hp : p.Prime := Fact.out
  have hp5 : 5 ≤ p := by
    have hp2 : 2 ≤ p := hp.two_le
    have hne2 : p ≠ 2 := fun h ↦ by
      rw [h] at h23
      exact h23.1 dvd_rfl
    have hne3 : p ≠ 3 := fun h ↦ by
      rw [h] at h23
      exact h23.2 dvd_rfl
    have hne4 : p ≠ 4 := fun h ↦ absurd (h ▸ hp) (by decide)
    omega
  have hN2 : 2 ≤ N := hstrict.two_le
  have hNary : C.IsNarySubgroup N :=
    Set.IsNarySubgroup.of_finite hN2 (Set.toFinite C) hstrict.isClosedUnderNaryMul
  obtain ⟨H, hH⟩ := hNary.exists_subgroup_postAssociate hN2 ⟨τ, hτ_mem⟩
  have hcos : (fun h ↦ τ * h) '' (H : Set (Equiv.Perm (ZMod p))) = C := by
    rw [hH]
    exact hNary.leftCoset_postAssociate hN2 hτ_mem
  have hH_eq : H = dihedralPermSubgroup p := by
    ext δ
    have himg : τ * δ ∈ (fun h ↦ τ * h) '' (H : Set (Equiv.Perm (ZMod p))) ↔
        τ * δ ∈ (fun d ↦ τ * d) ''
          (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p))) := by
      rw [hcos]
    simp only [Set.mem_image, SetLike.mem_coe, mul_right_inj, exists_eq_right] at himg
    exact himg
  have hD_post : (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p))) = C.postAssociate N :=
    hH_eq ▸ hH
  have hnorm : ((dihedralPermSubgroup p).subgroupOf C.postCover).Normal :=
    hNary.normal_postAssociate_subgroupOf_postCover hN2 hD_post
  have hτ_cov : τ ∈ C.postCover := Set.subset_postCover C hτ_mem
  have hD_le_cov : dihedralPermSubgroup p ≤ C.postCover := by
    intro δ hδ
    have hτδ : τ * δ ∈ C.postCover := Set.subset_postCover C ⟨δ, hδ, rfl⟩
    simpa using C.postCover.mul_mem (C.postCover.inv_mem hτ_cov) hτδ
  have hτ_norm : τ ∈ Subgroup.normalizer (dihedralPermSubgroup p) := by
    rw [Subgroup.mem_normalizer_iff]
    intro δ
    constructor
    · intro hδ
      have hconj := hnorm.conj_mem ⟨δ, hD_le_cov hδ⟩ hδ ⟨τ, hτ_cov⟩
      rw [Subgroup.mem_subgroupOf] at hconj
      exact hconj
    · intro hconj
      have hconj2 := hnorm.conj_mem ⟨τ * δ * τ⁻¹, hD_le_cov hconj⟩ hconj
        ⟨τ⁻¹, C.postCover.inv_mem hτ_cov⟩
      rw [Subgroup.mem_subgroupOf] at hconj2
      simpa [mul_assoc] using hconj2
  rw [normalizer_dihedralPermSubgroup (by omega)] at hτ_norm
  exact ⟨hp5, hτ_norm, ⟨τ, hτ_norm, rfl, hpan⟩⟩

/-- In any strictly ternary panmagic coset of `D_p` (`p` prime), every permutation has one fixed
point and cycle type `Multiset.replicate ((p - 1) / 4) 4`. -/
theorem cycleType_of_strictlyTernary_panmagicCoset {p : ℕ} [Fact p.Prime]
    {τ : Equiv.Perm (ZMod p)}
    (hpan : ∀ σ ∈ (fun δ ↦ τ * δ) ''
      (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p))), IsPanmagicPerm σ)
    (hstrict : ((fun δ ↦ τ * δ) ''
      (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p)))).IsStrictlyNary 3)
    {σ : Equiv.Perm (ZMod p)}
    (hσ : σ ∈ (fun δ ↦ τ * δ) '' (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p)))) :
    Fintype.card (Function.fixedPoints σ) = 1 ∧
      σ.cycleType = Multiset.replicate ((p - 1) / 4) 4 := by
  obtain ⟨hp5, -, haff⟩ := mem_affinePermSubgroup_of_isStrictlyNary_leftCoset_dihedral hpan hstrict
  obtain ⟨a, ha, heq⟩ := isAffinePanmagicCoset_iff_exists_linPerm.mp haff
  have hstrict_a := (primeStrictArity hp5 ha).2.2.2.1
  rw [heq] at hstrict hσ
  have hN : 3 = orderOf (a ^ 2) + 1 := isStrictlyNary_unique hstrict hstrict_a
  have hord : orderOf (a ^ 2) = 2 := by omega
  have hodd : Odd (orderOf (a ^ 2) + 1) := by
    rw [hord]
    decide
  have hres := (oneCycle_of_odd ha hodd).1 σ hσ
  rwa [hord] at hres

/-- Affine-coset phrasing of `cycleType_of_strictlyTernary_panmagicCoset`. -/
theorem cycleType_of_isAffinePanmagicCoset_strictlyTernary {p : ℕ} [Fact p.Prime]
    {C : Set (Equiv.Perm (ZMod p))} (haff : IsAffinePanmagicCoset p C)
    (hstrict : C.IsStrictlyNary 3) {σ : Equiv.Perm (ZMod p)} (hσ : σ ∈ C) :
    Fintype.card (Function.fixedPoints σ) = 1 ∧
      σ.cycleType = Multiset.replicate ((p - 1) / 4) 4 := by
  obtain ⟨τ, _, rfl, hpan⟩ := haff
  exact cycleType_of_strictlyTernary_panmagicCoset hpan hstrict hσ

private lemma tfae_four {a b c d : Prop} (hab : a → b) (hbc : b → c)
    (hcd : c → d) (hda : d → a) : List.TFAE [a, b, c, d] := by
  simp only [List.TFAE, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨⟨trivial, ⟨hab, fun h ↦ hda (hcd (hbc h))⟩, ⟨fun h ↦ hbc (hab h), fun h ↦ hda (hcd h)⟩,
      ⟨fun h ↦ hcd (hbc (hab h)), hda⟩⟩,
    ⟨⟨fun h ↦ hda (hcd (hbc h)), hab⟩, trivial, ⟨hbc, fun h ↦ hab (hda (hcd h))⟩,
      ⟨fun h ↦ hcd (hbc h), fun h ↦ hab (hda h)⟩⟩,
    ⟨⟨fun h ↦ hda (hcd h), fun h ↦ hbc (hab h)⟩, ⟨fun h ↦ hab (hda (hcd h)), hbc⟩, trivial,
      ⟨hcd, fun h ↦ hbc (hab (hda h))⟩⟩,
    ⟨⟨hda, fun h ↦ hcd (hbc (hab h))⟩, ⟨fun h ↦ hab (hda h), fun h ↦ hcd (hbc h)⟩,
      ⟨fun h ↦ hbc (hab (hda h)), hcd⟩, trivial⟩⟩

private lemma tfae_five {a b c d e : Prop} (h12 : a ↔ b) (h13 : a ↔ c) (h14 : a ↔ d)
    (h15 : a ↔ e) : List.TFAE [a, b, c, d, e] := by
  simp only [List.TFAE, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨⟨trivial, h12, h13, h14, h15⟩,
    ⟨h12.symm, trivial, h12.symm.trans h13, h12.symm.trans h14, h12.symm.trans h15⟩,
    ⟨h13.symm, h13.symm.trans h12, trivial, h13.symm.trans h14, h13.symm.trans h15⟩,
    ⟨h14.symm, h14.symm.trans h12, h14.symm.trans h13, trivial, h14.symm.trans h15⟩,
    ⟨h15.symm, h15.symm.trans h12, h15.symm.trans h13, h15.symm.trans h14, trivial⟩⟩

/-- Equivalence characterizing primes `p ≡ 1 (mod 4)` via unrestricted left panmagic cosets of
`D_p`: constant cycle type, strictly odd arity, strict ternarity, and `p = 4 * k + 1` (`0 < k`).
-/
theorem four_k_add_one_tfae (p : ℕ) [Fact p.Prime] :
    List.TFAE [
      ∃ τ : Equiv.Perm (ZMod p),
        (∀ σ ∈ (fun δ ↦ τ * δ) '' (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p))),
          IsPanmagicPerm σ) ∧
        ∀ σ₁ ∈ (fun δ ↦ τ * δ) '' (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p))),
        ∀ σ₂ ∈ (fun δ ↦ τ * δ) '' (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p))),
          σ₁.cycleType = σ₂.cycleType,
      ∃ τ : Equiv.Perm (ZMod p), ∃ N : ℕ, Odd N ∧
        (∀ σ ∈ (fun δ ↦ τ * δ) '' (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p))),
          IsPanmagicPerm σ) ∧
        ((fun δ ↦ τ * δ) '' (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p)))).IsStrictlyNary N,
      ∃ τ : Equiv.Perm (ZMod p),
        (∀ σ ∈ (fun δ ↦ τ * δ) '' (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p))),
          IsPanmagicPerm σ) ∧
        ((fun δ ↦ τ * δ) '' (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p)))).IsStrictlyNary 3,
      ∃ k : ℕ, 0 < k ∧ p = 4 * k + 1
    ] := by
  have hp : p.Prime := Fact.out
  have h14 : (∃ τ : Equiv.Perm (ZMod p),
      (∀ σ ∈ (fun δ ↦ τ * δ) '' (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p))),
        IsPanmagicPerm σ) ∧
      ∀ σ₁ ∈ (fun δ ↦ τ * δ) '' (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p))),
      ∀ σ₂ ∈ (fun δ ↦ τ * δ) '' (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p))),
        σ₁.cycleType = σ₂.cycleType) → ∃ k : ℕ, 0 < k ∧ p = 4 * k + 1 := by
    rintro ⟨τ, hpan, hsame⟩
    have hτ_mem : τ ∈ (fun δ ↦ τ * δ) ''
        (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p))) :=
      ⟨1, one_mem _, mul_one _⟩
    have hτ_flip_mem : τ * flipPerm p ∈ (fun δ ↦ τ * δ) ''
        (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p))) :=
      ⟨flipPerm p, flipPerm_mem_dihedralPermSubgroup p, rfl⟩
    have h23 : ¬ 2 ∣ p ∧ ¬ 3 ∣ p := (exists_isPanmagicPerm_iff p).mp ⟨τ, hpan τ hτ_mem⟩
    have hp5 : 5 ≤ p := by
      have hp2 : 2 ≤ p := hp.two_le
      have hne2 : p ≠ 2 := fun h ↦ by
        rw [h] at h23
        exact h23.1 dvd_rfl
      have hne3 : p ≠ 3 := fun h ↦ by
        rw [h] at h23
        exact h23.2 dvd_rfl
      have hne4 : p ≠ 4 := fun h ↦ absurd (h ▸ hp) (by decide)
      omega
    have hodd_p : Odd p := hp.odd_of_ne_two (by omega)
    have hcyc : τ.cycleType = (τ * flipPerm p).cycleType := hsame τ hτ_mem _ hτ_flip_mem
    have hsign_eq : Equiv.Perm.sign τ = Equiv.Perm.sign (τ * flipPerm p) := by
      rw [Equiv.Perm.sign_of_cycleType, Equiv.Perm.sign_of_cycleType, hcyc]
    have hflip_one : Equiv.Perm.sign (flipPerm p) = 1 := by
      calc
        Equiv.Perm.sign (flipPerm p) =
            (Equiv.Perm.sign τ)⁻¹ * (Equiv.Perm.sign τ * Equiv.Perm.sign (flipPerm p)) :=
          (inv_mul_cancel_left _ _).symm
        _ = (Equiv.Perm.sign τ)⁻¹ * Equiv.Perm.sign τ := by
            rw [← Equiv.Perm.sign_mul, ← hsign_eq]
        _ = 1 := inv_mul_cancel _
    rw [sign_flipPerm_of_odd hodd_p, neg_one_zunits_pow_eq_one_iff] at hflip_one
    obtain ⟨k, hk⟩ := hflip_one
    have h2div : 2 * ((p - 1) / 2) = p - 1 := by
      obtain ⟨m, rfl⟩ := hodd_p
      omega
    have hp_eq : p = 4 * k + 1 := by omega
    refine ⟨k, ?_, hp_eq⟩
    omega
  have h43 : (∃ k : ℕ, 0 < k ∧ p = 4 * k + 1) →
      ∃ τ : Equiv.Perm (ZMod p),
        (∀ σ ∈ (fun δ ↦ τ * δ) '' (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p))),
          IsPanmagicPerm σ) ∧
        ((fun δ ↦ τ * δ) ''
          (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p)))).IsStrictlyNary 3 := by
    rintro ⟨k, hk, hp_eq⟩
    have hp5 : 5 ≤ p := by omega
    obtain ⟨C, haff, hstrict⟩ :=
      (exists_isAffinePanmagicCoset_isStrictlyNary_three_iff_nat hp5).mpr ⟨k, hk, hp_eq⟩
    obtain ⟨τ, -, rfl, hpan⟩ := haff
    exact ⟨τ, hpan, hstrict⟩
  have h31 : (∃ τ : Equiv.Perm (ZMod p),
      (∀ σ ∈ (fun δ ↦ τ * δ) '' (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p))),
        IsPanmagicPerm σ) ∧
      ((fun δ ↦ τ * δ) ''
        (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p)))).IsStrictlyNary 3) →
      ∃ τ : Equiv.Perm (ZMod p),
        (∀ σ ∈ (fun δ ↦ τ * δ) '' (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p))),
          IsPanmagicPerm σ) ∧
        ∀ σ₁ ∈ (fun δ ↦ τ * δ) '' (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p))),
        ∀ σ₂ ∈ (fun δ ↦ τ * δ) '' (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p))),
          σ₁.cycleType = σ₂.cycleType := by
    rintro ⟨τ, hpan, hstrict⟩
    refine ⟨τ, hpan, fun σ₁ hσ₁ σ₂ hσ₂ ↦ ?_⟩
    rw [(cycleType_of_strictlyTernary_panmagicCoset hpan hstrict hσ₁).2,
      (cycleType_of_strictlyTernary_panmagicCoset hpan hstrict hσ₂).2]
  have h32 : (∃ τ : Equiv.Perm (ZMod p),
      (∀ σ ∈ (fun δ ↦ τ * δ) '' (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p))),
        IsPanmagicPerm σ) ∧
      ((fun δ ↦ τ * δ) ''
        (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p)))).IsStrictlyNary 3) →
      ∃ τ : Equiv.Perm (ZMod p), ∃ N : ℕ, Odd N ∧
        (∀ σ ∈ (fun δ ↦ τ * δ) '' (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p))),
          IsPanmagicPerm σ) ∧
        ((fun δ ↦ τ * δ) ''
          (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p)))).IsStrictlyNary N := by
    rintro ⟨τ, hpan, hstrict⟩
    exact ⟨τ, 3, by decide, hpan, hstrict⟩
  have h24 : (∃ τ : Equiv.Perm (ZMod p), ∃ N : ℕ, Odd N ∧
      (∀ σ ∈ (fun δ ↦ τ * δ) '' (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p))),
        IsPanmagicPerm σ) ∧
      ((fun δ ↦ τ * δ) ''
        (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p)))).IsStrictlyNary N) →
      ∃ k : ℕ, 0 < k ∧ p = 4 * k + 1 := by
    rintro ⟨τ, N, hoddN, hpan, hstrict⟩
    obtain ⟨hp5, -, haff⟩ :=
      mem_affinePermSubgroup_of_isStrictlyNary_leftCoset_dihedral hpan hstrict
    obtain ⟨a, ha, heq⟩ := isAffinePanmagicCoset_iff_exists_linPerm.mp haff
    have hstrict_a := (primeStrictArity hp5 ha).2.2.2.1
    rw [heq] at hstrict
    have hN : N = orderOf (a ^ 2) + 1 := isStrictlyNary_unique hstrict hstrict_a
    have heven : Even (orderOf (a ^ 2)) := by
      rw [hN, Nat.odd_add_one] at hoddN
      exact Nat.not_odd_iff_even.mp hoddN
    obtain ⟨horda, -⟩ := orderOf_eq_two_mul_orderOf_sq_of_even a heven
    obtain ⟨m, hm⟩ := heven
    have hord_eq : orderOf a = 4 * m := by
      rw [horda, hm]
      ring
    have hdvd : 4 * m ∣ p - 1 := hord_eq ▸ orderOf_dvd_sub_one a
    obtain ⟨q, hq⟩ := hdvd
    have hp_eq : p = 4 * (m * q) + 1 := by
      have : p - 1 = 4 * (m * q) := by
        rw [hq]
        ring
      omega
    exact ⟨m * q, by omega, hp_eq⟩
  exact tfae_four (fun h ↦ h32 (h43 (h14 h))) (fun h ↦ h43 (h24 h)) (fun h ↦ h14 (h31 h))
    (fun h ↦ h31 (h43 h))

private lemma exists_nat_pos_eq_four_mul_add_one_iff_exists_int {p : ℕ} (hp : p.Prime) :
    (∃ k : ℕ, 0 < k ∧ p = 4 * k + 1) ↔ ∃ k : ℤ, (p : ℤ) = 4 * k + 1 := by
  constructor
  · rintro ⟨k, -, hk⟩
    refine ⟨(k : ℤ), ?_⟩
    zify at hk
    exact hk
  · rintro ⟨k, hk⟩
    have hp2 : 2 ≤ p := hp.two_le
    have hkpos : 0 < k := by omega
    refine ⟨k.toNat, by omega, ?_⟩
    have hkeq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hkpos.le
    zify
    rw [hkeq]
    exact hk

/-- Integer-parameter variant of `four_k_add_one_tfae`. -/
theorem four_k_add_one_tfae_int (p : ℕ) [Fact p.Prime] :
    List.TFAE [
      ∃ τ : Equiv.Perm (ZMod p),
        (∀ σ ∈ (fun δ ↦ τ * δ) '' (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p))),
          IsPanmagicPerm σ) ∧
        ∀ σ₁ ∈ (fun δ ↦ τ * δ) '' (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p))),
        ∀ σ₂ ∈ (fun δ ↦ τ * δ) '' (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p))),
          σ₁.cycleType = σ₂.cycleType,
      ∃ τ : Equiv.Perm (ZMod p), ∃ N : ℕ, Odd N ∧
        (∀ σ ∈ (fun δ ↦ τ * δ) '' (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p))),
          IsPanmagicPerm σ) ∧
        ((fun δ ↦ τ * δ) '' (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p)))).IsStrictlyNary N,
      ∃ τ : Equiv.Perm (ZMod p),
        (∀ σ ∈ (fun δ ↦ τ * δ) '' (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p))),
          IsPanmagicPerm σ) ∧
        ((fun δ ↦ τ * δ) '' (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p)))).IsStrictlyNary 3,
      ∃ k : ℤ, (p : ℤ) = 4 * k + 1
    ] := by
  have ht := four_k_add_one_tfae p
  have hnat_int := exists_nat_pos_eq_four_mul_add_one_iff_exists_int (Fact.out : p.Prime)
  exact tfae_four ((ht.out 1 2).mp) ((ht.out 2 3).mp)
    (fun h ↦ hnat_int.mp ((ht.out 3 4).mp h))
    (fun h ↦ (ht.out 4 1).mp (hnat_int.mpr h))

/-- Affine panmagic coset equivalence characterizing primes `p ≡ 1 (mod 4)` (including both `ℕ`
and `ℤ` forms of `p = 4 * k + 1`). -/
theorem four_k_add_one_tfae_affine (p : ℕ) [Fact p.Prime] :
    List.TFAE [
      ∃ C : Set (Equiv.Perm (ZMod p)), IsAffinePanmagicCoset p C ∧
        ∀ σ₁ ∈ C, ∀ σ₂ ∈ C, σ₁.cycleType = σ₂.cycleType,
      ∃ C : Set (Equiv.Perm (ZMod p)), ∃ N : ℕ, Odd N ∧
        IsAffinePanmagicCoset p C ∧ C.IsStrictlyNary N,
      ∃ C : Set (Equiv.Perm (ZMod p)),
        IsAffinePanmagicCoset p C ∧ C.IsStrictlyNary 3,
      ∃ k : ℕ, 0 < k ∧ p = 4 * k + 1,
      ∃ k : ℤ, (p : ℤ) = 4 * k + 1
    ] := by
  have ht := four_k_add_one_tfae p
  have hnat_int := exists_nat_pos_eq_four_mul_add_one_iff_exists_int (Fact.out : p.Prime)
  have h14 : (∃ C : Set (Equiv.Perm (ZMod p)), IsAffinePanmagicCoset p C ∧
      ∀ σ₁ ∈ C, ∀ σ₂ ∈ C, σ₁.cycleType = σ₂.cycleType) ↔
      ∃ k : ℕ, 0 < k ∧ p = 4 * k + 1 := by
    constructor
    · rintro ⟨C, ⟨τ, _, rfl, hpan⟩, hsame⟩
      refine (ht.out 1 4).mp ?_
      exact ⟨τ, hpan, hsame⟩
    · intro hk
      obtain ⟨τ, hpan, hstrict⟩ := (ht.out 4 3).mp hk
      obtain ⟨-, -, haff⟩ :=
        mem_affinePermSubgroup_of_isStrictlyNary_leftCoset_dihedral hpan hstrict
      refine ⟨(fun δ ↦ τ * δ) '' (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p))), haff,
        fun σ₁ hσ₁ σ₂ hσ₂ ↦ ?_⟩
      rw [(cycleType_of_strictlyTernary_panmagicCoset hpan hstrict hσ₁).2,
        (cycleType_of_strictlyTernary_panmagicCoset hpan hstrict hσ₂).2]
  have h24 : (∃ C : Set (Equiv.Perm (ZMod p)), ∃ N : ℕ, Odd N ∧
      IsAffinePanmagicCoset p C ∧ C.IsStrictlyNary N) ↔
      ∃ k : ℕ, 0 < k ∧ p = 4 * k + 1 := by
    constructor
    · rintro ⟨C, N, hodd, ⟨τ, _, rfl, hpan⟩, hstrict⟩
      refine (ht.out 2 4).mp ?_
      exact ⟨τ, N, hodd, hpan, hstrict⟩
    · intro hk
      obtain ⟨τ, hpan, hstrict⟩ := (ht.out 4 3).mp hk
      obtain ⟨-, -, haff⟩ :=
        mem_affinePermSubgroup_of_isStrictlyNary_leftCoset_dihedral hpan hstrict
      exact ⟨(fun δ ↦ τ * δ) '' (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p))), 3,
        by decide, haff, hstrict⟩
  have h34 : (∃ C : Set (Equiv.Perm (ZMod p)),
      IsAffinePanmagicCoset p C ∧ C.IsStrictlyNary 3) ↔
      ∃ k : ℕ, 0 < k ∧ p = 4 * k + 1 := by
    constructor
    · rintro ⟨C, ⟨τ, _, rfl, hpan⟩, hstrict⟩
      refine (ht.out 3 4).mp ?_
      exact ⟨τ, hpan, hstrict⟩
    · intro hk
      obtain ⟨τ, hpan, hstrict⟩ := (ht.out 4 3).mp hk
      obtain ⟨-, -, haff⟩ :=
        mem_affinePermSubgroup_of_isStrictlyNary_leftCoset_dihedral hpan hstrict
      exact ⟨(fun δ ↦ τ * δ) '' (dihedralPermSubgroup p : Set (Equiv.Perm (ZMod p))),
        haff, hstrict⟩
  exact tfae_five (h14.trans h24.symm) (h14.trans h34.symm) h14 (h14.trans hnat_int)

/-! ### 6. Concrete nontrivial witnesses at `p = 5` and `p = 7` -/

/-- Witness at `p = 5`: `linPerm 2 * D_5` is a strictly ternary affine panmagic coset in which
every permutation has one fixed point and a single `4`-cycle (`cycleType = {4}`). -/
theorem witness_cycleType_five :
    let a : (ZMod 5)ˣ := ZMod.unitOfCoprime 2 (by decide)
    let C : Set (Equiv.Perm (ZMod 5)) :=
      (fun δ ↦ linPerm a * δ) '' (dihedralPermSubgroup 5 : Set (Equiv.Perm (ZMod 5)))
    IsAffinePanmagicCoset 5 C ∧
      C.IsStrictlyNary 3 ∧
      ∀ σ ∈ C, Fintype.card (Function.fixedPoints σ) = 1 ∧
        σ.cycleType = {4} ∧
        σ.fullCycleType = {4, 1} := by
  intro a C
  have haval : (a : ZMod 5) = 2 := ZMod.coe_unitOfCoprime 2 (by decide)
  have ha : IsPanmagicUnit a := by
    rw [isPanmagicUnit_iff]
    have hm : (a : ZMod 5) - 1 = (1 : ℕ) := by
      rw [haval]
      decide
    have hp : (a : ZMod 5) + 1 = (3 : ℕ) := by
      rw [haval]
      decide
    rw [hm, hp, ZMod.isUnit_iff_coprime, ZMod.isUnit_iff_coprime]
    exact ⟨by decide, by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hord2 : orderOf (a ^ 2) = 2 := by
    rw [orderOf_eq_iff (by decide)]
    refine ⟨by decide, fun m hm hpos hpow ↦ ?_⟩
    interval_cases m
    exact absurd hpow (by decide)
  have haff : IsAffinePanmagicCoset 5 C := (isAffinePanmagicCoset_linPerm_iff a).mpr ha
  have hstr : C.IsStrictlyNary 3 := by
    have h := (primeStrictArity (p := 5) (by decide) ha).2.2.2.1
    rwa [hord2] at h
  refine ⟨haff, hstr, fun σ hσ ↦ ?_⟩
  have hcyc := cycleType_of_isAffinePanmagicCoset_strictlyTernary haff hstr hσ
  have hfull : σ.fullCycleType = {4, 1} := by
    rw [Equiv.Perm.fullCycleType_def, Equiv.Perm.parts_partition, hcyc.2]
    have hsup : σ.support.card = 4 := by
      rw [← Equiv.Perm.sum_cycleType, hcyc.2]
      decide
    rw [ZMod.card, hsup]
    decide
  exact ⟨hcyc.1, by simpa using hcyc.2, hfull⟩

/-- Non-degenerate witness at `p = 7`: `linPerm 2 * D_7` is a strictly `4`-ary affine panmagic
coset containing permutations of two distinct cycle types `{3, 3}` (realized by `linPerm 2`) and
`{6}` (realized by `linPerm (-2)`), each with one fixed point. -/
theorem witness_cycleType_seven :
    let a : (ZMod 7)ˣ := ZMod.unitOfCoprime 2 (by decide)
    let C : Set (Equiv.Perm (ZMod 7)) :=
      (fun δ ↦ linPerm a * δ) '' (dihedralPermSubgroup 7 : Set (Equiv.Perm (ZMod 7)))
    IsAffinePanmagicCoset 7 C ∧
      C.IsStrictlyNary 4 ∧
      ({3, 3} : Multiset ℕ) ≠ {6} ∧
      (∀ σ ∈ C, Fintype.card (Function.fixedPoints σ) = 1 ∧
        (σ.cycleType = {3, 3} ∨ σ.cycleType = {6})) ∧
      (linPerm a ∈ C ∧ (linPerm a).cycleType = {3, 3} ∧
        (linPerm a).fullCycleType = {3, 3, 1}) ∧
      (linPerm (-a) ∈ C ∧ (linPerm (-a)).cycleType = {6} ∧
        (linPerm (-a)).fullCycleType = {6, 1}) := by
  intro a C
  have haval : (a : ZMod 7) = 2 := ZMod.coe_unitOfCoprime 2 (by decide)
  have ha : IsPanmagicUnit a := by
    rw [isPanmagicUnit_iff]
    have hm : (a : ZMod 7) - 1 = (1 : ℕ) := by
      rw [haval]
      decide
    have hp : (a : ZMod 7) + 1 = (3 : ℕ) := by
      rw [haval]
      decide
    rw [hm, hp, ZMod.isUnit_iff_coprime, ZMod.isUnit_iff_coprime]
    exact ⟨by decide, by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hord2 : orderOf (a ^ 2) = 3 := by
    rw [orderOf_eq_iff (by decide)]
    refine ⟨by decide, fun m hm hpos hpow ↦ ?_⟩
    interval_cases m
    · exact absurd hpow (by decide)
    · exact absurd hpow (by decide)
  have horda : orderOf a = 3 := by
    rw [orderOf_eq_iff (by decide)]
    refine ⟨by decide, fun m hm hpos hpow ↦ ?_⟩
    interval_cases m
    · exact absurd hpow (by decide)
    · exact absurd hpow (by decide)
  have hordneg : orderOf (-a) = 6 := by
    rw [orderOf_eq_iff (by decide)]
    refine ⟨by decide, fun m hm hpos hpow ↦ ?_⟩
    interval_cases m
    · exact absurd hpow (by decide)
    · exact absurd hpow (by decide)
    · exact absurd hpow (by decide)
    · exact absurd hpow (by decide)
    · exact absurd hpow (by decide)
  have haff : IsAffinePanmagicCoset 7 C := (isAffinePanmagicCoset_linPerm_iff a).mpr ha
  have hstr : C.IsStrictlyNary 4 := by
    have h := (primeStrictArity (p := 7) (by decide) ha).2.2.2.1
    rwa [hord2] at h
  have hca : (linPerm a).cycleType = {3, 3} := by
    rw [cycleType_linPerm ha, horda]
    decide
  have hfa : (linPerm a).fullCycleType = {3, 3, 1} := by
    rw [fullCycleType_linPerm ha, horda]
    decide
  have hcneg : (linPerm (-a)).cycleType = {6} := by
    rw [cycleType_linPerm ha.neg, hordneg]
    decide
  have hfneg : (linPerm (-a)).fullCycleType = {6, 1} := by
    rw [fullCycleType_linPerm ha.neg, hordneg]
    decide
  have hne : ({3, 3} : Multiset ℕ) ≠ {6} := by decide
  refine ⟨haff, hstr, hne, fun σ hσ ↦ ⟨card_fixedPoints_mem_leftCoset_linPerm_dihedral ha hσ, ?_⟩,
    ⟨linPerm_mem_leftCoset_linPerm_dihedral 7 a, hca, hfa⟩,
    ⟨linPerm_neg_mem_leftCoset_linPerm_dihedral 7 a, hcneg, hfneg⟩⟩
  rcases cycleType_mem_leftCoset_linPerm_dihedral ha hσ with h | h
  · exact Or.inl (h.trans hca)
  · exact Or.inr (h.trans hcneg)

/-- Because `7` is not of the form `4 * k + 1`, no panmagic left coset of `D_7` has all
permutations of the same cycle type. -/
theorem not_exists_same_cycleType_panmagicCoset_seven :
    ¬ ∃ τ : Equiv.Perm (ZMod 7),
      (∀ σ ∈ (fun δ ↦ τ * δ) '' (dihedralPermSubgroup 7 : Set (Equiv.Perm (ZMod 7))),
        IsPanmagicPerm σ) ∧
      ∀ σ₁ ∈ (fun δ ↦ τ * δ) '' (dihedralPermSubgroup 7 : Set (Equiv.Perm (ZMod 7))),
      ∀ σ₂ ∈ (fun δ ↦ τ * δ) '' (dihedralPermSubgroup 7 : Set (Equiv.Perm (ZMod 7))),
        σ₁.cycleType = σ₂.cycleType := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  intro h
  obtain ⟨k, -, hk⟩ := ((four_k_add_one_tfae 7).out 1 4).mp h
  omega

end Papers.arxiv_2606_22221
