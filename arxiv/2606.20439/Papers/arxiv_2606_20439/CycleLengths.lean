module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan Chen, Ken Ono, Richard E. Schwartz,
   Dinesh S. Thakur, "Four-digit Kaprekar dynamics in odd bases", arXiv:2606.20439,
   https://arxiv.org/abs/2606.20439. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_20439/README.md.
-/

public import Mathlib.Data.Nat.Totient
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.NumberTheory.Divisors
public import Papers.arxiv_2606_20439.ProjectiveModel

import Mathlib.Data.Sym.Sym2.Card
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Cycle Lengths, Divisor Strata, and Extremal Bases

This module completes the cycle-length and cycle-count analysis for four-digit Kaprekar dynamics
in odd bases under standard Lean axioms. It defines the projective order `λ(n)` of `2` modulo
odd integers, proves the order and totient bounds (`lem:orderbound`, `lem:lambdabound`,
`cor:primeonly`), decomposes `ProjRes B` into divisor strata to establish the explicit cycle-count
formula (`eq:cycle-count`), and deduces the uniqueness classification for all odd bases, the
extremal characterization (`cor:length`), and the prime-base maximal-cycle count
(`cor:primecriterion`).

## Main declarations

- `projOrderTwo`, `twoUnit`, `projOrderTwo_eq_orderOf`, `card_projUnitQuot`: the projective order
  `λ(n)` of `2` and the cardinality `φ(n) / 2` of `(ℤ / nℤ)ˣ / {±1}`.
- `lem_orderbound`, `lem_lambdabound`, `cor_primeonly`: universal upper bounds and prime-base
  necessity for equality.
- `mu`, `permCycleCount_mulLeft`, `projDivisor`, `projDivisorFiberEquiv`,
  `permCycleCount_doublingProj`, `thm_explicit_cycle_counts`: divisor-stratum decomposition and the
  explicit cycle-count formula `N_B(L)`.
- `cor_gt_17_two_cycles`, `cor_unique_cycle_iff`, `cor_length`, `cor_primecriterion`:
  multiplicity for odd `B > 17`, complete classification of unique-cycle odd bases (`B = 3, 5, 7`),
  extremal characterization `c_max(B) = (B - 1) / 2`, and maximal-cycle counts in prime bases.
- `ex_orderbound_nine`, `ex_orderbound_eleven`, `ex_counting_seven`, `ex_counting_eleven`:
  worked base examples (`B = 7, 9, 11`).

## Source correspondence

- `arXiv:2606.20439`, Section 1.3 (`cor:length`, `cor:primecriterion`, base-`5` remark),
  Section 4 (`eq:lambda`, `lem:orderbound`, `lem:lambdabound`, `cor:primeonly`, `ex:orderbound`,
  `eq:mu`, Theorem `Explicit cycle counts`, `eq:cycle-count`, Corollaries `(i)` and `(ii)`),
  and Section 5 (`ex:counting`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2606_20439

public section

/-! ### Projective order of 2 and unit-quotient cardinality -/

/-- Projective order `λ(n)` of `2` modulo `n`: the least positive `m` with `2^m ≡ ±1 (mod n)`. -/
noncomputable def projOrderTwo (n : ℕ) : ℕ :=
  sInf { m : ℕ | 0 < m ∧ ((2 : ZMod n) ^ m = 1 ∨ (2 : ZMod n) ^ m = -1) }

/-- Definitional equation for `projOrderTwo`. -/
theorem projOrderTwo_def (n : ℕ) :
    projOrderTwo n =
      sInf { m : ℕ | 0 < m ∧ ((2 : ZMod n) ^ m = 1 ∨ (2 : ZMod n) ^ m = -1) } := by
  unfold projOrderTwo; rfl

/-- The element `2` as a unit in `ZMod n` for any odd `n`. -/
def twoUnit (n : ℕ) (hn : Odd n) : (ZMod n)ˣ :=
  ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr hn)

/-- Coercion of `twoUnit n hn` to `ZMod n` is `2`. -/
@[simp]
theorem twoUnit_coe (n : ℕ) (hn : Odd n) : ((twoUnit n hn : (ZMod n)ˣ) : ZMod n) = 2 := by
  unfold twoUnit; exact ZMod.coe_unitOfCoprime 2 (Nat.coprime_two_left.mpr hn)

private lemma zmod_units_finite_of_odd {n : ℕ} (hn : Odd n) : Finite (ZMod n)ˣ := by
  have : NeZero n := ⟨hn.pos.ne'⟩; infer_instance

private lemma two_pow_orderOf_twoUnit {n : ℕ} (hn : Odd n) :
    0 < orderOf (twoUnit n hn) ∧ (2 : ZMod n) ^ orderOf (twoUnit n hn) = 1 := by
  have hfin : Finite (ZMod n)ˣ := zmod_units_finite_of_odd hn
  have hord : IsOfFinOrder (twoUnit n hn) := isOfFinOrder_of_finite (twoUnit n hn)
  refine ⟨hord.orderOf_pos, ?_⟩
  simpa only [Units.val_pow_eq_pow_val, twoUnit_coe, Units.val_one] using
    congrArg (fun u : (ZMod n)ˣ ↦ (u : ZMod n)) (pow_orderOf_eq_one (twoUnit n hn))

/-- For every odd `n`, `0 < projOrderTwo n`. -/
theorem projOrderTwo_pos {n : ℕ} (hn : Odd n) : 0 < projOrderTwo n := by
  obtain ⟨hkpos, hk⟩ := two_pow_orderOf_twoUnit hn
  have hmem : projOrderTwo n ∈
      { m : ℕ | 0 < m ∧ ((2 : ZMod n) ^ m = 1 ∨ (2 : ZMod n) ^ m = -1) } := by
    rw [projOrderTwo_def]
    exact Nat.sInf_mem ⟨orderOf (twoUnit n hn), hkpos, Or.inl hk⟩
  exact hmem.1

/-- For every odd `n`, `2 ^ projOrderTwo n = 1` or `2 ^ projOrderTwo n = -1` in `ZMod n`. -/
theorem two_pow_projOrderTwo {n : ℕ} (hn : Odd n) :
    (2 : ZMod n) ^ projOrderTwo n = 1 ∨ (2 : ZMod n) ^ projOrderTwo n = -1 := by
  obtain ⟨hkpos, hk⟩ := two_pow_orderOf_twoUnit hn
  have hmem : projOrderTwo n ∈
      { m : ℕ | 0 < m ∧ ((2 : ZMod n) ^ m = 1 ∨ (2 : ZMod n) ^ m = -1) } := by
    rw [projOrderTwo_def]
    exact Nat.sInf_mem ⟨orderOf (twoUnit n hn), hkpos, Or.inl hk⟩
  exact hmem.2

/-- Minimality property of `projOrderTwo n`. -/
theorem projOrderTwo_le_of_pos_of_pow {n m : ℕ} (hm : 0 < m)
    (hpow : (2 : ZMod n) ^ m = 1 ∨ (2 : ZMod n) ^ m = -1) :
    projOrderTwo n ≤ m := by
  rw [projOrderTwo_def]
  exact Nat.sInf_le ⟨hm, hpow⟩

private lemma mem_zpowers_neg_one_iff {G : Type*} [Group G] [HasDistribNeg G] (u : G) :
    u ∈ Subgroup.zpowers (-1 : G) ↔ u = 1 ∨ u = -1 := by
  constructor
  · rintro ⟨k, rfl⟩
    induction k using Int.induction_on with
    | zero => left; simp
    | succ k ih =>
      dsimp only at ih ⊢
      rw [zpow_add_one]
      rcases ih with h | h <;> rw [h] <;> simp
    | pred k ih =>
      dsimp only at ih ⊢
      rw [zpow_sub_one]
      have hinv : (-1 : G)⁻¹ = -1 := inv_eq_of_mul_eq_one_left (by simp)
      rcases ih with h | h <;> rw [h, hinv] <;> simp
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers (-1 : G)

/-- `projOrderTwo n` equals the order of the class of `2` in `(ZMod n)ˣ ⧸ Subgroup.zpowers (-1)`. -/
theorem projOrderTwo_eq_orderOf {n : ℕ} (hn : Odd n) :
    projOrderTwo n =
      orderOf (QuotientGroup.mk (twoUnit n hn) :
        (ZMod n)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod n)ˣ)) := by
  let K : Subgroup (ZMod n)ˣ := Subgroup.zpowers (-1 : (ZMod n)ˣ)
  let q : (ZMod n)ˣ ⧸ K := QuotientGroup.mk (twoUnit n hn)
  have hfin : Finite (ZMod n)ˣ := zmod_units_finite_of_odd hn
  have hqfin : IsOfFinOrder q := isOfFinOrder_of_finite q
  have hiff : ∀ m : ℕ, q ^ m = 1 ↔ (2 : ZMod n) ^ m = 1 ∨ (2 : ZMod n) ^ m = -1 := by
    intro m
    change (QuotientGroup.mk (twoUnit n hn) : (ZMod n)ˣ ⧸ K) ^ m = 1 ↔ _
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, mem_zpowers_neg_one_iff]
    simp only [Units.ext_iff, Units.val_pow_eq_pow_val, twoUnit_coe, Units.val_one, Units.val_neg]
  apply le_antisymm
  · exact projOrderTwo_le_of_pos_of_pow hqfin.orderOf_pos
      ((hiff (orderOf q)).mp (pow_orderOf_eq_one q))
  · exact orderOf_le_of_pow_eq_one (projOrderTwo_pos hn)
      ((hiff (projOrderTwo n)).mpr (two_pow_projOrderTwo hn))

/-- For odd `n > 1`, `n.totient` is even (`2 ∣ n.totient`). -/
theorem two_dvd_totient_of_odd {n : ℕ} (hn : Odd n) (hn1 : 1 < n) : 2 ∣ n.totient :=
  (Nat.totient_even (by rw [Nat.odd_iff] at hn; omega)).two_dvd

/-- For odd `n > 1`, `(ZMod n)ˣ ⧸ Subgroup.zpowers (-1)` has cardinality `n.totient / 2`. -/
theorem card_projUnitQuot {n : ℕ} (hn : Odd n) (hn1 : 1 < n) :
    Nat.card ((ZMod n)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod n)ˣ)) = n.totient / 2 := by
  have : NeZero n := ⟨by omega⟩
  have hn2 : 2 < n := by rw [Nat.odd_iff] at hn; omega
  have hneg_ne : (-1 : (ZMod n)ˣ) ≠ 1 := by
    intro h
    have hval := congrArg (fun u : (ZMod n)ˣ ↦ (u : ZMod n)) h
    simp only [Units.val_neg, Units.val_one] at hval
    have hz : ((2 : ℕ) : ZMod n) = 0 := by
      have h1 : (1 : ZMod n) = -1 := hval.symm
      calc
        ((2 : ℕ) : ZMod n) = (1 : ZMod n) + 1 := by norm_num
        _ = -1 + 1 := by rw [← h1]
        _ = 0 := neg_add_cancel 1
    rw [ZMod.natCast_eq_zero_iff] at hz
    exact Nat.not_dvd_of_pos_of_lt (by decide) hn2 hz
  have hordK : orderOf (-1 : (ZMod n)ˣ) = 2 := by
    rw [orderOf_eq_iff (by decide)]
    refine ⟨by simp, fun m hm hmpos ↦ ?_⟩
    interval_cases m
    simpa using hneg_ne
  have hcardK : Nat.card (Subgroup.zpowers (-1 : (ZMod n)ˣ)) = 2 := by
    have : Fintype (Subgroup.zpowers (-1 : (ZMod n)ˣ)) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    convert Fintype.card_zpowers (x := (-1 : (ZMod n)ˣ))
    exact hordK.symm
  have hcardG : Nat.card (ZMod n)ˣ = n.totient := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (Subgroup.zpowers (-1 : (ZMod n)ˣ))
  rw [hcardG, hcardK] at hmul; rw [hmul, Nat.mul_div_cancel _ (by decide)]

/-! ### Order, Euler totient, and prime-only bounds -/

/-- Iterating `doublingProj` `m` times multiplies residue representatives by `2^m`. -/
theorem doublingProj_pow_apply {B : ℕ} (hB_odd : Odd B) (hB1 : 1 < B) (m : ℕ)
    {x : ZMod B} (hx : x ≠ 0) :
    ∃ hxm : (2 : ZMod B) ^ m * x ≠ 0,
      (doublingProj B hB_odd hB1 ^ m) (projClass x hx) =
        projClass ((2 : ZMod B) ^ m * x) hxm := by
  induction m with
  | zero => exact ⟨by simpa using hx, by simp⟩
  | succ m ih =>
    obtain ⟨hxm, hm⟩ := ih
    have hx2 : (2 : ZMod B) ^ (m + 1) * x ≠ 0 := by
      rw [pow_succ', mul_assoc]
      exact two_mul_ne_zero_of_odd hB_odd hxm
    refine ⟨hx2, ?_⟩
    rw [pow_succ', Equiv.Perm.mul_apply, hm, doublingProj_apply]
    simp only [pow_succ', mul_assoc]

/-- Raising `doublingProj` to the power `projOrderTwo B` gives the identity permutation,
including on projective classes represented by non-units. -/
theorem doublingProj_pow_projOrderTwo {B : ℕ} (hB_odd : Odd B) (hB1 : 1 < B) :
    doublingProj B hB_odd hB1 ^ projOrderTwo B = 1 := by
  ext1 q; rw [Equiv.Perm.one_apply]; revert q; refine projRes_ind fun x hx ↦ ?_
  obtain ⟨hxm, hm⟩ := doublingProj_pow_apply hB_odd hB1 (projOrderTwo B) hx
  rw [hm, projClass_eq_iff]
  rcases two_pow_projOrderTwo hB_odd with h1 | h1
  · left; rw [h1, one_mul]
  · right; rw [h1, neg_one_mul]

/-- Every point of `ProjPair B` has minimal period at most `projOrderTwo B` under
`doublingPair B`. -/
theorem doublingPair_cycleLength_le {B : ℕ} (hB_odd : Odd B) (hB1 : 1 < B) (p : ProjPair B) :
    Function.minimalPeriod (doublingPair B hB_odd hB1) p ≤ projOrderTwo B := by
  rw [doublingPair_def]
  exact minimalPeriod_sym2Perm_le (projOrderTwo_pos hB_odd)
    (doublingProj_pow_projOrderTwo hB_odd hB1) p

/-- Every terminal cycle of the four-digit Kaprekar map in odd base `B > 3` has length at most
`projOrderTwo B`. -/
theorem lem_orderbound {B : ℕ} (hB_odd : Odd B) (hB3 : 3 < B) :
    maxTerminalCycleLen (kaprekarDigitStep B) ≤ projOrderTwo B := by
  rw [maxTerminalCycleLen_kaprekarDigitStep_eq hB_odd hB3]
  exact maxTerminalCycleLen_le _ fun p _ ↦ doublingPair_cycleLength_le hB_odd (by omega) p

/-- For odd `B > 1`, `projOrderTwo B` divides `B.totient / 2`. -/
theorem projOrderTwo_dvd_totient_div_two {B : ℕ} (hB_odd : Odd B) (hB1 : 1 < B) :
    projOrderTwo B ∣ B.totient / 2 := by
  have hfin : Finite (ZMod B)ˣ := zmod_units_finite_of_odd hB_odd
  have : Fintype ((ZMod B)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod B)ˣ)) := Fintype.ofFinite _
  rw [projOrderTwo_eq_orderOf hB_odd, ← card_projUnitQuot hB_odd hB1, Nat.card_eq_fintype_card]
  exact orderOf_dvd_card

/-- For odd `B > 1`, `projOrderTwo B ≤ B.totient / 2`. -/
theorem lem_lambdabound {B : ℕ} (hB_odd : Odd B) (hB1 : 1 < B) :
    projOrderTwo B ≤ B.totient / 2 := by
  have hpos : 0 < B.totient := Nat.totient_pos.mpr (by omega)
  have hdvd2 : 2 ∣ B.totient := two_dvd_totient_of_odd hB_odd hB1
  have hhalf_pos : 0 < B.totient / 2 := Nat.div_pos (Nat.le_of_dvd hpos hdvd2) (by decide)
  exact Nat.le_of_dvd hhalf_pos (projOrderTwo_dvd_totient_div_two hB_odd hB1)

/-- For odd `B > 3`, `c_max(B) ≤ (B - 1) / 2`, and equality forces `B` prime. -/
theorem cor_primeonly {B : ℕ} (hB_odd : Odd B) (hB3 : 3 < B) :
    maxTerminalCycleLen (kaprekarDigitStep B) ≤ (B - 1) / 2 ∧
      (maxTerminalCycleLen (kaprekarDigitStep B) = (B - 1) / 2 → Nat.Prime B) := by
  have h1 : maxTerminalCycleLen (kaprekarDigitStep B) ≤ projOrderTwo B :=
    lem_orderbound hB_odd hB3
  have h2 : projOrderTwo B ≤ B.totient / 2 := lem_lambdabound hB_odd (by omega)
  have h3 : B.totient ≤ B - 1 := Nat.le_pred_of_lt (Nat.totient_lt B (by omega))
  have h4 : B.totient / 2 ≤ (B - 1) / 2 := Nat.div_le_div_right h3
  refine ⟨h1.trans (h2.trans h4), fun heq ↦ ?_⟩
  have hdiv_eq : B.totient / 2 = (B - 1) / 2 := le_antisymm h4 (by omega)
  have htot_even : 2 ∣ B.totient := two_dvd_totient_of_odd hB_odd (by omega)
  have hpred_even : 2 ∣ B - 1 := by rw [Nat.odd_iff] at hB_odd; omega
  have htot_eq : B.totient = B - 1 := by omega
  exact (Nat.totient_eq_iff_prime (by omega)).mp htot_eq

/-- Projective order of `2` modulo `9` is `λ(9) = 3`. -/
theorem ex_orderbound_nine : projOrderTwo 9 = 3 := by
  apply le_antisymm
  · exact projOrderTwo_le_of_pos_of_pow (by decide) (Or.inr (by decide))
  · by_contra! hlt
    have hpos := projOrderTwo_pos (by decide : Odd 9)
    have hpow := two_pow_projOrderTwo (by decide : Odd 9)
    interval_cases m : projOrderTwo 9 <;> revert hpow <;> decide

/-- Projective order of `2` modulo `11` is `λ(11) = 5`. -/
theorem ex_orderbound_eleven : projOrderTwo 11 = 5 := by
  apply le_antisymm
  · exact projOrderTwo_le_of_pos_of_pow (by decide) (Or.inr (by decide))
  · by_contra! hlt
    have hpos := projOrderTwo_pos (by decide : Odd 11)
    have hpow := two_pow_projOrderTwo (by decide : Odd 11)
    interval_cases m : projOrderTwo 11 <;> revert hpow <;> decide

/-! ### Divisor strata and explicit cycle counts -/

/-- Number of `a`-cycles of `doublingProj B` on `ProjRes B`, defined as
`∑_{n ∣ B, n > 1, λ(n) = a} φ(n) / (2a)`. -/
noncomputable def mu (B a : ℕ) : ℕ :=
  ∑ n ∈ B.divisors.filter (fun n ↦ 1 < n ∧ projOrderTwo n = a), n.totient / (2 * a)

/-- Definitional equation for `mu`. -/
theorem mu_def (B a : ℕ) :
    mu B a =
      ∑ n ∈ B.divisors.filter (fun n ↦ 1 < n ∧ projOrderTwo n = a), n.totient / (2 * a) := by
  unfold mu; rfl

private theorem card_permCycle_mul_of_const_len {β : Type*} [Finite β] (τ : Equiv.Perm β)
    {M : ℕ} (hM : ∀ c : PermCycle τ, cycleLength τ c = M) :
    Nat.card β = Nat.card (PermCycle τ) * M := by
  classical
  have : Fintype β := Fintype.ofFinite β
  have : Fintype (PermCycle τ) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := Quotient.mk (Equiv.Perm.SameCycle.setoid τ))
    (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.card_univ] at hsum
  rw [hsum]
  calc
    ∑ c : PermCycle τ,
        (Finset.univ.filter fun y : β ↦
          Quotient.mk (Equiv.Perm.SameCycle.setoid τ) y = c).card =
      ∑ _c : PermCycle τ, M := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        refine Quotient.inductionOn c fun x ↦ ?_
        have h1 : (Finset.univ.filter fun y : β ↦
            Quotient.mk (Equiv.Perm.SameCycle.setoid τ) y =
              Quotient.mk (Equiv.Perm.SameCycle.setoid τ) x).card =
            Nat.card { y : β // τ.SameCycle x y } := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          congr 1
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [eq_comm]
          exact @Quotient.eq _ (Equiv.Perm.SameCycle.setoid τ) x y
        rw [h1, ← cycleLength_eq_card_sameCycle τ x, hM]
    _ = Fintype.card (PermCycle τ) * M := by simp

/-- Cycle count of left multiplication `Equiv.mulLeft u` on a finite group `G`. -/
theorem permCycleCount_mulLeft {G : Type*} [Finite G] [Group G] (u : G) (a : ℕ) :
    permCycleCount (Equiv.mulLeft u) a =
      if orderOf u = a then Nat.card G / a else 0 := by
  have hord : IsOfFinOrder u := isOfFinOrder_of_finite u
  have hmin : ∀ x : G, Function.minimalPeriod (Equiv.mulLeft u) x = orderOf u := by
    intro x
    have hper : ∀ k : ℕ, Function.IsPeriodicPt (Equiv.mulLeft u) k x ↔ orderOf u ∣ k := by
      intro k
      have hit : ∀ m : ℕ, (Equiv.mulLeft u)^[m] x = u ^ m * x := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih => simp [Function.iterate_succ_apply', pow_succ', mul_assoc]
      rw [Function.IsPeriodicPt, Function.IsFixedPt, hit, mul_eq_right,
        orderOf_dvd_iff_pow_eq_one]
    exact Nat.dvd_antisymm ((hper (orderOf u)).mpr dvd_rfl).minimalPeriod_dvd
      ((hper _).mp (Function.isPeriodicPt_minimalPeriod _ _))
  have hconst : ∀ c : PermCycle (Equiv.mulLeft u),
      cycleLength (Equiv.mulLeft u) c = orderOf u := fun c ↦
    Quotient.inductionOn c fun x ↦ by rw [cycleLength_mk, hmin x]
  rw [permCycleCount_def]
  by_cases ha : orderOf u = a
  · simp only [ha, ↓reduceIte]
    have hcard : Nat.card { c : PermCycle (Equiv.mulLeft u) //
        cycleLength (Equiv.mulLeft u) c = a } = Nat.card (PermCycle (Equiv.mulLeft u)) :=
      Nat.card_congr (Equiv.subtypeUnivEquiv fun c ↦ (hconst c).trans ha)
    rw [hcard, card_permCycle_mul_of_const_len (Equiv.mulLeft u) hconst,
      ha, Nat.mul_div_cancel _ (ha ▸ hord.orderOf_pos)]
  · simp only [ha, ↓reduceIte]
    have : IsEmpty { c : PermCycle (Equiv.mulLeft u) //
        cycleLength (Equiv.mulLeft u) c = a } :=
      ⟨fun ⟨c, hc⟩ ↦ ha ((hconst c).symm.trans hc)⟩
    exact Nat.card_of_isEmpty

private lemma gcd_sub_self_left_eq {B k : ℕ} (hk : k ≤ B) :
    Nat.gcd (B - k) B = Nat.gcd k B := by
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    have h := Nat.dvd_sub (Nat.gcd_dvd_right (B - k) B) (Nat.gcd_dvd_left (B - k) B)
    rwa [Nat.sub_sub_self hk] at h
  · exact Nat.dvd_gcd (Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
      (Nat.gcd_dvd_right _ _)

private lemma val_pos_of_ne_zero' {B : ℕ} [NeZero B] {x : ZMod B} (hx : x ≠ 0) :
    0 < x.val :=
  Nat.pos_of_ne_zero fun h ↦ hx (by rw [← ZMod.natCast_zmod_val x, h, Nat.cast_zero])

private lemma val_add_neg_val_eq {B : ℕ} [NeZero B] {x : ZMod B} (hx : x ≠ 0) :
    x.val + (-x).val = B := by
  have hxB : x.val < B := ZMod.val_lt x
  rw [ZMod.neg_val]
  split_ifs with h0
  · exact absurd h0 hx
  · omega

/-- Divisor stratum `n = B / gcd(x, B)` of a projective residue class `[x] ∈ ProjRes B`. -/
def projDivisor (B : ℕ) (p : ProjRes B) : ℕ :=
  Quotient.liftOn p (fun x ↦ B / Nat.gcd x.1.val B) (fun x y hxy ↦ by
    by_cases hB0 : B = 0
    · subst hB0; simp
    · have : NeZero B := ⟨hB0⟩
      have hxy' : x.1 = y.1 ∨ x.1 = -y.1 := by
        have hq : projClass x.1 x.2 = projClass y.1 y.2 := by
          rw [← projClass_mk x, ← projClass_mk y]
          exact Quotient.sound hxy
        exact (projClass_eq_iff x.2 y.2).mp hq
      rcases hxy' with h | h
      · rw [Subtype.ext h]
      · have hsum : x.1.val + y.1.val = B := by
          have h1 := val_add_neg_val_eq y.2
          rw [← h, add_comm] at h1
          exact h1
        have hxB : y.1.val ≤ B := (ZMod.val_lt y.1).le
        rw [show x.1.val = B - y.1.val by omega, gcd_sub_self_left_eq hxB])

/-- Definitional evaluation of `projDivisor` on `projClass x hx`. -/
@[simp]
theorem projDivisor_projClass (B : ℕ) {x : ZMod B} (hx : x ≠ 0) :
    projDivisor B (projClass x hx) = B / Nat.gcd x.val B := by
  unfold projDivisor; rw [← projClass_mk ⟨x, hx⟩]; rfl

/-- `projDivisor B p` divides `B`. -/
theorem projDivisor_dvd {B : ℕ} (p : ProjRes B) : projDivisor B p ∣ B := by
  revert p; refine projRes_ind fun x hx ↦ ?_
  rw [projDivisor_projClass]; exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)

/-- For `B ≠ 0`, every `p : ProjRes B` has `1 < projDivisor B p`. -/
theorem one_lt_projDivisor {B : ℕ} (hB0 : B ≠ 0) (p : ProjRes B) :
    1 < projDivisor B p := by
  have : NeZero B := ⟨hB0⟩
  revert p
  refine projRes_ind fun x hx ↦ ?_
  rw [projDivisor_projClass]
  have hx0 : 0 < x.val := val_pos_of_ne_zero' hx
  have hdvd : Nat.gcd x.val B ∣ B := Nat.gcd_dvd_right _ _
  have hmul : Nat.gcd x.val B * (B / Nat.gcd x.val B) = B := Nat.mul_div_cancel' hdvd
  have hlt : Nat.gcd x.val B < B := lt_of_le_of_lt (Nat.gcd_le_left B hx0) (ZMod.val_lt x)
  have hq0 : 0 < B / Nat.gcd x.val B :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hB0) hdvd) (Nat.gcd_pos_of_pos_left B hx0)
  have hq1 : B / Nat.gcd x.val B ≠ 1 := fun h1 ↦ by rw [h1, mul_one] at hmul; omega
  omega

/-- `doublingProj` preserves the divisor stratum `projDivisor B`. -/
theorem projDivisor_doublingProj {B : ℕ} (hB_odd : Odd B) (hB1 : 1 < B) (p : ProjRes B) :
    projDivisor B (doublingProj B hB_odd hB1 p) = projDivisor B p := by
  have : NeZero B := ⟨by omega⟩
  revert p
  refine projRes_ind fun x hx ↦ ?_
  rw [doublingProj_apply, projDivisor_projClass, projDivisor_projClass]
  have h2val : (2 * x).val = (2 * x.val) % B := by
    conv_lhs =>
      rw [show (2 : ZMod B) = ((2 : ℕ) : ZMod B) by norm_num,
        ← ZMod.natCast_zmod_val x, ← Nat.cast_mul, ZMod.val_natCast]
  have hgcd_mod : Nat.gcd ((2 * x.val) % B) B = Nat.gcd (2 * x.val) B := by
    rw [← Nat.gcd_rec, Nat.gcd_comm]
  have hcop : Nat.Coprime 2 B := Nat.coprime_two_left.mpr hB_odd
  have hgcd_two : Nat.gcd (2 * x.val) B = Nat.gcd x.val B :=
    Nat.Coprime.gcd_mul_left_cancel x.val hcop
  rw [h2val, hgcd_mod, hgcd_two]

private lemma projDivisorFiber_cast_ne_zero {B n : ℕ} (hn_dvd : n ∣ B) (hn1 : 1 < n)
    (hB1 : 1 < B) (u : (ZMod n)ˣ) :
    (((B / n) * (u : ZMod n).val : ℕ) : ZMod B) ≠ 0 := by
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨hn1⟩
  have huval0 : 0 < (u : ZMod n).val := val_pos_of_ne_zero' (Units.ne_zero u)
  have hgpos : 0 < B / n := Nat.div_pos (Nat.le_of_dvd (by omega) hn_dvd) (by omega)
  have hgn : (B / n) * n = B := Nat.div_mul_cancel hn_dvd
  have hprod_lt : (B / n) * (u : ZMod n).val < B :=
    (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt (u : ZMod n)) hgpos).trans_eq hgn
  rw [ne_eq, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (Nat.mul_pos hgpos huval0) hprod_lt

/-- Equivariant bijection between `(ZMod n)ˣ ⧸ Subgroup.zpowers (-1)` and the `n`-divisor
stratum `{ p : ProjRes B // projDivisor B p = n }`. -/
noncomputable def projDivisorFiberEquiv (B : ℕ) (hB1 : 1 < B) {n : ℕ}
    (hn_dvd : n ∣ B) (hn1 : 1 < n) :
    ((ZMod n)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod n)ˣ)) ≃
      { p : ProjRes B // projDivisor B p = n } :=
  have : NeZero B := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨hn1⟩
  let g := B / n
  have hgpos : 0 < g := Nat.div_pos (Nat.le_of_dvd (by omega) hn_dvd) (by omega)
  have hgn : g * n = B := Nat.div_mul_cancel hn_dvd
  let φ : ((ZMod n)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod n)ˣ)) →
      { p : ProjRes B // projDivisor B p = n } :=
    Quotient.lift
      (fun u : (ZMod n)ˣ ↦
        ⟨projClass ((g * (u : ZMod n).val : ℕ) : ZMod B)
            (projDivisorFiber_cast_ne_zero hn_dvd hn1 hB1 u), by
          rw [projDivisor_projClass]
          have hltB : g * (u : ZMod n).val < B :=
            (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt (u : ZMod n)) hgpos).trans_eq hgn
          have hval : (((g * (u : ZMod n).val : ℕ) : ZMod B).val) = g * (u : ZMod n).val :=
            ZMod.val_natCast_of_lt hltB
          have hcop : Nat.Coprime (u : ZMod n).val n := by
            rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
            exact u.isUnit
          rw [hval, ← hgn, Nat.gcd_mul_left, hcop, mul_one, Nat.mul_div_cancel_left n hgpos]⟩)
      (fun u₁ u₂ hrel ↦ by
        have hmem := (QuotientGroup.leftRel_apply).mp hrel
        rw [mem_zpowers_neg_one_iff] at hmem
        ext1
        rw [projClass_eq_iff]
        rcases hmem with h | h
        · have hu : u₂ = u₁ := by simpa [mul_assoc] using congrArg (u₁ * ·) h
          subst hu; exact Or.inl rfl
        · have hu : u₂ = -u₁ := by simpa [mul_assoc] using congrArg (u₁ * ·) h
          right
          have hsum : (u₁ : ZMod n).val + (u₂ : ZMod n).val = n := by
            have h1 := val_add_neg_val_eq (Units.ne_zero u₁)
            have h2 : -(u₁ : ZMod n) = (u₂ : ZMod n) := by rw [hu]; simp
            rwa [h2] at h1
          have hgsum : ((g * (u₁ : ZMod n).val + g * (u₂ : ZMod n).val : ℕ) : ZMod B) = 0 := by
            rw [← Nat.mul_add, hsum, hgn, ZMod.natCast_self]
          rw [Nat.cast_add] at hgsum
          exact eq_neg_of_add_eq_zero_left hgsum)
  Equiv.ofBijective φ
    (by
      constructor
      · intro q₁ q₂ hq
        refine QuotientGroup.induction_on q₁ (fun u₁ ↦ QuotientGroup.induction_on q₂ (fun u₂ ↦
          ?_)) hq
        intro hq'
        have hcls := congrArg Subtype.val hq'
        change projClass ((g * (u₁ : ZMod n).val : ℕ) : ZMod B) _ =
          projClass ((g * (u₂ : ZMod n).val : ℕ) : ZMod B) _ at hcls
        rw [projClass_eq_iff] at hcls
        have hu10 : 0 < (u₁ : ZMod n).val := val_pos_of_ne_zero' (Units.ne_zero u₁)
        have hu20 : 0 < (u₂ : ZMod n).val := val_pos_of_ne_zero' (Units.ne_zero u₂)
        have hu1n : (u₁ : ZMod n).val < n := ZMod.val_lt (u₁ : ZMod n)
        have hu2n : (u₂ : ZMod n).val < n := ZMod.val_lt (u₂ : ZMod n)
        have hlt1 : g * (u₁ : ZMod n).val < B :=
          (Nat.mul_lt_mul_of_pos_left hu1n hgpos).trans_eq hgn
        have hlt2 : g * (u₂ : ZMod n).val < B :=
          (Nat.mul_lt_mul_of_pos_left hu2n hgpos).trans_eq hgn
        apply QuotientGroup.eq.mpr
        rw [mem_zpowers_neg_one_iff]
        rcases hcls with h | h
        · left
          have hv := congrArg ZMod.val h
          rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
          have huv : (u₁ : ZMod n).val = (u₂ : ZMod n).val := Nat.mul_left_cancel hgpos hv
          have hu : u₁ = u₂ := Units.ext <| by
            rw [← ZMod.natCast_zmod_val (u₁ : ZMod n), ← ZMod.natCast_zmod_val (u₂ : ZMod n),
              huv]
          rw [hu, inv_mul_cancel]
        · right
          have hz : ((g * (u₁ : ZMod n).val + g * (u₂ : ZMod n).val : ℕ) : ZMod B) = 0 := by
            rw [Nat.cast_add, h, neg_add_cancel]
          rw [ZMod.natCast_eq_zero_iff] at hz
          obtain ⟨k, hk⟩ := hz
          have hpos : 0 < g * (u₁ : ZMod n).val + g * (u₂ : ZMod n).val := by positivity
          have hkpos : 0 < k := by rcases k with _ | k <;> omega
          have hsum_lt : g * (u₁ : ZMod n).val + g * (u₂ : ZMod n).val < 2 * B := by omega
          have hk1 : k = 1 := by nlinarith
          subst hk1
          rw [mul_one, ← hgn, ← Nat.mul_add] at hk
          have huv : (u₁ : ZMod n).val + (u₂ : ZMod n).val = n := Nat.mul_left_cancel hgpos hk
          have hu : u₁ = -u₂ := Units.ext <| by
            have hzn : (((u₁ : ZMod n).val + (u₂ : ZMod n).val : ℕ) : ZMod n) = 0 := by
              rw [huv, ZMod.natCast_self]
            push_cast at hzn
            rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hzn
            exact eq_neg_of_add_eq_zero_left hzn
          rw [hu]; simp
      · rintro ⟨p, hp⟩
        revert hp; revert p; refine projRes_ind fun x hx ↦ ?_; intro hp
        rw [projDivisor_projClass] at hp
        have hmul_gcd : Nat.gcd x.val B * n = B := by
          rw [← hp]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
        have hgcd_eq : Nat.gcd x.val B = g :=
          Nat.mul_right_cancel (by omega : 0 < n) (hmul_gcd.trans hgn.symm)
        set y := x.val / g
        have hxy : g * y = x.val := Nat.mul_div_cancel' (hgcd_eq ▸ Nat.gcd_dvd_left _ _)
        have hyn : y < n := by
          have hxB : x.val < B := ZMod.val_lt x
          rw [← hxy, ← hgn] at hxB
          exact Nat.lt_of_mul_lt_mul_left hxB
        have hcop : Nat.Coprime y n := by
          have h1 : Nat.gcd (g * y) (g * n) = g := by rw [hxy, hgn, hgcd_eq]
          rw [Nat.gcd_mul_left] at h1
          exact Nat.mul_left_cancel hgpos (h1.trans (mul_one g).symm)
        let u : (ZMod n)ˣ := ZMod.unitOfCoprime y hcop
        refine ⟨QuotientGroup.mk u, Subtype.ext ?_⟩
        change projClass ((g * (u : ZMod n).val : ℕ) : ZMod B) _ = projClass x hx
        have huval : (u : ZMod n).val = y := by
          rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hyn]
        rw [projClass_eq_iff]
        left
        rw [huval, hxy, ZMod.natCast_zmod_val])

/-- `projDivisorFiberEquiv` intertwines left multiplication by `twoUnit n` with `doublingProj`. -/
theorem projDivisorFiberEquiv_mulLeft (B : ℕ) (hB_odd : Odd B) (hB1 : 1 < B) {n : ℕ}
    (hn_dvd : n ∣ B) (hn1 : 1 < n)
    (q : (ZMod n)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod n)ˣ)) :
    projDivisorFiberEquiv B hB1 hn_dvd hn1
        (Equiv.mulLeft (QuotientGroup.mk (twoUnit n (hB_odd.of_dvd_nat hn_dvd))) q) =
      (doublingProj B hB_odd hB1).subtypePerm
        (fun p ↦ by simp [projDivisor_doublingProj])
        (projDivisorFiberEquiv B hB1 hn_dvd hn1 q) := by
  have : NeZero B := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  let g := B / n
  have hgn : g * n = B := Nat.div_mul_cancel hn_dvd
  refine QuotientGroup.induction_on q fun u ↦ ?_
  ext1
  change projClass ((g * (twoUnit n (hB_odd.of_dvd_nat hn_dvd) * u : (ZMod n)ˣ).1.val : ℕ) :
      ZMod B) _ =
    doublingProj B hB_odd hB1 (projClass ((g * (u : ZMod n).val : ℕ) : ZMod B) _)
  rw [doublingProj_apply, projClass_eq_iff]
  left
  have hval : (twoUnit n (hB_odd.of_dvd_nat hn_dvd) * u : (ZMod n)ˣ).1.val =
      (2 * (u : ZMod n).val) % n := by
    conv_lhs =>
      rw [Units.val_mul, twoUnit_coe, show (2 : ZMod n) = ((2 : ℕ) : ZMod n) by norm_num,
        ← ZMod.natCast_zmod_val (u : ZMod n), ← Nat.cast_mul, ZMod.val_natCast]
  rw [hval]
  have hdivmod := Nat.div_add_mod (2 * (u : ZMod n).val) n
  have hmul : 2 * (g * (u : ZMod n).val) =
      B * (2 * (u : ZMod n).val / n) + g * ((2 * (u : ZMod n).val) % n) := by
    calc
      2 * (g * (u : ZMod n).val) = g * (2 * (u : ZMod n).val) := by ring
      _ = g * (n * (2 * (u : ZMod n).val / n) + (2 * (u : ZMod n).val) % n) := by rw [hdivmod]
      _ = (g * n) * (2 * (u : ZMod n).val / n) + g * ((2 * (u : ZMod n).val) % n) := by ring
      _ = B * (2 * (u : ZMod n).val / n) + g * ((2 * (u : ZMod n).val) % n) := by rw [hgn]
  have hcast := congrArg (Nat.cast : ℕ → ZMod B) hmul
  push_cast at hcast
  rw [ZMod.natCast_self, zero_mul, zero_add] at hcast
  push_cast
  exact hcast.symm

private lemma invariant_of_step' {β γ : Type*} {τ : Equiv.Perm β}
    {Q : β → γ} (hQ : ∀ x, Q (τ x) = Q x) {x y : β} (h : τ.SameCycle x y) :
    Q x = Q y := by
  have hinv : ∀ z, Q (τ⁻¹ z) = Q z := fun z ↦ by simpa using (hQ (τ⁻¹ z)).symm
  have hpow : ∀ (n : ℕ) (z : β), Q ((τ ^ n) z) = Q z := fun n ↦ by
    induction n with
    | zero => intro z; rfl
    | succ n ih => intro z; rw [pow_succ', Equiv.Perm.mul_apply, hQ, ih]
  rcases h with ⟨i, rfl⟩
  cases i with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using (hpow n x).symm
  | negSucc n =>
    simp only [zpow_negSucc, ← inv_pow]
    induction n generalizing x with
    | zero => simpa using (hinv x).symm
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hinv, ih]

private lemma minimalPeriod_subtypePerm' {β : Type*} (τ : Equiv.Perm β)
    (P : β → Prop) (hP : ∀ x, P (τ x) ↔ P x) (u : { x // P x }) :
    Function.minimalPeriod (τ.subtypePerm hP) u = Function.minimalPeriod τ u.1 := by
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro n
  have hit : ∀ k : ℕ, ((τ.subtypePerm hP)^[k] u).1 = τ^[k] u.1 := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change τ ((τ.subtypePerm hP)^[k] u).1 = τ (τ^[k] u.1); rw [ih]
  simp only [Function.IsPeriodicPt, Function.IsFixedPt, Subtype.ext_iff, hit]

private lemma card_fiber_permCycleCount_eq' {β γ : Type*}
    (τ : Equiv.Perm β) (Q : β → γ) (hQ : ∀ x, Q (τ x) = Q x) (s : γ) (L : ℕ)
    (hP : ∀ x, Q (τ x) = s ↔ Q x = s) :
    Nat.card { c : PermCycle τ //
        Quotient.liftOn c Q (fun _ _ h ↦ invariant_of_step' hQ h) = s ∧
        cycleLength τ c = L } =
      permCycleCount (τ.subtypePerm (p := fun x ↦ Q x = s) hP) L := by
  rw [permCycleCount_def]
  let τ' := τ.subtypePerm (p := fun x ↦ Q x = s) hP
  let φ : { d : PermCycle τ' // cycleLength τ' d = L } →
      { c : PermCycle τ //
        Quotient.liftOn c Q (fun _ _ h ↦ invariant_of_step' hQ h) = s ∧
        cycleLength τ c = L } :=
    fun ⟨d, hd⟩ ↦
      ⟨Quotient.liftOn d (fun u ↦ Quotient.mk (Equiv.Perm.SameCycle.setoid τ) u.1)
        (fun _ _ h ↦ Quotient.sound (Equiv.Perm.sameCycle_subtypePerm.mp h)),
      Quotient.inductionOn d fun u ↦ u.2,
      by
        refine Quotient.inductionOn d (fun u hu ↦ ?_) hd
        change cycleLength τ (Quotient.mk _ u.1) = L
        rw [cycleLength_mk, ← minimalPeriod_subtypePerm' τ _ hP u, ← cycleLength_mk _ u]
        exact hu⟩
  refine (Nat.card_congr (Equiv.ofBijective φ ?_)).symm
  constructor
  · rintro ⟨d₁, h₁⟩ ⟨d₂, h₂⟩ h
    ext1
    rcases Quotient.exists_rep d₁ with ⟨u₁, rfl⟩
    rcases Quotient.exists_rep d₂ with ⟨u₂, rfl⟩
    have hq : Quotient.mk (Equiv.Perm.SameCycle.setoid τ) u₁.1 =
        Quotient.mk (Equiv.Perm.SameCycle.setoid τ) u₂.1 := congrArg Subtype.val h
    apply Quotient.sound
    change τ'.SameCycle u₁ u₂
    rw [Equiv.Perm.sameCycle_subtypePerm]
    exact (@Quotient.eq _ (Equiv.Perm.SameCycle.setoid τ) _ _).mp hq
  · rintro ⟨c, hc, hlen⟩
    rcases Quotient.exists_rep c with ⟨x, rfl⟩
    refine ⟨⟨Quotient.mk (Equiv.Perm.SameCycle.setoid τ') ⟨x, hc⟩, ?_⟩, rfl⟩
    rw [cycleLength_mk, minimalPeriod_subtypePerm', ← cycleLength_mk τ x]
    exact hlen

/-- Number of `a`-cycles of `doublingProj B` on `ProjRes B` equals `mu B a`. -/
theorem permCycleCount_doublingProj {B : ℕ} (hB_odd : Odd B) (hB1 : 1 < B) (a : ℕ) :
    permCycleCount (doublingProj B hB_odd hB1) a = mu B a := by
  classical
  have : NeZero B := ⟨by omega⟩
  let τ := doublingProj B hB_odd hB1
  let Q := projDivisor B
  have hQ : ∀ p, Q (τ p) = Q p := projDivisor_doublingProj hB_odd hB1
  let Qbar : PermCycle τ → ℕ :=
    fun c ↦ Quotient.liftOn c Q (fun _ _ h ↦ invariant_of_step' hQ h)
  let S : Finset ℕ := B.divisors.filter (fun n ↦ 1 < n)
  have hmemS : ∀ c : PermCycle τ, Qbar c ∈ S := fun c ↦
    Quotient.inductionOn c fun p ↦ Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨projDivisor_dvd p, by omega⟩, one_lt_projDivisor (by omega) p⟩
  let eSigma : { c : PermCycle τ // cycleLength τ c = a } ≃
      Σ s : S, { c : PermCycle τ // Qbar c = s.1 ∧ cycleLength τ c = a } :=
    { toFun := fun ⟨c, hc⟩ ↦ ⟨⟨Qbar c, hmemS c⟩, ⟨c, rfl, hc⟩⟩
      invFun := fun ⟨_, ⟨c, _, hc⟩⟩ ↦ ⟨c, hc⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨s, ⟨c, hcs, hc⟩⟩ ↦ by
        have hs : (⟨Qbar c, hmemS c⟩ : S) = s := Subtype.ext hcs
        refine Sigma.ext hs ?_
        cases s; rw [Subtype.ext_iff] at hs; dsimp only at hs; subst hs; rfl }
  rw [permCycleCount_def, Nat.card_congr eSigma, Nat.card_sigma, mu_def]
  have hfib : ∀ s : S,
      Nat.card { c : PermCycle τ // Qbar c = s.1 ∧ cycleLength τ c = a } =
        if projOrderTwo s.1 = a then s.1.totient / (2 * a) else 0 := by
    intro ⟨n, hn⟩
    dsimp only
    rcases Finset.mem_filter.mp hn with ⟨hndiv, hn1⟩
    have hn_dvd : n ∣ B := Nat.dvd_of_mem_divisors hndiv
    have hn_odd : Odd n := hB_odd.of_dvd_nat hn_dvd
    have hP : ∀ p, Q (τ p) = n ↔ Q p = n := fun p ↦ by rw [hQ]
    rw [card_fiber_permCycleCount_eq' τ Q hQ n a hP]
    have : Finite ((ZMod n)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod n)ˣ)) := by
      have := zmod_units_finite_of_odd hn_odd; infer_instance
    rw [← permCycleCount_eq_of_conj (projDivisorFiberEquiv B hB1 hn_dvd hn1)
        (projDivisorFiberEquiv_mulLeft B hB_odd hB1 hn_dvd hn1) a,
      permCycleCount_mulLeft, ← projOrderTwo_eq_orderOf hn_odd, card_projUnitQuot hn_odd hn1]
    split_ifs with heq <;> [rw [Nat.div_div_eq_div_mul]; rfl]
  simp_rw [hfib]
  rw [Finset.sum_coe_sort S (fun n ↦ if projOrderTwo n = a then n.totient / (2 * a) else 0),
    ← Finset.sum_filter]
  congr 1; ext n; simp [S, and_assoc]

/-- Explicit formula for the number of terminal `L`-cycles of `kaprekarDigitStep B` in any odd
base `B > 3` and `0 < L`. -/
theorem thm_explicit_cycle_counts {B L : ℕ} (hB_odd : Odd B) (hB3 : 3 < B) (hL : 0 < L) :
    terminalCycleCount (kaprekarDigitStep B) L =
      mu B L * ((L - 1) / 2) +
        mu B (2 * L) +
        (mu B L).choose 2 * L +
        ∑ a ∈ Finset.Ico 1 (L + 1),
          ∑ b ∈ Finset.Ico (a + 1) (L + 1),
            if Nat.lcm a b = L then mu B a * mu B b * Nat.gcd a b else 0 := by
  have : NeZero B := ⟨by omega⟩
  rw [terminalCycleCount_kaprekarDigitStep_eq hB_odd hB3 L,
    doublingPair_def, permCycleCount_sym2Perm _ hL]
  simp only [permCycleCount_doublingProj]

/-! ### Corollaries, extremal characterization, and prime criterion -/

private lemma mu_self_pos {B : ℕ} (hB_odd : Odd B) (hB1 : 1 < B) :
    1 ≤ mu B (projOrderTwo B) := by
  have hBmem : B ∈ B.divisors.filter (fun n ↦ 1 < n ∧ projOrderTwo n = projOrderTwo B) :=
    Finset.mem_filter.mpr ⟨Nat.mem_divisors_self B (by omega), hB1, rfl⟩
  have hle : B.totient / (2 * projOrderTwo B) ≤ mu B (projOrderTwo B) := by
    rw [mu_def]
    exact Finset.single_le_sum (f := fun n ↦ n.totient / (2 * projOrderTwo B))
      (fun _ _ ↦ Nat.zero_le _) hBmem
  have hbound : projOrderTwo B ≤ B.totient / 2 := lem_lambdabound hB_odd hB1
  have hdvd2 : 2 ∣ B.totient := two_dvd_totient_of_odd hB_odd hB1
  have hpos : 0 < projOrderTwo B := projOrderTwo_pos hB_odd
  have hmul : 2 * projOrderTwo B ≤ B.totient := by omega
  exact Nat.le_trans (Nat.div_pos hmul (by omega)) hle

/-- For odd `B > 17`, there are at least two terminal cycles of length `projOrderTwo B`. -/
theorem cor_gt_17_two_cycles {B : ℕ} (hB_odd : Odd B) (hB17 : 17 < B) :
    2 ≤ terminalCycleCount (kaprekarDigitStep B) (projOrderTwo B) := by
  set L := projOrderTwo B
  have hLpos : 0 < L := projOrderTwo_pos hB_odd
  have hL4 : 4 < L := by
    by_contra! hle
    have hpow := two_pow_projOrderTwo hB_odd
    change (2 : ZMod B) ^ L = 1 ∨ (2 : ZMod B) ^ L = -1 at hpow
    have hcast : ∀ m : ℕ, 0 < m → m ≤ 4 →
        ((2 : ZMod B) ^ m = 1 ∨ (2 : ZMod B) ^ m = -1) → False := by
      intro m hm0 hm4 hm
      have hpow_le : 2 ^ m ≤ 16 := (Nat.pow_le_pow_right (by decide) hm4).trans (by decide)
      have hpow_pos : 1 < 2 ^ m := Nat.one_lt_pow hm0.ne' (by decide)
      rcases hm with hm1 | hmneg
      · have hz : ((2 ^ m - 1 : ℕ) : ZMod B) = 0 := by
          rw [Nat.cast_sub (by omega)]; push_cast; rw [hm1, sub_self]
        rw [ZMod.natCast_eq_zero_iff] at hz
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hz
      · have hz : ((2 ^ m + 1 : ℕ) : ZMod B) = 0 := by
          push_cast; rw [hmneg, neg_add_cancel]
        rw [ZMod.natCast_eq_zero_iff] at hz
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hz
    exact hcast L hLpos hle hpow
  have hmu : 1 ≤ mu B L := mu_self_pos hB_odd (by omega)
  have hhalf : 2 ≤ (L - 1) / 2 := by omega
  have hterm : 2 ≤ mu B L * ((L - 1) / 2) := by nlinarith
  rw [thm_explicit_cycle_counts hB_odd (by omega) hLpos]
  omega

/-- Cardinality of `OffDiagPair α` on a finite type `α` is `(Nat.card α).choose 2`. -/
theorem natCard_offDiagPair {α : Type*} [Finite α] :
    Nat.card (OffDiagPair α) = (Nat.card α).choose 2 := by
  have hfinC : (Sym2.diagSetᶜ : Set (Sym2 α)).Finite := Set.toFinite _
  have h := Sym2.two_mul_encard_diagSet_compl_add_enatCard (α := α)
  rw [hfinC.encard_eq_coe_toFinset_card, ENat.card_eq_coe_natCard] at h
  have hnat : 2 * hfinC.toFinset.card + Nat.card α = Nat.card α * Nat.card α := by
    exact_mod_cast h
  have hcard : hfinC.toFinset.card = Nat.card (OffDiagPair α) := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr
      { toFun := fun ⟨p, hp⟩ ↦ ⟨p, by simpa [Set.Finite.mem_toFinset] using hp⟩
        invFun := fun ⟨p, hp⟩ ↦ ⟨p, by simpa [Set.Finite.mem_toFinset] using hp⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hcard] at hnat
  have hmul : 2 * Nat.card (OffDiagPair α) = Nat.card α * (Nat.card α - 1) := by
    rw [Nat.mul_sub_one]; omega
  rw [Nat.choose_two_right, ← hmul, Nat.mul_div_cancel_left _ (by decide)]

/-- For odd `B`, `ProjPair B` has cardinality `((B - 1) / 2).choose 2`. -/
theorem natCard_projPair {B : ℕ} (hB_odd : Odd B) :
    Nat.card (ProjPair B) = ((B - 1) / 2).choose 2 := by
  have : NeZero B := ⟨hB_odd.pos.ne'⟩
  exact (natCard_offDiagPair (α := ProjRes B)).trans (by rw [natCard_projRes hB_odd])

/-- In base `B = 1`, there are no nonconstant digit strings and `0` terminal cycles. -/
theorem totalTerminalCycles_base_one :
    totalTerminalCycles (kaprekarDigitStep 1) = 0 := by
  have hempty : IsEmpty (NonconstantDigitString 1) := by
    refine ⟨fun w ↦ (isNonconstant_def w.1).mp w.2 fun i j ↦ ?_⟩
    exact Subsingleton.elim (w.1 i) (w.1 j)
  have hper : IsEmpty (Function.periodicPts (kaprekarDigitStep 1)) :=
    ⟨fun x ↦ hempty.false x.1⟩
  have hcyc : IsEmpty (PermCycle (periodicPerm (kaprekarDigitStep 1))) :=
    ⟨fun c ↦ Quotient.inductionOn c fun x ↦ hper.false x⟩
  rw [totalTerminalCycles_def]
  exact Nat.card_of_isEmpty

private lemma kaprekarMap_three_of_perm {p : DiffPair 3} (σ : Equiv.Perm (Fin 4))
    (hanti : Antitone ((kaprekarLift 3 p).1 ∘ σ))
    (hd1 : ((kaprekarLift 3 p).1 (σ 0)).1 - ((kaprekarLift 3 p).1 (σ 3)).1 = 2)
    (hd2 : ((kaprekarLift 3 p).1 (σ 1)).1 - ((kaprekarLift 3 p).1 (σ 2)).1 = 0) :
    kaprekarMap 3 p = ⟨2, 0, by decide, by decide, by decide⟩ := by
  have hres := kaprekarMap_of_perm σ hanti
  ext <;> simp [hres.1, hres.2, hd1, hd2]

/-- In base `B = 3`, there is a unique terminal cycle (the 2-cycle `(2, 0) ↔ (1, 1)`). -/
theorem totalTerminalCycles_base_three :
    totalTerminalCycles (kaprekarDigitStep 3) = 1 := by
  rw [totalTerminalCycles_eq_of_semiconj (periodicPtsEquiv 3) (periodicPtsEquiv_semiconj 3)]
  let p20 : DiffPair 3 := ⟨2, 0, by decide, by decide, by decide⟩
  let p11 : DiffPair 3 := ⟨1, 1, by decide, by decide, by decide⟩
  have h10 : ∀ p : DiffPair 3, p.d₁ = 1 → p.d₂ = 0 → kaprekarMap 3 p = p20 := by
    intro p h1 h2
    have h := kaprekarMap_d2_zero p h2; dsimp only at h; rw [h1] at h
    ext <;> simp [p20, h]
  have h20 : kaprekarMap 3 p20 = p11 := by
    have h := kaprekarMap_d2_zero p20 rfl; dsimp only at h
    ext <;> simp [p11, p20, h]
  have hpos_map : ∀ p : DiffPair 3,
      (p.d₁ = 1 ∧ p.d₂ = 1) ∨ (p.d₁ = 2 ∧ p.d₂ = 1) ∨ (p.d₁ = 2 ∧ p.d₂ = 2) →
      kaprekarMap 3 p = p20 := by
    intro p hcase
    obtain ⟨d0, d1, d2, d3⟩ := kaprekarLift_pos_digits (p := p) (by rcases hcase with ⟨_, h⟩ |
      ⟨_, h⟩ | ⟨_, h⟩ <;> omega)
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at d0 d3; rw [h2] at d1 d2
      let σ : Equiv.Perm (Fin 4) :=
        { toFun := fun i ↦ match i with | 0 => 3 | 1 => 0 | 2 => 2 | 3 => 1
          invFun := fun i ↦ match i with | 0 => 1 | 1 => 3 | 2 => 2 | 3 => 0
          left_inv := by decide
          right_inv := by decide }
      refine kaprekarMap_three_of_perm σ (fun i j hij ↦ ?_) (by simp [σ, d3, d1])
        (by simp [σ, d0, d2])
      change ((kaprekarLift 3 p).1 (σ j)).1 ≤ ((kaprekarLift 3 p).1 (σ i)).1
      fin_cases i <;> fin_cases j <;>
        first | exact absurd hij (by decide) | simp [σ, d0, d1, d2, d3]
    · rw [h1] at d0 d3; rw [h2] at d1 d2
      let σ : Equiv.Perm (Fin 4) :=
        { toFun := fun i ↦ match i with | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 1
          invFun := fun i ↦ match i with | 0 => 0 | 1 => 3 | 2 => 1 | 3 => 2
          left_inv := by decide
          right_inv := by decide }
      refine kaprekarMap_three_of_perm σ (fun i j hij ↦ ?_) (by simp [σ, d0, d1])
        (by simp [σ, d2, d3])
      change ((kaprekarLift 3 p).1 (σ j)).1 ≤ ((kaprekarLift 3 p).1 (σ i)).1
      fin_cases i <;> fin_cases j <;>
        first | exact absurd hij (by decide) | simp [σ, d0, d1, d2, d3]
    · rw [h1] at d0 d3; rw [h2] at d1 d2
      let σ : Equiv.Perm (Fin 4) :=
        { toFun := fun i ↦ match i with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2
          invFun := fun i ↦ match i with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2
          left_inv := by decide
          right_inv := by decide }
      refine kaprekarMap_three_of_perm σ (fun i j hij ↦ ?_) (by simp [σ, d0, d2])
        (by simp [σ, d1, d3])
      change ((kaprekarLift 3 p).1 (σ j)).1 ≤ ((kaprekarLift 3 p).1 (σ i)).1
      fin_cases i <;> fin_cases j <;>
        first | exact absurd hij (by decide) | simp [σ, d0, d1, d2, d3]
  have h11 : kaprekarMap 3 p11 = p20 := hpos_map p11 (Or.inl ⟨rfl, rfl⟩)
  have hall : ∀ p : DiffPair 3, kaprekarMap 3 p = p20 ∨ kaprekarMap 3 p = p11 := by
    intro p
    have := p.one_le_d₁; have := p.d₁_lt; have := p.d₂_le_d₁
    interval_cases hd1 : p.d₁ <;> interval_cases hd2 : p.d₂
    · exact Or.inl (h10 p hd1 hd2)
    · exact Or.inl (hpos_map p (Or.inl ⟨hd1, hd2⟩))
    · have hp : p = p20 := by ext <;> simp [p20, hd1, hd2]
      rw [hp, h20]; exact Or.inr rfl
    · exact Or.inl (hpos_map p (Or.inr (Or.inl ⟨hd1, hd2⟩)))
    · exact Or.inl (hpos_map p (Or.inr (Or.inr ⟨hd1, hd2⟩)))
  have hp20_mem : p20 ∈ Function.periodicPts (kaprekarMap 3) :=
    ⟨2, by decide, by simp [Function.IsPeriodicPt, Function.IsFixedPt, h20, h11]⟩
  have hper_mem : ∀ q ∈ Function.periodicPts (kaprekarMap 3), q = p20 ∨ q = p11 := by
    rintro q ⟨k, hkpos, hk⟩
    have hstep : kaprekarMap 3 ((kaprekarMap 3)^[k - 1] q) = q := by
      rw [← Function.iterate_succ_apply' (kaprekarMap 3) (k - 1) q, Nat.succ_eq_add_one,
        Nat.sub_add_cancel hkpos]
      exact hk
    rw [← hstep]; exact hall _
  let x20 : Function.periodicPts (kaprekarMap 3) := ⟨p20, hp20_mem⟩
  have hsame : ∀ x : Function.periodicPts (kaprekarMap 3),
      (periodicPerm (kaprekarMap 3)).SameCycle x20 x := fun x ↦ by
    rcases hper_mem x.1 x.2 with h | h
    · have hx : x = x20 := Subtype.ext h
      subst hx; exact Equiv.Perm.SameCycle.refl _ _
    · refine ⟨1, ?_⟩; ext1; simp [x20, h20, h]
  have hsub : Subsingleton (PermCycle (periodicPerm (kaprekarMap 3))) :=
    ⟨fun c₁ c₂ ↦ Quotient.inductionOn c₁ fun x₁ ↦ Quotient.inductionOn c₂ fun x₂ ↦
      Quotient.sound ((hsame x₁).symm.trans (hsame x₂))⟩
  have hne : Nonempty (PermCycle (periodicPerm (kaprekarMap 3))) := ⟨Quotient.mk _ x20⟩
  rw [totalTerminalCycles_def]
  exact Nat.card_unique

private lemma natCard_permCycle_of_card_one {α : Type*} (σ : Equiv.Perm α)
    (hcard : Nat.card α = 1) : Nat.card (PermCycle σ) = 1 := by
  have hfin : Finite α := Nat.finite_of_card_ne_zero (by omega)
  have hsub : Subsingleton α := Finite.card_le_one_iff_subsingleton.mp hcard.le
  obtain ⟨a⟩ : Nonempty α := Nat.card_pos_iff.mp (by omega) |>.1
  have hsubC : Subsingleton (PermCycle σ) := ⟨fun c₁ c₂ ↦
    Quotient.inductionOn c₁ fun x₁ ↦ Quotient.inductionOn c₂ fun x₂ ↦ by
      rw [Subsingleton.elim x₁ x₂]⟩
  have hneC : Nonempty (PermCycle σ) := ⟨Quotient.mk _ a⟩
  exact Nat.card_unique

/-- In base `B = 5`, there is a unique terminal cycle. -/
theorem totalTerminalCycles_base_five :
    totalTerminalCycles (kaprekarDigitStep 5) = 1 := by
  rw [totalTerminalCycles_kaprekarDigitStep_eq (by decide) (by decide)]
  apply natCard_permCycle_of_card_one
  rw [natCard_projPair (by decide)]; decide

/-- In base `B = 5`, there is a single terminal 1-cycle (fixed point). -/
theorem terminalCycleCount_base_five_one :
    terminalCycleCount (kaprekarDigitStep 5) 1 = 1 := by
  rw [terminalCycleCount_kaprekarDigitStep_eq (by decide) (by decide) 1, permCycleCount_def]
  have hcard1 : Nat.card (ProjPair 5) = 1 := by rw [natCard_projPair (by decide)]; decide
  have hfin : Finite (ProjPair 5) := Nat.finite_of_card_ne_zero (by omega)
  have hsub : Subsingleton (ProjPair 5) := Finite.card_le_one_iff_subsingleton.mp hcard1.le
  have hlen1 : ∀ c : PermCycle (doublingPair 5 (by decide) (by decide)),
      cycleLength (doublingPair 5 (by decide) (by decide)) c = 1 := fun c ↦
    Quotient.inductionOn c fun x ↦ by
      rw [cycleLength_mk, Function.minimalPeriod_eq_one_iff_isFixedPt]
      exact Subsingleton.elim _ _
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv hlen1)]
  exact natCard_permCycle_of_card_one _ hcard1

/-- In base `B = 5`, the maximum terminal cycle length is `c_max(5) = 1 < 2`. -/
theorem maxTerminalCycleLen_base_five :
    maxTerminalCycleLen (kaprekarDigitStep 5) = 1 := by
  rw [maxTerminalCycleLen_kaprekarDigitStep_eq (by decide) (by decide), maxTerminalCycleLen_perm]
  have hcard1 : Nat.card (ProjPair 5) = 1 := by rw [natCard_projPair (by decide)]; decide
  have hfin : Finite (ProjPair 5) := Nat.finite_of_card_ne_zero (by omega)
  have hsub : Subsingleton (ProjPair 5) := Finite.card_le_one_iff_subsingleton.mp hcard1.le
  have hcnt1 : permCycleCount (doublingPair 5 (by decide) (by decide)) 1 = 1 := by
    rw [← terminalCycleCount_kaprekarDigitStep_eq (by decide) (by decide) 1]
    exact terminalCycleCount_base_five_one
  have hset : { L : ℕ | 0 < permCycleCount (doublingPair 5 (by decide) (by decide)) L } = {1} := by
    ext L
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hL
      rw [permCycleCount_def, Nat.card_pos_iff] at hL
      obtain ⟨⟨c, rfl⟩⟩ := hL.1
      refine Quotient.inductionOn c fun x ↦ ?_
      rw [cycleLength_mk, Function.minimalPeriod_eq_one_iff_isFixedPt]
      exact Subsingleton.elim _ _
    · rintro rfl; omega
  rw [hset]; simp

private lemma projOrderTwo_seven : projOrderTwo 7 = 3 := by
  apply le_antisymm
  · exact projOrderTwo_le_of_pos_of_pow (by decide) (Or.inl (by decide))
  · by_contra! hlt
    have hpos := projOrderTwo_pos (by decide : Odd 7)
    have hpow := two_pow_projOrderTwo (by decide : Odd 7)
    interval_cases m : projOrderTwo 7 <;> revert hpow <;> decide

private lemma permCycleCount_doublingProj_of_prime {p : ℕ} (hp : Nat.Prime p) (hp_odd : Odd p)
    (hp1 : 1 < p) (hlam : projOrderTwo p = (p - 1) / 2) :
    permCycleCount (doublingProj p hp_odd hp1) ((p - 1) / 2) = 1 ∧
      ∀ a ≠ (p - 1) / 2, permCycleCount (doublingProj p hp_odd hp1) a = 0 := by
  have htot : p.totient = p - 1 := Nat.totient_prime hp
  have hdiv : Nat.divisors p = {1, p} := Nat.Prime.divisors hp
  have hmu : ∀ a : ℕ, mu p a = if a = (p - 1) / 2 then 1 else 0 := fun a ↦ by
    rw [mu_def, hdiv]
    by_cases ha : a = (p - 1) / 2
    · subst ha
      have hfilt : ({1, p} : Finset ℕ).filter
          (fun n ↦ 1 < n ∧ projOrderTwo n = (p - 1) / 2) = {p} := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hn1, _⟩ <;> [omega; rfl]
        · rintro rfl; exact ⟨Or.inr rfl, hp1, hlam⟩
      rw [hfilt, Finset.sum_singleton, htot]
      have h2q : 2 * ((p - 1) / 2) = p - 1 := by rw [Nat.odd_iff] at hp_odd; omega
      rw [h2q, Nat.div_self (by omega)]
      simp
    · have hfilt : ({1, p} : Finset ℕ).filter (fun n ↦ 1 < n ∧ projOrderTwo n = a) = ∅ := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, not_and]
        rintro (rfl | rfl) hn1
        · omega
        · rw [hlam]; exact Ne.symm ha
      rw [hfilt, Finset.sum_empty]
      simp [ha]
  refine ⟨?_, fun a ha ↦ ?_⟩
  · rw [permCycleCount_doublingProj, hmu]; simp
  · rw [permCycleCount_doublingProj, hmu]; simp [ha]

/-- In base `B = 7`, there is a unique terminal cycle (a 3-cycle). -/
theorem totalTerminalCycles_base_seven :
    totalTerminalCycles (kaprekarDigitStep 7) = 1 := by
  have : NeZero 7 := ⟨by decide⟩
  have hcard : Nat.card (ProjPair 7) = 3 := by rw [natCard_projPair (by decide)]; decide
  obtain ⟨hc1, hc0⟩ := permCycleCount_doublingProj_of_prime (by decide : Nat.Prime 7)
    (by decide : Odd 7) (by decide) projOrderTwo_seven
  rw [totalTerminalCycles_kaprekarDigitStep_eq (by decide) (by decide), ← totalTerminalCycles_perm,
    totalTerminalCycles_eq_sum, hcard]
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hIcc]
  have h1 : permCycleCount (sym2Perm (doublingProj 7 (by decide) (by decide))) 1 = 0 := by
    rw [permCycleCount_sym2Perm_of_singleCycle_eq _ hc1 hc0 (by decide)]; decide
  have h2 : permCycleCount (sym2Perm (doublingProj 7 (by decide) (by decide))) 2 = 0 := by
    rw [permCycleCount_sym2Perm_of_singleCycle_eq _ hc1 hc0 (by decide)]; decide
  have h3 : permCycleCount (sym2Perm (doublingProj 7 (by decide) (by decide))) 3 = 1 := by
    rw [permCycleCount_sym2Perm_of_singleCycle_eq _ hc1 hc0 (by decide)]; decide
  simp only [terminalCycleCount_perm, doublingPair_def]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    h1, h2, h3]
  rfl

/-- For any odd `B`, `kaprekarDigitStep B` has a unique terminal cycle if and only if
`B = 3 ∨ B = 5 ∨ B = 7`. -/
theorem cor_unique_cycle_iff {B : ℕ} (hB_odd : Odd B) :
    totalTerminalCycles (kaprekarDigitStep B) = 1 ↔ B = 3 ∨ B = 5 ∨ B = 7 := by
  constructor
  · intro htot
    by_contra! hnot
    rcases hnot with ⟨h3, h5, h7⟩
    have hB1 : B ≠ 1 := by rintro rfl; rw [totalTerminalCycles_base_one] at htot; omega
    have hB9 : 9 ≤ B := by rw [Nat.odd_iff] at hB_odd; omega
    have hB3 : 3 < B := by omega
    rw [totalTerminalCycles_kaprekarDigitStep_eq hB_odd hB3] at htot
    set τ := doublingPair B hB_odd (by omega)
    set q := (B - 1) / 2
    have hq4 : 4 ≤ q := by omega
    have hcard_lt : q < Nat.card (ProjPair B) := by
      rw [natCard_projPair hB_odd]
      change q < q.choose 2
      have hq3 : 3 ≤ q - 1 := by omega
      have hmul : 2 * q < q * (q - 1) := by nlinarith
      have hdiv : 2 * (q * (q - 1) / 2) = q * (q - 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_pred_self q).two_dvd
      rw [Nat.choose_two_right]; omega
    have hord_le : projOrderTwo B ≤ q :=
      (lem_lambdabound hB_odd (by omega)).trans
        (Nat.div_le_div_right (Nat.le_pred_of_lt (Nat.totient_lt B (by omega))))
    have hfinP : Finite (ProjPair B) := Nat.finite_of_card_ne_zero (by omega)
    have hne : Nonempty (PermCycle τ) := by
      obtain ⟨p⟩ := Nat.card_pos_iff.mp (by omega : 0 < Nat.card (ProjPair B)) |>.1
      exact ⟨Quotient.mk _ p⟩
    have hsub : Subsingleton (PermCycle τ) := Finite.card_le_one_iff_subsingleton.mp htot.le
    obtain ⟨c₀⟩ := hne
    have hconst : ∀ c : PermCycle τ, cycleLength τ c = cycleLength τ c₀ := fun c ↦ by
      rw [Subsingleton.elim c c₀]
    have hmul := card_permCycle_mul_of_const_len τ hconst
    rw [htot, one_mul] at hmul
    have hle_ord : cycleLength τ c₀ ≤ projOrderTwo B := by
      refine Quotient.inductionOn c₀ fun p ↦ ?_
      rw [cycleLength_mk]
      exact doublingPair_cycleLength_le hB_odd (by omega) p
    omega
  · rintro (rfl | rfl | rfl)
    · exact totalTerminalCycles_base_three
    · exact totalTerminalCycles_base_five
    · exact totalTerminalCycles_base_seven

/-- For odd `B > 3`, `c_max(B) ≤ (B - 1) / 2`, and equality holds if and only if `7 ≤ B`, `B` is
prime, and `projOrderTwo B = (B - 1) / 2`. -/
theorem cor_length {B : ℕ} (hB_odd : Odd B) (hB3 : 3 < B) :
    maxTerminalCycleLen (kaprekarDigitStep B) ≤ (B - 1) / 2 ∧
      (maxTerminalCycleLen (kaprekarDigitStep B) = (B - 1) / 2 ↔
        7 ≤ B ∧ Nat.Prime B ∧ projOrderTwo B = (B - 1) / 2) := by
  refine ⟨(cor_primeonly hB_odd hB3).1, ⟨fun heq ↦ ?_, fun ⟨hB7, hp, hlam⟩ ↦ ?_⟩⟩
  · have hp : Nat.Prime B := (cor_primeonly hB_odd hB3).2 heq
    have h1 : maxTerminalCycleLen (kaprekarDigitStep B) ≤ projOrderTwo B :=
      lem_orderbound hB_odd hB3
    have h2 : projOrderTwo B ≤ B.totient / 2 := lem_lambdabound hB_odd (by omega)
    have h3 : B.totient / 2 ≤ (B - 1) / 2 :=
      Nat.div_le_div_right (Nat.le_pred_of_lt (Nat.totient_lt B (by omega)))
    have hlam : projOrderTwo B = (B - 1) / 2 := by omega
    have hne5 : B ≠ 5 := by rintro rfl; rw [maxTerminalCycleLen_base_five] at heq; omega
    have hB7 : 7 ≤ B := by rw [Nat.odd_iff] at hB_odd; omega
    exact ⟨hB7, hp, hlam⟩
  · have : NeZero B := ⟨by omega⟩
    obtain ⟨hc1, hc0⟩ := permCycleCount_doublingProj_of_prime hp hB_odd (by omega) hlam
    have hq3 : 3 ≤ (B - 1) / 2 := by omega
    have hsym := (permCycleCount_sym2Perm_of_singleCycle (doublingProj B hB_odd (by omega))
      hq3 hc1 hc0).2
    rw [maxTerminalCycleLen_kaprekarDigitStep_eq hB_odd hB3, doublingPair_def]
    exact hsym

/-- If `maxTerminalCycleLen (kaprekarDigitStep B) = (B - 1) / 2` for odd `B > 3`, then the number
of terminal cycles of maximal length is `(maxTerminalCycleLen (kaprekarDigitStep B) - 1) / 2`. -/
theorem cor_primecriterion {B : ℕ} (hB_odd : Odd B) (hB3 : 3 < B)
    (heq : maxTerminalCycleLen (kaprekarDigitStep B) = (B - 1) / 2) :
    terminalCycleCount (kaprekarDigitStep B) (maxTerminalCycleLen (kaprekarDigitStep B)) =
      (maxTerminalCycleLen (kaprekarDigitStep B) - 1) / 2 := by
  have : NeZero B := ⟨by omega⟩
  obtain ⟨hB7, hp, hlam⟩ := (cor_length hB_odd hB3).2.mp heq
  obtain ⟨hc1, hc0⟩ := permCycleCount_doublingProj_of_prime hp hB_odd (by omega) hlam
  have hq3 : 3 ≤ (B - 1) / 2 := by omega
  have hcnt := (permCycleCount_sym2Perm_of_singleCycle (doublingProj B hB_odd (by omega))
    hq3 hc1 hc0).1
  rw [heq, terminalCycleCount_kaprekarDigitStep_eq hB_odd hB3, doublingPair_def]
  exact hcnt

/-- In base `p = 7`, `λ(7) = 3`, `c_max(7) = 3`, and `N_7(3) = 1`. -/
theorem ex_counting_seven :
    projOrderTwo 7 = 3 ∧
      maxTerminalCycleLen (kaprekarDigitStep 7) = 3 ∧
      terminalCycleCount (kaprekarDigitStep 7) 3 = 1 := by
  have hlam : projOrderTwo 7 = 3 := projOrderTwo_seven
  have hcmax : maxTerminalCycleLen (kaprekarDigitStep 7) = 3 := by
    have h := (cor_length (by decide : Odd 7) (by decide)).2.mpr ⟨by decide, by decide, hlam⟩
    omega
  have hcnt := cor_primecriterion (by decide : Odd 7) (by decide) hcmax
  rw [hcmax] at hcnt
  exact ⟨hlam, hcmax, by omega⟩

/-- In base `p = 11`, `λ(11) = 5`, `c_max(11) = 5`, and `N_11(5) = 2`. -/
theorem ex_counting_eleven :
    projOrderTwo 11 = 5 ∧
      maxTerminalCycleLen (kaprekarDigitStep 11) = 5 ∧
      terminalCycleCount (kaprekarDigitStep 11) 5 = 2 := by
  have hlam : projOrderTwo 11 = 5 := ex_orderbound_eleven
  have hcmax : maxTerminalCycleLen (kaprekarDigitStep 11) = 5 := by
    have h := (cor_length (by decide : Odd 11) (by decide)).2.mpr ⟨by decide, by decide, hlam⟩
    omega
  have hcnt := cor_primecriterion (by decide : Odd 11) (by decide) hcmax
  rw [hcmax] at hcnt
  exact ⟨hlam, hcmax, by omega⟩

end

end Papers.arxiv_2606_20439
