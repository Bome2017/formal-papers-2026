module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shen Harman, Dana Paquin, "The One-Power
   Erdős Conjecture for Primes $p \equiv 7 \pmod{36}$", arXiv:2610.07214,
   https://arxiv.org/abs/2610.07214. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_07214.Basic
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.LiminfLimsup

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Conjectures and Unboundedness of Minimal Exponents for Primes $p \equiv 7 \pmod{36}$

This module formalizes the conjectures in Sections 1 and 6 and the unboundedness theorem for
minimal usable exponents in Section 6 of Shen Harman and Dana Paquin, *"The One-Power Erdős
Conjecture for Primes $p \equiv 7 \pmod{36}$"* (`arXiv:2610.07214`).

Every declaration in this module is proved in Lean with standard axioms (zero `megatheorem`,
zero `sorry`, zero custom axioms).

## Main declarations

- **One-power Erdős conjecture for primes (`conj:onepower`)**:
  `erdosOnePowerPrimeConjecture`, `erdosOnePowerPrimeConjecture_def`,
  `erdosOnePowerPrimeConjecture_iff`.
- **One-power conjecture for the class $p \equiv 7 \pmod{36}$ (`conj:class`)**:
  `ErdosOnePowerClassConjecture`, `erdosOnePowerClassConjecture_def`,
  `erdosOnePowerClassConjecture_iff`, `isAdmissibleExponent_of_eq_two_pow_add`,
  `erdosOnePowerClassConjecture_iff_isOnePowerSquarefree`,
  `erdosOnePowerPrimeConjecture_imp_class`.
- **Cofiniteness conjecture for the class (`conj:cofinite`)**:
  `ErdosOnePowerClassCofiniteConjecture`, `erdosOnePowerClassCofiniteConjecture_def`,
  `erdosOnePowerClassCofiniteConjecture_iff`,
  `erdosOnePowerClassCofiniteConjecture_iff_finite`,
  `erdosOnePowerClassCofiniteConjecture_iff_admissible`,
  `erdosOnePowerClassConjecture_imp_cofinite`.
- **Unboundedness of the minimal usable exponent (`prop:unbounded`)**:
  `exists_infinite_primes_no_usable_exponent_le`, `exists_infinite_primes_forall_rep_gt`,
  `minUsableExponent`, `minUsableExponent_def`, `natMinUsableExponent`,
  `natMinUsableExponent_def`, `minUsableExponent_le_of_squarefree_sub`,
  `minUsableExponent_eq_top_iff`, `minUsableExponent_lt_top_iff`,
  `natCast_natMinUsableExponent`, `natMinUsableExponent_spec`, `natMinUsableExponent_le`,
  `lt_minUsableExponent_iff`, `minUsableExponent_le_iff`,
  `lt_minUsableExponent_of_forall_not_squarefree`,
  `frequently_primes_lt_minUsableExponent`, `limsup_minUsableExponent_eq_top`,
  `minUsableExponent_seven`, `natMinUsableExponent_seven`.

## Source correspondence

- `Harman-Paquin-arXiv.tex`, Section 1 and
  Section 6:
  - `\label{conj:onepower}`: `erdosOnePowerPrimeConjecture`,
    `erdosOnePowerPrimeConjecture_def`, `erdosOnePowerPrimeConjecture_iff`.
  - `\label{conj:class}`: `ErdosOnePowerClassConjecture`, `erdosOnePowerClassConjecture_def`,
    `erdosOnePowerClassConjecture_iff`, `erdosOnePowerPrimeConjecture_imp_class`.
  - `\label{conj:cofinite}`: `ErdosOnePowerClassCofiniteConjecture`,
    `erdosOnePowerClassCofiniteConjecture_def`, `erdosOnePowerClassCofiniteConjecture_iff`,
    `erdosOnePowerClassCofiniteConjecture_iff_finite`,
    `erdosOnePowerClassConjecture_imp_cofinite`.
  - `\label{prop:unbounded}`: `exists_infinite_primes_no_usable_exponent_le`,
    `exists_infinite_primes_forall_rep_gt`, `minUsableExponent`, `natMinUsableExponent`,
    `lt_minUsableExponent_of_forall_not_squarefree`, `frequently_primes_lt_minUsableExponent`,
    `limsup_minUsableExponent_eq_top`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_07214

/-! ### 1. The One-Power Conjectures -/

/-- The one-power Erdős conjecture for primes: every prime `p` can be written as `p = 2 ^ a + m`
for some exponent `a : ℕ` and some positive squarefree integer `m : ℕ`. -/
abbrev erdosOnePowerPrimeConjecture : Prop :=
  Nat.ErdosOnePowerPrimeConjecture

/-- Definitional equality for `erdosOnePowerPrimeConjecture`. -/
theorem erdosOnePowerPrimeConjecture_def :
    erdosOnePowerPrimeConjecture = Nat.ErdosOnePowerPrimeConjecture :=
  rfl

/-- Unfolding equivalence for `erdosOnePowerPrimeConjecture`. -/
theorem erdosOnePowerPrimeConjecture_iff :
    erdosOnePowerPrimeConjecture ↔
      ∀ p : ℕ, p.Prime → Nat.IsOnePowerSquarefree p :=
  Nat.erdosOnePowerPrimeConjecture_iff

/-- The one-power Erdős conjecture for primes `p ≡ 7 [MOD 36]`: every prime `p ≡ 7 [MOD 36]`
can be written as `p = 2 ^ a + m` with `a` an admissible exponent (`a % 6 ≠ 4`) and `m` a
positive squarefree integer. -/
def ErdosOnePowerClassConjecture : Prop :=
  ∀ p : ℕ, p.Prime → p ≡ 7 [MOD 36] →
    ∃ a m : ℕ, IsAdmissibleExponent a ∧ 0 < m ∧ Squarefree m ∧ p = 2 ^ a + m

/-- Definitional equality for `ErdosOnePowerClassConjecture`. -/
theorem erdosOnePowerClassConjecture_def :
    ErdosOnePowerClassConjecture =
      (∀ p : ℕ, p.Prime → p ≡ 7 [MOD 36] →
        ∃ a m : ℕ, IsAdmissibleExponent a ∧ 0 < m ∧ Squarefree m ∧ p = 2 ^ a + m) :=
  rfl

/-- Unfolding equivalence for `ErdosOnePowerClassConjecture`. -/
theorem erdosOnePowerClassConjecture_iff :
    ErdosOnePowerClassConjecture ↔
      ∀ p : ℕ, p.Prime → p ≡ 7 [MOD 36] →
        ∃ a m : ℕ, IsAdmissibleExponent a ∧ 0 < m ∧ Squarefree m ∧ p = 2 ^ a + m :=
  Iff.rfl

/-- Any exponent `a` occurring in a decomposition `p = 2 ^ a + m` with `p ≡ 7 [MOD 36]` and `m`
squarefree is automatically admissible (`a % 6 ≠ 4`), because `9 ∣ p - 2 ^ a` for every
inadmissible `a`. -/
theorem isAdmissibleExponent_of_eq_two_pow_add {p a m : ℕ} (hp : p ≡ 7 [MOD 36])
    (hm_sq : Squarefree m) (hp_eq : p = 2 ^ a + m) :
    IsAdmissibleExponent a := by
  by_contra hadm
  have hle : 2 ^ a ≤ p := by omega
  have h9 : 9 ∣ p - 2 ^ a :=
    (nat_nine_dvd_sub_two_pow_iff_not_admissible hp hle).mpr hadm
  have hm_eq : p - 2 ^ a = m := by omega
  rw [hm_eq] at h9
  have hu : IsUnit 3 := hm_sq 3 (by simpa using h9)
  rw [Nat.isUnit_iff] at hu
  omega

/-- Equivalence between `ErdosOnePowerClassConjecture` and requiring `Nat.IsOnePowerSquarefree p`
for every prime `p ≡ 7 [MOD 36]`. -/
theorem erdosOnePowerClassConjecture_iff_isOnePowerSquarefree :
    ErdosOnePowerClassConjecture ↔
      ∀ p : ℕ, p.Prime → p ≡ 7 [MOD 36] → Nat.IsOnePowerSquarefree p := by
  rw [erdosOnePowerClassConjecture_iff]
  constructor
  · intro h p hp hp36
    obtain ⟨a, m, _, hm_pos, hm_sq, hp_eq⟩ := h p hp hp36
    exact Nat.isOnePowerSquarefree_iff.mpr ⟨a, m, hm_pos, hm_sq, hp_eq⟩
  · intro h p hp hp36
    obtain ⟨a, m, hm_pos, hm_sq, hp_eq⟩ := Nat.isOnePowerSquarefree_iff.mp (h p hp hp36)
    exact ⟨a, m, isAdmissibleExponent_of_eq_two_pow_add hp36 hm_sq hp_eq,
      hm_pos, hm_sq, hp_eq⟩

/-- The one-power Erdős conjecture for all primes implies the one-power conjecture for primes
`p ≡ 7 [MOD 36]`. -/
theorem erdosOnePowerPrimeConjecture_imp_class
    (h : Nat.ErdosOnePowerPrimeConjecture) : ErdosOnePowerClassConjecture :=
  erdosOnePowerClassConjecture_iff_isOnePowerSquarefree.mpr fun p hp _ ↦
    Nat.erdosOnePowerPrimeConjecture_iff.mp h p hp

/-- The cofiniteness conjecture for primes `p ≡ 7 [MOD 36]`: all sufficiently large primes
`p ≡ 7 [MOD 36]` admit a one-power squarefree representation. -/
def ErdosOnePowerClassCofiniteConjecture : Prop :=
  ∀ᶠ p : ℕ in Filter.atTop, p.Prime → p ≡ 7 [MOD 36] → Nat.IsOnePowerSquarefree p

/-- Definitional equality for `ErdosOnePowerClassCofiniteConjecture`. -/
theorem erdosOnePowerClassCofiniteConjecture_def :
    ErdosOnePowerClassCofiniteConjecture =
      (∀ᶠ p : ℕ in Filter.atTop, p.Prime → p ≡ 7 [MOD 36] → Nat.IsOnePowerSquarefree p) :=
  rfl

/-- Unfolding equivalence for `ErdosOnePowerClassCofiniteConjecture`. -/
theorem erdosOnePowerClassCofiniteConjecture_iff :
    ErdosOnePowerClassCofiniteConjecture ↔
      ∀ᶠ p : ℕ in Filter.atTop, p.Prime → p ≡ 7 [MOD 36] → Nat.IsOnePowerSquarefree p :=
  Iff.rfl

/-- `ErdosOnePowerClassCofiniteConjecture` holds if and only if the set of exceptional primes
`p ≡ 7 [MOD 36]` lacking a one-power squarefree representation is finite. -/
theorem erdosOnePowerClassCofiniteConjecture_iff_finite :
    ErdosOnePowerClassCofiniteConjecture ↔
      {p : ℕ | p.Prime ∧ p ≡ 7 [MOD 36] ∧ ¬ Nat.IsOnePowerSquarefree p}.Finite := by
  rw [erdosOnePowerClassCofiniteConjecture_iff, Filter.eventually_atTop, Set.finite_iff_bddAbove]
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N, fun p hp ↦ ?_⟩
    rcases hp with ⟨hp_prime, hp36, hp_nsq⟩
    by_contra hlt
    exact hp_nsq (hN p (Nat.le_of_not_ge hlt) hp_prime hp36)
  · rintro ⟨N, hN⟩
    refine ⟨N + 1, fun p hp hp_prime hp36 ↦ ?_⟩
    by_contra hp_nsq
    have hle : p ≤ N := hN ⟨hp_prime, hp36, hp_nsq⟩
    omega

/-- `ErdosOnePowerClassCofiniteConjecture` is equivalent to the existence of an admissible
exponent representation `p = 2 ^ a + m` for all sufficiently large primes `p ≡ 7 [MOD 36]`. -/
theorem erdosOnePowerClassCofiniteConjecture_iff_admissible :
    ErdosOnePowerClassCofiniteConjecture ↔
      ∀ᶠ p : ℕ in Filter.atTop, p.Prime → p ≡ 7 [MOD 36] →
        ∃ a m : ℕ, IsAdmissibleExponent a ∧ 0 < m ∧ Squarefree m ∧ p = 2 ^ a + m := by
  rw [erdosOnePowerClassCofiniteConjecture_iff]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun p ↦ ?_)
  constructor
  · intro h hp hp36
    obtain ⟨a, m, hm_pos, hm_sq, hp_eq⟩ := Nat.isOnePowerSquarefree_iff.mp (h hp hp36)
    exact ⟨a, m, isAdmissibleExponent_of_eq_two_pow_add hp36 hm_sq hp_eq,
      hm_pos, hm_sq, hp_eq⟩
  · intro h hp hp36
    obtain ⟨a, m, _, hm_pos, hm_sq, hp_eq⟩ := h hp hp36
    exact Nat.isOnePowerSquarefree_iff.mpr ⟨a, m, hm_pos, hm_sq, hp_eq⟩

/-- The universal one-power conjecture for primes `p ≡ 7 [MOD 36]` implies the cofiniteness
conjecture for the class. -/
theorem erdosOnePowerClassConjecture_imp_cofinite
    (h : ErdosOnePowerClassConjecture) : ErdosOnePowerClassCofiniteConjecture :=
  erdosOnePowerClassCofiniteConjecture_iff.mpr
    (Filter.Eventually.of_forall (erdosOnePowerClassConjecture_iff_isOnePowerSquarefree.mp h))

/-! ### 2. Unboundedness of the Minimal Usable Exponent -/

private noncomputable def oddPrimeFromFive (a : ℕ) : ℕ :=
  Nat.nth Nat.Prime (a + 2)

private lemma oddPrimeFromFive_prime (a : ℕ) : (oddPrimeFromFive a).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (a + 2)

private lemma five_le_oddPrimeFromFive (a : ℕ) : 5 ≤ oddPrimeFromFive a := by
  have h0 : 2 ≤ Nat.nth Nat.Prime 0 :=
    (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime 0).two_le
  have h1 : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime 1 :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (by decide)
  have h2 : Nat.nth Nat.Prime 1 < oddPrimeFromFive a :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  have h4 : oddPrimeFromFive a ≠ 4 := fun h ↦ by
    have hp := oddPrimeFromFive_prime a
    rw [h] at hp
    exact (by decide : ¬ Nat.Prime 4) hp
  omega

private lemma oddPrimeFromFive_injective : Function.Injective oddPrimeFromFive := by
  intro a b hab
  have h := Nat.nth_injective Nat.infinite_setOfPred_prime hab
  omega

private lemma coprime_36_oddPrimeFromFive_sq (a : ℕ) :
    Nat.Coprime 36 ((oddPrimeFromFive a) ^ 2) := by
  have hq : (oddPrimeFromFive a).Prime := oddPrimeFromFive_prime a
  have hq5 : 5 ≤ oddPrimeFromFive a := five_le_oddPrimeFromFive a
  have h2 : Nat.Coprime 2 (oddPrimeFromFive a) :=
    (Nat.coprime_primes Nat.prime_two hq).mpr (by omega)
  have h3 : Nat.Coprime 3 (oddPrimeFromFive a) :=
    (Nat.coprime_primes Nat.prime_three hq).mpr (by omega)
  have h36 : Nat.Coprime 36 (oddPrimeFromFive a) := by
    have hpow : (36 : ℕ) = 2 ^ 2 * 3 ^ 2 := by decide
    rw [hpow]
    exact (h2.pow_left 2).mul_left (h3.pow_left 2)
  exact h36.pow_right 2

private lemma coprime_two_pow_oddPrimeFromFive_sq (a : ℕ) :
    Nat.Coprime (2 ^ a) ((oddPrimeFromFive a) ^ 2) := by
  have hq : (oddPrimeFromFive a).Prime := oddPrimeFromFive_prime a
  have hq5 : 5 ≤ oddPrimeFromFive a := five_le_oddPrimeFromFive a
  exact ((Nat.coprime_primes Nat.prime_two hq).mpr (by omega)).pow a 2

/-- For every bound `L : ℕ`, there exist infinitely many primes `p ≡ 7 [MOD 36]` such that every
`a ≤ L` satisfies `2 ^ a < p` and `¬ Squarefree (p - 2 ^ a)`. -/
theorem exists_infinite_primes_no_usable_exponent_le (L : ℕ) :
    {p : ℕ | p.Prime ∧ p ≡ 7 [MOD 36] ∧
      ∀ a ≤ L, 2 ^ a < p ∧ ¬ Squarefree (p - 2 ^ a)}.Infinite := by
  classical
  let A : Finset ℕ := (Finset.range (L + 1)).filter IsAdmissibleExponent
  let aRem : Option A → ℕ
    | none => 7
    | some x => 2 ^ x.1
  let sMod : Option A → ℕ
    | none => 36
    | some x => (oddPrimeFromFive x.1) ^ 2
  have hs : ∀ i ∈ (Finset.univ : Finset (Option A)), sMod i ≠ 0 := by
    intro i _
    rcases i with _ | x
    · simp [sMod]
    · have h5 := five_le_oddPrimeFromFive x.1
      positivity
  have pp : Set.Pairwise (Finset.univ : Finset (Option A))
      (fun i j ↦ Nat.Coprime (sMod i) (sMod j)) := by
    intro i _ j _ hij
    rcases i with _ | x <;> rcases j with _ | y
    · exact absurd rfl hij
    · exact coprime_36_oddPrimeFromFive_sq y.1
    · exact (coprime_36_oddPrimeFromFive_sq x.1).symm
    · have hne : x.1 ≠ y.1 := fun h ↦ hij (congrArg some (Subtype.ext h))
      have hqne : oddPrimeFromFive x.1 ≠ oddPrimeFromFive y.1 :=
        fun h ↦ hne (oddPrimeFromFive_injective h)
      exact ((Nat.coprime_primes (oddPrimeFromFive_prime x.1)
        (oddPrimeFromFive_prime y.1)).mpr hqne).pow 2 2
  let crt := Nat.chineseRemainderOfFinset aRem sMod Finset.univ hs pp
  let r : ℕ := crt.1
  let M : ℕ := ∏ i : Option A, sMod i
  have hM_ne : M ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi ↦ hs i hi
  have hcop : Nat.Coprime r M := by
    rw [Nat.coprime_fintype_prod_right_iff]
    intro i
    have hmod : r ≡ aRem i [MOD sMod i] := crt.2 i (Finset.mem_univ i)
    rw [Nat.coprime_iff_gcd_eq_one, hmod.gcd_eq, ← Nat.coprime_iff_gcd_eq_one]
    rcases i with _ | x
    · simp only [aRem, sMod]
      decide
    · exact coprime_two_pow_oddPrimeFromFive_sq x.1
  have hinf : {p : ℕ | p.Prime ∧ p ≡ r [MOD M]}.Infinite :=
    Nat.infinite_setOfPred_prime_and_modEq hM_ne hcop
  refine (hinf.sdiff (Set.finite_le_nat (2 ^ L))).mono fun p hp ↦ ?_
  rcases hp with ⟨⟨hp_prime, hpr⟩, hp_gt⟩
  simp only [Set.mem_ofPred_eq, not_le] at hp_gt
  have hmod_i : ∀ i : Option A, p ≡ aRem i [MOD sMod i] := fun i ↦
    (hpr.of_dvd (Finset.dvd_prod_of_mem sMod (Finset.mem_univ i))).trans
      (crt.2 i (Finset.mem_univ i))
  have hp36 : p ≡ 7 [MOD 36] := hmod_i none
  refine ⟨hp_prime, hp36, fun a ha ↦ ?_⟩
  have hpow_le : 2 ^ a ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) ha
  have h2p : 2 ^ a < p := lt_of_le_of_lt hpow_le hp_gt
  refine ⟨h2p, ?_⟩
  by_cases hadm : IsAdmissibleExponent a
  · have ha_mem : a ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hadm⟩
    have hpa : p ≡ 2 ^ a [MOD (oddPrimeFromFive a) ^ 2] := hmod_i (some ⟨a, ha_mem⟩)
    have hdvd : (oddPrimeFromFive a) ^ 2 ∣ p - 2 ^ a := hpa.symm.dvd'
    exact not_squarefree_iff_exists_prime_sq_dvd.mpr
      ⟨oddPrimeFromFive a, oddPrimeFromFive_prime a, hdvd⟩
  · have h9 : 9 ∣ p - 2 ^ a :=
      (nat_nine_dvd_sub_two_pow_iff_not_admissible hp36 h2p.le).mpr hadm
    have h3 : 3 ^ 2 ∣ p - 2 ^ a := by simpa using h9
    exact not_squarefree_iff_exists_prime_sq_dvd.mpr ⟨3, Nat.prime_three, h3⟩

/-- Witness formulation of exponent unboundedness: for every bound `L : ℕ`, there exist
infinitely many primes `p ≡ 7 [MOD 36]` such that every one-power squarefree representation
`p = 2 ^ a + m` (`0 < m`, `Squarefree m`) has `L < a`. -/
theorem exists_infinite_primes_forall_rep_gt (L : ℕ) :
    {p : ℕ | p.Prime ∧ p ≡ 7 [MOD 36] ∧
      ∀ a m : ℕ, 0 < m → Squarefree m → p = 2 ^ a + m → L < a}.Infinite := by
  refine (exists_infinite_primes_no_usable_exponent_le L).mono fun p hp ↦ ?_
  refine ⟨hp.1, hp.2.1, fun a m _ hm_sq hp_eq ↦ ?_⟩
  by_contra haL
  have hm_eq : p - 2 ^ a = m := by omega
  exact (hp.2.2 a (Nat.le_of_not_gt haL)).2 (hm_eq ▸ hm_sq)

/-- The smallest usable exponent `a : ℕ` for which `2 ^ a < p` and `p - 2 ^ a` is squarefree,
valued in `ℕ∞` (taking the value `⊤` when no usable exponent exists). -/
noncomputable def minUsableExponent (p : ℕ) : ℕ∞ :=
  ⨅ a : {a : ℕ // 2 ^ a < p ∧ Squarefree (p - 2 ^ a)}, (a.1 : ℕ∞)

/-- Definitional equality for `minUsableExponent`. -/
theorem minUsableExponent_def (p : ℕ) :
    minUsableExponent p =
      ⨅ a : {a : ℕ // 2 ^ a < p ∧ Squarefree (p - 2 ^ a)}, (a.1 : ℕ∞) :=
  rfl

/-- The natural-number smallest usable exponent `a : ℕ` for which `2 ^ a < p` and `p - 2 ^ a`
is squarefree, defined via `sInf` on `ℕ`. -/
noncomputable def natMinUsableExponent (p : ℕ) : ℕ :=
  sInf {a : ℕ | 2 ^ a < p ∧ Squarefree (p - 2 ^ a)}

/-- Definitional equality for `natMinUsableExponent`. -/
theorem natMinUsableExponent_def (p : ℕ) :
    natMinUsableExponent p = sInf {a : ℕ | 2 ^ a < p ∧ Squarefree (p - 2 ^ a)} :=
  rfl

/-- Any usable exponent `a` (`2 ^ a < p` and `Squarefree (p - 2 ^ a)`) bounds
`minUsableExponent p` from above. -/
theorem minUsableExponent_le_of_squarefree_sub {p a : ℕ} (hlt : 2 ^ a < p)
    (hsq : Squarefree (p - 2 ^ a)) :
    minUsableExponent p ≤ (a : ℕ∞) := by
  rw [minUsableExponent_def]
  exact iInf_le (fun x : {x : ℕ // 2 ^ x < p ∧ Squarefree (p - 2 ^ x)} ↦ (x.1 : ℕ∞)) ⟨a, hlt, hsq⟩

/-- `minUsableExponent p = ⊤` if and only if `p` admits no one-power squarefree
representation. -/
theorem minUsableExponent_eq_top_iff {p : ℕ} :
    minUsableExponent p = ⊤ ↔ ¬ Nat.IsOnePowerSquarefree p := by
  rw [minUsableExponent_def, ENat.iInf_natCast_eq_top, isEmpty_subtype,
    Nat.isOnePowerSquarefree_iff_sub]
  push Not
  rfl

/-- `minUsableExponent p < ⊤` if and only if `p` admits a one-power squarefree
representation. -/
theorem minUsableExponent_lt_top_iff {p : ℕ} :
    minUsableExponent p < ⊤ ↔ Nat.IsOnePowerSquarefree p := by
  rw [minUsableExponent_def, ENat.iInf_natCast_lt_top, nonempty_subtype,
    Nat.isOnePowerSquarefree_iff_sub]

/-- When `Nat.IsOnePowerSquarefree p` holds, the coercion of `natMinUsableExponent p` to `ℕ∞`
agrees with `minUsableExponent p`. -/
theorem natCast_natMinUsableExponent {p : ℕ} (hp : Nat.IsOnePowerSquarefree p) :
    (natMinUsableExponent p : ℕ∞) = minUsableExponent p := by
  have hne : {a : ℕ | 2 ^ a < p ∧ Squarefree (p - 2 ^ a)}.Nonempty :=
    Nat.isOnePowerSquarefree_iff_sub.mp hp
  rw [natMinUsableExponent_def, ENat.natCast_sInf hne, minUsableExponent_def, iInf_subtype]
  rfl

/-- When `Nat.IsOnePowerSquarefree p` holds, `natMinUsableExponent p` is itself a usable
exponent for `p`. -/
theorem natMinUsableExponent_spec {p : ℕ} (hp : Nat.IsOnePowerSquarefree p) :
    2 ^ natMinUsableExponent p < p ∧ Squarefree (p - 2 ^ natMinUsableExponent p) := by
  have hne : {a : ℕ | 2 ^ a < p ∧ Squarefree (p - 2 ^ a)}.Nonempty :=
    Nat.isOnePowerSquarefree_iff_sub.mp hp
  exact Nat.sInf_mem hne

/-- Any usable exponent `a` (`2 ^ a < p` and `Squarefree (p - 2 ^ a)`) bounds
`natMinUsableExponent p` from above. -/
theorem natMinUsableExponent_le {p a : ℕ} (hlt : 2 ^ a < p)
    (hsq : Squarefree (p - 2 ^ a)) :
    natMinUsableExponent p ≤ a :=
  Nat.sInf_le ⟨hlt, hsq⟩

/-- Characterization of `(L : ℕ∞) < minUsableExponent p`: no exponent `a ≤ L` satisfies both
`2 ^ a < p` and `Squarefree (p - 2 ^ a)`. -/
theorem lt_minUsableExponent_iff {p L : ℕ} :
    (L : ℕ∞) < minUsableExponent p ↔ ∀ a ≤ L, 2 ^ a < p → ¬ Squarefree (p - 2 ^ a) := by
  constructor
  · intro hlt a ha h2p hsq
    have hle : minUsableExponent p ≤ (a : ℕ∞) := minUsableExponent_le_of_squarefree_sub h2p hsq
    have haL : (a : ℕ∞) ≤ (L : ℕ∞) := Nat.cast_le.mpr ha
    exact absurd (hlt.trans_le (hle.trans haL)) (lt_irrefl _)
  · intro h
    have hsucc : ((L + 1 : ℕ) : ℕ∞) ≤ minUsableExponent p := by
      rw [minUsableExponent_def]
      refine le_iInf fun a ↦ Nat.cast_le.mpr ?_
      by_contra hlt
      exact h a.1 (by omega) a.2.1 a.2.2
    exact (Nat.cast_lt.mpr (Nat.lt_succ_self L)).trans_le hsucc

/-- Characterization of `minUsableExponent p ≤ (L : ℕ∞)`: some exponent `a ≤ L` satisfies both
`2 ^ a < p` and `Squarefree (p - 2 ^ a)`. -/
theorem minUsableExponent_le_iff {p L : ℕ} :
    minUsableExponent p ≤ (L : ℕ∞) ↔ ∃ a ≤ L, 2 ^ a < p ∧ Squarefree (p - 2 ^ a) := by
  rw [← not_lt, lt_minUsableExponent_iff]
  push Not
  rfl

/-- If no exponent `a ≤ L` yields a positive squarefree remainder `p - 2 ^ a`, then
`(L : ℕ∞) < minUsableExponent p`. -/
theorem lt_minUsableExponent_of_forall_not_squarefree {p L : ℕ}
    (h : ∀ a ≤ L, 2 ^ a < p → ¬ Squarefree (p - 2 ^ a)) :
    (L : ℕ∞) < minUsableExponent p :=
  lt_minUsableExponent_iff.mpr h

/-- For every bound `L : ℕ`, there are infinitely many primes `p ≡ 7 [MOD 36]` (frequently as
`p → ∞`) satisfying `(L : ℕ∞) < minUsableExponent p`. -/
theorem frequently_primes_lt_minUsableExponent (L : ℕ) :
    ∃ᶠ p in Filter.atTop,
      p.Prime ∧ p ≡ 7 [MOD 36] ∧ (L : ℕ∞) < minUsableExponent p := by
  rw [Nat.frequently_atTop_iff_infinite]
  refine (exists_infinite_primes_no_usable_exponent_le L).mono fun p hp ↦ ?_
  exact ⟨hp.1, hp.2.1,
    lt_minUsableExponent_of_forall_not_squarefree fun a ha _ ↦ (hp.2.2 a ha).2⟩

/-- The limit superior of `minUsableExponent p` over primes `p ≡ 7 [MOD 36]` equals `⊤` (`∞`),
demonstrating that no finite upper bound on the exponent suffices across the class. -/
theorem limsup_minUsableExponent_eq_top :
    Filter.limsup
      (fun p : ℕ ↦ if p.Prime ∧ p ≡ 7 [MOD 36] then minUsableExponent p else 0)
      Filter.atTop = ⊤ := by
  set f : ℕ → ℕ∞ :=
    fun p ↦ if p.Prime ∧ p ≡ 7 [MOD 36] then minUsableExponent p else 0
  have hle : ∀ L : ℕ, (L : ℕ∞) ≤ Filter.limsup f Filter.atTop := by
    intro L
    refine Filter.le_limsup_of_frequently_le' ?_
    exact (frequently_primes_lt_minUsableExponent L).mono fun p ⟨hp, hp36, hlt⟩ ↦ by
      simp only [f, hp, hp36, and_self, ↓reduceIte]
      exact hlt.le
  by_contra htop
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp htop
  have hle_n := hle (n + 1)
  rw [← hn] at hle_n
  have hnat : n + 1 ≤ n := Nat.cast_le.mp hle_n
  omega

/-- Benchmark evaluation at the smallest prime `p = 7 ≡ 7 [MOD 36]`: since `7 - 2 ^ 0 = 6` is
squarefree, `minUsableExponent 7 = 0`. -/
theorem minUsableExponent_seven : minUsableExponent 7 = 0 := by
  have h6 : Squarefree (7 - 2 ^ 0) := by
    have h23 : (7 - 2 ^ 0 : ℕ) = 2 * 3 := by decide
    rw [h23, Nat.squarefree_mul (by decide : Nat.Coprime 2 3)]
    exact ⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩
  exact le_antisymm (minUsableExponent_le_of_squarefree_sub (by decide) h6) bot_le

/-- Benchmark evaluation at `p = 7`: `natMinUsableExponent 7 = 0`. -/
theorem natMinUsableExponent_seven : natMinUsableExponent 7 = 0 := by
  have hcast : (natMinUsableExponent 7 : ℕ∞) = (0 : ℕ) := by
    rw [natCast_natMinUsableExponent Nat.isOnePowerSquarefree_seven, minUsableExponent_seven]
    rfl
  exact Nat.cast_injective hcast

end Papers.arxiv_2610_07214
