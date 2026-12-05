module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Daniel Tamayo-Castro, Aldo
   Ramirez-Arellano, Juan Bory-Reyes, "Exploring topological features of a complex network of
   prime factors and composite numbers", arXiv:2610.33873 (v1),
   https://arxiv.org/abs/2610.33873v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserSchoenfeldBounds
public import PaperLib.NumberTheory.ExplicitPrimeBounds.Hanson
public import PaperLib.NumberTheory.Transcendental.ElementaryValues
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith

/-!
# Prime Preliminaries, Sieve of Eratosthenes, and Prime-Interval Density Lemma

This module formalizes the number-theoretic preliminaries of the paper: the divisor
characterization of primes, the canonical strictly-increasing prime-power list form of the
Fundamental Theorem of Arithmetic, the Sieve of Eratosthenes algorithm with its exact loop
invariant and termination bound `p^2 > N`, strict Rosser–Schoenfeld prime-counting bounds, and the
existence of a prime in `(N / 3, N / 2]` for every `N ≥ 4` with `N ≠ 9` and `N ≠ 21`.

## Main declarations

- **Prime characterization & Fundamental Theorem of Arithmetic**:
  - `Papers.arxiv_2610_33873.prime_iff_divisors`: characterization `p.Prime ↔ p ≠ 1 ∧ ∀ d,
    d ∣ p → d = 1 ∨ d = p`.
  - `Papers.arxiv_2610_33873.IsPrimePowerList`,
    `Papers.arxiv_2610_33873.evalPrimePowerList`,
    `Papers.arxiv_2610_33873.primePowerFactorList`,
    `Papers.arxiv_2610_33873.isPrimePowerList_primePowerFactorList`,
    `Papers.arxiv_2610_33873.evalPrimePowerList_primePowerFactorList`,
    `Papers.arxiv_2610_33873.fundamentalTheoremOfArithmetic`: unique strictly increasing
    prime-power factorization for every integer `n > 1`.
- **Sieve of Eratosthenes**:
  - `Papers.arxiv_2610_33873.eratosthenesStep`,
    `Papers.arxiv_2610_33873.eratosthenesSieve`,
    `Papers.arxiv_2610_33873.mem_eratosthenesSieve_iff`,
    `Papers.arxiv_2610_33873.toFinset_eratosthenesSieve_eq_primesLE`: faithful sieve state
    transition stopping once `p^2 > N` and correctness against `Nat.primesLE N`.
- **Rosser–Schoenfeld bounds & prime-in-`(N/3, N/2]` lemma**:
  - `Papers.arxiv_2610_33873.div_log_lt_primeCounting`,
    `Papers.arxiv_2610_33873.primeCounting_lt_125506_mul_div_log`: strict prime-counting bounds
    `N / log N < π(N)` (`17 ≤ N`) and `π(N) < 1.25506 * N / log N` (`1 < N`).
  - `Papers.arxiv_2610_33873.exists_prime_in_interval`,
    `Papers.arxiv_2610_33873.primeCounting_div_three_lt_div_two`,
    `Papers.arxiv_2610_33873.not_exists_prime_in_interval_nine`,
    `Papers.arxiv_2610_33873.not_exists_prime_in_interval_twenty_one`: existence of a prime in
    `(N/3, N/2]` for `N ≥ 4`, `N ≠ 9, 21`, with exact sharpness counterexamples at `N = 9` and
    `N = 21`.

## Source correspondence

Corresponds to Carlos Daniel Tamayo-Castro, Aldo Ramirez-Arellano, and Juan Bory-Reyes,
*Exploring topological features of a complex network of prime factors and composite numbers*,
`arXiv:2610.33873v1` (`apssamp.tex`):

- **Section II.B, Definition 7 (lines 191–193)**: `prime_iff_divisors`.
- **Section II.B, Theorem 1 (lines 195–201)**: `fundamentalTheoremOfArithmetic`.
- **Section II.B, Theorem 2 (lines 204–214)**: `eratosthenesStep`, `eratosthenesSieve`,
  `mem_eratosthenesSieve_iff`.
- **Section II.B, Theorem 3 (`\label{TheoEstPrim}`, lines 217–228)**:
  `div_log_lt_primeCounting`, `primeCounting_lt_125506_mul_div_log`.
- **Section III.A, Lemma 1 (`\label{LemPriN3N2}`, lines 262–279)**:
  `exists_prime_in_interval`, `primeCounting_div_three_lt_div_two`.

## Formalization Notes

None for the results in this module.
-/

@[expose] public section

namespace Papers.arxiv_2610_33873

/-! ### 1. Prime Characterization and Fundamental Theorem of Arithmetic -/

/-- Divisor characterization of prime numbers: a natural number `p` is prime if and only if
`p ≠ 1` and its only natural-number divisors are `1` and `p`. -/
theorem prime_iff_divisors {p : ℕ} :
    p.Prime ↔ p ≠ 1 ∧ ∀ d : ℕ, d ∣ p → d = 1 ∨ d = p := by
  constructor
  · intro hp
    exact ⟨hp.ne_one, fun d hd ↦ hp.eq_one_or_self_of_dvd d hd⟩
  · rintro ⟨hp1, hdvd⟩
    have hp0 : p ≠ 0 := by
      rintro rfl
      rcases hdvd 2 (dvd_zero 2) with h | h <;> omega
    exact Nat.prime_def_lt.mpr ⟨by omega, fun m _ hmd ↦
      (hdvd m hmd).resolve_right (by omega)⟩

/-- Predicate expressing that `l` is a list of `(prime, exponent)` pairs with all primes strictly
increasing and all exponents positive (`≥ 1`). -/
def IsPrimePowerList (l : List (ℕ × ℕ)) : Prop :=
  (∀ x ∈ l, x.1.Prime ∧ 1 ≤ x.2) ∧ (l.map Prod.fst).Pairwise (· < ·)

/-- Unfolding lemma for `IsPrimePowerList`. -/
lemma isPrimePowerList_def (l : List (ℕ × ℕ)) :
    IsPrimePowerList l =
      ((∀ x ∈ l, x.1.Prime ∧ 1 ≤ x.2) ∧ (l.map Prod.fst).Pairwise (· < ·)) :=
  rfl

/-- Characterization of `IsPrimePowerList []`. -/
@[simp, grind =]
lemma isPrimePowerList_nil : IsPrimePowerList [] ↔ True := by
  simp [isPrimePowerList_def]

/-- Characterization of `IsPrimePowerList ((p, α) :: rest)`. -/
@[simp, grind =]
lemma isPrimePowerList_cons {p α : ℕ} {rest : List (ℕ × ℕ)} :
    IsPrimePowerList ((p, α) :: rest) ↔
      p.Prime ∧ 1 ≤ α ∧ (∀ q ∈ rest, p < q.1) ∧ IsPrimePowerList rest := by
  simp only [isPrimePowerList_def, List.mem_cons, forall_eq_or_imp, List.map_cons,
    List.pairwise_cons, List.mem_map, forall_exists_index, and_imp]
  constructor
  · rintro ⟨⟨⟨hp, hα⟩, hrest⟩, hlt, hpw⟩
    exact ⟨hp, hα, fun q hq ↦ hlt q.1 q hq rfl, hrest, hpw⟩
  · rintro ⟨hp, hα, hlt, hrest, hpw⟩
    exact ⟨⟨⟨hp, hα⟩, hrest⟩, fun a q hq ha ↦ ha ▸ hlt q hq, hpw⟩

/-- Evaluation of a prime-power list `[(p₁, α₁), ..., (pₖ, αₖ)]` as `∏ i, pᵢ ^ αᵢ`. -/
def evalPrimePowerList (l : List (ℕ × ℕ)) : ℕ :=
  (l.map fun x ↦ x.1 ^ x.2).prod

/-- Unfolding lemma for `evalPrimePowerList`. -/
lemma evalPrimePowerList_def (l : List (ℕ × ℕ)) :
    evalPrimePowerList l = (l.map fun x ↦ x.1 ^ x.2).prod :=
  rfl

/-- Evaluation of the empty prime-power list. -/
@[simp, grind =]
lemma evalPrimePowerList_nil : evalPrimePowerList [] = 1 := by
  simp [evalPrimePowerList_def]

/-- Evaluation of `((p, α) :: rest)`. -/
@[simp, grind =]
lemma evalPrimePowerList_cons (p α : ℕ) (rest : List (ℕ × ℕ)) :
    evalPrimePowerList ((p, α) :: rest) = p ^ α * evalPrimePowerList rest := by
  simp [evalPrimePowerList_def]

private lemma evalPrimePowerList_ne_zero {l : List (ℕ × ℕ)} (hl : IsPrimePowerList l) :
    evalPrimePowerList l ≠ 0 := by
  induction l with
  | nil => simp
  | cons x rest ih =>
    rcases x with ⟨p, α⟩
    rw [isPrimePowerList_cons] at hl
    rw [evalPrimePowerList_cons]
    exact mul_ne_zero (pow_ne_zero α hl.1.ne_zero) (ih hl.2.2.2)

private lemma mem_primeFactors_evalPrimePowerList {l : List (ℕ × ℕ)} (hl : IsPrimePowerList l)
    {q : ℕ} : q ∈ (evalPrimePowerList l).primeFactors ↔ q ∈ l.map Prod.fst := by
  induction l with
  | nil => simp
  | cons x rest ih =>
    rcases x with ⟨p, α⟩
    rw [isPrimePowerList_cons] at hl
    rw [evalPrimePowerList_cons, Nat.primeFactors_mul (pow_ne_zero α hl.1.ne_zero)
      (evalPrimePowerList_ne_zero hl.2.2.2), Nat.primeFactors_pow p (by omega : α ≠ 0),
      hl.1.primeFactors,
      Finset.mem_union, Finset.mem_singleton, ih hl.2.2.2, List.map_cons, List.mem_cons]

private lemma factorization_evalPrimePowerList_mem {l : List (ℕ × ℕ)} (hl : IsPrimePowerList l)
    {p α : ℕ} (hx : (p, α) ∈ l) : (evalPrimePowerList l).factorization p = α := by
  induction l with
  | nil => simp at hx
  | cons y rest ih =>
    rcases y with ⟨q, β⟩
    rw [isPrimePowerList_cons] at hl
    rw [evalPrimePowerList_cons, Nat.factorization_mul (pow_ne_zero β hl.1.ne_zero)
      (evalPrimePowerList_ne_zero hl.2.2.2), Finsupp.add_apply,
      Nat.Prime.factorization_pow hl.1, Finsupp.single_apply]
    rcases List.mem_cons.mp hx with hxy | hrest
    · rcases Prod.ext_iff.mp hxy with ⟨rfl, rfl⟩
      have hnot : p ∉ (evalPrimePowerList rest).primeFactors := by
        rw [mem_primeFactors_evalPrimePowerList hl.2.2.2, List.mem_map]
        rintro ⟨z, hz, rfl⟩
        exact (hl.2.2.1 z hz).false
      have hzero : (evalPrimePowerList rest).factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (fun hdvd ↦ hnot
          (Nat.mem_primeFactors.mpr ⟨hl.1, hdvd, evalPrimePowerList_ne_zero hl.2.2.2⟩))
      simp [hzero]
    · have hpq : q ≠ p := by
        intro heq
        subst heq
        exact (hl.2.2.1 (q, α) hrest).false
      simp [hpq, ih hl.2.2.2 hrest]

private lemma eq_of_pairwise_lt_of_iff :
    ∀ {l₁ l₂ : List ℕ}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => by
    have := (h b).mpr (by simp)
    simp at this
  | a :: _, [], _, _, h => by
    have := (h a).mp (by simp)
    simp at this
  | a :: l₁, b :: l₂, h1, h2, hiff => by
    rw [List.pairwise_cons] at h1 h2
    have ha : a ∈ b :: l₂ := (hiff a).mp (by simp)
    have hb : b ∈ a :: l₁ := (hiff b).mpr (by simp)
    have hab : a = b := by
      rcases List.mem_cons.mp ha with rfl | ha'
      · rfl
      · rcases List.mem_cons.mp hb with rfl | hb'
        · rfl
        · exact absurd ((h2.1 a ha').trans (h1.1 b hb')) (lt_irrefl b)
    subst hab
    congr 1
    refine eq_of_pairwise_lt_of_iff h1.2 h2.2 fun x ↦ ?_
    constructor
    · intro hx
      have hxne : x ≠ a := (h1.1 x hx).ne'
      rcases List.mem_cons.mp ((hiff x).mp (List.mem_cons_of_mem a hx)) with rfl | hx2
      · exact absurd rfl hxne
      · exact hx2
    · intro hx
      have hxne : x ≠ a := (h2.1 x hx).ne'
      rcases List.mem_cons.mp ((hiff x).mpr (List.mem_cons_of_mem a hx)) with rfl | hx1
      · exact absurd rfl hxne
      · exact hx1

private lemma pairwise_lt_of_pairwise_le_nodup :
    ∀ {l : List ℕ}, l.Pairwise (· ≤ ·) → l.Nodup → l.Pairwise (· < ·)
  | [], _, _ => List.Pairwise.nil
  | a :: l, hle, hnd => by
    rw [List.pairwise_cons] at hle ⊢
    rw [List.nodup_cons] at hnd
    refine ⟨fun b hb ↦ lt_of_le_of_ne (hle.1 b hb) ?_,
      pairwise_lt_of_pairwise_le_nodup hle.2 hnd.2⟩
    intro hab
    subst hab
    exact hnd.1 hb

private lemma pairwise_lt_sort_finset (s : Finset ℕ) : (s.sort (· ≤ ·)).Pairwise (· < ·) :=
  pairwise_lt_of_pairwise_le_nodup (Finset.pairwise_sort s (· ≤ ·)) (Finset.sort_nodup s (· ≤ ·))

/-- Canonical strictly-increasing prime-power list `(p₁, α₁), ..., (pₖ, αₖ)` of `n : ℕ`. -/
def primePowerFactorList (n : ℕ) : List (ℕ × ℕ) :=
  (n.primeFactors.sort (· ≤ ·)).map fun p ↦ (p, n.factorization p)

/-- Unfolding lemma for `primePowerFactorList`. -/
lemma primePowerFactorList_def (n : ℕ) :
    primePowerFactorList n = (n.primeFactors.sort (· ≤ ·)).map fun p ↦ (p, n.factorization p) :=
  rfl

/-- `primePowerFactorList n` is always a valid strictly-increasing positive-exponent prime-power
list. -/
lemma isPrimePowerList_primePowerFactorList (n : ℕ) :
    IsPrimePowerList (primePowerFactorList n) := by
  rw [isPrimePowerList_def, primePowerFactorList_def]
  constructor
  · intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨p, hp, rfl⟩
    rw [Finset.mem_sort] at hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hn0 : n ≠ 0 := (Nat.mem_primeFactors.mp hp).2.2
    exact ⟨hprime, hprime.factorization_pos_of_dvd hn0 hdvd⟩
  · rw [List.map_map]
    have hmap : ((fun x : ℕ × ℕ ↦ x.1) ∘ fun p ↦ (p, n.factorization p)) = id := rfl
    rw [hmap, List.map_id]
    exact pairwise_lt_sort_finset n.primeFactors

/-- For every nonzero `n : ℕ`, `evalPrimePowerList (primePowerFactorList n) = n`. -/
lemma evalPrimePowerList_primePowerFactorList {n : ℕ} (hn : n ≠ 0) :
    evalPrimePowerList (primePowerFactorList n) = n := by
  rw [evalPrimePowerList_def, primePowerFactorList_def, List.map_map]
  have hcomp :
      ((fun x : ℕ × ℕ ↦ x.1 ^ x.2) ∘ fun p ↦ (p, n.factorization p)) =
        fun p ↦ p ^ n.factorization p := rfl
  rw [hcomp]
  have hperm : (n.primeFactors.sort (· ≤ ·)).Perm n.primeFactors.toList :=
    Finset.sort_perm_toList _ _
  have hprod_perm :
      ((n.primeFactors.sort (· ≤ ·)).map fun p ↦ p ^ n.factorization p).Perm
        (n.primeFactors.toList.map fun p ↦ p ^ n.factorization p) :=
    hperm.map _
  rw [hprod_perm.prod_eq, Finset.prod_map_toList]
  simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn

/-- **Fundamental Theorem of Arithmetic** (canonical strictly increasing prime-power form): every
integer `n > 1` admits a unique list `[(p₁, α₁), ..., (pₖ, αₖ)]` with `p₁ < ... < pₖ` prime,
`1 ≤ αᵢ`, and `n = ∏ pᵢ ^ αᵢ`. -/
theorem fundamentalTheoremOfArithmetic {n : ℕ} (hn : 1 < n) :
    ∃! l : List (ℕ × ℕ), IsPrimePowerList l ∧ evalPrimePowerList l = n := by
  refine ⟨primePowerFactorList n,
    ⟨isPrimePowerList_primePowerFactorList n, evalPrimePowerList_primePowerFactorList (by omega)⟩,
    ?_⟩
  rintro l ⟨hl, heval⟩
  have hfst : l.map Prod.fst = n.primeFactors.sort (· ≤ ·) := by
    refine eq_of_pairwise_lt_of_iff hl.2 (pairwise_lt_sort_finset n.primeFactors) fun q ↦ ?_
    rw [Finset.mem_sort, ← heval, mem_primeFactors_evalPrimePowerList hl]
  have hlen : l.length = (primePowerFactorList n).length := by
    rw [primePowerFactorList_def, List.length_map, ← hfst, List.length_map]
  refine List.ext_getElem hlen fun i hi1 hi2 ↦ ?_
  have hp_eq : l[i].1 = (primePowerFactorList n)[i].1 := by
    have hget := congrArg (fun xs : List ℕ ↦ xs[i]?) hfst
    have hi_map : i < (l.map Prod.fst).length := by simp [hi1]
    have hi_sort : i < (n.primeFactors.sort (· ≤ ·)).length := by rw [← hfst]; exact hi_map
    rw [List.getElem?_eq_getElem hi_map, List.getElem?_eq_getElem hi_sort, Option.some.injEq,
      List.getElem_map] at hget
    simpa [primePowerFactorList_def] using hget
  have hα_eq : l[i].2 = (primePowerFactorList n)[i].2 := by
    have hmem1 : l[i] ∈ l := List.getElem_mem hi1
    have hf1 : (evalPrimePowerList l).factorization l[i].1 = l[i].2 :=
      factorization_evalPrimePowerList_mem hl hmem1
    rw [heval] at hf1
    have hmem2 : (primePowerFactorList n)[i] ∈ primePowerFactorList n := List.getElem_mem hi2
    have hf2 : (evalPrimePowerList (primePowerFactorList n)).factorization
        (primePowerFactorList n)[i].1 = (primePowerFactorList n)[i].2 :=
      factorization_evalPrimePowerList_mem (isPrimePowerList_primePowerFactorList n) hmem2
    rw [evalPrimePowerList_primePowerFactorList (by omega)] at hf2
    rw [← hf1, ← hf2, hp_eq]
  exact Prod.ext hp_eq hα_eq

/-! ### 2. Sieve of Eratosthenes Algorithm -/

/-- Recursive step of the Sieve of Eratosthenes on `(checked, unmarked)`:
if `unmarked` is empty, return `checked.reverse`; otherwise inspect the least unmarked entry
`p :: rest`. If `N < p^2`, halt and return `checked.reverse ++ (p :: rest)`; otherwise record `p`
and eliminate all multiples of `p` strictly above `p` from `rest`. -/
def eratosthenesStep (N : ℕ) : List ℕ → List ℕ → List ℕ
  | checked, [] => checked.reverse
  | checked, p :: rest =>
    if N < p ^ 2 then checked.reverse ++ (p :: rest)
    else eratosthenesStep N (p :: checked) (rest.filter fun m ↦ ¬ p ∣ m)
termination_by _ unmarked => unmarked.length
decreasing_by
  simp only [List.length_unattach, List.length_cons]
  exact Nat.lt_succ_of_le ((List.length_filter_le _ _).trans_eq List.length_attach)

private lemma eratosthenesStep_nil (N : ℕ) (checked : List ℕ) :
    eratosthenesStep N checked [] = checked.reverse :=
  eratosthenesStep.eq_1 N checked

private lemma eratosthenesStep_cons (N : ℕ) (checked : List ℕ) (p : ℕ) (rest : List ℕ) :
    eratosthenesStep N checked (p :: rest) =
      if N < p ^ 2 then checked.reverse ++ (p :: rest)
      else eratosthenesStep N (p :: checked) (rest.filter fun m ↦ ¬ p ∣ m) :=
  eratosthenesStep.eq_2 N checked p rest

/-- The Sieve of Eratosthenes starting from `[2, ..., N]` (`List.range' 2 (N - 1)`), producing all
primes at most `N` in increasing order. -/
def eratosthenesSieve (N : ℕ) : List ℕ :=
  eratosthenesStep N [] (List.range' 2 (N - 1))

/-- Unfolding lemma for `eratosthenesSieve`. -/
lemma eratosthenesSieve_def (N : ℕ) :
    eratosthenesSieve N = eratosthenesStep N [] (List.range' 2 (N - 1)) :=
  rfl

private lemma mem_eratosthenesStep_iff (N : ℕ) :
    ∀ (unmarked checked : List ℕ),
      (∀ p ∈ checked, p.Prime ∧ p ≤ N) →
      unmarked.Pairwise (· < ·) →
      (∀ m, m ∈ unmarked ↔ 2 ≤ m ∧ m ≤ N ∧ m ∉ checked ∧ ∀ p ∈ checked, ¬ p ∣ m) →
      (∀ q : ℕ, q.Prime → q ≤ N → (∀ m ∈ unmarked, q < m) → q ∈ checked) →
      ∀ n : ℕ, n ∈ eratosthenesStep N checked unmarked ↔ n.Prime ∧ n ≤ N
  | [], checked, hc, _, _, hcov, n => by
    rw [eratosthenesStep_nil, List.mem_reverse]
    exact ⟨fun hn ↦ hc n hn, fun ⟨hn, hnN⟩ ↦ hcov n hn hnN fun m hm ↦ by simp at hm⟩
  | p :: rest, checked, hc, hpw, hmem, hcov, n => by
    have hp_spec := (hmem p).mp (by simp)
    have hp_lt_rest : ∀ m ∈ rest, p < m := (List.pairwise_cons.mp hpw).1
    have hp_prime : p.Prime := by
      by_contra hnp
      have hp1 : p ≠ 1 := by omega
      let q := p.minFac
      have hq_prime : q.Prime := Nat.minFac_prime hp1
      have hqdvd : q ∣ p := Nat.minFac_dvd p
      have hqle : q ≤ p := Nat.minFac_le (by omega)
      have hqlt : q < p := lt_of_le_of_ne hqle (fun heq ↦ hnp (heq ▸ hq_prime))
      have hqnot : q ∉ checked := fun hqc ↦ hp_spec.2.2.2 q hqc hqdvd
      have hqndvd : ∀ c ∈ checked, ¬ c ∣ q := fun c hcc hcq ↦ hp_spec.2.2.2 c hcc (hcq.trans hqdvd)
      have hq_in : q ∈ p :: rest :=
        (hmem q).mpr ⟨hq_prime.two_le, hqle.trans hp_spec.2.1, hqnot, hqndvd⟩
      rcases List.mem_cons.mp hq_in with hqp | hqrest
      · exact hqlt.ne hqp
      · exact absurd (hp_lt_rest q hqrest) (not_lt_of_gt hqlt)
    rw [eratosthenesStep_cons]
    split_ifs with hstop
    · rw [List.mem_append, List.mem_reverse]
      constructor
      · rintro (hnc | hn_rest)
        · exact hc n hnc
        · have hn_spec := (hmem n).mp hn_rest
          refine ⟨?_, hn_spec.2.1⟩
          by_contra hnp
          have hn1 : n ≠ 1 := by omega
          let q := n.minFac
          have hq_prime : q.Prime := Nat.minFac_prime hn1
          have hqdvd : q ∣ n := Nat.minFac_dvd n
          have hqsq : q ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
          have hqlt_p : q < p := by
            by_contra hge
            have hle : p ≤ q := not_lt.mp hge
            have hsq : p ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hle 2
            omega
          have hq_lt_all : ∀ m ∈ p :: rest, q < m := by
            intro m hm
            rcases List.mem_cons.mp hm with rfl | hm_rest
            · exact hqlt_p
            · exact hqlt_p.trans (hp_lt_rest m hm_rest)
          have hq_le_N : q ≤ N := (Nat.minFac_le (by omega)).trans hn_spec.2.1
          exact hn_spec.2.2.2 q (hcov q hq_prime hq_le_N hq_lt_all) hqdvd
      · rintro ⟨hn, hnN⟩
        by_cases hnc : n ∈ checked
        · exact Or.inl hnc
        · refine Or.inr ((hmem n).mpr ⟨hn.two_le, hnN, hnc, fun c hcc hcd ↦ ?_⟩)
          have hc_prime := (hc c hcc).1
          rcases hn.eq_one_or_self_of_dvd c hcd with hc1 | rfl
          · exact hc_prime.ne_one hc1
          · exact hnc hcc
    · refine mem_eratosthenesStep_iff N (rest.filter fun m ↦ ¬ p ∣ m) (p :: checked) ?_ ?_ ?_ ?_ n
      · intro c hc'
        rcases List.mem_cons.mp hc' with rfl | hc'
        · exact ⟨hp_prime, hp_spec.2.1⟩
        · exact hc c hc'
      · exact (List.pairwise_cons.mp hpw).2.filter _
      · intro m
        rw [List.mem_filter, decide_eq_true_eq, List.mem_cons, not_or]
        constructor
        · rintro ⟨hm_rest, hm_ndvd⟩
          have hm_spec := (hmem m).mp (List.mem_cons_of_mem p hm_rest)
          have hpm : m ≠ p := (hp_lt_rest m hm_rest).ne'
          exact ⟨hm_spec.1, hm_spec.2.1, ⟨hpm, hm_spec.2.2.1⟩, fun c hcc ↦ by
            rcases List.mem_cons.mp hcc with rfl | hcc
            · exact hm_ndvd
            · exact hm_spec.2.2.2 c hcc⟩
        · rintro ⟨hm2, hmN, ⟨hmp, hmnc⟩, hndvd⟩
          have hm_in : m ∈ p :: rest :=
            (hmem m).mpr ⟨hm2, hmN, hmnc, fun c hcc ↦ hndvd c (List.mem_cons_of_mem p hcc)⟩
          rcases List.mem_cons.mp hm_in with rfl | hm_rest
          · exact absurd rfl hmp
          · exact ⟨hm_rest, hndvd p (List.mem_cons_self)⟩
      · intro q hq_prime hqN hq_lt_all
        rw [List.mem_cons]
        rcases lt_trichotomy q p with hqp | rfl | hpq
        · refine Or.inr (hcov q hq_prime hqN fun m hm ↦ ?_)
          rcases List.mem_cons.mp hm with rfl | hm_rest
          · exact hqp
          · exact hqp.trans (hp_lt_rest m hm_rest)
        · exact Or.inl rfl
        · by_cases hqc : q ∈ checked
          · exact Or.inr hqc
          · have hndvd : ∀ c ∈ checked, ¬ c ∣ q := by
              intro c hcc hcd
              rcases hq_prime.eq_one_or_self_of_dvd c hcd with hc1 | rfl
              · exact (hc c hcc).1.ne_one hc1
              · exact hqc hcc
            have hq_in : q ∈ p :: rest := (hmem q).mpr ⟨hq_prime.two_le, hqN, hqc, hndvd⟩
            have hq_rest : q ∈ rest := (List.mem_cons.mp hq_in).resolve_left hpq.ne'
            have hpndvd : ¬ p ∣ q := fun hpd ↦ by
              rcases hq_prime.eq_one_or_self_of_dvd p hpd with hp1 | hpq_eq
              · exact hp_prime.ne_one hp1
              · exact hpq.ne hpq_eq
            have hq_filt : q ∈ rest.filter fun m ↦ ¬ p ∣ m :=
              List.mem_filter.mpr ⟨hq_rest, decide_eq_true hpndvd⟩
            exact absurd (hq_lt_all q hq_filt) (lt_irrefl q)
termination_by unmarked _ _ _ _ _ => unmarked.length
decreasing_by
  simp only [List.length_cons]
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private lemma mem_range'_two_iff {N m : ℕ} :
    m ∈ List.range' 2 (N - 1) ↔ 2 ≤ m ∧ m ≤ N := by
  rw [List.mem_range']
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · intro ⟨h2, hN⟩
    exact ⟨m - 2, by omega, by omega⟩

/-- Correctness of `eratosthenesSieve N`: an integer `n` appears in the output list if and only if
`n` is prime and `n ≤ N`. -/
theorem mem_eratosthenesSieve_iff {N n : ℕ} :
    n ∈ eratosthenesSieve N ↔ n.Prime ∧ n ≤ N := by
  rw [eratosthenesSieve_def]
  refine mem_eratosthenesStep_iff N (List.range' 2 (N - 1)) [] ?_ ?_ ?_ ?_ n
  · simp
  · exact List.pairwise_lt_range' _ Nat.zero_lt_one
  · intro m
    exact ⟨fun hm ↦ by
        rw [mem_range'_two_iff] at hm
        exact ⟨hm.1, hm.2, by simp, by simp⟩,
      fun h ↦ mem_range'_two_iff.mpr ⟨h.1, h.2.1⟩⟩
  · intro q hq_prime hqN hq_lt
    exfalso
    have hq_mem : q ∈ List.range' 2 (N - 1) := mem_range'_two_iff.mpr ⟨hq_prime.two_le, hqN⟩
    exact (lt_irrefl q) (hq_lt q hq_mem)

/-- Converting `eratosthenesSieve N` to a `Finset ℕ` produces `Nat.primesLE N`. -/
theorem toFinset_eratosthenesSieve_eq_primesLE (N : ℕ) :
    (eratosthenesSieve N).toFinset = Nat.primesLE N := by
  ext n
  rw [List.mem_toFinset, mem_eratosthenesSieve_iff, Nat.mem_primesLE]
  exact and_comm

/-! ### 3. Rosser–Schoenfeld Prime-Counting Bounds and Prime-Interval Lemma -/

private lemma div_log_le_div_log_of_three_le {a x : ℝ} (ha : 3 ≤ a) (hax : a ≤ x) :
    a / Real.log a ≤ x / Real.log x := by
  have ha_pos : 0 < a := by linarith
  have hx_pos : 0 < x := by linarith
  have hloga_gt1 : 1 < Real.log a :=
    (Real.lt_log_iff_exp_lt ha_pos).mpr (by linarith [Real.exp_one_lt_d9])
  have hlogx_pos : 0 < Real.log x :=
    lt_trans zero_lt_one (hloga_gt1.trans_le (Real.log_le_log ha_pos hax))
  rw [div_le_div_iff₀ (by linarith) hlogx_pos]
  have hsub := Real.log_le_sub_one_of_pos (div_pos hx_pos ha_pos)
  rw [Real.log_div hx_pos.ne' ha_pos.ne'] at hsub
  have hmul := mul_le_mul_of_nonneg_left hsub ha_pos.le
  rw [show a * (x / a - 1) = x - a by field_simp [ha_pos.ne']] at hmul
  nlinarith

private lemma div_log_lt_primeCounting_block {N a b π : ℕ}
    (ha3 : 3 ≤ a) (haN : a ≤ N) (hNb : N ≤ b) (hpi : a.primeCounting = π)
    (hlog : (b : ℝ) / (π : ℝ) < Real.log (b : ℝ)) (hπpos : 0 < π) :
    (N : ℝ) / Real.log (N : ℝ) < (N.primeCounting : ℝ) := by
  have haR3 : (3 : ℝ) ≤ a := by exact_mod_cast ha3
  have hNbR : (N : ℝ) ≤ b := by exact_mod_cast hNb
  have haNR : (a : ℝ) ≤ N := by exact_mod_cast haN
  have hmon : (N : ℝ) / Real.log (N : ℝ) ≤ (b : ℝ) / Real.log (b : ℝ) :=
    div_log_le_div_log_of_three_le (haR3.trans haNR) hNbR
  have hb_gt1 : (1 : ℝ) < b := by
    have : 3 ≤ b := ha3.trans (haN.trans hNb)
    exact_mod_cast (by omega : 1 < b)
  have hlog_pos : 0 < Real.log (b : ℝ) := Real.log_pos hb_gt1
  have hπR : (0 : ℝ) < π := by exact_mod_cast hπpos
  have hlt_b : (b : ℝ) / Real.log (b : ℝ) < (π : ℝ) := by
    rw [div_lt_iff₀ hlog_pos]
    rw [div_lt_iff₀ hπR] at hlog
    linarith
  have hpi_le : (π : ℝ) ≤ N.primeCounting := by
    rw [← hpi]
    exact_mod_cast Nat.monotone_primeCounting haN
  exact hmon.trans_lt (hlt_b.trans_le hpi_le)

/-- Strict Rosser–Schoenfeld prime-counting lower bound: `N / log N < π(N)` for all `17 ≤ N`. -/
theorem div_log_lt_primeCounting {N : ℕ} (hN : 17 ≤ N) :
    (N : ℝ) / Real.log (N : ℝ) < (N.primeCounting : ℝ) := by
  by_cases h59 : 59 ≤ N
  · have hbound := Nat.div_log_mul_le_primeCounting h59
    have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
    have hdiv_pos : 0 < (N : ℝ) / Real.log (N : ℝ) := div_pos (by linarith) hlog_pos
    have hfac_gt : 1 < 1 + 1 / (2 * Real.log (N : ℝ)) :=
      lt_add_of_pos_right 1 (div_pos one_pos (by linarith))
    calc (N : ℝ) / Real.log (N : ℝ)
        < (N : ℝ) / Real.log (N : ℝ) * (1 + 1 / (2 * Real.log (N : ℝ))) :=
          lt_mul_of_one_lt_right hdiv_pos hfac_gt
      _ ≤ (N.primeCounting : ℝ) := hbound
  · have h2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have h3 : (1.0986122885 : ℝ) < Real.log 3 := Real.log_three_gt_d9
    have h5 : (1.6094379123 : ℝ) < Real.log 5 := Real.log_five_gt_d9
    by_cases h18 : N ≤ 18
    · refine div_log_lt_primeCounting_block (by omega) (a := 17) (b := 18) (π := 7)
        hN h18 (by decide) ?_ (by omega)
      have hlog16 : 4 * Real.log 2 ≤ Real.log 18 := by
        have hle := Real.log_le_log (by norm_num) (by norm_num : (2 : ℝ) ^ 4 ≤ 18)
        rwa [Real.log_pow, Nat.cast_ofNat] at hle
      norm_num; linarith
    by_cases h22 : N ≤ 22
    · refine div_log_lt_primeCounting_block (by omega) (a := 19) (b := 22) (π := 8)
        (by omega) h22 (by decide) ?_ (by omega)
      have hlog20 : 2 * Real.log 2 + Real.log 5 ≤ Real.log 22 := by
        have hle := Real.log_le_log (by norm_num) (by norm_num : (2 : ℝ) ^ 2 * 5 ≤ 22)
        rwa [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Nat.cast_ofNat] at hle
      norm_num; linarith
    by_cases h28 : N ≤ 28
    · refine div_log_lt_primeCounting_block (by omega) (a := 23) (b := 28) (π := 9)
        (by omega) h28 (by decide) ?_ (by omega)
      have hlog27 : 3 * Real.log 3 ≤ Real.log 28 := by
        have hle := Real.log_le_log (by norm_num) (by norm_num : (3 : ℝ) ^ 3 ≤ 28)
        rwa [Real.log_pow, Nat.cast_ofNat] at hle
      norm_num; linarith
    by_cases h30 : N ≤ 30
    · refine div_log_lt_primeCounting_block (by omega) (a := 29) (b := 30) (π := 10)
        (by omega) h30 (by decide) ?_ (by omega)
      have hlog30 : Real.log 2 + Real.log 3 + Real.log 5 = Real.log 30 := by
        rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
          Real.log_mul (by norm_num) (by norm_num)]
      norm_num; linarith
    by_cases h36 : N ≤ 36
    · refine div_log_lt_primeCounting_block (by omega) (a := 31) (b := 36) (π := 11)
        (by omega) h36 (by decide) ?_ (by omega)
      have hlog36 : 2 * Real.log 2 + 2 * Real.log 3 = Real.log 36 := by
        rw [show (36 : ℝ) = 2 ^ 2 * 3 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
          Real.log_pow, Real.log_pow, Nat.cast_ofNat]
      norm_num; linarith
    by_cases h40 : N ≤ 40
    · refine div_log_lt_primeCounting_block (by omega) (a := 37) (b := 40) (π := 12)
        (by omega) h40 (by decide) ?_ (by omega)
      have hlog40 : 3 * Real.log 2 + Real.log 5 = Real.log 40 := by
        rw [show (40 : ℝ) = 2 ^ 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
          Real.log_pow, Nat.cast_ofNat]
      norm_num; linarith
    by_cases h42 : N ≤ 42
    · refine div_log_lt_primeCounting_block (by omega) (a := 41) (b := 42) (π := 13)
        (by omega) h42 (by decide) ?_ (by omega)
      have hlog40 : 3 * Real.log 2 + Real.log 5 ≤ Real.log 42 := by
        have hle := Real.log_le_log (by norm_num) (by norm_num : (2 : ℝ) ^ 3 * 5 ≤ 42)
        rwa [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Nat.cast_ofNat] at hle
      norm_num; linarith
    by_cases h46 : N ≤ 46
    · refine div_log_lt_primeCounting_block (by omega) (a := 43) (b := 46) (π := 14)
        (by omega) h46 (by decide) ?_ (by omega)
      have hlog45 : 2 * Real.log 3 + Real.log 5 ≤ Real.log 46 := by
        have hle := Real.log_le_log (by norm_num) (by norm_num : (3 : ℝ) ^ 2 * 5 ≤ 46)
        rwa [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Nat.cast_ofNat] at hle
      norm_num; linarith
    by_cases h52 : N ≤ 52
    · refine div_log_lt_primeCounting_block (by omega) (a := 47) (b := 52) (π := 15)
        (by omega) h52 (by decide) ?_ (by omega)
      have hlog48 : 4 * Real.log 2 + Real.log 3 ≤ Real.log 52 := by
        have hle := Real.log_le_log (by norm_num) (by norm_num : (2 : ℝ) ^ 4 * 3 ≤ 52)
        rwa [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Nat.cast_ofNat] at hle
      norm_num; linarith
    · refine div_log_lt_primeCounting_block (by omega) (a := 53) (b := 58) (π := 16)
        (by omega) (by omega) (by decide) ?_ (by omega)
      have hlog54 : Real.log 2 + 3 * Real.log 3 ≤ Real.log 58 := by
        have hle := Real.log_le_log (by norm_num) (by norm_num : (2 : ℝ) * 3 ^ 3 ≤ 58)
        rwa [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Nat.cast_ofNat] at hle
      norm_num; linarith

/-- Strict Rosser–Schoenfeld prime-counting upper bound: `π(N) < 1.25506 * N / log N` for all
`1 < N` (strictness follows from irrationality of `log N` for integer `N ≥ 2`). -/
theorem primeCounting_lt_125506_mul_div_log {N : ℕ} (hN : 1 < N) :
    (N.primeCounting : ℝ) < (125506 / 100000 : ℝ) * (N : ℝ) / Real.log (N : ℝ) := by
  have hle := Nat.primeCounting_le_125506_mul_div_log hN
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hpi_pos : 0 < N.primeCounting := by
    have h1 : (2 : ℕ).primeCounting ≤ N.primeCounting := Nat.monotone_primeCounting hN
    have h2 : (2 : ℕ).primeCounting = 1 := by decide
    omega
  have hpi_ne : (N.primeCounting : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpi_pos.ne'
  have hlog_ne : Real.log (N : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hN)).ne'
  set q : ℚ := (125506 / 100000 : ℚ) * (N : ℚ) / (N.primeCounting : ℚ)
  have hlog_rat : (q : ℝ) = Real.log (N : ℝ) := by
    have h1 : (N.primeCounting : ℝ) * Real.log (N : ℝ) = (125506 / 100000 : ℝ) * N :=
      (eq_div_iff hlog_ne).mp heq
    have h2 : Real.log (N : ℝ) = (125506 / 100000 : ℝ) * N / N.primeCounting :=
      (eq_div_iff hpi_ne).mpr (by linarith)
    simp only [q, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
    exact h2.symm
  have hirr : Irrational (Real.log (N : ℝ)) :=
    (Real.transcendental_rat_log_natCast hN).irrational
  exact hirr ⟨q, hlog_rat⟩

private noncomputable def primeGapLowerAux (x : ℝ) : ℝ :=
  (x / 2) / Real.log (x / 2) - (125506 / 100000 : ℝ) * (x / 3) / Real.log (x / 3)

private lemma strictMonoOn_primeGapLowerAux :
    StrictMonoOn primeGapLowerAux (Set.Ici (24 : ℝ)) := by
  have hcont : ContinuousOn primeGapLowerAux (Set.Ici (24 : ℝ)) := by
    intro x hx
    have hx24 : (24 : ℝ) ≤ x := hx
    have hlog2_ne : Real.log (x / 2) ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hlog3_ne : Real.log (x / 3) ≠ 0 := (Real.log_pos (by linarith)).ne'
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.sub ?_ ?_
    · refine ContinuousAt.div (continuous_id.div_const 2).continuousAt ?_ hlog2_ne
      exact (Real.continuousAt_log (by linarith)).comp (continuous_id.div_const 2).continuousAt
    · refine ContinuousAt.div (continuous_const.mul (continuous_id.div_const 3)).continuousAt ?_
        hlog3_ne
      exact (Real.continuousAt_log (by linarith)).comp (continuous_id.div_const 3).continuousAt
  refine strictMonoOn_of_deriv_pos (convex_Ici (24 : ℝ)) hcont ?_
  intro x hx
  rw [interior_Ici] at hx
  have hx24 : (24 : ℝ) < x := hx
  have hx2_pos : 0 < x / 2 := by linarith
  have hx3_pos : 0 < x / 3 := by linarith
  have hlog2_ne : Real.log (x / 2) ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hlog3_ne : Real.log (x / 3) ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hd_half : HasDerivAt (fun y : ℝ ↦ y / 2) (1 / 2 : ℝ) x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const (1 / 2 : ℝ)
  have hd_third : HasDerivAt (fun y : ℝ ↦ y / 3) (1 / 3 : ℝ) x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const (1 / 3 : ℝ)
  have hd_log2 : HasDerivAt (fun y : ℝ ↦ Real.log (y / 2)) ((1 / 2) / (x / 2)) x :=
    hd_half.log hx2_pos.ne'
  have hd_log3 : HasDerivAt (fun y : ℝ ↦ Real.log (y / 3)) ((1 / 3) / (x / 3)) x :=
    hd_third.log hx3_pos.ne'
  have hd1 := hd_half.div hd_log2 hlog2_ne
  have hd2 := (hd_third.const_mul (125506 / 100000 : ℝ)).div hd_log3 hlog3_ne
  have hd := hd1.sub hd2
  change HasDerivAt primeGapLowerAux _ x at hd
  rw [hd.deriv]
  set u : ℝ := Real.log (x / 3)
  set d : ℝ := Real.log 3 - Real.log 2
  have hu2_eq : Real.log (x / 2) = u + d := by
    have hdiv : x / 2 = (x / 3) * (3 / 2) := by ring
    rw [hdiv, Real.log_mul hx3_pos.ne' (by norm_num),
      Real.log_div (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
  have hu_ge : (2 : ℝ) < u := by
    have hlog8 : (2 : ℝ) < 3 * Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hx8 : (8 : ℝ) < x / 3 := by linarith
    have hmono : Real.log 8 < u := Real.log_lt_log (by norm_num) hx8
    have hpow : Real.log (8 : ℝ) = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow, Nat.cast_ofNat]
    linarith
  have hd_lo : (0.4054 : ℝ) < d := by linarith [Real.log_two_lt_d9, Real.log_three_gt_d9]
  have hd_hi : d < (0.4055 : ℝ) := by linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]
  set t : ℝ := u - 2
  have ht_pos : 0 < t := by linarith
  have hu_eq : u = t + 2 := by simp only [t]; ring
  have hx2_mul : (1 / 2 : ℝ) * Real.log (x / 2) - x / 2 * ((1 / 2) / (x / 2)) =
      (1 / 2 : ℝ) * (u + d - 1) := by
    rw [hu2_eq]
    have : (x / 2) * ((1 / 2) / (x / 2)) = 1 / 2 := by field_simp [hx2_pos.ne']
    linarith
  have hx3_mul : (125506 / 100000 : ℝ) * (1 / 3) * Real.log (x / 3) -
      (125506 / 100000 : ℝ) * (x / 3) * ((1 / 3) / (x / 3)) =
      (125506 / 100000 : ℝ) / 3 * (u - 1) := by
    have : (x / 3) * ((1 / 3) / (x / 3)) = 1 / 3 := by field_simp [hx3_pos.ne']
    calc (125506 / 100000 : ℝ) * (1 / 3) * u -
          (125506 / 100000 : ℝ) * (x / 3) * ((1 / 3) / (x / 3))
        = (125506 / 100000 : ℝ) * (1 / 3) * u -
            (125506 / 100000 : ℝ) * ((x / 3) * ((1 / 3) / (x / 3))) := by ring
      _ = (125506 / 100000 : ℝ) / 3 * (u - 1) := by rw [this]; ring
  have hderiv_rw :
      ((1 / 2 * Real.log (x / 2) - x / 2 * ((1 / 2) / (x / 2))) / Real.log (x / 2) ^ 2 -
        (125506 / 100000 * (1 / 3) * Real.log (x / 3) -
          125506 / 100000 * (x / 3) * ((1 / 3) / (x / 3))) / Real.log (x / 3) ^ 2) =
      (3 * (u + d - 1) * u ^ 2 - 2 * (125506 / 100000 : ℝ) * (u - 1) * (u + d) ^ 2) /
        (6 * u ^ 2 * (u + d) ^ 2) := by
    rw [hx2_mul, hx3_mul, hu2_eq, show Real.log (x / 3) = u from rfl]
    have hu_ne : u ≠ 0 := by linarith
    have hud_ne : u + d ≠ 0 := by linarith
    field_simp [hu_ne, hud_ne]
    ring
  rw [hderiv_rw]
  refine div_pos ?_ (by positivity)
  have hpoly :
      3 * (u + d - 1) * u ^ 2 - 2 * (125506 / 100000 : ℝ) * (u - 1) * (u + d) ^ 2 =
        (3 - 2 * (125506 / 100000)) * t ^ 3 +
        ((15 - 10 * (125506 / 100000)) + (3 - 4 * (125506 / 100000)) * d) * t ^ 2 +
        (24 + 12 * d - 2 * (125506 / 100000) * ((d + 2) ^ 2 + 2 * d + 4)) * t +
        (12 * d + 12 - 2 * (125506 / 100000) * (d + 2) ^ 2) := by
    rw [hu_eq]
    ring
  rw [hpoly]
  have hc3 : 0 < (3 - 2 * (125506 / 100000) : ℝ) * t ^ 3 := by positivity
  have hc2 : 0 ≤ ((15 - 10 * (125506 / 100000)) + (3 - 4 * (125506 / 100000)) * d) * t ^ 2 := by
    have hcoeff : (0 : ℝ) ≤ (15 - 10 * (125506 / 100000)) + (3 - 4 * (125506 / 100000)) * d := by
      nlinarith
    exact mul_nonneg hcoeff (sq_nonneg t)
  have hc1 : 0 ≤ (24 + 12 * d - 2 * (125506 / 100000) * ((d + 2) ^ 2 + 2 * d + 4)) * t := by
    have hd_sq : d ^ 2 < 0.4055 ^ 2 := by nlinarith
    have hcoeff :
        (0 : ℝ) ≤ 24 + 12 * d - 2 * (125506 / 100000) * ((d + 2) ^ 2 + 2 * d + 4) := by
      nlinarith
    exact mul_nonneg hcoeff ht_pos.le
  have hc0 : 0 < 12 * d + 12 - 2 * (125506 / 100000) * (d + 2) ^ 2 := by
    have hd_sq : d ^ 2 < 0.4055 ^ 2 := by nlinarith
    nlinarith
  linarith

private lemma one_lt_primeGapLowerAux_120 : 1 < primeGapLowerAux 120 := by
  rw [primeGapLowerAux]
  have h60 : Real.log (120 / 2 : ℝ) = 2 * Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (120 / 2 : ℝ) = 2 ^ 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Nat.cast_ofNat]
  have h40 : Real.log (120 / 3 : ℝ) = 3 * Real.log 2 + Real.log 5 := by
    rw [show (120 / 3 : ℝ) = 2 ^ 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Nat.cast_ofNat]
  have h60_pos : 0 < Real.log (120 / 2 : ℝ) := Real.log_pos (by norm_num)
  have h40_pos : 0 < Real.log (120 / 3 : ℝ) := Real.log_pos (by norm_num)
  have h60_ub : Real.log (120 / 2 : ℝ) < 4.094345 := by
    linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]
  have h40_lb : 3.688879 < Real.log (120 / 3 : ℝ) := by
    linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
  have h1 : (60 : ℝ) / 4.094345 < (120 / 2 : ℝ) / Real.log (120 / 2 : ℝ) := by
    rw [div_lt_div_iff₀ (by norm_num) h60_pos]
    nlinarith
  have h2 : (125506 / 100000 : ℝ) * (120 / 3) / Real.log (120 / 3 : ℝ) <
      (125506 / 100000 : ℝ) * 40 / 3.688879 := by
    rw [div_lt_div_iff₀ h40_pos (by norm_num)]
    nlinarith
  linarith [show (1 : ℝ) < 60 / 4.094345 - (125506 / 100000 : ℝ) * 40 / 3.688879 by norm_num]

private lemma floor_natCast_div_natCast (N d : ℕ) (hd : 0 < d) :
    Nat.floor ((N : ℝ) / (d : ℝ)) = N / d := by
  rw [Nat.floor_eq_iff (by positivity)]
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [le_div_iff₀ hdR, div_lt_iff₀ hdR]
  have hmul : (N / d) * d ≤ N := Nat.div_mul_le_self N d
  have hlt : N < (N / d + 1) * d := by
    have := Nat.lt_mul_div_succ N hd
    linarith [mul_comm d (N / d + 1)]
  exact ⟨by exact_mod_cast hmul, by exact_mod_cast hlt⟩

private lemma primeCounting_div_three_lt_div_two_of_ge_120 {N : ℕ} (hN : 120 ≤ N) :
    (N / 3).primeCounting < (N / 2).primeCounting := by
  have hNR2 : (59 : ℝ) ≤ (N : ℝ) / 2 := by
    have : (120 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hNR3 : (1 : ℝ) < (N : ℝ) / 3 := by
    have : (120 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hlo := Nat.div_log_mul_le_primeCounting_floor hNR2
  have hhi := Nat.primeCounting_floor_le_125506_mul_div_log hNR3
  have hf2 : Nat.floor ((N : ℝ) / 2) = N / 2 := by
    simpa [Nat.cast_ofNat] using floor_natCast_div_natCast N 2 (by decide)
  have hf3 : Nat.floor ((N : ℝ) / 3) = N / 3 := by
    simpa [Nat.cast_ofNat] using floor_natCast_div_natCast N 3 (by decide)
  rw [hf2] at hlo
  rw [hf3] at hhi
  have hlog2_pos : 0 < Real.log ((N : ℝ) / 2) := Real.log_pos (by linarith)
  have hdiv2_pos : 0 < ((N : ℝ) / 2) / Real.log ((N : ℝ) / 2) := by positivity
  have hfac : 1 ≤ 1 + 1 / (2 * Real.log ((N : ℝ) / 2)) :=
    le_add_of_nonneg_right (div_nonneg zero_le_one (by linarith))
  have hlo' : ((N : ℝ) / 2) / Real.log ((N : ℝ) / 2) ≤ ((N / 2).primeCounting : ℝ) :=
    (le_mul_of_one_le_right hdiv2_pos.le hfac).trans hlo
  have hmono := strictMonoOn_primeGapLowerAux.monotoneOn (by norm_num : (120 : ℝ) ∈ Set.Ici 24)
    (by change (24 : ℝ) ≤ (N : ℝ); exact_mod_cast (by omega : 24 ≤ N)) (by exact_mod_cast hN)
  have hgap : (1 : ℝ) < primeGapLowerAux (N : ℝ) := one_lt_primeGapLowerAux_120.trans_le hmono
  have hdiff : (1 : ℝ) < ((N / 2).primeCounting : ℝ) - ((N / 3).primeCounting : ℝ) := by
    rw [primeGapLowerAux] at hgap
    linarith
  have hltR : ((N / 3).primeCounting : ℝ) < ((N / 2).primeCounting : ℝ) := by linarith
  exact_mod_cast hltR

private lemma exists_prime_in_interval_of_witness {N p : ℕ} (hp : p.Prime)
    (hlo : 2 * p ≤ N) (hhi : N < 3 * p) :
    ∃ q : ℕ, q.Prime ∧ (N : ℝ) / 3 < (q : ℝ) ∧ (q : ℝ) ≤ (N : ℝ) / 2 := by
  refine ⟨p, hp, ?_, ?_⟩
  · have : (N : ℝ) < 3 * (p : ℝ) := by exact_mod_cast hhi
    linarith
  · have : 2 * (p : ℝ) ≤ (N : ℝ) := by exact_mod_cast hlo
    linarith

/-- **Prime-in-interval lemma**: for every `N ≥ 4` with `N ≠ 9` and `N ≠ 21`, there exists at
least one prime number `p` in the half-open interval `(N / 3, N / 2]`. -/
theorem exists_prime_in_interval {N : ℕ} (hN4 : 4 ≤ N) (hN9 : N ≠ 9) (hN21 : N ≠ 21) :
    ∃ p : ℕ, p.Prime ∧ (N : ℝ) / 3 < (p : ℝ) ∧ (p : ℝ) ≤ (N : ℝ) / 2 := by
  by_cases h120 : 120 ≤ N
  · have hlt : (N / 3).primeCounting < (N / 2).primeCounting :=
      primeCounting_div_three_lt_div_two_of_ge_120 h120
    have hsub : Nat.primesLE (N / 3) ⊆ Nat.primesLE (N / 2) := Nat.primesLE_mono (by omega)
    have hssub : Nat.primesLE (N / 3) ⊂ Nat.primesLE (N / 2) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ?_⟩
      have hc := congrArg Finset.card heq
      rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at hc
      omega
    obtain ⟨p, hp2, hp3⟩ := Finset.exists_of_ssubset hssub
    rw [Nat.mem_primesLE] at hp2 hp3
    have hgt3 : N / 3 < p := by
      by_contra hle
      exact hp3 ⟨not_lt.mp hle, hp2.2⟩
    refine ⟨p, hp2.2, ?_, ?_⟩
    · have hltN : N < 3 * p := by omega
      have : (N : ℝ) < 3 * (p : ℝ) := by exact_mod_cast hltN
      linarith
    · have hleN : 2 * p ≤ N := by omega
      have : 2 * (p : ℝ) ≤ (N : ℝ) := by exact_mod_cast hleN
      linarith
  · have hNlt : N < 120 := not_le.mp h120
    by_cases h5 : N ≤ 5
    · exact exists_prime_in_interval_of_witness (p := 2) Nat.prime_two (by omega) (by omega)
    by_cases h8 : N ≤ 8
    · exact exists_prime_in_interval_of_witness (p := 3) Nat.prime_three (by omega) (by omega)
    by_cases h14 : N ≤ 14
    · exact exists_prime_in_interval_of_witness (p := 5) (by decide) (by omega) (by omega)
    by_cases h20 : N ≤ 20
    · exact exists_prime_in_interval_of_witness (p := 7) (by decide) (by omega) (by omega)
    by_cases h32 : N ≤ 32
    · exact exists_prime_in_interval_of_witness (p := 11) (by decide) (by omega) (by omega)
    by_cases h38 : N ≤ 38
    · exact exists_prime_in_interval_of_witness (p := 13) (by decide) (by omega) (by omega)
    by_cases h56 : N ≤ 56
    · exact exists_prime_in_interval_of_witness (p := 19) (by decide) (by omega) (by omega)
    by_cases h68 : N ≤ 68
    · exact exists_prime_in_interval_of_witness (p := 23) (by decide) (by omega) (by omega)
    by_cases h92 : N ≤ 92
    · exact exists_prime_in_interval_of_witness (p := 31) (by decide) (by omega) (by omega)
    · exact exists_prime_in_interval_of_witness (p := 43) (by decide) (by omega) (by omega)

/-- Prime-counting formulation of `exists_prime_in_interval`: `π(⌊N / 3⌋) < π(⌊N / 2⌋)` for every
`N ≥ 4` with `N ≠ 9` and `N ≠ 21`. -/
theorem primeCounting_div_three_lt_div_two {N : ℕ} (hN4 : 4 ≤ N) (hN9 : N ≠ 9) (hN21 : N ≠ 21) :
    (N / 3).primeCounting < (N / 2).primeCounting := by
  obtain ⟨p, hp, h3, h2⟩ := exists_prime_in_interval hN4 hN9 hN21
  have h3N : N < 3 * p := by
    have : (N : ℝ) < 3 * (p : ℝ) := by linarith
    exact_mod_cast this
  have h2N : 2 * p ≤ N := by
    have : 2 * (p : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast this
  have hsub : Nat.primesLE (N / 3) ⊆ Nat.primesLE (N / 2) := Nat.primesLE_mono (by omega)
  have hmem2 : p ∈ Nat.primesLE (N / 2) := Nat.mem_primesLE.mpr ⟨by omega, hp⟩
  have hnot3 : p ∉ Nat.primesLE (N / 3) := by
    rw [Nat.mem_primesLE]
    rintro ⟨hle, _⟩
    omega
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
  exact Finset.card_lt_card (Finset.ssubset_iff_of_subset hsub |>.mpr ⟨p, hmem2, hnot3⟩)

/-- Sharpness counterexample for `N = 9`: there is no prime in `(9 / 3, 9 / 2] = (3, 4.5]`. -/
theorem not_exists_prime_in_interval_nine :
    ¬ ∃ p : ℕ, p.Prime ∧ (9 : ℝ) / 3 < (p : ℝ) ∧ (p : ℝ) ≤ (9 : ℝ) / 2 := by
  rintro ⟨p, hp, h3, h2⟩
  have hp_lt : 3 < p := by
    have : (3 : ℝ) < (p : ℝ) := by linarith
    exact_mod_cast this
  have hp_le : p ≤ 4 := by
    have : (p : ℝ) ≤ 4.5 := by linarith
    have : (p : ℝ) < 5 := by linarith
    have hp5 : p < 5 := by exact_mod_cast this
    omega
  have : p = 4 := by omega
  subst this
  exact absurd hp (by decide)

/-- Sharpness counterexample for `N = 21`: there is no prime in `(21 / 3, 21 / 2] = (7, 10.5]`. -/
theorem not_exists_prime_in_interval_twenty_one :
    ¬ ∃ p : ℕ, p.Prime ∧ (21 : ℝ) / 3 < (p : ℝ) ∧ (p : ℝ) ≤ (21 : ℝ) / 2 := by
  rintro ⟨p, hp, h3, h2⟩
  have hp_lt : 7 < p := by
    have : (7 : ℝ) < (p : ℝ) := by linarith
    exact_mod_cast this
  have hp_le : p ≤ 10 := by
    have : (p : ℝ) ≤ 10.5 := by linarith
    have : (p : ℝ) < 11 := by linarith
    have hp11 : p < 11 := by exact_mod_cast this
    omega
  have : p = 8 ∨ p = 9 ∨ p = 10 := by omega
  rcases this with rfl | rfl | rfl <;> exact absurd hp (by decide)

end Papers.arxiv_2610_33873
