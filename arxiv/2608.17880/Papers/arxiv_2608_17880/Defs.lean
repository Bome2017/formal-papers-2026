module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahim Mian, Shayaan Siddique, "A
   Kernel-Checked Exclusion Certificate for Erdős Problem 647", arXiv:2608.17880 (v1),
   https://arxiv.org/abs/2608.17880. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import Mathlib.Tactic.NormNum

/-!
# Definitions and Certificate Checker for Erdős Problem 647

Core definitions, equivalent supremum formulations, and the witness-chain certificate checker
for Erdős–Selfridge Problem 647.

## Main declarations

- `IsErdos647Solution`: predicate `∀ m < n, m + σ 0 m ≤ n + 2`.
- `erdos647FinSup`, `erdos647RangeSup`: supremum formulations over `Fin n` and `Finset.range n`.
- `IsKillWitness`: predicate `m < n ∧ n + 3 ≤ m + σ 0 m` certifying that `m` excludes `n`.
- `Witness`: offset-and-factorization record `(offset, factors)` for smooth parts below `1024`.
- `CandidateWitness`, `candidateWitnessValid`: kill-witness record and boolean checker for
  individual modular-sieve candidates.
- `isPrimeBelow1024`: trial-division primality test using the `11` primes up to `31`.
- `smoothProd`, `smoothBound`, `factorsValid`, `certifiedBound`: smooth-part product, divisor
  lower bound, maximality check, and cofactor-doubling bound.
- `chainStep`, `chainOk`: structural recursion verifying gapless interval covering by witnesses.

## Source correspondence

- `main.tex`, Section 1 (`\label{sec:intro}`): Problem 647 predicate,
  small solution `n = 24`, equality solutions `{5, 8, 10, 12, 24}` (OEIS A087280), inequality
  solutions `{2, 3, 4, 5, 6, 8, 10, 12, 24}` on `[2, 24]` (Section 5, lines 327–328), and
  threshold sharpness `max ((n - 1) + σ 0 (n - 1)) ((n - 2) + σ 0 (n - 2)) ≥ n + 2` for
  `n = 5 ∨ 7 ≤ n`.
- `main.tex`, Section 3 (`\label{sec:cert}`) and Section 4
  (`\label{sec:lean}`): kill witnesses, maximal smooth factorizations below `1024`, cofactor
  doubling, and the `chainOk` verifier.
-/

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

namespace Papers.arxiv_2608_17880

public section

/-- Erdős–Selfridge Problem 647 condition at `n`: every `m < n` satisfies
`m + σ 0 m ≤ n + 2`, where `σ 0` is the divisor-count function `τ`. -/
def IsErdos647Solution (n : ℕ) : Prop :=
  ∀ m < n, m + σ 0 m ≤ n + 2

/-- Supremum formulation over `Fin n`: `sup_{m : Fin n} (m + σ 0 m)`, matching the inner
expression of the `formal-conjectures` statement of Erdős Problem 647. -/
def erdos647FinSup (n : ℕ) : ℕ :=
  (Finset.univ : Finset (Fin n)).sup fun m => (m : ℕ) + σ 0 m

/-- Supremum formulation over `Finset.range n`: `sup_{m ∈ range n} (m + σ 0 m)`. -/
def erdos647RangeSup (n : ℕ) : ℕ :=
  (Finset.range n).sup fun m => m + σ 0 m

/-- A witness `m` kills `n` if `m < n` and `n + 3 ≤ m + σ 0 m`. -/
def IsKillWitness (m n : ℕ) : Prop :=
  m < n ∧ n + 3 ≤ m + σ 0 m

/-- Unfolding lemma for `IsErdos647Solution`. -/
lemma isErdos647Solution_def (n : ℕ) :
    IsErdos647Solution n ↔ ∀ m < n, m + σ 0 m ≤ n + 2 :=
  Iff.rfl

/-- Unfolding lemma for `IsKillWitness`. -/
lemma isKillWitness_def (m n : ℕ) :
    IsKillWitness m n ↔ m < n ∧ n + 3 ≤ m + σ 0 m :=
  Iff.rfl

/-- Equivalence between `IsErdos647Solution n` and the `Finset.range n` supremum inequality. -/
@[simp]
theorem isErdos647Solution_iff_rangeSup_le (n : ℕ) :
    IsErdos647Solution n ↔ erdos647RangeSup n ≤ n + 2 := by
  unfold IsErdos647Solution erdos647RangeSup
  rw [Finset.sup_le_iff]
  simp only [Finset.mem_range]

/-- Equality between the `Fin n` supremum and the `Finset.range n` supremum. -/
@[simp]
theorem finSup_eq_rangeSup (n : ℕ) :
    erdos647FinSup n = erdos647RangeSup n := by
  unfold erdos647FinSup erdos647RangeSup
  apply le_antisymm
  · refine Finset.sup_le fun m _ => ?_
    exact Finset.le_sup (f := fun k => k + σ 0 k) (Finset.mem_range.mpr m.isLt)
  · refine Finset.sup_le fun m hm => ?_
    let idx : Fin n := ⟨m, Finset.mem_range.mp hm⟩
    exact Finset.le_sup (f := fun k : Fin n => (k : ℕ) + σ 0 k) (Finset.mem_univ idx)

/-- Equivalence between `IsErdos647Solution n` and the `Fin n` supremum inequality. -/
theorem isErdos647Solution_iff_finSup_le (n : ℕ) :
    IsErdos647Solution n ↔ erdos647FinSup n ≤ n + 2 := by
  rw [finSup_eq_rangeSup, isErdos647Solution_iff_rangeSup_le]

/-- Equivalence between `IsErdos647Solution n` and the divisor-cardinality inequality. -/
theorem isErdos647Solution_iff_divisors_le (n : ℕ) :
    IsErdos647Solution n ↔ ∀ m < n, m + #m.divisors ≤ n + 2 := by
  unfold IsErdos647Solution
  simp only [sigma_zero_apply]

/-- Restricting the quantifier in `IsErdos647Solution n` to positive `m` (`0 < m < n`) yields an
equivalent predicate, since `0 + σ 0 0 = 0 ≤ n + 2`. -/
theorem isErdos647Solution_iff_pos (n : ℕ) :
    IsErdos647Solution n ↔ ∀ m, 0 < m → m < n → m + σ 0 m ≤ n + 2 := by
  unfold IsErdos647Solution
  constructor
  · intro h m _ hm
    exact h m hm
  · intro h m hm
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simp
    · exact h m hpos hm

/-- Negation of `IsErdos647Solution n` is equivalent to the existence of a kill witness `m < n`. -/
theorem not_isErdos647Solution_iff_exists_killWitness (n : ℕ) :
    ¬ IsErdos647Solution n ↔ ∃ m, IsKillWitness m n := by
  unfold IsErdos647Solution IsKillWitness
  push Not
  constructor
  · rintro ⟨m, hm, hgt⟩
    exact ⟨m, hm, by omega⟩
  · rintro ⟨m, hm, hge⟩
    exact ⟨m, hm, by omega⟩

/-- A single kill witness `m` excludes every `n` in `[m + 1, m + σ 0 m - 3]`. -/
theorem isKillWitness_of_mem_Icc {m n : ℕ}
    (hlo : m + 1 ≤ n) (hhi : n ≤ m + σ 0 m - 3) :
    IsKillWitness m n := by
  refine ⟨by omega, ?_⟩
  omega

/-- Any kill witness refutes `IsErdos647Solution n`. -/
theorem not_isErdos647Solution_of_isKillWitness {m n : ℕ} (hw : IsKillWitness m n) :
    ¬ IsErdos647Solution n :=
  (not_isErdos647Solution_iff_exists_killWitness n).mpr ⟨m, hw⟩

end

@[expose] public section

/-- Witness entry in a certificate chain: `offset` is `cover - m` from the current cover
position `cover`, and `factors` lists maximal prime-power pairs `(p, e)` with `p < 1024`
in strictly decreasing order of `p`. -/
@[ext]
structure Witness where
  /-- Offset `cover - m` below the current cover position `cover`. -/
  offset : ℕ
  /-- Maximal prime-power factors `(p, e)` of `m` with `p < 1024`, sorted with `p` strictly
  decreasing and `1 ≤ e`. -/
  factors : List (ℕ × ℕ)
  deriving DecidableEq, Repr

/-- The `11` primes up to `31`, sufficient for trial-division primality testing below
`32 ^ 2 = 1024`. -/
def trialPrimes11 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

/-- Boolean primality check for integers `p < 1024` by trial division against `trialPrimes11`. -/
def isPrimeBelow1024 (p : ℕ) : Bool :=
  decide (2 ≤ p) && decide (p < 1024) &&
    trialPrimes11.all fun q => decide (p == q) || decide (p % q != 0)

/-- Checks that prime-power pairs `(p, e)` have strictly decreasing primes `p` below `1024`
with `isPrimeBelow1024 p = true` and `1 ≤ e`. -/
def primesStrictlyDecreasing : List (ℕ × ℕ) → Bool
  | [] => true
  | (p, e) :: rest =>
    isPrimeBelow1024 p && decide (1 ≤ e) &&
      match rest with
      | [] => true
      | (p', _) :: _ => decide (p' < p) && primesStrictlyDecreasing rest

/-- Product `∏ (p, e) ∈ factors, p ^ e` of the stored prime powers. -/
def smoothProd : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => p ^ e * smoothProd rest

/-- Smooth divisor-count lower bound `∏ (p, e) ∈ factors, (e + 1)`. -/
def smoothBound : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (_, e) :: rest => (e + 1) * smoothBound rest

/-- Checks that every `(p, e)` in `factors` divides `m` and is maximal (`¬ (p ^ (e + 1) ∣ m)`). -/
def powersMaximalIn (m : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (p, e) :: rest =>
    let pe := p ^ e
    decide (m % pe == 0) && decide (m % (pe * p) != 0) && powersMaximalIn m rest

/-- Full validity check on `factors` as maximal `< 1024`-smooth prime-power factors of `m`. -/
def factorsValid (m : ℕ) (factors : List (ℕ × ℕ)) : Bool :=
  primesStrictlyDecreasing factors && powersMaximalIn m factors

/-- Certified divisor-count lower bound for `m` from its maximal `< 1024`-smooth factorization:
doubles `smoothBound factors` whenever a cofactor greater than `1` remains above `smoothProd`. -/
def certifiedBound (m : ℕ) (factors : List (ℕ × ℕ)) : ℕ :=
  let sb := smoothBound factors
  if smoothProd factors < m then 2 * sb else sb

/-- Advances the cover position `cover` across one witness `w` if `w` is admissible, valid,
and strictly advances the cover position. -/
def chainStep (cover : ℕ) (w : Witness) : Option ℕ :=
  if w.offset ≤ cover then
    let m := cover - w.offset
    if 0 < m && factorsValid m w.factors then
      let reach := m + certifiedBound m w.factors - 3
      if cover < reach then some reach else none
    else
      none
  else
    none

/-- Structural recursion verifying that a witness list `ws` advances the cover position from
`cover` to at least `target` without gaps. -/
def chainOk (cover target : ℕ) : List Witness → Bool
  | [] => decide (target ≤ cover)
  | w :: ws =>
    match chainStep cover w with
    | none => false
    | some nextCover => chainOk nextCover target ws

/-- Kill-witness entry `(n, offset, factors)` certifying that `m = n - offset` excludes `n`. -/
@[ext]
structure CandidateWitness where
  /-- Target candidate integer `n`. -/
  n : ℕ
  /-- Offset `n - m` of the kill witness `m < n`. -/
  offset : ℕ
  /-- Maximal `< 1024`-smooth prime-power factorization of `m = n - offset`. -/
  factors : List (ℕ × ℕ)
  deriving DecidableEq, Repr

/-- Boolean validity check that `cw` certifies a genuine kill witness `m = cw.n - cw.offset`
excluding `cw.n`. -/
def candidateWitnessValid (cw : CandidateWitness) : Bool :=
  let m := cw.n - cw.offset
  Nat.blt 0 cw.offset && Nat.blt cw.offset cw.n &&
    factorsValid m cw.factors && Nat.ble (cw.n + 3) (m + certifiedBound m cw.factors)

end

public section

/-- Simplification lemma for `smoothProd` on `[]`. -/
@[simp]
lemma smoothProd_nil : smoothProd [] = 1 :=
  rfl

/-- Simplification lemma for `smoothProd` on `cons`. -/
@[simp]
lemma smoothProd_cons (p e : ℕ) (rest : List (ℕ × ℕ)) :
    smoothProd ((p, e) :: rest) = p ^ e * smoothProd rest :=
  rfl

/-- Simplification lemma for `smoothBound` on `[]`. -/
@[simp]
lemma smoothBound_nil : smoothBound [] = 1 :=
  rfl

/-- Simplification lemma for `smoothBound` on `cons`. -/
@[simp]
lemma smoothBound_cons (p e : ℕ) (rest : List (ℕ × ℕ)) :
    smoothBound ((p, e) :: rest) = (e + 1) * smoothBound rest :=
  rfl

/-- Unfolding lemma for `certifiedBound`. -/
lemma certifiedBound_def (m : ℕ) (factors : List (ℕ × ℕ)) :
    certifiedBound m factors =
      if smoothProd factors < m then 2 * smoothBound factors else smoothBound factors :=
  rfl

/-- Simplification lemma for `chainOk` on `[]`. -/
@[simp]
lemma chainOk_nil (cover target : ℕ) :
    chainOk cover target [] = decide (target ≤ cover) :=
  rfl

/-- Simplification lemma for `chainOk` on `cons`. -/
@[simp]
lemma chainOk_cons (cover target : ℕ) (w : Witness) (ws : List Witness) :
    chainOk cover target (w :: ws) =
      match chainStep cover w with
      | none => false
      | some nextCover => chainOk nextCover target ws :=
  rfl

/-- `n = 24` satisfies the Erdős–Selfridge Problem 647 inequality
(`max_{m < 24} (m + τ(m)) = 26`). -/
theorem isErdos647Solution_24 : IsErdos647Solution 24 := by
  rw [isErdos647Solution_iff_rangeSup_le]
  unfold erdos647RangeSup
  decide

/-- The exact value of `erdos647RangeSup 24` is `26 = 24 + 2`. -/
theorem erdos647RangeSup_24 : erdos647RangeSup 24 = 26 := by
  unfold erdos647RangeSup
  decide

/-- The exact value of `erdos647RangeSup 6` is `7 < 6 + 2`, so `n = 6` satisfies the inequality
`IsErdos647Solution 6` strictly and is not a solution of the equality `erdos647RangeSup n = n + 2`
(OEIS A087280). -/
theorem erdos647RangeSup_6 : erdos647RangeSup 6 = 7 := by
  unfold erdos647RangeSup
  decide

/-- For `n ∈ [2, 24]`, `IsErdos647Solution n` holds if and only if
`n ∈ {2, 3, 4, 5, 6, 8, 10, 12, 24}` (matching Section 5, `main.tex:327-328`). -/
theorem isErdos647Solution_Icc_2_24_iff (n : ℕ) (hlo : 2 ≤ n) (hhi : n ≤ 24) :
    IsErdos647Solution n ↔ n ∈ ({2, 3, 4, 5, 6, 8, 10, 12, 24} : List ℕ) := by
  have hdec : ∀ k ∈ Finset.Icc 2 24,
      ((Finset.range k).sup (fun m => m + σ 0 m) ≤ k + 2 ↔
        k ∈ ({2, 3, 4, 5, 6, 8, 10, 12, 24} : List ℕ)) := by
    decide
  rw [isErdos647Solution_iff_rangeSup_le]
  exact hdec n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)

/-- For `n ∈ [5, 24]`, `IsErdos647Solution n` holds if and only if
`n ∈ {5, 6, 8, 10, 12, 24}`. -/
theorem isErdos647Solution_Icc_5_24_iff (n : ℕ) (hlo : 5 ≤ n) (hhi : n ≤ 24) :
    IsErdos647Solution n ↔ n ∈ ({5, 6, 8, 10, 12, 24} : List ℕ) := by
  have hdec : ∀ k ∈ Finset.Icc 5 24,
      ((Finset.range k).sup (fun m => m + σ 0 m) ≤ k + 2 ↔
        k ∈ ({5, 6, 8, 10, 12, 24} : List ℕ)) := by
    decide
  rw [isErdos647Solution_iff_rangeSup_le]
  exact hdec n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)

/-- Solutions of the associated equality `erdos647RangeSup n = n + 2` for `n ≤ 24` are exactly
`{5, 8, 10, 12, 24}` (OEIS A087280, `main.tex:66-67`). -/
theorem erdos647RangeSup_eq_add_two_le_24_iff (n : ℕ) (hhi : n ≤ 24) :
    erdos647RangeSup n = n + 2 ↔ n ∈ ({5, 8, 10, 12, 24} : List ℕ) := by
  have hdec : ∀ k ∈ Finset.Icc 0 24,
      ((Finset.range k).sup (fun m => m + σ 0 m) = k + 2 ↔
        k ∈ ({5, 8, 10, 12, 24} : List ℕ)) := by
    decide
  exact hdec n (Finset.mem_Icc.mpr ⟨Nat.zero_le n, hhi⟩)

/-- Threshold sharpness (`n + 2` is best possible): for `n = 5` and every `n ≥ 7`, either
`n - 1` or `n - 2` satisfies `m + σ 0 m ≥ n + 2`. -/
theorem threshold_sharpness {n : ℕ} (hn : n = 5 ∨ 7 ≤ n) :
    n + 2 ≤ max ((n - 1) + σ 0 (n - 1)) ((n - 2) + σ 0 (n - 2)) := by
  rcases hn with rfl | hn7
  · decide
  · rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · -- `n = 2k` (`k ≥ 4`), so `n - 2 = 2 * (k - 1)` has divisors `{1, 2, k - 1, 2(k - 1)}`.
      have hk4 : 4 ≤ k := by omega
      have hm : n - 2 = 2 * (k - 1) := by omega
      have hsub : ({1, 2, k - 1, 2 * (k - 1)} : Finset ℕ) ⊆ (n - 2).divisors := by
        intro d hd
        rw [Nat.mem_divisors]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl | rfl | rfl
        · exact ⟨one_dvd _, by omega⟩
        · exact ⟨⟨k - 1, hm⟩, by omega⟩
        · exact ⟨⟨2, by omega⟩, by omega⟩
        · exact ⟨⟨1, by omega⟩, by omega⟩
      have hcard : ({1, 2, k - 1, 2 * (k - 1)} : Finset ℕ).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp; omega
        · simp; omega
        · simp; omega
      have htau : 4 ≤ σ 0 (n - 2) := by
        rw [sigma_zero_apply]
        calc 4 = ({1, 2, k - 1, 2 * (k - 1)} : Finset ℕ).card := hcard.symm
          _ ≤ #(n - 2).divisors := Finset.card_le_card hsub
      exact le_trans (by omega) (le_max_right _ _)
    · -- `n = 2k + 1` (`k ≥ 3`), so `n - 1 = 2 * k` has divisors `{1, 2, 2k}` (card `3`).
      have hk3 : 3 ≤ k := by omega
      have hm : n - 1 = 2 * k := by omega
      have hsub : ({1, 2, 2 * k} : Finset ℕ) ⊆ (n - 1).divisors := by
        intro d hd
        rw [Nat.mem_divisors]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl | rfl
        · exact ⟨one_dvd _, by omega⟩
        · exact ⟨⟨k, hm⟩, by omega⟩
        · exact ⟨⟨1, by omega⟩, by omega⟩
      have hcard : ({1, 2, 2 * k} : Finset ℕ).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp; omega
        · simp; omega
      have htau : 3 ≤ σ 0 (n - 1) := by
        rw [sigma_zero_apply]
        calc 3 = ({1, 2, 2 * k} : Finset ℕ).card := hcard.symm
          _ ≤ #(n - 1).divisors := Finset.card_le_card hsub
      exact le_trans (by omega) (le_max_left _ _)

/-- Counterexample to the unrestricted claim in `main.tex:59-61` (`arXiv:2608.17880v1`):
at `n = 6`, `max (5 + σ 0 5) (4 + σ 0 4) = max (5 + 2) (4 + 3) = 7 < 6 + 2`. -/
theorem threshold_sharpness_false_at_6 :
    ¬ (6 + 2 ≤ max ((6 - 1) + σ 0 (6 - 1)) ((6 - 2) + σ 0 (6 - 2))) := by
  decide

/-- Concrete positive-argument (`n ≥ 3`, so `n - 1 ≥ 1` and `n - 2 ≥ 1`) counterexample to the
unrestricted claim `max ((n - 1) + τ(n - 1)) ((n - 2) + τ(n - 2)) ≥ n + 2` in
`main.tex:59-61` (`arXiv:2608.17880v1`). -/
theorem threshold_sharpness_counterexample :
    ∃ n : ℕ, 3 ≤ n ∧ ¬ (n + 2 ≤ max ((n - 1) + σ 0 (n - 1)) ((n - 2) + σ 0 (n - 2))) :=
  ⟨6, by omega, threshold_sharpness_false_at_6⟩

/-- Exact characterization of the threshold-sharpness inequality from `main.tex:59-61`: it holds
if and only if `n = 5` or `7 ≤ n` (failing for `n ∈ {0, 1, 2, 3, 4, 6}`). -/
theorem threshold_sharpness_iff (n : ℕ) :
    n + 2 ≤ max ((n - 1) + σ 0 (n - 1)) ((n - 2) + σ 0 (n - 2)) ↔ n = 5 ∨ 7 ≤ n := by
  constructor
  · intro h
    by_contra hnot
    have hlt : n ≤ 6 := by omega
    have hdec : ∀ k ∈ Finset.Icc 0 6,
        k + 2 ≤ max ((k - 1) + σ 0 (k - 1)) ((k - 2) + σ 0 (k - 2)) → k = 5 := by
      decide
    exact hnot (Or.inl (hdec n (Finset.mem_Icc.mpr ⟨Nat.zero_le n, hlt⟩) h))
  · exact threshold_sharpness

end

end Papers.arxiv_2608_17880
