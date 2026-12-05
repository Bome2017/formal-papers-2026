module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi Ranjan, Shubh Narayan Singh, Surbhi
   Kumari, Shidra Jamil, "On the Independence Number of the Prime-Coprime Graph of a Finite
   Group", arXiv:2604.18475, https://arxiv.org/abs/2604.18475. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.OrderOfElement.PrimeCoprimeGraph
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.AlmostPrime

import TauCeti.GroupTheory.SpecificGroups.Cyclic.OrderCount
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General Lower Bound for the Prime-Coprime Graph Independence Number

This module formalizes Section 3 (General Lower Bound) of Ranjan, Singh, Kumari, and Jamil,
*On the Independence Number of the Prime-Coprime Graph of a Finite Group* (`arXiv:2604.18475`),
proved under standard Lean axioms.

## Main declarations

- `isSemiprime_iff_exists_prime_mul`, `semiprimeDivisors`: product-of-two-primes characterization
  of Mathlib's `Nat.IsSemiprime` and the finset $SP(n)$ of semiprime divisors of $n$, with
  nonemptiness for composite $n$.
- `semiprimeOrderSet`, `semiprimeOrderFinset`: the set $I_d(G) = \{g \in G \mid d \mid
  \mathrm{ord}(g)\}$ and its finite-group finset realization.
- `maximal_isIndepSet_semiprimeOrderSet`, `card_semiprimeOrderSet_le_indepNum`,
  `sup_card_semiprimeOrderSet_le_indepNum`: maximality of nonempty $I_d(G)$ and the lower bound
  $\alpha(\Theta(G)) \ge \max_{d \in SP(n)} |I_d(G)|$.
- `natCard_semiprimeOrderSet_cyclic`, `IsCanonicalFactorization`,
  `natCard_semiprimeOrderSet_cyclic_primeSq`, `natCard_semiprimeOrderSet_cyclic_primeMul`:
  totient-sum formula and closed-form prime-power counts for cyclic groups.
- `indepNum_primeCoprimeGraph_zmod_ge`, `squarefree_primeMul_le`,
  `indepNum_primeCoprimeGraph_zmod_ge_of_squarefree`: cyclic lower bound and squarefree case.

## Source correspondence

- `p2-rr-sns-arxiv-version.tex` (lines 237–367):
  - `SP(n)`, `I_d(G)`: `semiprimeDivisors`, `semiprimeOrderSet`.
  - Lemma `le_Id-maximal-set`: `isIndepSet_semiprimeOrderSet`,
    `maximal_isIndepSet_semiprimeOrderSet`.
  - Proposition `pr_lower-bound-for-ind-num`: `card_semiprimeOrderSet_le_indepNum`,
    `sup_card_semiprimeOrderSet_le_indepNum`.
  - Lemma `le_card-of-I_d`: `natCard_semiprimeOrderSet_cyclic`, `natCard_semiprimeOrderSet_zmod`.
  - Proposition `pr_explicit-formula-size-Id`: `natCard_semiprimeOrderSet_cyclic_primeSq`,
    `natCard_semiprimeOrderSet_zmod_primeSq`, `natCard_semiprimeOrderSet_cyclic_primeMul`,
    `natCard_semiprimeOrderSet_zmod_primeMul`.
  - Theorem `th_ind-num-cyclic-group`: `indepNum_primeCoprimeGraph_zmod_ge_sq`,
    `indepNum_primeCoprimeGraph_zmod_ge_mul`, `indepNum_primeCoprimeGraph_zmod_ge`,
    `squarefree_primeMul_le`, `indepNum_primeCoprimeGraph_zmod_ge_of_squarefree`.

## Formalization Notes

None for lines 237–367.
-/

@[expose] public section

namespace Papers.arxiv_2604_18475

open PaperLib

/-! ### Semiprimes and Semiprime Divisors -/

section Semiprime

/-- A natural number `d` is semiprime (`Nat.IsSemiprime d`) if and only if it is the product of
two (possibly equal) primes. -/
theorem isSemiprime_iff_exists_prime_mul {d : ℕ} :
    Nat.IsSemiprime d ↔ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ d = p * q := by
  constructor
  · rintro ⟨hd0, hΩ⟩
    rw [ArithmeticFunction.cardFactors_apply] at hΩ
    match hlist : d.primeFactorsList with
    | [p, q] =>
      have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hlist]; simp)
      have hq : q.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hlist]; simp)
      refine ⟨p, q, hp, hq, ?_⟩
      have hprod := Nat.prod_primeFactorsList hd0
      rw [hlist, List.prod_cons, List.prod_singleton] at hprod
      exact hprod.symm
    | [] | [_] | _ :: _ :: _ :: _ => simp [hlist] at hΩ
  · rintro ⟨p, q, hp, hq, rfl⟩
    exact hp.mul_isAlmostPrime_two hq

/-- The finset `SP(n)` of semiprime divisors of `n`. -/
def semiprimeDivisors (n : ℕ) : Finset ℕ := n.divisors.filter Nat.IsSemiprime

/-- Definitional expansion of `semiprimeDivisors`. -/
lemma semiprimeDivisors_def (n : ℕ) :
    semiprimeDivisors n = n.divisors.filter Nat.IsSemiprime := rfl

/-- Membership characterization for `semiprimeDivisors`. -/
@[simp, grind =]
theorem mem_semiprimeDivisors_iff {n d : ℕ} :
    d ∈ semiprimeDivisors n ↔ Nat.IsSemiprime d ∧ d ∣ n ∧ n ≠ 0 := by
  simp only [semiprimeDivisors, Finset.mem_filter, Nat.mem_divisors]; tauto

/-- Every composite integer `n > 1` admits at least one semiprime divisor. -/
theorem semiprimeDivisors_nonempty_of_composite {n : ℕ} (hn : 1 < n) (hnp : ¬ n.Prime) :
    (semiprimeDivisors n).Nonempty := by
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpn : p ∣ n := Nat.minFac_dvd n
  let m := n / p
  have hm_mul : p * m = n := Nat.mul_div_cancel' hpn
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hp.pos
  have hm_ne1 : m ≠ 1 := fun hm1 ↦ hnp (by rw [← hm_mul, hm1, mul_one]; exact hp)
  have hm1 : 1 < m := by omega
  let q := m.minFac
  refine ⟨p * q, mem_semiprimeDivisors_iff.mpr
    ⟨hp.mul_isAlmostPrime_two (Nat.minFac_prime (by omega)), ?_, by omega⟩⟩
  rw [← hm_mul]; exact mul_dvd_mul_left p (Nat.minFac_dvd m)

end Semiprime

/-! ### Semiprime-Order Sets and General Lower Bound -/

section SemiprimeOrderSet

/-- The set `I_d(G)` of elements of `G` whose order is divisible by `d`. -/
def semiprimeOrderSet (G : Type*) [Group G] (d : ℕ) : Set G := {g : G | d ∣ orderOf g}

/-- Definitional expansion of `semiprimeOrderSet`. -/
lemma semiprimeOrderSet_def (G : Type*) [Group G] (d : ℕ) :
    semiprimeOrderSet G d = {g : G | d ∣ orderOf g} := rfl

/-- Membership characterization for `semiprimeOrderSet`. -/
@[simp, grind =]
theorem mem_semiprimeOrderSet_iff {G : Type*} [Group G] {d : ℕ} {g : G} :
    g ∈ semiprimeOrderSet G d ↔ d ∣ orderOf g := Iff.rfl

/-- Finset version of `semiprimeOrderSet` for a finite group `G`. -/
noncomputable def semiprimeOrderFinset (G : Type*) [Group G] [Fintype G] (d : ℕ) : Finset G :=
  Finset.univ.filter fun g : G ↦ d ∣ orderOf g

/-- Membership characterization for `semiprimeOrderFinset`. -/
@[simp, grind =]
theorem mem_semiprimeOrderFinset_iff {G : Type*} [Group G] [Fintype G] {d : ℕ} {g : G} :
    g ∈ semiprimeOrderFinset G d ↔ d ∣ orderOf g := by simp [semiprimeOrderFinset]

/-- Coercion of `semiprimeOrderFinset G d` to `Set G` equals `semiprimeOrderSet G d`. -/
@[simp, norm_cast]
theorem coe_semiprimeOrderFinset (G : Type*) [Group G] [Fintype G] (d : ℕ) :
    (semiprimeOrderFinset G d : Set G) = semiprimeOrderSet G d := by ext g; simp

/-- Cardinality equality between `semiprimeOrderSet` and `semiprimeOrderFinset`. -/
theorem natCard_semiprimeOrderSet_eq (G : Type*) [Group G] [Fintype G] (d : ℕ) :
    Nat.card (semiprimeOrderSet G d) = (semiprimeOrderFinset G d).card := by
  rw [← coe_semiprimeOrderFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- For any semiprime `d`, `semiprimeOrderSet G d` is an independent set of
`Group.primeCoprimeGraph G`. -/
theorem isIndepSet_semiprimeOrderSet {G : Type*} [Group G] {d : ℕ} (hd : Nat.IsSemiprime d) :
    (Group.primeCoprimeGraph G).IsIndepSet (semiprimeOrderSet G d) := by
  obtain ⟨p, q, hp, hq, rfl⟩ := isSemiprime_iff_exists_prime_mul.mp hd
  have h1lt : 1 < p * q := one_lt_mul_of_lt_of_le hp.one_lt hq.one_lt.le
  intro g hg h hh _ hadj
  rw [Group.primeCoprimeGraph_adj] at hadj
  have hdvd : p * q ∣ Nat.gcd (orderOf g) (orderOf h) := Nat.dvd_gcd hg hh
  rcases hadj.2 with h1 | hpr
  · rw [h1] at hdvd; exact h1lt.ne' (Nat.eq_one_of_dvd_one hdvd)
  · rcases hpr.eq_one_or_self_of_dvd (p * q) hdvd with h1 | hself
    · exact h1lt.ne' h1
    · exact Nat.not_prime_mul hp.ne_one hq.ne_one (hself ▸ hpr)

/-- When `G` is a finite group, `d ∈ SP(n)`, and `I_d(G)` is nonempty, `I_d(G)` is a maximal
independent set of `Group.primeCoprimeGraph G`. -/
theorem maximal_isIndepSet_semiprimeOrderSet {G : Type*} [Group G] [Finite G] {n d : ℕ}
    (hd : d ∈ semiprimeDivisors n) (hne : (semiprimeOrderSet G d).Nonempty) :
    Maximal (Group.primeCoprimeGraph G).IsIndepSet (semiprimeOrderSet G d) := by
  have hd_semi : Nat.IsSemiprime d := (mem_semiprimeDivisors_iff.mp hd).1
  obtain ⟨p, q, hp, hq, hd_eq⟩ := isSemiprime_iff_exists_prime_mul.mp hd_semi
  have hd_pos : 0 < d := hd_eq ▸ Nat.mul_pos hp.pos hq.pos
  refine ⟨isIndepSet_semiprimeOrderSet hd_semi, fun t ht hsub x hx ↦ ?_⟩
  by_contra hx_not
  obtain ⟨h, hh⟩ := hne
  let m := orderOf h / d
  have hm_mul : d * m = orderOf h := Nat.mul_div_cancel' hh
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (orderOf_pos h) hh) hd_pos
  let g := h ^ m
  have hg_ord : orderOf g = d := by
    change orderOf (h ^ m) = d
    rw [orderOf_pow' h hm_pos.ne', Nat.gcd_eq_right ⟨d, by linarith⟩, ← hm_mul,
      Nat.mul_div_cancel d hm_pos]
  have hg_mem : g ∈ semiprimeOrderSet G d := by rw [mem_semiprimeOrderSet_iff, hg_ord]
  have hxg : x ≠ g := fun h_eq ↦ hx_not (h_eq ▸ hg_mem)
  have hnotadj : ¬ (Group.primeCoprimeGraph G).Adj x g := ht hx (hsub hg_mem) hxg
  rw [Group.primeCoprimeGraph_adj] at hnotadj
  push Not at hnotadj
  have hc := hnotadj hxg
  set c := Nat.gcd (orderOf x) (orderOf g)
  have hcd : c ∣ p * q := hd_eq ▸ hg_ord ▸ Nat.gcd_dvd_right (orderOf x) (orderOf g)
  have hcases : c = 1 ∨ c = p ∨ c = q ∨ c = p * q := by
    by_cases hpc : p ∣ c
    · obtain ⟨r, hr⟩ := hpc
      rcases hq.eq_one_or_self_of_dvd r ((Nat.mul_dvd_mul_iff_left hp.pos).mp (hr ▸ hcd)) with
        rfl | rfl
      · exact Or.inr (Or.inl (by simpa using hr))
      · exact Or.inr (Or.inr (Or.inr hr))
    · have hcq : c ∣ q := (hp.coprime_iff_not_dvd.mpr hpc).symm.dvd_of_dvd_mul_left hcd
      rcases hq.eq_one_or_self_of_dvd c hcq with h1 | hq'
      · exact Or.inl h1
      · exact Or.inr (Or.inr (Or.inl hq'))
  rcases hcases with hc1 | rfl | rfl | hcd_eq
  · exact hc.1 hc1
  · exact hc.2 hp
  · exact hc.2 hq
  · exact hx_not (by rw [mem_semiprimeOrderSet_iff, hd_eq, ← hcd_eq]; exact Nat.gcd_dvd_left _ _)

/-- For every semiprime divisor `d ∈ SP(n)` of a finite group `G`, `|I_d(G)| ≤ α(Θ(G))`. -/
theorem card_semiprimeOrderSet_le_indepNum {G : Type*} [Group G] [Finite G] {n d : ℕ}
    (hd : d ∈ semiprimeDivisors n) :
    Nat.card (semiprimeOrderSet G d) ≤ (Group.primeCoprimeGraph G).indepNum := by
  let _ : Fintype G := Fintype.ofFinite G
  have hind : (Group.primeCoprimeGraph G).IsIndepSet (semiprimeOrderFinset G d : Set G) := by
    rw [coe_semiprimeOrderFinset]
    exact isIndepSet_semiprimeOrderSet (mem_semiprimeDivisors_iff.mp hd).1
  rw [natCard_semiprimeOrderSet_eq]
  exact hind.card_le_indepNum

/-- **General lower bound**: for any finite group `G` and `n : ℕ`,
`α(Θ(G)) ≥ max {|I_d(G)| : d ∈ SP(n)}`. -/
theorem sup_card_semiprimeOrderSet_le_indepNum {G : Type*} [Group G] [Finite G] (n : ℕ) :
    (semiprimeDivisors n).sup (fun d ↦ Nat.card (semiprimeOrderSet G d)) ≤
      (Group.primeCoprimeGraph G).indepNum :=
  Finset.sup_le fun _ hd ↦ card_semiprimeOrderSet_le_indepNum hd

end SemiprimeOrderSet

/-! ### Counting Elements of Semiprime-Divisible Order in Cyclic Groups -/

section CyclicCounting

private lemma natCard_multiplicative_zmod {n : ℕ} (hn : n ≠ 0) :
    Nat.card (Multiplicative (ZMod n)) = n := by
  have : NeZero n := ⟨hn⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

/-- For a finite cyclic group `C` of order `n` and any `d : ℕ`,
`|I_d(C)| = ∑_{d ∣ ℓ, ℓ ∣ n} φ(ℓ)`. -/
theorem natCard_semiprimeOrderSet_cyclic {C : Type*} [Group C] [Finite C] [IsCyclic C]
    {n d : ℕ} (hc : Nat.card C = n) :
    Nat.card (semiprimeOrderSet C d) = ∑ ℓ ∈ n.divisors with d ∣ ℓ, Nat.totient ℓ := by
  let _ : Fintype C := Fintype.ofFinite C
  rw [natCard_semiprimeOrderSet_eq]
  have hcard : Fintype.card C = n := by rw [← Nat.card_eq_fintype_card, hc]
  simpa [semiprimeOrderFinset, hcard] using
    IsCyclic.card_filter_dvd_orderOf_eq_sum_totient (α := C) d

/-- Specialization of the totient sum formula to `Multiplicative (ZMod n)` for `d ∈ SP(n)`. -/
theorem natCard_semiprimeOrderSet_zmod {n d : ℕ} (hd : d ∈ semiprimeDivisors n) :
    Nat.card (semiprimeOrderSet (Multiplicative (ZMod n)) d) =
      ∑ ℓ ∈ n.divisors with d ∣ ℓ, Nat.totient ℓ := by
  have hn0 : n ≠ 0 := (mem_semiprimeDivisors_iff.mp hd).2.2
  have : NeZero n := ⟨hn0⟩
  exact natCard_semiprimeOrderSet_cyclic (natCard_multiplicative_zmod hn0)

/-- Predicate stating that `n = ∏ r, p r ^ k r` is a canonical prime factorization: `p` is
strictly increasing, every `p r` is prime, and every exponent `k r` is at least `1`. -/
def IsCanonicalFactorization (n t : ℕ) (p k : Fin t → ℕ) : Prop :=
  StrictMono p ∧ (∀ r, (p r).Prime) ∧ (∀ r, 1 ≤ k r) ∧ n = ∏ r, p r ^ k r

/-- Definitional expansion of `IsCanonicalFactorization`. -/
lemma isCanonicalFactorization_def (n t : ℕ) (p k : Fin t → ℕ) :
    IsCanonicalFactorization n t p k ↔
      StrictMono p ∧ (∀ r, (p r).Prime) ∧ (∀ r, 1 ≤ k r) ∧ n = ∏ r, p r ^ k r := Iff.rfl

/-- Characterization of `IsCanonicalFactorization`. -/
theorem isCanonicalFactorization_iff {n t : ℕ} {p k : Fin t → ℕ} :
    IsCanonicalFactorization n t p k ↔
      StrictMono p ∧ (∀ r, (p r).Prime) ∧ (∀ r, 1 ≤ k r) ∧ n = ∏ r, p r ^ k r := Iff.rfl

namespace IsCanonicalFactorization

/-- The prime sequence `p` of a canonical prime factorization is strictly increasing. -/
theorem strictMono {n t : ℕ} {p k : Fin t → ℕ} (h : IsCanonicalFactorization n t p k) :
    StrictMono p := h.1

/-- Every base `p r` in a canonical prime factorization is prime. -/
theorem prime {n t : ℕ} {p k : Fin t → ℕ} (h : IsCanonicalFactorization n t p k) (r : Fin t) :
    (p r).Prime := h.2.1 r

/-- Every exponent `k r` in a canonical prime factorization is at least `1`. -/
theorem one_le {n t : ℕ} {p k : Fin t → ℕ} (h : IsCanonicalFactorization n t p k) (r : Fin t) :
    1 ≤ k r := h.2.2.1 r

/-- Product identity `n = ∏ r, p r ^ k r` of a canonical prime factorization. -/
theorem eq_prod {n t : ℕ} {p k : Fin t → ℕ} (h : IsCanonicalFactorization n t p k) :
    n = ∏ r, p r ^ k r := h.2.2.2

/-- Every integer admitting a canonical prime factorization is strictly positive. -/
theorem pos {n t : ℕ} {p k : Fin t → ℕ} (h : IsCanonicalFactorization n t p k) : 0 < n := by
  rw [h.eq_prod]; exact Finset.prod_pos fun r _ ↦ pow_pos (h.prime r).pos _

/-- Every integer admitting a canonical prime factorization is nonzero. -/
theorem ne_zero {n t : ℕ} {p k : Fin t → ℕ} (h : IsCanonicalFactorization n t p k) : n ≠ 0 :=
  h.pos.ne'

/-- The `p i`-adic valuation of `n` equals `k i`. -/
theorem factorization_apply {n t : ℕ} {p k : Fin t → ℕ}
    (h : IsCanonicalFactorization n t p k) (i : Fin t) : n.factorization (p i) = k i := by
  have hne : ∀ r ∈ (Finset.univ : Finset (Fin t)), p r ^ k r ≠ 0 :=
    fun r _ ↦ pow_ne_zero _ (h.prime r).ne_zero
  rw [h.eq_prod, Nat.factorization_prod_apply hne]
  have hterm : ∀ r : Fin t, (p r ^ k r).factorization (p i) = if r = i then k r else 0 := by
    intro r
    rw [(h.prime r).factorization_pow, Finsupp.single_apply]
    by_cases hr : r = i
    · subst hr; simp
    · have hpne : p r ≠ p i := fun heq ↦ hr (h.strictMono.injective heq)
      simp [hpne, hr]
  simp_rw [hterm]
  simp

/-- The prime factors of `n` are precisely the range of `p`. -/
theorem mem_primeFactors_iff {n t : ℕ} {p k : Fin t → ℕ}
    (h : IsCanonicalFactorization n t p k) {q : ℕ} :
    q ∈ n.primeFactors ↔ ∃ r : Fin t, p r = q := by
  constructor
  · intro hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqdvd : q ∣ ∏ r, p r ^ k r := h.eq_prod ▸ Nat.dvd_of_mem_primeFactors hq
    obtain ⟨r, -, hr⟩ := (hqp.prime.dvd_finsetProd_iff _).mp hqdvd
    exact ⟨r, ((Nat.prime_dvd_prime_iff_eq hqp (h.prime r)).mp (hqp.dvd_of_dvd_pow hr)).symm⟩
  · rintro ⟨r, rfl⟩
    refine Nat.mem_primeFactors.mpr ⟨h.prime r, ?_, h.ne_zero⟩
    rw [h.eq_prod]
    exact (dvd_pow_self (p r) (by have := h.one_le r; omega)).trans
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ r))

/-- Every semiprime divisor of `n` is either `p i ^ 2` (with `2 ≤ k i`) or `p i * p j`
(with `i ≠ j`). -/
theorem mem_semiprimeDivisors_cases {n t : ℕ} {p k : Fin t → ℕ}
    (h : IsCanonicalFactorization n t p k) {d : ℕ} (hd : d ∈ semiprimeDivisors n) :
    (∃ i : Fin t, 2 ≤ k i ∧ d = p i ^ 2) ∨ (∃ i j : Fin t, i ≠ j ∧ d = p i * p j) := by
  obtain ⟨hsemi, hdvd, -⟩ := mem_semiprimeDivisors_iff.mp hd
  obtain ⟨q₁, q₂, hq₁, hq₂, hd_eq⟩ := isSemiprime_iff_exists_prime_mul.mp hsemi
  rw [hd_eq] at hdvd
  obtain ⟨i, hi⟩ := h.mem_primeFactors_iff.mp
    (Nat.mem_primeFactors.mpr ⟨hq₁, (dvd_mul_right q₁ q₂).trans hdvd, h.ne_zero⟩)
  obtain ⟨j, hj⟩ := h.mem_primeFactors_iff.mp
    (Nat.mem_primeFactors.mpr ⟨hq₂, (dvd_mul_left q₂ q₁).trans hdvd, h.ne_zero⟩)
  rw [hd_eq, ← hi, ← hj]
  rw [← hi, ← hj] at hdvd
  by_cases hij : i = j
  · subst hij
    refine Or.inl ⟨i, ?_, (sq (p i)).symm⟩
    rw [← h.factorization_apply i]
    exact ((h.prime i).pow_dvd_iff_le_factorization h.ne_zero).mp (by simpa [sq] using hdvd)
  · exact Or.inr ⟨i, j, hij, rfl⟩

/-- Any composite squarefree integer `n > 1` has at least two distinct prime factors. -/
theorem two_le_of_squarefree {n t : ℕ} {p k : Fin t → ℕ}
    (h : IsCanonicalFactorization n t p k) (hn1 : 1 < n) (hnp : ¬ n.Prime)
    (hk : ∀ r, k r = 1) : 2 ≤ t := by
  by_contra ht
  rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
  · have hn_eq : n = 1 := by simpa using h.eq_prod
    omega
  · have hn_eq : n = p 0 := by simpa [hk 0] using h.eq_prod
    exact hnp (hn_eq ▸ h.prime 0)

private lemma prod_erase_two {n t : ℕ} {p k : Fin t → ℕ}
    (h : IsCanonicalFactorization n t p k) {i j : Fin t} (hij : i ≠ j) :
    p i ^ k i * p j ^ k j * ∏ r ∈ (Finset.univ.erase i).erase j, p r ^ k r = n := by
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have h1 := Finset.mul_prod_erase Finset.univ (fun r ↦ p r ^ k r) (Finset.mem_univ i)
  have h2 := Finset.mul_prod_erase (Finset.univ.erase i) (fun r ↦ p r ^ k r) hj_mem
  rw [← h2] at h1; rw [h.eq_prod, ← h1, mul_assoc]

private lemma prime_sq_mem_semiprimeDivisors {n t : ℕ} {p k : Fin t → ℕ}
    (h : IsCanonicalFactorization n t p k) {i : Fin t} (hki : 2 ≤ k i) :
    p i ^ 2 ∈ semiprimeDivisors n := by
  refine mem_semiprimeDivisors_iff.mpr ⟨(h.prime i).sq_isAlmostPrime_two, ?_, h.ne_zero⟩
  rw [h.eq_prod]
  exact (pow_dvd_pow (p i) hki).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

private lemma prime_mul_mem_semiprimeDivisors {n t : ℕ} {p k : Fin t → ℕ}
    (h : IsCanonicalFactorization n t p k) {i j : Fin t} (hij : i ≠ j) :
    p i * p j ∈ semiprimeDivisors n := by
  refine mem_semiprimeDivisors_iff.mpr
    ⟨(h.prime i).mul_isAlmostPrime_two (h.prime j), ?_, h.ne_zero⟩
  rw [← h.prod_erase_two hij]
  exact (mul_dvd_mul (dvd_pow_self _ (by have := h.one_le i; omega))
    (dvd_pow_self _ (by have := h.one_le j; omega))).trans (dvd_mul_right _ _)

end IsCanonicalFactorization

/-- Every integer `n > 1` has a canonical prime factorization. -/
theorem exists_canonicalFactorization {n : ℕ} (hn : 1 < n) :
    ∃ t : ℕ, ∃ p k : Fin t → ℕ, IsCanonicalFactorization n t p k := by
  let t := n.primeFactors.card
  let p : Fin t ↪o ℕ := n.primeFactors.orderEmbOfFin rfl
  let k : Fin t → ℕ := fun r ↦ n.factorization (p r)
  refine ⟨t, p, k, p.strictMono, ?_, ?_, ?_⟩
  · exact fun r ↦ Nat.prime_of_mem_primeFactors (Finset.orderEmbOfFin_mem _ _ _)
  · intro r
    have hmem := Finset.orderEmbOfFin_mem n.primeFactors rfl r
    exact Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hmem)
      (by omega) (Nat.dvd_of_mem_primeFactors hmem)
  · nth_rw 1 [Nat.prod_primeFactors_pow_factorization (n := n) (by omega)]
    rw [← Finset.map_orderEmbOfFin_univ n.primeFactors rfl, Finset.prod_map]; rfl

/-- Explicit cardinality formula for `I_{p_i^2}(C)` when `C` is a finite cyclic group of order
`n` and `k_i ≥ 2`. -/
theorem natCard_semiprimeOrderSet_cyclic_primeSq {C : Type*} [Group C] [Finite C] [IsCyclic C]
    {n t : ℕ} {p k : Fin t → ℕ} (hc : Nat.card C = n)
    (hfac : IsCanonicalFactorization n t p k) {i : Fin t} (hki : 2 ≤ k i) :
    Nat.card (semiprimeOrderSet C (p i ^ 2)) =
      (p i ^ k i - p i) * ∏ r ∈ Finset.univ.erase i, p r ^ k r := by
  let _ : Fintype C := Fintype.ofFinite C
  rw [natCard_semiprimeOrderSet_eq]
  have hcard : Fintype.card C = n := by rw [← Nat.card_eq_fintype_card, hc]
  have hpi : (p i).Prime := hfac.prime i
  have hprod_split : p i ^ k i * ∏ r ∈ Finset.univ.erase i, p r ^ k r = n := by
    rw [hfac.eq_prod]
    exact Finset.mul_prod_erase Finset.univ (fun r ↦ p r ^ k r) (Finset.mem_univ i)
  have hdvd : p i ^ 2 ∣ Fintype.card C := by
    rw [hcard, ← hprod_split]; exact (pow_dvd_pow (p i) hki).trans (dvd_mul_right _ _)
  have key := IsCyclic.card_filter_dvd_orderOf_mul_prod_primeFactors (α := C) hdvd
  have hpf : (p i ^ 2).primeFactors = {p i} := Nat.primeFactors_prime_pow (by decide) hpi
  have hfac_sq : (p i ^ 2).factorization (p i) = 2 := Nat.factorization_pow_self hpi
  have hfac_n : (Fintype.card C).factorization (p i) = k i := by
    rw [hcard, hfac.factorization_apply i]
  change (Finset.univ.filter fun τ : C ↦ p i ^ 2 ∣ orderOf τ).card = _
  rw [hpf, Finset.prod_singleton, Finset.prod_singleton, hfac_n, hfac_sq, hcard] at key
  have hexp : k i - 2 + 1 = k i - 1 := by omega
  rw [hexp] at key
  have hpow_split : p i ^ k i = p i * p i ^ (k i - 1) := by
    conv_lhs => rw [show k i = (k i - 1) + 1 by omega, pow_succ']
  have hsub : p i * (p i ^ (k i - 1) - 1) = p i ^ k i - p i := by
    rw [Nat.mul_sub, mul_one, ← hpow_split]
  have hrhs : n * (p i ^ (k i - 1) - 1) =
      ((p i ^ k i - p i) * ∏ r ∈ Finset.univ.erase i, p r ^ k r) * p i ^ (k i - 1) := by
    rw [← hprod_split]; nth_rw 1 [hpow_split]; rw [← hsub]; ring
  rw [hrhs] at key
  exact Nat.eq_of_mul_eq_mul_right (pow_pos hpi.pos _) key

/-- Specialization of `natCard_semiprimeOrderSet_cyclic_primeSq` to `Multiplicative (ZMod n)`. -/
theorem natCard_semiprimeOrderSet_zmod_primeSq {n t : ℕ} {p k : Fin t → ℕ}
    (hfac : IsCanonicalFactorization n t p k) {i : Fin t} (hki : 2 ≤ k i) :
    Nat.card (semiprimeOrderSet (Multiplicative (ZMod n)) (p i ^ 2)) =
      (p i ^ k i - p i) * ∏ r ∈ Finset.univ.erase i, p r ^ k r := by
  have : NeZero n := ⟨hfac.ne_zero⟩
  exact natCard_semiprimeOrderSet_cyclic_primeSq (natCard_multiplicative_zmod hfac.ne_zero) hfac hki

/-- Explicit cardinality formula for `I_{p_i p_j}(C)` when `C` is a finite cyclic group of order
`n` and `i ≠ j`. -/
theorem natCard_semiprimeOrderSet_cyclic_primeMul {C : Type*} [Group C] [Finite C] [IsCyclic C]
    {n t : ℕ} {p k : Fin t → ℕ} (hc : Nat.card C = n)
    (hfac : IsCanonicalFactorization n t p k) {i j : Fin t} (hij : i ≠ j) :
    Nat.card (semiprimeOrderSet C (p i * p j)) =
      (p i ^ k i - 1) * (p j ^ k j - 1) *
        ∏ r ∈ (Finset.univ.erase i).erase j, p r ^ k r := by
  let _ : Fintype C := Fintype.ofFinite C
  rw [natCard_semiprimeOrderSet_eq]
  have hcard : Fintype.card C = n := by rw [← Nat.card_eq_fintype_card, hc]
  have hpi : (p i).Prime := hfac.prime i
  have hpj : (p j).Prime := hfac.prime j
  have hne : p i ≠ p j := fun h_eq ↦ hij (hfac.strictMono.injective h_eq)
  have hprod_split := hfac.prod_erase_two hij
  have hdvd : p i * p j ∣ Fintype.card C := by
    rw [hcard, ← hprod_split]
    exact (mul_dvd_mul (dvd_pow_self _ (by have := hfac.one_le i; omega))
      (dvd_pow_self _ (by have := hfac.one_le j; omega))).trans (dvd_mul_right _ _)
  have key := IsCyclic.card_filter_dvd_orderOf_mul_prod_primeFactors (α := C) hdvd
  have hpf : (p i * p j).primeFactors = {p i, p j} := by
    rw [Nat.primeFactors_mul hpi.ne_zero hpj.ne_zero, hpi.primeFactors, hpj.primeFactors]
    ext q; simp
  have hfac_mul : (p i * p j).factorization =
      Finsupp.single (p i) 1 + Finsupp.single (p j) 1 := by
    rw [Nat.factorization_mul hpi.ne_zero hpj.ne_zero, hpi.factorization, hpj.factorization]
  have hfac_pi : (p i * p j).factorization (p i) = 1 := by rw [hfac_mul]; simp [hne]
  have hfac_pj : (p i * p j).factorization (p j) = 1 := by rw [hfac_mul]; simp [hne.symm]
  have hi_exp : k i - 1 + 1 = k i := by have := hfac.one_le i; omega
  have hj_exp : k j - 1 + 1 = k j := by have := hfac.one_le j; omega
  change (Finset.univ.filter fun τ : C ↦ p i * p j ∣ orderOf τ).card = _
  rw [hpf, Finset.prod_pair hne, Finset.prod_pair hne, hcard, hfac.factorization_apply i,
    hfac.factorization_apply j, hfac_pi, hfac_pj, hi_exp, hj_exp] at key
  have hrhs : n * ((p i ^ k i - 1) * (p j ^ k j - 1)) =
      ((p i ^ k i - 1) * (p j ^ k j - 1) *
        ∏ r ∈ (Finset.univ.erase i).erase j, p r ^ k r) * (p i ^ k i * p j ^ k j) := by
    rw [← hprod_split]; ring
  rw [hrhs] at key
  exact Nat.eq_of_mul_eq_mul_right (mul_pos (pow_pos hpi.pos _) (pow_pos hpj.pos _)) key

/-- Specialization of `natCard_semiprimeOrderSet_cyclic_primeMul` to
`Multiplicative (ZMod n)`. -/
theorem natCard_semiprimeOrderSet_zmod_primeMul {n t : ℕ} {p k : Fin t → ℕ}
    (hfac : IsCanonicalFactorization n t p k) {i j : Fin t} (hij : i ≠ j) :
    Nat.card (semiprimeOrderSet (Multiplicative (ZMod n)) (p i * p j)) =
      (p i ^ k i - 1) * (p j ^ k j - 1) *
        ∏ r ∈ (Finset.univ.erase i).erase j, p r ^ k r := by
  have : NeZero n := ⟨hfac.ne_zero⟩
  exact natCard_semiprimeOrderSet_cyclic_primeMul
    (natCard_multiplicative_zmod hfac.ne_zero) hfac hij

end CyclicCounting

/-! ### General Lower Bound for Cyclic Groups -/

section CyclicLowerBound

/-- Lower bound contribution from a squared prime divisor `p i ^ 2` with `2 ≤ k i`. -/
theorem indepNum_primeCoprimeGraph_zmod_ge_sq {n t : ℕ} {p k : Fin t → ℕ}
    (hfac : IsCanonicalFactorization n t p k) {i : Fin t} (hki : 2 ≤ k i) :
    (p i ^ k i - p i) * ∏ r ∈ Finset.univ.erase i, p r ^ k r ≤
      (Group.primeCoprimeGraph (Multiplicative (ZMod n))).indepNum := by
  have : NeZero n := ⟨hfac.ne_zero⟩
  rw [← natCard_semiprimeOrderSet_zmod_primeSq hfac hki]
  exact card_semiprimeOrderSet_le_indepNum (hfac.prime_sq_mem_semiprimeDivisors hki)

/-- Lower bound contribution from a product of two distinct prime divisors `p i * p j`. -/
theorem indepNum_primeCoprimeGraph_zmod_ge_mul {n t : ℕ} {p k : Fin t → ℕ}
    (hfac : IsCanonicalFactorization n t p k) {i j : Fin t} (hij : i ≠ j) :
    (p i ^ k i - 1) * (p j ^ k j - 1) *
      ∏ r ∈ (Finset.univ.erase i).erase j, p r ^ k r ≤
        (Group.primeCoprimeGraph (Multiplicative (ZMod n))).indepNum := by
  have : NeZero n := ⟨hfac.ne_zero⟩
  rw [← natCard_semiprimeOrderSet_zmod_primeMul hfac hij]
  exact card_semiprimeOrderSet_le_indepNum (hfac.prime_mul_mem_semiprimeDivisors hij)

/-- Identification of the maximum of `|I_d(ℤ_n)|` over `d ∈ SP(n)` with the maximum of the two
explicit families. -/
theorem sup_card_semiprimeOrderSet_zmod_eq {n t : ℕ} {p k : Fin t → ℕ}
    (hfac : IsCanonicalFactorization n t p k) :
    (semiprimeDivisors n).sup (fun d ↦ Nat.card (semiprimeOrderSet (Multiplicative (ZMod n)) d)) =
      max
        ((Finset.univ.filter fun i : Fin t ↦ 2 ≤ k i).sup fun i ↦
          (p i ^ k i - p i) * ∏ r ∈ Finset.univ.erase i, p r ^ k r)
        (Finset.univ.sup fun ij : Fin t × Fin t ↦
          if ij.1 ≠ ij.2 then
            (p ij.1 ^ k ij.1 - 1) * (p ij.2 ^ k ij.2 - 1) *
              ∏ r ∈ (Finset.univ.erase ij.1).erase ij.2, p r ^ k r
          else 0) := by
  let F : ℕ → ℕ := fun d ↦ Nat.card (semiprimeOrderSet (Multiplicative (ZMod n)) d)
  change (semiprimeDivisors n).sup F = _
  apply le_antisymm
  · refine Finset.sup_le fun d hd ↦ ?_
    rcases hfac.mem_semiprimeDivisors_cases hd with ⟨i, hki, rfl⟩ | ⟨i, j, hij, rfl⟩
    · dsimp only [F]; rw [natCard_semiprimeOrderSet_zmod_primeSq hfac hki]
      exact le_trans (Finset.le_sup (f := fun i : Fin t ↦
        (p i ^ k i - p i) * ∏ r ∈ Finset.univ.erase i, p r ^ k r)
        (Finset.mem_filter.mpr ⟨by simp, hki⟩)) (le_max_left _ _)
    · dsimp only [F]; rw [natCard_semiprimeOrderSet_zmod_primeMul hfac hij]
      have hle := Finset.le_sup (f := fun ij : Fin t × Fin t ↦ if ij.1 ≠ ij.2 then
        (p ij.1 ^ k ij.1 - 1) * (p ij.2 ^ k ij.2 - 1) *
          ∏ r ∈ (Finset.univ.erase ij.1).erase ij.2, p r ^ k r else 0) (Finset.mem_univ (i, j))
      exact le_trans (by simpa [hij] using hle) (le_max_right _ _)
  · refine max_le (Finset.sup_le fun i hi ↦ ?_) (Finset.sup_le fun ij _ ↦ ?_)
    · have hki : 2 ≤ k i := (Finset.mem_filter.mp hi).2
      rw [← natCard_semiprimeOrderSet_zmod_primeSq hfac hki]
      exact Finset.le_sup (f := F) (hfac.prime_sq_mem_semiprimeDivisors hki)
    · split_ifs with hij
      · rw [← natCard_semiprimeOrderSet_zmod_primeMul hfac hij]
        exact Finset.le_sup (f := F) (hfac.prime_mul_mem_semiprimeDivisors hij)
      · exact Nat.zero_le _

/-- **General lower bound for cyclic groups**: for any `n > 1` with canonical prime
factorization `n = ∏ r, p r ^ k r`, `α(Θ(ℤ_n))` is at least the maximum of
`(p_i^{k_i} - p_i) ∏_{r ≠ i} p_r^{k_r}` over `k_i ≥ 2` and
`(p_i^{k_i} - 1)(p_j^{k_j} - 1) ∏_{r ≠ i,j} p_r^{k_r}` over `i ≠ j`. -/
theorem indepNum_primeCoprimeGraph_zmod_ge {n t : ℕ} {p k : Fin t → ℕ}
    (hfac : IsCanonicalFactorization n t p k) :
    max
        ((Finset.univ.filter fun i : Fin t ↦ 2 ≤ k i).sup fun i ↦
          (p i ^ k i - p i) * ∏ r ∈ Finset.univ.erase i, p r ^ k r)
        (Finset.univ.sup fun ij : Fin t × Fin t ↦
          if ij.1 ≠ ij.2 then
            (p ij.1 ^ k ij.1 - 1) * (p ij.2 ^ k ij.2 - 1) *
              ∏ r ∈ (Finset.univ.erase ij.1).erase ij.2, p r ^ k r
          else 0) ≤
      (Group.primeCoprimeGraph (Multiplicative (ZMod n))).indepNum := by
  have : NeZero n := ⟨hfac.ne_zero⟩
  rw [← sup_card_semiprimeOrderSet_zmod_eq hfac]
  exact sup_card_semiprimeOrderSet_le_indepNum n

private lemma mul_sub_one_le_of_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (a - 1) * b ≤ a * (b - 1) := by
  have hb : 1 ≤ b := le_trans ha hab
  zify [ha, hb]; nlinarith

private lemma prod_erase_two_eq_fin_sub_two {t : ℕ} (ht : 2 ≤ t) (f : Fin t → ℕ) :
    ∏ r ∈ (Finset.univ.erase ⟨t - 2, by omega⟩).erase ⟨t - 1, by omega⟩, f r =
      ∏ r : Fin (t - 2), f ⟨r.1, by omega⟩ := by
  let i0 : Fin t := ⟨t - 2, by omega⟩
  let j0 : Fin t := ⟨t - 1, by omega⟩
  refine Finset.prod_bij (fun r hr ↦ ⟨r.1, by
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hr
    have := r.isLt
    have h1 : r.1 ≠ t - 2 := fun h ↦ hr.2 (Fin.ext h)
    have h2 : r.1 ≠ t - 1 := fun h ↦ hr.1 (Fin.ext h)
    omega⟩) (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) ?_
    (fun _ _ ↦ rfl)
  intro s _
  refine ⟨⟨s.1, by omega⟩, Finset.mem_erase.mpr ⟨fun h ↦ ?_,
    Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ _⟩⟩, Fin.ext rfl⟩
  · have := congrArg Fin.val h; dsimp [j0] at this; omega
  · have := congrArg Fin.val h; dsimp [i0] at this; omega

/-- In the squarefree case `k_1 = ⋯ = k_t = 1`, every pairwise term for `i ≠ j` is bounded above
by the term at the two largest primes `p_{t-2}` and `p_{t-1}`. -/
theorem squarefree_primeMul_le {n t : ℕ} {p k : Fin t → ℕ}
    (hfac : IsCanonicalFactorization n t p k) (hk : ∀ r, k r = 1) (ht : 2 ≤ t)
    {i j : Fin t} (hij : i ≠ j) :
    (p i - 1) * (p j - 1) * ∏ r ∈ (Finset.univ.erase i).erase j, p r ≤
      (p ⟨t - 2, by omega⟩ - 1) * (p ⟨t - 1, by omega⟩ - 1) *
        ∏ r : Fin (t - 2), p ⟨r.1, by omega⟩ := by
  have hordered : ∀ a b : Fin t, a < b →
      (p a - 1) * (p b - 1) * ∏ r ∈ (Finset.univ.erase a).erase b, p r ≤
        (p ⟨t - 2, by omega⟩ - 1) * (p ⟨t - 1, by omega⟩ - 1) *
          ∏ r : Fin (t - 2), p ⟨r.1, by omega⟩ := by
    intro a b hab
    let i0 : Fin t := ⟨t - 2, by omega⟩
    let j0 : Fin t := ⟨t - 1, by omega⟩
    have ha_le : a ≤ i0 := by change a.1 ≤ t - 2; have := b.isLt; have : a.1 < b.1 := hab; omega
    have hb_le : b ≤ j0 := by change b.1 ≤ t - 1; have := b.isLt; omega
    have hab_prod : p a * p b * ∏ r ∈ (Finset.univ.erase a).erase b, p r = n := by
      simpa [hk] using hfac.prod_erase_two hab.ne
    have hi0j0 : i0 ≠ j0 := fun h_eq ↦ by
      have := congrArg Fin.val h_eq; dsimp [i0, j0] at this; omega
    have hi0j0_prod : p i0 * p j0 * ∏ r : Fin (t - 2), p ⟨r.1, by omega⟩ = n := by
      rw [← prod_erase_two_eq_fin_sub_two ht p]; simpa [hk] using hfac.prod_erase_two hi0j0
    have hmul_ab := Nat.mul_le_mul_right n (Nat.mul_le_mul
      (mul_sub_one_le_of_le (hfac.prime a).one_lt.le (hfac.strictMono.monotone ha_le))
      (mul_sub_one_le_of_le (hfac.prime b).one_lt.le (hfac.strictMono.monotone hb_le)))
    have hpos : 0 < p a * p b * (p i0 * p j0) := mul_pos
      (mul_pos (hfac.prime a).pos (hfac.prime b).pos)
      (mul_pos (hfac.prime i0).pos (hfac.prime j0).pos)
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    calc ((p a - 1) * (p b - 1) * ∏ r ∈ (Finset.univ.erase a).erase b, p r) *
            (p a * p b * (p i0 * p j0))
        = ((p a - 1) * p i0) * ((p b - 1) * p j0) * n := by rw [← hab_prod]; ring
      _ ≤ (p a * (p i0 - 1)) * (p b * (p j0 - 1)) * n := hmul_ab
      _ = ((p i0 - 1) * (p j0 - 1) * ∏ r : Fin (t - 2), p ⟨r.1, by omega⟩) *
            (p a * p b * (p i0 * p j0)) := by rw [← hi0j0_prod]; ring
  rcases lt_or_gt_of_ne hij with hij_lt | hji_lt
  · exact hordered i j hij_lt
  · rw [Finset.erase_right_comm, mul_comm (p i - 1) (p j - 1)]
    exact hordered j i hji_lt

/-- **Squarefree cyclic lower bound**: if `n = p_1 ⋯ p_t` is a product of `t ≥ 2` distinct primes,
then `α(Θ(ℤ_n)) ≥ (p_{t-1} - 1)(p_t - 1) ∏_{r=1}^{t-2} p_r`. -/
theorem indepNum_primeCoprimeGraph_zmod_ge_of_squarefree {n t : ℕ} {p k : Fin t → ℕ}
    (hn1 : 1 < n) (hnp : ¬ n.Prime) (hfac : IsCanonicalFactorization n t p k)
    (hk : ∀ r, k r = 1) :
    (p ⟨t - 2, Nat.sub_lt (by have := hfac.two_le_of_squarefree hn1 hnp hk; omega)
        (by decide)⟩ - 1) *
      (p ⟨t - 1, Nat.sub_lt (by have := hfac.two_le_of_squarefree hn1 hnp hk; omega)
        (by decide)⟩ - 1) *
      ∏ r : Fin (t - 2), p ⟨r.1, by omega⟩ ≤
        (Group.primeCoprimeGraph (Multiplicative (ZMod n))).indepNum := by
  have ht : 2 ≤ t := hfac.two_le_of_squarefree hn1 hnp hk
  let i0 : Fin t := ⟨t - 2, by omega⟩
  let j0 : Fin t := ⟨t - 1, by omega⟩
  have hi0j0 : i0 ≠ j0 := fun h_eq ↦ by
    have := congrArg Fin.val h_eq; dsimp [i0, j0] at this; omega
  have hbound := indepNum_primeCoprimeGraph_zmod_ge_mul hfac hi0j0
  simp only [hk, pow_one] at hbound
  rwa [prod_erase_two_eq_fin_sub_two ht p] at hbound

end CyclicLowerBound

end Papers.arxiv_2604_18475
