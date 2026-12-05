module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Myles Nichols, "Surjectivity of
   Finite Rank-Capped Enots-Wolley Sequences", arXiv:2609.14265,
   https://arxiv.org/abs/2609.14265. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Order.PiLex

/-!
# Definitions and Elementary Dynamics for Rank-Capped Enots--Wolley Sequences

Foundational definitions, local admissibility criteria, the infinite continuation criterion, the
constructive rank-capped greedy sequence `EnotsWolley.enotsWolleyCapped`, its equivalence with
the lexicographically earliest infinite sequence, and its initial values for `arXiv:2609.14265`.

## Main declarations

- Allowed ranks, supports, and exact-support queues:
  `EnotsWolley.allowedRankSet`, `EnotsWolley.allowedRankSet_def`, `EnotsWolley.mem_allowedRankSet`,
  `EnotsWolley.IsAllowedSupport`, `EnotsWolley.isAllowedSupport_def`,
  `EnotsWolley.isAllowedSupport_iff`,
  `EnotsWolley.isAllowedSupport_primeFactors_of_mem_allowedRankSet`,
  `EnotsWolley.exactSupportQueue`, `EnotsWolley.exactSupportQueue_def`,
  `EnotsWolley.mem_exactSupportQueue`, `EnotsWolley.exactSupportQueue_subset_allowedRankSet`,
  `EnotsWolley.infinite_exactSupportQueue`, `EnotsWolley.IsLocallyAdmissibleSupport`,
  `EnotsWolley.isLocallyAdmissibleSupport_def`, `EnotsWolley.isLocallyAdmissibleSupport_iff`.
- Global rank-capped Enots--Wolley sequences, admissible prefixes, and continuation criterion:
  `EnotsWolley.IsRankCappedEnotsWolleySeq`, `EnotsWolley.isRankCappedEnotsWolleySeq_def`,
  `EnotsWolley.isRankCappedEnotsWolleySeq_iff`,
  `EnotsWolley.not_coprime_iff_inter_primeFactors_nonempty`,
  `EnotsWolley.coprime_iff_disjoint_primeFactors`,
  `EnotsWolley.IsRankCappedEnotsWolleySeq.pos`,
  `EnotsWolley.IsRankCappedEnotsWolleySeq.novelty`,
  `EnotsWolley.IsRankCappedEnotsWolleySeq.isLocallyAdmissibleSupport`,
  `EnotsWolley.IsAdmissiblePrefix`, `EnotsWolley.isAdmissiblePrefix_def`,
  `EnotsWolley.isAdmissiblePrefix_iff`, `EnotsWolley.IsAdmissiblePrefix.pos`,
  `EnotsWolley.AdmitsInfiniteContinuation`, `EnotsWolley.admitsInfiniteContinuation_def`,
  `EnotsWolley.admitsInfiniteContinuation_iff`,
  `EnotsWolley.admitsInfiniteContinuation_concat_iff`.
- Constructive greedy sequence, lexicographic minimality, and initial evaluations:
  `EnotsWolley.enotsWolleyCapped`, `EnotsWolley.IsLocallyAdmissibleAt`,
  `EnotsWolley.isLocallyAdmissibleAt_def`, `EnotsWolley.isLocallyAdmissibleAt_iff`,
  `EnotsWolley.IsCandidateAt`, `EnotsWolley.isCandidateAt_def`, `EnotsWolley.isCandidateAt_iff`,
  `EnotsWolley.enotsWolleyCapped_zero`, `EnotsWolley.enotsWolleyCapped_one`,
  `EnotsWolley.enotsWolleyCapped_isCandidateAt`,
  `EnotsWolley.enotsWolleyCapped_le_of_isCandidateAt`,
  `EnotsWolley.exists_lt_eq_of_lt_enotsWolleyCapped`, `EnotsWolley.enotsWolleyCapped_pos`,
  `EnotsWolley.enotsWolleyCapped_mem_allowedRankSet`,
  `EnotsWolley.isLocallyAdmissibleAt_enotsWolleyCapped`,
  `EnotsWolley.primeFactors_enotsWolleyCapped_card_le`,
  `EnotsWolley.disjoint_primeFactors_enotsWolleyCapped_add_two`,
  `EnotsWolley.injective_enotsWolleyCapped`,
  `EnotsWolley.isRankCappedEnotsWolleySeq_enotsWolleyCapped`,
  `EnotsWolley.enotsWolleyCapped_lex_lt_of_ne`,
  `EnotsWolley.eq_enotsWolleyCapped_iff_lex_earliest`,
  `EnotsWolley.enotsWolleyCapped_two`, `EnotsWolley.enotsWolleyCapped_three`,
  `EnotsWolley.enotsWolleyCapped_four`, `EnotsWolley.enotsWolleyCapped_five`.

## Source correspondence

- `00-introduction.tex`:
  initial sequence terms (`line 27`) and rank-capped lexicographically earliest formulation
  (`lines 48–55`).
- `01-dynamics.tex` (`\label{sec:dynamics}`, `lines 4–95`):
  allowed rank set $\mathcal{A}_K$, local admissibility conditions
  `\eqref{eq:retention}`--`\eqref{eq:novelty}`, exact-support queue $\mathcal{Q}_S$,
  continuation criterion (`continuationlemma`), and greedy construction.

## Formalization Notes

None.
-/

@[expose] public section

namespace EnotsWolley

/-! ### Helper arithmetic lemmas -/

private lemma primeFactors_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (p * q).primeFactors = {p, q} := by
  rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors,
    Finset.singleton_union]

private lemma not_coprime_of_prime_dvd {p a b : ℕ} (hp : p.Prime) (hpa : p ∣ a) (hpb : p ∣ b) :
    ¬ Nat.Coprime a b := by
  intro hcop
  have h1 : p ∣ 1 := hcop ▸ Nat.dvd_gcd hpa hpb
  exact hp.ne_one (Nat.dvd_one.mp h1)

/-! ### Allowed ranks, supports, and exact-support queues -/

/-- Set of positive integers with between `2` and `K` distinct prime divisors (`\mathcal{A}_K`). -/
def allowedRankSet (K : ℕ) : Set ℕ :=
  {m : ℕ | 1 ≤ m ∧ 2 ≤ ArithmeticFunction.cardDistinctFactors m ∧
    ArithmeticFunction.cardDistinctFactors m ≤ K}

/-- Definitional expansion of `allowedRankSet`. -/
theorem allowedRankSet_def (K : ℕ) :
    allowedRankSet K =
      {m : ℕ | 1 ≤ m ∧ 2 ≤ ArithmeticFunction.cardDistinctFactors m ∧
        ArithmeticFunction.cardDistinctFactors m ≤ K} :=
  rfl

/-- Membership characterization for `allowedRankSet K`. -/
@[simp, grind =]
theorem mem_allowedRankSet {K m : ℕ} :
    m ∈ allowedRankSet K ↔
      1 ≤ m ∧ 2 ≤ ArithmeticFunction.cardDistinctFactors m ∧
        ArithmeticFunction.cardDistinctFactors m ≤ K :=
  Iff.rfl

private lemma mul_primes_mem_allowedRankSet {K p q : ℕ} (hK : 2 ≤ K) (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) : p * q ∈ allowedRankSet K := by
  refine ⟨Nat.mul_pos hp.pos hq.pos, ?_, ?_⟩ <;>
    simp [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
      primeFactors_mul_primes hp hq, hpq, hK]

/-- Predicate expressing that `S` is a finite set of primes of cardinality between `2` and `K`. -/
def IsAllowedSupport (K : ℕ) (S : Finset ℕ) : Prop :=
  (∀ p ∈ S, p.Prime) ∧ 2 ≤ S.card ∧ S.card ≤ K

/-- Definitional expansion of `IsAllowedSupport`. -/
theorem isAllowedSupport_def (K : ℕ) (S : Finset ℕ) :
    IsAllowedSupport K S = ((∀ p ∈ S, p.Prime) ∧ 2 ≤ S.card ∧ S.card ≤ K) :=
  rfl

/-- Characterization of `IsAllowedSupport`. -/
@[simp, grind =]
theorem isAllowedSupport_iff {K : ℕ} {S : Finset ℕ} :
    IsAllowedSupport K S ↔ (∀ p ∈ S, p.Prime) ∧ 2 ≤ S.card ∧ S.card ≤ K :=
  Iff.rfl

/-- The prime-factor support of any element of `allowedRankSet K` is an allowed support. -/
theorem isAllowedSupport_primeFactors_of_mem_allowedRankSet {K m : ℕ}
    (hm : m ∈ allowedRankSet K) : IsAllowedSupport K m.primeFactors := by
  rcases mem_allowedRankSet.mp hm with ⟨_, h2, hK⟩
  rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors] at h2 hK
  exact ⟨fun _ hp ↦ Nat.prime_of_mem_primeFactors hp, h2, hK⟩

/-- Set of positive integers having exact prime-factor support `S` (`\mathcal{Q}_S`). -/
def exactSupportQueue (S : Finset ℕ) : Set ℕ :=
  {m : ℕ | 1 ≤ m ∧ m.primeFactors = S}

/-- Definitional expansion of `exactSupportQueue`. -/
theorem exactSupportQueue_def (S : Finset ℕ) :
    exactSupportQueue S = {m : ℕ | 1 ≤ m ∧ m.primeFactors = S} :=
  rfl

/-- Membership characterization for `exactSupportQueue S`. -/
@[simp, grind =]
theorem mem_exactSupportQueue {S : Finset ℕ} {m : ℕ} :
    m ∈ exactSupportQueue S ↔ 1 ≤ m ∧ m.primeFactors = S :=
  Iff.rfl

/-- Every member of `exactSupportQueue S` lies in `allowedRankSet K` when `S` is allowed. -/
theorem exactSupportQueue_subset_allowedRankSet {K : ℕ} {S : Finset ℕ}
    (hS : IsAllowedSupport K S) : exactSupportQueue S ⊆ allowedRankSet K := by
  intro m hm
  rcases mem_exactSupportQueue.mp hm with ⟨hm1, hsupp⟩
  rcases isAllowedSupport_iff.mp hS with ⟨_, h2, hK⟩
  rw [mem_allowedRankSet, ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, hsupp]
  exact ⟨hm1, h2, hK⟩

/-- Any nonempty finite set of primes has an infinite exact-support queue. -/
theorem infinite_exactSupportQueue {S : Finset ℕ} (hSne : S.Nonempty)
    (hSp : ∀ p ∈ S, p.Prime) : (exactSupportQueue S).Infinite := by
  rcases hSne with ⟨p₀, hp₀⟩
  have hp₀_prime : p₀.Prime := hSp p₀ hp₀
  let P : ℕ := ∏ p ∈ S, p
  have hP_pos : 0 < P := Finset.prod_pos fun p hp ↦ (hSp p hp).pos
  have hP_supp : P.primeFactors = S := Nat.primeFactors_prod hSp
  let g : ℕ → ℕ := fun k ↦ P * p₀ ^ k
  have hg_inj : Function.Injective g := by
    intro k₁ k₂ hk
    have hpow : p₀ ^ k₁ = p₀ ^ k₂ := Nat.mul_left_cancel hP_pos hk
    exact Nat.pow_right_injective hp₀_prime.two_le hpow
  refine (Set.infinite_range_of_injective hg_inj).mono ?_
  rintro _ ⟨k, rfl⟩
  refine mem_exactSupportQueue.mpr ⟨Nat.mul_pos hP_pos (pow_pos hp₀_prime.pos k), ?_⟩
  rw [Nat.primeFactors_mul hP_pos.ne' (pow_ne_zero k hp₀_prime.ne_zero), hP_supp]
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [Nat.primeFactors_prime_pow hk hp₀_prime]
    exact Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hp₀)

/-- Local admissibility of support `S` relative to predecessor support `prevSupp` and two-back
support `twoBackSupp`: allowed rank-`K` support, retention, lag-two disjointness, and novelty. -/
def IsLocallyAdmissibleSupport (K : ℕ) (prevSupp twoBackSupp S : Finset ℕ) : Prop :=
  IsAllowedSupport K S ∧ (S ∩ prevSupp).Nonempty ∧ Disjoint S twoBackSupp ∧
    (S \ prevSupp).Nonempty

/-- Definitional expansion of `IsLocallyAdmissibleSupport`. -/
theorem isLocallyAdmissibleSupport_def (K : ℕ) (prevSupp twoBackSupp S : Finset ℕ) :
    IsLocallyAdmissibleSupport K prevSupp twoBackSupp S =
      (IsAllowedSupport K S ∧ (S ∩ prevSupp).Nonempty ∧ Disjoint S twoBackSupp ∧
        (S \ prevSupp).Nonempty) :=
  rfl

/-- Characterization of `IsLocallyAdmissibleSupport`. -/
@[simp, grind =]
theorem isLocallyAdmissibleSupport_iff {K : ℕ} {prevSupp twoBackSupp S : Finset ℕ} :
    IsLocallyAdmissibleSupport K prevSupp twoBackSupp S ↔
      IsAllowedSupport K S ∧ (S ∩ prevSupp).Nonempty ∧ Disjoint S twoBackSupp ∧
        (S \ prevSupp).Nonempty :=
  Iff.rfl

/-! ### Global rank-capped Enots--Wolley sequences, admissible prefixes, and continuation -/

/-- Predicate expressing that `f : ℕ → ℕ` is an infinite rank-capped Enots--Wolley sequence
starting at `1, 2`, injective, with terms after `1` in `allowedRankSet K` satisfying retention and
lag-two coprimality. -/
def IsRankCappedEnotsWolleySeq (K : ℕ) (f : ℕ → ℕ) : Prop :=
  f 0 = 1 ∧ f 1 = 2 ∧ Function.Injective f ∧
    ∀ n, 2 ≤ n → f n ∈ allowedRankSet K ∧ ¬ Nat.Coprime (f n) (f (n - 1)) ∧
      Nat.Coprime (f n) (f (n - 2))

/-- Definitional expansion of `IsRankCappedEnotsWolleySeq`. -/
theorem isRankCappedEnotsWolleySeq_def (K : ℕ) (f : ℕ → ℕ) :
    IsRankCappedEnotsWolleySeq K f =
      (f 0 = 1 ∧ f 1 = 2 ∧ Function.Injective f ∧
        ∀ n, 2 ≤ n → f n ∈ allowedRankSet K ∧ ¬ Nat.Coprime (f n) (f (n - 1)) ∧
          Nat.Coprime (f n) (f (n - 2))) :=
  rfl

/-- Characterization of `IsRankCappedEnotsWolleySeq`. -/
@[simp, grind =]
theorem isRankCappedEnotsWolleySeq_iff {K : ℕ} {f : ℕ → ℕ} :
    IsRankCappedEnotsWolleySeq K f ↔
      f 0 = 1 ∧ f 1 = 2 ∧ Function.Injective f ∧
        ∀ n, 2 ≤ n → f n ∈ allowedRankSet K ∧ ¬ Nat.Coprime (f n) (f (n - 1)) ∧
          Nat.Coprime (f n) (f (n - 2)) :=
  Iff.rfl

/-- Two positive integers fail to be coprime if and only if their prime factorizations meet. -/
theorem not_coprime_iff_inter_primeFactors_nonempty {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ¬ Nat.Coprime a b ↔ (a.primeFactors ∩ b.primeFactors).Nonempty := by
  rw [← Nat.disjoint_primeFactors ha.ne' hb.ne', Finset.not_disjoint_iff_nonempty_inter]

/-- Two positive integers are coprime if and only if their prime factorizations are disjoint. -/
theorem coprime_iff_disjoint_primeFactors {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Nat.Coprime a b ↔ Disjoint a.primeFactors b.primeFactors :=
  (Nat.disjoint_primeFactors ha.ne' hb.ne').symm

/-- Every term of a rank-capped Enots--Wolley sequence is positive. -/
theorem IsRankCappedEnotsWolleySeq.pos {K : ℕ} {f : ℕ → ℕ}
    (hf : IsRankCappedEnotsWolleySeq K f) (n : ℕ) : 0 < f n := by
  rcases hf with ⟨h0, h1, _, hstep⟩
  match n with
  | 0 => simp [h0]
  | 1 => simp [h1]
  | n + 2 => exact (mem_allowedRankSet.mp (hstep (n + 2) (by omega)).1).1

/-- Every term after the initial pair in a rank-capped Enots--Wolley sequence automatically
introduces a prime factor absent from its predecessor. -/
theorem IsRankCappedEnotsWolleySeq.novelty {K : ℕ} {f : ℕ → ℕ}
    (hf : IsRankCappedEnotsWolleySeq K f) {n : ℕ} (hn : 2 ≤ n) :
    ((f n).primeFactors \ (f (n - 1)).primeFactors).Nonempty := by
  have hnext := hf.2.2.2 (n + 1) (by omega)
  have hret_ne : ¬ Nat.Coprime (f (n + 1)) (f n) := by simpa using hnext.2.1
  have hcop_prev : Nat.Coprime (f (n + 1)) (f (n - 1)) := by
    simpa [show n + 1 - 2 = n - 1 by omega] using hnext.2.2
  have hinter : ((f (n + 1)).primeFactors ∩ (f n).primeFactors).Nonempty :=
    (not_coprime_iff_inter_primeFactors_nonempty (hf.pos (n + 1)) (hf.pos n)).mp hret_ne
  rcases hinter with ⟨p, hp⟩
  rw [Finset.mem_inter] at hp
  refine ⟨p, Finset.mem_sdiff.mpr ⟨hp.2, ?_⟩⟩
  intro hmem
  have hdisj : Disjoint (f (n + 1)).primeFactors (f (n - 1)).primeFactors :=
    (coprime_iff_disjoint_primeFactors (hf.pos (n + 1)) (hf.pos (n - 1))).mp hcop_prev
  exact Finset.disjoint_left.mp hdisj hp.1 hmem

/-- Every term after the initial pair in a rank-capped Enots--Wolley sequence has locally
admissible prime support. -/
theorem IsRankCappedEnotsWolleySeq.isLocallyAdmissibleSupport {K : ℕ} {f : ℕ → ℕ}
    (hf : IsRankCappedEnotsWolleySeq K f) {n : ℕ} (hn : 2 ≤ n) :
    IsLocallyAdmissibleSupport K (f (n - 1)).primeFactors (f (n - 2)).primeFactors
      (f n).primeFactors := by
  have hstep := hf.2.2.2 n hn
  refine ⟨isAllowedSupport_primeFactors_of_mem_allowedRankSet hstep.1, ?_, ?_, hf.novelty hn⟩
  · exact (not_coprime_iff_inter_primeFactors_nonempty (hf.pos n) (hf.pos (n - 1))).mp hstep.2.1
  · exact (coprime_iff_disjoint_primeFactors (hf.pos n) (hf.pos (n - 2))).mp hstep.2.2

/-- Predicate expressing that `p : List ℕ` is a finite admissible prefix of length at least `2`
for the rank-`K` Enots--Wolley rules. -/
def IsAdmissiblePrefix (K : ℕ) (p : List ℕ) : Prop :=
  2 ≤ p.length ∧ p[0]? = some 1 ∧ p[1]? = some 2 ∧ p.Nodup ∧
    ∀ i (hi : i < p.length), 2 ≤ i →
      p[i] ∈ allowedRankSet K ∧ ¬ Nat.Coprime p[i] p[i - 1] ∧ Nat.Coprime p[i] p[i - 2]

/-- Definitional expansion of `IsAdmissiblePrefix`. -/
theorem isAdmissiblePrefix_def (K : ℕ) (p : List ℕ) :
    IsAdmissiblePrefix K p =
      (2 ≤ p.length ∧ p[0]? = some 1 ∧ p[1]? = some 2 ∧ p.Nodup ∧
        ∀ i (hi : i < p.length), 2 ≤ i →
          p[i] ∈ allowedRankSet K ∧ ¬ Nat.Coprime p[i] p[i - 1] ∧ Nat.Coprime p[i] p[i - 2]) :=
  rfl

/-- Characterization of `IsAdmissiblePrefix`. -/
@[simp, grind =]
theorem isAdmissiblePrefix_iff {K : ℕ} {p : List ℕ} :
    IsAdmissiblePrefix K p ↔
      2 ≤ p.length ∧ p[0]? = some 1 ∧ p[1]? = some 2 ∧ p.Nodup ∧
        ∀ i (hi : i < p.length), 2 ≤ i →
          p[i] ∈ allowedRankSet K ∧ ¬ Nat.Coprime p[i] p[i - 1] ∧ Nat.Coprime p[i] p[i - 2] :=
  Iff.rfl

/-- Every entry of an admissible prefix is positive. -/
theorem IsAdmissiblePrefix.pos {K : ℕ} {p : List ℕ} (hp : IsAdmissiblePrefix K p)
    {i : ℕ} (hi : i < p.length) : 0 < p[i] := by
  rcases isAdmissiblePrefix_iff.mp hp with ⟨_, h0, h1, _, hstep⟩
  match i with
  | 0 =>
    rw [List.getElem?_eq_getElem hi] at h0
    injection h0 with h0'
    omega
  | 1 =>
    rw [List.getElem?_eq_getElem hi] at h1
    injection h1 with h1'
    omega
  | i + 2 => exact (mem_allowedRankSet.mp (hstep (i + 2) hi (by omega)).1).1

/-- Predicate expressing that a finite list `p` extends to an infinite rank-capped Enots--Wolley
sequence. -/
def AdmitsInfiniteContinuation (K : ℕ) (p : List ℕ) : Prop :=
  ∃ f : ℕ → ℕ, IsRankCappedEnotsWolleySeq K f ∧ ∀ i (hi : i < p.length), f i = p[i]

/-- Definitional expansion of `AdmitsInfiniteContinuation`. -/
theorem admitsInfiniteContinuation_def (K : ℕ) (p : List ℕ) :
    AdmitsInfiniteContinuation K p =
      (∃ f : ℕ → ℕ, IsRankCappedEnotsWolleySeq K f ∧ ∀ i (hi : i < p.length), f i = p[i]) :=
  rfl

/-- Characterization of `AdmitsInfiniteContinuation`. -/
@[simp, grind =]
theorem admitsInfiniteContinuation_iff {K : ℕ} {p : List ℕ} :
    AdmitsInfiniteContinuation K p ↔
      ∃ f : ℕ → ℕ, IsRankCappedEnotsWolleySeq K f ∧ ∀ i (hi : i < p.length), f i = p[i] :=
  Iff.rfl

private lemma lt_foldr_max_add_one {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x < l.foldr max 0 + 1 := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    rcases List.mem_cons.mp hx with rfl | hxt
    · simp only [List.foldr_cons]; omega
    · have := ih hxt
      simp only [List.foldr_cons]
      omega

private noncomputable def nextPrimeAbove (m : ℕ) : ℕ :=
  Classical.choose (Nat.exists_infinite_primes (m + 1))

private lemma lt_nextPrimeAbove (m : ℕ) : m < nextPrimeAbove m :=
  Nat.lt_of_succ_le (Classical.choose_spec (Nat.exists_infinite_primes (m + 1))).1

private lemma prime_nextPrimeAbove (m : ℕ) : (nextPrimeAbove m).Prime :=
  (Classical.choose_spec (Nat.exists_infinite_primes (m + 1))).2

private noncomputable def freshPrimeChain (M : ℕ) : ℕ → ℕ
  | 0 => nextPrimeAbove M
  | k + 1 => nextPrimeAbove (freshPrimeChain M k)

private lemma prime_freshPrimeChain (M k : ℕ) : (freshPrimeChain M k).Prime := by
  cases k with
  | zero => exact prime_nextPrimeAbove M
  | succ k => exact prime_nextPrimeAbove (freshPrimeChain M k)

private lemma strictMono_freshPrimeChain (M : ℕ) : StrictMono (freshPrimeChain M) :=
  strictMono_nat_of_lt_succ fun k ↦ lt_nextPrimeAbove (freshPrimeChain M k)

private lemma lt_freshPrimeChain (M k : ℕ) : M < freshPrimeChain M k := by
  induction k with
  | zero => exact lt_nextPrimeAbove M
  | succ k ih => exact ih.trans (lt_nextPrimeAbove (freshPrimeChain M k))

private noncomputable def continuationTail (r M : ℕ) : ℕ → ℕ
  | 0 => r * freshPrimeChain M 0
  | k + 1 => freshPrimeChain M k * freshPrimeChain M (k + 1)

private lemma continuation_tail_coprime {M r : ℕ} (hr_prime : r.Prime) (hr_M : r < M)
    {k j : ℕ} (hkj : k < j) :
    (freshPrimeChain M j).Coprime (continuationTail r M k) := by
  cases k with
  | zero =>
    refine Nat.Coprime.mul_right ?_ ?_
    · rw [(prime_freshPrimeChain M j).coprime_iff_not_dvd]
      exact Nat.not_dvd_of_pos_of_lt hr_prime.pos (hr_M.trans (lt_freshPrimeChain M j))
    · exact (Nat.coprime_primes (prime_freshPrimeChain M j) (prime_freshPrimeChain M 0)).mpr
        (strictMono_freshPrimeChain M hkj).ne'
  | succ k' =>
    refine Nat.Coprime.mul_right ?_ ?_
    · exact (Nat.coprime_primes (prime_freshPrimeChain M j) (prime_freshPrimeChain M k')).mpr
        (strictMono_freshPrimeChain M (show k' < j by omega)).ne'
    · exact (Nat.coprime_primes (prime_freshPrimeChain M j)
        (prime_freshPrimeChain M (k' + 1))).mpr (strictMono_freshPrimeChain M hkj).ne'

private lemma exists_infinite_continuation_of_novelty {K : ℕ} (hK : 2 ≤ K) {p : List ℕ}
    (hp : IsAdmissiblePrefix K p) {b : ℕ} (hb_unused : b ∉ p) (hb_mem : b ∈ allowedRankSet K)
    (hb_ret : ¬ Nat.Coprime b (p.getLast (List.ne_nil_of_length_pos (by have := hp.1; omega))))
    (hb_lag : Nat.Coprime b (p[p.length - 2]'(by have := hp.1; omega)))
    (hnov : (b.primeFactors \
      (p.getLast (List.ne_nil_of_length_pos (by have := hp.1; omega))).primeFactors).Nonempty) :
    AdmitsInfiniteContinuation K (p ++ [b]) := by
  have hplen : 2 ≤ p.length := hp.1
  have hp_ne : p ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlast_eq : p.getLast hp_ne = p[p.length - 1] := List.getLast_eq_getElem hp_ne
  rcases hnov with ⟨r, hr⟩
  rw [Finset.mem_sdiff] at hr
  rcases hr with ⟨hr_b, hr_last⟩
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_b
  have hr_dvd : r ∣ b := Nat.dvd_of_mem_primeFactors hr_b
  let q : List ℕ := p ++ [b]
  have hq_len : q.length = p.length + 1 := by simp [q]
  have hq_nodup : q.Nodup := List.nodup_append.mpr ⟨hp.2.2.2.1, List.nodup_singleton b,
    fun x hx y hy hxy ↦ hb_unused (by simp only [List.mem_singleton] at hy; rwa [hxy, hy] at hx)⟩
  let M : ℕ := q.foldr max 0 + 1
  have hlt_M : ∀ x ∈ q, x < M := fun x hx ↦ lt_foldr_max_add_one hx
  have hb_in_q : b ∈ q := by simp [q]
  have hr_M : r < M := lt_of_le_of_lt (Nat.le_of_mem_primeFactors hr_b) (hlt_M b hb_in_q)
  let Q := freshPrimeChain M
  let tail := continuationTail r M
  have htail_strictMono : StrictMono tail := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    cases k with
    | zero =>
      change r * Q 0 < Q 0 * Q 1
      calc r * Q 0 < Q 1 * Q 0 :=
            Nat.mul_lt_mul_of_pos_right (hr_M.trans (lt_freshPrimeChain M 1))
              (prime_freshPrimeChain M 0).pos
        _ = Q 0 * Q 1 := Nat.mul_comm _ _
    | succ k =>
      change Q k * Q (k + 1) < Q (k + 1) * Q (k + 2)
      calc Q k * Q (k + 1) < Q (k + 2) * Q (k + 1) :=
            Nat.mul_lt_mul_of_pos_right (strictMono_freshPrimeChain M (show k < k + 2 by omega))
              (prime_freshPrimeChain M (k + 1)).pos
        _ = Q (k + 1) * Q (k + 2) := Nat.mul_comm _ _
  have hM_lt_tail : ∀ k, M < tail k
    | 0 => lt_of_lt_of_le (lt_freshPrimeChain M 0) (Nat.le_mul_of_pos_left (Q 0) hr_prime.pos)
    | k + 1 => lt_of_lt_of_le (lt_freshPrimeChain M k)
        (Nat.le_mul_of_pos_right (Q k) (prime_freshPrimeChain M (k + 1)).pos)
  let f : ℕ → ℕ := fun i ↦ if hi : i < q.length then q[i] else tail (i - q.length)
  have hf_lt : ∀ i (hi : i < q.length), f i = q[i] := fun i hi ↦ by dsimp only [f]; split_ifs; rfl
  have hf_ge : ∀ k, f (q.length + k) = tail k := fun k ↦ by
    dsimp only [f]
    split_ifs with h
    · omega
    · simp
  refine ⟨f, ⟨?_, ?_, ?_, ?_⟩, fun i hi ↦ hf_lt i hi⟩
  · have hp0 : p[0]? = some 1 := hp.2.1
    rw [List.getElem?_eq_getElem (by omega : 0 < p.length)] at hp0
    rw [hf_lt 0 (by omega)]
    simpa [q, List.getElem_append_left (by omega : 0 < p.length)] using Option.some.inj hp0
  · have hp1 : p[1]? = some 2 := hp.2.2.1
    rw [List.getElem?_eq_getElem (by omega : 1 < p.length)] at hp1
    rw [hf_lt 1 (by omega)]
    simpa [q, List.getElem_append_left (by omega : 1 < p.length)] using Option.some.inj hp1
  · intro i j hij
    by_cases hi : i < q.length <;> by_cases hj : j < q.length
    · rw [hf_lt i hi, hf_lt j hj] at hij; exact hq_nodup.getElem_inj_iff.mp hij
    · obtain ⟨k, rfl⟩ : ∃ k, j = q.length + k := ⟨j - q.length, by omega⟩
      rw [hf_lt i hi, hf_ge k] at hij
      have h1 : q[i] < M := hlt_M _ (List.getElem_mem hi)
      have h2 : M < tail k := hM_lt_tail k; omega
    · obtain ⟨k, rfl⟩ : ∃ k, i = q.length + k := ⟨i - q.length, by omega⟩
      rw [hf_ge k, hf_lt j hj] at hij
      have h1 : q[j] < M := hlt_M _ (List.getElem_mem hj)
      have h2 : M < tail k := hM_lt_tail k; omega
    · obtain ⟨ki, rfl⟩ : ∃ ki, i = q.length + ki := ⟨i - q.length, by omega⟩
      obtain ⟨kj, rfl⟩ : ∃ kj, j = q.length + kj := ⟨j - q.length, by omega⟩
      rw [hf_ge ki, hf_ge kj] at hij; rw [htail_strictMono.injective hij]
  · intro i hi2
    by_cases hi_p : i < p.length
    · rw [hf_lt i (by omega), hf_lt (i - 1) (by omega), hf_lt (i - 2) (by omega)]
      simpa only [q, List.getElem_append_left hi_p,
        List.getElem_append_left (by omega : i - 1 < p.length),
        List.getElem_append_left (by omega : i - 2 < p.length)] using hp.2.2.2.2 i hi_p hi2
    · by_cases hi_eq_p : i = p.length
      · subst hi_eq_p
        rw [hf_lt p.length (by omega), hf_lt (p.length - 1) (by omega),
          hf_lt (p.length - 2) (by omega)]
        simp only [q, List.getElem_append_right, le_refl, Nat.sub_self, List.getElem_cons_zero,
          List.getElem_append_left (by omega : p.length - 1 < p.length), ← hlast_eq,
          List.getElem_append_left (by omega : p.length - 2 < p.length)]
        exact ⟨hb_mem, hb_ret, hb_lag⟩
      · by_cases hi_eq_q : i = q.length
        · subst hi_eq_q
          rw [show f q.length = r * Q 0 by simpa [tail, continuationTail] using hf_ge 0,
            hf_lt (q.length - 1) (by omega), hf_lt (q.length - 2) (by omega)]
          simp only [q, hq_len, Nat.add_sub_cancel, List.getElem_append_right, le_refl,
            Nat.sub_self, List.getElem_cons_zero, show p.length + 1 - 2 = p.length - 1 by omega,
            List.getElem_append_left (by omega : p.length - 1 < p.length), ← hlast_eq]
          refine ⟨mul_primes_mem_allowedRankSet hK hr_prime (prime_freshPrimeChain M 0)
            (hr_M.trans (lt_freshPrimeChain M 0)).ne,
            not_coprime_of_prime_dvd hr_prime (dvd_mul_right r (Q 0)) hr_dvd, ?_⟩
          have hlast_pos : 0 < p.getLast hp_ne := by rw [hlast_eq]; exact hp.pos (by omega)
          refine Nat.Coprime.mul_left ?_ ?_
          · rw [hr_prime.coprime_iff_not_dvd]
            exact fun hdvd ↦ hr_last (Nat.mem_primeFactors.mpr ⟨hr_prime, hdvd, hlast_pos.ne'⟩)
          · rw [(prime_freshPrimeChain M 0).coprime_iff_not_dvd]
            have hmem_q : p.getLast hp_ne ∈ q := by
              rw [hlast_eq]
              exact List.mem_append_left [b] (List.getElem_mem (by omega : p.length - 1 < p.length))
            exact Nat.not_dvd_of_pos_of_lt hlast_pos
              ((hlt_M _ hmem_q).trans (lt_freshPrimeChain M 0))
        · by_cases hi_eq_q1 : i = q.length + 1
          · subst hi_eq_q1
            rw [show f (q.length + 1) = Q 0 * Q 1 by simpa [tail, continuationTail] using hf_ge 1,
              show f (q.length + 1 - 1) = r * Q 0 by
                rw [show q.length + 1 - 1 = q.length + 0 by omega]
                simpa [tail, continuationTail] using hf_ge 0,
              hf_lt (q.length + 1 - 2) (by omega)]
            simp only [q, hq_len, show p.length + 1 + 1 - 2 = p.length by omega,
              List.getElem_append_right, le_refl, Nat.sub_self, List.getElem_cons_zero]
            refine ⟨mul_primes_mem_allowedRankSet hK (prime_freshPrimeChain M 0)
              (prime_freshPrimeChain M 1) (strictMono_freshPrimeChain M (show 0 < 1 by omega)).ne,
              not_coprime_of_prime_dvd (prime_freshPrimeChain M 0)
                (dvd_mul_right (Q 0) (Q 1)) (dvd_mul_left (Q 0) r), ?_⟩
            have hb_pos : 0 < b := (mem_allowedRankSet.mp hb_mem).1
            refine Nat.Coprime.mul_left ?_ ?_
            · rw [(prime_freshPrimeChain M 0).coprime_iff_not_dvd]
              exact Nat.not_dvd_of_pos_of_lt hb_pos
                ((hlt_M b hb_in_q).trans (lt_freshPrimeChain M 0))
            · rw [(prime_freshPrimeChain M 1).coprime_iff_not_dvd]
              exact Nat.not_dvd_of_pos_of_lt hb_pos
                ((hlt_M b hb_in_q).trans (lt_freshPrimeChain M 1))
          · obtain ⟨k, rfl⟩ : ∃ k, i = q.length + (k + 2) := ⟨i - q.length - 2, by omega⟩
            rw [show f (q.length + (k + 2)) = Q (k + 1) * Q (k + 2) by
                simpa [tail, continuationTail] using hf_ge (k + 2),
              show f (q.length + (k + 2) - 1) = Q k * Q (k + 1) by
                rw [show q.length + (k + 2) - 1 = q.length + (k + 1) by omega]
                simpa [tail, continuationTail] using hf_ge (k + 1),
              show f (q.length + (k + 2) - 2) = tail k by
                rw [show q.length + (k + 2) - 2 = q.length + k by omega]; exact hf_ge k]
            refine ⟨mul_primes_mem_allowedRankSet hK (prime_freshPrimeChain M (k + 1))
              (prime_freshPrimeChain M (k + 2))
              (strictMono_freshPrimeChain M (show k + 1 < k + 2 by omega)).ne,
              not_coprime_of_prime_dvd (prime_freshPrimeChain M (k + 1))
                (dvd_mul_right (Q (k + 1)) (Q (k + 2))) (dvd_mul_left (Q (k + 1)) (Q k)), ?_⟩
            exact Nat.Coprime.mul_left
              (continuation_tail_coprime hr_prime hr_M (by omega))
              (continuation_tail_coprime hr_prime hr_M (by omega))

/-- Infinite continuation criterion: for `K ≥ 2`, extending an admissible prefix `p` by an unused
term `b ∈ allowedRankSet K` that satisfies retention with `p.getLast` and lag-two coprimality with
`p[p.length - 2]` admits an infinite continuation if and only if `b` introduces a prime factor
absent from `p.getLast`. -/
theorem admitsInfiniteContinuation_concat_iff {K : ℕ} (hK : 2 ≤ K) {p : List ℕ}
    (hp : IsAdmissiblePrefix K p) {b : ℕ} (hb_unused : b ∉ p)
    (hb_mem : b ∈ allowedRankSet K)
    (hb_ret : ¬ Nat.Coprime b (p.getLast (List.ne_nil_of_length_pos (by have := hp.1; omega))))
    (hb_lag : Nat.Coprime b (p[p.length - 2]'(by have := hp.1; omega))) :
    AdmitsInfiniteContinuation K (p ++ [b]) ↔
      (b.primeFactors \
        (p.getLast (List.ne_nil_of_length_pos (by have := hp.1; omega))).primeFactors).Nonempty :=
  by
  have hplen : 2 ≤ p.length := hp.1
  have hp_ne : p ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlast_eq : p.getLast hp_ne = p[p.length - 1] := List.getLast_eq_getElem hp_ne
  constructor
  · rintro ⟨f, hf, hpref⟩
    have hnov := hf.novelty hplen
    have hfn : f p.length = b := by
      have hi : p.length < (p ++ [b]).length := by simp
      simpa [List.getElem_append_right] using hpref p.length hi
    have hfn1 : f (p.length - 1) = p.getLast hp_ne := by
      have hi : p.length - 1 < (p ++ [b]).length := by simp
      have h1 : f (p.length - 1) = (p ++ [b])[p.length - 1] := hpref (p.length - 1) hi
      rw [List.getElem_append_left (by omega : p.length - 1 < p.length)] at h1
      exact h1.trans hlast_eq.symm
    rwa [hfn, hfn1] at hnov
  · exact exists_infinite_continuation_of_novelty hK hp hb_unused hb_mem hb_ret hb_lag

end EnotsWolley
end

/-! ### Constructive local greedy sequence -/

public section

namespace EnotsWolley

private def IsGreedyPrefix (K n : ℕ) (a : ℕ → ℕ) : Prop :=
  (0 < n → a 0 = 1) ∧
  (1 < n → a 1 = 2) ∧
  ∀ i, 2 ≤ i → i < n →
    IsLeast {m : ℕ | (∀ j < i, a j ≠ m) ∧ m ∈ allowedRankSet K ∧
      IsLocallyAdmissibleSupport K (a (i - 1)).primeFactors (a (i - 2)).primeFactors
        m.primeFactors} (a i)

private lemma isGreedyStepSet_eq {K n : ℕ} (hn : 2 ≤ n) {a₁ a₂ : ℕ → ℕ}
    (heq : ∀ j < n, a₁ j = a₂ j) :
    {m : ℕ | (∀ j < n, a₁ j ≠ m) ∧ m ∈ allowedRankSet K ∧
      IsLocallyAdmissibleSupport K (a₁ (n - 1)).primeFactors (a₁ (n - 2)).primeFactors
        m.primeFactors} =
    {m : ℕ | (∀ j < n, a₂ j ≠ m) ∧ m ∈ allowedRankSet K ∧
      IsLocallyAdmissibleSupport K (a₂ (n - 1)).primeFactors (a₂ (n - 2)).primeFactors
        m.primeFactors} := by
  ext m
  have hfor : (∀ j < n, a₁ j ≠ m) ↔ (∀ j < n, a₂ j ≠ m) :=
    ⟨fun h j hj ↦ heq j hj ▸ h j hj, fun h j hj ↦ (heq j hj).symm ▸ h j hj⟩
  rw [heq (n - 1) (by omega), heq (n - 2) (by omega)]
  simp only [Set.mem_ofPred_eq, hfor]

private lemma isGreedyPrefix_unique {K n₁ n₂ : ℕ} {a₁ a₂ : ℕ → ℕ}
    (ha₁ : IsGreedyPrefix K n₁ a₁) (ha₂ : IsGreedyPrefix K n₂ a₂) :
    ∀ i, i < n₁ → i < n₂ → a₁ i = a₂ i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi₁ hi₂
    match i with
    | 0 => exact (ha₁.1 hi₁).trans (ha₂.1 hi₂).symm
    | 1 => exact (ha₁.2.1 hi₁).trans (ha₂.2.1 hi₂).symm
    | i + 2 =>
      have hl₁ := ha₁.2.2 (i + 2) (by omega) hi₁
      have hl₂ := ha₂.2.2 (i + 2) (by omega) hi₂
      rw [isGreedyStepSet_eq (by omega) fun j hj ↦ ih j hj (by omega) (by omega)] at hl₁
      exact hl₁.unique hl₂

private lemma exists_candidate_of_isGreedyPrefix {K n : ℕ} (hK : 2 ≤ K) (hn : 2 ≤ n)
    {a : ℕ → ℕ} (ha : IsGreedyPrefix K n a) :
    ∃ m : ℕ, (∀ j < n, a j ≠ m) ∧ m ∈ allowedRankSet K ∧
      IsLocallyAdmissibleSupport K (a (n - 1)).primeFactors (a (n - 2)).primeFactors
        m.primeFactors := by
  by_cases hn2 : n = 2
  · subst hn2
    have ha0 : a 0 = 1 := ha.1 (by omega)
    have ha1 : a 1 = 2 := ha.2.1 (by omega)
    have h6_mem : 6 ∈ allowedRankSet K := by
      simpa using mul_primes_mem_allowedRankSet hK Nat.prime_two Nat.prime_three (by omega)
    have h23 : (6 : ℕ).primeFactors = {2, 3} := by
      simpa using primeFactors_mul_primes Nat.prime_two Nat.prime_three
    refine ⟨6, ?_, h6_mem, ?_⟩
    · intro j hj
      match j with
      | 0 => simp [ha0]
      | 1 => simp [ha1]
      | j + 2 => omega
    · refine ⟨isAllowedSupport_primeFactors_of_mem_allowedRankSet h6_mem, ?_, ?_, ?_⟩
      · rw [ha1, h23, Nat.prime_two.primeFactors]; exact ⟨2, by simp⟩
      · rw [ha0, h23, Nat.primeFactors_one]; exact Finset.disjoint_empty_right _
      · rw [ha1, h23, Nat.prime_two.primeFactors]; exact ⟨3, by simp⟩
  · have hn3 : 3 ≤ n := by omega
    have hprev := ha.2.2 (n - 1) (by omega) (by omega)
    have hnov : ((a (n - 1)).primeFactors \ (a (n - 2)).primeFactors).Nonempty := by
      have hadm := hprev.1.2.2
      simp only [show n - 1 - 1 = n - 2 by omega] at hadm
      exact (isLocallyAdmissibleSupport_iff.mp hadm).2.2.2
    rcases hnov with ⟨r, hr⟩
    rw [Finset.mem_sdiff] at hr
    rcases hr with ⟨hr_prev, hr_two⟩
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_prev
    let M : ℕ := (Finset.range n).sup a + 1
    obtain ⟨Q, hQ_ge, hQ_prime⟩ := Nat.exists_infinite_primes (M + 1)
    have ha_lt_Q : ∀ j < n, a j < Q := fun j hj ↦ by
      have hle : a j ≤ (Finset.range n).sup a := Finset.le_sup (f := a) (Finset.mem_range.mpr hj)
      omega
    have hr_lt_Q : r < Q :=
      lt_of_le_of_lt (Nat.le_of_mem_primeFactors hr_prev) (ha_lt_Q (n - 1) (by omega))
    have hQ_not_mem : ∀ j < n, Q ∉ (a j).primeFactors := fun j hj hmem ↦ by
      have hle := Nat.le_of_mem_primeFactors hmem
      have hlt := ha_lt_Q j hj
      omega
    have hrQ_mem : r * Q ∈ allowedRankSet K :=
      mul_primes_mem_allowedRankSet hK hr_prime hQ_prime hr_lt_Q.ne
    have hrQ_supp : (r * Q).primeFactors = {r, Q} := primeFactors_mul_primes hr_prime hQ_prime
    refine ⟨r * Q, ?_, hrQ_mem, ?_⟩
    · intro j hj heq
      have hlt : a j < Q := ha_lt_Q j hj
      have hle : Q ≤ r * Q := Nat.le_mul_of_pos_left Q hr_prime.pos
      omega
    · refine ⟨isAllowedSupport_primeFactors_of_mem_allowedRankSet hrQ_mem, ?_, ?_, ?_⟩
      · rw [hrQ_supp]; exact ⟨r, Finset.mem_inter.mpr ⟨by simp, hr_prev⟩⟩
      · rw [hrQ_supp, Finset.disjoint_left]
        intro p hp hp2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact hr_two hp2
        · exact hQ_not_mem (n - 2) (by omega) hp2
      · rw [hrQ_supp]
        exact ⟨Q, Finset.mem_sdiff.mpr ⟨by simp, hQ_not_mem (n - 1) (by omega)⟩⟩

private noncomputable def greedyPrefix (K : ℕ) (hK : 2 ≤ K) :
    ∀ n : ℕ, { a : ℕ → ℕ // IsGreedyPrefix K n a }
  | 0 => ⟨fun _ ↦ 0, by simp [IsGreedyPrefix]⟩
  | 1 => ⟨fun _ ↦ 1, ⟨fun _ ↦ rfl, fun h ↦ by omega, fun i hi1 hi2 ↦ by omega⟩⟩
  | 2 => ⟨fun i ↦ if i = 0 then 1 else 2,
      ⟨fun _ ↦ by simp, fun _ ↦ by simp, fun i hi1 hi2 ↦ by omega⟩⟩
  | k + 3 =>
    let prev := greedyPrefix K hK (k + 2)
    let P : ℕ → Prop := fun m ↦
      (∀ j < k + 2, prev.1 j ≠ m) ∧ m ∈ allowedRankSet K ∧
        IsLocallyAdmissibleSupport K (prev.1 (k + 2 - 1)).primeFactors
          (prev.1 (k + 2 - 2)).primeFactors m.primeFactors
    let hex : ∃ m, P m := exists_candidate_of_isGreedyPrefix hK (by omega) prev.2
    let m : ℕ := @Nat.find P (Classical.decPred P) hex
    ⟨Function.update prev.1 (k + 2) m, by
      refine ⟨?_, ?_, ?_⟩
      · intro _
        rw [Function.update_of_ne (by omega)]
        exact prev.2.1 (by omega)
      · intro _
        rw [Function.update_of_ne (by omega)]
        exact prev.2.2.1 (by omega)
      · intro i hi2 hin
        rcases Nat.lt_succ_iff_lt_or_eq.mp hin with hi | rfl
        · have hupd : ∀ j < i, Function.update prev.1 (k + 2) m j = prev.1 j :=
            fun j hj ↦ Function.update_of_ne (by omega) _ _
          have hi_ne : i ≠ k + 2 := by omega
          rw [isGreedyStepSet_eq hi2 hupd, Function.update_of_ne hi_ne]
          exact prev.2.2.2 i hi2 hi
        · have hupd : ∀ j < k + 2, Function.update prev.1 (k + 2) m j = prev.1 j :=
            fun j hj ↦ Function.update_of_ne (by omega) _ _
          rw [Function.update_self, isGreedyStepSet_eq (by omega) hupd]
          refine ⟨@Nat.find_spec P (Classical.decPred P) hex, fun x hx ↦ ?_⟩
          by_contra! hlt
          exact @Nat.find_min P (Classical.decPred P) hex x hlt hx⟩

/-- The constructive local greedy rank-capped Enots--Wolley sequence for cap `K`: begins `1, 2`,
and for `K ≥ 2` and `n ≥ 2` selects the least unused integer in `allowedRankSet K` whose prime
support is locally admissible relative to the preceding two terms. -/
noncomputable def enotsWolleyCapped (K : ℕ) : ℕ → ℕ := fun n ↦
  if hK : 2 ≤ K then (greedyPrefix K hK (n + 1)).1 n
  else if n = 0 then 1 else if n = 1 then 2 else 0

private lemma enotsWolleyCapped_eq_greedyPrefix {K n m : ℕ} (hK : 2 ≤ K) (hnm : n ≤ m) :
    enotsWolleyCapped K n = (greedyPrefix K hK (m + 1)).1 n := by
  simp only [enotsWolleyCapped, hK, ↓reduceDIte]
  exact isGreedyPrefix_unique (greedyPrefix K hK (n + 1)).2 (greedyPrefix K hK (m + 1)).2 n
    (by omega) (by omega)

end EnotsWolley
end

@[expose] public section

namespace EnotsWolley

/-- Local admissibility of a prime support `S` at step `n` of `enotsWolleyCapped K`. -/
def IsLocallyAdmissibleAt (K n : ℕ) (S : Finset ℕ) : Prop :=
  IsLocallyAdmissibleSupport K (enotsWolleyCapped K (n - 1)).primeFactors
    (enotsWolleyCapped K (n - 2)).primeFactors S

/-- Definitional expansion of `IsLocallyAdmissibleAt`. -/
theorem isLocallyAdmissibleAt_def (K n : ℕ) (S : Finset ℕ) :
    IsLocallyAdmissibleAt K n S =
      IsLocallyAdmissibleSupport K (enotsWolleyCapped K (n - 1)).primeFactors
        (enotsWolleyCapped K (n - 2)).primeFactors S :=
  rfl

/-- Characterization of `IsLocallyAdmissibleAt`. -/
@[simp, grind =]
theorem isLocallyAdmissibleAt_iff {K n : ℕ} {S : Finset ℕ} :
    IsLocallyAdmissibleAt K n S ↔
      IsLocallyAdmissibleSupport K (enotsWolleyCapped K (n - 1)).primeFactors
        (enotsWolleyCapped K (n - 2)).primeFactors S :=
  Iff.rfl

/-- Candidate predicate for `m` at step `n` of `enotsWolleyCapped K`: unused before `n`, lies in
`allowedRankSet K`, and has locally admissible prime support at `(K, n)`. -/
def IsCandidateAt (K n m : ℕ) : Prop :=
  (∀ i < n, enotsWolleyCapped K i ≠ m) ∧ m ∈ allowedRankSet K ∧
    IsLocallyAdmissibleAt K n m.primeFactors

/-- Definitional expansion of `IsCandidateAt`. -/
theorem isCandidateAt_def (K n m : ℕ) :
    IsCandidateAt K n m =
      ((∀ i < n, enotsWolleyCapped K i ≠ m) ∧ m ∈ allowedRankSet K ∧
        IsLocallyAdmissibleAt K n m.primeFactors) :=
  rfl

/-- Characterization of `IsCandidateAt`. -/
@[simp, grind =]
theorem isCandidateAt_iff {K n m : ℕ} :
    IsCandidateAt K n m ↔
      (∀ i < n, enotsWolleyCapped K i ≠ m) ∧ m ∈ allowedRankSet K ∧
        IsLocallyAdmissibleAt K n m.primeFactors :=
  Iff.rfl

/-- Initial value `enotsWolleyCapped K 0 = 1`. -/
@[simp]
theorem enotsWolleyCapped_zero (K : ℕ) : enotsWolleyCapped K 0 = 1 := by
  by_cases hK : 2 ≤ K
  · simp only [enotsWolleyCapped, hK, ↓reduceDIte]
    exact (greedyPrefix K hK 1).2.1 (by omega)
  · simp [enotsWolleyCapped, hK]

/-- Initial value `enotsWolleyCapped K 1 = 2`. -/
@[simp]
theorem enotsWolleyCapped_one (K : ℕ) : enotsWolleyCapped K 1 = 2 := by
  by_cases hK : 2 ≤ K
  · simp only [enotsWolleyCapped, hK, ↓reduceDIte]
    exact (greedyPrefix K hK 2).2.2.1 (by omega)
  · simp [enotsWolleyCapped, hK]

private lemma isLeast_enotsWolleyCapped {K n : ℕ} (hK : 2 ≤ K) (hn : 2 ≤ n) :
    IsLeast {m : ℕ | IsCandidateAt K n m} (enotsWolleyCapped K n) := by
  have hpref := (greedyPrefix K hK (n + 1)).2.2.2 n hn (by omega)
  have heq : ∀ j ≤ n, (greedyPrefix K hK (n + 1)).1 j = enotsWolleyCapped K j :=
    fun j hj ↦ (enotsWolleyCapped_eq_greedyPrefix hK hj).symm
  rw [heq n (le_refl n), isGreedyStepSet_eq hn fun j hj ↦ heq j (by omega)] at hpref
  exact hpref

/-- For `K ≥ 2` and `n ≥ 2`, `enotsWolleyCapped K n` is a valid candidate at step `n`. -/
theorem enotsWolleyCapped_isCandidateAt {K n : ℕ} (hK : 2 ≤ K) (hn : 2 ≤ n) :
    IsCandidateAt K n (enotsWolleyCapped K n) :=
  (isLeast_enotsWolleyCapped hK hn).1

/-- For `K ≥ 2` and `n ≥ 2`, `enotsWolleyCapped K n` is bounded above by every candidate at step
`n`. -/
theorem enotsWolleyCapped_le_of_isCandidateAt {K n m : ℕ} (hK : 2 ≤ K) (hn : 2 ≤ n)
    (hm : IsCandidateAt K n m) : enotsWolleyCapped K n ≤ m :=
  (isLeast_enotsWolleyCapped hK hn).2 hm

/-- Any allowed locally admissible integer strictly below `enotsWolleyCapped K n` must have appeared
at some earlier index `i < n`. -/
theorem exists_lt_eq_of_lt_enotsWolleyCapped {K n m : ℕ} (hK : 2 ≤ K) (hn : 2 ≤ n)
    (hm_lt : m < enotsWolleyCapped K n) (hm_rank : m ∈ allowedRankSet K)
    (hm_adm : IsLocallyAdmissibleAt K n m.primeFactors) :
    ∃ i < n, enotsWolleyCapped K i = m := by
  by_contra! hunused
  have hle := enotsWolleyCapped_le_of_isCandidateAt hK hn ⟨hunused, hm_rank, hm_adm⟩
  omega

/-- Every term of `enotsWolleyCapped K` is positive for `K ≥ 2`. -/
theorem enotsWolleyCapped_pos {K : ℕ} (hK : 2 ≤ K) (n : ℕ) : 0 < enotsWolleyCapped K n := by
  match n with
  | 0 => simp
  | 1 => simp
  | n + 2 => exact (mem_allowedRankSet.mp (enotsWolleyCapped_isCandidateAt hK (by omega)).2.1).1

/-- For `K ≥ 2` and `n ≥ 2`, `enotsWolleyCapped K n` lies in `allowedRankSet K`. -/
theorem enotsWolleyCapped_mem_allowedRankSet {K n : ℕ} (hK : 2 ≤ K) (hn : 2 ≤ n) :
    enotsWolleyCapped K n ∈ allowedRankSet K :=
  (enotsWolleyCapped_isCandidateAt hK hn).2.1

/-- For `K ≥ 2` and `n ≥ 2`, `enotsWolleyCapped K n` has locally admissible support at step `n`. -/
theorem isLocallyAdmissibleAt_enotsWolleyCapped {K n : ℕ} (hK : 2 ≤ K) (hn : 2 ≤ n) :
    IsLocallyAdmissibleAt K n (enotsWolleyCapped K n).primeFactors :=
  (enotsWolleyCapped_isCandidateAt hK hn).2.2

/-- Every term of `enotsWolleyCapped K` has at most `K` distinct prime factors for `K ≥ 2`. -/
theorem primeFactors_enotsWolleyCapped_card_le {K : ℕ} (hK : 2 ≤ K) (n : ℕ) :
    (enotsWolleyCapped K n).primeFactors.card ≤ K := by
  match n with
  | 0 => simp
  | 1 => simpa [Nat.prime_two.primeFactors] using Nat.le_trans (by decide : 1 ≤ 2) hK
  | n + 2 =>
    have hmem :=
      mem_allowedRankSet.mp (enotsWolleyCapped_mem_allowedRankSet hK (by omega : 2 ≤ n + 2))
    rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors] at hmem
    exact hmem.2.2

/-- Consecutive terms at distance two in `enotsWolleyCapped K` have disjoint prime supports. -/
theorem disjoint_primeFactors_enotsWolleyCapped_add_two {K : ℕ} (hK : 2 ≤ K) (n : ℕ) :
    Disjoint (enotsWolleyCapped K (n + 2)).primeFactors (enotsWolleyCapped K n).primeFactors := by
  have hadm := isLocallyAdmissibleAt_enotsWolleyCapped hK (by omega : 2 ≤ n + 2)
  simpa using (isLocallyAdmissibleSupport_iff.mp (isLocallyAdmissibleAt_iff.mp hadm)).2.2.1

/-- For `K ≥ 2`, `enotsWolleyCapped K` is injective. -/
theorem injective_enotsWolleyCapped {K : ℕ} (hK : 2 ≤ K) :
    Function.Injective (enotsWolleyCapped K) := by
  have hlt : ∀ {i j : ℕ}, i < j → enotsWolleyCapped K i ≠ enotsWolleyCapped K j := by
    intro i j hij
    match j with
    | 0 => omega
    | 1 =>
      have hi0 : i = 0 := by omega
      subst hi0
      simp
    | j + 2 => exact (enotsWolleyCapped_isCandidateAt hK (by omega)).1 i hij
  intro i j hij
  rcases lt_trichotomy i j with h | rfl | h
  · exact absurd hij (hlt h)
  · rfl
  · exact absurd hij.symm (hlt h)

/-- For `K ≥ 2`, `enotsWolleyCapped K` is a global rank-capped Enots--Wolley sequence. -/
theorem isRankCappedEnotsWolleySeq_enotsWolleyCapped {K : ℕ} (hK : 2 ≤ K) :
    IsRankCappedEnotsWolleySeq K (enotsWolleyCapped K) := by
  refine ⟨enotsWolleyCapped_zero K, enotsWolleyCapped_one K, injective_enotsWolleyCapped hK, ?_⟩
  intro n hn
  have hcand := enotsWolleyCapped_isCandidateAt hK hn
  have hadm := isLocallyAdmissibleSupport_iff.mp (isLocallyAdmissibleAt_iff.mp hcand.2.2)
  refine ⟨hcand.2.1, ?_, ?_⟩
  · exact (not_coprime_iff_inter_primeFactors_nonempty
      (enotsWolleyCapped_pos hK n) (enotsWolleyCapped_pos hK (n - 1))).mpr hadm.2.1
  · exact (coprime_iff_disjoint_primeFactors
      (enotsWolleyCapped_pos hK n) (enotsWolleyCapped_pos hK (n - 2))).mpr hadm.2.2.1

/-- For `K ≥ 2`, any distinct rank-capped Enots--Wolley sequence is lexicographically strictly
larger than `enotsWolleyCapped K`. -/
theorem enotsWolleyCapped_lex_lt_of_ne {K : ℕ} (hK : 2 ≤ K) {f : ℕ → ℕ}
    (hf : IsRankCappedEnotsWolleySeq K f) (hne : f ≠ enotsWolleyCapped K) :
    Pi.Lex (· < ·) (· < ·) (enotsWolleyCapped K) f := by
  classical
  have hex : ∃ n, f n ≠ enotsWolleyCapped K n := Function.ne_iff.mp hne
  let n : ℕ := Nat.find hex
  have hfn_ne : f n ≠ enotsWolleyCapped K n := Nat.find_spec hex
  have hlt : ∀ j < n, enotsWolleyCapped K j = f j := fun j hj ↦ by
    have hnot : ¬ f j ≠ enotsWolleyCapped K j := Nat.find_min hex hj
    exact (not_not.mp hnot).symm
  have hn2 : 2 ≤ n := by
    by_contra! hlt2
    rcases show n = 0 ∨ n = 1 by omega with hn0 | hn1
    · rw [hn0] at hfn_ne
      exact hfn_ne (hf.1.trans (enotsWolleyCapped_zero K).symm)
    · rw [hn1] at hfn_ne
      exact hfn_ne (hf.2.1.trans (enotsWolleyCapped_one K).symm)
  have hcand : IsCandidateAt K n (f n) := by
    refine ⟨?_, (hf.2.2.2 n hn2).1, ?_⟩
    · intro i hi
      rw [hlt i hi]
      exact hf.2.2.1.ne (by omega)
    · have hadm := hf.isLocallyAdmissibleSupport hn2
      rw [← hlt (n - 1) (by omega), ← hlt (n - 2) (by omega)] at hadm
      exact isLocallyAdmissibleAt_iff.mpr hadm
  have hle : enotsWolleyCapped K n ≤ f n := enotsWolleyCapped_le_of_isCandidateAt hK hn2 hcand
  exact ⟨n, hlt, lt_of_le_of_ne hle hfn_ne.symm⟩

/-- For `K ≥ 2`, a rank-capped Enots--Wolley sequence `f` is lexicographically earliest among all
rank-capped Enots--Wolley sequences if and only if `f = enotsWolleyCapped K`. -/
theorem eq_enotsWolleyCapped_iff_lex_earliest {K : ℕ} (hK : 2 ≤ K) {f : ℕ → ℕ} :
    (IsRankCappedEnotsWolleySeq K f ∧
        ∀ g, IsRankCappedEnotsWolleySeq K g → ¬ Pi.Lex (· < ·) (· < ·) g f) ↔
      f = enotsWolleyCapped K := by
  constructor
  · rintro ⟨hf, hmin⟩
    by_contra hne
    exact hmin (enotsWolleyCapped K) (isRankCappedEnotsWolleySeq_enotsWolleyCapped hK)
      (enotsWolleyCapped_lex_lt_of_ne hK hf hne)
  · rintro rfl
    refine ⟨isRankCappedEnotsWolleySeq_enotsWolleyCapped hK, fun g hg hlex ↦ ?_⟩
    have hne : g ≠ enotsWolleyCapped K := by
      rintro rfl
      rcases hlex with ⟨i, _, hi⟩
      exact lt_irrefl _ hi
    have hlex' := enotsWolleyCapped_lex_lt_of_ne hK hg hne
    rcases hlex with ⟨i, hi, hgi⟩
    rcases hlex' with ⟨j, hj, hgj⟩
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact absurd (hj i hij) hgi.ne'
    · exact lt_asymm hgi hgj
    · exact absurd (hi j hji) hgj.ne'

/-! ### Concrete initial evaluations -/

private lemma mul_le_of_mem_primeFactors_of_two_le {m p bound : ℕ} (hm_pos : 0 < m)
    (hm_card : 2 ≤ m.primeFactors.card) (hp : p ∈ m.primeFactors)
    (hbound : ∀ q, q.Prime → q ∈ m.primeFactors → q ≠ p → bound ≤ q) :
    p * bound ≤ m := by
  have herase : (m.primeFactors.erase p).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hp]
    omega
  obtain ⟨q, hq⟩ := herase
  rw [Finset.mem_erase] at hq
  rcases hq with ⟨hqp, hq⟩
  have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hq' : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp' hq').mpr hqp.symm
  have hdvd : p * q ∣ m :=
    hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hq)
  exact le_trans (Nat.mul_le_mul_left p (hbound q hq' hq hqp)) (Nat.le_of_dvd hm_pos hdvd)

private lemma eq_of_candidate_of_mul_le {K n v : ℕ} (hK : 2 ≤ K) (hn : 2 ≤ n)
    (hcand : IsCandidateAt K n v)
    (hmul : ∀ m, 0 < m → 2 ≤ m.primeFactors.card →
      (m.primeFactors ∩ (enotsWolleyCapped K (n - 1)).primeFactors).Nonempty →
      Disjoint m.primeFactors (enotsWolleyCapped K (n - 2)).primeFactors → v ≤ m) :
    enotsWolleyCapped K n = v := by
  refine le_antisymm (enotsWolleyCapped_le_of_isCandidateAt hK hn hcand) ?_
  have hc := enotsWolleyCapped_isCandidateAt hK hn
  have hr := mem_allowedRankSet.mp hc.2.1
  have ha := isLocallyAdmissibleSupport_iff.mp (isLocallyAdmissibleAt_iff.mp hc.2.2)
  rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors] at hr
  exact hmul (enotsWolleyCapped K n) hr.1 hr.2.1 ha.2.1 ha.2.2.1

private lemma isCandidateAt_mul_primes {K n p q : ℕ} (hK : 2 ≤ K) (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q)
    (hunused : ∀ i < n, enotsWolleyCapped K i ≠ p * q)
    (hret : p ∈ (enotsWolleyCapped K (n - 1)).primeFactors)
    (hp2 : p ∉ (enotsWolleyCapped K (n - 2)).primeFactors)
    (hq2 : q ∉ (enotsWolleyCapped K (n - 2)).primeFactors)
    (hq1 : q ∉ (enotsWolleyCapped K (n - 1)).primeFactors) :
    IsCandidateAt K n (p * q) := by
  have hmem := mul_primes_mem_allowedRankSet hK hp hq hpq
  have hsupp := primeFactors_mul_primes hp hq
  refine ⟨hunused, hmem, ?_⟩
  rw [isLocallyAdmissibleAt_iff, isLocallyAdmissibleSupport_iff, hsupp]
  refine ⟨?_, ⟨p, Finset.mem_inter.mpr ⟨by simp, hret⟩⟩, ?_,
    ⟨q, Finset.mem_sdiff.mpr ⟨by simp, hq1⟩⟩⟩
  · simpa [hsupp] using isAllowedSupport_primeFactors_of_mem_allowedRankSet hmem
  · rw [Finset.disjoint_left]
    intro r hr hr2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact hp2 hr2
    · exact hq2 hr2

/-- For every `K ≥ 2`, `enotsWolleyCapped K 2 = 6`. -/
theorem enotsWolleyCapped_two {K : ℕ} (hK : 2 ≤ K) : enotsWolleyCapped K 2 = 6 := by
  have hcand : IsCandidateAt K 2 (2 * 3) := by
    refine isCandidateAt_mul_primes hK Nat.prime_two Nat.prime_three (by omega)
      (fun i hi ↦ ?_) ?_ ?_ ?_ ?_
    · match i with | 0 => simp | 1 => simp | i + 2 => omega
    · simp [show (2 - 1 : ℕ) = 1 from rfl, Nat.prime_two.primeFactors]
    · simp
    · simp
    · simp [show (2 - 1 : ℕ) = 1 from rfl, Nat.prime_two.primeFactors]
  refine eq_of_candidate_of_mul_le hK (by omega) hcand fun m hm_pos hm_card hinter _ ↦ ?_
  rw [show (2 - 1 : ℕ) = 1 from rfl, enotsWolleyCapped_one, Nat.prime_two.primeFactors] at hinter
  rcases hinter with ⟨p, hp⟩
  rw [Finset.mem_inter, Finset.mem_singleton] at hp
  rcases hp with ⟨hp_mem, rfl⟩
  refine mul_le_of_mem_primeFactors_of_two_le (bound := 3) hm_pos hm_card hp_mem
    fun q hq _ hq2 ↦ ?_
  have := hq.two_le
  omega

/-- For every `K ≥ 2`, `enotsWolleyCapped K 3 = 15`. -/
theorem enotsWolleyCapped_three {K : ℕ} (hK : 2 ≤ K) : enotsWolleyCapped K 3 = 15 := by
  have h2 := enotsWolleyCapped_two hK
  have h6p : (6 : ℕ).primeFactors = {2, 3} := by
    simpa using primeFactors_mul_primes Nat.prime_two Nat.prime_three
  have hcand : IsCandidateAt K 3 (3 * 5) := by
    refine isCandidateAt_mul_primes hK Nat.prime_three (by decide : Nat.Prime 5) (by omega)
      (fun i hi ↦ ?_) ?_ ?_ ?_ ?_
    · match i with | 0 => simp | 1 => simp | 2 => simp [h2] | i + 3 => omega
    · simp [show (3 - 1 : ℕ) = 2 from rfl, h2, h6p]
    · simp [show (3 - 2 : ℕ) = 1 from rfl, Nat.prime_two.primeFactors]
    · simp [show (3 - 2 : ℕ) = 1 from rfl, Nat.prime_two.primeFactors]
    · simp [show (3 - 1 : ℕ) = 2 from rfl, h2, h6p]
  refine eq_of_candidate_of_mul_le hK (by omega) hcand fun m hm_pos hm_card hinter hdisj ↦ ?_
  rw [show (3 - 1 : ℕ) = 2 from rfl, h2, h6p] at hinter
  rw [show (3 - 2 : ℕ) = 1 from rfl, enotsWolleyCapped_one, Nat.prime_two.primeFactors] at hdisj
  have h2_not : 2 ∉ m.primeFactors := fun hmem ↦ Finset.disjoint_left.mp hdisj hmem (by simp)
  rcases hinter with ⟨p, hp⟩
  rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with ⟨hp_mem, rfl | rfl⟩
  · exact absurd hp_mem h2_not
  · refine mul_le_of_mem_primeFactors_of_two_le (bound := 5) hm_pos hm_card hp_mem
      fun q hq hq_mem hq3 ↦ ?_
    by_contra! hlt
    have hq2 : q ≠ 2 := fun h ↦ h2_not (h ▸ hq_mem)
    match q with
    | 0 => exact hq.ne_zero rfl
    | 1 => exact hq.ne_one rfl
    | 2 => exact hq2 rfl
    | 3 => exact hq3 rfl
    | 4 => exact (by decide : ¬ Nat.Prime 4) hq
    | q + 5 => omega

/-- For every `K ≥ 2`, `enotsWolleyCapped K 4 = 35`. -/
theorem enotsWolleyCapped_four {K : ℕ} (hK : 2 ≤ K) : enotsWolleyCapped K 4 = 35 := by
  have h2 := enotsWolleyCapped_two hK
  have h3 := enotsWolleyCapped_three hK
  have h6p : (6 : ℕ).primeFactors = {2, 3} := by
    simpa using primeFactors_mul_primes Nat.prime_two Nat.prime_three
  have h15p : (15 : ℕ).primeFactors = {3, 5} := by
    simpa using primeFactors_mul_primes Nat.prime_three (by decide : Nat.Prime 5)
  have hcand : IsCandidateAt K 4 (5 * 7) := by
    refine isCandidateAt_mul_primes hK (by decide : Nat.Prime 5) (by decide : Nat.Prime 7)
      (by omega) (fun i hi ↦ ?_) ?_ ?_ ?_ ?_
    · match i with | 0 => simp | 1 => simp | 2 => simp [h2] | 3 => simp [h3] | i + 4 => omega
    · simp [show (4 - 1 : ℕ) = 3 from rfl, h3, h15p]
    · simp [show (4 - 2 : ℕ) = 2 from rfl, h2, h6p]
    · simp [show (4 - 2 : ℕ) = 2 from rfl, h2, h6p]
    · simp [show (4 - 1 : ℕ) = 3 from rfl, h3, h15p]
  refine eq_of_candidate_of_mul_le hK (by omega) hcand fun m hm_pos hm_card hinter hdisj ↦ ?_
  rw [show (4 - 1 : ℕ) = 3 from rfl, h3, h15p] at hinter
  rw [show (4 - 2 : ℕ) = 2 from rfl, h2, h6p] at hdisj
  have h2_not : 2 ∉ m.primeFactors := fun hmem ↦ Finset.disjoint_left.mp hdisj hmem (by simp)
  have h3_not : 3 ∉ m.primeFactors := fun hmem ↦ Finset.disjoint_left.mp hdisj hmem (by simp)
  rcases hinter with ⟨p, hp⟩
  rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with ⟨hp_mem, rfl | rfl⟩
  · exact absurd hp_mem h3_not
  · refine mul_le_of_mem_primeFactors_of_two_le (bound := 7) hm_pos hm_card hp_mem
      fun q hq hq_mem hq5 ↦ ?_
    by_contra! hlt
    have hq2 : q ≠ 2 := fun h ↦ h2_not (h ▸ hq_mem)
    have hq3 : q ≠ 3 := fun h ↦ h3_not (h ▸ hq_mem)
    match q with
    | 0 => exact hq.ne_zero rfl
    | 1 => exact hq.ne_one rfl
    | 2 => exact hq2 rfl
    | 3 => exact hq3 rfl
    | 4 => exact (by decide : ¬ Nat.Prime 4) hq
    | 5 => exact hq5 rfl
    | 6 => exact (by decide : ¬ Nat.Prime 6) hq
    | q + 7 => omega

/-- For every `K ≥ 2`, `enotsWolleyCapped K 5 = 14`. -/
theorem enotsWolleyCapped_five {K : ℕ} (hK : 2 ≤ K) : enotsWolleyCapped K 5 = 14 := by
  have h2 := enotsWolleyCapped_two hK
  have h3 := enotsWolleyCapped_three hK
  have h4 := enotsWolleyCapped_four hK
  have h15p : (15 : ℕ).primeFactors = {3, 5} := by
    simpa using primeFactors_mul_primes Nat.prime_three (by decide : Nat.Prime 5)
  have h35p : (35 : ℕ).primeFactors = {5, 7} := by
    simpa using primeFactors_mul_primes (by decide : Nat.Prime 5) (by decide : Nat.Prime 7)
  have hcand : IsCandidateAt K 5 (7 * 2) := by
    refine isCandidateAt_mul_primes hK (by decide : Nat.Prime 7) Nat.prime_two (by omega)
      (fun i hi ↦ ?_) ?_ ?_ ?_ ?_
    · match i with
      | 0 => simp | 1 => simp | 2 => simp [h2] | 3 => simp [h3] | 4 => simp [h4] | i + 5 => omega
    · simp [show (5 - 1 : ℕ) = 4 from rfl, h4, h35p]
    · simp [show (5 - 2 : ℕ) = 3 from rfl, h3, h15p]
    · simp [show (5 - 2 : ℕ) = 3 from rfl, h3, h15p]
    · simp [show (5 - 1 : ℕ) = 4 from rfl, h4, h35p]
  have hcand14 : IsCandidateAt K 5 14 := by simpa using hcand
  refine eq_of_candidate_of_mul_le hK (by omega) hcand14 fun m hm_pos hm_card hinter hdisj ↦ ?_
  rw [show (5 - 1 : ℕ) = 4 from rfl, h4, h35p] at hinter
  rw [show (5 - 2 : ℕ) = 3 from rfl, h3, h15p] at hdisj
  have h5_not : 5 ∉ m.primeFactors := fun hmem ↦ Finset.disjoint_left.mp hdisj hmem (by simp)
  rcases hinter with ⟨p, hp⟩
  rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with ⟨hp_mem, rfl | rfl⟩
  · exact absurd hp_mem h5_not
  · refine mul_le_of_mem_primeFactors_of_two_le (bound := 2) hm_pos hm_card hp_mem
      fun q hq _ _ ↦ hq.two_le

end EnotsWolley
