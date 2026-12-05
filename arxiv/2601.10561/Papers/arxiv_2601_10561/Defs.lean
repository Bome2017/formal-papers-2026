module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. D. Andoyo, "(a,b)-Fibonacci-Legendre
   Cordial Graphs and k-Pisano-Legendre Primes", arXiv:2601.10561,
   https://arxiv.org/abs/2601.10561, DOI: https://doi.org/10.62072/acm.2026.09011. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.Horadam
public import PaperLib.NumberTheory.PisanoPeriod.General
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.LegendreSymbol

/-!
# Basic Concepts: `(a, b)`-Fibonacci-Legendre Cordial Labeling and `k`-Pisano-Legendre Primes

This module formalizes Section 2 of J. D. Andoyo, *`(a,b)`-Fibonacci-Legendre Cordial Graphs and
`k`-Pisano-Legendre Primes* (`arXiv:2601.10561v1`), under standard Lean axioms on canonical
`Mathlib` and `PaperLib` carriers:

- Generalized `(a, b)`-Fibonacci numbers `LinearRecurrence.horadam a b 1 1` and `(a, b)`-Pisano
  periods `Int.pisanoHoradam a b m`.
- Legendre residue-index sets `pisanoLegendreSet` ($\Lambda_j^p(a, b)$ for $j \in \{-1, 0, 1\}$),
  the index `pisanoLegendreIndex`, `k`-Pisano-Legendre primes `IsPisanoLegendrePrime`, and the
  Pisano set `pisanoSet` ($\chi(a, b)$), together with the worked `p = 3` classical Fibonacci
  example (`-2 ∈ χ(0, 1)`).
- Induced edge weights `edgeWeightSum`, induced `{0, 1}`-valued edge labels `inducedEdgeLabel`
  ($f_p^*$), edge-label counts `edgeLabelCount` ($e_{f_p^*}(i)$), bijective `(a, b)`-FLC labelings
  `IsFibLegendreCordialLabeling`, and `(a, b)`-FLC graphs `IsFibLegendreCordialGraph`, together
  with the worked `(7, 4)`-FLC labeling of `cycleGraph 3` modulo `5`.
- Background Legendre-symbol multiplicativity and evaluation at `2` modulo `8`, plus reusable
  periodic block-counting lemmas over `Fin (q * Int.pisanoHoradam a b p)`.

## Main declarations

- `Papers.arxiv_2601_10561.pisanoLegendreSet`,
  `Papers.arxiv_2601_10561.pisanoLegendreIndex`,
  `Papers.arxiv_2601_10561.IsPisanoLegendrePrime`,
  `Papers.arxiv_2601_10561.pisanoSet`: $k$-Pisano-Legendre primes and $\chi(a, b)$.
- `Papers.arxiv_2601_10561.edgeWeightSum`,
  `Papers.arxiv_2601_10561.inducedEdgeLabel`,
  `Papers.arxiv_2601_10561.edgeLabelCount`,
  `Papers.arxiv_2601_10561.IsFibLegendreCordialLabeling`,
  `Papers.arxiv_2601_10561.IsFibLegendreCordialGraph`: $(a, b)$-FLC labelings and graphs.
- `Papers.arxiv_2601_10561.legendreSym_mul_int`,
  `Papers.arxiv_2601_10561.legendreSym_two_eq_one_of_modEq_eight`,
  `Papers.arxiv_2601_10561.legendreSym_two_eq_neg_one_of_modEq_eight`,
  `Papers.arxiv_2601_10561.legendreSym_two_mul_of_modEq_eight`: Legendre symbol identities
  used in Section 3.
- `Papers.arxiv_2601_10561.card_filter_legendreSym_horadam_shift`,
  `Papers.arxiv_2601_10561.card_filter_legendreSym_horadam_mul_period`: periodic block counts.

## Source correspondence

Source file: `_a,b_-Fibonacci-Legendre_Cordial_Graphs.tex`
(`arXiv:2601.10561v1`).

- Section 2, Definitions 2.1–2.5 (L94–145): reuse canonical `SimpleGraph` path, cycle, star,
  wheel, disjoint union, join, corona, lexicographic, Cartesian, tensor, and strong product
  carriers.
- Section 2, Definition 2.6 (L446–448): reuses `Int.pisanoHoradam`.
- Section 2, Definition 2.7 `\label{PL}` (L450–452): `pisanoLegendreSet`, `pisanoLegendreIndex`,
  `IsPisanoLegendrePrime`, `pisanoSet`.
- Section 2, Table 1 `\label{tab1}` example (L454–469): `isPisanoLegendrePrime_zero_one_three`,
  `neg_two_mem_pisanoSet_zero_one`.
- Section 2, Definition 2.8 (L471–478): `edgeWeightSum`, `inducedEdgeLabel`, `edgeLabelCount`,
  `IsFibLegendreCordialLabeling`, `IsFibLegendreCordialGraph`.
- Section 2, Figure 10 `\label{C3FLC}` example (L480–502):
  `isFibLegendreCordialGraph_cycleGraph_three_seven_four_five`.
- Section 2, Theorem 2.1 `\label{multiplicative}` (L504–506): `legendreSym_mul_int`.
- Section 2, Theorem 2.2 `\label{2/p}` (L508–514): `legendreSym_two_eq_one_of_modEq_eight`,
  `legendreSym_two_eq_neg_one_of_modEq_eight`, `legendreSym_two_cases`,
  `legendreSym_two_mul_of_modEq_eight`.
-/

public section

namespace Papers.arxiv_2601_10561

/-! ### 1. Generalized `(a, b)`-Fibonacci Numbers and `k`-Pisano-Legendre Primes -/

/-- Shorthand evaluation of the `n`-th `(a, b)`-Fibonacci number $F_n(a, b)$ via the canonical
Horadam carrier `LinearRecurrence.horadam a b 1 1 n`. -/
abbrev abFib (a b : ℤ) (n : ℕ) : ℤ :=
  LinearRecurrence.horadam a b 1 1 n

@[simp]
lemma abFib_zero (a b : ℤ) : abFib a b 0 = a :=
  LinearRecurrence.horadam_zero a b 1 1

@[simp]
lemma abFib_one (a b : ℤ) : abFib a b 1 = b :=
  LinearRecurrence.horadam_one a b 1 1

lemma abFib_add_two (a b : ℤ) (n : ℕ) :
    abFib a b (n + 2) = abFib a b n + abFib a b (n + 1) := by
  simp [abFib, LinearRecurrence.horadam_add_two, add_comm]

lemma abFib_zero_one_eq_natCast_fib (n : ℕ) : abFib 0 1 n = (Nat.fib n : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    rw [abFib_add_two, Nat.fib_add_two, Nat.cast_add, ih0, ih1, add_comm]

lemma legendreSym_abFib_periodic (a b : ℤ) (p : ℕ) [Fact p.Prime] :
    Function.Periodic (fun n ↦ legendreSym p (abFib a b n)) (Int.pisanoHoradam a b p) := by
  intro n
  have hmod : abFib a b (n + Int.pisanoHoradam a b p) % (p : ℤ) = abFib a b n % (p : ℤ) :=
    Int.horadam_add_pisanoHoradam_modEq a b p n
  dsimp only
  rw [legendreSym.mod p (abFib a b (n + Int.pisanoHoradam a b p)),
    legendreSym.mod p (abFib a b n), hmod]

lemma legendreSym_abFib_add_mul_period (a b : ℤ) (p : ℕ) [Fact p.Prime] (m n : ℕ) :
    legendreSym p (abFib a b (n + m * Int.pisanoHoradam a b p)) =
      legendreSym p (abFib a b n) := by
  have hmod :
      abFib a b (n + m * Int.pisanoHoradam a b p) % (p : ℤ) = abFib a b n % (p : ℤ) :=
    Int.horadam_add_mul_pisanoHoradam_modEq a b p m n
  rw [legendreSym.mod p (abFib a b (n + m * Int.pisanoHoradam a b p)),
    legendreSym.mod p (abFib a b n), hmod]

lemma legendreSym_abFib_mod_period (a b : ℤ) (p : ℕ) [Fact p.Prime] (n : ℕ) :
    legendreSym p (abFib a b (n % Int.pisanoHoradam a b p)) =
      legendreSym p (abFib a b n) := by
  conv_rhs => rw [← Nat.mod_add_div n (Int.pisanoHoradam a b p),
    mul_comm (Int.pisanoHoradam a b p)]
  exact (legendreSym_abFib_add_mul_period a b p (n / Int.pisanoHoradam a b p)
    (n % Int.pisanoHoradam a b p)).symm

/-- The Legendre residue-index subset
$\Lambda_j^p(a, b) = \{\xi \in \{0, \dots, \pi_p(a, b) - 1\} : (F_\xi(a, b) / p) = j\}$. -/
noncomputable def pisanoLegendreSet (a b : ℤ) (p : ℕ) [Fact p.Prime] (j : ℤ) : Finset ℕ :=
  (Finset.range (Int.pisanoHoradam a b p)).filter fun ξ ↦ legendreSym p (abFib a b ξ) = j

lemma pisanoLegendreSet_eq (a b : ℤ) (p : ℕ) [Fact p.Prime] (j : ℤ) :
    pisanoLegendreSet a b p j =
      (Finset.range (Int.pisanoHoradam a b p)).filter
        fun ξ ↦ legendreSym p (abFib a b ξ) = j := by
  rfl

@[simp]
lemma mem_pisanoLegendreSet_iff {a b : ℤ} {p : ℕ} [Fact p.Prime] {j : ℤ} {ξ : ℕ} :
    ξ ∈ pisanoLegendreSet a b p j ↔
      ξ < Int.pisanoHoradam a b p ∧ legendreSym p (abFib a b ξ) = j := by
  simp [pisanoLegendreSet]

lemma disjoint_pisanoLegendreSet (a b : ℤ) (p : ℕ) [Fact p.Prime] {j₁ j₂ : ℤ} (hne : j₁ ≠ j₂) :
    Disjoint (pisanoLegendreSet a b p j₁) (pisanoLegendreSet a b p j₂) := by
  rw [Finset.disjoint_left]
  intro ξ h1 h2
  rw [mem_pisanoLegendreSet_iff] at h1 h2
  exact hne (h1.2.symm.trans h2.2)

private lemma legendreSym_mem_three (p : ℕ) [Fact p.Prime] (x : ℤ) :
    legendreSym p x = -1 ∨ legendreSym p x = 0 ∨ legendreSym p x = 1 := by
  by_cases h0 : legendreSym p x = 0
  · exact Or.inr (Or.inl h0)
  · have hx0 : (x : ZMod p) ≠ 0 := (legendreSym.eq_zero_iff p x).not.mp h0
    rcases legendreSym.eq_one_or_neg_one p hx0 with h1 | hm1
    · exact Or.inr (Or.inr h1)
    · exact Or.inl hm1

/-- Partition of one `(a, b)`-Pisano period into the three Legendre residue-index sets
$\Lambda_1^p(a, b)$, $\Lambda_0^p(a, b)$, and $\Lambda_{-1}^p(a, b)$. -/
theorem card_pisanoLegendreSet_sum (a b : ℤ) (p : ℕ) [Fact p.Prime] :
    (pisanoLegendreSet a b p 1).card + (pisanoLegendreSet a b p 0).card +
        (pisanoLegendreSet a b p (-1)).card =
      Int.pisanoHoradam a b p := by
  have hdisj10 : Disjoint (pisanoLegendreSet a b p 1) (pisanoLegendreSet a b p 0) :=
    disjoint_pisanoLegendreSet a b p (by decide)
  have hdisj1m : Disjoint (pisanoLegendreSet a b p 1) (pisanoLegendreSet a b p (-1)) :=
    disjoint_pisanoLegendreSet a b p (by decide)
  have hdisj0m : Disjoint (pisanoLegendreSet a b p 0) (pisanoLegendreSet a b p (-1)) :=
    disjoint_pisanoLegendreSet a b p (by decide)
  have hunion :
      pisanoLegendreSet a b p 1 ∪ pisanoLegendreSet a b p 0 ∪ pisanoLegendreSet a b p (-1) =
        Finset.range (Int.pisanoHoradam a b p) := by
    ext ξ
    simp only [Finset.mem_union, mem_pisanoLegendreSet_iff, Finset.mem_range]
    refine ⟨fun h ↦ ?_, fun hlt ↦ ?_⟩
    · rcases h with (h | h) | h <;> exact h.1
    · rcases legendreSym_mem_three p (abFib a b ξ) with hm1 | h0 | h1
      · exact Or.inr ⟨hlt, hm1⟩
      · exact Or.inl (Or.inr ⟨hlt, h0⟩)
      · exact Or.inl (Or.inl ⟨hlt, h1⟩)
  have hdisj_union :
      Disjoint (pisanoLegendreSet a b p 1 ∪ pisanoLegendreSet a b p 0)
        (pisanoLegendreSet a b p (-1)) :=
    Finset.disjoint_union_left.mpr ⟨hdisj1m, hdisj0m⟩
  calc
    (pisanoLegendreSet a b p 1).card + (pisanoLegendreSet a b p 0).card +
        (pisanoLegendreSet a b p (-1)).card
      = (pisanoLegendreSet a b p 1 ∪ pisanoLegendreSet a b p 0).card +
          (pisanoLegendreSet a b p (-1)).card := by
        rw [Finset.card_union_of_disjoint hdisj10]
    _ = (pisanoLegendreSet a b p 1 ∪ pisanoLegendreSet a b p 0 ∪
          pisanoLegendreSet a b p (-1)).card := by
        rw [Finset.card_union_of_disjoint hdisj_union]
    _ = Int.pisanoHoradam a b p := by
        rw [hunion, Finset.card_range]

/-- The Pisano-Legendre balance index
$|\Lambda_1^p(a, b)| - |\Lambda_{-1}^p(a, b)| - |\Lambda_0^p(a, b)|$ of a prime `p` relative to
`(a, b)`. -/
noncomputable def pisanoLegendreIndex (a b : ℤ) (p : ℕ) [Fact p.Prime] : ℤ :=
  ((pisanoLegendreSet a b p 1).card : ℤ) - ((pisanoLegendreSet a b p (-1)).card : ℤ) -
    ((pisanoLegendreSet a b p 0).card : ℤ)

@[simp]
lemma pisanoLegendreIndex_apply (a b : ℤ) (p : ℕ) [Fact p.Prime] :
    pisanoLegendreIndex a b p =
      ((pisanoLegendreSet a b p 1).card : ℤ) - ((pisanoLegendreSet a b p (-1)).card : ℤ) -
        ((pisanoLegendreSet a b p 0).card : ℤ) := by
  rfl

/-- An integer `p` is a `k`-Pisano-Legendre prime relative to `(a, b)` if `p` is an odd prime and
$k = |\Lambda_1^p(a, b)| - |\Lambda_{-1}^p(a, b)| - |\Lambda_0^p(a, b)|$. -/
def IsPisanoLegendrePrime (a b : ℤ) (p : ℕ) (k : ℤ) : Prop :=
  ∃ hp : p.Prime, p ≠ 2 ∧ @pisanoLegendreIndex a b p ⟨hp⟩ = k

lemma isPisanoLegendrePrime_eq (a b : ℤ) (p : ℕ) (k : ℤ) :
    IsPisanoLegendrePrime a b p k =
      (∃ hp : p.Prime, p ≠ 2 ∧ @pisanoLegendreIndex a b p ⟨hp⟩ = k) := by
  rfl

@[simp]
lemma isPisanoLegendrePrime_iff_of_prime (a b : ℤ) (p : ℕ) [Fact p.Prime] (k : ℤ) :
    IsPisanoLegendrePrime a b p k ↔ p ≠ 2 ∧ pisanoLegendreIndex a b p = k := by
  refine ⟨fun ⟨_, hp2, hk⟩ ↦ ⟨hp2, hk⟩, fun ⟨hp2, hk⟩ ↦ ⟨Fact.out, hp2, hk⟩⟩

lemma IsPisanoLegendrePrime.prime {a b : ℤ} {p : ℕ} {k : ℤ}
    (h : IsPisanoLegendrePrime a b p k) : p.Prime :=
  h.1

lemma IsPisanoLegendrePrime.ne_two {a b : ℤ} {p : ℕ} {k : ℤ}
    (h : IsPisanoLegendrePrime a b p k) : p ≠ 2 :=
  h.2.1

lemma IsPisanoLegendrePrime.three_le {a b : ℤ} {p : ℕ} {k : ℤ}
    (h : IsPisanoLegendrePrime a b p k) : 3 ≤ p := by
  have hp2 := h.prime.two_le
  have hne := h.ne_two
  omega

lemma IsPisanoLegendrePrime.index_eq {a b : ℤ} {p : ℕ} [Fact p.Prime] {k : ℤ}
    (h : IsPisanoLegendrePrime a b p k) : pisanoLegendreIndex a b p = k :=
  h.2.2

lemma IsPisanoLegendrePrime.unique {a b : ℤ} {p : ℕ} {k₁ k₂ : ℤ}
    (h₁ : IsPisanoLegendrePrime a b p k₁) (h₂ : IsPisanoLegendrePrime a b p k₂) :
    k₁ = k₂ := by
  rcases h₁ with ⟨_, _, rfl⟩
  rcases h₂ with ⟨_, _, rfl⟩
  rfl

/-- For any `k`-Pisano-Legendre prime `p` relative to `(a, b)`,
$2 |\Lambda_1^p(a, b)| = \pi_p(a, b) + k$. -/
theorem two_mul_card_pisanoLegendreSet_one {a b : ℤ} {p : ℕ} [Fact p.Prime] {k : ℤ}
    (h : IsPisanoLegendrePrime a b p k) :
    2 * ((pisanoLegendreSet a b p 1).card : ℤ) = (Int.pisanoHoradam a b p : ℤ) + k := by
  have hsum := card_pisanoLegendreSet_sum a b p
  have hidx := h.index_eq
  rw [pisanoLegendreIndex_apply] at hidx
  omega

/-- For any `0`-Pisano-Legendre prime `p` relative to `(a, b)`,
$|\Lambda_1^p(a, b)| = |\Lambda_{-1}^p(a, b)| + |\Lambda_0^p(a, b)|$ and
$2 |\Lambda_1^p(a, b)| = \pi_p(a, b)$. -/
theorem card_pisanoLegendreSet_one_of_zero {a b : ℤ} {p : ℕ} [Fact p.Prime]
    (h : IsPisanoLegendrePrime a b p 0) :
    (pisanoLegendreSet a b p 1).card =
        (pisanoLegendreSet a b p (-1)).card + (pisanoLegendreSet a b p 0).card ∧
      2 * (pisanoLegendreSet a b p 1).card = Int.pisanoHoradam a b p := by
  have hsum := card_pisanoLegendreSet_sum a b p
  have hidx := h.index_eq
  rw [pisanoLegendreIndex_apply] at hidx
  omega

/-- Every `0`-Pisano-Legendre prime `p` relative to `(a, b)` has an even `(a, b)`-Pisano period
satisfying `4 ≤ Int.pisanoHoradam a b p`. -/
theorem even_and_four_le_pisanoHoradam_of_zero {a b : ℤ} {p : ℕ}
    (h : IsPisanoLegendrePrime a b p 0) :
    Even (Int.pisanoHoradam a b p) ∧ 4 ≤ Int.pisanoHoradam a b p := by
  have : Fact p.Prime := ⟨h.prime⟩
  have htwo := (card_pisanoLegendreSet_one_of_zero h).2
  have hpos : 0 < Int.pisanoHoradam a b p := Int.pisanoHoradam_pos a b h.prime.pos
  have hne2 : Int.pisanoHoradam a b p ≠ 2 := Int.pisanoHoradam_ne_two a b p
  refine ⟨⟨(pisanoLegendreSet a b p 1).card, by omega⟩, by omega⟩

/-- The Pisano set $\chi(a, b)$: all integers `k` for which there exists a `k`-Pisano-Legendre
prime relative to `(a, b)`. -/
def pisanoSet (a b : ℤ) : Set ℤ :=
  {k : ℤ | ∃ p : ℕ, IsPisanoLegendrePrime a b p k}

@[simp]
lemma mem_pisanoSet_iff {a b k : ℤ} :
    k ∈ pisanoSet a b ↔ ∃ p : ℕ, IsPisanoLegendrePrime a b p k := by
  rfl

lemma IsPisanoLegendrePrime.mem_pisanoSet {a b : ℤ} {p : ℕ} {k : ℤ}
    (h : IsPisanoLegendrePrime a b p k) : k ∈ pisanoSet a b :=
  ⟨p, h⟩

/-! ### 2. Worked Example: `p = 3` is a `(-2)`-PL Prime Relative to `(0, 1)` -/

/-- For the classical Fibonacci sequence `(0, 1)` at `p = 3`, the Pisano period is `8` and `3` is
a `(-2)`-Pisano-Legendre prime relative to `(0, 1)`. -/
theorem isPisanoLegendrePrime_zero_one_three : IsPisanoLegendrePrime 0 1 3 (-2) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [isPisanoLegendrePrime_iff_of_prime]
  refine ⟨by decide, ?_⟩
  have hpi : Int.pisanoHoradam 0 1 3 = 8 := by
    rw [Int.pisanoHoradam_zero_one_eq_pisanoFib]
    exact Nat.pisanoFib_three
  rw [pisanoLegendreIndex_apply]
  simp only [pisanoLegendreSet, hpi, abFib_zero_one_eq_natCast_fib]
  decide +revert

/-- Concrete Pisano-set membership `-2 ∈ χ(0, 1)`. -/
theorem neg_two_mem_pisanoSet_zero_one : (-2 : ℤ) ∈ pisanoSet 0 1 :=
  isPisanoLegendrePrime_zero_one_three.mem_pisanoSet

private lemma pisanoHoradam_eq_of_periodic_and_not_dvd (a b : ℤ) {d L : ℕ} (hd : 0 < d)
    (hL : 0 < L)
    (hper : ((abFib a b L : ℤ) : ZMod d) = (a : ZMod d) ∧
      ((abFib a b (L + 1) : ℤ) : ZMod d) = (b : ZMod d))
    (hmin : ∀ m : ℕ, m ∣ L → m < L → 0 < m →
      ¬ (((abFib a b m : ℤ) : ZMod d) = (a : ZMod d) ∧
        ((abFib a b (m + 1) : ℤ) : ZMod d) = (b : ZMod d))) :
    Int.pisanoHoradam a b d = L := by
  have hdvd : Int.pisanoHoradam a b d ∣ L := by
    rw [Int.pisanoHoradam_dvd_iff_periodic a b hd, Int.periodic_zmod_horadam_iff]
    exact hper
  have hpos : 0 < Int.pisanoHoradam a b d := Int.pisanoHoradam_pos a b hd
  have hle : Int.pisanoHoradam a b d ≤ L := Nat.le_of_dvd hL hdvd
  by_contra hne
  have hlt : Int.pisanoHoradam a b d < L := lt_of_le_of_ne hle hne
  have hper_pi :
      ((abFib a b (Int.pisanoHoradam a b d) : ℤ) : ZMod d) = (a : ZMod d) ∧
        ((abFib a b (Int.pisanoHoradam a b d + 1) : ℤ) : ZMod d) = (b : ZMod d) :=
    (Int.periodic_zmod_horadam_iff a b).mp (Int.periodic_zmod_horadam_pisanoHoradam a b d)
  exact hmin (Int.pisanoHoradam a b d) hdvd hlt hpos hper_pi

lemma pisanoHoradam_zero_one_eleven : Int.pisanoHoradam 0 1 11 = 10 := by
  apply pisanoHoradam_eq_of_periodic_and_not_dvd 0 1 (by decide) (by decide)
  · decide
  · intro m hm hlt hpos
    have hm10 : m = 1 ∨ m = 2 ∨ m = 5 := by
      interval_cases m <;> simp_all
    rcases hm10 with rfl | rfl | rfl <;> decide

/-- `11` is a `0`-Pisano-Legendre prime relative to `(0, 1)` (with `0 ∈ χ(0, 1)`). -/
theorem isPisanoLegendrePrime_zero_one_eleven : IsPisanoLegendrePrime 0 1 11 0 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  rw [isPisanoLegendrePrime_iff_of_prime]
  refine ⟨by decide, ?_⟩
  rw [pisanoLegendreIndex_apply]
  simp only [pisanoLegendreSet, pisanoHoradam_zero_one_eleven, abFib_zero_one_eq_natCast_fib]
  decide +revert

/-- `0 ∈ χ(0, 1)` witnessed by `p = 11`. -/
theorem zero_mem_pisanoSet_zero_one : (0 : ℤ) ∈ pisanoSet 0 1 :=
  isPisanoLegendrePrime_zero_one_eleven.mem_pisanoSet

lemma pisanoHoradam_zero_one_thirty_one : Int.pisanoHoradam 0 1 31 = 30 := by
  apply pisanoHoradam_eq_of_periodic_and_not_dvd 0 1 (by decide) (by decide)
  · decide
  · intro m hm hlt hpos
    have hm30 : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 5 ∨ m = 6 ∨ m = 10 ∨ m = 15 := by
      interval_cases m <;> simp_all
    rcases hm30 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- `31` is a `0`-Pisano-Legendre prime relative to `(0, 1)` satisfying `31 ≡ -1 (mod 8)` and
`π_31(0, 1) = 30`. -/
theorem isPisanoLegendrePrime_zero_one_thirty_one : IsPisanoLegendrePrime 0 1 31 0 := by
  have : Fact (Nat.Prime 31) := ⟨by decide⟩
  rw [isPisanoLegendrePrime_iff_of_prime]
  refine ⟨by decide, ?_⟩
  rw [pisanoLegendreIndex_apply]
  simp only [pisanoLegendreSet, pisanoHoradam_zero_one_thirty_one, abFib_zero_one_eq_natCast_fib]
  decide +revert

lemma pisanoHoradam_zero_one_seventeen : Int.pisanoHoradam 0 1 17 = 36 := by
  apply pisanoHoradam_eq_of_periodic_and_not_dvd 0 1 (by decide) (by decide)
  · decide
  · intro m hm hlt hpos
    have hm36 : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 12 ∨ m = 18 := by
      interval_cases m <;> simp_all
    rcases hm36 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- `17` is a `12`-Pisano-Legendre prime relative to `(0, 1)` with `π_17(0, 1) = 36`. -/
theorem isPisanoLegendrePrime_zero_one_seventeen : IsPisanoLegendrePrime 0 1 17 12 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  rw [isPisanoLegendrePrime_iff_of_prime]
  refine ⟨by decide, ?_⟩
  rw [pisanoLegendreIndex_apply]
  simp only [pisanoLegendreSet, pisanoHoradam_zero_one_seventeen, abFib_zero_one_eq_natCast_fib]
  decide +revert

lemma pisanoHoradam_two_one_five : Int.pisanoHoradam 2 1 5 = 4 := by
  apply pisanoHoradam_eq_of_periodic_and_not_dvd 2 1 (by decide) (by decide)
  · decide
  · intro m hm hlt hpos
    have hm4 : m = 1 ∨ m = 2 := by
      interval_cases m <;> simp_all
    rcases hm4 with rfl | rfl <;> decide

/-- `5` is a `0`-Pisano-Legendre prime relative to the Lucas initial pair `(2, 1)`. -/
theorem isPisanoLegendrePrime_two_one_five : IsPisanoLegendrePrime 2 1 5 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [isPisanoLegendrePrime_iff_of_prime]
  refine ⟨by decide, ?_⟩
  rw [pisanoLegendreIndex_apply]
  simp only [pisanoLegendreSet, pisanoHoradam_two_one_five]
  decide +revert

/-! ### 3. `(a, b)`-Fibonacci-Legendre Cordial Labeling and Graphs -/

/-- Symmetric sum $F_{f(u)}(a, b) + F_{f(v)}(a, b)$ along an undirected pair `e : Sym2 V`. -/
def edgeWeightSum {V : Type*} (a b : ℤ) (f : V → ℕ) : Sym2 V → ℤ :=
  Sym2.lift ⟨fun u v ↦ abFib a b (f u) + abFib a b (f v), fun _ _ ↦ add_comm _ _⟩

@[simp]
lemma edgeWeightSum_mk {V : Type*} (a b : ℤ) (f : V → ℕ) (u v : V) :
    edgeWeightSum a b f s(u, v) = abFib a b (f u) + abFib a b (f v) := by
  rfl

/-- The induced `{0, 1}`-valued edge labeling $f_p^*(e)$ modulo an odd prime `p`, defined by
`(1 + ([F_{f(u)} + F_{f(v)}] / p)) / 2` when `F_{f(u)} + F_{f(v)} ≢ 0 (mod p)` and `0`
otherwise. -/
noncomputable def inducedEdgeLabel {V : Type*} (a b : ℤ) (p : ℕ) [Fact p.Prime] (f : V → ℕ)
    (e : Sym2 V) : ℤ :=
  if edgeWeightSum a b f e % (p : ℤ) ≠ 0 then
    (1 + legendreSym p (edgeWeightSum a b f e)) / 2
  else
    0

lemma inducedEdgeLabel_apply {V : Type*} (a b : ℤ) (p : ℕ) [Fact p.Prime] (f : V → ℕ)
    (e : Sym2 V) :
    inducedEdgeLabel a b p f e =
      if edgeWeightSum a b f e % (p : ℤ) ≠ 0 then
        (1 + legendreSym p (edgeWeightSum a b f e)) / 2
      else 0 := by
  rfl

private lemma mod_eq_zero_iff_legendreSym_eq_zero (p : ℕ) [Fact p.Prime] (x : ℤ) :
    x % (p : ℤ) = 0 ↔ legendreSym p x = 0 := by
  rw [legendreSym.eq_zero_iff, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero]

/-- For any odd prime `p`, `inducedEdgeLabel a b p f e` equals `1` if and only if the Legendre
symbol of the endpoint sum equals `1`, and equals `0` otherwise. -/
theorem inducedEdgeLabel_eq_ite_legendreSym {V : Type*} (a b : ℤ) {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (f : V → ℕ) (e : Sym2 V) :
    inducedEdgeLabel a b p f e =
      if legendreSym p (edgeWeightSum a b f e) = 1 then 1 else 0 := by
  have _ := hp2
  rw [inducedEdgeLabel_apply]
  by_cases hmod : edgeWeightSum a b f e % (p : ℤ) = 0
  · have hleg0 : legendreSym p (edgeWeightSum a b f e) = 0 :=
      (mod_eq_zero_iff_legendreSym_eq_zero p _).mp hmod
    simp [hmod, hleg0]
  · have hleg0 : legendreSym p (edgeWeightSum a b f e) ≠ 0 :=
      fun h ↦ hmod ((mod_eq_zero_iff_legendreSym_eq_zero p _).mpr h)
    have hzmod0 : ((edgeWeightSum a b f e : ℤ) : ZMod p) ≠ 0 :=
      (legendreSym.eq_zero_iff p _).not.mp hleg0
    rcases legendreSym.eq_one_or_neg_one p hzmod0 with h1 | hm1
    · simp [hmod, h1]
    · simp [hmod, hm1]

@[simp]
lemma inducedEdgeLabel_eq_one_iff {V : Type*} (a b : ℤ) {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (f : V → ℕ) (e : Sym2 V) :
    inducedEdgeLabel a b p f e = 1 ↔ legendreSym p (edgeWeightSum a b f e) = 1 := by
  rw [inducedEdgeLabel_eq_ite_legendreSym a b hp2 f e]
  split_ifs with h <;> simp [h]

@[simp]
lemma inducedEdgeLabel_eq_zero_iff {V : Type*} (a b : ℤ) {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (f : V → ℕ) (e : Sym2 V) :
    inducedEdgeLabel a b p f e = 0 ↔ legendreSym p (edgeWeightSum a b f e) ≠ 1 := by
  rw [inducedEdgeLabel_eq_ite_legendreSym a b hp2 f e]
  split_ifs with h <;> simp [h]

lemma inducedEdgeLabel_mem {V : Type*} (a b : ℤ) {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (f : V → ℕ) (e : Sym2 V) :
    inducedEdgeLabel a b p f e ∈ ({0, 1} : Set ℤ) := by
  rw [inducedEdgeLabel_eq_ite_legendreSym a b hp2 f e]
  split_ifs <;> simp

/-- Number of undirected edges $e \in E(G)$ receiving label `i` under $f_p^*$, denoted
$e_{f_p^*}(i)$. -/
noncomputable def edgeLabelCount {V : Type*} [Fintype V] (G : SimpleGraph V) (a b : ℤ)
    (p : ℕ) [Fact p.Prime] (f : V → ℕ) (i : ℤ) : ℕ := by
  classical
  exact (G.edgeFinset.filter fun e ↦ inducedEdgeLabel a b p f e = i).card

lemma edgeLabelCount_eq_filter_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a b : ℤ) (p : ℕ) [Fact p.Prime] (f : V → ℕ) (i : ℤ) :
    edgeLabelCount G a b p f i =
      (G.edgeFinset.filter fun e ↦ inducedEdgeLabel a b p f e = i).card := by
  classical
  unfold edgeLabelCount
  congr 1
  ext e
  simp [SimpleGraph.mem_edgeFinset]

/-- Partition of all edges of `G` into label `0` and label `1` for any odd prime `p`. -/
theorem edgeLabelCount_zero_add_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a b : ℤ) {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (f : V → ℕ) :
    edgeLabelCount G a b p f 0 + edgeLabelCount G a b p f 1 = G.edgeFinset.card := by
  classical
  rw [edgeLabelCount_eq_filter_card, edgeLabelCount_eq_filter_card]
  have hcompl :
      (G.edgeFinset.filter fun e ↦ inducedEdgeLabel a b p f e = 0) =
        (G.edgeFinset.filter fun e ↦ ¬ (inducedEdgeLabel a b p f e = 1)) := by
    ext e
    simp only [Finset.mem_filter]
    refine ⟨fun ⟨he, h0⟩ ↦ ⟨he, by omega⟩, fun ⟨he, hne1⟩ ↦ ⟨he, ?_⟩⟩
    rcases inducedEdgeLabel_mem a b hp2 f e with h0 | h1
    · exact h0
    · exact absurd h1 hne1
  rw [hcompl, add_comm]
  exact Finset.card_filter_add_card_filter_not (s := G.edgeFinset)
    (fun e ↦ inducedEdgeLabel a b p f e = 1)

/-- Bijective `(a, b)`-Fibonacci-Legendre cordial labeling modulo an odd prime `p`:
a bijection $f : V(G) \simeq \{0, \dots, |V(G)| - 1\}$ satisfying
$|e_{f_p^*}(0) - e_{f_p^*}(1)| \le 1$. -/
def IsFibLegendreCordialLabeling {V : Type*} [Fintype V] (G : SimpleGraph V) (a b : ℤ)
    (p : ℕ) (f : V ≃ Fin (Fintype.card V)) : Prop :=
  ∃ hp : p.Prime, p ≠ 2 ∧
    |(@edgeLabelCount V _ G a b p ⟨hp⟩ (fun v ↦ (f v).val) 0 : ℤ) -
      (@edgeLabelCount V _ G a b p ⟨hp⟩ (fun v ↦ (f v).val) 1 : ℤ)| ≤ 1

@[simp]
lemma isFibLegendreCordialLabeling_iff_of_prime {V : Type*} [Fintype V] (G : SimpleGraph V)
    (a b : ℤ) (p : ℕ) [Fact p.Prime] (f : V ≃ Fin (Fintype.card V)) :
    IsFibLegendreCordialLabeling G a b p f ↔
      p ≠ 2 ∧
        |(edgeLabelCount G a b p (fun v ↦ (f v).val) 0 : ℤ) -
          (edgeLabelCount G a b p (fun v ↦ (f v).val) 1 : ℤ)| ≤ 1 := by
  refine ⟨fun ⟨_, hp2, hle⟩ ↦ ⟨hp2, hle⟩, fun ⟨hp2, hle⟩ ↦ ⟨Fact.out, hp2, hle⟩⟩

/-- Criterion for `IsFibLegendreCordialLabeling` directly from total edge count and `1`-labeled
edge count. -/
theorem isFibLegendreCordialLabeling_of_edgeFinset_card {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a b : ℤ) {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (f : V ≃ Fin (Fintype.card V))
    (hbal : |(G.edgeFinset.card : ℤ) -
      2 * (edgeLabelCount G a b p (fun v ↦ (f v).val) 1 : ℤ)| ≤ 1) :
    IsFibLegendreCordialLabeling G a b p f := by
  rw [isFibLegendreCordialLabeling_iff_of_prime]
  have hsum := edgeLabelCount_zero_add_one G a b hp2 (fun v ↦ (f v).val)
  refine ⟨hp2, ?_⟩
  have heq :
      (edgeLabelCount G a b p (fun v ↦ (f v).val) 0 : ℤ) -
        (edgeLabelCount G a b p (fun v ↦ (f v).val) 1 : ℤ) =
      (G.edgeFinset.card : ℤ) - 2 * (edgeLabelCount G a b p (fun v ↦ (f v).val) 1 : ℤ) := by
    omega
  rwa [heq]

/-- A finite simple graph `G` is an `(a, b)`-Fibonacci-Legendre cordial graph modulo `p` if `G`
is connected and admits an `(a, b)`-FLC labeling modulo `p`. -/
def IsFibLegendreCordialGraph {V : Type*} [Fintype V] (G : SimpleGraph V) (a b : ℤ)
    (p : ℕ) : Prop :=
  G.Connected ∧ ∃ f : V ≃ Fin (Fintype.card V), IsFibLegendreCordialLabeling G a b p f

@[simp]
lemma isFibLegendreCordialGraph_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (a b : ℤ)
    (p : ℕ) :
    IsFibLegendreCordialGraph G a b p ↔
      G.Connected ∧ ∃ f : V ≃ Fin (Fintype.card V), IsFibLegendreCordialLabeling G a b p f := by
  rfl

/-- Worked example: `SimpleGraph.cycleGraph 3` is a `(7, 4)`-FLC graph modulo `5`. -/
theorem isFibLegendreCordialGraph_cycleGraph_three_seven_four_five :
    IsFibLegendreCordialGraph (SimpleGraph.cycleGraph 3) 7 4 5 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨SimpleGraph.connected_cycleGraph_add_one,
    ⟨finCongr (Fintype.card_fin 3).symm, ?_⟩⟩
  apply isFibLegendreCordialLabeling_of_edgeFinset_card _ 7 4 (by decide)
  rw [edgeLabelCount_eq_filter_card]
  simp only [finCongr_apply, Fin.val_cast,
    inducedEdgeLabel_eq_ite_legendreSym 7 4 (by decide : 5 ≠ 2)]
  decide +revert

/-! ### 4. Legendre Symbol Identities and Periodic Block Counting -/

/-- Multiplicativity of the Legendre symbol `(a * b / p) = (a / p) * (b / p)`. -/
theorem legendreSym_mul_int (p : ℕ) [Fact p.Prime] (a b : ℤ) :
    legendreSym p (a * b) = legendreSym p a * legendreSym p b :=
  legendreSym.mul p a b

/-- Value of `(2 / p) = 1` when `p ≡ ±1 (mod 8)` for an odd prime `p`. -/
theorem legendreSym_two_eq_one_of_modEq_eight {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (h8 : (p : ℤ) ≡ 1 [ZMOD 8] ∨ (p : ℤ) ≡ -1 [ZMOD 8]) :
    legendreSym p 2 = 1 := by
  rw [legendreSym.at_two hp2]
  have hmod : p % 8 = 1 ∨ p % 8 = 7 := by
    rw [Int.ModEq, Int.ModEq] at h8
    omega
  have hcast : (p : ZMod 8) = ((p % 8 : ℕ) : ZMod 8) := by
    rw [← ZMod.natCast_mod p 8]
  change ZMod.χ₈ (p : ZMod 8) = 1
  rcases hmod with h1 | h7
  · rw [hcast, h1]; decide
  · rw [hcast, h7]; decide

/-- Value of `(2 / p) = -1` when `p ≡ ±3 (mod 8)` for an odd prime `p`. -/
theorem legendreSym_two_eq_neg_one_of_modEq_eight {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (h8 : (p : ℤ) ≡ 3 [ZMOD 8] ∨ (p : ℤ) ≡ -3 [ZMOD 8]) :
    legendreSym p 2 = -1 := by
  rw [legendreSym.at_two hp2]
  have hmod : p % 8 = 3 ∨ p % 8 = 5 := by
    rw [Int.ModEq, Int.ModEq] at h8
    omega
  have hcast : (p : ZMod 8) = ((p % 8 : ℕ) : ZMod 8) := by
    rw [← ZMod.natCast_mod p 8]
  change ZMod.χ₈ (p : ZMod 8) = -1
  rcases hmod with h3 | h5
  · rw [hcast, h3]; decide
  · rw [hcast, h5]; decide

/-- Combined modulo-`8` characterization of `(2 / p)` for an odd prime `p`. -/
theorem legendreSym_two_cases {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (((p : ℤ) ≡ 3 [ZMOD 8] ∨ (p : ℤ) ≡ -3 [ZMOD 8]) → legendreSym p 2 = -1) ∧
      (((p : ℤ) ≡ 1 [ZMOD 8] ∨ (p : ℤ) ≡ -1 [ZMOD 8]) → legendreSym p 2 = 1) :=
  ⟨legendreSym_two_eq_neg_one_of_modEq_eight hp2, legendreSym_two_eq_one_of_modEq_eight hp2⟩

lemma legendreSym_two_mul_of_modEq_eight {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (h8 : (p : ℤ) ≡ 1 [ZMOD 8] ∨ (p : ℤ) ≡ -1 [ZMOD 8]) (x : ℤ) :
    legendreSym p (2 * x) = legendreSym p x := by
  rw [legendreSym.mul, legendreSym_two_eq_one_of_modEq_eight hp2 h8, one_mul]

/-- Shift invariance of the count of indices `i < π_p(a, b)` with `(F_{i + s}(a, b) / p) = j`. -/
theorem card_filter_legendreSym_horadam_shift (a b : ℤ) (p : ℕ) [Fact p.Prime] (s : ℕ)
    (j : ℤ) :
    ((Finset.univ : Finset (Fin (Int.pisanoHoradam a b p))).filter
        fun i ↦ legendreSym p (abFib a b (i.val + s)) = j).card =
      (pisanoLegendreSet a b p j).card := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  set π := Int.pisanoHoradam a b p
  have hπ : 0 < π := Int.pisanoHoradam_pos a b hp
  refine Finset.card_bij (fun i _ ↦ (i.val + s) % π)
    (fun i hi ↦ ?_) (fun i₁ _ i₂ _ heq ↦ ?_) (fun ξ hξ ↦ ?_)
  · rw [Finset.mem_filter] at hi
    rw [mem_pisanoLegendreSet_iff]
    refine ⟨Nat.mod_lt _ hπ, ?_⟩
    rw [legendreSym_abFib_mod_period]
    exact hi.2
  · ext
    have h1 : i₁.val < π := i₁.isLt
    have h2 : i₂.val < π := i₂.isLt
    have hmod : (i₁.val + s) ≡ (i₂.val + s) [MOD π] := heq
    have hmod' : i₁.val ≡ i₂.val [MOD π] := Nat.ModEq.add_right_cancel' s hmod
    rwa [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod'
  · rw [mem_pisanoLegendreSet_iff] at hξ
    let r := (ξ + (π - s % π)) % π
    have hr_lt : r < π := Nat.mod_lt _ hπ
    have hcong : (r + s) % π = ξ := by
      have hs_lt : s % π < π := Nat.mod_lt _ hπ
      have hdiv : s % π + π * (s / π) = s := Nat.mod_add_div s π
      have h1 : r + s ≡ ξ + (π - s % π) + s [MOD π] :=
        (Nat.mod_modEq _ π).add_right s
      have h2 : ξ + (π - s % π) + s = ξ + π * (s / π + 1) := by
        rw [Nat.mul_add, mul_one]
        omega
      rw [h2] at h1
      have h3 : (r + s) % π = (ξ + π * (s / π + 1)) % π := h1
      rw [h3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hξ.1]
    refine ⟨⟨r, hr_lt⟩, ?_, hcong⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← legendreSym_abFib_mod_period a b p (r + s), hcong]
    exact hξ.2

/-- Over `q` full `(a, b)`-Pisano periods `Fin (q * π_p(a, b))`, the number of indices `k` with
`(F_{k + s}(a, b) / p) = j` equals `q * |\Lambda_j^p(a, b)|`. -/
theorem card_filter_legendreSym_horadam_mul_period (a b : ℤ) (p : ℕ) [Fact p.Prime]
    (q s : ℕ) (j : ℤ) :
    ((Finset.univ : Finset (Fin (q * Int.pisanoHoradam a b p))).filter
        fun k ↦ legendreSym p (abFib a b (k.val + s)) = j).card =
      q * (pisanoLegendreSet a b p j).card := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  set π := Int.pisanoHoradam a b p
  have hπ : 0 < π := Int.pisanoHoradam_pos a b hp
  let e : Fin q × Fin π ≃ Fin (q * π) :=
    { toFun := fun ⟨t, i⟩ ↦ ⟨i.val + t.val * π, by nlinarith [i.isLt, t.isLt]⟩
      invFun := fun k ↦ ⟨⟨k.val / π, (Nat.div_lt_iff_lt_mul hπ).mpr k.isLt⟩,
        ⟨k.val % π, Nat.mod_lt _ hπ⟩⟩
      left_inv := fun ⟨t, i⟩ ↦ by
        ext
        · simp [Nat.add_mul_div_right _ _ hπ, Nat.div_eq_of_lt i.isLt]
        · simp [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
      right_inv := fun k ↦ by
        ext
        simp [mul_comm _ π, Nat.mod_add_div] }
  have hcard :
      ((Finset.univ : Finset (Fin (q * π))).filter
          fun k ↦ legendreSym p (abFib a b (k.val + s)) = j).card =
        ((Finset.univ : Finset (Fin q × Fin π)).filter
          fun ti ↦ legendreSym p (abFib a b (ti.2.val + s)) = j).card := by
    refine Finset.card_bij (fun k _ ↦ e.symm k) (fun k hk ↦ ?_)
      (fun k₁ _ k₂ _ heq ↦ e.symm.injective heq) (fun ti hti ↦ ⟨e ti, ?_, e.symm_apply_apply ti⟩)
    · rw [Finset.mem_filter] at hk ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hval : (e.symm k).2.val + s + (e.symm k).1.val * π = k.val + s := by
        have := Nat.mod_add_div k.val π
        dsimp [e]
        linarith
      rw [← legendreSym_abFib_add_mul_period a b p (e.symm k).1.val ((e.symm k).2.val + s),
        hval]
      exact hk.2
    · rw [Finset.mem_filter] at hti ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hval : (e ti).val + s = (ti.2.val + s) + ti.1.val * π := by
        dsimp [e]
        ring
      rw [hval, legendreSym_abFib_add_mul_period]
      exact hti.2
  rw [hcard]
  have hprod :
      ((Finset.univ : Finset (Fin q × Fin π)).filter
          fun ti ↦ legendreSym p (abFib a b (ti.2.val + s)) = j) =
        (Finset.univ : Finset (Fin q)) ×ˢ
          ((Finset.univ : Finset (Fin π)).filter
            fun i ↦ legendreSym p (abFib a b (i.val + s)) = j) := by
    ext ⟨t, i⟩
    simp
  rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin,
    card_filter_legendreSym_horadam_shift]

end Papers.arxiv_2601_10561
