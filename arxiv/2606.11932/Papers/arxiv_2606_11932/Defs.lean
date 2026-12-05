module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sachin Sarode, Chetan Patil, and Vinayak Joshi,
"On $S$-prime and $S$-primary elements in multiplicative lattices", arXiv:2606.11932 (v1),
https://arxiv.org/abs/2606.11932. Original paper copyright (c) 2026 Sachin Sarode, Chetan Patil,
and Vinayak Joshi, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2606_11932/README.md.
-/

public import PaperLib.Order.MultiplicativeLattice.Basic
public import PaperLib.Order.MultiplicativeLattice.Constructions
public import PaperLib.Order.MultiplicativeLattice.Primary
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# Foundational Definitions for $S$-Prime and $S$-Primary Elements in Multiplicative Lattices

This module establishes the shared definitions and elementary calculus for `arXiv:2606.11932v1`
(*On $S$-prime and $S$-primary elements in multiplicative lattices* by Sachin Sarode, Chetan Patil,
and Vinayak Joshi) in `namespace Papers.arxiv_2606_11932`:

1. **Multiplicatively closed subsets (`IsMulClosed`)**: subsets `S ⊆ L` consisting of compact
   elements with `1 ∈ S`, `⊥ ∉ S`, and binary multiplicative closure, together with finite-product
   and power closure, non-degeneracy (`Nontrivial L`), and radical disjointness.
2. **$S$-prime and $S$-primary elements (`IsSPrime`, `sPrimeSpectrum`, `IsSPrimary`)**: definitions,
   unfolding APIs, `{1}` specializations recovering `IsPrime` and `IsPrimary`, hierarchy
   implications, and ascending chain stationarity (`IsStationaryChain`, `IsSStationaryChain`,
   `IsSStationary`).
3. **Weakly $S$-prime, $S$-compact, $S$-Noetherian, and weakly $S$-primary notions
   (`IsWeaklySPrime`, `IsSCompact`, `IsSNoetherian`, `IsWeaklySPrimary`)**: definitions, unfolding
   APIs, `{1}` specializations, hierarchy implications, and bottom-element witnesses.

## Main declarations

- `Papers.arxiv_2606_11932.IsMulClosed`,
  `Papers.arxiv_2606_11932.IsMulClosed.isCompactElement`,
  `Papers.arxiv_2606_11932.IsMulClosed.one_mem`,
  `Papers.arxiv_2606_11932.IsMulClosed.bot_not_mem`,
  `Papers.arxiv_2606_11932.IsMulClosed.mul_mem`,
  `Papers.arxiv_2606_11932.IsMulClosed.pow_mem`,
  `Papers.arxiv_2606_11932.IsMulClosed.ne_bot`,
  `Papers.arxiv_2606_11932.IsMulClosed.nontrivial`,
  `Papers.arxiv_2606_11932.IsMulClosed.isProper_of_forall_not_le`,
  `Papers.arxiv_2606_11932.IsMulClosed.finset_prod_mem`,
  `Papers.arxiv_2606_11932.IsMulClosed.not_le_radical_of_forall_not_le`.
- `Papers.arxiv_2606_11932.IsSPrime`, `Papers.arxiv_2606_11932.sPrimeSpectrum`,
  `Papers.arxiv_2606_11932.isSPrime_singleton_one_iff`,
  `Papers.arxiv_2606_11932.sPrimeSpectrum_singleton_one_eq`,
  `Papers.arxiv_2606_11932.isSPrime_of_isPrime`.
- `Papers.arxiv_2606_11932.IsSPrimary`, `Papers.arxiv_2606_11932.isSPrimary_iff_symm`,
  `Papers.arxiv_2606_11932.isSPrimary_singleton_one_iff`,
  `Papers.arxiv_2606_11932.IsSPrime.isSPrimary`,
  `Papers.arxiv_2606_11932.isSPrimary_of_isPrimary`,
  `Papers.arxiv_2606_11932.IsStationaryChain`,
  `Papers.arxiv_2606_11932.IsSStationaryChain`, `Papers.arxiv_2606_11932.IsSStationary`.
- `Papers.arxiv_2606_11932.IsWeaklySPrime`,
  `Papers.arxiv_2606_11932.isWeaklySPrime_singleton_one_iff`,
  `Papers.arxiv_2606_11932.IsSPrime.isWeaklySPrime`,
  `Papers.arxiv_2606_11932.isWeaklySPrime_bot`, `Papers.arxiv_2606_11932.IsSCompact`,
  `Papers.arxiv_2606_11932.isSCompact_of_isCompactElement`,
  `Papers.arxiv_2606_11932.IsSNoetherian`.
- `Papers.arxiv_2606_11932.IsWeaklySPrimary`,
  `Papers.arxiv_2606_11932.isWeaklySPrimary_iff_symm`,
  `Papers.arxiv_2606_11932.isWeaklySPrimary_singleton_one_iff`,
  `Papers.arxiv_2606_11932.IsSPrimary.isWeaklySPrimary`,
  `Papers.arxiv_2606_11932.IsWeaklySPrime.isWeaklySPrimary`,
  `Papers.arxiv_2606_11932.isWeaklySPrimary_bot`.

## Source correspondence

Corresponds to `On_S-prime_and_S-primary_elements_10June_2026.tex` (`arXiv:2606.11932v1`):
- Section 1 (lines 133, 138): `IsMulClosed` and its basic closure and non-degeneracy lemmas.
- Section 2 (lines 155–159): `IsSPrime`, `sPrimeSpectrum`, `isSPrime_singleton_one_iff`,
  `sPrimeSpectrum_singleton_one_eq`.
- Section 3 (lines 280–284, 354–358): `IsSPrimary`, `isSPrimary_singleton_one_iff`,
  `IsStationaryChain`, `IsSStationaryChain`, `IsSStationary`.
- Section 4 (lines 408–423, 576–578): `IsWeaklySPrime`, `isWeaklySPrime_singleton_one_iff`,
  `IsSPrime.isWeaklySPrime`, `IsSCompact`, `IsSNoetherian`.
- Section 5 (lines 740–755): `IsWeaklySPrimary`, `isWeaklySPrimary_singleton_one_iff`,
  `IsSPrimary.isWeaklySPrimary`, `IsWeaklySPrime.isWeaklySPrimary`.

## Formalization notes

- In Section 1, `S` is a multiplicatively closed subset of compact elements `L_*` satisfying
  `0 ∉ S` and `1 ∈ S`; `IsMulClosed` packages all four standing conditions explicitly so
  downstream statements carry self-contained hypotheses.
-/

public section

namespace Papers.arxiv_2606_11932

open MultiplicativeLattice
open scoped MultiplicativeLattice

/-! ### Multiplicatively Closed Subsets (`IsMulClosed`) -/

section IsMulClosedMonoid

variable {L : Type*} [Monoid L] [CompleteLattice L]

/-- A subset `S` of a complete lattice `L` with monoid multiplication is *multiplicatively closed*
if every element of `S` is compact, `1 ∈ S`, `⊥ ∉ S`, and `S` is closed under binary
multiplication. -/
def IsMulClosed (S : Set L) : Prop :=
  (∀ s ∈ S, IsCompactElement s) ∧ (1 : L) ∈ S ∧ (⊥ : L) ∉ S ∧
    ∀ ⦃a b : L⦄, a ∈ S → b ∈ S → a * b ∈ S

@[simp, grind =]
lemma isMulClosed_iff {S : Set L} :
    IsMulClosed S ↔
      (∀ s ∈ S, IsCompactElement s) ∧ (1 : L) ∈ S ∧ (⊥ : L) ∉ S ∧
        ∀ ⦃a b : L⦄, a ∈ S → b ∈ S → a * b ∈ S := Iff.rfl

/-- Unfolding equation for `IsMulClosed`. -/
lemma isMulClosed_def (S : Set L) :
    IsMulClosed S =
      ((∀ s ∈ S, IsCompactElement s) ∧ (1 : L) ∈ S ∧ (⊥ : L) ∉ S ∧
        ∀ ⦃a b : L⦄, a ∈ S → b ∈ S → a * b ∈ S) :=
  propext isMulClosed_iff

/-- Every element of a multiplicatively closed subset is compact. -/
lemma IsMulClosed.isCompactElement {S : Set L} (hS : IsMulClosed S) {s : L} (hs : s ∈ S) :
    IsCompactElement s :=
  hS.1 s hs

/-- A multiplicatively closed subset contains the multiplicative identity `1`. -/
lemma IsMulClosed.one_mem {S : Set L} (hS : IsMulClosed S) : (1 : L) ∈ S :=
  hS.2.1

/-- A multiplicatively closed subset does not contain the bottom element `⊥`. -/
lemma IsMulClosed.bot_not_mem {S : Set L} (hS : IsMulClosed S) : (⊥ : L) ∉ S :=
  hS.2.2.1

/-- A multiplicatively closed subset is closed under binary multiplication. -/
lemma IsMulClosed.mul_mem {S : Set L} (hS : IsMulClosed S) {a b : L} (ha : a ∈ S) (hb : b ∈ S) :
    a * b ∈ S :=
  hS.2.2.2 ha hb

/-- A multiplicatively closed subset is closed under natural-number powers. -/
lemma IsMulClosed.pow_mem {S : Set L} (hS : IsMulClosed S) {s : L} (hs : s ∈ S) (n : ℕ) :
    s ^ n ∈ S := by
  induction n with
  | zero => simpa using hS.one_mem
  | succ k ih =>
    rw [pow_succ]
    exact hS.mul_mem ih hs

/-- Every element of a multiplicatively closed subset is distinct from `⊥`. -/
lemma IsMulClosed.ne_bot {S : Set L} (hS : IsMulClosed S) {s : L} (hs : s ∈ S) : s ≠ ⊥ := by
  rintro rfl
  exact hS.bot_not_mem hs

/-- Any lattice admitting a multiplicatively closed subset is nontrivial since `1 ≠ ⊥`. -/
lemma IsMulClosed.nontrivial {S : Set L} (hS : IsMulClosed S) : Nontrivial L :=
  ⟨⟨1, ⊥, hS.ne_bot hS.one_mem⟩⟩

/-- Any element `p` disjoint from a multiplicatively closed subset `S` in the sense that
`∀ t ∈ S, ¬ t ≤ p` is proper (`p < ⊤`). -/
lemma IsMulClosed.isProper_of_forall_not_le {S : Set L} (hS : IsMulClosed S)
    {p : L} (hp : ∀ t ∈ S, ¬ t ≤ p) : IsProper p := by
  rw [isProper_iff, lt_top_iff_ne_top]
  rintro rfl
  exact hp 1 hS.one_mem le_top

end IsMulClosedMonoid

section IsMulClosedCommMonoid

/-- A multiplicatively closed subset of a commutative monoid lattice is closed under `Finset`
products. -/
lemma IsMulClosed.finset_prod_mem {ι M : Type*} [CommMonoid M] [CompleteLattice M] {S : Set M}
    (hS : IsMulClosed S) {t : Finset ι} {f : ι → M} (hf : ∀ i ∈ t, f i ∈ S) :
    (∏ i ∈ t, f i) ∈ S := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hS.one_mem
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact hS.mul_mem (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- In a commutative integral multiplicative lattice, if `∀ t ∈ S, ¬ t ≤ q` for a multiplicatively
closed subset `S`, then `¬ t ≤ radical q` for all `t ∈ S`. -/
lemma IsMulClosed.not_le_radical_of_forall_not_le {M : Type*} [CommMonoid M] [CompleteLattice M]
    [IsQuantale M] [IsIntegral M] {S : Set M} (hS : IsMulClosed S) {q : M}
    (hq : ∀ t ∈ S, ¬ t ≤ q) {t : M} (ht : t ∈ S) : ¬ t ≤ radical q := by
  intro hle
  obtain ⟨n, _, htn⟩ := (compact_le_radical_iff (hS.isCompactElement ht)).mp hle
  exact hq (t ^ n) (hS.pow_mem ht n) htn

end IsMulClosedCommMonoid

/-! ### `S`-Prime, `S`-Primary, Weakly `S`-Prime, and Weakly `S`-Primary Elements -/

section StationaryChain

/-- A sequence `f : ℕ → α` is *stationary* if it is eventually constant
(`∃ n, ∀ m ≥ n, f m = f n`). -/
def IsStationaryChain {α : Type*} (f : ℕ → α) : Prop :=
  ∃ n : ℕ, ∀ m ≥ n, f m = f n

@[simp, grind =]
lemma isStationaryChain_iff {α : Type*} {f : ℕ → α} :
    IsStationaryChain f ↔ ∃ n : ℕ, ∀ m ≥ n, f m = f n := Iff.rfl

lemma isStationaryChain_def {α : Type*} (f : ℕ → α) :
    IsStationaryChain f = (∃ n : ℕ, ∀ m ≥ n, f m = f n) :=
  propext isStationaryChain_iff

end StationaryChain

section SSpectrum

variable {L : Type*} [CommMonoid L] [CompleteLattice L]

/-! #### `S`-Prime Elements and `S`-Prime Spectrum -/

/-- A proper element `p` of `L` with `∀ t ∈ S, ¬ t ≤ p` is *`S`-prime* if there exists `s ∈ S` such
that for all `a, b : L`, `a * b ≤ p` implies `s * a ≤ p` or `s * b ≤ p`. -/
def IsSPrime (S : Set L) (p : L) : Prop :=
  IsProper p ∧ (∀ t ∈ S, ¬ t ≤ p) ∧ ∃ s ∈ S, ∀ a b : L, a * b ≤ p → s * a ≤ p ∨ s * b ≤ p

@[simp, grind =]
lemma isSPrime_iff {S : Set L} {p : L} :
    IsSPrime S p ↔
      p < ⊤ ∧ (∀ t ∈ S, ¬ t ≤ p) ∧
        ∃ s ∈ S, ∀ a b : L, a * b ≤ p → s * a ≤ p ∨ s * b ≤ p := Iff.rfl

/-- Unfolding equation for `IsSPrime`. -/
lemma isSPrime_def (S : Set L) (p : L) :
    IsSPrime S p =
      (IsProper p ∧ (∀ t ∈ S, ¬ t ≤ p) ∧
        ∃ s ∈ S, ∀ a b : L, a * b ≤ p → s * a ≤ p ∨ s * b ≤ p) :=
  propext (isSPrime_iff.trans (and_congr_left' isProper_iff.symm))

/-- Every `S`-prime element is proper (`p < ⊤`). -/
lemma IsSPrime.isProper {S : Set L} {p : L} (hp : IsSPrime S p) : IsProper p :=
  hp.1

/-- No element of `S` lies below an `S`-prime element `p`. -/
lemma IsSPrime.not_le {S : Set L} {p : L} (hp : IsSPrime S p) {t : L} (ht : t ∈ S) : ¬ t ≤ p :=
  hp.2.1 t ht

/-- Witness extraction for `IsSPrime`. -/
lemma IsSPrime.exists_mul_le {S : Set L} {p : L} (hp : IsSPrime S p) :
    ∃ s ∈ S, ∀ a b : L, a * b ≤ p → s * a ≤ p ∨ s * b ≤ p :=
  hp.2.2

/-- The *`S`-prime spectrum* `Spec_S(L)` of `L`, consisting of all `S`-prime elements of `L`. -/
def sPrimeSpectrum (S : Set L) : Set L :=
  {p : L | IsSPrime S p}

@[simp, grind =]
lemma mem_sPrimeSpectrum_iff {S : Set L} {p : L} :
    p ∈ sPrimeSpectrum S ↔ IsSPrime S p := Iff.rfl

/-- Unfolding equation for `sPrimeSpectrum`. -/
lemma sPrimeSpectrum_def (S : Set L) :
    sPrimeSpectrum S = {p : L | IsSPrime S p} := by
  ext p
  exact mem_sPrimeSpectrum_iff

/-- For `S = {1}` in an integral lattice (`1 = ⊤`), `S`-prime elements coincide with prime elements.
-/
lemma isSPrime_singleton_one_iff [IsIntegral L] {p : L} :
    IsSPrime ({(1 : L)} : Set L) p ↔ IsPrime p := by
  rw [isSPrime_iff, isPrime_iff]
  refine ⟨fun ⟨hp, _, s, hs, hmul⟩ ↦ ⟨hp, ?_⟩, fun ⟨hp, hmul⟩ ↦ ⟨hp, ?_, 1, rfl, ?_⟩⟩
  · rw [Set.mem_singleton_iff.mp hs] at hmul
    simpa using hmul
  · rintro t rfl
    rw [one_eq_top]
    exact hp.not_ge
  · simpa using hmul

/-- For `S = {1}` in an integral lattice (`1 = ⊤`), `sPrimeSpectrum {1}` equals the set of prime
elements of `L`. -/
lemma sPrimeSpectrum_singleton_one_eq [IsIntegral L] :
    sPrimeSpectrum ({(1 : L)} : Set L) = {p : L | IsPrime p} := by
  ext p
  exact isSPrime_singleton_one_iff

/-- Every prime element disjoint from `S` (with `1 ∈ S`) is `S`-prime. -/
lemma isSPrime_of_isPrime {S : Set L} (h1 : (1 : L) ∈ S) {p : L} (hp : IsPrime p)
    (hdisj : ∀ t ∈ S, ¬ t ≤ p) : IsSPrime S p := by
  rw [isPrime_iff] at hp
  exact ⟨hp.1, hdisj, 1, h1, by simpa using hp.2⟩

/-! #### `S`-Primary Elements and `S`-Stationary Chains -/

/-- A proper element `q` of `L` with `∀ t ∈ S, ¬ t ≤ q` is *`S`-primary* if there exists `s ∈ S`
such that for all `c, d : L`, `c * d ≤ q` implies `s * c ≤ q` or `s * d ≤ radical q`. -/
def IsSPrimary (S : Set L) (q : L) : Prop :=
  IsProper q ∧ (∀ t ∈ S, ¬ t ≤ q) ∧
    ∃ s ∈ S, ∀ c d : L, c * d ≤ q → s * c ≤ q ∨ s * d ≤ radical q

@[simp, grind =]
lemma isSPrimary_iff {S : Set L} {q : L} :
    IsSPrimary S q ↔
      q < ⊤ ∧ (∀ t ∈ S, ¬ t ≤ q) ∧
        ∃ s ∈ S, ∀ c d : L, c * d ≤ q → s * c ≤ q ∨ s * d ≤ radical q := Iff.rfl

/-- Unfolding equation for `IsSPrimary`. -/
lemma isSPrimary_def (S : Set L) (q : L) :
    IsSPrimary S q =
      (IsProper q ∧ (∀ t ∈ S, ¬ t ≤ q) ∧
        ∃ s ∈ S, ∀ c d : L, c * d ≤ q → s * c ≤ q ∨ s * d ≤ radical q) :=
  propext (isSPrimary_iff.trans (and_congr_left' isProper_iff.symm))

/-- Symmetric characterization of `IsSPrimary`. -/
lemma isSPrimary_iff_symm {S : Set L} {q : L} :
    IsSPrimary S q ↔
      IsProper q ∧ (∀ t ∈ S, ¬ t ≤ q) ∧
        ∃ s ∈ S, ∀ c d : L, c * d ≤ q → s * c ≤ radical q ∨ s * d ≤ q := by
  rw [isSPrimary_iff, isProper_iff]
  refine and_congr_right' (and_congr_right' (exists_congr fun s ↦ and_congr_right' ?_))
  exact ⟨fun h c d hcd ↦ (h d c (mul_comm d c ▸ hcd)).symm,
    fun h c d hcd ↦ (h d c (mul_comm d c ▸ hcd)).symm⟩

/-- Every `S`-primary element is proper (`q < ⊤`). -/
lemma IsSPrimary.isProper {S : Set L} {q : L} (hq : IsSPrimary S q) : IsProper q :=
  hq.1

/-- No element of `S` lies below an `S`-primary element `q`. -/
lemma IsSPrimary.not_le {S : Set L} {q : L} (hq : IsSPrimary S q) {t : L} (ht : t ∈ S) :
    ¬ t ≤ q :=
  hq.2.1 t ht

/-- Witness extraction for `IsSPrimary`. -/
lemma IsSPrimary.exists_mul_le {S : Set L} {q : L} (hq : IsSPrimary S q) :
    ∃ s ∈ S, ∀ c d : L, c * d ≤ q → s * c ≤ q ∨ s * d ≤ radical q :=
  hq.2.2

/-- For `S = {1}` in an integral lattice (`1 = ⊤`), `S`-primary elements coincide with primary
elements. -/
lemma isSPrimary_singleton_one_iff [IsIntegral L] {q : L} :
    IsSPrimary ({(1 : L)} : Set L) q ↔ IsPrimary q := by
  rw [isSPrimary_iff, isPrimary_iff]
  refine ⟨fun ⟨hq, _, s, hs, hmul⟩ ↦ ⟨hq, ?_⟩, fun ⟨hq, hmul⟩ ↦ ⟨hq, ?_, 1, rfl, ?_⟩⟩
  · rw [Set.mem_singleton_iff.mp hs] at hmul
    simpa using hmul
  · rintro t rfl
    rw [one_eq_top]
    exact hq.not_ge
  · simpa using hmul

/-- Every `S`-prime element in a compactly generated lattice is `S`-primary. -/
lemma IsSPrime.isSPrimary [IsCompactlyGenerated L] {S : Set L} {p : L} (hp : IsSPrime S p) :
    IsSPrimary S p := by
  obtain ⟨s, hs, hmul⟩ := hp.exists_mul_le
  exact ⟨hp.isProper, fun _ ht ↦ hp.not_le ht, s, hs, fun c d hcd ↦
    (hmul c d hcd).imp id fun hsd ↦ hsd.trans (le_radical p)⟩

/-- Every primary element disjoint from `S` (with `1 ∈ S`) is `S`-primary. -/
lemma isSPrimary_of_isPrimary {S : Set L} (h1 : (1 : L) ∈ S) {q : L} (hq : IsPrimary q)
    (hdisj : ∀ t ∈ S, ¬ t ≤ q) : IsSPrimary S q := by
  rw [isPrimary_iff] at hq
  exact ⟨hq.1, hdisj, 1, h1, by simpa using hq.2⟩

/-- A sequence `f : ℕ → L` is *`S`-stationary* if there exist `s ∈ S` and `n : ℕ` such that
`s * f m ≤ f n` for all `m ≥ n`. -/
def IsSStationaryChain (S : Set L) (f : ℕ → L) : Prop :=
  ∃ s ∈ S, ∃ n : ℕ, ∀ m ≥ n, s * f m ≤ f n

@[simp, grind =]
lemma isSStationaryChain_iff {S : Set L} {f : ℕ → L} :
    IsSStationaryChain S f ↔ ∃ s ∈ S, ∃ n : ℕ, ∀ m ≥ n, s * f m ≤ f n := Iff.rfl

/-- Unfolding equation for `IsSStationaryChain`. -/
lemma isSStationaryChain_def (S : Set L) (f : ℕ → L) :
    IsSStationaryChain S f = (∃ s ∈ S, ∃ n : ℕ, ∀ m ≥ n, s * f m ≤ f n) :=
  propext isSStationaryChain_iff

/-- Every stationary chain in `L` is `S`-stationary whenever `1 ∈ S`. -/
lemma IsStationaryChain.isSStationaryChain {S : Set L} (h1 : (1 : L) ∈ S) {f : ℕ → L}
    (hf : IsStationaryChain f) : IsSStationaryChain S f := by
  obtain ⟨n, hn⟩ := isStationaryChain_iff.mp hf
  exact ⟨1, h1, n, fun m hm ↦ by rw [one_mul, hn m hm]⟩

/-- A lattice `L` satisfies the *`S`-stationary property* if every ascending chain `f : ℕ → L` is
`S`-stationary. -/
def IsSStationary (S : Set L) : Prop :=
  ∀ f : ℕ → L, Monotone f → IsSStationaryChain S f

@[simp, grind =]
lemma isSStationary_iff {S : Set L} :
    IsSStationary S ↔ ∀ f : ℕ → L, Monotone f → IsSStationaryChain S f := Iff.rfl

/-- Unfolding equation for `IsSStationary`. -/
lemma isSStationary_def (S : Set L) :
    IsSStationary S = (∀ f : ℕ → L, Monotone f → IsSStationaryChain S f) :=
  propext isSStationary_iff

/-! #### Weakly `S`-Prime, `S`-Compact, and `S`-Noetherian Notions -/

/-- A proper element `p` of `L` with `∀ t ∈ S, ¬ t ≤ p` is *weakly `S`-prime* if there exists
`s ∈ S` such that for all `a, b : L`, `a * b ≠ ⊥` and `a * b ≤ p` imply `s * a ≤ p` or
`s * b ≤ p`. -/
def IsWeaklySPrime (S : Set L) (p : L) : Prop :=
  IsProper p ∧ (∀ t ∈ S, ¬ t ≤ p) ∧
    ∃ s ∈ S, ∀ a b : L, a * b ≠ ⊥ → a * b ≤ p → s * a ≤ p ∨ s * b ≤ p

@[simp, grind =]
lemma isWeaklySPrime_iff {S : Set L} {p : L} :
    IsWeaklySPrime S p ↔
      p < ⊤ ∧ (∀ t ∈ S, ¬ t ≤ p) ∧
        ∃ s ∈ S, ∀ a b : L, a * b ≠ ⊥ → a * b ≤ p → s * a ≤ p ∨ s * b ≤ p := Iff.rfl

/-- Unfolding equation for `IsWeaklySPrime`. -/
lemma isWeaklySPrime_def (S : Set L) (p : L) :
    IsWeaklySPrime S p =
      (IsProper p ∧ (∀ t ∈ S, ¬ t ≤ p) ∧
        ∃ s ∈ S, ∀ a b : L, a * b ≠ ⊥ → a * b ≤ p → s * a ≤ p ∨ s * b ≤ p) :=
  propext (isWeaklySPrime_iff.trans (and_congr_left' isProper_iff.symm))

/-- Every weakly `S`-prime element is proper (`p < ⊤`). -/
lemma IsWeaklySPrime.isProper {S : Set L} {p : L} (hp : IsWeaklySPrime S p) : IsProper p :=
  hp.1

/-- No element of `S` lies below a weakly `S`-prime element `p`. -/
lemma IsWeaklySPrime.not_le {S : Set L} {p : L} (hp : IsWeaklySPrime S p) {t : L} (ht : t ∈ S) :
    ¬ t ≤ p :=
  hp.2.1 t ht

/-- Witness extraction for `IsWeaklySPrime`. -/
lemma IsWeaklySPrime.exists_mul_le {S : Set L} {p : L} (hp : IsWeaklySPrime S p) :
    ∃ s ∈ S, ∀ a b : L, a * b ≠ ⊥ → a * b ≤ p → s * a ≤ p ∨ s * b ≤ p :=
  hp.2.2

/-- For `S = {1}` in an integral lattice (`1 = ⊤`), weakly `S`-prime elements coincide with weakly
prime elements. -/
lemma isWeaklySPrime_singleton_one_iff [IsIntegral L] {p : L} :
    IsWeaklySPrime ({(1 : L)} : Set L) p ↔ IsWeaklyPrime p := by
  rw [isWeaklySPrime_iff, isWeaklyPrime_iff]
  refine ⟨fun ⟨hp, _, s, hs, hmul⟩ ↦ ⟨hp, ?_⟩, fun ⟨hp, hmul⟩ ↦ ⟨hp, ?_, 1, rfl, ?_⟩⟩
  · rw [Set.mem_singleton_iff.mp hs] at hmul
    simpa using hmul
  · rintro t rfl
    rw [one_eq_top]
    exact hp.not_ge
  · simpa using hmul

/-- Every `S`-prime element is weakly `S`-prime. -/
lemma IsSPrime.isWeaklySPrime {S : Set L} {p : L} (hp : IsSPrime S p) : IsWeaklySPrime S p := by
  obtain ⟨s, hs, hmul⟩ := hp.exists_mul_le
  exact ⟨hp.isProper, fun _ ht ↦ hp.not_le ht, s, hs, fun a b _ hab ↦ hmul a b hab⟩

/-- For any multiplicatively closed subset `S`, `⊥` is weakly `S`-prime. -/
lemma isWeaklySPrime_bot {S : Set L} (hS : IsMulClosed S) :
    IsWeaklySPrime S (⊥ : L) := by
  have hdisj : ∀ t ∈ S, ¬ t ≤ (⊥ : L) := fun t ht hle ↦ hS.ne_bot ht (le_bot_iff.mp hle)
  exact ⟨hS.isProper_of_forall_not_le hdisj, hdisj, 1, hS.one_mem,
    fun _ _ hne hle ↦ absurd (le_bot_iff.mp hle) hne⟩

/-- An element `a` of `L` is *`S`-compact* if there exist a compact element `b` of `L` and `s ∈ S`
such that `s * a ≤ b` and `b ≤ a`. -/
def IsSCompact (S : Set L) (a : L) : Prop :=
  ∃ b : L, IsCompactElement b ∧ ∃ s ∈ S, s * a ≤ b ∧ b ≤ a

@[simp, grind =]
lemma isSCompact_iff {S : Set L} {a : L} :
    IsSCompact S a ↔ ∃ b : L, IsCompactElement b ∧ ∃ s ∈ S, s * a ≤ b ∧ b ≤ a := Iff.rfl

/-- Unfolding equation for `IsSCompact`. -/
lemma isSCompact_def (S : Set L) (a : L) :
    IsSCompact S a = (∃ b : L, IsCompactElement b ∧ ∃ s ∈ S, s * a ≤ b ∧ b ≤ a) :=
  propext isSCompact_iff

/-- Every compact element of `L` is `S`-compact whenever `1 ∈ S`. -/
lemma isSCompact_of_isCompactElement {S : Set L} {a : L}
    (ha : IsCompactElement a) (h1 : (1 : L) ∈ S) : IsSCompact S a :=
  ⟨a, ha, 1, h1, by simp⟩

/-- A lattice `L` is *`S`-Noetherian* if every element of `L` is `S`-compact. -/
def IsSNoetherian (S : Set L) : Prop :=
  ∀ a : L, IsSCompact S a

@[simp, grind =]
lemma isSNoetherian_iff {S : Set L} :
    IsSNoetherian S ↔ ∀ a : L, IsSCompact S a := Iff.rfl

/-- Unfolding equation for `IsSNoetherian`. -/
lemma isSNoetherian_def (S : Set L) :
    IsSNoetherian S = (∀ a : L, IsSCompact S a) :=
  propext isSNoetherian_iff

/-! #### Weakly `S`-Primary Elements -/

/-- A proper element `q` of `L` with `∀ t ∈ S, ¬ t ≤ q` is *weakly `S`-primary* if there exists
`s ∈ S` such that for all `c, d : L`, `c * d ≠ ⊥` and `c * d ≤ q` imply `s * c ≤ q` or
`s * d ≤ radical q`. -/
def IsWeaklySPrimary (S : Set L) (q : L) : Prop :=
  IsProper q ∧ (∀ t ∈ S, ¬ t ≤ q) ∧
    ∃ s ∈ S, ∀ c d : L, c * d ≠ ⊥ → c * d ≤ q → s * c ≤ q ∨ s * d ≤ radical q

@[simp, grind =]
lemma isWeaklySPrimary_iff {S : Set L} {q : L} :
    IsWeaklySPrimary S q ↔
      q < ⊤ ∧ (∀ t ∈ S, ¬ t ≤ q) ∧
        ∃ s ∈ S, ∀ c d : L, c * d ≠ ⊥ → c * d ≤ q → s * c ≤ q ∨ s * d ≤ radical q := Iff.rfl

/-- Unfolding equation for `IsWeaklySPrimary`. -/
lemma isWeaklySPrimary_def (S : Set L) (q : L) :
    IsWeaklySPrimary S q =
      (IsProper q ∧ (∀ t ∈ S, ¬ t ≤ q) ∧
        ∃ s ∈ S, ∀ c d : L, c * d ≠ ⊥ → c * d ≤ q → s * c ≤ q ∨ s * d ≤ radical q) :=
  propext (isWeaklySPrimary_iff.trans (and_congr_left' isProper_iff.symm))

/-- Symmetric characterization of `IsWeaklySPrimary`. -/
lemma isWeaklySPrimary_iff_symm {S : Set L} {q : L} :
    IsWeaklySPrimary S q ↔
      IsProper q ∧ (∀ t ∈ S, ¬ t ≤ q) ∧
        ∃ s ∈ S, ∀ c d : L, c * d ≠ ⊥ → c * d ≤ q → s * c ≤ radical q ∨ s * d ≤ q := by
  rw [isWeaklySPrimary_iff, isProper_iff]
  refine and_congr_right' (and_congr_right' (exists_congr fun s ↦ and_congr_right' ?_))
  exact ⟨fun h c d hne hcd ↦ (h d c (mul_comm d c ▸ hne) (mul_comm d c ▸ hcd)).symm,
    fun h c d hne hcd ↦ (h d c (mul_comm d c ▸ hne) (mul_comm d c ▸ hcd)).symm⟩

/-- Every weakly `S`-primary element is proper (`q < ⊤`). -/
lemma IsWeaklySPrimary.isProper {S : Set L} {q : L} (hq : IsWeaklySPrimary S q) : IsProper q :=
  hq.1

/-- No element of `S` lies below a weakly `S`-primary element `q`. -/
lemma IsWeaklySPrimary.not_le {S : Set L} {q : L} (hq : IsWeaklySPrimary S q) {t : L}
    (ht : t ∈ S) : ¬ t ≤ q :=
  hq.2.1 t ht

/-- Witness extraction for `IsWeaklySPrimary`. -/
lemma IsWeaklySPrimary.exists_mul_le {S : Set L} {q : L} (hq : IsWeaklySPrimary S q) :
    ∃ s ∈ S, ∀ c d : L, c * d ≠ ⊥ → c * d ≤ q → s * c ≤ q ∨ s * d ≤ radical q :=
  hq.2.2

/-- For `S = {1}` in an integral lattice (`1 = ⊤`), weakly `S`-primary elements coincide with
weakly primary elements. -/
lemma isWeaklySPrimary_singleton_one_iff [IsIntegral L] {q : L} :
    IsWeaklySPrimary ({(1 : L)} : Set L) q ↔ IsWeaklyPrimary q := by
  rw [isWeaklySPrimary_iff, isWeaklyPrimary_iff]
  refine ⟨fun ⟨hq, _, s, hs, hmul⟩ ↦ ⟨hq, ?_⟩, fun ⟨hq, hmul⟩ ↦ ⟨hq, ?_, 1, rfl, ?_⟩⟩
  · rw [Set.mem_singleton_iff.mp hs] at hmul
    simpa using hmul
  · rintro t rfl
    rw [one_eq_top]
    exact hq.not_ge
  · simpa using hmul

/-- Every `S`-primary element is weakly `S`-primary. -/
lemma IsSPrimary.isWeaklySPrimary {S : Set L} {q : L} (hq : IsSPrimary S q) :
    IsWeaklySPrimary S q := by
  obtain ⟨s, hs, hmul⟩ := hq.exists_mul_le
  exact ⟨hq.isProper, fun _ ht ↦ hq.not_le ht, s, hs, fun c d _ hcd ↦ hmul c d hcd⟩

/-- Every weakly `S`-prime element in a compactly generated lattice is weakly `S`-primary. -/
lemma IsWeaklySPrime.isWeaklySPrimary [IsCompactlyGenerated L] {S : Set L} {p : L}
    (hp : IsWeaklySPrime S p) : IsWeaklySPrimary S p := by
  obtain ⟨s, hs, hmul⟩ := hp.exists_mul_le
  exact ⟨hp.isProper, fun _ ht ↦ hp.not_le ht, s, hs, fun c d hne hcd ↦
    (hmul c d hne hcd).imp id fun hsd ↦ hsd.trans (le_radical p)⟩

/-- For any multiplicatively closed subset `S`, `⊥` is weakly `S`-primary. -/
lemma isWeaklySPrimary_bot {S : Set L} (hS : IsMulClosed S) :
    IsWeaklySPrimary S (⊥ : L) := by
  have hdisj : ∀ t ∈ S, ¬ t ≤ (⊥ : L) := fun t ht hle ↦ hS.ne_bot ht (le_bot_iff.mp hle)
  exact ⟨hS.isProper_of_forall_not_le hdisj, hdisj, 1, hS.one_mem,
    fun _ _ hne hle ↦ absurd (le_bot_iff.mp hle) hne⟩

end SSpectrum

end Papers.arxiv_2606_11932
