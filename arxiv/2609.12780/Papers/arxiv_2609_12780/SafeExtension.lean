module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Boon Suan Ho,
"A 4AP-free permutation of the positive integers", arXiv:2609.12780 (v1),
https://arxiv.org/abs/2609.12780v1. Original paper copyright (c) 2026 Boon Suan Ho,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2609_12780/README.md.
-/

public import Papers.arxiv_2609_12780.BitsOrder
public import Papers.arxiv_2609_12780.ProgressionOrder

/-!
# Safe Prefix Words and the Recursive Safe Extension Procedure

This file formalizes the word-completion order `Nat.bitsCompletionLt`, safe finite words
`Nat.IsSafeBitsWord`, the base safety lemma for reverse `Nat.bitsLt`-sorted finite sets, parity
normalization of words and target sets, and the computable recursive safe-word extension procedure
`Nat.extendBitsWord` from Boon Suan Ho, *A 4AP-free permutation of the positive integers*
(`arXiv:2609.12780v1`).

Given a duplicate-free finite word `P : List ℕ`, its completion `Nat.bitsCompletionLt P` places the
entries of `P` first in word order and orders all remaining natural numbers by `Nat.bitsLt`. The
word `P` is *safe* (`Nat.IsSafeBitsWord P`) if `P` has no repeated entries and its completion order
is 4AP-free. Every finite set listed in reverse `Nat.bitsLt` order (`Finset.reverseBitsWord`) is
safe, and any safe word `P` extends to a safe word `Nat.extendBitsWord P T` having `P` as a prefix
and containing every element of any prescribed finite target set `T : Finset ℕ`.

## Main declarations

* `Nat.isThreeAPFreeOrder_bitsLt`, `Nat.isThreeAPFreeOrder_flip_bitsLt`,
  `Nat.isFourAPFreeOrder_bitsLt`, `Nat.isFourAPFreeOrder_flip_bitsLt`: 3AP-freeness and
  4AP-freeness of `Nat.bitsLt` and its dual.
* `Nat.bitsCompletionLt`, `Nat.instDecidableRelBitsCompletionLt`,
  `Nat.isStrictTotalOrder_bitsCompletionLt`: completion order $\mathcal{C}(P)$ placing `P` before
  `ℕ \ P` ordered by `Nat.bitsLt`.
* `Nat.IsSafeBitsWord`, `Finset.isSafeBitsWord_reverseBitsWord`, `Nat.isSafeBitsWord_nil`,
  `Nat.isSafeBitsWord_singleton`, `Nat.isSafeBitsWord_zero_singleton`: safe duplicate-free words
  and safety of reverse `Nat.bitsLt`-sorted finite sets.
* `Nat.evenSubword`, `Nat.oddSubword`, `Nat.bitsCompletionLt_two_mul_iff`,
  `Nat.bitsCompletionLt_two_mul_add_one_iff`, `Nat.IsSafeBitsWord.evenSubword`,
  `Nat.IsSafeBitsWord.oddSubword`, `Nat.evenSubword_spliced`, `Nat.oddSubword_spliced`: parity
  subword normalization, completion pullback equivalences, and spliced-word parity projections.
* `Nat.maxWordEntry`, `Finset.evenHalfPreimage`, `Finset.oddHalfPreimage`, `Nat.extendBitsWord`,
  `Nat.extendBitsWord_of_maxWordEntry_eq_zero`, `Nat.extendBitsWord_of_maxWordEntry_pos`:
  maximum-entry measure, parity target preimages, and computable safe extension procedure.
* `Nat.bitsCompletionLt_spliced_of_odd_of_even_of_le`,
  `Nat.bitsCompletionLt_extendBitsWord_of_odd_of_even_of_le`: mixed-parity precedence for unused
  even and odd integers satisfying `y ≤ 2 * x`.
* `Nat.isSafeBitsWord_extendBitsWord`, `Nat.prefix_extendBitsWord`,
  `Nat.mem_extendBitsWord_of_mem`, `Nat.exists_safeBitsWord_extension`: full correctness of
  `Nat.extendBitsWord` and the safe extension theorem, plus concrete benchmark evaluations up to
  `[0, 1, 3, 2]`.

## Source correspondence

* 3AP-freeness and 4AP-freeness of `◁` and its dual (`4ap.tex`, lines 109–116):
  `Nat.isThreeAPFreeOrder_bitsLt`, `Nat.isThreeAPFreeOrder_flip_bitsLt`,
  `Nat.isFourAPFreeOrder_bitsLt`, `Nat.isFourAPFreeOrder_flip_bitsLt`.
* Completion order $\mathcal{C}(P)$ and safe words (`4ap.tex`, lines 123–126):
  `Nat.bitsCompletionLt`, `Nat.IsSafeBitsWord`.
* Lemma 1 (`\label{lem:base}`, `4ap.tex`, lines 134–155):
  `Finset.isSafeBitsWord_reverseBitsWord`, `Nat.isSafeBitsWord_singleton`.
* Parity normalization and self-similar completion pullbacks (`4ap.tex`, lines 177–189, 206–208,
  254–260): `Nat.evenSubword`, `Nat.oddSubword`, `Nat.bitsCompletionLt_two_mul_iff`,
  `Nat.bitsCompletionLt_two_mul_add_one_iff`, `Nat.IsSafeBitsWord.evenSubword`,
  `Nat.IsSafeBitsWord.oddSubword`, `Nat.evenSubword_spliced`, `Nat.oddSubword_spliced`,
  `Nat.maxWordEntry_evenSubword_lt`, `Nat.maxWordEntry_oddSubword_lt`.
* Algorithm 1 (`\label{alg:extend}`, `4ap.tex`, lines 192–230, 335–346):
  `Nat.maxWordEntry`, `Finset.evenHalfPreimage`, `Finset.oddHalfPreimage`, `Nat.extendBitsWord`,
  `Nat.extendBitsWord_of_maxWordEntry_eq_zero`, `Nat.extendBitsWord_of_maxWordEntry_pos`,
  `Nat.extendBitsWord_benchmark_two`.
* Mixed-parity precedence `\eqref{eq:odd-even}` (`4ap.tex`, lines 270–278):
  `Nat.bitsCompletionLt_spliced_of_odd_of_even_of_le`,
  `Nat.bitsCompletionLt_extendBitsWord_of_odd_of_even_of_le`.
* Lemma 2 (`\label{lem:extend}`, `4ap.tex`, lines 162–313):
  `Nat.isSafeBitsWord_extendBitsWord`, `Nat.prefix_extendBitsWord`,
  `Nat.mem_extendBitsWord_of_mem`, `Nat.exists_safeBitsWord_extension`.
-/

@[expose] public section

namespace Papers.arxiv_2609_12780

namespace Nat

/-! ### 3AP-freeness and 4AP-freeness of `Nat.bitsLt` -/

/-- The binary least-significant-bit order `Nat.bitsLt` contains no monotone three-term arithmetic
progression with nonzero integer common difference. -/
theorem isThreeAPFreeOrder_bitsLt : IsThreeAPFreeOrder bitsLt := by
  rw [isThreeAPFreeOrder_iff]
  rintro ⟨a, b, c, r, hr, hb, hc, hab, hbc⟩
  exact not_bitsLt_threeAP hr hb hc ⟨hab, hbc⟩

/-- The dual order `flip Nat.bitsLt` contains no monotone three-term arithmetic progression with
nonzero integer common difference. -/
theorem isThreeAPFreeOrder_flip_bitsLt : IsThreeAPFreeOrder (flip bitsLt) :=
  isThreeAPFreeOrder_flip_iff.mpr isThreeAPFreeOrder_bitsLt

/-- The binary least-significant-bit order `Nat.bitsLt` is 4AP-free. -/
theorem isFourAPFreeOrder_bitsLt : IsFourAPFreeOrder bitsLt :=
  isThreeAPFreeOrder_bitsLt.isFourAPFreeOrder

/-- The dual order `flip Nat.bitsLt` is 4AP-free. -/
theorem isFourAPFreeOrder_flip_bitsLt : IsFourAPFreeOrder (flip bitsLt) :=
  isThreeAPFreeOrder_flip_bitsLt.isFourAPFreeOrder

/-! ### Completion order `Nat.bitsCompletionLt` and safe words `Nat.IsSafeBitsWord` -/

/-- The completion order of a finite word `P : List ℕ` with respect to `Nat.bitsLt`: elements of
`P` come first ordered by first occurrence, every element of `P` precedes every element outside
`P`, and elements outside `P` are ordered by `Nat.bitsLt`. -/
def bitsCompletionLt (P : List ℕ) (x y : ℕ) : Prop :=
  orderCompletionLt bitsLt P x y

/-- Propositional unfolding equality for `Nat.bitsCompletionLt`. -/
theorem bitsCompletionLt_def (P : List ℕ) (x y : ℕ) :
    bitsCompletionLt P x y = orderCompletionLt bitsLt P x y := rfl

/-- Computable decidability instance for `Nat.bitsCompletionLt P`. -/
instance instDecidableRelBitsCompletionLt (P : List ℕ) : DecidableRel (bitsCompletionLt P) :=
  fun x y ↦ inferInstanceAs (Decidable (orderCompletionLt bitsLt P x y))

/-- Completing `Nat.bitsLt` by any duplicate-free prefix `P` yields a strict total order on `ℕ`. -/
theorem isStrictTotalOrder_bitsCompletionLt {P : List ℕ} (hP : P.Nodup) :
    IsStrictTotalOrder ℕ (bitsCompletionLt P) :=
  isStrictTotalOrder_orderCompletionLt bitsLt hP

/-- Irreflexivity of `Nat.bitsCompletionLt P` for a duplicate-free word `P`. -/
theorem bitsCompletionLt_irrefl {P : List ℕ} (hP : P.Nodup) (x : ℕ) : ¬ bitsCompletionLt P x x :=
  orderCompletionLt_irrefl bitsLt hP x

/-- Asymmetry of `Nat.bitsCompletionLt P` for a duplicate-free word `P`. -/
theorem bitsCompletionLt_asymm {P : List ℕ} (hP : P.Nodup) {x y : ℕ}
    (hxy : bitsCompletionLt P x y) : ¬ bitsCompletionLt P y x :=
  orderCompletionLt_asymm hP hxy

/-- Transitivity of `Nat.bitsCompletionLt P` for a duplicate-free word `P`. -/
theorem bitsCompletionLt_trans {P : List ℕ} (hP : P.Nodup) {x y z : ℕ}
    (hxy : bitsCompletionLt P x y) (hyz : bitsCompletionLt P y z) : bitsCompletionLt P x z :=
  orderCompletionLt_trans hP hxy hyz

/-- Trichotomy of `Nat.bitsCompletionLt P` for a duplicate-free word `P`. -/
theorem bitsCompletionLt_trichotomous {P : List ℕ} (hP : P.Nodup) (x y : ℕ) :
    bitsCompletionLt P x y ∨ x = y ∨ bitsCompletionLt P y x :=
  orderCompletionLt_trichotomous bitsLt hP x y

@[simp, grind =]
theorem bitsCompletionLt_nil (x y : ℕ) : bitsCompletionLt [] x y ↔ bitsLt x y :=
  orderCompletionLt_nil bitsLt x y

/-- Within `P`, `Nat.bitsCompletionLt P` compares entries by first-occurrence index. -/
theorem bitsCompletionLt_of_mem_of_mem {P : List ℕ} {x y : ℕ} (hx : x ∈ P) (hy : y ∈ P) :
    bitsCompletionLt P x y ↔ P.idxOf x < P.idxOf y :=
  orderCompletionLt_of_mem_of_mem hx hy

/-- Every entry of `P` precedes every natural number outside `P` under `Nat.bitsCompletionLt P`. -/
theorem bitsCompletionLt_of_mem_of_not_mem {P : List ℕ} {x y : ℕ} (hx : x ∈ P) (hy : y ∉ P) :
    bitsCompletionLt P x y :=
  orderCompletionLt_of_mem_of_not_mem hx hy

/-- No natural number outside `P` precedes an entry of `P` under `Nat.bitsCompletionLt P`. -/
theorem not_bitsCompletionLt_of_not_mem_of_mem {P : List ℕ} {x y : ℕ}
    (hx : x ∉ P) (hy : y ∈ P) : ¬ bitsCompletionLt P x y :=
  not_orderCompletionLt_of_not_mem_of_mem hx hy

/-- Outside `P`, `Nat.bitsCompletionLt P` coincides with `Nat.bitsLt`. -/
theorem bitsCompletionLt_of_not_mem_of_not_mem {P : List ℕ} {x y : ℕ}
    (hx : x ∉ P) (hy : y ∉ P) : bitsCompletionLt P x y ↔ bitsLt x y :=
  orderCompletionLt_of_not_mem_of_not_mem hx hy

/-- In a duplicate-free word `P`, `Nat.bitsCompletionLt P` orders indexed entries by their
indices. -/
theorem bitsCompletionLt_getElem_iff {P : List ℕ} (hP : P.Nodup) {i j : ℕ}
    (hi : i < P.length) (hj : j < P.length) : bitsCompletionLt P P[i] P[j] ↔ i < j :=
  orderCompletionLt_getElem_iff hP hi hj

/-- `P` forms an initial segment of `ℕ` under `Nat.bitsCompletionLt P`. -/
theorem mem_of_bitsCompletionLt_of_mem {P : List ℕ} {x y : ℕ}
    (hxy : bitsCompletionLt P x y) (hy : y ∈ P) : x ∈ P :=
  mem_of_orderCompletionLt_of_mem hxy hy

/-- Extending a prefix `P` to a duplicate-free word `Q` preserves all comparisons `x ≺ y` with
`x ∈ P` under `Nat.bitsCompletionLt`. -/
theorem bitsCompletionLt_prefix_iff_of_mem_left {P Q : List ℕ} (hPQ : P <+: Q) (hQ : Q.Nodup)
    {x y : ℕ} (hx : x ∈ P) : bitsCompletionLt Q x y ↔ bitsCompletionLt P x y :=
  orderCompletionLt_prefix_iff_of_mem_left hPQ hQ hx

/-- If `P` is a prefix of a duplicate-free word `Q`, `y ∈ P`, and `x` precedes `y` in
`Nat.bitsCompletionLt Q`, then `x ∈ P` and `x` precedes `y` in `Nat.bitsCompletionLt P`. -/
theorem mem_and_bitsCompletionLt_of_prefix_of_mem_right {P Q : List ℕ} (hPQ : P <+: Q)
    (hQ : Q.Nodup) {x y : ℕ} (hy : y ∈ P) (hxy : bitsCompletionLt Q x y) :
    x ∈ P ∧ bitsCompletionLt P x y :=
  mem_and_orderCompletionLt_of_prefix_of_mem_right hPQ hQ hy hxy

/-- In a duplicate-free spliced word `P ++ O ++ E`, every element of `O` precedes every element of
`E` under `Nat.bitsCompletionLt (P ++ O ++ E)`. -/
theorem bitsCompletionLt_middle_of_append {P O E : List ℕ} (hNodup : (P ++ O ++ E).Nodup)
    {y x : ℕ} (hy : y ∈ O) (hx : x ∈ E) : bitsCompletionLt (P ++ O ++ E) y x :=
  orderCompletionLt_middle_of_append hNodup hy hx

/-- A finite word `P : List ℕ` is safe if it has no repeated entries and its completion order
`Nat.bitsCompletionLt P` is 4AP-free. -/
def IsSafeBitsWord (P : List ℕ) : Prop :=
  P.Nodup ∧ IsFourAPFreeOrder (bitsCompletionLt P)

/-- Propositional unfolding equality for `Nat.IsSafeBitsWord`. -/
theorem isSafeBitsWord_def (P : List ℕ) :
    IsSafeBitsWord P = (P.Nodup ∧ IsFourAPFreeOrder (bitsCompletionLt P)) := rfl

/-- Characterization of `Nat.IsSafeBitsWord` as duplicate-freeness together with 4AP-freeness of
`Nat.bitsCompletionLt P`. -/
@[grind =]
theorem isSafeBitsWord_iff (P : List ℕ) :
    IsSafeBitsWord P ↔ P.Nodup ∧ IsFourAPFreeOrder (bitsCompletionLt P) := Iff.rfl

/-- Every safe word has no duplicate entries. -/
theorem IsSafeBitsWord.nodup {P : List ℕ} (hP : IsSafeBitsWord P) : P.Nodup := hP.1

/-- The completion order of every safe word is 4AP-free. -/
theorem IsSafeBitsWord.isFourAPFreeOrder {P : List ℕ} (hP : IsSafeBitsWord P) :
    IsFourAPFreeOrder (bitsCompletionLt P) := hP.2

/-- The empty word `[]` is safe because its completion order coincides with `Nat.bitsLt`. -/
@[simp]
theorem isSafeBitsWord_nil : IsSafeBitsWord [] :=
  ⟨List.nodup_nil, isFourAPFreeOrder_bitsLt.congr bitsCompletionLt_nil⟩

end Nat

/-! ### Base safety theorem for reverse `Nat.bitsLt`-sorted finite sets -/

namespace Finset

/-- Every finite set `S : Finset ℕ`, listed without repetition in reverse `Nat.bitsLt` order as
`S.reverseBitsWord`, is a safe word. -/
theorem isSafeBitsWord_reverseBitsWord (S : Finset ℕ) :
    Nat.IsSafeBitsWord (reverseBitsWord S) := by
  refine ⟨nodup_reverseBitsWord S, ?_⟩
  rw [Nat.isFourAPFreeOrder_iff]
  rintro ⟨a, b, c, d, r, hr, hb, hc, hd, hab, hbc, hcd⟩
  set P := reverseBitsWord S
  by_cases hbP : b ∈ P
  · have haP : a ∈ P := Nat.mem_of_bitsCompletionLt_of_mem hab hbP
    by_cases hcP : c ∈ P
    · have hba : Nat.bitsLt b a :=
        Nat.rel_of_pairwise_of_orderCompletionLt_of_mem (pairwise_reverseBitsWord S) haP hbP hab
      have hcb : Nat.bitsLt c b :=
        Nat.rel_of_pairwise_of_orderCompletionLt_of_mem (pairwise_reverseBitsWord S) hbP hcP hbc
      exact Nat.not_flip_bitsLt_threeAP hr hb hc ⟨hba, hcb⟩
    · have hdP : d ∉ P := fun hdP ↦ hcP (Nat.mem_of_bitsCompletionLt_of_mem hcd hdP)
      have hba : Nat.bitsLt b a :=
        Nat.rel_of_pairwise_of_orderCompletionLt_of_mem (pairwise_reverseBitsWord S) haP hbP hab
      have hcd' : Nat.bitsLt c d := (Nat.bitsCompletionLt_of_not_mem_of_not_mem hcP hdP).mp hcd
      have hab' : Nat.bitsLt a b := (Nat.bitsLt_iff_of_fourAP hb hc hd).mpr hcd'
      exact Nat.bitsLt_asymm hba hab'
  · have hcP : c ∉ P := fun hcP ↦ hbP (Nat.mem_of_bitsCompletionLt_of_mem hbc hcP)
    have hdP : d ∉ P := fun hdP ↦ hcP (Nat.mem_of_bitsCompletionLt_of_mem hcd hdP)
    have hbc' : Nat.bitsLt b c := (Nat.bitsCompletionLt_of_not_mem_of_not_mem hbP hcP).mp hbc
    have hcd' : Nat.bitsLt c d := (Nat.bitsCompletionLt_of_not_mem_of_not_mem hcP hdP).mp hcd
    exact Nat.not_bitsLt_threeAP hr (by omega) (by omega) ⟨hbc', hcd'⟩

end Finset

namespace Nat

/-- Every singleton word `[a]` is safe. -/
@[simp]
theorem isSafeBitsWord_singleton (a : ℕ) : IsSafeBitsWord [a] := by
  simpa only [Finset.reverseBitsWord_singleton] using Finset.isSafeBitsWord_reverseBitsWord {a}

/-- The singleton word `[0]` is safe. -/
theorem isSafeBitsWord_zero_singleton : IsSafeBitsWord [0] :=
  isSafeBitsWord_singleton 0

/-! ### Parity subword normalization and completion pullback equivalences -/

/-- Normalized even subword of `P`: the even entries of `P`, in their original order, divided by
`2`. -/
def evenSubword (P : List ℕ) : List ℕ :=
  P.filterMap fun x ↦ if x % 2 == 0 then some (x / 2) else none

/-- Propositional unfolding equality for `Nat.evenSubword`. -/
theorem evenSubword_def (P : List ℕ) :
    evenSubword P = P.filterMap fun x ↦ if x % 2 == 0 then some (x / 2) else none :=
  rfl

/-- Normalized odd subword of `P`: the odd entries of `P`, in their original order, mapped by
`2 * x + 1 ↦ x`. -/
def oddSubword (P : List ℕ) : List ℕ :=
  P.filterMap fun x ↦ if x % 2 == 1 then some (x / 2) else none

/-- Propositional unfolding equality for `Nat.oddSubword`. -/
theorem oddSubword_def (P : List ℕ) :
    oddSubword P = P.filterMap fun x ↦ if x % 2 == 1 then some (x / 2) else none :=
  rfl

@[simp, grind =]
theorem evenSubword_nil : evenSubword [] = [] := rfl

@[simp, grind =]
theorem oddSubword_nil : oddSubword [] = [] := rfl

@[simp, grind =]
theorem evenSubword_cons (a : ℕ) (P : List ℕ) :
    evenSubword (a :: P) = if a % 2 = 0 then (a / 2) :: evenSubword P else evenSubword P := by
  by_cases ha : a % 2 = 0 <;> simp [evenSubword, ha]

@[simp, grind =]
theorem oddSubword_cons (a : ℕ) (P : List ℕ) :
    oddSubword (a :: P) = if a % 2 = 1 then (a / 2) :: oddSubword P else oddSubword P := by
  by_cases ha : a % 2 = 1 <;> simp [oddSubword, ha]

@[simp, grind =]
theorem evenSubword_append (P Q : List ℕ) :
    evenSubword (P ++ Q) = evenSubword P ++ evenSubword Q := List.filterMap_append

@[simp, grind =]
theorem oddSubword_append (P Q : List ℕ) :
    oddSubword (P ++ Q) = oddSubword P ++ oddSubword Q := List.filterMap_append

private theorem evenFilter_eq_some_iff {u v : ℕ} :
    (if u % 2 == 0 then some (u / 2) else none) = some v ↔ u = 2 * v := by
  by_cases h : u % 2 = 0
  · simp only [beq_iff_eq, h, ↓reduceIte, Option.some.injEq]; omega
  · rw [beq_false_of_ne h]
    simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]; omega

private theorem oddFilter_eq_some_iff {u v : ℕ} :
    (if u % 2 == 1 then some (u / 2) else none) = some v ↔ u = 2 * v + 1 := by
  by_cases h : u % 2 = 1
  · simp only [beq_iff_eq, h, ↓reduceIte, Option.some.injEq]; omega
  · rw [beq_false_of_ne h]
    simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]; omega

@[simp, grind =]
theorem mem_evenSubword_iff {P : List ℕ} {x : ℕ} : x ∈ evenSubword P ↔ 2 * x ∈ P := by
  simp only [evenSubword, List.mem_filterMap, evenFilter_eq_some_iff]
  exact ⟨fun ⟨_, hu, hux⟩ ↦ hux ▸ hu, fun hx ↦ ⟨2 * x, hx, rfl⟩⟩

@[simp, grind =]
theorem mem_oddSubword_iff {P : List ℕ} {x : ℕ} : x ∈ oddSubword P ↔ 2 * x + 1 ∈ P := by
  simp only [oddSubword, List.mem_filterMap, oddFilter_eq_some_iff]
  exact ⟨fun ⟨_, hu, hux⟩ ↦ hux ▸ hu, fun hx ↦ ⟨2 * x + 1, hx, rfl⟩⟩

/-- Normalizing the even entries of a duplicate-free word preserves `List.Nodup`. -/
theorem nodup_evenSubword {P : List ℕ} (hP : P.Nodup) : (evenSubword P).Nodup :=
  hP.filterMap fun _ _ _ ha ha' ↦
    (evenFilter_eq_some_iff.mp ha).trans (evenFilter_eq_some_iff.mp ha').symm

/-- Normalizing the odd entries of a duplicate-free word preserves `List.Nodup`. -/
theorem nodup_oddSubword {P : List ℕ} (hP : P.Nodup) : (oddSubword P).Nodup :=
  hP.filterMap fun _ _ _ ha ha' ↦
    (oddFilter_eq_some_iff.mp ha).trans (oddFilter_eq_some_iff.mp ha').symm

@[simp, grind =]
theorem evenSubword_map_two_mul (L : List ℕ) : evenSubword (L.map (2 * ·)) = L := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [ih]

@[simp, grind =]
theorem evenSubword_map_two_mul_add_one (L : List ℕ) :
    evenSubword (L.map (fun x ↦ 2 * x + 1)) = [] := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [Nat.add_mod, ih]

@[simp, grind =]
theorem oddSubword_map_two_mul (L : List ℕ) : oddSubword (L.map (2 * ·)) = [] := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [ih]

@[simp, grind =]
theorem oddSubword_map_two_mul_add_one (L : List ℕ) :
    oddSubword (L.map (fun x ↦ 2 * x + 1)) = L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    have hdiv : (2 * x + 1) / 2 = x := by omega
    simp [Nat.add_mod, hdiv, ih]

/-- Taking `evenSubword` of a spliced word `P ++ O₁.map (fun x ↦ 2 * x + 1) ++ E₀.map (2 * ·)`
recovers `evenSubword P ++ E₀`. -/
@[grind =]
theorem evenSubword_spliced (P O₁ E₀ : List ℕ) :
    evenSubword (P ++ O₁.map (fun x ↦ 2 * x + 1) ++ E₀.map (2 * ·)) = evenSubword P ++ E₀ := by
  simp

/-- Taking `oddSubword` of a spliced word `P ++ O₁.map (fun x ↦ 2 * x + 1) ++ E₀.map (2 * ·)`
recovers `oddSubword P ++ O₁`. -/
@[grind =]
theorem oddSubword_spliced (P O₁ E₀ : List ℕ) :
    oddSubword (P ++ O₁.map (fun x ↦ 2 * x + 1) ++ E₀.map (2 * ·)) = oddSubword P ++ O₁ := by
  simp

private theorem idxOf_lt_idxOf_filterMap_iff {f : ℕ → Option ℕ} {g : ℕ → ℕ}
    (hf : ∀ u v, f u = some v ↔ u = g v) {P : List ℕ} {x y : ℕ}
    (hx : g x ∈ P) (hy : g y ∈ P) :
    P.idxOf (g x) < P.idxOf (g y) ↔ (P.filterMap f).idxOf x < (P.filterMap f).idxOf y := by
  have hg : Function.Injective g := fun a b hab ↦
    Option.some.inj (((hf (g a) a).mpr rfl).symm.trans (hab ▸ (hf (g b) b).mpr rfl))
  induction P with
  | nil => simp at hx
  | cons a L ih =>
    rcases hfa : f a with _ | z
    · have hax : a ≠ g x := fun h ↦ by simp [(hf a x).mpr h] at hfa
      have hay : a ≠ g y := fun h ↦ by simp [(hf a y).mpr h] at hfa
      have hxL : g x ∈ L := (List.mem_cons.mp hx).resolve_left hax.symm
      have hyL : g y ∈ L := (List.mem_cons.mp hy).resolve_left hay.symm
      rw [List.filterMap_cons_none hfa, List.idxOf_cons_ne _ hax, List.idxOf_cons_ne _ hay,
        Nat.succ_lt_succ_iff]
      exact ih hxL hyL
    · obtain rfl : a = g z := (hf a z).mp hfa
      rw [List.filterMap_cons_some hfa]
      by_cases hzx : z = x
      · subst hzx
        by_cases hzy : z = y
        · subst hzy
          simp
        · have hgzy : g z ≠ g y := fun h ↦ hzy (hg h)
          rw [List.idxOf_cons_self, List.idxOf_cons_self,
            List.idxOf_cons_ne _ hgzy, List.idxOf_cons_ne _ hzy]
          omega
      · have hgzx : g z ≠ g x := fun h ↦ hzx (hg h)
        by_cases hzy : z = y
        · subst hzy
          rw [List.idxOf_cons_ne _ hgzx, List.idxOf_cons_self,
            List.idxOf_cons_ne _ hzx, List.idxOf_cons_self]
          omega
        · have hgzy : g z ≠ g y := fun h ↦ hzy (hg h)
          have hxL : g x ∈ L := (List.mem_cons.mp hx).resolve_left hgzx.symm
          have hyL : g y ∈ L := (List.mem_cons.mp hy).resolve_left hgzy.symm
          rw [List.idxOf_cons_ne _ hgzx, List.idxOf_cons_ne _ hgzy,
            List.idxOf_cons_ne _ hzx, List.idxOf_cons_ne _ hzy,
            Nat.succ_lt_succ_iff, Nat.succ_lt_succ_iff]
          exact ih hxL hyL

/-- Restricting `Nat.bitsCompletionLt P` to even natural numbers via `x ↦ 2 * x` yields
`Nat.bitsCompletionLt (evenSubword P)`. -/
@[simp, grind =]
theorem bitsCompletionLt_two_mul_iff {P : List ℕ} {x y : ℕ} :
    bitsCompletionLt P (2 * x) (2 * y) ↔ bitsCompletionLt (evenSubword P) x y := by
  by_cases hx : 2 * x ∈ P
  · have hx' : x ∈ evenSubword P := mem_evenSubword_iff.mpr hx
    by_cases hy : 2 * y ∈ P
    · have hy' : y ∈ evenSubword P := mem_evenSubword_iff.mpr hy
      rw [bitsCompletionLt_of_mem_of_mem hx hy, bitsCompletionLt_of_mem_of_mem hx' hy']
      exact idxOf_lt_idxOf_filterMap_iff (f := fun u ↦ if u % 2 == 0 then some (u / 2) else none)
        (g := (2 * ·)) (fun _ _ ↦ evenFilter_eq_some_iff) hx hy
    · have hy' : y ∉ evenSubword P := fun h ↦ hy (mem_evenSubword_iff.mp h)
      exact iff_of_true (bitsCompletionLt_of_mem_of_not_mem hx hy)
        (bitsCompletionLt_of_mem_of_not_mem hx' hy')
  · have hx' : x ∉ evenSubword P := fun h ↦ hx (mem_evenSubword_iff.mp h)
    by_cases hy : 2 * y ∈ P
    · have hy' : y ∈ evenSubword P := mem_evenSubword_iff.mpr hy
      exact iff_of_false (not_bitsCompletionLt_of_not_mem_of_mem hx hy)
        (not_bitsCompletionLt_of_not_mem_of_mem hx' hy')
    · have hy' : y ∉ evenSubword P := fun h ↦ hy (mem_evenSubword_iff.mp h)
      rw [bitsCompletionLt_of_not_mem_of_not_mem hx hy,
        bitsCompletionLt_of_not_mem_of_not_mem hx' hy', bitsLt_two_mul_iff]

/-- Restricting `Nat.bitsCompletionLt P` to odd natural numbers via `x ↦ 2 * x + 1` yields
`Nat.bitsCompletionLt (oddSubword P)`. -/
@[simp, grind =]
theorem bitsCompletionLt_two_mul_add_one_iff {P : List ℕ} {x y : ℕ} :
    bitsCompletionLt P (2 * x + 1) (2 * y + 1) ↔ bitsCompletionLt (oddSubword P) x y := by
  by_cases hx : 2 * x + 1 ∈ P
  · have hx' : x ∈ oddSubword P := mem_oddSubword_iff.mpr hx
    by_cases hy : 2 * y + 1 ∈ P
    · have hy' : y ∈ oddSubword P := mem_oddSubword_iff.mpr hy
      rw [bitsCompletionLt_of_mem_of_mem hx hy, bitsCompletionLt_of_mem_of_mem hx' hy']
      exact idxOf_lt_idxOf_filterMap_iff (f := fun u ↦ if u % 2 == 1 then some (u / 2) else none)
        (g := fun v ↦ 2 * v + 1) (fun _ _ ↦ oddFilter_eq_some_iff) hx hy
    · have hy' : y ∉ oddSubword P := fun h ↦ hy (mem_oddSubword_iff.mp h)
      exact iff_of_true (bitsCompletionLt_of_mem_of_not_mem hx hy)
        (bitsCompletionLt_of_mem_of_not_mem hx' hy')
  · have hx' : x ∉ oddSubword P := fun h ↦ hx (mem_oddSubword_iff.mp h)
    by_cases hy : 2 * y + 1 ∈ P
    · have hy' : y ∈ oddSubword P := mem_oddSubword_iff.mpr hy
      exact iff_of_false (not_bitsCompletionLt_of_not_mem_of_mem hx hy)
        (not_bitsCompletionLt_of_not_mem_of_mem hx' hy')
    · have hy' : y ∉ oddSubword P := fun h ↦ hy (mem_oddSubword_iff.mp h)
      rw [bitsCompletionLt_of_not_mem_of_not_mem hx hy,
        bitsCompletionLt_of_not_mem_of_not_mem hx' hy', bitsLt_two_mul_add_one_iff]

/-- The normalized even subword of a safe word is safe. -/
theorem IsSafeBitsWord.evenSubword {P : List ℕ} (hP : IsSafeBitsWord P) :
    IsSafeBitsWord (Nat.evenSubword P) :=
  ⟨nodup_evenSubword hP.nodup,
    hP.isFourAPFreeOrder.of_two_mul_iff fun _ _ ↦ bitsCompletionLt_two_mul_iff.symm⟩

/-- The normalized odd subword of a safe word is safe. -/
theorem IsSafeBitsWord.oddSubword {P : List ℕ} (hP : IsSafeBitsWord P) :
    IsSafeBitsWord (Nat.oddSubword P) :=
  ⟨nodup_oddSubword hP.nodup,
    hP.isFourAPFreeOrder.of_two_mul_add_one_iff fun _ _ ↦
      bitsCompletionLt_two_mul_add_one_iff.symm⟩

/-! ### Maximum word entry `Nat.maxWordEntry` and parity target preimages -/

/-- Maximum entry of a finite word `P : List ℕ`, with convention `maxWordEntry [] = 0`. -/
def maxWordEntry (P : List ℕ) : ℕ :=
  P.foldr max 0

/-- Propositional unfolding equality for `Nat.maxWordEntry`. -/
theorem maxWordEntry_def (P : List ℕ) :
    maxWordEntry P = P.foldr max 0 :=
  rfl

@[simp, grind =]
theorem maxWordEntry_nil : maxWordEntry [] = 0 := rfl

@[simp, grind =]
theorem maxWordEntry_cons (a : ℕ) (P : List ℕ) :
    maxWordEntry (a :: P) = max a (maxWordEntry P) := rfl

/-- `Nat.maxWordEntry P` is bounded above by `B` if and only if every entry of `P` is at most
`B`. -/
theorem maxWordEntry_le_iff {P : List ℕ} {B : ℕ} : maxWordEntry P ≤ B ↔ ∀ x ∈ P, x ≤ B := by
  induction P with
  | nil => simp
  | cons a L ih => simp [Nat.max_le, ih]

/-- Every entry of `P` is bounded above by `Nat.maxWordEntry P`. -/
theorem le_maxWordEntry_of_mem {P : List ℕ} {x : ℕ} (hx : x ∈ P) : x ≤ maxWordEntry P :=
  maxWordEntry_le_iff.mp le_rfl x hx

/-- `Nat.maxWordEntry P = 0` holds if and only if every entry of `P` is `0`. -/
@[simp, grind =]
theorem maxWordEntry_eq_zero_iff {P : List ℕ} : maxWordEntry P = 0 ↔ ∀ x ∈ P, x = 0 := by
  rw [← Nat.le_zero, maxWordEntry_le_iff]
  simp

private theorem eq_nil_or_zero_singleton_of_nodup_of_maxWordEntry_eq_zero {P : List ℕ}
    (hP : P.Nodup) (hm : maxWordEntry P = 0) : P = [] ∨ P = [0] := by
  have hall := maxWordEntry_eq_zero_iff.mp hm
  rcases P with _ | ⟨a, _ | ⟨b, L⟩⟩
  · exact Or.inl rfl
  · exact Or.inr (by simp [hall a List.mem_cons_self])
  · have ha : a = 0 := hall a List.mem_cons_self
    have hb : b = 0 := hall b (List.mem_cons_of_mem a List.mem_cons_self)
    subst ha hb
    simp at hP

/-- Every entry of `evenSubword P`, and hence `maxWordEntry (evenSubword P)`, is at most
`maxWordEntry P / 2`. -/
theorem maxWordEntry_evenSubword_le (P : List ℕ) :
    maxWordEntry (evenSubword P) ≤ maxWordEntry P / 2 := by
  rw [maxWordEntry_le_iff]
  intro x hx
  have := le_maxWordEntry_of_mem (mem_evenSubword_iff.mp hx)
  omega

/-- Every entry of `oddSubword P`, and hence `maxWordEntry (oddSubword P)`, is at most
`maxWordEntry P / 2`. -/
theorem maxWordEntry_oddSubword_le (P : List ℕ) :
    maxWordEntry (oddSubword P) ≤ maxWordEntry P / 2 := by
  rw [maxWordEntry_le_iff]
  intro x hx
  have := le_maxWordEntry_of_mem (mem_oddSubword_iff.mp hx)
  omega

/-- Whenever `0 < maxWordEntry P`, `evenSubword P` has strictly smaller `maxWordEntry`. -/
theorem maxWordEntry_evenSubword_lt {P : List ℕ} (hm : 0 < maxWordEntry P) :
    maxWordEntry (evenSubword P) < maxWordEntry P := by
  have := maxWordEntry_evenSubword_le P; omega

/-- Whenever `0 < maxWordEntry P`, `oddSubword P` has strictly smaller `maxWordEntry`. -/
theorem maxWordEntry_oddSubword_lt {P : List ℕ} (hm : 0 < maxWordEntry P) :
    maxWordEntry (oddSubword P) < maxWordEntry P := by
  have := maxWordEntry_oddSubword_le P; omega

end Nat

namespace Finset

/-- Normalized even preimage `{x ∈ ℕ | 2 * x ∈ T}` of a finite target set `T : Finset ℕ`. -/
def evenHalfPreimage (T : Finset ℕ) : Finset ℕ := (T.filter fun t ↦ t % 2 = 0).image (· / 2)

/-- Propositional unfolding equality for `Finset.evenHalfPreimage`. -/
theorem evenHalfPreimage_def (T : Finset ℕ) :
    evenHalfPreimage T = (T.filter fun t ↦ t % 2 = 0).image (· / 2) := rfl

@[simp, grind =]
theorem evenHalfPreimage_empty : evenHalfPreimage (∅ : Finset ℕ) = ∅ := rfl

@[simp, grind =]
theorem mem_evenHalfPreimage {T : Finset ℕ} {x : ℕ} : x ∈ evenHalfPreimage T ↔ 2 * x ∈ T := by
  simp only [evenHalfPreimage, Finset.mem_image, Finset.mem_filter]
  refine ⟨fun ⟨t, ⟨ht, _⟩, htx⟩ ↦ ?_, fun hx ↦ ⟨2 * x, ⟨hx, by omega⟩, by omega⟩⟩
  have ht2 : 2 * (t / 2) = t := by omega
  rwa [← htx, ht2]

/-- Normalized odd preimage `{x ∈ ℕ | 2 * x + 1 ∈ T}` of a finite target set `T : Finset ℕ`. -/
def oddHalfPreimage (T : Finset ℕ) : Finset ℕ := (T.filter fun t ↦ t % 2 = 1).image (· / 2)

/-- Propositional unfolding equality for `Finset.oddHalfPreimage`. -/
theorem oddHalfPreimage_def (T : Finset ℕ) :
    oddHalfPreimage T = (T.filter fun t ↦ t % 2 = 1).image (· / 2) := rfl

@[simp, grind =]
theorem oddHalfPreimage_empty : oddHalfPreimage (∅ : Finset ℕ) = ∅ := rfl

@[simp, grind =]
theorem mem_oddHalfPreimage {T : Finset ℕ} {x : ℕ} : x ∈ oddHalfPreimage T ↔ 2 * x + 1 ∈ T := by
  simp only [oddHalfPreimage, Finset.mem_image, Finset.mem_filter]
  refine ⟨fun ⟨t, ⟨ht, _⟩, htx⟩ ↦ ?_, fun hx ↦ ⟨2 * x + 1, ⟨hx, by omega⟩, by omega⟩⟩
  have ht2 : 2 * (t / 2) + 1 = t := by omega
  rwa [← htx, ht2]

end Finset

namespace Nat

/-! ### Computable recursive safe extension `Nat.extendBitsWord` -/

/-- Structural-fuel recursion helper for `Nat.extendBitsWord`, enabling direct kernel reduction. -/
def extendBitsWordAux : ℕ → List ℕ → Finset ℕ → List ℕ
  | 0, P, T => Finset.reverseBitsWord (P.toFinset ∪ T)
  | fuel + 1, P, T =>
    if maxWordEntry P = 0 then
      Finset.reverseBitsWord (P.toFinset ∪ T)
    else
      let P₀ := evenSubword P
      let P₁ := oddSubword P
      let R₀ := extendBitsWordAux fuel P₀ (Finset.evenHalfPreimage T)
      let E₀ := R₀.drop P₀.length
      let E := E₀.map (2 * ·)
      let h := maxWordEntry E
      let R₁ := extendBitsWordAux fuel P₁ (Finset.oddHalfPreimage T ∪ Finset.range h)
      let O₁ := R₁.drop P₁.length
      let O := O₁.map (fun x ↦ 2 * x + 1)
      P ++ O ++ E

private theorem extendBitsWordAux_congr_fuel :
    ∀ (f₁ f₂ : ℕ) (P : List ℕ) (T : Finset ℕ),
      maxWordEntry P ≤ f₁ → maxWordEntry P ≤ f₂ →
      extendBitsWordAux f₁ P T = extendBitsWordAux f₂ P T
  | 0, 0, _, _, _, _ => rfl
  | 0, _ + 1, P, _, h₁, _ => by simp [extendBitsWordAux, Nat.le_zero.mp h₁]
  | _ + 1, 0, P, _, _, h₂ => by simp [extendBitsWordAux, Nat.le_zero.mp h₂]
  | f₁ + 1, f₂ + 1, P, T, h₁, h₂ => by
    by_cases hm : maxWordEntry P = 0
    · simp [extendBitsWordAux, hm]
    · have hm_pos : 0 < maxWordEntry P := Nat.pos_of_ne_zero hm
      have he₀ := maxWordEntry_evenSubword_lt hm_pos
      have ho₁ := maxWordEntry_oddSubword_lt hm_pos
      have hR₀ := extendBitsWordAux_congr_fuel f₁ f₂ (evenSubword P) (Finset.evenHalfPreimage T)
        (by omega) (by omega)
      simp only [extendBitsWordAux, hm, ↓reduceIte, hR₀]
      rw [extendBitsWordAux_congr_fuel f₁ f₂ (oddSubword P) _ (by omega) (by omega)]

/-- Computable recursive procedure extending a safe finite word `P` to a safe finite word
`extendBitsWord P T` having `P` as a prefix and containing every element of `T : Finset ℕ`. -/
def extendBitsWord (P : List ℕ) (T : Finset ℕ) : List ℕ :=
  extendBitsWordAux (maxWordEntry P) P T

/-- Propositional unfolding equality for `Nat.extendBitsWord`. -/
theorem extendBitsWord_def (P : List ℕ) (T : Finset ℕ) :
    extendBitsWord P T = extendBitsWordAux (maxWordEntry P) P T :=
  rfl

private theorem extendBitsWordAux_eq_extendBitsWord {fuel : ℕ} {P : List ℕ} (T : Finset ℕ)
    (hfuel : maxWordEntry P ≤ fuel) :
    extendBitsWordAux fuel P T = extendBitsWord P T :=
  extendBitsWordAux_congr_fuel fuel (maxWordEntry P) P T hfuel le_rfl

/-- Base-case unfolding equation for `Nat.extendBitsWord`: when `maxWordEntry P = 0`,
`extendBitsWord P T` lists the elements of `P.toFinset ∪ T` in reverse `Nat.bitsLt` order. -/
theorem extendBitsWord_of_maxWordEntry_eq_zero {P : List ℕ} (hm : maxWordEntry P = 0)
    (T : Finset ℕ) :
    extendBitsWord P T = Finset.reverseBitsWord (P.toFinset ∪ T) := by
  rw [extendBitsWord, hm]
  rfl

/-- Recursive unfolding equation for `Nat.extendBitsWord` when `0 < maxWordEntry P`: normalize the
even and odd subwords of `P`, recursively extend the even subword to cover
`Finset.evenHalfPreimage T`,
recursively extend the odd subword to cover `Finset.oddHalfPreimage T` together with all numbers
strictly
below the maximum new even entry `h`, and splice `P ++ O ++ E`. -/
theorem extendBitsWord_of_maxWordEntry_pos {P : List ℕ} (hm : 0 < maxWordEntry P)
    (T : Finset ℕ) :
    extendBitsWord P T =
      let P₀ := evenSubword P
      let P₁ := oddSubword P
      let R₀ := extendBitsWord P₀ (Finset.evenHalfPreimage T)
      let E₀ := R₀.drop P₀.length
      let E := E₀.map (2 * ·)
      let h := maxWordEntry E
      let R₁ := extendBitsWord P₁ (Finset.oddHalfPreimage T ∪ Finset.range h)
      let O₁ := R₁.drop P₁.length
      let O := O₁.map (fun x ↦ 2 * x + 1)
      P ++ O ++ E := by
  obtain ⟨fuel, hfuel⟩ := Nat.exists_eq_add_one.mpr hm
  have he₀ := maxWordEntry_evenSubword_lt hm
  have ho₁ := maxWordEntry_oddSubword_lt hm
  have hm_ne : maxWordEntry P ≠ 0 := Nat.ne_of_gt hm
  conv_lhs => rw [extendBitsWord, hfuel]
  simp only [extendBitsWordAux, hm_ne, ↓reduceIte]
  rw [extendBitsWordAux_eq_extendBitsWord (Finset.evenHalfPreimage T) (by omega),
    extendBitsWordAux_eq_extendBitsWord _ (by omega)]

/-! ### Spliced-word structure, mixed-parity precedence, and the safe extension theorem -/

private theorem nodup_spliced_of_nodup {P O₁ E₀ : List ℕ} (hP : P.Nodup)
    (hPO₁ : (oddSubword P ++ O₁).Nodup) (hPE₀ : (evenSubword P ++ E₀).Nodup) :
    (P ++ O₁.map (fun x ↦ 2 * x + 1) ++ E₀.map (2 * ·)).Nodup := by
  have hO : (O₁.map (fun x ↦ 2 * x + 1)).Nodup := hPO₁.of_append_right.map fun _ _ h ↦ by omega
  have hE : (E₀.map (2 * ·)).Nodup := hPE₀.of_append_right.map fun _ _ h ↦ by omega
  have hPO_nodup : (P ++ O₁.map (fun x ↦ 2 * x + 1)).Nodup := by
    refine List.nodup_append.mpr ⟨hP, hO, fun u huP v hvO huv ↦ ?_⟩
    subst huv
    obtain ⟨x, hxO₁, rfl⟩ := List.mem_map.mp hvO
    exact (List.nodup_append.mp hPO₁).2.2 x (mem_oddSubword_iff.mpr huP) x hxO₁ rfl
  refine List.nodup_append.mpr ⟨hPO_nodup, hE, fun u huPO v hvE huv ↦ ?_⟩
  subst huv
  obtain ⟨y, hyE₀, rfl⟩ := List.mem_map.mp hvE
  rcases List.mem_append.mp huPO with huP | huO
  · exact (List.nodup_append.mp hPE₀).2.2 y (mem_evenSubword_iff.mpr huP) y hyE₀ rfl
  · obtain ⟨x, _, hxy⟩ := List.mem_map.mp huO
    omega

/-- Mixed-parity precedence for a duplicate-free spliced word
`Q = P ++ O₁.map (fun z ↦ 2 * z + 1) ++ E₀.map (2 * ·)` whose odd extension covers every number
strictly below `maxWordEntry (E₀.map (2 * ·))`: if `x, y ∉ P`, `x` is even, `y` is odd, and
`y ≤ 2 * x`, then `y` precedes `x` in `Nat.bitsCompletionLt Q`. -/
theorem bitsCompletionLt_spliced_of_odd_of_even_of_le {P O₁ E₀ : List ℕ}
    (hQ_nodup : (P ++ O₁.map (fun z ↦ 2 * z + 1) ++ E₀.map (2 * ·)).Nodup)
    (hcov : ∀ z < maxWordEntry (E₀.map (2 * ·)), z ∈ oddSubword P ++ O₁)
    {x y : ℕ} (hxP : x ∉ P) (hyP : y ∉ P) (hx : Even x) (hy : Odd y) (hyx : y ≤ 2 * x) :
    bitsCompletionLt (P ++ O₁.map (fun z ↦ 2 * z + 1) ++ E₀.map (2 * ·)) y x := by
  let O := O₁.map (fun z ↦ 2 * z + 1)
  let E := E₀.map (2 * ·)
  let Q := P ++ O ++ E
  have hxO : x ∉ O := by
    intro hxO
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hxO
    rcases hx with ⟨k, hk⟩
    omega
  by_cases hxE : x ∈ E
  · have hxh : x ≤ maxWordEntry E := le_maxWordEntry_of_mem hxE
    rcases hy with ⟨z, rfl⟩
    have hzh : z < maxWordEntry E := by omega
    have hz_mem : z ∈ oddSubword P ++ O₁ := hcov z hzh
    have hzP₁ : z ∉ oddSubword P := fun hzP₁ ↦ hyP (mem_oddSubword_iff.mp hzP₁)
    have hzO₁ : z ∈ O₁ := (List.mem_append.mp hz_mem).resolve_left hzP₁
    have hyO : 2 * z + 1 ∈ O := List.mem_map_of_mem (f := fun w ↦ 2 * w + 1) hzO₁
    exact bitsCompletionLt_middle_of_append hQ_nodup hyO hxE
  · have hxQ : x ∉ Q := by
      simp only [Q, List.mem_append, not_or]
      exact ⟨⟨hxP, hxO⟩, hxE⟩
    by_cases hyQ : y ∈ Q
    · exact bitsCompletionLt_of_mem_of_not_mem hyQ hxQ
    · rw [bitsCompletionLt_of_not_mem_of_not_mem hyQ hxQ]
      exact bitsLt_of_odd_of_even hy hx

private theorem isSafeBitsWord_spliced {P O₁ E₀ : List ℕ} (hP : IsSafeBitsWord P)
    (hPE₀ : IsSafeBitsWord (evenSubword P ++ E₀)) (hPO₁ : IsSafeBitsWord (oddSubword P ++ O₁))
    (hcov : ∀ z < maxWordEntry (E₀.map (2 * ·)), z ∈ oddSubword P ++ O₁) :
    IsSafeBitsWord (P ++ O₁.map (fun z ↦ 2 * z + 1) ++ E₀.map (2 * ·)) := by
  let O := O₁.map (fun z ↦ 2 * z + 1)
  let E := E₀.map (2 * ·)
  let Q := P ++ O ++ E
  have hQ_nodup : Q.Nodup := nodup_spliced_of_nodup hP.nodup hPO₁.nodup hPE₀.nodup
  have hPQ : P <+: Q := ⟨O ++ E, (List.append_assoc P O E).symm⟩
  refine ⟨hQ_nodup, ?_⟩
  rw [isFourAPFreeOrder_iff]
  rintro ⟨a, b, c, d, r, hr, hb, hc, hd, hab, hbc, hcd⟩
  by_cases hr_even : r % 2 = 0
  · let r' : ℤ := r / 2
    have hr' : r' ≠ 0 := by omega
    by_cases ha_even : a % 2 = 0
    · have ha2 : 2 * (a / 2) = a := by omega
      have hb2 : 2 * (b / 2) = b := by omega
      have hc2 : 2 * (c / 2) = c := by omega
      have hd2 : 2 * (d / 2) = d := by omega
      have hab₀ : bitsCompletionLt (evenSubword P ++ E₀) (a / 2) (b / 2) := by
        have h : bitsCompletionLt Q (2 * (a / 2)) (2 * (b / 2)) := by rwa [ha2, hb2]
        simpa [Q, O, E] using h
      have hbc₀ : bitsCompletionLt (evenSubword P ++ E₀) (b / 2) (c / 2) := by
        have h : bitsCompletionLt Q (2 * (b / 2)) (2 * (c / 2)) := by rwa [hb2, hc2]
        simpa [Q, O, E] using h
      have hcd₀ : bitsCompletionLt (evenSubword P ++ E₀) (c / 2) (d / 2) := by
        have h : bitsCompletionLt Q (2 * (c / 2)) (2 * (d / 2)) := by rwa [hc2, hd2]
        simpa [Q, O, E] using h
      exact hPE₀.isFourAPFreeOrder
        ⟨a / 2, b / 2, c / 2, d / 2, r', hr', by omega, by omega, by omega, hab₀, hbc₀, hcd₀⟩
    · have ha2 : 2 * (a / 2) + 1 = a := by omega
      have hb2 : 2 * (b / 2) + 1 = b := by omega
      have hc2 : 2 * (c / 2) + 1 = c := by omega
      have hd2 : 2 * (d / 2) + 1 = d := by omega
      have hab₁ : bitsCompletionLt (oddSubword P ++ O₁) (a / 2) (b / 2) := by
        have h : bitsCompletionLt Q (2 * (a / 2) + 1) (2 * (b / 2) + 1) := by rwa [ha2, hb2]
        simpa [Q, O, E] using h
      have hbc₁ : bitsCompletionLt (oddSubword P ++ O₁) (b / 2) (c / 2) := by
        have h : bitsCompletionLt Q (2 * (b / 2) + 1) (2 * (c / 2) + 1) := by rwa [hb2, hc2]
        simpa [Q, O, E] using h
      have hcd₁ : bitsCompletionLt (oddSubword P ++ O₁) (c / 2) (d / 2) := by
        have h : bitsCompletionLt Q (2 * (c / 2) + 1) (2 * (d / 2) + 1) := by rwa [hc2, hd2]
        simpa [Q, O, E] using h
      exact hPO₁.isFourAPFreeOrder
        ⟨a / 2, b / 2, c / 2, d / 2, r', hr', by omega, by omega, by omega, hab₁, hbc₁, hcd₁⟩
  · have hcP : c ∉ P := by
      intro hcP
      obtain ⟨hbP, hbcP⟩ := mem_and_bitsCompletionLt_of_prefix_of_mem_right hPQ hQ_nodup hcP hbc
      obtain ⟨_, habP⟩ := mem_and_bitsCompletionLt_of_prefix_of_mem_right hPQ hQ_nodup hbP hab
      have hcdP : bitsCompletionLt P c d :=
        (bitsCompletionLt_prefix_iff_of_mem_left hPQ hQ_nodup hcP).mp hcd
      exact hP.isFourAPFreeOrder ⟨a, b, c, d, r, hr, hb, hc, hd, habP, hbcP, hcdP⟩
    have hdP : d ∉ P :=
      fun hdP ↦ hcP (mem_and_bitsCompletionLt_of_prefix_of_mem_right hPQ hQ_nodup hdP hcd).1
    by_cases hc_even : c % 2 = 0
    · have hdc : bitsCompletionLt Q d c :=
        bitsCompletionLt_spliced_of_odd_of_even_of_le hQ_nodup hcov hcP hdP
          ⟨c / 2, by omega⟩ ⟨d / 2, by omega⟩ (by omega)
      exact bitsCompletionLt_asymm hQ_nodup hcd hdc
    · have hbP : b ∉ P := by
        intro hbP
        obtain ⟨_, habP⟩ := mem_and_bitsCompletionLt_of_prefix_of_mem_right hPQ hQ_nodup hbP hab
        have hbcP : bitsCompletionLt P b c := bitsCompletionLt_of_mem_of_not_mem hbP hcP
        have hcdP : bitsCompletionLt P c d :=
          (bitsCompletionLt_of_not_mem_of_not_mem hcP hdP).mpr
            (bitsLt_of_odd_of_even ⟨c / 2, by omega⟩ ⟨d / 2, by omega⟩)
        exact hP.isFourAPFreeOrder ⟨a, b, c, d, r, hr, hb, hc, hd, habP, hbcP, hcdP⟩
      have hcb : bitsCompletionLt Q c b :=
        bitsCompletionLt_spliced_of_odd_of_even_of_le hQ_nodup hcov hbP hcP
          ⟨b / 2, by omega⟩ ⟨c / 2, by omega⟩ (by omega)
      exact bitsCompletionLt_asymm hQ_nodup hbc hcb

private theorem append_drop_length_of_prefix {P R : List ℕ} (h : P <+: R) :
    P ++ R.drop P.length = R := by
  obtain ⟨S, rfl⟩ := h
  simp

private theorem extendBitsWord_spec {P : List ℕ} (hP : IsSafeBitsWord P) (T : Finset ℕ) :
    IsSafeBitsWord (extendBitsWord P T) ∧
      P <+: extendBitsWord P T ∧
      ∀ t ∈ T, t ∈ extendBitsWord P T := by
  induction hm_eq : maxWordEntry P using Nat.strong_induction_on generalizing P T with
  | ind m ih =>
    subst hm_eq
    by_cases hm : maxWordEntry P = 0
    · rw [extendBitsWord_of_maxWordEntry_eq_zero hm T]
      refine ⟨Finset.isSafeBitsWord_reverseBitsWord (P.toFinset ∪ T), ?_, fun t ht ↦ by simp [ht]⟩
      rcases eq_nil_or_zero_singleton_of_nodup_of_maxWordEntry_eq_zero hP.nodup hm with rfl | rfl
      · exact List.nil_prefix
      · exact Finset.zero_singleton_prefix_reverseBitsWord (by simp)
    · have hm_pos : 0 < maxWordEntry P := Nat.pos_of_ne_zero hm
      rw [extendBitsWord_of_maxWordEntry_pos hm_pos T]
      dsimp only
      let P₀ := evenSubword P
      let P₁ := oddSubword P
      obtain ⟨hR₀_safe, hR₀_pref, hR₀_mem⟩ :=
        ih (maxWordEntry P₀) (maxWordEntry_evenSubword_lt hm_pos) hP.evenSubword
          (Finset.evenHalfPreimage T) rfl
      let R₀ := extendBitsWord P₀ (Finset.evenHalfPreimage T)
      let E₀ := R₀.drop P₀.length
      have hPE₀_eq : P₀ ++ E₀ = R₀ := append_drop_length_of_prefix hR₀_pref
      have hPE₀_safe : IsSafeBitsWord (evenSubword P ++ E₀) := hPE₀_eq.symm ▸ hR₀_safe
      let E := E₀.map (2 * ·)
      let h := maxWordEntry E
      obtain ⟨hR₁_safe, hR₁_pref, hR₁_mem⟩ :=
        ih (maxWordEntry P₁) (maxWordEntry_oddSubword_lt hm_pos) hP.oddSubword
          (Finset.oddHalfPreimage T ∪ Finset.range h) rfl
      let R₁ := extendBitsWord P₁ (Finset.oddHalfPreimage T ∪ Finset.range h)
      let O₁ := R₁.drop P₁.length
      have hPO₁_eq : P₁ ++ O₁ = R₁ := append_drop_length_of_prefix hR₁_pref
      have hPO₁_safe : IsSafeBitsWord (oddSubword P ++ O₁) := hPO₁_eq.symm ▸ hR₁_safe
      let O := O₁.map (fun x ↦ 2 * x + 1)
      have hcov : ∀ z < h, z ∈ oddSubword P ++ O₁ := by
        intro z hz
        rw [show oddSubword P ++ O₁ = R₁ from hPO₁_eq]
        exact hR₁_mem z (Finset.mem_union_right _ (Finset.mem_range.mpr hz))
      refine ⟨isSafeBitsWord_spliced hP hPE₀_safe hPO₁_safe hcov,
        ⟨O ++ E, (List.append_assoc P O E).symm⟩, ?_⟩
      intro t ht
      by_cases ht_even : t % 2 = 0
      · have ht2 : 2 * (t / 2) = t := by omega
        have ht_half : t / 2 ∈ P₀ ++ E₀ := by
          rw [hPE₀_eq]
          exact hR₀_mem (t / 2) (Finset.mem_evenHalfPreimage.mpr (ht2.symm ▸ ht))
        rcases List.mem_append.mp ht_half with htP₀ | htE₀
        · have htP : t ∈ P := ht2 ▸ mem_evenSubword_iff.mp htP₀
          exact List.mem_append_left E (List.mem_append_left O htP)
        · have htE : t ∈ E := ht2 ▸ List.mem_map_of_mem (f := (2 * ·)) htE₀
          exact List.mem_append_right (P ++ O) htE
      · have ht2 : 2 * (t / 2) + 1 = t := by omega
        have ht_half : t / 2 ∈ P₁ ++ O₁ := by
          rw [hPO₁_eq]
          exact hR₁_mem (t / 2)
            (Finset.mem_union_left _ (Finset.mem_oddHalfPreimage.mpr (ht2.symm ▸ ht)))
        rcases List.mem_append.mp ht_half with htP₁ | htO₁
        · have htP : t ∈ P := ht2 ▸ mem_oddSubword_iff.mp htP₁
          exact List.mem_append_left E (List.mem_append_left O htP)
        · have htO : t ∈ O := ht2 ▸ List.mem_map_of_mem (f := fun x ↦ 2 * x + 1) htO₁
          exact List.mem_append_left E (List.mem_append_right P htO)

/-- Extending any safe word `P` by any finite target set `T` via `Nat.extendBitsWord P T` produces
a safe word. -/
theorem isSafeBitsWord_extendBitsWord {P : List ℕ} (hP : IsSafeBitsWord P) (T : Finset ℕ) :
    IsSafeBitsWord (extendBitsWord P T) :=
  (extendBitsWord_spec hP T).1

/-- Every safe word `P` is a prefix of `Nat.extendBitsWord P T` for any `T : Finset ℕ`. -/
theorem prefix_extendBitsWord {P : List ℕ} (hP : IsSafeBitsWord P) (T : Finset ℕ) :
    P <+: extendBitsWord P T :=
  (extendBitsWord_spec hP T).2.1

/-- Every element of `T` belongs to `Nat.extendBitsWord P T` whenever `P` is a safe word. -/
theorem mem_extendBitsWord_of_mem {P : List ℕ} (hP : IsSafeBitsWord P) {T : Finset ℕ} {t : ℕ}
    (ht : t ∈ T) :
    t ∈ extendBitsWord P T :=
  (extendBitsWord_spec hP T).2.2 t ht

/-- Mixed-parity precedence for `Nat.extendBitsWord P T` when `0 < maxWordEntry P`: if `P` is a
safe word, `x, y ∉ P`, `x` is even, `y` is odd, and `y ≤ 2 * x`, then `y` precedes `x` in the
completion order `Nat.bitsCompletionLt (extendBitsWord P T)`. -/
theorem bitsCompletionLt_extendBitsWord_of_odd_of_even_of_le {P : List ℕ} (hP : IsSafeBitsWord P)
    (hm : 0 < maxWordEntry P) (T : Finset ℕ) {x y : ℕ} (hxP : x ∉ P) (hyP : y ∉ P)
    (hx : Even x) (hy : Odd y) (hyx : y ≤ 2 * x) :
    bitsCompletionLt (extendBitsWord P T) y x := by
  have hQ_nodup : (extendBitsWord P T).Nodup := (isSafeBitsWord_extendBitsWord hP T).nodup
  rw [extendBitsWord_of_maxWordEntry_pos hm T] at hQ_nodup ⊢
  dsimp only at hQ_nodup ⊢
  let P₀ := evenSubword P
  let P₁ := oddSubword P
  let R₀ := extendBitsWord P₀ (Finset.evenHalfPreimage T)
  let E₀ := R₀.drop P₀.length
  let E := E₀.map (2 * ·)
  let h := maxWordEntry E
  let R₁ := extendBitsWord P₁ (Finset.oddHalfPreimage T ∪ Finset.range h)
  let O₁ := R₁.drop P₁.length
  have hPO₁_eq : P₁ ++ O₁ = R₁ := append_drop_length_of_prefix (prefix_extendBitsWord hP.oddSubword
    (Finset.oddHalfPreimage T ∪ Finset.range h))
  have hcov : ∀ z < h, z ∈ oddSubword P ++ O₁ := by
    intro z hz
    rw [show oddSubword P ++ O₁ = R₁ from hPO₁_eq]
    exact mem_extendBitsWord_of_mem hP.oddSubword
      (Finset.mem_union_right _ (Finset.mem_range.mpr hz))
  exact bitsCompletionLt_spliced_of_odd_of_even_of_le hQ_nodup hcov hxP hyP hx hy hyx

/-- Safe extension theorem: every safe finite word `P` is an initial segment (`<+:`) of a safe
finite word `Q` containing every element of any prescribed finite set `T : Finset ℕ`. -/
theorem exists_safeBitsWord_extension {P : List ℕ} (hP : IsSafeBitsWord P) (T : Finset ℕ) :
    ∃ Q : List ℕ, IsSafeBitsWord Q ∧ P <+: Q ∧ ∀ t ∈ T, t ∈ Q :=
  ⟨extendBitsWord P T, isSafeBitsWord_extendBitsWord hP T, prefix_extendBitsWord hP T,
    fun _ ht ↦ mem_extendBitsWord_of_mem hP ht⟩

/-- Concrete benchmark evaluation: successively extending `[]` by `{0}`, `{1}`, and `{2}` via
`Nat.extendBitsWord` produces `[0]`, `[0, 1]`, and `[0, 1, 3, 2]`. -/
theorem extendBitsWord_benchmark_two :
    extendBitsWord [] {0} = [0] ∧
      extendBitsWord [0] {1} = [0, 1] ∧
      extendBitsWord [0, 1] {2} = [0, 1, 3, 2] := by
  have h01_word : Finset.reverseBitsWord ({0, 1} : Finset ℕ) = [0, 1] := by
    rw [Finset.reverseBitsWord_eq_zero_cons_erase (by simp)]
    have herase : ({0, 1} : Finset ℕ).erase 0 = {1} := by decide
    simp [herase]
  have h0 : extendBitsWord [] {0} = [0] := by
    rw [extendBitsWord_of_maxWordEntry_eq_zero rfl]
    simp
  have h1 : extendBitsWord [0] {1} = [0, 1] := by
    rw [extendBitsWord_of_maxWordEntry_eq_zero (by decide)]
    have hunion : ([0] : List ℕ).toFinset ∪ {1} = {0, 1} := by decide
    rw [hunion, h01_word]
  refine ⟨h0, h1, ?_⟩
  rw [extendBitsWord_of_maxWordEntry_pos (by decide)]
  dsimp only
  have he : evenSubword [0, 1] = [0] := rfl
  have ho : oddSubword [0, 1] = [0] := rfl
  have hT₀ : Finset.evenHalfPreimage ({2} : Finset ℕ) = {1} := by decide
  rw [he, ho, hT₀, h1]
  have hT₁ : Finset.oddHalfPreimage ({2} : Finset ℕ) ∪
      Finset.range (maxWordEntry (([0, 1].drop [0].length).map (2 * ·))) = {0, 1} := by decide
  have hR₁ : extendBitsWord [0] {0, 1} = [0, 1] := by
    rw [extendBitsWord_of_maxWordEntry_eq_zero (by decide)]
    have hunion : ([0] : List ℕ).toFinset ∪ {0, 1} = {0, 1} := by decide
    rw [hunion, h01_word]
  rw [hT₁, hR₁]
  rfl

end Nat

end Papers.arxiv_2609_12780

end
