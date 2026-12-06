module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luka Andrenšek, "Zero Cancellation and
   Equation Structure in Kiselman's Semigroup", arXiv:2604.22007v1,
   https://arxiv.org/abs/2604.22007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Monoid.Kiselman.Basic
public import PaperLib.GroupTheory.Monoid.Kiselman.Extremal
public import PaperLib.GroupTheory.Monoid.Kiselman.NormalForm
public import PaperLib.GroupTheory.Monoid.Kiselman.Structure
public import Mathlib.Algebra.Group.Subsemigroup.Basic

/-!
# Preliminaries on Kiselman's Semigroup $K_n$, Canonical Words, and Idempotents

Formalization of Section 3 and foundational subset/subsemigroup vocabulary of Luka Andrenšek,
*Zero Cancellation and Equation Structure in Kiselman's Semigroup* (`arXiv:2604.22007v1`), on
`KiselmanMonoid (Fin n)` and `FreeMonoid (Fin n)` (identifying the 1-indexed generators
$a_1, \dots, a_n$ with `of 0, ..., of (n - 1)`). All declarations in this file live in
`namespace Papers.arxiv_2604_22007`.

## Main declarations

* `instDecidableEq`, `instDecidableIsIdempotentElem`: decidable equality and idempotency predicates
  on `KiselmanMonoid α`.
* `tailFinset`, `tailFinset_def`, `mem_tailFinset_iff`, `tailFinset_zero`, `tailFinset_one`,
  `tailFinset_eq_univ_erase_zero`, `card_tailFinset`, `zero_notMem_tailFinset`,
  `mem_tailFinset_iff_zero_lt`: the generator index set $\{2, \dots, n\}$.
* `initFinset`, `initFinset_def`, `mem_initFinset_iff`,
  `rev_mem_tailFinset_iff_mem_initFinset`, `rev_mem_initFinset_iff_mem_tailFinset`,
  `card_initFinset`: the generator index set $\{1, \dots, n - 1\}$ and its duality with
  `tailFinset n` under `Fin.rev`.
* `prefixFinset`, `prefixFinset_def`, `mem_prefixFinset_iff`, `prefixFinset_zero`,
  `prefixFinset_self`, `prefixFinset_eq_univ_of_le`, `prefixFinset_one`, `prefixFinset_mono`:
  the prefix index set $\{1, \dots, i\}$.
* `tailPrefixFinset`, `tailPrefixFinset_def`, `mem_tailPrefixFinset_iff`,
  `tailPrefixFinset_eq_empty_of_le_one`, `tailPrefixFinset_zero`, `tailPrefixFinset_one`,
  `tailPrefixFinset_self`, `tailPrefixFinset_subset_tailFinset`, `tailPrefixFinset_mono`,
  `insert_zero_tailPrefixFinset`, `idemWord_tailPrefixFinset_mul_of_zero`,
  `idem_tailPrefixFinset_mul_of_zero`: the truncated tail index set $\{2, \dots, k\}$ (empty for
  $k \le 1$).
* `wordSet`, `wordSet_def`, `mem_wordSet_iff`, `one_mem_wordSet`, `of_mem_wordSet_iff`,
  `mul_mem_wordSet_iff`, `wordSet_mono`, `can_mem_wordSet`, `idemWord_mem_wordSet`,
  `mem_wordSet_tailFinset_iff`: words $W(S)$ over a restricted letter subset $S$.
* `genSubmonoid`, `genSubmonoid_def`, `mem_genSubmonoid_iff`,
  `mem_genSubmonoid_iff_toCanonicalWord_mem_wordSet`, `of_mem_genSubmonoid_iff`,
  `mk_mem_genSubmonoid_iff`, `idem_mem_genSubmonoid_iff`, `instDecidableMemGenSubmonoid`,
  `genSubmonoidEquiv`, `genSubmonoidEquiv_def`, `coe_genSubmonoidEquiv_symm_of`,
  `card_genSubmonoid`: parabolic submonoid $\langle a_{i_1}, \dots, a_{i_k} \rangle$ and its
  isomorphism with $K_{|I|}$.
* `tailSubmonoid`, `tailSubmonoid_def`, `mem_tailSubmonoid_iff_subset`, `mem_tailSubmonoid_iff`,
  `mem_tailSubmonoid_iff_toCanonicalWord_mem_wordSet`, `of_mem_tailSubmonoid_iff`,
  `mk_mem_tailSubmonoid_iff`, `idem_tailFinset_mem_tailSubmonoid`,
  `idem_tailPrefixFinset_mem_tailSubmonoid`, `instDecidableMemTailSubmonoid`,
  `zeroElem_notMem_tailSubmonoid`, `tailSubmonoidEquiv`, `tailSubmonoidEquiv_def`,
  `card_tailSubmonoid`: the tail submonoid $\langle a_2, \dots, a_n \rangle \simeq K_{n-1}$.
* `containsFirstSet`, `containsFirstSet_def`, `mem_containsFirstSet_iff`,
  `instDecidableMemContainsFirstSet`, `containsFirstSubsemigroup`,
  `containsFirstSubsemigroup_def`, `coe_containsFirstSubsemigroup`,
  `mem_containsFirstSubsemigroup_iff`, `instDecidableMemContainsFirstSubsemigroup`,
  `zeroElem_mem_containsFirstSet`, `of_zero_mem_containsFirstSet`,
  `notMem_containsFirstSet_iff_mem_tailSubmonoid`,
  `notMem_tailSubmonoid_iff_mem_containsFirstSet`, `disjoint_containsFirstSet_tailSubmonoid`,
  `tailSubmonoid_union_containsFirstSet`: the subsemigroup $K_n^1 = \{x \in K_n \mid 1 \in c(x)\}$
  and its partition with `tailSubmonoid n`.
* `shorten_right`, `shorten_left`: generator word-shortening identities.
* `count_le_two_pow_of_minimal_first_half`, `count_le_two_pow_of_minimal_second_half`,
  `count_zero_le_one_of_isCanonicalWord`, `exists_eq_mul_zero_mul_of_isCanonicalWord_of_mem`,
  `mul_zero_mul_eq_iff`: exponential letter-multiplicity bounds on minimal-length words and unique
  splitting at `0 : Fin n`.
* `IsSubword`, `isSubword_def`, `isSubword_iff`, `isSubword_iff_exists_mul`,
  `IsCanonicalWord.of_isSubword`, `existsUnique_minimal_length_in_equivClass`,
  `minimal_length_in_equivClass_iff_isCanonicalWord`: contiguous subwords and characterization of
  canonical words as unique minimal-length equivalence-class representatives.
* `StepPow`, `stepPow_zero_def`, `stepPow_succ_def`, `stepPow_zero_iff`, `stepPow_succ_iff`,
  `stepPow_one_iff`, `stepPow_add`, `stepsTo_iff_exists_stepPow`, `canonical_and_step_basic`,
  `eq_of_toCanonicalWord_eq`, `mk_mul_ne_of_isCanonicalWord_zero`,
  `eq_of_mk_mul_eq_of_isCanonicalWord_zero`: $k$-step deletion derivations, fundamental normal-form
  properties, and middle-generator erasure injectivity.
* `stepsTo_zeroWord_mul_fin`, `isCanonicalWord_zeroWord_mul_iff_fin`,
  `idemWord_tailFinset_mul_of_zero`, `idem_tailFinset_mul_of_zero`, `card_idempotents_fin`,
  `content_mul_and_surjective`, `content_unop_finAntiEquiv`,
  `automorphism_and_antiautomorphism_classification`, `finAntiEquiv_fixes_zeroElem`: subset
  idempotents, zero-element identities, idempotent count $2^n$, content epimorphism, and
  automorphism/antiautomorphism rigidity on $K_n$.

## Source correspondence

* `sn-article-zero.tex`, Section 3 (lines 220–232) and Section 5
  (lines 782–793, 942): `wordSet`, `tailFinset`, `initFinset`, `prefixFinset`, `tailPrefixFinset`,
  `genSubmonoid`, `genSubmonoidEquiv`, `card_genSubmonoid`, `tailSubmonoid`, `tailSubmonoidEquiv`,
  `card_tailSubmonoid`, `containsFirstSet`, `containsFirstSubsemigroup`,
  `disjoint_containsFirstSet_tailSubmonoid`, `tailSubmonoid_union_containsFirstSet`.
* `sn-article-zero.tex`, Lemma 3.1 (lines 234–243):
  `shorten_right`, `shorten_left`.
* `sn-article-zero.tex`, Proposition 3.2 (lines 250–257):
  `count_le_two_pow_of_minimal_first_half`, `count_le_two_pow_of_minimal_second_half`.
* `sn-article-zero.tex`, Subsection 3.1 (Definition 3.3 and
  Theorem 3.4, lines 274–297): `IsSubword`, `IsCanonicalWord.of_isSubword`,
  `existsUnique_minimal_length_in_equivClass`,
  `minimal_length_in_equivClass_iff_isCanonicalWord`.
* `sn-article-zero.tex`, Subsection 3.1 (Definition 3.5,
  Proposition 3.6, Lemma 3.7, Proposition 3.8, lines 301–371): `StepPow`, `stepPow_zero_iff`,
  `stepPow_one_iff`, `stepsTo_iff_exists_stepPow`, `canonical_and_step_basic`,
  `eq_of_toCanonicalWord_eq`, `mk_mul_ne_of_isCanonicalWord_zero`,
  `eq_of_mk_mul_eq_of_isCanonicalWord_zero`.
* `sn-article-zero.tex`, Subsection 3.2 (Remark 3.9,
  Propositions 3.10–3.11, Remark 3.12, lines 392–443): `stepsTo_zeroWord_mul_fin`,
  `isCanonicalWord_zeroWord_mul_iff_fin`, `idemWord_tailFinset_mul_of_zero`,
  `idem_tailFinset_mul_of_zero`, `card_idempotents_fin`, `content_mul_and_surjective`,
  `content_unop_finAntiEquiv`, `automorphism_and_antiautomorphism_classification`,
  `finAntiEquiv_fixes_zeroElem`.
-/

public section

namespace Papers.arxiv_2604_22007

open PaperLib KiselmanMonoid

open scoped List

/-! ### Decidable Equality on `KiselmanMonoid` -/

/-- Decidable equality on `KiselmanMonoid α` transported along `toCanonicalWord_injective`. -/
noncomputable instance instDecidableEq {α : Type*} [LinearOrder α] :
    DecidableEq (KiselmanMonoid α) :=
  fun x y ↦ decidable_of_iff (x.toCanonicalWord.toList = y.toCanonicalWord.toList)
    ⟨fun h ↦ toCanonicalWord_injective (FreeMonoid.ext h),
      fun h ↦ congr_arg (fun z ↦ z.toCanonicalWord.toList) h⟩

/-- Decidable idempotency predicate `IsIdempotentElem` on `KiselmanMonoid α`. -/
noncomputable instance instDecidableIsIdempotentElem {α : Type*} [LinearOrder α]
    (x : KiselmanMonoid α) : Decidable (IsIdempotentElem x) :=
  decidable_of_iff' (x = idem x.content) isIdempotentElem_iff_eq_idem_content

/-! ### Rank-`n` Generator Index Subsets -/

section IndexFinsets

/-- The tail generator index subset `{i : Fin n | 0 < (i : ℕ)}` (corresponding to $\{2, \dots, n\}$
under 1-based generator indexing). -/
@[expose]
def tailFinset (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n ↦ 0 < (i : ℕ))

/-- Definitional unfolding of `tailFinset`. -/
theorem tailFinset_def (n : ℕ) :
    tailFinset n = Finset.univ.filter (fun i : Fin n ↦ 0 < (i : ℕ)) := rfl

@[simp, grind =] theorem mem_tailFinset_iff {n : ℕ} {i : Fin n} :
    i ∈ tailFinset n ↔ 0 < (i : ℕ) := by simp [tailFinset_def]

@[simp, grind =] theorem tailFinset_zero : tailFinset 0 = ∅ := by simp [tailFinset_def]

@[simp, grind =] theorem tailFinset_one : tailFinset 1 = ∅ := by ext i; simp [Fin.eq_zero i]

/-- For positive `n`, `tailFinset n` equals `Finset.univ.erase 0`. -/
theorem tailFinset_eq_univ_erase_zero {n : ℕ} [NeZero n] :
    tailFinset n = Finset.univ.erase (0 : Fin n) := by
  ext i
  simp only [mem_tailFinset_iff, Finset.mem_erase, Finset.mem_univ, and_true]
  exact ⟨fun h h0 ↦ by simp [h0] at h, fun h ↦ Nat.pos_of_ne_zero fun h0 ↦ h (Fin.ext h0)⟩

/-- The cardinality of `tailFinset n` is `n - 1`. -/
@[simp, grind =]
theorem card_tailFinset (n : ℕ) : (tailFinset n).card = n - 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have _ : NeZero n := ⟨hn⟩
    rw [tailFinset_eq_univ_erase_zero, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]

/-- For positive `n`, `0 : Fin n` does not belong to `tailFinset n`. -/
theorem zero_notMem_tailFinset {n : ℕ} [NeZero n] : (0 : Fin n) ∉ tailFinset n := by
  simp

/-- Characterization of `tailFinset n` via strict positivity `(0 : Fin n) < i` when `n ≥ 1`. -/
theorem mem_tailFinset_iff_zero_lt {n : ℕ} [NeZero n] {i : Fin n} :
    i ∈ tailFinset n ↔ (0 : Fin n) < i := by
  rw [mem_tailFinset_iff, Fin.lt_def, Fin.val_zero]

/-- The initial generator index subset `{i : Fin n | (i : ℕ) + 1 < n}` (corresponding to
$\{1, \dots, n - 1\}$ under 1-based generator indexing). -/
@[expose]
def initFinset (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) + 1 < n)

/-- Definitional unfolding of `initFinset`. -/
theorem initFinset_def (n : ℕ) :
    initFinset n = Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) + 1 < n) := rfl

@[simp, grind =] theorem mem_initFinset_iff {n : ℕ} {i : Fin n} :
    i ∈ initFinset n ↔ (i : ℕ) + 1 < n := by simp [initFinset_def]

/-- Order reversal `Fin.rev` maps `initFinset n` bijectively onto `tailFinset n`. -/
@[grind =] theorem rev_mem_tailFinset_iff_mem_initFinset {n : ℕ} {i : Fin n} :
    i.rev ∈ tailFinset n ↔ i ∈ initFinset n := by
  rw [mem_tailFinset_iff, mem_initFinset_iff, Fin.val_rev]; have hi := i.isLt; omega

/-- Order reversal `Fin.rev` maps `tailFinset n` bijectively onto `initFinset n`. -/
@[grind =] theorem rev_mem_initFinset_iff_mem_tailFinset {n : ℕ} {i : Fin n} :
    i.rev ∈ initFinset n ↔ i ∈ tailFinset n := by
  rw [← rev_mem_tailFinset_iff_mem_initFinset, Fin.rev_rev]

/-- The cardinality of `initFinset n` is `n - 1`. -/
@[simp, grind =]
theorem card_initFinset (n : ℕ) : (initFinset n).card = n - 1 := by
  have hmap : (initFinset n).map ⟨Fin.rev, Fin.rev_injective⟩ = tailFinset n := by
    ext j
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
    refine ⟨?_, fun hj ↦ ⟨j.rev, rev_mem_initFinset_iff_mem_tailFinset.mpr hj, j.rev_rev⟩⟩
    rintro ⟨i, hi, rfl⟩
    exact rev_mem_tailFinset_iff_mem_initFinset.mpr hi
  rw [← Finset.card_map ⟨Fin.rev, Fin.rev_injective⟩, hmap, card_tailFinset]

/-- The prefix generator index subset `{j : Fin n | (j : ℕ) < i}` (corresponding to
$\{1, \dots, i\}$ under 1-based generator indexing, empty when $i = 0$). -/
@[expose]
def prefixFinset (n i : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < i)

/-- Definitional unfolding of `prefixFinset`. -/
theorem prefixFinset_def (n i : ℕ) :
    prefixFinset n i = Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < i) := rfl

@[simp, grind =] theorem mem_prefixFinset_iff {n i : ℕ} {j : Fin n} :
    j ∈ prefixFinset n i ↔ (j : ℕ) < i := by simp [prefixFinset_def]

@[simp, grind =] theorem prefixFinset_zero (n : ℕ) : prefixFinset n 0 = ∅ := by
  simp [prefixFinset_def]

/-- `prefixFinset n n` is the full alphabet `Finset.univ`. -/
@[simp, grind =] theorem prefixFinset_self {n : ℕ} : prefixFinset n n = Finset.univ := by
  ext j; simp [j.isLt]

/-- Whenever `n ≤ i`, `prefixFinset n i` equals `Finset.univ`. -/
theorem prefixFinset_eq_univ_of_le {n i : ℕ} (hi : n ≤ i) :
    prefixFinset n i = Finset.univ := by
  ext j
  simp only [mem_prefixFinset_iff, Finset.mem_univ, iff_true]
  exact Nat.lt_of_lt_of_le j.isLt hi

/-- For positive `n`, `prefixFinset n 1` is the singleton `{0}`. -/
@[simp, grind =]
theorem prefixFinset_one {n : ℕ} [NeZero n] : prefixFinset n 1 = {0} := by
  ext j
  simp only [mem_prefixFinset_iff, Finset.mem_singleton]
  exact ⟨fun h ↦ Fin.ext (by simpa using Nat.lt_one_iff.mp h), fun h ↦ by simp [h]⟩

/-- Monotonicity of `prefixFinset n` in the cutoff bound. -/
theorem prefixFinset_mono {n i₁ i₂ : ℕ} (h : i₁ ≤ i₂) :
    prefixFinset n i₁ ⊆ prefixFinset n i₂ := by
  intro j hj
  exact mem_prefixFinset_iff.mpr (Nat.lt_of_lt_of_le (mem_prefixFinset_iff.mp hj) h)

/-- The truncated tail generator index subset `{j : Fin n | 0 < (j : ℕ) ∧ (j : ℕ) < k}`
(corresponding to $\{2, \dots, k\}$ under 1-based indexing, empty when $k \le 1$). -/
@[expose]
def tailPrefixFinset (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun j : Fin n ↦ 0 < (j : ℕ) ∧ (j : ℕ) < k)

/-- Definitional unfolding of `tailPrefixFinset`. -/
theorem tailPrefixFinset_def (n k : ℕ) :
    tailPrefixFinset n k = Finset.univ.filter (fun j : Fin n ↦ 0 < (j : ℕ) ∧ (j : ℕ) < k) := rfl

@[simp, grind =]
theorem mem_tailPrefixFinset_iff {n k : ℕ} {j : Fin n} :
    j ∈ tailPrefixFinset n k ↔ 0 < (j : ℕ) ∧ (j : ℕ) < k := by
  simp [tailPrefixFinset_def]

/-- When `k ≤ 1`, `tailPrefixFinset n k` is empty. -/
theorem tailPrefixFinset_eq_empty_of_le_one {n k : ℕ} (hk : k ≤ 1) :
    tailPrefixFinset n k = ∅ := by
  ext j
  simp only [mem_tailPrefixFinset_iff, Finset.notMem_empty, iff_false]
  omega

@[simp, grind =]
theorem tailPrefixFinset_zero (n : ℕ) : tailPrefixFinset n 0 = ∅ :=
  tailPrefixFinset_eq_empty_of_le_one (Nat.zero_le 1)

@[simp, grind =]
theorem tailPrefixFinset_one (n : ℕ) : tailPrefixFinset n 1 = ∅ :=
  tailPrefixFinset_eq_empty_of_le_one le_rfl

/-- At `k = n`, `tailPrefixFinset n n` coincides with `tailFinset n`. -/
@[simp, grind =]
theorem tailPrefixFinset_self {n : ℕ} : tailPrefixFinset n n = tailFinset n := by
  ext j
  simp [j.isLt]

/-- Every `tailPrefixFinset n k` is contained in `tailFinset n`. -/
theorem tailPrefixFinset_subset_tailFinset {n k : ℕ} :
    tailPrefixFinset n k ⊆ tailFinset n := by
  intro j hj
  exact mem_tailFinset_iff.mpr (mem_tailPrefixFinset_iff.mp hj).1

/-- Monotonicity of `tailPrefixFinset n` in the upper bound `k`. -/
theorem tailPrefixFinset_mono {n k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    tailPrefixFinset n k₁ ⊆ tailPrefixFinset n k₂ := by
  intro j hj
  rcases mem_tailPrefixFinset_iff.mp hj with ⟨hj0, hjk⟩
  exact mem_tailPrefixFinset_iff.mpr ⟨hj0, Nat.lt_of_lt_of_le hjk h⟩

/-- Adjoining `0 : Fin n` to `tailPrefixFinset n k` for `1 ≤ k` recovers `prefixFinset n k`. -/
theorem insert_zero_tailPrefixFinset {n : ℕ} [NeZero n] {k : ℕ} (hk : 1 ≤ k) :
    insert (0 : Fin n) (tailPrefixFinset n k) = prefixFinset n k := by
  ext j
  simp only [Finset.mem_insert, mem_tailPrefixFinset_iff, mem_prefixFinset_iff]
  refine ⟨?_, fun hjk ↦ ?_⟩
  · rintro (rfl | ⟨_, hjk⟩)
    · rw [Fin.val_zero]
      omega
    · exact hjk
  · rcases eq_or_ne (j : ℕ) 0 with h0 | h0
    · exact Or.inl (Fin.ext (by simpa using h0))
    · exact Or.inr ⟨Nat.pos_of_ne_zero h0, hjk⟩

/-- Word-level decomposition `e_{2..k} * a_1 = e_{1..k}` in `FreeMonoid (Fin n)` for `1 ≤ k`. -/
theorem idemWord_tailPrefixFinset_mul_of_zero {n : ℕ} [NeZero n] {k : ℕ} (hk : 1 ≤ k) :
    idemWord (tailPrefixFinset n k) * FreeMonoid.of 0 = idemWord (prefixFinset n k) := by
  have hm : ∀ x ∈ tailPrefixFinset n k, (0 : Fin n) < x := fun x hx ↦
    Fin.lt_def.mpr (by simpa using (mem_tailPrefixFinset_iff.mp hx).1)
  rw [← idemWord_insert_of_forall_gt hm, insert_zero_tailPrefixFinset hk]

/-- Monoid-level decomposition `e_{2..k} * a_1 = e_{1..k}` in `KiselmanMonoid (Fin n)` for
`1 ≤ k`. -/
theorem idem_tailPrefixFinset_mul_of_zero {n : ℕ} [NeZero n] {k : ℕ} (hk : 1 ≤ k) :
    idem (tailPrefixFinset n k) * of 0 = idem (prefixFinset n k) := by
  have hm : ∀ x ∈ tailPrefixFinset n k, (0 : Fin n) < x := fun x hx ↦
    Fin.lt_def.mpr (by simpa using (mem_tailPrefixFinset_iff.mp hx).1)
  rw [← idem_insert_of_forall_gt hm, insert_zero_tailPrefixFinset hk]

end IndexFinsets

/-! ### Restricted-Alphabet Word Sets $W(S)$ -/

section WordSet

/-- Set $W(S)$ of words in `FreeMonoid α` all of whose letters lie in `S : Set α`. -/
@[expose]
def wordSet {α : Type*} (S : Set α) : Set (FreeMonoid α) :=
  {w | ∀ a ∈ w.toList, a ∈ S}

/-- Definitional unfolding of `wordSet`. -/
theorem wordSet_def {α : Type*} (S : Set α) :
    wordSet S = {w | ∀ a ∈ w.toList, a ∈ S} := rfl

/-- Letterwise characterization of membership in `wordSet S`. -/
@[grind =]
theorem mem_wordSet_iff {α : Type*} {S : Set α} {w : FreeMonoid α} :
    w ∈ wordSet S ↔ ∀ a ∈ w.toList, a ∈ S := Iff.rfl

@[simp]
theorem one_mem_wordSet {α : Type*} (S : Set α) : (1 : FreeMonoid α) ∈ wordSet S := by
  simp [mem_wordSet_iff]

@[simp, grind =]
theorem of_mem_wordSet_iff {α : Type*} {S : Set α} {a : α} :
    FreeMonoid.of a ∈ wordSet S ↔ a ∈ S := by
  simp [mem_wordSet_iff]

@[simp, grind =]
theorem mul_mem_wordSet_iff {α : Type*} {S : Set α} {u v : FreeMonoid α} :
    u * v ∈ wordSet S ↔ u ∈ wordSet S ∧ v ∈ wordSet S := by
  simp [mem_wordSet_iff, FreeMonoid.toList_mul, List.mem_append, or_imp, forall_and]

/-- `wordSet` is monotone with respect to subset inclusion on the alphabet. -/
theorem wordSet_mono {α : Type*} {S T : Set α} (h : S ⊆ T) :
    wordSet S ⊆ wordSet T :=
  fun _ hw ↦ mem_wordSet_iff.mpr fun a ha ↦ h (mem_wordSet_iff.mp hw a ha)

/-- Canonical reduction preserves membership in `wordSet S`. -/
theorem can_mem_wordSet {α : Type*} [LinearOrder α] {S : Set α} {w : FreeMonoid α}
    (hw : w ∈ wordSet S) : can w ∈ wordSet S :=
  mem_wordSet_iff.mpr fun _ ha ↦ mem_wordSet_iff.mp hw _ ((can_sublist w).subset ha)

/-- The decreasing subset word `idemWord X` belongs to `wordSet S` whenever `(X : Set α) ⊆ S`. -/
theorem idemWord_mem_wordSet {α : Type*} [LinearOrder α] {X : Finset α} {S : Set α}
    (hX : (X : Set α) ⊆ S) : idemWord X ∈ wordSet S :=
  mem_wordSet_iff.mpr fun _ ha ↦
    hX (Finset.mem_coe.mpr ((Finset.mem_sort (· ≥ ·)).mp (toList_idemWord X ▸ ha)))

/-- A word over `Fin n` (`n ≥ 1`) lies in `wordSet (tailFinset n)` iff `0` does not occur in it. -/
theorem mem_wordSet_tailFinset_iff {n : ℕ} [NeZero n] {w : FreeMonoid (Fin n)} :
    w ∈ wordSet (tailFinset n : Set (Fin n)) ↔ (0 : Fin n) ∉ w.toList := by
  simp only [mem_wordSet_iff, Finset.mem_coe, mem_tailFinset_iff]
  refine ⟨fun h h0 ↦ Nat.lt_irrefl 0 (by simpa using h 0 h0), fun h0 a ha ↦ ?_⟩
  refine Nat.pos_of_ne_zero fun ha0 ↦ ?_
  have ha_eq : a = 0 := Fin.ext (by simpa using ha0)
  exact h0 (ha_eq ▸ ha)

end WordSet

/-! ### Parabolic Submonoids, Tail Submonoid, and $K_n^1$ -/

section SubmonoidsAndPartition

/-- Submonoid $\langle a_i \mid i \in I \rangle$ of `KiselmanMonoid (Fin n)` generated by a subset
`I : Finset (Fin n)` of canonical generators. -/
@[expose]
def genSubmonoid {n : ℕ} (I : Finset (Fin n)) : Submonoid (KiselmanMonoid (Fin n)) :=
  Submonoid.closure (of '' (I : Set (Fin n)))

/-- Definitional unfolding of `genSubmonoid`. -/
theorem genSubmonoid_def {n : ℕ} (I : Finset (Fin n)) :
    genSubmonoid I = Submonoid.closure (of '' (I : Set (Fin n))) := rfl

@[simp, grind =]
theorem mem_genSubmonoid_iff {n : ℕ} {I : Finset (Fin n)} {x : KiselmanMonoid (Fin n)} :
    x ∈ genSubmonoid I ↔ x.content ⊆ I := by
  rw [genSubmonoid_def, mem_closure_image_of_iff, Finset.coe_subset]

/-- Membership in `genSubmonoid I` is equivalent to `x.toCanonicalWord ∈ wordSet I`. -/
theorem mem_genSubmonoid_iff_toCanonicalWord_mem_wordSet {n : ℕ} {I : Finset (Fin n)}
    {x : KiselmanMonoid (Fin n)} :
    x ∈ genSubmonoid I ↔ x.toCanonicalWord ∈ wordSet (I : Set (Fin n)) := by
  rw [mem_genSubmonoid_iff, mem_wordSet_iff, Finset.subset_iff]
  simp only [Finset.mem_coe, mem_content_iff]

/-- A generator `of i` belongs to `genSubmonoid I` if and only if `i ∈ I`. -/
@[grind =]
theorem of_mem_genSubmonoid_iff {n : ℕ} {I : Finset (Fin n)} {i : Fin n} :
    of i ∈ genSubmonoid I ↔ i ∈ I := by
  simp

/-- A quotient image `mk w` belongs to `genSubmonoid I` if and only if `w ∈ wordSet I`. -/
@[grind =]
theorem mk_mem_genSubmonoid_iff {n : ℕ} {I : Finset (Fin n)} {w : FreeMonoid (Fin n)} :
    mk w ∈ genSubmonoid I ↔ w ∈ wordSet (I : Set (Fin n)) := by
  simp [mem_wordSet_iff, Finset.subset_iff]

/-- A subset idempotent `idem X` belongs to `genSubmonoid I` if and only if `X ⊆ I`. -/
@[grind =]
theorem idem_mem_genSubmonoid_iff {n : ℕ} {I X : Finset (Fin n)} :
    idem X ∈ genSubmonoid I ↔ X ⊆ I := by
  simp

/-- Decidable membership in `genSubmonoid I` via `x.content ⊆ I`. -/
noncomputable instance instDecidableMemGenSubmonoid {n : ℕ} (I : Finset (Fin n))
    (x : KiselmanMonoid (Fin n)) : Decidable (x ∈ genSubmonoid I) :=
  decidable_of_iff' (x.content ⊆ I) mem_genSubmonoid_iff

/-- Canonical monoid isomorphism between `genSubmonoid I` and `KiselmanMonoid (Fin I.card)`. -/
@[expose]
noncomputable def genSubmonoidEquiv {n : ℕ} (I : Finset (Fin n)) :
    ↥(genSubmonoid I) ≃* KiselmanMonoid (Fin I.card) :=
  finsetClosureEquiv I

/-- Definitional unfolding of `genSubmonoidEquiv`. -/
theorem genSubmonoidEquiv_def {n : ℕ} (I : Finset (Fin n)) :
    genSubmonoidEquiv I = finsetClosureEquiv I := rfl

@[simp, grind =]
theorem coe_genSubmonoidEquiv_symm_of {n : ℕ} (I : Finset (Fin n)) (i : Fin I.card) :
    (((genSubmonoidEquiv I).symm (of i) : ↥(genSubmonoid I)) : KiselmanMonoid (Fin n)) =
      of (I.orderEmbOfFin rfl i) :=
  coe_finsetClosureEquiv_symm_of I i

/-- The cardinality of `genSubmonoid I` equals `|K_{|I|}|`. -/
theorem card_genSubmonoid {n : ℕ} (I : Finset (Fin n)) :
    Fintype.card ↥(genSubmonoid I) = Fintype.card (KiselmanMonoid (Fin I.card)) :=
  Fintype.card_congr (genSubmonoidEquiv I).toEquiv

/-- Tail submonoid $\langle a_2, \dots, a_n \rangle$ of `KiselmanMonoid (Fin n)` generated by
`tailFinset n`. -/
@[expose]
def tailSubmonoid (n : ℕ) : Submonoid (KiselmanMonoid (Fin n)) :=
  genSubmonoid (tailFinset n)

/-- Definitional unfolding of `tailSubmonoid`. -/
theorem tailSubmonoid_def (n : ℕ) : tailSubmonoid n = genSubmonoid (tailFinset n) := rfl

/-- Unconditional subset characterization `x ∈ tailSubmonoid n ↔ x.content ⊆ tailFinset n`. -/
theorem mem_tailSubmonoid_iff_subset {n : ℕ} {x : KiselmanMonoid (Fin n)} :
    x ∈ tailSubmonoid n ↔ x.content ⊆ tailFinset n := by
  rw [tailSubmonoid_def, mem_genSubmonoid_iff]

/-- For `n ≥ 1`, an element lies in `tailSubmonoid n` iff `0 : Fin n` is absent from its content. -/
@[simp, grind =]
theorem mem_tailSubmonoid_iff {n : ℕ} [NeZero n] {x : KiselmanMonoid (Fin n)} :
    x ∈ tailSubmonoid n ↔ (0 : Fin n) ∉ x.content := by
  rw [mem_tailSubmonoid_iff_subset, tailFinset_eq_univ_erase_zero]
  exact ⟨fun h h0 ↦ Finset.notMem_erase 0 Finset.univ (h h0),
    fun h0 i hi ↦ Finset.mem_erase.mpr ⟨fun hi0 ↦ h0 (hi0 ▸ hi), Finset.mem_univ i⟩⟩

/-- Membership in `tailSubmonoid n` is equivalent to
`x.toCanonicalWord ∈ wordSet (tailFinset n)`. -/
theorem mem_tailSubmonoid_iff_toCanonicalWord_mem_wordSet {n : ℕ} {x : KiselmanMonoid (Fin n)} :
    x ∈ tailSubmonoid n ↔ x.toCanonicalWord ∈ wordSet (tailFinset n : Set (Fin n)) := by
  rw [tailSubmonoid_def, mem_genSubmonoid_iff_toCanonicalWord_mem_wordSet]

@[simp, grind =]
theorem of_mem_tailSubmonoid_iff {n : ℕ} {i : Fin n} :
    of i ∈ tailSubmonoid n ↔ i ∈ tailFinset n := by
  rw [tailSubmonoid_def, of_mem_genSubmonoid_iff]

@[simp, grind =]
theorem mk_mem_tailSubmonoid_iff {n : ℕ} {w : FreeMonoid (Fin n)} :
    mk w ∈ tailSubmonoid n ↔ w ∈ wordSet (tailFinset n : Set (Fin n)) := by
  rw [tailSubmonoid_def, mk_mem_genSubmonoid_iff]

/-- The tail idempotent `idem (tailFinset n)` belongs to `tailSubmonoid n`. -/
theorem idem_tailFinset_mem_tailSubmonoid (n : ℕ) :
    idem (tailFinset n) ∈ tailSubmonoid n := by
  rw [mem_tailSubmonoid_iff_subset, content_idem]

/-- Every truncated tail idempotent `idem (tailPrefixFinset n k)` belongs to `tailSubmonoid n`. -/
theorem idem_tailPrefixFinset_mem_tailSubmonoid (n k : ℕ) :
    idem (tailPrefixFinset n k) ∈ tailSubmonoid n := by
  rw [mem_tailSubmonoid_iff_subset, content_idem]
  exact tailPrefixFinset_subset_tailFinset

/-- Decidable membership in `tailSubmonoid n` via `x.content ⊆ tailFinset n`. -/
noncomputable instance instDecidableMemTailSubmonoid (n : ℕ) (x : KiselmanMonoid (Fin n)) :
    Decidable (x ∈ tailSubmonoid n) :=
  decidable_of_iff' (x.content ⊆ tailFinset n) mem_tailSubmonoid_iff_subset

/-- For `n ≥ 1`, the zero element `zeroElem (Fin n)` does not lie in `tailSubmonoid n`. -/
theorem zeroElem_notMem_tailSubmonoid {n : ℕ} [NeZero n] :
    zeroElem (Fin n) ∉ tailSubmonoid n := by
  simp

/-- Canonical monoid isomorphism between `tailSubmonoid n` and `KiselmanMonoid (Fin (n - 1))`. -/
@[expose]
noncomputable def tailSubmonoidEquiv (n : ℕ) :
    ↥(tailSubmonoid n) ≃* KiselmanMonoid (Fin (n - 1)) :=
  (genSubmonoidEquiv (tailFinset n)).trans (mapOrderIso (Fin.castOrderIso (card_tailFinset n)))

/-- Definitional unfolding of `tailSubmonoidEquiv`. -/
theorem tailSubmonoidEquiv_def (n : ℕ) :
    tailSubmonoidEquiv n =
      (genSubmonoidEquiv (tailFinset n)).trans
        (mapOrderIso (Fin.castOrderIso (card_tailFinset n))) := rfl

/-- The cardinality of `tailSubmonoid n` equals `|K_{n - 1}|`. -/
theorem card_tailSubmonoid (n : ℕ) :
    Fintype.card ↥(tailSubmonoid n) = Fintype.card (KiselmanMonoid (Fin (n - 1))) :=
  Fintype.card_congr (tailSubmonoidEquiv n).toEquiv

/-- Subset $K_n^1 = \{x \in K_n \mid 1 \in c(x)\}$ of elements of `KiselmanMonoid (Fin n)` (`n ≥ 1`)
whose canonical word contains the first generator `0 : Fin n`. -/
@[expose]
def containsFirstSet (n : ℕ) [NeZero n] : Set (KiselmanMonoid (Fin n)) :=
  {x | (0 : Fin n) ∈ x.content}

/-- Definitional unfolding of `containsFirstSet`. -/
theorem containsFirstSet_def (n : ℕ) [NeZero n] :
    containsFirstSet n = {x | (0 : Fin n) ∈ x.content} := rfl

@[simp, grind =]
theorem mem_containsFirstSet_iff {n : ℕ} [NeZero n] {x : KiselmanMonoid (Fin n)} :
    x ∈ containsFirstSet n ↔ (0 : Fin n) ∈ x.content := Iff.rfl

/-- Decidable membership in `containsFirstSet n`. -/
noncomputable instance instDecidableMemContainsFirstSet (n : ℕ) [NeZero n]
    (x : KiselmanMonoid (Fin n)) : Decidable (x ∈ containsFirstSet n) :=
  decidable_of_iff' ((0 : Fin n) ∈ x.content) mem_containsFirstSet_iff

/-- Subsemigroup $K_n^1$ of `KiselmanMonoid (Fin n)` (`n ≥ 1`) consisting of all elements whose
content contains `0 : Fin n`. -/
@[expose]
def containsFirstSubsemigroup (n : ℕ) [NeZero n] : Subsemigroup (KiselmanMonoid (Fin n)) where
  carrier := containsFirstSet n
  mul_mem' hx hy := by
    rw [mem_containsFirstSet_iff, content_mul, Finset.mem_union]
    exact Or.inl hx

/-- Definitional unfolding of the carrier of `containsFirstSubsemigroup`. -/
theorem containsFirstSubsemigroup_def (n : ℕ) [NeZero n] :
    (containsFirstSubsemigroup n).carrier = containsFirstSet n := rfl

@[simp]
theorem coe_containsFirstSubsemigroup (n : ℕ) [NeZero n] :
    (containsFirstSubsemigroup n : Set (KiselmanMonoid (Fin n))) = containsFirstSet n := rfl

@[simp, grind =]
theorem mem_containsFirstSubsemigroup_iff {n : ℕ} [NeZero n] {x : KiselmanMonoid (Fin n)} :
    x ∈ containsFirstSubsemigroup n ↔ (0 : Fin n) ∈ x.content := Iff.rfl

/-- Decidable membership in `containsFirstSubsemigroup n`. -/
noncomputable instance instDecidableMemContainsFirstSubsemigroup (n : ℕ) [NeZero n]
    (x : KiselmanMonoid (Fin n)) : Decidable (x ∈ containsFirstSubsemigroup n) :=
  decidable_of_iff' ((0 : Fin n) ∈ x.content) mem_containsFirstSubsemigroup_iff

/-- For `n ≥ 1`, `zeroElem (Fin n)` belongs to `containsFirstSet n`. -/
theorem zeroElem_mem_containsFirstSet {n : ℕ} [NeZero n] :
    zeroElem (Fin n) ∈ containsFirstSet n := by simp

/-- For `n ≥ 1`, `of (0 : Fin n)` belongs to `containsFirstSet n`. -/
theorem of_zero_mem_containsFirstSet {n : ℕ} [NeZero n] :
    of (0 : Fin n) ∈ containsFirstSet n := by simp

/-- Complement relation `(x ∉ containsFirstSet n) ↔ x ∈ tailSubmonoid n` for `n ≥ 1`. -/
@[grind =]
theorem notMem_containsFirstSet_iff_mem_tailSubmonoid {n : ℕ} [NeZero n]
    {x : KiselmanMonoid (Fin n)} :
    x ∉ containsFirstSet n ↔ x ∈ tailSubmonoid n := by
  rw [mem_containsFirstSet_iff, mem_tailSubmonoid_iff]

/-- Complement relation `(x ∉ tailSubmonoid n) ↔ x ∈ containsFirstSet n` for `n ≥ 1`. -/
@[grind =]
theorem notMem_tailSubmonoid_iff_mem_containsFirstSet {n : ℕ} [NeZero n]
    {x : KiselmanMonoid (Fin n)} :
    x ∉ tailSubmonoid n ↔ x ∈ containsFirstSet n := by
  rw [mem_tailSubmonoid_iff, mem_containsFirstSet_iff, not_not]

/-- `containsFirstSet n` and `tailSubmonoid n` are disjoint in `KiselmanMonoid (Fin n)`. -/
theorem disjoint_containsFirstSet_tailSubmonoid {n : ℕ} [NeZero n] :
    Disjoint (containsFirstSet n) (tailSubmonoid n : Set (KiselmanMonoid (Fin n))) :=
  Set.disjoint_left.mpr fun _ hxFirst hxTail ↦ (mem_tailSubmonoid_iff.mp hxTail) hxFirst

/-- `tailSubmonoid n` and `containsFirstSet n` partition `KiselmanMonoid (Fin n)`. -/
theorem tailSubmonoid_union_containsFirstSet {n : ℕ} [NeZero n] :
    (tailSubmonoid n : Set (KiselmanMonoid (Fin n))) ∪ containsFirstSet n = Set.univ := by
  ext x
  simp only [Set.mem_union, SetLike.mem_coe, mem_tailSubmonoid_iff, mem_containsFirstSet_iff,
    Set.mem_univ, iff_true]
  exact Or.symm (em ((0 : Fin n) ∈ x.content))

end SubmonoidsAndPartition

/-! ### Section 3: Word Shortening and Exponential Letter-Multiplicity Bounds -/

section ShorteningAndBounds

/-- Right word-shortening identity: if every letter of `w : FreeMonoid (Fin n)` is strictly smaller
than `i`, then `of i * mk w * of i = of i * mk w`. -/
theorem shorten_right {n : ℕ} (i : Fin n) {w : FreeMonoid (Fin n)}
    (hw : w ∈ wordSet {k : Fin n | k < i}) :
    of i * mk w * of i = of i * mk w :=
  of_mul_mk_mul_of_of_forall_lt fun k hk ↦ hw k hk

/-- Left word-shortening identity: if every letter of `w : FreeMonoid (Fin n)` is strictly greater
than `i`, then `of i * mk w * of i = mk w * of i`. -/
theorem shorten_left {n : ℕ} (i : Fin n) {w : FreeMonoid (Fin n)}
    (hw : w ∈ wordSet {j : Fin n | i < j}) :
    of i * mk w * of i = mk w * of i :=
  of_mul_mk_mul_of_of_forall_gt fun j hj ↦ hw j hj

/-- First-half exponential letter-multiplicity bound: if `w : FreeMonoid (Fin n)` is a word of
minimal length representing `x : KiselmanMonoid (Fin n)` and `(i : ℕ) + 1 ≤ (n + 1) / 2`
($i \le \lceil n / 2 \rceil$ in 1-based indexing), then `i` occurs at most `2 ^ (i : ℕ)` times in
`w`. -/
theorem count_le_two_pow_of_minimal_first_half {n : ℕ} {x : KiselmanMonoid (Fin n)}
    {w : FreeMonoid (Fin n)} (hx : x = mk w)
    (hmin : ∀ v : FreeMonoid (Fin n), x = mk v → w.toList.length ≤ v.toList.length)
    {i : Fin n} (hi : (i : ℕ) + 1 ≤ (n + 1) / 2) :
    w.toList.count i ≤ 2 ^ (i : ℕ) := by
  have hw : IsCanonicalWord w :=
    (minimal_length_mem_equivClass_iff_isCanonicalWord (self_mem_equivClass w)).mp
      fun v hv ↦ hmin v (hx.trans (mem_equivClass_iff.mp hv).symm)
  have hmin_eq : min (i : ℕ) (n - 1 - (i : ℕ)) = (i : ℕ) := min_eq_left (by omega)
  simpa only [hmin_eq] using count_le_two_pow_min_fin hw i

/-- Second-half exponential letter-multiplicity bound: if `w : FreeMonoid (Fin n)` is a word of
minimal length representing `x : KiselmanMonoid (Fin n)` and `(n + 2) / 2 ≤ (i : ℕ) + 1`
($i \ge \lceil (n + 1) / 2 \rceil$ in 1-based indexing), then `i` occurs at most
`2 ^ (n - 1 - (i : ℕ))` times in `w`. -/
theorem count_le_two_pow_of_minimal_second_half {n : ℕ} {x : KiselmanMonoid (Fin n)}
    {w : FreeMonoid (Fin n)} (hx : x = mk w)
    (hmin : ∀ v : FreeMonoid (Fin n), x = mk v → w.toList.length ≤ v.toList.length)
    {i : Fin n} (hi : (n + 2) / 2 ≤ (i : ℕ) + 1) :
    w.toList.count i ≤ 2 ^ (n - 1 - (i : ℕ)) := by
  have hw : IsCanonicalWord w :=
    (minimal_length_mem_equivClass_iff_isCanonicalWord (self_mem_equivClass w)).mp
      fun v hv ↦ hmin v (hx.trans (mem_equivClass_iff.mp hv).symm)
  have hmin_eq : min (i : ℕ) (n - 1 - (i : ℕ)) = n - 1 - (i : ℕ) :=
    min_eq_right (by have := i.isLt; omega)
  simpa only [hmin_eq] using count_le_two_pow_min_fin hw i

/-- In any canonical word over `Fin n` (`n ≥ 1`), the first letter `0 : Fin n` occurs at most
once. -/
theorem count_zero_le_one_of_isCanonicalWord {n : ℕ} [NeZero n] {w : FreeMonoid (Fin n)}
    (hw : IsCanonicalWord w) : w.toList.count (0 : Fin n) ≤ 1 := by
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  have h0 : ((0 : Fin n) : ℕ) + 1 ≤ (n + 1) / 2 := by
    rw [Fin.val_zero]
    omega
  refine count_le_two_pow_of_minimal_first_half rfl (fun v hv ↦ ?_) h0
  exact (minimal_length_mem_equivClass_iff_isCanonicalWord (self_mem_equivClass w)).mpr hw v
    (mem_equivClass_iff.mpr hv.symm)

private lemma list_split_first {α : Type*} (a : α) :
    ∀ {L : List α}, a ∈ L → ∃ p q : List α, L = p ++ a :: q ∧ a ∉ p
  | [], h => absurd h List.not_mem_nil
  | b :: tl, h => by
    classical
    by_cases hba : b = a
    · subst hba
      exact ⟨[], tl, rfl, List.not_mem_nil⟩
    · rcases list_split_first a ((List.mem_cons.mp h).resolve_left (Ne.symm hba)) with
        ⟨p, q, rfl, hp⟩
      exact ⟨b :: p, q, rfl, fun hm ↦ (List.mem_cons.mp hm).elim (fun hab ↦ hba hab.symm) hp⟩

/-- Every canonical word `w : FreeMonoid (Fin n)` (`n ≥ 1`) in which `0` occurs splits as
`w = w₁ * FreeMonoid.of 0 * w₂` for canonical words `w₁, w₂ ∈ wordSet (tailFinset n)`. -/
theorem exists_eq_mul_zero_mul_of_isCanonicalWord_of_mem {n : ℕ} [NeZero n]
    {w : FreeMonoid (Fin n)} (hw : IsCanonicalWord w) (h0 : (0 : Fin n) ∈ w.toList) :
    ∃ w₁ w₂ : FreeMonoid (Fin n),
      w₁ ∈ wordSet (tailFinset n : Set (Fin n)) ∧
      w₂ ∈ wordSet (tailFinset n : Set (Fin n)) ∧
      IsCanonicalWord w₁ ∧ IsCanonicalWord w₂ ∧
      w = w₁ * FreeMonoid.of 0 * w₂ := by
  have hcnt := count_zero_le_one_of_isCanonicalWord hw
  rcases list_split_first (0 : Fin n) h0 with ⟨p, q, hL, hp⟩
  have hp0 : p.count (0 : Fin n) = 0 := List.count_eq_zero.mpr hp
  have hq : (0 : Fin n) ∉ q := by
    apply List.count_eq_zero.mp
    rw [hL] at hcnt
    simp only [List.count_append, List.count_cons_self, hp0, zero_add] at hcnt
    omega
  let w₁ := FreeMonoid.ofList p
  let w₂ := FreeMonoid.ofList q
  have hw_eq : w = w₁ * FreeMonoid.of 0 * w₂ := FreeMonoid.ext (by
    simpa only [w₁, w₂, FreeMonoid.toList_mul, FreeMonoid.toList_ofList, FreeMonoid.toList_of,
      List.cons_append, List.nil_append, List.append_assoc] using hL)
  exact ⟨w₁, w₂, mem_wordSet_tailFinset_iff.mpr hp, mem_wordSet_tailFinset_iff.mpr hq,
    (hw_eq ▸ hw).of_mul_left.of_mul_left, (hw_eq ▸ hw).of_mul_right, hw_eq⟩

/-- Uniqueness of the `0`-factorization `w₁ * FreeMonoid.of 0 * u₁ = w₂ * FreeMonoid.of 0 * u₂`
when `w₁, w₂ ∈ wordSet (tailFinset n)`. -/
theorem mul_zero_mul_eq_iff {n : ℕ} [NeZero n] {w₁ u₁ w₂ u₂ : FreeMonoid (Fin n)}
    (hw₁ : w₁ ∈ wordSet (tailFinset n : Set (Fin n)))
    (hw₂ : w₂ ∈ wordSet (tailFinset n : Set (Fin n))) :
    w₁ * FreeMonoid.of 0 * u₁ = w₂ * FreeMonoid.of 0 * u₂ ↔ w₁ = w₂ ∧ u₁ = u₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have h₁ := mem_wordSet_tailFinset_iff.mp hw₁
  have h₂ := mem_wordSet_tailFinset_iff.mp hw₂
  have hL : w₁.toList ++ (0 : Fin n) :: u₁.toList = w₂.toList ++ (0 : Fin n) :: u₂.toList := by
    simpa only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.cons_append, List.nil_append,
      List.append_assoc] using congr_arg FreeMonoid.toList h
  rcases List.append_eq_append_iff.mp hL with ⟨c, hc₁, hc₂⟩ | ⟨c, hc₁, hc₂⟩
  · cases c with
    | nil =>
      rw [List.append_nil] at hc₁
      rw [List.nil_append, List.cons.injEq] at hc₂
      exact ⟨FreeMonoid.ext hc₁.symm, FreeMonoid.ext hc₂.2⟩
    | cons d tl =>
      rw [List.cons_append, List.cons.injEq] at hc₂
      exact absurd (hc₂.1 ▸ hc₁ ▸ List.mem_append_right _ List.mem_cons_self) h₂
  · cases c with
    | nil =>
      rw [List.append_nil] at hc₁
      rw [List.nil_append, List.cons.injEq] at hc₂
      exact ⟨FreeMonoid.ext hc₁, FreeMonoid.ext hc₂.2.symm⟩
    | cons d tl =>
      rw [List.cons_append, List.cons.injEq] at hc₂
      exact absurd (hc₂.1 ▸ hc₁ ▸ List.mem_append_right _ List.mem_cons_self) h₁

end ShorteningAndBounds

/-! ### Subsection 3.1: Contiguous Subwords, Canonical Words, and $k$-Step Reductions -/

section CanonicalWordsAndStepPow

/-- Contiguous subword (factor) relation on `FreeMonoid α`: `u` occurs as a contiguous block of
`w`. -/
@[expose]
def IsSubword {α : Type*} (u w : FreeMonoid α) : Prop :=
  u.toList <:+: w.toList

/-- Definitional unfolding of `IsSubword`. -/
theorem isSubword_def {α : Type*} (u w : FreeMonoid α) :
    IsSubword u w = (u.toList <:+: w.toList) := rfl

@[simp, grind =]
theorem isSubword_iff {α : Type*} {u w : FreeMonoid α} :
    IsSubword u w ↔ u.toList <:+: w.toList := Iff.rfl

/-- Multiplicative factorization characterization of contiguous subwords in `FreeMonoid α`. -/
theorem isSubword_iff_exists_mul {α : Type*} {u w : FreeMonoid α} :
    IsSubword u w ↔ ∃ p q : FreeMonoid α, w = p * u * q := by
  rw [isSubword_iff]
  refine ⟨fun ⟨l₁, l₂, h⟩ ↦ ⟨FreeMonoid.ofList l₁, FreeMonoid.ofList l₂, FreeMonoid.ext ?_⟩, ?_⟩
  · simpa only [FreeMonoid.toList_mul, FreeMonoid.toList_ofList, List.append_assoc] using h.symm
  · rintro ⟨p, q, rfl⟩
    exact ⟨p.toList, q.toList, by simp [FreeMonoid.toList_mul, List.append_assoc]⟩

/-- Every contiguous subword of a canonical word is canonical. -/
theorem IsCanonicalWord.of_isSubword {α : Type*} [LinearOrder α] {u w : FreeMonoid α}
    (hw : IsCanonicalWord w) (huw : IsSubword u w) : IsCanonicalWord u := by
  rcases isSubword_iff_exists_mul.mp huw with ⟨p, q, rfl⟩
  exact hw.of_mul_mid

/-- Every equivalence class `equivClass w` in `FreeMonoid (Fin n)` contains a unique word of
minimal length. -/
theorem existsUnique_minimal_length_in_equivClass {n : ℕ} (w : FreeMonoid (Fin n)) :
    ∃! v : FreeMonoid (Fin n),
      v ∈ equivClass w ∧ ∀ u ∈ equivClass w, v.toList.length ≤ u.toList.length :=
  existsUnique_minimal_length_mem_equivClass w

/-- A word `v ∈ equivClass w` in `FreeMonoid (Fin n)` is the element of minimal length in
`equivClass w` if and only if `v` is canonical. -/
theorem minimal_length_in_equivClass_iff_isCanonicalWord {n : ℕ} {w v : FreeMonoid (Fin n)}
    (hv : v ∈ equivClass w) :
    (∀ u ∈ equivClass w, v.toList.length ≤ u.toList.length) ↔ IsCanonicalWord v :=
  minimal_length_mem_equivClass_iff_isCanonicalWord hv

/-- Exact $k$-step Kiselman deletion relation $\overset{k}{\to}$ on `FreeMonoid α`. -/
@[expose]
def StepPow (α : Type*) [LinearOrder α] : ℕ → FreeMonoid α → FreeMonoid α → Prop
  | 0 => Eq
  | k + 1 => fun u w ↦ ∃ v, Step α u v ∧ StepPow α k v w

/-- Definitional unfolding of `StepPow α 0`. -/
theorem stepPow_zero_def (α : Type*) [LinearOrder α] : StepPow α 0 = Eq := rfl

/-- Definitional unfolding of `StepPow α (k + 1)`. -/
theorem stepPow_succ_def (α : Type*) [LinearOrder α] (k : ℕ) (u w : FreeMonoid α) :
    StepPow α (k + 1) u w = ∃ v, Step α u v ∧ StepPow α k v w := rfl

@[simp, grind =]
theorem stepPow_zero_iff {α : Type*} [LinearOrder α] {u w : FreeMonoid α} :
    StepPow α 0 u w ↔ u = w := Iff.rfl

/-- Characterization of `StepPow α (k + 1)`. -/
@[grind =] theorem stepPow_succ_iff {α : Type*} [LinearOrder α] {k : ℕ} {u w : FreeMonoid α} :
    StepPow α (k + 1) u w ↔ ∃ v, Step α u v ∧ StepPow α k v w := Iff.rfl

/-- The $1$-step deletion relation `StepPow α 1` coincides with `Step α`. -/
@[simp, grind =]
theorem stepPow_one_iff {α : Type*} [LinearOrder α] {u w : FreeMonoid α} :
    StepPow α 1 u w ↔ Step α u w := by
  simp [StepPow]

/-- Composition of $k$-step and $m$-step Kiselman deletion derivations yields a $(k + m)$-step
derivation. -/
theorem stepPow_add {α : Type*} [LinearOrder α] {k m : ℕ} {u v w : FreeMonoid α}
    (h₁ : StepPow α k u v) (h₂ : StepPow α m v w) : StepPow α (k + m) u w := by
  induction k generalizing u with
  | zero =>
    rw [zero_add, stepPow_zero_iff.mp h₁]
    exact h₂
  | succ k ih =>
    rcases stepPow_succ_iff.mp h₁ with ⟨z, hsz, hzv⟩
    rw [Nat.succ_add]
    exact stepPow_succ_iff.mpr ⟨z, hsz, ih hzv⟩

/-- The reflexive-transitive closure `StepsTo α` coincides with
$\bigcup_{k \ge 0} \overset{k}{\to}$. -/
theorem stepsTo_iff_exists_stepPow {α : Type*} [LinearOrder α] {w w' : FreeMonoid α} :
    StepsTo α w w' ↔ ∃ k : ℕ, StepPow α k w w' := by
  constructor
  · intro h
    rw [stepsTo_def, PaperLib.FreeMonoid.rewritesTo_iff_reflTransGen] at h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ hs ih =>
      rw [← step_def] at hs
      rcases ih with ⟨k, hk⟩
      exact ⟨k + 1, stepPow_add hk (stepPow_one_iff.mpr hs)⟩
  · rintro ⟨k, hk⟩
    induction k generalizing w with
    | zero =>
      rw [stepPow_zero_iff.mp hk, stepsTo_def]
      exact PaperLib.FreeMonoid.RewritesTo.refl _
    | succ k ih =>
      rcases stepPow_succ_iff.mp hk with ⟨v, hsv, hvw'⟩
      have hrest := ih hvw'
      rw [stepsTo_def] at hrest ⊢
      rw [step_def] at hsv
      exact PaperLib.FreeMonoid.RewritesTo.head hsv hrest

/-- Fundamental properties of `can` and `StepsTo` on `FreeMonoid (Fin n)`:
(i) `mk v = mk w → can v = can w`;
(ii) `IsCanonicalWord w ↔ w = can w`;
(iii) `StepsTo (Fin n) v w → mk v = mk w`;
(iv) `StepsTo (Fin n) w (can w)`. -/
theorem canonical_and_step_basic {n : ℕ} (v w : FreeMonoid (Fin n)) :
    (mk v = mk w → can v = can w) ∧
    (IsCanonicalWord w ↔ w = can w) ∧
    (StepsTo (Fin n) v w → mk v = mk w) ∧
    StepsTo (Fin n) w (can w) :=
  ⟨mk_eq_mk_iff_can_eq.mp,
    ⟨fun hw ↦ hw.can_eq_self.symm, fun hw ↦ hw.symm ▸ isCanonicalWord_can w⟩,
    mk_eq_of_stepsTo,
    stepsTo_can w⟩

/-- Two elements of `KiselmanMonoid (Fin n)` with equal canonical forms `toCanonicalWord` are
equal. -/
theorem eq_of_toCanonicalWord_eq {n : ℕ} {x y : KiselmanMonoid (Fin n)}
    (h : x.toCanonicalWord = y.toCanonicalWord) : x = y :=
  toCanonicalWord_injective h

/-- Erasure injectivity for canonical words avoiding the first generator `0 : Fin n`: if
`u, v, w ∈ wordSet (tailFinset n)` are canonical, both `w * FreeMonoid.of 0 * u` and
`w * FreeMonoid.of 0 * v` are canonical, and `u ≠ v`, then `mk (w * u) ≠ mk (w * v)`. -/
theorem mk_mul_ne_of_isCanonicalWord_zero {n : ℕ} [NeZero n] {u v w : FreeMonoid (Fin n)}
    (hu_mem : u ∈ wordSet (tailFinset n : Set (Fin n)))
    (hv_mem : v ∈ wordSet (tailFinset n : Set (Fin n)))
    (hw_mem : w ∈ wordSet (tailFinset n : Set (Fin n)))
    (hu : IsCanonicalWord u) (hv : IsCanonicalWord v) (hw : IsCanonicalWord w)
    (hwu : IsCanonicalWord (w * FreeMonoid.of 0 * u))
    (hwv : IsCanonicalWord (w * FreeMonoid.of 0 * v))
    (hne : u ≠ v) : mk (w * u) ≠ mk (w * v) := by
  let _ : OrderBot (Fin n) := { bot := 0, bot_le := fun i ↦ Fin.le_def.mpr (Nat.zero_le i.1) }
  exact mk_mul_ne_of_ne_of_isCanonicalWord_bot hu hv hw
    (mem_wordSet_tailFinset_iff.mp hu_mem)
    (mem_wordSet_tailFinset_iff.mp hv_mem)
    (mem_wordSet_tailFinset_iff.mp hw_mem)
    hwu hwv hne

/-- Equality form of middle-`0` erasure cancellation: under the hypotheses of
`mk_mul_ne_of_isCanonicalWord_zero`, `mk (w * u) = mk (w * v)` implies `u = v`. -/
theorem eq_of_mk_mul_eq_of_isCanonicalWord_zero {n : ℕ} [NeZero n] {u v w : FreeMonoid (Fin n)}
    (hu_mem : u ∈ wordSet (tailFinset n : Set (Fin n)))
    (hv_mem : v ∈ wordSet (tailFinset n : Set (Fin n)))
    (hw_mem : w ∈ wordSet (tailFinset n : Set (Fin n)))
    (hu : IsCanonicalWord u) (hv : IsCanonicalWord v) (hw : IsCanonicalWord w)
    (hwu : IsCanonicalWord (w * FreeMonoid.of 0 * u))
    (hwv : IsCanonicalWord (w * FreeMonoid.of 0 * v))
    (heq : mk (w * u) = mk (w * v)) : u = v := by
  by_contra hne
  exact mk_mul_ne_of_isCanonicalWord_zero hu_mem hv_mem hw_mem hu hv hw hwu hwv hne heq

end CanonicalWordsAndStepPow

/-! ### Subsection 3.2: Subset Idempotents, Zero Element, Content, and Antiautomorphism $\tau$ -/

section IdempotentsAndSymmetry

/-- For every word `w : FreeMonoid (Fin n)`, `zeroWord (Fin n) * w` reduces via `StepsTo` to
`zeroWord (Fin n)`. -/
theorem stepsTo_zeroWord_mul_fin {n : ℕ} (w : FreeMonoid (Fin n)) :
    StepsTo (Fin n) (zeroWord (Fin n) * w) (zeroWord (Fin n)) :=
  stepsTo_zeroWord_mul w

/-- The product `zeroWord (Fin n) * w` in `FreeMonoid (Fin n)` is canonical iff `w = 1`. -/
theorem isCanonicalWord_zeroWord_mul_iff_fin {n : ℕ} (w : FreeMonoid (Fin n)) :
    IsCanonicalWord (zeroWord (Fin n) * w) ↔ w = 1 :=
  isCanonicalWord_zeroWord_mul_iff w

/-- Word-level factorization `e_{2..n} * a_1 = f` in `FreeMonoid (Fin n)` for `n ≥ 1`. -/
@[simp, grind =]
theorem idemWord_tailFinset_mul_of_zero {n : ℕ} [NeZero n] :
    idemWord (tailFinset n) * FreeMonoid.of 0 = zeroWord (Fin n) := by
  rw [tailFinset_eq_univ_erase_zero, idemWord_univ_erase_zero_mul_of]

/-- Monoid-level factorization `e_{2..n} * a_1 = f` in `KiselmanMonoid (Fin n)` for `n ≥ 1`. -/
@[simp, grind =]
theorem idem_tailFinset_mul_of_zero {n : ℕ} [NeZero n] :
    idem (tailFinset n) * of 0 = zeroElem (Fin n) := by
  rw [tailFinset_eq_univ_erase_zero, idem_univ_erase_zero_mul_of]

/-- `KiselmanMonoid (Fin n)` contains exactly `2 ^ n` idempotent elements. -/
theorem card_idempotents_fin (n : ℕ) :
    Fintype.card {x : KiselmanMonoid (Fin n) // IsIdempotentElem x} = 2 ^ n := by
  rw [← Nat.card_eq_fintype_card, natCard_idempotents, Fintype.card_fin]

/-- The content map `content : KiselmanMonoid (Fin n) → Finset (Fin n)` is a surjective semigroup
homomorphism onto `(Finset (Fin n), ∪)`. -/
theorem content_mul_and_surjective (n : ℕ) :
    (∀ x y : KiselmanMonoid (Fin n), (x * y).content = x.content ∪ y.content) ∧
      Function.Surjective (content (α := Fin n)) :=
  ⟨content_mul, content_surjective⟩

/-- The reversal antiautomorphism `finAntiEquiv n` maps `x.content` via `Fin.rev`. -/
@[simp, grind =]
theorem content_unop_finAntiEquiv (n : ℕ) (x : KiselmanMonoid (Fin n)) :
    ((finAntiEquiv n x).unop).content = x.content.map ⟨Fin.rev, Fin.rev_injective⟩ := by
  induction x with | _ w =>
  induction w with
  | one =>
    rw [map_one, unop_finAntiEquiv_one, content_one, Finset.map_empty]
  | of i =>
    rw [mk_of, unop_finAntiEquiv_of, content_of, content_of, Finset.map_singleton]
    rfl
  | mul u v hu hv =>
    rw [map_mul, unop_finAntiEquiv_mul, content_mul, content_mul, hv, hu,
      Finset.map_union, Finset.union_comm]

/-- Classification of automorphisms and antiautomorphisms of `KiselmanMonoid (Fin n)`:
the identity is the unique automorphism, `finAntiEquiv n` maps each generator `of i` to `of i.rev`,
and `finAntiEquiv n` is the unique antiautomorphism. -/
theorem automorphism_and_antiautomorphism_classification (n : ℕ) :
    (∀ σ : KiselmanMonoid (Fin n) ≃* KiselmanMonoid (Fin n), σ = MulEquiv.refl _) ∧
    (∀ i : Fin n, (finAntiEquiv n (of i)).unop = of i.rev) ∧
    (∀ ρ : KiselmanMonoid (Fin n) ≃* (KiselmanMonoid (Fin n))ᵐᵒᵖ, ρ = finAntiEquiv n) :=
  ⟨eq_refl_of_mulEquiv, unop_finAntiEquiv_of n, eq_finAntiEquiv⟩

/-- The unique antiautomorphism `finAntiEquiv n` fixes the zero element `zeroElem (Fin n)`. -/
theorem finAntiEquiv_fixes_zeroElem (n : ℕ) :
    (finAntiEquiv n (zeroElem (Fin n))).unop = zeroElem (Fin n) :=
  unop_finAntiEquiv_zeroElem n

end IdempotentsAndSymmetry

end Papers.arxiv_2604_22007
