module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyunho Cha, Jungwoo Lee, "Counting
   anticommuting Pauli pairs in linear time", arXiv:2605.11016,
   https://arxiv.org/abs/2605.11016. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_11016.Pauli
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Multiset.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Multiset.Filter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Locality-Zeta Data Structure and Correctness

This module formalizes Sections 4 and 5 of Hyunho Cha and Jungwoo Lee,
*Counting anticommuting Pauli pairs in linear time* (`arXiv:2605.11016`).

## Main definitions

* `PauliPattern`, `PauliPattern.empty`, `PauliPattern.equivSigma`, `PauliString.restrict`,
  `Contains`: labeled Pauli patterns `(A, a)` with `A ⊆ Fin n` and `a : A → {X, Y, Z}`, pattern
  restriction `Q|_A`, and containment `Q ⪰ (A, a)` (Section 4.1).
* `patternCount`, `PatternDict`, `PatternDict.empty`, `PatternDict.lookup`,
  `PatternDict.increment`: multiset pattern counts `D_G(A, a)` and an executable pattern-count
  dictionary tracking exact stored keys.
* `conflictingAssignments`, `conflictPatternSum`, `zetaSum`, `antiCountQuery`:
  conflicting assignments `ℒ_P(A)`, sums `F_G(P, A)` and `Z_G(P)`, and query value
  `anti_G(P) = (|G| - Z_G(P)) / 2` (Section 4.3).
* `insertString`, `antiCountAgainstPrevious`, `countAllAnticommutingPairs`,
  `certifyWithWitness`, `certifyAllCommute`: executable implementations of the procedures in
  Section 4.4 (`Insert`, `AntiCountAgainstPrevious`, `CountAllAnticommutingPairs`, and the
  certification/witness variant).

## Main results

* `conflictPatternSumG_eq_card_conflict_supset` (**Lemma 2**, `lem:FG-meaning`):
  `F_G(P, A) = |{Q ∈ G : A ⊆ conf(P, Q)}|`.
* `sum_powerset_neg_two_pow` (**Lemma 3**, `lem:zeta-identity`):
  `∑_{A ⊆ C} (-2)^{|A|} = (-1)^{|C|}`.
* `antiCountQueryG_eq_card_anticommute`, `antiCountAgainstPrevious_eq_card_anticommute`
  (**Theorem 4**, `thm:query-value`): `anti_G(P)` equals the number of strings `Q ∈ G` that
  anticommute with `P`.
* `countAllAnticommutingPairs_eq_anticommCount` (**Theorem 5**, `thm:count-return`):
  `CountAllAnticommutingPairs` returns `A(P⁽¹⁾, ..., P⁽ᵐ⁾)`.
* `certifyWithWitness_eq_none_iff`, `certifyWithWitness_eq_some_spec`,
  `certifyAllCommute_eq_true_iff` (**Corollary 6**): soundness and completeness of the
  certification and witness-finding variant.
-/

public section

namespace Papers.arxiv_2605_11016

open Finset

/-! ### 1. Labeled Pauli patterns (Section 4.1) -/

/-- A labeled Pauli pattern `(A, a)` on `n` qubits: a subset `dom ⊆ Fin n` together with a
non-identity Pauli letter on every qubit in `dom` (and `.I` outside `dom`). -/
@[ext]
structure PauliPattern (n : ℕ) where
  /-- The finite set of qubit positions `A ⊆ Fin n`. -/
  dom : Finset (Fin n)
  /-- The assigned Pauli letter at each qubit (`≠ .I` on `dom`, `.I` outside `dom`). -/
  letter : Fin n → PauliLetter
  /-- Exact support consistency: `j ∈ dom ↔ letter j ≠ .I`. -/
  mem_dom_iff : ∀ j : Fin n, j ∈ dom ↔ letter j ≠ .I

namespace PauliPattern

/-- Two patterns with the same underlying letter function are equal. -/
theorem ext_letter {n : ℕ} {p q : PauliPattern n} (h : p.letter = q.letter) : p = q := by
  ext j
  · rw [p.mem_dom_iff, q.mem_dom_iff, h]
  · exact congrFun h j

instance instDecidableEq {n : ℕ} : DecidableEq (PauliPattern n) :=
  fun p q ↦ decidable_of_iff (p.letter = q.letter)
    ⟨ext_letter, fun h ↦ congrArg letter h⟩

/-- The empty labeled Pauli pattern `(∅, ∅)`. -/
def empty (n : ℕ) : PauliPattern n where
  dom := ∅
  letter := fun _ ↦ .I
  mem_dom_iff j := by simp

@[simp] theorem dom_empty (n : ℕ) : (empty n).dom = ∅ := by rfl
@[simp] theorem letter_empty (n : ℕ) (j : Fin n) : (empty n).letter j = .I := by rfl

/-- Canonical equivalence between `PauliPattern n` and dependent pairs
`Σ A : Finset (Fin n), A → NonIdPauli` matching Section 4.1. -/
def equivSigma (n : ℕ) : PauliPattern n ≃ Σ A : Finset (Fin n), A → NonIdPauli where
  toFun p := ⟨p.dom, fun j ↦ NonIdPauli.ofNeI (p.letter j.1) ((p.mem_dom_iff j.1).mp j.2)⟩
  invFun s :=
    { dom := s.1
      letter := fun j ↦ if h : j ∈ s.1 then (s.2 ⟨j, h⟩).toPauliLetter else .I
      mem_dom_iff := fun j ↦ by
        by_cases hj : j ∈ s.1
        · simp [hj]
        · simp [hj] }
  left_inv p := by
    apply ext_letter
    funext j
    by_cases hj : j ∈ p.dom
    · simp [hj]
    · have hI : p.letter j = .I := by
        by_contra hne
        exact hj ((p.mem_dom_iff j).mpr hne)
      simp [hj, hI]
  right_inv s := by
    rcases s with ⟨A, a⟩
    refine Sigma.ext rfl (heq_of_eq ?_)
    funext ⟨j, hj⟩
    simp [hj]

/-- Insert a non-identity Pauli letter `a` at qubit `j` into a pattern `p`. -/
def insertLetter {n : ℕ} (j : Fin n) (a : NonIdPauli) (p : PauliPattern n) : PauliPattern n where
  dom := insert j p.dom
  letter := Function.update p.letter j a.toPauliLetter
  mem_dom_iff k := by
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk, p.mem_dom_iff]

@[simp]
theorem dom_insertLetter {n : ℕ} (j : Fin n) (a : NonIdPauli) (p : PauliPattern n) :
    (p.insertLetter j a).dom = insert j p.dom := by
  rfl

@[simp]
theorem letter_insertLetter_self {n : ℕ} (j : Fin n) (a : NonIdPauli) (p : PauliPattern n) :
    (p.insertLetter j a).letter j = a.toPauliLetter := by
  simp [insertLetter]

@[simp]
theorem letter_insertLetter_of_ne {n : ℕ} {j k : Fin n} (h : k ≠ j) (a : NonIdPauli)
    (p : PauliPattern n) :
    (p.insertLetter j a).letter k = p.letter k := by
  simp [insertLetter, h]

theorem insertLetter_injective_of_notMem {n : ℕ} {j : Fin n} {a b : NonIdPauli}
    {p q : PauliPattern n} (hp : j ∉ p.dom) (hq : j ∉ q.dom)
    (heq : p.insertLetter j a = q.insertLetter j b) :
    a = b ∧ p = q := by
  have ha : a.toPauliLetter = b.toPauliLetter := by
    have h := congrArg (fun r : PauliPattern n ↦ r.letter j) heq
    simpa using h
  refine ⟨NonIdPauli.toPauliLetter_injective ha, ext_letter ?_⟩
  funext k
  by_cases hkj : k = j
  · subst hkj
    have hpI : p.letter k = .I := not_not.mp fun hne ↦ hp ((p.mem_dom_iff k).mpr hne)
    have hqI : q.letter k = .I := not_not.mp fun hne ↦ hq ((q.mem_dom_iff k).mpr hne)
    rw [hpI, hqI]
  · have h := congrArg (fun r : PauliPattern n ↦ r.letter k) heq
    simpa [hkj] using h

end PauliPattern

/-- Restrict a Pauli string `Q` to a subset `A ⊆ Fin n`, yielding the pattern `(A ∩ supp(Q), Q|_A)`
(when `A ⊆ supp(Q)`, this is literally `(A, Q|_A)`). -/
def PauliString.restrict {n : ℕ} (Q : PauliString n) (A : Finset (Fin n)) : PauliPattern n where
  dom := A ∩ Q.support
  letter := fun j ↦ if j ∈ A then Q j else .I
  mem_dom_iff j := by
    by_cases hj : j ∈ A
    · simp [hj]
    · simp [hj]

@[simp]
theorem PauliString.dom_restrict_of_subset {n : ℕ} {Q : PauliString n} {A : Finset (Fin n)}
    (hA : A ⊆ Q.support) :
    (Q.restrict A).dom = A := by
  exact Finset.inter_eq_left.mpr hA

@[simp]
theorem PauliString.letter_restrict {n : ℕ} (Q : PauliString n) (A : Finset (Fin n)) (j : Fin n) :
    (Q.restrict A).letter j = if j ∈ A then Q j else .I := by
  rfl

/-- A Pauli string `Q` contains a labeled pattern `p = (A, a)` (`Q ⪰ (A, a)`) iff
`A ⊆ supp(Q)` and `Q_j = a(j)` for all `j ∈ A` (Section 4.1). -/
def Contains {n : ℕ} (Q : PauliString n) (p : PauliPattern n) : Prop :=
  p.dom ⊆ Q.support ∧ ∀ j ∈ p.dom, Q j = p.letter j

/-- Characterization of pattern containment `Q ⪰ (A, a)`. -/
theorem contains_iff {n : ℕ} (Q : PauliString n) (p : PauliPattern n) :
    Contains Q p ↔ p.dom ⊆ Q.support ∧ ∀ j ∈ p.dom, Q j = p.letter j :=
  Iff.rfl

instance instDecidableContains {n : ℕ} (Q : PauliString n) (p : PauliPattern n) :
    Decidable (Contains Q p) :=
  decidable_of_iff (p.dom ⊆ Q.support ∧ ∀ j ∈ p.dom, Q j = p.letter j) (contains_iff Q p).symm

theorem contains_empty {n : ℕ} (Q : PauliString n) : Contains Q (PauliPattern.empty n) := by
  exact ⟨Finset.empty_subset _, fun j hj ↦ (Finset.notMem_empty j hj).elim⟩

theorem contains_restrict {n : ℕ} {Q : PauliString n} {A : Finset (Fin n)}
    (hA : A ⊆ Q.support) :
    Contains Q (Q.restrict A) := by
  refine ⟨?_, ?_⟩
  · rw [PauliString.dom_restrict_of_subset hA]; exact hA
  · intro j hj
    rw [PauliString.dom_restrict_of_subset hA] at hj
    simp [hj]

theorem contains_iff_restrict_eq {n : ℕ} {Q : PauliString n} {p : PauliPattern n} :
    Contains Q p ↔ p.dom ⊆ Q.support ∧ Q.restrict p.dom = p := by
  constructor
  · rintro ⟨hsub, hagree⟩
    refine ⟨hsub, PauliPattern.ext_letter ?_⟩
    funext j
    by_cases hj : j ∈ p.dom
    · simp [hj, hagree j hj]
    · have hpI : p.letter j = .I := not_not.mp fun hne ↦ hj ((p.mem_dom_iff j).mpr hne)
      simp [hj, hpI]
  · rintro ⟨hsub, hreq⟩
    rw [← hreq]
    exact contains_restrict hsub

/-! ### 2. Pattern count table `D_G` and executable `PatternDict` (Sections 4.1–4.2) -/

/-- Mathematical pattern count `D_G(A, a) = |{Q ∈ G : Q ⪰ (A, a)}|` for a multiset `G` of
inserted Pauli strings (Section 4.1). -/
def patternCount {n : ℕ} (G : Multiset (PauliString n)) (p : PauliPattern n) : ℕ :=
  (G.filter fun Q ↦ Contains Q p).card

@[simp]
theorem patternCount_zero {n : ℕ} (p : PauliPattern n) :
    patternCount (0 : Multiset (PauliString n)) p = 0 := by
  simp [patternCount]

theorem patternCount_cons {n : ℕ} (Q : PauliString n) (G : Multiset (PauliString n))
    (p : PauliPattern n) :
    patternCount (Q ::ₘ G) p = patternCount G p + if Contains Q p then 1 else 0 := by
  simp only [patternCount, Multiset.filter_cons]
  split_ifs <;> simp

/-- In particular, `D_G(∅, ∅) = |G|` (Section 4.1). -/
theorem patternCount_empty_pattern {n : ℕ} (G : Multiset (PauliString n)) :
    patternCount G (PauliPattern.empty n) = G.card := by
  simp [patternCount, contains_empty]

/-- Executable pattern-count dictionary mapping labeled patterns to multiplicities, with absent
keys defaulting to `0` and `keys` recording the exact finite set of stored keys. -/
@[ext]
structure PatternDict (n : ℕ) where
  /-- Stored multiplicity of each labeled pattern (`0` when absent). -/
  count : PauliPattern n → ℕ
  /-- Finite set of stored keys with nonzero multiplicity. -/
  keys : Finset (PauliPattern n)
  /-- Exact correspondence between stored keys and nonzero counts. -/
  mem_keys_iff : ∀ p : PauliPattern n, p ∈ keys ↔ count p ≠ 0

namespace PatternDict

/-- The empty pattern dictionary. -/
def empty (n : ℕ) : PatternDict n where
  count := fun _ ↦ 0
  keys := ∅
  mem_keys_iff p := by simp

/-- Look up the count of a labeled pattern `p` (`0` if never inserted). -/
def lookup {n : ℕ} (D : PatternDict n) (p : PauliPattern n) : ℕ :=
  D.count p

@[simp]
theorem lookup_empty {n : ℕ} (p : PauliPattern n) : (empty n).lookup p = 0 := by
  rfl

@[simp]
theorem keys_empty (n : ℕ) : (empty n).keys = ∅ := by
  rfl

/-- Increment the dictionary entry `D[p] ← D[p] + 1`. -/
def increment {n : ℕ} (D : PatternDict n) (p : PauliPattern n) : PatternDict n where
  count := fun q ↦ if q = p then D.count q + 1 else D.count q
  keys := insert p D.keys
  mem_keys_iff q := by
    by_cases hqp : q = p
    · subst hqp; simp
    · simp [hqp, D.mem_keys_iff]

@[simp]
theorem lookup_increment {n : ℕ} (D : PatternDict n) (p q : PauliPattern n) :
    (D.increment p).lookup q = D.lookup q + if q = p then 1 else 0 := by
  unfold lookup increment
  dsimp only
  by_cases h : q = p <;> simp [h]

@[simp]
theorem keys_increment {n : ℕ} (D : PatternDict n) (p : PauliPattern n) :
    (D.increment p).keys = insert p D.keys := by
  rfl

/-- Folding `increment` over a list `l` adds `l.count p` to `D.lookup p`. -/
theorem lookup_foldl_increment {n : ℕ} (l : List (PauliPattern n)) (D : PatternDict n)
    (p : PauliPattern n) :
    (l.foldl PatternDict.increment D).lookup p = D.lookup p + l.count p := by
  induction l generalizing D with
  | nil => simp
  | cons q rest ih =>
    rw [List.foldl_cons, ih, lookup_increment, List.count_cons]
    by_cases h : p = q
    · subst h
      simp only [↓reduceIte, beq_self_eq_true]
      omega
    · simp [h, beq_false_of_ne (Ne.symm h)]

/-- Folding `increment` over a list `l` unions `l.toFinset` into `D.keys`. -/
theorem keys_foldl_increment {n : ℕ} (l : List (PauliPattern n)) (D : PatternDict n) :
    (l.foldl PatternDict.increment D).keys = D.keys ∪ l.toFinset := by
  induction l generalizing D with
  | nil => simp
  | cons q rest ih =>
    rw [List.foldl_cons, ih, keys_increment, List.toFinset_cons]
    ext r
    simp only [Finset.mem_union, Finset.mem_insert]
    tauto

end PatternDict

/-- Enumerate all `2^|entries|` labeled subpatterns of a sparse entry list. -/
def subpatternsList {n : ℕ} : List (Fin n × NonIdPauli) → List (PauliPattern n)
  | [] => [PauliPattern.empty n]
  | (j, a) :: rest =>
    let sub := subpatternsList rest
    sub ++ sub.map (PauliPattern.insertLetter j a)

/-- Length of `subpatternsList`: exactly `2 ^ l.length`. -/
theorem length_subpatternsList {n : ℕ} (l : List (Fin n × NonIdPauli)) :
    (subpatternsList l).length = 2 ^ l.length := by
  induction l with
  | nil => simp [subpatternsList]
  | cons hd tl ih =>
    rcases hd with ⟨j, a⟩
    simp only [subpatternsList, List.length_append, List.length_map, List.length_cons, ih,
      pow_succ]
    omega

private theorem dom_subset_of_mem_subpatternsList {n : ℕ} {l : List (Fin n × NonIdPauli)}
    {p : PauliPattern n} (hp : p ∈ subpatternsList l) :
    p.dom ⊆ (l.map Prod.fst).toFinset := by
  induction l generalizing p with
  | nil =>
    simp only [subpatternsList, List.mem_singleton] at hp
    subst hp; simp
  | cons hd tl ih =>
    rcases hd with ⟨j, a⟩
    simp only [subpatternsList, List.mem_append, List.mem_map] at hp
    rcases hp with htl | ⟨q, hq, rfl⟩
    · intro k hk
      have := ih htl hk
      simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert]
      exact .inr this
    · intro k hk
      simp only [PauliPattern.dom_insertLetter, Finset.mem_insert] at hk
      simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert]
      rcases hk with rfl | hqmem
      · exact .inl rfl
      · exact .inr (ih hq hqmem)

/-- `subpatternsList l` has no duplicate patterns when `l` has strictly ascending indices. -/
theorem nodup_subpatternsList {n : ℕ} {l : List (Fin n × NonIdPauli)}
    (hl : l.Pairwise fun a b ↦ a.1 < b.1) :
    (subpatternsList l).Nodup := by
  induction l with
  | nil => simp [subpatternsList]
  | cons hd tl ih =>
    rcases hd with ⟨j, a⟩
    rw [List.pairwise_cons] at hl
    have hnot : ∀ q ∈ subpatternsList tl, j ∉ q.dom := fun q hq hj ↦ by
      have hmem := dom_subset_of_mem_subpatternsList hq hj
      rw [List.mem_toFinset, List.mem_map] at hmem
      rcases hmem with ⟨x, hx, hxj⟩
      exact absurd (hxj ▸ hl.1 x hx) (lt_irrefl j)
    have htl_nodup := ih hl.2
    simp only [subpatternsList]
    rw [List.nodup_append]
    refine ⟨htl_nodup, ?_, ?_⟩
    · rw [List.nodup_map_iff_inj_on htl_nodup]
      intro p hp q hq heq
      exact (PauliPattern.insertLetter_injective_of_notMem (hnot p hp) (hnot q hq) heq).2
    · intro p hp r hr heq
      rw [List.mem_map] at hr
      rcases hr with ⟨q, _, rfl⟩
      have hj : j ∈ (q.insertLetter j a).dom := Finset.mem_insert_self j q.dom
      rw [← heq] at hj
      exact hnot p hp hj

private theorem mem_subpatternsList_aux {n : ℕ} {l : List (Fin n × NonIdPauli)}
    (hl : l.Pairwise fun a b ↦ a.1 < b.1) (p : PauliPattern n) :
    p ∈ subpatternsList l ↔
      p.dom ⊆ (l.map Prod.fst).toFinset ∧
        ∀ j ∈ p.dom, p.letter j = SparsePauliString.lookupEntries l j := by
  induction l generalizing p with
  | nil =>
    simp only [subpatternsList, List.mem_singleton, List.map_nil, List.toFinset_nil,
      Finset.subset_empty]
    constructor
    · rintro rfl; simp
    · rintro ⟨hdom, _⟩
      apply PauliPattern.ext_letter
      funext j
      have hj : j ∉ p.dom := by rw [hdom]; exact Finset.notMem_empty j
      have hpI : p.letter j = .I := not_not.mp fun hne ↦ hj ((p.mem_dom_iff j).mpr hne)
      simp [hpI]
  | cons hd tl ih =>
    rcases hd with ⟨i, a⟩
    rw [List.pairwise_cons] at hl
    have hi_not_tl : i ∉ (tl.map Prod.fst).toFinset := by
      rw [List.mem_toFinset, List.mem_map]
      rintro ⟨x, hx, rfl⟩
      exact lt_irrefl _ (hl.1 x hx)
    simp only [subpatternsList, List.mem_append, List.mem_map]
    constructor
    · rintro (htl | ⟨q, hq, rfl⟩)
      · obtain ⟨hsub, hagree⟩ := (ih hl.2 p).mp htl
        refine ⟨?_, ?_⟩
        · intro k hk
          simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert]
          exact .inr (hsub hk)
        · intro k hk
          have hki : k ≠ i := fun h ↦ hi_not_tl (h ▸ hsub hk)
          simp only [SparsePauliString.lookupEntries_cons, ite_eq_right (Ne.symm hki)]
          exact hagree k hk
      · obtain ⟨hsub, hagree⟩ := (ih hl.2 q).mp hq
        refine ⟨?_, ?_⟩
        · intro k hk
          simp only [PauliPattern.dom_insertLetter, Finset.mem_insert] at hk
          simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert]
          rcases hk with rfl | hqmem
          · exact .inl rfl
          · exact .inr (hsub hqmem)
        · intro k hk
          simp only [PauliPattern.dom_insertLetter, Finset.mem_insert] at hk
          by_cases hki : k = i
          · subst hki; simp
          · have hqmem : k ∈ q.dom := hk.resolve_left hki
            simp only [PauliPattern.letter_insertLetter_of_ne hki,
              SparsePauliString.lookupEntries_cons, ite_eq_right (Ne.symm hki)]
            exact hagree k hqmem
    · rintro ⟨hsub, hagree⟩
      by_cases hi : i ∈ p.dom
      · right
        let q : PauliPattern n :=
          { dom := p.dom.erase i
            letter := Function.update p.letter i .I
            mem_dom_iff := fun k ↦ by
              by_cases hki : k = i
              · subst hki; simp
              · simp [hki, p.mem_dom_iff] }
        have hq_mem : q ∈ subpatternsList tl := by
          rw [ih hl.2]
          refine ⟨?_, ?_⟩
          · intro k hk
            have hk_ne : k ≠ i := Finset.ne_of_mem_erase hk
            have hk_in := hsub (Finset.mem_of_mem_erase hk)
            simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert] at hk_in
            exact hk_in.resolve_left hk_ne
          · intro k hk
            have hk_ne : k ≠ i := Finset.ne_of_mem_erase hk
            have hkp : k ∈ p.dom := Finset.mem_of_mem_erase hk
            have ha := hagree k hkp
            simp only [SparsePauliString.lookupEntries_cons, ite_eq_right (Ne.symm hk_ne)] at ha
            simpa [q, hk_ne] using ha
        refine ⟨q, hq_mem, ?_⟩
        apply PauliPattern.ext_letter
        funext k
        by_cases hki : k = i
        · subst hki
          have hai := hagree k hi
          simp only [SparsePauliString.lookupEntries_cons, ↓reduceIte] at hai
          simp [hai]
        · simp [q, hki]
      · left
        rw [ih hl.2]
        refine ⟨?_, ?_⟩
        · intro k hk
          have hki : k ≠ i := fun h ↦ hi (h ▸ hk)
          have hkin := hsub hk
          simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert] at hkin
          exact hkin.resolve_left hki
        · intro k hk
          have hki : k ≠ i := fun h ↦ hi (h ▸ hk)
          have ha := hagree k hk
          simpa [SparsePauliString.lookupEntries_cons, ite_eq_right (Ne.symm hki)] using ha

/-- Membership characterization: `subpatternsList s.entries` contains precisely the labeled
patterns contained in `s.toPauliString`. -/
theorem mem_subpatternsList_iff_contains {n : ℕ} (s : SparsePauliString n) (p : PauliPattern n) :
    p ∈ subpatternsList s.entries ↔ Contains s.toPauliString p := by
  rw [mem_subpatternsList_aux s.sorted]
  have hsupp : s.toPauliString.support = (s.entries.map Prod.fst).toFinset := by
    ext j
    rw [SparsePauliString.mem_support_toPauliString_iff, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨a, ha⟩; exact ⟨(j, a), ha, rfl⟩
    · rintro ⟨⟨i, a⟩, ha, rfl⟩; exact ⟨a, ha⟩
  rw [contains_iff, hsupp]
  constructor
  · rintro ⟨hsub, hagree⟩
    refine ⟨hsub, fun j hj ↦ ?_⟩
    rw [SparsePauliString.toPauliString_apply]
    exact (hagree j hj).symm
  · rintro ⟨hsub, hagree⟩
    refine ⟨hsub, fun j hj ↦ ?_⟩
    rw [← SparsePauliString.toPauliString_apply]
    exact (hagree j hj).symm

/-- Procedure `Insert(Q, D)` (Section 4.4) acting on a sparse Pauli string `s`. -/
def insertSparse {n : ℕ} (s : SparsePauliString n) (D : PatternDict n) : PatternDict n :=
  (subpatternsList s.entries).foldl PatternDict.increment D

/-- Procedure `Insert(Q, D)` (Section 4.4) for a Pauli string `Q`. -/
def insertString {n : ℕ} (Q : PauliString n) (D : PatternDict n) : PatternDict n :=
  insertSparse (SparsePauliString.ofPauliString Q) D

/-- `insertSparse` increments `D[p]` by `1` iff `s.toPauliString ⪰ p`. -/
theorem lookup_insertSparse {n : ℕ} (s : SparsePauliString n) (D : PatternDict n)
    (p : PauliPattern n) :
    (insertSparse s D).lookup p = D.lookup p + if Contains s.toPauliString p then 1 else 0 := by
  rw [insertSparse, PatternDict.lookup_foldl_increment]
  congr 1
  by_cases hc : Contains s.toPauliString p
  · rw [ite_eq_left hc]
    exact List.count_eq_one_of_mem (nodup_subpatternsList s.sorted)
      ((mem_subpatternsList_iff_contains s p).mpr hc)
  · rw [ite_eq_right hc]
    exact List.count_eq_zero.mpr (mt (mem_subpatternsList_iff_contains s p).mp hc)

/-- `insertString Q D` increments `D[p]` by `1` iff `Q ⪰ p`. -/
theorem lookup_insertString {n : ℕ} (Q : PauliString n) (D : PatternDict n)
    (p : PauliPattern n) :
    (insertString Q D).lookup p = D.lookup p + if Contains Q p then 1 else 0 := by
  rw [insertString, lookup_insertSparse, SparsePauliString.toPauliString_ofPauliString]

/-- Dictionary invariant: inserting a list `Gs` of strings into the empty dictionary yields
exact counts `D_G(A, a) = patternCount (Multiset.ofList Gs) p`. -/
theorem lookup_foldl_insertString {n : ℕ} (Gs : List (PauliString n)) (p : PauliPattern n) :
    (Gs.foldl (fun D Q ↦ insertString Q D) (PatternDict.empty n)).lookup p =
      patternCount (Multiset.ofList Gs) p := by
  induction Gs using List.reverseRecOn with
  | nil => simp
  | append_singleton Gs Q ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, lookup_insertString, ih]
    have hms : Multiset.ofList (Gs ++ [Q]) = Q ::ₘ Multiset.ofList Gs := by
      simp [Multiset.cons_coe]
    rw [hms, patternCount_cons]

/-! ### 3. Conflicting assignments `ℒ_P(A)`, `F_G(P, A)`, `Z_G(P)`, and `anti_G(P)` -/

/-- Executable enumeration of non-identity Pauli letters different from `l`. -/
def conflictingLettersList : PauliLetter → List NonIdPauli
  | .I => [.X, .Y, .Z]
  | .X => [.Y, .Z]
  | .Y => [.X, .Z]
  | .Z => [.X, .Y]

theorem nodup_conflictingLettersList (l : PauliLetter) : (conflictingLettersList l).Nodup := by
  cases l <;> decide

theorem mem_conflictingLettersList {l : PauliLetter} {a : NonIdPauli} :
    a ∈ conflictingLettersList l ↔ a.toPauliLetter ≠ l := by
  cases l <;> cases a <;> decide

theorem length_conflictingLettersList {l : PauliLetter} (hl : l ≠ .I) :
    (conflictingLettersList l).length = 2 := by
  cases l with
  | I => exact absurd rfl hl
  | X => rfl
  | Y => rfl
  | Z => rfl

/-- Executable enumeration `ConflictingAssignments(P, A)` over a list of qubit positions. -/
def conflictingList {n : ℕ} (P : PauliString n) : List (Fin n) → List (PauliPattern n)
  | [] => [PauliPattern.empty n]
  | j :: rest =>
    (conflictingLettersList (P j)).flatMap fun a ↦
      (conflictingList P rest).map (PauliPattern.insertLetter j a)

theorem length_conflictingList {n : ℕ} (P : PauliString n) {l : List (Fin n)}
    (hl : ∀ j ∈ l, P j ≠ .I) :
    (conflictingList P l).length = 2 ^ l.length := by
  induction l with
  | nil => simp [conflictingList]
  | cons j rest ih =>
    have hj : P j ≠ .I := hl j List.mem_cons_self
    have hrest : ∀ k ∈ rest, P k ≠ .I := fun k hk ↦ hl k (List.mem_cons_of_mem j hk)
    simp only [conflictingList, List.length_flatMap, List.map_const', List.sum_replicate,
      smul_eq_mul, List.length_map, ih hrest, length_conflictingLettersList hj, List.length_cons,
      pow_succ, mul_comm]

private theorem dom_eq_of_mem_conflictingList {n : ℕ} {P : PauliString n} {l : List (Fin n)}
    {p : PauliPattern n} (hp : p ∈ conflictingList P l) :
    p.dom = l.toFinset := by
  induction l generalizing p with
  | nil =>
    simp only [conflictingList, List.mem_singleton] at hp
    subst hp; simp
  | cons j rest ih =>
    simp only [conflictingList, List.mem_flatMap, List.mem_map] at hp
    rcases hp with ⟨a, _, q, hq, rfl⟩
    simp [ih hq]

theorem nodup_conflictingList {n : ℕ} (P : PauliString n) {l : List (Fin n)} (hl : l.Nodup) :
    (conflictingList P l).Nodup := by
  induction l with
  | nil => simp [conflictingList]
  | cons j rest ih =>
    rw [List.nodup_cons] at hl
    have hrest := ih hl.2
    have hnot : ∀ q ∈ conflictingList P rest, j ∉ q.dom := fun q hq hj ↦ by
      rw [dom_eq_of_mem_conflictingList hq, List.mem_toFinset] at hj
      exact hl.1 hj
    simp only [conflictingList]
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro a _
      rw [List.nodup_map_iff_inj_on hrest]
      intro p hp q hq heq
      exact (PauliPattern.insertLetter_injective_of_notMem (hnot p hp) (hnot q hq) heq).2
    · refine (nodup_conflictingLettersList (P j)).imp_of_mem ?_
      intro a b _ _ hab
      refine List.disjoint_left.mpr fun r hr₁ hr₂ ↦ ?_
      rw [List.mem_map] at hr₁ hr₂
      rcases hr₁ with ⟨p, hp, rfl⟩
      rcases hr₂ with ⟨q, hq, heq⟩
      exact hab (PauliPattern.insertLetter_injective_of_notMem
        (hnot q hq) (hnot p hp) heq).1.symm

theorem mem_conflictingList_iff {n : ℕ} (P : PauliString n) {l : List (Fin n)} (hl : l.Nodup)
    (p : PauliPattern n) :
    p ∈ conflictingList P l ↔ p.dom = l.toFinset ∧ ∀ j ∈ l, p.letter j ≠ P j := by
  induction l generalizing p with
  | nil =>
    simp only [conflictingList, List.mem_singleton, List.toFinset_nil, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true]
    constructor
    · rintro rfl; rfl
    · intro hdom
      apply PauliPattern.ext_letter
      funext j
      have hj : j ∉ p.dom := by rw [hdom]; exact Finset.notMem_empty j
      exact not_not.mp fun hne ↦ hj ((p.mem_dom_iff j).mpr hne)
  | cons j rest ih =>
    rw [List.nodup_cons] at hl
    simp only [conflictingList, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨a, ha, q, hq, rfl⟩
      obtain ⟨hdom, hconf⟩ := (ih hl.2 q).mp hq
      refine ⟨by simp [hdom], ?_⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hkrest
      · simpa using mem_conflictingLettersList.mp ha
      · have hkj : k ≠ j := fun h ↦ hl.1 (h ▸ hkrest)
        simp only [PauliPattern.letter_insertLetter_of_ne hkj]
        exact hconf k hkrest
    · rintro ⟨hdom, hconf⟩
      have hj_dom : j ∈ p.dom := by rw [hdom]; simp
      have hj_neI : p.letter j ≠ .I := (p.mem_dom_iff j).mp hj_dom
      let a : NonIdPauli := NonIdPauli.ofNeI (p.letter j) hj_neI
      let q : PauliPattern n :=
        { dom := p.dom.erase j
          letter := Function.update p.letter j .I
          mem_dom_iff := fun k ↦ by
            by_cases hkj : k = j
            · subst hkj; simp
            · simp [hkj, p.mem_dom_iff] }
      refine ⟨a, ?_, q, ?_, ?_⟩
      · rw [mem_conflictingLettersList]
        simpa [a] using hconf j List.mem_cons_self
      · rw [ih hl.2]
        refine ⟨?_, ?_⟩
        · change p.dom.erase j = rest.toFinset
          rw [hdom, List.toFinset_cons, Finset.erase_insert (List.mem_toFinset.not.mpr hl.1)]
        · intro k hkrest
          have hkj : k ≠ j := fun h ↦ hl.1 (h ▸ hkrest)
          simpa [q, hkj] using hconf k (List.mem_cons_of_mem j hkrest)
      · apply PauliPattern.ext_letter
        funext k
        by_cases hkj : k = j
        · subst hkj; simp [a]
        · simp [q, hkj]

/-- The set `ℒ_P(A)` of labeled Pauli patterns on `A` that conflict with `P` at every position
in `A` (Section 4.3). -/
def conflictingAssignments {n : ℕ} (P : PauliString n) (A : Finset (Fin n)) :
    Finset (PauliPattern n) :=
  (conflictingList P (A.sort (· ≤ ·))).toFinset

/-- Membership in `ℒ_P(A)`: `p ∈ ℒ_P(A) ↔ p.dom = A ∧ ∀ j ∈ A, p.letter j ≠ P j`. -/
theorem mem_conflictingAssignments {n : ℕ} {P : PauliString n} {A : Finset (Fin n)}
    {p : PauliPattern n} :
    p ∈ conflictingAssignments P A ↔ p.dom = A ∧ ∀ j ∈ A, p.letter j ≠ P j := by
  rw [conflictingAssignments, List.mem_toFinset,
    mem_conflictingList_iff P (A.sort_nodup (· ≤ ·))]
  have htoFinset : (A.sort (· ≤ ·)).toFinset = A := by
    ext j; simp
  simp [htoFinset]

/-- For every `A ⊆ supp(P)`, `|ℒ_P(A)| = 2^{|A|}` (used in Lemma 7 / `lem:query-cost`). -/
theorem card_conflictingAssignments {n : ℕ} {P : PauliString n} {A : Finset (Fin n)}
    (hA : A ⊆ P.support) :
    (conflictingAssignments P A).card = 2 ^ A.card := by
  rw [conflictingAssignments,
    List.toFinset_card_of_nodup (nodup_conflictingList P (A.sort_nodup (· ≤ ·)))]
  rw [length_conflictingList P, Finset.length_sort]
  intro j hj
  exact PauliString.mem_support.mp (hA ((Finset.mem_sort (· ≤ ·)).mp hj))

/-- `F_G(P, A) = ∑_{a ∈ ℒ_P(A)} D_G(A, a)` evaluated against a `PatternDict`. -/
def conflictPatternSum {n : ℕ} (D : PatternDict n) (P : PauliString n)
    (A : Finset (Fin n)) : ℕ :=
  ∑ p ∈ conflictingAssignments P A, D.lookup p

/-- `F_G(P, A)` defined directly on a multiset `G` of inserted strings. -/
def conflictPatternSumG {n : ℕ} (G : Multiset (PauliString n)) (P : PauliString n)
    (A : Finset (Fin n)) : ℕ :=
  ∑ p ∈ conflictingAssignments P A, patternCount G p

@[simp]
theorem conflictPatternSumG_zero {n : ℕ} (P : PauliString n) (A : Finset (Fin n)) :
    conflictPatternSumG 0 P A = 0 := by
  simp [conflictPatternSumG]

theorem conflictPatternSumG_cons {n : ℕ} (Q : PauliString n) (G : Multiset (PauliString n))
    (P : PauliString n) (A : Finset (Fin n)) :
    conflictPatternSumG (Q ::ₘ G) P A =
      conflictPatternSumG G P A +
        ∑ p ∈ conflictingAssignments P A, if Contains Q p then 1 else 0 := by
  simp [conflictPatternSumG, patternCount_cons, Finset.sum_add_distrib]

/-- `Z_G(P) = ∑_{A ⊆ supp(P)} (-2)^{|A|} F_G(P, A)` evaluated against a `PatternDict`. -/
def zetaSum {n : ℕ} (D : PatternDict n) (P : PauliString n) : ℤ :=
  ∑ A ∈ P.support.powerset, (-2 : ℤ) ^ A.card * (conflictPatternSum D P A : ℤ)

/-- `Z_G(P)` defined directly on a multiset `G` of inserted strings. -/
def zetaSumG {n : ℕ} (G : Multiset (PauliString n)) (P : PauliString n) : ℤ :=
  ∑ A ∈ P.support.powerset, (-2 : ℤ) ^ A.card * (conflictPatternSumG G P A : ℤ)

/-- Exact integer query formula `anti_G(P) = (|G| - Z_G(P)) / 2` on a multiset `G`. -/
def antiCountQueryG {n : ℕ} (G : Multiset (PauliString n)) (P : PauliString n) : ℤ :=
  ((G.card : ℤ) - zetaSumG G P) / 2

/-- Procedure `AntiCountAgainstPrevious(P, D, N)` (Section 4.4), returning `(N - Z) / 2` in `ℕ`. -/
def antiCountAgainstPrevious {n : ℕ} (P : PauliString n) (D : PatternDict n) (N : ℕ) : ℕ :=
  (((N : ℤ) - zetaSum D P) / 2).toNat

/-! ### 4. Correctness theorems (Section 5) -/

private theorem sum_contains_conflictingAssignments {n : ℕ} (P Q : PauliString n)
    {A : Finset (Fin n)} (hA : A ⊆ P.support) :
    (∑ p ∈ conflictingAssignments P A, if Contains Q p then (1 : ℕ) else 0) =
      if A ⊆ PauliString.conflictSet P Q then 1 else 0 := by
  by_cases hsub : A ⊆ PauliString.conflictSet P Q
  · rw [ite_eq_left hsub]
    have hAQ : A ⊆ Q.support := hsub.trans (PauliString.conflictSet_subset_support_right P Q)
    have hmem : Q.restrict A ∈ conflictingAssignments P A := by
      rw [mem_conflictingAssignments]
      refine ⟨PauliString.dom_restrict_of_subset hAQ, fun j hj ↦ ?_⟩
      simp only [PauliString.letter_restrict, ite_eq_left hj]
      exact (PauliString.mem_conflictSet.mp (hsub hj)).2.2.symm
    rw [Finset.sum_eq_single (Q.restrict A)]
    · rw [ite_eq_left (contains_restrict hAQ)]
    · intro p hp hne
      rw [ite_eq_right]
      intro hc
      have hdom : p.dom = A := (mem_conflictingAssignments.mp hp).1
      have heq : Q.restrict A = p := by
        rw [← hdom]
        exact (contains_iff_restrict_eq.mp hc).2
      exact hne heq.symm
    · intro hnot; exact (hnot hmem).elim
  · rw [ite_eq_right hsub]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [ite_eq_right]
    intro hc
    apply hsub
    intro j hj
    obtain ⟨hdom, hne⟩ := mem_conflictingAssignments.mp hp
    have hjdom : j ∈ p.dom := hdom.symm ▸ hj
    have hQj : Q j = p.letter j := hc.2 j hjdom
    have hQneI : Q j ≠ .I := PauliString.mem_support.mp (hc.1 hjdom)
    have hPneI : P j ≠ .I := PauliString.mem_support.mp (hA hj)
    have hPQne : P j ≠ Q j := by
      rw [hQj]; exact (hne j hj).symm
    exact PauliString.mem_conflictSet.mpr ⟨hPneI, hQneI, hPQne⟩

/-- **Lemma 2 (`lem:FG-meaning`)**: For any multiset `G` of inserted Pauli strings, query string
`P`, and `A ⊆ supp(P)`, `F_G(P, A) = |{Q ∈ G : A ⊆ conf(P, Q)}|`. -/
theorem conflictPatternSumG_eq_card_conflict_supset {n : ℕ} (G : Multiset (PauliString n))
    (P : PauliString n) {A : Finset (Fin n)} (hA : A ⊆ P.support) :
    conflictPatternSumG G P A = (G.filter fun Q ↦ A ⊆ PauliString.conflictSet P Q).card := by
  induction G using Multiset.induction_on with
  | empty => simp [conflictPatternSumG]
  | cons Q G ih =>
    simp only [conflictPatternSumG, patternCount_cons, Finset.sum_add_distrib,
      Multiset.filter_cons]
    change conflictPatternSumG G P A + _ = _
    rw [ih, sum_contains_conflictingAssignments P Q hA]
    split_ifs <;> simp

/-- **Lemma 3 (`lem:zeta-identity`)**: For every finite set `C`,
`∑_{A ⊆ C} (-2)^{|A|} = (-1)^{|C|}`. -/
theorem sum_powerset_neg_two_pow {α R : Type*} [CommRing R] (C : Finset α) :
    ∑ A ∈ C.powerset, (-2 : R) ^ A.card = (-1 : R) ^ C.card := by
  classical
  induction C using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have hcard : ∀ t ∈ s.powerset, (insert a t).card = t.card + 1 := fun t ht ↦
          Finset.card_insert_of_notMem fun h ↦ has (Finset.mem_powerset.mp ht h)
        have hsum :
            (∑ t ∈ s.powerset, (-2 : R) ^ (insert a t).card) =
              (-2 : R) * ∑ t ∈ s.powerset, (-2 : R) ^ t.card := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          rw [hcard t ht, pow_succ']
        rw [hsum, ih, Finset.card_insert_of_notMem has, pow_succ']
        ring
      · intro t₁ ht₁ t₂ ht₂ heq
        have h1 : a ∉ t₁ := fun h ↦ has (Finset.mem_powerset.mp ht₁ h)
        have h2 : a ∉ t₂ := fun h ↦ has (Finset.mem_powerset.mp ht₂ h)
        have := congrArg (fun u ↦ u.erase a) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    · rw [Finset.disjoint_left]
      intro t ht₁ ht₂
      rw [Finset.mem_image] at ht₂
      rcases ht₂ with ⟨u, _, rfl⟩
      exact has (Finset.mem_powerset.mp ht₁ (Finset.mem_insert_self a u))

private theorem zetaSumG_cons {n : ℕ} (Q : PauliString n) (G : Multiset (PauliString n))
    (P : PauliString n) :
    zetaSumG (Q ::ₘ G) P = zetaSumG G P + (-1 : ℤ) ^ (PauliString.conflictSet P Q).card := by
  have hFG : ∀ A ∈ P.support.powerset,
      (conflictPatternSumG (Q ::ₘ G) P A : ℤ) =
        (conflictPatternSumG G P A : ℤ) +
          if A ⊆ PauliString.conflictSet P Q then 1 else 0 := by
    intro A hA
    rw [conflictPatternSumG_eq_card_conflict_supset (Q ::ₘ G) P (Finset.mem_powerset.mp hA),
      conflictPatternSumG_eq_card_conflict_supset G P (Finset.mem_powerset.mp hA),
      Multiset.filter_cons]
    split_ifs <;> simp
  unfold zetaSumG
  calc ∑ A ∈ P.support.powerset, (-2 : ℤ) ^ A.card * (conflictPatternSumG (Q ::ₘ G) P A : ℤ)
      = ∑ A ∈ P.support.powerset,
          ((-2 : ℤ) ^ A.card * (conflictPatternSumG G P A : ℤ) +
            (-2 : ℤ) ^ A.card * (if A ⊆ PauliString.conflictSet P Q then (1 : ℤ) else 0)) := by
        refine Finset.sum_congr rfl fun A hA ↦ ?_
        rw [hFG A hA, mul_add]
    _ = (∑ A ∈ P.support.powerset, (-2 : ℤ) ^ A.card * (conflictPatternSumG G P A : ℤ)) +
          ∑ A ∈ P.support.powerset,
            if A ⊆ PauliString.conflictSet P Q then (-2 : ℤ) ^ A.card else 0 := by
        rw [Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun A _ ↦ ?_
        split_ifs <;> simp
    _ = zetaSumG G P + ∑ A ∈ (PauliString.conflictSet P Q).powerset, (-2 : ℤ) ^ A.card := by
        congr 1
        rw [← Finset.sum_filter]
        congr 1
        ext A
        simp only [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨fun h ↦ h.2,
          fun h ↦ ⟨h.trans (PauliString.conflictSet_subset_support_left P Q), h⟩⟩
    _ = zetaSumG G P + (-1 : ℤ) ^ (PauliString.conflictSet P Q).card := by
        rw [sum_powerset_neg_two_pow]

/-- Exact sum representation `Z_G(P) = ∑_{Q ∈ G} (-1)^{|conf(P, Q)|}` (Theorem 4 intermediate
identity). -/
theorem zetaSumG_eq_sum_neg_one_pow {n : ℕ} (G : Multiset (PauliString n)) (P : PauliString n) :
    zetaSumG G P = (G.map fun Q ↦ (-1 : ℤ) ^ (PauliString.conflictSet P Q).card).sum := by
  induction G using Multiset.induction_on with
  | empty => simp [zetaSumG, conflictPatternSumG]
  | cons Q G ih =>
    rw [zetaSumG_cons, ih, Multiset.map_cons, Multiset.sum_cons, add_comm]

/-- `Z_G(P) = |G| - 2 * |{Q ∈ G : P and Q anticommute}|`. -/
theorem zetaSumG_eq_card_sub_two_mul {n : ℕ} (G : Multiset (PauliString n)) (P : PauliString n) :
    zetaSumG G P =
      (G.card : ℤ) - 2 * ((G.filter fun Q ↦ PauliString.Anticommutes P Q).card : ℤ) := by
  induction G using Multiset.induction_on with
  | empty => simp [zetaSumG, conflictPatternSumG]
  | cons Q G ih =>
    rw [zetaSumG_cons, ih, Multiset.card_cons, Multiset.filter_cons]
    by_cases ha : PauliString.Anticommutes P Q
    · have hodd : Odd (PauliString.conflictSet P Q).card :=
        (PauliString.anticommutes_iff_odd_conflict P Q).mp ha
      rw [ite_eq_left ha, hodd.neg_one_pow, Multiset.card_add, Multiset.card_singleton]
      push_cast
      ring
    · have hev : Even (PauliString.conflictSet P Q).card :=
        (Nat.even_or_odd _).resolve_right
          (mt (PauliString.anticommutes_iff_odd_conflict P Q).mpr ha)
      rw [ite_eq_right ha, hev.neg_one_pow, zero_add]
      push_cast
      ring

/-- **Theorem 4 (`thm:query-value`, integer form)**: `anti_G(P) = (|G| - Z_G(P)) / 2` equals the
exact number of strings `Q ∈ G` that anticommute with `P`. -/
theorem antiCountQueryG_eq_card_anticommute {n : ℕ} (G : Multiset (PauliString n))
    (P : PauliString n) :
    antiCountQueryG G P = ((G.filter fun Q ↦ PauliString.Anticommutes P Q).card : ℤ) := by
  rw [antiCountQueryG, zetaSumG_eq_card_sub_two_mul]
  have hsub :
      (G.card : ℤ) - ((G.card : ℤ) - 2 * ((G.filter fun Q ↦ PauliString.Anticommutes P Q).card : ℤ))
        = 2 * ((G.filter fun Q ↦ PauliString.Anticommutes P Q).card : ℤ) := by ring
  rw [hsub]
  omega

/-- **Theorem 4 (`thm:query-value`, dictionary procedure form)**: whenever dictionary `D` stores
the exact pattern counts `D_G` of multiset `G` and `N = |G|`, `AntiCountAgainstPrevious(P, D, N)`
returns the exact number of strings `Q ∈ G` that anticommute with `P`. -/
theorem antiCountAgainstPrevious_eq_card_anticommute {n : ℕ} (G : Multiset (PauliString n))
    (D : PatternDict n) (P : PauliString n)
    (hD : ∀ p : PauliPattern n, D.lookup p = patternCount G p) :
    antiCountAgainstPrevious P D G.card =
      (G.filter fun Q ↦ PauliString.Anticommutes P Q).card := by
  have hF : ∀ A : Finset (Fin n), conflictPatternSum D P A = conflictPatternSumG G P A := fun A ↦
    Finset.sum_congr rfl fun p _ ↦ hD p
  have hZ : zetaSum D P = zetaSumG G P := by
    unfold zetaSum zetaSumG
    exact Finset.sum_congr rfl fun A _ ↦ by rw [hF A]
  unfold antiCountAgainstPrevious
  rw [hZ]
  change (antiCountQueryG G P).toNat = _
  rw [antiCountQueryG_eq_card_anticommute]
  exact Int.toNat_natCast _

/-! ### 5. `CountAllAnticommutingPairs` and Theorem 5 (`thm:count-return`) -/

/-- State maintained by the loop of `CountAllAnticommutingPairs`: dictionary `D`, number `N` of
previously inserted strings, and running total `T` of anticommuting pairs. -/
structure CountState (n : ℕ) where
  /-- Current pattern-count dictionary. -/
  dict : PatternDict n
  /-- Count `N` of strings inserted so far. -/
  inserted : ℕ
  /-- Accumulated count `T` of anticommuting pairs found so far. -/
  total : ℕ

/-- Single loop iteration of `CountAllAnticommutingPairs` on string `P`. -/
def countStep {n : ℕ} (st : CountState n) (P : PauliString n) : CountState n :=
  let c := antiCountAgainstPrevious P st.dict st.inserted
  { dict := insertString P st.dict
    inserted := st.inserted + 1
    total := st.total + c }

/-- Run `CountAllAnticommutingPairs` over a list of Pauli strings. -/
def countLoopList {n : ℕ} (Ps : List (PauliString n)) : CountState n :=
  Ps.foldl countStep ⟨PatternDict.empty n, 0, 0⟩

/-- Procedure `CountAllAnticommutingPairs(P⁽¹⁾, ..., P⁽ᵐ⁾)` (Section 4.4). -/
def countAllAnticommutingPairs {n m : ℕ} (P : Fin m → PauliString n) : ℕ :=
  (countLoopList (List.ofFn P)).total

private theorem countLoopList_invariant {n : ℕ} (Ps : List (PauliString n)) :
    (∀ p, (countLoopList Ps).dict.lookup p = patternCount (Multiset.ofList Ps) p) ∧
      (countLoopList Ps).inserted = Ps.length := by
  induction Ps using List.reverseRecOn with
  | nil =>
    exact ⟨fun p ↦ by simp [countLoopList], rfl⟩
  | append_singleton Ps Q ih =>
    have hstep : countLoopList (Ps ++ [Q]) = countStep (countLoopList Ps) Q := by
      simp [countLoopList]
    rw [hstep]
    refine ⟨fun p ↦ ?_, ?_⟩
    · simp only [countStep, lookup_insertString, ih.1]
      have hms : Multiset.ofList (Ps ++ [Q]) = Q ::ₘ Multiset.ofList Ps := by
        simp [Multiset.cons_coe]
      rw [hms, patternCount_cons]
    · simp [countStep, ih.2]

private theorem countLoopList_ofFn_total {n m : ℕ} (P : Fin m → PauliString n) :
    (countLoopList (List.ofFn P)).total = PauliString.anticommCount P := by
  induction m with
  | zero =>
    simp [countLoopList]
  | succ m ih =>
    have hofFn : List.ofFn P = List.ofFn (Fin.init P) ++ [P (Fin.last m)] := by
      rw [List.ofFn_succ', List.concat_eq_append]
      rfl
    rw [hofFn, countLoopList, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (countStep (countLoopList (List.ofFn (Fin.init P))) (P (Fin.last m))).total = _
    simp only [countStep]
    have hinv := countLoopList_invariant (List.ofFn (Fin.init P))
    have hcard : (Multiset.ofList (List.ofFn (Fin.init P))).card = m := by
      simp
    have hins : (countLoopList (List.ofFn (Fin.init P))).inserted =
        (Multiset.ofList (List.ofFn (Fin.init P))).card := by
      rw [hinv.2, List.length_ofFn, hcard]
    rw [hins, antiCountAgainstPrevious_eq_card_anticommute _ _ _ hinv.1, ih (Fin.init P)]
    -- Split `anticommCount P` into pairs with `p.2 < Fin.last m` and pairs with `p.2 = Fin.last m`.
    rw [PauliString.anticommCount_eq_card_anticommutes,
      PauliString.anticommCount_eq_card_anticommutes]
    set S_all := (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter
      fun p ↦ p.1 < p.2 ∧ PauliString.Anticommutes (P p.1) (P p.2)
    set S_lt := S_all.filter fun p ↦ p.2 ≠ Fin.last m
    set S_eq := S_all.filter fun p ↦ p.2 = Fin.last m
    have hsplit : S_all.card = S_lt.card + S_eq.card := by
      rw [← Finset.card_filter_add_card_filter_not (s := S_all) (p := fun p ↦ p.2 ≠ Fin.last m)]
      simp [S_lt, S_eq]
    rw [hsplit]
    congr 1
    · refine Finset.card_bij (fun p _ ↦ (p.1.castSucc, p.2.castSucc)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [S_lt, S_all, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨Fin.castSucc_lt_castSucc_iff.mpr hp.1, hp.2⟩, Fin.castSucc_ne_last p.2⟩
      · intro p₁ _ p₂ _ heq
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext (Fin.castSucc_injective m heq.1) (Fin.castSucc_injective m heq.2)
      · intro q hq
        simp only [S_lt, S_all, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr
          (ne_of_lt (lt_of_lt_of_le hq.1.1 (Fin.le_last q.2)))
        obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hq.2
        refine ⟨(i, j), ?_, Prod.ext hi hj⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← hi, ← hj] at hq
        exact ⟨Fin.castSucc_lt_castSucc_iff.mp hq.1.1, hq.1.2⟩
    · have hms_card :
          ((Multiset.ofList (List.ofFn (Fin.init P))).filter
            fun Q ↦ PauliString.Anticommutes (P (Fin.last m)) Q).card =
            ((Finset.univ : Finset (Fin m)).filter
              fun i ↦ PauliString.Anticommutes (P i.castSucc) (P (Fin.last m))).card := by
        rw [Multiset.filter_coe, Multiset.coe_card, ← List.countP_eq_length_filter,
          List.countP_ofFn]
        apply congrArg Finset.card
        ext i
        simp [Fin.init, PauliString.anticommutes_comm]
      rw [hms_card]
      refine Finset.card_bij (fun i _ ↦ (i.castSucc, Fin.last m)) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [S_eq, S_all, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨Fin.castSucc_lt_last i, hi⟩, trivial⟩
      · intro i₁ _ i₂ _ heq
        simp only [Prod.mk.injEq] at heq
        exact Fin.castSucc_injective m heq.1
      · intro q hq
        simp only [S_eq, S_all, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt (hq.2 ▸ hq.1.1))
        refine ⟨i, ?_, Prod.ext hi hq.2.symm⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hi, hq.2] at hq
        exact hq.1.2

/-- **Theorem 5 (`thm:count-return`)**: `CountAllAnticommutingPairs` returns the exact number
`A(P⁽¹⁾, ..., P⁽ᵐ⁾)` of unordered anticommuting pairs. -/
theorem countAllAnticommutingPairs_eq_anticommCount {n m : ℕ} (P : Fin m → PauliString n) :
    countAllAnticommutingPairs P = PauliString.anticommCount P :=
  countLoopList_ofFn_total P

/-! ### 6. Certification and witness-finding variant (Corollary 6) -/

/-- Scan previous sparse strings `0, ..., i - 1` using Lemma 1's parity test to find an
anticommuting partner `j < i`. -/
def scanWitnessAux {n m : ℕ} (P : Fin m → PauliString n) (i : Fin m) :
    (k : ℕ) → k ≤ i.val → Option (Fin m)
  | 0, _ => none
  | k + 1, hk =>
    let j : Fin m := ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k)
      (Nat.le_trans hk (Nat.le_of_lt i.isLt))⟩
    if (SparsePauliString.sparseAnticommutesM
          (SparsePauliString.ofPauliString (P j))
          (SparsePauliString.ofPauliString (P i))).ret then
      some j
    else
      scanWitnessAux P i k (Nat.le_of_succ_le hk)

theorem scanWitnessAux_eq_some_spec {n m : ℕ} (P : Fin m → PauliString n) (i : Fin m)
    {k : ℕ} (hk : k ≤ i.val) {j : Fin m} (hres : scanWitnessAux P i k hk = some j) :
    j < i ∧ PauliString.Anticommutes (P j) (P i) := by
  induction k with
  | zero => cases hres
  | succ k ih =>
    simp only [scanWitnessAux] at hres
    split_ifs at hres with htest
    · cases hres
      rw [SparsePauliString.sparseAnticommutesM_ret_eq,
        SparsePauliString.toPauliString_ofPauliString,
        SparsePauliString.toPauliString_ofPauliString, decide_eq_true_iff] at htest
      exact ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk, htest⟩
    · exact ih (Nat.le_of_succ_le hk) hres

theorem scanWitnessAux_eq_none_iff {n m : ℕ} (P : Fin m → PauliString n) (i : Fin m)
    {k : ℕ} (hk : k ≤ i.val) :
    scanWitnessAux P i k hk = none ↔
      ∀ j : Fin m, j.val < k → ¬ PauliString.Anticommutes (P j) (P i) := by
  induction k with
  | zero => simp [scanWitnessAux]
  | succ k ih =>
    simp only [scanWitnessAux]
    split_ifs with htest
    · simp only [false_iff, not_forall, not_not]
      rw [SparsePauliString.sparseAnticommutesM_ret_eq,
        SparsePauliString.toPauliString_ofPauliString,
        SparsePauliString.toPauliString_ofPauliString, decide_eq_true_iff] at htest
      exact ⟨⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_trans hk (Nat.le_of_lt i.isLt))⟩,
        Nat.lt_succ_self k, htest⟩
    · rw [ih (Nat.le_of_succ_le hk)]
      rw [SparsePauliString.sparseAnticommutesM_ret_eq,
        SparsePauliString.toPauliString_ofPauliString,
        SparsePauliString.toPauliString_ofPauliString, decide_eq_true_iff] at htest
      constructor
      · intro h j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact h j hlt
        · have hj_eq : j = ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k)
            (Nat.le_trans hk (Nat.le_of_lt i.isLt))⟩ := Fin.ext heq
          rwa [hj_eq]
      · intro h j hj
        exact h j (Nat.lt_succ_of_lt hj)

/-- Loop for the certification variant with witness (Section 4.4, p. 4):
processes indices `k, k + 1, ..., m - 1`, stopping on the first `i` with `c > 0` and scanning
previous strings `0, ..., i - 1` for a witness pair `(j, i)`. -/
def certifyLoop {n m : ℕ} (P : Fin m → PauliString n) :
    (k : ℕ) → k ≤ m → PatternDict n → Option (Fin m × Fin m)
  | k, _hk, D =>
    if hlt : k < m then
      let i : Fin m := ⟨k, hlt⟩
      let c := antiCountAgainstPrevious (P i) D k
      if c > 0 then
        match scanWitnessAux P i k (le_refl k) with
        | some j => some (j, i)
        | none => none
      else
        certifyLoop P (k + 1) (Nat.succ_le_of_lt hlt) (insertString (P i) D)
    else
      none
termination_by k => m - k

/-- The certification algorithm with witness: returns `none` ("all commute") if all strings
commute pairwise, or `some (i, j)` with `i < j` and `P⁽ⁱ⁾ P⁽ʲ⁾ = -P⁽ʲ⁾ P⁽ⁱ⁾`. -/
def certifyWithWitness {n m : ℕ} (P : Fin m → PauliString n) : Option (Fin m × Fin m) :=
  certifyLoop P 0 (Nat.zero_le m) (PatternDict.empty n)

/-- Boolean certification variant returning `true` ("all commute") iff no anticommuting pair
exists. -/
def certifyAllCommute {n m : ℕ} (P : Fin m → PauliString n) : Bool :=
  (certifyWithWitness P).isNone

private def prefixMultiset {n m : ℕ} (P : Fin m → PauliString n) (k : ℕ) (hk : k ≤ m) :
    Multiset (PauliString n) :=
  Multiset.ofList (List.ofFn fun j : Fin k ↦ P ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩)

private theorem prefixMultiset_card {n m : ℕ} (P : Fin m → PauliString n) (k : ℕ) (hk : k ≤ m) :
    (prefixMultiset P k hk).card = k := by
  simp [prefixMultiset]

private theorem prefixMultiset_succ {n m : ℕ} (P : Fin m → PauliString n) {k : ℕ} (hk : k < m) :
    prefixMultiset P (k + 1) (Nat.succ_le_of_lt hk) =
      P ⟨k, hk⟩ ::ₘ prefixMultiset P k (Nat.le_of_lt hk) := by
  unfold prefixMultiset
  have h :
      List.ofFn (fun j : Fin (k + 1) ↦ P ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt hk)⟩)
        = (List.ofFn fun j : Fin k ↦ P ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_lt hk)⟩) ++
            [P ⟨k, hk⟩] := by
    simpa using List.ofFn_succ'
      (fun j : Fin (k + 1) ↦ P ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt hk)⟩)
  rw [h]
  simp [Multiset.cons_coe]

private theorem card_filter_prefixMultiset_pos_iff {n m : ℕ} (P : Fin m → PauliString n)
    {k : ℕ} (hk : k < m) :
    0 < ((prefixMultiset P k (Nat.le_of_lt hk)).filter
          fun Q ↦ PauliString.Anticommutes (P ⟨k, hk⟩) Q).card ↔
      ∃ j : Fin m, j.val < k ∧ PauliString.Anticommutes (P j) (P ⟨k, hk⟩) := by
  rw [Multiset.card_pos_iff_exists_mem]
  constructor
  · rintro ⟨Q, hQ⟩
    rw [Multiset.mem_filter, prefixMultiset, Multiset.mem_coe, List.mem_ofFn] at hQ
    rcases hQ with ⟨⟨j, rfl⟩, ha⟩
    exact ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_lt hk)⟩, j.isLt,
      PauliString.anticommutes_comm.mp ha⟩
  · rintro ⟨j, hjk, ha⟩
    refine ⟨P j, Multiset.mem_filter.mpr ⟨?_, PauliString.anticommutes_comm.mp ha⟩⟩
    rw [prefixMultiset, Multiset.mem_coe, List.mem_ofFn]
    exact ⟨⟨j.val, hjk⟩, rfl⟩

private theorem certifyLoop_spec {n m : ℕ} (P : Fin m → PauliString n) (k : ℕ) (hk : k ≤ m)
    (D : PatternDict n)
    (hD : ∀ p, D.lookup p = patternCount (prefixMultiset P k hk) p)
    (hprev : ∀ a b : Fin m, a.val < b.val → b.val < k → ¬ PauliString.Anticommutes (P a) (P b)) :
    (certifyLoop P k hk D = none ↔ PauliString.AllCommute P) ∧
      ∀ a b : Fin m, certifyLoop P k hk D = some (a, b) →
        a < b ∧ PauliString.Anticommutes (P a) (P b) := by
  unfold certifyLoop
  split_ifs with hlt
  · set i : Fin m := ⟨k, hlt⟩
    have hc : antiCountAgainstPrevious (P i) D k =
        ((prefixMultiset P k hk).filter fun Q ↦ PauliString.Anticommutes (P i) Q).card := by
      have hcard := prefixMultiset_card P k hk
      simpa [hcard] using antiCountAgainstPrevious_eq_card_anticommute
        (prefixMultiset P k hk) D (P i) hD
    by_cases hpos : antiCountAgainstPrevious (P i) D k > 0
    · rw [ite_eq_left hpos]
      rw [hc] at hpos
      have hex : ∃ j : Fin m, j.val < k ∧ PauliString.Anticommutes (P j) (P i) :=
        (card_filter_prefixMultiset_pos_iff P hlt).mp hpos
      cases hscan : scanWitnessAux P i k (le_refl k) with
      | none =>
        exfalso
        have hall := (scanWitnessAux_eq_none_iff P i (le_refl k)).mp hscan
        rcases hex with ⟨j, hjk, ha⟩
        exact hall j hjk ha
      | some j =>
        obtain ⟨hji, ha⟩ := scanWitnessAux_eq_some_spec P i (le_refl k) hscan
        constructor
        · simp only [reduceCtorEq, false_iff]
          intro hall
          exact PauliString.not_commute_and_anticommute (P j) (P i)
            ⟨(PauliString.allCommute_iff P).mp hall j i,
              (PauliString.anticommutes_iff (P j) (P i)).mp ha⟩
        · intro a b hab
          cases hab
          exact ⟨hji, ha⟩
    · rw [ite_eq_right hpos]
      have hzero : antiCountAgainstPrevious (P i) D k = 0 := Nat.eq_zero_of_not_pos hpos
      rw [hc] at hzero
      have hnone_i : ∀ j : Fin m, j.val < k → ¬ PauliString.Anticommutes (P j) (P i) := by
        intro j hjk ha
        have hpos' : 0 < ((prefixMultiset P k hk).filter
            fun Q ↦ PauliString.Anticommutes (P i) Q).card :=
          (card_filter_prefixMultiset_pos_iff P hlt).mpr ⟨j, hjk, ha⟩
        omega
      have hD' : ∀ p, (insertString (P i) D).lookup p =
          patternCount (prefixMultiset P (k + 1) (Nat.succ_le_of_lt hlt)) p := fun p ↦ by
        rw [lookup_insertString, hD p, prefixMultiset_succ P hlt, patternCount_cons]
      have hprev' : ∀ a b : Fin m, a.val < b.val → b.val < k + 1 →
          ¬ PauliString.Anticommutes (P a) (P b) := fun a b hab hbk ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hbk with hblt | hbeq
        · exact hprev a b hab hblt
        · have hbi : b = i := Fin.ext hbeq
          subst hbi
          exact hnone_i a hab
      exact certifyLoop_spec P (k + 1) (Nat.succ_le_of_lt hlt) (insertString (P i) D) hD' hprev'
  · have hkm : k = m := Nat.le_antisymm hk (Nat.not_lt.mp hlt)
    subst hkm
    constructor
    · simp only [true_iff, PauliString.allCommute_iff]
      intro a b
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact (PauliString.commute_or_anticommute (P a) (P b)).resolve_right
          (mt (PauliString.anticommutes_iff (P a) (P b)).mpr (hprev a b hab b.isLt))
      · rfl
      · exact ((PauliString.commute_or_anticommute (P b) (P a)).resolve_right
          (mt (PauliString.anticommutes_iff (P b) (P a)).mpr (hprev b a hba a.isLt))).symm
    · intro _ _ h; cases h
termination_by m - k

/-- **Corollary 6 (part 1)**: The certification variant returns `none` ("all commute") if and only
if all input strings commute pairwise. -/
theorem certifyWithWitness_eq_none_iff {n m : ℕ} (P : Fin m → PauliString n) :
    certifyWithWitness P = none ↔ PauliString.AllCommute P :=
  (certifyLoop_spec P 0 (Nat.zero_le m) (PatternDict.empty n)
    (fun p ↦ by simp [prefixMultiset])
    (fun _ _ _ hb ↦ absurd hb (Nat.not_lt_zero _))).1

/-- **Corollary 6 (part 2)**: Whenever the certification variant returns a witness pair `(i, j)`,
we have `i < j` and `P⁽ⁱ⁾ P⁽ʲ⁾ = -P⁽ʲ⁾ P⁽ⁱ⁾`. -/
theorem certifyWithWitness_eq_some_spec {n m : ℕ} (P : Fin m → PauliString n) {i j : Fin m}
    (h : certifyWithWitness P = some (i, j)) :
    i < j ∧ (P i).toMatrix * (P j).toMatrix = -((P j).toMatrix * (P i).toMatrix) := by
  have hspec := (certifyLoop_spec P 0 (Nat.zero_le m) (PatternDict.empty n)
    (fun p ↦ by simp [prefixMultiset])
    (fun _ _ _ hb ↦ absurd hb (Nat.not_lt_zero _))).2 i j h
  exact ⟨hspec.1, (PauliString.anticommutes_iff (P i) (P j)).mp hspec.2⟩

/-- Boolean form of Corollary 6: `certifyAllCommute P = true ↔ AllCommute P`. -/
theorem certifyAllCommute_eq_true_iff {n m : ℕ} (P : Fin m → PauliString n) :
    certifyAllCommute P = true ↔ PauliString.AllCommute P := by
  rw [certifyAllCommute, Option.isNone_iff_eq_none, certifyWithWitness_eq_none_iff]

/-! ### 7. Public semantic interface lemmas for downstream complexity proofs -/

/-- Exact key-set update of `insertSparse`. -/
theorem keys_insertSparse {n : ℕ} (s : SparsePauliString n) (D : PatternDict n) :
    (insertSparse s D).keys = D.keys ∪ (subpatternsList s.entries).toFinset :=
  PatternDict.keys_foldl_increment (subpatternsList s.entries) D

/-- Exact key-set update of `insertString`. -/
theorem keys_insertString {n : ℕ} (Q : PauliString n) (D : PatternDict n) :
    (insertString Q D).keys =
      D.keys ∪ (subpatternsList (SparsePauliString.ofPauliString Q).entries).toFinset :=
  keys_insertSparse (SparsePauliString.ofPauliString Q) D

/-- Unfolding `insertSparse` as a list fold of `PatternDict.increment`. -/
theorem insertSparse_eq_foldl {n : ℕ} (s : SparsePauliString n) (D : PatternDict n) :
    insertSparse s D = (subpatternsList s.entries).foldl PatternDict.increment D := by
  rfl

/-- Relating `insertString` to `insertSparse` on `ofPauliString`. -/
theorem insertString_eq_insertSparse {n : ℕ} (Q : PauliString n) (D : PatternDict n) :
    insertString Q D = insertSparse (SparsePauliString.ofPauliString Q) D := by
  rfl

/-- Sum formula for `conflictPatternSum`. -/
theorem conflictPatternSum_eq_sum {n : ℕ} (D : PatternDict n) (P : PauliString n)
    (A : Finset (Fin n)) :
    conflictPatternSum D P A = ∑ p ∈ conflictingAssignments P A, D.lookup p := by
  rfl

/-- Sum formula for `zetaSum`. -/
theorem zetaSum_eq_sum {n : ℕ} (D : PatternDict n) (P : PauliString n) :
    zetaSum D P = ∑ A ∈ P.support.powerset, (-2 : ℤ) ^ A.card * (conflictPatternSum D P A : ℤ) := by
  rfl

/-- Sum formula for `zetaSumG`. -/
theorem zetaSumG_eq_sum {n : ℕ} (G : Multiset (PauliString n)) (P : PauliString n) :
    zetaSumG G P =
      ∑ A ∈ P.support.powerset, (-2 : ℤ) ^ A.card * (conflictPatternSumG G P A : ℤ) := by
  rfl

/-- Formula for `antiCountQueryG`. -/
theorem antiCountQueryG_eq_div {n : ℕ} (G : Multiset (PauliString n)) (P : PauliString n) :
    antiCountQueryG G P = ((G.card : ℤ) - zetaSumG G P) / 2 := by
  rfl

/-- Formula for `antiCountAgainstPrevious`. -/
theorem antiCountAgainstPrevious_eq_toNat {n : ℕ} (P : PauliString n) (D : PatternDict n) (N : ℕ) :
    antiCountAgainstPrevious P D N = (((N : ℤ) - zetaSum D P) / 2).toNat := by
  rfl

/-- Semantic equation for `countStep`. -/
theorem countStep_eq {n : ℕ} (st : CountState n) (P : PauliString n) :
    countStep st P =
      ⟨insertString P st.dict, st.inserted + 1,
        st.total + antiCountAgainstPrevious P st.dict st.inserted⟩ := by
  rfl

/-- Empty-list base case for `countLoopList`. -/
@[simp]
theorem countLoopList_nil (n : ℕ) :
    countLoopList ([] : List (PauliString n)) = ⟨PatternDict.empty n, 0, 0⟩ := by
  rfl

/-- Snoc recurrence for `countLoopList`. -/
theorem countLoopList_append_singleton {n : ℕ} (Ps : List (PauliString n)) (Q : PauliString n) :
    countLoopList (Ps ++ [Q]) = countStep (countLoopList Ps) Q := by
  simp [countLoopList]

/-- Fold characterization of `countLoopList`. -/
theorem countLoopList_eq_foldl {n : ℕ} (Ps : List (PauliString n)) :
    countLoopList Ps = Ps.foldl countStep ⟨PatternDict.empty n, 0, 0⟩ := by
  rfl

/-- Base case of `scanWitnessAux`. -/
@[simp]
theorem scanWitnessAux_zero {n m : ℕ} (P : Fin m → PauliString n) (i : Fin m) (h : 0 ≤ i.val) :
    scanWitnessAux P i 0 h = none := by
  rfl

/-- Step recurrence of `scanWitnessAux`. -/
theorem scanWitnessAux_succ {n m : ℕ} (P : Fin m → PauliString n) (i : Fin m) (k : ℕ)
    (hk : k + 1 ≤ i.val) :
    scanWitnessAux P i (k + 1) hk =
      let j : Fin m := ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k)
        (Nat.le_trans hk (Nat.le_of_lt i.isLt))⟩
      if (SparsePauliString.sparseAnticommutesM
            (SparsePauliString.ofPauliString (P j))
            (SparsePauliString.ofPauliString (P i))).ret then
        some j
      else
        scanWitnessAux P i k (Nat.le_of_succ_le hk) := by
  rfl

/-- Step recurrence of `certifyLoop` when `k < m`. -/
theorem certifyLoop_lt {n m : ℕ} (P : Fin m → PauliString n) {k : ℕ} (hlt : k < m)
    (D : PatternDict n) :
    certifyLoop P k (Nat.le_of_lt hlt) D =
      let i : Fin m := ⟨k, hlt⟩
      if antiCountAgainstPrevious (P i) D k > 0 then
        match scanWitnessAux P i k (le_refl k) with
        | some j => some (j, i)
        | none => none
      else
        certifyLoop P (k + 1) (Nat.succ_le_of_lt hlt) (insertString (P i) D) := by
  conv_lhs => unfold certifyLoop
  simp only [hlt, ↓reduceDIte]
  rfl

/-- Termination base case of `certifyLoop` when `¬ k < m`. -/
theorem certifyLoop_ge {n m : ℕ} (P : Fin m → PauliString n) {k : ℕ} (hk : k ≤ m)
    (hge : ¬ k < m) (D : PatternDict n) :
    certifyLoop P k hk D = none := by
  conv_lhs => unfold certifyLoop
  simp [hge]

/-- Unfolding `certifyWithWitness` as `certifyLoop` starting from `0`. -/
theorem certifyWithWitness_eq_loop {n m : ℕ} (P : Fin m → PauliString n) :
    certifyWithWitness P = certifyLoop P 0 (Nat.zero_le m) (PatternDict.empty n) := by
  rfl

/-- Unfolding `certifyAllCommute` in terms of `certifyWithWitness`. -/
theorem certifyAllCommute_eq_isNone {n m : ℕ} (P : Fin m → PauliString n) :
    certifyAllCommute P = (certifyWithWitness P).isNone := by
  rfl

/-- Relating `countAllAnticommutingPairs` to `countLoopList`. -/
theorem countAllAnticommutingPairs_eq_total {n m : ℕ} (P : Fin m → PauliString n) :
    countAllAnticommutingPairs P = (countLoopList (List.ofFn P)).total := by
  rfl

end Papers.arxiv_2605_11016
