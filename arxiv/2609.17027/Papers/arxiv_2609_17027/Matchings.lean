module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Junjie Liao,
"Palindromic Length in Free Groups: Reflections, Noncrossing Matchings, and Catalan Forms",
arXiv:2609.17027v1 (2026-09-15), https://arxiv.org/abs/2609.17027v1.
Original paper copyright (c) 2026 Junjie Liao, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author or licensor is implied.
See README.md. -/

public import PaperLib.GroupTheory.Coxeter.DyerDeletion
public import PaperLib.GroupTheory.Coxeter.Universal
public import TauCeti.Combinatorics.ChordDiagram
public import TauCeti.Combinatorics.Enumerative.PerfectMatching

/-!
# Noncrossing Equal-Label Matchings and Reflection Length

For a word `v : List B` of length `N` over a generating alphabet `B`, this module formalizes
partial matchings on `Fin N`, noncrossing equal-label partial matchings on `v`, the minimum
unmatched-position statistic `minUnmatched v`, and their exact correspondence with identity
subwords and reflection length in Coxeter groups under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_17027.PartialMatching`, `Papers.arxiv_2609_17027.IsPartialMatchingArcs`,
  `Papers.arxiv_2609_17027.partialMatchingArcsEquiv`: involutive partial matchings on `Fin N`
  and equivalence with pairwise endpoint-disjoint increasing arc sets.
* `Papers.arxiv_2609_17027.NoncrossingMatching`,
  `Papers.arxiv_2609_17027.IsNoncrossingEqualLabelArcs`,
  `Papers.arxiv_2609_17027.noncrossingMatchingArcsEquiv`,
  `Papers.arxiv_2609_17027.minUnmatched`: noncrossing equal-label partial matchings on `v`,
  their arc-set characterization, and minimum unmatched count.
* `Papers.arxiv_2609_17027.outerPairMatching`,
  `Papers.arxiv_2609_17027.minUnmatched_pair_outer`,
  `Papers.arxiv_2609_17027.pair_outer_reduced_reflection`: length-three example `[a, b, a]`.
* `Papers.arxiv_2609_17027.PartialMatching.two_mul_card_arcs_add_unmatchedCount`,
  `Papers.arxiv_2609_17027.PartialMatching.unmatchedCount_mod_two`,
  `Papers.arxiv_2609_17027.minUnmatched_mod_two`: parity of unmatched positions.
* `Papers.arxiv_2609_17027.wordProd_subwordAtIndices_eq_one_iff_perfectMatching`,
  `Papers.arxiv_2609_17027.wordProd_subwordAtIndices_eq_one_iff_noncrossingMatching`:
  identity-subword characterization in universal Coxeter systems.
* `Papers.arxiv_2609_17027.matchingToReflections`,
  `Papers.arxiv_2609_17027.reflectionLength_wordProd_le_unmatchedCount`,
  `Papers.arxiv_2609_17027.minUnmatched_eq_reflectionLength_wordProd`,
  `Papers.arxiv_2609_17027.minUnmatched_eq_reflectionLength`: recursive reflection
  factorization and equality between `minUnmatched` and reflection length.

## Source correspondence

Section 3 (`Noncrossing matchings and a cubic-time algorithm`, lines 452–574) of
`main_.tex`:
* Lines 463–483: `PartialMatching`, `IsPartialMatchingArcs`, `partialMatchingArcsEquiv`,
  `NoncrossingMatching`, `IsNoncrossingEqualLabelArcs`, `noncrossingMatchingArcsEquiv`,
  `minUnmatched`, `outerPairMatching`, `minUnmatched_pair_outer`, `pair_outer_reduced_reflection`.
* `\label{lem:matching-parity}` (Lemma 3.1):
  `PartialMatching.two_mul_card_arcs_add_unmatchedCount`,
  `PartialMatching.unmatchedCount_mod_two`, `minUnmatched_mod_two`.
* `\label{lem:identity-matching}` (Lemma 3.2):
  `wordProd_subwordAtIndices_eq_one_iff_perfectMatching`,
  `wordProd_subwordAtIndices_eq_one_iff_noncrossingMatching`.
* `\label{lem:matching-reflections}` (Lemma 3.3):
  `matchingToReflections`, `length_matchingToReflections`,
  `isReflection_of_mem_matchingToReflections`, `prod_matchingToReflections`,
  `reflectionLength_wordProd_le_unmatchedCount`.
* `\label{prop:delta-reflection}` (Proposition 3.4):
  `minUnmatched_eq_reflectionLength_wordProd`, `minUnmatched_eq_reflectionLength`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_17027

/-! ### Partial matchings and ordered arc sets -/

/-- A partial matching on `N` linearly ordered positions `Fin N`, represented by an involutive
permutation whose fixed points are the unmatched positions and whose two-element orbits are the
matched pairs. -/
@[ext]
structure PartialMatching (N : ℕ) where
  /-- Underlying involutive permutation of `Fin N`. -/
  perm : Equiv.Perm (Fin N)
  /-- Applying `perm` twice returns every position to itself. -/
  involutive : Function.Involutive perm

instance instDecidableEqPartialMatching (N : ℕ) : DecidableEq (PartialMatching N) :=
  fun M₁ M₂ ↦ decidable_of_iff (M₁.perm = M₂.perm) PartialMatching.ext_iff.symm

instance instFintypePartialMatching (N : ℕ) : Fintype (PartialMatching N) :=
  Fintype.ofEquiv {σ : Equiv.Perm (Fin N) // ∀ x : Fin N, σ (σ x) = x}
    { toFun := fun s ↦ ⟨s.1, s.2⟩, invFun := fun M ↦ ⟨M.perm, M.involutive⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

namespace PartialMatching

@[simp, grind =]
theorem perm_apply_perm {N : ℕ} (M : PartialMatching N) (i : Fin N) :
    M.perm (M.perm i) = i := M.involutive i

@[simp]
theorem perm_symm {N : ℕ} (M : PartialMatching N) : M.perm.symm = M.perm := by
  ext i
  have h : M.perm (M.perm.symm i) = M.perm (M.perm i) := by
    rw [Equiv.apply_symm_apply, M.perm_apply_perm]
  exact congrArg Fin.val (M.perm.injective h)

theorem perm_eq_iff {N : ℕ} (M : PartialMatching N) {i j : Fin N} :
    M.perm i = j ↔ M.perm j = i :=
  ⟨fun h ↦ h ▸ M.perm_apply_perm i, fun h ↦ h ▸ M.perm_apply_perm j⟩

/-- The empty partial matching on `Fin N`, with every position unmatched. -/
def empty (N : ℕ) : PartialMatching N := ⟨1, fun _ ↦ rfl⟩

@[simp, grind =] theorem empty_perm (N : ℕ) : (empty N).perm = 1 := by rfl

instance instInhabited (N : ℕ) : Inhabited (PartialMatching N) := ⟨empty N⟩

/-- The finset of oriented matched pairs `(i, j)` with `M.perm i = j` and `i < j`. -/
def arcs {N : ℕ} (M : PartialMatching N) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun e ↦ M.perm e.1 = e.2 ∧ e.1 < e.2

theorem arcs_def {N : ℕ} (M : PartialMatching N) :
    M.arcs = Finset.univ.filter fun e ↦ M.perm e.1 = e.2 ∧ e.1 < e.2 := by rfl

@[simp, grind =]
theorem mem_arcs {N : ℕ} {M : PartialMatching N} {e : Fin N × Fin N} :
    e ∈ M.arcs ↔ M.perm e.1 = e.2 ∧ e.1 < e.2 := by simp [arcs]

@[simp]
theorem empty_arcs (N : ℕ) : (empty N).arcs = ∅ := by
  ext ⟨i, j⟩
  simp only [mem_arcs, empty_perm, Equiv.Perm.coe_one, id_eq, Finset.notMem_empty, iff_false,
    not_and]
  exact fun hij ↦ hij ▸ lt_irrefl i

/-- The finset of unmatched positions (`M.perm i = i`). -/
def unmatchedPositions {N : ℕ} (M : PartialMatching N) : Finset (Fin N) :=
  Finset.univ.filter fun i ↦ M.perm i = i

theorem unmatchedPositions_def {N : ℕ} (M : PartialMatching N) :
    M.unmatchedPositions = Finset.univ.filter fun i ↦ M.perm i = i := by rfl

@[simp, grind =]
theorem mem_unmatchedPositions {N : ℕ} {M : PartialMatching N} {i : Fin N} :
    i ∈ M.unmatchedPositions ↔ M.perm i = i := by simp [unmatchedPositions]

@[simp] theorem empty_unmatchedPositions (N : ℕ) : (empty N).unmatchedPositions = Finset.univ := by
  ext i; simp

/-- The finset of matched positions (`M.perm i ≠ i`). -/
def matchedPositions {N : ℕ} (M : PartialMatching N) : Finset (Fin N) :=
  Finset.univ.filter fun i ↦ M.perm i ≠ i

theorem matchedPositions_def {N : ℕ} (M : PartialMatching N) :
    M.matchedPositions = Finset.univ.filter fun i ↦ M.perm i ≠ i := by rfl

@[simp, grind =]
theorem mem_matchedPositions {N : ℕ} {M : PartialMatching N} {i : Fin N} :
    i ∈ M.matchedPositions ↔ M.perm i ≠ i := by simp [matchedPositions]

theorem matchedPositions_eq_compl_unmatchedPositions {N : ℕ} (M : PartialMatching N) :
    M.matchedPositions = M.unmatchedPositionsᶜ := by ext i; simp

@[simp] theorem empty_matchedPositions (N : ℕ) : (empty N).matchedPositions = ∅ := by ext i; simp

/-- Number of unmatched positions of `M`. -/
def unmatchedCount {N : ℕ} (M : PartialMatching N) : ℕ := M.unmatchedPositions.card

theorem unmatchedCount_def {N : ℕ} (M : PartialMatching N) :
    M.unmatchedCount = M.unmatchedPositions.card := by rfl

@[simp] theorem empty_unmatchedCount (N : ℕ) : (empty N).unmatchedCount = N := by
  simp [unmatchedCount]

theorem unmatchedCount_le {N : ℕ} (M : PartialMatching N) : M.unmatchedCount ≤ N := by
  simpa [unmatchedCount] using M.unmatchedPositions.card_le_univ

end PartialMatching

/-- A finset `E` of ordered pairs in `Fin N × Fin N` is the arc set of a partial matching if every
arc `(i, j) ∈ E` satisfies `i < j` and distinct arcs have pairwise disjoint endpoints. -/
def IsPartialMatchingArcs (N : ℕ) (E : Finset (Fin N × Fin N)) : Prop :=
  (∀ e ∈ E, e.1 < e.2) ∧
    ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ →
      e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2

theorem isPartialMatchingArcs_def (N : ℕ) (E : Finset (Fin N × Fin N)) :
    IsPartialMatchingArcs N E =
      ((∀ e ∈ E, e.1 < e.2) ∧
        ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ →
          e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) := by rfl

@[simp, grind =]
theorem isPartialMatchingArcs_iff {N : ℕ} {E : Finset (Fin N × Fin N)} :
    IsPartialMatchingArcs N E ↔
      (∀ e ∈ E, e.1 < e.2) ∧
        ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ →
          e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2 := by rfl

theorem PartialMatching.isPartialMatchingArcs_arcs {N : ℕ} (M : PartialMatching N) :
    IsPartialMatchingArcs N M.arcs := by
  refine ⟨fun e he ↦ (PartialMatching.mem_arcs.mp he).2, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
  rcases PartialMatching.mem_arcs.mp he₁ with ⟨hp₁, hlt₁⟩
  rcases PartialMatching.mem_arcs.mp he₂ with ⟨hp₂, hlt₂⟩
  refine ⟨fun h11 ↦ hne (Prod.ext h11 (by rw [← hp₁, ← hp₂, h11])),
    fun h12 ↦ lt_asymm hlt₁ (by
      have h21 : e₁.2 = e₂.1 := by rw [← hp₁, h12, ← M.perm_apply_perm e₂.1, hp₂]
      exact h12 ▸ h21 ▸ hlt₂),
    fun h21 ↦ lt_asymm hlt₁ (by
      have h12 : e₁.1 = e₂.2 := by rw [← hp₂, ← h21, ← hp₁, M.perm_apply_perm]
      exact h12 ▸ h21 ▸ hlt₂),
    fun h22 ↦ hne (Prod.ext (M.perm.injective (hp₁.trans (h22.trans hp₂.symm))) h22)⟩

private def arcAdj {N : ℕ} (E : Finset (Fin N × Fin N)) (i j : Fin N) : Prop :=
  (i, j) ∈ E ∨ (j, i) ∈ E

private lemma arcAdj_unique {N : ℕ} {E : Finset (Fin N × Fin N)} (hE : IsPartialMatchingArcs N E)
    {i j₁ j₂ : Fin N} (h₁ : arcAdj E i j₁) (h₂ : arcAdj E i j₂) : j₁ = j₂ := by
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · by_contra hne
    exact (hE.2 _ h₁ _ h₂ (fun h ↦ hne (Prod.mk.inj h).2)).1 rfl
  · by_contra _hne
    refine (hE.2 _ h₁ _ h₂ (fun h ↦ ?_)).2.1 rfl
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact lt_irrefl _ (hE.1 _ h₁)
  · by_contra _hne
    refine (hE.2 _ h₁ _ h₂ (fun h ↦ ?_)).2.2.1 rfl
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact lt_irrefl _ (hE.1 _ h₁)
  · by_contra hne
    exact (hE.2 _ h₁ _ h₂ (fun h ↦ hne (Prod.mk.inj h).1)).2.2.2 rfl

private def partnerOfArcs {N : ℕ} (E : Finset (Fin N × Fin N)) (i : Fin N) : Fin N :=
  ((List.finRange N).find? fun j ↦ decide ((i, j) ∈ E ∨ (j, i) ∈ E)).getD i

private lemma partnerOfArcs_eq_of_arcAdj {N : ℕ} {E : Finset (Fin N × Fin N)}
    (hE : IsPartialMatchingArcs N E) {i j : Fin N} (hij : arcAdj E i j) :
    partnerOfArcs E i = j := by
  cases hfind : (List.finRange N).find? (fun k ↦ decide ((i, k) ∈ E ∨ (k, i) ∈ E)) with
  | none =>
    have hnone := (List.find?_eq_none.mp hfind) j (List.mem_finRange j)
    simp only [decide_eq_true_eq] at hnone; exact False.elim (hnone hij)
  | some k =>
    have hk : arcAdj E i k := by simpa [arcAdj, decide_eq_true_eq] using List.find?_some hfind
    rw [partnerOfArcs, hfind, Option.getD_some, arcAdj_unique hE hk hij]

private lemma partnerOfArcs_eq_self_of_not_exists {N : ℕ} {E : Finset (Fin N × Fin N)}
    {i : Fin N} (h : ¬ ∃ j : Fin N, arcAdj E i j) : partnerOfArcs E i = i := by
  have hfind : (List.finRange N).find? (fun k ↦ decide ((i, k) ∈ E ∨ (k, i) ∈ E)) = none :=
    List.find?_eq_none.mpr fun k _ hk ↦ h ⟨k, by simpa [arcAdj, decide_eq_true_eq] using hk⟩
  rw [partnerOfArcs, hfind, Option.getD_none]

private lemma partnerOfArcs_involutive {N : ℕ} {E : Finset (Fin N × Fin N)}
    (hE : IsPartialMatchingArcs N E) : Function.Involutive (partnerOfArcs E) := fun i ↦ by
  by_cases hex : ∃ j : Fin N, arcAdj E i j
  · rcases hex with ⟨j, hij⟩
    rw [partnerOfArcs_eq_of_arcAdj hE hij, partnerOfArcs_eq_of_arcAdj hE (or_comm.mp hij)]
  · rw [partnerOfArcs_eq_self_of_not_exists hex, partnerOfArcs_eq_self_of_not_exists hex]

private def partialMatchingOfArcs {N : ℕ} (E : Finset (Fin N × Fin N))
    (hE : IsPartialMatchingArcs N E) : PartialMatching N where
  perm :=
    { toFun := partnerOfArcs E
      invFun := partnerOfArcs E
      left_inv := fun i ↦ partnerOfArcs_involutive hE i
      right_inv := fun i ↦ partnerOfArcs_involutive hE i }
  involutive := partnerOfArcs_involutive hE

private lemma arcs_partialMatchingOfArcs {N : ℕ} (E : Finset (Fin N × Fin N))
    (hE : IsPartialMatchingArcs N E) : (partialMatchingOfArcs E hE).arcs = E := by
  ext ⟨i, j⟩
  rw [PartialMatching.mem_arcs]
  change (partnerOfArcs E i = j ∧ i < j) ↔ (i, j) ∈ E
  refine ⟨fun ⟨hp, hlt⟩ ↦ ?_, fun hmem ↦ ⟨partnerOfArcs_eq_of_arcAdj hE (Or.inl hmem), hE.1 _ hmem⟩⟩
  by_cases hex : ∃ k : Fin N, arcAdj E i k
  · rcases hex with ⟨k, hik⟩
    have hkj : k = j := (partnerOfArcs_eq_of_arcAdj hE hik).symm.trans hp
    subst hkj
    exact hik.elim id fun hmem ↦ absurd (hE.1 _ hmem) (lt_asymm hlt)
  · rw [partnerOfArcs_eq_self_of_not_exists hex] at hp
    exact absurd (hp ▸ hlt) (lt_irrefl i)

private lemma partialMatchingOfArcs_arcs {N : ℕ} (M : PartialMatching N) :
    partialMatchingOfArcs M.arcs M.isPartialMatchingArcs_arcs = M := by
  refine PartialMatching.ext (Equiv.ext fun i ↦ ?_)
  change partnerOfArcs M.arcs i = M.perm i
  rcases lt_trichotomy i (M.perm i) with hlt | heq | hgt
  · exact partnerOfArcs_eq_of_arcAdj M.isPartialMatchingArcs_arcs
      (Or.inl (PartialMatching.mem_arcs.mpr ⟨rfl, hlt⟩))
  · have hno : ¬ ∃ j : Fin N, arcAdj M.arcs i j := by
      rintro ⟨j, hj | hj⟩ <;> rcases PartialMatching.mem_arcs.mp hj with ⟨hp, hlt⟩
      · have hji : j = i := hp.symm.trans heq.symm; exact lt_irrefl i (hji ▸ hlt)
      · have hji : j = i := M.perm.injective (hp.trans heq); exact lt_irrefl i (hji ▸ hlt)
    exact (partnerOfArcs_eq_self_of_not_exists hno).trans heq
  · exact partnerOfArcs_eq_of_arcAdj M.isPartialMatchingArcs_arcs
      (Or.inr (PartialMatching.mem_arcs.mpr ⟨M.perm_apply_perm i, hgt⟩))

/-- Explicit equivalence between partial matchings on `Fin N` and finsets of pairwise disjoint
increasing arcs `(i, j)` in `Fin N × Fin N`. -/
def partialMatchingArcsEquiv (N : ℕ) :
    PartialMatching N ≃ {E : Finset (Fin N × Fin N) // IsPartialMatchingArcs N E} where
  toFun M := ⟨M.arcs, M.isPartialMatchingArcs_arcs⟩
  invFun E := partialMatchingOfArcs E.1 E.2
  left_inv := partialMatchingOfArcs_arcs
  right_inv E := Subtype.ext (arcs_partialMatchingOfArcs E.1 E.2)

@[simp] theorem partialMatchingArcsEquiv_apply_coe {N : ℕ} (M : PartialMatching N) :
    (partialMatchingArcsEquiv N M).1 = M.arcs := by rfl

@[simp] theorem arcs_partialMatchingArcsEquiv_symm {N : ℕ}
    (E : {E : Finset (Fin N × Fin N) // IsPartialMatchingArcs N E}) :
    ((partialMatchingArcsEquiv N).symm E).arcs = E.1 :=
  arcs_partialMatchingOfArcs E.1 E.2

/-! ### Noncrossing equal-label partial matchings and minimum unmatched count -/

/-- A finset `E` of ordered pairs on `Fin v.length` is a noncrossing equal-label partial matching
arc set on `v : List B` if its pairs are increasing and pairwise endpoint-disjoint, pair equal
letters of `v`, and contain no crossing pairs `i < k < j < ℓ`. -/
def IsNoncrossingEqualLabelArcs {B : Type*} (v : List B)
    (E : Finset (Fin v.length × Fin v.length)) : Prop :=
  IsPartialMatchingArcs v.length E ∧
    (∀ e ∈ E, v[e.1.1] = v[e.2.1]) ∧
    ∀ e₁ ∈ E, ∀ e₂ ∈ E, ¬ (e₁.1 < e₂.1 ∧ e₂.1 < e₁.2 ∧ e₁.2 < e₂.2)

theorem isNoncrossingEqualLabelArcs_def {B : Type*} (v : List B)
    (E : Finset (Fin v.length × Fin v.length)) :
    IsNoncrossingEqualLabelArcs v E =
      (IsPartialMatchingArcs v.length E ∧
        (∀ e ∈ E, v[e.1.1] = v[e.2.1]) ∧
        ∀ e₁ ∈ E, ∀ e₂ ∈ E, ¬ (e₁.1 < e₂.1 ∧ e₂.1 < e₁.2 ∧ e₁.2 < e₂.2)) := by rfl

@[simp, grind =]
theorem isNoncrossingEqualLabelArcs_iff {B : Type*} {v : List B}
    {E : Finset (Fin v.length × Fin v.length)} :
    IsNoncrossingEqualLabelArcs v E ↔
      IsPartialMatchingArcs v.length E ∧
        (∀ e ∈ E, v[e.1.1] = v[e.2.1]) ∧
        ∀ e₁ ∈ E, ∀ e₂ ∈ E, ¬ (e₁.1 < e₂.1 ∧ e₂.1 < e₁.2 ∧ e₁.2 < e₂.2) := by rfl

/-- A noncrossing equal-label partial matching on a word `v : List B`, extending a partial matching
on `Fin v.length` by the noncrossing condition and equality of matched letters. -/
structure NoncrossingMatching {B : Type*} (v : List B) extends PartialMatching v.length where
  /-- No two chords interleave in `Fin v.length`. -/
  noncrossing : perm.IsNoncrossingMatching
  /-- Every position carries the same letter of `v` as its partner under `perm`. -/
  label_eq : ∀ i : Fin v.length, v[(perm i).1] = v[i.1]

@[ext]
theorem NoncrossingMatching.ext {B : Type*} {v : List B}
    {M₁ M₂ : NoncrossingMatching v} (h : M₁.perm = M₂.perm) : M₁ = M₂ := by
  cases M₁; cases M₂; cases PartialMatching.ext h; rfl

instance instDecidableEqNoncrossingMatching {B : Type*} (v : List B) :
    DecidableEq (NoncrossingMatching v) :=
  fun M₁ M₂ ↦ decidable_of_iff (M₁.perm = M₂.perm) NoncrossingMatching.ext_iff.symm

instance instFintypeNoncrossingMatching {B : Type*} [DecidableEq B] (v : List B) :
    Fintype (NoncrossingMatching v) :=
  Fintype.ofEquiv
    {M : PartialMatching v.length //
      M.perm.IsNoncrossingMatching ∧ ∀ i : Fin v.length, v[(M.perm i).1] = v[i.1]}
    { toFun := fun s ↦ ⟨s.1, s.2.1, s.2.2⟩,
      invFun := fun M ↦ ⟨M.toPartialMatching, M.noncrossing, M.label_eq⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

namespace NoncrossingMatching

/-- The empty noncrossing matching on `v`, leaving all `v.length` positions unmatched. -/
def empty {B : Type*} (v : List B) : NoncrossingMatching v where
  toPartialMatching := PartialMatching.empty v.length
  noncrossing := Equiv.Perm.isNoncrossingMatching_one
  label_eq := fun _ ↦ rfl

@[simp] theorem empty_toPartialMatching {B : Type*} (v : List B) :
    (empty v).toPartialMatching = PartialMatching.empty v.length := by rfl

theorem empty_perm {B : Type*} (v : List B) : (empty v).perm = 1 := by rfl

theorem empty_arcs {B : Type*} (v : List B) : (empty v).arcs = ∅ :=
  PartialMatching.empty_arcs v.length

theorem empty_unmatchedPositions {B : Type*} (v : List B) :
    (empty v).unmatchedPositions = Finset.univ := PartialMatching.empty_unmatchedPositions v.length

theorem empty_matchedPositions {B : Type*} (v : List B) :
    (empty v).matchedPositions = ∅ := PartialMatching.empty_matchedPositions v.length

theorem empty_unmatchedCount {B : Type*} (v : List B) :
    (empty v).unmatchedCount = v.length := PartialMatching.empty_unmatchedCount v.length

instance instInhabited {B : Type*} (v : List B) : Inhabited (NoncrossingMatching v) := ⟨empty v⟩

end NoncrossingMatching

private lemma isNoncrossingEqualLabelArcs_arcs_iff {B : Type*} {v : List B}
    (M : PartialMatching v.length) :
    IsNoncrossingEqualLabelArcs v M.arcs ↔
      M.perm.IsNoncrossingMatching ∧ ∀ i : Fin v.length, v[(M.perm i).1] = v[i.1] := by
  rw [isNoncrossingEqualLabelArcs_iff]
  refine ⟨fun ⟨_, hlab, hnc⟩ ↦ ⟨?_, ?_⟩, fun ⟨hnc, hlab⟩ ↦ ⟨M.isPartialMatchingArcs_arcs, ?_, ?_⟩⟩
  · rw [Equiv.Perm.isNoncrossingMatching_iff]
    intro a b hab hba hlt
    exact hnc (a, M.perm a) (PartialMatching.mem_arcs.mpr ⟨rfl, hab.trans hba⟩)
      (b, M.perm b) (PartialMatching.mem_arcs.mpr ⟨rfl, hba.trans hlt⟩) ⟨hab, hba, hlt⟩
  · intro i
    rcases lt_trichotomy i (M.perm i) with hlt | heq | hgt
    · exact (hlab (i, M.perm i) (PartialMatching.mem_arcs.mpr ⟨rfl, hlt⟩)).symm
    · exact congrArg (fun k : Fin v.length ↦ v[k.1]) heq.symm
    · exact hlab (M.perm i, i) (PartialMatching.mem_arcs.mpr ⟨M.perm_apply_perm i, hgt⟩)
  · intro e he
    rcases PartialMatching.mem_arcs.mp he with ⟨hp, -⟩
    exact (hlab e.1).symm.trans (congrArg (fun k : Fin v.length ↦ v[k.1]) hp)
  · intro e₁ he₁ e₂ he₂ ⟨h1, h2, h3⟩
    rcases PartialMatching.mem_arcs.mp he₁ with ⟨hp₁, -⟩
    rcases PartialMatching.mem_arcs.mp he₂ with ⟨hp₂, -⟩
    exact Equiv.Perm.isNoncrossingMatching_iff.mp hnc h1 (hp₁.symm ▸ h2) (hp₁.symm ▸ hp₂.symm ▸ h3)

theorem NoncrossingMatching.isNoncrossingEqualLabelArcs_arcs {B : Type*} {v : List B}
    (M : NoncrossingMatching v) : IsNoncrossingEqualLabelArcs v M.arcs :=
  (isNoncrossingEqualLabelArcs_arcs_iff M.toPartialMatching).mpr ⟨M.noncrossing, M.label_eq⟩

/-- Explicit equivalence between `NoncrossingMatching v` and ordered-pair arc sets satisfying
`IsNoncrossingEqualLabelArcs v`. -/
def noncrossingMatchingArcsEquiv {B : Type*} (v : List B) :
    NoncrossingMatching v ≃
      {E : Finset (Fin v.length × Fin v.length) // IsNoncrossingEqualLabelArcs v E} where
  toFun M := ⟨M.arcs, M.isNoncrossingEqualLabelArcs_arcs⟩
  invFun E :=
    let P := (partialMatchingArcsEquiv v.length).symm ⟨E.1, E.2.1⟩
    have hP : IsNoncrossingEqualLabelArcs v P.arcs := by
      rw [arcs_partialMatchingArcsEquiv_symm]; exact E.2
    let h := (isNoncrossingEqualLabelArcs_arcs_iff P).mp hP
    ⟨P, h.1, h.2⟩
  left_inv M := NoncrossingMatching.ext <|
    congrArg PartialMatching.perm ((partialMatchingArcsEquiv v.length).left_inv M.toPartialMatching)
  right_inv E := Subtype.ext (arcs_partialMatchingArcsEquiv_symm ⟨E.1, E.2.1⟩)

@[simp] theorem noncrossingMatchingArcsEquiv_apply_coe {B : Type*} {v : List B}
    (M : NoncrossingMatching v) : (noncrossingMatchingArcsEquiv v M).1 = M.arcs := by rfl

@[simp] theorem arcs_noncrossingMatchingArcsEquiv_symm {B : Type*} {v : List B}
    (E : {E : Finset (Fin v.length × Fin v.length) // IsNoncrossingEqualLabelArcs v E}) :
    ((noncrossingMatchingArcsEquiv v).symm E).arcs = E.1 :=
  arcs_partialMatchingArcsEquiv_symm ⟨E.1, E.2.1⟩

/-- Minimum number of unmatched positions across all noncrossing equal-label partial matchings on
`v : List B`. -/
noncomputable def minUnmatched {B : Type*} (v : List B) : ℕ :=
  sInf (Set.range fun M : NoncrossingMatching v ↦ M.unmatchedCount)

theorem minUnmatched_def {B : Type*} (v : List B) :
    minUnmatched v = sInf (Set.range fun M : NoncrossingMatching v ↦ M.unmatchedCount) := by rfl

theorem minUnmatched_le {B : Type*} {v : List B} (M : NoncrossingMatching v) :
    minUnmatched v ≤ M.unmatchedCount := Nat.sInf_le ⟨M, rfl⟩

theorem minUnmatched_le_length {B : Type*} (v : List B) : minUnmatched v ≤ v.length := by
  simpa using minUnmatched_le (NoncrossingMatching.empty v)

theorem exists_unmatchedCount_eq_minUnmatched {B : Type*} (v : List B) :
    ∃ M : NoncrossingMatching v, M.unmatchedCount = minUnmatched v := by
  have hne : (Set.range fun M : NoncrossingMatching v ↦ M.unmatchedCount).Nonempty :=
    ⟨(NoncrossingMatching.empty v).unmatchedCount, NoncrossingMatching.empty v, rfl⟩
  exact Nat.sInf_mem hne

theorem le_minUnmatched_iff {B : Type*} {v : List B} {k : ℕ} :
    k ≤ minUnmatched v ↔ ∀ M : NoncrossingMatching v, k ≤ M.unmatchedCount := by
  refine ⟨fun hk M ↦ hk.trans (minUnmatched_le M), fun h ↦ ?_⟩
  obtain ⟨M, hM⟩ := exists_unmatchedCount_eq_minUnmatched v
  exact hM ▸ h M

theorem minUnmatched_le_iff {B : Type*} {v : List B} {k : ℕ} :
    minUnmatched v ≤ k ↔ ∃ M : NoncrossingMatching v, M.unmatchedCount ≤ k := by
  refine ⟨fun hk ↦ ?_, fun ⟨M, hM⟩ ↦ (minUnmatched_le M).trans hM⟩
  obtain ⟨M, hM⟩ := exists_unmatchedCount_eq_minUnmatched v
  exact ⟨M, hM.le.trans hk⟩

@[simp] theorem minUnmatched_nil {B : Type*} : minUnmatched ([] : List B) = 0 :=
  Nat.eq_zero_of_le_zero (minUnmatched_le_length [])

/-! ### Parity of unmatched positions -/

/-- Twice the number of arcs plus the number of unmatched positions equals `N`. -/
theorem PartialMatching.two_mul_card_arcs_add_unmatchedCount {N : ℕ} (M : PartialMatching N) :
    2 * M.arcs.card + M.unmatchedCount = N := by
  let L : Finset (Fin N) := Finset.univ.filter fun i ↦ i < M.perm i
  let R : Finset (Fin N) := Finset.univ.filter fun i ↦ M.perm i < i
  have hL_card : L.card = M.arcs.card := by
    refine Finset.card_bij (fun i _ ↦ (i, M.perm i))
      (fun i hi ↦ PartialMatching.mem_arcs.mpr ⟨rfl, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h ↦ (Prod.mk.inj h).1) ?_
    intro ⟨i, j⟩ he
    rcases PartialMatching.mem_arcs.mp he with ⟨hp, hlt⟩
    dsimp only at hp hlt
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp.symm ▸ hlt⟩, Prod.ext rfl hp⟩
  have hR_card : R.card = L.card := by
    refine Finset.card_bij (fun i _ ↦ M.perm i)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [M.perm_apply_perm]; exact (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h ↦ M.perm.injective h) fun j hj ↦ ?_
    exact ⟨M.perm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [M.perm_apply_perm]; exact (Finset.mem_filter.mp hj).2⟩, M.perm_apply_perm j⟩
  have hdisj_LR : Disjoint L R := Finset.disjoint_left.mpr fun i hiL hiR ↦
    lt_asymm (Finset.mem_filter.mp hiL).2 (Finset.mem_filter.mp hiR).2
  have hdisj_U : Disjoint (L ∪ R) M.unmatchedPositions := Finset.disjoint_left.mpr fun i hiLR hiU ↦
    let hp := PartialMatching.mem_unmatchedPositions.mp hiU
    (Finset.mem_union.mp hiLR).elim
      (fun hiL ↦ (ne_of_lt (Finset.mem_filter.mp hiL).2) hp.symm)
      (fun hiR ↦ (ne_of_lt (Finset.mem_filter.mp hiR).2) hp)
  have hunion : (L ∪ R) ∪ M.unmatchedPositions = Finset.univ := by
    ext i
    simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      PartialMatching.mem_unmatchedPositions, iff_true]
    exact (lt_trichotomy i (M.perm i)).elim (Or.inl ∘ Or.inl)
      (fun h ↦ h.elim (Or.inr ∘ Eq.symm) (Or.inl ∘ Or.inr))
  have hsum : ((L ∪ R) ∪ M.unmatchedPositions).card = N := by
    rw [hunion, Finset.card_univ, Fintype.card_fin]
  rw [Finset.card_union_of_disjoint hdisj_U, Finset.card_union_of_disjoint hdisj_LR,
    hR_card, hL_card] at hsum
  rw [PartialMatching.unmatchedCount_def]; omega

theorem PartialMatching.two_mul_card_arcs_eq_card_matchedPositions {N : ℕ}
    (M : PartialMatching N) : 2 * M.arcs.card = M.matchedPositions.card := by
  have h1 := M.two_mul_card_arcs_add_unmatchedCount
  have h2 : M.matchedPositions.card + M.unmatchedCount = N := by
    rw [M.matchedPositions_eq_compl_unmatchedPositions, PartialMatching.unmatchedCount_def,
      Finset.card_compl, Fintype.card_fin]
    have hle : M.unmatchedPositions.card ≤ N := by simpa using M.unmatchedPositions.card_le_univ
    omega
  omega

theorem PartialMatching.unmatchedCount_mod_two {N : ℕ} (M : PartialMatching N) :
    M.unmatchedCount % 2 = N % 2 := by
  have := M.two_mul_card_arcs_add_unmatchedCount; omega

theorem PartialMatching.unmatchedCount_modEq_two {N : ℕ} (M : PartialMatching N) :
    M.unmatchedCount ≡ N [MOD 2] := M.unmatchedCount_mod_two

theorem NoncrossingMatching.two_mul_card_arcs_add_unmatchedCount {B : Type*} {v : List B}
    (M : NoncrossingMatching v) : 2 * M.arcs.card + M.unmatchedCount = v.length :=
  M.toPartialMatching.two_mul_card_arcs_add_unmatchedCount

theorem NoncrossingMatching.unmatchedCount_mod_two {B : Type*} {v : List B}
    (M : NoncrossingMatching v) : M.unmatchedCount % 2 = v.length % 2 :=
  M.toPartialMatching.unmatchedCount_mod_two

theorem NoncrossingMatching.unmatchedCount_modEq_two {B : Type*} {v : List B}
    (M : NoncrossingMatching v) : M.unmatchedCount ≡ v.length [MOD 2] :=
  M.toPartialMatching.unmatchedCount_modEq_two

theorem minUnmatched_mod_two {B : Type*} (v : List B) :
    minUnmatched v % 2 = v.length % 2 := by
  obtain ⟨M, hM⟩ := exists_unmatchedCount_eq_minUnmatched v
  rw [← hM, M.unmatchedCount_mod_two]

theorem minUnmatched_modEq_two {B : Type*} (v : List B) :
    minUnmatched v ≡ v.length [MOD 2] := minUnmatched_mod_two v

@[simp] theorem minUnmatched_singleton {B : Type*} (a : B) : minUnmatched [a] = 1 := by
  have hle := minUnmatched_le_length [a]
  have hmod := minUnmatched_mod_two [a]
  dsimp at hle hmod; omega

/-! ### Concrete length-three outer-pair matching `[a, b, a]` -/

/-- The noncrossing equal-label matching on `[a, b, a]` pairing positions `0` and `2` and leaving
position `1` unmatched. -/
def outerPairMatching {B : Type*} (a b : B) : NoncrossingMatching [a, b, a] where
  perm := Equiv.swap (0 : Fin 3) (2 : Fin 3)
  involutive i := Equiv.swap_apply_self 0 2 i
  noncrossing := by
    rw [Equiv.Perm.isNoncrossingMatching_iff]
    change ∀ ⦃x y : Fin 3⦄, x < y → y < Equiv.swap 0 2 x → ¬ Equiv.swap 0 2 x < Equiv.swap 0 2 y
    decide
  label_eq i := by fin_cases i <;> rfl

@[simp] theorem outerPairMatching_arcs {B : Type*} (a b : B) :
    (outerPairMatching a b).arcs = {(0, 2)} := by
  ext ⟨i, j⟩
  rw [PartialMatching.mem_arcs]
  change (Equiv.swap (0 : Fin 3) 2 i = j ∧ i < j) ↔ (i, j) ∈ ({(0, 2)} : Finset (Fin 3 × Fin 3))
  fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def]

@[simp] theorem outerPairMatching_unmatchedPositions {B : Type*} (a b : B) :
    (outerPairMatching a b).unmatchedPositions = {1} := by
  ext i
  rw [PartialMatching.mem_unmatchedPositions]
  change Equiv.swap (0 : Fin 3) 2 i = i ↔ i ∈ ({1} : Finset (Fin 3))
  fin_cases i <;> simp [Equiv.swap_apply_def]

@[simp] theorem outerPairMatching_unmatchedCount {B : Type*} (a b : B) :
    (outerPairMatching a b).unmatchedCount = 1 := by
  rw [PartialMatching.unmatchedCount_def, outerPairMatching_unmatchedPositions]; rfl

@[simp] theorem minUnmatched_pair_outer {B : Type*} (a b : B) : minUnmatched [a, b, a] = 1 := by
  have hle : minUnmatched [a, b, a] ≤ 1 := by simpa using minUnmatched_le (outerPairMatching a b)
  have hmod := minUnmatched_mod_two [a, b, a]
  dsimp at hmod; omega

/-- For distinct letters `a ≠ b`, `outerPairMatching a b` is the unique matching on `[a, b, a]`
with one unmatched position, and in any universal Coxeter system `[a, b, a]` is a reduced word
with `minUnmatched [a, b, a] = 1` representing a single reflection. -/
theorem pair_outer_reduced_reflection {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (hM : M.IsUniversal) {a b : B} (hab : a ≠ b) :
    cs.IsReduced [a, b, a] ∧
      minUnmatched [a, b, a] = 1 ∧
      cs.IsReflection (cs.wordProd [a, b, a]) ∧
      ∀ P : NoncrossingMatching [a, b, a], P.unmatchedCount = 1 → P = outerPairMatching a b := by
  refine ⟨(cs.isReduced_iff_isChain_ne hM).mpr (by simp [hab, hab.symm]),
    minUnmatched_pair_outer a b,
    ⟨cs.simple a, b, by simp [cs.wordProd_cons, mul_assoc]⟩, fun P hP ↦ ?_⟩
  have hcard : P.arcs.card = 1 := by
    have hsum : 2 * P.arcs.card + P.unmatchedCount = 3 := P.two_mul_card_arcs_add_unmatchedCount
    omega
  obtain ⟨⟨i, j⟩, hij⟩ := Finset.card_eq_one.mp hcard
  have hmem : (i, j) ∈ P.arcs := hij ▸ Finset.mem_singleton_self (i, j)
  rcases PartialMatching.mem_arcs.mp hmem with ⟨hp, hlt⟩
  dsimp only at hp hlt
  have hlab : [a, b, a][j.1] = [a, b, a][i.1] :=
    (congrArg (fun k : Fin 3 ↦ [a, b, a][k.1]) hp.symm).trans (P.label_eq i)
  have hij_eq : (i, j) = ((0 : Fin 3), (2 : Fin 3)) := by
    fin_cases i <;> fin_cases j <;> simp_all
  refine (noncrossingMatchingArcsEquiv [a, b, a]).injective (Subtype.ext ?_)
  change P.arcs = (outerPairMatching a b).arcs
  rw [hij, hij_eq, outerPairMatching_arcs]

/-! ### Identity subwords and noncrossing equal-label perfect matchings -/

private lemma exists_append_pair_of_not_isChain_ne {B : Type*} {w : List B}
    (h : ¬ w.IsChain (· ≠ ·)) :
    ∃ (u : List B) (s : B) (z : List B), w = u ++ [s, s] ++ z := by
  induction w with
  | nil => exact False.elim (h List.isChain_nil)
  | cons a tl ih =>
    cases tl with
    | nil => exact False.elim (h (List.isChain_singleton a))
    | cons b ρ =>
      rw [List.isChain_cons_cons] at h
      by_cases hab : a = b
      · subst hab; exact ⟨[], a, ρ, rfl⟩
      · obtain ⟨u, s, z, htl⟩ := ih fun hc ↦ h ⟨hab, hc⟩
        exact ⟨a :: u, s, z, by simp [htl]⟩

private lemma eq_append_pair_of_adj {B : Type*} {w : List B} (k : ℕ) (hk : k + 2 ≤ w.length)
    (heq : w[k + 1] = w[k]) :
    ∃ (u : List B) (s : B) (z : List B), w = u ++ [s, s] ++ z ∧ u.length = k := by
  refine ⟨w.take k, w[k], w.drop (k + 2), ?_, by rw [List.length_take]; omega⟩
  have h1 := (List.take_append_drop k w).symm
  have h2 := List.drop_eq_getElem_cons (by omega : k < w.length)
  have h3 := List.drop_eq_getElem_cons (by omega : k + 1 < w.length)
  rw [h2, h3, heq] at h1
  simp [List.append_assoc, ← h1]

private def splicePairEquiv {B : Type*} (u : List B) (s : B) (z : List B) :
    Fin (u ++ z).length ≃
      {x : Fin (u ++ [s, s] ++ z).length //
        x ≠ ⟨u.length, by simp⟩ ∧ x ≠ ⟨u.length + 1, by simp⟩} where
  toFun i :=
    if h : i.1 < u.length then
      ⟨⟨i.1, by have hi := i.isLt; simp at hi ⊢; omega⟩,
        ⟨Fin.ne_of_val_ne (by simp; omega), Fin.ne_of_val_ne (by simp; omega)⟩⟩
    else
      ⟨⟨i.1 + 2, by have hi := i.isLt; simp at hi ⊢; omega⟩,
        ⟨Fin.ne_of_val_ne (by simp; omega), Fin.ne_of_val_ne (by simp; omega)⟩⟩
  invFun x :=
    if h : x.1.1 < u.length then
      ⟨x.1.1, by simp; omega⟩
    else
      ⟨x.1.1 - 2, by
        have hx0 := x.1.isLt
        have hx1 := Fin.val_ne_of_ne x.2.1
        have hx2 := Fin.val_ne_of_ne x.2.2
        simp at hx0 hx1 hx2 ⊢; omega⟩
  left_inv i := by
    apply Fin.ext
    by_cases h : i.1 < u.length
    · simp [h]
    · have hnot : ¬ i.1 + 2 < u.length := by omega
      simp [h, hnot]
  right_inv x := by
    apply Subtype.ext; apply Fin.ext
    have hx1 := Fin.val_ne_of_ne x.2.1
    have hx2 := Fin.val_ne_of_ne x.2.2
    simp at hx1 hx2
    by_cases h : x.1.1 < u.length
    · simp [h]
    · have hnot : ¬ x.1.1 - 2 < u.length := by omega
      simp [h, hnot]; omega

private lemma strictMono_splicePairEquiv {B : Type*} (u : List B) (s : B) (z : List B) :
    StrictMono (fun i ↦ (splicePairEquiv u s z i).1) := by
  intro i j hij
  rw [Fin.lt_def] at hij ⊢
  dsimp [splicePairEquiv]
  split_ifs <;> dsimp <;> omega

private lemma getElem_splicePairEquiv {B : Type*} (u : List B) (s : B) (z : List B)
    (i : Fin (u ++ z).length) :
    (u ++ [s, s] ++ z)[(splicePairEquiv u s z i).1.1] = (u ++ z)[i.1] := by
  dsimp [splicePairEquiv]
  split_ifs with hlt
  · dsimp
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hlt,
      List.getElem_append_left hlt]
  · dsimp
    rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by omega)]
    simp only [List.length_append, List.length_cons, List.length_nil]
    congr 1; omega

private lemma wordProd_eq_one_of_perfectMatching_fin {B W : Type*} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {w : List B}
    (D : TauCeti.PerfectMatching (Fin w.length)) (hnc : D.val.IsNoncrossingMatching)
    (hlab : ∀ i : Fin w.length, w[(D.val i).1] = w[i.1]) : cs.wordProd w = 1 := by
  suffices H : ∀ n : ℕ, ∀ (w : List B), w.length = n →
      ∀ (D : TauCeti.PerfectMatching (Fin w.length)),
        D.val.IsNoncrossingMatching →
        (∀ i : Fin w.length, w[(D.val i).1] = w[i.1]) → cs.wordProd w = 1 from
    H w.length w rfl D hnc hlab
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hlen D hnc hlab
    by_cases hw0 : w.length = 0
    · rw [List.eq_nil_of_length_eq_zero hw0, cs.wordProd_nil]
    · have hpos : 0 < w.length := Nat.pos_of_ne_zero hw0
      have hne1 : D.val ≠ 1 := fun h1 ↦ D.apply_ne ⟨0, hpos⟩ (by simp [h1])
      obtain ⟨a, hab, hinner⟩ := hnc.exists_forall_apply_eq_self (fun x ↦ D.apply_apply x) hne1
      have hb_eq : (D.val a).1 = a.1 + 1 := by
        have hle : a.1 + 1 ≤ (D.val a).1 := hab
        by_contra hne_b
        have hlt_b : a.1 + 1 < (D.val a).1 := Nat.lt_of_le_of_ne hle (Ne.symm hne_b)
        let mid : Fin w.length := ⟨a.1 + 1, hlt_b.trans (D.val a).isLt⟩
        exact D.apply_ne mid (hinner mid (Nat.lt_succ_self a.1) hlt_b)
      have ha2 : a.1 + 2 ≤ w.length := by have := (D.val a).isLt; omega
      have hs_eq : w[a.1 + 1] = w[a.1] :=
        (congrArg (fun k : Fin w.length ↦ w[k.1])
          (Fin.ext hb_eq : D.val a = ⟨a.1 + 1, by omega⟩)).symm.trans (hlab a)
      obtain ⟨u, s, z, rfl, hk_len⟩ := eq_append_pair_of_adj a.1 ha2 hs_eq
      have ha_eq : a = ⟨u.length, by simp⟩ := Fin.ext hk_len.symm
      have hDa_eq : D.val ⟨u.length, by simp⟩ = ⟨u.length + 1, by simp⟩ := by
        apply Fin.ext
        have h := congrArg (fun x ↦ (D.val x).1) ha_eq.symm
        dsimp at h ⊢; omega
      let e := splicePairEquiv u s z
      let D_sub := D.restrict hDa_eq
      let D' := TauCeti.PerfectMatching.congr e.symm D_sub
      have hsemi' : Function.Semiconj (fun i ↦ (e i).1) D'.val D.val := fun i ↦ by
        have h1 : D'.val i = e.symm (D_sub.val (e i)) :=
          TauCeti.PerfectMatching.congr_val_apply e.symm D_sub i
        have h2 : (e (D'.val i)).1 = (D_sub.val (e i)).1 := by
          rw [h1, e.apply_symm_apply]
        exact h2.trans (TauCeti.PerfectMatching.restrict_apply_coe D hDa_eq (e i))
      have hnc' : D'.val.IsNoncrossingMatching :=
        hnc.of_semiconj (strictMono_splicePairEquiv u s z) hsemi'
      have hlab' : ∀ i : Fin (u ++ z).length, (u ++ z)[(D'.val i).1] = (u ++ z)[i.1] := fun i ↦ by
        rw [← getElem_splicePairEquiv u s z (D'.val i), ← getElem_splicePairEquiv u s z i,
          congrArg (fun k : Fin _ ↦ (u ++ [s, s] ++ z)[k.1]) (hsemi' i), hlab (e i).1]
      have huz_one : cs.wordProd (u ++ z) = 1 :=
        ih (u ++ z).length (by simp at hlen ⊢; omega) (u ++ z) rfl D' hnc' hlab'
      rw [cs.wordProd_append, cs.wordProd_append, cs.wordProd_cons, cs.wordProd_singleton,
        ← sq, cs.simple_sq, mul_one, ← cs.wordProd_append, huz_one]

private lemma exists_perfectMatching_fin_of_wordProd_eq_one {B W : Type*} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : M.IsUniversal) {w : List B}
    (h1 : cs.wordProd w = 1) :
    ∃ D : TauCeti.PerfectMatching (Fin w.length),
      D.val.IsNoncrossingMatching ∧ ∀ i : Fin w.length, w[(D.val i).1] = w[i.1] := by
  suffices H : ∀ n : ℕ, ∀ (w : List B), w.length = n → cs.wordProd w = 1 →
      ∃ D : TauCeti.PerfectMatching (Fin w.length),
        D.val.IsNoncrossingMatching ∧ ∀ i : Fin w.length, w[(D.val i).1] = w[i.1] from
    H w.length w rfl h1
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hlen h1
    by_cases hw_nil : w = []
    · subst hw_nil
      refine ⟨TauCeti.PerfectMatching.ofInvolutive (f := id) (fun i ↦ i.elim0) (fun i ↦ i.elim0),
        ?_, fun i ↦ i.elim0⟩
      rw [Equiv.Perm.isNoncrossingMatching_iff]; intro i; exact i.elim0
    · have hnot_chain : ¬ w.IsChain (· ≠ ·) := fun hc ↦
        hw_nil (cs.eq_of_isChain_ne_of_wordProd_eq hM hc List.isChain_nil
          (h1.trans cs.wordProd_nil.symm))
      obtain ⟨u, s, z, rfl⟩ := exists_append_pair_of_not_isChain_ne hnot_chain
      have huz_one : cs.wordProd (u ++ z) = 1 := by
        rwa [cs.wordProd_append, cs.wordProd_append, cs.wordProd_cons, cs.wordProd_singleton,
          ← sq, cs.simple_sq, mul_one, ← cs.wordProd_append] at h1
      obtain ⟨D', hnc', hlab'⟩ := ih (u ++ z).length (by simp at hlen ⊢; omega) (u ++ z) rfl huz_one
      let a : Fin (u ++ [s, s] ++ z).length := ⟨u.length, by simp⟩
      let b : Fin (u ++ [s, s] ++ z).length := ⟨u.length + 1, by simp⟩
      have hab : a ≠ b := Fin.ne_of_val_ne (by dsimp [a, b]; omega)
      let e := splicePairEquiv u s z
      let E := TauCeti.PerfectMatching.congr e D'
      let D := TauCeti.PerfectMatching.extend hab E
      have he_apply : ∀ x : {x : Fin (u ++ [s, s] ++ z).length // x ≠ a ∧ x ≠ b},
          D.val x.1 = (e (D'.val (e.symm x))).1 := fun x ↦ by
        rw [TauCeti.PerfectMatching.extend_apply_of_mem hab E x.2,
          TauCeti.PerfectMatching.congr_val_apply]
      refine ⟨D, ?_, ?_⟩
      · rw [Equiv.Perm.isNoncrossingMatching_iff]
        intro x y hxy hyx hlt
        by_cases hxa : x = a
        · subst hxa
          rw [TauCeti.PerfectMatching.extend_apply_left hab E] at hyx
          rw [Fin.lt_def] at hxy hyx; dsimp [a, b] at hxy hyx; omega
        by_cases hxb : x = b
        · subst hxb
          rw [TauCeti.PerfectMatching.extend_apply_right hab E] at hyx
          rw [Fin.lt_def] at hxy hyx; dsimp [a, b] at hxy hyx; omega
        by_cases hya : y = a
        · subst hya
          rw [TauCeti.PerfectMatching.extend_apply_left hab E] at hlt
          rw [Fin.lt_def] at hyx hlt; dsimp [a, b] at hyx hlt; omega
        by_cases hyb : y = b
        · subst hyb
          rw [TauCeti.PerfectMatching.extend_apply_right hab E] at hlt
          rw [Fin.lt_def] at hyx hlt; dsimp [a, b] at hyx hlt; omega
        let x' := e.symm ⟨x, hxa, hxb⟩
        let y' := e.symm ⟨y, hya, hyb⟩
        have hx_eq : x = (e x').1 := congrArg Subtype.val (e.apply_symm_apply ⟨x, hxa, hxb⟩).symm
        have hy_eq : y = (e y').1 := congrArg Subtype.val (e.apply_symm_apply ⟨y, hya, hyb⟩).symm
        have hDx_eq : D.val x = (e (D'.val x')).1 := he_apply ⟨x, hxa, hxb⟩
        have hDy_eq : D.val y = (e (D'.val y')).1 := he_apply ⟨y, hya, hyb⟩
        have hmono := strictMono_splicePairEquiv u s z
        rw [hx_eq, hy_eq, hmono.lt_iff_lt] at hxy
        rw [hy_eq, hDx_eq, hmono.lt_iff_lt] at hyx
        rw [hDx_eq, hDy_eq, hmono.lt_iff_lt] at hlt
        exact Equiv.Perm.isNoncrossingMatching_iff.mp hnc' hxy hyx hlt
      · intro i
        have hget_a : (u ++ [s, s] ++ z)[a.1] = s := by
          dsimp [a]
          rw [List.getElem_append_left (by simp), List.getElem_append_right (le_refl _)]
          simp
        have hget_b : (u ++ [s, s] ++ z)[b.1] = s := by
          dsimp [b]
          rw [List.getElem_append_left (by simp), List.getElem_append_right (by omega)]
          simp
        by_cases hia : i = a
        · subst hia
          have hDa : D.val a = b := TauCeti.PerfectMatching.extend_apply_left hab E
          rw [congrArg (fun k : Fin _ ↦ (u ++ [s, s] ++ z)[k.1]) hDa, hget_b, hget_a]
        by_cases hib : i = b
        · subst hib
          have hDb : D.val b = a := TauCeti.PerfectMatching.extend_apply_right hab E
          rw [congrArg (fun k : Fin _ ↦ (u ++ [s, s] ++ z)[k.1]) hDb, hget_a, hget_b]
        let i' := e.symm ⟨i, hia, hib⟩
        have hi_eq : i = (e i').1 := congrArg Subtype.val (e.apply_symm_apply ⟨i, hia, hib⟩).symm
        have hDi_eq : D.val i = (e (D'.val i')).1 := he_apply ⟨i, hia, hib⟩
        rw [congrArg (fun k : Fin _ ↦ (u ++ [s, s] ++ z)[k.1]) hDi_eq,
          congrArg (fun k : Fin _ ↦ (u ++ [s, s] ++ z)[k.1]) hi_eq,
          getElem_splicePairEquiv u s z (D'.val i'),
          getElem_splicePairEquiv u s z i', hlab' i']

private lemma subwordIndexEquiv_exists {B : Type*} (v : List B) (S : Finset (Fin v.length)) :
    ∃ e : Fin (CoxeterSystem.subwordAtIndices v S).length ≃ S,
      StrictMono e ∧ StrictMono e.symm ∧
        ∀ k : Fin (CoxeterSystem.subwordAtIndices v S).length,
          (CoxeterSystem.subwordAtIndices v S)[k.1] = v[(e k).1.1] := by
  let l : List (Fin v.length) := S.sort (· ≤ ·)
  have hlen : (CoxeterSystem.subwordAtIndices v S).length = l.length := by
    rw [CoxeterSystem.subwordAtIndices_def, List.length_map]
  let toS : Fin (CoxeterSystem.subwordAtIndices v S).length → S := fun k ↦
    ⟨l[k.1]'(k.isLt.trans_eq hlen), (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)⟩
  have hmono : StrictMono toS := fun i j hij ↦
    List.pairwise_iff_getElem.mp (Finset.sortedLT_sort S).pairwise i.1 j.1
      (i.isLt.trans_eq hlen) (j.isLt.trans_eq hlen) hij
  have hbij : Function.Bijective toS :=
    (Fintype.bijective_iff_injective_and_card toS).mpr
      ⟨hmono.injective, by rw [Fintype.card_fin, Fintype.card_coe,
        CoxeterSystem.length_subwordAtIndices]⟩
  let e : Fin (CoxeterSystem.subwordAtIndices v S).length ≃ S := Equiv.ofBijective toS hbij
  have he_mono : StrictMono e := hmono
  have hmono_symm : StrictMono e.symm := by
    intro x y hxy
    by_contra! hle
    rcases hle.eq_or_lt with heq | hlt
    · exact hxy.ne (e.symm.injective heq).symm
    · have hyx : y < x := by simpa only [e.apply_symm_apply] using he_mono hlt
      exact lt_asymm hxy hyx
  refine ⟨e, he_mono, hmono_symm, fun k ↦ ?_⟩
  simp [e, toS, l, CoxeterSystem.subwordAtIndices_def]

/-- If the selected positions `S` of a word `v` carry a noncrossing equal-label perfect matching,
then `CoxeterSystem.subwordAtIndices v S` represents `1` in every Coxeter system. -/
theorem wordProd_subwordAtIndices_eq_one_of_perfectMatching {B W : Type*} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {v : List B} {S : Finset (Fin v.length)}
    (D : TauCeti.PerfectMatching S) (hnc : D.val.IsNoncrossingMatching)
    (hlab : ∀ x : S, v[(D.val x).1.1] = v[x.1.1]) :
    cs.wordProd (CoxeterSystem.subwordAtIndices v S) = 1 := by
  obtain ⟨e, hmono, _, hget⟩ := subwordIndexEquiv_exists v S
  let D₀ := TauCeti.PerfectMatching.congr e.symm D
  have hsemi : Function.Semiconj e D₀.val D.val := fun k ↦ by
    rw [TauCeti.PerfectMatching.congr_val_apply, e.symm_symm, e.apply_symm_apply]
  refine wordProd_eq_one_of_perfectMatching_fin cs D₀ (hnc.of_semiconj hmono hsemi) fun k ↦ ?_
  rw [hget (D₀.val k), hget k,
    congrArg (fun x : S ↦ v[x.1.1]) (hsemi k), hlab (e k)]

/-- In a universal Coxeter system, the subword of `v` at `S : Finset (Fin v.length)` spells `1` if
and only if `S` admits a noncrossing equal-label perfect matching (`TauCeti.PerfectMatching S`). -/
theorem wordProd_subwordAtIndices_eq_one_iff_perfectMatching {B W : Type*} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : M.IsUniversal) (v : List B)
    (S : Finset (Fin v.length)) :
    cs.wordProd (CoxeterSystem.subwordAtIndices v S) = 1 ↔
      ∃ D : TauCeti.PerfectMatching S,
        D.val.IsNoncrossingMatching ∧ ∀ x : S, v[(D.val x).1.1] = v[x.1.1] := by
  refine ⟨fun h1 ↦ ?_, fun ⟨D, hnc, hlab⟩ ↦
    wordProd_subwordAtIndices_eq_one_of_perfectMatching cs D hnc hlab⟩
  obtain ⟨e, _, hmono_symm, hget⟩ := subwordIndexEquiv_exists v S
  obtain ⟨D₀, hnc₀, hlab₀⟩ := exists_perfectMatching_fin_of_wordProd_eq_one cs hM h1
  let D := TauCeti.PerfectMatching.congr e D₀
  have hsemi : Function.Semiconj e.symm D.val D₀.val := fun x ↦ by
    rw [TauCeti.PerfectMatching.congr_val_apply, e.symm_apply_apply]
  refine ⟨D, hnc₀.of_semiconj hmono_symm hsemi, fun x ↦ ?_⟩
  have hx1 : (CoxeterSystem.subwordAtIndices v S)[(e.symm (D.val x)).1] = v[(D.val x).1.1] :=
    (hget (e.symm (D.val x))).trans
      (congrArg (fun z : S ↦ v[z.1.1]) (e.apply_symm_apply (D.val x)))
  have hx2 : (CoxeterSystem.subwordAtIndices v S)[(e.symm x).1] = v[x.1.1] :=
    (hget (e.symm x)).trans (congrArg (fun z : S ↦ v[z.1.1]) (e.apply_symm_apply x))
  rw [← hx1, ← hx2,
    congrArg (fun k : Fin _ ↦ (CoxeterSystem.subwordAtIndices v S)[k.1]) (hsemi x),
    hlab₀ (e.symm x)]

/-- Equivalence between noncrossing equal-label perfect matchings on `S : Finset (Fin v.length)`
and noncrossing equal-label partial matchings on `v` whose unmatched positions are `Sᶜ`. -/
theorem exists_perfectMatching_iff_exists_noncrossingMatching {B : Type*} (v : List B)
    (S : Finset (Fin v.length)) :
    (∃ D : TauCeti.PerfectMatching S,
      D.val.IsNoncrossingMatching ∧ ∀ x : S, v[(D.val x).1.1] = v[x.1.1]) ↔
      ∃ M : NoncrossingMatching v, M.unmatchedPositions = Sᶜ := by
  constructor
  · rintro ⟨D, hnc, hlab⟩
    let σ : Equiv.Perm (Fin v.length) := Equiv.Perm.ofSubtype D.val
    have hD_sq : D.val * D.val = 1 := Equiv.ext fun x ↦ D.apply_apply x
    have hσ_inv : Function.Involutive σ := fun i ↦ by
      change (σ * σ) i = i
      rw [← map_mul, hD_sq, map_one, Equiv.Perm.coe_one, id_eq]
    have hσ_nc : σ.IsNoncrossingMatching := by
      rw [Equiv.Perm.isNoncrossingMatching_iff]
      intro a b hab hba hlt
      by_cases ha : a ∈ S
      · by_cases hb : b ∈ S
        · rw [Equiv.Perm.ofSubtype_apply_of_mem D.val ha] at hba hlt
          rw [Equiv.Perm.ofSubtype_apply_of_mem D.val hb] at hlt
          have hnc' := Equiv.Perm.isNoncrossingMatching_iff.mp hnc
          exact hnc' (hab : (⟨a, ha⟩ : S) < ⟨b, hb⟩) hba hlt
        · rw [Equiv.Perm.ofSubtype_apply_of_not_mem D.val hb] at hlt
          exact lt_asymm hba hlt
      · rw [Equiv.Perm.ofSubtype_apply_of_not_mem D.val ha] at hba
        exact lt_asymm hab hba
    have hσ_lab : ∀ i : Fin v.length, v[(σ i).1] = v[i.1] := fun i ↦ by
      by_cases hi : i ∈ S
      · rw [congrArg (fun k : Fin v.length ↦ v[k.1]) (Equiv.Perm.ofSubtype_apply_of_mem D.val hi)]
        exact hlab ⟨i, hi⟩
      · rw [congrArg (fun k : Fin v.length ↦ v[k.1])
          (Equiv.Perm.ofSubtype_apply_of_not_mem D.val hi)]
    refine ⟨⟨⟨σ, hσ_inv⟩, hσ_nc, hσ_lab⟩, ?_⟩
    ext i
    rw [PartialMatching.mem_unmatchedPositions, Finset.mem_compl]
    change σ i = i ↔ i ∉ S
    by_cases hi : i ∈ S
    · rw [Equiv.Perm.ofSubtype_apply_of_mem D.val hi]
      exact ⟨fun heq ↦ False.elim (D.apply_ne ⟨i, hi⟩ (Subtype.ext heq)), fun h ↦ False.elim (h hi)⟩
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem D.val hi]
      exact ⟨fun _ ↦ hi, fun _ ↦ rfl⟩
  · rintro ⟨M, hS_compl⟩
    have hS : ∀ i : Fin v.length, i ∈ S ↔ M.perm i ≠ i := fun i ↦ by
      have h := Finset.ext_iff.mp hS_compl i
      simp only [PartialMatching.mem_unmatchedPositions, Finset.mem_compl] at h
      tauto
    let f : S → S := fun x ↦
      ⟨M.perm x.1, (hS (M.perm x.1)).mpr (by rw [M.perm_apply_perm]; exact ((hS x.1).mp x.2).symm)⟩
    have hinv : Function.Involutive f := fun x ↦ Subtype.ext (M.perm_apply_perm x.1)
    have hne : ∀ x : S, f x ≠ x := fun x h ↦ (hS x.1).mp x.2 (congrArg Subtype.val h)
    let D := TauCeti.PerfectMatching.ofInvolutive hinv hne
    have hcoe : ∀ x : S, (D.val x).1 = M.perm x.1 := fun x ↦
      congrArg Subtype.val (TauCeti.PerfectMatching.ofInvolutive_apply hinv hne x)
    exact ⟨D, M.noncrossing.of_semiconj (Subtype.strictMono_coe _) hcoe, fun x ↦
      (congrArg (fun k : Fin v.length ↦ v[k.1]) (hcoe x)).trans (M.label_eq x.1)⟩

/-- In a universal Coxeter system, `CoxeterSystem.subwordAtIndices v S` spells `1` if and only if
`v` carries a noncrossing equal-label partial matching whose unmatched positions are `Sᶜ`. -/
theorem wordProd_subwordAtIndices_eq_one_iff_noncrossingMatching {B W : Type*} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : M.IsUniversal) (v : List B)
    (S : Finset (Fin v.length)) :
    cs.wordProd (CoxeterSystem.subwordAtIndices v S) = 1 ↔
      ∃ P : NoncrossingMatching v, P.unmatchedPositions = Sᶜ :=
  (wordProd_subwordAtIndices_eq_one_iff_perfectMatching cs hM v S).trans
    (exists_perfectMatching_iff_exists_noncrossingMatching v S)

/-! ### Recursive reflection factorization from a noncrossing matching -/

namespace NoncrossingMatching

/-- Restriction of `M : NoncrossingMatching (s :: tl)` to `tl` when position `0` is unmatched. -/
def tailOfUnmatchedZero {B : Type*} {s : B} {tl : List B}
    (M : NoncrossingMatching (s :: tl))
    (h0 : M.perm 0 = 0) :
    NoncrossingMatching tl :=
  let f : Fin tl.length → Fin tl.length := fun i ↦
    (M.perm i.succ).pred fun h ↦ Fin.succ_ne_zero i (M.perm.injective (h.trans h0.symm))
  have hsucc : ∀ i : Fin tl.length, (f i).succ = M.perm i.succ := fun i ↦ Fin.succ_pred _ _
  have hinv : Function.Involutive f := fun i ↦
    Fin.succ_injective _ (by rw [hsucc, hsucc, M.perm_apply_perm])
  { perm := { toFun := f, invFun := f, left_inv := fun i ↦ hinv i, right_inv := fun i ↦ hinv i }
    involutive := hinv
    noncrossing := M.noncrossing.of_semiconj Fin.strictMono_succ hsucc
    label_eq := fun i ↦ by
      have hidx : tl[(f i).1] = (s :: tl)[(M.perm i.succ).1] :=
        congrArg (fun k : Fin (s :: tl).length ↦ (s :: tl)[k.1]) (hsucc i)
      exact hidx.trans (M.label_eq i.succ) }

private lemma succ_tailOfUnmatchedZero_perm {B : Type*} {s : B} {tl : List B}
    (M : NoncrossingMatching (s :: tl)) (h0 : M.perm 0 = 0) (i : Fin tl.length) :
    ((M.tailOfUnmatchedZero h0).perm i).succ = M.perm i.succ := by
  dsimp [tailOfUnmatchedZero]
  exact Fin.succ_pred _ _

theorem unmatchedCount_tailOfUnmatchedZero {B : Type*} {s : B} {tl : List B}
    (M : NoncrossingMatching (s :: tl)) (h0 : M.perm 0 = 0) :
    (M.tailOfUnmatchedZero h0).unmatchedCount + 1 = M.unmatchedCount := by
  have hset : M.unmatchedPositions =
      insert 0 ((M.tailOfUnmatchedZero h0).unmatchedPositions.map (Fin.succEmb tl.length)) := by
    ext k
    rw [PartialMatching.mem_unmatchedPositions, Finset.mem_insert, Finset.mem_map]
    refine Fin.cases ?_ (fun i ↦ ?_) k
    · rw [h0]; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ rfl⟩
    · constructor
      · intro hi
        refine Or.inr ⟨i, PartialMatching.mem_unmatchedPositions.mpr ?_, rfl⟩
        exact Fin.succ_injective _ ((succ_tailOfUnmatchedZero_perm M h0 i).trans hi)
      · rintro (hzero | ⟨j, hj, hjk⟩)
        · exact False.elim (Fin.succ_ne_zero i hzero)
        · cases Fin.succ_injective _ hjk
          rw [← succ_tailOfUnmatchedZero_perm M h0 i, PartialMatching.mem_unmatchedPositions.mp hj]
  have hnotMem : (0 : Fin (s :: tl).length) ∉
      (M.tailOfUnmatchedZero h0).unmatchedPositions.map (Fin.succEmb tl.length) := by
    rintro hm
    obtain ⟨j, -, hj⟩ := Finset.mem_map.mp hm
    exact Fin.succ_ne_zero j hj
  rw [PartialMatching.unmatchedCount_def, PartialMatching.unmatchedCount_def, hset,
    Finset.card_insert_of_notMem hnotMem, Finset.card_map]

private def leftEmb {B : Type*} {s : B} {tl : List B} (M : NoncrossingMatching (s :: tl)) :
    Fin (tl.take ((M.perm 0).1 - 1)).length ↪ Fin (s :: tl).length where
  toFun i := ⟨i.1 + 1, by
    rcases i with ⟨iv, hi⟩
    have hr := (M.perm 0).isLt
    rw [List.length_take] at hi; simp at hr ⊢; omega⟩
  inj' i j h := Fin.ext (by have := Fin.ext_iff.mp h; dsimp at this; omega)

private lemma leftEmb_val {B : Type*} {s : B} {tl : List B} (M : NoncrossingMatching (s :: tl))
    (i : Fin (tl.take ((M.perm 0).1 - 1)).length) :
    (leftEmb M i).1 = i.1 + 1 := rfl

private def rightEmb {B : Type*} {s : B} {tl : List B} (M : NoncrossingMatching (s :: tl)) :
    Fin (tl.drop (M.perm 0).1).length ↪ Fin (s :: tl).length where
  toFun i := ⟨i.1 + (M.perm 0).1 + 1, by
    rcases i with ⟨iv, hi⟩
    rw [List.length_drop] at hi; simp; omega⟩
  inj' i j h := Fin.ext (by have := Fin.ext_iff.mp h; dsimp at this; omega)

private lemma rightEmb_val {B : Type*} {s : B} {tl : List B} (M : NoncrossingMatching (s :: tl))
    (i : Fin (tl.drop (M.perm 0).1).length) :
    (rightEmb M i).1 = i.1 + (M.perm 0).1 + 1 := rfl

private lemma perm_leftEmb_mem {B : Type*} {s : B} {tl : List B}
    (M : NoncrossingMatching (s :: tl))
    (i : Fin (tl.take ((M.perm 0).1 - 1)).length) :
    0 < (M.perm (leftEmb M i)).1 ∧ (M.perm (leftEmb M i)).1 < (M.perm 0).1 := by
  have hlt1 : (0 : Fin (s :: tl).length) < leftEmb M i := by
    rw [Fin.lt_def, leftEmb_val]; dsimp; omega
  have hlt2 : leftEmb M i < M.perm 0 := by
    rcases i with ⟨iv, hi⟩
    rw [List.length_take] at hi
    rw [Fin.lt_def, leftEmb_val]; dsimp; omega
  exact M.noncrossing.apply_mem_Ioo M.involutive hlt1 hlt2

private lemma perm_rightEmb_gt {B : Type*} {s : B} {tl : List B}
    (M : NoncrossingMatching (s :: tl))
    (i : Fin (tl.drop (M.perm 0).1).length) :
    (M.perm 0).1 < (M.perm (rightEmb M i)).1 := by
  let r := M.perm 0
  have hi_gt : r < rightEmb M i := by rw [Fin.lt_def, rightEmb_val]; omega
  by_contra! hle
  rcases eq_or_lt_of_le (Nat.zero_le (M.perm (rightEmb M i)).1) with hy0 | hy_pos
  · have heq : rightEmb M i = r := by
      have h := congrArg M.perm (Fin.ext hy0.symm : M.perm (rightEmb M i) = 0)
      rwa [M.perm_apply_perm] at h
    exact hi_gt.ne' heq
  · rcases hle.eq_or_lt with hyr | hy_lt
    · have heq : rightEmb M i = 0 := by
        have h := congrArg M.perm (Fin.ext hyr : M.perm (rightEmb M i) = r)
        rwa [M.perm_apply_perm, M.perm_apply_perm] at h
      have hpos : (0 : Fin (s :: tl).length) < rightEmb M i := by
        rw [Fin.lt_def, rightEmb_val]; dsimp; omega
      exact hpos.ne' heq
    · have hin := M.noncrossing.apply_mem_Ioo M.involutive (a := 0) (b := M.perm (rightEmb M i))
        hy_pos hy_lt
      rw [M.perm_apply_perm] at hin
      exact lt_asymm hi_gt hin.2

/-- Restriction of `M : NoncrossingMatching (s :: tl)` to the interior prefix
`tl.take ((M.perm 0).1 - 1)` when position `0` is matched. -/
def leftOfMatchedZero {B : Type*} {s : B} {tl : List B}
    (M : NoncrossingMatching (s :: tl)) (_h0 : M.perm 0 ≠ 0) :
    NoncrossingMatching (tl.take ((M.perm 0).1 - 1)) :=
  let r := M.perm 0
  let f : Fin (tl.take (r.1 - 1)).length → Fin (tl.take (r.1 - 1)).length := fun i ↦
    ⟨(M.perm (leftEmb M i)).1 - 1, by
      rcases perm_leftEmb_mem M i with ⟨h1, h2⟩
      have hr := r.isLt
      have hlen : (tl.take (r.1 - 1)).length = min (r.1 - 1) tl.length := List.length_take
      simp at hr; omega⟩
  have hemb : ∀ i, leftEmb M (f i) = M.perm (leftEmb M i) := fun i ↦ by
    rcases perm_leftEmb_mem M i with ⟨h1, _⟩
    exact Fin.ext (by rw [leftEmb_val]; dsimp [f]; omega)
  have hmono : StrictMono (leftEmb M) := fun i j hij ↦ by
    rw [Fin.lt_def] at hij ⊢; rw [leftEmb_val, leftEmb_val]; omega
  have hinv : Function.Involutive f := fun i ↦
    (leftEmb M).injective (by rw [hemb, hemb, M.perm_apply_perm])
  { perm := { toFun := f, invFun := f, left_inv := fun i ↦ hinv i, right_inv := fun i ↦ hinv i }
    involutive := hinv
    noncrossing := M.noncrossing.of_semiconj hmono hemb
    label_eq := fun i ↦ by
      have hget : ∀ k : Fin (tl.take (r.1 - 1)).length,
          (tl.take (r.1 - 1))[k.1] = (s :: tl)[(leftEmb M k).1] := fun k ↦ by
        rw [List.getElem_take]; rfl
      change (tl.take (r.1 - 1))[(f i).1] = (tl.take (r.1 - 1))[i.1]
      rw [hget (f i), hget i,
        congrArg (fun x : Fin (s :: tl).length ↦ (s :: tl)[x.1]) (hemb i),
        M.label_eq (leftEmb M i)] }

private lemma leftEmb_perm_leftOfMatchedZero {B : Type*} {s : B} {tl : List B}
    (M : NoncrossingMatching (s :: tl)) (h0 : M.perm 0 ≠ 0)
    (i : Fin (tl.take ((M.perm 0).1 - 1)).length) :
    leftEmb M ((M.leftOfMatchedZero h0).perm i) = M.perm (leftEmb M i) := by
  rcases perm_leftEmb_mem M i with ⟨h1, _⟩
  exact Fin.ext (by change ((M.perm (leftEmb M i)).1 - 1) + 1 = (M.perm (leftEmb M i)).1; omega)

/-- Restriction of `M : NoncrossingMatching (s :: tl)` to the exterior suffix
`tl.drop (M.perm 0).1` when position `0` is matched. -/
def rightOfMatchedZero {B : Type*} {s : B} {tl : List B}
    (M : NoncrossingMatching (s :: tl)) (_h0 : M.perm 0 ≠ 0) :
    NoncrossingMatching (tl.drop (M.perm 0).1) :=
  let r := M.perm 0
  let f : Fin (tl.drop r.1).length → Fin (tl.drop r.1).length := fun i ↦
    ⟨(M.perm (rightEmb M i)).1 - (r.1 + 1), by
      have h1 := perm_rightEmb_gt M i
      have h2 := (M.perm (rightEmb M i)).isLt
      have hlen : (tl.drop r.1).length = tl.length - r.1 := List.length_drop
      simp at h2; omega⟩
  have hemb : ∀ i, rightEmb M (f i) = M.perm (rightEmb M i) := fun i ↦ by
    have h1 := perm_rightEmb_gt M i
    exact Fin.ext (by rw [rightEmb_val]; dsimp [f]; omega)
  have hmono : StrictMono (rightEmb M) := fun i j hij ↦ by
    rw [Fin.lt_def] at hij ⊢; rw [rightEmb_val, rightEmb_val]; omega
  have hinv : Function.Involutive f := fun i ↦
    (rightEmb M).injective (by rw [hemb, hemb, M.perm_apply_perm])
  { perm := { toFun := f, invFun := f, left_inv := fun i ↦ hinv i, right_inv := fun i ↦ hinv i }
    involutive := hinv
    noncrossing := M.noncrossing.of_semiconj hmono hemb
    label_eq := fun i ↦ by
      have hget : ∀ k : Fin (tl.drop r.1).length,
          (tl.drop r.1)[k.1] = (s :: tl)[(rightEmb M k).1] := fun k ↦ by
        rcases k with ⟨kv, hk⟩
        rw [List.length_drop] at hk
        rw [List.getElem_drop]
        change tl[r.1 + kv] = tl[kv + r.1]
        simp only [Nat.add_comm r.1 kv]
      change (tl.drop r.1)[(f i).1] = (tl.drop r.1)[i.1]
      rw [hget (f i), hget i,
        congrArg (fun x : Fin (s :: tl).length ↦ (s :: tl)[x.1]) (hemb i),
        M.label_eq (rightEmb M i)] }

private lemma rightEmb_perm_rightOfMatchedZero {B : Type*} {s : B} {tl : List B}
    (M : NoncrossingMatching (s :: tl)) (h0 : M.perm 0 ≠ 0)
    (i : Fin (tl.drop (M.perm 0).1).length) :
    rightEmb M ((M.rightOfMatchedZero h0).perm i) = M.perm (rightEmb M i) := by
  have h1 := perm_rightEmb_gt M i
  exact Fin.ext (by
    change ((M.perm (rightEmb M i)).1 - ((M.perm 0).1 + 1)) + (M.perm 0).1 + 1 =
      (M.perm (rightEmb M i)).1
    omega)

theorem unmatchedCount_left_add_right_of_matchedZero {B : Type*} {s : B} {tl : List B}
    (M : NoncrossingMatching (s :: tl)) (h0 : M.perm 0 ≠ 0) :
    (M.leftOfMatchedZero h0).unmatchedCount + (M.rightOfMatchedZero h0).unmatchedCount =
      M.unmatchedCount := by
  let r : Fin (s :: tl).length := M.perm 0
  let M_u := M.leftOfMatchedZero h0
  let M_z := M.rightOfMatchedZero h0
  have hdisj : Disjoint (M_u.unmatchedPositions.map (leftEmb M))
      (M_z.unmatchedPositions.map (rightEmb M)) := by
    rw [Finset.disjoint_left]
    intro k hkU hkZ
    obtain ⟨⟨iv, hi⟩, -, rfl⟩ := Finset.mem_map.mp hkU
    obtain ⟨j, -, hj⟩ := Finset.mem_map.mp hkZ
    rw [List.length_take] at hi
    have hval := Fin.ext_iff.mp hj
    rw [rightEmb_val, leftEmb_val] at hval; dsimp at hval; omega
  have hunion : M.unmatchedPositions =
      (M_u.unmatchedPositions.map (leftEmb M)) ∪ (M_z.unmatchedPositions.map (rightEmb M)) := by
    ext k
    simp only [PartialMatching.mem_unmatchedPositions, Finset.mem_union, Finset.mem_map]
    constructor
    · intro hk
      have hk0 : k ≠ 0 := fun heq ↦ h0 (heq ▸ hk)
      have hkr : k ≠ r := fun heq ↦ h0 (by
        have h : M.perm r = r := heq ▸ hk
        have h' : (0 : Fin (s :: tl).length) = M.perm 0 := by simpa [r] using h
        exact h'.symm)
      rcases lt_trichotomy k.1 r.1 with hlt | heq | hgt
      · left
        have hk_pos : 0 < k.1 := Nat.pos_of_ne_zero fun hz ↦ hk0 (Fin.ext hz)
        let idx : Fin (tl.take (r.1 - 1)).length := ⟨k.1 - 1, by
          have hr := r.isLt; rw [List.length_take]; simp at hr; omega⟩
        have hemb_eq : leftEmb M idx = k := Fin.ext (by rw [leftEmb_val]; dsimp [idx]; omega)
        refine ⟨idx, (leftEmb M).injective ?_, hemb_eq⟩
        rw [leftEmb_perm_leftOfMatchedZero M h0 idx, hemb_eq, hk]
      · exact False.elim (hkr (Fin.ext heq))
      · right
        let idx : Fin (tl.drop r.1).length := ⟨k.1 - (r.1 + 1), by
          have hk_lt := k.isLt; rw [List.length_drop]; simp at hk_lt; omega⟩
        have hemb_eq : rightEmb M idx = k := Fin.ext (by rw [rightEmb_val]; dsimp [idx]; omega)
        refine ⟨idx, (rightEmb M).injective ?_, hemb_eq⟩
        rw [rightEmb_perm_rightOfMatchedZero M h0 idx, hemb_eq, hk]
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · rw [← leftEmb_perm_leftOfMatchedZero M h0 i, hi]
      · rw [← rightEmb_perm_rightOfMatchedZero M h0 i, hi]
  rw [PartialMatching.unmatchedCount_def, PartialMatching.unmatchedCount_def,
    PartialMatching.unmatchedCount_def, hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_map, Finset.card_map]

end NoncrossingMatching

/-- Explicit recursive construction of a list of reflections factoring `cs.wordProd v` from any
noncrossing equal-label partial matching `P : NoncrossingMatching v`. -/
def matchingToReflections {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) : (v : List B) → NoncrossingMatching v → List W
  | [], _ => []
  | s :: tl, P =>
    if h0 : P.perm 0 = 0 then
      cs.simple s :: matchingToReflections cs tl (P.tailOfUnmatchedZero h0)
    else
      (matchingToReflections cs _ (P.leftOfMatchedZero h0)).map
          (fun q ↦ cs.simple s * q * (cs.simple s)⁻¹) ++
        matchingToReflections cs _ (P.rightOfMatchedZero h0)
termination_by v => v.length
decreasing_by
  · simp_wf
  · simp_wf
  · simp_wf

@[simp] theorem matchingToReflections_nil {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (P : NoncrossingMatching ([] : List B)) :
    matchingToReflections cs [] P = [] := by simp [matchingToReflections]

theorem matchingToReflections_cons_of_unmatched {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (s : B) (tl : List B) (P : NoncrossingMatching (s :: tl))
    (h0 : P.perm 0 = 0) :
    matchingToReflections cs (s :: tl) P =
      cs.simple s :: matchingToReflections cs tl (P.tailOfUnmatchedZero h0) := by
  rw [matchingToReflections, dite_eq_left h0]

theorem matchingToReflections_cons_of_matched {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (s : B) (tl : List B) (P : NoncrossingMatching (s :: tl))
    (h0 : P.perm 0 ≠ 0) :
    matchingToReflections cs (s :: tl) P =
      (matchingToReflections cs _ (P.leftOfMatchedZero h0)).map
          (fun q ↦ cs.simple s * q * (cs.simple s)⁻¹) ++
        matchingToReflections cs _ (P.rightOfMatchedZero h0) := by
  rw [matchingToReflections, dite_eq_right h0]

@[simp]
theorem length_matchingToReflections {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (v : List B) (P : NoncrossingMatching v) :
    (matchingToReflections cs v P).length = P.unmatchedCount := by
  suffices H : ∀ n : ℕ, ∀ (v : List B), v.length = n → ∀ P : NoncrossingMatching v,
      (matchingToReflections cs v P).length = P.unmatchedCount from H v.length v rfl P
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v hlen P
    cases v with
    | nil =>
      rw [matchingToReflections_nil, List.length_nil, Nat.eq_zero_of_le_zero P.unmatchedCount_le]
    | cons s tl =>
      by_cases h0 : P.perm 0 = 0
      · rw [matchingToReflections_cons_of_unmatched cs s tl P h0, List.length_cons,
          ih tl.length (by simp at hlen; omega) tl rfl, P.unmatchedCount_tailOfUnmatchedZero h0]
      · rw [matchingToReflections_cons_of_matched cs s tl P h0, List.length_append,
          List.length_map,
          ih _ (by rw [List.length_take]; simp at hlen; omega) _ rfl,
          ih _ (by rw [List.length_drop]; simp at hlen; omega) _ rfl,
          P.unmatchedCount_left_add_right_of_matchedZero h0]

theorem isReflection_of_mem_matchingToReflections {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (v : List B) (P : NoncrossingMatching v) :
    ∀ q ∈ matchingToReflections cs v P, cs.IsReflection q := by
  suffices H : ∀ n : ℕ, ∀ (v : List B), v.length = n → ∀ P : NoncrossingMatching v,
      ∀ q ∈ matchingToReflections cs v P, cs.IsReflection q from H v.length v rfl P
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v hlen P q hq
    cases v with
    | nil => simp at hq
    | cons s tl =>
      by_cases h0 : P.perm 0 = 0
      · rw [matchingToReflections_cons_of_unmatched cs s tl P h0, List.mem_cons] at hq
        exact hq.elim (fun h ↦ h ▸ cs.isReflection_simple s)
          (ih tl.length (by simp at hlen; omega) tl rfl _ q)
      · rw [matchingToReflections_cons_of_matched cs s tl P h0, List.mem_append,
          List.mem_map] at hq
        rcases hq with ⟨r, hr, rfl⟩ | hq
        · exact (ih _ (by rw [List.length_take]; simp at hlen; omega) _ rfl _ r hr).conj
            (cs.simple s)
        · exact ih _ (by rw [List.length_drop]; simp at hlen; omega) _ rfl _ q hq

private lemma prod_map_conj {G : Type*} [Group G] (g : G) (l : List G) :
    (l.map fun q ↦ g * q * g⁻¹).prod = g * l.prod * g⁻¹ := by
  induction l with
  | nil => simp
  | cons q l' ih => rw [List.map_cons, List.prod_cons, List.prod_cons, ih]; group

@[simp]
theorem prod_matchingToReflections {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (v : List B) (P : NoncrossingMatching v) :
    (matchingToReflections cs v P).prod = cs.wordProd v := by
  suffices H : ∀ n : ℕ, ∀ (v : List B), v.length = n → ∀ P : NoncrossingMatching v,
      (matchingToReflections cs v P).prod = cs.wordProd v from H v.length v rfl P
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v hlen P
    cases v with
    | nil => simp
    | cons s tl =>
      by_cases h0 : P.perm 0 = 0
      · rw [matchingToReflections_cons_of_unmatched cs s tl P h0, List.prod_cons,
          ih tl.length (by simp at hlen; omega) tl rfl, cs.wordProd_cons]
      · have hr_pos : 0 < (P.perm 0).1 := Nat.pos_of_ne_zero fun hz ↦ h0 (Fin.ext hz)
        have hlt_tl : (P.perm 0).1 - 1 < tl.length := by
          have := (P.perm 0).isLt; simp at this; omega
        have htl_r : tl[(P.perm 0).1 - 1] = s := by
          have hl : (s :: tl)[(P.perm 0).1] = s := P.label_eq 0
          have hidx : (s :: tl)[(P.perm 0).1] = tl[(P.perm 0).1 - 1] := by
            have hr_fin : P.perm 0 = (⟨(P.perm 0).1 - 1, hlt_tl⟩ : Fin tl.length).succ :=
              Fin.ext (by dsimp; omega)
            exact congrArg (fun k : Fin (s :: tl).length ↦ (s :: tl)[k.1]) hr_fin
          exact hidx.symm.trans hl
        have htl_split : tl = tl.take ((P.perm 0).1 - 1) ++ [s] ++ tl.drop (P.perm 0).1 := by
          have h1 := (List.take_append_drop ((P.perm 0).1 - 1) tl).symm
          have h2 := List.drop_eq_getElem_cons hlt_tl
          have hr_add : ((P.perm 0).1 - 1) + 1 = (P.perm 0).1 := by omega
          rw [h2, hr_add, htl_r] at h1
          simp [List.append_assoc, ← h1]
        rw [matchingToReflections_cons_of_matched cs s tl P h0, List.prod_append,
          prod_map_conj (cs.simple s),
          ih _ (by rw [List.length_take]; simp at hlen; omega) _ rfl,
          ih _ (by rw [List.length_drop]; simp at hlen; omega) _ rfl,
          cs.inv_simple s]
        conv_rhs => rw [htl_split]
        simp [cs.wordProd_cons, cs.wordProd_append, mul_assoc]

private lemma reflectionLength_listProd_le {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {l : List W} (hl : ∀ q ∈ l, cs.IsReflection q) :
    cs.reflectionLength l.prod ≤ l.length := by
  induction l with
  | nil => simp
  | cons q tl ih =>
    rw [List.prod_cons, List.length_cons]
    have hmul := cs.reflectionLength_mul_le q tl.prod
    rw [cs.reflectionLength_of_isReflection (hl q List.mem_cons_self)] at hmul
    have htl := ih fun r hr ↦ hl r (List.mem_cons_of_mem q hr)
    omega

/-- In any Coxeter system, the reflection length of `cs.wordProd v` never exceeds the unmatched
count of any noncrossing equal-label partial matching on `v`. -/
theorem reflectionLength_wordProd_le_unmatchedCount {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {v : List B} (P : NoncrossingMatching v) :
    cs.reflectionLength (cs.wordProd v) ≤ P.unmatchedCount := by
  rw [← prod_matchingToReflections cs v P, ← length_matchingToReflections cs v P]
  exact reflectionLength_listProd_le cs (isReflection_of_mem_matchingToReflections cs v P)

/-! ### Equality of minimum unmatched count and reflection length -/

/-- In any Coxeter system, `cs.reflectionLength (cs.wordProd v) ≤ minUnmatched v`. -/
theorem reflectionLength_wordProd_le_minUnmatched {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (v : List B) :
    cs.reflectionLength (cs.wordProd v) ≤ minUnmatched v := by
  obtain ⟨P, hP⟩ := exists_unmatchedCount_eq_minUnmatched v
  exact hP ▸ reflectionLength_wordProd_le_unmatchedCount cs P

/-- In a universal Coxeter system, `minUnmatched v` equals the reflection length of
`cs.wordProd v` for every word `v : List B`. -/
theorem minUnmatched_eq_reflectionLength_wordProd {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (hM : M.IsUniversal) (v : List B) :
    minUnmatched v = cs.reflectionLength (cs.wordProd v) := by
  refine le_antisymm ?_ (reflectionLength_wordProd_le_minUnmatched cs v)
  obtain ⟨S, hcard, h1⟩ := cs.exists_finset_wordProd_subwordAtIndices_eq_one v
  obtain ⟨P, hP⟩ := (wordProd_subwordAtIndices_eq_one_iff_noncrossingMatching cs hM v S).mp h1
  have hunm : P.unmatchedCount = cs.reflectionLength (cs.wordProd v) := by
    rw [PartialMatching.unmatchedCount_def, hP, Finset.card_compl, Fintype.card_fin]
    omega
  exact hunm ▸ minUnmatched_le P

/-- For the canonical reduced word `cs.universalWord hM w` of `w : W` in a universal Coxeter
system, `minUnmatched (cs.universalWord hM w) = cs.reflectionLength w`. -/
@[simp]
theorem minUnmatched_universalWord {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (hM : M.IsUniversal) (w : W) :
    minUnmatched (cs.universalWord hM w) = cs.reflectionLength w := by
  rw [minUnmatched_eq_reflectionLength_wordProd cs hM, cs.wordProd_universalWord hM]

/-- For any reduced word `v` representing `w : W` in a universal Coxeter system,
`minUnmatched v = cs.reflectionLength w`. -/
theorem minUnmatched_eq_reflectionLength {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (hM : M.IsUniversal) {v : List B} {w : W}
    (hv : cs.IsReduced v) (hw : cs.wordProd v = w) :
    minUnmatched v = cs.reflectionLength w := by
  have hv_eq : v = cs.universalWord hM w :=
    cs.eq_of_isReduced_of_wordProd_eq hM hv (cs.isReduced_universalWord hM w)
      (hw.trans (cs.wordProd_universalWord hM w).symm)
  rw [hv_eq, minUnmatched_universalWord cs hM w]

end Papers.arxiv_2609_17027
