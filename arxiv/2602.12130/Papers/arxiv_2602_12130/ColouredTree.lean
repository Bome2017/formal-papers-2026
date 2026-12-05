module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Testart, "On minimal
   pattern-containing inversion sequences", arXiv:2602.12130, https://arxiv.org/abs/2602.12130.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12130.Basic
public import PaperLib.Combinatorics.LabeledTree.RootedForest

/-!
# Coloured Inversion Sequences and Increasing Coloured Trees

This module formalizes the combinatorial objects, the bijection `phi`, and the boundary cases
from Section 5.1 and Figure 3 of
Benjamin Testart, *On minimal pattern-containing inversion sequences* (`arXiv:2602.12130`).
All declarations use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `SeqColour`, `seqColourEquivBool`, `card_seqColour`: the two colours (`blue` and `red`).
- `ColouredInvSeq`, `uncolour`, `isEmpty_colouredInvSeq_of_lt`,
  `isEmpty_colouredInvSeq_of_two_mul_lt`: coloured inversion sequences `A_{n,m}`, together with the
  Section 5.1 example `colouredInvSeq_example_9_7` and non-example `colouredInvSeq_not_3_2`.
- `IsIncreasingTree`, `isIncreasingTree_graphOfParentMap`, `childrenFinset`,
  `children_eq_parent_preimage`, `IncreasingColouredTree`, `colour_last_eq_blue`: increasing trees
  on `SimpleGraph (Fin n)` and increasing coloured trees `B_{n,m}`.
- `colouredInvSeqEquivTree`, `fig_inv_tree_bijection_witness`: the explicit bijection
  `A_{n,m} ≃ B_{n+1,m+1}` and verification on Figure 3.
- `IncreasingTree`, `colouredInvSeq_diag_equiv_invSeq`, `increasingColouredTree_diag_equiv`,
  `invSeqEquivIncreasingTree`, `card_increasingTree`, `colouredInvSeq_max_len_iff`,
  `increasingColouredTree_max_len_iff`: the minimal-length diagonal bijection (Flajolet–Sedgewick)
  and maximal-length leaf/degree characterizations.

## Source correspondence

- `main.tex` (Section 5.1, ):
  - Lines 383–391: `SeqColour`, `ColouredInvSeq`, `uncolour`,
    `isEmpty_colouredInvSeq_of_lt`, `isEmpty_colouredInvSeq_of_two_mul_lt`,
    `colouredInvSeq_example_9_7`, `colouredInvSeq_not_3_2`.
  - Lines 492–501: `IsIncreasingTree`, `childrenFinset`, `IncreasingColouredTree`,
    `isEmpty_increasingColouredTree_of_lt`, `colour_last_eq_blue`.
  - Lines 502–578: `colouredInvSeqEquivTree`,
    `fig_inv_tree_bijection_witness`.
  - Lines 622–628: `IncreasingTree`, `colouredInvSeq_diag_equiv_invSeq`,
    `increasingColouredTree_diag_equiv`, `invSeqEquivIncreasingTree`, `card_increasingTree`,
    `colouredInvSeq_max_len_iff`, `increasingColouredTree_max_len_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_12130

/-! ### Value Colours and Coloured Inversion Sequences -/

/-- The two colours (blue and red) assigned to values in a coloured inversion sequence or to
vertices in an increasing coloured tree. -/
inductive SeqColour : Type
  | blue
  | red
  deriving DecidableEq, Repr

/-- Equivalence between `SeqColour` and `Bool` sending `blue` to `false` and `red` to `true`. -/
def seqColourEquivBool : SeqColour ≃ Bool where
  toFun
    | .blue => false
    | .red => true
  invFun
    | false => .blue
    | true => .red
  left_inv c := by cases c <;> rfl
  right_inv b := by cases b <;> rfl

/-- Evaluation of `seqColourEquivBool` on `.blue`. -/
@[simp] theorem seqColourEquivBool_blue : seqColourEquivBool .blue = false := by rfl

/-- Evaluation of `seqColourEquivBool` on `.red`. -/
@[simp] theorem seqColourEquivBool_red : seqColourEquivBool .red = true := by rfl

/-- Finite type instance for `SeqColour`. -/
instance instFintypeSeqColour : Fintype SeqColour :=
  Fintype.ofEquiv Bool seqColourEquivBool.symm

/-- There are exactly two colours in `SeqColour`. -/
@[simp] theorem card_seqColour : Fintype.card SeqColour = 2 := by
  rw [Fintype.card_congr seqColourEquivBool, Fintype.card_bool]

private lemma card_blue_add_card_red {n : ℕ} (c : Fin n → SeqColour) :
    (Finset.univ.filter fun v ↦ c v = .blue).card +
      (Finset.univ.filter fun v ↦ c v = .red).card = n := by
  have hdisj : Disjoint (Finset.univ.filter fun v ↦ c v = .blue)
      (Finset.univ.filter fun v ↦ c v = .red) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have hEq : SeqColour.blue = .red := h1.symm.trans h2
    cases hEq
  have hunion : (Finset.univ.filter fun v ↦ c v = .blue) ∪
      (Finset.univ.filter fun v ↦ c v = .red) = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases c v <;> simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

private lemma invSeq_getElem_le {n : ℕ} (σ : InvSeq n) (i : Fin n) :
    σ.1[i.1]'(by rw [σ.2.1]; exact i.2) ≤ i.1 :=
  (isInvSeq_def σ.1).mp σ.2.2 i.1 (by rw [σ.2.1]; exact i.2)

/-- A coloured inversion sequence `α ∈ A_{n,m}`: an inversion sequence `seq` of length `n`
together with a two-colouring of the values `{0, ..., n - 1}` having `m` blue values, `n - m`
red values, and each red value occurring at least twice in `seq`. -/
@[ext] structure ColouredInvSeq (n m : ℕ) : Type where
  /-- The underlying inversion sequence of length `n`. -/
  seq : InvSeq n
  /-- The colour assigned to each value in `Fin n`. -/
  colour : Fin n → SeqColour
  /-- There are exactly `m` blue values in `Fin n`. -/
  blue_card : (Finset.univ.filter fun v ↦ colour v = .blue).card = m
  /-- There are exactly `n - m` red values in `Fin n`. -/
  red_card : (Finset.univ.filter fun v ↦ colour v = .red).card = n - m
  /-- Every red value occurs at least twice in `seq`. -/
  red_mult : ∀ v : Fin n, colour v = .red →
    2 ≤ (Finset.univ.filter fun i : Fin n ↦
      seq.1[i.1]'(by rw [seq.2.1]; exact i.2) = v.1).card

/-- Forget the colouring of a coloured inversion sequence, returning its underlying `InvSeq n`. -/
def uncolour {n m : ℕ} (α : ColouredInvSeq n m) : InvSeq n :=
  α.seq

/-- Definitional unfolding of `uncolour`. -/
theorem uncolour_def (n m : ℕ) :
    (uncolour : ColouredInvSeq n m → InvSeq n) = ColouredInvSeq.seq := by rfl

/-- Applying `uncolour` returns the underlying `seq` field. -/
@[simp] theorem uncolour_apply {n m : ℕ} (α : ColouredInvSeq n m) : uncolour α = α.seq := by rfl

/-- Finite type instance on `ColouredInvSeq n m` via injection into
`InvSeq n × (Fin n → SeqColour)`. -/
noncomputable instance instFintypeColouredInvSeq (n m : ℕ) :
    Fintype (ColouredInvSeq n m) :=
  Fintype.ofInjective (fun α ↦ (α.seq, α.colour)) fun α₁ α₂ h ↦ by
    rcases Prod.ext_iff.mp h with ⟨hseq, hcol⟩
    exact ColouredInvSeq.ext hseq hcol

/-- For any `α : ColouredInvSeq n m`, the number of blue values `m` satisfies `m ≤ n`. -/
theorem ColouredInvSeq.le_length {n m : ℕ} (α : ColouredInvSeq n m) : m ≤ n := by
  have h := card_blue_add_card_red α.colour
  rw [α.blue_card] at h
  omega

private lemma pairwiseDisjoint_invSeq_preimage {n : ℕ} (σ : InvSeq n) :
    ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      (fun v : Fin n ↦ Finset.univ.filter fun i : Fin n ↦
        σ.1[i.1]'(by rw [σ.2.1]; exact i.2) = v.1) := by
  intro v₁ _ v₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro i h1 h2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  exact hne (Fin.ext (h1.symm.trans h2))

private lemma sum_card_invSeq_preimage {n : ℕ} (σ : InvSeq n) :
    ∑ v : Fin n, (Finset.univ.filter fun i : Fin n ↦
      σ.1[i.1]'(by rw [σ.2.1]; exact i.2) = v.1).card = n := by
  have hbi : (Finset.univ : Finset (Fin n)).biUnion
      (fun v : Fin n ↦ Finset.univ.filter fun i : Fin n ↦
        σ.1[i.1]'(by rw [σ.2.1]; exact i.2) = v.1) = Finset.univ := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
    have hlt := lt_of_le_of_lt (invSeq_getElem_le σ i) i.2
    exact ⟨⟨σ.1[i.1]'(by rw [σ.2.1]; exact i.2), hlt⟩, rfl⟩
  rw [← Finset.card_biUnion (pairwiseDisjoint_invSeq_preimage σ), hbi, Finset.card_univ,
    Fintype.card_fin]

/-- For any `α : ColouredInvSeq n m`, the sequence length satisfies `n ≤ 2 * m`. -/
theorem ColouredInvSeq.length_le_two_mul {n m : ℕ} (α : ColouredInvSeq n m) : n ≤ 2 * m := by
  let R := Finset.univ.filter fun v : Fin n ↦ α.colour v = .red
  let occ : Fin n → Finset (Fin n) := fun v ↦
    Finset.univ.filter fun i : Fin n ↦ α.seq.1[i.1]'(by rw [α.seq.2.1]; exact i.2) = v.1
  have hsub : ∑ v ∈ R, 2 ≤ ∑ v ∈ R, (occ v).card :=
    Finset.sum_le_sum fun v hv ↦ α.red_mult v (Finset.mem_filter.mp hv).2
  have hle_univ : ∑ v ∈ R, (occ v).card ≤ ∑ v : Fin n, (occ v).card :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ R)
  rw [Finset.sum_const, smul_eq_mul, α.red_card] at hsub
  rw [sum_card_invSeq_preimage α.seq] at hle_univ
  have hm := α.le_length
  omega

/-- `ColouredInvSeq n m` is empty whenever `n < m`. -/
theorem isEmpty_colouredInvSeq_of_lt {n m : ℕ} (h : n < m) : IsEmpty (ColouredInvSeq n m) :=
  ⟨fun α ↦ absurd α.le_length (Nat.not_le.mpr h)⟩

/-- `ColouredInvSeq n m` is empty whenever `2 * m < n`. -/
theorem isEmpty_colouredInvSeq_of_two_mul_lt {n m : ℕ} (h : 2 * m < n) :
    IsEmpty (ColouredInvSeq n m) :=
  ⟨fun α ↦ absurd α.length_le_two_mul (Nat.not_le.mpr h)⟩

/-- The coloured inversion sequence `0 0 1 3 2 3 1 6 1` of length `9` with `7` blue values and
red values `{1, 3}` belongs to `A_{9,7}`. -/
def colouredInvSeq_example_9_7 : ColouredInvSeq 9 7 where
  seq := ⟨[0, 0, 1, 3, 2, 3, 1, 6, 1], rfl, by decide⟩
  colour v := if v.1 = 1 ∨ v.1 = 3 then .red else .blue
  blue_card := by decide
  red_card := by decide
  red_mult v hv := by
    fin_cases v <;> first | exact absurd hv (by decide) | decide

/-- The underlying sequence of `colouredInvSeq_example_9_7` is `[0, 0, 1, 3, 2, 3, 1, 6, 1]`. -/
theorem colouredInvSeq_example_9_7_seq :
    colouredInvSeq_example_9_7.seq.1 = [0, 0, 1, 3, 2, 3, 1, 6, 1] := by rfl

/-- In `colouredInvSeq_example_9_7`, a value is red if and only if it equals `1` or `3`. -/
theorem colouredInvSeq_example_9_7_colour (v : Fin 9) :
    colouredInvSeq_example_9_7.colour v = if v.1 = 1 ∨ v.1 = 3 then .red else .blue := by rfl

/-- Non-example for `A_{3,2}`: no `α : ColouredInvSeq 3 2` can have underlying sequence
`[0, 1, 2]` and `colour 0 = .red`, because `0` appears only once. -/
theorem colouredInvSeq_not_3_2 :
    ¬ ∃ α : ColouredInvSeq 3 2, α.seq.1 = [0, 1, 2] ∧ α.colour 0 = .red := by
  rintro ⟨α, hseq, hcol⟩
  have hmult := α.red_mult 0 hcol
  have hsub : (Finset.univ.filter fun i : Fin 3 ↦
      α.seq.1[i.1]'(by rw [α.seq.2.1]; exact i.2) = (0 : Fin 3).1) ⊆ {0} := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero] at hi
    fin_cases i
    · exact Finset.mem_singleton_self 0
    · exfalso; simp [hseq] at hi
    · exfalso; simp [hseq] at hi
  have hcard := Finset.card_le_card hsub
  simp only [Finset.card_singleton] at hcard
  omega

/-! ### Increasing Coloured Trees -/

/-- A simple graph `T` on `Fin n` (`0 < n`) is an *increasing tree* (rooted at `0`) if `T` is
a tree and every non-root vertex `v ≠ 0` has a strictly smaller parent `hT.rootParent 0 v < v`. -/
def IsIncreasingTree {n : ℕ} (hn : 0 < n) (T : SimpleGraph (Fin n)) : Prop :=
  ∃ hT : T.IsTree, ∀ v : Fin n, v ≠ ⟨0, hn⟩ → hT.rootParent ⟨0, hn⟩ v < v

/-- Definitional unfolding of `IsIncreasingTree`. -/
theorem isIncreasingTree_def {n : ℕ} (hn : 0 < n) (T : SimpleGraph (Fin n)) :
    IsIncreasingTree hn T ↔
      ∃ hT : T.IsTree, ∀ v : Fin n, v ≠ ⟨0, hn⟩ → hT.rootParent ⟨0, hn⟩ v < v :=
  Iff.rfl

/-- An increasing tree is a tree. -/
theorem IsIncreasingTree.isTree {n : ℕ} {hn : 0 < n} {T : SimpleGraph (Fin n)}
    (h : IsIncreasingTree hn T) : T.IsTree :=
  h.1

/-- In an increasing tree, every non-root vertex has a strictly smaller parent. -/
theorem IsIncreasingTree.rootParent_lt {n : ℕ} {hn : 0 < n} {T : SimpleGraph (Fin n)}
    (h : IsIncreasingTree hn T) {v : Fin n} (hv : v ≠ ⟨0, hn⟩) :
    h.isTree.rootParent ⟨0, hn⟩ v < v :=
  h.2 v hv

private lemma iterate_parent_eq_root_of_lt {n : ℕ} (hn : 0 < n) (p : Fin n → Fin n)
    (hp_lt : ∀ v : Fin n, v ≠ ⟨0, hn⟩ → p v < v) :
    ∀ v : Fin n, ∃ k : ℕ, p^[k] v = ⟨0, hn⟩ := by
  have hbound : ∀ m : ℕ, ∀ v : Fin n, v.1 ≤ m → ∃ k : ℕ, p^[k] v = ⟨0, hn⟩ := by
    intro m
    induction m with
    | zero =>
      intro v hv
      exact ⟨0, Fin.ext (by dsimp; omega)⟩
    | succ m ih =>
      intro v hv
      by_cases hv0 : v = ⟨0, hn⟩
      · exact ⟨0, hv0⟩
      · have hlt : (p v).1 < v.1 := hp_lt v hv0
        obtain ⟨k, hk⟩ := ih (p v) (by omega)
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  exact fun v ↦ hbound v.1 v le_rfl

/-- A parent map `p : Fin n → Fin n` fixing `0` and strictly decreasing on non-zero vertices
induces a tree `SimpleGraph.graphOfParentMap p`. -/
theorem isTree_graphOfParentMap_of_lt {n : ℕ} (hn : 0 < n) (p : Fin n → Fin n)
    (hp0 : p ⟨0, hn⟩ = ⟨0, hn⟩) (hp_lt : ∀ v : Fin n, v ≠ ⟨0, hn⟩ → p v < v) :
    (SimpleGraph.graphOfParentMap p).IsTree :=
  SimpleGraph.isTree_graphOfParentMap hp0 (iterate_parent_eq_root_of_lt hn p hp_lt)

/-- For a strictly decreasing parent map `p` fixing `0`, the rooted tree parent map of
`SimpleGraph.graphOfParentMap p` at `0` recovers `p`. -/
theorem rootParent_graphOfParentMap_of_lt {n : ℕ} (hn : 0 < n) (p : Fin n → Fin n)
    (hp0 : p ⟨0, hn⟩ = ⟨0, hn⟩) (hp_lt : ∀ v : Fin n, v ≠ ⟨0, hn⟩ → p v < v)
    (hT : (SimpleGraph.graphOfParentMap p).IsTree) :
    hT.rootParent ⟨0, hn⟩ = p := by
  let p' : {q : Fin n → Fin n // q ⟨0, hn⟩ = ⟨0, hn⟩ ∧ ∀ v, ∃ k, q^[k] v = ⟨0, hn⟩} :=
    ⟨p, hp0, iterate_parent_eq_root_of_lt hn p hp_lt⟩
  exact congrArg Subtype.val
    ((SimpleGraph.rootedTreeEquivParentMap (⟨0, hn⟩ : Fin n)).right_inv p')

/-- A parent map `p : Fin n → Fin n` fixing `0` and strictly decreasing on non-zero vertices
induces an increasing tree `SimpleGraph.graphOfParentMap p`. -/
theorem isIncreasingTree_graphOfParentMap {n : ℕ} (hn : 0 < n) (p : Fin n → Fin n)
    (hp0 : p ⟨0, hn⟩ = ⟨0, hn⟩) (hp_lt : ∀ v : Fin n, v ≠ ⟨0, hn⟩ → p v < v) :
    IsIncreasingTree hn (SimpleGraph.graphOfParentMap p) := by
  refine ⟨isTree_graphOfParentMap_of_lt hn p hp0 hp_lt, fun v hv ↦ ?_⟩
  rw [rootParent_graphOfParentMap_of_lt hn p hp0 hp_lt]
  exact hp_lt v hv

/-- The finset of children of vertex `v` in an increasing tree `T`: neighbors `w` with `v < w`. -/
noncomputable def childrenFinset {n : ℕ} (T : SimpleGraph (Fin n)) (v : Fin n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun w ↦ T.Adj v w ∧ v < w

/-- Membership characterization for `childrenFinset`. -/
@[simp] theorem mem_childrenFinset_iff {n : ℕ} (T : SimpleGraph (Fin n)) (v w : Fin n) :
    w ∈ childrenFinset T v ↔ T.Adj v w ∧ v < w := by
  classical
  simp [childrenFinset]

/-- The maximum vertex `Fin.last n` has no children in any graph on `Fin (n + 1)`. -/
@[simp] theorem childrenFinset_last_eq_empty {n : ℕ} (T : SimpleGraph (Fin (n + 1))) :
    childrenFinset T (Fin.last n) = ∅ := by
  ext w
  simp only [mem_childrenFinset_iff, Finset.notMem_empty, iff_false, not_and]
  intro _ hlt
  have h1 : (Fin.last n).1 = n := Fin.val_last n
  have h2 : w.1 < n + 1 := w.2
  change (Fin.last n).1 < w.1 at hlt
  omega

/-- Under `IsIncreasingTree`, `w` lies in `childrenFinset T v` if and only if `w ≠ 0` and the
parent of `w` is `v`. -/
theorem mem_childrenFinset_iff_rootParent {n : ℕ} {hn : 0 < n} {T : SimpleGraph (Fin n)}
    (h : IsIncreasingTree hn T) (hT : T.IsTree) (v w : Fin n) :
    w ∈ childrenFinset T v ↔ w ≠ ⟨0, hn⟩ ∧ hT.rootParent ⟨0, hn⟩ w = v := by
  rw [mem_childrenFinset_iff, hT.adj_iff_rootParent ⟨0, hn⟩ v w]
  constructor
  · rintro ⟨⟨hne, hpar | hpar⟩, hlt⟩
    · exfalso
      by_cases hv0 : v = ⟨0, hn⟩
      · subst hv0
        rw [hT.rootParent_self] at hpar
        exact hne hpar
      · have hlt_p : hT.rootParent ⟨0, hn⟩ v < v := h.rootParent_lt hv0
        rw [hpar] at hlt_p
        exact absurd (lt_trans hlt hlt_p) (lt_irrefl v)
    · refine ⟨fun hw0 ↦ ?_, hpar⟩
      subst hw0
      change v.1 < 0 at hlt
      omega
  · rintro ⟨hw0, rfl⟩
    have hlt : hT.rootParent ⟨0, hn⟩ w < w := h.rootParent_lt hw0
    exact ⟨⟨ne_of_lt hlt, Or.inr rfl⟩, hlt⟩

/-- In an increasing tree, `childrenFinset T v` equals the preimage of `v` among non-root vertices
under the parent map `hT.rootParent ⟨0, hn⟩`. -/
theorem children_eq_parent_preimage {n : ℕ} {hn : 0 < n} {T : SimpleGraph (Fin n)}
    (h : IsIncreasingTree hn T) (hT : T.IsTree) (v : Fin n) :
    childrenFinset T v =
      Finset.univ.filter fun w ↦ w ≠ ⟨0, hn⟩ ∧ hT.rootParent ⟨0, hn⟩ w = v := by
  ext w
  rw [mem_childrenFinset_iff_rootParent h hT v w, Finset.mem_filter]
  simp [Finset.mem_univ]

private lemma pairwiseDisjoint_childrenFinset {n : ℕ} {hn : 0 < n} {T : SimpleGraph (Fin n)}
    (h : IsIncreasingTree hn T) :
    ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint (childrenFinset T) := by
  intro v₁ _ v₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro w h1 h2
  rw [mem_childrenFinset_iff_rootParent h h.isTree v₁ w] at h1
  rw [mem_childrenFinset_iff_rootParent h h.isTree v₂ w] at h2
  exact hne (h1.2.symm.trans h2.2)

private lemma sum_card_childrenFinset {n : ℕ} {hn : 0 < n} {T : SimpleGraph (Fin n)}
    (h : IsIncreasingTree hn T) :
    ∑ v : Fin n, (childrenFinset T v).card = n - 1 := by
  have hbi : (Finset.univ : Finset (Fin n)).biUnion (childrenFinset T) =
      Finset.univ.erase ⟨0, hn⟩ := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨v, hv⟩
      exact ⟨(mem_childrenFinset_iff_rootParent h h.isTree v w).mp hv |>.1, trivial⟩
    · rintro ⟨hw0, _⟩
      exact ⟨h.isTree.rootParent ⟨0, hn⟩ w,
        (mem_childrenFinset_iff_rootParent h h.isTree _ w).mpr ⟨hw0, rfl⟩⟩
  rw [← Finset.card_biUnion (pairwiseDisjoint_childrenFinset h), hbi,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- An increasing coloured tree `τ ∈ B_{n,m}`: an increasing tree on `Fin n` (`n ≥ 1`) with `m`
blue vertices (`m ≥ 1`), `n - m` red vertices, and at least two children at every red vertex. -/
@[ext] structure IncreasingColouredTree (n m : ℕ) : Type where
  /-- Positivity of the number of vertices `n`. -/
  pos_n : 0 < n
  /-- Positivity of the number of blue vertices `m`. -/
  pos_m : 0 < m
  /-- The underlying tree on `Fin n`. -/
  tree : SimpleGraph (Fin n)
  /-- Witness that `tree` is an increasing tree rooted at `0`. -/
  isIncreasing : IsIncreasingTree pos_n tree
  /-- The colour assigned to each vertex in `Fin n`. -/
  colour : Fin n → SeqColour
  /-- There are exactly `m` blue vertices in `Fin n`. -/
  blue_card : (Finset.univ.filter fun v ↦ colour v = .blue).card = m
  /-- There are exactly `n - m` red vertices in `Fin n`. -/
  red_card : (Finset.univ.filter fun v ↦ colour v = .red).card = n - m
  /-- Every red vertex has at least two children. -/
  red_children : ∀ v : Fin n, colour v = .red → 2 ≤ (childrenFinset tree v).card

/-- Finite type instance on `IncreasingColouredTree n m` via injection into
`(Fin n → Fin n) × (Fin n → SeqColour)`. -/
noncomputable instance instFintypeIncreasingColouredTree (n m : ℕ) :
    Fintype (IncreasingColouredTree n m) :=
  Fintype.ofInjective
    (fun τ ↦ (τ.isIncreasing.isTree.rootParent ⟨0, τ.pos_n⟩, τ.colour))
    fun τ₁ τ₂ h ↦ by
      rcases Prod.ext_iff.mp h with ⟨hpar, hcol⟩
      have hpar' : τ₁.isIncreasing.isTree.rootParent ⟨0, τ₁.pos_n⟩ =
          τ₂.isIncreasing.isTree.rootParent ⟨0, τ₂.pos_n⟩ := hpar
      refine IncreasingColouredTree.ext ?_ hcol
      ext u v
      rw [τ₁.isIncreasing.isTree.adj_iff_rootParent ⟨0, τ₁.pos_n⟩ u v,
        τ₂.isIncreasing.isTree.adj_iff_rootParent ⟨0, τ₂.pos_n⟩ u v, hpar']

/-- For any `τ : IncreasingColouredTree n m`, the number of blue nodes `m` satisfies `m ≤ n`. -/
theorem IncreasingColouredTree.le_length {n m : ℕ} (τ : IncreasingColouredTree n m) : m ≤ n := by
  have h := card_blue_add_card_red τ.colour
  rw [τ.blue_card] at h
  omega

/-- `IncreasingColouredTree n m` is empty whenever `n < m`. -/
theorem isEmpty_increasingColouredTree_of_lt {n m : ℕ} (h : n < m) :
    IsEmpty (IncreasingColouredTree n m) :=
  ⟨fun τ ↦ absurd τ.le_length (Nat.not_le.mpr h)⟩

/-- `IncreasingColouredTree n m` is empty whenever `2 * m ≤ n`. -/
theorem isEmpty_increasingColouredTree_of_two_mul_le {n m : ℕ} (h : 2 * m ≤ n) :
    IsEmpty (IncreasingColouredTree n m) := by
  refine ⟨fun τ ↦ ?_⟩
  let R := Finset.univ.filter fun v : Fin n ↦ τ.colour v = .red
  have hsub : ∑ v ∈ R, 2 ≤ ∑ v ∈ R, (childrenFinset τ.tree v).card :=
    Finset.sum_le_sum fun v hv ↦ τ.red_children v (Finset.mem_filter.mp hv).2
  have hle_univ : ∑ v ∈ R, (childrenFinset τ.tree v).card ≤
      ∑ v : Fin n, (childrenFinset τ.tree v).card :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ R)
  rw [Finset.sum_const, smul_eq_mul, τ.red_card] at hsub
  rw [sum_card_childrenFinset τ.isIncreasing] at hle_univ
  have hm := τ.le_length
  have hpm := τ.pos_m
  omega

/-- The maximum-label vertex `n - 1` of any `τ : IncreasingColouredTree n m` has no children and is
therefore always blue. -/
theorem colour_last_eq_blue {n m : ℕ} (τ : IncreasingColouredTree n m) :
    τ.colour ⟨n - 1, Nat.sub_lt τ.pos_n zero_lt_one⟩ = .blue := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt τ.pos_n zero_lt_one⟩
  have hch : childrenFinset τ.tree last = ∅ := by
    ext w
    simp only [mem_childrenFinset_iff, Finset.notMem_empty, iff_false, not_and]
    intro _ hlt
    have hw : w.1 < n := w.2
    change n - 1 < w.1 at hlt
    omega
  cases hc : τ.colour last
  · rfl
  · have h2 := τ.red_children last hc
    rw [hch, Finset.card_empty] at h2
    omega

/-- Specialization of `colour_last_eq_blue` to `Fin.last n` in `IncreasingColouredTree (n + 1) m`.
-/
theorem colour_finLast_eq_blue {n m : ℕ} (τ : IncreasingColouredTree (n + 1) m) :
    τ.colour (Fin.last n) = .blue := by
  have h := colour_last_eq_blue τ
  have heq : (⟨n + 1 - 1, Nat.sub_lt τ.pos_n zero_lt_one⟩ : Fin (n + 1)) = Fin.last n :=
    Fin.ext rfl
  rwa [heq] at h

/-! ### Bijection `φ : A_{n,m} ≃ B_{n+1,m+1}` and Figure 3 -/

private def invSeqParent {n : ℕ} (σ : InvSeq n) (w : Fin (n + 1)) : Fin (n + 1) :=
  if hw : w.1 = 0 then 0
  else ⟨σ.1[w.1 - 1]'(by rw [σ.2.1]; omega), by
    have hle := invSeq_getElem_le σ ⟨w.1 - 1, by omega⟩
    dsimp only at hle
    omega⟩

private lemma invSeqParent_zero {n : ℕ} (σ : InvSeq n) :
    invSeqParent σ 0 = 0 := by
  simp [invSeqParent]

private lemma invSeqParent_succ {n : ℕ} (σ : InvSeq n) (i : Fin n) :
    invSeqParent σ i.succ =
      ⟨σ.1[i.1]'(by rw [σ.2.1]; exact i.2),
        lt_trans (lt_of_le_of_lt (invSeq_getElem_le σ i) i.2) (Nat.lt_succ_self n)⟩ := by
  simp [invSeqParent]

private lemma invSeqParent_lt {n : ℕ} (σ : InvSeq n) {w : Fin (n + 1)} (hw : w ≠ 0) :
    invSeqParent σ w < w := by
  have hw0 : w.1 ≠ 0 := fun h ↦ hw (Fin.ext (by simp [h]))
  rw [Fin.lt_def]
  dsimp only [invSeqParent]
  split_ifs with hz
  · exact absurd hz hw0
  · have hle := invSeq_getElem_le σ ⟨w.1 - 1, by omega⟩
    exact Nat.lt_of_le_of_lt hle (Nat.sub_lt (Nat.pos_of_ne_zero hw0) zero_lt_one)

private def extendColourBlue {n : ℕ} (c : Fin n → SeqColour) (w : Fin (n + 1)) : SeqColour :=
  if hw : w.1 < n then c ⟨w.1, hw⟩ else .blue

private lemma extendColourBlue_castSucc {n : ℕ} (c : Fin n → SeqColour) (v : Fin n) :
    extendColourBlue c v.castSucc = c v := by
  simp [extendColourBlue, v.2]

private lemma extendColourBlue_last {n : ℕ} (c : Fin n → SeqColour) :
    extendColourBlue c (Fin.last n) = .blue := by
  simp [extendColourBlue]

private lemma card_filter_blue_of_last_blue {n : ℕ} (c : Fin (n + 1) → SeqColour)
    (hc : c (Fin.last n) = .blue) :
    (Finset.univ.filter fun w : Fin (n + 1) ↦ c w = .blue).card =
      (Finset.univ.filter fun v : Fin n ↦ c v.castSucc = .blue).card + 1 := by
  have heq : (Finset.univ.filter fun w : Fin (n + 1) ↦ c w = .blue) =
      insert (Fin.last n)
        ((Finset.univ.filter fun v : Fin n ↦ c v.castSucc = .blue).image Fin.castSucc) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hw
      by_cases hlast : w = Fin.last n
      · exact Or.inl hlast
      · right
        have hlt : w.1 < n := by
          have hw_le : w.1 ≤ n := Nat.le_of_lt_succ w.2
          have hne : w.1 ≠ n := fun h ↦ hlast (Fin.ext (by simp [h]))
          omega
        exact ⟨⟨w.1, hlt⟩, hw, Fin.ext rfl⟩
    · rintro (rfl | ⟨v, hv, rfl⟩)
      · exact hc
      · exact hv
  have hnot : Fin.last n ∉
      (Finset.univ.filter fun v : Fin n ↦ c v.castSucc = .blue).image Fin.castSucc := by
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
    intro v _ heq_v
    have hval := congrArg Fin.val heq_v
    simp only [Fin.val_castSucc, Fin.val_last] at hval
    omega
  rw [heq, Finset.card_insert_of_notMem hnot,
    Finset.card_image_of_injective _ (Fin.castSucc_injective n)]

private lemma card_filter_red_of_last_blue {n : ℕ} (c : Fin (n + 1) → SeqColour)
    (hc : c (Fin.last n) = .blue) :
    (Finset.univ.filter fun w : Fin (n + 1) ↦ c w = .red).card =
      (Finset.univ.filter fun v : Fin n ↦ c v.castSucc = .red).card := by
  have heq : (Finset.univ.filter fun w : Fin (n + 1) ↦ c w = .red) =
      (Finset.univ.filter fun v : Fin n ↦ c v.castSucc = .red).image Fin.castSucc := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hw
      have hne : w ≠ Fin.last n := fun h ↦ by
        subst h
        have : SeqColour.blue = .red := hc.symm.trans hw
        cases this
      have hlt : w.1 < n := by
        have hw_le : w.1 ≤ n := Nat.le_of_lt_succ w.2
        have hne' : w.1 ≠ n := fun h ↦ hne (Fin.ext (by simp [h]))
        omega
      exact ⟨⟨w.1, hlt⟩, hw, Fin.ext rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact hv
  rw [heq, Finset.card_image_of_injective _ (Fin.castSucc_injective n)]

private lemma childrenFinset_graphOfParentMap_invSeqParent {n : ℕ} (σ : InvSeq n) (v : Fin n) :
    childrenFinset (SimpleGraph.graphOfParentMap (invSeqParent σ)) v.castSucc =
      (Finset.univ.filter fun i : Fin n ↦
        σ.1[i.1]'(by rw [σ.2.1]; exact i.2) = v.1).image Fin.succ := by
  have hp0 : invSeqParent σ ⟨0, Nat.succ_pos n⟩ = ⟨0, Nat.succ_pos n⟩ := invSeqParent_zero σ
  have hp_lt : ∀ w : Fin (n + 1), w ≠ ⟨0, Nat.succ_pos n⟩ →
      invSeqParent σ w < w := fun w hw ↦ invSeqParent_lt σ hw
  have hinc := isIncreasingTree_graphOfParentMap (Nat.succ_pos n) (invSeqParent σ) hp0 hp_lt
  have hroot := rootParent_graphOfParentMap_of_lt (Nat.succ_pos n) (invSeqParent σ)
    hp0 hp_lt hinc.isTree
  rw [children_eq_parent_preimage hinc hinc.isTree v.castSucc, hroot]
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨hw0, hpar⟩
    have hw_ne : w.1 ≠ 0 := fun h ↦ hw0 (Fin.ext (by simp [h]))
    let i : Fin n := ⟨w.1 - 1, by omega⟩
    have hi_succ : i.succ = w := Fin.ext (by simp [i]; omega)
    refine ⟨i, ?_, hi_succ⟩
    rw [← hi_succ, invSeqParent_succ] at hpar
    exact congrArg Fin.val hpar
  · rintro ⟨i, hi, rfl⟩
    refine ⟨Fin.succ_ne_zero i, ?_⟩
    rw [invSeqParent_succ]
    exact Fin.ext (by simpa using hi)

private def phiToTree {n m : ℕ} (α : ColouredInvSeq n m) :
    IncreasingColouredTree (n + 1) (m + 1) where
  pos_n := Nat.succ_pos n
  pos_m := Nat.succ_pos m
  tree := SimpleGraph.graphOfParentMap (invSeqParent α.seq)
  isIncreasing := isIncreasingTree_graphOfParentMap (Nat.succ_pos n) (invSeqParent α.seq)
    (invSeqParent_zero α.seq) (fun _ hw ↦ invSeqParent_lt α.seq hw)
  colour := extendColourBlue α.colour
  blue_card := by
    rw [card_filter_blue_of_last_blue _ (extendColourBlue_last α.colour)]
    simp only [extendColourBlue_castSucc]
    rw [α.blue_card]
  red_card := by
    rw [card_filter_red_of_last_blue _ (extendColourBlue_last α.colour)]
    simp only [extendColourBlue_castSucc]
    rw [α.red_card]
    omega
  red_children w hw := by
    have hne : w ≠ Fin.last n := fun h ↦ by
      subst h
      rw [extendColourBlue_last] at hw
      cases hw
    have hw_lt : w.1 < n := by
      have hw_le : w.1 ≤ n := Nat.le_of_lt_succ w.2
      have hne' : w.1 ≠ n := fun h ↦ hne (Fin.ext (by simp [h]))
      omega
    let v : Fin n := ⟨w.1, hw_lt⟩
    have hv_eq : v.castSucc = w := Fin.ext rfl
    rw [← hv_eq, extendColourBlue_castSucc] at hw
    rw [← hv_eq, childrenFinset_graphOfParentMap_invSeqParent,
      Finset.card_image_of_injective _ (Fin.succ_injective n)]
    exact α.red_mult v hw

private noncomputable def treeToInvSeq {n m : ℕ} (τ : IncreasingColouredTree (n + 1) (m + 1)) :
    ColouredInvSeq n m where
  seq := ⟨List.ofFn fun i : Fin n ↦ (τ.isIncreasing.isTree.rootParent 0 i.succ).1,
    by simp, (isInvSeq_def _).mpr fun i hi ↦ by
      simp only [List.length_ofFn] at hi
      simp only [List.getElem_ofFn]
      have hlt := τ.isIncreasing.rootParent_lt (v := (⟨i, hi⟩ : Fin n).succ) (Fin.succ_ne_zero _)
      have h0 : (⟨0, τ.pos_n⟩ : Fin (n + 1)) = 0 := rfl
      rw [h0, Fin.lt_def, Fin.val_succ] at hlt
      exact Nat.le_of_lt_succ hlt⟩
  colour v := τ.colour v.castSucc
  blue_card := by
    have hb := card_filter_blue_of_last_blue τ.colour (colour_finLast_eq_blue τ)
    rw [τ.blue_card] at hb
    omega
  red_card := by
    have hr := card_filter_red_of_last_blue τ.colour (colour_finLast_eq_blue τ)
    rw [τ.red_card] at hr
    omega
  red_mult v hv := by
    have hch := children_eq_parent_preimage τ.isIncreasing τ.isIncreasing.isTree v.castSucc
    have himg : childrenFinset τ.tree v.castSucc =
        (Finset.univ.filter fun i : Fin n ↦
          (τ.isIncreasing.isTree.rootParent 0 i.succ).1 = v.1).image Fin.succ := by
      rw [hch]
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hw0, hpar⟩
        have hw_ne : w.1 ≠ 0 := fun h ↦ hw0 (Fin.ext (by simp [h]))
        let i : Fin n := ⟨w.1 - 1, by omega⟩
        have hi_succ : i.succ = w := Fin.ext (by simp [i]; omega)
        refine ⟨i, ?_, hi_succ⟩
        rw [hi_succ]
        exact congrArg Fin.val hpar
      · rintro ⟨i, hi, rfl⟩
        refine ⟨Fin.succ_ne_zero i, Fin.ext ?_⟩
        simpa using hi
    have hmult := τ.red_children v.castSucc hv
    rw [himg, Finset.card_image_of_injective _ (Fin.succ_injective n)] at hmult
    simpa [List.getElem_ofFn] using hmult

/-- Bijection `φ : A_{n,m} ≃ B_{n+1,m+1}` sending a coloured inversion sequence `α` to the
increasing coloured tree whose root is `0` and where the children of `v` are the 1-indexed
positions of `v` in `α`, with `n` coloured blue. -/
noncomputable def colouredInvSeqEquivTree (n m : ℕ) :
    ColouredInvSeq n m ≃ IncreasingColouredTree (n + 1) (m + 1) where
  toFun := phiToTree
  invFun := treeToInvSeq
  left_inv α := by
    ext1
    · ext1
      apply List.ext_getElem
      · simp [treeToInvSeq, α.seq.2.1]
      · intro i hi1 hi2
        have hi : i < n := by
          simp only [treeToInvSeq, List.length_ofFn] at hi1
          exact hi1
        have hget : ((treeToInvSeq (phiToTree α)).seq.1)[i]'hi1 =
            ((phiToTree α).isIncreasing.isTree.rootParent 0 (⟨i, hi⟩ : Fin n).succ).1 := by
          simp [treeToInvSeq]
        rw [hget]
        have hroot :
            (phiToTree α).isIncreasing.isTree.rootParent ⟨0, Nat.succ_pos n⟩ =
              invSeqParent α.seq :=
          rootParent_graphOfParentMap_of_lt (Nat.succ_pos n) (invSeqParent α.seq)
            (invSeqParent_zero α.seq) (fun _ hw ↦ invSeqParent_lt α.seq hw)
            (phiToTree α).isIncreasing.isTree
        change ((phiToTree α).isIncreasing.isTree.rootParent ⟨0, Nat.succ_pos n⟩
          (⟨i, hi⟩ : Fin n).succ).1 = α.seq.1[i]'hi2
        rw [hroot, invSeqParent_succ]
    · funext v
      exact extendColourBlue_castSucc α.colour v
  right_inv τ := by
    refine IncreasingColouredTree.ext ?_ (funext fun w ↦ ?_)
    · have hT := τ.isIncreasing.isTree
      have hpar : invSeqParent (treeToInvSeq τ).seq = hT.rootParent 0 := by
        funext w
        by_cases hw0 : w = 0
        · subst hw0
          rw [invSeqParent_zero, hT.rootParent_self]
        · have hw_ne : w.1 ≠ 0 := fun h ↦ hw0 (Fin.ext (by simp [h]))
          let i : Fin n := ⟨w.1 - 1, by omega⟩
          have hi_succ : i.succ = w := Fin.ext (by simp [i]; omega)
          rw [← hi_succ, invSeqParent_succ]
          exact Fin.ext (by simp [treeToInvSeq])
      change SimpleGraph.graphOfParentMap (invSeqParent (treeToInvSeq τ).seq) = τ.tree
      rw [hpar]
      ext u v
      exact (hT.adj_iff_rootParent 0 u v).symm
    · by_cases hlast : w = Fin.last n
      · subst hlast
        change extendColourBlue (treeToInvSeq τ).colour (Fin.last n) = τ.colour (Fin.last n)
        rw [extendColourBlue_last, colour_finLast_eq_blue τ]
      · have hw_lt : w.1 < n := by
          have hw_le : w.1 ≤ n := Nat.le_of_lt_succ w.2
          have hne : w.1 ≠ n := fun h ↦ hlast (Fin.ext (by simp [h]))
          omega
        let v : Fin n := ⟨w.1, hw_lt⟩
        have hv_eq : v.castSucc = w := Fin.ext rfl
        rw [← hv_eq]
        change extendColourBlue (treeToInvSeq τ).colour v.castSucc = τ.colour v.castSucc
        rw [extendColourBlue_castSucc]
        rfl

/-- Evaluation of the colouring of `colouredInvSeqEquivTree n m α` at `v.castSucc`. -/
@[simp] theorem colouredInvSeqEquivTree_apply_colour_castSucc (n m : ℕ)
    (α : ColouredInvSeq n m) (v : Fin n) :
    (colouredInvSeqEquivTree n m α).colour v.castSucc = α.colour v :=
  extendColourBlue_castSucc α.colour v

/-- The maximum vertex `Fin.last n` is blue in `colouredInvSeqEquivTree n m α`. -/
@[simp] theorem colouredInvSeqEquivTree_apply_colour_last (n m : ℕ)
    (α : ColouredInvSeq n m) :
    (colouredInvSeqEquivTree n m α).colour (Fin.last n) = .blue :=
  extendColourBlue_last α.colour

/-- The parent of `i.succ` in `colouredInvSeqEquivTree n m α` has label `α.seq[i]`. -/
theorem colouredInvSeqEquivTree_apply_rootParent_succ (n m : ℕ) (α : ColouredInvSeq n m)
    (hT : (colouredInvSeqEquivTree n m α).tree.IsTree) (i : Fin n) :
    (hT.rootParent 0 i.succ).1 = α.seq.1[i.1]'(by rw [α.seq.2.1]; exact i.2) := by
  have hT' : (SimpleGraph.graphOfParentMap (invSeqParent α.seq)).IsTree := hT
  have hroot := rootParent_graphOfParentMap_of_lt (Nat.succ_pos n) (invSeqParent α.seq)
    (invSeqParent_zero α.seq) (fun _ hw ↦ invSeqParent_lt α.seq hw) hT'
  have h0 : (0 : Fin (n + 1)) = ⟨0, Nat.succ_pos n⟩ := rfl
  change (hT'.rootParent ⟨0, Nat.succ_pos n⟩ i.succ).1 = _
  rw [hroot, invSeqParent_succ]

/-- The children of `v.castSucc` in `colouredInvSeqEquivTree n m α` are the `Fin.succ` images of
positions `i` where `α.seq[i] = v`. -/
theorem colouredInvSeqEquivTree_apply_children_castSucc (n m : ℕ) (α : ColouredInvSeq n m)
    (v : Fin n) :
    childrenFinset (colouredInvSeqEquivTree n m α).tree v.castSucc =
      (Finset.univ.filter fun i : Fin n ↦
        α.seq.1[i.1]'(by rw [α.seq.2.1]; exact i.2) = v.1).image Fin.succ :=
  childrenFinset_graphOfParentMap_invSeqParent α.seq v

/-- The inverse map `(colouredInvSeqEquivTree n m).symm τ` has `i`-th entry equal to the parent
of `i.succ` in `τ`. -/
theorem colouredInvSeqEquivTree_symm_apply_seq_getElem (n m : ℕ)
    (τ : IncreasingColouredTree (n + 1) (m + 1)) (i : Fin n) :
    ((colouredInvSeqEquivTree n m).symm τ).seq.1[i.1]'(by
        rw [((colouredInvSeqEquivTree n m).symm τ).seq.2.1]; exact i.2) =
      (τ.isIncreasing.isTree.rootParent 0 i.succ).1 := by
  simp [colouredInvSeqEquivTree, treeToInvSeq]

/-- The inverse map `(colouredInvSeqEquivTree n m).symm τ` assigns to `v` the colour of
`v.castSucc` in `τ`. -/
@[simp] theorem colouredInvSeqEquivTree_symm_apply_colour (n m : ℕ)
    (τ : IncreasingColouredTree (n + 1) (m + 1)) (v : Fin n) :
    ((colouredInvSeqEquivTree n m).symm τ).colour v = τ.colour v.castSucc := by rfl

/-- Explicit witness for `colouredInvSeqEquivTree`: applying it to `σ = [0, 1, 1, 3, 1, 5, 3, 5]`
(`n = 8, m = 6`, red values `{1, 3}`) yields the increasing coloured tree on `Fin 9` whose root `0`
has child `1`, `1` has children `{2, 3, 5}`, `3` has children `{4, 7}`, `5` has children `{6, 8}`,
and all other vertices are leaves, with red vertices `{1, 3}`. -/
theorem fig_inv_tree_bijection_witness :
    ∃ α : ColouredInvSeq 8 6,
      α.seq.1 = [0, 1, 1, 3, 1, 5, 3, 5] ∧
      (∀ v : Fin 8, α.colour v = .red ↔ v.1 = 1 ∨ v.1 = 3) ∧
      let τ := colouredInvSeqEquivTree 8 6 α
      childrenFinset τ.tree 0 = {1} ∧
      childrenFinset τ.tree 1 = {2, 3, 5} ∧
      childrenFinset τ.tree 2 = ∅ ∧
      childrenFinset τ.tree 3 = {4, 7} ∧
      childrenFinset τ.tree 4 = ∅ ∧
      childrenFinset τ.tree 5 = {6, 8} ∧
      childrenFinset τ.tree 6 = ∅ ∧
      childrenFinset τ.tree 7 = ∅ ∧
      childrenFinset τ.tree 8 = ∅ ∧
      (∀ w : Fin 9, τ.colour w = .red ↔ w.1 = 1 ∨ w.1 = 3) := by
  let σ : InvSeq 8 := ⟨[0, 1, 1, 3, 1, 5, 3, 5], rfl, by decide⟩
  let α : ColouredInvSeq 8 6 :=
    { seq := σ
      colour := fun v ↦ if v.1 = 1 ∨ v.1 = 3 then .red else .blue
      blue_card := by decide
      red_card := by decide
      red_mult := fun v hv ↦ by
        fin_cases v <;> first | exact absurd hv (by decide) | decide }
  refine ⟨α, rfl, fun v ↦ by fin_cases v <;> decide, ?_⟩
  dsimp only
  have h0 : (0 : Fin 9) = (0 : Fin 8).castSucc := rfl
  have h1 : (1 : Fin 9) = (1 : Fin 8).castSucc := rfl
  have h2 : (2 : Fin 9) = (2 : Fin 8).castSucc := rfl
  have h3 : (3 : Fin 9) = (3 : Fin 8).castSucc := rfl
  have h4 : (4 : Fin 9) = (4 : Fin 8).castSucc := rfl
  have h5 : (5 : Fin 9) = (5 : Fin 8).castSucc := rfl
  have h6 : (6 : Fin 9) = (6 : Fin 8).castSucc := rfl
  have h7 : (7 : Fin 9) = (7 : Fin 8).castSucc := rfl
  have h8 : (8 : Fin 9) = Fin.last 8 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h0, colouredInvSeqEquivTree_apply_children_castSucc]; decide
  · rw [h1, colouredInvSeqEquivTree_apply_children_castSucc]; decide
  · rw [h2, colouredInvSeqEquivTree_apply_children_castSucc]; decide
  · rw [h3, colouredInvSeqEquivTree_apply_children_castSucc]; decide
  · rw [h4, colouredInvSeqEquivTree_apply_children_castSucc]; decide
  · rw [h5, colouredInvSeqEquivTree_apply_children_castSucc]; decide
  · rw [h6, colouredInvSeqEquivTree_apply_children_castSucc]; decide
  · rw [h7, colouredInvSeqEquivTree_apply_children_castSucc]; decide
  · rw [h8, childrenFinset_last_eq_empty]
  · intro w
    by_cases hw : w.1 < 8
    · have hw_eq : w = (⟨w.1, hw⟩ : Fin 8).castSucc := Fin.ext rfl
      rw [hw_eq, colouredInvSeqEquivTree_apply_colour_castSucc]
      by_cases hw1 : w.1 = 1 <;> by_cases hw3 : w.1 = 3 <;> simp [α, hw1, hw3]
    · have hw8 : w = Fin.last 8 := Fin.ext (by have := w.2; omega)
      rw [hw8, colouredInvSeqEquivTree_apply_colour_last]
      simp [Fin.last]

/-! ### Boundary Cases: Minimal Length and Maximal Length -/

/-- The subtype of uncoloured increasing trees on `Fin n` (`0 < n`, rooted at `0`). -/
abbrev IncreasingTree (n : ℕ) : Type :=
  {T : SimpleGraph (Fin n) // ∃ hn : 0 < n, IsIncreasingTree hn T}

/-- Finite type instance on `IncreasingTree n` via injection into `Fin n → Fin n`. -/
noncomputable instance instFintypeIncreasingTree (n : ℕ) : Fintype (IncreasingTree n) :=
  Fintype.ofInjective
    (fun T ↦ T.2.choose_spec.isTree.rootParent ⟨0, T.2.choose⟩)
    fun T₁ T₂ h ↦ Subtype.ext <| by
      have h' : T₁.2.choose_spec.isTree.rootParent ⟨0, T₁.2.choose⟩ =
          T₂.2.choose_spec.isTree.rootParent ⟨0, T₂.2.choose⟩ := h
      ext u v
      rw [T₁.2.choose_spec.isTree.adj_iff_rootParent ⟨0, T₁.2.choose⟩ u v,
        T₂.2.choose_spec.isTree.adj_iff_rootParent ⟨0, T₂.2.choose⟩ u v, h']

/-- Trivial bijection `A_{m,m} ≃ I_m`: when all `m` values are blue there are no multiplicity
constraints. -/
def colouredInvSeq_diag_equiv_invSeq (m : ℕ) : ColouredInvSeq m m ≃ InvSeq m where
  toFun α := α.seq
  invFun σ :=
    { seq := σ
      colour := fun _ ↦ .blue
      blue_card := by simp
      red_card := by simp
      red_mult := fun _ h ↦ by cases h }
  left_inv α := by
    ext1
    · rfl
    · funext v
      have hcard : (Finset.univ.filter fun u : Fin m ↦ α.colour u = .red).card = 0 := by
        rw [α.red_card, Nat.sub_self]
      have hempty := Finset.card_eq_zero.mp hcard
      cases hc : α.colour v
      · rfl
      · exfalso
        have hmem : v ∈ Finset.univ.filter fun u : Fin m ↦ α.colour u = .red :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, hc⟩
        rw [hempty] at hmem
        exact Finset.notMem_empty v hmem
  right_inv _ := rfl

/-- Evaluating `colouredInvSeq_diag_equiv_invSeq` returns the underlying inversion sequence. -/
@[simp] theorem colouredInvSeq_diag_equiv_invSeq_apply (m : ℕ) (α : ColouredInvSeq m m) :
    colouredInvSeq_diag_equiv_invSeq m α = α.seq := by rfl

/-- Evaluating `(colouredInvSeq_diag_equiv_invSeq m).symm σ` preserves `σ` as `seq`. -/
@[simp] theorem colouredInvSeq_diag_equiv_invSeq_symm_seq (m : ℕ) (σ : InvSeq m) :
    ((colouredInvSeq_diag_equiv_invSeq m).symm σ).seq = σ := by rfl

/-- Trivial bijection `B_{m+1,m+1} ≃ IncreasingTree (m + 1)`: when all `m + 1` nodes are blue
there are no degree constraints. -/
def increasingColouredTree_diag_equiv (m : ℕ) :
    IncreasingColouredTree (m + 1) (m + 1) ≃ IncreasingTree (m + 1) where
  toFun τ := ⟨τ.tree, τ.pos_n, τ.isIncreasing⟩
  invFun T :=
    { pos_n := Nat.succ_pos m
      pos_m := Nat.succ_pos m
      tree := T.1
      isIncreasing := T.2.2
      colour := fun _ ↦ .blue
      blue_card := by simp
      red_card := by simp
      red_children := fun _ h ↦ by cases h }
  left_inv τ := by
    refine IncreasingColouredTree.ext rfl (funext fun v ↦ ?_)
    have hcard : (Finset.univ.filter fun u : Fin (m + 1) ↦ τ.colour u = .red).card = 0 := by
      rw [τ.red_card, Nat.sub_self]
    have hempty := Finset.card_eq_zero.mp hcard
    cases hc : τ.colour v
    · rfl
    · exfalso
      have hmem : v ∈ Finset.univ.filter fun u : Fin (m + 1) ↦ τ.colour u = .red :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, hc⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty v hmem
  right_inv _ := Subtype.ext rfl

/-- Evaluating `increasingColouredTree_diag_equiv` returns the underlying graph. -/
@[simp] theorem increasingColouredTree_diag_equiv_apply (m : ℕ)
    (τ : IncreasingColouredTree (m + 1) (m + 1)) :
    (increasingColouredTree_diag_equiv m τ).1 = τ.tree := by rfl

/-- Evaluating `(increasingColouredTree_diag_equiv m).symm T` preserves `T.1` as `tree`. -/
@[simp] theorem increasingColouredTree_diag_equiv_symm_tree (m : ℕ)
    (T : IncreasingTree (m + 1)) :
    ((increasingColouredTree_diag_equiv m).symm T).tree = T.1 := by rfl

/-- The Flajolet–Sedgewick bijection `I_m ≃ IncreasingTree (m + 1)` obtained by restricting
`colouredInvSeqEquivTree` to the all-blue diagonal `A_{m,m} ≃ B_{m+1,m+1}`. -/
noncomputable def invSeqEquivIncreasingTree (m : ℕ) : InvSeq m ≃ IncreasingTree (m + 1) :=
  (colouredInvSeq_diag_equiv_invSeq m).symm.trans
    ((colouredInvSeqEquivTree m m).trans (increasingColouredTree_diag_equiv m))

/-- The parent of `i.succ` in `invSeqEquivIncreasingTree m σ` has label `σ[i]`. -/
theorem invSeqEquivIncreasingTree_apply_rootParent_succ (m : ℕ) (σ : InvSeq m)
    (hT : (invSeqEquivIncreasingTree m σ).1.IsTree) (i : Fin m) :
    (hT.rootParent 0 i.succ).1 = σ.1[i.1]'(by rw [σ.2.1]; exact i.2) :=
  colouredInvSeqEquivTree_apply_rootParent_succ m m
    ((colouredInvSeq_diag_equiv_invSeq m).symm σ) hT i

/-- The children of `v.castSucc` in `invSeqEquivIncreasingTree m σ` are the `Fin.succ` images
of positions `i` where `σ[i] = v`. -/
theorem invSeqEquivIncreasingTree_apply_children_castSucc (m : ℕ) (σ : InvSeq m) (v : Fin m) :
    childrenFinset (invSeqEquivIncreasingTree m σ).1 v.castSucc =
      (Finset.univ.filter fun i : Fin m ↦
        σ.1[i.1]'(by rw [σ.2.1]; exact i.2) = v.1).image Fin.succ :=
  colouredInvSeqEquivTree_apply_children_castSucc m m
    ((colouredInvSeq_diag_equiv_invSeq m).symm σ) v

/-- The inverse map `(invSeqEquivIncreasingTree m).symm T` has `i`-th entry equal to the parent
of `i.succ` in `T`. -/
theorem invSeqEquivIncreasingTree_symm_apply_getElem (m : ℕ) (T : IncreasingTree (m + 1))
    (i : Fin m) :
    ((invSeqEquivIncreasingTree m).symm T).1[i.1]'(by
        rw [((invSeqEquivIncreasingTree m).symm T).2.1]; exact i.2) =
      (T.2.choose_spec.isTree.rootParent 0 i.succ).1 := by
  exact colouredInvSeqEquivTree_symm_apply_seq_getElem m m
    ((increasingColouredTree_diag_equiv m).symm T) i

/-- There are `m!` increasing trees on `m + 1` vertices. -/
theorem card_increasingTree (m : ℕ) : Fintype.card (IncreasingTree (m + 1)) = m.factorial := by
  rw [← Fintype.card_congr (invSeqEquivIncreasingTree m), card_invSeq]

/-- Maximal-length boundary characterization for `A_{2m,m}`: for `α : ColouredInvSeq (2 * m) m`,
a value is red iff it occurs exactly twice, and a value is blue iff it does not occur in `α.seq`.
-/
theorem colouredInvSeq_max_len_iff {m : ℕ} (α : ColouredInvSeq (2 * m) m) (v : Fin (2 * m)) :
    (α.colour v = .red ↔
      (Finset.univ.filter fun i : Fin (2 * m) ↦
        α.seq.1[i.1]'(by rw [α.seq.2.1]; exact i.2) = v.1).card = 2) ∧
    (α.colour v = .blue ↔ v.1 ∉ α.seq.1) := by
  let R := Finset.univ.filter fun u : Fin (2 * m) ↦ α.colour u = .red
  let B := Finset.univ.filter fun u : Fin (2 * m) ↦ α.colour u = .blue
  let occ : Fin (2 * m) → Finset (Fin (2 * m)) := fun u ↦
    Finset.univ.filter fun i : Fin (2 * m) ↦
      α.seq.1[i.1]'(by rw [α.seq.2.1]; exact i.2) = u.1
  have hR_le : ∀ u ∈ R, 2 ≤ (occ u).card := fun u hu ↦
    α.red_mult u (Finset.mem_filter.mp hu).2
  have hsum_R_ge : 2 * m ≤ ∑ u ∈ R, (occ u).card := by
    have h := Finset.sum_le_sum hR_le
    rw [Finset.sum_const, smul_eq_mul, α.red_card, Nat.mul_comm] at h
    simpa [show 2 * m - m = m by omega] using h
  have hdisj_RB : Disjoint R B := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    simp only [R, B, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have hEq : SeqColour.red = .blue := h1.symm.trans h2
    cases hEq
  have hunion_RB : R ∪ B = Finset.univ := by
    ext u
    simp only [R, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases α.colour u <;> simp
  have hsum_all : (∑ u ∈ R, (occ u).card) + ∑ u ∈ B, (occ u).card = 2 * m := by
    rw [← Finset.sum_union hdisj_RB, hunion_RB]
    exact sum_card_invSeq_preimage α.seq
  have hsum_R_eq : ∑ u ∈ R, (occ u).card = ∑ _u ∈ R, 2 := by
    rw [Finset.sum_const, smul_eq_mul, α.red_card]
    omega
  have hR_eq : ∀ u ∈ R, (occ u).card = 2 := by
    intro u hu
    exact le_antisymm ((Finset.sum_eq_sum_iff_of_le hR_le).mp hsum_R_eq.symm u hu).symm.le
      (hR_le u hu)
  have hB_zero : ∀ u ∈ B, (occ u).card = 0 := by
    intro u hu
    have hsum_B : ∑ w ∈ B, (occ w).card = 0 := by omega
    exact Nat.eq_zero_of_le_zero
      (hsum_B ▸ Finset.single_le_sum (f := fun w ↦ (occ w).card) (fun _ _ ↦ Nat.zero_le _) hu)
  have hblue_iff : α.colour v = .blue ↔ v.1 ∉ α.seq.1 := by
    constructor
    · intro hv hmem
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
      have hi_len : i < 2 * m := by rw [← α.seq.2.1]; exact hi
      have hcard0 := hB_zero v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)
      have hmem_occ : ⟨i, hi_len⟩ ∈ occ v :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hget⟩
      rw [Finset.card_eq_zero.mp hcard0] at hmem_occ
      exact Finset.notMem_empty _ hmem_occ
    · intro hnot
      cases hc : α.colour v
      · rfl
      · exfalso
        have hcard2 := hR_eq v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hc⟩)
        have hne : (occ v).Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨i, hi⟩ := hne
        have hget := (Finset.mem_filter.mp hi).2
        have hmem : v.1 ∈ α.seq.1 := by
          rw [← hget]
          exact List.getElem_mem _
        exact hnot hmem
  refine ⟨⟨fun hv ↦ hR_eq v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩), fun h2 ↦ ?_⟩,
    hblue_iff⟩
  cases hc : α.colour v
  · exfalso
    have hnot := hblue_iff.mp hc
    have h2' : (occ v).card = 2 := h2
    have hne : (occ v).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i, hi⟩ := hne
    have hget := (Finset.mem_filter.mp hi).2
    exact hnot (hget ▸ List.getElem_mem _)
  · rfl

/-- Maximal-length boundary characterization for `B_{2m+1,m+1}`: for
`τ : IncreasingColouredTree (2 * m + 1) (m + 1)`, a vertex is red iff it has exactly `2`
children, and a vertex is blue iff it is a leaf (`0` children). -/
theorem increasingColouredTree_max_len_iff {m : ℕ}
    (τ : IncreasingColouredTree (2 * m + 1) (m + 1)) (v : Fin (2 * m + 1)) :
    (τ.colour v = .red ↔ (childrenFinset τ.tree v).card = 2) ∧
    (τ.colour v = .blue ↔ (childrenFinset τ.tree v).card = 0) := by
  let α := (colouredInvSeqEquivTree (2 * m) m).symm τ
  have hτ : τ = colouredInvSeqEquivTree (2 * m) m α :=
    ((colouredInvSeqEquivTree (2 * m) m).apply_symm_apply τ).symm
  by_cases hlast : v = Fin.last (2 * m)
  · subst hlast
    have hblue : τ.colour (Fin.last (2 * m)) = .blue := colour_finLast_eq_blue τ
    have hch : childrenFinset τ.tree (Fin.last (2 * m)) = ∅ := childrenFinset_last_eq_empty τ.tree
    simp [hblue, hch]
  · have hv_lt : v.1 < 2 * m := by
      have hv_le : v.1 ≤ 2 * m := Nat.le_of_lt_succ v.2
      have hne : v.1 ≠ 2 * m := fun h ↦ hlast (Fin.ext (by simp [h]))
      omega
    let u : Fin (2 * m) := ⟨v.1, hv_lt⟩
    have hu_eq : u.castSucc = v := Fin.ext rfl
    have hch_eq : childrenFinset τ.tree v =
        (Finset.univ.filter fun i : Fin (2 * m) ↦
          α.seq.1[i.1]'(by rw [α.seq.2.1]; exact i.2) = u.1).image Fin.succ := by
      conv_lhs => rw [hτ, ← hu_eq]
      exact colouredInvSeqEquivTree_apply_children_castSucc (2 * m) m α u
    have hcard_eq : (childrenFinset τ.tree v).card =
        (Finset.univ.filter fun i : Fin (2 * m) ↦
          α.seq.1[i.1]'(by rw [α.seq.2.1]; exact i.2) = u.1).card := by
      rw [hch_eq, Finset.card_image_of_injective _ (Fin.succ_injective (2 * m))]
    have hcol_eq : τ.colour v = α.colour u := by
      conv_lhs => rw [hτ, ← hu_eq]
      exact colouredInvSeqEquivTree_apply_colour_castSucc (2 * m) m α u
    have hmax := colouredInvSeq_max_len_iff α u
    rw [← hcol_eq, ← hcard_eq] at hmax
    have hzero_iff : u.1 ∉ α.seq.1 ↔ (childrenFinset τ.tree v).card = 0 := by
      rw [hcard_eq, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hnot i hget
        exact hnot (hget ▸ List.getElem_mem _)
      · intro hnone hmem
        obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
        have hi_len : i < 2 * m := by rw [← α.seq.2.1]; exact hi
        exact hnone ⟨i, hi_len⟩ hget
    exact ⟨hmax.1, hmax.2.trans hzero_iff⟩

end Papers.arxiv_2602_12130
