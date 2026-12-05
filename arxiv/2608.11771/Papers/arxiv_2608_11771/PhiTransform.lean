module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Zhicong Lin, Yongzhou Wen, Sherry H. F. Yan, "Bijective proofs of several conjectures on
   Jacobi permutations", arXiv:2608.11771, https://arxiv.org/abs/2608.11771. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2608_11771.BinaryTree

import Mathlib.Data.List.Perm.Basic
import Mathlib.Logic.Function.Iterate

/-!
# The Root-Repair Transformation `phi` on Jacobi Trees (`arXiv:2608.11771`, Section 3)

Left and right spine decompositions of binary trees (`leftSpine`, `ofLeftSpine`, `rightSpine`,
`ofRightSpine`, `insertRightSpine`), the step transformations `alphaStep` and `betaStep`, the
root-repair transformation `phiTransform` on Jacobi trees, concrete verification of Figure `fig:phi`
(`fig_phi_checks`), structural and statistic-preservation properties (`lem_phi`), the explicit
step-recovery map `recoverStep` and inverse `phiTransformInv`, and injectivity of `phiTransform` on
Jacobi trees (`lem_phi_reverse`), proved under standard Lean axioms for Zhicong Lin, Yongzhou Wen,
and Sherry H. F. Yan, *Bijective proofs of several conjectures on Jacobi permutations*
(`Jacobi-V0804.tex`, Section 3, lines 1522–1992).

## Main declarations

- **Spine decompositions**: `leftSpine`, `ofLeftSpine`, `rightSpine`, `ofRightSpine`,
  `insertRightSpine`.
- **Forward transformations and example**: `alphaStep`, `betaStep`, `phiTransform`, `figPhiT0`,
  `figPhiT1`, `figPhiT2`, `figPhiFinal`, `fig_phi_checks`.
- **Main properties and reversibility**: `lem_phi`, `recoverStep`, `phiTransformInv`,
  `phiTransformInv_phiTransform`, `lem_phi_reverse`.

## Source correspondence

Section 3 of `Jacobi-V0804.tex` (lines 1522–1992):
- Lines 1524–1540: transformations $\alpha$, $\beta$, and $\phi$ (`alphaStep`, `betaStep`,
  `phiTransform`).
- Lines 1543–1905: Figure `fig:phi` (`figPhiT0`, `figPhiT1`, `figPhiT2`, `figPhiFinal`,
  `fig_phi_checks`).
- Lines 1911–1938: Lemma `lem-phi` and equation `eq-phi` (`lem_phi`).
- Lines 1940–1991: Lemma `lem-phi-reverse` and step-recovery procedure (`recoverStep`,
  `phiTransformInv`, `phiTransformInv_phiTransform`, `lem_phi_reverse`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_11771

/-! ### 1. Spine decompositions, sorted right-spine insertion, and spine invariants -/

section SpineDecompositions

/-- Left-spine decomposition of a binary tree into `(label, rightSubtree)` pairs from the root
down along the left arm. -/
@[expose] def leftSpine : BinaryTree ℕ → List (ℕ × BinaryTree ℕ)
  | .nil => []
  | .node v l r => (v, r) :: leftSpine l

@[simp, grind =] theorem leftSpine_nil : leftSpine .nil = [] := rfl
@[simp, grind =] theorem leftSpine_node (v : ℕ) (l r : BinaryTree ℕ) :
    leftSpine (.node v l r) = (v, r) :: leftSpine l := rfl
@[simp, grind =] theorem leftSpine_eq_nil_iff {T : BinaryTree ℕ} :
    leftSpine T = [] ↔ T = .nil := by cases T <;> simp

/-- Reconstructs a binary tree from its left-spine list of `(label, rightSubtree)` pairs. -/
@[expose] def ofLeftSpine : List (ℕ × BinaryTree ℕ) → BinaryTree ℕ
  | [] => .nil
  | (v, r) :: xs => .node v (ofLeftSpine xs) r

@[simp, grind =] theorem ofLeftSpine_nil : ofLeftSpine [] = .nil := rfl
@[simp, grind =] theorem ofLeftSpine_cons (v : ℕ) (r : BinaryTree ℕ)
    (xs : List (ℕ × BinaryTree ℕ)) :
    ofLeftSpine ((v, r) :: xs) = .node v (ofLeftSpine xs) r := rfl
@[simp, grind =] theorem ofLeftSpine_eq_nil_iff {xs : List (ℕ × BinaryTree ℕ)} :
    ofLeftSpine xs = .nil ↔ xs = [] := by
  cases xs with | nil => simp | cons p xs => cases p; simp
@[simp] theorem ofLeftSpine_leftSpine (T : BinaryTree ℕ) : ofLeftSpine (leftSpine T) = T := by
  induction T with | nil => rfl | node v l r ihl _ => simp [ihl]
@[simp] theorem leftSpine_ofLeftSpine (xs : List (ℕ × BinaryTree ℕ)) :
    leftSpine (ofLeftSpine xs) = xs := by
  induction xs with | nil => rfl | cons p xs ih => cases p; simp [ih]

/-- Right-spine decomposition of a binary tree into `(label, leftSubtree)` pairs from the root
down along the right arm. -/
@[expose] def rightSpine : BinaryTree ℕ → List (ℕ × BinaryTree ℕ)
  | .nil => []
  | .node v l r => (v, l) :: rightSpine r

@[simp, grind =] theorem rightSpine_nil : rightSpine .nil = [] := rfl
@[simp, grind =] theorem rightSpine_node (v : ℕ) (l r : BinaryTree ℕ) :
    rightSpine (.node v l r) = (v, l) :: rightSpine r := rfl
@[simp, grind =] theorem rightSpine_eq_nil_iff {T : BinaryTree ℕ} :
    rightSpine T = [] ↔ T = .nil := by cases T <;> simp

/-- Reconstructs a binary tree from its right-spine list of `(label, leftSubtree)` pairs. -/
@[expose] def ofRightSpine : List (ℕ × BinaryTree ℕ) → BinaryTree ℕ
  | [] => .nil
  | (v, l) :: ys => .node v l (ofRightSpine ys)

@[simp, grind =] theorem ofRightSpine_nil : ofRightSpine [] = .nil := rfl
@[simp, grind =] theorem ofRightSpine_cons (v : ℕ) (l : BinaryTree ℕ)
    (ys : List (ℕ × BinaryTree ℕ)) :
    ofRightSpine ((v, l) :: ys) = .node v l (ofRightSpine ys) := rfl
@[simp, grind =] theorem ofRightSpine_eq_nil_iff {ys : List (ℕ × BinaryTree ℕ)} :
    ofRightSpine ys = .nil ↔ ys = [] := by
  cases ys with | nil => simp | cons p ys => cases p; simp
@[simp] theorem ofRightSpine_rightSpine (T : BinaryTree ℕ) : ofRightSpine (rightSpine T) = T := by
  induction T with | nil => rfl | node v l r _ ihr => simp [ihr]
@[simp] theorem rightSpine_ofRightSpine (ys : List (ℕ × BinaryTree ℕ)) :
    rightSpine (ofRightSpine ys) = ys := by
  induction ys with | nil => rfl | cons p ys ih => cases p; simp [ih]

/-- Inserts `(w, Lw)` into a right-spine list before the first entry `(u, Lu)` with `w < u`,
maintaining strictly increasing spine keys. -/
@[expose] def insertRightSpine (w : ℕ) (Lw : BinaryTree ℕ) :
    List (ℕ × BinaryTree ℕ) → List (ℕ × BinaryTree ℕ)
  | [] => [(w, Lw)]
  | (u, Lu) :: ys =>
    if w < u then (w, Lw) :: (u, Lu) :: ys
    else (u, Lu) :: insertRightSpine w Lw ys

@[simp] theorem insertRightSpine_nil (w : ℕ) (Lw : BinaryTree ℕ) :
    insertRightSpine w Lw [] = [(w, Lw)] := rfl
@[simp] theorem insertRightSpine_cons (w : ℕ) (Lw : BinaryTree ℕ) (u : ℕ) (Lu : BinaryTree ℕ)
    (ys : List (ℕ × BinaryTree ℕ)) :
    insertRightSpine w Lw ((u, Lu) :: ys) =
      if w < u then (w, Lw) :: (u, Lu) :: ys else (u, Lu) :: insertRightSpine w Lw ys := rfl
@[simp] theorem leftArm_ofLeftSpine (xs : List (ℕ × BinaryTree ℕ)) :
    leftArm (ofLeftSpine xs) = xs.map Prod.fst := by
  induction xs with | nil => rfl | cons p xs ih => cases p; simp [ih]
@[simp] theorem rightArm_ofRightSpine (ys : List (ℕ × BinaryTree ℕ)) :
    rightArm (ofRightSpine ys) = ys.map Prod.fst := by
  induction ys with | nil => rfl | cons p ys ih => cases p; simp [ih]

theorem rightArm_length_eq_rightSpine_length (T : BinaryTree ℕ) :
    (rightArm T).length = (rightSpine T).length := by
  rw [← ofRightSpine_rightSpine T, rightArm_ofRightSpine, rightSpine_ofRightSpine, List.length_map]

theorem firstTree?_ofLeftSpine (xs : List (ℕ × BinaryTree ℕ)) :
    firstTree? (ofLeftSpine xs) = (xs.map Prod.fst).getLast? := by
  rw [firstTree?_def, leftArm_ofLeftSpine]

private lemma getLast?_append_cons {α : Type*} (as : List α) (b : α) (bs : List α) :
    (as ++ b :: bs).getLast? = (b :: bs).getLast? := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    cases h : as ++ b :: bs with
    | nil => simp at h
    | cons c cs => rw [List.cons_append, h, ← ih, h]; rfl
private lemma numNodes_ofLeftSpine (xs : List (ℕ × BinaryTree ℕ)) :
    (ofLeftSpine xs).numNodes = (xs.map fun p ↦ 1 + p.2.numNodes).sum := by
  induction xs with | nil => rfl | cons p xs ih => cases p; simp [BinaryTree.numNodes, ih]; omega
private lemma numNodes_ofRightSpine (ys : List (ℕ × BinaryTree ℕ)) :
    (ofRightSpine ys).numNodes = (ys.map fun p ↦ 1 + p.2.numNodes).sum := by
  induction ys with | nil => rfl | cons p ys ih => cases p; simp [BinaryTree.numNodes, ih]; omega
private lemma length_le_numNodes_ofLeftSpine (xs : List (ℕ × BinaryTree ℕ)) :
    xs.length ≤ (ofLeftSpine xs).numNodes := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    cases p; simp only [List.length_cons, ofLeftSpine_cons, BinaryTree.numNodes]; omega
private lemma insertRightSpine_perm (w : ℕ) (Lw : BinaryTree ℕ)
    (ys : List (ℕ × BinaryTree ℕ)) :
    (insertRightSpine w Lw ys).Perm ((w, Lw) :: ys) := by
  induction ys with
  | nil => simp
  | cons p ys ih =>
    rcases p with ⟨u, Lu⟩; simp only [insertRightSpine_cons]; split_ifs
    · exact List.Perm.refl _
    · exact (ih.cons (u, Lu)).trans (List.Perm.swap (w, Lw) (u, Lu) ys)

@[simp] theorem length_insertRightSpine (w : ℕ) (Lw : BinaryTree ℕ)
    (ys : List (ℕ × BinaryTree ℕ)) :
    (insertRightSpine w Lw ys).length = ys.length + 1 := by
  simpa using (insertRightSpine_perm w Lw ys).length_eq
@[simp] theorem insertRightSpine_ne_nil (w : ℕ) (Lw : BinaryTree ℕ)
    (ys : List (ℕ × BinaryTree ℕ)) : insertRightSpine w Lw ys ≠ [] := by
  intro h; have := congrArg List.length h; simp at this

private lemma mem_insertRightSpine_iff {w : ℕ} {Lw : BinaryTree ℕ}
    {ys : List (ℕ × BinaryTree ℕ)} {p : ℕ × BinaryTree ℕ} :
    p ∈ insertRightSpine w Lw ys ↔ p = (w, Lw) ∨ p ∈ ys := by
  simpa using (insertRightSpine_perm w Lw ys).mem_iff (a := p)
private lemma numNodes_ofRightSpine_insertRightSpine (w : ℕ) (Lw : BinaryTree ℕ)
    (ys : List (ℕ × BinaryTree ℕ)) :
    (ofRightSpine (insertRightSpine w Lw ys)).numNodes =
      1 + Lw.numNodes + (ofRightSpine ys).numNodes := by
  rw [numNodes_ofRightSpine, numNodes_ofRightSpine,
    ((insertRightSpine_perm w Lw ys).map (fun p ↦ 1 + p.2.numNodes)).sum_eq]; simp [Nat.add_assoc]

private def entryLabels (p : ℕ × BinaryTree ℕ) : Finset ℕ := insert p.1 (labelSet p.2)
private def spineLabels (xs : List (ℕ × BinaryTree ℕ)) : Finset ℕ :=
  xs.foldr (fun p acc ↦ entryLabels p ∪ acc) ∅
@[simp] private lemma spineLabels_nil : spineLabels [] = ∅ := rfl
@[simp] private lemma spineLabels_cons (p : ℕ × BinaryTree ℕ) (xs : List (ℕ × BinaryTree ℕ)) :
    spineLabels (p :: xs) = entryLabels p ∪ spineLabels xs := rfl
@[simp] private lemma spineLabels_append (xs₁ xs₂ : List (ℕ × BinaryTree ℕ)) :
    spineLabels (xs₁ ++ xs₂) = spineLabels xs₁ ∪ spineLabels xs₂ := by
  induction xs₁ with | nil => simp | cons _ _ ih => simp [ih, Finset.union_assoc]
private lemma mem_spineLabels_iff {xs : List (ℕ × BinaryTree ℕ)} {a : ℕ} :
    a ∈ spineLabels xs ↔ ∃ p ∈ xs, a ∈ entryLabels p := by
  induction xs with | nil => simp | cons _ _ ih => simp [ih]
private lemma spineLabels_perm {xs₁ xs₂ : List (ℕ × BinaryTree ℕ)} (hp : xs₁.Perm xs₂) :
    spineLabels xs₁ = spineLabels xs₂ := by
  ext a; simp only [mem_spineLabels_iff]
  exact ⟨fun ⟨p, hm, ha⟩ ↦ ⟨p, hp.subset hm, ha⟩, fun ⟨p, hm, ha⟩ ↦ ⟨p, hp.symm.subset hm, ha⟩⟩
private lemma labelSet_ofLeftSpine (xs : List (ℕ × BinaryTree ℕ)) :
    labelSet (ofLeftSpine xs) = spineLabels xs := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    rcases p with ⟨v, r⟩; ext a; simp only [ofLeftSpine_cons, labelSet_node, ih, spineLabels_cons,
      entryLabels, Finset.mem_insert, Finset.mem_union]; tauto
private lemma labelSet_ofRightSpine (ys : List (ℕ × BinaryTree ℕ)) :
    labelSet (ofRightSpine ys) = spineLabels ys := by
  induction ys with
  | nil => simp
  | cons p ys ih =>
    rcases p with ⟨v, l⟩; ext a; simp only [ofRightSpine_cons, labelSet_node, ih, spineLabels_cons,
      entryLabels, Finset.mem_insert, Finset.mem_union]; tauto

private def IsValidSpineEntry (p : ℕ × BinaryTree ℕ) : Prop :=
  isDistinctLabels p.2 ∧ p.1 ∉ labelSet p.2 ∧ isHeapOrdered p.2 ∧ ∀ x ∈ labelSet p.2, p.1 < x
private lemma isValidSpineEntry_le {p : ℕ × BinaryTree ℕ} (hp : IsValidSpineEntry p) {x : ℕ}
    (hx : x ∈ entryLabels p) : p.1 ≤ x :=
  (Finset.mem_insert.mp hx).elim (fun e ↦ e.symm.le) fun hx' ↦ (hp.2.2.2 x hx').le
private def IsValidSpine (xs : List (ℕ × BinaryTree ℕ)) : Prop :=
  (∀ p ∈ xs, IsValidSpineEntry p) ∧
    xs.Pairwise (fun p q ↦ Disjoint (entryLabels p) (entryLabels q)) ∧
    (xs.map Prod.fst).Pairwise (· < ·)
private lemma disjoint_entryLabels_spineLabels_iff {p : ℕ × BinaryTree ℕ}
    {xs : List (ℕ × BinaryTree ℕ)} :
    Disjoint (entryLabels p) (spineLabels xs) ↔
      ∀ q ∈ xs, Disjoint (entryLabels p) (entryLabels q) := by
  simp only [Finset.disjoint_left, mem_spineLabels_iff]
  exact ⟨fun h q hq a hap haq ↦ h hap ⟨q, hq, haq⟩, fun h a hap ⟨q, hq, haq⟩ ↦ h q hq hap haq⟩

private lemma isDistinctLabels_ofLeftSpine_iff {xs : List (ℕ × BinaryTree ℕ)} :
    isDistinctLabels (ofLeftSpine xs) ↔
      (∀ p ∈ xs, isDistinctLabels p.2 ∧ p.1 ∉ labelSet p.2) ∧
        xs.Pairwise (fun p q ↦ Disjoint (entryLabels p) (entryLabels q)) := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    rcases p with ⟨v, r⟩; rw [ofLeftSpine_cons, isDistinctLabels_node_iff, ih, labelSet_ofLeftSpine]
    have hdisj : (v ∉ spineLabels xs ∧ Disjoint (labelSet r) (spineLabels xs)) ↔
        ∀ q ∈ xs, Disjoint (entryLabels (v, r)) (entryLabels q) := by
      rw [← disjoint_entryLabels_spineLabels_iff, entryLabels, Finset.disjoint_insert_left,
        disjoint_comm]
    rw [List.pairwise_cons, List.forall_mem_cons]; tauto
private lemma isDistinctLabels_ofRightSpine_iff {ys : List (ℕ × BinaryTree ℕ)} :
    isDistinctLabels (ofRightSpine ys) ↔
      (∀ p ∈ ys, isDistinctLabels p.2 ∧ p.1 ∉ labelSet p.2) ∧
        ys.Pairwise (fun p q ↦ Disjoint (entryLabels p) (entryLabels q)) := by
  induction ys with
  | nil => simp
  | cons p ys ih =>
    rcases p with ⟨v, l⟩
    rw [ofRightSpine_cons, isDistinctLabels_node_iff, ih, labelSet_ofRightSpine]
    have hdisj : (v ∉ spineLabels ys ∧ Disjoint (labelSet l) (spineLabels ys)) ↔
        ∀ q ∈ ys, Disjoint (entryLabels (v, l)) (entryLabels q) := by
      rw [← disjoint_entryLabels_spineLabels_iff, entryLabels, Finset.disjoint_insert_left]
    rw [List.pairwise_cons, List.forall_mem_cons]; tauto

private lemma isHeapOrdered_ofLeftSpine_iff {xs : List (ℕ × BinaryTree ℕ)} :
    isHeapOrdered (ofLeftSpine xs) ↔
      (xs.map Prod.fst).Pairwise (· < ·) ∧
        ∀ p ∈ xs, isHeapOrdered p.2 ∧ ∀ x ∈ labelSet p.2, p.1 < x := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    rcases p with ⟨v, r⟩
    rw [ofLeftSpine_cons, isHeapOrdered_node_iff, ih, labelSet_ofLeftSpine, List.map_cons,
      List.pairwise_cons, List.forall_mem_cons]
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine ⟨fun ⟨hl, hr, hxs, hhr⟩ ↦ ⟨⟨fun q hq ↦ hl q.1 (mem_spineLabels_iff.mpr
        ⟨q, hq, Finset.mem_insert_self _ _⟩), hxs.1⟩, ⟨hhr, hr⟩, hxs.2⟩,
      fun ⟨⟨hlt, hpw⟩, ⟨hhr, hr⟩, hxs⟩ ↦ ⟨fun a ha ↦ ?_, hr, ⟨hpw, hxs⟩, hhr⟩⟩
    obtain ⟨q, hq, haq⟩ := mem_spineLabels_iff.mp ha
    exact (Finset.mem_insert.mp haq).elim (fun e ↦ e ▸ hlt q hq)
      fun haq' ↦ lt_trans (hlt q hq) ((hxs q hq).2 a haq')
private lemma isHeapOrdered_ofRightSpine_iff {ys : List (ℕ × BinaryTree ℕ)} :
    isHeapOrdered (ofRightSpine ys) ↔
      (ys.map Prod.fst).Pairwise (· < ·) ∧
        ∀ p ∈ ys, isHeapOrdered p.2 ∧ ∀ x ∈ labelSet p.2, p.1 < x := by
  induction ys with
  | nil => simp
  | cons p ys ih =>
    rcases p with ⟨v, l⟩
    rw [ofRightSpine_cons, isHeapOrdered_node_iff, ih, labelSet_ofRightSpine, List.map_cons,
      List.pairwise_cons, List.forall_mem_cons]
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine ⟨fun ⟨hl, hr, hhl, hys⟩ ↦ ⟨⟨fun q hq ↦ hr q.1 (mem_spineLabels_iff.mpr
        ⟨q, hq, Finset.mem_insert_self _ _⟩), hys.1⟩, ⟨hhl, hl⟩, hys.2⟩,
      fun ⟨⟨hlt, hpw⟩, ⟨hhl, hl⟩, hys⟩ ↦ ⟨hl, fun a ha ↦ ?_, hhl, ⟨hpw, hys⟩⟩⟩
    obtain ⟨q, hq, haq⟩ := mem_spineLabels_iff.mp ha
    exact (Finset.mem_insert.mp haq).elim (fun e ↦ e ▸ hlt q hq)
      fun haq' ↦ lt_trans (hlt q hq) ((hys q hq).2 a haq')

private lemma isIncBinTree_ofLeftSpine_iff {S : Finset ℕ} {xs : List (ℕ × BinaryTree ℕ)} :
    IsIncBinTree S (ofLeftSpine xs) ↔ IsValidSpine xs ∧ spineLabels xs = S := by
  rw [isIncBinTree_def, isDistinctLabels_ofLeftSpine_iff, isHeapOrdered_ofLeftSpine_iff,
    labelSet_ofLeftSpine, IsValidSpine]
  exact ⟨fun ⟨⟨hd, hpd⟩, ⟨hpw, hh⟩, hs⟩ ↦ ⟨⟨fun p hp ↦ ⟨(hd p hp).1, (hd p hp).2,
      (hh p hp).1, (hh p hp).2⟩, hpd, hpw⟩, hs⟩,
    fun ⟨⟨hv, hpd, hpw⟩, hs⟩ ↦ ⟨⟨fun p hp ↦ ⟨(hv p hp).1, (hv p hp).2.1⟩, hpd⟩,
      ⟨hpw, fun p hp ↦ ⟨(hv p hp).2.2.1, (hv p hp).2.2.2⟩⟩, hs⟩⟩
private lemma isIncBinTree_ofRightSpine_iff {S : Finset ℕ} {ys : List (ℕ × BinaryTree ℕ)} :
    IsIncBinTree S (ofRightSpine ys) ↔ IsValidSpine ys ∧ spineLabels ys = S := by
  rw [isIncBinTree_def, isDistinctLabels_ofRightSpine_iff, isHeapOrdered_ofRightSpine_iff,
    labelSet_ofRightSpine, IsValidSpine]
  exact ⟨fun ⟨⟨hd, hpd⟩, ⟨hpw, hh⟩, hs⟩ ↦ ⟨⟨fun p hp ↦ ⟨(hd p hp).1, (hd p hp).2,
      (hh p hp).1, (hh p hp).2⟩, hpd, hpw⟩, hs⟩,
    fun ⟨⟨hv, hpd, hpw⟩, hs⟩ ↦ ⟨⟨fun p hp ↦ ⟨(hv p hp).1, (hv p hp).2.1⟩, hpd⟩,
      ⟨hpw, fun p hp ↦ ⟨(hv p hp).2.2.1, (hv p hp).2.2.2⟩⟩, hs⟩⟩

private lemma pairwise_keys_insertRightSpine {w : ℕ} {Lw : BinaryTree ℕ}
    {ys : List (ℕ × BinaryTree ℕ)} (hpw : (ys.map Prod.fst).Pairwise (· < ·))
    (hnot : w ∉ ys.map Prod.fst) :
    ((insertRightSpine w Lw ys).map Prod.fst).Pairwise (· < ·) := by
  induction ys with
  | nil => simp
  | cons p ys ih =>
    rcases p with ⟨u, Lu⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hpw hnot
    rcases List.pairwise_cons.mp hpw with ⟨hu_lt, hpw_ys⟩
    simp only [insertRightSpine_cons]; split_ifs with hwu
    · simp only [List.map_cons, List.pairwise_cons]
      exact ⟨fun z hz ↦ (List.mem_cons.mp hz).elim (fun e ↦ e ▸ hwu)
        (fun hz' ↦ lt_trans hwu (hu_lt z hz')), hu_lt, hpw_ys⟩
    · have huw : u < w := lt_of_le_of_ne (Nat.le_of_not_lt hwu) (Ne.symm hnot.1)
      simp only [List.map_cons, List.pairwise_cons]
      refine ⟨fun z hz ↦ ?_, ih hpw_ys hnot.2⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hz
      exact (mem_insertRightSpine_iff.mp hq).elim (fun e ↦ e ▸ huw)
        fun hq' ↦ hu_lt q.1 (List.mem_map_of_mem hq')
private lemma isValidSpine_insertRightSpine {w : ℕ} {Lw : BinaryTree ℕ}
    {ys : List (ℕ × BinaryTree ℕ)} (hys : IsValidSpine ys) (hw : IsValidSpineEntry (w, Lw))
    (hdisj : Disjoint (entryLabels (w, Lw)) (spineLabels ys)) :
    IsValidSpine (insertRightSpine w Lw ys) := by
  have hperm := insertRightSpine_perm w Lw ys
  have hnot : w ∉ ys.map Prod.fst := fun hmem ↦ by
    obtain ⟨q, hq, hwq⟩ := List.mem_map.mp hmem
    exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_self w _)
      (mem_spineLabels_iff.mpr ⟨q, hq, hwq ▸ Finset.mem_insert_self q.1 _⟩)
  refine ⟨fun p hp ↦ (mem_insertRightSpine_iff.mp hp).elim (fun e ↦ e ▸ hw) (hys.1 p),
    (hperm.pairwise_iff (fun {_ _} h ↦ h.symm)).mpr (List.pairwise_cons.mpr
      ⟨disjoint_entryLabels_spineLabels_iff.mp hdisj, hys.2.1⟩),
    pairwise_keys_insertRightSpine hys.2.2 hnot⟩
private lemma isValidSpineEntry_of_insertRightSpine {v w : ℕ} {R Lw : BinaryTree ℕ}
    (hv : IsValidSpineEntry (v, R)) (hw : IsValidSpineEntry (w, Lw))
    (hdisj : Disjoint (entryLabels (w, Lw)) (labelSet R)) (hvw : v < w) :
    IsValidSpineEntry (v, ofRightSpine (insertRightSpine w Lw (rightSpine R))) ∧
      entryLabels (v, ofRightSpine (insertRightSpine w Lw (rightSpine R))) =
        entryLabels (v, R) ∪ entryLabels (w, Lw) := by
  have hincR : IsIncBinTree (labelSet R) (ofRightSpine (rightSpine R)) := by
    rw [ofRightSpine_rightSpine]; exact ⟨hv.1, hv.2.2.1, rfl⟩
  have hys := (isIncBinTree_ofRightSpine_iff.mp hincR).1
  have hspR := (isIncBinTree_ofRightSpine_iff.mp hincR).2
  have hvalid' := isValidSpine_insertRightSpine hys hw (hspR.symm ▸ hdisj)
  have hsp' : spineLabels (insertRightSpine w Lw (rightSpine R)) =
      entryLabels (w, Lw) ∪ labelSet R := by
    rw [spineLabels_perm (insertRightSpine_perm w Lw (rightSpine R)), spineLabels_cons, hspR]
  have hinc' : IsIncBinTree (entryLabels (w, Lw) ∪ labelSet R)
      (ofRightSpine (insertRightSpine w Lw (rightSpine R))) :=
    isIncBinTree_ofRightSpine_iff.mpr ⟨hvalid', hsp'⟩
  have hlt' : ∀ x ∈ entryLabels (w, Lw) ∪ labelSet R, v < x := fun x hx ↦
    (Finset.mem_union.mp hx).elim (fun hxw ↦ lt_of_lt_of_le hvw (isValidSpineEntry_le hw hxw))
      (hv.2.2.2 x)
  have hnotv : v ∉ entryLabels (w, Lw) ∪ labelSet R := fun h ↦ lt_irrefl v (hlt' v h)
  refine ⟨⟨hinc'.distinctLabels, hinc'.labelSet_eq.symm ▸ hnotv, hinc'.heapOrdered,
    hinc'.labelSet_eq.symm ▸ hlt'⟩, ?_⟩
  ext a; simp only [entryLabels, hinc'.labelSet_eq, Finset.mem_insert, Finset.mem_union]; tauto
private lemma isValidSpine_sublist {xs₁ xs₂ : List (ℕ × BinaryTree ℕ)}
    (hsub : List.Sublist xs₁ xs₂) (h : IsValidSpine xs₂) : IsValidSpine xs₁ :=
  ⟨fun p hp ↦ h.1 p (hsub.subset hp), h.2.1.sublist hsub, h.2.2.sublist (hsub.map Prod.fst)⟩

private lemma isValidSpine_replace_mid {as ms ms' bs : List (ℕ × BinaryTree ℕ)}
    (hv : IsValidSpine (as ++ ms ++ bs)) (hms' : ∀ q ∈ ms', IsValidSpineEntry q)
    (hpw_ms' : ms'.Pairwise (fun p q ↦ Disjoint (entryLabels p) (entryLabels q)))
    (hsp_eq : spineLabels ms' = spineLabels ms)
    (hkeys : ((as ++ ms' ++ bs).map Prod.fst).Pairwise (· < ·)) :
    IsValidSpine (as ++ ms' ++ bs) ∧
      spineLabels (as ++ ms' ++ bs) = spineLabels (as ++ ms ++ bs) := by
  rcases List.pairwise_append.mp hv.2.1 with ⟨hpw_am, hpw_bs, hc_am_bs⟩
  rcases List.pairwise_append.mp hpw_am with ⟨hpw_as, _, hc_as_ms⟩
  refine ⟨⟨fun q hq ↦ ?_, List.pairwise_append.mpr ⟨List.pairwise_append.mpr
    ⟨hpw_as, hpw_ms', fun p hp q hq ↦ ?_⟩, hpw_bs, fun p hp q hq ↦ ?_⟩, hkeys⟩,
    by simp [spineLabels_append, hsp_eq]⟩
  · rcases List.mem_append.mp hq with hqam | hqb
    · exact (List.mem_append.mp hqam).elim
        (fun hqa ↦ hv.1 q (List.mem_append_left _ (List.mem_append_left _ hqa))) (hms' q)
    · exact hv.1 q (List.mem_append_right _ hqb)
  · have hd : Disjoint (entryLabels p) (spineLabels ms') := by
      rw [hsp_eq]; exact disjoint_entryLabels_spineLabels_iff.mpr (hc_as_ms p hp)
    exact disjoint_entryLabels_spineLabels_iff.mp hd q hq
  · rcases List.mem_append.mp hp with hpa | hpm'
    · exact hc_am_bs p (List.mem_append_left _ hpa) q hq
    · have hd : Disjoint (entryLabels q) (spineLabels ms') := by
        rw [hsp_eq]; exact disjoint_entryLabels_spineLabels_iff.mpr fun r hr ↦
          (hc_am_bs r (List.mem_append_right _ hr) q hq).symm
      exact (disjoint_entryLabels_spineLabels_iff.mp hd p hpm').symm

private lemma isJacobiSubtree_ofRightSpine_iff {ys : List (ℕ × BinaryTree ℕ)} :
    IsJacobiSubtree (ofRightSpine ys) ↔
      ∀ p ∈ ys, Even (rightArm p.2).length ∧ IsJacobiSubtree p.2 := by
  induction ys with
  | nil => simp
  | cons p ys ih =>
    rcases p with ⟨v, l⟩
    rw [ofRightSpine_cons, isJacobiSubtree_node_iff, ih, List.forall_mem_cons]; tauto

private lemma isJacobiSubtree_ofRightSpine_insertRightSpine_iff {w : ℕ} {Lw : BinaryTree ℕ}
    {ys : List (ℕ × BinaryTree ℕ)} :
    IsJacobiSubtree (ofRightSpine (insertRightSpine w Lw ys)) ↔
      (Even (rightArm Lw).length ∧ IsJacobiSubtree Lw) ∧ IsJacobiSubtree (ofRightSpine ys) := by
  simp only [isJacobiSubtree_ofRightSpine_iff, mem_insertRightSpine_iff]
  exact ⟨fun h ↦ ⟨h (w, Lw) (Or.inl rfl), fun p hp ↦ h p (Or.inr hp)⟩,
    fun ⟨hw, hys⟩ p hp ↦ hp.elim (fun e ↦ e ▸ hw) (hys p)⟩

private def rightEntryTops (p : ℕ × BinaryTree ℕ) : Finset ℕ :=
  leftTops p.2 ∪ if p.2 = .nil then ∅ else {p.1}
private lemma leftTops_ofRightSpine (ys : List (ℕ × BinaryTree ℕ)) :
    leftTops (ofRightSpine ys) = ys.foldr (fun p acc ↦ rightEntryTops p ∪ acc) ∅ := by
  induction ys with
  | nil => simp
  | cons p ys ih =>
    rcases p with ⟨v, l⟩; ext a
    simp only [ofRightSpine_cons, leftTops_node, ih, List.foldr_cons, rightEntryTops,
      Finset.mem_union]; tauto
private lemma mem_leftTops_ofRightSpine_iff {ys : List (ℕ × BinaryTree ℕ)} {a : ℕ} :
    a ∈ leftTops (ofRightSpine ys) ↔ ∃ p ∈ ys, a ∈ rightEntryTops p := by
  rw [leftTops_ofRightSpine]; induction ys with | nil => simp | cons _ _ ih => simp [ih]
private lemma leftTops_ofRightSpine_perm {ys₁ ys₂ : List (ℕ × BinaryTree ℕ)}
    (hp : ys₁.Perm ys₂) : leftTops (ofRightSpine ys₁) = leftTops (ofRightSpine ys₂) := by
  ext a; simp only [mem_leftTops_ofRightSpine_iff]
  exact ⟨fun ⟨p, hm, ha⟩ ↦ ⟨p, hp.subset hm, ha⟩, fun ⟨p, hm, ha⟩ ↦ ⟨p, hp.symm.subset hm, ha⟩⟩
private lemma leftTops_ofRightSpine_insertRightSpine (w : ℕ) (Lw : BinaryTree ℕ)
    (ys : List (ℕ × BinaryTree ℕ)) :
    leftTops (ofRightSpine (insertRightSpine w Lw ys)) =
      rightEntryTops (w, Lw) ∪ leftTops (ofRightSpine ys) := by
  rw [leftTops_ofRightSpine_perm (insertRightSpine_perm w Lw ys)]
  ext a; simp only [ofRightSpine_cons, leftTops_node, rightEntryTops, Finset.mem_union]; tauto

private lemma leftTops_ofLeftSpine_append_of_ne_nil (xs₁ xs₂ : List (ℕ × BinaryTree ℕ))
    (hxs₂ : xs₂ ≠ []) :
    leftTops (ofLeftSpine (xs₁ ++ xs₂)) =
      xs₁.foldr (fun p acc ↦ {p.1} ∪ leftTops p.2 ∪ acc) ∅ ∪ leftTops (ofLeftSpine xs₂) := by
  induction xs₁ with
  | nil => simp
  | cons p xs₁ ih =>
    rcases p with ⟨v, r⟩
    have hne : ofLeftSpine (xs₁ ++ xs₂) ≠ .nil := by simp [List.append_eq_nil_iff, hxs₂]
    ext a; simp only [List.cons_append, ofLeftSpine_cons, leftTops_node, hne, ↓reduceIte, ih,
      List.foldr_cons, Finset.mem_union]; tauto

private lemma insertRightSpine_append_of_pairwise {w : ℕ} {Lw : BinaryTree ℕ}
    {ys₁ ys₂ : List (ℕ × BinaryTree ℕ)}
    (hpw : ((ys₁ ++ (w, Lw) :: ys₂).map Prod.fst).Pairwise (· < ·)) :
    insertRightSpine w Lw (ys₁ ++ ys₂) = ys₁ ++ (w, Lw) :: ys₂ := by
  induction ys₁ with
  | nil =>
    cases ys₂ with
    | nil => rfl
    | cons q ys₂ =>
      rcases q with ⟨u, Lu⟩
      simp only [List.nil_append, List.map_cons, List.pairwise_cons, List.mem_cons] at hpw
      simp [hpw.1 u (Or.inl rfl)]
  | cons p ys₁ ih =>
    rcases p with ⟨u, Lu⟩
    have hpw2 := (List.pairwise_cons.mp hpw).2
    simp only [List.cons_append, List.map_cons, List.pairwise_cons, List.map_append,
      List.mem_append, List.mem_cons] at hpw
    simp [not_lt_of_gt (hpw.1 w (Or.inr (Or.inl rfl))), ih hpw2]

private lemma span_spec {α : Type*} (p : α → Bool) (xs : List α) :
    (xs.span p).1 ++ (xs.span p).2 = xs ∧
      (∀ a ∈ (xs.span p).1, p a = true) ∧ ∀ b bs, (xs.span p).2 = b :: bs → p b = false := by
  rw [List.span_eq_takeWhile_dropWhile]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases hpx : p x = true
    · simp only [List.takeWhile_cons, List.dropWhile_cons, hpx, ↓reduceIte, List.cons_append,
        List.mem_cons]
      exact ⟨congrArg (x :: ·) ih.1, fun a ha ↦ ha.elim (fun e ↦ e ▸ hpx) (ih.2.1 a), ih.2.2⟩
    · simp [Bool.eq_false_iff.mpr hpx]
private lemma span_eq_of_split {α : Type*} (p : α → Bool) {xs as bs : List α} {b : α}
    (hxs : xs = as ++ b :: bs) (has : ∀ a ∈ as, p a = true) (hb : p b = false) :
    xs.span p = (as, b :: bs) := by
  subst hxs; rw [List.span_eq_takeWhile_dropWhile]
  induction as with
  | nil => simp [hb]
  | cons a as ih =>
    have ih' := ih fun x hx ↦ has x (List.mem_cons_of_mem a hx)
    simp only [Prod.mk.injEq] at ih'; simp [has a List.mem_cons_self, ih'.1, ih'.2]
private lemma span_exists_cons_of_exists {α : Type*} (p : α → Bool) {xs : List α}
    (hex : ∃ b ∈ xs, p b = false) :
    ∃ as b bs, xs.span p = (as, b :: bs) ∧ xs = as ++ b :: bs ∧
      (∀ a ∈ as, p a = true) ∧ p b = false := by
  have hsp := span_spec p xs
  rcases heq : xs.span p with ⟨as, _ | ⟨b, bs⟩⟩
  · rw [heq, List.append_nil] at hsp; obtain ⟨b, hb, hpb⟩ := hex
    have htrue := hsp.2.1 b (hsp.1.symm ▸ hb); simp [htrue] at hpb
  · rw [heq] at hsp; exact ⟨as, b, bs, rfl, hsp.1.symm, hsp.2.1, hsp.2.2 b bs rfl⟩

private lemma span_insertRightSpine_of_mem {m w : ℕ} {Lw : BinaryTree ℕ}
    {ys : List (ℕ × BinaryTree ℕ)} (hm : m ∈ entryLabels (w, Lw))
    (hys : ∀ q ∈ ys, m ∉ entryLabels q) :
    ∃ ys₁ ys₂,
      (insertRightSpine w Lw ys).span (fun p ↦ decide (m ∉ insert p.1 (labelSet p.2))) =
        (ys₁, (w, Lw) :: ys₂) ∧ ys₁ ++ ys₂ = ys := by
  have hm_false : decide (m ∉ insert w (labelSet Lw)) = false :=
    decide_eq_false_iff_not.mpr fun h ↦ h hm
  induction ys with
  | nil => exact ⟨[], [], span_eq_of_split _ rfl (by simp) hm_false, rfl⟩
  | cons q ys ih =>
    rcases q with ⟨u, Lu⟩
    have hmu : decide (m ∉ insert u (labelSet Lu)) = true :=
      decide_eq_true_eq.mpr (hys (u, Lu) List.mem_cons_self)
    simp only [insertRightSpine_cons]; split_ifs
    · exact ⟨[], (u, Lu) :: ys, span_eq_of_split _ rfl (by simp) hm_false, rfl⟩
    · obtain ⟨ys₁, ys₂, hsp, happ⟩ := ih fun q hq ↦ hys q (List.mem_cons_of_mem _ hq)
      have hsp_spec := span_spec (fun p : ℕ × BinaryTree ℕ ↦ decide (m ∉ insert p.1 (labelSet p.2)))
        (insertRightSpine w Lw ys)
      rw [hsp] at hsp_spec
      refine ⟨(u, Lu) :: ys₁, ys₂,
        span_eq_of_split _ (congrArg ((u, Lu) :: ·) hsp_spec.1.symm) ?_ hm_false,
        congrArg ((u, Lu) :: ·) happ⟩
      exact fun a ha ↦ (List.mem_cons.mp ha).elim (fun e ↦ e ▸ hmu) (hsp_spec.2.1 a)

end SpineDecompositions

/-! ### 2. Forward transformations `alphaStep`, `betaStep`, `phiTransform`, and Figure `fig:phi` -/

section ForwardTransformAndExample

/-- Single step of the initial transformation moving the subtree rooted at the target right-chain
node (containing the maximum label of `T`, without its right subtree) from the right spine of the
topmost host node on the left arm onto the right spine of its parent. -/
@[expose] def alphaStep (T : BinaryTree ℕ) : BinaryTree ℕ × ℕ :=
  match leftSpine T with
  | [] => (.nil, 0)
  | (x, r₀) :: rest =>
    match rest.span (fun p ↦ decide (maxLabel T ∉ labelSet p.2)) with
    | (mid, (y, ry) :: suf) =>
      match (rightSpine ry).span
          (fun p ↦ decide (maxLabel T ∉ insert p.1 (labelSet p.2))) with
      | (ys₁, (z₀, lz₀) :: ys₂) =>
        let p₁ := ((x, r₀) :: mid).getLast (List.cons_ne_nil _ _)
        (ofLeftSpine (((x, r₀) :: mid).dropLast ++
          (p₁.1, ofRightSpine (insertRightSpine z₀ lz₀ (rightSpine p₁.2))) ::
          (y, ofRightSpine (ys₁ ++ ys₂)) :: suf), p₁.1)
      | (_, []) => (T, x)
    | (_, []) => (T, x)

/-- Single step of the upward propagation transformation removing `(z, L)` from the left arm of `U`
and inserting `z` (with `L` attached as its left subtree) into the right spine of `z`'s parent,
returning the updated tree and parent label. -/
@[expose] def betaStep (U : BinaryTree ℕ) (z : ℕ) : BinaryTree ℕ × ℕ :=
  match leftSpine U with
  | [] => (.nil, z)
  | (x, r₀) :: rest =>
    match rest.span (fun p ↦ decide (p.1 ≠ z)) with
    | (mid, (zf, lz) :: suf) =>
      let p' := ((x, r₀) :: mid).getLast (List.cons_ne_nil _ _)
      (ofLeftSpine (((x, r₀) :: mid).dropLast ++
        (p'.1, ofRightSpine (insertRightSpine zf lz (rightSpine p'.2))) :: suf), p'.1)
    | (_, []) => (U, z)

/-- The root-repair transformation on binary trees: fixes trees whose root is an André I node, and
otherwise applies `alphaStep` followed by `betaStep` until the active parent reaches the root. -/
@[expose] def phiTransform (T : BinaryTree ℕ) : BinaryTree ℕ :=
  if IsAndreINode T then T
  else match T with
    | .nil => .nil
    | .node x _ _ =>
      let p := alphaStep T
      (((fun q : BinaryTree ℕ × ℕ ↦
          if q.2 = x then q else betaStep q.1 q.2)^[(leftSpine p.1).length] p)).1

/-- Single step of the inverse recovery procedure for `phiTransform`. -/
@[expose] def recoverStep (U : BinaryTree ℕ) : BinaryTree ℕ :=
  match (leftSpine U).span (fun p ↦ decide (maxLabel U ∉ labelSet p.2)) with
  | (pre, (u, ru) :: (v, rv) :: suf) =>
    match (rightSpine ru).span
        (fun p ↦ decide (maxLabel U ∉ insert p.1 (labelSet p.2))) with
    | (ys₁, (w, lw) :: ys₂) =>
      if v < w then
        ofLeftSpine (pre ++ (u, ofRightSpine (ys₁ ++ ys₂)) ::
          (v, ofRightSpine (insertRightSpine w lw (rightSpine rv))) :: suf)
      else
        ofLeftSpine (pre ++ (u, ofRightSpine (ys₁ ++ ys₂)) :: (w, lw) :: (v, rv) :: suf)
    | (_, []) => U
  | _ => U

/-- Explicit left inverse to `phiTransform` on Jacobi trees, iterating `recoverStep` until the
structural Jacobi subtree condition is restored. -/
@[expose] def phiTransformInv (U : BinaryTree ℕ) : BinaryTree ℕ :=
  (fun cur ↦ if IsJacobiSubtree cur then cur else recoverStep cur)^[U.numNodes] U

@[simp] theorem phiTransform_nil : phiTransform .nil = .nil := by simp [phiTransform]
theorem phiTransform_eq_self_of_isAndreINode {T : BinaryTree ℕ} (h : IsAndreINode T) :
    phiTransform T = T := by simp [phiTransform, h]

private lemma head_fst_replace_last (x : ℕ) (r₀ : BinaryTree ℕ)
    (mid : List (ℕ × BinaryTree ℕ)) (r' : BinaryTree ℕ) (tail : List (ℕ × BinaryTree ℕ)) :
    (((x, r₀) :: mid).dropLast ++
      ((((x, r₀) :: mid).getLast (List.cons_ne_nil _ _)).1, r') :: tail).head?.map Prod.fst =
        some x := by cases mid <;> simp

private lemma numNodes_alphaStep (T : BinaryTree ℕ) : (alphaStep T).1.numNodes = T.numNodes := by
  unfold alphaStep; rcases hls : leftSpine T with _ | ⟨⟨x, r₀⟩, rest⟩
  · rw [← ofLeftSpine_leftSpine T, hls]; rfl
  · dsimp only
    have hsp1 := (span_spec (fun p ↦ decide (maxLabel T ∉ labelSet p.2)) rest).1
    rcases h1 : rest.span (fun p ↦ decide (maxLabel T ∉ labelSet p.2))
      with ⟨mid, _ | ⟨⟨y, ry⟩, suf⟩⟩
    · rw [h1]
    · rw [h1] at hsp1 ⊢; dsimp only
      have hsp2 :=
        (span_spec (fun p ↦ decide (maxLabel T ∉ insert p.1 (labelSet p.2))) (rightSpine ry)).1
      rcases h2 : (rightSpine ry).span
        (fun p ↦ decide (maxLabel T ∉ insert p.1 (labelSet p.2)))
        with ⟨ys₁, _ | ⟨⟨z₀, lz₀⟩, ys₂⟩⟩
      · rw [h2]
      · rw [h2] at hsp2 ⊢; simp only
        have hab := List.dropLast_append_getLast (l := (x, r₀) :: mid) (List.cons_ne_nil _ _)
        have hT : T = ofLeftSpine (((x, r₀) :: mid).dropLast ++
            [((x, r₀) :: mid).getLast (List.cons_ne_nil _ _)] ++ (y, ry) :: suf) := by
          rw [hab, List.cons_append, hsp1, ← hls, ofLeftSpine_leftSpine]
        have hry : ry.numNodes = 1 + lz₀.numNodes + (ofRightSpine (ys₁ ++ ys₂)).numNodes := by
          conv_lhs => rw [← ofRightSpine_rightSpine ry, ← hsp2]
          simp only [numNodes_ofRightSpine, List.map_append, List.map_cons, List.sum_append,
            List.sum_cons]; omega
        conv_rhs => rw [hT]
        simp only [numNodes_ofLeftSpine, numNodes_ofRightSpine_insertRightSpine,
          ofRightSpine_rightSpine, List.map_append, List.map_cons, List.map_nil, List.sum_append,
          List.sum_cons, List.sum_nil, hry]; omega

private lemma numNodes_betaStep (U : BinaryTree ℕ) (z : ℕ) :
    (betaStep U z).1.numNodes = U.numNodes := by
  unfold betaStep; rcases hls : leftSpine U with _ | ⟨⟨x, r₀⟩, rest⟩
  · rw [← ofLeftSpine_leftSpine U, hls]; rfl
  · dsimp only; have hsp := (span_spec (fun p ↦ decide (p.1 ≠ z)) rest).1
    rcases h1 : rest.span (fun p ↦ decide (p.1 ≠ z)) with ⟨mid, _ | ⟨⟨zf, lz⟩, suf⟩⟩
    · rw [h1]
    · rw [h1] at hsp ⊢; simp only
      have hab := List.dropLast_append_getLast (l := (x, r₀) :: mid) (List.cons_ne_nil _ _)
      have hU : U = ofLeftSpine (((x, r₀) :: mid).dropLast ++
          [((x, r₀) :: mid).getLast (List.cons_ne_nil _ _)] ++ (zf, lz) :: suf) := by
        rw [hab, List.cons_append, hsp, ← hls, ofLeftSpine_leftSpine]
      conv_rhs => rw [hU]
      simp only [numNodes_ofLeftSpine, numNodes_ofRightSpine_insertRightSpine,
        ofRightSpine_rightSpine, List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil]; omega

@[simp] theorem numNodes_phiTransform (T : BinaryTree ℕ) :
    (phiTransform T).numNodes = T.numNodes := by
  unfold phiTransform; split_ifs
  · rfl
  · cases T with
    | nil => rfl
    | node x l r =>
      have hiter : ∀ (n : ℕ) (q : BinaryTree ℕ × ℕ),
          (((fun q : BinaryTree ℕ × ℕ ↦
              if q.2 = x then q else betaStep q.1 q.2)^[n] q)).1.numNodes = q.1.numNodes := by
        intro n; induction n with
        | zero => intro q; rfl
        | succ n ih =>
          intro q; rw [Function.iterate_succ_apply, ih]; split_ifs
          · rfl
          · exact numNodes_betaStep q.1 q.2
      dsimp only; rw [hiter, numNodes_alphaStep]

private lemma head_fst_alphaStep (x : ℕ) (l r : BinaryTree ℕ) :
    ((leftSpine (alphaStep (.node x l r)).1).head?).map Prod.fst = some x := by
  unfold alphaStep; rw [leftSpine_node]; dsimp only
  rcases h1 : (leftSpine l).span
      (fun p ↦ decide (maxLabel (.node x l r) ∉ labelSet p.2)) with ⟨mid, _ | ⟨⟨y, ry⟩, suf⟩⟩
  · rw [h1]; simp
  · rw [h1]; dsimp only
    rcases h2 : (rightSpine ry).span
      (fun p ↦ decide (maxLabel (.node x l r) ∉ insert p.1 (labelSet p.2)))
      with ⟨ys₁, _ | ⟨⟨z₀, lz₀⟩, ys₂⟩⟩
    · rw [h2]; simp
    · rw [h2]; simp only [leftSpine_ofLeftSpine]; exact head_fst_replace_last x r mid _ _
private lemma head_fst_betaStep {U : BinaryTree ℕ} {x : ℕ} (z : ℕ)
    (hU : ((leftSpine U).head?).map Prod.fst = some x) :
    ((leftSpine (betaStep U z).1).head?).map Prod.fst = some x := by
  unfold betaStep; rcases hls : leftSpine U with _ | ⟨⟨x₀, r₀⟩, rest⟩
  · rw [hls] at hU; simp at hU
  · rw [hls] at hU; simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hU
    subst x₀; dsimp only
    rcases h1 : rest.span (fun p ↦ decide (p.1 ≠ z)) with ⟨mid, _ | ⟨⟨zf, lz⟩, suf⟩⟩
    · rw [h1]; simp [hls]
    · rw [h1]; simp only [leftSpine_ofLeftSpine]; exact head_fst_replace_last x r₀ mid _ _

/-- The root label of a nonempty binary tree is preserved by `phiTransform`. -/
theorem exists_phiTransform_node (x : ℕ) (l r : BinaryTree ℕ) :
    ∃ L R, phiTransform (.node x l r) = .node x L R := by
  have hhead : ((leftSpine (phiTransform (.node x l r))).head?).map Prod.fst = some x := by
    unfold phiTransform; split_ifs
    · simp
    · have hiter : ∀ (n : ℕ) (q : BinaryTree ℕ × ℕ), ((leftSpine q.1).head?).map Prod.fst = some x →
          ((leftSpine (((fun q : BinaryTree ℕ × ℕ ↦
              if q.2 = x then q else betaStep q.1 q.2)^[n] q)).1).head?).map Prod.fst = some x := by
        intro n; induction n with
        | zero => intro q hq; exact hq
        | succ n ih =>
          intro q hq; rw [Function.iterate_succ_apply]; refine ih _ ?_; split_ifs
          · exact hq
          · exact head_fst_betaStep q.2 hq
      exact hiter _ _ (head_fst_alphaStep x l r)
  cases hphi : phiTransform (.node x l r) with
  | nil => rw [hphi] at hhead; simp at hhead
  | node x' L R =>
    rw [hphi] at hhead
    simp only [leftSpine_node, List.head?_cons, Option.map_some, Option.some.injEq] at hhead
    subst hhead; exact ⟨L, R, rfl⟩

@[simp] theorem phiTransform_eq_nil_iff {T : BinaryTree ℕ} : phiTransform T = .nil ↔ T = .nil := by
  cases T with
  | nil => simp
  | node x l r => obtain ⟨L, R, h⟩ := exists_phiTransform_node x l r; simp [h]

/-- Starting Jacobi tree `T` on `{1, ..., 19}` for the step-by-step `phiTransform` example. -/
@[expose] def figPhiT0 : BinaryTree ℕ :=
  .node 1 (.node 2 (.node 4
    (.node 5 (.node 12 .nil (.node 16 .nil .nil))
      (.node 13 (.node 15 .nil (.node 19 .nil .nil)) (.node 17 .nil (.node 18 .nil .nil))))
    (.node 6 (.node 9 .nil (.node 10 (.node 11 .nil (.node 14 .nil .nil)) .nil)) .nil))
    (.node 3 .nil .nil)) (.node 7 .nil (.node 8 .nil .nil))

/-- Intermediate tree obtained after applying `alphaStep` to `figPhiT0`. -/
@[expose] def figPhiT1 : BinaryTree ℕ :=
  .node 1 (.node 2 (.node 4
    (.node 5 (.node 12 .nil (.node 16 .nil .nil)) (.node 17 .nil (.node 18 .nil .nil)))
    (.node 6 (.node 9 .nil (.node 10 (.node 11 .nil (.node 14 .nil .nil)) .nil))
      (.node 13 (.node 15 .nil (.node 19 .nil .nil)) .nil)))
    (.node 3 .nil .nil)) (.node 7 .nil (.node 8 .nil .nil))

/-- Intermediate tree obtained after applying the first `betaStep` to `figPhiT1`. -/
@[expose] def figPhiT2 : BinaryTree ℕ :=
  .node 1 (.node 2
    (.node 5 (.node 12 .nil (.node 16 .nil .nil)) (.node 17 .nil (.node 18 .nil .nil)))
    (.node 3 .nil (.node 4
      (.node 6 (.node 9 .nil (.node 10 (.node 11 .nil (.node 14 .nil .nil)) .nil))
        (.node 13 (.node 15 .nil (.node 19 .nil .nil)) .nil)) .nil)))
    (.node 7 .nil (.node 8 .nil .nil))

/-- Final transformed tree `phiTransform figPhiT0` obtained after the second `betaStep`. -/
@[expose] def figPhiFinal : BinaryTree ℕ :=
  .node 1 (.node 5 (.node 12 .nil (.node 16 .nil .nil)) (.node 17 .nil (.node 18 .nil .nil)))
    (.node 2 (.node 3 .nil (.node 4
      (.node 6 (.node 9 .nil (.node 10 (.node 11 .nil (.node 14 .nil .nil)) .nil))
        (.node 13 (.node 15 .nil (.node 19 .nil .nil)) .nil)) .nil))
      (.node 7 .nil (.node 8 .nil .nil)))

/-- Concrete step-by-step verification of `alphaStep`, `betaStep`, `phiTransform`, `orcStar`,
`recoverStep`, and `phiTransformInv` on `figPhiT0`. -/
theorem fig_phi_checks :
    IsJacobiTree (posRange 19) figPhiT0 ∧ alphaStep figPhiT0 = (figPhiT1, 4) ∧
      betaStep figPhiT1 4 = (figPhiT2, 2) ∧ betaStep figPhiT2 2 = (figPhiFinal, 1) ∧
      phiTransform figPhiT0 = figPhiFinal ∧ orcStar figPhiT1 = 2 ∧
      orcStar figPhiT2 = 2 ∧ orcStar figPhiFinal = 1 ∧
      IsAndreINode figPhiFinal ∧ ¬ IsJacobiSubtree figPhiFinal ∧
      leftTops figPhiFinal = leftTops figPhiT0 ∧ firstTree? figPhiFinal = firstTree? figPhiT0 ∧
      recoverStep figPhiFinal = figPhiT2 ∧ recoverStep figPhiT2 = figPhiT1 ∧
      recoverStep figPhiT1 = figPhiT0 ∧ phiTransformInv figPhiFinal = figPhiT0 := by decide

@[simp] theorem phiTransform_figPhiT0 : phiTransform figPhiT0 = figPhiFinal :=
  fig_phi_checks.2.2.2.2.1

end ForwardTransformAndExample

/-! ### 3. Stage invariants, Lemma `lem-phi`, and Lemma `lem-phi-reverse` -/

section MainPropertiesAndReversibility

private lemma maxLabel_eq_of_labelSet_eq {T₁ T₂ : BinaryTree ℕ}
    (h : labelSet T₁ = labelSet T₂) : maxLabel T₁ = maxLabel T₂ := by simp only [maxLabel_def, h]
private lemma even_of_odd_succ {a b : ℕ} (h : Odd a) (hab : b = a + 1) : Even b := by
  rcases h with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩

private lemma jacobi_leftSpine_tail :
    ∀ {x : ℕ} {r₀ : BinaryTree ℕ} {rest : List (ℕ × BinaryTree ℕ)},
      IsJacobiSubtree (.node x (ofLeftSpine rest) r₀) →
        IsJacobiSubtree r₀ ∧ ∀ p ∈ rest, Odd (rightArm p.2).length ∧ IsJacobiSubtree p.2
  | _, _, [], h => ⟨(isJacobiSubtree_node_iff _ _ _).mp h |>.2.2, by simp⟩
  | x, r₀, (a, ra) :: rest, h => by
    rw [ofLeftSpine_cons, isJacobiSubtree_node_iff] at h
    rcases h with ⟨⟨k, hk⟩, hsub, hr₀⟩; rw [rightArm_node, List.length_cons] at hk
    have hod : Odd (rightArm ra).length := ⟨k - 1, by omega⟩
    have ih := jacobi_leftSpine_tail hsub
    exact ⟨hr₀, List.forall_mem_cons.mpr ⟨⟨hod, ih.1⟩, ih.2⟩⟩

private lemma not_isJacobiSubtree_of_leftSpine_odd (pre : List (ℕ × BinaryTree ℕ))
    (u : ℕ) (ru : BinaryTree ℕ) (tail : List (ℕ × BinaryTree ℕ))
    (hodd : Odd (rightArm (ofLeftSpine tail)).length) :
    ¬ IsJacobiSubtree (ofLeftSpine (pre ++ (u, ru) :: tail)) := by
  induction pre with
  | nil =>
    rw [List.nil_append, ofLeftSpine_cons, isJacobiSubtree_node_iff]
    rintro ⟨⟨k, hk⟩, _, _⟩; rcases hodd with ⟨j, hj⟩; omega
  | cons p pre ih =>
    rcases p with ⟨a, ra⟩
    rw [List.cons_append, ofLeftSpine_cons, isJacobiSubtree_node_iff]; exact fun h ↦ ih h.2.1

private lemma alphaStep_eq_of_splits {x : ℕ} {l r₀ : BinaryTree ℕ}
    {mid pre suf : List (ℕ × BinaryTree ℕ)} {z₁ y : ℕ} {rprev ry : BinaryTree ℕ}
    {ys₁ ys₂ : List (ℕ × BinaryTree ℕ)} {z₀ : ℕ} {lz₀ : BinaryTree ℕ}
    (hsp1 : (leftSpine l).span (fun p ↦ decide (maxLabel (.node x l r₀) ∉ labelSet p.2)) =
      (mid, (y, ry) :: suf)) (habove : (x, r₀) :: mid = pre ++ [(z₁, rprev)])
    (hsp2 : (rightSpine ry).span
        (fun p ↦ decide (maxLabel (.node x l r₀) ∉ insert p.1 (labelSet p.2))) =
      (ys₁, (z₀, lz₀) :: ys₂)) :
    alphaStep (.node x l r₀) = (ofLeftSpine (pre ++
      (z₁, ofRightSpine (insertRightSpine z₀ lz₀ (rightSpine rprev))) ::
      (y, ofRightSpine (ys₁ ++ ys₂)) :: suf), z₁) := by
  unfold alphaStep; rw [leftSpine_node]; dsimp only; rw [hsp1]; dsimp only; rw [hsp2]; dsimp only
  have hdrop : ((x, r₀) :: mid).dropLast = pre := by rw [habove, List.dropLast_concat]
  have hlast : ((x, r₀) :: mid).getLast (List.cons_ne_nil _ _) = (z₁, rprev) := by simp [habove]
  simp only [hdrop, hlast]

private lemma betaStep_eq_of_split {U : BinaryTree ℕ} {x z z' : ℕ} {r₀ rz' lz : BinaryTree ℕ}
    {pre' pre_tail suf : List (ℕ × BinaryTree ℕ)}
    (hls : leftSpine U = (x, r₀) :: (pre_tail ++ (z, lz) :: suf))
    (hsp : (pre_tail ++ (z, lz) :: suf).span (fun p ↦ decide (p.1 ≠ z)) =
      (pre_tail, (z, lz) :: suf)) (habove : (x, r₀) :: pre_tail = pre' ++ [(z', rz')]) :
    betaStep U z = (ofLeftSpine (pre' ++
      (z', ofRightSpine (insertRightSpine z lz (rightSpine rz'))) :: suf), z') := by
  unfold betaStep; rw [hls]; dsimp only; rw [hsp]; dsimp only
  have hdrop : ((x, r₀) :: pre_tail).dropLast = pre' := by rw [habove, List.dropLast_concat]
  have hlast : ((x, r₀) :: pre_tail).getLast (List.cons_ne_nil _ _) = (z', rz') := by simp [habove]
  simp only [hdrop, hlast]

private lemma recoverStep_eq_of_splits {U : BinaryTree ℕ} {m : ℕ}
    {pre suf : List (ℕ × BinaryTree ℕ)} {u v : ℕ} {ru rv : BinaryTree ℕ}
    {ys₁ ys₂ : List (ℕ × BinaryTree ℕ)} {w : ℕ} {lw : BinaryTree ℕ} (hm : maxLabel U = m)
    (hsp1 : (leftSpine U).span (fun p ↦ decide (m ∉ labelSet p.2)) =
      (pre, (u, ru) :: (v, rv) :: suf))
    (hsp2 : (rightSpine ru).span (fun p ↦ decide (m ∉ insert p.1 (labelSet p.2))) =
      (ys₁, (w, lw) :: ys₂)) :
    recoverStep U = if v < w then
        ofLeftSpine (pre ++ (u, ofRightSpine (ys₁ ++ ys₂)) ::
          (v, ofRightSpine (insertRightSpine w lw (rightSpine rv))) :: suf)
      else ofLeftSpine (pre ++ (u, ofRightSpine (ys₁ ++ ys₂)) :: (w, lw) :: (v, rv) :: suf) := by
  unfold recoverStep; rw [hm, hsp1]; dsimp only; rw [hsp2]

/-- Inductive invariant on intermediate spine configurations `(pre, z, L, y, ry', suf)` produced
after `alphaStep` and each subsequent `betaStep` on a Jacobi tree `T` with `¬ IsAndreINode T`. -/
private structure PhiStage (S : Finset ℕ) (T : BinaryTree ℕ) (x steps : ℕ)
    (pre : List (ℕ × BinaryTree ℕ)) (z : ℕ) (L : BinaryTree ℕ)
    (y : ℕ) (ry' : BinaryTree ℕ) (suf : List (ℕ × BinaryTree ℕ)) : Prop where
  labelSet_T : labelSet T = S
  inc : IsIncBinTree S (ofLeftSpine (pre ++ (z, L) :: (y, ry') :: suf))
  tops_eq : leftTops (ofLeftSpine (pre ++ (z, L) :: (y, ry') :: suf)) = leftTops T
  first_eq : firstTree? (ofLeftSpine (pre ++ (z, L) :: (y, ry') :: suf)) = firstTree? T
  head_x : ((pre ++ [(z, L)]).head?).map Prod.fst = some x
  mem_max_L : maxLabel T ∈ labelSet L
  jacobi_L : IsJacobiSubtree L
  even_L_of_pre : pre ≠ [] → Even (rightArm L).length
  pre_no_max : ∀ q ∈ pre, maxLabel T ∉ entryLabels q
  pre_jacobi : ∀ q ∈ pre, IsJacobiSubtree q.2
  pre_tail_odd : ∀ q ∈ pre.tail, Odd (rightArm q.2).length
  odd_Y : Odd (rightArm (ofLeftSpine ((y, ry') :: suf))).length
  jacobi_Y : IsJacobiSubtree (ofLeftSpine ((y, ry') :: suf))
  recover_iter : ∀ fuel ≥ steps,
    (fun cur ↦ if IsJacobiSubtree cur then cur else recoverStep cur)^[fuel]
      (ofLeftSpine (pre ++ (z, L) :: (y, ry') :: suf)) = T

private lemma iterate_if_isJacobiSubtree_of_true {T : BinaryTree ℕ} (h : IsJacobiSubtree T)
    (k : ℕ) :
    (fun cur ↦ if IsJacobiSubtree cur then cur else recoverStep cur)^[k] T = T := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply]; simp only [h, ↓reduceIte]; exact ih

private lemma alphaStep_stage_aux {S : Finset ℕ} {x : ℕ} {l r₀ : BinaryTree ℕ}
    {mid pre suf : List (ℕ × BinaryTree ℕ)} {z₁ y : ℕ} {rprev ry : BinaryTree ℕ}
    {ys₁ ys₂ : List (ℕ × BinaryTree ℕ)} {z₀ : ℕ} {lz₀ L₂ ry' : BinaryTree ℕ}
    (hT : IsJacobiTree S (.node x l r₀))
    (hsp1 : (leftSpine l).span (fun p ↦ decide (maxLabel (.node x l r₀) ∉ labelSet p.2)) =
      (mid, (y, ry) :: suf)) (hrest_eq : leftSpine l = mid ++ (y, ry) :: suf)
    (hm_ry : maxLabel (.node x l r₀) ∈ labelSet ry) (habove : (x, r₀) :: mid = pre ++ [(z₁, rprev)])
    (hsp2 : (rightSpine ry).span
        (fun p ↦ decide (maxLabel (.node x l r₀) ∉ insert p.1 (labelSet p.2))) =
      (ys₁, (z₀, lz₀) :: ys₂)) (hrs_eq : rightSpine ry = ys₁ ++ (z₀, lz₀) :: ys₂)
    (hm_z₀ : maxLabel (.node x l r₀) ∈ entryLabels (z₀, lz₀))
    (hL₂ : L₂ = ofRightSpine (insertRightSpine z₀ lz₀ (rightSpine rprev)))
    (hry' : ry' = ofRightSpine (ys₁ ++ ys₂)) :
    alphaStep (.node x l r₀) = (ofLeftSpine (pre ++ (z₁, L₂) :: (y, ry') :: suf), z₁) ∧
      PhiStage S (.node x l r₀) x 1 pre z₁ L₂ y ry' suf := by
  have hls_eq : ofLeftSpine ((x, r₀) :: leftSpine l) = .node x l r₀ := by simp
  have hfull_eq : (x, r₀) :: leftSpine l = pre ++ [(z₁, rprev), (y, ry)] ++ suf := by
    rw [hrest_eq, ← List.cons_append, habove]; simp [List.append_assoc]
  have hinc_ls := isIncBinTree_ofLeftSpine_iff.mp (hls_eq.symm ▸ hT.incBinTree)
  have hvalid_full : IsValidSpine (pre ++ [(z₁, rprev), (y, ry)] ++ suf) := hfull_eq ▸ hinc_ls.1
  have hjac_ls := jacobi_leftSpine_tail (ofLeftSpine_leftSpine l ▸ hT.subtree)
  have hm_mem_p₁ : (z₁, rprev) ∈ (x, r₀) :: leftSpine l := by rw [hfull_eq]; simp
  have hm_mem_y : (y, ry) ∈ (x, r₀) :: leftSpine l := by rw [hfull_eq]; simp
  have hvalid_p₁ : IsValidSpineEntry (z₁, rprev) := hinc_ls.1.1 _ hm_mem_p₁
  have hvalid_y : IsValidSpineEntry (y, ry) := hinc_ls.1.1 _ hm_mem_y
  have hinc_ry : IsValidSpine (ys₁ ++ (z₀, lz₀) :: ys₂) ∧
      spineLabels (ys₁ ++ (z₀, lz₀) :: ys₂) = labelSet ry := by
    rw [← hrs_eq, ← isIncBinTree_ofRightSpine_iff, ofRightSpine_rightSpine]
    exact ⟨hvalid_y.1, hvalid_y.2.2.1, rfl⟩
  have hvalid_z₀ : IsValidSpineEntry (z₀, lz₀) := hinc_ry.1.1 (z₀, lz₀) (by simp)
  have hsub_ry' : List.Sublist (ys₁ ++ ys₂) (ys₁ ++ (z₀, lz₀) :: ys₂) :=
    (List.sublist_cons_self (z₀, lz₀) ys₂).append_left ys₁
  have hinc_ry' : IsIncBinTree (spineLabels (ys₁ ++ ys₂)) ry' :=
    hry' ▸ isIncBinTree_ofRightSpine_iff.mpr ⟨isValidSpine_sublist hsub_ry' hinc_ry.1, rfl⟩
  have hry'_sub : labelSet ry' ⊆ labelSet ry := fun a ha ↦ by
    rw [hry', labelSet_ofRightSpine] at ha; rw [← hinc_ry.2]
    obtain ⟨q, hq, haq⟩ := mem_spineLabels_iff.mp ha
    exact mem_spineLabels_iff.mpr ⟨q, hsub_ry'.subset hq, haq⟩
  have hvalid_y' : IsValidSpineEntry (y, ry') :=
    ⟨hinc_ry'.distinctLabels, fun h ↦ hvalid_y.2.1 (hry'_sub h),
      hinc_ry'.heapOrdered, fun a ha ↦ hvalid_y.2.2.2 a (hry'_sub ha)⟩
  have hz₀_sub_ry : entryLabels (z₀, lz₀) ⊆ entryLabels (y, ry) := fun a ha ↦
    Finset.mem_insert_of_mem (hinc_ry.2 ▸ mem_spineLabels_iff.mpr ⟨(z₀, lz₀), by simp, ha⟩)
  have hp₁_y_disj : Disjoint (entryLabels (z₁, rprev)) (entryLabels (y, ry)) :=
    (List.pairwise_cons.mp
      (List.pairwise_append.mp (List.pairwise_append.mp hvalid_full.2.1).1).2.1).1
      (y, ry) List.mem_cons_self
  have hz₁_lt_y : z₁ < y := by
    have hpw := hvalid_full.2.2
    simp only [List.map_append, List.pairwise_append, List.map_cons, List.pairwise_cons] at hpw
    exact hpw.1.2.1.1 y List.mem_cons_self
  have hy_lt_z₀ : y < z₀ := hvalid_y.2.2.2 z₀
    (hinc_ry.2 ▸ mem_spineLabels_iff.mpr ⟨(z₀, lz₀), by simp, Finset.mem_insert_self _ _⟩)
  obtain ⟨hvalid_p₁', hentry_p₁'⟩ := isValidSpineEntry_of_insertRightSpine hvalid_p₁ hvalid_z₀
    (hp₁_y_disj.symm.mono hz₀_sub_ry fun _ ↦ Finset.mem_insert_of_mem) (lt_trans hz₁_lt_y hy_lt_z₀)
  rw [← hL₂] at hvalid_p₁' hentry_p₁'
  have hentry_split_y : entryLabels (y, ry) = entryLabels (z₀, lz₀) ∪ entryLabels (y, ry') := by
    ext a; simp only [entryLabels, hry', labelSet_ofRightSpine, ← hinc_ry.2, spineLabels_append,
      spineLabels_cons, Finset.mem_insert, Finset.mem_union]; tauto
  have hdisj_z₀_ry' : Disjoint (entryLabels (z₀, lz₀)) (entryLabels (y, ry')) := by
    change Disjoint (entryLabels (z₀, lz₀)) (insert y (labelSet ry'))
    rw [Finset.disjoint_insert_right]; refine ⟨fun hy_in ↦ hvalid_y.2.1 ?_, ?_⟩
    · rcases Finset.mem_insert.mp (hz₀_sub_ry hy_in) with _ | h
      · exact (Finset.mem_insert.mp hy_in).elim (fun e ↦ absurd e (ne_of_lt hy_lt_z₀))
          fun h2 ↦ absurd (hvalid_z₀.2.2.2 _ h2) (not_lt_of_gt hy_lt_z₀)
      · exact h
    · rw [hry', labelSet_ofRightSpine, spineLabels_append, Finset.disjoint_union_right]
      rcases List.pairwise_append.mp hinc_ry.1.2.1 with ⟨_, h2, h3⟩
      rw [List.pairwise_cons] at h2
      exact ⟨disjoint_entryLabels_spineLabels_iff.mpr fun q hq ↦
        (h3 q hq _ List.mem_cons_self).symm, disjoint_entryLabels_spineLabels_iff.mpr h2.1⟩
  have hms_disj : Disjoint (entryLabels (z₁, L₂)) (entryLabels (y, ry')) := by
    rw [hentry_p₁', Finset.disjoint_union_left]
    exact ⟨hp₁_y_disj.mono_right (hentry_split_y ▸ Finset.subset_union_right), hdisj_z₀_ry'⟩
  have hkeys_eq : (pre ++ [(z₁, L₂), (y, ry')] ++ suf).map Prod.fst =
      (pre ++ [(z₁, rprev), (y, ry)] ++ suf).map Prod.fst := by simp
  obtain ⟨hvalid_sp₁, hsp₁_eq⟩ := isValidSpine_replace_mid hvalid_full
    (fun q hq ↦ (List.mem_cons.mp hq).elim (· ▸ hvalid_p₁')
      (fun hq' ↦ List.mem_singleton.mp hq' ▸ hvalid_y'))
    (List.pairwise_cons.mpr ⟨fun q hq ↦ List.mem_singleton.mp hq ▸ hms_disj,
      List.pairwise_singleton _ _⟩)
    (by ext a; simp only [spineLabels_cons, spineLabels_nil, hentry_p₁', hentry_split_y,
          Finset.mem_union, Finset.notMem_empty]; tauto)
    (hkeys_eq ▸ hvalid_full.2.2)
  have hinc_U₁ : IsIncBinTree S (ofLeftSpine (pre ++ (z₁, L₂) :: (y, ry') :: suf)) := by
    simpa [List.append_assoc] using
      isIncBinTree_ofLeftSpine_iff.mpr ⟨hvalid_sp₁, hsp₁_eq.trans (hfull_eq ▸ hinc_ls.2)⟩
  have htops_U₁ : leftTops (ofLeftSpine (pre ++ (z₁, L₂) :: (y, ry') :: suf)) =
      leftTops (.node x l r₀) := by
    have h1 : (x, r₀) :: leftSpine l = pre ++ ((z₁, rprev) :: (y, ry) :: suf) := by
      simp [hfull_eq, List.append_assoc]
    rw [← hls_eq, h1,
      leftTops_ofLeftSpine_append_of_ne_nil pre ((z₁, L₂) :: (y, ry') :: suf) (by simp),
      leftTops_ofLeftSpine_append_of_ne_nil pre ((z₁, rprev) :: (y, ry) :: suf) (by simp)]
    have htop_L₂ : leftTops L₂ = rightEntryTops (z₀, lz₀) ∪ leftTops rprev := by
      rw [hL₂, leftTops_ofRightSpine_insertRightSpine, ofRightSpine_rightSpine]
    have htop_ry : leftTops ry = rightEntryTops (z₀, lz₀) ∪ leftTops ry' := by
      conv_lhs => rw [← ofRightSpine_rightSpine ry, hrs_eq]
      rw [leftTops_ofRightSpine_perm (List.perm_middle (l₁ := ys₁) (a := (z₀, lz₀)) (l₂ := ys₂)),
        hry']
      ext a; simp only [ofRightSpine_cons, leftTops_node, rightEntryTops, Finset.mem_union]; tauto
    ext a; simp only [ofLeftSpine_cons, leftTops_node, reduceCtorEq, ↓reduceIte, htop_L₂, htop_ry,
      Finset.mem_union]; tauto
  have hfirst_U₁ : firstTree? (ofLeftSpine (pre ++ (z₁, L₂) :: (y, ry') :: suf)) =
      firstTree? (.node x l r₀) := by
    rw [← hls_eq, firstTree?_ofLeftSpine, firstTree?_ofLeftSpine, hfull_eq]
    simp [List.append_assoc]
  have hy_in_rest : (y, ry) ∈ leftSpine l := by rw [hrest_eq]; simp
  have hjac_ry := (hjac_ls.2 (y, ry) hy_in_rest).2
  have hjac_z₀ := isJacobiSubtree_ofRightSpine_iff.mp (ofRightSpine_rightSpine ry ▸ hjac_ry)
    (z₀, lz₀) (by rw [hrs_eq]; simp)
  have hjac_ry' : IsJacobiSubtree ry' := hry' ▸ isJacobiSubtree_ofRightSpine_iff.mpr fun q hq ↦
    isJacobiSubtree_ofRightSpine_iff.mp (ofRightSpine_rightSpine ry ▸ hjac_ry) q
      (hrs_eq ▸ hsub_ry'.subset hq)
  have hp₁_jac : IsJacobiSubtree rprev := (List.mem_cons.mp hm_mem_p₁).elim
    (fun h0 ↦ by cases h0; exact hjac_ls.1) fun hmem ↦ (hjac_ls.2 _ hmem).2
  have hjac_L₂ : IsJacobiSubtree L₂ := hL₂ ▸ isJacobiSubtree_ofRightSpine_insertRightSpine_iff.mpr
    ⟨hjac_z₀, by rwa [ofRightSpine_rightSpine]⟩
  have hev_L₂ : pre ≠ [] → Even (rightArm L₂).length := fun hpre_ne ↦ by
    have hp₁_in_rest : (z₁, rprev) ∈ leftSpine l := by
      cases mid with
      | nil =>
        exact absurd (show pre = [] by simpa using (congrArg List.dropLast habove).symm) hpre_ne
      | cons q ms =>
        have hlast : ((x, r₀) :: q :: ms).getLast (List.cons_ne_nil _ _) = (z₁, rprev) := by
          simp [habove]
        have hmem : (z₁, rprev) ∈ q :: ms := by
          rw [← hlast, List.getLast_cons (List.cons_ne_nil _ _)]; exact List.getLast_mem _
        rw [hrest_eq]; exact List.mem_append_left _ hmem
    exact even_of_odd_succ ((hjac_ls.2 _ hp₁_in_rest).1)
      (by simp [hL₂, rightArm_length_eq_rightSpine_length])
  have hodd_Y : Odd (rightArm (ofLeftSpine ((y, ry') :: suf))).length := by
    rcases (hjac_ls.2 (y, ry) hy_in_rest).1 with ⟨k, hk⟩; dsimp only at hk
    have hlen_ry : (rightArm ry).length = ys₁.length + ys₂.length + 1 := by
      rw [rightArm_length_eq_rightSpine_length, hrs_eq]; simp; omega
    refine ⟨k, ?_⟩
    simp only [ofLeftSpine_cons, rightArm_node, List.length_cons, hry', rightArm_ofRightSpine,
      List.length_map, List.length_append]; omega
  have hjac_Y : IsJacobiSubtree (ofLeftSpine ((y, ry') :: suf)) := by
    rw [ofLeftSpine_cons, isJacobiSubtree_node_iff]; refine ⟨?_, ?_, hjac_ry'⟩
    · cases suf with
      | nil => simp
      | cons qs suf' =>
        exact even_of_odd_succ ((hjac_ls.2 qs (by rw [hrest_eq]; simp)).1)
          (by rcases qs with ⟨_, _⟩; simp [Nat.add_comm])
    · have hall : ∀ xs, IsJacobiSubtree (ofLeftSpine (xs ++ (y, ry) :: suf)) →
          IsJacobiSubtree (ofLeftSpine suf) := by
        intro xs; induction xs with
        | nil => rw [List.nil_append, ofLeftSpine_cons, isJacobiSubtree_node_iff]; exact (·.2.1)
        | cons q xs ih =>
          rcases q with ⟨_, _⟩
          rw [List.cons_append, ofLeftSpine_cons, isJacobiSubtree_node_iff]; exact fun h ↦ ih h.2.1
      have h1 : (pre ++ [(z₁, rprev)]) ++ (y, ry) :: suf = (x, r₀) :: leftSpine l := by
        simp [hfull_eq, List.append_assoc]
      exact hall (pre ++ [(z₁, rprev)]) (by rw [h1, hls_eq]; exact hT.subtree)
  have habove_no_m : ∀ q ∈ pre ++ [(z₁, rprev)], maxLabel (.node x l r₀) ∉ entryLabels q := by
    intro q hq
    rcases List.pairwise_append.mp (List.pairwise_append.mp hvalid_full.2.1).1 with ⟨_, _, hcr⟩
    have hdisj_qy : Disjoint (entryLabels q) (entryLabels (y, ry)) :=
      (List.mem_append.mp hq).elim
        (fun hqp ↦ hcr q hqp (y, ry) (List.mem_cons_of_mem _ List.mem_cons_self))
        fun hqp₁ ↦ List.mem_singleton.mp hqp₁ ▸ hp₁_y_disj
    exact Finset.disjoint_right.mp hdisj_qy (Finset.mem_insert_of_mem hm_ry)
  have hpre_no_m : ∀ q ∈ pre, maxLabel (.node x l r₀) ∉ entryLabels q := fun q hq ↦
    habove_no_m q (List.mem_append_left _ hq)
  have hm_not_rprev : ∀ q ∈ rightSpine rprev, maxLabel (.node x l r₀) ∉ entryLabels q :=
    fun q hq hm_q ↦ habove_no_m (z₁, rprev) (List.mem_append_right _ List.mem_cons_self)
      (Finset.mem_insert_of_mem (by
        rw [← ofRightSpine_rightSpine rprev, labelSet_ofRightSpine, mem_spineLabels_iff]
        exact ⟨q, hq, hm_q⟩))
  have hm_in_L₂ : maxLabel (.node x l r₀) ∈ labelSet L₂ := by
    rw [hL₂, labelSet_ofRightSpine,
      spineLabels_perm (insertRightSpine_perm z₀ lz₀ (rightSpine rprev)), spineLabels_cons]
    exact Finset.mem_union_left _ hm_z₀
  obtain ⟨ys₁', ys₂', hsp_r, happ_r⟩ := span_insertRightSpine_of_mem hm_z₀ hm_not_rprev
  have hrec_U₁ : recoverStep (ofLeftSpine (pre ++ (z₁, L₂) :: (y, ry') :: suf)) = .node x l r₀ := by
    rw [recoverStep_eq_of_splits
      (maxLabel_eq_of_labelSet_eq (hinc_U₁.labelSet_eq.trans hT.incBinTree.labelSet_eq.symm))
      (by rw [leftSpine_ofLeftSpine]; exact span_eq_of_split _ rfl
            (fun q hq ↦ decide_eq_true_eq.mpr fun hm' ↦
              hpre_no_m q hq (Finset.mem_insert_of_mem hm'))
            (decide_eq_false_iff_not.mpr fun h ↦ h hm_in_L₂))
      (by rwa [hL₂, rightSpine_ofRightSpine])]
    simp only [hy_lt_z₀, ↓reduceIte, happ_r, ofRightSpine_rightSpine, hry', rightSpine_ofRightSpine,
      insertRightSpine_append_of_pairwise hinc_ry.1.2.2, ← hrs_eq]
    have h1 : pre ++ (z₁, rprev) :: (y, ry) :: suf = (x, r₀) :: leftSpine l := by
      simp [hfull_eq, List.append_assoc]
    rw [h1, hls_eq]
  have hhead_x : ((pre ++ [(z₁, L₂)]).head?).map Prod.fst = some x := by
    cases pre <;>
      simp only [List.nil_append, List.cons_append, List.head?_cons, Option.map_some,
        Option.some.injEq] <;>
      exact (congrArg Prod.fst (List.cons.inj habove).1).symm
  have hpre_jac : ∀ q ∈ pre, IsJacobiSubtree q.2 := fun q hq ↦ by
    have hmem : q ∈ (x, r₀) :: leftSpine l := by
      rw [hfull_eq]; exact List.mem_append_left _ (List.mem_append_left _ hq)
    exact (List.mem_cons.mp hmem).elim (fun e ↦ e ▸ hjac_ls.1) fun hm' ↦ (hjac_ls.2 q hm').2
  have hpre_tail_odd : ∀ q ∈ pre.tail, Odd (rightArm q.2).length := by
    cases pre with
    | nil => simp
    | cons p₀ pre' =>
      intro q hq
      have htl : leftSpine l = pre' ++ [(z₁, rprev), (y, ry)] ++ suf := by
        simpa [List.append_assoc] using (List.cons.inj hfull_eq).2
      exact (hjac_ls.2 q (htl ▸ List.mem_append_left _ (List.mem_append_left _ hq))).1
  have hnot_jac_U₁ : ¬ IsJacobiSubtree (ofLeftSpine (pre ++ (z₁, L₂) :: (y, ry') :: suf)) :=
    not_isJacobiSubtree_of_leftSpine_odd pre z₁ L₂ ((y, ry') :: suf) hodd_Y
  refine ⟨hL₂ ▸ hry' ▸ alphaStep_eq_of_splits hsp1 habove hsp2,
    ⟨hT.incBinTree.labelSet_eq, hinc_U₁, htops_U₁, hfirst_U₁, hhead_x, hm_in_L₂, hjac_L₂, hev_L₂,
      hpre_no_m, hpre_jac, hpre_tail_odd, hodd_Y, hjac_Y, fun fuel hfuel ↦ ?_⟩⟩
  cases fuel with
  | zero => omega
  | succ k =>
    rw [Function.iterate_succ_apply]; simp only [hnot_jac_U₁, ↓reduceIte, hrec_U₁]
    exact iterate_if_isJacobiSubtree_of_true hT.subtree k

private lemma alphaStep_stage {S : Finset ℕ} {x : ℕ} {l r₀ : BinaryTree ℕ}
    (hT : IsJacobiTree S (.node x l r₀)) (hna : ¬ IsAndreINode (.node x l r₀)) :
    ∃ pre z₁ L₂ y ry' suf,
      alphaStep (.node x l r₀) = (ofLeftSpine (pre ++ (z₁, L₂) :: (y, ry') :: suf), z₁) ∧
        PhiStage S (.node x l r₀) x 1 pre z₁ L₂ y ry' suf := by
  have hnonleaf : l ≠ .nil ∨ r₀ ≠ .nil := by
    by_cases hl : l = .nil
    · exact Or.inr fun hr ↦ hna (by simp [hl, hr])
    · exact Or.inl hl
  have hm_not_r₀ : maxLabel (.node x l r₀) ∉ labelSet r₀ := fun hm ↦
    hna ((isAndreINode_iff_maxLabel_mem_right hT.incBinTree.distinctLabels
      hT.incBinTree.heapOrdered hnonleaf).mpr hm)
  have hx_lt_m : x < maxLabel (.node x l r₀) := by
    rcases hnonleaf with hl | hr
    · exact lt_of_lt_of_le (isHeapOrdered_lt_left hT.incBinTree.heapOrdered (maxLabel_mem hl))
        (le_maxLabel (labelSet_left_subset x l r₀ (maxLabel_mem hl)))
    · exact lt_of_lt_of_le (isHeapOrdered_lt_right hT.incBinTree.heapOrdered (maxLabel_mem hr))
        (le_maxLabel (labelSet_right_subset x l r₀ (maxLabel_mem hr)))
  have hm_mem_T : maxLabel (.node x l r₀) ∈ labelSet (.node x l r₀) := maxLabel_mem (by simp)
  simp only [labelSet_node, Finset.mem_insert, Finset.mem_union] at hm_mem_T
  have hm_mem_l : maxLabel (.node x l r₀) ∈ labelSet l :=
    (hm_mem_T.resolve_left (ne_of_gt hx_lt_m)).resolve_right hm_not_r₀
  have hjac_ls := jacobi_leftSpine_tail (ofLeftSpine_leftSpine l ▸ hT.subtree)
  have hinc_ls := isIncBinTree_ofLeftSpine_iff.mp
    (show IsIncBinTree S (ofLeftSpine ((x, r₀) :: leftSpine l)) by simpa using hT.incBinTree)
  have hex1 : ∃ p ∈ leftSpine l, decide (maxLabel (.node x l r₀) ∉ labelSet p.2) = false := by
    have hm_sp : maxLabel (.node x l r₀) ∈ spineLabels (leftSpine l) := by
      rwa [← labelSet_ofLeftSpine, ofLeftSpine_leftSpine]
    obtain ⟨p, hp, hmp⟩ := mem_spineLabels_iff.mp hm_sp
    have hp_odd := (hjac_ls.2 p hp).1
    have hp2_ne : p.2 ≠ .nil := fun h ↦ by simp [h] at hp_odd
    have hp1_lt_m : p.1 < maxLabel (.node x l r₀) :=
      lt_of_lt_of_le ((hinc_ls.1.1 p (List.mem_cons_of_mem _ hp)).2.2.2 _ (maxLabel_mem hp2_ne))
        (le_maxLabel (labelSet_left_subset x l r₀ (by
          rw [← ofLeftSpine_leftSpine l, labelSet_ofLeftSpine, mem_spineLabels_iff]
          exact ⟨p, hp, Finset.mem_insert_of_mem (maxLabel_mem hp2_ne)⟩)))
    exact ⟨p, hp, decide_eq_false_iff_not.mpr fun h ↦
      h ((Finset.mem_insert.mp hmp).resolve_left (ne_of_gt hp1_lt_m))⟩
  obtain ⟨mid, ⟨y, ry⟩, suf, hsp1, hrest_eq, _, hm_ry_b⟩ := span_exists_cons_of_exists _ hex1
  have hm_ry : maxLabel (.node x l r₀) ∈ labelSet ry :=
    Decidable.of_not_not (of_decide_eq_false hm_ry_b)
  have hex2 : ∃ q ∈ rightSpine ry,
      decide (maxLabel (.node x l r₀) ∉ insert q.1 (labelSet q.2)) = false := by
    have hm_sp2 : maxLabel (.node x l r₀) ∈ spineLabels (rightSpine ry) := by
      rwa [← labelSet_ofRightSpine, ofRightSpine_rightSpine]
    obtain ⟨q, hq, hmq⟩ := mem_spineLabels_iff.mp hm_sp2
    exact ⟨q, hq, decide_eq_false_iff_not.mpr fun h ↦ h hmq⟩
  obtain ⟨ys₁, ⟨z₀, lz₀⟩, ys₂, hsp2, hrs_eq, _, hm_z₀_b⟩ := span_exists_cons_of_exists _ hex2
  have hm_z₀ : maxLabel (.node x l r₀) ∈ entryLabels (z₀, lz₀) :=
    Decidable.of_not_not (of_decide_eq_false hm_z₀_b)
  rcases hlast : ((x, r₀) :: mid).getLast (List.cons_ne_nil _ _) with ⟨z₁, rprev⟩
  have habove : (x, r₀) :: mid = ((x, r₀) :: mid).dropLast ++ [(z₁, rprev)] := by
    rw [← hlast, List.dropLast_append_getLast]
  exact ⟨((x, r₀) :: mid).dropLast, z₁, _, y, _, suf,
    alphaStep_stage_aux hT hsp1 hrest_eq hm_ry habove hsp2 hrs_eq hm_z₀ rfl rfl⟩

private lemma betaStep_stage_aux {S : Finset ℕ} {T : BinaryTree ℕ} {x steps : ℕ}
    {pre pre' pre_tail suf : List (ℕ × BinaryTree ℕ)} {z z' y : ℕ}
    {r₀ rz' L L' ry' : BinaryTree ℕ}
    (hst : PhiStage S T x steps pre z L y ry' suf)
    (hpre_cons : pre = (x, r₀) :: pre_tail) (habove_pre : pre = pre' ++ [(z', rz')])
    (hL' : L' = ofRightSpine (insertRightSpine z L (rightSpine rz'))) :
    pre.length = pre'.length + 1 ∧
      betaStep (ofLeftSpine (pre ++ (z, L) :: (y, ry') :: suf)) z =
        (ofLeftSpine (pre' ++ (z', L') :: (y, ry') :: suf), z') ∧
      PhiStage S T x (steps + 1) pre' z' L' y ry' suf := by
  have hfull : pre ++ (z, L) :: (y, ry') :: suf =
      pre' ++ [(z', rz'), (z, L)] ++ ((y, ry') :: suf) := by simp [habove_pre, List.append_assoc]
  have hinc_ls := isIncBinTree_ofLeftSpine_iff.mp hst.inc
  have hvalid_full : IsValidSpine (pre' ++ [(z', rz'), (z, L)] ++ ((y, ry') :: suf)) :=
    hfull ▸ hinc_ls.1
  have hpw_keys : (pre.map Prod.fst ++ z :: y :: suf.map Prod.fst).Pairwise (· < ·) := by
    simpa [List.map_append] using hinc_ls.1.2.2
  have hpre_lt_z : ∀ q ∈ pre, q.1 < z := fun q hq ↦
    (List.pairwise_append.mp hpw_keys).2.2 q.1 (List.mem_map_of_mem hq) z List.mem_cons_self
  have hz'_in_pre : (z', rz') ∈ pre := habove_pre ▸ List.mem_append_right _ List.mem_cons_self
  have hz'_lt_z : z' < z := hpre_lt_z (z', rz') hz'_in_pre
  have hls_U : leftSpine (ofLeftSpine (pre ++ (z, L) :: (y, ry') :: suf)) =
      (x, r₀) :: (pre_tail ++ (z, L) :: (y, ry') :: suf) := by simp [hpre_cons]
  have hsp_beta : (pre_tail ++ (z, L) :: (y, ry') :: suf).span (fun p ↦ decide (p.1 ≠ z)) =
      (pre_tail, (z, L) :: (y, ry') :: suf) :=
    span_eq_of_split _ rfl
      (fun q hq ↦ decide_eq_true_eq.mpr
        (ne_of_lt (hpre_lt_z q (hpre_cons ▸ List.mem_cons_of_mem _ hq)))) (by simp)
  have habove_cons : (x, r₀) :: pre_tail = pre' ++ [(z', rz')] := hpre_cons.symm.trans habove_pre
  have hbeta : betaStep (ofLeftSpine (pre ++ (z, L) :: (y, ry') :: suf)) z =
      (ofLeftSpine (pre' ++ (z', L') :: (y, ry') :: suf), z') :=
    hL' ▸ betaStep_eq_of_split hls_U hsp_beta habove_cons
  have hvalid_z' : IsValidSpineEntry (z', rz') :=
    hinc_ls.1.1 (z', rz') (List.mem_append_left _ hz'_in_pre)
  have hvalid_z : IsValidSpineEntry (z, L) :=
    hinc_ls.1.1 (z, L) (List.mem_append_right _ List.mem_cons_self)
  have hdisj_z'_z : Disjoint (entryLabels (z', rz')) (entryLabels (z, L)) :=
    (List.pairwise_cons.mp
      (List.pairwise_append.mp (List.pairwise_append.mp hvalid_full.2.1).1).2.1).1
      (z, L) List.mem_cons_self
  obtain ⟨hvalid_z'', hentry_z''⟩ := isValidSpineEntry_of_insertRightSpine hvalid_z' hvalid_z
    (hdisj_z'_z.symm.mono_right fun _ ↦ Finset.mem_insert_of_mem) hz'_lt_z
  rw [← hL'] at hvalid_z'' hentry_z''
  have hsub_keys : List.Sublist
      ((pre' ++ [(z', L')] ++ ((y, ry') :: suf)).map Prod.fst)
      ((pre' ++ [(z', rz'), (z, L)] ++ ((y, ry') :: suf)).map Prod.fst) := by
    simpa only [List.map_append, List.map_cons, List.map_nil] using
      ((List.Sublist.refl (pre'.map Prod.fst)).append
        ((List.nil_sublist [z]).cons_cons z')).append
        (List.Sublist.refl (((y, ry') :: suf).map Prod.fst))
  obtain ⟨hvalid_sp', hsp'_eq⟩ := isValidSpine_replace_mid hvalid_full
    (fun q hq ↦ List.mem_singleton.mp hq ▸ hvalid_z'') (List.pairwise_singleton _ _)
    (by ext a; simp only [spineLabels_cons, spineLabels_nil, hentry_z'',
          Finset.mem_union, Finset.notMem_empty]; tauto)
    (hvalid_full.2.2.sublist hsub_keys)
  have hinc_U' : IsIncBinTree S (ofLeftSpine (pre' ++ (z', L') :: (y, ry') :: suf)) := by
    simpa [List.append_assoc] using
      isIncBinTree_ofLeftSpine_iff.mpr ⟨hvalid_sp', hsp'_eq.trans (hfull ▸ hinc_ls.2)⟩
  have hL_ne : L ≠ .nil := fun h ↦ by have hm := hst.mem_max_L; simp [h] at hm
  have htops_U' : leftTops (ofLeftSpine (pre' ++ (z', L') :: (y, ry') :: suf)) = leftTops T := by
    have h1 : pre ++ (z, L) :: (y, ry') :: suf = pre' ++ ((z', rz') :: (z, L) :: (y, ry') :: suf) :=
      by simp [habove_pre]
    rw [← hst.tops_eq, h1,
      leftTops_ofLeftSpine_append_of_ne_nil pre' ((z', L') :: (y, ry') :: suf) (by simp),
      leftTops_ofLeftSpine_append_of_ne_nil pre'
        ((z', rz') :: (z, L) :: (y, ry') :: suf) (by simp)]
    have htop_L' : leftTops L' = leftTops L ∪ {z} ∪ leftTops rz' := by
      rw [hL', leftTops_ofRightSpine_insertRightSpine, ofRightSpine_rightSpine]
      simp [rightEntryTops, hL_ne]
    ext a; simp only [ofLeftSpine_cons, leftTops_node, reduceCtorEq, ↓reduceIte, htop_L',
      Finset.mem_union]; tauto
  have hfirst_U' :
      firstTree? (ofLeftSpine (pre' ++ (z', L') :: (y, ry') :: suf)) = firstTree? T := by
    rw [← hst.first_eq, firstTree?_ofLeftSpine, firstTree?_ofLeftSpine,
      show (pre' ++ (z', L') :: (y, ry') :: suf).map Prod.fst =
        (pre'.map Prod.fst ++ [z']) ++ y :: suf.map Prod.fst by simp,
      show (pre ++ (z, L) :: (y, ry') :: suf).map Prod.fst =
        (pre.map Prod.fst ++ [z]) ++ y :: suf.map Prod.fst by simp,
      getLast?_append_cons, getLast?_append_cons]
  have hhead_x' : ((pre' ++ [(z', L')]).head?).map Prod.fst = some x := by
    cases pre' <;>
      simp only [List.nil_append, List.cons_append, List.head?_cons, Option.map_some,
        Option.some.injEq] <;>
      exact (congrArg Prod.fst (List.cons.inj habove_cons).1).symm
  have hm_in_L' : maxLabel T ∈ labelSet L' := by
    rw [hL', labelSet_ofRightSpine,
      spineLabels_perm (insertRightSpine_perm z L (rightSpine rz')), spineLabels_cons]
    exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hst.mem_max_L)
  have hjac_L' : IsJacobiSubtree L' := by
    rw [hL', isJacobiSubtree_ofRightSpine_insertRightSpine_iff, ofRightSpine_rightSpine]
    exact ⟨⟨hst.even_L_of_pre (by simp [hpre_cons]), hst.jacobi_L⟩,
      hst.pre_jacobi (z', rz') hz'_in_pre⟩
  have hev_L' : pre' ≠ [] → Even (rightArm L').length := fun hpre'_ne ↦ by
    cases pre' with
    | nil => exact absurd rfl hpre'_ne
    | cons p₀ pre'' =>
      have htl : pre.tail = pre'' ++ [(z', rz')] := by
        rw [hpre_cons]; exact (List.cons.inj habove_cons).2
      exact even_of_odd_succ (hst.pre_tail_odd (z', rz') (by rw [htl]; simp))
        (by simp [hL', rightArm_length_eq_rightSpine_length])
  have hpre'_no_m : ∀ q ∈ pre', maxLabel T ∉ entryLabels q := fun q hq ↦
    hst.pre_no_max q (habove_pre ▸ List.mem_append_left _ hq)
  have hpre'_jac : ∀ q ∈ pre', IsJacobiSubtree q.2 := fun q hq ↦
    hst.pre_jacobi q (habove_pre ▸ List.mem_append_left _ hq)
  have hpre'_tail_odd : ∀ q ∈ pre'.tail, Odd (rightArm q.2).length := by
    cases pre' with
    | nil => simp
    | cons p₀ pre'' =>
      intro q hq; dsimp only [List.tail_cons] at hq
      refine hst.pre_tail_odd q ?_; rw [habove_pre]; exact List.mem_append_left _ hq
  have hm_not_rz' : ∀ q ∈ rightSpine rz', maxLabel T ∉ entryLabels q := fun q hq hm_q ↦
    hst.pre_no_max (z', rz') hz'_in_pre (Finset.mem_insert_of_mem (by
      rw [← ofRightSpine_rightSpine rz', labelSet_ofRightSpine, mem_spineLabels_iff]
      exact ⟨q, hq, hm_q⟩))
  obtain ⟨ys₁', ys₂', hsp_r, happ_r⟩ :=
    span_insertRightSpine_of_mem (Finset.mem_insert_of_mem hst.mem_max_L) hm_not_rz'
  have hz_lt_y : z < y :=
    (List.pairwise_cons.mp (List.pairwise_append.mp hpw_keys).2.1).1 y List.mem_cons_self
  have hrec_U' : recoverStep (ofLeftSpine (pre' ++ (z', L') :: (y, ry') :: suf)) =
      ofLeftSpine (pre ++ (z, L) :: (y, ry') :: suf) := by
    rw [recoverStep_eq_of_splits
      (maxLabel_eq_of_labelSet_eq (hinc_U'.labelSet_eq.trans hst.labelSet_T.symm))
      (by rw [leftSpine_ofLeftSpine]; exact span_eq_of_split _ rfl
            (fun q hq ↦ decide_eq_true_eq.mpr fun hm' ↦
              hpre'_no_m q hq (Finset.mem_insert_of_mem hm'))
            (decide_eq_false_iff_not.mpr fun h ↦ h hm_in_L'))
      (by rwa [hL', rightSpine_ofRightSpine])]
    simp [not_lt_of_gt hz_lt_y, happ_r, habove_pre]
  have hnot_jac_U' : ¬ IsJacobiSubtree (ofLeftSpine (pre' ++ (z', L') :: (y, ry') :: suf)) :=
    not_isJacobiSubtree_of_leftSpine_odd pre' z' L' ((y, ry') :: suf) hst.odd_Y
  refine ⟨by simp [habove_pre], hbeta, ⟨hst.labelSet_T, hinc_U', htops_U', hfirst_U', hhead_x',
    hm_in_L', hjac_L', hev_L', hpre'_no_m, hpre'_jac, hpre'_tail_odd, hst.odd_Y, hst.jacobi_Y,
    fun fuel hfuel ↦ ?_⟩⟩
  cases fuel with
  | zero => omega
  | succ fuel' =>
    rw [Function.iterate_succ_apply]; simp only [hnot_jac_U', ↓reduceIte, hrec_U']
    exact hst.recover_iter fuel' (by omega)

private lemma betaStep_stage {S : Finset ℕ} {T : BinaryTree ℕ} {x steps : ℕ}
    {pre suf : List (ℕ × BinaryTree ℕ)} {z y : ℕ} {L ry' : BinaryTree ℕ}
    (hst : PhiStage S T x steps pre z L y ry' suf) (hz_ne : z ≠ x) :
    ∃ pre' z' L', pre.length = pre'.length + 1 ∧
      betaStep (ofLeftSpine (pre ++ (z, L) :: (y, ry') :: suf)) z =
        (ofLeftSpine (pre' ++ (z', L') :: (y, ry') :: suf), z') ∧
      PhiStage S T x (steps + 1) pre' z' L' y ry' suf := by
  rcases hpre : pre with _ | ⟨⟨x₀, r₀⟩, pre_tail⟩
  · have hzx := hst.head_x; rw [hpre] at hzx
    simp only [List.nil_append, List.head?_cons, Option.map_some, Option.some.injEq] at hzx
    exact absurd hzx hz_ne
  · have hx₀ := hst.head_x; rw [hpre] at hx₀
    simp only [List.cons_append, List.head?_cons, Option.map_some, Option.some.injEq] at hx₀
    subst x₀; rcases hlast : ((x, r₀) :: pre_tail).getLast (List.cons_ne_nil _ _) with ⟨z', rz'⟩
    have habove_pre : (x, r₀) :: pre_tail = ((x, r₀) :: pre_tail).dropLast ++ [(z', rz')] := by
      rw [← hlast, List.dropLast_append_getLast]
    exact ⟨((x, r₀) :: pre_tail).dropLast, z', _,
      betaStep_stage_aux (hpre ▸ hst) rfl habove_pre rfl⟩

private lemma beta_iter_stage {S : Finset ℕ} {T : BinaryTree ℕ} {x y : ℕ} {ry' : BinaryTree ℕ}
    {suf : List (ℕ × BinaryTree ℕ)} (n : ℕ) :
    ∀ {pre : List (ℕ × BinaryTree ℕ)} {z : ℕ} {L : BinaryTree ℕ} {steps fuel : ℕ},
      PhiStage S T x steps pre z L y ry' suf → pre.length = n → n ≤ fuel →
        ∃ L_f,
          ((fun q : BinaryTree ℕ × ℕ ↦ if q.2 = x then q else betaStep q.1 q.2)^[fuel]
            (ofLeftSpine (pre ++ (z, L) :: (y, ry') :: suf), z)) =
              (.node x (ofLeftSpine ((y, ry') :: suf)) L_f, x) ∧
            PhiStage S T x (steps + n) [] x L_f y ry' suf := by
  induction n with
  | zero =>
    intro pre z L steps fuel hst hlen _
    have hnil : pre = [] := List.eq_nil_of_length_eq_zero hlen; subst hnil
    have hzx := hst.head_x
    simp only [List.nil_append, List.head?_cons, Option.map_some, Option.some.injEq] at hzx
    subst z
    have hfix : ∀ k, ((fun q : BinaryTree ℕ × ℕ ↦ if q.2 = x then q else betaStep q.1 q.2)^[k]
        (.node x (ofLeftSpine ((y, ry') :: suf)) L, x)) =
          (.node x (ofLeftSpine ((y, ry') :: suf)) L, x) := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply]; simp only [↓reduceIte]; exact ih
    exact ⟨L, by simpa using hfix fuel, by simpa using hst⟩
  | succ n ih =>
    intro pre z L steps fuel hst hlen hfuel
    cases fuel with
    | zero => omega
    | succ fuel' =>
      have hzx : z ≠ x := by
        cases pre with
        | nil => simp at hlen
        | cons p₀ pre' =>
          rcases p₀ with ⟨x₀, r₀⟩; have hx₀ := hst.head_x
          simp only [List.cons_append, List.head?_cons, Option.map_some, Option.some.injEq] at hx₀
          subst x₀; have hinc_ls := isIncBinTree_ofLeftSpine_iff.mp hst.inc
          exact ne_of_gt ((List.pairwise_cons.mp hinc_ls.1.2.2).1 z
            (List.mem_map_of_mem (List.mem_append_right _ List.mem_cons_self)))
      obtain ⟨pre', z', L', hlen', hbeta, hst'⟩ := betaStep_stage hst hzx
      rw [Function.iterate_succ_apply]; simp only [hzx, ↓reduceIte, hbeta]
      obtain ⟨L_f, hiter, hst_f⟩ := ih (fuel := fuel') hst' (by omega) (by omega)
      exact ⟨L_f, hiter, by simpa [Nat.add_right_comm, Nat.add_assoc] using hst_f⟩

private lemma phiTransform_of_not_isAndreINode {S : Finset ℕ} {x : ℕ} {l r₀ : BinaryTree ℕ}
    (hT : IsJacobiTree S (.node x l r₀)) (hna : ¬ IsAndreINode (.node x l r₀)) :
    ∃ y ry' suf L_f steps_f, steps_f ≤ (phiTransform (.node x l r₀)).numNodes ∧
      phiTransform (.node x l r₀) = .node x (ofLeftSpine ((y, ry') :: suf)) L_f ∧
      PhiStage S (.node x l r₀) x steps_f [] x L_f y ry' suf := by
  obtain ⟨pre, z₁, L₂, y, ry', suf, halpha, hst₁⟩ := alphaStep_stage hT hna
  have hfuel : pre.length ≤ (leftSpine (alphaStep (.node x l r₀)).1).length := by
    rw [halpha, leftSpine_ofLeftSpine]; simp
  obtain ⟨L_f, hiter, hst_f⟩ := beta_iter_stage pre.length hst₁ rfl hfuel
  have hphi : phiTransform (.node x l r₀) = .node x (ofLeftSpine ((y, ry') :: suf)) L_f := by
    unfold phiTransform; simp only [hna, ↓reduceIte]
    have hp : alphaStep (.node x l r₀) =
        (ofLeftSpine (pre ++ (z₁, L₂) :: (y, ry') :: suf), z₁) := halpha
    rw [hp]; simpa [hp, halpha] using congrArg Prod.fst hiter
  have hsteps_le : 1 + pre.length ≤ (phiTransform (.node x l r₀)).numNodes := by
    rw [numNodes_phiTransform, ← numNodes_alphaStep, halpha]; dsimp only
    have hle := length_le_numNodes_ofLeftSpine (pre ++ (z₁, L₂) :: (y, ry') :: suf)
    simp only [List.length_append, List.length_cons] at hle; omega
  exact ⟨y, ry', suf, L_f, 1 + pre.length, hsteps_le, hphi, hst_f⟩

/-- Main structural and statistic-preservation properties of `phiTransform` on Jacobi trees:
`phiTransform T` is an increasing binary tree on `S` preserving `(leftTops, firstTree?)`, its root
is an André I node, its root is a Jacobi node iff the root of `T` is an André I node, and both
subtrees of its root are Jacobi trees. -/
theorem lem_phi {S : Finset ℕ} {T : BinaryTree ℕ} (hT : IsJacobiTree S T) :
    IsIncBinTree S (phiTransform T) ∧ leftTops (phiTransform T) = leftTops T ∧
      firstTree? (phiTransform T) = firstTree? T ∧ IsAndreINode (phiTransform T) ∧
      (IsJacobiSubtree (phiTransform T) ↔ IsAndreINode T) ∧
      ∀ x L R, phiTransform T = .node x L R →
        (Even (rightArm L).length ↔ IsAndreINode T) ∧
          IsJacobiTree (labelSet L) L ∧ IsJacobiTree (labelSet R) R := by
  by_cases hna : IsAndreINode T
  · rw [phiTransform_eq_self_of_isAndreINode hna]
    refine ⟨hT.incBinTree, rfl, rfl, hna, ⟨fun _ ↦ hna, fun _ ↦ hT.subtree⟩, fun x L R hphi ↦ ?_⟩
    subst hphi; exact ⟨⟨fun _ ↦ hna, fun _ ↦ hT.subtree.1⟩, hT.left, hT.right⟩
  · cases T with
    | nil => exact absurd isAndreINode_nil hna
    | node x l r₀ =>
      obtain ⟨y, ry', suf, L_f, _, _, hphi, hst⟩ := phiTransform_of_not_isAndreINode hT hna
      have hinc : IsIncBinTree S (.node x (ofLeftSpine ((y, ry') :: suf)) L_f) := by
        simpa using hst.inc
      have hLf_ne : L_f ≠ .nil := fun h ↦ by have hm := hst.mem_max_L; simp [h] at hm
      have hm_eq : maxLabel (.node x (ofLeftSpine ((y, ry') :: suf)) L_f) =
          maxLabel (.node x l r₀) :=
        maxLabel_eq_of_labelSet_eq (hinc.labelSet_eq.trans hst.labelSet_T.symm)
      have handre : IsAndreINode (.node x (ofLeftSpine ((y, ry') :: suf)) L_f) := by
        rw [isAndreINode_iff_maxLabel_mem_right hinc.distinctLabels hinc.heapOrdered
          (Or.inr hLf_ne), hm_eq]; exact hst.mem_max_L
      have hnot_jac : ¬ IsJacobiSubtree (.node x (ofLeftSpine ((y, ry') :: suf)) L_f) :=
        not_isJacobiSubtree_of_leftSpine_odd [] x L_f ((y, ry') :: suf) hst.odd_Y
      rw [hphi]
      refine ⟨hinc, by simpa using hst.tops_eq, by simpa using hst.first_eq, handre,
        ⟨fun hj ↦ absurd hj hnot_jac, fun h ↦ absurd h hna⟩, fun x' L R heq ↦ ?_⟩
      injection heq with _ hL hR; subst hL; subst hR
      exact ⟨⟨fun hev ↦ absurd hev (Nat.not_even_iff_odd.mpr hst.odd_Y), fun h ↦ absurd h hna⟩,
        ⟨hinc.left, hst.jacobi_Y⟩, ⟨hinc.right, hst.jacobi_L⟩⟩

theorem IsJacobiTree.isIncBinTree_phiTransform {S : Finset ℕ} {T : BinaryTree ℕ}
    (hT : IsJacobiTree S T) : IsIncBinTree S (phiTransform T) := (lem_phi hT).1
theorem IsJacobiTree.leftTops_phiTransform {S : Finset ℕ} {T : BinaryTree ℕ}
    (hT : IsJacobiTree S T) : leftTops (phiTransform T) = leftTops T := (lem_phi hT).2.1
theorem IsJacobiTree.firstTree?_phiTransform {S : Finset ℕ} {T : BinaryTree ℕ}
    (hT : IsJacobiTree S T) : firstTree? (phiTransform T) = firstTree? T := (lem_phi hT).2.2.1
theorem IsJacobiTree.isAndreINode_phiTransform {S : Finset ℕ} {T : BinaryTree ℕ}
    (hT : IsJacobiTree S T) : IsAndreINode (phiTransform T) := (lem_phi hT).2.2.2.1
theorem IsJacobiTree.isJacobiSubtree_phiTransform_iff {S : Finset ℕ} {T : BinaryTree ℕ}
    (hT : IsJacobiTree S T) : IsJacobiSubtree (phiTransform T) ↔ IsAndreINode T :=
  (lem_phi hT).2.2.2.2.1

/-- When the root of a Jacobi tree `T` is not an André I node, `phiTransform T` has exactly one
non-root-arm odd right chain (`orcStar (phiTransform T) = 1`). -/
theorem IsJacobiTree.orcStar_phiTransform_of_not_isAndreINode {S : Finset ℕ} {T : BinaryTree ℕ}
    (hT : IsJacobiTree S T) (hna : ¬ IsAndreINode T) : orcStar (phiTransform T) = 1 := by
  cases T with
  | nil => exact absurd isAndreINode_nil hna
  | node x l r₀ =>
    obtain ⟨y, ry', suf, L_f, _, _, hphi, hst⟩ := phiTransform_of_not_isAndreINode hT hna
    have hY_ne : ofLeftSpine ((y, ry') :: suf) ≠ .nil := by simp
    have horc_Y : orcStar (ofLeftSpine ((y, ry') :: suf)) = 0 :=
      (orcStar_eq_zero_iff_isJacobiSubtree _).mpr hst.jacobi_Y
    have horc_L : orcStar L_f = 0 := (orcStar_eq_zero_iff_isJacobiSubtree _).mpr hst.jacobi_L
    rw [hphi, orcStar_node]
    simp only [hY_ne, ne_eq, not_false_eq_true, hst.odd_Y, and_self, ↓reduceIte, horc_Y, horc_L]

/-- Both the left and right subtrees of a nonempty `phiTransform T` are Jacobi trees on strictly
smaller vertex sets partitioning `S \ {x}`. -/
theorem IsJacobiTree.phiTransform_subtrees {S : Finset ℕ} {T : BinaryTree ℕ} {x : ℕ}
    {L R : BinaryTree ℕ} (hT : IsJacobiTree S T) (hphi : phiTransform T = .node x L R) :
    IsJacobiTree (labelSet L) L ∧ IsJacobiTree (labelSet R) R ∧
      (labelSet L).card < S.card ∧ (labelSet R).card < S.card ∧
      insert x (labelSet L ∪ labelSet R) = S := by
  have hinc : IsIncBinTree S (.node x L R) := hphi ▸ hT.isIncBinTree_phiTransform
  have hcard_S : (BinaryTree.node x L R).numNodes = S.card := hinc.numNodes_eq_card
  have hcard_L : L.numNodes = (labelSet L).card := hinc.left.numNodes_eq_card
  have hcard_R : R.numNodes = (labelSet R).card := hinc.right.numNodes_eq_card
  simp only [BinaryTree.numNodes] at hcard_S
  obtain ⟨_, hJL, hJR⟩ := (lem_phi hT).2.2.2.2.2 x L R hphi
  have hset : insert x (labelSet L ∪ labelSet R) = S := by
    have heq := hinc.labelSet_eq; rwa [labelSet_node] at heq
  exact ⟨hJL, hJR, by omega, by omega, hset⟩

/-- Iterating the step-recovery procedure via `phiTransformInv` recovers any Jacobi tree `T` from
its image `phiTransform T`. -/
theorem phiTransformInv_phiTransform {S : Finset ℕ} {T : BinaryTree ℕ}
    (hT : IsJacobiTree S T) : phiTransformInv (phiTransform T) = T := by
  unfold phiTransformInv
  by_cases hna : IsAndreINode T
  · rw [phiTransform_eq_self_of_isAndreINode hna]
    exact iterate_if_isJacobiSubtree_of_true hT.subtree T.numNodes
  · cases T with
    | nil => exact absurd isAndreINode_nil hna
    | node x l r₀ =>
      obtain ⟨_, _, _, _, steps_f, hsteps_le, hphi, hst⟩ := phiTransform_of_not_isAndreINode hT hna
      rw [hphi] at hsteps_le ⊢; simpa using hst.recover_iter _ hsteps_le

/-- The transformation `phiTransform` is injective on Jacobi trees. -/
theorem lem_phi_reverse {S S' : Finset ℕ} {T T' : BinaryTree ℕ}
    (hT : IsJacobiTree S T) (hT' : IsJacobiTree S' T')
    (heq : phiTransform T = phiTransform T') : T = T' := by
  rw [← phiTransformInv_phiTransform hT, ← phiTransformInv_phiTransform hT', heq]

end MainPropertiesAndReversibility

end Papers.arxiv_2608_11771
