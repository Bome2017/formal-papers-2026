module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sofía Garzón Mora, Christian Haase,
   "Containments of Tensor Network Varieties", arXiv:2601.19805v1,
   https://arxiv.org/abs/2601.19805. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PhylogeneticTree.Shape
public import Papers.arxiv_2601_19805.Trees

import Mathlib.Tactic.Ring

/-!
# Plane Binary Trees, Binary Vertex Addresses, and Vertex Heights

This module formalizes plane binary trees (Sections 2.1 and 4.1) of Sofía Garzón Mora and
Christian Haase, *Containments of Tensor Network Varieties* (`arXiv:2601.19805v1`):

* Plane binary trees via `BinaryTreeShape`, binary `0/1` (`false`/`true`) vertex addresses, prefix
  characterization of the descendant order, vertex height `codeHeight` and dual height
  `dualCodeHeight`, left-right mirror `mirrorPlaneTree`, hierarchical trees
  `hierarchicalPlaneTree` / `hierarchicalTree`, and train-track trees `trainTrackPlaneTree` /
  `trainTrackTree`.

## Main declarations

* `Papers.arxiv_2601_19805.IsPlaneTreeOn`, `Papers.arxiv_2601_19805.IsOrderedPlaneTree`,
  `Papers.arxiv_2601_19805.planeToFullBinaryTree`: plane binary trees and their underlying full
  binary trees.
* `Papers.arxiv_2601_19805.codeHeight`, `Papers.arxiv_2601_19805.dualCodeHeight`,
  `Papers.arxiv_2601_19805.planeLeafHeight`, `Papers.arxiv_2601_19805.planeLeafDualHeight`:
  vertex height `h_v` and dual height `h^*_v`.
* `Papers.arxiv_2601_19805.hierarchicalPlaneTree`, `Papers.arxiv_2601_19805.hierarchicalTree`,
  `Papers.arxiv_2601_19805.trainTrackPlaneTree`, `Papers.arxiv_2601_19805.trainTrackTree`:
  hierarchical (`H𝒯_k`) and train-track (`T𝒯_n`) trees.

## Source correspondence

* Section 2.1 (`main.tex` lines 260–335): `IsPlaneTreeOn`, `planeToFullBinaryTree`,
  `hierarchicalPlaneTree`, `hierarchicalTree`, `card_vertex_hierarchicalTree`,
  `trainTrackPlaneTree`, `trainTrackTree`.
* Section 4.1 (`main.tex` lines 800–868, 1054–1057): `subtreeAt`, `planeLeafAddress`,
  `mirrorPlaneTree`, `codeHeight`, `dualCodeHeight`, `planeLeafHeight`, `planeLeafDualHeight`.
-/

public section

namespace Papers.arxiv_2601_19805

universe u

/-! ### 1. Plane Binary Trees and 0/1 Vertex Addresses -/

/-- A `BinaryTreeShape L` is a plane tree on `L` when its leaf labels contain each element of `L`
exactly once (`main.tex` line 260). -/
def IsPlaneTreeOn (L : Type u) (P : BinaryTreeShape L) : Prop :=
  P.leafLabels.Nodup ∧ ∀ ℓ : L, ℓ ∈ P.leafLabels

theorem isPlaneTreeOn_iff {L : Type u} (P : BinaryTreeShape L) :
    IsPlaneTreeOn L P ↔ P.leafLabels.Nodup ∧ ∀ ℓ : L, ℓ ∈ P.leafLabels := Iff.rfl

/-- A `BinaryTreeShape (Fin n)` is an ordered plane tree on `{0, …, n - 1}` when its left-to-right
leaf list is `0, 1, …, n - 1` (`main.tex` lines 791–803). -/
def IsOrderedPlaneTree (n : ℕ) (P : BinaryTreeShape (Fin n)) : Prop :=
  P.leafLabels = List.ofFn id

theorem isOrderedPlaneTree_iff {n : ℕ} (P : BinaryTreeShape (Fin n)) :
    IsOrderedPlaneTree n P ↔ P.leafLabels = List.ofFn id := Iff.rfl

theorem IsOrderedPlaneTree.isPlaneTreeOn {n : ℕ} {P : BinaryTreeShape (Fin n)}
    (hP : IsOrderedPlaneTree n P) : IsPlaneTreeOn (Fin n) P := by
  rw [IsOrderedPlaneTree] at hP
  refine ⟨?_, ?_⟩
  · rw [hP, List.nodup_ofFn]
    exact Function.injective_id
  · intro ℓ
    rw [hP, List.mem_ofFn]
    exact ⟨ℓ, rfl⟩

/-- Subtree of a `BinaryTreeShape` at a binary `0/1` (`false`/`true`) path from the root
(`main.tex` lines 800–804). -/
def subtreeAt {α : Type u} (t : BinaryTreeShape α) : List Bool → Option (BinaryTreeShape α)
  | [] => some t
  | b :: bs =>
      match t, b with
      | .leaf _, _ => none
      | .branch l _, false => subtreeAt l bs
      | .branch _ r, true => subtreeAt r bs

@[simp]
theorem subtreeAt_nil {α : Type u} (t : BinaryTreeShape α) : subtreeAt t [] = some t := by
  cases t <;> rfl

@[simp]
theorem subtreeAt_leaf_cons {α : Type u} (a : α) (b : Bool) (bs : List Bool) :
    subtreeAt (.leaf a) (b :: bs) = none := by rfl

@[simp]
theorem subtreeAt_branch_false {α : Type u} (l r : BinaryTreeShape α) (bs : List Bool) :
    subtreeAt (.branch l r) (false :: bs) = subtreeAt l bs := by rfl

@[simp]
theorem subtreeAt_branch_true {α : Type u} (l r : BinaryTreeShape α) (bs : List Bool) :
    subtreeAt (.branch l r) (true :: bs) = subtreeAt r bs := by rfl

theorem subtreeAt_append {α : Type u} (t sub : BinaryTreeShape α) (p q : List Bool)
    (hp : subtreeAt t p = some sub) : subtreeAt t (p ++ q) = subtreeAt sub q := by
  induction p generalizing t with
  | nil =>
    rw [subtreeAt_nil, Option.some.injEq] at hp
    subst hp
    rw [List.nil_append]
  | cons b bs ih =>
    cases t with
    | leaf _ => simp at hp
    | branch tl tr =>
      cases b
      · exact ih tl hp
      · exact ih tr hp

/-- Preorder list of all valid `0/1` vertex addresses of a `BinaryTreeShape`. -/
def validAddresses {α : Type u} : BinaryTreeShape α → List (List Bool)
  | .leaf _ => [[]]
  | .branch l r =>
      [] :: ((validAddresses l).map (false :: ·) ++ (validAddresses r).map (true :: ·))

@[simp]
theorem validAddresses_leaf {α : Type u} (a : α) : validAddresses (.leaf a) = [[]] := by rfl

@[simp]
theorem validAddresses_branch {α : Type u} (l r : BinaryTreeShape α) :
    validAddresses (.branch l r) =
      [] :: ((validAddresses l).map (false :: ·) ++
        (validAddresses r).map (true :: ·)) := by rfl

theorem mem_validAddresses_iff {α : Type u} (t : BinaryTreeShape α) (p : List Bool) :
    p ∈ validAddresses t ↔ (subtreeAt t p).isSome := by
  induction t generalizing p with
  | leaf _ => cases p <;> simp
  | branch l r ihl ihr =>
    cases p with
    | nil => simp
    | cons b bs => cases b <;> simp [ihl, ihr]

private theorem isSome_subtreeAt_prefix {α : Type u} (t : BinaryTreeShape α) (xs ys : List Bool)
    (h : (subtreeAt t (xs ++ ys)).isSome) : (subtreeAt t xs).isSome := by
  induction xs generalizing t with
  | nil => simp
  | cons c cs ih =>
    cases t with
    | leaf _ => simp at h
    | branch tl tr =>
      cases c
      · exact ih tl h
      · exact ih tr h

private theorem subtreeAt_dropLast_isBranch {α : Type u} (t : BinaryTreeShape α)
    (p : List Bool) (hne : p ≠ []) (hp : (subtreeAt t p).isSome) :
    ∃ l r : BinaryTreeShape α, subtreeAt t p.dropLast = some (.branch l r) := by
  have hp_eq : p = p.dropLast ++ [p.getLast hne] := (List.dropLast_append_getLast hne).symm
  have hdl_some : (subtreeAt t p.dropLast).isSome :=
    isSome_subtreeAt_prefix t p.dropLast [p.getLast hne] (hp_eq ▸ hp)
  obtain ⟨sub, hsub⟩ := Option.isSome_iff_exists.mp hdl_some
  cases sub with
  | leaf a =>
    exfalso
    have hnone : subtreeAt t (p.dropLast ++ [p.getLast hne]) = none := by
      rw [subtreeAt_append t (.leaf a) p.dropLast [p.getLast hne] hsub]
      rfl
    rw [← hp_eq] at hnone
    simp [hnone] at hp
  | branch l r => exact ⟨l, r, hsub⟩

/-- List of `(address, label)` pairs for all leaves of a `BinaryTreeShape` in left-to-right
order. -/
def leafAddressPairs {α : Type u} : BinaryTreeShape α → List (List Bool × α)
  | .leaf a => [([], a)]
  | .branch l r =>
      (leafAddressPairs l).map (fun x ↦ (false :: x.1, x.2)) ++
        (leafAddressPairs r).map (fun x ↦ (true :: x.1, x.2))

@[simp]
theorem leafAddressPairs_leaf {α : Type u} (a : α) :
    leafAddressPairs (.leaf a) = [([], a)] := by rfl

@[simp]
theorem leafAddressPairs_branch {α : Type u} (l r : BinaryTreeShape α) :
    leafAddressPairs (.branch l r) =
      (leafAddressPairs l).map (fun x ↦ (false :: x.1, x.2)) ++
        (leafAddressPairs r).map (fun x ↦ (true :: x.1, x.2)) := by rfl

theorem map_snd_leafAddressPairs {α : Type u} (t : BinaryTreeShape α) :
    (leafAddressPairs t).map Prod.snd = t.leafLabels := by
  induction t with
  | leaf _ => rfl
  | branch l r ihl ihr =>
    simp [leafAddressPairs, List.map_append, List.map_map, Function.comp_def,
      BinaryTreeShape.leafLabels_branch, ihl, ihr]

theorem mem_leafAddressPairs_iff {α : Type u} (t : BinaryTreeShape α) (p : List Bool) (a : α) :
    (p, a) ∈ leafAddressPairs t ↔ subtreeAt t p = some (.leaf a) := by
  induction t generalizing p with
  | leaf _ =>
    cases p with
    | nil => simp [leafAddressPairs, eq_comm]
    | cons _ _ => simp [leafAddressPairs]
  | branch l r ihl ihr =>
    cases p with
    | nil => simp [leafAddressPairs]
    | cons b bs => cases b <;> simp [leafAddressPairs, ihl, ihr]

theorem mem_leafLabels_of_subtreeAt_leaf {α : Type u} {t : BinaryTreeShape α} {p : List Bool}
    {a : α} (h : subtreeAt t p = some (.leaf a)) : a ∈ t.leafLabels := by
  rw [← map_snd_leafAddressPairs]
  exact List.mem_map_of_mem (f := Prod.snd) ((mem_leafAddressPairs_iff t p a).mpr h)

theorem leafAddressPairs_unique_of_nodup {α : Type u} {t : BinaryTreeShape α}
    (hd : t.leafLabels.Nodup) {p₁ p₂ : List Bool} {a : α}
    (h₁ : subtreeAt t p₁ = some (.leaf a)) (h₂ : subtreeAt t p₂ = some (.leaf a)) :
    p₁ = p₂ := by
  induction t generalizing p₁ p₂ with
  | leaf _ =>
    cases p₁ <;> cases p₂ <;> simp_all
  | branch l r ihl ihr =>
    rw [BinaryTreeShape.leafLabels_branch, List.nodup_append] at hd
    rcases hd with ⟨hdl, hdr, hdisj⟩
    cases p₁ with
    | nil => simp at h₁
    | cons b₁ s₁ =>
      cases p₂ with
      | nil => simp at h₂
      | cons b₂ s₂ =>
        cases b₁ <;> cases b₂
        · exact congrArg (false :: ·) (ihl hdl h₁ h₂)
        · exact False.elim (hdisj a (mem_leafLabels_of_subtreeAt_leaf h₁) a
            (mem_leafLabels_of_subtreeAt_leaf h₂) rfl)
        · exact False.elim (hdisj a (mem_leafLabels_of_subtreeAt_leaf h₂) a
            (mem_leafLabels_of_subtreeAt_leaf h₁) rfl)
        · exact congrArg (true :: ·) (ihr hdr h₁ h₂)

/-- Unique `0/1` address of leaf `ℓ` in a plane tree `P`. -/
noncomputable def planeLeafAddress {L : Type u} (P : BinaryTreeShape L) (hP : IsPlaneTreeOn L P)
    (ℓ : L) : List Bool :=
  Classical.choose <|
    (by
      have hmem : ℓ ∈ (leafAddressPairs P).map Prod.snd := by
        rw [map_snd_leafAddressPairs]; exact hP.2 ℓ
      obtain ⟨⟨p, b⟩, hpb, hb⟩ := List.mem_map.mp hmem
      dsimp at hb
      subst hb
      exact ⟨p, (mem_leafAddressPairs_iff P p b).mp hpb⟩ :
      ∃ p : List Bool, subtreeAt P p = some (.leaf ℓ))

theorem subtreeAt_planeLeafAddress {L : Type u} (P : BinaryTreeShape L) (hP : IsPlaneTreeOn L P)
    (ℓ : L) : subtreeAt P (planeLeafAddress P hP ℓ) = some (.leaf ℓ) := by
  unfold planeLeafAddress
  generalize_proofs hex
  exact Classical.choose_spec hex

theorem planeLeafAddress_eq_iff {L : Type u} (P : BinaryTreeShape L) (hP : IsPlaneTreeOn L P)
    (ℓ : L) (p : List Bool) :
    planeLeafAddress P hP ℓ = p ↔ subtreeAt P p = some (.leaf ℓ) :=
  ⟨fun h ↦ h ▸ subtreeAt_planeLeafAddress P hP ℓ,
   fun hp ↦ leafAddressPairs_unique_of_nodup hP.1 (subtreeAt_planeLeafAddress P hP ℓ) hp⟩

/-- Vertex carrier `ULift.{u} {p : List Bool // p ∈ validAddresses P}` of a plane binary tree. -/
abbrev PlaneVertex {L : Type u} (P : BinaryTreeShape L) : Type u :=
  ULift.{u} {p : List Bool // p ∈ validAddresses P}

private def planeChildren {L : Type u} (P : BinaryTreeShape L)
    (v : PlaneVertex P) : Finset (PlaneVertex P) :=
  match h : subtreeAt P v.down.1 with
  | some (.branch l r) =>
      {ULift.up ⟨v.down.1 ++ [false],
          (mem_validAddresses_iff P _).mpr
            (by rw [subtreeAt_append P (.branch l r) v.down.1 [false] h]; simp)⟩,
       ULift.up ⟨v.down.1 ++ [true],
          (mem_validAddresses_iff P _).mpr
            (by rw [subtreeAt_append P (.branch l r) v.down.1 [true] h]; simp)⟩}
  | _ => ∅

private theorem planeChildren_of_branch {L : Type u} (P : BinaryTreeShape L)
    (v : PlaneVertex P) (l r : BinaryTreeShape L)
    (h : subtreeAt P v.down.1 = some (.branch l r)) :
    planeChildren P v =
      {ULift.up ⟨v.down.1 ++ [false],
          (mem_validAddresses_iff P _).mpr
            (by rw [subtreeAt_append P (.branch l r) v.down.1 [false] h]; simp)⟩,
       ULift.up ⟨v.down.1 ++ [true],
          (mem_validAddresses_iff P _).mpr
            (by rw [subtreeAt_append P (.branch l r) v.down.1 [true] h]; simp)⟩} := by
  unfold planeChildren
  split
  · next l' r' h' =>
    have heq := Option.some.inj (h'.symm.trans h)
    injection heq with hl hr
    subst hl hr
    rfl
  · next h' => exact False.elim (h' l r h)

private theorem planeChildren_of_leaf {L : Type u} (P : BinaryTreeShape L)
    (v : PlaneVertex P) (a : L) (h : subtreeAt P v.down.1 = some (.leaf a)) :
    planeChildren P v = ∅ := by
  unfold planeChildren
  split
  · next l r h' =>
    rw [h] at h'
    cases h'
  · rfl

private theorem planeChildren_of_none {L : Type u} (P : BinaryTreeShape L)
    (v : PlaneVertex P) (h : subtreeAt P v.down.1 = none) :
    planeChildren P v = ∅ := by
  unfold planeChildren
  split
  · next l r h' =>
    rw [h] at h'
    cases h'
  · rfl

/-- Underlying `FullBinaryTree L` of a plane binary tree `P : BinaryTreeShape L` satisfying
`IsPlaneTreeOn L P`. -/
noncomputable def planeToFullBinaryTree {L : Type u} (P : BinaryTreeShape L)
    (hP : IsPlaneTreeOn L P) : FullBinaryTree L where
  Vertex := PlaneVertex P
  fintypeVertex :=
    @Fintype.ofEquiv _ {p : List Bool // p ∈ validAddresses P}
      { elems := (validAddresses P).attach.toFinset
        complete := fun x ↦ List.mem_toFinset.mpr (List.mem_attach _ x) }
      Equiv.ulift.symm
  decidableEqVertex := inferInstance
  root := ULift.up ⟨[], by rw [mem_validAddresses_iff]; simp⟩
  children := planeChildren P
  card_children := by
    rintro ⟨⟨p, hp⟩⟩
    obtain ⟨sub, hsub⟩ := Option.isSome_iff_exists.mp ((mem_validAddresses_iff P p).mp hp)
    cases sub with
    | leaf a =>
      left
      rw [planeChildren_of_leaf P ⟨⟨p, hp⟩⟩ a hsub, Finset.card_empty]
    | branch l r =>
      right
      rw [planeChildren_of_branch P ⟨⟨p, hp⟩⟩ l r hsub]
      apply Finset.card_pair
      intro heq
      have hval : p ++ [false] = p ++ [true] := congrArg (fun x ↦ x.down.1) heq
      have hlast := congrArg List.getLast? hval
      simp at hlast
  root_notMem_children := by
    rintro ⟨⟨p, hp⟩⟩
    cases h : subtreeAt P p with
    | none => rw [planeChildren_of_none P ⟨⟨p, hp⟩⟩ h]; simp
    | some sub =>
      cases sub with
      | leaf a => rw [planeChildren_of_leaf P ⟨⟨p, hp⟩⟩ a h]; simp
      | branch l r =>
        rw [planeChildren_of_branch P ⟨⟨p, hp⟩⟩ l r h, Finset.mem_insert, Finset.mem_singleton]
        rintro (heq | heq) <;>
        · have hv := congrArg (fun x ↦ x.down.1) heq
          simp at hv
  existsUnique_parent := by
    rintro ⟨⟨p, hp⟩⟩ hne
    have hpne : p ≠ [] := fun h0 ↦ hne (by subst h0; rfl)
    have his := (mem_validAddresses_iff P p).mp hp
    obtain ⟨l, r, hdl⟩ := subtreeAt_dropLast_isBranch P p hpne his
    have hp_mem : p.dropLast ∈ validAddresses P :=
      (mem_validAddresses_iff P p.dropLast).mpr (by rw [hdl]; rfl)
    refine ⟨ULift.up ⟨p.dropLast, hp_mem⟩, ?_, ?_⟩
    · dsimp only
      rw [planeChildren_of_branch P ⟨⟨p.dropLast, hp_mem⟩⟩ l r hdl, Finset.mem_insert,
        Finset.mem_singleton]
      have hb : p = p.dropLast ++ [p.getLast hpne] := (List.dropLast_append_getLast hpne).symm
      cases hg : p.getLast hpne <;> rw [hg] at hb
      · left; exact ULift.ext (Subtype.ext hb)
      · right; exact ULift.ext (Subtype.ext hb)
    · rintro ⟨⟨q, hq⟩⟩ hmem
      cases hqsub : subtreeAt P q with
      | none => rw [planeChildren_of_none P ⟨⟨q, hq⟩⟩ hqsub] at hmem; simp at hmem
      | some sub =>
        cases sub with
        | leaf a => rw [planeChildren_of_leaf P ⟨⟨q, hq⟩⟩ a hqsub] at hmem; simp at hmem
        | branch l' r' =>
          rw [planeChildren_of_branch P ⟨⟨q, hq⟩⟩ l' r' hqsub, Finset.mem_insert,
            Finset.mem_singleton] at hmem
          rcases hmem with h1 | h2
          · have hv : p = q ++ [false] := congrArg (fun x ↦ x.down.1) h1
            exact ULift.ext (Subtype.ext (by simp [hv]))
          · have hv : p = q ++ [true] := congrArg (fun x ↦ x.down.1) h2
            exact ULift.ext (Subtype.ext (by simp [hv]))
  reaches_root := by
    rintro ⟨⟨p, hp⟩⟩
    suffices ∀ n : ℕ, ∀ (q : List Bool) (hq : q ∈ validAddresses P), q.length = n →
        Relation.ReflTransGen (fun c u ↦ c ∈ planeChildren P u)
          (ULift.up ⟨q, hq⟩) (ULift.up ⟨[], by rw [mem_validAddresses_iff]; simp⟩) from
      this p.length p hp rfl
    intro n
    induction n with
    | zero =>
      intro q hq hlen
      have hnil : q = [] := List.eq_nil_of_length_eq_zero hlen
      subst hnil
      exact Relation.ReflTransGen.refl
    | succ n ih =>
      intro q hq hlen
      have hqne : q ≠ [] := by intro h0; subst h0; simp at hlen
      have his := (mem_validAddresses_iff P q).mp hq
      obtain ⟨l, r, hdl⟩ := subtreeAt_dropLast_isBranch P q hqne his
      have hdl_mem : q.dropLast ∈ validAddresses P :=
        (mem_validAddresses_iff P _).mpr (by rw [hdl]; rfl)
      have hstep : ULift.up ⟨q, hq⟩ ∈ planeChildren P (ULift.up ⟨q.dropLast, hdl_mem⟩) := by
        rw [planeChildren_of_branch P ⟨⟨q.dropLast, hdl_mem⟩⟩ l r hdl, Finset.mem_insert,
          Finset.mem_singleton]
        have hb : q = q.dropLast ++ [q.getLast hqne] := (List.dropLast_append_getLast hqne).symm
        cases hg : q.getLast hqne <;> rw [hg] at hb
        · left; exact ULift.ext (Subtype.ext hb)
        · right; exact ULift.ext (Subtype.ext hb)
      exact Relation.ReflTransGen.head hstep
        (ih q.dropLast hdl_mem (by rw [List.length_dropLast, hlen]; omega))
  leafEquiv :=
    { toFun := fun ℓ ↦
        have hp_leaf := subtreeAt_planeLeafAddress P hP ℓ
        ⟨ULift.up ⟨planeLeafAddress P hP ℓ,
          (mem_validAddresses_iff P _).mpr (by rw [hp_leaf]; rfl)⟩,
          planeChildren_of_leaf P _ ℓ hp_leaf⟩
      invFun := fun ⟨⟨⟨p, hp⟩⟩, hempty⟩ ↦
        match hsub : subtreeAt P p with
        | some (.leaf a) => a
        | some (.branch l r) => by
            exfalso
            rw [planeChildren_of_branch P ⟨⟨p, hp⟩⟩ l r hsub] at hempty
            exact Finset.insert_ne_empty _ _ hempty
        | none => by
            exfalso
            have his := (mem_validAddresses_iff P p).mp hp
            simp [hsub] at his
      left_inv := by
        intro ℓ
        dsimp only
        split
        · next a hsub =>
          have hp_leaf := subtreeAt_planeLeafAddress P hP ℓ
          have heq := Option.some.inj (hsub.symm.trans hp_leaf)
          injection heq
        · next l r hsub =>
          have hp_leaf := subtreeAt_planeLeafAddress P hP ℓ
          rw [hp_leaf] at hsub
          cases hsub
        · next hsub =>
          have hp_leaf := subtreeAt_planeLeafAddress P hP ℓ
          rw [hp_leaf] at hsub
          cases hsub
      right_inv := by
        rintro ⟨⟨⟨p, hp⟩⟩, hempty⟩
        dsimp only
        split
        · next a hsub =>
          have heq : planeLeafAddress P hP a = p :=
            (planeLeafAddress_eq_iff P hP a p).mpr hsub
          exact Subtype.ext (ULift.ext (Subtype.ext heq))
        · next l r hsub =>
          exfalso
          rw [planeChildren_of_branch P ⟨⟨p, hp⟩⟩ l r hsub] at hempty
          exact Finset.insert_ne_empty _ _ hempty
        · next hsub =>
          exfalso
          have his := (mem_validAddresses_iff P p).mp hp
          simp [hsub] at his }

/-- Binary `0/1` (`false`/`true`) code of a vertex in `planeToFullBinaryTree P hP`. -/
noncomputable def planeVertexCode {L : Type u} {P : BinaryTreeShape L} {hP : IsPlaneTreeOn L P}
    (v : (planeToFullBinaryTree P hP).Vertex) : List Bool :=
  (ULift.down (α := {p : List Bool // p ∈ validAddresses P}) v).1

theorem planeVertexCode_injective {L : Type u} (P : BinaryTreeShape L) (hP : IsPlaneTreeOn L P) :
    Function.Injective (planeVertexCode (P := P) (hP := hP)) := by
  intro v₁ v₂ h
  rcases v₁ with ⟨⟨p₁, hp₁⟩⟩
  rcases v₂ with ⟨⟨p₂, hp₂⟩⟩
  exact ULift.ext (Subtype.ext h)

@[simp]
theorem planeVertexCode_root {L : Type u} (P : BinaryTreeShape L) (hP : IsPlaneTreeOn L P) :
    planeVertexCode (planeToFullBinaryTree P hP).root = [] := by
  rfl

@[simp]
theorem planeVertexCode_leafVertex {L : Type u} (P : BinaryTreeShape L) (hP : IsPlaneTreeOn L P)
    (ℓ : L) : planeVertexCode ((planeToFullBinaryTree P hP).leafVertex ℓ) =
      planeLeafAddress P hP ℓ := by
  rw [FullBinaryTree.leafVertex_def]
  rfl

theorem isSome_subtreeAt_planeVertexCode {L : Type u} {P : BinaryTreeShape L}
    {hP : IsPlaneTreeOn L P} (v : (planeToFullBinaryTree P hP).Vertex) :
    (subtreeAt P (planeVertexCode v)).isSome := by
  rcases v with ⟨⟨p, hp⟩⟩
  exact (mem_validAddresses_iff P p).mp hp

theorem exists_planeVertex_of_subtreeAt {L : Type u} (P : BinaryTreeShape L)
    (hP : IsPlaneTreeOn L P) (p : List Bool) {sub : BinaryTreeShape L}
    (hp : subtreeAt P p = some sub) :
    ∃ v : (planeToFullBinaryTree P hP).Vertex, planeVertexCode v = p := by
  refine ⟨(ULift.up ⟨p, (mem_validAddresses_iff P p).mpr (by rw [hp]; rfl)⟩ : PlaneVertex P), ?_⟩
  rfl

/-- In `planeToFullBinaryTree P hP`, `v ≤ w` holds iff `w`'s binary address is a prefix of `v`'s
binary address (`main.tex` lines 800–804). -/
theorem planeVertex_le_iff_isPrefix {L : Type u} {P : BinaryTreeShape L} {hP : IsPlaneTreeOn L P}
    (v w : (planeToFullBinaryTree P hP).Vertex) :
    v ≤ w ↔ planeVertexCode w <+: planeVertexCode v := by
  rw [FullBinaryTree.le_def]
  constructor
  · intro h
    induction h with
    | refl => exact List.prefix_refl _
    | @tail b c _ hbc ih =>
      rcases b with ⟨⟨pb, hpb⟩⟩
      rcases c with ⟨⟨pc, hpc⟩⟩
      change ULift.up ⟨pb, hpb⟩ ∈ planeChildren P ⟨⟨pc, hpc⟩⟩ at hbc
      cases hsub : subtreeAt P pc with
      | none => rw [planeChildren_of_none P ⟨⟨pc, hpc⟩⟩ hsub] at hbc; simp at hbc
      | some sub =>
        cases sub with
        | leaf a => rw [planeChildren_of_leaf P ⟨⟨pc, hpc⟩⟩ a hsub] at hbc; simp at hbc
        | branch l r =>
          rw [planeChildren_of_branch P ⟨⟨pc, hpc⟩⟩ l r hsub, Finset.mem_insert,
            Finset.mem_singleton] at hbc
          rcases hbc with h1 | h2
          · have hval : pb = pc ++ [false] := congrArg (fun x ↦ x.down.1) h1
            exact List.IsPrefix.trans ⟨[false], hval.symm⟩ ih
          · have hval : pb = pc ++ [true] := congrArg (fun x ↦ x.down.1) h2
            exact List.IsPrefix.trans ⟨[true], hval.symm⟩ ih
  · rintro ⟨s, hs⟩
    induction s using List.reverseRecOn generalizing v with
    | nil =>
      simp only [List.append_nil] at hs
      have hv : v = w := planeVertexCode_injective P hP hs.symm
      subst hv
      exact Relation.ReflTransGen.refl
    | append_singleton xs b ih =>
      have hp_some : (subtreeAt P (planeVertexCode w ++ xs)).isSome := by
        have hv_some := isSome_subtreeAt_planeVertexCode v
        rw [← hs, ← List.append_assoc] at hv_some
        exact isSome_subtreeAt_prefix P (planeVertexCode w ++ xs) [b] hv_some
      obtain ⟨sub_mid, hsub_mid⟩ := Option.isSome_iff_exists.mp hp_some
      obtain ⟨u, hu_code⟩ := exists_planeVertex_of_subtreeAt P hP (planeVertexCode w ++ xs) hsub_mid
      have huw := ih u hu_code.symm
      have hv_some := isSome_subtreeAt_planeVertexCode v
      rw [← hs, ← List.append_assoc,
        subtreeAt_append P sub_mid (planeVertexCode w ++ xs) [b] hsub_mid] at hv_some
      cases sub_mid with
      | leaf _ => simp at hv_some
      | branch l r =>
        have hvu : v ∈ (planeToFullBinaryTree P hP).children u := by
          rcases u with ⟨⟨pu, hpu⟩⟩
          rcases v with ⟨⟨pv, hpv⟩⟩
          change pu = planeVertexCode w ++ xs at hu_code
          subst hu_code
          change ULift.up ⟨pv, hpv⟩ ∈ planeChildren P ⟨⟨planeVertexCode w ++ xs, hpu⟩⟩
          rw [planeChildren_of_branch P ⟨⟨planeVertexCode w ++ xs, hpu⟩⟩ l r hsub_mid,
            Finset.mem_insert, Finset.mem_singleton]
          cases b
          · left; exact ULift.ext (Subtype.ext (hs.symm.trans (List.append_assoc _ _ _).symm))
          · right; exact ULift.ext (Subtype.ext (hs.symm.trans (List.append_assoc _ _ _).symm))
        exact Relation.ReflTransGen.head hvu huw

/-- If `subtreeAt P (planeVertexCode v) = some sub`, the descendant leaves of `v` are precisely the
leaf labels appearing in `sub`. -/
theorem descendantLeaves_planeToFullBinaryTree_eq {L : Type u} {P : BinaryTreeShape L}
    {hP : IsPlaneTreeOn L P} (v : (planeToFullBinaryTree P hP).Vertex) {sub : BinaryTreeShape L}
    (hsub : subtreeAt P (planeVertexCode v) = some sub) :
    (planeToFullBinaryTree P hP).descendantLeaves v = {ℓ : L | ℓ ∈ sub.leafLabels} := by
  ext ℓ
  rw [FullBinaryTree.mem_descendantLeaves_iff, planeVertex_le_iff_isPrefix,
    planeVertexCode_leafVertex, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q, hq⟩
    have hleaf := subtreeAt_planeLeafAddress P hP ℓ
    rw [← hq, subtreeAt_append P sub (planeVertexCode v) q hsub] at hleaf
    exact mem_leafLabels_of_subtreeAt_leaf hleaf
  · intro hmem
    have hmem_pair : ℓ ∈ (leafAddressPairs sub).map Prod.snd := by
      rw [map_snd_leafAddressPairs]; exact hmem
    obtain ⟨⟨q, a⟩, hq_mem, ha⟩ := List.mem_map.mp hmem_pair
    dsimp at ha
    subst ha
    have hq_leaf : subtreeAt sub q = some (.leaf a) := (mem_leafAddressPairs_iff sub q a).mp hq_mem
    have htot : subtreeAt P (planeVertexCode v ++ q) = some (.leaf a) := by
      rw [subtreeAt_append P sub (planeVertexCode v) q hsub, hq_leaf]
    have heq := (planeLeafAddress_eq_iff P hP a (planeVertexCode v ++ q)).mpr htot
    exact ⟨q, heq.symm⟩

/-! ### 2. Mirror Plane Tree, Vertex Heights, Hierarchical and Train-Track Trees -/

/-- Dual (left-right mirrored) plane tree `𝒯*` exchanging left and right children everywhere
(`main.tex` line 1055). -/
def mirrorPlaneTree {α : Type u} : BinaryTreeShape α → BinaryTreeShape α
  | .leaf a => .leaf a
  | .branch l r => .branch (mirrorPlaneTree r) (mirrorPlaneTree l)

@[simp]
theorem mirrorPlaneTree_leaf {α : Type u} (a : α) :
    mirrorPlaneTree (.leaf a) = .leaf a := by rfl

@[simp]
theorem mirrorPlaneTree_branch {α : Type u} (l r : BinaryTreeShape α) :
    mirrorPlaneTree (.branch l r) = .branch (mirrorPlaneTree r) (mirrorPlaneTree l) := by rfl

@[simp]
theorem leafLabels_mirrorPlaneTree {α : Type u} (t : BinaryTreeShape α) :
    (mirrorPlaneTree t).leafLabels = t.leafLabels.reverse := by
  induction t with
  | leaf _ => rfl
  | branch l r ihl ihr =>
    simp [mirrorPlaneTree, BinaryTreeShape.leafLabels_branch, ihl, ihr]

/-- Height `h_v` of a binary `0/1` (`false`/`true`) vertex code: the number of `1`s (`true`s)
occurring before the final `0` (`false`) (`main.tex` lines 860–865). -/
def codeHeight (code : List Bool) : ℕ :=
  (code.reverse.dropWhile (· == true)).count true

theorem codeHeight_def (code : List Bool) :
    codeHeight code = (code.reverse.dropWhile (· == true)).count true := by rfl

/-- Dual height `h^*_v` of a binary `0/1` vertex code: the number of `0`s (`false`s) occurring
before the final `1` (`true`) (`main.tex` lines 866–867). -/
def dualCodeHeight (code : List Bool) : ℕ :=
  codeHeight (code.map (!·))

theorem dualCodeHeight_def (code : List Bool) :
    dualCodeHeight code = codeHeight (code.map (!·)) := by rfl

@[simp]
theorem codeHeight_nil : codeHeight [] = 0 := by rfl

@[simp]
theorem codeHeight_append_true (code : List Bool) :
    codeHeight (code ++ [true]) = codeHeight code := by
  simp [codeHeight]

@[simp]
theorem codeHeight_append_false (code : List Bool) :
    codeHeight (code ++ [false]) = code.count true := by
  simp [codeHeight]

@[simp]
theorem dualCodeHeight_append_false (code : List Bool) :
    dualCodeHeight (code ++ [false]) = dualCodeHeight code := by
  simp [dualCodeHeight]

@[simp]
theorem dualCodeHeight_append_true (code : List Bool) :
    dualCodeHeight (code ++ [true]) = code.count false := by
  have hcnt : (code.map (!·)).count true = code.count false := by
    induction code with
    | nil => rfl
    | cons b bs ih => cases b <;> simp [ih]
  simp [dualCodeHeight, hcnt]

/-- Height `h_ℓ` of leaf `ℓ` in a plane tree `P` (`main.tex` line 860). -/
noncomputable def planeLeafHeight {L : Type u} (P : BinaryTreeShape L) (hP : IsPlaneTreeOn L P)
    (ℓ : L) : ℕ :=
  codeHeight (planeLeafAddress P hP ℓ)

theorem planeLeafHeight_def {L : Type u} (P : BinaryTreeShape L) (hP : IsPlaneTreeOn L P) (ℓ : L) :
    planeLeafHeight P hP ℓ = codeHeight (planeLeafAddress P hP ℓ) := by rfl

/-- Dual height `h^*_ℓ` of leaf `ℓ` in a plane tree `P` (`main.tex` line 866). -/
noncomputable def planeLeafDualHeight {L : Type u} (P : BinaryTreeShape L) (hP : IsPlaneTreeOn L P)
    (ℓ : L) : ℕ :=
  dualCodeHeight (planeLeafAddress P hP ℓ)

theorem planeLeafDualHeight_def {L : Type u} (P : BinaryTreeShape L) (hP : IsPlaneTreeOn L P)
    (ℓ : L) : planeLeafDualHeight P hP ℓ = dualCodeHeight (planeLeafAddress P hP ℓ) := by rfl

/-- Functorial relabeling of leaves in `BinaryTreeShape`. -/
def mapBinaryTreeShape {α β : Type u} (f : α → β) : BinaryTreeShape α → BinaryTreeShape β
  | .leaf a => .leaf (f a)
  | .branch l r => .branch (mapBinaryTreeShape f l) (mapBinaryTreeShape f r)

@[simp]
theorem mapBinaryTreeShape_leaf {α β : Type u} (f : α → β) (a : α) :
    mapBinaryTreeShape f (.leaf a) = .leaf (f a) := by rfl

@[simp]
theorem mapBinaryTreeShape_branch {α β : Type u} (f : α → β) (l r : BinaryTreeShape α) :
    mapBinaryTreeShape f (.branch l r) =
      .branch (mapBinaryTreeShape f l) (mapBinaryTreeShape f r) := by rfl

@[simp]
theorem leafLabels_mapBinaryTreeShape {α β : Type u} (f : α → β) (t : BinaryTreeShape α) :
    (mapBinaryTreeShape f t).leafLabels = t.leafLabels.map f := by
  induction t with
  | leaf _ => rfl
  | branch l r ihl ihr =>
    simp [mapBinaryTreeShape, BinaryTreeShape.leafLabels_branch, ihl, ihr]

/-- The plane hierarchical (perfect) binary tree `H𝒯_k` of depth `k` on `Fin (2 ^ k)`
(`main.tex` lines 284–288). -/
def hierarchicalPlaneTree : (k : ℕ) → BinaryTreeShape (Fin (2 ^ k))
  | 0 => .leaf ⟨0, by decide⟩
  | k + 1 =>
      .branch
        (mapBinaryTreeShape (fun i : Fin (2 ^ k) ↦ ⟨i.1, by have := i.2; omega⟩)
          (hierarchicalPlaneTree k))
        (mapBinaryTreeShape (fun i : Fin (2 ^ k) ↦ ⟨2 ^ k + i.1, by have := i.2; omega⟩)
          (hierarchicalPlaneTree k))

@[simp]
theorem hierarchicalPlaneTree_zero : hierarchicalPlaneTree 0 = .leaf ⟨0, by decide⟩ := by rfl

theorem hierarchicalPlaneTree_succ (k : ℕ) :
    hierarchicalPlaneTree (k + 1) =
      .branch
        (mapBinaryTreeShape (fun i : Fin (2 ^ k) ↦ ⟨i.1, by have := i.2; omega⟩)
          (hierarchicalPlaneTree k))
        (mapBinaryTreeShape (fun i : Fin (2 ^ k) ↦ ⟨2 ^ k + i.1, by have := i.2; omega⟩)
          (hierarchicalPlaneTree k)) := by rfl

theorem isOrderedPlaneTree_hierarchicalPlaneTree (k : ℕ) :
    IsOrderedPlaneTree (2 ^ k) (hierarchicalPlaneTree k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [IsOrderedPlaneTree] at ih ⊢
    simp only [hierarchicalPlaneTree, BinaryTreeShape.leafLabels_branch,
      leafLabels_mapBinaryTreeShape, ih, List.map_ofFn, Function.comp_def, id_eq]
    apply List.ext_getElem
    · simp only [List.length_append, List.length_ofFn]
      omega
    · intro i h₁ h₂
      rw [List.getElem_ofFn, id_eq]
      by_cases hlt : i < 2 ^ k
      · rw [List.getElem_append_left (by simpa using hlt), List.getElem_ofFn]
      · rw [List.getElem_append_right (by simpa using hlt), List.getElem_ofFn]
        ext
        simp only [List.length_ofFn]
        omega

/-- Underlying `FullBinaryTree (Fin (2 ^ k))` of `H𝒯_k`. -/
noncomputable def hierarchicalTree (k : ℕ) : FullBinaryTree (Fin (2 ^ k)) :=
  planeToFullBinaryTree (hierarchicalPlaneTree k)
    (isOrderedPlaneTree_hierarchicalPlaneTree k).isPlaneTreeOn

theorem hierarchicalTree_def (k : ℕ) :
    hierarchicalTree k = planeToFullBinaryTree (hierarchicalPlaneTree k)
      (isOrderedPlaneTree_hierarchicalPlaneTree k).isPlaneTreeOn := by rfl

/-- `|𝒱(H𝒯_k)| = 2^(k + 1) - 1` (`main.tex` line 287). -/
theorem card_vertex_hierarchicalTree (k : ℕ) :
    Fintype.card (hierarchicalTree k).Vertex = 2 ^ (k + 1) - 1 := by
  rw [(hierarchicalTree k).card_vertex_eq, Fintype.card_fin]
  have hpow : 2 * 2 ^ k = 2 ^ (k + 1) := by ring
  rw [hpow]

/-- Auxiliary plane train-track tree on `Fin (m + 1)`. -/
def trainTrackPlaneTreeSucc : (m : ℕ) → BinaryTreeShape (Fin (m + 1))
  | 0 => .leaf 0
  | m + 1 =>
      .branch (mapBinaryTreeShape Fin.castSucc (trainTrackPlaneTreeSucc m))
        (.leaf (Fin.last (m + 1)))

@[simp]
theorem trainTrackPlaneTreeSucc_zero : trainTrackPlaneTreeSucc 0 = .leaf 0 := by rfl

theorem trainTrackPlaneTreeSucc_succ (m : ℕ) :
    trainTrackPlaneTreeSucc (m + 1) =
      .branch (mapBinaryTreeShape Fin.castSucc (trainTrackPlaneTreeSucc m))
        (.leaf (Fin.last (m + 1))) := by rfl

/-- The plane train-track binary tree `T𝒯_n` on `Fin n` (`n ≥ 1`) (`main.tex` lines 309–334). -/
def trainTrackPlaneTree (n : ℕ) (hn : 0 < n) : BinaryTreeShape (Fin n) :=
  mapBinaryTreeShape (finCongr (Nat.succ_pred_eq_of_pos hn)) (trainTrackPlaneTreeSucc (n - 1))

theorem trainTrackPlaneTree_def (n : ℕ) (hn : 0 < n) :
    trainTrackPlaneTree n hn =
      mapBinaryTreeShape (finCongr (Nat.succ_pred_eq_of_pos hn))
        (trainTrackPlaneTreeSucc (n - 1)) := by rfl

theorem isOrderedPlaneTree_trainTrackPlaneTreeSucc (m : ℕ) :
    IsOrderedPlaneTree (m + 1) (trainTrackPlaneTreeSucc m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [IsOrderedPlaneTree] at ih ⊢
    simp only [trainTrackPlaneTreeSucc, BinaryTreeShape.leafLabels_branch,
      leafLabels_mapBinaryTreeShape, BinaryTreeShape.leafLabels_leaf, ih, List.map_ofFn,
      Function.comp_def]
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      rw [List.getElem_ofFn, id_eq]
      by_cases hlt : i < m + 1
      · rw [List.getElem_append_left (by simpa using hlt), List.getElem_ofFn]
        rfl
      · have hi : i = m + 1 := by simp at h₂; omega
        subst hi
        rw [List.getElem_append_right (by simp)]
        simp [Fin.last]

theorem isOrderedPlaneTree_trainTrackPlaneTree (n : ℕ) (hn : 0 < n) :
    IsOrderedPlaneTree n (trainTrackPlaneTree n hn) := by
  rw [IsOrderedPlaneTree, trainTrackPlaneTree, leafLabels_mapBinaryTreeShape,
    isOrderedPlaneTree_trainTrackPlaneTreeSucc (n - 1), List.map_ofFn]
  apply List.ext_getElem
  · simp; omega
  · intro i h₁ h₂
    simp only [List.getElem_ofFn, Function.comp_apply, id_eq]
    rfl

/-- Underlying `FullBinaryTree (Fin n)` of `T𝒯_n` (`n ≥ 1`). -/
noncomputable def trainTrackTree (n : ℕ) (hn : 0 < n) : FullBinaryTree (Fin n) :=
  planeToFullBinaryTree (trainTrackPlaneTree n hn)
    (isOrderedPlaneTree_trainTrackPlaneTree n hn).isPlaneTreeOn

theorem trainTrackTree_def (n : ℕ) (hn : 0 < n) :
    trainTrackTree n hn = planeToFullBinaryTree (trainTrackPlaneTree n hn)
      (isOrderedPlaneTree_trainTrackPlaneTree n hn).isPlaneTreeOn := by rfl

end Papers.arxiv_2601_19805
