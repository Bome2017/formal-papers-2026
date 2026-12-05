module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kassie Archer, Robert Laudone, "Pattern
   restricted parking functions with limited preferences", arXiv:2610.02489,
   https://arxiv.org/abs/2610.02489. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02489.Defs
public import PaperLib.Combinatorics.SimpleGraph.RootedTree

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

/-!
# Chassaing–Marckert Tree Bijection for Limited-Preference Parking Functions

Formalization of the rooted labeled tree bijection for $\ell$-limited-preference parking
functions in Section 3 (`\label{sec: limited-pref}`) of Kassie Archer and Robert P. Laudone,
*Pattern restricted parking functions with limited preferences* (`arXiv:2610.02489`).

## Main declarations

- `Papers.«arxiv-2610.02489».RootedLabeledTree`: the type $\mathcal{T}_n$ of rooted labeled trees
  on `Fin (n + 1)` with root `0`.
- `Papers.«arxiv-2610.02489».BoundedChildrenTree`: the type of trees in $\mathcal{T}_n$ in which
  every vertex has at most `l` children relative to root `0`.
- `Papers.«arxiv-2610.02489».parkingEquivRootedTree`: the Chassaing–Marckert breadth-first search
  bijection between parking functions of length `n` and `RootedLabeledTree n`.
- `Papers.«arxiv-2610.02489».limitedParkingEquivTree`: restriction of the Chassaing–Marckert
  bijection to $\ell$-limited-preference parking functions and `BoundedChildrenTree n l`.
- `Papers.«arxiv-2610.02489».card_limitedParking_eq_card_trees`,
  `Papers.«arxiv-2610.02489».card_limitedParking_eq_fintypeCard_trees`: exact cardinality
  identities `avoidingCount n {patOnes l} = Nat.card (BoundedChildrenTree n l)` and its
  `Fintype.card` counterpart.
- Non-vacuity and sharpness witnesses on `Fin 2` and `Fin 3`.

## Source correspondence

* `Pattern-restricted-parking-functions.tex`:
  Section 3 (`\label{sec: limited-pref}`), definition of $\mathcal{T}_n$ (line 139) and
  Proposition on $\ell$-limited preferences via the Chassaing–Marckert bijection (lines 140–143).
-/

public section

namespace Papers.arxiv_2610_02489

open Combinatorics SimpleGraph

/-! ### Rooted labeled trees and bounded-children trees -/

section TreeCarriers

private lemma childrenFinset_congr {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    (inst₁ inst₂ : G.LocallyFinite) (o v : V) :
    @IsTree.childrenFinset V G hG inst₁ o v =
      @IsTree.childrenFinset V G hG inst₂ o v := by
  ext w
  simp [IsTree.mem_childrenFinset_iff]

/-- The type $\mathcal{T}_n$ of rooted labeled trees on `Fin (n + 1)` with root `0`. -/
@[expose] def RootedLabeledTree (n : ℕ) : Type :=
  { T : SimpleGraph (Fin (n + 1)) // T.IsTree }

theorem rootedLabeledTree_def (n : ℕ) :
    RootedLabeledTree n = { T : SimpleGraph (Fin (n + 1)) // T.IsTree } := by
  rfl

/-- The underlying simple graph of a `RootedLabeledTree`. -/
def RootedLabeledTree.graph {n : ℕ} (t : RootedLabeledTree n) : SimpleGraph (Fin (n + 1)) :=
  t.1

/-- Proof that the underlying graph of a `RootedLabeledTree` is a tree. -/
theorem RootedLabeledTree.isTree {n : ℕ} (t : RootedLabeledTree n) : t.graph.IsTree :=
  t.2

/-- Construct a `RootedLabeledTree n` from a tree on `Fin (n + 1)`. -/
def RootedLabeledTree.mk' {n : ℕ} (T : SimpleGraph (Fin (n + 1))) (hT : T.IsTree) :
    RootedLabeledTree n :=
  ⟨T, hT⟩

@[simp]
theorem RootedLabeledTree.graph_mk' {n : ℕ} (T : SimpleGraph (Fin (n + 1))) (hT : T.IsTree) :
    (RootedLabeledTree.mk' T hT).graph = T := by
  rfl

@[ext]
theorem RootedLabeledTree.ext {n : ℕ} {t₁ t₂ : RootedLabeledTree n}
    (h : t₁.graph = t₂.graph) : t₁ = t₂ :=
  Subtype.ext h

/-- Equivalence between `RootedLabeledTree n` and `{ T : SimpleGraph (Fin (n + 1)) // T.IsTree }`.
-/
def RootedLabeledTree.equivSubtype (n : ℕ) :
    RootedLabeledTree n ≃ { T : SimpleGraph (Fin (n + 1)) // T.IsTree } :=
  Equiv.refl _

@[simp]
theorem RootedLabeledTree.equivSubtype_apply (n : ℕ) (t : RootedLabeledTree n) :
    (RootedLabeledTree.equivSubtype n t).1 = t.graph := by
  rfl

@[simp]
theorem RootedLabeledTree.equivSubtype_symm_apply (n : ℕ)
    (s : { T : SimpleGraph (Fin (n + 1)) // T.IsTree }) :
    (RootedLabeledTree.equivSubtype n).symm s = RootedLabeledTree.mk' s.1 s.2 := by
  rfl

/-- `Fintype` instance for `RootedLabeledTree n`. -/
noncomputable instance instFintypeRootedLabeledTree (n : ℕ) : Fintype (RootedLabeledTree n) := by
  classical
  exact inferInstanceAs (Fintype { T : SimpleGraph (Fin (n + 1)) // T.IsTree })

/-- The type of rooted labeled trees on `Fin (n + 1)` with root `0` in which every vertex has at
most `l` children. -/
@[expose] def BoundedChildrenTree (n l : ℕ) : Type :=
  { T : SimpleGraph (Fin (n + 1)) //
    ∃ hT : T.IsTree,
      have : T.LocallyFinite := fun _ ↦ Fintype.ofFinite _
      ∀ v : Fin (n + 1), (hT.childrenFinset 0 v).card ≤ l }

theorem boundedChildrenTree_def (n l : ℕ) :
    BoundedChildrenTree n l =
      { T : SimpleGraph (Fin (n + 1)) //
        ∃ hT : T.IsTree,
          have : T.LocallyFinite := fun _ ↦ Fintype.ofFinite _
          ∀ v : Fin (n + 1), (hT.childrenFinset 0 v).card ≤ l } := by
  rfl

/-- The underlying simple graph of a `BoundedChildrenTree`. -/
def BoundedChildrenTree.graph {n l : ℕ} (t : BoundedChildrenTree n l) :
    SimpleGraph (Fin (n + 1)) :=
  t.1

/-- Proof that the underlying graph of a `BoundedChildrenTree` is a tree. -/
theorem BoundedChildrenTree.isTree {n l : ℕ} (t : BoundedChildrenTree n l) :
    t.graph.IsTree :=
  t.2.1

/-- Every vertex in a `BoundedChildrenTree n l` has at most `l` children relative to root `0`. -/
theorem BoundedChildrenTree.card_childrenFinset_le {n l : ℕ} (t : BoundedChildrenTree n l)
    [t.graph.LocallyFinite] (v : Fin (n + 1)) :
    (t.isTree.childrenFinset 0 v).card ≤ l := by
  have hle := t.2.2 v
  rwa [childrenFinset_congr t.isTree _ (fun _ ↦ Fintype.ofFinite _) 0 v]

/-- Construct a `BoundedChildrenTree n l` from a tree whose vertices each have at most `l`
children relative to root `0`. -/
def BoundedChildrenTree.mk' {n l : ℕ} (T : SimpleGraph (Fin (n + 1))) (hT : T.IsTree)
    [T.LocallyFinite] (hle : ∀ v : Fin (n + 1), (hT.childrenFinset 0 v).card ≤ l) :
    BoundedChildrenTree n l :=
  ⟨T, hT, fun v ↦ by
    have hv := hle v
    rwa [childrenFinset_congr hT (fun _ ↦ Fintype.ofFinite _) _ 0 v]⟩

@[simp]
theorem BoundedChildrenTree.graph_mk' {n l : ℕ} (T : SimpleGraph (Fin (n + 1))) (hT : T.IsTree)
    [T.LocallyFinite] (hle : ∀ v : Fin (n + 1), (hT.childrenFinset 0 v).card ≤ l) :
    (BoundedChildrenTree.mk' T hT hle).graph = T := by
  rfl

@[ext]
theorem BoundedChildrenTree.ext {n l : ℕ} {t₁ t₂ : BoundedChildrenTree n l}
    (h : t₁.graph = t₂.graph) : t₁ = t₂ :=
  Subtype.ext h

/-- `Fintype` instance for `BoundedChildrenTree n l`. -/
noncomputable instance instFintypeBoundedChildrenTree (n l : ℕ) :
    Fintype (BoundedChildrenTree n l) := by
  classical
  exact inferInstanceAs (Fintype
    { T : SimpleGraph (Fin (n + 1)) //
      ∃ hT : T.IsTree,
        have : T.LocallyFinite := fun _ ↦ Fintype.ofFinite _
        ∀ v : Fin (n + 1), (hT.childrenFinset 0 v).card ≤ l })

end TreeCarriers

/-! ### Forward Chassaing–Marckert BFS construction -/

section ForwardBFS

private def pfLevel {n : ℕ} (x : Fin n → Fin n) (t : ℕ) : Finset (Fin (n + 1)) :=
  (Finset.univ.filter fun i : Fin n ↦ (x i : ℕ) = t).image Fin.succ

private def pfQueue {n : ℕ} (x : Fin n → Fin n) : ℕ → List (Fin (n + 1))
  | 0 => [0]
  | t + 1 => pfQueue x t ++ (pfLevel x t).sort

private lemma pfQueue_zero {n : ℕ} (x : Fin n → Fin n) : pfQueue x 0 = [0] := rfl

private lemma pfQueue_succ {n : ℕ} (x : Fin n → Fin n) (t : ℕ) :
    pfQueue x (t + 1) = pfQueue x t ++ (pfLevel x t).sort :=
  rfl

private lemma pfQueue_prefix_succ {n : ℕ} (x : Fin n → Fin n) (t : ℕ) :
    pfQueue x t <+: pfQueue x (t + 1) :=
  List.prefix_append _ _

private lemma pfQueue_prefix_of_le {n : ℕ} (x : Fin n → Fin n) {s t : ℕ} (hst : s ≤ t) :
    pfQueue x s <+: pfQueue x t := by
  induction t with
  | zero =>
    obtain rfl : s = 0 := Nat.le_zero.mp hst
    exact ⟨[], List.append_nil _⟩
  | succ t ih =>
    rcases Nat.le_succ_iff.mp hst with h | rfl
    · exact (ih h).trans (pfQueue_prefix_succ x t)
    · exact ⟨[], List.append_nil _⟩

private lemma mem_pfLevel_iff {n : ℕ} (x : Fin n → Fin n) (t : ℕ) (w : Fin (n + 1)) :
    w ∈ pfLevel x t ↔ ∃ i : Fin n, (x i : ℕ) = t ∧ i.succ = w := by
  simp [pfLevel]

private lemma mem_pfQueue_iff {n : ℕ} (x : Fin n → Fin n) (t : ℕ) (w : Fin (n + 1)) :
    w ∈ pfQueue x t ↔ w = 0 ∨ ∃ i : Fin n, w = i.succ ∧ (x i : ℕ) < t := by
  induction t with
  | zero => simp [pfQueue_zero]
  | succ t ih =>
    rw [pfQueue_succ, List.mem_append, Finset.mem_sort, ih, mem_pfLevel_iff]
    constructor
    · rintro ((rfl | ⟨i, rfl, hlt⟩) | ⟨i, hi, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨i, rfl, Nat.lt_succ_of_lt hlt⟩
      · exact Or.inr ⟨i, rfl, hi ▸ Nat.lt_succ_self t⟩
    · rintro (rfl | ⟨i, rfl, hlt⟩)
      · exact Or.inl (Or.inl rfl)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
        · exact Or.inl (Or.inr ⟨i, rfl, h⟩)
        · exact Or.inr ⟨i, h, rfl⟩

private lemma mem_pfQueue_n {n : ℕ} (x : Fin n → Fin n) (w : Fin (n + 1)) :
    w ∈ pfQueue x n := by
  rw [mem_pfQueue_iff]
  refine Fin.cases (Or.inl rfl) (fun i ↦ Or.inr ⟨i, rfl, (x i).isLt⟩) w

private lemma pfQueue_nodup {n : ℕ} (x : Fin n → Fin n) (t : ℕ) : (pfQueue x t).Nodup := by
  induction t with
  | zero => simp [pfQueue_zero]
  | succ t ih =>
    rw [pfQueue_succ, List.nodup_append]
    refine ⟨ih, Finset.sort_nodup _ _, ?_⟩
    rintro w hw₁ b hb rfl
    rw [Finset.mem_sort, mem_pfLevel_iff] at hb
    rw [mem_pfQueue_iff] at hw₁
    rcases hb with ⟨j, _, rfl⟩
    rcases hw₁ with h0 | ⟨i, heq, hi⟩
    · exact Fin.succ_ne_zero j h0
    · have hij : j = i := Fin.succ_inj.mp heq
      subst hij
      omega

private lemma length_pfQueue {n : ℕ} (x : Fin n → Fin n) (t : ℕ) :
    (pfQueue x t).length = 1 + (Finset.univ.filter fun i : Fin n ↦ (x i : ℕ) < t).card := by
  induction t with
  | zero => simp [pfQueue_zero]
  | succ t ih =>
    rw [pfQueue_succ, List.length_append, ih, Finset.length_sort]
    have hcard_lvl : (pfLevel x t).card =
        (Finset.univ.filter fun i : Fin n ↦ (x i : ℕ) = t).card := by
      rw [pfLevel, Finset.card_image_of_injective _ (Fin.succ_injective n)]
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin n ↦ (x i : ℕ) < t)
        (Finset.univ.filter fun i : Fin n ↦ (x i : ℕ) = t) := by
      refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
      rw [Finset.mem_filter] at hi₁ hi₂
      omega
    have hunion : (Finset.univ.filter fun i : Fin n ↦ (x i : ℕ) < t + 1) =
        (Finset.univ.filter fun i : Fin n ↦ (x i : ℕ) < t) ∪
          (Finset.univ.filter fun i : Fin n ↦ (x i : ℕ) = t) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      omega
    rw [hcard_lvl, hunion, Finset.card_union_of_disjoint hdisj, Nat.add_assoc]

private lemma length_pfQueue_n {n : ℕ} (x : Fin n → Fin n) : (pfQueue x n).length = n + 1 := by
  rw [length_pfQueue]
  have hfull : (Finset.univ.filter fun i : Fin n ↦ (x i : ℕ) < n) = Finset.univ := by
    ext i
    simp
  rw [hfull, Finset.card_univ, Fintype.card_fin, Nat.add_comm]

private lemma le_length_pfQueue_of_isParkingFunction {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) {t : ℕ} (ht : t ≤ n) :
    t + 1 ≤ (pfQueue x t).length := by
  rw [length_pfQueue]
  cases t with
  | zero => simp
  | succ m =>
    have hm : m < n := ht
    have hpf := isParkingFunction_iff.mp hx ⟨m, hm⟩
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ x i ≤ ⟨m, hm⟩) =
        (Finset.univ.filter fun i : Fin n ↦ (x i : ℕ) < m + 1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
      omega
    rw [hfilt] at hpf
    dsimp only at hpf
    omega

private def pfVert {n : ℕ} (x : Fin n → Fin n) (t : Fin (n + 1)) : Fin (n + 1) :=
  (pfQueue x n)[t.1]'(by rw [length_pfQueue_n]; exact t.2)

private def pfParent {n : ℕ} (x : Fin n → Fin n) (i : Fin n) : Fin (n + 1) :=
  pfVert x ⟨(x i : ℕ), Nat.lt_succ_of_lt (x i).2⟩

private lemma pfVert_zero {n : ℕ} (x : Fin n → Fin n) : pfVert x 0 = 0 := by
  have hpref := pfQueue_prefix_of_le x (Nat.zero_le n)
  have h0 : 0 < (pfQueue x 0).length := by simp [pfQueue_zero]
  have h0n : 0 < (pfQueue x n).length := by rw [length_pfQueue_n]; exact Nat.zero_lt_succ n
  change (pfQueue x n)[0]'h0n = 0
  rw [← hpref.getElem h0]
  rfl

private lemma pfVert_injective {n : ℕ} (x : Fin n → Fin n) :
    Function.Injective (pfVert x) := by
  intro t₁ t₂ h
  have hnd := pfQueue_nodup x n
  have h1 : (pfQueue x n).idxOf (pfVert x t₁) = t₁.1 := by
    simp [pfVert, hnd]
  have h2 : (pfQueue x n).idxOf (pfVert x t₂) = t₂.1 := by
    simp [pfVert, hnd]
  exact Fin.ext (h1.symm.trans (congrArg (pfQueue x n).idxOf h |>.trans h2))

private lemma idxOf_pfVert {n : ℕ} (x : Fin n → Fin n) (t : Fin (n + 1)) :
    (pfQueue x n).idxOf (pfVert x t) = t.1 := by
  simp [pfVert, pfQueue_nodup x n]

private lemma pfVert_idxOf {n : ℕ} (x : Fin n → Fin n) (w : Fin (n + 1)) :
    pfVert x ⟨(pfQueue x n).idxOf w,
      Nat.lt_of_lt_of_eq (List.idxOf_lt_length_of_mem (mem_pfQueue_n x w)) (length_pfQueue_n x)⟩ =
      w :=
  List.getElem_idxOf (List.idxOf_lt_length_of_mem (mem_pfQueue_n x w))

private lemma lt_idxOf_succ_of_isParkingFunction {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) (i : Fin n) :
    (x i : ℕ) < (pfQueue x n).idxOf i.succ := by
  have hmem : i.succ ∈ pfQueue x n := mem_pfQueue_n x i.succ
  have hnot : i.succ ∉ pfQueue x (x i : ℕ) := by
    rw [mem_pfQueue_iff]
    rintro (h0 | ⟨j, heq, hj⟩)
    · exact Fin.succ_ne_zero i h0
    · have hij := Fin.succ_inj.mp heq
      subst hij
      omega
  have hpref := pfQueue_prefix_of_le x (Nat.le_of_lt (x i).isLt)
  have hle : (pfQueue x (x i : ℕ)).length ≤ (pfQueue x n).idxOf i.succ := by
    by_contra hlt
    have hk : (pfQueue x n).idxOf i.succ < (pfQueue x (x i : ℕ)).length := Nat.lt_of_not_ge hlt
    have hget : (pfQueue x (x i : ℕ))[(pfQueue x n).idxOf i.succ]'hk = i.succ := by
      rw [hpref.getElem hk, List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem)]
    exact hnot (hget ▸ List.getElem_mem hk)
  have hpf := le_length_pfQueue_of_isParkingFunction hx (Nat.le_of_lt (x i).isLt)
  omega

private lemma pfParent_ne_succ {n : ℕ} {x : Fin n → Fin n} (hx : IsParkingFunction x)
    (i : Fin n) : pfParent x i ≠ i.succ := by
  intro heq
  have hlt := lt_idxOf_succ_of_isParkingFunction hx i
  have hidx := congrArg (pfQueue x n).idxOf heq
  rw [pfParent, idxOf_pfVert] at hidx
  simp only at hidx
  omega

private def pfGraph {n : ℕ} (x : Fin n → Fin n) : SimpleGraph (Fin (n + 1)) :=
  SimpleGraph.fromRel fun a b ↦ ∃ i : Fin n, a = i.succ ∧ b = pfParent x i

private lemma pfGraph_adj_iff_of_isParkingFunction {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) (a b : Fin (n + 1)) :
    (pfGraph x).Adj a b ↔
      (∃ i : Fin n, a = i.succ ∧ b = pfParent x i) ∨
        (∃ i : Fin n, b = i.succ ∧ a = pfParent x i) := by
  rw [pfGraph, SimpleGraph.fromRel_adj]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rintro rfl
  rcases h with ⟨i, rfl, hpar⟩ | ⟨i, rfl, hpar⟩
  · exact pfParent_ne_succ hx i hpar.symm
  · exact pfParent_ne_succ hx i hpar.symm

private lemma pfGraph_adj_parent {n : ℕ} {x : Fin n → Fin n} (hx : IsParkingFunction x)
    (i : Fin n) : (pfGraph x).Adj i.succ (pfParent x i) :=
  (pfGraph_adj_iff_of_isParkingFunction hx _ _).mpr (Or.inl ⟨i, rfl, rfl⟩)

private lemma pfGraph_connected {n : ℕ} {x : Fin n → Fin n} (hx : IsParkingFunction x) :
    (pfGraph x).Connected := by
  have hreach_vert : ∀ (k : ℕ) (hk : k < n + 1),
      (pfGraph x).Reachable 0 (pfVert x ⟨k, hk⟩) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      cases k with
      | zero =>
        rw [Fin.zero_eta, pfVert_zero]
      | succ m =>
        have hne0 : pfVert x ⟨m + 1, hk⟩ ≠ 0 := by
          intro h0
          have hinj := pfVert_injective x (h0.trans (pfVert_zero x).symm)
          exact Nat.succ_ne_zero m (congrArg Fin.val hinj)
        obtain ⟨i, hi⟩ := Fin.exists_succ_eq_of_ne_zero hne0
        have hlt : (x i : ℕ) < m + 1 := by
          have hidx := lt_idxOf_succ_of_isParkingFunction hx i
          have hhi : (pfQueue x n).idxOf i.succ = m + 1 := by
            rw [hi, idxOf_pfVert]
          omega
        have hpar_reach := ih (x i : ℕ) hlt (Nat.lt_succ_of_lt (x i).isLt)
        have hadj : (pfGraph x).Adj (pfParent x i) i.succ := (pfGraph_adj_parent hx i).symm
        rw [← hi]
        exact hpar_reach.trans hadj.reachable
  refine Connected.mk fun u v ↦ ?_
  have hu : (pfGraph x).Reachable 0 u := by
    simpa [pfVert_idxOf] using hreach_vert ((pfQueue x n).idxOf u)
      (Nat.lt_of_lt_of_eq (List.idxOf_lt_length_of_mem (mem_pfQueue_n x u)) (length_pfQueue_n x))
  have hv : (pfGraph x).Reachable 0 v := by
    simpa [pfVert_idxOf] using hreach_vert ((pfQueue x n).idxOf v)
      (Nat.lt_of_lt_of_eq (List.idxOf_lt_length_of_mem (mem_pfQueue_n x v)) (length_pfQueue_n x))
  exact hu.symm.trans hv

private lemma pfGraph_card_edgeSet {n : ℕ} {x : Fin n → Fin n} (hx : IsParkingFunction x) :
    Nat.card (pfGraph x).edgeSet = n := by
  let f : Fin n → (pfGraph x).edgeSet :=
    fun i ↦ ⟨s(i.succ, pfParent x i), by simpa using pfGraph_adj_parent hx i⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro i j hij
      have heq := congrArg Subtype.val hij
      dsimp only [f] at heq
      rcases Sym2.eq_iff.mp heq with ⟨hi, _⟩ | ⟨h1, h2⟩
      · exact Fin.succ_inj.mp hi
      · exfalso
        have hlt1 := lt_idxOf_succ_of_isParkingFunction hx i
        have hlt2 := lt_idxOf_succ_of_isParkingFunction hx j
        have hi1 : (pfQueue x n).idxOf i.succ = (x j : ℕ) := by
          rw [h1, pfParent, idxOf_pfVert]
        have hj1 : (pfQueue x n).idxOf j.succ = (x i : ℕ) := by
          rw [← h2, pfParent, idxOf_pfVert]
        omega
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with | _ a b =>
      rw [SimpleGraph.mem_edgeSet, pfGraph_adj_iff_of_isParkingFunction hx] at he
      rcases he with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
      · exact ⟨i, rfl⟩
      · exact ⟨i, Subtype.ext (Sym2.eq_swap)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_fin]

private lemma isTree_pfGraph {n : ℕ} {x : Fin n → Fin n} (hx : IsParkingFunction x) :
    (pfGraph x).IsTree := by
  refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨pfGraph_connected hx, ?_⟩
  rw [pfGraph_card_edgeSet hx, Nat.card_fin]

private lemma exists_path_idxOf_le_pfGraph {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) :
    ∀ (k : ℕ) (hk : k < n + 1),
      ∃ p : (pfGraph x).Walk 0 (pfVert x ⟨k, hk⟩),
        p.IsPath ∧ ∀ z ∈ p.support, (pfQueue x n).idxOf z ≤ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    cases k with
    | zero =>
      rw [show (⟨0, hk⟩ : Fin (n + 1)) = 0 from rfl, pfVert_zero]
      refine ⟨Walk.nil, Walk.IsPath.nil, fun z hz ↦ ?_⟩
      simp only [Walk.support_nil, List.mem_singleton] at hz
      subst hz
      rw [← pfVert_zero x, idxOf_pfVert]
      exact Nat.le_refl 0
    | succ m =>
      have hne0 : pfVert x ⟨m + 1, hk⟩ ≠ 0 := by
        intro h0
        have hinj := pfVert_injective x (h0.trans (pfVert_zero x).symm)
        exact Nat.succ_ne_zero m (congrArg Fin.val hinj)
      obtain ⟨i, hi⟩ := Fin.exists_succ_eq_of_ne_zero hne0
      have hidx : (pfQueue x n).idxOf i.succ = m + 1 := by
        rw [hi, idxOf_pfVert]
      have hlt : (x i : ℕ) < m + 1 := by
        have h := lt_idxOf_succ_of_isParkingFunction hx i
        omega
      obtain ⟨q, hq, hq_le⟩ := ih (x i : ℕ) hlt (Nat.lt_succ_of_lt (x i).isLt)
      have hnot : i.succ ∉ q.support := by
        intro hmem
        have := hq_le i.succ hmem
        omega
      have hadj : (pfGraph x).Adj (pfVert x ⟨(x i : ℕ), Nat.lt_succ_of_lt (x i).isLt⟩) i.succ :=
        (pfGraph_adj_parent hx i).symm
      have hp : (q.concat hadj).IsPath := hq.concat hnot hadj
      refine ⟨(q.concat hadj).copy rfl hi, by simpa using hp, fun z hz ↦ ?_⟩
      rw [Walk.support_copy, Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (hq_le z hz) hlt)
      · exact le_of_eq hidx

private lemma isChild_pfGraph_parent {n : ℕ} {x : Fin n → Fin n} (hx : IsParkingFunction x)
    (i : Fin n) : (isTree_pfGraph hx).IsChild 0 (pfParent x i) i.succ := by
  let hT := isTree_pfGraph hx
  have hadj : (pfGraph x).Adj (pfVert x ⟨(x i : ℕ), Nat.lt_succ_of_lt (x i).isLt⟩) i.succ :=
    (pfGraph_adj_parent hx i).symm
  obtain ⟨q, hq, hq_le⟩ := exists_path_idxOf_le_pfGraph hx (x i : ℕ)
    (Nat.lt_succ_of_lt (x i).isLt)
  have hlt := lt_idxOf_succ_of_isParkingFunction hx i
  have hnot : i.succ ∉ q.support := by
    intro hmem
    have := hq_le i.succ hmem
    omega
  have hp : (q.concat hadj).IsPath := hq.concat hnot hadj
  have huniq : hT.uniquePath 0 i.succ = q.concat hadj := (hT.uniquePath_eq_of_isPath hp).symm
  refine ⟨hadj, ?_⟩
  rw [IsTree.isAncestor_def, huniq, Walk.support_concat]
  exact List.mem_append_left _ q.end_mem_support

private lemma treeParent_pfGraph {n : ℕ} {x : Fin n → Fin n} (hx : IsParkingFunction x)
    (i : Fin n) : (isTree_pfGraph hx).treeParent 0 i.succ = pfParent x i :=
  ((isTree_pfGraph hx).treeParent_eq_iff (Fin.succ_ne_zero i)).mpr (isChild_pfGraph_parent hx i)

private lemma isChild_pfGraph_iff {n : ℕ} {x : Fin n → Fin n} (hx : IsParkingFunction x)
    (w v : Fin (n + 1)) :
    (isTree_pfGraph hx).IsChild 0 w v ↔ ∃ i : Fin n, v = i.succ ∧ pfParent x i = w := by
  let hT := isTree_pfGraph hx
  constructor
  · intro h
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq_of_ne_zero h.ne_root
    refine ⟨i, rfl, ?_⟩
    rw [← treeParent_pfGraph hx i]
    exact (hT.treeParent_eq_iff (Fin.succ_ne_zero i)).mpr h
  · rintro ⟨i, rfl, rfl⟩
    exact isChild_pfGraph_parent hx i

private lemma childrenFinset_pfGraph_pfVert_castSucc {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) [(pfGraph x).LocallyFinite] (t : Fin n) :
    (isTree_pfGraph hx).childrenFinset 0 (pfVert x t.castSucc) = pfLevel x t.1 := by
  ext v
  rw [IsTree.mem_childrenFinset_iff, isChild_pfGraph_iff hx, mem_pfLevel_iff]
  constructor
  · rintro ⟨i, rfl, hpar⟩
    refine ⟨i, ?_, rfl⟩
    have hinj : (⟨(x i : ℕ), Nat.lt_succ_of_lt (x i).isLt⟩ : Fin (n + 1)) = t.castSucc :=
      pfVert_injective x hpar
    have hval := congrArg (fun z : Fin (n + 1) ↦ z.1) hinj
    exact hval
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i, rfl, ?_⟩
    rw [pfParent]
    congr 1
    exact Fin.ext hi

private lemma childrenFinset_pfGraph_pfVert_last {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) [(pfGraph x).LocallyFinite] :
    (isTree_pfGraph hx).childrenFinset 0 (pfVert x (Fin.last n)) = ∅ := by
  ext v
  simp only [IsTree.mem_childrenFinset_iff, Finset.notMem_empty, iff_false]
  rw [isChild_pfGraph_iff hx]
  rintro ⟨i, _, hpar⟩
  have hinj := pfVert_injective x hpar
  have hval := congrArg Fin.val hinj
  simp only [Fin.val_last] at hval
  exact Nat.ne_of_lt (x i).isLt hval

private lemma hasLimitedPreferences_iff_children_pfGraph {n l : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) [(pfGraph x).LocallyFinite] :
    HasLimitedPreferences l x ↔
      ∀ v : Fin (n + 1), ((isTree_pfGraph hx).childrenFinset 0 v).card ≤ l := by
  rw [hasLimitedPreferences_iff]
  constructor
  · intro hlim v
    let t : Fin (n + 1) :=
      ⟨(pfQueue x n).idxOf v,
        Nat.lt_of_lt_of_eq (List.idxOf_lt_length_of_mem (mem_pfQueue_n x v)) (length_pfQueue_n x)⟩
    have hv : v = pfVert x t := (pfVert_idxOf x v).symm
    rw [hv]
    refine Fin.lastCases ?_ (fun t' ↦ ?_) t
    · rw [childrenFinset_pfGraph_pfVert_last hx, Finset.card_empty]
      exact Nat.zero_le l
    · rw [childrenFinset_pfGraph_pfVert_castSucc hx t', pfLevel,
        Finset.card_image_of_injective _ (Fin.succ_injective n)]
      have hfilt : (Finset.univ.filter fun i : Fin n ↦ (x i : ℕ) = t'.1) =
          Finset.univ.filter fun i : Fin n ↦ x i = t' := by
        ext i; simp [Fin.ext_iff]
      rw [hfilt]
      exact hlim t'
  · intro htree j
    have hcard := htree (pfVert x j.castSucc)
    rw [childrenFinset_pfGraph_pfVert_castSucc hx j, pfLevel,
      Finset.card_image_of_injective _ (Fin.succ_injective n)] at hcard
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ (x i : ℕ) = j.1) =
        Finset.univ.filter fun i : Fin n ↦ x i = j := by
      ext i; simp [Fin.ext_iff]
    rwa [← hfilt]

end ForwardBFS

/-! ### Backward Chassaing–Marckert BFS construction and inverse proofs -/

section BackwardBFS

private noncomputable def treeQueue {n : ℕ} (T : SimpleGraph (Fin (n + 1))) (hT : T.IsTree) :
    ℕ → List (Fin (n + 1))
  | 0 => [0]
  | t + 1 =>
    if h : t < (treeQueue T hT t).length then
      have : T.LocallyFinite := fun _ ↦ Fintype.ofFinite _
      treeQueue T hT t ++ (hT.childrenFinset 0 ((treeQueue T hT t)[t]'h)).sort
    else
      treeQueue T hT t

private lemma treeQueue_zero {n : ℕ} (T : SimpleGraph (Fin (n + 1))) (hT : T.IsTree) :
    treeQueue T hT 0 = [0] := rfl

private lemma treeQueue_succ_of_lt {n : ℕ} (T : SimpleGraph (Fin (n + 1))) (hT : T.IsTree)
    {t : ℕ} (ht : t < (treeQueue T hT t).length) :
    have : T.LocallyFinite := fun _ ↦ Fintype.ofFinite _
    treeQueue T hT (t + 1) =
      treeQueue T hT t ++ (hT.childrenFinset 0 ((treeQueue T hT t)[t]'ht)).sort := by
  rw [treeQueue]
  split_ifs
  rfl

private lemma treeQueue_succ_of_not_lt {n : ℕ} (T : SimpleGraph (Fin (n + 1))) (hT : T.IsTree)
    {t : ℕ} (ht : ¬ t < (treeQueue T hT t).length) :
    treeQueue T hT (t + 1) = treeQueue T hT t := by
  rw [treeQueue]
  split_ifs
  rfl

private lemma treeQueue_prefix_succ {n : ℕ} (T : SimpleGraph (Fin (n + 1))) (hT : T.IsTree)
    (t : ℕ) : treeQueue T hT t <+: treeQueue T hT (t + 1) := by
  by_cases ht : t < (treeQueue T hT t).length
  · rw [treeQueue_succ_of_lt T hT ht]
    exact List.prefix_append _ _
  · rw [treeQueue_succ_of_not_lt T hT ht]

private lemma treeQueue_prefix_of_le {n : ℕ} (T : SimpleGraph (Fin (n + 1))) (hT : T.IsTree)
    {s t : ℕ} (hst : s ≤ t) : treeQueue T hT s <+: treeQueue T hT t := by
  induction t with
  | zero =>
    obtain rfl : s = 0 := Nat.le_zero.mp hst
    exact ⟨[], List.append_nil _⟩
  | succ t ih =>
    rcases Nat.le_succ_iff.mp hst with h | rfl
    · exact (ih h).trans (treeQueue_prefix_succ T hT t)
    · exact ⟨[], List.append_nil _⟩

private lemma zero_mem_treeQueue {n : ℕ} (T : SimpleGraph (Fin (n + 1))) (hT : T.IsTree)
    (t : ℕ) : (0 : Fin (n + 1)) ∈ treeQueue T hT t :=
  (treeQueue_prefix_of_le T hT (Nat.zero_le t)).subset (by simp [treeQueue_zero])

private lemma treeQueue_stationary_of_length_le {n : ℕ} (T : SimpleGraph (Fin (n + 1)))
    (hT : T.IsTree) {s t : ℕ} (hs : (treeQueue T hT s).length ≤ s) (hst : s ≤ t) :
    treeQueue T hT t = treeQueue T hT s := by
  induction t with
  | zero =>
    obtain rfl : s = 0 := Nat.le_zero.mp hst
    rfl
  | succ t ih =>
    rcases Nat.le_succ_iff.mp hst with h | rfl
    · have iht := ih h
      have hnot : ¬ t < (treeQueue T hT t).length := by
        rw [iht]
        omega
      rw [treeQueue_succ_of_not_lt T hT hnot, iht]
    · rfl

private lemma treeQueue_nodup_and_mem {n : ℕ} (T : SimpleGraph (Fin (n + 1))) (hT : T.IsTree) :
    ∀ t : ℕ, (treeQueue T hT t).Nodup ∧
      ∀ w ∈ treeQueue T hT t, w = 0 ∨
        ∃ k < t, ∃ hk : k < (treeQueue T hT k).length,
          hT.IsChild 0 ((treeQueue T hT k)[k]'hk) w := by
  intro t
  induction t with
  | zero =>
    refine ⟨by simp [treeQueue_zero], fun w hw ↦ ?_⟩
    simp only [treeQueue_zero, List.mem_singleton] at hw
    exact Or.inl hw
  | succ t ih =>
    rcases ih with ⟨ih_nodup, ih_mem⟩
    by_cases ht : t < (treeQueue T hT t).length
    · have : T.LocallyFinite := fun _ ↦ Fintype.ofFinite _
      rw [treeQueue_succ_of_lt T hT ht]
      constructor
      · rw [List.nodup_append]
        refine ⟨ih_nodup, Finset.sort_nodup _ _, ?_⟩
        rintro c hc₁ b hb rfl
        rw [Finset.mem_sort, IsTree.mem_childrenFinset_iff] at hb
        rcases ih_mem c hc₁ with rfl | ⟨k, hkt, hk, hchild⟩
        · exact hb.ne_root rfl
        · have hpref := treeQueue_prefix_of_le T hT (Nat.le_of_lt hkt)
          have hkt' : k < (treeQueue T hT t).length := Nat.lt_of_lt_of_le hkt (Nat.le_of_lt ht)
          have hget : (treeQueue T hT k)[k]'hk = (treeQueue T hT t)[k]'hkt' := hpref.getElem hk
          rw [hget] at hchild
          have hpar := hchild.unique_parent hb
          have hidx_k : (treeQueue T hT t).idxOf ((treeQueue T hT t)[k]'hkt') = k := by
            simp [ih_nodup]
          have hidx_t : (treeQueue T hT t).idxOf ((treeQueue T hT t)[t]'ht) = t := by
            simp [ih_nodup]
          rw [hpar, hidx_t] at hidx_k
          omega
      · intro w hw
        rw [List.mem_append] at hw
        rcases hw with hw | hw
        · rcases ih_mem w hw with rfl | ⟨k, hkt, hk, hchild⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨k, Nat.lt_succ_of_lt hkt, hk, hchild⟩
        · rw [Finset.mem_sort, IsTree.mem_childrenFinset_iff] at hw
          exact Or.inr ⟨t, Nat.lt_succ_self t, ht, hw⟩
    · rw [treeQueue_succ_of_not_lt T hT ht]
      refine ⟨ih_nodup, fun w hw ↦ ?_⟩
      rcases ih_mem w hw with rfl | ⟨k, hkt, hk, hchild⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨k, Nat.lt_succ_of_lt hkt, hk, hchild⟩

private lemma treeQueue_nodup {n : ℕ} (T : SimpleGraph (Fin (n + 1))) (hT : T.IsTree) (t : ℕ) :
    (treeQueue T hT t).Nodup :=
  (treeQueue_nodup_and_mem T hT t).1

private lemma lt_length_treeQueue {n : ℕ} (T : SimpleGraph (Fin (n + 1))) (hT : T.IsTree)
    {t : ℕ} (ht : t ≤ n) : t < (treeQueue T hT t).length := by
  by_contra hle
  have hlen : (treeQueue T hT t).length ≤ t := Nat.le_of_not_gt hle
  have : T.LocallyFinite := fun _ ↦ Fintype.ofFinite _
  let S : Finset (Fin (n + 1)) := (treeQueue T hT t).toFinset
  have h0 : (0 : Fin (n + 1)) ∈ S := List.mem_toFinset.mpr (zero_mem_treeQueue T hT t)
  have hclosed : ∀ w ∈ S, ∀ c : Fin (n + 1), hT.IsChild 0 w c → c ∈ S := by
    intro w hw c hchild
    rw [List.mem_toFinset] at hw ⊢
    obtain ⟨k, hk_len, hk_eq⟩ := List.mem_iff_getElem.mp hw
    have hkt : k < t := Nat.lt_of_lt_of_le hk_len hlen
    have hk_q : k < (treeQueue T hT k).length := by
      by_contra hnot
      have hst := treeQueue_stationary_of_length_le T hT (Nat.le_of_not_gt hnot) (Nat.le_of_lt hkt)
      rw [hst] at hk_len
      omega
    have hpref_k := treeQueue_prefix_of_le T hT (Nat.le_of_lt hkt)
    have hpref_succ := treeQueue_prefix_of_le T hT hkt
    have hwk : (treeQueue T hT k)[k]'hk_q = w := by
      rw [hpref_k.getElem hk_q]
      exact hk_eq
    have hc_sort : c ∈ (hT.childrenFinset 0 ((treeQueue T hT k)[k]'hk_q)).sort := by
      rw [Finset.mem_sort, IsTree.mem_childrenFinset_iff, hwk]
      exact hchild
    have hc_succ : c ∈ treeQueue T hT (k + 1) := by
      rw [treeQueue_succ_of_lt T hT hk_q]
      exact List.mem_append_right _ hc_sort
    exact hpref_succ.subset hc_succ
  have hall_depth : ∀ (d : ℕ) (v : Fin (n + 1)), T.vertexLength 0 v = d → v ∈ S := by
    intro d
    induction d with
    | zero =>
      intro v hv
      rw [hT.vertexLength_eq_zero_iff.mp hv]
      exact h0
    | succ d ih =>
      intro v hv
      have hne0 : v ≠ 0 := by
        rintro rfl
        rw [vertexLength_self] at hv
        omega
      have hlen_par : T.vertexLength 0 (hT.treeParent 0 v) = d := by
        have := hT.vertexLength_treeParent_add_one hne0
        omega
      exact hclosed _ (ih _ hlen_par) v (hT.isChild_treeParent hne0)
  have huniv : S = Finset.univ := Finset.eq_univ_iff_forall.mpr fun v ↦
    hall_depth (T.vertexLength 0 v) v rfl
  have hcard : S.card ≤ (treeQueue T hT t).length := List.toFinset_card_le _
  rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard
  omega

private lemma length_treeQueue_n {n : ℕ} (T : SimpleGraph (Fin (n + 1))) (hT : T.IsTree) :
    (treeQueue T hT n).length = n + 1 := by
  have h1 : n + 1 ≤ (treeQueue T hT n).length := lt_length_treeQueue T hT le_rfl
  have h2 : (treeQueue T hT n).length ≤ n + 1 := by
    simpa [Fintype.card_fin] using (treeQueue_nodup T hT n).length_le_card
  omega

private lemma mem_treeQueue_n {n : ℕ} (T : SimpleGraph (Fin (n + 1))) (hT : T.IsTree)
    (w : Fin (n + 1)) : w ∈ treeQueue T hT n := by
  have hcard : (treeQueue T hT n).toFinset.card = n + 1 := by
    rw [List.toFinset_card_of_nodup (treeQueue_nodup T hT n), length_treeQueue_n]
  have huniv : (treeQueue T hT n).toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa [Fintype.card_fin] using hcard)
  rw [← List.mem_toFinset, huniv]
  exact Finset.mem_univ w

private lemma idxOf_treeParent_lt {n : ℕ} (T : SimpleGraph (Fin (n + 1))) (hT : T.IsTree)
    (i : Fin n) : (treeQueue T hT n).idxOf (hT.treeParent 0 i.succ) < n := by
  have hmem := mem_treeQueue_n T hT i.succ
  rcases (treeQueue_nodup_and_mem T hT n).2 i.succ hmem with h0 | ⟨k, hkn, hk, hchild⟩
  · exact (Fin.succ_ne_zero i h0).elim
  · have hpar : (treeQueue T hT k)[k]'hk = hT.treeParent 0 i.succ :=
      ((hT.treeParent_eq_iff (Fin.succ_ne_zero i)).mpr hchild).symm
    have hpref := treeQueue_prefix_of_le T hT (Nat.le_of_lt hkn)
    have hkn' : k < (treeQueue T hT n).length := by rw [length_treeQueue_n]; omega
    have hget : (treeQueue T hT n)[k]'hkn' = hT.treeParent 0 i.succ := by
      rw [← hpref.getElem hk, hpar]
    rw [← hget]
    simpa [treeQueue_nodup T hT n] using hkn

private noncomputable def treeToPFVal {n : ℕ} (T : SimpleGraph (Fin (n + 1))) (hT : T.IsTree) :
    Fin n → Fin n :=
  fun i ↦ ⟨(treeQueue T hT n).idxOf (hT.treeParent 0 i.succ), idxOf_treeParent_lt T hT i⟩

private lemma isParkingFunction_treeToPFVal {n : ℕ} (T : SimpleGraph (Fin (n + 1)))
    (hT : T.IsTree) : IsParkingFunction (treeToPFVal T hT) := by
  rw [isParkingFunction_iff]
  intro j
  have hlen : j.1 + 1 < (treeQueue T hT (j.1 + 1)).length :=
    lt_length_treeQueue T hT (Nat.succ_le_of_lt j.2)
  have h0 : (0 : Fin (n + 1)) ∈ (treeQueue T hT (j.1 + 1)).toFinset :=
    List.mem_toFinset.mpr (zero_mem_treeQueue T hT (j.1 + 1))
  have hcard_erase : j.1 + 1 ≤ ((treeQueue T hT (j.1 + 1)).toFinset.erase 0).card := by
    rw [Finset.card_erase_of_mem h0,
      List.toFinset_card_of_nodup (treeQueue_nodup T hT (j.1 + 1))]
    omega
  have hsub : (treeQueue T hT (j.1 + 1)).toFinset.erase 0 ⊆
      (Finset.univ.filter fun i : Fin n ↦ treeToPFVal T hT i ≤ j).image Fin.succ := by
    intro w hw
    rw [Finset.mem_erase, List.mem_toFinset] at hw
    rcases hw with ⟨hne0, hw_mem⟩
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hne0
    refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩, rfl⟩
    rcases (treeQueue_nodup_and_mem T hT (j.1 + 1)).2 i.succ hw_mem with
      h0' | ⟨k, hkj, hk, hchild⟩
    · exact (hne0 h0').elim
    · have hpar : (treeQueue T hT k)[k]'hk = hT.treeParent 0 i.succ :=
        ((hT.treeParent_eq_iff (Fin.succ_ne_zero i)).mpr hchild).symm
      have hkn : k < (treeQueue T hT n).length := by rw [length_treeQueue_n]; omega
      have hpref := treeQueue_prefix_of_le T hT (Nat.le_of_lt (Nat.lt_of_lt_of_le hkj j.2))
      have hget : (treeQueue T hT n)[k]'hkn = hT.treeParent 0 i.succ := by
        rw [← hpref.getElem hk, hpar]
      have hidx : (treeQueue T hT n).idxOf (hT.treeParent 0 i.succ) = k := by
        rw [← hget]
        simp [treeQueue_nodup T hT n]
      change (treeQueue T hT n).idxOf (hT.treeParent 0 i.succ) ≤ j.1
      omega
  have hle := hcard_erase.trans (Finset.card_le_card hsub)
  rwa [Finset.card_image_of_injective _ (Fin.succ_injective n)] at hle

private lemma treeToPFVal_pfGraph {n : ℕ} {x : Fin n → Fin n} (hx : IsParkingFunction x) :
    treeToPFVal (pfGraph x) (isTree_pfGraph hx) = x := by
  let hT := isTree_pfGraph hx
  have hq : ∀ t : ℕ, t ≤ n → treeQueue (pfGraph x) hT t = pfQueue x t := by
    intro t ht
    induction t with
    | zero => rfl
    | succ m ih =>
      have hm : m < n := ht
      have hih := ih (Nat.le_of_lt hm)
      have hm_len : m < (treeQueue (pfGraph x) hT m).length :=
        lt_length_treeQueue (pfGraph x) hT (Nat.le_of_lt hm)
      have : (pfGraph x).LocallyFinite := fun _ ↦ Fintype.ofFinite _
      have hpref := pfQueue_prefix_of_le x (Nat.le_of_lt hm)
      have hm_pf : m < (pfQueue x m).length := by rwa [← hih]
      have hget_opt : (treeQueue (pfGraph x) hT m)[m]? =
          some (pfVert x ⟨m, Nat.lt_succ_of_lt hm⟩) := by
        rw [hih, List.getElem?_eq_getElem hm_pf, hpref.getElem hm_pf]
        rfl
      have hvert : (treeQueue (pfGraph x) hT m)[m]'hm_len =
          pfVert x ⟨m, Nat.lt_succ_of_lt hm⟩ := by
        have h1 := List.getElem?_eq_getElem hm_len
        rw [hget_opt] at h1
        exact Option.some.inj h1.symm
      rw [treeQueue_succ_of_lt (pfGraph x) hT hm_len, pfQueue_succ, hvert, hih]
      congr 2
      exact childrenFinset_pfGraph_pfVert_castSucc hx ⟨m, hm⟩
  have hqn : treeQueue (pfGraph x) hT n = pfQueue x n := hq n le_rfl
  funext i
  apply Fin.ext
  change (treeQueue (pfGraph x) hT n).idxOf (hT.treeParent 0 i.succ) = (x i : ℕ)
  rw [hqn, treeParent_pfGraph hx i, pfParent, idxOf_pfVert]

private lemma pfGraph_treeToPFVal {n : ℕ} (T : SimpleGraph (Fin (n + 1))) (hT : T.IsTree) :
    pfGraph (treeToPFVal T hT) = T := by
  let x := treeToPFVal T hT
  have hq : ∀ t : ℕ, t ≤ n → pfQueue x t = treeQueue T hT t := by
    intro t ht
    induction t with
    | zero => rfl
    | succ m ih =>
      have hm : m < n := ht
      have hih := ih (Nat.le_of_lt hm)
      have hm_len : m < (treeQueue T hT m).length :=
        lt_length_treeQueue T hT (Nat.le_of_lt hm)
      have : T.LocallyFinite := fun _ ↦ Fintype.ofFinite _
      rw [pfQueue_succ, treeQueue_succ_of_lt T hT hm_len, hih]
      congr 2
      ext v
      rw [mem_pfLevel_iff, IsTree.mem_childrenFinset_iff]
      have hpref := treeQueue_prefix_of_le T hT (Nat.le_of_lt hm)
      have hmn : m < (treeQueue T hT n).length := by rw [length_treeQueue_n]; omega
      have hget : (treeQueue T hT m)[m]'hm_len = (treeQueue T hT n)[m]'hmn :=
        hpref.getElem hm_len
      rw [hget]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hpar_mem : hT.treeParent 0 i.succ ∈ treeQueue T hT n :=
          mem_treeQueue_n T hT _
        have hpar_eq : hT.treeParent 0 i.succ = (treeQueue T hT n)[m]'hmn := by
          have hget_idx := List.getElem_idxOf (List.idxOf_lt_length_of_mem hpar_mem)
          change (treeQueue T hT n).idxOf (hT.treeParent 0 i.succ) = m at hi
          simp only [← hi]
          exact hget_idx.symm
        rw [← hpar_eq]
        exact hT.isChild_treeParent (Fin.succ_ne_zero i)
      · intro hchild
        obtain ⟨i, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hchild.ne_root
        refine ⟨i, ?_, rfl⟩
        have hpar := (hT.treeParent_eq_iff (Fin.succ_ne_zero i)).mpr hchild
        change (treeQueue T hT n).idxOf (hT.treeParent 0 i.succ) = m
        rw [hpar]
        simp [treeQueue_nodup T hT n]
  have hqn : pfQueue x n = treeQueue T hT n := hq n le_rfl
  have hxpf : IsParkingFunction x := isParkingFunction_treeToPFVal T hT
  have hpar : ∀ i : Fin n, pfParent x i = hT.treeParent 0 i.succ := by
    intro i
    have hlt : (x i : ℕ) < (pfQueue x n).length := by
      rw [length_pfQueue_n]; exact Nat.lt_succ_of_lt (x i).2
    have hopt1 : (pfQueue x n)[(x i : ℕ)]? = some (pfParent x i) :=
      List.getElem?_eq_getElem hlt
    have hopt2 : (treeQueue T hT n)[(x i : ℕ)]? = some (hT.treeParent 0 i.succ) := by
      change (treeQueue T hT n)[(treeQueue T hT n).idxOf (hT.treeParent 0 i.succ)]? = _
      exact List.getElem?_idxOf (mem_treeQueue_n T hT _)
    rw [hqn, hopt2] at hopt1
    exact Option.some.inj hopt1.symm
  ext a b
  rw [pfGraph_adj_iff_of_isParkingFunction hxpf, hT.adj_iff_isChild_or_isChild (o := 0)]
  have hchild_iff : ∀ u v : Fin (n + 1),
      hT.IsChild 0 v u ↔ ∃ i : Fin n, u = i.succ ∧ v = pfParent x i := by
    intro u v
    constructor
    · intro hc
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hc.ne_root
      refine ⟨i, rfl, ?_⟩
      rw [hpar i]
      exact ((hT.treeParent_eq_iff (Fin.succ_ne_zero i)).mpr hc).symm
    · rintro ⟨i, rfl, rfl⟩
      rw [hpar i]
      exact hT.isChild_treeParent (Fin.succ_ne_zero i)
  rw [hchild_iff a b, hchild_iff b a, or_comm]

end BackwardBFS

/-! ### Main bijections and cardinality identities -/

section MainBijections

/-- The Chassaing–Marckert breadth-first search bijection between length-`n` parking functions
and rooted labeled trees on `Fin (n + 1)` with root `0`. -/
noncomputable def parkingEquivRootedTree (n : ℕ) :
    { x : Fin n → Fin n // IsParkingFunction x } ≃ RootedLabeledTree n where
  toFun x := RootedLabeledTree.mk' (pfGraph x.1) (isTree_pfGraph x.2)
  invFun t := ⟨treeToPFVal t.graph t.isTree, isParkingFunction_treeToPFVal t.graph t.isTree⟩
  left_inv x := Subtype.ext (treeToPFVal_pfGraph x.2)
  right_inv t := RootedLabeledTree.ext (pfGraph_treeToPFVal t.graph t.isTree)

/-- A parking function `x` has `l`-limited preferences iff every vertex of
`parkingEquivRootedTree n x` has at most `l` children relative to root `0`. -/
theorem hasLimitedPreferences_iff_children_parkingEquivRootedTree {n l : ℕ}
    (x : { x : Fin n → Fin n // IsParkingFunction x })
    [(parkingEquivRootedTree n x).graph.LocallyFinite] :
    HasLimitedPreferences l x.1 ↔
      ∀ v : Fin (n + 1), ((parkingEquivRootedTree n x).isTree.childrenFinset 0 v).card ≤ l := by
  let inst : (pfGraph x.1).LocallyFinite :=
    inferInstanceAs ((parkingEquivRootedTree n x).graph.LocallyFinite)
  change HasLimitedPreferences l x.1 ↔
    ∀ v : Fin (n + 1),
      (@IsTree.childrenFinset _ (pfGraph x.1) (isTree_pfGraph x.2) inst 0 v).card ≤ l
  exact @hasLimitedPreferences_iff_children_pfGraph n l x.1 x.2 inst

/-- The Chassaing–Marckert bijection restricted to `l`-limited-preference parking functions of
length `n` and rooted labeled trees on `Fin (n + 1)` with root `0` in which every vertex has at
most `l` children. -/
noncomputable def limitedParkingEquivTree (n l : ℕ) :
    { x : Fin n → Fin n // IsParkingFunction x ∧ HasLimitedPreferences l x } ≃
      BoundedChildrenTree n l where
  toFun x :=
    have : (pfGraph x.1).LocallyFinite := fun _ ↦ Fintype.ofFinite _
    BoundedChildrenTree.mk' (pfGraph x.1) (isTree_pfGraph x.2.1)
      ((hasLimitedPreferences_iff_children_pfGraph x.2.1).mp x.2.2)
  invFun t :=
    ⟨treeToPFVal t.graph t.isTree, isParkingFunction_treeToPFVal t.graph t.isTree, by
      let x := treeToPFVal t.graph t.isTree
      have hxpf : IsParkingFunction x := isParkingFunction_treeToPFVal t.graph t.isTree
      have hgraph : pfGraph x = t.graph := pfGraph_treeToPFVal t.graph t.isTree
      have : (pfGraph x).LocallyFinite := fun _ ↦ Fintype.ofFinite _
      have : t.graph.LocallyFinite := fun _ ↦ Fintype.ofFinite _
      rw [hasLimitedPreferences_iff_children_pfGraph hxpf]
      intro v
      have hcard := t.card_childrenFinset_le v
      have hset : (isTree_pfGraph hxpf).childrenFinset 0 v = t.isTree.childrenFinset 0 v := by
        ext w
        simp only [IsTree.mem_childrenFinset_iff, IsTree.isChild_iff_adj_and_dist_eq, hgraph]
      rwa [hset]⟩
  left_inv x := Subtype.ext (treeToPFVal_pfGraph x.2.1)
  right_inv t := BoundedChildrenTree.ext (pfGraph_treeToPFVal t.graph t.isTree)

@[simp]
theorem limitedParkingEquivTree_apply_graph (n l : ℕ)
    (x : { x : Fin n → Fin n // IsParkingFunction x ∧ HasLimitedPreferences l x }) :
    (limitedParkingEquivTree n l x).graph =
      (parkingEquivRootedTree n ⟨x.1, x.2.1⟩).graph := by
  rfl

@[simp]
theorem limitedParkingEquivTree_symm_apply_val (n l : ℕ) (t : BoundedChildrenTree n l) :
    ((limitedParkingEquivTree n l).symm t).1 =
      ((parkingEquivRootedTree n).symm (RootedLabeledTree.mk' t.graph t.isTree)).1 := by
  rfl

private noncomputable def avoidingLimitedEquiv (n l : ℕ) :
    { x : Fin n → Fin n // x ∈ avoidingParkingFunctions n {patOnes l} } ≃
      { x : Fin n → Fin n // IsParkingFunction x ∧ HasLimitedPreferences l x } where
  toFun x := ⟨x.1, by
    have hx := mem_avoidingParkingFunctions.mp x.2
    refine ⟨hx.1, ?_⟩
    rw [hasLimitedPreferences_iff_avoidsList_replicate]
    exact hx.2 (patOnes l) (Set.mem_singleton _)⟩
  invFun x := ⟨x.1, by
    rw [mem_avoidingParkingFunctions]
    refine ⟨x.2.1, fun σ hσ ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp hσ]
    exact (hasLimitedPreferences_iff_avoidsList_replicate l x.1).mp x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The number `p_n(1^{l+1})` of length-`n` parking functions with `l`-limited preferences equals
the `Fintype.card` of `BoundedChildrenTree n l`. -/
theorem card_limitedParking_eq_fintypeCard_trees (n l : ℕ) :
    avoidingCount n {patOnes l} = Fintype.card (BoundedChildrenTree n l) := by
  classical
  rw [avoidingCount_def, ← Fintype.card_coe]
  exact Fintype.card_congr ((avoidingLimitedEquiv n l).trans (limitedParkingEquivTree n l))

/-- The number `p_n(1^{l+1})` of length-`n` parking functions with `l`-limited preferences equals
`Nat.card (BoundedChildrenTree n l)`. -/
theorem card_limitedParking_eq_card_trees (n l : ℕ) :
    avoidingCount n {patOnes l} = Nat.card (BoundedChildrenTree n l) := by
  rw [card_limitedParking_eq_fintypeCard_trees, Nat.card_eq_fintype_card]

/-- The number of parking functions of length `n` equals `Fintype.card (RootedLabeledTree n)`. -/
theorem card_parkingFunctions_eq_fintypeCard_trees (n : ℕ) :
    (parkingFunctions n).card = Fintype.card (RootedLabeledTree n) := by
  classical
  let e1 : { x : Fin n → Fin n // x ∈ parkingFunctions n } ≃
      { x : Fin n → Fin n // IsParkingFunction x } :=
    Equiv.subtypeEquivRight fun _ ↦ mem_parkingFunctions
  rw [← Fintype.card_coe]
  exact Fintype.card_congr (e1.trans (parkingEquivRootedTree n))

/-- The number of parking functions of length `n` equals `Nat.card (RootedLabeledTree n)`. -/
theorem card_parkingFunctions_eq_card_trees (n : ℕ) :
    (parkingFunctions n).card = Nat.card (RootedLabeledTree n) := by
  rw [card_parkingFunctions_eq_fintypeCard_trees, Nat.card_eq_fintype_card]

/-- Cayley's formula via the Chassaing–Marckert bijection: there are `(n + 1) ^ (n - 1)` rooted
labeled trees on `n + 1` vertices. -/
theorem fintypeCard_rootedLabeledTree (n : ℕ) :
    Fintype.card (RootedLabeledTree n) = (n + 1) ^ (n - 1) := by
  rw [← card_parkingFunctions_eq_fintypeCard_trees, card_parkingFunctions]

end MainBijections

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete non-vacuity witness on `Fin 3` with `l = 2`: the parking function `211`
(`![1, 0, 0]`) has 2-limited preferences, and its image under `limitedParkingEquivTree 3 2` is the
tree with edges `0 ~ 2`, `0 ~ 3`, `2 ~ 1`, where `0` has `2` children, `2` has `1` child, and `1`
and `3` are leaves. -/
theorem witness_limitedParkingEquivTree_fin3 :
    let x : Fin 3 → Fin 3 := ![1, 0, 0]
    ∃ hx : IsParkingFunction x ∧ HasLimitedPreferences 2 x,
      let t := limitedParkingEquivTree 3 2 ⟨x, hx⟩
      have : t.graph.LocallyFinite := fun _ ↦ Fintype.ofFinite _
      t.graph.Adj 0 2 ∧ t.graph.Adj 0 3 ∧ t.graph.Adj 2 1 ∧
        ¬ t.graph.Adj 0 1 ∧ ¬ t.graph.Adj 1 3 ∧ ¬ t.graph.Adj 2 3 ∧
        (t.isTree.childrenFinset 0 0).card = 2 ∧
        (t.isTree.childrenFinset 0 2).card = 1 ∧
        (t.isTree.childrenFinset 0 1).card = 0 ∧
        (t.isTree.childrenFinset 0 3).card = 0 := by
  intro x
  have hx : IsParkingFunction x ∧ HasLimitedPreferences 2 x := by
    rw [isParkingFunction_iff, hasLimitedPreferences_iff]
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> fin_cases j <;> decide
  refine ⟨hx, ?_⟩
  intro t
  let instT : t.graph.LocallyFinite := fun _ ↦ Fintype.ofFinite _
  let instPF : (pfGraph x).LocallyFinite := fun _ ↦ Fintype.ofFinite _
  have hl0 : pfLevel x 0 = ([2, 3] : List (Fin 4)).toFinset := by
    ext a; fin_cases a <;> decide
  have hl1 : pfLevel x 1 = {1} := by
    ext a; fin_cases a <;> decide
  have hl2 : pfLevel x 2 = ∅ := by
    ext a; fin_cases a <;> decide
  have hs0 : (pfLevel x 0).sort = [2, 3] := by
    rw [hl0]
    exact (List.toFinset_sort (· ≤ ·) (by decide)).mpr (by decide)
  have hs1 : (pfLevel x 1).sort = [1] := by
    rw [hl1, Finset.sort_singleton]
  have hs2 : (pfLevel x 2).sort = [] := by
    rw [hl2, Finset.sort_empty]
  have hq : pfQueue x 3 = [0, 2, 3, 1] := by
    rw [pfQueue_succ, pfQueue_succ, pfQueue_succ, pfQueue_zero, hs0, hs1, hs2]
    rfl
  have hget : ∀ (k : ℕ) (hk : k < (pfQueue x 3).length) (v : Fin 4),
      ([0, 2, 3, 1] : List (Fin 4))[k]? = some v → (pfQueue x 3)[k]'hk = v := by
    intro k hk v hopt
    have h1 : ([0, 2, 3, 1] : List (Fin 4))[k]? = some ((pfQueue x 3)[k]'hk) := by
      rw [← hq]
      exact List.getElem?_eq_getElem hk
    exact Option.some.inj (h1.symm.trans hopt)
  have hp0 : pfParent x 0 = 2 := hget 1 _ 2 rfl
  have hp1 : pfParent x 1 = 0 := hget 0 _ 0 rfl
  have hp2 : pfParent x 2 = 0 := hget 0 _ 0 rfl
  have hadj : ∀ a b : Fin 4, t.graph.Adj a b ↔
      (∃ i : Fin 3, a = i.succ ∧ b = pfParent x i) ∨
        (∃ i : Fin 3, b = i.succ ∧ a = pfParent x i) := by
    intro a b
    exact pfGraph_adj_iff_of_isParkingFunction hx.1 a b
  have hv0 : pfVert x (Fin.castSucc ⟨0, by decide⟩) = 0 := hget 0 _ 0 rfl
  have hv1 : pfVert x (Fin.castSucc ⟨1, by decide⟩) = 2 := hget 1 _ 2 rfl
  have hv2 : pfVert x (Fin.castSucc ⟨2, by decide⟩) = 3 := hget 2 _ 3 rfl
  have hv3 : pfVert x (Fin.last 3) = 1 := hget 3 _ 1 rfl
  have hc0 : (@IsTree.childrenFinset _ t.graph t.isTree instT 0 0).card = 2 := by
    change (@IsTree.childrenFinset _ (pfGraph x) (isTree_pfGraph hx.1) instPF 0 0).card = 2
    have hset0 : @IsTree.childrenFinset _ (pfGraph x) (isTree_pfGraph hx.1) instPF 0 0 =
        pfLevel x 0 := by
      rw [← @childrenFinset_pfGraph_pfVert_castSucc 3 x hx.1 instPF ⟨0, by decide⟩, hv0]
    rw [hset0, pfLevel, Finset.card_image_of_injective _ (Fin.succ_injective 3)]
    decide
  have hc2 : (@IsTree.childrenFinset _ t.graph t.isTree instT 0 2).card = 1 := by
    change (@IsTree.childrenFinset _ (pfGraph x) (isTree_pfGraph hx.1) instPF 0 2).card = 1
    have hset2 : @IsTree.childrenFinset _ (pfGraph x) (isTree_pfGraph hx.1) instPF 0 2 =
        pfLevel x 1 := by
      rw [← @childrenFinset_pfGraph_pfVert_castSucc 3 x hx.1 instPF ⟨1, by decide⟩, hv1]
    rw [hset2, pfLevel, Finset.card_image_of_injective _ (Fin.succ_injective 3)]
    decide
  have hc3 : (@IsTree.childrenFinset _ t.graph t.isTree instT 0 3).card = 0 := by
    change (@IsTree.childrenFinset _ (pfGraph x) (isTree_pfGraph hx.1) instPF 0 3).card = 0
    have hset3 : @IsTree.childrenFinset _ (pfGraph x) (isTree_pfGraph hx.1) instPF 0 3 =
        pfLevel x 2 := by
      rw [← @childrenFinset_pfGraph_pfVert_castSucc 3 x hx.1 instPF ⟨2, by decide⟩, hv2]
    rw [hset3, pfLevel, Finset.card_image_of_injective _ (Fin.succ_injective 3)]
    decide
  have hc1 : (@IsTree.childrenFinset _ t.graph t.isTree instT 0 1).card = 0 := by
    change (@IsTree.childrenFinset _ (pfGraph x) (isTree_pfGraph hx.1) instPF 0 1).card = 0
    have hset1 : @IsTree.childrenFinset _ (pfGraph x) (isTree_pfGraph hx.1) instPF 0 1 = ∅ := by
      rw [← @childrenFinset_pfGraph_pfVert_last 3 x hx.1 instPF, hv3]
    rw [hset1, Finset.card_empty]
  have hp : ∀ i : Fin 3, pfParent x i = ![2, 0, 0] i := fun i ↦ by
    fin_cases i
    · exact hp0
    · exact hp1
    · exact hp2
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hadj 0 2).mpr (Or.inr ⟨1, rfl, hp1.symm⟩)
  · exact (hadj 0 3).mpr (Or.inr ⟨2, rfl, hp2.symm⟩)
  · exact (hadj 2 1).mpr (Or.inr ⟨0, rfl, hp0.symm⟩)
  · rw [hadj]; rintro (⟨i, hi, hpar⟩ | ⟨i, hi, hpar⟩) <;> rw [hp] at hpar <;>
      revert hi hpar <;> fin_cases i <;> decide
  · rw [hadj]; rintro (⟨i, hi, hpar⟩ | ⟨i, hi, hpar⟩) <;> rw [hp] at hpar <;>
      revert hi hpar <;> fin_cases i <;> decide
  · rw [hadj]; rintro (⟨i, hi, hpar⟩ | ⟨i, hi, hpar⟩) <;> rw [hp] at hpar <;>
      revert hi hpar <;> fin_cases i <;> decide
  · rwa [childrenFinset_congr t.isTree _ instT 0 0] at hc0
  · rwa [childrenFinset_congr t.isTree _ instT 0 2] at hc2
  · rwa [childrenFinset_congr t.isTree _ instT 0 1] at hc1
  · rwa [childrenFinset_congr t.isTree _ instT 0 3] at hc3

/-- Exact count for `n = 2, l = 1`: there are `2` trees in `BoundedChildrenTree 2 1`,
corresponding to the permutations `![0, 1]` and `![1, 0]`. -/
theorem fintypeCard_boundedChildrenTree_two_one :
    Fintype.card (BoundedChildrenTree 2 1) = 2 := by
  rw [← card_limitedParking_eq_fintypeCard_trees]
  have hset : avoidingParkingFunctions 2 {patOnes 1} = {![0, 1], ![1, 0]} := by
    ext x
    rw [mem_avoidingParkingFunctions, Finset.mem_insert, Finset.mem_singleton]
    have hpat : (∀ σ ∈ ({patOnes 1} : Set (List ℕ)), AvoidsList x σ) ↔
        HasLimitedPreferences 1 x := by
      simp only [Set.mem_singleton_iff, forall_eq]
      exact (hasLimitedPreferences_iff_avoidsList_replicate 1 x).symm
    rw [hpat, isParkingFunction_iff, hasLimitedPreferences_iff]
    constructor
    · rintro ⟨hpf, hlim⟩
      have hx0 : x 0 = 0 ∨ x 0 = 1 := by
        have := (x 0).isLt; omega
      have hx1 : x 1 = 0 ∨ x 1 = 1 := by
        have := (x 1).isLt; omega
      have hvec : ∀ a b : Fin 2, x 0 = a → x 1 = b → x = ![a, b] := by
        intro a b ha hb
        funext i
        fin_cases i <;> simp [ha, hb]
      rcases hx0 with h0 | h0 <;> rcases hx1 with h1 | h1
      · have hc := hlim 0
        rw [hvec 0 0 h0 h1] at hc
        exact absurd hc (by decide)
      · exact Or.inl (hvec 0 1 h0 h1)
      · exact Or.inr (hvec 1 0 h0 h1)
      · have hc := hpf 0
        rw [hvec 1 1 h0 h1] at hc
        exact absurd hc (by decide)
    · rintro (rfl | rfl) <;> refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> fin_cases j <;> decide
  rw [avoidingCount_def, hset, Finset.card_pair]
  intro h
  have := congrFun h 0
  simp at this

/-- Negative sharpness witness: `BoundedChildrenTree 2 0` is empty, since every tree on `3`
vertices has at least one child of some vertex. -/
theorem isEmpty_boundedChildrenTree_two_zero : IsEmpty (BoundedChildrenTree 2 0) := by
  refine ⟨fun t ↦ ?_⟩
  have hx := (limitedParkingEquivTree 2 0).symm t
  have hlim := hx.2.2
  rw [hasLimitedPreferences_iff] at hlim
  have hpf := isParkingFunction_iff.mp hx.2.1 0
  have h0 := hlim 0
  have hsub : (Finset.univ.filter fun i : Fin 2 ↦ hx.1 i ≤ 0) ⊆
      (Finset.univ.filter fun i : Fin 2 ↦ hx.1 i = 0) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact Fin.ext (Nat.eq_zero_of_le_zero hi)
  have hle := hpf.trans (Finset.card_le_card hsub)
  omega

end Witnesses

end Papers.arxiv_2610_02489
