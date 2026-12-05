module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily H. Dickey, Noah A. Rosenberg,
   "Maximally probable tree topologies with $r$-furcation", arXiv:2602.07426,
   https://arxiv.org/abs/2602.07426. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Multiset.Sort
public import Papers.arxiv_2602_07426.Trees
public import Papers.arxiv_2602_07426.Majorization
public import Papers.arxiv_2602_07426.Huffman
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted Trees, Weight Sequences, and Real-Weight Huffman Derivations

This module defines real-weighted `r`-furcating topologies (`WeightedTopology r`), weight sequences
`ω(T)` (`WeightedTopology.weightSeq`, `UnlabeledTopology.weightSeq`), and greedy real-weight
Huffman derivations (`WeightedHuffmanStep`, `IsWeightedHTree`, `IsHTreeReal`) for Emily H. Dickey
and Noah A. Rosenberg, *"Maximally probable tree topologies with $r$-furcation"*
(`arXiv:2602.07426`), in Lean with standard axioms.

## Main declarations

- `WeightedTopology`, `WeightedTopology.leaf`, `WeightedTopology.node`,
  `WeightedTopology.ofChildList`, `WeightedTopology.shape`, `WeightedTopology.leafWeights`,
  `WeightedTopology.totalWeight`, `WeightedTopology.internalWeights`, `sortReal`,
  `WeightedTopology.weightSeq`.
- `UnlabeledTopology.weightSeq`, `UnlabeledTopology.toUnitWeighted`.
- `WeightedHuffmanStep`, `WeightedHuffmanSteps`, `IsWeightedHTree`, `IsHTreeReal`,
  `isHTree_iff_isHTreeReal`, `exists_weightedHTree`, `weightedHuffmanSteps_split_weightSeq`.

## Source correspondence

- `appendix_paper.tex`:
  - Section 5.1 & Section 6 (`\label{app:completing}`): `WeightedTopology`,
    `WeightedTopology.weightSeq`, `UnlabeledTopology.weightSeq`, `WeightedHuffmanStep`,
    `IsWeightedHTree`, `IsHTreeReal`.

## Formalization notes

None.
-/

public section

open Finset
open scoped Nat

namespace Papers.arxiv_2602_07426

/-! ### 1. Weighted Planar Trees, `WeightedTopology`, and Weight Sequences -/

namespace PlanarLabeledTree
variable {r : ℕ}

/-- Total leaf weight of a real-weighted planar $r$-furcating tree. -/
def totalWeight : PlanarLabeledTree r ℝ → ℝ
  | .leaf a => a
  | .node cs => ∑ i, (cs i).totalWeight

@[simp, grind =] theorem totalWeight_leaf (a : ℝ) :
    (.leaf a : PlanarLabeledTree r ℝ).totalWeight = a := by rfl
@[simp, grind =] theorem totalWeight_node (cs : Fin r → PlanarLabeledTree r ℝ) :
    (.node cs : PlanarLabeledTree r ℝ).totalWeight = ∑ i, (cs i).totalWeight := by rfl

theorem totalWeight_eq_leafList_sum (t : PlanarLabeledTree r ℝ) :
    t.totalWeight = t.leafList.sum := by
  induction t with | leaf _ => simp | node cs ih =>
    simp only [totalWeight_node, leafList_node, List.sum_flatten, List.map_ofFn]
    rw [UnlabeledTopology.list_sum_ofFn]; exact Finset.sum_congr rfl fun i _ ↦ ih i

theorem totalWeight_nonneg {t : PlanarLabeledTree r ℝ} (ht : ∀ x ∈ t.leafList, 0 ≤ x) :
    0 ≤ t.totalWeight := by rw [totalWeight_eq_leafList_sum]; exact List.sum_nonneg ht

/-- Multiset of internal node weights of a real-weighted planar $r$-furcating tree. -/
def internalWeights : PlanarLabeledTree r ℝ → Multiset ℝ
  | .leaf _ => 0
  | .node cs => (PlanarLabeledTree.node cs).totalWeight ::ₘ ∑ i : Fin r, (cs i).internalWeights

@[simp, grind =] theorem internalWeights_leaf (a : ℝ) :
    (.leaf a : PlanarLabeledTree r ℝ).internalWeights = 0 := by rfl
@[simp, grind =] theorem internalWeights_node (cs : Fin r → PlanarLabeledTree r ℝ) :
    (.node cs : PlanarLabeledTree r ℝ).internalWeights =
      (PlanarLabeledTree.node cs).totalWeight ::ₘ ∑ i : Fin r, (cs i).internalWeights := by rfl
@[simp] theorem card_internalWeights (t : PlanarLabeledTree r ℝ) :
    t.internalWeights.card = t.internalCount := by
  induction t with | leaf _ => simp | node _ ih =>
    simp [internalWeights_node, internalCount_node, Multiset.card_sum, ih]

theorem mem_internalWeights_nonneg {t : PlanarLabeledTree r ℝ} (ht : ∀ x ∈ t.leafList, 0 ≤ x)
    {w : ℝ} (hw : w ∈ t.internalWeights) : 0 ≤ w := by
  induction t with | leaf _ => simp at hw | node _ ih =>
    rw [internalWeights_node, Multiset.mem_cons] at hw; rcases hw with rfl | hw
    · exact totalWeight_nonneg ht
    · rw [Multiset.mem_sum] at hw; rcases hw with ⟨i, _, hwi⟩
      exact ih i (fun x hx ↦ ht x (by
        rw [leafList_node, List.mem_flatten]; exact ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, hx⟩)) hwi

theorem totalWeight_map_unit (t : PlanarTree r) :
    (t.map (fun _ ↦ (1 : ℝ))).totalWeight = (t.leafCount : ℝ) := by
  induction t with | leaf _ => simp | node _ ih => simp [ih]

theorem internalWeights_map_unit (t : PlanarTree r) :
    (t.map (fun _ ↦ (1 : ℝ))).internalWeights = t.internalLeafCounts.map Nat.cast := by
  induction t with | leaf _ => simp | node cs ih =>
    rw [map_node, internalWeights_node, internalLeafCounts_node, Multiset.map_cons]
    have htw : (PlanarLabeledTree.node fun i ↦ (cs i).map fun _ ↦ (1 : ℝ)).totalWeight =
        ((PlanarLabeledTree.node cs).leafCount : ℝ) := by
      simpa [map_node] using totalWeight_map_unit (.node cs)
    rw [htw, multiset_map_finset_sum]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ ih i

theorem map_unit_eq_of_leafList_eq_one {t : PlanarLabeledTree r ℝ}
    (ht : ∀ x ∈ t.leafList, x = 1) : t = t.shape.map (fun _ ↦ (1 : ℝ)) := by
  induction t with
  | leaf a => obtain rfl : a = 1 := ht a (by simp); rfl
  | node _ ih =>
    rw [shape_node, map_node]; congr 1; ext i
    exact ih i fun x hx ↦ ht x (by
      rw [leafList_node, List.mem_flatten]; exact ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, hx⟩)

end PlanarLabeledTree

namespace SameTopology
variable {r : ℕ}

theorem totalWeight_eq {t₁ t₂ : PlanarLabeledTree r ℝ} (h : SameTopology t₁ t₂) :
    t₁.totalWeight = t₂.totalWeight := by
  rw [PlanarLabeledTree.totalWeight_eq_leafList_sum, PlanarLabeledTree.totalWeight_eq_leafList_sum]
  exact h.leafList_perm.sum_eq

theorem internalWeights_eq {t₁ t₂ : PlanarLabeledTree r ℝ} (h : SameTopology t₁ t₂) :
    t₁.internalWeights = t₂.internalWeights := by
  induction h with | leaf _ => rfl | @node _ cs₂ σ _ ih =>
    simp only [PlanarLabeledTree.internalWeights_node]
    rw [(SameTopology.node σ ‹_›).totalWeight_eq]
    exact congrArg _ ((Finset.sum_congr rfl fun i _ ↦ ih i).trans
      (Equiv.sum_comp σ fun j ↦ (cs₂ j).internalWeights))

end SameTopology

/-- A rooted $r$-furcating tree topology whose leaves carry real weights. -/
abbrev WeightedTopology (r : ℕ) : Type := Quotient (sameTopologySetoid r ℝ)

namespace WeightedTopology
variable {r : ℕ}

/-- Embed a planar real-weighted tree into `WeightedTopology r`. -/
def mk (t : PlanarLabeledTree r ℝ) : WeightedTopology r := Quotient.mk (sameTopologySetoid r ℝ) t
/-- Single-leaf weighted $r$-furcating topology carrying weight `x : ℝ`. -/
def leaf (x : ℝ) : WeightedTopology r := mk (.leaf x)
/-- Definitional unfolding of `WeightedTopology.leaf` in terms of `WeightedTopology.mk`. -/
theorem leaf_def (x : ℝ) : leaf (r := r) x = mk (.leaf x) := by rfl
/-- Quotient induction principle for `WeightedTopology r` yielding `WeightedTopology.mk t`. -/
@[elab_as_elim]
theorem ind_mk {motive : WeightedTopology r → Prop}
    (h : ∀ t : PlanarLabeledTree r ℝ, motive (mk t)) (W : WeightedTopology r) : motive W :=
  Quotient.inductionOn W h
instance instInhabited : Inhabited (WeightedTopology r) := ⟨leaf 0⟩

/-- Join $r$ weighted subtrees beneath a shared root. -/
def node (cs : Fin r → WeightedTopology r) : WeightedTopology r :=
  Quotient.lift
    (fun ts : Fin r → PlanarLabeledTree r ℝ ↦ Quotient.mk (sameTopologySetoid r ℝ) (.node ts))
    (fun _ _ h ↦ Quotient.sound (.node (Equiv.refl _) h)) (Quotient.finChoice cs)

theorem node_mk (ts : Fin r → PlanarLabeledTree r ℝ) :
    node (fun i ↦ mk (ts i)) = mk (.node ts) := by
  dsimp only [node, mk]; rw [Quotient.finChoice_eq ts, Quotient.lift_mk]

private theorem ind_aux {motive : WeightedTopology r → Prop} (hleaf : ∀ x, motive (leaf x))
    (hnode : ∀ cs : Fin r → WeightedTopology r, (∀ i, motive (cs i)) → motive (node cs))
    (t : PlanarLabeledTree r ℝ) : motive (mk t) := by
  induction t with | leaf x => exact hleaf x | node ts ih => rw [← node_mk ts]; exact hnode _ ih

/-- Induction principle for `WeightedTopology r` into `Prop`. -/
@[elab_as_elim, induction_eliminator]
theorem ind {motive : WeightedTopology r → Prop} (leaf : ∀ x, motive (WeightedTopology.leaf x))
    (node : ∀ cs : Fin r → WeightedTopology r, (∀ i, motive (cs i)) →
      motive (WeightedTopology.node cs)) (W : WeightedTopology r) : motive W :=
  Quotient.inductionOn W (ind_aux leaf node)

/-- Extract planar representatives for a `Fin r`-indexed family of `WeightedTopology r`. -/
theorem exists_rep_fn (cs : Fin r → WeightedTopology r) :
    ∃ ts : Fin r → PlanarLabeledTree r ℝ, ∀ i, cs i = mk (ts i) := by
  choose ts hts using fun i ↦ Quotient.exists_rep (cs i); exact ⟨ts, fun i ↦ (hts i).symm⟩

theorem node_perm (cs : Fin r → WeightedTopology r) (σ : Equiv.Perm (Fin r)) :
    node (cs ∘ σ) = node cs := by
  obtain ⟨ts, hts⟩ := exists_rep_fn cs; rw [show cs = fun i ↦ mk (ts i) from funext hts]
  change node (fun i ↦ mk (ts (σ i))) = node (fun i ↦ mk (ts i))
  rw [node_mk, node_mk]; exact Quotient.sound (SameTopology.node_perm ts σ).symm

theorem node_eq_node_iff {cs₁ cs₂ : Fin r → WeightedTopology r} :
    node cs₁ = node cs₂ ↔ ∃ σ : Equiv.Perm (Fin r), ∀ i, cs₁ i = cs₂ (σ i) := by
  constructor
  · intro heq; obtain ⟨ts₁, hts₁⟩ := exists_rep_fn cs₁; obtain ⟨ts₂, hts₂⟩ := exists_rep_fn cs₂
    rw [show cs₁ = fun i ↦ mk (ts₁ i) from funext hts₁,
      show cs₂ = fun i ↦ mk (ts₂ i) from funext hts₂, node_mk, node_mk] at heq
    obtain ⟨σ, hσ⟩ := SameTopology.node_iff.mp (Quotient.exact heq)
    exact ⟨σ, fun i ↦ by rw [hts₁ i, hts₂ (σ i)]; exact Quotient.sound (hσ i)⟩
  · rintro ⟨σ, hσ⟩; rw [show cs₁ = cs₂ ∘ σ from funext hσ, node_perm]

@[simp] theorem leaf_ne_node (x : ℝ) (cs : Fin r → WeightedTopology r) : leaf x ≠ node cs := by
  intro h; obtain ⟨ts, hts⟩ := exists_rep_fn cs
  rw [show cs = fun i ↦ mk (ts i) from funext hts, node_mk] at h; cases Quotient.exact h

@[simp] theorem node_ne_leaf (cs : Fin r → WeightedTopology r) (x : ℝ) : node cs ≠ leaf x :=
  (leaf_ne_node x cs).symm

@[simp] theorem leaf_inj {x y : ℝ} : (leaf x : WeightedTopology r) = leaf y ↔ x = y :=
  ⟨fun h ↦ by cases Quotient.exact h; rfl, fun h ↦ h ▸ rfl⟩

/-- Join a list `cs` of $r$ weighted subtrees beneath a shared root. -/
def ofChildList (cs : List (WeightedTopology r)) (h : cs.length = r) : WeightedTopology r :=
  node (fun i : Fin r ↦ cs[i.1]'(by omega))

theorem ofChildList_def (cs : List (WeightedTopology r)) (h : cs.length = r) :
    ofChildList cs h = node (fun i : Fin r ↦ cs[i.1]'(by omega)) := by rfl

private theorem exists_perm_of_list_perm {γ : Type*} {l₁ l₂ : List γ} (hp : l₁.Perm l₂) :
    ∃ σ : Fin l₁.length ≃ Fin l₂.length, ∀ i : Fin l₁.length, l₁[i.1] = l₂[(σ i).1] := by
  induction hp with
  | nil => exact ⟨Equiv.refl _, fun i ↦ absurd i.isLt (by simp)⟩
  | @cons _ l₁ l₂ _ ih =>
    obtain ⟨σ, hσ⟩ := ih
    let e : Fin (l₁.length + 1) ≃ Fin (l₂.length + 1) :=
      (finSuccEquiv l₁.length).trans ((Equiv.optionCongr σ).trans (finSuccEquiv l₂.length).symm)
    exact ⟨e, fun i ↦ by cases i using Fin.cases with | zero => simp [e] | succ j => simp [e, hσ j]⟩
  | swap _ _ l =>
    refine ⟨Equiv.swap 0 1, fun i ↦ ?_⟩; cases i using Fin.cases with
    | zero => simp
    | succ j => cases j using Fin.cases with | zero => simp | succ m =>
      have h0 : (m.succ.succ : Fin (l.length + 2)) ≠ 0 := Fin.succ_ne_zero _
      have h1 : (m.succ.succ : Fin (l.length + 2)) ≠ 1 := by simp [Fin.ext_iff]
      simp [Equiv.swap_apply_of_ne_of_ne h0 h1]
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨σ₁, hσ₁⟩ := ih₁; obtain ⟨σ₂, hσ₂⟩ := ih₂
    exact ⟨σ₁.trans σ₂, fun i ↦ (hσ₁ i).trans (hσ₂ _)⟩

theorem ofChildList_perm {cs₁ cs₂ : List (WeightedTopology r)}
    (hp : cs₁.Perm cs₂) (h₁ : cs₁.length = r) (h₂ : cs₂.length = r) :
    ofChildList cs₁ h₁ = ofChildList cs₂ h₂ := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_list_perm hp
  let σ' : Equiv.Perm (Fin r) := (finCongr h₁.symm).trans (σ.trans (finCongr h₂))
  have hfn : (fun i : Fin r ↦ cs₁[i.1]'(by omega)) =
      (fun j : Fin r ↦ cs₂[j.1]'(by omega)) ∘ σ' := by ext i; exact hσ (finCongr h₁.symm i)
  rw [ofChildList_def, ofChildList_def, hfn, node_perm]

private theorem sum_fin_eq_list_map {M : Type*} [AddCommMonoid M]
    (f : WeightedTopology r → M) (cs : List (WeightedTopology r)) (h : cs.length = r) :
    (∑ i : Fin r, f (cs[i.1]'(by omega))) = (cs.map f).sum := by
  have hsum : (∑ i : Fin r, f (cs[i.1]'(by omega))) = ∑ j : Fin cs.length, f cs[j.1] := by
    simpa using Equiv.sum_comp (finCongr h.symm) (fun j : Fin cs.length ↦ f cs[j.1])
  rw [hsum, UnlabeledTopology.list_map_eq_ofFn, UnlabeledTopology.list_sum_ofFn]

/-- Forget leaf weights to obtain the underlying unlabeled $r$-furcating topology. -/
def shape : WeightedTopology r → UnlabeledTopology r :=
  Quotient.lift (fun t ↦ Quotient.mk (sameTopologySetoid r Unit) t.shape)
    (fun _ _ h ↦ Quotient.sound h.shape)

@[simp] theorem shape_mk (t : PlanarLabeledTree r ℝ) :
    (mk t).shape = Quotient.mk (sameTopologySetoid r Unit) t.shape := by rfl
@[simp] theorem shape_leaf (x : ℝ) :
    (leaf x : WeightedTopology r).shape = UnlabeledTopology.leaf := by rfl
@[simp] theorem shape_node (cs : Fin r → WeightedTopology r) :
    (node cs).shape = UnlabeledTopology.node (fun i ↦ (cs i).shape) := by
  obtain ⟨ts, hts⟩ := exists_rep_fn cs
  rw [show cs = fun i ↦ mk (ts i) from funext hts, node_mk, shape_mk,
    PlanarLabeledTree.shape_node, ← UnlabeledTopology.node_mk]; rfl
@[simp] theorem shape_ofChildList (cs : List (WeightedTopology r)) (h : cs.length = r) :
    (ofChildList cs h).shape = UnlabeledTopology.ofChildList (cs.map shape) (by simpa using h) := by
  rw [ofChildList_def, shape_node, UnlabeledTopology.ofChildList_def]; congr 1; ext i; simp

/-- Multiset of leaf weights of a `WeightedTopology r`. -/
def leafWeights : WeightedTopology r → Multiset ℝ :=
  Quotient.lift (fun t ↦ (t.leafList : Multiset ℝ)) (fun _ _ h ↦ Quotient.sound h.leafList_perm)

@[simp] theorem leafWeights_mk (t : PlanarLabeledTree r ℝ) :
    (mk t).leafWeights = (t.leafList : Multiset ℝ) := by rfl
@[simp] theorem leafWeights_leaf (x : ℝ) : (leaf x : WeightedTopology r).leafWeights = {x} := by rfl
@[simp] theorem leafWeights_node (cs : Fin r → WeightedTopology r) :
    (node cs).leafWeights = ∑ i, (cs i).leafWeights := by
  obtain ⟨ts, hts⟩ := exists_rep_fn cs
  rw [show cs = fun i ↦ mk (ts i) from funext hts, node_mk, leafWeights_mk,
    PlanarLabeledTree.leafList_node]
  have hsum : ∀ {n : ℕ} (f : Fin n → List ℝ),
      ((List.ofFn f).flatten : Multiset ℝ) = ∑ i, (f i : Multiset ℝ) := by
    intro n f; induction n with | zero => simp | succ _ ih =>
      rw [List.ofFn_succ, List.flatten_cons, ← Multiset.coe_add, ih, Fin.sum_univ_succ]
  simpa using hsum (fun i ↦ (ts i).leafList)
@[simp] theorem leafWeights_ofChildList (cs : List (WeightedTopology r)) (h : cs.length = r) :
    (ofChildList cs h).leafWeights = (cs.map leafWeights).sum := by
  rw [ofChildList_def, leafWeights_node, sum_fin_eq_list_map _ cs h]
@[simp] theorem card_leafWeights (W : WeightedTopology r) :
    W.leafWeights.card = W.shape.leafCount := by
  induction W with | leaf _ => simp | node cs ih => simp [ih]

theorem eq_leaf_of_leafWeights_singleton {W : WeightedTopology r} {x : ℝ}
    (hr : 2 ≤ r) (hW : W.leafWeights = {x}) : W = leaf x := by
  induction W with
  | leaf y => simp only [leafWeights_leaf, Multiset.singleton_inj] at hW; rw [hW]
  | node cs _ =>
    exfalso; have hcard : (node cs).shape.leafCount = 1 := by
      rw [← card_leafWeights, hW, Multiset.card_singleton]
    have hpos : 0 < (node cs).shape.internalCount := by simp [shape_node]
    have h2 := UnlabeledTopology.leafCount_eq_internalCount_mul_add_one (by omega) (node cs).shape
    have : 1 ≤ (node cs).shape.internalCount * (r - 1) := Nat.mul_pos hpos (by omega)
    omega

/-- Total leaf weight of a `WeightedTopology r`. -/
def totalWeight : WeightedTopology r → ℝ :=
  Quotient.lift PlanarLabeledTree.totalWeight (fun _ _ h ↦ h.totalWeight_eq)

@[simp] theorem totalWeight_mk (t : PlanarLabeledTree r ℝ) :
    (mk t).totalWeight = t.totalWeight := by rfl
@[simp] theorem totalWeight_leaf (x : ℝ) : (leaf x : WeightedTopology r).totalWeight = x := by rfl
@[simp] theorem totalWeight_node (cs : Fin r → WeightedTopology r) :
    (node cs).totalWeight = ∑ i, (cs i).totalWeight := by
  obtain ⟨ts, hts⟩ := exists_rep_fn cs
  rw [show cs = fun i ↦ mk (ts i) from funext hts, node_mk, totalWeight_mk,
    PlanarLabeledTree.totalWeight_node]; rfl
@[simp] theorem totalWeight_ofChildList (cs : List (WeightedTopology r)) (h : cs.length = r) :
    (ofChildList cs h).totalWeight = (cs.map totalWeight).sum := by
  rw [ofChildList_def, totalWeight_node, sum_fin_eq_list_map _ cs h]
theorem totalWeight_eq_leafWeights_sum (W : WeightedTopology r) :
    W.totalWeight = W.leafWeights.sum := by
  induction W with
  | leaf _ => simp
  | node _ ih => simp [ih, UnlabeledTopology.multiset_sum_finset_sum]

/-- Multiset of internal node weights of a `WeightedTopology r`. -/
def internalWeights : WeightedTopology r → Multiset ℝ :=
  Quotient.lift PlanarLabeledTree.internalWeights (fun _ _ h ↦ h.internalWeights_eq)

@[simp] theorem internalWeights_mk (t : PlanarLabeledTree r ℝ) :
    (mk t).internalWeights = t.internalWeights := by rfl
@[simp] theorem internalWeights_leaf (x : ℝ) :
    (leaf x : WeightedTopology r).internalWeights = 0 := by rfl
@[simp] theorem internalWeights_node (cs : Fin r → WeightedTopology r) :
    (node cs).internalWeights = (node cs).totalWeight ::ₘ ∑ i, (cs i).internalWeights := by
  obtain ⟨ts, hts⟩ := exists_rep_fn cs
  rw [show cs = fun i ↦ mk (ts i) from funext hts, node_mk, internalWeights_mk,
    PlanarLabeledTree.internalWeights_node]; rfl
@[simp] theorem internalWeights_ofChildList (cs : List (WeightedTopology r)) (h : cs.length = r) :
    (ofChildList cs h).internalWeights =
      (ofChildList cs h).totalWeight ::ₘ (cs.map internalWeights).sum := by
  rw [ofChildList_def, internalWeights_node, sum_fin_eq_list_map _ cs h]
@[simp] theorem card_internalWeights (W : WeightedTopology r) :
    W.internalWeights.card = W.shape.internalCount := by
  induction W with | leaf _ => simp | node _ ih => simp [Multiset.card_sum, ih]

theorem mem_internalWeights_nonneg {W : WeightedTopology r} (hW : ∀ x ∈ W.leafWeights, 0 ≤ x)
    {w : ℝ} (hw : w ∈ W.internalWeights) : 0 ≤ w := by
  induction W using Quotient.inductionOn with | h t =>
    exact PlanarLabeledTree.mem_internalWeights_nonneg (fun x hx ↦ hW x
      (by change x ∈ (mk t).leafWeights; rw [leafWeights_mk]; exact Multiset.mem_coe.mpr hx)) hw

end WeightedTopology

/-- Non-decreasing rearrangement of a list of real numbers via `List.mergeSort`. -/
noncomputable def sortReal (l : List ℝ) : List ℝ := l.mergeSort (· ≤ ·)

theorem sortReal_def (l : List ℝ) : sortReal l = l.mergeSort (· ≤ ·) := by rfl
@[simp] theorem sortReal_perm (l : List ℝ) : (sortReal l).Perm l := by
  rw [sortReal_def]; exact List.mergeSort_perm l _
theorem sortReal_sorted (l : List ℝ) : (sortReal l).Pairwise (· ≤ ·) := by
  classical rw [sortReal_def]; exact List.pairwise_mergeSort' (· ≤ ·) l
@[simp] theorem sortReal_length (l : List ℝ) : (sortReal l).length = l.length :=
  (sortReal_perm l).length_eq
@[simp] theorem sortReal_sum (l : List ℝ) : (sortReal l).sum = l.sum := (sortReal_perm l).sum_eq
@[simp] theorem mem_sortReal {x : ℝ} {l : List ℝ} : x ∈ sortReal l ↔ x ∈ l :=
  (sortReal_perm l).mem_iff
theorem sortReal_eq_of_perm {l₁ l₂ : List ℝ} (h : l₁.Perm l₂) : sortReal l₁ = sortReal l₂ :=
  ((sortReal_perm l₁).trans (h.trans (sortReal_perm l₂).symm)).eq_of_pairwise'
    (sortReal_sorted l₁) (sortReal_sorted l₂)
theorem sortReal_eq_self {l : List ℝ} (hl : l.Pairwise (· ≤ ·)) : sortReal l = l :=
  (sortReal_perm l).eq_of_pairwise' (sortReal_sorted l) hl

theorem take_eq_take_of_min_split_real {M R : List ℝ} (hMR : ∀ x ∈ M, ∀ y ∈ R, x ≤ y) :
    ((sortReal (M ++ R)).take M.length) = sortReal M ∧
      ((sortReal (M ++ R)).drop M.length) = sortReal R := by
  set S := sortReal M ++ sortReal R
  have hp : (sortReal (M ++ R)).Perm S :=
    (sortReal_perm (M ++ R)).trans ((sortReal_perm M).symm.append (sortReal_perm R).symm)
  have hsort : S.Pairwise (· ≤ ·) := by
    rw [List.pairwise_append]; refine ⟨sortReal_sorted M, sortReal_sorted R, fun x hx y hy ↦ ?_⟩
    rw [mem_sortReal] at hx hy; exact hMR x hx y hy
  have hS : sortReal (M ++ R) = S := hp.eq_of_pairwise' (sortReal_sorted _) hsort
  rw [hS, List.take_left' (sortReal_length M), List.drop_left' (sortReal_length M)]
  exact ⟨rfl, rfl⟩

/-- The weight sequence $\omega(W)$ of a `WeightedTopology r`: internal node weights sorted in
non-decreasing order. -/
noncomputable def WeightedTopology.weightSeq {r : ℕ} (W : WeightedTopology r) : List ℝ :=
  by classical exact W.internalWeights.sort (· ≤ ·)

theorem WeightedTopology.weightSeq_def {r : ℕ} (W : WeightedTopology r) :
    W.weightSeq = @Multiset.sort ℝ W.internalWeights (· ≤ ·) (Classical.decRel _) _ _ _ := by
  rfl
@[simp] theorem WeightedTopology.weightSeq_coe {r : ℕ} (W : WeightedTopology r) :
    (W.weightSeq : Multiset ℝ) = W.internalWeights := by
  classical rw [WeightedTopology.weightSeq_def]; exact W.internalWeights.sort_eq (· ≤ ·)
theorem WeightedTopology.weightSeq_sorted {r : ℕ} (W : WeightedTopology r) :
    W.weightSeq.Pairwise (· ≤ ·) := by
  classical rw [WeightedTopology.weightSeq_def]; exact W.internalWeights.pairwise_sort (· ≤ ·)
@[simp] theorem WeightedTopology.weightSeq_length {r : ℕ} (W : WeightedTopology r) :
    W.weightSeq.length = W.shape.internalCount := by
  rw [← Multiset.coe_card W.weightSeq, W.weightSeq_coe, W.card_internalWeights]
theorem WeightedTopology.weightSeq_eq_sortReal_of_coe {r : ℕ} {W : WeightedTopology r}
    {l : List ℝ} (hl : (l : Multiset ℝ) = W.internalWeights) : W.weightSeq = sortReal l :=
  ((Multiset.coe_eq_coe.mp (W.weightSeq_coe.trans hl.symm)).trans
    (sortReal_perm l).symm).eq_of_pairwise' W.weightSeq_sorted (sortReal_sorted l)
@[simp] theorem WeightedTopology.weightSeq_mergeSort_eq {r : ℕ} (W : WeightedTopology r) :
    W.weightSeq.mergeSort (· ≤ ·) = W.weightSeq := by
  rw [← sortReal_def]; exact sortReal_eq_self W.weightSeq_sorted

/-- The weight sequence $\omega(U)$ of an unlabeled $r$-furcating topology `U` with unit leaf
weights. -/
noncomputable def UnlabeledTopology.weightSeq {r : ℕ} (U : UnlabeledTopology r) : List ℝ :=
  (U.internalLeafCounts.sort (· ≤ ·)).map Nat.cast

theorem UnlabeledTopology.weightSeq_def {r : ℕ} (U : UnlabeledTopology r) :
    U.weightSeq = (U.internalLeafCounts.sort (· ≤ ·)).map Nat.cast := by rfl

/-- Equip every leaf of an unlabeled topology `U` with unit weight `(1 : ℝ)`. -/
def UnlabeledTopology.toUnitWeighted {r : ℕ} : UnlabeledTopology r → WeightedTopology r :=
  Quotient.lift (fun t ↦ WeightedTopology.mk (t.map (fun _ ↦ (1 : ℝ))))
    (fun _ _ h ↦ Quotient.sound (h.map _))

@[simp] theorem UnlabeledTopology.toUnitWeighted_leaf {r : ℕ} :
    (UnlabeledTopology.leaf : UnlabeledTopology r).toUnitWeighted = WeightedTopology.leaf 1 := by
  rfl
@[simp] theorem UnlabeledTopology.toUnitWeighted_node {r : ℕ} (cs : Fin r → UnlabeledTopology r) :
    (UnlabeledTopology.node cs).toUnitWeighted =
      WeightedTopology.node (fun i ↦ (cs i).toUnitWeighted) := by
  obtain ⟨ts, hts⟩ := UnlabeledTopology.exists_rep_fn cs
  rw [show cs = fun i ↦ Quotient.mk (sameTopologySetoid r Unit) (ts i) from funext hts,
    UnlabeledTopology.node_mk]
  change WeightedTopology.mk ((PlanarLabeledTree.node ts).map fun _ ↦ (1 : ℝ)) =
    WeightedTopology.node (fun i ↦ WeightedTopology.mk ((ts i).map fun _ ↦ (1 : ℝ)))
  rw [WeightedTopology.node_mk, PlanarLabeledTree.map_node]
@[simp] theorem UnlabeledTopology.toUnitWeighted_shape {r : ℕ} (U : UnlabeledTopology r) :
    U.toUnitWeighted.shape = U := by
  induction U using UnlabeledTopology.ind with | leaf => simp | node _ ih => simp [ih]

private theorem multiset_sum_replicate_eq {γ ι : Type*} (s : Finset ι) (f : ι → ℕ) (a : γ) :
    (∑ i ∈ s, Multiset.replicate (f i) a) = Multiset.replicate (∑ i ∈ s, f i) a := by
  classical induction s using Finset.induction_on with | empty => simp | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ih, Multiset.replicate_add]

@[simp] theorem UnlabeledTopology.toUnitWeighted_leafWeights {r : ℕ} (U : UnlabeledTopology r) :
    U.toUnitWeighted.leafWeights = Multiset.replicate U.leafCount (1 : ℝ) := by
  induction U using UnlabeledTopology.ind with | leaf => simp | node _ ih =>
    simp [toUnitWeighted_node, WeightedTopology.leafWeights_node, ih, leafCount_node,
      multiset_sum_replicate_eq]
@[simp] theorem UnlabeledTopology.toUnitWeighted_internalWeights {r : ℕ}
    (U : UnlabeledTopology r) :
    U.toUnitWeighted.internalWeights = U.internalLeafCounts.map Nat.cast :=
  Quotient.inductionOn U PlanarLabeledTree.internalWeights_map_unit
@[simp] theorem UnlabeledTopology.toUnitWeighted_weightSeq {r : ℕ} (U : UnlabeledTopology r) :
    U.toUnitWeighted.weightSeq = U.weightSeq := by
  rw [UnlabeledTopology.weightSeq_def]
  have hp : (U.toUnitWeighted.weightSeq).Perm
      ((U.internalLeafCounts.sort (· ≤ ·)).map Nat.cast) := by
    rw [← Multiset.coe_eq_coe, WeightedTopology.weightSeq_coe, toUnitWeighted_internalWeights,
      ← Multiset.map_coe, Multiset.sort_eq]
  exact hp.eq_of_pairwise' U.toUnitWeighted.weightSeq_sorted (List.pairwise_map.mpr
    ((U.internalLeafCounts.pairwise_sort (· ≤ ·)).imp fun h ↦ Nat.cast_le.mpr h))

theorem WeightedTopology.eq_toUnitWeighted_of_leafWeights {r : ℕ} {W : WeightedTopology r}
    {U : UnlabeledTopology r} (hL : W.leafWeights = Multiset.replicate U.leafCount (1 : ℝ))
    (hS : W.shape = U) : W = U.toUnitWeighted := by
  induction W using Quotient.inductionOn with | h t =>
    have hL' : (t.leafList : Multiset ℝ) = Multiset.replicate U.leafCount (1 : ℝ) := hL
    have ht := PlanarLabeledTree.map_unit_eq_of_leafList_eq_one fun x hx ↦
      Multiset.eq_of_mem_replicate (hL' ▸ Multiset.mem_coe.mpr hx)
    rw [← hS]; change WeightedTopology.mk t = WeightedTopology.mk (t.shape.map fun _ ↦ (1 : ℝ))
    rw [← ht]

theorem WeightedTopology.weightSeq_eq_of_leafWeights {r : ℕ} {W : WeightedTopology r}
    {U : UnlabeledTopology r} (hL : W.leafWeights = Multiset.replicate U.leafCount (1 : ℝ))
    (hS : W.shape = U) : W.weightSeq = U.weightSeq := by
  rw [WeightedTopology.eq_toUnitWeighted_of_leafWeights hL hS, U.toUnitWeighted_weightSeq]

@[simp] theorem UnlabeledTopology.weightSeq_length {r : ℕ} (U : UnlabeledTopology r) :
    U.weightSeq.length = U.internalCount := by
  rw [← U.toUnitWeighted_weightSeq, WeightedTopology.weightSeq_length, U.toUnitWeighted_shape]

theorem UnlabeledTopology.mem_weightSeq_ge {r : ℕ} {U : UnlabeledTopology r} {x : ℝ}
    (hx : x ∈ U.weightSeq) : (r : ℝ) ≤ x := by
  rw [UnlabeledTopology.weightSeq_def, List.mem_map] at hx; rcases hx with ⟨m, hm, rfl⟩
  have hm' : m ∈ (U.internalLeafCounts.sort (· ≤ ·) : Multiset ℕ) := Multiset.mem_coe.mpr hm
  rw [Multiset.sort_eq] at hm'; exact Nat.cast_le.mpr (U.mem_internalLeafCounts_ge hm')

@[simp] theorem UnlabeledTopology.weightSeq_mergeSort_eq {r : ℕ} (U : UnlabeledTopology r) :
    U.weightSeq.mergeSort (· ≤ ·) = U.weightSeq := by
  rw [← U.toUnitWeighted_weightSeq]; exact U.toUnitWeighted.weightSeq_mergeSort_eq

theorem UnlabeledTopology.sum_log_sub_one_eq_weightSeq {r : ℕ} (U : UnlabeledTopology r) :
    (U.weightSeq.map fun x : ℝ ↦ Real.log (x - 1)).sum = U.sumLogSubOne := by
  rw [UnlabeledTopology.weightSeq_def, List.map_map, UnlabeledTopology.sumLogSubOne_def]
  have hcoe : (U.internalLeafCounts.sort (· ≤ ·)).map
      ((fun x : ℝ ↦ Real.log (x - 1)) ∘ Nat.cast) =
      (U.internalLeafCounts.sort (· ≤ ·)).map fun m : ℕ ↦ Real.log ((m : ℝ) - 1) := rfl
  rw [hcoe, ← Multiset.sum_coe, ← Multiset.map_coe, Multiset.sort_eq]

/-! ### 2. Real-Weight Huffman Derivations and Real-to-Nat Bridge -/

/-- Single step of the greedy $r$-furcating Huffman algorithm on a forest `F` of
`(weight, WeightedTopology)` pairs. -/
def WeightedHuffmanStep (r : ℕ) (F F' : List (ℝ × WeightedTopology r)) : Prop :=
  ∃ (cs R : List (ℝ × WeightedTopology r)) (hcs : cs.length = r),
    F.Perm (cs ++ R) ∧ (∀ x ∈ cs, ∀ y ∈ R, x.1 ≤ y.1) ∧
    F'.Perm (((cs.map Prod.fst).sum,
      WeightedTopology.ofChildList (cs.map Prod.snd) (by simpa using hcs)) :: R)

theorem weightedHuffmanStep_def (r : ℕ) (F F' : List (ℝ × WeightedTopology r)) :
    WeightedHuffmanStep r F F' ↔
      ∃ (cs R : List (ℝ × WeightedTopology r)) (hcs : cs.length = r),
        F.Perm (cs ++ R) ∧ (∀ x ∈ cs, ∀ y ∈ R, x.1 ≤ y.1) ∧
        F'.Perm (((cs.map Prod.fst).sum,
          WeightedTopology.ofChildList (cs.map Prod.snd) (by simpa using hcs)) :: R) := Iff.rfl

theorem weightedHuffmanStep_perm_right {r : ℕ} {F F₁ F₂ : List (ℝ × WeightedTopology r)}
    (h1 : WeightedHuffmanStep r F F₁) (h2 : F₁.Perm F₂) : WeightedHuffmanStep r F F₂ := by
  rcases h1 with ⟨cs, R, hcs, hF, hMR, hF₁⟩; exact ⟨cs, R, hcs, hF, hMR, h2.symm.trans hF₁⟩

theorem weightedHuffmanStep_perm_left {r : ℕ} {F₁ F₂ F' : List (ℝ × WeightedTopology r)}
    (h1 : F₁.Perm F₂) (h2 : WeightedHuffmanStep r F₂ F') : WeightedHuffmanStep r F₁ F' := by
  rcases h2 with ⟨cs, R, hcs, hF₂, hMR, hF'⟩; exact ⟨cs, R, hcs, h1.trans hF₂, hMR, hF'⟩

/-- `k`-step real-weight Huffman derivation relation on forests of `(weight, WeightedTopology)`
pairs. -/
inductive WeightedHuffmanSteps (r : ℕ) :
    ℕ → List (ℝ × WeightedTopology r) → List (ℝ × WeightedTopology r) → Prop where
  | refl (F : List (ℝ × WeightedTopology r)) : WeightedHuffmanSteps r 0 F F
  | step {k : ℕ} {F₁ F₂ F₃ : List (ℝ × WeightedTopology r)}
      (h12 : WeightedHuffmanSteps r k F₁ F₂) (h23 : WeightedHuffmanStep r F₂ F₃) :
      WeightedHuffmanSteps r (k + 1) F₁ F₃

theorem weightedHuffmanSteps_perm_left {r k : ℕ} {A B C : List (ℝ × WeightedTopology r)}
    (hAB : A.Perm B) (hBC : WeightedHuffmanSteps r k B C) :
    ∃ C' : List (ℝ × WeightedTopology r), WeightedHuffmanSteps r k A C' ∧ C'.Perm C := by
  induction hBC with | refl _ => exact ⟨A, .refl A, hAB⟩ | step _ h23 ih =>
    rcases ih hAB with ⟨C', hAC', hC'B⟩
    exact ⟨_, .step hAC' (weightedHuffmanStep_perm_left hC'B h23), .refl _⟩

/-- Split a nonempty `WeightedHuffmanSteps` derivation at its initial step. -/
theorem weightedHuffmanSteps_cases_head {r k : ℕ} {F₀ F : List (ℝ × WeightedTopology r)}
    (h : WeightedHuffmanSteps r (k + 1) F₀ F) :
    ∃ F₁ : List (ℝ × WeightedTopology r),
      WeightedHuffmanStep r F₀ F₁ ∧ WeightedHuffmanSteps r k F₁ F := by
  induction k generalizing F with
  | zero => cases h with | step h12 h23 => cases h12; exact ⟨F, h23, .refl F⟩
  | succ k ih =>
    cases h with | step h12 h23 =>
      obtain ⟨F₁, h01, h1k⟩ := ih h12; exact ⟨F₁, h01, .step h1k h23⟩

/-- Initial weighted leaf forest `c.map (fun x ↦ (x, WeightedTopology.leaf x))`. -/
def weightedLeafForest (r : ℕ) (c : List ℝ) : List (ℝ × WeightedTopology r) :=
  c.map fun x ↦ (x, WeightedTopology.leaf x)

theorem weightedLeafForest_def (r : ℕ) (c : List ℝ) :
    weightedLeafForest r c = c.map fun x ↦ (x, WeightedTopology.leaf x) := by rfl
@[simp] theorem weightedLeafForest_length (r : ℕ) (c : List ℝ) :
    (weightedLeafForest r c).length = c.length := by rw [weightedLeafForest_def, List.length_map]
@[simp] theorem weightedLeafForest_map_fst (r : ℕ) (c : List ℝ) :
    (weightedLeafForest r c).map Prod.fst = c := by simp [weightedLeafForest_def, Function.comp_def]

/-- A `WeightedTopology r` `W` is an $r$-furcating weighted $H$-tree associated with leaf weights
`c : List ℝ` if some finite sequence of greedy real-weight Huffman steps derives `[(c.sum, W)]`
from `weightedLeafForest r c`. -/
def IsWeightedHTree (r : ℕ) (c : List ℝ) (W : WeightedTopology r) : Prop :=
  c ≠ [] ∧ ∃ w : ℕ, WeightedHuffmanSteps r w (weightedLeafForest r c) [(c.sum, W)]

theorem isWeightedHTree_def (r : ℕ) (c : List ℝ) (W : WeightedTopology r) :
    IsWeightedHTree r c W ↔
      c ≠ [] ∧ ∃ w : ℕ, WeightedHuffmanSteps r w (weightedLeafForest r c) [(c.sum, W)] := Iff.rfl

/-- An unlabeled topology `S` is a real-weight $r$-furcating $H$-tree associated with `c : List ℝ`
if it is the shape of some `WeightedTopology r` satisfying `IsWeightedHTree r c W`. -/
def IsHTreeReal (r : ℕ) (c : List ℝ) (S : UnlabeledTopology r) : Prop :=
  ∃ W : WeightedTopology r, W.shape = S ∧ IsWeightedHTree r c W

theorem isHTreeReal_def (r : ℕ) (c : List ℝ) (S : UnlabeledTopology r) :
    IsHTreeReal r c S ↔ ∃ W : WeightedTopology r, W.shape = S ∧ IsWeightedHTree r c W := Iff.rfl

theorem weightedHuffmanStep_sum {r : ℕ} {F F' : List (ℝ × WeightedTopology r)}
    (h : WeightedHuffmanStep r F F') : (F'.map Prod.fst).sum = (F.map Prod.fst).sum := by
  rcases h with ⟨cs, R, _, hF, _, hF'⟩
  rw [(hF'.map Prod.fst).sum_eq, List.map_cons, List.sum_cons,
    (hF.map Prod.fst).sum_eq, List.map_append, List.sum_append]

theorem weightedHuffmanSteps_sum {r k : ℕ} {F₀ F : List (ℝ × WeightedTopology r)}
    (h : WeightedHuffmanSteps r k F₀ F) : (F.map Prod.fst).sum = (F₀.map Prod.fst).sum := by
  induction h with | refl _ => rfl | step _ h23 ih => exact (weightedHuffmanStep_sum h23).trans ih

theorem weightedHuffmanStep_length {r : ℕ} {F F' : List (ℝ × WeightedTopology r)}
    (h : WeightedHuffmanStep r F F') : r ≤ F.length ∧ F'.length + r = F.length + 1 := by
  rcases h with ⟨cs, R, hcs, hF, _, hF'⟩
  have h1 : F.length = r + R.length := by rw [hF.length_eq, List.length_append, hcs]
  have h2 : F'.length = R.length + 1 := by simpa using hF'.length_eq
  omega

theorem weightedHuffmanSteps_length {r k : ℕ} {F₀ F : List (ℝ × WeightedTopology r)}
    (hr : 1 ≤ r) (h : WeightedHuffmanSteps r k F₀ F) : F.length + k * (r - 1) = F₀.length := by
  induction h with | refl _ => simp | @step k' _ _ _ _ h23 ih =>
    obtain ⟨_, hlen⟩ := weightedHuffmanStep_length h23; rw [Nat.succ_mul k' (r - 1)]; omega

theorem weightedHuffmanSteps_nonneg {r k : ℕ} {F₀ F : List (ℝ × WeightedTopology r)}
    (hF₀ : ∀ x ∈ F₀, 0 ≤ x.1) (h : WeightedHuffmanSteps r k F₀ F) : ∀ x ∈ F, 0 ≤ x.1 := by
  induction h with | refl _ => exact hF₀ | step _ h23 ih =>
    have ih' := ih hF₀; rcases h23 with ⟨cs, R, hcs, hF, _, hF'⟩; intro x hx
    rcases (by simpa using hF'.subset hx : x = _ ∨ x ∈ R) with rfl | hxR
    · exact List.sum_nonneg fun y hy ↦ by
        rcases List.mem_map.mp hy with ⟨c, hc, rfl⟩
        exact ih' c (hF.symm.subset (List.mem_append_left R hc))
    · exact ih' x (hF.symm.subset (List.mem_append_right cs hxR))

/-- Total-weight invariant along `WeightedHuffmanSteps`. -/
theorem weightedHuffmanSteps_totalWeight {r k : ℕ} {F₀ F : List (ℝ × WeightedTopology r)}
    (hF₀ : ∀ x ∈ F₀, x.1 = x.2.totalWeight) (h : WeightedHuffmanSteps r k F₀ F) :
    ∀ x ∈ F, x.1 = x.2.totalWeight := by
  induction h with | refl _ => exact hF₀ | step _ h23 ih =>
    have ih' := ih hF₀; rcases h23 with ⟨cs, R, hcs, hF, _, hF'⟩; intro x hx
    rcases (by simpa using hF'.subset hx : x = _ ∨ x ∈ R) with rfl | hxR
    · rw [WeightedTopology.totalWeight_ofChildList, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun c hc ↦
        ih' c (hF.symm.subset (List.mem_append_left R hc)))
    · exact ih' x (hF.symm.subset (List.mem_append_right cs hxR))

theorem weightedHuffmanSteps_leafWeights {r k : ℕ} {F₀ F : List (ℝ × WeightedTopology r)}
    (h : WeightedHuffmanSteps r k F₀ F) :
    (F.map fun p ↦ p.2.leafWeights).sum = (F₀.map fun p ↦ p.2.leafWeights).sum := by
  induction h with | refl _ => rfl | @step _ _ F₂ F₃ _ h23 ih =>
    rcases h23 with ⟨cs, R, hcs, hF, _, hF'⟩
    rw [(hF'.map fun p ↦ p.2.leafWeights).sum_eq, List.map_cons, List.sum_cons,
      WeightedTopology.leafWeights_ofChildList, List.map_map, Function.comp_def,
      (hF.map fun p ↦ p.2.leafWeights).sum_eq, List.map_append, List.sum_append] at *
    rw [ih]

theorem IsWeightedHTree.leafWeights_eq {r : ℕ} {c : List ℝ} {W : WeightedTopology r}
    (h : IsWeightedHTree r c W) : W.leafWeights = (c : Multiset ℝ) := by
  rcases h with ⟨_, w, hsteps⟩; have h1 := weightedHuffmanSteps_leafWeights hsteps
  simp only [List.map_singleton, List.sum_singleton, weightedLeafForest_def, List.map_map,
    Function.comp_def, WeightedTopology.leafWeights_leaf] at h1
  have hsum : ∀ l : List ℝ, (l.map fun x ↦ ({x} : Multiset ℝ)).sum = (l : Multiset ℝ) := fun l ↦ by
    induction l with | nil => simp | cons _ _ ih => simp [ih]
  rwa [hsum] at h1

/-- Transfer `List.Forall₂` across a permutation on the left list. -/
theorem list_forall₂_exists_perm_of_perm_left {α β : Type*} {R : α → β → Prop}
    {l₁ l₁' : List α} {l₂ : List β} (hp : l₁'.Perm l₁) (h : List.Forall₂ R l₁ l₂) :
    ∃ l₂' : List β, l₂'.Perm l₂ ∧ List.Forall₂ R l₁' l₂' := by
  induction hp generalizing l₂ with
  | nil => cases h; exact ⟨[], .nil, .nil⟩
  | @cons _ _ _ _ ih => cases h with | cons hx htail =>
    obtain ⟨l₂', hp', hf'⟩ := ih htail; exact ⟨_ :: l₂', hp'.cons _, .cons hx hf'⟩
  | swap _ _ _ => cases h with | cons hx h1 => cases h1 with | cons hy h2 =>
    exact ⟨_ :: _ :: _, .swap _ _ _, .cons hy (.cons hx h2)⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨m₂, hm_p, hm_f⟩ := ih₂ h; obtain ⟨l₂', hl_p, hl_f⟩ := ih₁ hm_f
    exact ⟨l₂', hl_p.trans hm_p, hl_f⟩

private theorem list_forall₂_split_append {α β : Type*} {R : α → β → Prop}
    {l₁ l₂ : List α} {m : List β} (h : List.Forall₂ R (l₁ ++ l₂) m) :
    ∃ m₁ m₂ : List β, m = m₁ ++ m₂ ∧ List.Forall₂ R l₁ m₁ ∧ List.Forall₂ R l₂ m₂ := by
  induction l₁ generalizing m with
  | nil => exact ⟨[], m, rfl, .nil, h⟩
  | cons _ _ ih => cases h with | cons ha htail =>
    obtain ⟨m₁, m₂, rfl, hm₁, hm₂⟩ := ih htail; exact ⟨_ :: m₁, m₂, rfl, .cons ha hm₁, hm₂⟩

private theorem huffmanSteps_to_real {r k : ℕ} {F₀ F : List (ℕ × UnlabeledTopology r)}
    (hsteps : HuffmanSteps r k F₀ F) {G₀ : List (ℝ × WeightedTopology r)}
    (hG₀ : List.Forall₂ (fun p q ↦ q.1 = (p.1 : ℝ) ∧ q.2.shape = p.2) F₀ G₀) :
    ∃ G : List (ℝ × WeightedTopology r), WeightedHuffmanSteps r k G₀ G ∧
      List.Forall₂ (fun p q ↦ q.1 = (p.1 : ℝ) ∧ q.2.shape = p.2) F G := by
  let Rrel : (ℕ × UnlabeledTopology r) → (ℝ × WeightedTopology r) → Prop :=
    fun p q ↦ q.1 = (p.1 : ℝ) ∧ q.2.shape = p.2
  have hrel_fst : ∀ {a b}, List.Forall₂ Rrel a b → b.map Prod.fst = (a.map Prod.fst).map Nat.cast :=
    fun h ↦ by induction h with | nil => rfl | cons h1 _ ih => simp [h1.1, ih]
  have hrel_snd : ∀ {a b}, List.Forall₂ Rrel a b →
      b.map (WeightedTopology.shape ∘ Prod.snd) = a.map Prod.snd :=
    fun h ↦ by induction h with | nil => rfl | cons h1 _ ih => simp [h1.2, ih]
  have hrel_min : ∀ {cs cs' R R'}, List.Forall₂ Rrel cs cs' → List.Forall₂ Rrel R R' →
      (∀ x ∈ cs, ∀ y ∈ R, x.1 ≤ y.1) → (∀ x ∈ cs', ∀ y ∈ R', x.1 ≤ y.1) := by
    intro cs cs' R R' h1 h2 hm x hx y hy
    obtain ⟨a, ha, ha1⟩ : ∃ a ∈ cs, (a.1 : ℝ) = x.1 := by
      have : x.1 ∈ (cs.map Prod.fst).map Nat.cast := by
        rw [← hrel_fst h1]; exact List.mem_map.mpr ⟨x, hx, rfl⟩
      rcases List.mem_map.mp this with ⟨_, hm1, hm2⟩
      rcases List.mem_map.mp hm1 with ⟨a, ha, rfl⟩; exact ⟨a, ha, hm2⟩
    obtain ⟨b, hb, hb1⟩ : ∃ b ∈ R, (b.1 : ℝ) = y.1 := by
      have : y.1 ∈ (R.map Prod.fst).map Nat.cast := by
        rw [← hrel_fst h2]; exact List.mem_map.mpr ⟨y, hy, rfl⟩
      rcases List.mem_map.mp this with ⟨_, hm1, hm2⟩
      rcases List.mem_map.mp hm1 with ⟨b, hb, rfl⟩; exact ⟨b, hb, hm2⟩
    rw [← ha1, ← hb1]; exact Nat.cast_le.mpr (hm a ha b hb)
  induction hsteps generalizing G₀ with
  | refl _ => exact ⟨G₀, .refl G₀, hG₀⟩
  | @step _ _ _ _ _ h23 ih =>
    obtain ⟨G₂, hG₂_steps, hF₂G₂⟩ := ih hG₀; rcases h23 with ⟨cs, R, hcs, hF₂, hmin, hF₃⟩
    obtain ⟨_, hG_perm, hF_split⟩ := list_forall₂_exists_perm_of_perm_left hF₂.symm hF₂G₂
    obtain ⟨cs', R', rfl, hcs_rel, hR_rel⟩ := list_forall₂_split_append hF_split
    have hcs'_len : cs'.length = r := hcs_rel.length_eq.symm.trans hcs
    have hmerged_rel : Rrel ((cs.map Prod.fst).sum,
          UnlabeledTopology.ofChildList (cs.map Prod.snd) (by simpa using hcs))
        ((cs'.map Prod.fst).sum,
          WeightedTopology.ofChildList (cs'.map Prod.snd) (by simpa using hcs'_len)) := by
      refine ⟨by change (cs'.map Prod.fst).sum = _; rw [hrel_fst hcs_rel, Nat.cast_list_sum], ?_⟩
      simp only [WeightedTopology.shape_ofChildList]
      have hsm : (cs'.map Prod.snd).map WeightedTopology.shape = cs.map Prod.snd := by
        rw [List.map_map]; exact hrel_snd hcs_rel
      exact UnlabeledTopology.ofChildList_perm (hsm ▸ .refl _) _ _
    obtain ⟨G₃, hG₃_perm, hF₃_rel⟩ :=
      list_forall₂_exists_perm_of_perm_left hF₃ (.cons hmerged_rel hR_rel)
    exact ⟨G₃, .step hG₂_steps
      ⟨cs', R', hcs'_len, hG_perm.symm, hrel_min hcs_rel hR_rel hmin, hG₃_perm⟩, hF₃_rel⟩

private theorem weightedHuffmanSteps_to_nat {r k : ℕ} {G₀ G : List (ℝ × WeightedTopology r)}
    (hG₀ : ∀ q ∈ G₀, ∃ m : ℕ, q.1 = (m : ℝ)) (hsteps : WeightedHuffmanSteps r k G₀ G) :
    (∀ q ∈ G, ∃ m : ℕ, q.1 = (m : ℝ)) ∧
      HuffmanSteps r k (G₀.map fun q ↦ (Nat.floor q.1, q.2.shape))
        (G.map fun q ↦ (Nat.floor q.1, q.2.shape)) := by
  let toNat : ℝ × WeightedTopology r → ℕ × UnlabeledTopology r := fun q ↦ (Nat.floor q.1, q.2.shape)
  induction hsteps with | refl _ => exact ⟨hG₀, .refl _⟩ | @step _ _ _ G₃ _ h23 ih =>
    obtain ⟨hG₂_nat, hG₂_steps⟩ := ih hG₀; rcases h23 with ⟨cs, R, hcs, hG₂, hmin, hG₃⟩
    have hcs_nat : ∀ q ∈ cs, ∃ m : ℕ, q.1 = (m : ℝ) :=
      fun q hq ↦ hG₂_nat q (hG₂.symm.subset (List.mem_append_left R hq))
    have hR_nat : ∀ q ∈ R, ∃ m : ℕ, q.1 = (m : ℝ) :=
      fun q hq ↦ hG₂_nat q (hG₂.symm.subset (List.mem_append_right cs hq))
    have hsum_nat : (cs.map Prod.fst).sum = ((cs.map fun q ↦ Nat.floor q.1).sum : ℕ) := by
      clear hG₂ hmin hG₃ hcs; induction cs with | nil => simp | cons a l ihl =>
        obtain ⟨m, hm⟩ := hcs_nat a List.mem_cons_self
        have ihl' := ihl (fun q hq ↦ hcs_nat q (List.mem_cons_of_mem _ hq))
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, hm, Nat.floor_natCast]; rw [ihl']
    refine ⟨fun q hq ↦ ?_,
      .step hG₂_steps ⟨cs.map toNat, R.map toNat, by simp [hcs], ?_, ?_, ?_⟩⟩
    · rcases List.mem_cons.mp (hG₃.subset hq) with rfl | hqR
      · exact ⟨_, hsum_nat⟩
      · exact hR_nat q hqR
    · simpa [List.map_append] using hG₂.map toNat
    · intro x hx y hy
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
      obtain ⟨ma, hma⟩ := hcs_nat a ha; obtain ⟨mb, hmb⟩ := hR_nat b hb
      have hle := hmin a ha b hb; rw [hma, hmb, Nat.cast_le] at hle
      simpa [toNat, hma, hmb] using hle
    · have hperm : (G₃.map toNat).Perm (toNat ((cs.map Prod.fst).sum,
          WeightedTopology.ofChildList (cs.map Prod.snd) (by simpa using hcs)) :: R.map toNat) := by
        simpa using hG₃.map toNat
      refine hperm.trans ?_
      have hfst : Nat.floor (cs.map Prod.fst).sum = ((cs.map toNat).map Prod.fst).sum := by
        rw [hsum_nat, Nat.floor_natCast, List.map_map]; rfl
      have hsnd : (WeightedTopology.ofChildList (cs.map Prod.snd) (by simpa using hcs)).shape =
          UnlabeledTopology.ofChildList ((cs.map toNat).map Prod.snd) (by simp [hcs]) := by
        simp only [WeightedTopology.shape_ofChildList, List.map_map]; rfl
      simp only [toNat, hfst, hsnd]; exact .refl _

/-- Equivalence between `IsHTree r c S` (`c : List ℕ`) and `IsHTreeReal r (c.map Nat.cast) S`. -/
theorem isHTree_iff_isHTreeReal {r : ℕ} {c : List ℕ} {S : UnlabeledTopology r} :
    IsHTree r c S ↔ IsHTreeReal r (c.map Nat.cast) S := by
  constructor
  · rintro ⟨hc, w, hsteps⟩
    have hrel0 : List.Forall₂ (fun p q ↦ q.1 = (p.1 : ℝ) ∧ q.2.shape = p.2)
        (leafForest r c) (weightedLeafForest r (c.map Nat.cast)) := by
      rw [leafForest_def, weightedLeafForest_def, List.map_map]; clear hc w hsteps
      induction c with | nil => exact .nil | cons _ _ ih => exact .cons ⟨rfl, rfl⟩ ih
    obtain ⟨G, hG_steps, hrel_end⟩ := huffmanSteps_to_real hsteps hrel0
    cases hrel_end with | @cons _ g _ _ hhead htail => cases htail with | nil =>
      refine ⟨g.2, hhead.2, by simp [hc], w, ?_⟩
      have hG_eq : [g] = [((c.map Nat.cast).sum, g.2)] :=
        congrArg (fun x ↦ [x]) (Prod.ext (by simpa [Nat.cast_list_sum] using hhead.1) rfl)
      exact hG_eq ▸ hG_steps
  · rintro ⟨W, rfl, hne, w, hsteps⟩; refine ⟨by simpa using hne, w, ?_⟩
    have hG₀ : ∀ q ∈ weightedLeafForest r (c.map Nat.cast), ∃ m : ℕ, q.1 = (m : ℝ) := by
      intro q hq; rw [weightedLeafForest_def, List.mem_map] at hq
      rcases hq with ⟨_, hx, rfl⟩; rcases List.mem_map.mp hx with ⟨m, _, rfl⟩; exact ⟨m, rfl⟩
    have hnat := (weightedHuffmanSteps_to_nat hG₀ hsteps).2
    have h0 : (weightedLeafForest r (c.map Nat.cast)).map
        (fun q ↦ (Nat.floor q.1, q.2.shape)) = leafForest r c := by
      simp [weightedLeafForest_def, leafForest_def, Function.comp_def]
    have h1 : ([( (c.map Nat.cast).sum, W)] : List (ℝ × WeightedTopology r)).map
        (fun q ↦ (Nat.floor q.1, q.2.shape)) = [(c.sum, W.shape)] := by
      have hf : Nat.floor ((c.map (Nat.cast : ℕ → ℝ)).sum) = c.sum := by
        rw [← Nat.cast_list_sum, Nat.floor_natCast]
      simp [hf]
    rwa [h0, h1] at hnat

private noncomputable def weightedHuffmanDetStep (r : ℕ)
    (L : List (ℝ × WeightedTopology r)) : List (ℝ × WeightedTopology r) := by
  classical exact if L.length ≤ 1 then L else
    let cs := L.take r
    (((cs.map Prod.fst).sum, WeightedTopology.node fun i : Fin r ↦
      if hi : i.1 < cs.length then (cs[i.1]'hi).2 else WeightedTopology.leaf 0) ::
      L.drop r).mergeSort (fun a b ↦ decide (a.1 ≤ b.1))

/-- Existence of a greedy real-weighted $r$-furcating $H$-tree for
`c.length = w * (r - 1) + 1`. -/
theorem exists_weightedHTree {r w : ℕ} {c : List ℝ} (hr : 2 ≤ r)
    (hlen : c.length = w * (r - 1) + 1) : ∃ W : WeightedTopology r, IsWeightedHTree r c W := by
  classical
  have hdet_le : ∀ a b d : ℝ × WeightedTopology r,
      decide (a.1 ≤ b.1) = true → decide (b.1 ≤ d.1) = true → decide (a.1 ≤ d.1) = true := by
    intro a b d hab hbd; simp only [decide_eq_true_eq] at hab hbd ⊢; exact hab.trans hbd
  have hdet_tot : ∀ a b : ℝ × WeightedTopology r,
      (decide (a.1 ≤ b.1) || decide (b.1 ≤ a.1)) = true := fun a b ↦ by
    simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total a.1 b.1
  let L₀ := (weightedLeafForest r c).mergeSort (fun a b ↦ decide (a.1 ≤ b.1))
  have hL₀_perm : (weightedLeafForest r c).Perm L₀ := (List.mergeSort_perm _ _).symm
  have hL₀_sort : L₀.Pairwise (fun a b ↦ a.1 ≤ b.1) :=
    (List.pairwise_mergeSort hdet_le hdet_tot _).imp fun h ↦ decide_eq_true_eq.mp h
  have hL₀_len : L₀.length = w * (r - 1) + 1 := by
    rw [← hL₀_perm.length_eq, weightedLeafForest_length, hlen]
  have hstep_of : ∀ {L : List (ℝ × WeightedTopology r)}, L.Pairwise (fun a b ↦ a.1 ≤ b.1) →
      r ≤ L.length → WeightedHuffmanStep r L (weightedHuffmanDetStep r L) := by
    intro L hsort hLr; have hgt : ¬ L.length ≤ 1 := by omega
    let cs := L.take r; have hcs_len : cs.length = r := List.length_take_of_le hLr
    have hnode : WeightedTopology.node (fun i : Fin r ↦
        if hi : i.1 < cs.length then (cs[i.1]'hi).2 else WeightedTopology.leaf 0) =
        WeightedTopology.ofChildList (cs.map Prod.snd) (by simpa using hcs_len) := by
      rw [WeightedTopology.ofChildList_def]; congr 1; ext i
      have hi : i.1 < cs.length := hcs_len.symm ▸ i.isLt; simp [hi]
    have hdet_eq : weightedHuffmanDetStep r L =
        (((cs.map Prod.fst).sum, WeightedTopology.node (fun i : Fin r ↦
          if hi : i.1 < cs.length then (cs[i.1]'hi).2 else WeightedTopology.leaf 0)) ::
          L.drop r).mergeSort (fun a b ↦ decide (a.1 ≤ b.1)) := by
      dsimp only [weightedHuffmanDetStep]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt]
    refine ⟨cs, L.drop r, hcs_len, by rw [List.take_append_drop],
      fun x hx y hy ↦ pairwise_rel_of_take_drop hsort r hx hy, ?_⟩
    rw [hdet_eq, ← hnode]; exact List.mergeSort_perm _ _
  have hiter : ∀ i ≤ w,
      (Nat.iterate (weightedHuffmanDetStep r) i L₀).Pairwise (fun a b ↦ a.1 ≤ b.1) ∧
      (Nat.iterate (weightedHuffmanDetStep r) i L₀).length = (w - i) * (r - 1) + 1 ∧
      WeightedHuffmanSteps r i L₀ (Nat.iterate (weightedHuffmanDetStep r) i L₀) := by
    intro i; induction i with
    | zero => intro _; exact ⟨hL₀_sort, by simp [hL₀_len], .refl _⟩
    | succ i ih =>
      intro hi; obtain ⟨hsort, hlen_i, hst⟩ := ih (by omega)
      have hrlen : r ≤ (Nat.iterate (weightedHuffmanDetStep r) i L₀).length := by
        have : 1 ≤ w - i := by omega
        calc r = 1 * (r - 1) + 1 := by omega
          _ ≤ (w - i) * (r - 1) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right _ this) 1
          _ = _ := hlen_i.symm
      have hgt : ¬ (Nat.iterate (weightedHuffmanDetStep r) i L₀).length ≤ 1 := by omega
      rw [Function.iterate_succ_apply']
      refine ⟨?_, ?_, .step hst (hstep_of hsort hrlen)⟩
      · dsimp only [weightedHuffmanDetStep]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt]
        exact (List.pairwise_mergeSort hdet_le hdet_tot _).imp fun h ↦ decide_eq_true_eq.mp h
      · dsimp only [weightedHuffmanDetStep]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt]
        simp only [List.length_mergeSort, List.length_cons, List.length_drop, hlen_i]
        have hwsub : w - i = (w - (i + 1)) + 1 := by omega
        have h1 : ((w - (i + 1)) + 1) * (r - 1) + 1 = (w - (i + 1)) * (r - 1) + r := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [hwsub, h1, Nat.add_sub_cancel]
  obtain ⟨_, hlen_w, hsteps_w⟩ := hiter w le_rfl
  rw [Nat.sub_self, Nat.zero_mul, Nat.zero_add] at hlen_w
  obtain ⟨⟨wt, W⟩, hLw⟩ := List.length_eq_one_iff.mp hlen_w; rw [hLw] at hsteps_w
  obtain ⟨C', hC'_steps, hC'_perm⟩ := weightedHuffmanSteps_perm_left hL₀_perm hsteps_w
  obtain rfl : C' = [(wt, W)] := List.perm_singleton.mp hC'_perm
  have hwt : wt = c.sum := by
    have hs := weightedHuffmanSteps_sum hC'_steps; simpa [weightedLeafForest_map_fst] using hs
  subst hwt; exact ⟨W, by rw [← List.length_pos_iff_ne_nil, hlen]; omega, w, hC'_steps⟩

private theorem list_perm_split_of_map_fst_perm {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    {A₁ A₂ : List α} {B : List β} (hp : ((A₁ ++ A₂).map f).Perm (B.map g)) :
    ∃ B₁ B₂ : List β, B.Perm (B₁ ++ B₂) ∧
      (A₁.map f).Perm (B₁.map g) ∧ (A₂.map f).Perm (B₂.map g) := by
  induction A₁ generalizing B with
  | nil => exact ⟨[], B, .refl _, .nil, hp⟩
  | cons a A₁ ih =>
    obtain ⟨b, hbB, hgb⟩ := List.mem_map.mp (hp.subset (List.mem_map.mpr ⟨a, by simp, rfl⟩))
    obtain ⟨B', hB_perm⟩ := exists_perm_cons_of_mem hbB
    have hp' : ((A₁ ++ A₂).map f).Perm (B'.map g) := by
      have h1 : (f a :: (A₁ ++ A₂).map f).Perm (f a :: B'.map g) := by
        simpa [hgb] using hp.trans (hB_perm.map g)
      classical refine List.perm_iff_count.mpr fun z ↦ ?_
      have hz := h1.count_eq z; simp only [List.count_cons] at hz; omega
    obtain ⟨B₁, B₂, hB'_perm, h1, h2⟩ := ih hp'
    exact ⟨b :: B₁, B₂, hB_perm.trans (hB'_perm.cons b), by simpa [hgb] using h1.cons (f a), h2⟩

/-- Transfer `WeightedHuffmanSteps` along a weight-list permutation. -/
theorem weightedHuffmanSteps_of_map_fst_perm {r k : ℕ}
    {F₁ F₁' F₂ : List (ℝ × WeightedTopology r)} (hsteps : WeightedHuffmanSteps r k F₁ F₁')
    (hF₁ : ∀ p ∈ F₁, p.1 = p.2.totalWeight) (hF₂ : ∀ p ∈ F₂, p.1 = p.2.totalWeight)
    (hp : (F₁.map Prod.fst).Perm (F₂.map Prod.fst)) :
    ∃ (F₂' : List (ℝ × WeightedTopology r)) (ms : List ℝ), WeightedHuffmanSteps r k F₂ F₂' ∧
      (F₁'.map Prod.fst).Perm (F₂'.map Prod.fst) ∧
      (ms : Multiset ℝ) + (F₁.map fun p ↦ p.2.internalWeights).sum =
        (F₁'.map fun p ↦ p.2.internalWeights).sum ∧
      (ms : Multiset ℝ) + (F₂.map fun p ↦ p.2.internalWeights).sum =
        (F₂'.map fun p ↦ p.2.internalWeights).sum := by
  induction hsteps generalizing F₂ with
  | refl _ => exact ⟨F₂, [], .refl F₂, hp, by simp, by simp⟩
  | @step _ _ F_mid F_end h12 h23 ih =>
    obtain ⟨F₂_mid, ms, h2_steps, hmid_perm, hms1, hms2⟩ := ih hF₁ hF₂ hp
    have hFmid_tw := weightedHuffmanSteps_totalWeight hF₁ h12
    have hF₂mid_tw := weightedHuffmanSteps_totalWeight hF₂ h2_steps
    rcases h23 with ⟨cs₁, R₁, hcs₁, hFmid, hmin₁, hFend⟩
    obtain ⟨cs₂, R₂, hF₂mid, hcs_perm, hR_perm⟩ :=
      list_perm_split_of_map_fst_perm ((hFmid.symm.map Prod.fst).trans hmid_perm)
    have hcs₂_len : cs₂.length = r := by
      have := hcs_perm.length_eq; simp only [List.length_map] at this; omega
    have hmin₂ : ∀ x ∈ cs₂, ∀ y ∈ R₂, x.1 ≤ y.1 := fun x hx y hy ↦ by
      obtain ⟨a, ha, ha1⟩ := List.mem_map.mp (hcs_perm.symm.subset (List.mem_map.mpr ⟨x, hx, rfl⟩))
      obtain ⟨b, hb, hb1⟩ := List.mem_map.mp (hR_perm.symm.subset (List.mem_map.mpr ⟨y, hy, rfl⟩))
      rw [← ha1, ← hb1]; exact hmin₁ a ha b hb
    set w_new : ℝ := (cs₁.map Prod.fst).sum
    have hw_eq : (cs₂.map Prod.fst).sum = w_new := hcs_perm.sum_eq.symm
    set F₂_end := ((cs₂.map Prod.fst).sum,
      WeightedTopology.ofChildList (cs₂.map Prod.snd) (by simpa using hcs₂_len)) :: R₂
    have hiw1 : (F_end.map fun p ↦ p.2.internalWeights).sum =
        w_new ::ₘ (F_mid.map fun p ↦ p.2.internalWeights).sum := by
      have hw1 :
          (WeightedTopology.ofChildList (cs₁.map Prod.snd) (by simpa using hcs₁)).totalWeight =
            w_new := by
        rw [WeightedTopology.totalWeight_ofChildList, List.map_map]
        exact congrArg List.sum (List.map_congr_left fun c hc ↦
          (hFmid_tw c (hFmid.symm.subset (List.mem_append_left R₁ hc))).symm)
      rw [(hFend.map fun p ↦ p.2.internalWeights).sum_eq, List.map_cons, List.sum_cons,
        WeightedTopology.internalWeights_ofChildList, hw1, List.map_map,
        (hFmid.map fun p ↦ p.2.internalWeights).sum_eq, List.map_append, List.sum_append]
      exact Multiset.cons_add _ _ _
    have hiw2 : (F₂_end.map fun p ↦ p.2.internalWeights).sum =
        w_new ::ₘ (F₂_mid.map fun p ↦ p.2.internalWeights).sum := by
      have hw2 :
          (WeightedTopology.ofChildList (cs₂.map Prod.snd) (by simpa using hcs₂_len)).totalWeight =
            w_new := by
        rw [WeightedTopology.totalWeight_ofChildList, List.map_map, ← hw_eq]
        exact congrArg List.sum (List.map_congr_left fun c hc ↦
          (hF₂mid_tw c (hF₂mid.symm.subset (List.mem_append_left R₂ hc))).symm)
      rw [List.map_cons, List.sum_cons, WeightedTopology.internalWeights_ofChildList, hw2,
        List.map_map, (hF₂mid.map fun p ↦ p.2.internalWeights).sum_eq, List.map_append,
        List.sum_append]
      exact Multiset.cons_add _ _ _
    refine ⟨F₂_end, w_new :: ms, .step h2_steps
      ⟨cs₂, R₂, hcs₂_len, hF₂mid, hmin₂, .refl _⟩, (hFend.map Prod.fst).trans
        (by simp only [F₂_end, List.map_cons, hw_eq]; exact hR_perm.cons _), ?_, ?_⟩
    · change (w_new ::ₘ (ms : Multiset ℝ)) + _ = _; rw [Multiset.cons_add, hms1, ← hiw1]
    · change (w_new ::ₘ (ms : Multiset ℝ)) + _ = _; rw [Multiset.cons_add, hms2, ← hiw2]

/-- If every element of `l₁` is `≤` every element of `l₂` of equal nonempty length, then
`l₁.sum ≤ l₂.sum`. -/
theorem list_sum_le_sum_of_forall_le {l₁ l₂ : List ℝ} (hne : l₁ ≠ [])
    (hlen : l₁.length = l₂.length) (h : ∀ x ∈ l₁, ∀ y ∈ l₂, x ≤ y) : l₁.sum ≤ l₂.sum := by
  have hex : ∃ m ∈ l₁, ∀ x ∈ l₁, x ≤ m := by
    clear hlen h; induction l₁ with | nil => exact absurd rfl hne | cons a t ih =>
      rcases eq_or_ne t [] with rfl | ht
      · exact ⟨a, List.mem_cons_self, fun x hx ↦ by simp only [List.mem_singleton] at hx; rw [hx]⟩
      · obtain ⟨m, hm, hmax⟩ := ih ht; rcases le_total a m with ham | hma
        · exact ⟨m, List.mem_cons_of_mem _ hm, fun x hx ↦ by
            rcases List.mem_cons.mp hx with rfl | hx; exacts [ham, hmax x hx]⟩
        · exact ⟨a, List.mem_cons_self, fun x hx ↦ by
            rcases List.mem_cons.mp hx with rfl | hx; exacts [le_rfl, (hmax x hx).trans hma]⟩
  obtain ⟨m, hm, hmax⟩ := hex
  have h1 : l₁.sum ≤ (l₁.length : ℝ) * m := by
    simpa using List.sum_le_sum (l := l₁) fun x hx ↦ hmax x hx
  have h2 : (l₂.length : ℝ) * m ≤ l₂.sum := by
    simpa using List.sum_le_sum (l := l₂) fun y hy ↦ h m hm y hy
  rw [← hlen] at h2; exact h1.trans h2

/-- Sorted merge-weight invariant along a nonnegative `WeightedHuffmanSteps` derivation. -/
theorem weightedHuffmanSteps_sorted_invariant {r n : ℕ}
    {F₀ F : List (ℝ × WeightedTopology r)} (hr : 1 ≤ r)
    (hF₀_nn : ∀ x ∈ F₀, 0 ≤ x.1) (hF₀_tw : ∀ x ∈ F₀, x.1 = x.2.totalWeight)
    (h : WeightedHuffmanSteps r n F₀ F) :
    ∃ ms : List ℝ, ms.length = n ∧ ms.Pairwise (· ≤ ·) ∧
      (ms : Multiset ℝ) + (F₀.map fun p ↦ p.2.internalWeights).sum =
        (F.map fun p ↦ p.2.internalWeights).sum ∧
      (∀ k ≤ n, ∃ F_k : List (ℝ × WeightedTopology r), WeightedHuffmanSteps r k F₀ F_k ∧
        ((ms.take k : List ℝ) : Multiset ℝ) + (F₀.map fun p ↦ p.2.internalWeights).sum =
          (F_k.map fun p ↦ p.2.internalWeights).sum) ∧
      (n = 0 ∨ ∃ (ms_init : List ℝ) (m_last : ℝ) (prev_cs : List ℝ),
        ms = ms_init ++ [m_last] ∧ prev_cs.length = r ∧ prev_cs.sum = m_last ∧
        ∀ x ∈ prev_cs, ∀ y ∈ F, x ≤ y.1) := by
  induction h with
  | refl G =>
    refine ⟨[], rfl, .nil, by simp, fun k hk ↦ ?_, Or.inl rfl⟩
    obtain rfl : k = 0 := by omega
    exact ⟨G, .refl G, by simp⟩
  | @step _ G₁ F₂ F₃ h12 h23 ih =>
    obtain ⟨ms, hlen, hpair, hsum, hpref, hinv⟩ := ih hF₀_nn hF₀_tw
    have hF₂_nn := weightedHuffmanSteps_nonneg hF₀_nn h12
    have hF₂_tw := weightedHuffmanSteps_totalWeight hF₀_tw h12
    have h23_orig := h23; rcases h23 with ⟨cs, R, hcs, hF₂, hmin, hF₃⟩
    set m_new : ℝ := (cs.map Prod.fst).sum
    have hm_ge : ∀ x ∈ ms, x ≤ m_new := by
      rcases hinv with rfl | ⟨_, m_last, prev_cs, rfl, hplen, hpsum, hprev⟩
      · intro x hx; rw [List.length_eq_zero_iff.mp hlen] at hx; exact absurd hx List.not_mem_nil
      · have hml : m_last ≤ m_new := by
          rw [← hpsum]; exact list_sum_le_sum_of_forall_le
            (by rw [← List.length_pos_iff_ne_nil, hplen]; omega) (by simp [hplen, hcs])
            fun x hx y hy ↦ by
              rcases List.mem_map.mp hy with ⟨c, hc, rfl⟩
              exact hprev x hx c (hF₂.symm.subset (List.mem_append_left R hc))
        intro x hx; rcases List.mem_append.mp hx with hx_init | hx_last
        · exact ((List.pairwise_append.mp hpair).2.2 x hx_init m_last (by simp)).trans hml
        · rw [List.mem_singleton.mp hx_last]; exact hml
    have hiw : (F₃.map fun p ↦ p.2.internalWeights).sum =
        m_new ::ₘ (F₂.map fun p ↦ p.2.internalWeights).sum := by
      have hw : (WeightedTopology.ofChildList (cs.map Prod.snd) (by simpa using hcs)).totalWeight =
          m_new := by
        rw [WeightedTopology.totalWeight_ofChildList, List.map_map]
        exact congrArg List.sum (List.map_congr_left fun c hc ↦
          (hF₂_tw c (hF₂.symm.subset (List.mem_append_left R hc))).symm)
      rw [(hF₃.map fun p ↦ p.2.internalWeights).sum_eq, List.map_cons, List.sum_cons,
        WeightedTopology.internalWeights_ofChildList, hw, List.map_map,
        (hF₂.map fun p ↦ p.2.internalWeights).sum_eq, List.map_append, List.sum_append]
      exact Multiset.cons_add _ _ _
    have hsum' : ((ms ++ [m_new] : List ℝ) : Multiset ℝ) +
        (G₁.map fun p ↦ p.2.internalWeights).sum =
        (F₃.map fun p ↦ p.2.internalWeights).sum := by
      have hcoe : ((ms ++ [m_new] : List ℝ) : Multiset ℝ) = m_new ::ₘ (ms : Multiset ℝ) :=
        Multiset.coe_eq_coe.mpr (List.perm_append_singleton m_new ms)
      rw [hcoe, Multiset.cons_add, hsum, hiw]
    have hprev_new : ∀ x ∈ cs.map Prod.fst, ∀ y ∈ F₃, x ≤ y.1 := fun x hx y hy ↦ by
      rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
      rcases List.mem_cons.mp (hF₃.subset hy) with rfl | hyR
      · exact List.single_le_sum (fun z hz ↦ by
          rcases List.mem_map.mp hz with ⟨a, ha, rfl⟩
          exact hF₂_nn a (hF₂.symm.subset (List.mem_append_left R ha)))
          c.1 (List.mem_map.mpr ⟨c, hc, rfl⟩)
      · exact hmin c hc y hyR
    refine ⟨ms ++ [m_new], by simp [hlen], List.pairwise_append.mpr ⟨hpair,
      List.pairwise_singleton _ _, fun x hx y hy ↦ by
        rw [List.mem_singleton.mp hy]; exact hm_ge x hx⟩,
      hsum', fun k hk ↦ ?_, Or.inr ⟨ms, m_new, cs.map Prod.fst, rfl, by simp [hcs], rfl, hprev_new⟩⟩
    rcases Nat.le_or_eq_of_le_succ hk with hk_le | rfl
    · obtain ⟨F_k, hFk_steps, hFk_sum⟩ := hpref k hk_le
      exact ⟨F_k, hFk_steps, by rwa [List.take_append_of_le_length (by omega)]⟩
    · exact ⟨F₃, .step h12 h23_orig, by rwa [List.take_of_length_le (by simp [hlen])]⟩

/-- Any `k`-prefix of a weighted $H$-tree weight sequence equals the internal-weight sum after
`k` steps. -/
theorem weightedHuffmanSteps_split_weightSeq {r w k : ℕ} {c : List ℝ}
    {W : WeightedTopology r} (hr : 1 ≤ r) (hc : ∀ x ∈ c, 0 ≤ x) (hk : k ≤ w)
    (hsteps : WeightedHuffmanSteps r w (weightedLeafForest r c) [(c.sum, W)]) :
    ∃ F_k : List (ℝ × WeightedTopology r), WeightedHuffmanSteps r k (weightedLeafForest r c) F_k ∧
      (W.weightSeq.take k).sum = (F_k.map fun p ↦ p.2.internalWeights.sum).sum := by
  have hF₀_nn : ∀ x ∈ weightedLeafForest r c, 0 ≤ x.1 := fun x hx ↦ by
    rw [weightedLeafForest_def, List.mem_map] at hx; rcases hx with ⟨a, ha, rfl⟩; exact hc a ha
  have hF₀_tw : ∀ x ∈ weightedLeafForest r c, x.1 = x.2.totalWeight := fun x hx ↦ by
    rw [weightedLeafForest_def, List.mem_map] at hx; rcases hx with ⟨a, _, rfl⟩; simp
  have hF₀_iw : ((weightedLeafForest r c).map fun p ↦ p.2.internalWeights).sum = 0 := by
    have : ((weightedLeafForest r c).map fun p ↦ p.2.internalWeights) =
        List.replicate c.length 0 := by
      rw [weightedLeafForest_def, List.map_map]; simp [Function.comp_def]
    rw [this]; simp
  obtain ⟨ms, _, hpair, hsum, hpref, _⟩ :=
    weightedHuffmanSteps_sorted_invariant hr hF₀_nn hF₀_tw hsteps
  rw [hF₀_iw, add_zero, List.map_singleton, List.sum_singleton] at hsum
  have hW_seq : W.weightSeq = ms :=
    (W.weightSeq_eq_sortReal_of_coe hsum).trans (sortReal_eq_self hpair)
  obtain ⟨F_k, hFk_steps, hFk_sum⟩ := hpref k hk
  rw [hF₀_iw, add_zero] at hFk_sum
  refine ⟨F_k, hFk_steps, ?_⟩
  have hsum_eq := congrArg Multiset.sum hFk_sum
  rw [Multiset.sum_coe, ← hW_seq] at hsum_eq; rw [hsum_eq]
  clear hFk_sum hsum_eq hFk_steps hsteps hpair hsum hpref hW_seq
  induction F_k with | nil => simp | cons _ _ ih => simp [ih]


end Papers.arxiv_2602_07426
