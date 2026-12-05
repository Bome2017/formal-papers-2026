module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hexuan Liu, "Trident Tableaux for
   Tree-Child Networks with One Reticulation Node: A Bijection with Two-Wall Tableaux",
   arXiv:2609.28892, https://arxiv.org/abs/2609.28892v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_28892.NetworkDefs

import Mathlib.Data.Fintype.Card

/-!
# Rigidity of Tree-Child Networks and Free-Edge Choice Classes

Formalizes rigidity of tree-child network isomorphisms (`NetworkIso.eq_of_isTreeChild`),
functorial transport on subdivided networks (`NetworkIso.subdivideIso`), and the isomorphism
classes `OneRetTreeChildChoiceClass m` of pairs `(N, ch)` from Section 2.1 and Section 5
(`arxiv.tex` §2.1, §5) of Hexuan Liu, *Trident Tableaux for Tree-Child Networks with One
Reticulation Node: A Bijection with Two-Wall Tableaux* (`arXiv:2609.28892v1`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2609_28892.NetworkIso.eq_of_isTreeChild`,
  `Papers.arxiv_2609_28892.NetworkIso.subsingleton_of_isTreeChild`
- `Papers.arxiv_2609_28892.NetworkIso.subdivideIso`
- `Papers.arxiv_2609_28892.OneRetTreeChildChoice`,
  `Papers.arxiv_2609_28892.networkChoiceSetoid`,
  `Papers.arxiv_2609_28892.OneRetTreeChildChoiceClass`
- `Papers.arxiv_2609_28892.card_oneRetTreeChildChoiceClass`,
  `Papers.arxiv_2609_28892.card_oneRetTreeChildChoiceClass_hasTrident`
- `Papers.arxiv_2609_28892.tcCount_eq_zero_of_lt_two`,
  `Papers.arxiv_2609_28892.trCount_eq_zero_of_lt_three`

## Source correspondence

- `arxiv.tex` §1, §2.1, and §5:
  rigidity of tree-child networks, `(N, ch)` quotient classes, and `2^(m - 2)` fiber cardinalities.

## Formalization Notes

None.
-/

public section

open Finset Function

namespace Papers.arxiv_2609_28892

/-! ### Section 1: Rigidity of tree-child networks and `(N, ch)` quotient classes -/

section RigidityAndChoices
universe u u₁ u₂ u₃ v
variable {V : Type u} {V₁ : Type u₁} {V₂ : Type u₂} {V₃ : Type u₃} {L : Type v}
variable [Fintype V] [Fintype V₁] [Fintype V₂] [Fintype V₃] [Fintype L]

/-- Every non-root, non-reticulation vertex in a binary phylogenetic network has indegree `1`. -/
theorem BinaryPhylogeneticNetwork.inDegree_eq_one_of_ne_root_of_not_isRetNode
    (N : BinaryPhylogeneticNetwork V L) {w : V} (hr : w ≠ N.root) (hret : ¬ N.IsRetNode w) :
    N.digraph.inDegree w = 1 := by
  rcases N.vertex_cases w with rfl | hl | ht | hw
  exacts [(hr rfl).elim, hl.inDegree_eq_one, ht.inDegree_eq, (hret hw).elim]

/-- No vertex has a directed edge into the root of a binary phylogenetic network. -/
theorem BinaryPhylogeneticNetwork.not_adj_root (N : BinaryPhylogeneticNetwork V L) (u : V) :
    ¬ N.digraph.Adj u N.root :=
  (Digraph.isSource_iff_inDegree_eq_zero.mpr N.root_inDeg).not_adj u

/-- Every non-reticulation vertex has at most one parent in a binary phylogenetic network. -/
theorem BinaryPhylogeneticNetwork.eq_of_adj_of_not_isRetNode (N : BinaryPhylogeneticNetwork V L)
    {u₁ u₂ w : V} (hw : ¬ N.IsRetNode w) (h₁ : N.digraph.Adj u₁ w) (h₂ : N.digraph.Adj u₂ w) :
    u₁ = u₂ := by
  classical
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp ((N.digraph.inDegree_eq_card_filter w).symm.trans
    (N.inDegree_eq_one_of_ne_root_of_not_isRetNode (fun h ↦ N.not_adj_root u₁ (h ▸ h₁)) hw))
  have hm₁ := hx ▸ (mem_filter (p := fun u ↦ N.digraph.Adj u w)).mpr ⟨mem_univ u₁, h₁⟩
  have hm₂ := hx ▸ (mem_filter (p := fun u ↦ N.digraph.Adj u w)).mpr ⟨mem_univ u₂, h₂⟩
  exact (mem_singleton.mp hm₁).trans (mem_singleton.mp hm₂).symm

/-- Rigidity of tree-child networks: any two isomorphisms out of a tree-child network are equal. -/
theorem NetworkIso.eq_of_isTreeChild {N₁ : BinaryPhylogeneticNetwork V₁ L}
    {N₂ : BinaryPhylogeneticNetwork V₂ L} (hTC : N₁.IsTreeChild) (e₁ e₂ : NetworkIso N₁ N₂) :
    e₁ = e₂ := by
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp N₁.acyclic
  suffices ∀ k : ℕ, ∀ u : V₁, Fintype.card V₁ - (σ u).val = k → e₁ u = e₂ u by
    ext u; exact this _ u rfl
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u hk; by_cases hl : N₁.IsLeaf u
    · obtain ⟨l, rfl⟩ := N₁.isLeaf_iff_exists_leafLabel.mp hl
      exact (e₁.map_leaf l).trans (e₂.map_leaf l).symm
    · obtain ⟨w, huw, hnret⟩ := N₁.isTreeChild_iff.mp hTC u hl
      have hlt := hσ huw; have hw_lt := (σ w).isLt
      have heqw : e₁ w = e₂ w := ih (Fintype.card V₁ - (σ w).val) (by omega) w rfl
      exact N₂.eq_of_adj_of_not_isRetNode (fun h ↦ hnret ((e₁.isRetNode_iff w).mp h))
        ((e₁.map_adj_iff u w).mpr huw) (heqw ▸ (e₂.map_adj_iff u w).mpr huw)

/-- The type of network isomorphisms out of a tree-child network is a `Subsingleton`. -/
theorem NetworkIso.subsingleton_of_isTreeChild {N₁ : BinaryPhylogeneticNetwork V₁ L}
    {N₂ : BinaryPhylogeneticNetwork V₂ L} (hTC : N₁.IsTreeChild) :
    Subsingleton (NetworkIso N₁ N₂) := ⟨NetworkIso.eq_of_isTreeChild hTC⟩

/-- `freeEdgeChoiceEquiv` of `NetworkIso.refl` is `Equiv.refl`. -/
@[simp] theorem NetworkIso.freeEdgeChoiceEquiv_refl (N : BinaryPhylogeneticNetwork V L) :
    (NetworkIso.refl N).freeEdgeChoiceEquiv = Equiv.refl (FreeEdgeChoice N) := by
  ext ch u; simp only [NetworkIso.freeEdgeChoiceEquiv_apply, Equiv.refl_apply,
    NetworkIso.refl_apply]
  exact congrArg (fun x ↦ (ch x).1)
    (Subtype.ext (by simpa using (NetworkIso.refl N).symm_apply_apply u.1))
/-- `freeEdgeChoiceEquiv` commutes with `.symm`. -/
@[simp] theorem NetworkIso.freeEdgeChoiceEquiv_symm {N₁ : BinaryPhylogeneticNetwork V₁ L}
    {N₂ : BinaryPhylogeneticNetwork V₂ L} (e : NetworkIso N₁ N₂) :
    e.symm.freeEdgeChoiceEquiv = e.freeEdgeChoiceEquiv.symm := by
  ext ch u; simp only [NetworkIso.freeEdgeChoiceEquiv_apply,
    NetworkIso.freeEdgeChoiceEquiv_symm_apply]
  refine congrArg (fun x ↦ e.symm (ch x).1) (Subtype.ext ?_)
  have h := e.symm.symm_apply_apply (e u.1); rw [e.symm_apply_apply] at h; exact h
/-- `freeEdgeChoiceEquiv` respects composition of network isomorphisms. -/
@[simp] theorem NetworkIso.freeEdgeChoiceEquiv_trans {N₁ : BinaryPhylogeneticNetwork V₁ L}
    {N₂ : BinaryPhylogeneticNetwork V₂ L} {N₃ : BinaryPhylogeneticNetwork V₃ L}
    (e₁ : NetworkIso N₁ N₂) (e₂ : NetworkIso N₂ N₃) :
    (e₁.trans e₂).freeEdgeChoiceEquiv =
      e₁.freeEdgeChoiceEquiv.trans e₂.freeEdgeChoiceEquiv := by
  ext ch u; simp only [NetworkIso.freeEdgeChoiceEquiv_apply, Equiv.trans_apply,
    NetworkIso.trans_apply]
  exact congrArg (fun x ↦ e₂ (e₁ (ch x).1))
    (Subtype.ext (by simpa using (e₁.trans e₂).symm_apply_apply (e₁.symm (e₂.symm u.1))))

/-- Functorial `NetworkIso` between subdivided networks induced by an isomorphism `e`. -/
noncomputable def NetworkIso.subdivideIso {N₁ : BinaryPhylogeneticNetwork V₁ L}
    {N₂ : BinaryPhylogeneticNetwork V₂ L} (e : NetworkIso N₁ N₂) (ch : FreeEdgeChoice N₁) :
    NetworkIso (subdivideNetwork N₁ ch) (subdivideNetwork N₂ (e.freeEdgeChoiceEquiv ch)) where
  toIso :=
    { toEquiv := Equiv.sumCongr e.toIso.toEquiv (Equiv.prodCongr e.freeTreeEquiv (Equiv.refl Bool))
      map_rel_iff' := by
        rintro (v | ⟨u, _ | _⟩) (w | ⟨u', _ | _⟩) <;>
          simp only [subdivideNetwork_digraph, Equiv.sumCongr_apply, Equiv.prodCongr_apply,
            Equiv.refl_apply, Sum.map_inl, Sum.map_inr, Prod.map_apply]
        · change (subdivideDigraph N₂ _).Adj (.inl (e v)) (.inl (e w)) ↔ _
          simp [e.map_adj_iff, e.isFreeTreeNode_iff]
        · change (subdivideDigraph N₂ _).Adj (.inl (e v)) (.inr (e.freeTreeEquiv u', false)) ↔ _
          simp [e.toIso.injective.eq_iff]
        · change (subdivideDigraph N₂ _).Adj (.inl (e v)) (.inr (e.freeTreeEquiv u', true)) ↔ _
          simp [e.toIso.injective.eq_iff]
        · change (subdivideDigraph N₂ _).Adj (.inr (e.freeTreeEquiv u, false)) (.inl (e w)) ↔ _
          rw [subdivideDigraph_adj_inr_false_inl, subdivideDigraph_adj_inr_false_inl,
            NetworkIso.freeEdgeChoiceEquiv_apply, e.freeTreeEquiv.symm_apply_apply,
            e.toIso.injective.eq_iff]
        · simp
        · simp [e.freeTreeEquiv.injective.eq_iff]
        · change (subdivideDigraph N₂ _).Adj (.inr (e.freeTreeEquiv u, true)) (.inl (e w)) ↔ _
          have hch : e.freeEdgeChoiceEquiv ch (e.freeTreeEquiv u) = e.outChildEquiv u.1 (ch u) :=
            Subtype.ext (by
              rw [NetworkIso.freeEdgeChoiceEquiv_apply, e.freeTreeEquiv.symm_apply_apply]; rfl)
          rw [subdivideDigraph_adj_inr_true_inl, subdivideDigraph_adj_inr_true_inl, hch,
            e.map_otherFreeChild u (ch u), e.toIso.injective.eq_iff]
        · simp
        · simp }
  map_root := by
    rw [subdivideNetwork_root, subdivideNetwork_root]; exact congrArg Sum.inl e.map_root
  map_leaf l := by
    rw [subdivideNetwork_leafLabel_val, subdivideNetwork_leafLabel_val]
    exact congrArg Sum.inl (e.map_leaf l)
/-- Action of `subdivideIso` on original vertices `.inl v`. -/
@[simp] theorem NetworkIso.subdivideIso_inl {N₁ : BinaryPhylogeneticNetwork V₁ L}
    {N₂ : BinaryPhylogeneticNetwork V₂ L} (e : NetworkIso N₁ N₂) (ch : FreeEdgeChoice N₁)
    (v : V₁) : e.subdivideIso ch (.inl v) = .inl (e v) := by rfl
/-- Action of `subdivideIso` on inserted subdivision vertices `.inr (u, b)`. -/
@[simp] theorem NetworkIso.subdivideIso_inr {N₁ : BinaryPhylogeneticNetwork V₁ L}
    {N₂ : BinaryPhylogeneticNetwork V₂ L} (e : NetworkIso N₁ N₂) (ch : FreeEdgeChoice N₁)
    (u : {u : V₁ // IsFreeTreeNode N₁ u}) (b : Bool) :
    e.subdivideIso ch (.inr (u, b)) = .inr (e.freeTreeEquiv u, b) := by rfl

/-- Pairs `(N, ch)` of a one-reticulation tree-child network and a free-edge choice. -/
abbrev OneRetTreeChildChoice (W : Type*) [Fintype W] (m : ℕ) :=
  Σ N : OneRetTreeChild W m, FreeEdgeChoice N.1
/-- Isomorphism equivalence relation on `OneRetTreeChildChoice W m`. -/
def networkChoiceSetoid (W : Type*) [Fintype W] (m : ℕ) : Setoid (OneRetTreeChildChoice W m) where
  r p₁ p₂ := ∃ e : NetworkIso p₁.1.1 p₂.1.1, e.freeEdgeChoiceEquiv p₁.2 = p₂.2
  iseqv := ⟨fun p ↦ ⟨NetworkIso.refl p.1.1, by simp⟩,
    fun ⟨e, he⟩ ↦ ⟨e.symm, by simp [← he]⟩,
    fun ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ ↦ ⟨e₁.trans e₂, by simp [h₁, h₂]⟩⟩
/-- Relation characterization for `networkChoiceSetoid`. -/
@[simp] theorem networkChoiceSetoid_r_iff {m : ℕ} (p₁ p₂ : OneRetTreeChildChoice V m) :
    (networkChoiceSetoid V m).r p₁ p₂ ↔
      ∃ e : NetworkIso p₁.1.1 p₂.1.1, e.freeEdgeChoiceEquiv p₁.2 = p₂.2 := by rfl

/-- Isomorphism classes of pairs `(N, ch)` on `m` labelled leaves. -/
def OneRetTreeChildChoiceClass (m : ℕ) : Type :=
  Quotient (networkChoiceSetoid (Fin (2 * m + 2)) m)
/-- Definitional unfolding of `OneRetTreeChildChoiceClass`. -/
lemma oneRetTreeChildChoiceClass_def (m : ℕ) :
    OneRetTreeChildChoiceClass m = Quotient (networkChoiceSetoid (Fin (2 * m + 2)) m) := by rfl

namespace OneRetTreeChildChoiceClass
/-- Quotient projection onto `OneRetTreeChildChoiceClass m`. -/
def mk {m : ℕ} (p : OneRetTreeChildChoice (Fin (2 * m + 2)) m) : OneRetTreeChildChoiceClass m :=
  Quotient.mk (networkChoiceSetoid (Fin (2 * m + 2)) m) p
/-- Existence of a representative on `Fin (2 * m + 2)` for any `(N, ch)` class. -/
theorem exists_rep {m : ℕ} (C : OneRetTreeChildChoiceClass m) :
    ∃ p : OneRetTreeChildChoice (Fin (2 * m + 2)) m, mk p = C := Quotient.exists_rep C
/-- Soundness of `OneRetTreeChildChoiceClass.mk`. -/
theorem sound {m : ℕ} {p₁ p₂ : OneRetTreeChildChoice (Fin (2 * m + 2)) m}
    (h : ∃ e : NetworkIso p₁.1.1 p₂.1.1, e.freeEdgeChoiceEquiv p₁.2 = p₂.2) :
    mk p₁ = mk p₂ := Quotient.sound h
/-- Equality of `(N, ch)` classes holds iff an isomorphism transports one choice to the other. -/
@[simp] theorem eq_iff {m : ℕ} {p₁ p₂ : OneRetTreeChildChoice (Fin (2 * m + 2)) m} :
    mk p₁ = mk p₂ ↔ ∃ e : NetworkIso p₁.1.1 p₂.1.1, e.freeEdgeChoiceEquiv p₁.2 = p₂.2 :=
  Quotient.eq
/-- Lift an isomorphism-invariant function to `OneRetTreeChildChoiceClass m`. -/
def lift {α : Sort*} {m : ℕ} (f : OneRetTreeChildChoice (Fin (2 * m + 2)) m → α)
    (hf : ∀ p₁ p₂, (∃ e : NetworkIso p₁.1.1 p₂.1.1, e.freeEdgeChoiceEquiv p₁.2 = p₂.2) →
      f p₁ = f p₂) : OneRetTreeChildChoiceClass m → α := Quotient.lift f hf
/-- Computation rule for `OneRetTreeChildChoiceClass.lift`. -/
@[simp] theorem lift_mk {α : Sort*} {m : ℕ} (f : OneRetTreeChildChoice (Fin (2 * m + 2)) m → α)
    (hf : ∀ p₁ p₂, (∃ e : NetworkIso p₁.1.1 p₂.1.1, e.freeEdgeChoiceEquiv p₁.2 = p₂.2) →
      f p₁ = f p₂)
    (p : OneRetTreeChildChoice (Fin (2 * m + 2)) m) : lift f hf (mk p) = f p := by rfl
/-- Finite-type structure on `OneRetTreeChildChoiceClass m`. -/
noncomputable instance instFintype (m : ℕ) : Fintype (OneRetTreeChildChoiceClass m) := by
  classical
  have : Finite (OneRetTreeChildChoiceClass m) :=
    oneRetTreeChildChoiceClass_def m ▸ Quotient.finite (networkChoiceSetoid (Fin (2 * m + 2)) m)
  exact Fintype.ofFinite _
/-- Forgetful projection from `(N, ch)` classes to network isomorphism classes. -/
def toNetworkClass {m : ℕ} : OneRetTreeChildChoiceClass m → OneRetTreeChildClass m :=
  lift (fun p ↦ OneRetTreeChildClass.mk p.1) fun _ _ ⟨e, _⟩ ↦ OneRetTreeChildClass.sound ⟨e⟩
/-- `toNetworkClass` on a representative `mk p`. -/
@[simp] theorem toNetworkClass_mk {m : ℕ} (p : OneRetTreeChildChoice (Fin (2 * m + 2)) m) :
    (mk p).toNetworkClass = OneRetTreeChildClass.mk p.1 := by rfl
/-- Fiber of `toNetworkClass` over `mk N`, equivalent to `FreeEdgeChoice N.1`. -/
noncomputable def fiberEquiv {m : ℕ} (N : OneRetTreeChild (Fin (2 * m + 2)) m) :
    {C : OneRetTreeChildChoiceClass m // C.toNetworkClass = OneRetTreeChildClass.mk N} ≃
      FreeEdgeChoice N.1 := by
  refine (Equiv.ofBijective (fun ch : FreeEdgeChoice N.1 ↦ (⟨mk ⟨N, ch⟩, rfl⟩ :
      {C : OneRetTreeChildChoiceClass m // C.toNetworkClass = OneRetTreeChildClass.mk N}))
    ⟨fun ch₁ ch₂ h ↦ ?_, fun ⟨C, hC⟩ ↦ ?_⟩).symm
  · obtain ⟨e, he⟩ := eq_iff.mp (congrArg Subtype.val h)
    simpa [NetworkIso.eq_of_isTreeChild N.2.1 e (NetworkIso.refl N.1)] using he
  · obtain ⟨⟨N', ch'⟩, rfl⟩ := exists_rep C
    obtain ⟨e⟩ := OneRetTreeChildClass.eq_iff.mp hC
    exact ⟨e.freeEdgeChoiceEquiv ch', Subtype.ext (sound ⟨e.symm, by simp⟩)⟩
end OneRetTreeChildChoiceClass

private theorem card_fiber_toNetworkClass {m : ℕ} (K : OneRetTreeChildClass m)
    [inst : Fintype {C : OneRetTreeChildChoiceClass m // C.toNetworkClass = K}] :
    Fintype.card {C : OneRetTreeChildChoiceClass m // C.toNetworkClass = K} = 2 ^ (m - 2) := by
  classical
  rw [Subsingleton.elim inst inferInstance]
  obtain ⟨N, rfl⟩ := OneRetTreeChildClass.exists_rep K
  rw [Fintype.card_congr (OneRetTreeChildChoiceClass.fiberEquiv N),
    card_freeEdgeChoice_oneRetTreeChild N]

/-- Total number of `(N, ch)` classes on `m` leaves equals `2 ^ (m - 2) * tcCount m`. -/
theorem card_oneRetTreeChildChoiceClass {m : ℕ} :
    Fintype.card (OneRetTreeChildChoiceClass m) = 2 ^ (m - 2) * tcCount m := by
  classical
  rw [Fintype.card_congr (Equiv.sigmaFiberEquiv OneRetTreeChildChoiceClass.toNetworkClass).symm,
    Fintype.card_sigma, Finset.sum_congr rfl (fun K _ ↦ card_fiber_toNetworkClass K),
    Finset.sum_const, Finset.card_univ, smul_eq_mul, ← tcCount_def, Nat.mul_comm]

/-- Number of trident `(N, ch)` classes on `m` leaves equals `2 ^ (m - 2) * trCount m`. -/
theorem card_oneRetTreeChildChoiceClass_hasTrident {m : ℕ} :
    Fintype.card {C : OneRetTreeChildChoiceClass m // HasTridentClass C.toNetworkClass} =
      2 ^ (m - 2) * trCount m := by
  classical
  let proj : {C : OneRetTreeChildChoiceClass m // HasTridentClass C.toNetworkClass} →
      {K : OneRetTreeChildClass m // HasTridentClass K} := fun C ↦ ⟨C.1.toNetworkClass, C.2⟩
  have hfib : ∀ K : {K : OneRetTreeChildClass m // HasTridentClass K},
      Fintype.card {x // proj x = K} = 2 ^ (m - 2) := fun ⟨K, hK⟩ ↦
    (Fintype.card_congr ⟨fun x ↦ ⟨x.1.1, congrArg Subtype.val x.2⟩,
      fun y ↦ ⟨⟨y.1, y.2.symm ▸ hK⟩, Subtype.ext y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩).trans
      (card_fiber_toNetworkClass K)
  rw [Fintype.card_congr (Equiv.sigmaFiberEquiv proj).symm, Fintype.card_sigma,
    Finset.sum_congr rfl (fun K _ ↦ hfib K),
    Finset.sum_const, Finset.card_univ, smul_eq_mul, ← trCount_def, Nat.mul_comm]

/-- There are no one-reticulation tree-child networks with fewer than `2` leaves. -/
theorem tcCount_eq_zero_of_lt_two {m : ℕ} (hm : m < 2) : tcCount m = 0 := by
  have : IsEmpty (OneRetTreeChildClass m) :=
    ⟨OneRetTreeChildClass.ind fun N ↦ absurd (oneRetTreeChild_two_le_leaves N) (by omega)⟩
  rw [tcCount_def]; exact Fintype.card_eq_zero

/-- Any network containing a trident has at least `3` leaves, so `trCount m = 0` for `m < 3`. -/
theorem trCount_eq_zero_of_lt_three {m : ℕ} (hm : m < 3) : trCount m = 0 := by
  have : IsEmpty {C : OneRetTreeChildClass m // HasTridentClass C} := by
    refine ⟨fun ⟨C, hC⟩ ↦ ?_⟩
    obtain ⟨N, rfl⟩ := OneRetTreeChildClass.exists_rep C
    rw [hasTridentClass_mk, hasTrident_iff] at hC
    obtain ⟨ρ, p₁, p₂, ℓ₀, ℓ₁, ℓ₂, hρ, h0, h1, h2, a0, a1, a2, hne, b1, b2⟩ := hC
    obtain ⟨_, _, h01, h02, h12⟩ := HasTrident.distinct_vertices hρ h0 h1 h2 a0 a1 a2 hne b1 b2
    have hsub : ({ℓ₀, ℓ₁, ℓ₂} : Finset (Fin (2 * m + 2))) ⊆ N.1.leafNodes := fun x hx ↦ by
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact N.1.mem_leafNodes_iff.mpr ‹_›
    have hle := Finset.card_le_card hsub
    rw [card_insert_of_notMem (by simp [h01, h02]), card_pair h12,
      N.1.card_leafNodes, Fintype.card_fin] at hle; omega
  rw [trCount_def]; exact Fintype.card_eq_zero

end RigidityAndChoices

end Papers.arxiv_2609_28892
