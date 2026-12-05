module

/- Source paper attribution (adapted work):
Title: The Cayley graph of a quandle
Authors: David Dolžan, Bogdana Oliynyk
Source: arXiv:2604.17011 (v1), https://arxiv.org/abs/2604.17011
Copyright: Copyright (c) 2026 David Dolžan, Bogdana Oliynyk
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2604_17011.Defs

/-!
# Cayley Digraphs of Additive Alexander Quandles

This module characterizes the right Cayley digraphs `cayleyDigraph (Quandle.AddAlexander G t)` of
additive Alexander quandles over abelian groups `G` (`arXiv:2604.17011v1`, Section 3:
Theorem 3.5, Corollary 3.6, and Example 3.7).

## Main declarations

- `Papers.arxiv_2604_17011.idSubAutRange`, `idSubAutRange_def`, `mem_idSubAutRange_iff`: the
  additive subgroup `(id - t)(G)` for `t : AddAut G`.
- `cayleyDigraph_addAlexander_adj_iff`, `isSymmetric_cayleyDigraph_addAlexander`,
  `toSCC_cayleyDigraph_addAlexander_eq_iff`, `toWCC_cayleyDigraph_addAlexander_eq_iff`,
  `carrier_toSCC_cayleyDigraph_addAlexander`, `carrier_toWCC_cayleyDigraph_addAlexander`,
  `isReflexiveCompleteOn_scc_cayleyDigraph_addAlexander`,
  `isCompleteDirected_induce_scc_cayleyDigraph_addAlexander`,
  `isCompleteDirected_induce_wcc_cayleyDigraph_addAlexander`, `sccEquivQuotientAddAlexander`,
  `wccEquivQuotientAddAlexander`: coset characterization of arcs, strongly connected components,
  and weakly connected components of `cayleyDigraph (Quandle.AddAlexander G t)` for arbitrary
  abelian groups `G`.
- `card_scc_cayleyDigraph_addAlexander`, `card_wcc_cayleyDigraph_addAlexander`,
  `card_carrier_scc_cayleyDigraph_addAlexander`, `card_carrier_wcc_cayleyDigraph_addAlexander`,
  `nonempty_iso_top_induce_scc_cayleyDigraph_addAlexander`,
  `nonempty_iso_top_induce_wcc_cayleyDigraph_addAlexander`,
  `nonempty_iso_disjointUnion_cayleyDigraph_addAlexander`: cardinality and disjoint-union
  complete-component decomposition for finite abelian groups `G`.
- `nonempty_iso_cayleyDigraph_addAlexander_iff`: isomorphism criterion
  `Γ_{A_{t₁}(G)} ≃ Γ_{A_{t₂}(G)} ↔ |im(id - t₁)| = |im(id - t₂)|` for finite abelian `G`.
- `ex37Aut₁`, `ex37Aut₂`, `ex37_idSubAutRange_aut1`, `ex37_idSubAutRange_aut2`,
  `ex37_card_idSubAutRange`, `ex37_isEmpty_addEquiv_idSubAutRange`,
  `ex37_nonempty_cayleyDigraph_iso`, `ex37_aut1_sq_ne_one`, `ex37_aut1_pow_four_eq_one`,
  `ex37_aut2_sq_eq_one`, `ex37_addAlexander_aut2_isInvolutory`,
  `ex37_addAlexander_aut1_not_isInvolutory`, `ex37_isEmpty_shelfEquiv`: explicit
  `ZMod 4 × ZMod 4` counterexample and erratum witness.

## Source correspondence

Anchored to `main.tex` (`arXiv:2604.17011v1`, Section 3):
- Theorem 3.5: `cayleyDigraph_addAlexander_adj_iff`,
  `isSymmetric_cayleyDigraph_addAlexander`, `toSCC_cayleyDigraph_addAlexander_eq_iff`,
  `toWCC_cayleyDigraph_addAlexander_eq_iff`, `carrier_toSCC_cayleyDigraph_addAlexander`,
  `carrier_toWCC_cayleyDigraph_addAlexander`,
  `isReflexiveCompleteOn_scc_cayleyDigraph_addAlexander`,
  `isCompleteDirected_induce_scc_cayleyDigraph_addAlexander`,
  `isCompleteDirected_induce_wcc_cayleyDigraph_addAlexander`, `sccEquivQuotientAddAlexander`,
  `wccEquivQuotientAddAlexander`, `card_scc_cayleyDigraph_addAlexander`,
  `card_wcc_cayleyDigraph_addAlexander`, `card_carrier_scc_cayleyDigraph_addAlexander`,
  `card_carrier_wcc_cayleyDigraph_addAlexander`,
  `nonempty_iso_top_induce_scc_cayleyDigraph_addAlexander`,
  `nonempty_iso_top_induce_wcc_cayleyDigraph_addAlexander`,
  `nonempty_iso_disjointUnion_cayleyDigraph_addAlexander`.
- Corollary 3.6: `nonempty_iso_cayleyDigraph_addAlexander_iff`.
- Example 3.7: `ex37Aut₁`, `ex37Aut₂`, `ex37_idSubAutRange_aut1`, `ex37_idSubAutRange_aut2`,
  `ex37_card_idSubAutRange`, `ex37_isEmpty_addEquiv_idSubAutRange`,
  `ex37_nonempty_cayleyDigraph_iso`, `ex37_isEmpty_shelfEquiv`.

## Formalization Notes

In `main.tex` (`arXiv:2604.17011v1`), Example 3.7 (line 446)
claims that the two Alexander quandles on `\mathbb{Z}_4 \times \mathbb{Z}_4` are nonisomorphic
"since `t_1^2 = \mathrm{id}` and `t_2^2 \neq \mathrm{id}`". In fact, `t_1^2` and `t_2^2` are
swapped: `t_1(x, y) = (y, 3x + 2y)` satisfies `t_1^2 \neq \mathrm{id}` (and `t_1^4 = \mathrm{id}`),
whereas `t_2(x, y) = (x + 2y, 2x + y)` satisfies `t_2^2 = \mathrm{id}`. Hence `A_{t_2}(G)` is
involutory while `A_{t_1}(G)` is not, which nonetheless establishes that `A_{t_1}(G)` and
`A_{t_2}(G)` are nonisomorphic quandles (`ex37_aut1_sq_ne_one`, `ex37_aut1_pow_four_eq_one`,
`ex37_aut2_sq_eq_one`, `ex37_addAlexander_aut2_isInvolutory`,
`ex37_addAlexander_aut1_not_isInvolutory`, `ex37_isEmpty_shelfEquiv`).
-/

@[expose] public section

open scoped Pointwise Quandles Papers.arxiv_2604_17011

namespace Papers.arxiv_2604_17011

/-! ### Subgroup `im(id - t)` and Coset Structure of `AddAlexander` Cayley Digraphs -/

section AlexanderStructure

/-- The additive subgroup `(id - t)(G)` of an abelian group `G` associated to `t : AddAut G`. -/
def idSubAutRange {G : Type*} [AddCommGroup G] (t : AddAut G) : AddSubgroup G :=
  (AddMonoidHom.id G - (t : G →+ G)).range

/-- Definitional unfolding of `idSubAutRange`. -/
theorem idSubAutRange_def {G : Type*} [AddCommGroup G] (t : AddAut G) :
    idSubAutRange t = (AddMonoidHom.id G - (t : G →+ G)).range := rfl

/-- An element `x : G` belongs to `idSubAutRange t` iff `x = d - t d` for some `d : G`. -/
@[simp, grind =] theorem mem_idSubAutRange_iff {G : Type*} [AddCommGroup G]
    {t : AddAut G} {x : G} :
    x ∈ idSubAutRange t ↔ ∃ d : G, d - t d = x :=
  AddMonoidHom.mem_range

/-- In `cayleyDigraph (Quandle.AddAlexander G t)`, there is a directed arc `a → b` iff
`b.val - a.val ∈ idSubAutRange t`. -/
theorem cayleyDigraph_addAlexander_adj_iff {G : Type*} [AddCommGroup G] (t : AddAut G)
    (a b : Quandle.AddAlexander G t) :
    (cayleyDigraph (Quandle.AddAlexander G t)).Adj a b ↔
      b.val - a.val ∈ idSubAutRange t := by
  rw [cayleyDigraph_adj, mem_idSubAutRange_iff]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z.val - a.val, ?_⟩
    have hval : t a.val + (z.val - t z.val) = b.val := by
      simpa only [addAlexander_rightAct, Quandle.AddAlexander.val_ofVal] using
        congrArg Quandle.AddAlexander.val hz
    rw [← hval, map_sub]
    abel
  · rintro ⟨d, hd⟩
    refine ⟨Quandle.AddAlexander.ofVal (a.val + d), Quandle.AddAlexander.ext ?_⟩
    simp only [addAlexander_rightAct, Quandle.AddAlexander.val_ofVal, map_add]
    rw [show t a.val + (a.val + d - (t a.val + t d)) = a.val + (d - t d) by abel, hd,
      add_sub_cancel]

/-- The Cayley digraph `cayleyDigraph (Quandle.AddAlexander G t)` is symmetric for every
automorphism `t : AddAut G` of an abelian group `G`. -/
theorem isSymmetric_cayleyDigraph_addAlexander {G : Type*} [AddCommGroup G] (t : AddAut G) :
    (cayleyDigraph (Quandle.AddAlexander G t)).IsSymmetric := by
  intro a b hab
  rw [cayleyDigraph_addAlexander_adj_iff] at hab ⊢
  simpa only [neg_sub] using (idSubAutRange t).neg_mem hab

/-- Two vertices `a, b` lie in the same strongly connected component of
`cayleyDigraph (Quandle.AddAlexander G t)` iff `b.val - a.val ∈ idSubAutRange t`. -/
theorem toSCC_cayleyDigraph_addAlexander_eq_iff {G : Type*} [AddCommGroup G] (t : AddAut G)
    (a b : Quandle.AddAlexander G t) :
    (cayleyDigraph (Quandle.AddAlexander G t)).toSCC a =
        (cayleyDigraph (Quandle.AddAlexander G t)).toSCC b ↔
      b.val - a.val ∈ idSubAutRange t := by
  rw [Digraph.toSCC_eq_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨.single ((cayleyDigraph_addAlexander_adj_iff t a b).mpr h),
    .single (isSymmetric_cayleyDigraph_addAlexander t
      ((cayleyDigraph_addAlexander_adj_iff t a b).mpr h))⟩⟩
  obtain ⟨hab, -⟩ := h
  induction hab with
  | refl => simpa only [sub_self] using (idSubAutRange t).zero_mem
  | @tail x y _ hxy ih =>
    have hxy' : y.val - x.val ∈ idSubAutRange t :=
      (cayleyDigraph_addAlexander_adj_iff t x y).mp hxy
    simpa only [sub_add_sub_cancel] using (idSubAutRange t).add_mem hxy' ih

/-- Two vertices `a, b` lie in the same weakly connected component of
`cayleyDigraph (Quandle.AddAlexander G t)` iff `b.val - a.val ∈ idSubAutRange t`. -/
theorem toWCC_cayleyDigraph_addAlexander_eq_iff {G : Type*} [AddCommGroup G] (t : AddAut G)
    (a b : Quandle.AddAlexander G t) :
    (cayleyDigraph (Quandle.AddAlexander G t)).toWCC a =
        (cayleyDigraph (Quandle.AddAlexander G t)).toWCC b ↔
      b.val - a.val ∈ idSubAutRange t :=
  (isSymmetric_toWCC_eq_iff_toSCC_eq (isSymmetric_cayleyDigraph_addAlexander t)).trans
    (toSCC_cayleyDigraph_addAlexander_eq_iff t a b)

/-- The carrier of the strongly connected component of `a` in
`cayleyDigraph (Quandle.AddAlexander G t)` is the preimage under `.val` of the left coset
`a.val +ᵥ (idSubAutRange t : Set G)`. -/
theorem carrier_toSCC_cayleyDigraph_addAlexander {G : Type*} [AddCommGroup G] (t : AddAut G)
    (a : Quandle.AddAlexander G t) :
    ((cayleyDigraph (Quandle.AddAlexander G t)).toSCC a).carrier =
      Quandle.AddAlexander.val ⁻¹' (a.val +ᵥ (idSubAutRange t : Set G)) := by
  ext b
  rw [Digraph.SCC.mem_carrier, Set.mem_preimage, mem_leftAddCoset_iff, SetLike.mem_coe,
    neg_add_eq_sub, eq_comm, toSCC_cayleyDigraph_addAlexander_eq_iff]

/-- The carrier of the weakly connected component of `a` in
`cayleyDigraph (Quandle.AddAlexander G t)` is the preimage under `.val` of the left coset
`a.val +ᵥ (idSubAutRange t : Set G)`. -/
theorem carrier_toWCC_cayleyDigraph_addAlexander {G : Type*} [AddCommGroup G] (t : AddAut G)
    (a : Quandle.AddAlexander G t) :
    ((cayleyDigraph (Quandle.AddAlexander G t)).toWCC a).carrier =
      Quandle.AddAlexander.val ⁻¹' (a.val +ᵥ (idSubAutRange t : Set G)) := by
  rw [isSymmetric_carrier_toWCC_eq (isSymmetric_cayleyDigraph_addAlexander t),
    carrier_toSCC_cayleyDigraph_addAlexander]

/-- Every strongly connected component of `cayleyDigraph (Quandle.AddAlexander G t)` is
reflexively complete on its carrier. -/
theorem isReflexiveCompleteOn_scc_cayleyDigraph_addAlexander {G : Type*} [AddCommGroup G]
    (t : AddAut G) (C : (cayleyDigraph (Quandle.AddAlexander G t)).SCC) :
    (cayleyDigraph (Quandle.AddAlexander G t)).IsReflexiveCompleteOn C.carrier := by
  rw [Digraph.isReflexiveCompleteOn_iff]
  intro u hu v hv
  rw [cayleyDigraph_addAlexander_adj_iff, ← toSCC_cayleyDigraph_addAlexander_eq_iff]
  exact (Digraph.SCC.mem_carrier.mp hu).trans (Digraph.SCC.mem_carrier.mp hv).symm

/-- The induced subdigraph of `cayleyDigraph (Quandle.AddAlexander G t)` on each strongly
connected component carrier is complete in the looped directed sense (`= ⊤`). -/
theorem isCompleteDirected_induce_scc_cayleyDigraph_addAlexander {G : Type*} [AddCommGroup G]
    (t : AddAut G) (C : (cayleyDigraph (Quandle.AddAlexander G t)).SCC) :
    IsCompleteDirected ((cayleyDigraph (Quandle.AddAlexander G t)).induce C.carrier) :=
  isCompleteDirected_induce_iff.mpr (isReflexiveCompleteOn_scc_cayleyDigraph_addAlexander t C)

/-- The induced subdigraph of `cayleyDigraph (Quandle.AddAlexander G t)` on each weakly
connected component carrier is complete in the looped directed sense (`= ⊤`). -/
theorem isCompleteDirected_induce_wcc_cayleyDigraph_addAlexander {G : Type*} [AddCommGroup G]
    (t : AddAut G) (W : (cayleyDigraph (Quandle.AddAlexander G t)).WCC) :
    IsCompleteDirected ((cayleyDigraph (Quandle.AddAlexander G t)).induce W.carrier) := by
  obtain ⟨a, rfl⟩ := (cayleyDigraph (Quandle.AddAlexander G t)).toWCC_surjective W
  rw [isSymmetric_carrier_toWCC_eq (isSymmetric_cayleyDigraph_addAlexander t)]
  exact isCompleteDirected_induce_scc_cayleyDigraph_addAlexander t _

/-- Canonical bijection between the strongly connected components of
`cayleyDigraph (Quandle.AddAlexander G t)` and the quotient group `G ⧸ idSubAutRange t`. -/
def sccEquivQuotientAddAlexander {G : Type*} [AddCommGroup G] (t : AddAut G) :
    (cayleyDigraph (Quandle.AddAlexander G t)).SCC ≃ G ⧸ idSubAutRange t where
  toFun C := Quotient.liftOn C (fun a : Quandle.AddAlexander G t ↦ (a.val : G ⧸ idSubAutRange t))
    fun a b h ↦ QuotientAddGroup.eq.mpr <| by
      rw [neg_add_eq_sub, ← toSCC_cayleyDigraph_addAlexander_eq_iff]
      exact Digraph.toSCC_eq_iff.mpr ⟨Digraph.nonempty_arrowWalk_iff_reflTransGen.mp h.1,
        Digraph.nonempty_arrowWalk_iff_reflTransGen.mp h.2⟩
  invFun q := Quotient.liftOn' q
    (fun g : G ↦ (cayleyDigraph (Quandle.AddAlexander G t)).toSCC (Quandle.AddAlexander.ofVal g))
    fun g₁ g₂ h ↦ by
      rw [toSCC_cayleyDigraph_addAlexander_eq_iff]
      simpa only [Quandle.AddAlexander.val_ofVal, neg_add_eq_sub] using
        QuotientAddGroup.leftRel_apply.mp h
  left_inv C := by
    obtain ⟨a, rfl⟩ := (cayleyDigraph (Quandle.AddAlexander G t)).toSCC_surjective C
    rfl
  right_inv q := by
    induction q using QuotientAddGroup.induction_on with
    | H g => rfl

/-- Evaluation of `sccEquivQuotientAddAlexander` on `toSCC a`. -/
@[simp, grind =] theorem sccEquivQuotientAddAlexander_toSCC {G : Type*} [AddCommGroup G]
    (t : AddAut G) (a : Quandle.AddAlexander G t) :
    sccEquivQuotientAddAlexander t ((cayleyDigraph (Quandle.AddAlexander G t)).toSCC a) =
      (a.val : G ⧸ idSubAutRange t) := rfl

/-- Evaluation of `(sccEquivQuotientAddAlexander t).symm` on `mk g`. -/
@[simp, grind =] theorem sccEquivQuotientAddAlexander_symm_mk {G : Type*} [AddCommGroup G]
    (t : AddAut G) (g : G) :
    (sccEquivQuotientAddAlexander t).symm (g : G ⧸ idSubAutRange t) =
      (cayleyDigraph (Quandle.AddAlexander G t)).toSCC (Quandle.AddAlexander.ofVal g) := rfl

/-- Canonical bijection between the weakly connected components of
`cayleyDigraph (Quandle.AddAlexander G t)` and the quotient group `G ⧸ idSubAutRange t`. -/
def wccEquivQuotientAddAlexander {G : Type*} [AddCommGroup G] (t : AddAut G) :
    (cayleyDigraph (Quandle.AddAlexander G t)).WCC ≃ G ⧸ idSubAutRange t :=
  (sccEquivWCCOfIsSymmetric (isSymmetric_cayleyDigraph_addAlexander t)).symm.trans
    (sccEquivQuotientAddAlexander t)

/-- Evaluation of `wccEquivQuotientAddAlexander` on `toWCC a`. -/
@[simp, grind =] theorem wccEquivQuotientAddAlexander_toWCC {G : Type*} [AddCommGroup G]
    (t : AddAut G) (a : Quandle.AddAlexander G t) :
    wccEquivQuotientAddAlexander t ((cayleyDigraph (Quandle.AddAlexander G t)).toWCC a) =
      (a.val : G ⧸ idSubAutRange t) := by
  simp only [wccEquivQuotientAddAlexander, Equiv.trans_apply,
    sccEquivWCCOfIsSymmetric_symm_toWCC, sccEquivQuotientAddAlexander_toSCC]

/-- Evaluation of `(wccEquivQuotientAddAlexander t).symm` on `mk g`. -/
@[simp, grind =] theorem wccEquivQuotientAddAlexander_symm_mk {G : Type*} [AddCommGroup G]
    (t : AddAut G) (g : G) :
    (wccEquivQuotientAddAlexander t).symm (g : G ⧸ idSubAutRange t) =
      (cayleyDigraph (Quandle.AddAlexander G t)).toWCC (Quandle.AddAlexander.ofVal g) := by
  simp only [wccEquivQuotientAddAlexander, Equiv.symm_trans_apply, Equiv.symm_symm,
    sccEquivQuotientAddAlexander_symm_mk, sccEquivWCCOfIsSymmetric_toSCC]

/-- Canonical bijection between the carrier of `(cayleyDigraph (Quandle.AddAlexander G t)).toSCC a`
and the subgroup `idSubAutRange t`. -/
def toSCCCarrierEquivIdSubAutRange {G : Type*} [AddCommGroup G] (t : AddAut G)
    (a : Quandle.AddAlexander G t) :
    ((cayleyDigraph (Quandle.AddAlexander G t)).toSCC a).carrier ≃ idSubAutRange t where
  toFun x := ⟨x.1.val - a.val, (toSCC_cayleyDigraph_addAlexander_eq_iff t a x.1).mp
    (Digraph.SCC.mem_carrier.mp x.2).symm⟩
  invFun y := ⟨Quandle.AddAlexander.ofVal (a.val + y.1),
    Digraph.SCC.mem_carrier.mpr ((toSCC_cayleyDigraph_addAlexander_eq_iff t a _).mpr (by
      simpa only [Quandle.AddAlexander.val_ofVal, add_sub_cancel_left] using y.2)).symm⟩
  left_inv x := Subtype.ext (Quandle.AddAlexander.ext (add_sub_cancel a.val x.1.val))
  right_inv y := Subtype.ext (add_sub_cancel_left a.val y.1)

/-- Forward evaluation of `toSCCCarrierEquivIdSubAutRange`. -/
@[simp, grind =] theorem toSCCCarrierEquivIdSubAutRange_apply {G : Type*} [AddCommGroup G]
    (t : AddAut G) (a : Quandle.AddAlexander G t)
    (x : ((cayleyDigraph (Quandle.AddAlexander G t)).toSCC a).carrier) :
    (toSCCCarrierEquivIdSubAutRange t a x : G) = x.1.val - a.val := rfl

/-- Inverse evaluation of `toSCCCarrierEquivIdSubAutRange`. -/
@[simp, grind =] theorem toSCCCarrierEquivIdSubAutRange_symm_apply {G : Type*} [AddCommGroup G]
    (t : AddAut G) (a : Quandle.AddAlexander G t) (y : idSubAutRange t) :
    ((toSCCCarrierEquivIdSubAutRange t a).symm y : Quandle.AddAlexander G t) =
      Quandle.AddAlexander.ofVal (a.val + y.1) := rfl

/-- Every strongly connected component carrier of `cayleyDigraph (Quandle.AddAlexander G t)` has
the same cardinality as `idSubAutRange t`. -/
theorem card_carrier_scc_cayleyDigraph_addAlexander {G : Type*} [AddCommGroup G] (t : AddAut G)
    (C : (cayleyDigraph (Quandle.AddAlexander G t)).SCC) :
    Nat.card C.carrier = Nat.card (idSubAutRange t) := by
  obtain ⟨a, rfl⟩ := (cayleyDigraph (Quandle.AddAlexander G t)).toSCC_surjective C
  exact Nat.card_congr (toSCCCarrierEquivIdSubAutRange t a)

/-- Every weakly connected component carrier of `cayleyDigraph (Quandle.AddAlexander G t)` has
the same cardinality as `idSubAutRange t`. -/
theorem card_carrier_wcc_cayleyDigraph_addAlexander {G : Type*} [AddCommGroup G] (t : AddAut G)
    (W : (cayleyDigraph (Quandle.AddAlexander G t)).WCC) :
    Nat.card W.carrier = Nat.card (idSubAutRange t) := by
  obtain ⟨a, rfl⟩ := (cayleyDigraph (Quandle.AddAlexander G t)).toWCC_surjective W
  rw [isSymmetric_carrier_toWCC_eq (isSymmetric_cayleyDigraph_addAlexander t)]
  exact card_carrier_scc_cayleyDigraph_addAlexander t _

section Finite

variable {G : Type*} [AddCommGroup G] [Finite G]

/-- For a finite abelian group `G`, the number of strongly connected components of
`cayleyDigraph (Quandle.AddAlexander G t)` equals `Nat.card G / Nat.card (idSubAutRange t)`. -/
theorem card_scc_cayleyDigraph_addAlexander (t : AddAut G) :
    Nat.card (cayleyDigraph (Quandle.AddAlexander G t)).SCC =
      Nat.card G / Nat.card (idSubAutRange t) := by
  rw [Nat.card_congr (sccEquivQuotientAddAlexander t),
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (idSubAutRange t)]
  have hpos : 0 < Nat.card (idSubAutRange t) := Nat.card_pos
  exact (Nat.mul_div_left _ hpos).symm

/-- For a finite abelian group `G`, the number of weakly connected components of
`cayleyDigraph (Quandle.AddAlexander G t)` equals `Nat.card G / Nat.card (idSubAutRange t)`. -/
theorem card_wcc_cayleyDigraph_addAlexander (t : AddAut G) :
    Nat.card (cayleyDigraph (Quandle.AddAlexander G t)).WCC =
      Nat.card G / Nat.card (idSubAutRange t) := by
  rw [← Nat.card_congr (sccEquivWCCOfIsSymmetric (isSymmetric_cayleyDigraph_addAlexander t)),
    card_scc_cayleyDigraph_addAlexander]

/-- For a finite abelian group `G`, the subdigraph induced on each strongly connected component of
`cayleyDigraph (Quandle.AddAlexander G t)` is isomorphic to the complete looped digraph on
`Fin (Nat.card (idSubAutRange t))`. -/
theorem nonempty_iso_top_induce_scc_cayleyDigraph_addAlexander (t : AddAut G)
    (C : (cayleyDigraph (Quandle.AddAlexander G t)).SCC) :
    Nonempty (((cayleyDigraph (Quandle.AddAlexander G t)).induce C.carrier).Iso
      (⊤ : Digraph (Fin (Nat.card (idSubAutRange t))))) := by
  let e : C.carrier ≃ Fin (Nat.card (idSubAutRange t)) :=
    Finite.equivFinOfCardEq (card_carrier_scc_cayleyDigraph_addAlexander t C)
  refine ⟨{ toEquiv := e, map_rel_iff' := fun {u v} ↦ ?_ }⟩
  have hadj : ((cayleyDigraph (Quandle.AddAlexander G t)).induce C.carrier).Adj u v :=
    isCompleteDirected_iff_forall_adj.mp
      (isCompleteDirected_induce_scc_cayleyDigraph_addAlexander t C) u v
  simp only [Digraph.top_adj, hadj]

/-- For a finite abelian group `G`, the subdigraph induced on each weakly connected component of
`cayleyDigraph (Quandle.AddAlexander G t)` is isomorphic to the complete looped digraph on
`Fin (Nat.card (idSubAutRange t))`. -/
theorem nonempty_iso_top_induce_wcc_cayleyDigraph_addAlexander (t : AddAut G)
    (W : (cayleyDigraph (Quandle.AddAlexander G t)).WCC) :
    Nonempty (((cayleyDigraph (Quandle.AddAlexander G t)).induce W.carrier).Iso
      (⊤ : Digraph (Fin (Nat.card (idSubAutRange t))))) := by
  obtain ⟨a, rfl⟩ := (cayleyDigraph (Quandle.AddAlexander G t)).toWCC_surjective W
  rw [isSymmetric_carrier_toWCC_eq (isSymmetric_cayleyDigraph_addAlexander t)]
  exact nonempty_iso_top_induce_scc_cayleyDigraph_addAlexander t _

/-- For a finite abelian group `G`, `cayleyDigraph (Quandle.AddAlexander G t)` is isomorphic to a
disjoint union of `Nat.card G / Nat.card (idSubAutRange t)` copies of the complete looped digraph
on `Nat.card (idSubAutRange t)` vertices. -/
theorem nonempty_iso_disjointUnion_cayleyDigraph_addAlexander (t : AddAut G) :
    Nonempty ((cayleyDigraph (Quandle.AddAlexander G t)).Iso
      (⟨fun (p q : Fin (Nat.card G / Nat.card (idSubAutRange t)) ×
          Fin (Nat.card (idSubAutRange t))) ↦ p.1 = q.1⟩ : Digraph _)) := by
  have hq : Nat.card (G ⧸ idSubAutRange t) = Nat.card G / Nat.card (idSubAutRange t) := by
    rw [← Nat.card_congr (sccEquivQuotientAddAlexander t),
      card_scc_cayleyDigraph_addAlexander t]
  let eqQ : G ⧸ idSubAutRange t ≃ Fin (Nat.card G / Nat.card (idSubAutRange t)) :=
    Finite.equivFinOfCardEq hq
  let eqH : idSubAutRange t ≃ Fin (Nat.card (idSubAutRange t)) :=
    Finite.equivFinOfCardEq rfl
  let φ : Quandle.AddAlexander G t ≃
      Fin (Nat.card G / Nat.card (idSubAutRange t)) × Fin (Nat.card (idSubAutRange t)) :=
    (Quandle.AddAlexander.equiv G t).trans
      ((AddSubgroup.addGroupEquivQuotientProdAddSubgroup (s := idSubAutRange t)).trans
        (Equiv.prodCongr eqQ eqH))
  refine ⟨{ toEquiv := φ, map_rel_iff' := fun {a b} ↦ ?_ }⟩
  change eqQ (a.val : G ⧸ idSubAutRange t) = eqQ (b.val : G ⧸ idSubAutRange t) ↔
    (cayleyDigraph (Quandle.AddAlexander G t)).Adj a b
  rw [eqQ.apply_eq_iff_eq, QuotientAddGroup.eq, neg_add_eq_sub,
    cayleyDigraph_addAlexander_adj_iff]

end Finite

end AlexanderStructure

/-! ### Corollary: Isomorphism Criterion for Finite Additive Alexander Cayley Digraphs -/

section Corollary

private def outNeighborEquivIdSubAutRange {G : Type*} [AddCommGroup G] (t : AddAut G)
    (a : Quandle.AddAlexander G t) :
    {b : Quandle.AddAlexander G t // (cayleyDigraph (Quandle.AddAlexander G t)).Adj a b} ≃
      idSubAutRange t where
  toFun b := ⟨b.1.val - a.val, (cayleyDigraph_addAlexander_adj_iff t a b.1).mp b.2⟩
  invFun y := ⟨Quandle.AddAlexander.ofVal (a.val + y.1),
    (cayleyDigraph_addAlexander_adj_iff t a _).mpr (by
      simpa only [Quandle.AddAlexander.val_ofVal, add_sub_cancel_left] using y.2)⟩
  left_inv b := Subtype.ext (Quandle.AddAlexander.ext (add_sub_cancel a.val b.1.val))
  right_inv y := Subtype.ext (add_sub_cancel_left a.val y.1)

/-- For a finite abelian group `G` and automorphisms `t₁, t₂ : AddAut G`, the Cayley digraphs of
`Quandle.AddAlexander G t₁` and `Quandle.AddAlexander G t₂` are isomorphic iff
`Nat.card (idSubAutRange t₁) = Nat.card (idSubAutRange t₂)`. -/
theorem nonempty_iso_cayleyDigraph_addAlexander_iff {G : Type*} [AddCommGroup G] [Finite G]
    (t₁ t₂ : AddAut G) :
    Nonempty ((cayleyDigraph (Quandle.AddAlexander G t₁)).Iso
        (cayleyDigraph (Quandle.AddAlexander G t₂))) ↔
      Nat.card (idSubAutRange t₁) = Nat.card (idSubAutRange t₂) := by
  constructor
  · rintro ⟨φ⟩
    let a₀ : Quandle.AddAlexander G t₁ := .ofVal 0
    have hnb :
        {b : Quandle.AddAlexander G t₁ // (cayleyDigraph (Quandle.AddAlexander G t₁)).Adj a₀ b} ≃
          {c : Quandle.AddAlexander G t₂ //
            (cayleyDigraph (Quandle.AddAlexander G t₂)).Adj (φ a₀) c} :=
      { toFun := fun b ↦ ⟨φ b.1, φ.map_rel_iff.mpr b.2⟩
        invFun := fun c ↦ ⟨φ.symm c.1, φ.map_rel_iff.mp (by
          simpa only [RelIso.apply_symm_apply] using c.2)⟩
        left_inv := fun b ↦ Subtype.ext (φ.symm_apply_apply b.1)
        right_inv := fun c ↦ Subtype.ext (φ.apply_symm_apply c.1) }
    calc
      Nat.card (idSubAutRange t₁)
          = Nat.card {b : Quandle.AddAlexander G t₁ //
              (cayleyDigraph (Quandle.AddAlexander G t₁)).Adj a₀ b} :=
            (Nat.card_congr (outNeighborEquivIdSubAutRange t₁ a₀)).symm
      _ = Nat.card {c : Quandle.AddAlexander G t₂ //
            (cayleyDigraph (Quandle.AddAlexander G t₂)).Adj (φ a₀) c} :=
            Nat.card_congr hnb
      _ = Nat.card (idSubAutRange t₂) :=
            Nat.card_congr (outNeighborEquivIdSubAutRange t₂ (φ a₀))
  · intro hcard
    obtain ⟨φ₁⟩ := nonempty_iso_disjointUnion_cayleyDigraph_addAlexander t₁
    obtain ⟨φ₂⟩ := nonempty_iso_disjointUnion_cayleyDigraph_addAlexander t₂
    let eqProd :
        Fin (Nat.card G / Nat.card (idSubAutRange t₁)) × Fin (Nat.card (idSubAutRange t₁)) ≃
          Fin (Nat.card G / Nat.card (idSubAutRange t₂)) × Fin (Nat.card (idSubAutRange t₂)) :=
      Equiv.prodCongr (finCongr (by rw [hcard])) (finCongr hcard)
    let isoBlocks :
        (⟨fun (p q : Fin (Nat.card G / Nat.card (idSubAutRange t₁)) ×
            Fin (Nat.card (idSubAutRange t₁))) ↦ p.1 = q.1⟩ : Digraph _).Iso
          (⟨fun (p q : Fin (Nat.card G / Nat.card (idSubAutRange t₂)) ×
              Fin (Nat.card (idSubAutRange t₂))) ↦ p.1 = q.1⟩ : Digraph _) :=
      { toEquiv := eqProd
        map_rel_iff' := fun {p q} ↦ by
          change (finCongr (by rw [hcard]) p.1) = (finCongr (by rw [hcard]) q.1) ↔ p.1 = q.1
          exact (finCongr (by rw [hcard])).apply_eq_iff_eq }
    exact ⟨(φ₁.trans isoBlocks).trans φ₂.symm⟩

end Corollary

/-! ### Example on `ZMod 4 × ZMod 4` and Involutivity Erratum Witness -/

section Example37

/-- An additive Alexander quandle `Quandle.AddAlexander G t` is involutory iff
`Multiplicative.ofAdd t * Multiplicative.ofAdd t = 1`. -/
theorem isInvolutory_addAlexander_iff {G : Type*} [AddCommGroup G] (t : AddAut G) :
    Rack.IsInvolutory (Quandle.AddAlexander G t) ↔
      Multiplicative.ofAdd t * Multiplicative.ofAdd t = 1 := by
  rw [Rack.isInvolutory_iff]
  refine ⟨fun h ↦ Equiv.injective Multiplicative.toAdd (AddEquiv.ext fun x ↦ ?_),
    fun ht x y ↦ Quandle.AddAlexander.ext ?_⟩
  · have hx := congrArg Quandle.AddAlexander.val (h (.ofVal 0) (.ofVal x))
    simpa only [Quandle.AddAlexander.act_eq, Quandle.AddAlexander.val_ofVal, map_zero, add_zero,
      sub_zero, toAdd_mul, toAdd_ofAdd, AddAut.coe_add, Function.comp_apply, toAdd_one,
      AddAut.coe_zero, id_eq] using hx
  · have ht' : ∀ z : G, t (t z) = z := fun z ↦ by
      simpa only [toAdd_mul, toAdd_ofAdd, AddAut.coe_add, Function.comp_apply, toAdd_one,
        AddAut.coe_zero, id_eq] using
        DFunLike.congr_fun (congrArg Multiplicative.toAdd ht) z
    simp only [Quandle.AddAlexander.act_eq, Quandle.AddAlexander.val_ofVal, map_sub, map_add, ht']
    abel

/-- First automorphism `t₁(x, y) = (y, 3 * x + 2 * y)` on `ZMod 4 × ZMod 4`. -/
def ex37Aut₁ : AddAut (ZMod 4 × ZMod 4) where
  toFun p := (p.2, 3 * p.1 + 2 * p.2)
  invFun p := (2 * p.1 + 3 * p.2, p.1)
  left_inv := by
    rintro ⟨x, y⟩
    refine Prod.ext ?_ rfl
    calc 2 * y + 3 * (3 * x + 2 * y) = 9 * x + 8 * y := by ring
      _ = x := by
        rw [(by decide : (9 : ZMod 4) = 1), (by decide : (8 : ZMod 4) = 0)]
        ring
  right_inv := by
    rintro ⟨x, y⟩
    refine Prod.ext rfl ?_
    calc 3 * (2 * x + 3 * y) + 2 * x = 8 * x + 9 * y := by ring
      _ = y := by
        rw [(by decide : (8 : ZMod 4) = 0), (by decide : (9 : ZMod 4) = 1)]
        ring
  map_add' := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    refine Prod.ext rfl ?_
    dsimp
    ring

/-- Evaluation of `ex37Aut₁`. -/
@[simp, grind =] theorem ex37Aut₁_apply (p : ZMod 4 × ZMod 4) :
    ex37Aut₁ p = (p.2, 3 * p.1 + 2 * p.2) := rfl

/-- Evaluation of `ex37Aut₁.symm`. -/
@[simp, grind =] theorem ex37Aut₁_symm_apply (p : ZMod 4 × ZMod 4) :
    ex37Aut₁.symm p = (2 * p.1 + 3 * p.2, p.1) := rfl

/-- Second automorphism `t₂(x, y) = (x + 2 * y, 2 * x + y)` on `ZMod 4 × ZMod 4`. -/
def ex37Aut₂ : AddAut (ZMod 4 × ZMod 4) where
  toFun p := (p.1 + 2 * p.2, 2 * p.1 + p.2)
  invFun p := (p.1 + 2 * p.2, 2 * p.1 + p.2)
  left_inv := by
    rintro ⟨x, y⟩
    refine Prod.ext ?_ ?_
    · calc (x + 2 * y) + 2 * (2 * x + y) = 5 * x + 4 * y := by ring
        _ = x := by
          rw [(by decide : (5 : ZMod 4) = 1), (by decide : (4 : ZMod 4) = 0)]
          ring
    · calc 2 * (x + 2 * y) + (2 * x + y) = 4 * x + 5 * y := by ring
        _ = y := by
          rw [(by decide : (4 : ZMod 4) = 0), (by decide : (5 : ZMod 4) = 1)]
          ring
  right_inv := by
    rintro ⟨x, y⟩
    refine Prod.ext ?_ ?_
    · calc (x + 2 * y) + 2 * (2 * x + y) = 5 * x + 4 * y := by ring
        _ = x := by
          rw [(by decide : (5 : ZMod 4) = 1), (by decide : (4 : ZMod 4) = 0)]
          ring
    · calc 2 * (x + 2 * y) + (2 * x + y) = 4 * x + 5 * y := by ring
        _ = y := by
          rw [(by decide : (4 : ZMod 4) = 0), (by decide : (5 : ZMod 4) = 1)]
          ring
  map_add' := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    ext <;> dsimp <;> ring

/-- Evaluation of `ex37Aut₂`. -/
@[simp, grind =] theorem ex37Aut₂_apply (p : ZMod 4 × ZMod 4) :
    ex37Aut₂ p = (p.1 + 2 * p.2, 2 * p.1 + p.2) := rfl

/-- Evaluation of `ex37Aut₂.symm`. -/
@[simp, grind =] theorem ex37Aut₂_symm_apply (p : ZMod 4 × ZMod 4) :
    ex37Aut₂.symm p = (p.1 + 2 * p.2, 2 * p.1 + p.2) := rfl

/-- Explicit description of `idSubAutRange ex37Aut₁` as the diagonal cyclic subgroup of order `4`
in `ZMod 4 × ZMod 4`. -/
theorem ex37_idSubAutRange_aut1 :
    (idSubAutRange ex37Aut₁ : Set (ZMod 4 × ZMod 4)) = {(0, 0), (1, 1), (2, 2), (3, 3)} := by
  ext ⟨x, y⟩
  simp only [SetLike.mem_coe, mem_idSubAutRange_iff, Prod.exists, ex37Aut₁_apply, Prod.mk_sub_mk,
    Prod.mk.injEq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, b, ha, hb⟩
    have hxy : x = y := by
      calc x = a - b := ha.symm
        _ = b - (3 * a + 2 * b) := by
          rw [show b - (3 * a + 2 * b) = (-3 : ZMod 4) * a - b by ring,
            (by decide : (-3 : ZMod 4) = 1), one_mul]
        _ = y := hb
    subst hxy
    clear ha hb
    fin_cases x <;> first
      | exact .inl ⟨rfl, rfl⟩
      | exact .inr (.inl ⟨rfl, rfl⟩)
      | exact .inr (.inr (.inl ⟨rfl, rfl⟩))
      | exact .inr (.inr (.inr ⟨rfl, rfl⟩))
  · intro h
    have hxy : x = y := by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    refine ⟨x, 0, ?_, ?_⟩
    · simp
    · calc (0 : ZMod 4) - (3 * x + 2 * 0) = (-3 : ZMod 4) * x := by ring
        _ = y := by rw [(by decide : (-3 : ZMod 4) = 1), one_mul, hxy]

/-- Explicit description of `idSubAutRange ex37Aut₂` as the Klein-four subgroup
`{(0, 0), (2, 2), (0, 2), (2, 0)}` of `ZMod 4 × ZMod 4`. -/
theorem ex37_idSubAutRange_aut2 :
    (idSubAutRange ex37Aut₂ : Set (ZMod 4 × ZMod 4)) = {(0, 0), (2, 2), (0, 2), (2, 0)} := by
  ext ⟨x, y⟩
  simp only [SetLike.mem_coe, mem_idSubAutRange_iff, Prod.exists, ex37Aut₂_apply, Prod.mk_sub_mk,
    Prod.mk.injEq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, b, ha, hb⟩
    have hx : x = 2 * b := by
      calc x = a - (a + 2 * b) := ha.symm
        _ = (-2 : ZMod 4) * b := by ring
        _ = 2 * b := by rw [(by decide : (-2 : ZMod 4) = 2)]
    have hy : y = 2 * a := by
      calc y = b - (2 * a + b) := hb.symm
        _ = (-2 : ZMod 4) * a := by ring
        _ = 2 * a := by rw [(by decide : (-2 : ZMod 4) = 2)]
    rw [hx, hy]
    clear ha hb hx hy
    fin_cases a <;> fin_cases b <;> decide
  · intro h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, 0, by decide, by decide⟩
    · exact ⟨1, 1, by decide, by decide⟩
    · exact ⟨1, 0, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide⟩

/-- Both `idSubAutRange ex37Aut₁` and `idSubAutRange ex37Aut₂` have cardinality `4`. -/
theorem ex37_card_idSubAutRange :
    Nat.card (idSubAutRange ex37Aut₁) = 4 ∧ Nat.card (idSubAutRange ex37Aut₂) = 4 := by
  have h1 : (idSubAutRange ex37Aut₁ : Set (ZMod 4 × ZMod 4)) =
      (({(0, 0), (1, 1), (2, 2), (3, 3)} : Finset (ZMod 4 × ZMod 4)) : Set (ZMod 4 × ZMod 4)) := by
    rw [ex37_idSubAutRange_aut1]
    simp
  have h2 : (idSubAutRange ex37Aut₂ : Set (ZMod 4 × ZMod 4)) =
      (({(0, 0), (2, 2), (0, 2), (2, 0)} : Finset (ZMod 4 × ZMod 4)) : Set (ZMod 4 × ZMod 4)) := by
    rw [ex37_idSubAutRange_aut2]
    simp
  constructor
  · change Nat.card (idSubAutRange ex37Aut₁ : Set (ZMod 4 × ZMod 4)) = 4
    rw [Nat.card_coe_set_eq, h1, Set.ncard_coe_finset]
    decide
  · change Nat.card (idSubAutRange ex37Aut₂ : Set (ZMod 4 × ZMod 4)) = 4
    rw [Nat.card_coe_set_eq, h2, Set.ncard_coe_finset]
    decide

/-- The subgroups `idSubAutRange ex37Aut₁` and `idSubAutRange ex37Aut₂` are not isomorphic as
additive groups (`idSubAutRange ex37Aut₁` has an element of order `4`, whereas every element of
`idSubAutRange ex37Aut₂` has `2 • w = 0`). -/
theorem ex37_isEmpty_addEquiv_idSubAutRange :
    IsEmpty (idSubAutRange ex37Aut₁ ≃+ idSubAutRange ex37Aut₂) := by
  refine ⟨fun e ↦ ?_⟩
  let v₁ : idSubAutRange ex37Aut₁ :=
    ⟨(1, 1), by rw [← SetLike.mem_coe, ex37_idSubAutRange_aut1]; simp⟩
  have h2 : e v₁ + e v₁ = 0 := by
    apply Subtype.ext
    have hw : (e v₁ : ZMod 4 × ZMod 4) ∈ (idSubAutRange ex37Aut₂ : Set (ZMod 4 × ZMod 4)) :=
      (e v₁).2
    rw [ex37_idSubAutRange_aut2] at hw
    change (e v₁ : ZMod 4 × ZMod 4) + (e v₁ : ZMod 4 × ZMod 4) = 0
    rcases hw with h | h | h | h <;> rw [h] <;> decide
  have hv₁ : v₁ + v₁ = 0 := e.injective (by rw [map_add, map_zero, h2])
  have hbad : ((1, 1) : ZMod 4 × ZMod 4) + (1, 1) = (0, 0) := congrArg Subtype.val hv₁
  exact absurd hbad (by decide)

/-- Although `idSubAutRange ex37Aut₁` and `idSubAutRange ex37Aut₂` are nonisomorphic subgroups, the
Cayley digraphs of `Quandle.AddAlexander (ZMod 4 × ZMod 4) ex37Aut₁` and
`Quandle.AddAlexander (ZMod 4 × ZMod 4) ex37Aut₂` are isomorphic. -/
theorem ex37_nonempty_cayleyDigraph_iso :
    Nonempty ((cayleyDigraph (Quandle.AddAlexander (ZMod 4 × ZMod 4) ex37Aut₁)).Iso
      (cayleyDigraph (Quandle.AddAlexander (ZMod 4 × ZMod 4) ex37Aut₂))) :=
  (nonempty_iso_cayleyDigraph_addAlexander_iff ex37Aut₁ ex37Aut₂).mpr
    (ex37_card_idSubAutRange.1.trans ex37_card_idSubAutRange.2.symm)

/-- Erratum witness for `ex37Aut₁`:
`Multiplicative.ofAdd ex37Aut₁ * Multiplicative.ofAdd ex37Aut₁ ≠ 1`, so `ex37Aut₁` is not an
involution. -/
theorem ex37_aut1_sq_ne_one :
    Multiplicative.ofAdd ex37Aut₁ * Multiplicative.ofAdd ex37Aut₁ ≠ 1 := by
  intro h
  have h10 := DFunLike.congr_fun (congrArg Multiplicative.toAdd h) (1, 0)
  simp only [toAdd_mul, toAdd_ofAdd, AddAut.coe_add, Function.comp_apply, toAdd_one,
    AddAut.coe_zero, id_eq, ex37Aut₁_apply] at h10
  exact absurd h10 (by decide)

/-- The automorphism `ex37Aut₁` has order dividing `4`:
`(Multiplicative.ofAdd ex37Aut₁) ^ 4 = 1`. -/
theorem ex37_aut1_pow_four_eq_one : (Multiplicative.ofAdd ex37Aut₁) ^ 4 = 1 := by
  apply Equiv.injective Multiplicative.toAdd
  ext ⟨x, y⟩ <;>
    simp only [pow_succ, pow_zero, one_mul, toAdd_mul, toAdd_ofAdd, AddAut.coe_add,
      Function.comp_apply, toAdd_one, AddAut.coe_zero, id_eq, ex37Aut₁_apply]
  · calc _ = 21 * x + 20 * y := by ring
      _ = x := by
        rw [(by decide : (21 : ZMod 4) = 1), (by decide : (20 : ZMod 4) = 0)]
        ring
  · calc _ = 60 * x + 61 * y := by ring
      _ = y := by
        rw [(by decide : (60 : ZMod 4) = 0), (by decide : (61 : ZMod 4) = 1)]
        ring

/-- Erratum witness for `ex37Aut₂`:
`Multiplicative.ofAdd ex37Aut₂ * Multiplicative.ofAdd ex37Aut₂ = 1`, so `ex37Aut₂` is an
involution. -/
theorem ex37_aut2_sq_eq_one :
    Multiplicative.ofAdd ex37Aut₂ * Multiplicative.ofAdd ex37Aut₂ = 1 := by
  apply Equiv.injective Multiplicative.toAdd
  ext p
  · exact congrArg Prod.fst (ex37Aut₂.left_inv p)
  · exact congrArg Prod.snd (ex37Aut₂.left_inv p)

/-- The additive Alexander quandle `Quandle.AddAlexander (ZMod 4 × ZMod 4) ex37Aut₂` is
involutory. -/
theorem ex37_addAlexander_aut2_isInvolutory :
    Rack.IsInvolutory (Quandle.AddAlexander (ZMod 4 × ZMod 4) ex37Aut₂) :=
  (isInvolutory_addAlexander_iff ex37Aut₂).mpr ex37_aut2_sq_eq_one

/-- The additive Alexander quandle `Quandle.AddAlexander (ZMod 4 × ZMod 4) ex37Aut₁` is not
involutory. -/
theorem ex37_addAlexander_aut1_not_isInvolutory :
    ¬ Rack.IsInvolutory (Quandle.AddAlexander (ZMod 4 × ZMod 4) ex37Aut₁) :=
  fun h ↦ ex37_aut1_sq_ne_one ((isInvolutory_addAlexander_iff ex37Aut₁).mp h)

/-- The two Alexander quandles `Quandle.AddAlexander (ZMod 4 × ZMod 4) ex37Aut₁` and
`Quandle.AddAlexander (ZMod 4 × ZMod 4) ex37Aut₂` are not isomorphic as quandles. -/
theorem ex37_isEmpty_shelfEquiv :
    IsEmpty (Quandle.AddAlexander (ZMod 4 × ZMod 4) ex37Aut₁ ≃◃
      Quandle.AddAlexander (ZMod 4 × ZMod 4) ex37Aut₂) :=
  ⟨fun e ↦ ex37_addAlexander_aut1_not_isInvolutory
    ((Rack.isInvolutory_congr e).mpr ex37_addAlexander_aut2_isInvolutory)⟩

end Example37

end Papers.arxiv_2604_17011
