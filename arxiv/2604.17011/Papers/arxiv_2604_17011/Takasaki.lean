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
# Cayley Digraph of the Integer Takasaki Quandle `T(ℤ)`

This module characterizes the right Cayley digraph `cayleyDigraph (Quandle.AddCore ℤ)` of the
integer Takasaki quandle `T(ℤ)` from Section 3 of `arXiv:2604.17011v1` (Proposition 3.3),
including symmetry for arbitrary additive core quandles `Quandle.AddCore A`, uniqueness of the
witnessing right-action element for equal-parity pairs, and both strongly connected component
(SCC) and weakly connected component (WCC) decompositions into two complete countably infinite
components isomorphic to `⊤ : Digraph ℤ`.

## Main declarations

- `Papers.arxiv_2604_17011.isSymmetric_cayleyDigraph_addCore`,
  `isSymmetric_cayleyDigraph_addCore_int`: symmetry of `cayleyDigraph (Quandle.AddCore A)` for
  every additive group `A` and in particular for `ℤ`.
- `existsUnique_rightAct_addCore_int_of_even`: for `a, c : Quandle.AddCore ℤ` with
  `Even (c.val + a.val)`, there exists a unique `b : Quandle.AddCore ℤ` such that `a ▷ b = c`.
- `cayleyDigraph_addCore_int_adj_iff`, `cayleyDigraph_addCore_int_adj_iff_modEq`,
  `cayleyDigraph_addCore_int_adj_iff_emod`: parity characterization of adjacency
  `c.val + a.val ≡ 0 [ZMOD 2]`.
- `toSCC_cayleyDigraph_addCore_int_eq_iff`, `toSCC_cayleyDigraph_addCore_int_eq_iff_even`,
  `toWCC_cayleyDigraph_addCore_int_eq_iff`, `carrier_toSCC_cayleyDigraph_addCore_int`,
  `carrier_toSCC_cayleyDigraph_addCore_int_eq_emod`, `sccEquiv_cayleyDigraph_addCore_int`,
  `wccEquiv_cayleyDigraph_addCore_int`, `card_scc_cayleyDigraph_addCore_int`,
  `card_wcc_cayleyDigraph_addCore_int`: parity identification and count (`2`) of SCCs and WCCs.
- `isCompleteDirected_induce_scc_cayleyDigraph_addCore_int`,
  `isCompleteDirected_induce_wcc_cayleyDigraph_addCore_int`,
  `countable_infinite_scc_cayleyDigraph_addCore_int`,
  `countable_infinite_wcc_cayleyDigraph_addCore_int`,
  `isoTop_induce_scc_cayleyDigraph_addCore_int`,
  `nonempty_iso_top_induce_scc_cayleyDigraph_addCore_int`,
  `nonempty_iso_top_induce_wcc_cayleyDigraph_addCore_int`: every SCC and WCC induces a complete
  countably infinite digraph isomorphic to `⊤ : Digraph ℤ`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2604.17011v1`, Section 3):
- Proposition 3.3: `isSymmetric_cayleyDigraph_addCore`,
  `isSymmetric_cayleyDigraph_addCore_int`, `existsUnique_rightAct_addCore_int_of_even`,
  `cayleyDigraph_addCore_int_adj_iff`, `cayleyDigraph_addCore_int_adj_iff_modEq`,
  `cayleyDigraph_addCore_int_adj_iff_emod`, `toSCC_cayleyDigraph_addCore_int_eq_iff`,
  `toSCC_cayleyDigraph_addCore_int_eq_iff_even`, `toWCC_cayleyDigraph_addCore_int_eq_iff`,
  `carrier_toSCC_cayleyDigraph_addCore_int`, `carrier_toSCC_cayleyDigraph_addCore_int_eq_emod`,
  `sccEquiv_cayleyDigraph_addCore_int`, `wccEquiv_cayleyDigraph_addCore_int`,
  `card_scc_cayleyDigraph_addCore_int`, `card_wcc_cayleyDigraph_addCore_int`,
  `isReflexiveCompleteOn_scc_cayleyDigraph_addCore_int`,
  `isCompleteDirected_induce_scc_cayleyDigraph_addCore_int`,
  `isCompleteDirected_induce_wcc_cayleyDigraph_addCore_int`, `mem_carrier_scc_addCore_int_iff`,
  `sccCarrierEquivInt_cayleyDigraph_addCore_int`,
  `countable_infinite_scc_cayleyDigraph_addCore_int`,
  `countable_infinite_wcc_cayleyDigraph_addCore_int`,
  `isoTop_induce_scc_cayleyDigraph_addCore_int`,
  `nonempty_iso_top_induce_scc_cayleyDigraph_addCore_int`,
  `nonempty_iso_top_induce_wcc_cayleyDigraph_addCore_int`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Quandles Papers.arxiv_2604_17011

namespace Papers.arxiv_2604_17011

/-! ### Takasaki Quandle `T(ℤ)` -/

section Takasaki

/-- For every additive group `A`, the Cayley digraph of the Takasaki quandle `Quandle.AddCore A`
is symmetric. -/
theorem isSymmetric_cayleyDigraph_addCore (A : Type*) [AddGroup A] :
    (cayleyDigraph (Quandle.AddCore A)).IsSymmetric := by
  rw [Digraph.isSymmetric_iff]
  intro a c hac
  obtain ⟨b, hb⟩ := (cayleyDigraph_adj a c).mp hac
  exact (cayleyDigraph_adj c a).mpr
    ⟨b, hb ▸ (isInvolutory_iff_rightAct.mp Rack.isInvolutory_addCore a b)⟩

/-- The Cayley digraph of the integer Takasaki quandle `Quandle.AddCore ℤ` is symmetric. -/
theorem isSymmetric_cayleyDigraph_addCore_int :
    (cayleyDigraph (Quandle.AddCore ℤ)).IsSymmetric :=
  isSymmetric_cayleyDigraph_addCore ℤ

private lemma even_add_iff_emod_eq (x y : ℤ) : Even (y + x) ↔ x % 2 = y % 2 := by
  rw [Int.even_iff]
  omega

/-- Whenever `c.val + a.val` is even in `Quandle.AddCore ℤ`, there exists a unique
`b : Quandle.AddCore ℤ` such that `a ▷ b = c`. -/
theorem existsUnique_rightAct_addCore_int_of_even {a c : Quandle.AddCore ℤ}
    (h : Even (c.val + a.val)) :
    ∃! b : Quandle.AddCore ℤ, a ▷ b = c := by
  obtain ⟨k, hk⟩ := h
  refine ⟨Quandle.AddCore.ofVal k, ?_, ?_⟩
  · dsimp only
    rw [addCore_rightAct_comm, Quandle.AddCore.ext_iff, Quandle.AddCore.val_ofVal]
    dsimp only
    have hnsmul : (2 : ℕ) • k = k + k := two_nsmul k
    omega
  · intro b hb
    rw [addCore_rightAct_comm, Quandle.AddCore.ext_iff, Quandle.AddCore.val_ofVal] at hb
    apply Quandle.AddCore.ext
    dsimp only
    have hnsmul : (2 : ℕ) • b.val = b.val + b.val := two_nsmul b.val
    omega

/-- In the Cayley digraph of `Quandle.AddCore ℤ`, there is a directed arc `a → c` if and only if
`Even (c.val + a.val)`. -/
theorem cayleyDigraph_addCore_int_adj_iff (a c : Quandle.AddCore ℤ) :
    (cayleyDigraph (Quandle.AddCore ℤ)).Adj a c ↔ Even (c.val + a.val) := by
  rw [cayleyDigraph_adj]
  constructor
  · rintro ⟨b, hb⟩
    rw [addCore_rightAct_comm, Quandle.AddCore.ext_iff, Quandle.AddCore.val_ofVal] at hb
    refine ⟨b.val, ?_⟩
    have hnsmul : (2 : ℕ) • b.val = b.val + b.val := two_nsmul b.val
    omega
  · intro h
    exact (existsUnique_rightAct_addCore_int_of_even h).exists

/-- Congruence form of adjacency in `cayleyDigraph (Quandle.AddCore ℤ)`: `a → c` holds if and
only if `c.val + a.val ≡ 0 [ZMOD 2]`. -/
theorem cayleyDigraph_addCore_int_adj_iff_modEq (a c : Quandle.AddCore ℤ) :
    (cayleyDigraph (Quandle.AddCore ℤ)).Adj a c ↔ c.val + a.val ≡ 0 [ZMOD 2] := by
  rw [cayleyDigraph_addCore_int_adj_iff, even_iff_two_dvd, Int.modEq_zero_iff_dvd]

/-- Parity remainder form of adjacency in `cayleyDigraph (Quandle.AddCore ℤ)`. -/
theorem cayleyDigraph_addCore_int_adj_iff_emod (a c : Quandle.AddCore ℤ) :
    (cayleyDigraph (Quandle.AddCore ℤ)).Adj a c ↔ a.val % 2 = c.val % 2 :=
  (cayleyDigraph_addCore_int_adj_iff a c).trans (even_add_iff_emod_eq a.val c.val)

private lemma emod_eq_of_reflTransGen_addCore_int {a c : Quandle.AddCore ℤ}
    (h : Relation.ReflTransGen (cayleyDigraph (Quandle.AddCore ℤ)).Adj a c) :
    a.val % 2 = c.val % 2 := by
  induction h with
  | refl => rfl
  | tail _ hbc ih => exact ih.trans ((cayleyDigraph_addCore_int_adj_iff_emod _ _).mp hbc)

/-- Two vertices of `cayleyDigraph (Quandle.AddCore ℤ)` belong to the same strongly connected
component if and only if they have the same parity modulo `2`. -/
theorem toSCC_cayleyDigraph_addCore_int_eq_iff {a c : Quandle.AddCore ℤ} :
    (cayleyDigraph (Quandle.AddCore ℤ)).toSCC a =
        (cayleyDigraph (Quandle.AddCore ℤ)).toSCC c ↔
      a.val % 2 = c.val % 2 := by
  rw [Digraph.toSCC_eq_iff]
  refine ⟨fun ⟨hac, _⟩ ↦ emod_eq_of_reflTransGen_addCore_int hac, fun h ↦ ?_⟩
  exact ⟨.single ((cayleyDigraph_addCore_int_adj_iff_emod a c).mpr h),
    .single ((cayleyDigraph_addCore_int_adj_iff_emod c a).mpr h.symm)⟩

/-- Two vertices of `cayleyDigraph (Quandle.AddCore ℤ)` belong to the same strongly connected
component if and only if `Even (c.val + a.val)`. -/
theorem toSCC_cayleyDigraph_addCore_int_eq_iff_even {a c : Quandle.AddCore ℤ} :
    (cayleyDigraph (Quandle.AddCore ℤ)).toSCC a =
        (cayleyDigraph (Quandle.AddCore ℤ)).toSCC c ↔
      Even (c.val + a.val) :=
  toSCC_cayleyDigraph_addCore_int_eq_iff.trans (even_add_iff_emod_eq a.val c.val).symm

/-- Two vertices of `cayleyDigraph (Quandle.AddCore ℤ)` belong to the same weakly connected
component if and only if they have the same parity modulo `2`. -/
theorem toWCC_cayleyDigraph_addCore_int_eq_iff {a c : Quandle.AddCore ℤ} :
    (cayleyDigraph (Quandle.AddCore ℤ)).toWCC a =
        (cayleyDigraph (Quandle.AddCore ℤ)).toWCC c ↔
      a.val % 2 = c.val % 2 :=
  (isSymmetric_toWCC_eq_iff_toSCC_eq isSymmetric_cayleyDigraph_addCore_int).trans
    toSCC_cayleyDigraph_addCore_int_eq_iff

/-- Carrier of the strongly connected component of `a` in `cayleyDigraph (Quandle.AddCore ℤ)`. -/
theorem carrier_toSCC_cayleyDigraph_addCore_int (a : Quandle.AddCore ℤ) :
    ((cayleyDigraph (Quandle.AddCore ℤ)).toSCC a).carrier = {c | Even (c.val + a.val)} := by
  ext c
  rw [Digraph.SCC.mem_carrier, toSCC_cayleyDigraph_addCore_int_eq_iff_even, add_comm a.val c.val]
  exact Iff.rfl

/-- Parity-set description of the carrier of `toSCC a` in `cayleyDigraph (Quandle.AddCore ℤ)`. -/
theorem carrier_toSCC_cayleyDigraph_addCore_int_eq_emod (a : Quandle.AddCore ℤ) :
    ((cayleyDigraph (Quandle.AddCore ℤ)).toSCC a).carrier = {c | c.val % 2 = a.val % 2} := by
  ext c
  rw [Digraph.SCC.mem_carrier, toSCC_cayleyDigraph_addCore_int_eq_iff]
  exact Iff.rfl

/-- Canonical bijection identifying the strongly connected components of
`cayleyDigraph (Quandle.AddCore ℤ)` with `Fin 2`. -/
def sccEquiv_cayleyDigraph_addCore_int :
    (cayleyDigraph (Quandle.AddCore ℤ)).SCC ≃ Fin 2 where
  toFun C := Quotient.liftOn C
    (fun a : Quandle.AddCore ℤ ↦ if a.val % 2 = 0 then (0 : Fin 2) else 1) fun a b h ↦ by
      have heq : a.val % 2 = b.val % 2 := toSCC_cayleyDigraph_addCore_int_eq_iff.mp
        (Digraph.toSCC_eq_iff.mpr
          ⟨Digraph.nonempty_arrowWalk_iff_reflTransGen.mp h.1,
           Digraph.nonempty_arrowWalk_iff_reflTransGen.mp h.2⟩)
      rw [heq]
  invFun i := (cayleyDigraph (Quandle.AddCore ℤ)).toSCC (Quandle.AddCore.ofVal (i.val : ℤ))
  left_inv C := by
    obtain ⟨a, rfl⟩ := (cayleyDigraph (Quandle.AddCore ℤ)).toSCC_surjective C
    change (cayleyDigraph (Quandle.AddCore ℤ)).toSCC
        (Quandle.AddCore.ofVal ((if a.val % 2 = 0 then (0 : Fin 2) else 1).val : ℤ)) =
      (cayleyDigraph (Quandle.AddCore ℤ)).toSCC a
    rw [toSCC_cayleyDigraph_addCore_int_eq_iff, Quandle.AddCore.val_ofVal]
    split_ifs with h
    · exact h.symm
    · have hmod : a.val % 2 = 1 := by omega
      exact hmod.symm
  right_inv i := by
    fin_cases i <;> decide

/-- Evaluation of `sccEquiv_cayleyDigraph_addCore_int` on `toSCC a`. -/
@[simp, grind =] theorem sccEquiv_cayleyDigraph_addCore_int_toSCC (a : Quandle.AddCore ℤ) :
    sccEquiv_cayleyDigraph_addCore_int ((cayleyDigraph (Quandle.AddCore ℤ)).toSCC a) =
      if a.val % 2 = 0 then (0 : Fin 2) else 1 := rfl

/-- Evaluation of `sccEquiv_cayleyDigraph_addCore_int.symm` on `i : Fin 2`. -/
@[simp, grind =] theorem sccEquiv_cayleyDigraph_addCore_int_symm (i : Fin 2) :
    sccEquiv_cayleyDigraph_addCore_int.symm i =
      (cayleyDigraph (Quandle.AddCore ℤ)).toSCC (Quandle.AddCore.ofVal (i.val : ℤ)) := rfl

/-- Canonical bijection identifying the weakly connected components of
`cayleyDigraph (Quandle.AddCore ℤ)` with `Fin 2`. -/
def wccEquiv_cayleyDigraph_addCore_int :
    (cayleyDigraph (Quandle.AddCore ℤ)).WCC ≃ Fin 2 :=
  (sccEquivWCCOfIsSymmetric isSymmetric_cayleyDigraph_addCore_int).symm.trans
    sccEquiv_cayleyDigraph_addCore_int

/-- Evaluation of `wccEquiv_cayleyDigraph_addCore_int` on `toWCC a`. -/
@[simp, grind =] theorem wccEquiv_cayleyDigraph_addCore_int_toWCC (a : Quandle.AddCore ℤ) :
    wccEquiv_cayleyDigraph_addCore_int ((cayleyDigraph (Quandle.AddCore ℤ)).toWCC a) =
      if a.val % 2 = 0 then (0 : Fin 2) else 1 := by
  simp only [wccEquiv_cayleyDigraph_addCore_int, Equiv.trans_apply,
    sccEquivWCCOfIsSymmetric_symm_toWCC, sccEquiv_cayleyDigraph_addCore_int_toSCC]

/-- Evaluation of `wccEquiv_cayleyDigraph_addCore_int.symm` on `i : Fin 2`. -/
@[simp, grind =] theorem wccEquiv_cayleyDigraph_addCore_int_symm (i : Fin 2) :
    wccEquiv_cayleyDigraph_addCore_int.symm i =
      (cayleyDigraph (Quandle.AddCore ℤ)).toWCC (Quandle.AddCore.ofVal (i.val : ℤ)) := by
  simp only [wccEquiv_cayleyDigraph_addCore_int, Equiv.symm_trans_apply, Equiv.symm_symm,
    sccEquiv_cayleyDigraph_addCore_int_symm, sccEquivWCCOfIsSymmetric_toSCC]

/-- `cayleyDigraph (Quandle.AddCore ℤ)` has exactly `2` strongly connected components. -/
theorem card_scc_cayleyDigraph_addCore_int :
    Nat.card (cayleyDigraph (Quandle.AddCore ℤ)).SCC = 2 := by
  rw [Nat.card_congr sccEquiv_cayleyDigraph_addCore_int, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- `cayleyDigraph (Quandle.AddCore ℤ)` has exactly `2` weakly connected components. -/
theorem card_wcc_cayleyDigraph_addCore_int :
    Nat.card (cayleyDigraph (Quandle.AddCore ℤ)).WCC = 2 := by
  rw [Nat.card_congr wccEquiv_cayleyDigraph_addCore_int, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Every strongly connected component of `cayleyDigraph (Quandle.AddCore ℤ)` is reflexively
complete on its carrier. -/
theorem isReflexiveCompleteOn_scc_cayleyDigraph_addCore_int
    (C : (cayleyDigraph (Quandle.AddCore ℤ)).SCC) :
    (cayleyDigraph (Quandle.AddCore ℤ)).IsReflexiveCompleteOn C.carrier := by
  rw [Digraph.isReflexiveCompleteOn_iff]
  intro u hu v hv
  rw [Digraph.SCC.mem_carrier] at hu hv
  exact (cayleyDigraph_addCore_int_adj_iff_emod u v).mpr
    (toSCC_cayleyDigraph_addCore_int_eq_iff.mp (hu.trans hv.symm))

/-- Every strongly connected component of `cayleyDigraph (Quandle.AddCore ℤ)` induces a
complete directed subgraph. -/
theorem isCompleteDirected_induce_scc_cayleyDigraph_addCore_int
    (C : (cayleyDigraph (Quandle.AddCore ℤ)).SCC) :
    IsCompleteDirected ((cayleyDigraph (Quandle.AddCore ℤ)).induce C.carrier) :=
  isCompleteDirected_induce_iff.mpr (isReflexiveCompleteOn_scc_cayleyDigraph_addCore_int C)

/-- Every weakly connected component of `cayleyDigraph (Quandle.AddCore ℤ)` induces a complete
directed subgraph. -/
theorem isCompleteDirected_induce_wcc_cayleyDigraph_addCore_int
    (W : (cayleyDigraph (Quandle.AddCore ℤ)).WCC) :
    IsCompleteDirected ((cayleyDigraph (Quandle.AddCore ℤ)).induce W.carrier) := by
  obtain ⟨a, rfl⟩ := (cayleyDigraph (Quandle.AddCore ℤ)).toWCC_surjective W
  rw [isSymmetric_carrier_toWCC_eq isSymmetric_cayleyDigraph_addCore_int]
  exact isCompleteDirected_induce_scc_cayleyDigraph_addCore_int _

/-- An element `a : Quandle.AddCore ℤ` belongs to the strongly connected component `C` if and
only if `a.val % 2` matches the parity index `sccEquiv_cayleyDigraph_addCore_int C`. -/
theorem mem_carrier_scc_addCore_int_iff
    (C : (cayleyDigraph (Quandle.AddCore ℤ)).SCC) (a : Quandle.AddCore ℤ) :
    a ∈ C.carrier ↔ a.val % 2 = ((sccEquiv_cayleyDigraph_addCore_int C).val : ℤ) := by
  obtain ⟨x, rfl⟩ := (cayleyDigraph (Quandle.AddCore ℤ)).toSCC_surjective C
  rw [Digraph.SCC.mem_carrier, toSCC_cayleyDigraph_addCore_int_eq_iff,
    sccEquiv_cayleyDigraph_addCore_int_toSCC]
  split_ifs with hx <;> omega

/-- Canonical bijection between the carrier of any strongly connected component `C` of
`cayleyDigraph (Quandle.AddCore ℤ)` and `ℤ`. -/
def sccCarrierEquivInt_cayleyDigraph_addCore_int
    (C : (cayleyDigraph (Quandle.AddCore ℤ)).SCC) : C.carrier ≃ ℤ where
  toFun x := (x.1.val - ((sccEquiv_cayleyDigraph_addCore_int C).val : ℤ)) / 2
  invFun k :=
    ⟨Quandle.AddCore.ofVal (2 * k + ((sccEquiv_cayleyDigraph_addCore_int C).val : ℤ)),
      (mem_carrier_scc_addCore_int_iff C _).mpr (by rw [Quandle.AddCore.val_ofVal]; omega)⟩
  left_inv x := by
    apply Subtype.ext
    apply Quandle.AddCore.ext
    rw [Quandle.AddCore.val_ofVal]
    have hx := (mem_carrier_scc_addCore_int_iff C x.1).mp x.2
    have hdvd : (2 : ℤ) ∣ x.1.val - ((sccEquiv_cayleyDigraph_addCore_int C).val : ℤ) := by omega
    rw [Int.mul_ediv_cancel' hdvd]
    omega
  right_inv k := by
    change ((Quandle.AddCore.ofVal (2 * k + ((sccEquiv_cayleyDigraph_addCore_int C).val : ℤ))).val -
        ((sccEquiv_cayleyDigraph_addCore_int C).val : ℤ)) / 2 = k
    rw [Quandle.AddCore.val_ofVal]
    have hsub : 2 * k + ((sccEquiv_cayleyDigraph_addCore_int C).val : ℤ) -
        ((sccEquiv_cayleyDigraph_addCore_int C).val : ℤ) = 2 * k := by omega
    rw [hsub]
    omega

/-- Forward evaluation of `sccCarrierEquivInt_cayleyDigraph_addCore_int`. -/
@[simp] theorem sccCarrierEquivInt_cayleyDigraph_addCore_int_apply
    (C : (cayleyDigraph (Quandle.AddCore ℤ)).SCC) (x : C.carrier) :
    sccCarrierEquivInt_cayleyDigraph_addCore_int C x =
      (x.1.val - ((sccEquiv_cayleyDigraph_addCore_int C).val : ℤ)) / 2 := rfl

/-- Inverse evaluation of `sccCarrierEquivInt_cayleyDigraph_addCore_int`. -/
@[simp] theorem sccCarrierEquivInt_cayleyDigraph_addCore_int_symm_apply
    (C : (cayleyDigraph (Quandle.AddCore ℤ)).SCC) (k : ℤ) :
    ((sccCarrierEquivInt_cayleyDigraph_addCore_int C).symm k : Quandle.AddCore ℤ) =
      Quandle.AddCore.ofVal (2 * k + ((sccEquiv_cayleyDigraph_addCore_int C).val : ℤ)) := rfl

/-- Every strongly connected component of `cayleyDigraph (Quandle.AddCore ℤ)` has a countably
infinite vertex set. -/
theorem countable_infinite_scc_cayleyDigraph_addCore_int
    (C : (cayleyDigraph (Quandle.AddCore ℤ)).SCC) :
    Countable C.carrier ∧ Infinite C.carrier := by
  let e := sccCarrierEquivInt_cayleyDigraph_addCore_int C
  exact ⟨e.countable_iff.mpr inferInstance, e.infinite_iff.mpr inferInstance⟩

/-- Every weakly connected component of `cayleyDigraph (Quandle.AddCore ℤ)` has a countably
infinite vertex set. -/
theorem countable_infinite_wcc_cayleyDigraph_addCore_int
    (W : (cayleyDigraph (Quandle.AddCore ℤ)).WCC) :
    Countable W.carrier ∧ Infinite W.carrier := by
  obtain ⟨a, rfl⟩ := (cayleyDigraph (Quandle.AddCore ℤ)).toWCC_surjective W
  rw [isSymmetric_carrier_toWCC_eq isSymmetric_cayleyDigraph_addCore_int]
  exact countable_infinite_scc_cayleyDigraph_addCore_int _

/-- Explicit digraph isomorphism from the subdigraph induced on any strongly connected component
of `cayleyDigraph (Quandle.AddCore ℤ)` to the complete digraph `⊤ : Digraph ℤ`. -/
def isoTop_induce_scc_cayleyDigraph_addCore_int
    (C : (cayleyDigraph (Quandle.AddCore ℤ)).SCC) :
    ((cayleyDigraph (Quandle.AddCore ℤ)).induce C.carrier).Iso (⊤ : Digraph ℤ) where
  toEquiv := sccCarrierEquivInt_cayleyDigraph_addCore_int C
  map_rel_iff' {u v} := by
    have htop : (cayleyDigraph (Quandle.AddCore ℤ)).induce C.carrier = ⊤ :=
      isCompleteDirected_iff.mp (isCompleteDirected_induce_scc_cayleyDigraph_addCore_int C)
    simp [htop]

/-- Forward evaluation of `isoTop_induce_scc_cayleyDigraph_addCore_int`. -/
@[simp] theorem isoTop_induce_scc_cayleyDigraph_addCore_int_apply
    (C : (cayleyDigraph (Quandle.AddCore ℤ)).SCC) (x : C.carrier) :
    isoTop_induce_scc_cayleyDigraph_addCore_int C x =
      sccCarrierEquivInt_cayleyDigraph_addCore_int C x := rfl

/-- Inverse evaluation of `isoTop_induce_scc_cayleyDigraph_addCore_int`. -/
@[simp] theorem isoTop_induce_scc_cayleyDigraph_addCore_int_symm_apply
    (C : (cayleyDigraph (Quandle.AddCore ℤ)).SCC) (k : ℤ) :
    ((isoTop_induce_scc_cayleyDigraph_addCore_int C).symm k : Quandle.AddCore ℤ) =
      Quandle.AddCore.ofVal (2 * k + ((sccEquiv_cayleyDigraph_addCore_int C).val : ℤ)) :=
  rfl

/-- The subdigraph induced on every strongly connected component of
`cayleyDigraph (Quandle.AddCore ℤ)` is isomorphic to `⊤ : Digraph ℤ`. -/
theorem nonempty_iso_top_induce_scc_cayleyDigraph_addCore_int
    (C : (cayleyDigraph (Quandle.AddCore ℤ)).SCC) :
    Nonempty (((cayleyDigraph (Quandle.AddCore ℤ)).induce C.carrier).Iso (⊤ : Digraph ℤ)) :=
  ⟨isoTop_induce_scc_cayleyDigraph_addCore_int C⟩

/-- The subdigraph induced on every weakly connected component of
`cayleyDigraph (Quandle.AddCore ℤ)` is isomorphic to `⊤ : Digraph ℤ`. -/
theorem nonempty_iso_top_induce_wcc_cayleyDigraph_addCore_int
    (W : (cayleyDigraph (Quandle.AddCore ℤ)).WCC) :
    Nonempty (((cayleyDigraph (Quandle.AddCore ℤ)).induce W.carrier).Iso (⊤ : Digraph ℤ)) := by
  obtain ⟨a, rfl⟩ := (cayleyDigraph (Quandle.AddCore ℤ)).toWCC_surjective W
  rw [isSymmetric_carrier_toWCC_eq isSymmetric_cayleyDigraph_addCore_int]
  exact nonempty_iso_top_induce_scc_cayleyDigraph_addCore_int _

end Takasaki

end Papers.arxiv_2604_17011
