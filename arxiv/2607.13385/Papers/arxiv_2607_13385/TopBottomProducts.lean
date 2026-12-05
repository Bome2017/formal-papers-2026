module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: George M. Bergman,
"Further thoughts on dimensions of posets", arXiv:2607.13385 (v1),
https://arxiv.org/abs/2607.13385v1. Original paper copyright (c) 2026
George M. Bergman, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Order.Dimension.Conjectures

import Mathlib.Order.Hom.WithTopBot
import Mathlib.Tactic.FinCases

/-!
# Products of Posets with Added Tops and Bottoms

Formalization of Sections 1, 2, and 3 of
George M. Bergman, *"Further thoughts on dimensions of posets"* (`arXiv:2607.13385v1`,
`re_poset_dim.tex`), under standard Lean axioms:

1. **Standing conventions and extremal-adjunction questions**:
   Bergman's finite nonempty poset convention (`Order.posetDim_pos_iff_one_lt_natCard`), the open
   questions `Order.TopTopProductDimQuestion` and
   `Order.BotTopProductDimQuestion` with universe-polymorphic, order-dual,
   and factor-swap equivalences, together with singleton sharpness witnesses at `PUnit`
   (`Order.not_forall_posetDim_withTop_prod_le_succ`,
   `Order.not_forall_posetDim_withBot_withTop_prod_le_succ`).
2. **Reduction of the classical product dimension conjectures**: the four-step two-sided
adjunction chains
   (`Order.posetDim_withBot_withTop_chain_of_topTop`,
   `Order.posetDim_add_le_prod_add_two_of_topTop`,
   `Order.posetDim_withBot_withTop_chain_of_botTop`,
   `Order.posetDim_add_le_prod_add_two_of_botTop`) and the conditional implications
   `Order.posetProductDimConjecture_of_topTop`, `Order.posetProductDimConjecture_of_botTop`,
   `Order.posetProductDimConjecture_of_topTop_or_botTop`,
   `Order.sameBoundProductDimConjecture_of_topTop`, and
   `Order.oppositeBoundProductDimConjecture_of_botTop`.
3. **Refutation of two-sided adjunction bounds, weak-dominance analysis, generalized bounds, and
   connected reductions**: refutation of
   $\dim(P \times Q_+^+) \le \dim(P \times Q) + 1$ via $(\mathbf{2} \times \mathbf{2}) \times S_n$
   ($n \ge 3$), the upper-complement decomposition `\eqref{d.above}` (`Order.withTopProdUpper`,
   `Order.withTopProdInterior`, `Order.exists_incomparable_withTopProdUpper_interior`) and the
   $S_n$ weak-dominance counterexample (`Order.standardExampleLower`, `Order.standardExampleUpper`),
   generalized $+k$ and $+m$ implications (`Order.TopTopProductDimBound`,
   `Order.BotTopProductDimBound`, `Order.SingleTopProductDimBound`,
   `Order.SingleTopProductDimQuestion`), and reductions from the connected-poset restrictions
   (`Order.ConnectedTopTopProductDimQuestion`, `Order.ConnectedBotTopProductDimQuestion`).

## Main declarations

- `Order.posetDim_pos_iff_one_lt_natCard`: equivalence between positive poset dimension and
  cardinality $> 1$.
- `Order.TopTopProductDimQuestion`, `Order.topTopProductDimQuestion_iff_univ`,
  `Order.topTopProductDimQuestion_iff_botBot`, `Order.BotTopProductDimQuestion`,
  `Order.botTopProductDimQuestion_iff_univ`, `Order.botTopProductDimQuestion_iff_topBot`:
  top/top and bottom/top product dimension questions and their symmetries.
- `Order.not_forall_posetDim_withTop_prod_le_succ`,
  `Order.not_forall_posetDim_withBot_withTop_prod_le_succ`: singleton sharpness witnesses.
- `Order.posetDim_withBot_withTop_chain_of_topTop`,
  `Order.posetDim_add_le_prod_add_two_of_topTop`,
  `Order.posetDim_withBot_withTop_chain_of_botTop`,
  `Order.posetDim_add_le_prod_add_two_of_botTop`,
  `Order.posetProductDimConjecture_of_topTop`,
  `Order.posetProductDimConjecture_of_botTop`,
  `Order.posetProductDimConjecture_of_topTop_or_botTop`,
  `Order.sameBoundProductDimConjecture_of_topTop`,
  `Order.oppositeBoundProductDimConjecture_of_botTop`: reductions of the product dimension
  conjectures.
- `Order.posetDim_fin_two_sq_ne_of_three_le`,
  `Order.posetDim_fin_two_sq_prod_standardExample_eq_posetDim_right`,
  `Order.not_posetDim_fin_two_sq_prod_withBot_withTop_standardExample_le`,
  `Order.not_forall_posetDim_prod_withBot_withTop_le_succ`: two-sided adjunction refutation on
  $(\mathbf{2} \times \mathbf{2}) \times S_n$ ($n \ge 3$).
- `Order.withTopProdUpper`, `Order.withTopProdUpper_eq_union`, `Order.withTopProdInterior`,
  `Order.disjoint_withTopProdInterior_withTopProdUpper`,
  `Order.withTopProdInterior_union_withTopProdUpper`, `Order.not_withTopProdUpper_le_interior`,
  `Order.exists_incomparable_withTopProdUpper_interior`: upper-complement partition and
  incomparability in $P^+ \times Q^+$.
- `Order.standardExampleLower`, `Order.standardExampleUpper`,
  `Order.posetDim_standardExampleLower`, `Order.posetDim_standardExampleUpper`,
  `Order.not_standardExampleUpper_le_lower`, `Order.max_posetDim_standardExampleLower_upper_lt`:
  $S_n$ weak-dominance counterexample.
- `Order.TopTopProductDimBound`, `Order.BotTopProductDimBound`,
  `Order.SingleTopProductDimBound`, `Order.SingleTopProductDimQuestion`,
  `Order.topTopProductDimBound_imp_general`, `Order.topTopProductDimBound_imp_sameBound`,
  `Order.botTopProductDimBound_imp_general`, `Order.botTopProductDimBound_imp_oppositeBound`,
  `Order.topTopProductDimBound_of_singleTop`, `Order.botTopProductDimBound_of_singleTop`,
  `Order.posetDim_add_sub_four_mul_le_of_singleTop`: generalized $+k$ and $+m$ implications.
- `Order.ConnectedTopTopProductDimQuestion`, `Order.ConnectedBotTopProductDimQuestion`,
  `Order.posetProductDimConjecture_of_connectedTopTop`,
  `Order.sameBoundProductDimConjecture_of_connectedTopTop`,
  `Order.posetProductDimConjecture_of_connectedBotTop`,
  `Order.oppositeBoundProductDimConjecture_of_connectedBotTop`: connected-poset restrictions and
  lifts to arbitrary finite nonempty posets.

## Source correspondence

- `re_poset_dim.tex` (`arXiv:2607.13385v1`):
  - `\label{S.bkgrd}`, `\label{D.main}`: standing finite nonempty poset conventions and
    `Order.posetDim_pos_iff_one_lt_natCard`.
  - `\label{S.P+}`, `\label{d.KB}`: imported from `PaperLib.Order.Dimension.Conjectures`,
    together with `Order.topTopProductDimQuestion_iff_botBot` (final paragraph of
    `\label{D.P+}`).
  - `\label{d.P^+xQ^+?}`, `\label{d.P_+xQ^+?}`: `Order.TopTopProductDimQuestion`,
    `Order.BotTopProductDimQuestion`, `Order.not_forall_posetDim_withTop_prod_le_succ`,
    `Order.not_forall_posetDim_withBot_withTop_prod_le_succ`.
  - `\label{P.=>}`, `\label{d.P^+xQ^+=>}`:
    `Order.posetDim_withBot_withTop_chain_of_topTop`,
    `Order.posetDim_add_le_prod_add_two_of_topTop`,
    `Order.posetDim_withBot_withTop_chain_of_botTop`,
    `Order.posetDim_add_le_prod_add_two_of_botTop`,
    `Order.posetProductDimConjecture_of_topTop`, `Order.posetProductDimConjecture_of_botTop`,
    `Order.posetProductDimConjecture_of_topTop_or_botTop`,
    `Order.sameBoundProductDimConjecture_of_topTop`,
    `Order.oppositeBoundProductDimConjecture_of_botTop`.
  - `\label{S.re_P+}`:
    - Refutation of $\dim(P \times Q_+^+) \le \dim(P \times Q) + 1$:
      `Order.posetDim_fin_two_sq_ne_of_three_le`,
      `Order.posetDim_fin_two_sq_prod_standardExample_eq_posetDim_right`,
      `Order.not_posetDim_fin_two_sq_prod_withBot_withTop_standardExample_le`,
      `Order.not_forall_posetDim_prod_withBot_withTop_le_succ`.
    - `\label{d.above}` and weak-dominance analysis: `Order.withTopProdUpper`,
      `Order.withTopProdUpper_eq_union`, `Order.withTopProdInterior`,
      `Order.disjoint_withTopProdInterior_withTopProdUpper`,
      `Order.withTopProdInterior_union_withTopProdUpper`,
      `Order.not_withTopProdUpper_le_interior`,
      `Order.exists_incomparable_withTopProdUpper_interior`,
      `Order.standardExampleLower`, `Order.standardExampleUpper`,
      `Order.posetDim_standardExampleLower`, `Order.posetDim_standardExampleUpper`,
      `Order.not_standardExampleUpper_le_lower`,
      `Order.max_posetDim_standardExampleLower_upper_lt`.
    - `\label{d.PxQ^+?}` and generalized $+k$ / $+m$ remarks: `Order.TopTopProductDimBound`,
      `Order.BotTopProductDimBound`, `Order.SingleTopProductDimBound`,
      `Order.SingleTopProductDimQuestion`, `Order.topTopProductDimBound_imp_general`,
      `Order.topTopProductDimBound_imp_sameBound`, `Order.botTopProductDimBound_imp_general`,
      `Order.botTopProductDimBound_imp_oppositeBound`, `Order.topTopProductDimBound_of_singleTop`,
      `Order.botTopProductDimBound_of_singleTop`,
      `Order.posetDim_add_sub_four_mul_le_of_singleTop`.
    - Connected-poset restriction: `Order.ConnectedTopTopProductDimQuestion`,
      `Order.ConnectedBotTopProductDimQuestion`,
      `Order.posetProductDimConjecture_of_connectedTopTop`,
      `Order.sameBoundProductDimConjecture_of_connectedTopTop`,
      `Order.posetProductDimConjecture_of_connectedBotTop`,
      `Order.oppositeBoundProductDimConjecture_of_connectedBotTop`.

## Formalization Notes

In Section 3 (`re_poset_dim.tex` line 302, `arXiv:2607.13385v1`), for
$P = \mathbf{2} \times \mathbf{2}$ and $Q = S_n$ ($n > 2$), the inline equality
$\dim(P \times Q) = \dim(P) = n$ writes $\dim(P)$ in place of $\dim(Q)$ (two lines later on
line 305, the text uses $\dim(P) = 2$ and $\dim(Q) = n$ to conclude
$\dim(P \times Q_+^+) = n + 2 \not\le n + 1$); formalized via the counterexample
`Order.posetDim_fin_two_sq_ne_of_three_le` ($\dim(\mathbf{2} \times \mathbf{2}) \ne n$ for
$n \ge 3$) and repaired equality
`Order.posetDim_fin_two_sq_prod_standardExample_eq_posetDim_right`
($\dim((\mathbf{2} \times \mathbf{2}) \times S_n) = \dim(S_n) = n$).
-/

@[expose] public section

namespace Order

universe u v

/-! ### Private isomorphism and transport helpers -/

section PrivateHelpers

private def SmallCarrier (n : ℕ) : Type := Fin n

private def equivSmallCarrier (n : ℕ) : SmallCarrier n ≃ Fin n := Equiv.refl (Fin n)

private lemma exists_small_orderIso_nontrivial (P : Type u) [PartialOrder P] [Finite P]
    [Nontrivial P] :
    ∃ (P₀ : Type) (_ : PartialOrder P₀) (_ : Finite P₀) (_ : Nontrivial P₀),
      Nonempty (P ≃o P₀) := by
  obtain ⟨n, ⟨eqv⟩⟩ := Finite.exists_equiv_fin P
  let eqv' : P ≃ SmallCarrier n := eqv.trans (equivSmallCarrier n).symm
  let po : PartialOrder (SmallCarrier n) :=
    { le := fun a b ↦ eqv'.symm a ≤ eqv'.symm b
      le_refl := fun a ↦ le_refl (eqv'.symm a)
      le_trans := fun _ _ _ ↦ le_trans
      le_antisymm := fun _ _ hab hba ↦ eqv'.symm.injective (le_antisymm hab hba) }
  have hfin : Finite (SmallCarrier n) := Finite.of_equiv (Fin n) (equivSmallCarrier n).symm
  have hnt : Nontrivial (SmallCarrier n) := eqv'.nontrivial_congr.mp ‹_›
  let e : P ≃o SmallCarrier n :=
    { toEquiv := eqv'
      map_rel_iff' := fun {x y} ↦ by
        change eqv'.symm (eqv' x) ≤ eqv'.symm (eqv' y) ↔ x ≤ y
        simp only [Equiv.symm_apply_apply] }
  exact ⟨SmallCarrier n, po, hfin, hnt, ⟨e⟩⟩

private def prodOrderIsoCongr {A B C D : Type*} [Preorder A] [Preorder B]
    [Preorder C] [Preorder D] (e₁ : A ≃o B) (e₂ : C ≃o D) : A × C ≃o B × D where
  toFun ac := (e₁ ac.1, e₂ ac.2)
  invFun bd := (e₁.symm bd.1, e₂.symm bd.2)
  left_inv ac := Prod.ext (e₁.symm_apply_apply ac.1) (e₂.symm_apply_apply ac.2)
  right_inv bd := Prod.ext (e₁.apply_symm_apply bd.1) (e₂.apply_symm_apply bd.2)
  map_rel_iff' := Prod.mk_le_mk.trans (and_congr e₁.le_iff_le e₂.le_iff_le)

private def prodOrderDualIso (P Q : Type*) [LE P] [LE Q] : (P × Q)ᵒᵈ ≃o Pᵒᵈ × Qᵒᵈ where
  toFun pq := (OrderDual.toDual (OrderDual.ofDual pq).1, OrderDual.toDual (OrderDual.ofDual pq).2)
  invFun pq := OrderDual.toDual (OrderDual.ofDual pq.1, OrderDual.ofDual pq.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private def withTopPUnitOrderIsoFinTwo : WithTop PUnit.{u + 1} ≃o Fin 2 where
  toFun := WithTop.recTopCoe (1 : Fin 2) (fun _ ↦ 0)
  invFun i := if i = 0 then (PUnit.unit : WithTop PUnit.{u + 1}) else ⊤
  left_inv a := by cases a using WithTop.recTopCoe <;> rfl
  right_inv i := by fin_cases i <;> rfl
  map_rel_iff' {a b} := by
    cases a using WithTop.recTopCoe <;> cases b using WithTop.recTopCoe <;> simp

private def withBotPUnitOrderIsoFinTwo : WithBot PUnit.{u + 1} ≃o Fin 2 where
  toFun := WithBot.recBotCoe (0 : Fin 2) (fun _ ↦ 1)
  invFun i := if i = 0 then ⊥ else (PUnit.unit : WithBot PUnit.{u + 1})
  left_inv a := by cases a using WithBot.recBotCoe <;> rfl
  right_inv i := by fin_cases i <;> rfl
  map_rel_iff' {a b} := by
    cases a using WithBot.recBotCoe <;> cases b using WithBot.recBotCoe <;> simp

private lemma ulift_nontrivial {P : Type*} [Nontrivial P] : Nontrivial (ULift.{u} P) :=
  Equiv.ulift.nontrivial_congr.mpr ‹_›

private lemma posetDim_prod_le_iff_of_orderIso {A₁ A₂ B₁ B₂ P₁ P₂ Q₁ Q₂ : Type*}
    [PartialOrder A₁] [Finite A₁] [PartialOrder A₂] [Finite A₂]
    [PartialOrder B₁] [Finite B₁] [PartialOrder B₂] [Finite B₂]
    [PartialOrder P₁] [Finite P₁] [PartialOrder P₂] [Finite P₂]
    [PartialOrder Q₁] [Finite Q₁] [PartialOrder Q₂] [Finite Q₂]
    (eA : A₁ ≃o B₁) (eB : A₂ ≃o B₂) (eP : P₁ ≃o P₂) (eQ : Q₁ ≃o Q₂) (k : ℕ) :
    posetDim (A₁ × A₂) ≤ posetDim (P₁ × Q₁) + k ↔
      posetDim (B₁ × B₂) ≤ posetDim (P₂ × Q₂) + k := by
  rw [(prodOrderIsoCongr eA eB).posetDim_eq, (prodOrderIsoCongr eP eQ).posetDim_eq]

private lemma forall_poset_nontrivial_iff_univ
    (R₀ : ∀ (P Q : Type) [PartialOrder P] [Finite P] [Nontrivial P]
      [PartialOrder Q] [Finite Q] [Nontrivial Q], Prop)
    (Ruv : ∀ (P : Type u) (Q : Type v) [PartialOrder P] [Finite P] [Nontrivial P]
      [PartialOrder Q] [Finite Q] [Nontrivial Q], Prop)
    (hsmall : ∀ {P : Type u} {Q : Type v} [PartialOrder P] [Finite P] [Nontrivial P]
      [PartialOrder Q] [Finite Q] [Nontrivial Q]
      {P₀ Q₀ : Type} [PartialOrder P₀] [Finite P₀] [Nontrivial P₀]
      [PartialOrder Q₀] [Finite Q₀] [Nontrivial Q₀],
      P ≃o P₀ → Q ≃o Q₀ → R₀ P₀ Q₀ → Ruv P Q)
    (hulift : ∀ {P Q : Type} [PartialOrder P] [Finite P] [Nontrivial P]
      [PartialOrder Q] [Finite Q] [Nontrivial Q]
      [Nontrivial (ULift.{u} P)] [Nontrivial (ULift.{v} Q)],
      Ruv (ULift.{u} P) (ULift.{v} Q) → R₀ P Q) :
    (∀ (P Q : Type) [PartialOrder P] [Finite P] [Nontrivial P]
      [PartialOrder Q] [Finite Q] [Nontrivial Q], R₀ P Q) ↔
    (∀ (P : Type u) (Q : Type v) [PartialOrder P] [Finite P] [Nontrivial P]
      [PartialOrder Q] [Finite Q] [Nontrivial Q], Ruv P Q) := by
  refine ⟨fun h P Q _ _ _ _ _ _ ↦ ?_, fun h P Q _ _ _ _ _ _ ↦ ?_⟩
  · obtain ⟨P₀, _, _, _, ⟨eP⟩⟩ := exists_small_orderIso_nontrivial P
    obtain ⟨Q₀, _, _, _, ⟨eQ⟩⟩ := exists_small_orderIso_nontrivial Q
    exact hsmall eP eQ (h P₀ Q₀)
  · have : Nontrivial (ULift.{u} P) := ulift_nontrivial
    have : Nontrivial (ULift.{v} Q) := ulift_nontrivial
    exact hulift (h (ULift.{u} P) (ULift.{v} Q))

private lemma posetDim_withTop_prod_withTop_of_isBot {P Q : Type*} [PartialOrder P] [Finite P]
    [Nontrivial P] [PartialOrder Q] [Finite Q] [Nontrivial Q]
    (hbP : ∃ b : P, IsBot b) (hbQ : ∃ b : Q, IsBot b) :
    posetDim P + posetDim Q = posetDim (WithTop P × WithTop Q) := by
  obtain ⟨bP, hbP⟩ := hbP; obtain ⟨bQ, hbQ⟩ := hbQ
  have hbP' : ∃ b : WithTop P, IsBot b :=
    ⟨(bP : WithTop P), WithTop.recTopCoe le_top (fun y ↦ WithTop.coe_le_coe.mpr (hbP y))⟩
  have hbQ' : ∃ b : WithTop Q, IsBot b :=
    ⟨(bQ : WithTop Q), WithTop.recTopCoe le_top (fun y ↦ WithTop.coe_le_coe.mpr (hbQ y))⟩
  rw [posetDim_prod_of_exists_isBot_isTop hbP' ⟨⊤, isTop_top⟩ hbQ' ⟨⊤, isTop_top⟩,
    posetDim_withTop_of_nontrivial P, posetDim_withTop_of_nontrivial Q]

private lemma posetDim_withBot_prod_withBot_of_isTop {P Q : Type*} [PartialOrder P] [Finite P]
    [Nontrivial P] [PartialOrder Q] [Finite Q] [Nontrivial Q]
    (htP : ∃ t : P, IsTop t) (htQ : ∃ t : Q, IsTop t) :
    posetDim P + posetDim Q = posetDim (WithBot P × WithBot Q) := by
  obtain ⟨tP, htP⟩ := htP; obtain ⟨tQ, htQ⟩ := htQ
  have htP' : ∃ t : WithBot P, IsTop t :=
    ⟨(tP : WithBot P), WithBot.recBotCoe bot_le (fun y ↦ WithBot.coe_le_coe.mpr (htP y))⟩
  have htQ' : ∃ t : WithBot Q, IsTop t :=
    ⟨(tQ : WithBot Q), WithBot.recBotCoe bot_le (fun y ↦ WithBot.coe_le_coe.mpr (htQ y))⟩
  rw [posetDim_prod_of_exists_isBot_isTop ⟨⊥, isBot_bot⟩ htP' ⟨⊥, isBot_bot⟩ htQ',
    posetDim_withBot_of_nontrivial P, posetDim_withBot_of_nontrivial Q]

private lemma posetDim_withTop_prod_withBot_of_isBot_isTop {P Q : Type*} [PartialOrder P]
    [Finite P] [Nontrivial P] [PartialOrder Q] [Finite Q] [Nontrivial Q]
    (hbP : ∃ b : P, IsBot b) (htQ : ∃ t : Q, IsTop t) :
    posetDim P + posetDim Q = posetDim (WithTop P × WithBot Q) := by
  obtain ⟨bP, hbP⟩ := hbP; obtain ⟨tQ, htQ⟩ := htQ
  have hbP' : ∃ b : WithTop P, IsBot b :=
    ⟨(bP : WithTop P), WithTop.recTopCoe le_top (fun y ↦ WithTop.coe_le_coe.mpr (hbP y))⟩
  have htQ' : ∃ t : WithBot Q, IsTop t :=
    ⟨(tQ : WithBot Q), WithBot.recBotCoe bot_le (fun y ↦ WithBot.coe_le_coe.mpr (htQ y))⟩
  rw [posetDim_prod_of_exists_isBot_isTop hbP' ⟨⊤, isTop_top⟩ ⟨⊥, isBot_bot⟩ htQ',
    posetDim_withTop_of_nontrivial P, posetDim_withBot_of_nontrivial Q]

private lemma posetDim_withBot_prod_withTop_of_isTop_isBot {P Q : Type*} [PartialOrder P]
    [Finite P] [Nontrivial P] [PartialOrder Q] [Finite Q] [Nontrivial Q]
    (htP : ∃ t : P, IsTop t) (hbQ : ∃ b : Q, IsBot b) :
    posetDim P + posetDim Q = posetDim (WithBot P × WithTop Q) := by
  rw [Nat.add_comm, posetDim_prod_comm (WithBot P) (WithTop Q)]
  exact posetDim_withTop_prod_withBot_of_isBot_isTop hbQ htP

private lemma posetDim_withBot_prod_withBot_eq_dual (P Q : Type*)
    [PartialOrder P] [Finite P] [PartialOrder Q] [Finite Q] :
    posetDim (WithBot P × WithBot Q) = posetDim (WithTop Pᵒᵈ × WithTop Qᵒᵈ) := by
  have h1 : posetDim (WithBot P × WithBot Q) = posetDim (WithBot P × WithBot Q)ᵒᵈ :=
    (posetDim_orderDual _).symm
  let e : (WithBot P × WithBot Q)ᵒᵈ ≃o WithTop Pᵒᵈ × WithTop Qᵒᵈ :=
    (prodOrderDualIso (WithBot P) (WithBot Q)).trans
      (prodOrderIsoCongr (WithTop.toDualBotEquiv (α := P)).symm
        (WithTop.toDualBotEquiv (α := Q)).symm)
  exact h1.trans e.posetDim_eq

private lemma posetDim_withTop_prod_withTop_eq_dual (P Q : Type*)
    [PartialOrder P] [Finite P] [PartialOrder Q] [Finite Q] :
    posetDim (WithTop P × WithTop Q) = posetDim (WithBot Pᵒᵈ × WithBot Qᵒᵈ) := by
  have h1 : posetDim (WithTop P × WithTop Q) = posetDim (WithTop P × WithTop Q)ᵒᵈ :=
    (posetDim_orderDual _).symm
  let e : (WithTop P × WithTop Q)ᵒᵈ ≃o WithBot Pᵒᵈ × WithBot Qᵒᵈ :=
    (prodOrderDualIso (WithTop P) (WithTop Q)).trans
      (prodOrderIsoCongr (WithBot.toDualTopEquiv (α := P)).symm
        (WithBot.toDualTopEquiv (α := Q)).symm)
  exact h1.trans e.posetDim_eq

private lemma posetDim_prod_dual (P Q : Type*)
    [PartialOrder P] [Finite P] [PartialOrder Q] [Finite Q] :
    posetDim (Pᵒᵈ × Qᵒᵈ) = posetDim (P × Q) :=
  (prodOrderDualIso P Q).symm.posetDim_eq.trans (posetDim_orderDual (P × Q))

private lemma posetDim_withBot_prod_eq_dual (P Q : Type*)
    [PartialOrder P] [Finite P] [PartialOrder Q] [Finite Q] :
    posetDim (P × WithBot Q) = posetDim (Pᵒᵈ × WithTop Qᵒᵈ) := by
  have h1 : posetDim (P × WithBot Q) = posetDim (P × WithBot Q)ᵒᵈ :=
    (posetDim_orderDual _).symm
  let e : (P × WithBot Q)ᵒᵈ ≃o Pᵒᵈ × WithTop Qᵒᵈ :=
    (prodOrderDualIso P (WithBot Q)).trans
      (prodOrderIsoCongr (OrderIso.refl Pᵒᵈ) (WithTop.toDualBotEquiv (α := Q)).symm)
  exact h1.trans e.posetDim_eq

private lemma one_lt_natCard_iff_nontrivial (P : Type*) [Finite P] :
    1 < Nat.card P ↔ Nontrivial P := by
  have := Fintype.ofFinite P
  rw [Nat.card_eq_fintype_card, Fintype.one_lt_card_iff_nontrivial]

private lemma posetDim_add_sub_le_of_subsingleton_left (P Q : Type*) [PartialOrder P]
    [Nonempty P] [Subsingleton P] [PartialOrder Q] [Finite Q] (c : ℕ) :
    (posetDim P : ℤ) + posetDim Q - (c : ℤ) ≤ posetDim (P × Q) := by
  have hle := posetDim_right_le_prod P Q
  rw [posetDim_of_subsingleton P]
  omega

private lemma posetDim_add_sub_le_of_subsingleton_right (P Q : Type*) [PartialOrder P] [Finite P]
    [PartialOrder Q] [Nonempty Q] [Subsingleton Q] (c : ℕ) :
    (posetDim P : ℤ) + posetDim Q - (c : ℤ) ≤ posetDim (P × Q) := by
  have hle := posetDim_left_le_prod P Q
  rw [posetDim_of_subsingleton Q]
  omega

private lemma topTop_iff_univ_aux (k : ℕ) :
    (∀ (P Q : Type) [PartialOrder P] [Finite P] [Nontrivial P]
      [PartialOrder Q] [Finite Q] [Nontrivial Q],
      posetDim (WithTop P × WithTop Q) ≤ posetDim (P × Q) + k) ↔
    (∀ (P : Type u) (Q : Type v) [PartialOrder P] [Finite P] [Nontrivial P]
      [PartialOrder Q] [Finite Q] [Nontrivial Q],
      posetDim (WithTop P × WithTop Q) ≤ posetDim (P × Q) + k) :=
  forall_poset_nontrivial_iff_univ
    (fun P Q _ _ _ _ _ _ ↦ posetDim (WithTop P × WithTop Q) ≤ posetDim (P × Q) + k)
    (fun P Q _ _ _ _ _ _ ↦ posetDim (WithTop P × WithTop Q) ≤ posetDim (P × Q) + k)
    (fun eP eQ h ↦
      (posetDim_prod_le_iff_of_orderIso eP.withTopCongr eQ.withTopCongr eP eQ k).mpr h)
    (fun {P Q _ _ _ _ _ _ _ _} h ↦
      (posetDim_prod_le_iff_of_orderIso (ULift.orderIso.{u} : ULift.{u} P ≃o P).withTopCongr
        (ULift.orderIso.{v} : ULift.{v} Q ≃o Q).withTopCongr
        (ULift.orderIso.{u} : ULift.{u} P ≃o P)
        (ULift.orderIso.{v} : ULift.{v} Q ≃o Q) k).mp h)

private lemma topTop_iff_botBot_aux (k : ℕ) :
    (∀ (P Q : Type) [PartialOrder P] [Finite P] [Nontrivial P]
      [PartialOrder Q] [Finite Q] [Nontrivial Q],
      posetDim (WithTop P × WithTop Q) ≤ posetDim (P × Q) + k) ↔
    (∀ (P Q : Type) [PartialOrder P] [Finite P] [Nontrivial P]
      [PartialOrder Q] [Finite Q] [Nontrivial Q],
      posetDim (WithBot P × WithBot Q) ≤ posetDim (P × Q) + k) := by
  refine ⟨fun h P Q _ _ _ _ _ _ ↦ ?_, fun h P Q _ _ _ _ _ _ ↦ ?_⟩
  · rw [posetDim_withBot_prod_withBot_eq_dual, ← posetDim_prod_dual P Q]; exact h Pᵒᵈ Qᵒᵈ
  · rw [posetDim_withTop_prod_withTop_eq_dual, ← posetDim_prod_dual P Q]; exact h Pᵒᵈ Qᵒᵈ

private lemma botTop_iff_univ_aux (k : ℕ) :
    (∀ (P Q : Type) [PartialOrder P] [Finite P] [Nontrivial P]
      [PartialOrder Q] [Finite Q] [Nontrivial Q],
      posetDim (WithBot P × WithTop Q) ≤ posetDim (P × Q) + k) ↔
    (∀ (P : Type u) (Q : Type v) [PartialOrder P] [Finite P] [Nontrivial P]
      [PartialOrder Q] [Finite Q] [Nontrivial Q],
      posetDim (WithBot P × WithTop Q) ≤ posetDim (P × Q) + k) :=
  forall_poset_nontrivial_iff_univ
    (fun P Q _ _ _ _ _ _ ↦ posetDim (WithBot P × WithTop Q) ≤ posetDim (P × Q) + k)
    (fun P Q _ _ _ _ _ _ ↦ posetDim (WithBot P × WithTop Q) ≤ posetDim (P × Q) + k)
    (fun eP eQ h ↦
      (posetDim_prod_le_iff_of_orderIso eP.withBotCongr eQ.withTopCongr eP eQ k).mpr h)
    (fun {P Q _ _ _ _ _ _ _ _} h ↦
      (posetDim_prod_le_iff_of_orderIso (ULift.orderIso.{u} : ULift.{u} P ≃o P).withBotCongr
        (ULift.orderIso.{v} : ULift.{v} Q ≃o Q).withTopCongr
        (ULift.orderIso.{u} : ULift.{u} P ≃o P)
        (ULift.orderIso.{v} : ULift.{v} Q ≃o Q) k).mp h)

private lemma botTop_iff_topBot_aux (k : ℕ) :
    (∀ (P Q : Type) [PartialOrder P] [Finite P] [Nontrivial P]
      [PartialOrder Q] [Finite Q] [Nontrivial Q],
      posetDim (WithBot P × WithTop Q) ≤ posetDim (P × Q) + k) ↔
    (∀ (P Q : Type) [PartialOrder P] [Finite P] [Nontrivial P]
      [PartialOrder Q] [Finite Q] [Nontrivial Q],
      posetDim (WithTop P × WithBot Q) ≤ posetDim (P × Q) + k) := by
  refine ⟨fun h P Q _ _ _ _ _ _ ↦ ?_, fun h P Q _ _ _ _ _ _ ↦ ?_⟩
  · rw [posetDim_prod_comm (WithTop P) (WithBot Q), posetDim_prod_comm P Q]; exact h Q P
  · rw [posetDim_prod_comm (WithBot P) (WithTop Q), posetDim_prod_comm P Q]; exact h Q P

end PrivateHelpers

/-! ### Standing conventions and extremal-adjunction questions -/

section Questions

/-- A finite partial order has positive order dimension if and only if its cardinality exceeds
$1$. -/
theorem posetDim_pos_iff_one_lt_natCard {P : Type*} [PartialOrder P] [Finite P] :
    0 < posetDim P ↔ 1 < Nat.card P :=
  posetDim_pos_iff.trans (one_lt_natCard_iff_nontrivial P).symm

/-- **Top-top product dimension question**: for all finite partial orders $P$ and $Q$ of
cardinality $> 1$, must $\dim(P^+ \times Q^+) \le \dim(P \times Q) + 1$? -/
def TopTopProductDimQuestion : Prop :=
  ∀ (P Q : Type) [PartialOrder P] [Finite P] [Nontrivial P]
    [PartialOrder Q] [Finite Q] [Nontrivial Q],
    posetDim (WithTop P × WithTop Q) ≤ posetDim (P × Q) + 1

lemma topTopProductDimQuestion_def :
    TopTopProductDimQuestion =
      ∀ (P Q : Type) [PartialOrder P] [Finite P] [Nontrivial P]
        [PartialOrder Q] [Finite Q] [Nontrivial Q],
        posetDim (WithTop P × WithTop Q) ≤ posetDim (P × Q) + 1 := rfl

@[grind =]
lemma topTopProductDimQuestion_iff :
    TopTopProductDimQuestion ↔
      ∀ (P Q : Type) [PartialOrder P] [Finite P] [Nontrivial P]
        [PartialOrder Q] [Finite Q] [Nontrivial Q],
        posetDim (WithTop P × WithTop Q) ≤ posetDim (P × Q) + 1 := Iff.rfl

/-- Universe-polymorphic characterization of `Order.TopTopProductDimQuestion` over arbitrary
universes `u` and `v`. -/
theorem topTopProductDimQuestion_iff_univ :
    TopTopProductDimQuestion ↔
      ∀ (P : Type u) (Q : Type v) [PartialOrder P] [Finite P] [Nontrivial P]
        [PartialOrder Q] [Finite Q] [Nontrivial Q],
        posetDim (WithTop P × WithTop Q) ≤ posetDim (P × Q) + 1 :=
  topTop_iff_univ_aux 1

/-- Universe-polymorphic elimination of `Order.TopTopProductDimQuestion`. -/
theorem TopTopProductDimQuestion.le_posetDim_withTop_prod (h : TopTopProductDimQuestion)
    (P : Type u) (Q : Type v) [PartialOrder P] [Finite P] [Nontrivial P]
    [PartialOrder Q] [Finite Q] [Nontrivial Q] :
    posetDim (WithTop P × WithTop Q) ≤ posetDim (P × Q) + 1 :=
  topTopProductDimQuestion_iff_univ.mp h P Q

/-- **Order-dual equivalence for bottom adjunctions**: `Order.TopTopProductDimQuestion` holds if
and only if $\dim(P_+ \times Q_+) \le \dim(P \times Q) + 1$ for all finite partial orders $P, Q$
of cardinality $> 1$. -/
theorem topTopProductDimQuestion_iff_botBot :
    TopTopProductDimQuestion ↔
      ∀ (P Q : Type) [PartialOrder P] [Finite P] [Nontrivial P]
        [PartialOrder Q] [Finite Q] [Nontrivial Q],
        posetDim (WithBot P × WithBot Q) ≤ posetDim (P × Q) + 1 :=
  topTop_iff_botBot_aux 1

/-- Universe-polymorphic elimination of `Order.TopTopProductDimQuestion` in the bottom-adjunction
form $\dim(P_+ \times Q_+) \le \dim(P \times Q) + 1$. -/
theorem TopTopProductDimQuestion.le_posetDim_withBot_prod (h : TopTopProductDimQuestion)
    (P : Type u) (Q : Type v) [PartialOrder P] [Finite P] [Nontrivial P]
    [PartialOrder Q] [Finite Q] [Nontrivial Q] :
    posetDim (WithBot P × WithBot Q) ≤ posetDim (P × Q) + 1 := by
  rw [posetDim_withBot_prod_withBot_eq_dual, ← posetDim_prod_dual P Q]
  exact h.le_posetDim_withTop_prod Pᵒᵈ Qᵒᵈ

/-- **Bottom-top product dimension question**: for all finite partial orders $P$ and $Q$ of
cardinality $> 1$, must $\dim(P_+ \times Q^+) \le \dim(P \times Q) + 1$? -/
def BotTopProductDimQuestion : Prop :=
  ∀ (P Q : Type) [PartialOrder P] [Finite P] [Nontrivial P]
    [PartialOrder Q] [Finite Q] [Nontrivial Q],
    posetDim (WithBot P × WithTop Q) ≤ posetDim (P × Q) + 1

lemma botTopProductDimQuestion_def :
    BotTopProductDimQuestion =
      ∀ (P Q : Type) [PartialOrder P] [Finite P] [Nontrivial P]
        [PartialOrder Q] [Finite Q] [Nontrivial Q],
        posetDim (WithBot P × WithTop Q) ≤ posetDim (P × Q) + 1 := rfl

@[grind =]
lemma botTopProductDimQuestion_iff :
    BotTopProductDimQuestion ↔
      ∀ (P Q : Type) [PartialOrder P] [Finite P] [Nontrivial P]
        [PartialOrder Q] [Finite Q] [Nontrivial Q],
        posetDim (WithBot P × WithTop Q) ≤ posetDim (P × Q) + 1 := Iff.rfl

/-- Universe-polymorphic characterization of `Order.BotTopProductDimQuestion` over arbitrary
universes `u` and `v`. -/
theorem botTopProductDimQuestion_iff_univ :
    BotTopProductDimQuestion ↔
      ∀ (P : Type u) (Q : Type v) [PartialOrder P] [Finite P] [Nontrivial P]
        [PartialOrder Q] [Finite Q] [Nontrivial Q],
        posetDim (WithBot P × WithTop Q) ≤ posetDim (P × Q) + 1 :=
  botTop_iff_univ_aux 1

/-- Universe-polymorphic elimination of `Order.BotTopProductDimQuestion`. -/
theorem BotTopProductDimQuestion.le_posetDim_withBot_withTop_prod (h : BotTopProductDimQuestion)
    (P : Type u) (Q : Type v) [PartialOrder P] [Finite P] [Nontrivial P]
    [PartialOrder Q] [Finite Q] [Nontrivial Q] :
    posetDim (WithBot P × WithTop Q) ≤ posetDim (P × Q) + 1 :=
  botTopProductDimQuestion_iff_univ.mp h P Q

/-- **Factor-swap equivalence**: `Order.BotTopProductDimQuestion` holds if and only if
$\dim(P^+ \times Q_+) \le \dim(P \times Q) + 1$ for all finite partial orders $P, Q$ of
cardinality $> 1$. -/
theorem botTopProductDimQuestion_iff_topBot :
    BotTopProductDimQuestion ↔
      ∀ (P Q : Type) [PartialOrder P] [Finite P] [Nontrivial P]
        [PartialOrder Q] [Finite Q] [Nontrivial Q],
        posetDim (WithTop P × WithBot Q) ≤ posetDim (P × Q) + 1 :=
  botTop_iff_topBot_aux 1

/-- Universe-polymorphic elimination of `Order.BotTopProductDimQuestion` in the swapped form
$\dim(P^+ \times Q_+) \le \dim(P \times Q) + 1$. -/
theorem BotTopProductDimQuestion.le_posetDim_withTop_withBot_prod (h : BotTopProductDimQuestion)
    (P : Type u) (Q : Type v) [PartialOrder P] [Finite P] [Nontrivial P]
    [PartialOrder Q] [Finite Q] [Nontrivial Q] :
    posetDim (WithTop P × WithBot Q) ≤ posetDim (P × Q) + 1 := by
  rw [posetDim_prod_comm (WithTop P) (WithBot Q), posetDim_prod_comm P Q]
  exact h.le_posetDim_withBot_withTop_prod Q P

/-- For singletons, `WithTop PUnit × WithTop PUnit` is order-isomorphic to $\mathbf{2} \times
\mathbf{2}$ and therefore has order dimension $2$. -/
theorem posetDim_withTop_punit_prod_withTop_punit :
    posetDim (WithTop PUnit.{u + 1} × WithTop PUnit.{v + 1}) = 2 := by
  have heq : posetDim (WithTop PUnit.{u + 1} × WithTop PUnit.{v + 1}) = posetDim (Fin 2 × Fin 2) :=
    (prodOrderIsoCongr withTopPUnitOrderIsoFinTwo withTopPUnitOrderIsoFinTwo).posetDim_eq
  exact heq.trans posetDim_fin_two_prod_fin_two

/-- Singleton sharpness witness for `Order.TopTopProductDimQuestion`:
$\dim(\mathbf{1}^+ \times \mathbf{1}^+) = 2 \not\le 1 = \dim(\mathbf{1} \times \mathbf{1}) + 1$.
-/
theorem not_posetDim_withTop_punit_prod_le_succ :
    ¬ (posetDim (WithTop PUnit.{u + 1} × WithTop PUnit.{v + 1}) ≤
      posetDim (PUnit.{u + 1} × PUnit.{v + 1}) + 1) := by
  rw [posetDim_withTop_punit_prod_withTop_punit,
    posetDim_of_subsingleton (PUnit.{u + 1} × PUnit.{v + 1})]
  omega

/-- The cardinality $> 1$ (`Nontrivial`) hypothesis in `Order.TopTopProductDimQuestion` cannot be
dropped to `[Nonempty]`. -/
theorem not_forall_posetDim_withTop_prod_le_succ :
    ¬ ∀ (P Q : Type) [PartialOrder P] [Finite P] [Nonempty P]
      [PartialOrder Q] [Finite Q] [Nonempty Q],
      posetDim (WithTop P × WithTop Q) ≤ posetDim (P × Q) + 1 := fun h ↦
  not_posetDim_withTop_punit_prod_le_succ.{0, 0} (h PUnit PUnit)

/-- For singletons, `WithBot PUnit × WithTop PUnit` is order-isomorphic to $\mathbf{2} \times
\mathbf{2}$ and therefore has order dimension $2$. -/
theorem posetDim_withBot_punit_prod_withTop_punit :
    posetDim (WithBot PUnit.{u + 1} × WithTop PUnit.{v + 1}) = 2 := by
  have heq : posetDim (WithBot PUnit.{u + 1} × WithTop PUnit.{v + 1}) = posetDim (Fin 2 × Fin 2) :=
    (prodOrderIsoCongr withBotPUnitOrderIsoFinTwo withTopPUnitOrderIsoFinTwo).posetDim_eq
  exact heq.trans posetDim_fin_two_prod_fin_two

/-- Singleton sharpness witness for `Order.BotTopProductDimQuestion`:
$\dim(\mathbf{1}_+ \times \mathbf{1}^+) = 2 \not\le 1 = \dim(\mathbf{1} \times \mathbf{1}) + 1$.
-/
theorem not_posetDim_withBot_punit_prod_le_succ :
    ¬ (posetDim (WithBot PUnit.{u + 1} × WithTop PUnit.{v + 1}) ≤
      posetDim (PUnit.{u + 1} × PUnit.{v + 1}) + 1) := by
  rw [posetDim_withBot_punit_prod_withTop_punit,
    posetDim_of_subsingleton (PUnit.{u + 1} × PUnit.{v + 1})]
  omega

/-- The cardinality $> 1$ (`Nontrivial`) hypothesis in `Order.BotTopProductDimQuestion` cannot be
dropped to `[Nonempty]`. -/
theorem not_forall_posetDim_withBot_withTop_prod_le_succ :
    ¬ ∀ (P Q : Type) [PartialOrder P] [Finite P] [Nonempty P]
      [PartialOrder Q] [Finite Q] [Nonempty Q],
      posetDim (WithBot P × WithTop Q) ≤ posetDim (P × Q) + 1 := fun h ↦
  not_posetDim_withBot_punit_prod_le_succ.{0, 0} (h PUnit PUnit)

end Questions

/-! ### Conditional implications to the product dimension conjectures -/

section Implications

/-- Explicit four-step chain under `Order.TopTopProductDimQuestion` for finite partial orders $P$
and $Q$ of cardinality $> 1$:
$\dim(P) + \dim(Q) = \dim(P_+^+) + \dim(Q_+^+) = \dim(P_+^+ \times Q_+^+) \le
\dim(P_+ \times Q_+) + 1 \le \dim(P \times Q) + 2$. -/
theorem posetDim_withBot_withTop_chain_of_topTop (h : TopTopProductDimQuestion)
    (P : Type u) (Q : Type v) [PartialOrder P] [Finite P] [Nontrivial P]
    [PartialOrder Q] [Finite Q] [Nontrivial Q] :
    posetDim P + posetDim Q =
        posetDim (WithBot (WithTop P)) + posetDim (WithBot (WithTop Q)) ∧
      posetDim (WithBot (WithTop P)) + posetDim (WithBot (WithTop Q)) =
        posetDim (WithBot (WithTop P) × WithBot (WithTop Q)) ∧
      posetDim (WithBot (WithTop P) × WithBot (WithTop Q)) ≤
        posetDim (WithBot P × WithBot Q) + 1 ∧
      posetDim (WithBot P × WithBot Q) + 1 ≤ posetDim (P × Q) + 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [posetDim_withBot_withTop_of_nontrivial P, posetDim_withBot_withTop_of_nontrivial Q]
  · exact (posetDim_prod_of_boundedOrder (WithBot (WithTop P)) (WithBot (WithTop Q))).symm
  · let e : WithBot (WithTop P) × WithBot (WithTop Q) ≃o
        WithTop (WithBot P) × WithTop (WithBot Q) :=
      prodOrderIsoCongr (OrderIso.withBotWithTop P) (OrderIso.withBotWithTop Q)
    rw [e.posetDim_eq]
    exact h.le_posetDim_withTop_prod (WithBot P) (WithBot Q)
  · exact Nat.add_le_add_right (h.le_posetDim_withBot_prod P Q) 1

/-- Under `Order.TopTopProductDimQuestion`, every pair of finite partial orders $P$ and $Q$ of
cardinality $> 1$ satisfies $\dim(P) + \dim(Q) \le \dim(P \times Q) + 2$. -/
theorem posetDim_add_le_prod_add_two_of_topTop (h : TopTopProductDimQuestion)
    (P : Type u) (Q : Type v) [PartialOrder P] [Finite P] [Nontrivial P]
    [PartialOrder Q] [Finite Q] [Nontrivial Q] :
    posetDim P + posetDim Q ≤ posetDim (P × Q) + 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := posetDim_withBot_withTop_chain_of_topTop h P Q
  omega

/-- Explicit four-step chain under `Order.BotTopProductDimQuestion` for finite partial orders $P$
and $Q$ of cardinality $> 1$:
$\dim(P) + \dim(Q) = \dim(P_+^+) + \dim(Q_+^+) = \dim(P_+^+ \times Q_+^+) \le
\dim(P^+ \times Q_+) + 1 \le \dim(P \times Q) + 2$. -/
theorem posetDim_withBot_withTop_chain_of_botTop (h : BotTopProductDimQuestion)
    (P : Type u) (Q : Type v) [PartialOrder P] [Finite P] [Nontrivial P]
    [PartialOrder Q] [Finite Q] [Nontrivial Q] :
    posetDim P + posetDim Q =
        posetDim (WithBot (WithTop P)) + posetDim (WithBot (WithTop Q)) ∧
      posetDim (WithBot (WithTop P)) + posetDim (WithBot (WithTop Q)) =
        posetDim (WithBot (WithTop P) × WithBot (WithTop Q)) ∧
      posetDim (WithBot (WithTop P) × WithBot (WithTop Q)) ≤
        posetDim (WithTop P × WithBot Q) + 1 ∧
      posetDim (WithTop P × WithBot Q) + 1 ≤ posetDim (P × Q) + 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [posetDim_withBot_withTop_of_nontrivial P, posetDim_withBot_withTop_of_nontrivial Q]
  · exact (posetDim_prod_of_boundedOrder (WithBot (WithTop P)) (WithBot (WithTop Q))).symm
  · let e : WithBot (WithTop P) × WithBot (WithTop Q) ≃o
        WithBot (WithTop P) × WithTop (WithBot Q) :=
      prodOrderIsoCongr (OrderIso.refl (WithBot (WithTop P))) (OrderIso.withBotWithTop Q)
    rw [e.posetDim_eq]
    exact h.le_posetDim_withBot_withTop_prod (WithTop P) (WithBot Q)
  · exact Nat.add_le_add_right (h.le_posetDim_withTop_withBot_prod P Q) 1

/-- Under `Order.BotTopProductDimQuestion`, every pair of finite partial orders $P$ and $Q$ of
cardinality $> 1$ satisfies $\dim(P) + \dim(Q) \le \dim(P \times Q) + 2$. -/
theorem posetDim_add_le_prod_add_two_of_botTop (h : BotTopProductDimQuestion)
    (P : Type u) (Q : Type v) [PartialOrder P] [Finite P] [Nontrivial P]
    [PartialOrder Q] [Finite Q] [Nontrivial Q] :
    posetDim P + posetDim Q ≤ posetDim (P × Q) + 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := posetDim_withBot_withTop_chain_of_botTop h P Q
  omega

/-- A positive answer to `Order.TopTopProductDimQuestion` implies
`Order.PosetProductDimConjecture`. -/
theorem posetProductDimConjecture_of_topTop :
    TopTopProductDimQuestion → PosetProductDimConjecture := by
  intro h P Q _ _ _ _ _ _
  rcases subsingleton_or_nontrivial P with hP | hP
  · exact posetDim_add_sub_le_of_subsingleton_left P Q 2
  · rcases subsingleton_or_nontrivial Q with hQ | hQ
    · exact posetDim_add_sub_le_of_subsingleton_right P Q 2
    · have hle := posetDim_add_le_prod_add_two_of_topTop h P Q
      omega

/-- A positive answer to `Order.BotTopProductDimQuestion` implies
`Order.PosetProductDimConjecture`. -/
theorem posetProductDimConjecture_of_botTop :
    BotTopProductDimQuestion → PosetProductDimConjecture := by
  intro h P Q _ _ _ _ _ _
  rcases subsingleton_or_nontrivial P with hP | hP
  · exact posetDim_add_sub_le_of_subsingleton_left P Q 2
  · rcases subsingleton_or_nontrivial Q with hQ | hQ
    · exact posetDim_add_sub_le_of_subsingleton_right P Q 2
    · have hle := posetDim_add_le_prod_add_two_of_botTop h P Q
      omega

/-- A positive answer to either `Order.TopTopProductDimQuestion` or
`Order.BotTopProductDimQuestion` implies `Order.PosetProductDimConjecture`. -/
theorem posetProductDimConjecture_of_topTop_or_botTop :
    TopTopProductDimQuestion ∨ BotTopProductDimQuestion → PosetProductDimConjecture :=
  fun h ↦ h.elim posetProductDimConjecture_of_topTop posetProductDimConjecture_of_botTop

/-- A positive answer to `Order.TopTopProductDimQuestion` implies
`Order.SameBoundProductDimConjecture`. -/
theorem sameBoundProductDimConjecture_of_topTop :
    TopTopProductDimQuestion → SameBoundProductDimConjecture := by
  intro h
  refine sameBoundProductDimConjecture_iff_leastBound.mpr fun P Q _ _ _ _ hbP hbQ ↦ ?_
  have : Nonempty P := let ⟨b, _⟩ := hbP; ⟨b⟩
  have : Nonempty Q := let ⟨b, _⟩ := hbQ; ⟨b⟩
  rcases subsingleton_or_nontrivial P with hP | hP
  · exact posetDim_add_sub_le_of_subsingleton_left P Q 1
  · rcases subsingleton_or_nontrivial Q with hQ | hQ
    · exact posetDim_add_sub_le_of_subsingleton_right P Q 1
    · have h1 := posetDim_withTop_prod_withTop_of_isBot hbP hbQ
      have h2 := h.le_posetDim_withTop_prod P Q
      omega

/-- A positive answer to `Order.BotTopProductDimQuestion` implies
`Order.OppositeBoundProductDimConjecture`. -/
theorem oppositeBoundProductDimConjecture_of_botTop :
    BotTopProductDimQuestion → OppositeBoundProductDimConjecture := by
  intro h
  refine oppositeBoundProductDimConjecture_iff_bot_top.mpr fun P Q _ _ _ _ hbP htQ ↦ ?_
  have : Nonempty P := let ⟨b, _⟩ := hbP; ⟨b⟩
  have : Nonempty Q := let ⟨t, _⟩ := htQ; ⟨t⟩
  rcases subsingleton_or_nontrivial P with hP | hP
  · exact posetDim_add_sub_le_of_subsingleton_left P Q 1
  · rcases subsingleton_or_nontrivial Q with hQ | hQ
    · exact posetDim_add_sub_le_of_subsingleton_right P Q 1
    · have h1 := posetDim_withTop_prod_withBot_of_isBot_isTop hbP htQ
      have h2 := h.le_posetDim_withTop_withBot_prod P Q
      omega

end Implications

/-! ### Refutation of two-sided adjunction product bounds -/

section TwoSidedRefutation

/-- The product of two $2$-element chains has order dimension $2$, and hence its dimension differs
from $n$ whenever $n \ge 3$. -/
theorem posetDim_fin_two_sq_ne_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    posetDim (Fin 2 × Fin 2) ≠ n := by
  rw [posetDim_fin_two_prod_fin_two]
  omega

/-- Repaired equality $\dim\bigl((\mathbf{2} \times \mathbf{2}) \times S_n\bigr) = \dim(S_n) = n$
for every $n \ge 3$. -/
theorem posetDim_fin_two_sq_prod_standardExample_eq_posetDim_right {n : ℕ} (hn : 3 ≤ n) :
    posetDim ((Fin 2 × Fin 2) × StandardExample n) = posetDim (StandardExample n) ∧
      posetDim (StandardExample n) = n := by
  rw [posetDim_fin_two_prod_fin_two_prod_standardExample hn,
    posetDim_standardExample (by omega)]
  exact ⟨rfl, rfl⟩

/-- For every $n \ge 3$, $P = \mathbf{2} \times \mathbf{2}$ and $Q = S_n$ refute the two-sided
adjunction bound $\dim(P \times Q_+^+) \le \dim(P \times Q) + 1$. -/
theorem not_posetDim_fin_two_sq_prod_withBot_withTop_standardExample_le {n : ℕ} (hn : 3 ≤ n) :
    ¬ (posetDim ((Fin 2 × Fin 2) × WithBot (WithTop (StandardExample n))) ≤
      posetDim ((Fin 2 × Fin 2) × StandardExample n) + 1) := by
  rw [posetDim_fin_two_prod_fin_two_prod_withBot_withTop_standardExample hn,
    posetDim_fin_two_prod_fin_two_prod_standardExample hn]
  omega

/-- Refutation of the universal bound $\dim(P \times Q_+^+) \le \dim(P \times Q) + 1$ for finite
posets $P$ and $Q$ of cardinality $> 1$. -/
theorem not_forall_posetDim_prod_withBot_withTop_le_succ :
    ¬ ∀ (P Q : Type) [PartialOrder P] [Finite P] [Nontrivial P]
      [PartialOrder Q] [Finite Q] [Nontrivial Q],
      posetDim (P × WithBot (WithTop Q)) ≤ posetDim (P × Q) + 1 := fun h ↦
  not_posetDim_fin_two_sq_prod_withBot_withTop_standardExample_le (le_refl 3)
    (h (Fin 2 × Fin 2) (StandardExample 3))

end TwoSidedRefutation

/-! ### Upper-complement decomposition and weak-dominance counterexample -/

section WeakDominance

/-- The adjoined upper subset $(P \times \{1\}) \cup (\{1\} \times Q) \cup \{(1, 1)\}$ inside
`WithTop P × WithTop Q`. -/
def withTopProdUpper (P Q : Type*) : Set (WithTop P × WithTop Q) :=
  {z | z.1 = ⊤ ∨ z.2 = ⊤}

lemma withTopProdUpper_def (P Q : Type*) :
    withTopProdUpper P Q = {z : WithTop P × WithTop Q | z.1 = ⊤ ∨ z.2 = ⊤} := rfl

@[simp, grind =]
lemma mem_withTopProdUpper_iff {P Q : Type*} {z : WithTop P × WithTop Q} :
    z ∈ withTopProdUpper P Q ↔ z.1 = ⊤ ∨ z.2 = ⊤ := Iff.rfl

/-- Explicit union decomposition of `Order.withTopProdUpper P Q` as
$(P \times \{\top\}) \cup (\{\top\} \times Q) \cup \{(\top, \top)\}$. -/
theorem withTopProdUpper_eq_union (P Q : Type*) :
    withTopProdUpper P Q =
      (Set.range (WithTop.some : P → WithTop P) ×ˢ {(⊤ : WithTop Q)}) ∪
        ({(⊤ : WithTop P)} ×ˢ Set.range (WithTop.some : Q → WithTop Q)) ∪
        {((⊤ : WithTop P), (⊤ : WithTop Q))} := by
  ext ⟨a, b⟩
  cases a using WithTop.recTopCoe <;> cases b using WithTop.recTopCoe <;> simp

/-- The embedded copy of $P \times Q$ inside `WithTop P × WithTop Q`. -/
def withTopProdInterior (P Q : Type*) : Set (WithTop P × WithTop Q) :=
  Set.range (Prod.map (WithTop.some : P → WithTop P) WithTop.some)

lemma withTopProdInterior_def (P Q : Type*) :
    withTopProdInterior P Q =
      Set.range (Prod.map (WithTop.some : P → WithTop P) WithTop.some) := rfl

lemma mem_withTopProdInterior_iff {P Q : Type*} {z : WithTop P × WithTop Q} :
    z ∈ withTopProdInterior P Q ↔ ∃ p : P, ∃ q : Q, (WithTop.some p, WithTop.some q) = z :=
  ⟨fun ⟨⟨p, q⟩, h⟩ ↦ ⟨p, q, h⟩, fun ⟨p, q, h⟩ ↦ ⟨(p, q), h⟩⟩

@[simp, grind =]
lemma mem_withTopProdInterior_iff_ne_top {P Q : Type*} {z : WithTop P × WithTop Q} :
    z ∈ withTopProdInterior P Q ↔ z.1 ≠ ⊤ ∧ z.2 ≠ ⊤ := by
  rcases z with ⟨a, b⟩
  cases a using WithTop.recTopCoe <;> cases b using WithTop.recTopCoe <;>
    simp [mem_withTopProdInterior_iff]

/-- The embedded interior `Order.withTopProdInterior P Q` and upper complement
`Order.withTopProdUpper P Q` are disjoint. -/
theorem disjoint_withTopProdInterior_withTopProdUpper (P Q : Type*) :
    Disjoint (withTopProdInterior P Q) (withTopProdUpper P Q) := by
  rw [Set.disjoint_left]
  intro z hzI hzU
  simp only [mem_withTopProdInterior_iff_ne_top] at hzI
  simp only [mem_withTopProdUpper_iff] at hzU
  tauto

/-- The embedded interior `Order.withTopProdInterior P Q` and upper complement
`Order.withTopProdUpper P Q` cover `WithTop P × WithTop Q`. -/
theorem withTopProdInterior_union_withTopProdUpper (P Q : Type*) :
    withTopProdInterior P Q ∪ withTopProdUpper P Q = Set.univ := by
  ext ⟨a, b⟩
  cases a using WithTop.recTopCoe <;> cases b using WithTop.recTopCoe <;> simp

/-- **Weak dominance**: no element of `Order.withTopProdUpper P Q` lies below any element of
`Order.withTopProdInterior P Q`. -/
theorem not_withTopProdUpper_le_interior {P Q : Type*} [LE P] [LE Q] :
    ∀ u ∈ withTopProdUpper P Q, ∀ x ∈ withTopProdInterior P Q, ¬ u ≤ x := by
  rintro ⟨u₁, u₂⟩ hu ⟨x₁, x₂⟩ hx hle
  simp only [mem_withTopProdUpper_iff] at hu
  simp only [mem_withTopProdInterior_iff_ne_top] at hx
  rcases hu with rfl | rfl
  · cases x₁ using WithTop.recTopCoe with
    | top => exact hx.1 rfl
    | coe p => exact WithTop.not_top_le_coe p hle.1
  · cases x₂ using WithTop.recTopCoe with
    | top => exact hx.2 rfl
    | coe q => exact WithTop.not_top_le_coe q hle.2

/-- Whenever $P$ has cardinality $> 1$ and $Q$ is nonempty, some element of
`Order.withTopProdUpper P Q` is incomparable with some element of `Order.withTopProdInterior P Q`.
-/
theorem exists_incomparable_withTopProdUpper_interior (P Q : Type*)
    [PartialOrder P] [Nontrivial P] [PartialOrder Q] [Nonempty Q] :
    ∃ u ∈ withTopProdUpper P Q, ∃ x ∈ withTopProdInterior P Q, ¬ u ≤ x ∧ ¬ x ≤ u := by
  obtain ⟨p₁, p₂, hpne⟩ := exists_pair_ne P
  obtain ⟨q₀⟩ := ‹Nonempty Q›
  have hex : ∃ a b : P, ¬ b ≤ a := by
    by_cases h : p₂ ≤ p₁
    · exact ⟨p₂, p₁, fun h' ↦ hpne (le_antisymm h' h)⟩
    · exact ⟨p₁, p₂, h⟩
  obtain ⟨a, b, hba⟩ := hex
  refine ⟨(WithTop.some a, (⊤ : WithTop Q)), by simp,
    (WithTop.some b, WithTop.some q₀), by simp, ?_, ?_⟩
  · intro hle; exact WithTop.not_top_le_coe q₀ hle.2
  · intro hle; exact hba (WithTop.coe_le_coe.mp hle.1)

/-- The lower antichain $\{x \in S_n \mid x.\mathrm{upper} = \mathrm{false}\}$ of minimal elements
of $S_n$. -/
def standardExampleLower (n : ℕ) : Set (StandardExample n) :=
  {x | x.upper = false}

lemma standardExampleLower_def (n : ℕ) :
    standardExampleLower n = {x : StandardExample n | x.upper = false} := rfl

@[simp, grind =]
lemma mem_standardExampleLower_iff {n : ℕ} {x : StandardExample n} :
    x ∈ standardExampleLower n ↔ x.upper = false := Iff.rfl

/-- The upper antichain $\{x \in S_n \mid x.\mathrm{upper} = \mathrm{true}\}$ of maximal elements
of $S_n$. -/
def standardExampleUpper (n : ℕ) : Set (StandardExample n) :=
  {x | x.upper = true}

lemma standardExampleUpper_def (n : ℕ) :
    standardExampleUpper n = {x : StandardExample n | x.upper = true} := rfl

@[simp, grind =]
lemma mem_standardExampleUpper_iff {n : ℕ} {x : StandardExample n} :
    x ∈ standardExampleUpper n ↔ x.upper = true := Iff.rfl

/-- The lower and upper layers of $S_n$ are disjoint. -/
theorem disjoint_standardExampleLower_upper (n : ℕ) :
    Disjoint (standardExampleLower n) (standardExampleUpper n) := by
  rw [Set.disjoint_left]
  intro x hxL hxU
  simp only [mem_standardExampleLower_iff] at hxL
  simp only [mem_standardExampleUpper_iff] at hxU
  exact Bool.false_ne_true (hxL.symm.trans hxU)

/-- The lower and upper layers partition `Order.StandardExample n`. -/
theorem standardExampleLower_union_upper (n : ℕ) :
    standardExampleLower n ∪ standardExampleUpper n = Set.univ := by
  ext x
  cases hx : x.upper <;> simp [hx]

/-- The lower layer `Order.standardExampleLower n` has cardinality $n$. -/
theorem natCard_standardExampleLower (n : ℕ) : Nat.card (standardExampleLower n) = n := by
  let e : standardExampleLower n ≃ Fin n :=
    { toFun := fun x ↦ x.1.idx
      invFun := fun i ↦ ⟨StandardExample.atom i, rfl⟩
      left_inv := fun ⟨⟨u, i⟩, hu⟩ ↦ by
        simp only [mem_standardExampleLower_iff] at hu; subst hu; rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The upper layer `Order.standardExampleUpper n` has cardinality $n$. -/
theorem natCard_standardExampleUpper (n : ℕ) : Nat.card (standardExampleUpper n) = n := by
  let e : standardExampleUpper n ≃ Fin n :=
    { toFun := fun x ↦ x.1.idx
      invFun := fun i ↦ ⟨StandardExample.coatom i, rfl⟩
      left_inv := fun ⟨⟨u, i⟩, hu⟩ ↦ by
        simp only [mem_standardExampleUpper_iff] at hu; subst hu; rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- For $n \ge 2$, the lower layer `Order.standardExampleLower n` is an $n$-element antichain of
order dimension $2$. -/
theorem posetDim_standardExampleLower {n : ℕ} (hn : 2 ≤ n) :
    posetDim (standardExampleLower n) = 2 := by
  have hnt : Nontrivial (standardExampleLower n) :=
    (one_lt_natCard_iff_nontrivial _).mp (by rw [natCard_standardExampleLower]; omega)
  refine posetDim_of_forall_le_imp_eq fun x y hxy ↦ Subtype.ext ?_
  have hx : x.1 = StandardExample.atom x.1.idx :=
    StandardExample.ext (mem_standardExampleLower_iff.mp x.2) rfl
  have hy : y.1 = StandardExample.atom y.1.idx :=
    StandardExample.ext (mem_standardExampleLower_iff.mp y.2) rfl
  have hle : StandardExample.atom x.1.idx ≤ StandardExample.atom y.1.idx := by
    rw [← hx, ← hy]; exact hxy
  rw [StandardExample.atom_le_atom_iff] at hle
  rw [hx, hy, hle]

/-- For $n \ge 2$, the upper layer `Order.standardExampleUpper n` is an $n$-element antichain of
order dimension $2$. -/
theorem posetDim_standardExampleUpper {n : ℕ} (hn : 2 ≤ n) :
    posetDim (standardExampleUpper n) = 2 := by
  have hnt : Nontrivial (standardExampleUpper n) :=
    (one_lt_natCard_iff_nontrivial _).mp (by rw [natCard_standardExampleUpper]; omega)
  refine posetDim_of_forall_le_imp_eq fun x y hxy ↦ Subtype.ext ?_
  have hx : x.1 = StandardExample.coatom x.1.idx :=
    StandardExample.ext (mem_standardExampleUpper_iff.mp x.2) rfl
  have hy : y.1 = StandardExample.coatom y.1.idx :=
    StandardExample.ext (mem_standardExampleUpper_iff.mp y.2) rfl
  have hle : StandardExample.coatom x.1.idx ≤ StandardExample.coatom y.1.idx := by
    rw [← hx, ← hy]; exact hxy
  rw [StandardExample.coatom_le_coatom_iff] at hle
  rw [hx, hy, hle]

/-- In `Order.StandardExample n`, no element of the upper layer is $\le$ any element of the lower
layer. -/
theorem not_standardExampleUpper_le_lower {n : ℕ} :
    ∀ y ∈ standardExampleUpper n, ∀ x ∈ standardExampleLower n, ¬ y ≤ x := by
  intro y hy x hx hle
  simp only [mem_standardExampleUpper_iff] at hy
  simp only [mem_standardExampleLower_iff] at hx
  have hy' : y = StandardExample.coatom y.idx := StandardExample.ext hy rfl
  have hx' : x = StandardExample.atom x.idx := StandardExample.ext hx rfl
  rw [hy', hx'] at hle
  exact StandardExample.not_coatom_le_atom y.idx x.idx hle

/-- For $n \ge 3$, `Order.StandardExample n` partitions into `Order.standardExampleLower n` and
`Order.standardExampleUpper n`, with the upper layer lying weakly above the lower layer, yet
$\max(\dim(S_0), \dim(S_1)) = 2 < n = \dim(S_n)$. -/
theorem max_posetDim_standardExampleLower_upper_lt {n : ℕ} (hn : 3 ≤ n) :
    max (posetDim (standardExampleLower n)) (posetDim (standardExampleUpper n)) <
      posetDim (StandardExample n) := by
  rw [posetDim_standardExampleLower (by omega), posetDim_standardExampleUpper (by omega),
    posetDim_standardExample (by omega)]
  omega

end WeakDominance

/-! ### Generalized additive bounds and single-top adjunction -/

section GeneralizedBounds

/-- Weakened top-top product bound with additive slack $k$: for all finite partial orders $P, Q$
of cardinality $> 1$, $\dim(P^+ \times Q^+) \le \dim(P \times Q) + k$. -/
def TopTopProductDimBound (k : ℕ) : Prop :=
  ∀ (P Q : Type) [PartialOrder P] [Finite P] [Nontrivial P]
    [PartialOrder Q] [Finite Q] [Nontrivial Q],
    posetDim (WithTop P × WithTop Q) ≤ posetDim (P × Q) + k

lemma topTopProductDimBound_def (k : ℕ) :
    TopTopProductDimBound k =
      ∀ (P Q : Type) [PartialOrder P] [Finite P] [Nontrivial P]
        [PartialOrder Q] [Finite Q] [Nontrivial Q],
        posetDim (WithTop P × WithTop Q) ≤ posetDim (P × Q) + k := rfl

@[grind =]
lemma topTopProductDimBound_iff {k : ℕ} :
    TopTopProductDimBound k ↔
      ∀ (P Q : Type) [PartialOrder P] [Finite P] [Nontrivial P]
        [PartialOrder Q] [Finite Q] [Nontrivial Q],
        posetDim (WithTop P × WithTop Q) ≤ posetDim (P × Q) + k := Iff.rfl

@[simp]
theorem topTopProductDimBound_one_iff :
    TopTopProductDimBound 1 ↔ TopTopProductDimQuestion := Iff.rfl

/-- Universe-polymorphic characterization of `Order.TopTopProductDimBound`. -/
theorem topTopProductDimBound_iff_univ {k : ℕ} :
    TopTopProductDimBound k ↔
      ∀ (P : Type u) (Q : Type v) [PartialOrder P] [Finite P] [Nontrivial P]
        [PartialOrder Q] [Finite Q] [Nontrivial Q],
        posetDim (WithTop P × WithTop Q) ≤ posetDim (P × Q) + k :=
  topTop_iff_univ_aux k

/-- Order-dual equivalence for `Order.TopTopProductDimBound`. -/
theorem topTopProductDimBound_iff_botBot {k : ℕ} :
    TopTopProductDimBound k ↔
      ∀ (P Q : Type) [PartialOrder P] [Finite P] [Nontrivial P]
        [PartialOrder Q] [Finite Q] [Nontrivial Q],
        posetDim (WithBot P × WithBot Q) ≤ posetDim (P × Q) + k :=
  topTop_iff_botBot_aux k

/-- Weakened bottom-top product bound with additive slack $k$: for all finite partial orders $P, Q$
of cardinality $> 1$, $\dim(P_+ \times Q^+) \le \dim(P \times Q) + k$. -/
def BotTopProductDimBound (k : ℕ) : Prop :=
  ∀ (P Q : Type) [PartialOrder P] [Finite P] [Nontrivial P]
    [PartialOrder Q] [Finite Q] [Nontrivial Q],
    posetDim (WithBot P × WithTop Q) ≤ posetDim (P × Q) + k

lemma botTopProductDimBound_def (k : ℕ) :
    BotTopProductDimBound k =
      ∀ (P Q : Type) [PartialOrder P] [Finite P] [Nontrivial P]
        [PartialOrder Q] [Finite Q] [Nontrivial Q],
        posetDim (WithBot P × WithTop Q) ≤ posetDim (P × Q) + k := rfl

@[grind =]
lemma botTopProductDimBound_iff {k : ℕ} :
    BotTopProductDimBound k ↔
      ∀ (P Q : Type) [PartialOrder P] [Finite P] [Nontrivial P]
        [PartialOrder Q] [Finite Q] [Nontrivial Q],
        posetDim (WithBot P × WithTop Q) ≤ posetDim (P × Q) + k := Iff.rfl

@[simp]
theorem botTopProductDimBound_one_iff :
    BotTopProductDimBound 1 ↔ BotTopProductDimQuestion := Iff.rfl

/-- Universe-polymorphic characterization of `Order.BotTopProductDimBound`. -/
theorem botTopProductDimBound_iff_univ {k : ℕ} :
    BotTopProductDimBound k ↔
      ∀ (P : Type u) (Q : Type v) [PartialOrder P] [Finite P] [Nontrivial P]
        [PartialOrder Q] [Finite Q] [Nontrivial Q],
        posetDim (WithBot P × WithTop Q) ≤ posetDim (P × Q) + k :=
  botTop_iff_univ_aux k

/-- Factor-swap equivalence for `Order.BotTopProductDimBound`. -/
theorem botTopProductDimBound_iff_topBot {k : ℕ} :
    BotTopProductDimBound k ↔
      ∀ (P Q : Type) [PartialOrder P] [Finite P] [Nontrivial P]
        [PartialOrder Q] [Finite Q] [Nontrivial Q],
        posetDim (WithTop P × WithBot Q) ≤ posetDim (P × Q) + k :=
  botTop_iff_topBot_aux k

/-- Single-factor top-adjunction bound with additive slack $m$: for all finite partial orders
$P, Q$ of cardinality $> 1$, $\dim(P \times Q^+) \le \dim(P \times Q) + m$. -/
def SingleTopProductDimBound (m : ℕ) : Prop :=
  ∀ (P Q : Type) [PartialOrder P] [Finite P] [Nontrivial P]
    [PartialOrder Q] [Finite Q] [Nontrivial Q],
    posetDim (P × WithTop Q) ≤ posetDim (P × Q) + m

lemma singleTopProductDimBound_def (m : ℕ) :
    SingleTopProductDimBound m =
      ∀ (P Q : Type) [PartialOrder P] [Finite P] [Nontrivial P]
        [PartialOrder Q] [Finite Q] [Nontrivial Q],
        posetDim (P × WithTop Q) ≤ posetDim (P × Q) + m := rfl

@[grind =]
lemma singleTopProductDimBound_iff {m : ℕ} :
    SingleTopProductDimBound m ↔
      ∀ (P Q : Type) [PartialOrder P] [Finite P] [Nontrivial P]
        [PartialOrder Q] [Finite Q] [Nontrivial Q],
        posetDim (P × WithTop Q) ≤ posetDim (P × Q) + m := Iff.rfl

/-- Universe-polymorphic characterization of `Order.SingleTopProductDimBound`. -/
theorem singleTopProductDimBound_iff_univ {m : ℕ} :
    SingleTopProductDimBound m ↔
      ∀ (P : Type u) (Q : Type v) [PartialOrder P] [Finite P] [Nontrivial P]
        [PartialOrder Q] [Finite Q] [Nontrivial Q],
        posetDim (P × WithTop Q) ≤ posetDim (P × Q) + m :=
  forall_poset_nontrivial_iff_univ
    (fun P Q _ _ _ _ _ _ ↦ posetDim (P × WithTop Q) ≤ posetDim (P × Q) + m)
    (fun P Q _ _ _ _ _ _ ↦ posetDim (P × WithTop Q) ≤ posetDim (P × Q) + m)
    (fun eP eQ h ↦
      (posetDim_prod_le_iff_of_orderIso eP eQ.withTopCongr eP eQ m).mpr h)
    (fun {P Q _ _ _ _ _ _ _ _} h ↦
      (posetDim_prod_le_iff_of_orderIso (ULift.orderIso.{u} : ULift.{u} P ≃o P)
        (ULift.orderIso.{v} : ULift.{v} Q ≃o Q).withTopCongr
        (ULift.orderIso.{u} : ULift.{u} P ≃o P)
        (ULift.orderIso.{v} : ULift.{v} Q ≃o Q) m).mp h)

/-- Order-dual equivalence for `Order.SingleTopProductDimBound`. -/
theorem singleTopProductDimBound_iff_singleBot {m : ℕ} :
    SingleTopProductDimBound m ↔
      ∀ (P Q : Type) [PartialOrder P] [Finite P] [Nontrivial P]
        [PartialOrder Q] [Finite Q] [Nontrivial Q],
        posetDim (P × WithBot Q) ≤ posetDim (P × Q) + m := by
  refine ⟨fun h P Q _ _ _ _ _ _ ↦ ?_, fun h P Q _ _ _ _ _ _ ↦ ?_⟩
  · rw [posetDim_withBot_prod_eq_dual, ← posetDim_prod_dual P Q]
    exact h Pᵒᵈ Qᵒᵈ
  · have h1 : posetDim (P × WithTop Q) = posetDim (P × WithTop Q)ᵒᵈ :=
      (posetDim_orderDual _).symm
    let e : (P × WithTop Q)ᵒᵈ ≃o Pᵒᵈ × WithBot Qᵒᵈ :=
      (prodOrderDualIso P (WithTop Q)).trans
        (prodOrderIsoCongr (OrderIso.refl Pᵒᵈ) (WithBot.toDualTopEquiv (α := Q)).symm)
    rw [h1, e.posetDim_eq, ← posetDim_prod_dual P Q]
    exact h Pᵒᵈ Qᵒᵈ

/-- **Single-top product dimension question**: does there exist a positive integer $m$ such that
$\dim(P \times Q^+) \le \dim(P \times Q) + m$ for all finite partial orders $P$ and $Q$ of
cardinality $> 1$? -/
def SingleTopProductDimQuestion : Prop :=
  ∃ m : ℕ, 0 < m ∧ SingleTopProductDimBound m

lemma singleTopProductDimQuestion_def :
    SingleTopProductDimQuestion = ∃ m : ℕ, 0 < m ∧ SingleTopProductDimBound m := rfl

@[grind =]
lemma singleTopProductDimQuestion_iff :
    SingleTopProductDimQuestion ↔ ∃ m : ℕ, 0 < m ∧ SingleTopProductDimBound m := Iff.rfl

/-- Replacing $+1$ by $+k$ in `Order.TopTopProductDimQuestion` yields
$\dim(P \times Q) \ge \dim(P) + \dim(Q) - 2k$ for all finite nonempty partial orders $P, Q$. -/
theorem topTopProductDimBound_imp_general {k : ℕ} (hk : TopTopProductDimBound k)
    (P : Type u) (Q : Type v) [PartialOrder P] [Finite P] [Nonempty P]
    [PartialOrder Q] [Finite Q] [Nonempty Q] :
    (posetDim P : ℤ) + posetDim Q - 2 * (k : ℤ) ≤ posetDim (P × Q) := by
  rcases subsingleton_or_nontrivial P with hP | hP
  · exact posetDim_add_sub_le_of_subsingleton_left P Q (2 * k)
  · rcases subsingleton_or_nontrivial Q with hQ | hQ
    · exact posetDim_add_sub_le_of_subsingleton_right P Q (2 * k)
    · have h1 : posetDim P + posetDim Q =
          posetDim (WithBot (WithTop P) × WithBot (WithTop Q)) := by
        rw [posetDim_prod_of_boundedOrder, posetDim_withBot_withTop_of_nontrivial P,
          posetDim_withBot_withTop_of_nontrivial Q]
      let e : WithBot (WithTop P) × WithBot (WithTop Q) ≃o
          WithTop (WithBot P) × WithTop (WithBot Q) :=
        prodOrderIsoCongr (OrderIso.withBotWithTop P) (OrderIso.withBotWithTop Q)
      have h2 : posetDim (WithBot (WithTop P) × WithBot (WithTop Q)) ≤
          posetDim (WithBot P × WithBot Q) + k := by
        rw [e.posetDim_eq]
        exact topTopProductDimBound_iff_univ.mp hk (WithBot P) (WithBot Q)
      have h3 : posetDim (WithBot P × WithBot Q) ≤ posetDim (P × Q) + k := by
        rw [posetDim_withBot_prod_withBot_eq_dual, ← posetDim_prod_dual P Q]
        exact topTopProductDimBound_iff_univ.mp hk Pᵒᵈ Qᵒᵈ
      omega

/-- Replacing $+1$ by $+k$ in `Order.TopTopProductDimQuestion` yields
$\dim(P \times Q) \ge \dim(P) + \dim(Q) - k$ when $P$ and $Q$ both possess a least element or both
possess a greatest element. -/
theorem topTopProductDimBound_imp_sameBound {k : ℕ} (hk : TopTopProductDimBound k)
    (P : Type u) (Q : Type v) [PartialOrder P] [Finite P] [Nonempty P]
    [PartialOrder Q] [Finite Q] [Nonempty Q]
    (hex : ((∃ b : P, IsBot b) ∧ (∃ b : Q, IsBot b)) ∨
      ((∃ t : P, IsTop t) ∧ (∃ t : Q, IsTop t))) :
    (posetDim P : ℤ) + posetDim Q - (k : ℤ) ≤ posetDim (P × Q) := by
  rcases subsingleton_or_nontrivial P with hP | hP
  · exact posetDim_add_sub_le_of_subsingleton_left P Q k
  · rcases subsingleton_or_nontrivial Q with hQ | hQ
    · exact posetDim_add_sub_le_of_subsingleton_right P Q k
    · rcases hex with ⟨hbP, hbQ⟩ | ⟨htP, htQ⟩
      · have h1 := posetDim_withTop_prod_withTop_of_isBot hbP hbQ
        have h2 := topTopProductDimBound_iff_univ.mp hk P Q
        omega
      · have h1 := posetDim_withBot_prod_withBot_of_isTop htP htQ
        have h2 : posetDim (WithBot P × WithBot Q) ≤ posetDim (P × Q) + k := by
          rw [posetDim_withBot_prod_withBot_eq_dual, ← posetDim_prod_dual P Q]
          exact topTopProductDimBound_iff_univ.mp hk Pᵒᵈ Qᵒᵈ
        omega

/-- Replacing $+1$ by $+k$ in `Order.BotTopProductDimQuestion` yields
$\dim(P \times Q) \ge \dim(P) + \dim(Q) - 2k$ for all finite nonempty partial orders $P, Q$. -/
theorem botTopProductDimBound_imp_general {k : ℕ} (hk : BotTopProductDimBound k)
    (P : Type u) (Q : Type v) [PartialOrder P] [Finite P] [Nonempty P]
    [PartialOrder Q] [Finite Q] [Nonempty Q] :
    (posetDim P : ℤ) + posetDim Q - 2 * (k : ℤ) ≤ posetDim (P × Q) := by
  rcases subsingleton_or_nontrivial P with hP | hP
  · exact posetDim_add_sub_le_of_subsingleton_left P Q (2 * k)
  · rcases subsingleton_or_nontrivial Q with hQ | hQ
    · exact posetDim_add_sub_le_of_subsingleton_right P Q (2 * k)
    · have h1 : posetDim P + posetDim Q =
          posetDim (WithBot (WithTop P) × WithBot (WithTop Q)) := by
        rw [posetDim_prod_of_boundedOrder, posetDim_withBot_withTop_of_nontrivial P,
          posetDim_withBot_withTop_of_nontrivial Q]
      let e : WithBot (WithTop P) × WithBot (WithTop Q) ≃o
          WithBot (WithTop P) × WithTop (WithBot Q) :=
        prodOrderIsoCongr (OrderIso.refl (WithBot (WithTop P))) (OrderIso.withBotWithTop Q)
      have h2 : posetDim (WithBot (WithTop P) × WithBot (WithTop Q)) ≤
          posetDim (WithTop P × WithBot Q) + k := by
        rw [e.posetDim_eq]
        exact botTopProductDimBound_iff_univ.mp hk (WithTop P) (WithBot Q)
      have h3 : posetDim (WithTop P × WithBot Q) ≤ posetDim (P × Q) + k := by
        rw [posetDim_prod_comm (WithTop P) (WithBot Q), posetDim_prod_comm P Q]
        exact botTopProductDimBound_iff_univ.mp hk Q P
      omega

/-- Replacing $+1$ by $+k$ in `Order.BotTopProductDimQuestion` yields
$\dim(P \times Q) \ge \dim(P) + \dim(Q) - k$ when one of $P, Q$ possesses a least element and the
other possesses a greatest element. -/
theorem botTopProductDimBound_imp_oppositeBound {k : ℕ} (hk : BotTopProductDimBound k)
    (P : Type u) (Q : Type v) [PartialOrder P] [Finite P] [Nonempty P]
    [PartialOrder Q] [Finite Q] [Nonempty Q]
    (hex : ((∃ b : P, IsBot b) ∧ (∃ t : Q, IsTop t)) ∨
      ((∃ t : P, IsTop t) ∧ (∃ b : Q, IsBot b))) :
    (posetDim P : ℤ) + posetDim Q - (k : ℤ) ≤ posetDim (P × Q) := by
  rcases subsingleton_or_nontrivial P with hP | hP
  · exact posetDim_add_sub_le_of_subsingleton_left P Q k
  · rcases subsingleton_or_nontrivial Q with hQ | hQ
    · exact posetDim_add_sub_le_of_subsingleton_right P Q k
    · rcases hex with ⟨hbP, htQ⟩ | ⟨htP, hbQ⟩
      · have h1 := posetDim_withTop_prod_withBot_of_isBot_isTop hbP htQ
        have h2 : posetDim (WithTop P × WithBot Q) ≤ posetDim (P × Q) + k := by
          rw [posetDim_prod_comm (WithTop P) (WithBot Q), posetDim_prod_comm P Q]
          exact botTopProductDimBound_iff_univ.mp hk Q P
        omega
      · have h1 := posetDim_withBot_prod_withTop_of_isTop_isBot htP hbQ
        have h2 := botTopProductDimBound_iff_univ.mp hk P Q
        omega

/-- A single-top bound with slack $m$ implies the top-top bound with slack $2m$. -/
theorem topTopProductDimBound_of_singleTop {m : ℕ} (hm : SingleTopProductDimBound m) :
    TopTopProductDimBound (2 * m) := by
  intro P Q _ _ _ _ _ _
  have h1 := singleTopProductDimBound_iff_univ.mp hm (WithTop P) Q
  have h2 := singleTopProductDimBound_iff_univ.mp hm Q P
  rw [posetDim_prod_comm (WithTop P) Q] at h1
  rw [posetDim_prod_comm Q P] at h2
  omega

/-- A single-top bound with slack $m$ implies the bottom-top bound with slack $2m$. -/
theorem botTopProductDimBound_of_singleTop {m : ℕ} (hm : SingleTopProductDimBound m) :
    BotTopProductDimBound (2 * m) := by
  intro P Q _ _ _ _ _ _
  have h1 := singleTopProductDimBound_iff_univ.mp hm (WithBot P) Q
  have h2 : posetDim (WithBot P × Q) ≤ posetDim (P × Q) + m := by
    rw [posetDim_prod_comm (WithBot P) Q, posetDim_prod_comm P Q]
    rw [posetDim_withBot_prod_eq_dual, ← posetDim_prod_dual Q P]
    exact singleTopProductDimBound_iff_univ.mp hm Qᵒᵈ Pᵒᵈ
  omega

/-- A single-top bound with slack $m$ implies the general product bound
$\dim(P \times Q) \ge \dim(P) + \dim(Q) - 4m$. -/
theorem posetDim_add_sub_four_mul_le_of_singleTop {m : ℕ} (hm : SingleTopProductDimBound m)
    (P : Type u) (Q : Type v) [PartialOrder P] [Finite P] [Nonempty P]
    [PartialOrder Q] [Finite Q] [Nonempty Q] :
    (posetDim P : ℤ) + posetDim Q - 4 * (m : ℤ) ≤ posetDim (P × Q) := by
  have hle := topTopProductDimBound_imp_general (topTopProductDimBound_of_singleTop hm) P Q
  omega

/-- A positive answer to `Order.SingleTopProductDimQuestion` yields some $m > 0$ satisfying
`Order.TopTopProductDimBound (2 * m)`, `Order.BotTopProductDimBound (2 * m)`, and the
general product bound $\dim(P \times Q) \ge \dim(P) + \dim(Q) - 4m$. -/
theorem exists_posetDim_add_sub_four_mul_le_of_singleTopQuestion
    (h : SingleTopProductDimQuestion) :
    ∃ m : ℕ, 0 < m ∧ TopTopProductDimBound (2 * m) ∧ BotTopProductDimBound (2 * m) ∧
      ∀ (P Q : Type) [PartialOrder P] [Finite P] [Nonempty P]
        [PartialOrder Q] [Finite Q] [Nonempty Q],
        (posetDim P : ℤ) + posetDim Q - 4 * (m : ℤ) ≤ posetDim (P × Q) := by
  obtain ⟨m, hm_pos, hm⟩ := h
  exact ⟨m, hm_pos, topTopProductDimBound_of_singleTop hm, botTopProductDimBound_of_singleTop hm,
    fun P Q _ _ _ _ _ _ ↦ posetDim_add_sub_four_mul_le_of_singleTop hm P Q⟩

end GeneralizedBounds

/-! ### Connected-poset restrictions and deductions for arbitrary posets -/

section ConnectedRestriction

/-- Connected-poset restriction of `Order.TopTopProductDimQuestion`: for all finite connected
partial orders $P$ and $Q$ of cardinality $> 1$, $\dim(P^+ \times Q^+) \le \dim(P \times Q) + 1$.
-/
def ConnectedTopTopProductDimQuestion : Prop :=
  ∀ (P Q : Type) [PartialOrder P] [Finite P] [Nontrivial P]
    [PartialOrder Q] [Finite Q] [Nontrivial Q],
    IsConnectedPoset P → IsConnectedPoset Q →
      posetDim (WithTop P × WithTop Q) ≤ posetDim (P × Q) + 1

lemma connectedTopTopProductDimQuestion_def :
    ConnectedTopTopProductDimQuestion =
      ∀ (P Q : Type) [PartialOrder P] [Finite P] [Nontrivial P]
        [PartialOrder Q] [Finite Q] [Nontrivial Q],
        IsConnectedPoset P → IsConnectedPoset Q →
          posetDim (WithTop P × WithTop Q) ≤ posetDim (P × Q) + 1 := rfl

@[grind =]
lemma connectedTopTopProductDimQuestion_iff :
    ConnectedTopTopProductDimQuestion ↔
      ∀ (P Q : Type) [PartialOrder P] [Finite P] [Nontrivial P]
        [PartialOrder Q] [Finite Q] [Nontrivial Q],
        IsConnectedPoset P → IsConnectedPoset Q →
          posetDim (WithTop P × WithTop Q) ≤ posetDim (P × Q) + 1 := Iff.rfl

/-- Universe-polymorphic characterization of `Order.ConnectedTopTopProductDimQuestion`. -/
theorem connectedTopTopProductDimQuestion_iff_univ :
    ConnectedTopTopProductDimQuestion ↔
      ∀ (P : Type u) (Q : Type v) [PartialOrder P] [Finite P] [Nontrivial P]
        [PartialOrder Q] [Finite Q] [Nontrivial Q],
        IsConnectedPoset P → IsConnectedPoset Q →
          posetDim (WithTop P × WithTop Q) ≤ posetDim (P × Q) + 1 :=
  forall_poset_nontrivial_iff_univ
    (fun P Q _ _ _ _ _ _ ↦ IsConnectedPoset P → IsConnectedPoset Q →
      posetDim (WithTop P × WithTop Q) ≤ posetDim (P × Q) + 1)
    (fun P Q _ _ _ _ _ _ ↦ IsConnectedPoset P → IsConnectedPoset Q →
      posetDim (WithTop P × WithTop Q) ≤ posetDim (P × Q) + 1)
    (fun eP eQ h hP hQ ↦
      (posetDim_prod_le_iff_of_orderIso eP.withTopCongr eQ.withTopCongr eP eQ 1).mpr
        (h (eP.isConnectedPoset_iff.mp hP) (eQ.isConnectedPoset_iff.mp hQ)))
    (fun {P Q _ _ _ _ _ _ _ _} h hP hQ ↦
      (posetDim_prod_le_iff_of_orderIso (ULift.orderIso.{u} : ULift.{u} P ≃o P).withTopCongr
        (ULift.orderIso.{v} : ULift.{v} Q ≃o Q).withTopCongr
        (ULift.orderIso.{u} : ULift.{u} P ≃o P)
        (ULift.orderIso.{v} : ULift.{v} Q ≃o Q) 1).mp
        (h ((ULift.orderIso.{u} : ULift.{u} P ≃o P).isConnectedPoset_iff.mpr hP)
          ((ULift.orderIso.{v} : ULift.{v} Q ≃o Q).isConnectedPoset_iff.mpr hQ)))

/-- Order-dual equivalence for `Order.ConnectedTopTopProductDimQuestion`. -/
theorem connectedTopTopProductDimQuestion_iff_botBot :
    ConnectedTopTopProductDimQuestion ↔
      ∀ (P Q : Type) [PartialOrder P] [Finite P] [Nontrivial P]
        [PartialOrder Q] [Finite Q] [Nontrivial Q],
        IsConnectedPoset P → IsConnectedPoset Q →
          posetDim (WithBot P × WithBot Q) ≤ posetDim (P × Q) + 1 := by
  refine ⟨fun h P Q _ _ _ _ _ _ hP hQ ↦ ?_, fun h P Q _ _ _ _ _ _ hP hQ ↦ ?_⟩
  · rw [posetDim_withBot_prod_withBot_eq_dual, ← posetDim_prod_dual P Q]
    exact h Pᵒᵈ Qᵒᵈ (isConnectedPoset_orderDual_iff.mpr hP) (isConnectedPoset_orderDual_iff.mpr hQ)
  · rw [posetDim_withTop_prod_withTop_eq_dual, ← posetDim_prod_dual P Q]
    exact h Pᵒᵈ Qᵒᵈ (isConnectedPoset_orderDual_iff.mpr hP) (isConnectedPoset_orderDual_iff.mpr hQ)

/-- Connected-poset restriction of `Order.BotTopProductDimQuestion`: for all finite connected
partial orders $P$ and $Q$ of cardinality $> 1$, $\dim(P_+ \times Q^+) \le \dim(P \times Q) + 1$.
-/
def ConnectedBotTopProductDimQuestion : Prop :=
  ∀ (P Q : Type) [PartialOrder P] [Finite P] [Nontrivial P]
    [PartialOrder Q] [Finite Q] [Nontrivial Q],
    IsConnectedPoset P → IsConnectedPoset Q →
      posetDim (WithBot P × WithTop Q) ≤ posetDim (P × Q) + 1

lemma connectedBotTopProductDimQuestion_def :
    ConnectedBotTopProductDimQuestion =
      ∀ (P Q : Type) [PartialOrder P] [Finite P] [Nontrivial P]
        [PartialOrder Q] [Finite Q] [Nontrivial Q],
        IsConnectedPoset P → IsConnectedPoset Q →
          posetDim (WithBot P × WithTop Q) ≤ posetDim (P × Q) + 1 := rfl

@[grind =]
lemma connectedBotTopProductDimQuestion_iff :
    ConnectedBotTopProductDimQuestion ↔
      ∀ (P Q : Type) [PartialOrder P] [Finite P] [Nontrivial P]
        [PartialOrder Q] [Finite Q] [Nontrivial Q],
        IsConnectedPoset P → IsConnectedPoset Q →
          posetDim (WithBot P × WithTop Q) ≤ posetDim (P × Q) + 1 := Iff.rfl

/-- Universe-polymorphic characterization of `Order.ConnectedBotTopProductDimQuestion`. -/
theorem connectedBotTopProductDimQuestion_iff_univ :
    ConnectedBotTopProductDimQuestion ↔
      ∀ (P : Type u) (Q : Type v) [PartialOrder P] [Finite P] [Nontrivial P]
        [PartialOrder Q] [Finite Q] [Nontrivial Q],
        IsConnectedPoset P → IsConnectedPoset Q →
          posetDim (WithBot P × WithTop Q) ≤ posetDim (P × Q) + 1 :=
  forall_poset_nontrivial_iff_univ
    (fun P Q _ _ _ _ _ _ ↦ IsConnectedPoset P → IsConnectedPoset Q →
      posetDim (WithBot P × WithTop Q) ≤ posetDim (P × Q) + 1)
    (fun P Q _ _ _ _ _ _ ↦ IsConnectedPoset P → IsConnectedPoset Q →
      posetDim (WithBot P × WithTop Q) ≤ posetDim (P × Q) + 1)
    (fun eP eQ h hP hQ ↦
      (posetDim_prod_le_iff_of_orderIso eP.withBotCongr eQ.withTopCongr eP eQ 1).mpr
        (h (eP.isConnectedPoset_iff.mp hP) (eQ.isConnectedPoset_iff.mp hQ)))
    (fun {P Q _ _ _ _ _ _ _ _} h hP hQ ↦
      (posetDim_prod_le_iff_of_orderIso (ULift.orderIso.{u} : ULift.{u} P ≃o P).withBotCongr
        (ULift.orderIso.{v} : ULift.{v} Q ≃o Q).withTopCongr
        (ULift.orderIso.{u} : ULift.{u} P ≃o P)
        (ULift.orderIso.{v} : ULift.{v} Q ≃o Q) 1).mp
        (h ((ULift.orderIso.{u} : ULift.{u} P ≃o P).isConnectedPoset_iff.mpr hP)
          ((ULift.orderIso.{v} : ULift.{v} Q ≃o Q).isConnectedPoset_iff.mpr hQ)))

/-- Factor-swap equivalence for `Order.ConnectedBotTopProductDimQuestion`. -/
theorem connectedBotTopProductDimQuestion_iff_topBot :
    ConnectedBotTopProductDimQuestion ↔
      ∀ (P Q : Type) [PartialOrder P] [Finite P] [Nontrivial P]
        [PartialOrder Q] [Finite Q] [Nontrivial Q],
        IsConnectedPoset P → IsConnectedPoset Q →
          posetDim (WithTop P × WithBot Q) ≤ posetDim (P × Q) + 1 := by
  refine ⟨fun h P Q _ _ _ _ _ _ hP hQ ↦ ?_, fun h P Q _ _ _ _ _ _ hP hQ ↦ ?_⟩
  · rw [posetDim_prod_comm (WithTop P) (WithBot Q), posetDim_prod_comm P Q]; exact h Q P hQ hP
  · rw [posetDim_prod_comm (WithBot P) (WithTop Q), posetDim_prod_comm P Q]; exact h Q P hQ hP

/-- The connected-poset restriction `Order.ConnectedTopTopProductDimQuestion` implies the full
unrestricted `Order.PosetProductDimConjecture`. -/
theorem posetProductDimConjecture_of_connectedTopTop :
    ConnectedTopTopProductDimQuestion → PosetProductDimConjecture := by
  intro h
  refine posetProductDimConjecture_iff_connected.mpr fun C D _ _ _ _ _ _ hC hD ↦ ?_
  rcases subsingleton_or_nontrivial C with hsub | hC_nt
  · exact posetDim_add_sub_le_of_subsingleton_left C D 2
  · rcases subsingleton_or_nontrivial D with hsub | hD_nt
    · exact posetDim_add_sub_le_of_subsingleton_right C D 2
    · have h1 : posetDim C + posetDim D =
          posetDim (WithBot (WithTop C) × WithBot (WithTop D)) := by
        rw [posetDim_prod_of_boundedOrder, posetDim_withBot_withTop_of_nontrivial C,
          posetDim_withBot_withTop_of_nontrivial D]
      let e : WithBot (WithTop C) × WithBot (WithTop D) ≃o
          WithTop (WithBot C) × WithTop (WithBot D) :=
        prodOrderIsoCongr (OrderIso.withBotWithTop C) (OrderIso.withBotWithTop D)
      have h2 : posetDim (WithBot (WithTop C) × WithBot (WithTop D)) ≤
          posetDim (WithBot C × WithBot D) + 1 := by
        rw [e.posetDim_eq]
        exact h (WithBot C) (WithBot D)
          (isConnectedPoset_withBot C) (isConnectedPoset_withBot D)
      have h3 := (connectedTopTopProductDimQuestion_iff_botBot.mp h) C D hC hD
      omega

/-- The connected-poset restriction `Order.ConnectedTopTopProductDimQuestion` implies
`Order.SameBoundProductDimConjecture` (since every poset with a least or greatest element is
connected). -/
theorem sameBoundProductDimConjecture_of_connectedTopTop :
    ConnectedTopTopProductDimQuestion → SameBoundProductDimConjecture := by
  intro h
  refine sameBoundProductDimConjecture_iff_connected.mpr fun C D _ _ _ _ _ _ hC hD hex ↦ ?_
  rcases subsingleton_or_nontrivial C with hsub | hC_nt
  · exact posetDim_add_sub_le_of_subsingleton_left C D 1
  · rcases subsingleton_or_nontrivial D with hsub | hD_nt
    · exact posetDim_add_sub_le_of_subsingleton_right C D 1
    · rcases hex with ⟨hbC, hbD⟩ | ⟨htC, htD⟩
      · have h1 := posetDim_withTop_prod_withTop_of_isBot hbC hbD
        have h2 := h C D hC hD
        omega
      · have h1 := posetDim_withBot_prod_withBot_of_isTop htC htD
        have h2 := (connectedTopTopProductDimQuestion_iff_botBot.mp h) C D hC hD
        omega

/-- The connected-poset restriction `Order.ConnectedBotTopProductDimQuestion` implies the full
unrestricted `Order.PosetProductDimConjecture`. -/
theorem posetProductDimConjecture_of_connectedBotTop :
    ConnectedBotTopProductDimQuestion → PosetProductDimConjecture := by
  intro h
  refine posetProductDimConjecture_iff_connected.mpr fun C D _ _ _ _ _ _ hC hD ↦ ?_
  rcases subsingleton_or_nontrivial C with hsub | hC_nt
  · exact posetDim_add_sub_le_of_subsingleton_left C D 2
  · rcases subsingleton_or_nontrivial D with hsub | hD_nt
    · exact posetDim_add_sub_le_of_subsingleton_right C D 2
    · have h1 : posetDim C + posetDim D =
          posetDim (WithBot (WithTop C) × WithBot (WithTop D)) := by
        rw [posetDim_prod_of_boundedOrder, posetDim_withBot_withTop_of_nontrivial C,
          posetDim_withBot_withTop_of_nontrivial D]
      let e : WithBot (WithTop C) × WithBot (WithTop D) ≃o
          WithBot (WithTop C) × WithTop (WithBot D) :=
        prodOrderIsoCongr (OrderIso.refl (WithBot (WithTop C))) (OrderIso.withBotWithTop D)
      have h2 : posetDim (WithBot (WithTop C) × WithBot (WithTop D)) ≤
          posetDim (WithTop C × WithBot D) + 1 := by
        rw [e.posetDim_eq]
        exact h (WithTop C) (WithBot D)
          (isConnectedPoset_withTop C) (isConnectedPoset_withBot D)
      have h3 := (connectedBotTopProductDimQuestion_iff_topBot.mp h) C D hC hD
      omega

/-- The connected-poset restriction `Order.ConnectedBotTopProductDimQuestion` implies
`Order.OppositeBoundProductDimConjecture` (since every poset with a least or greatest element is
connected). -/
theorem oppositeBoundProductDimConjecture_of_connectedBotTop :
    ConnectedBotTopProductDimQuestion → OppositeBoundProductDimConjecture := by
  intro h
  refine oppositeBoundProductDimConjecture_iff_connected.mpr fun C D _ _ _ _ _ _ hC hD hex ↦ ?_
  rcases subsingleton_or_nontrivial C with hsub | hC_nt
  · exact posetDim_add_sub_le_of_subsingleton_left C D 1
  · rcases subsingleton_or_nontrivial D with hsub | hD_nt
    · exact posetDim_add_sub_le_of_subsingleton_right C D 1
    · rcases hex with ⟨hbC, htD⟩ | ⟨htC, hbD⟩
      · have h1 := posetDim_withTop_prod_withBot_of_isBot_isTop hbC htD
        have h2 := (connectedBotTopProductDimQuestion_iff_topBot.mp h) C D hC hD
        omega
      · have h1 := posetDim_withBot_prod_withTop_of_isTop_isBot htC hbD
        have h2 := h C D hC hD
        omega

end ConnectedRestriction

end Order
