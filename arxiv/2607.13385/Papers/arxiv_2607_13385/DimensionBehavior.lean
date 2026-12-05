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

import PaperLib.Order.Hom.SigmaLex
import Mathlib.Tactic.FinCases

/-!
# Classifying Finite Posets by Dimension Behavior

This module formalizes Section 4 of George M. Bergman, *"Further thoughts on dimensions of
posets"*, `arXiv:2607.13385v1` (`re_poset_dim.tex`), studying the preorder and
equivalence relation induced on finite nonempty partially ordered sets by the Dushnik–Miller order
dimensions of their direct products with arbitrary test posets:

1. **Dimension-behavior preorder, equivalence, incomparability, and internal partitions**
   (`Order.DimBehaviorLE`, `Order.DimBehaviorEquiv`, `Order.DimBehaviorIncomp`,
   `Order.IsIncomparablePartition`, `OrderIso.ofIncomparablePartition`): universe-invariant
   relations $P \preccurlyeq P'$ ($\forall Q,\, \dim(P \times Q) \le \dim(P' \times Q)$) and
   $P \approx P'$ ($P \preccurlyeq P' \land P' \preccurlyeq P$), preservation of order dimension
   and chain-product absorbency, monotonicity along subposet embeddings, invariance under order
   isomorphisms and simultaneous order duality, and canonical equivalence between internal
   pairwise-incomparable set partitions $P = P_0 \sqcup \dots \sqcup P_{n-1}$ and external indexed
   disjoint sums $\Sigma_{i : \mathrm{Fin}\,n} P_i$.
2. **Product dimension of disconnected posets** (`Order.posetDim_prod_of_incomparablePartition`,
   `Order.posetDim_sigma_prod_of_two_le_posetDim`, reusing `Order.posetDim_sigma_prod_of_two_le`
   from `PaperLib.Order.Dimension.Conjectures`): the formula
   $\dim(P \times Q) = \max\bigl(2, \max_{i < n} \dim(P_i \times Q)\bigr)$ when $P$ decomposes into
   $n \ge 2$ incomparable pieces, together with its extension to $n \ge 1$ when $\dim(P) \ge 2$.
3. **$\preccurlyeq$-maximal summand criteria, infinite $\approx$-equivalence classes, and
   sharpness** (`Order.IsDimBehaviorMaximal`, `Order.exists_isDimBehaviorMaximal_ge`,
   `Order.dimBehaviorLE_sigma_of_maximal`, `Order.dimBehaviorEquiv_sigma_of_maximal`,
   `Order.PaddedPoset`, `Order.dimBehaviorEquiv_paddedPoset`,
   `Order.nonempty_orderIso_paddedPoset_iff`, `Order.sharpness_two_le_posetDim_sigma_of_maximal`,
   `Order.noniso_dim_three_sigma_maximal_witness`): sufficient conditions for $P \preccurlyeq P'$
   and $P \approx P'$ in terms of $\preccurlyeq$-maximal summands, construction of infinitely many
   pairwise non-isomorphic $\approx$-equivalent finite posets from any poset of dimension $\ge 2$,
   sharpness of the $\dim \ge 2$ hypothesis at $P = \mathbf{2}$ versus
   $P' = \mathbf{2} \sqcup \mathbf{2}$, and a non-degenerate dimension-$3$ witness with
   $\preccurlyeq$-incomparable connected maximal summands $S_3$ and $\mathbf{2} \times \mathbf{2}$
   alongside a strictly dominated summand $\mathbf{2}$.
4. **Open classification questions and logical relationships**
   (`Order.ChainDimBehaviorEquivQuestion`, `Order.EqualDimAbsorbencyEquivQuestion`,
   `Order.ConnectedDimBehaviorEquivIsoQuestion`, `Order.not_equalDimAbsorbency_and_connectedIso`,
   `Order.ConnectedDecompositionMaximalConverseQuestion`,
   `Order.TwoPieceDecompositionUniqueQuestion`, `Order.ConnectedEquivTwoPieceQuestion`,
   `Order.connectedDecompositionMaximalConverse_imp_twoPieceUnique`,
   `Order.connectedDecompositionMaximalConverse_imp_not_connectedEquivTwoPiece`): formal statements
   of the open questions of Section 4 under standard Lean axioms, incompatibility of the two
   opposite-extreme questions, non-self-dual obstruction under connected rigidity, and derivation
   of both two-piece special cases from the general connected-component converse question.

## Main declarations

- `Order.DimBehaviorLE`, `Order.dimBehaviorLE_iff_univ`, `Order.DimBehaviorLE.posetDim_prod_le`,
  `Order.DimBehaviorLE.posetDim_le`, `OrderEmbedding.dimBehaviorLE`,
  `Order.dimBehaviorLE_orderDual_iff`: dimension-behavior preorder $P \preccurlyeq P'$.
- `Order.DimBehaviorEquiv`, `Order.dimBehaviorEquiv_iff_univ`,
  `Order.DimBehaviorEquiv.posetDim_prod_eq`, `Order.DimBehaviorEquiv.posetDim_eq`,
  `Order.DimBehaviorEquiv.posetAbsorbency_eq`, `OrderIso.dimBehaviorEquiv`,
  `Order.dimBehaviorEquiv_orderDual_iff`: dimension-behavior equivalence $P \approx P'$ and
  preserved invariants.
- `Order.DimBehaviorIncomp`, `Order.dimBehaviorIncomp_standardExample_three_fin_two_prod`:
  incomparability under $\preccurlyeq$ and its concrete connected witness.
- `Order.IsIncomparablePartition`, `OrderIso.ofIncomparablePartition`,
  `Order.isConnectedPoset_iff_not_exists_incomparablePartition_two`: internal pairwise-incomparable
  subset partitions and canonical order isomorphism with `Σ i, S i`.
- `Order.posetDim_prod_of_incomparablePartition`, `Order.posetDim_sigma_prod_of_two_le_posetDim`:
  product-dimension formulas for internal partitions and disjoint sums of dimension $\ge 2$.
- `Order.IsDimBehaviorMaximal`, `Order.exists_isDimBehaviorMaximal_ge`,
  `Order.dimBehaviorLE_sigma_of_forall_le`, `Order.dimBehaviorLE_sigma_of_maximal`,
  `Order.dimBehaviorEquiv_sigma_of_forall_equiv`, `Order.dimBehaviorEquiv_sigma_of_maximal`,
  `Order.dimBehaviorLE_of_incomparablePartition`,
  `Order.dimBehaviorEquiv_of_incomparablePartition`: $\preccurlyeq$-maximal summand criteria.
- `Order.PaddedPoset`, `Order.dimBehaviorEquiv_paddedPoset`,
  `Order.nonempty_orderIso_paddedPoset_iff`, `Order.sharpness_two_le_posetDim_sigma_of_maximal`,
  `Order.noniso_dim_three_sigma_maximal_witness`: infinite non-isomorphic $\approx$-classes,
  hypothesis sharpness, and intended-domain non-vacuity witnesses.
- `Order.ChainDimBehaviorEquivQuestion`, `Order.EqualDimAbsorbencyEquivQuestion`,
  `Order.ConnectedDimBehaviorEquivIsoQuestion`, `Order.equalDimAbsorbencyEquivQuestion_imp_chain`,
  `Order.not_chainEquiv_and_connectedIso`, `Order.not_equalDimAbsorbency_and_connectedIso`,
  `Order.not_dimBehaviorEquiv_orderDual_of_connectedIso`,
  `Order.ConnectedDecompositionMaximalConverseQuestion`,
  `Order.TwoPieceDecompositionUniqueQuestion`, `Order.ConnectedEquivTwoPieceQuestion`,
  `Order.connectedDecompositionMaximalConverse_imp_twoPieceUnique`,
  `Order.connectedDecompositionMaximalConverse_imp_not_connectedEquivTwoPiece`: open questions of
  Section 4 and proved implications among them.

## Source correspondence

- `arXiv:2607.13385v1` (`re_poset_dim.tex`):
  - `\label{d.dim-beh}` (lines 376–434): `Order.DimBehaviorLE`, `Order.dimBehaviorLE_iff_univ`,
    `Order.DimBehaviorEquiv`, `Order.dimBehaviorEquiv_iff_univ`, `Order.DimBehaviorLE.posetDim_le`,
    `Order.DimBehaviorEquiv.posetDim_eq`, `Order.DimBehaviorEquiv.posetAbsorbency_eq`,
    `OrderEmbedding.dimBehaviorLE`, `OrderIso.dimBehaviorEquiv`,
    `Order.dimBehaviorLE_orderDual_iff`, `Order.dimBehaviorEquiv_orderDual_iff`,
    `Order.IsIncomparablePartition`, `OrderIso.ofIncomparablePartition`,
    `Order.isConnectedPoset_iff_not_exists_incomparablePartition_two`,
    `Order.ChainDimBehaviorEquivQuestion`.
  - `\label{d.dim+ab?}`, `\label{d.anyiso?}` (lines 419–429):
    `Order.EqualDimAbsorbencyEquivQuestion`, `Order.ConnectedDimBehaviorEquivIsoQuestion`,
    `Order.equalDimAbsorbencyEquivQuestion_imp_chain`, `Order.not_chainEquiv_and_connectedIso`,
    `Order.not_equalDimAbsorbency_and_connectedIso`,
    `Order.not_dimBehaviorEquiv_orderDual_of_connectedIso`.
  - `\label{L.ncnctd_prod}`, `\label{d.noncnctd_prod}` (lines 439–458):
    `Order.posetDim_prod_of_incomparablePartition` (together with
    `Order.posetDim_sigma_prod_of_two_le` in `PaperLib.Order.Dimension.Conjectures`).
  - `\label{P.max_Pi}` (lines 460–527): `Order.posetDim_sigma_prod_of_two_le_posetDim`,
    `Order.IsDimBehaviorMaximal`, `Order.exists_isDimBehaviorMaximal_ge`,
    `Order.dimBehaviorEquiv_sigma_of_forall_equiv`, `Order.dimBehaviorEquiv_sigma_of_maximal`,
    `Order.dimBehaviorEquiv_of_incomparablePartition`, `Order.PaddedPoset`,
    `Order.dimBehaviorEquiv_paddedPoset`, `Order.nonempty_orderIso_paddedPoset_iff`,
    `Order.sharpness_two_le_posetDim_sigma_of_maximal`,
    `Order.noniso_dim_three_sigma_maximal_witness`.
  - `\label{q.P0xP1=Q0xQ1?}`, `\label{d.2=1}` (lines 529–550): `Order.DimBehaviorIncomp`,
    `Order.ConnectedDecompositionMaximalConverseQuestion`,
    `Order.TwoPieceDecompositionUniqueQuestion`, `Order.ConnectedEquivTwoPieceQuestion`,
    `Order.connectedDecompositionMaximalConverse_imp_twoPieceUnique`,
    `Order.connectedDecompositionMaximalConverse_imp_not_connectedEquivTwoPiece`.
  - `\label{C.max_Pi}` (lines 555–566): `Order.dimBehaviorLE_sigma_of_forall_le`,
    `Order.dimBehaviorLE_sigma_of_maximal`, `Order.dimBehaviorLE_of_incomparablePartition`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Function

namespace Order

universe u v w

/-! ### Dimension-behavior preorder, equivalence, and internal incomparable partitions -/

section DimBehaviorBasic

private def prodCongrIso {A : Type*} {B : Type*} {C : Type*} {D : Type*}
    [Preorder A] [Preorder B] [Preorder C] [Preorder D] (e₁ : A ≃o B) (e₂ : C ≃o D) :
    A × C ≃o B × D where
  toFun ac := (e₁ ac.1, e₂ ac.2)
  invFun bd := (e₁.symm bd.1, e₂.symm bd.2)
  left_inv ac := Prod.ext (e₁.symm_apply_apply ac.1) (e₂.symm_apply_apply ac.2)
  right_inv bd := Prod.ext (e₁.apply_symm_apply bd.1) (e₂.apply_symm_apply bd.2)
  map_rel_iff' := Prod.mk_le_mk.trans (and_congr e₁.le_iff_le e₂.le_iff_le)

private def prodLeftDualOrderIso (P : Type*) (Q : Type*) [LE P] [LE Q] :
    (Pᵒᵈ × Q)ᵒᵈ ≃o P × Qᵒᵈ where
  toFun pq := (OrderDual.ofDual (OrderDual.ofDual pq).1, OrderDual.toDual (OrderDual.ofDual pq).2)
  invFun pq := OrderDual.toDual (OrderDual.toDual pq.1, OrderDual.ofDual pq.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Given finite partial orders $P$ and $P'$, the *dimension-behavior preorder* $P \preccurlyeq P'$
holds if $\dim(P \times Q) \le \dim(P' \times Q)$ for every finite nonempty partial order $Q$. -/
def DimBehaviorLE (P : Type u) (P' : Type v) [PartialOrder P] [Finite P]
    [PartialOrder P'] [Finite P'] : Prop :=
  ∀ (Q : Type) [PartialOrder Q] [Finite Q] [Nonempty Q],
    posetDim (P × Q) ≤ posetDim (P' × Q)

/-- Definitional unfolding of `Order.DimBehaviorLE`. -/
lemma dimBehaviorLE_def (P : Type u) (P' : Type v) [PartialOrder P] [Finite P]
    [PartialOrder P'] [Finite P'] :
    DimBehaviorLE P P' =
      ∀ (Q : Type) [PartialOrder Q] [Finite Q] [Nonempty Q],
        posetDim (P × Q) ≤ posetDim (P' × Q) := rfl

@[simp, grind =]
lemma dimBehaviorLE_iff {P : Type u} {P' : Type v} [PartialOrder P] [Finite P]
    [PartialOrder P'] [Finite P'] :
    DimBehaviorLE P P' ↔
      ∀ (Q : Type) [PartialOrder Q] [Finite Q] [Nonempty Q],
        posetDim (P × Q) ≤ posetDim (P' × Q) := Iff.rfl

/-- Universe invariance of `Order.DimBehaviorLE`: quantifying over finite nonempty test posets
$Q$ in `Type` is equivalent to quantifying over finite nonempty test posets $Q$ in any universe
`Type w`. -/
theorem dimBehaviorLE_iff_univ {P : Type u} {P' : Type v} [PartialOrder P] [Finite P]
    [PartialOrder P'] [Finite P'] :
    DimBehaviorLE P P' ↔
      ∀ (Q : Type w) [PartialOrder Q] [Finite Q] [Nonempty Q],
        posetDim (P × Q) ≤ posetDim (P' × Q) := by
  rw [dimBehaviorLE_iff]
  refine ⟨fun h Q _ _ _ ↦ ?_, fun h Q _ _ _ ↦ ?_⟩
  · classical
    have : Fintype Q := Fintype.ofFinite Q
    let eqv : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
    let poFin : PartialOrder (Fin (Fintype.card Q)) :=
      PartialOrder.lift eqv.symm eqv.symm.injective
    have hne : Nonempty (Fin (Fintype.card Q)) := Nonempty.map eqv ‹Nonempty Q›
    let isoQ : @OrderIso Q (Fin (Fintype.card Q)) _ poFin.toLE :=
      { toEquiv := eqv
        map_rel_iff' := fun {q₁ q₂} ↦ by
          change eqv.symm (eqv q₁) ≤ eqv.symm (eqv q₂) ↔ q₁ ≤ q₂
          simp only [Equiv.symm_apply_apply] }
    have hdimP : posetDim (P × Q) =
        @posetDim (P × Fin (Fintype.card Q)) (@Prod.instPartialOrder P _ _ poFin) inferInstance :=
      @OrderIso.posetDim_eq (P × Q) (P × Fin (Fintype.card Q)) _ _
        (@Prod.instPartialOrder P _ _ poFin) inferInstance
        (@prodCongrIso P P Q (Fin (Fintype.card Q)) _ _ _ poFin.toPreorder (OrderIso.refl P) isoQ)
    have hdimP' : posetDim (P' × Q) =
        @posetDim (P' × Fin (Fintype.card Q)) (@Prod.instPartialOrder P' _ _ poFin)
          inferInstance :=
      @OrderIso.posetDim_eq (P' × Q) (P' × Fin (Fintype.card Q)) _ _
        (@Prod.instPartialOrder P' _ _ poFin) inferInstance
        (@prodCongrIso P' P' Q (Fin (Fintype.card Q)) _ _ _ poFin.toPreorder
          (OrderIso.refl P') isoQ)
    rw [hdimP, hdimP']
    exact @h (Fin (Fintype.card Q)) poFin inferInstance hne
  · let eQ : ULift.{w} Q ≃o Q := ULift.orderIso
    rw [← (prodCongrIso (OrderIso.refl P) eQ).posetDim_eq,
      ← (prodCongrIso (OrderIso.refl P') eQ).posetDim_eq]
    exact h (ULift.{w} Q)

/-- Elimination of `Order.DimBehaviorLE` at an arbitrary finite nonempty test poset $Q$ in any
universe `Type w`. -/
theorem DimBehaviorLE.posetDim_prod_le {P : Type u} {P' : Type v} [PartialOrder P] [Finite P]
    [PartialOrder P'] [Finite P'] (h : DimBehaviorLE P P')
    (Q : Type w) [PartialOrder Q] [Finite Q] [Nonempty Q] :
    posetDim (P × Q) ≤ posetDim (P' × Q) :=
  dimBehaviorLE_iff_univ.mp h Q

/-- Given finite partial orders $P$ and $P'$, *dimension-behavior equivalence* $P \approx P'$ holds
if $P \preccurlyeq P'$ and $P' \preccurlyeq P$. -/
def DimBehaviorEquiv (P : Type u) (P' : Type v) [PartialOrder P] [Finite P]
    [PartialOrder P'] [Finite P'] : Prop :=
  DimBehaviorLE P P' ∧ DimBehaviorLE P' P

/-- Definitional unfolding of `Order.DimBehaviorEquiv`. -/
lemma dimBehaviorEquiv_def (P : Type u) (P' : Type v) [PartialOrder P] [Finite P]
    [PartialOrder P'] [Finite P'] :
    DimBehaviorEquiv P P' = (DimBehaviorLE P P' ∧ DimBehaviorLE P' P) := rfl

@[simp, grind =]
lemma dimBehaviorEquiv_iff {P : Type u} {P' : Type v} [PartialOrder P] [Finite P]
    [PartialOrder P'] [Finite P'] :
    DimBehaviorEquiv P P' ↔ DimBehaviorLE P P' ∧ DimBehaviorLE P' P := Iff.rfl

/-- Characterization of `Order.DimBehaviorEquiv` by equality of product dimensions across all
finite nonempty test posets $Q$ in `Type`. -/
theorem dimBehaviorEquiv_iff_forall {P : Type u} {P' : Type v} [PartialOrder P] [Finite P]
    [PartialOrder P'] [Finite P'] :
    DimBehaviorEquiv P P' ↔
      ∀ (Q : Type) [PartialOrder Q] [Finite Q] [Nonempty Q],
        posetDim (P × Q) = posetDim (P' × Q) :=
  ⟨fun ⟨h₁, h₂⟩ Q _ _ _ ↦ le_antisymm (h₁.posetDim_prod_le Q) (h₂.posetDim_prod_le Q),
    fun h ↦ ⟨dimBehaviorLE_iff.mpr fun Q _ _ _ ↦ (h Q).le,
      dimBehaviorLE_iff.mpr fun Q _ _ _ ↦ (h Q).ge⟩⟩

/-- Universe-polymorphic characterization of `Order.DimBehaviorEquiv`: $P \approx P'$ holds if and
only if $\dim(P \times Q) = \dim(P' \times Q)$ for every finite nonempty partial order $Q$ in
`Type w`. -/
theorem dimBehaviorEquiv_iff_univ {P : Type u} {P' : Type v} [PartialOrder P] [Finite P]
    [PartialOrder P'] [Finite P'] :
    DimBehaviorEquiv P P' ↔
      ∀ (Q : Type w) [PartialOrder Q] [Finite Q] [Nonempty Q],
        posetDim (P × Q) = posetDim (P' × Q) :=
  ⟨fun ⟨h₁, h₂⟩ Q _ _ _ ↦ le_antisymm (h₁.posetDim_prod_le Q) (h₂.posetDim_prod_le Q),
    fun h ↦ ⟨dimBehaviorLE_iff_univ.mpr fun Q _ _ _ ↦ (h Q).le,
      dimBehaviorLE_iff_univ.mpr fun Q _ _ _ ↦ (h Q).ge⟩⟩

/-- Elimination of `Order.DimBehaviorEquiv` at an arbitrary finite nonempty test poset $Q$ in any
universe `Type w`. -/
theorem DimBehaviorEquiv.posetDim_prod_eq {P : Type u} {P' : Type v} [PartialOrder P] [Finite P]
    [PartialOrder P'] [Finite P'] (h : DimBehaviorEquiv P P')
    (Q : Type w) [PartialOrder Q] [Finite Q] [Nonempty Q] :
    posetDim (P × Q) = posetDim (P' × Q) :=
  dimBehaviorEquiv_iff_univ.mp h Q

/-- Reflexivity of the dimension-behavior preorder $P \preccurlyeq P$. -/
theorem DimBehaviorLE.refl (P : Type u) [PartialOrder P] [Finite P] : DimBehaviorLE P P :=
  dimBehaviorLE_iff.mpr fun _ _ _ _ ↦ le_rfl

/-- Transitivity of the dimension-behavior preorder: if $P \preccurlyeq P'$ and
$P' \preccurlyeq P''$, then $P \preccurlyeq P''$. -/
theorem DimBehaviorLE.trans {P : Type u} {P' : Type v} {P'' : Type w}
    [PartialOrder P] [Finite P] [PartialOrder P'] [Finite P'] [PartialOrder P''] [Finite P'']
    (h₁ : DimBehaviorLE P P') (h₂ : DimBehaviorLE P' P'') : DimBehaviorLE P P'' :=
  dimBehaviorLE_iff.mpr fun Q _ _ _ ↦ (h₁.posetDim_prod_le Q).trans (h₂.posetDim_prod_le Q)

/-- Reflexivity of dimension-behavior equivalence $P \approx P$. -/
theorem DimBehaviorEquiv.refl (P : Type u) [PartialOrder P] [Finite P] : DimBehaviorEquiv P P :=
  ⟨DimBehaviorLE.refl P, DimBehaviorLE.refl P⟩

/-- Symmetry of dimension-behavior equivalence: if $P \approx P'$, then $P' \approx P$. -/
@[symm]
theorem DimBehaviorEquiv.symm {P : Type u} {P' : Type v} [PartialOrder P] [Finite P]
    [PartialOrder P'] [Finite P'] (h : DimBehaviorEquiv P P') : DimBehaviorEquiv P' P :=
  ⟨h.2, h.1⟩

/-- Transitivity of dimension-behavior equivalence: if $P \approx P'$ and $P' \approx P''$, then
$P \approx P''$. -/
theorem DimBehaviorEquiv.trans {P : Type u} {P' : Type v} {P'' : Type w}
    [PartialOrder P] [Finite P] [PartialOrder P'] [Finite P'] [PartialOrder P''] [Finite P'']
    (h₁ : DimBehaviorEquiv P P') (h₂ : DimBehaviorEquiv P' P'') : DimBehaviorEquiv P P'' :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

/-- Given finite partial orders $P$ and $P'$, *dimension-behavior incomparability* holds when
neither $P \preccurlyeq P'$ nor $P' \preccurlyeq P$. -/
def DimBehaviorIncomp (P : Type u) (P' : Type v) [PartialOrder P] [Finite P]
    [PartialOrder P'] [Finite P'] : Prop :=
  ¬ DimBehaviorLE P P' ∧ ¬ DimBehaviorLE P' P

/-- Definitional unfolding of `Order.DimBehaviorIncomp`. -/
lemma dimBehaviorIncomp_def (P : Type u) (P' : Type v) [PartialOrder P] [Finite P]
    [PartialOrder P'] [Finite P'] :
    DimBehaviorIncomp P P' = (¬ DimBehaviorLE P P' ∧ ¬ DimBehaviorLE P' P) := rfl

@[simp, grind =]
lemma dimBehaviorIncomp_iff {P : Type u} {P' : Type v} [PartialOrder P] [Finite P]
    [PartialOrder P'] [Finite P'] :
    DimBehaviorIncomp P P' ↔ ¬ DimBehaviorLE P P' ∧ ¬ DimBehaviorLE P' P := Iff.rfl

/-- Symmetry of dimension-behavior incomparability. -/
@[symm]
theorem DimBehaviorIncomp.symm {P : Type u} {P' : Type v} [PartialOrder P] [Finite P]
    [PartialOrder P'] [Finite P'] (h : DimBehaviorIncomp P P') : DimBehaviorIncomp P' P :=
  ⟨h.2, h.1⟩

/-- Evaluating at a singleton test poset $Q = \mathrm{Unit}$ shows that $P \preccurlyeq P'$
implies $\dim(P) \le \dim(P')$. -/
theorem DimBehaviorLE.posetDim_le {P : Type u} {P' : Type v} [PartialOrder P] [Finite P]
    [PartialOrder P'] [Finite P'] (h : DimBehaviorLE P P') : posetDim P ≤ posetDim P' := by
  simpa only [posetDim_prod_of_subsingleton_right] using h.posetDim_prod_le Unit

/-- Dimension-behavior-equivalent finite partial orders have equal order dimension:
$P \approx P' \implies \dim(P) = \dim(P')$. -/
theorem DimBehaviorEquiv.posetDim_eq {P : Type u} {P' : Type v} [PartialOrder P] [Finite P]
    [PartialOrder P'] [Finite P'] (h : DimBehaviorEquiv P P') : posetDim P = posetDim P' :=
  le_antisymm h.1.posetDim_le h.2.posetDim_le

/-- Dimension-behavior-equivalent finite partial orders absorb exactly the same chain arities. -/
theorem DimBehaviorEquiv.absorbsChainArity_iff {P : Type u} {P' : Type v}
    [PartialOrder P] [Finite P] [PartialOrder P'] [Finite P']
    (h : DimBehaviorEquiv P P') {k : ℕ} :
    AbsorbsChainArity P k ↔ AbsorbsChainArity P' k := by
  rw [Order.absorbsChainArity_iff, Order.absorbsChainArity_iff, h.posetDim_eq]
  refine ⟨fun hP m hm ↦ ?_, fun hP' m hm ↦ ?_⟩
  · have hne : ∀ i, Nonempty (Fin (m i)) := fun i ↦ ⟨⟨0, hm i⟩⟩
    exact (h.posetDim_prod_eq (∀ i, Fin (m i))).symm.trans (hP m hm)
  · have hne : ∀ i, Nonempty (Fin (m i)) := fun i ↦ ⟨⟨0, hm i⟩⟩
    exact (h.posetDim_prod_eq (∀ i, Fin (m i))).trans (hP' m hm)

/-- Dimension-behavior-equivalent finite nonempty partial orders have equal absorbency:
$P \approx P' \implies \mathrm{abs}(P) = \mathrm{abs}(P')$. -/
theorem DimBehaviorEquiv.posetAbsorbency_eq {P : Type u} {P' : Type v}
    [PartialOrder P] [Finite P] [Nonempty P] [PartialOrder P'] [Finite P'] [Nonempty P']
    (h : DimBehaviorEquiv P P') : posetAbsorbency P = posetAbsorbency P' :=
  le_antisymm
    (le_posetAbsorbency_iff.mpr (h.absorbsChainArity_iff.mp (absorbsChainArity_posetAbsorbency P)))
    (le_posetAbsorbency_iff.mpr
      (h.absorbsChainArity_iff.mpr (absorbsChainArity_posetAbsorbency P')))

/-- Monotonicity of dimension behavior under subposet embeddings: every order embedding
$f : P \hookrightarrow_o P'$ implies $P \preccurlyeq P'$. -/
theorem _root_.OrderEmbedding.dimBehaviorLE {P : Type u} {P' : Type v}
    [PartialOrder P] [Finite P] [PartialOrder P'] [Finite P'] (f : P ↪o P') :
    DimBehaviorLE P P' :=
  dimBehaviorLE_iff.mpr fun Q _ _ _ ↦
    (OrderEmbedding.ofMapLEIff (fun pq : P × Q ↦ (f pq.1, pq.2)) fun _ _ ↦
      Prod.mk_le_mk.trans (and_congr_left' f.le_iff_le)).posetDim_le

/-- Order-isomorphic finite partial orders are dimension-behavior equivalent:
$(P \simeq_o P') \implies P \approx P'$. -/
theorem _root_.OrderIso.dimBehaviorEquiv {P : Type u} {P' : Type v}
    [PartialOrder P] [Finite P] [PartialOrder P'] [Finite P'] (e : P ≃o P') :
    DimBehaviorEquiv P P' :=
  ⟨e.toOrderEmbedding.dimBehaviorLE, e.symm.toOrderEmbedding.dimBehaviorLE⟩

/-- Simultaneous order duality preserves and reflects the dimension-behavior preorder:
$P^{\mathrm{od}} \preccurlyeq P'^{\mathrm{od}} \iff P \preccurlyeq P'$. -/
theorem dimBehaviorLE_orderDual_iff {P : Type u} {P' : Type v}
    [PartialOrder P] [Finite P] [PartialOrder P'] [Finite P'] :
    DimBehaviorLE Pᵒᵈ P'ᵒᵈ ↔ DimBehaviorLE P P' := by
  rw [dimBehaviorLE_iff, dimBehaviorLE_iff]
  refine ⟨fun h Q _ _ _ ↦ ?_, fun h Q _ _ _ ↦ ?_⟩
  · have hQ := h Qᵒᵈ
    rw [← posetDim_orderDual (Pᵒᵈ × Qᵒᵈ), (prodLeftDualOrderIso P Qᵒᵈ).posetDim_eq,
      ← posetDim_orderDual (P'ᵒᵈ × Qᵒᵈ), (prodLeftDualOrderIso P' Qᵒᵈ).posetDim_eq] at hQ
    simpa only [(prodCongrIso (OrderIso.refl P) (OrderIso.dualDual Q)).posetDim_eq,
      (prodCongrIso (OrderIso.refl P') (OrderIso.dualDual Q)).posetDim_eq] using hQ
  · rw [← posetDim_orderDual (Pᵒᵈ × Q), (prodLeftDualOrderIso P Q).posetDim_eq,
      ← posetDim_orderDual (P'ᵒᵈ × Q), (prodLeftDualOrderIso P' Q).posetDim_eq]
    exact h Qᵒᵈ

/-- Simultaneous order duality preserves and reflects dimension-behavior equivalence:
$P^{\mathrm{od}} \approx P'^{\mathrm{od}} \iff P \approx P'$. -/
theorem dimBehaviorEquiv_orderDual_iff {P : Type u} {P' : Type v}
    [PartialOrder P] [Finite P] [PartialOrder P'] [Finite P'] :
    DimBehaviorEquiv Pᵒᵈ P'ᵒᵈ ↔ DimBehaviorEquiv P P' := by
  rw [dimBehaviorEquiv_iff, dimBehaviorEquiv_iff, dimBehaviorLE_orderDual_iff,
    dimBehaviorLE_orderDual_iff]

/-- Any self-dual finite partial order ($P^{\mathrm{od}} \simeq_o P$) is dimension-behavior
equivalent to its order dual. -/
theorem dimBehaviorEquiv_orderDual_of_orderIso {P : Type u} [PartialOrder P] [Finite P]
    (e : Pᵒᵈ ≃o P) : DimBehaviorEquiv Pᵒᵈ P :=
  e.dimBehaviorEquiv

/-- An indexed family $S : \mathrm{Fin}\,n \to \mathrm{Set}\,P$ is an *incomparable partition* of
$(P, \le)$ if each $S_i$ is nonempty, the sets $S_i$ are pairwise disjoint and cover $P$, and no
element of $S_i$ is comparable with any element of $S_j$ for $i \ne j$. -/
def IsIncomparablePartition {P : Type*} [LE P] {n : ℕ} (S : Fin n → Set P) : Prop :=
  (∀ i, (S i).Nonempty) ∧ Pairwise (Disjoint on S) ∧ (⋃ i, S i) = Set.univ ∧
    ∀ ⦃i j⦄, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S j, ¬ (x ≤ y ∨ y ≤ x)

/-- Definitional unfolding of `Order.IsIncomparablePartition`. -/
lemma isIncomparablePartition_def {P : Type*} [LE P] {n : ℕ} (S : Fin n → Set P) :
    IsIncomparablePartition S =
      ((∀ i, (S i).Nonempty) ∧ Pairwise (Disjoint on S) ∧ (⋃ i, S i) = Set.univ ∧
        ∀ ⦃i j⦄, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S j, ¬ (x ≤ y ∨ y ≤ x)) := rfl

@[simp, grind =]
lemma isIncomparablePartition_iff {P : Type*} [LE P] {n : ℕ} {S : Fin n → Set P} :
    IsIncomparablePartition S ↔
      (∀ i, (S i).Nonempty) ∧ Pairwise (Disjoint on S) ∧ (⋃ i, S i) = Set.univ ∧
        ∀ ⦃i j⦄, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S j, ¬ (x ≤ y ∨ y ≤ x) := Iff.rfl

/-- Canonical order isomorphism $(\Sigma_{i : \mathrm{Fin}\,n} S_i) \simeq_o P$ identifying an
external indexed disjoint sum with a relational type $P$ decomposed by an incomparable subset
partition $S$. -/
noncomputable def _root_.OrderIso.ofIncomparablePartition {P : Type*} [LE P] {n : ℕ}
    {S : Fin n → Set P} (hS : IsIncomparablePartition S) : (Σ i, S i) ≃o P := by
  classical
  have hcov : ∀ x : P, ∃ i : Fin n, x ∈ S i := fun x ↦
    Set.mem_iUnion.mp (hS.2.2.1.symm ▸ Set.mem_univ x)
  refine
    { toFun := fun p ↦ p.2.1
      invFun := fun x ↦ ⟨(hcov x).choose, ⟨x, (hcov x).choose_spec⟩⟩
      left_inv := fun ⟨i, ⟨x, hx⟩⟩ ↦ ?_
      right_inv := fun _ ↦ rfl
      map_rel_iff' := ?_ }
  · have hi : (hcov x).choose = i := by
      by_contra hne
      exact Set.disjoint_left.mp (hS.2.1 hne) (hcov x).choose_spec hx
    cases hi
    rfl
  · rintro ⟨i, ⟨x, hx⟩⟩ ⟨j, ⟨y, hy⟩⟩
    change x ≤ y ↔ (⟨i, ⟨x, hx⟩⟩ : Σ k, S k) ≤ ⟨j, ⟨y, hy⟩⟩
    by_cases hij : i = j
    · subst hij
      exact (@Sigma.mk_le_mk_iff (Fin n) (fun k ↦ ↥(S k)) _ i ⟨x, hx⟩ ⟨y, hy⟩).symm
    · exact iff_of_false
        (fun hxy ↦ hS.2.2.2 hij x hx y hy (Or.inl hxy))
        (fun h ↦ hij ((@Sigma.le_def (Fin n) (fun k ↦ ↥(S k)) _ ⟨i, ⟨x, hx⟩⟩ ⟨j, ⟨y, hy⟩⟩).mp h).1)

/-- Pointwise formula for the forward map of `OrderIso.ofIncomparablePartition`. -/
lemma _root_.OrderIso.ofIncomparablePartition_def {P : Type*} [LE P] {n : ℕ}
    {S : Fin n → Set P} (hS : IsIncomparablePartition S) (p : Σ i, S i) :
    OrderIso.ofIncomparablePartition hS p = p.2.1 := rfl

@[simp, grind =]
lemma _root_.OrderIso.ofIncomparablePartition_apply {P : Type*} [LE P] {n : ℕ}
    {S : Fin n → Set P} (hS : IsIncomparablePartition S) (i : Fin n) (x : S i) :
    OrderIso.ofIncomparablePartition hS ⟨i, x⟩ = x.1 := rfl

@[simp, grind =]
lemma _root_.OrderIso.coe_ofIncomparablePartition_symm_snd {P : Type*} [LE P] {n : ℕ}
    {S : Fin n → Set P} (hS : IsIncomparablePartition S) (x : P) :
    (((OrderIso.ofIncomparablePartition hS).symm x).2 : P) = x :=
  (OrderIso.ofIncomparablePartition hS).apply_symm_apply x

/-- A partial order $P$ is connected (`Order.IsConnectedPoset`) if and only if $P$ admits no
two-piece incomparable subset partition $P = S_0 \sqcup S_1$. -/
theorem isConnectedPoset_iff_not_exists_incomparablePartition_two {P : Type*} [PartialOrder P] :
    IsConnectedPoset P ↔ ¬ ∃ S : Fin 2 → Set P, IsIncomparablePartition S := by
  rw [isConnectedPoset_iff]
  refine ⟨fun h ⟨S, hne, _, hcov, hinc⟩ ↦ ?_, fun h ⟨P₀, P₁, h₀, h₁, hcov, hinc⟩ ↦ ?_⟩
  · refine h ⟨S 0, S 1, hne 0, hne 1, ?_, fun x hx y hy ↦ hinc (by decide) x hx y hy⟩
    ext z
    rw [Set.mem_union, ← Fin.exists_fin_two (p := fun i ↦ z ∈ S i), ← Set.mem_iUnion, hcov]
  · let S : Fin 2 → Set P := fun i ↦ if i = 0 then P₀ else P₁
    have hdisj : Disjoint P₀ P₁ :=
      Set.disjoint_left.mpr fun z hz₀ hz₁ ↦ hinc z hz₀ z hz₁ (Or.inl le_rfl)
    refine h ⟨S, fun i ↦ ?_, fun i j hij ↦ ?_, ?_, fun i j hij x hx y hy ↦ ?_⟩
    · fin_cases i
      · exact h₀
      · exact h₁
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hdisj
      · exact hdisj.symm
      · exact absurd rfl hij
    · ext z
      refine ⟨fun _ ↦ Set.mem_univ z, fun _ ↦ ?_⟩
      rcases (hcov ▸ Set.mem_univ z : z ∈ P₀ ∪ P₁) with hz₀ | hz₁
      · exact Set.mem_iUnion.mpr ⟨0, hz₀⟩
      · exact Set.mem_iUnion.mpr ⟨1, hz₁⟩
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hinc x hx y hy
      · exact fun hxy ↦ hinc y hy x hx hxy.symm
      · exact absurd rfl hij

end DimBehaviorBasic

/-! ### Product dimension of disconnected posets -/

section DisconnectedProducts

/-- **Product dimension under an internal incomparable partition ($n \ge 2$)**: if a finite partial
order $P$ admits an incomparable subset partition $P = S_0 \sqcup \dots \sqcup S_{n-1}$ with
$n \ge 2$, then for every finite nonempty partial order $Q$,
$\dim(P \times Q) = \max\bigl(2, \sup_{i < n} \dim(S_i \times Q)\bigr)$. -/
theorem posetDim_prod_of_incomparablePartition {P : Type*} [PartialOrder P] [Finite P]
    {n : ℕ} (hn : 2 ≤ n) {S : Fin n → Set P} (hS : IsIncomparablePartition S)
    (Q : Type*) [PartialOrder Q] [Finite Q] [Nonempty Q] :
    posetDim (P × Q) = max 2 (Finset.univ.sup fun i ↦ posetDim (S i × Q)) := by
  have hne : ∀ i, Nonempty (S i) := fun i ↦ (hS.1 i).to_subtype
  rw [← (prodCongrIso (OrderIso.ofIncomparablePartition hS) (OrderIso.refl Q)).posetDim_eq,
    posetDim_sigma_prod_of_two_le hn Q]

/-- **Product dimension of a disjoint sum of dimension $\ge 2$**: if
$\Sigma_{i : \mathrm{Fin}\,n} P_i$ has dimension at least $2$ (without requiring $n \ge 2$), then
for every finite nonempty partial order $Q$,
$\dim\bigl((\Sigma_{i : \mathrm{Fin}\,n} P_i) \times Q\bigr) =
\max\bigl(2, \sup_{i < n} \dim(P_i \times Q)\bigr)$. -/
theorem posetDim_sigma_prod_of_two_le_posetDim {n : ℕ}
    {P : Fin n → Type*} [∀ i, PartialOrder (P i)] [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    (hdim : 2 ≤ posetDim (Σ i, P i))
    (Q : Type*) [PartialOrder Q] [Finite Q] [Nonempty Q] :
    posetDim ((Σ i, P i) × Q) = max 2 (Finset.univ.sup fun i ↦ posetDim (P i × Q)) := by
  rcases lt_trichotomy n 1 with hn0 | rfl | hn2
  · obtain rfl : n = 0 := by omega
    have hzero : posetDim (Σ i : Fin 0, P i) = 0 := posetDim_of_subsingleton _
    omega
  · have hisoP : posetDim (Σ i : Fin 1, P i) = posetDim (P 0) :=
      (OrderIso.uniqueSigma P).posetDim_eq
    have hisoPQ : posetDim ((Σ i : Fin 1, P i) × Q) = posetDim (P 0 × Q) :=
      (prodCongrIso (OrderIso.uniqueSigma P) (OrderIso.refl Q)).posetDim_eq
    have hsup : (Finset.univ.sup fun i : Fin 1 ↦ posetDim (P i × Q)) = posetDim (P 0 × Q) := by
      have h0 : (default : Fin 1) = 0 := rfl
      rw [Finset.univ_unique, h0, Finset.sup_singleton]
    have hge2 : 2 ≤ posetDim (P 0 × Q) :=
      (hisoP ▸ hdim).trans (posetDim_left_le_prod (P 0) Q)
    rw [hisoPQ, hsup, max_eq_right hge2]
  · exact posetDim_sigma_prod_of_two_le hn2 Q

end DisconnectedProducts

/-! ### $\preccurlyeq$-maximal summands and equivalence of disjoint sums -/

section MaximalSummands

/-- An index $i \in \iota$ is *$\preccurlyeq$-maximal* in a family of finite partial orders
$P : \iota \to \mathrm{Type}^*$ if no member $P_j$ strictly dominates $P_i$ under
`Order.DimBehaviorLE` (that is, $P_i \preccurlyeq P_j \implies P_j \preccurlyeq P_i$). -/
def IsDimBehaviorMaximal {ι : Type*} (P : ι → Type*) [∀ i, PartialOrder (P i)]
    [∀ i, Finite (P i)] (i : ι) : Prop :=
  ∀ j : ι, DimBehaviorLE (P i) (P j) → DimBehaviorLE (P j) (P i)

/-- Definitional unfolding of `Order.IsDimBehaviorMaximal`. -/
lemma isDimBehaviorMaximal_def {ι : Type*} (P : ι → Type*) [∀ i, PartialOrder (P i)]
    [∀ i, Finite (P i)] (i : ι) :
    IsDimBehaviorMaximal P i =
      ∀ j : ι, DimBehaviorLE (P i) (P j) → DimBehaviorLE (P j) (P i) := rfl

@[simp, grind =]
lemma isDimBehaviorMaximal_iff {ι : Type*} {P : ι → Type*} [∀ i, PartialOrder (P i)]
    [∀ i, Finite (P i)] {i : ι} :
    IsDimBehaviorMaximal P i ↔
      ∀ j : ι, DimBehaviorLE (P i) (P j) → DimBehaviorLE (P j) (P i) := Iff.rfl

/-- Every member $P_{i_0}$ of a finite family of finite partial orders is dominated under
$\preccurlyeq$ by at least one $\preccurlyeq$-maximal member $P_i$ of the family. -/
theorem exists_isDimBehaviorMaximal_ge {ι : Type*} [Finite ι] (P : ι → Type*)
    [∀ i, PartialOrder (P i)] [∀ i, Finite (P i)] (i₀ : ι) :
    ∃ i : ι, DimBehaviorLE (P i₀) (P i) ∧ IsDimBehaviorMaximal P i := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let upper : Finset ι := Finset.univ.filter fun i ↦ DimBehaviorLE (P i₀) (P i)
  have hi₀ : i₀ ∈ upper := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, DimBehaviorLE.refl (P i₀)⟩
  let lowerSet : ι → Finset ι := fun i ↦ Finset.univ.filter fun k ↦ DimBehaviorLE (P k) (P i)
  obtain ⟨i, hi_mem, hi_max⟩ :=
    Finset.exists_max_image upper (fun k ↦ (lowerSet k).card) ⟨i₀, hi₀⟩
  have hi₀i : DimBehaviorLE (P i₀) (P i) := (Finset.mem_filter.mp hi_mem).2
  refine ⟨i, hi₀i, isDimBehaviorMaximal_iff.mpr fun j hij ↦ ?_⟩
  have hj_mem : j ∈ upper := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hi₀i.trans hij⟩
  have hsub : lowerSet i ⊆ lowerSet j := fun k hk ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ k, (Finset.mem_filter.mp hk).2.trans hij⟩
  have heq : lowerSet i = lowerSet j :=
    Finset.eq_of_subset_of_card_le hsub (hi_max j hj_mem)
  have hj_in : j ∈ lowerSet i := heq ▸
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, DimBehaviorLE.refl (P j)⟩
  exact (Finset.mem_filter.mp hj_in).2

/-- Sufficient condition for $P \preccurlyeq P'$ between finite disjoint sums (without restricting
to $\preccurlyeq$-maximal summands): if $\dim(\Sigma_{i'} P'_{i'}) \ge 2$ and every summand $P_i$
satisfies $P_i \preccurlyeq P'_{i'}$ for some $i'$, then
$\Sigma_i P_i \preccurlyeq \Sigma_{i'} P'_{i'}$. -/
theorem dimBehaviorLE_sigma_of_forall_le {n n' : ℕ}
    {P : Fin n → Type*} [∀ i, PartialOrder (P i)] [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    {P' : Fin n' → Type*} [∀ i', PartialOrder (P' i')] [∀ i', Finite (P' i')]
    [∀ i', Nonempty (P' i')]
    (hP' : 2 ≤ posetDim (Σ i', P' i'))
    (hle : ∀ i, ∃ i', DimBehaviorLE (P i) (P' i')) :
    DimBehaviorLE (Σ i, P i) (Σ i', P' i') := by
  refine dimBehaviorLE_iff.mpr fun Q _ _ _ ↦ ?_
  rw [posetDim_sigma_prod_of_two_le_posetDim hP' Q]
  have hbound : ∀ i : Fin n,
      posetDim (P i × Q) ≤ max 2 (Finset.univ.sup fun i' ↦ posetDim (P' i' × Q)) := fun i ↦ by
    obtain ⟨i', hii'⟩ := hle i
    exact (hii'.posetDim_prod_le Q).trans
      ((Finset.le_sup (f := fun j' ↦ posetDim (P' j' × Q)) (Finset.mem_univ i')).trans
        (le_max_right _ _))
  rcases lt_trichotomy n 1 with hn0 | rfl | hn2
  · obtain rfl : n = 0 := by omega
    simp only [posetDim_of_subsingleton ((Σ i : Fin 0, P i) × Q), Nat.zero_le]
  · rw [(prodCongrIso (OrderIso.uniqueSigma P) (OrderIso.refl Q)).posetDim_eq]
    exact hbound default
  · rw [posetDim_sigma_prod_of_two_le hn2 Q]
    exact max_le (le_max_left _ _) (Finset.sup_le fun i _ ↦ hbound i)

/-- **$\preccurlyeq$-maximal summand criterion for $P \preccurlyeq P'$**: for finite disjoint sums
$P = \Sigma_{i : \mathrm{Fin}\,n} P_i$ and $P' = \Sigma_{i' : \mathrm{Fin}\,n'} P'_{i'}$ with
$\dim(P') \ge 2$, if every $\preccurlyeq$-maximal member $P_i$ satisfies $P_i \preccurlyeq P'_{i'}$
for some $\preccurlyeq$-maximal member $P'_{i'}$, then $P \preccurlyeq P'$. -/
theorem dimBehaviorLE_sigma_of_maximal {n n' : ℕ}
    {P : Fin n → Type*} [∀ i, PartialOrder (P i)] [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    {P' : Fin n' → Type*} [∀ i', PartialOrder (P' i')] [∀ i', Finite (P' i')]
    [∀ i', Nonempty (P' i')]
    (hP' : 2 ≤ posetDim (Σ i', P' i'))
    (hmax : ∀ i, IsDimBehaviorMaximal P i →
      ∃ i', IsDimBehaviorMaximal P' i' ∧ DimBehaviorLE (P i) (P' i')) :
    DimBehaviorLE (Σ i, P i) (Σ i', P' i') := by
  refine dimBehaviorLE_sigma_of_forall_le hP' fun i₀ ↦ ?_
  obtain ⟨i, hi₀i, himax⟩ := exists_isDimBehaviorMaximal_ge P i₀
  obtain ⟨i', _, hii'⟩ := hmax i himax
  exact ⟨i', hi₀i.trans hii'⟩

/-- Sufficient condition for $P \approx P'$ between finite disjoint sums of dimension $\ge 2$
without restricting to $\preccurlyeq$-maximal summands: if every $P_i$ is $\approx$-equivalent to
some $P'_{i'}$ and every $P'_{i'}$ is $\approx$-equivalent to some $P_i$, then
$\Sigma_i P_i \approx \Sigma_{i'} P'_{i'}$. -/
theorem dimBehaviorEquiv_sigma_of_forall_equiv {n n' : ℕ}
    {P : Fin n → Type*} [∀ i, PartialOrder (P i)] [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    {P' : Fin n' → Type*} [∀ i', PartialOrder (P' i')] [∀ i', Finite (P' i')]
    [∀ i', Nonempty (P' i')]
    (hP : 2 ≤ posetDim (Σ i, P i)) (hP' : 2 ≤ posetDim (Σ i', P' i'))
    (hPP' : ∀ i, ∃ i', DimBehaviorEquiv (P i) (P' i'))
    (hP'P : ∀ i', ∃ i, DimBehaviorEquiv (P' i') (P i)) :
    DimBehaviorEquiv (Σ i, P i) (Σ i', P' i') :=
  ⟨dimBehaviorLE_sigma_of_forall_le hP' fun i ↦ let ⟨i', h⟩ := hPP' i; ⟨i', h.1⟩,
    dimBehaviorLE_sigma_of_forall_le hP fun i' ↦ let ⟨i, h⟩ := hP'P i'; ⟨i, h.1⟩⟩

/-- **$\preccurlyeq$-maximal summand criterion for $P \approx P'$**: for finite disjoint sums
$P = \Sigma_{i : \mathrm{Fin}\,n} P_i$ and $P' = \Sigma_{i' : \mathrm{Fin}\,n'} P'_{i'}$ each having
dimension at least $2$, if every $\preccurlyeq$-maximal member $P_i$ is $\approx$-equivalent to
some $\preccurlyeq$-maximal member $P'_{i'}$ and vice versa, then $P \approx P'$. -/
theorem dimBehaviorEquiv_sigma_of_maximal {n n' : ℕ}
    {P : Fin n → Type*} [∀ i, PartialOrder (P i)] [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    {P' : Fin n' → Type*} [∀ i', PartialOrder (P' i')] [∀ i', Finite (P' i')]
    [∀ i', Nonempty (P' i')]
    (hP : 2 ≤ posetDim (Σ i, P i)) (hP' : 2 ≤ posetDim (Σ i', P' i'))
    (hPP' : ∀ i, IsDimBehaviorMaximal P i →
      ∃ i', IsDimBehaviorMaximal P' i' ∧ DimBehaviorEquiv (P i) (P' i'))
    (hP'P : ∀ i', IsDimBehaviorMaximal P' i' →
      ∃ i, IsDimBehaviorMaximal P i ∧ DimBehaviorEquiv (P' i') (P i)) :
    DimBehaviorEquiv (Σ i, P i) (Σ i', P' i') :=
  ⟨dimBehaviorLE_sigma_of_maximal hP' fun i hi ↦
      let ⟨i', hi', heqv⟩ := hPP' i hi; ⟨i', hi', heqv.1⟩,
    dimBehaviorLE_sigma_of_maximal hP fun i' hi' ↦
      let ⟨i, hi, heqv⟩ := hP'P i' hi'; ⟨i, hi, heqv.1⟩⟩

/-- Internal-partition form of the $\preccurlyeq$-maximal criterion for $P \preccurlyeq P'$. -/
theorem dimBehaviorLE_of_incomparablePartition {P : Type*} {P' : Type*}
    [PartialOrder P] [Finite P] [PartialOrder P'] [Finite P']
    {n n' : ℕ} {S : Fin n → Set P} {S' : Fin n' → Set P'}
    (hS : IsIncomparablePartition S) (hS' : IsIncomparablePartition S')
    (hP' : 2 ≤ posetDim P')
    (hmax : ∀ i, IsDimBehaviorMaximal (fun k ↦ S k) i →
      ∃ i', IsDimBehaviorMaximal (fun k' ↦ S' k') i' ∧ DimBehaviorLE (S i) (S' i')) :
    DimBehaviorLE P P' := by
  have hne : ∀ i, Nonempty (S i) := fun i ↦ (hS.1 i).to_subtype
  have hne' : ∀ i', Nonempty (S' i') := fun i' ↦ (hS'.1 i').to_subtype
  have hdim' : 2 ≤ posetDim (Σ i', S' i') := by
    rwa [(OrderIso.ofIncomparablePartition hS').posetDim_eq]
  exact (OrderIso.ofIncomparablePartition hS).symm.toOrderEmbedding.dimBehaviorLE.trans
    ((dimBehaviorLE_sigma_of_maximal hdim' hmax).trans
      (OrderIso.ofIncomparablePartition hS').toOrderEmbedding.dimBehaviorLE)

/-- Internal-partition form of the $\preccurlyeq$-maximal criterion for $P \approx P'$. -/
theorem dimBehaviorEquiv_of_incomparablePartition {P : Type*} {P' : Type*}
    [PartialOrder P] [Finite P] [PartialOrder P'] [Finite P']
    {n n' : ℕ} {S : Fin n → Set P} {S' : Fin n' → Set P'}
    (hS : IsIncomparablePartition S) (hS' : IsIncomparablePartition S')
    (hP : 2 ≤ posetDim P) (hP' : 2 ≤ posetDim P')
    (hPP' : ∀ i, IsDimBehaviorMaximal (fun k ↦ S k) i →
      ∃ i', IsDimBehaviorMaximal (fun k' ↦ S' k') i' ∧ DimBehaviorEquiv (S i) (S' i'))
    (hP'P : ∀ i', IsDimBehaviorMaximal (fun k' ↦ S' k') i' →
      ∃ i, IsDimBehaviorMaximal (fun k ↦ S k) i ∧ DimBehaviorEquiv (S' i') (S i)) :
    DimBehaviorEquiv P P' :=
  ⟨dimBehaviorLE_of_incomparablePartition hS hS' hP' fun i hi ↦
      let ⟨i', hi', heqv⟩ := hPP' i hi; ⟨i', hi', heqv.1⟩,
    dimBehaviorLE_of_incomparablePartition hS' hS hP fun i' hi' ↦
      let ⟨i, hi, heqv⟩ := hP'P i' hi'; ⟨i, hi, heqv.1⟩⟩

end MaximalSummands

/-! ### Infinite non-isomorphic $\approx$-classes, sharpness, and non-degenerate witnesses -/

section FamiliesAndWitnesses

private def boolFamily (P₀ P₁ : Type u) : Bool → Type u
  | false => P₀
  | true => P₁

private instance instPartialOrderBoolFamily {P₀ P₁ : Type u} [PartialOrder P₀] [PartialOrder P₁] :
    ∀ b, PartialOrder (boolFamily P₀ P₁ b)
  | false => inferInstanceAs (PartialOrder P₀)
  | true => inferInstanceAs (PartialOrder P₁)

private instance instFiniteBoolFamily {P₀ P₁ : Type u} [Finite P₀] [Finite P₁] :
    ∀ b, Finite (boolFamily P₀ P₁ b)
  | false => inferInstanceAs (Finite P₀)
  | true => inferInstanceAs (Finite P₁)

private instance instNonemptyBoolFamily {P₀ P₁ : Type u} [Nonempty P₀] [Nonempty P₁] :
    ∀ b, Nonempty (boolFamily P₀ P₁ b)
  | false => inferInstanceAs (Nonempty P₀)
  | true => inferInstanceAs (Nonempty P₁)

private abbrev twoFamily (P₀ P₁ : Type u) (i : Fin 2) : Type u :=
  boolFamily P₀ P₁ (i == 1)

private abbrev threeFamily (P₀ P₁ P₂ : Type u) (i : Fin 3) : Type u :=
  boolFamily P₀ (boolFamily P₁ P₂ (i == 2)) (i != 0)

private def sumEquivSigmaTwoFamily (P₀ P₁ : Type u) [PartialOrder P₀] [PartialOrder P₁] :
    (P₀ ⊕ P₁) ≃o Σ i : Fin 2, twoFamily P₀ P₁ i where
  toFun s := match s with | Sum.inl a => ⟨0, a⟩ | Sum.inr b => ⟨1, b⟩
  invFun := fun ⟨i, x⟩ ↦
    if h : i = 0 then Sum.inl (by subst h; exact x)
    else Sum.inr (by have h1 : i = 1 := (by omega); subst h1; exact x)
  left_inv := by rintro (a | b) <;> rfl
  right_inv := by rintro ⟨i, x⟩; fin_cases i <;> rfl
  map_rel_iff' := by
    rintro (a₁ | b₁) (a₂ | b₂)
    · exact Sigma.mk_le_mk_iff.trans Sum.inl_le_inl_iff.symm
    · exact iff_of_false (fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (Sigma.le_def.mp h).1)
        Sum.not_inl_le_inr
    · exact iff_of_false (fun h ↦ (by decide : (1 : Fin 2) ≠ 0) (Sigma.le_def.mp h).1)
        Sum.not_inr_le_inl
    · exact Sigma.mk_le_mk_iff.trans Sum.inr_le_inr_iff.symm

private def sumSumEquivThreeFamily (P₀ P₁ P₂ : Type u) :
    ((P₀ ⊕ P₁) ⊕ P₂) ≃ Σ i : Fin 3, threeFamily P₀ P₁ P₂ i where
  toFun
    | Sum.inl (Sum.inl a) => ⟨0, a⟩
    | Sum.inl (Sum.inr b) => ⟨1, b⟩
    | Sum.inr c => ⟨2, c⟩
  invFun := fun ⟨i, x⟩ ↦
    if h0 : i = 0 then Sum.inl (Sum.inl (by subst h0; exact x))
    else if h1 : i = 1 then Sum.inl (Sum.inr (by subst h1; exact x))
    else Sum.inr (by have h2 : i = 2 := (by omega); subst h2; exact x)
  left_inv := by rintro ((a | b) | c) <;> rfl
  right_inv := by rintro ⟨i, x⟩; fin_cases i <;> rfl

/-- Given a partial order $P$ and $m \in \mathbb{N}$, `PaddedPoset P m` adjoins $m$ pairwise
incomparable isolated elements (`Σ _ : Fin m, Unit`) disjointly to $P$, giving a family of posets
of cardinality $|P| + m$ that are all $\approx$-equivalent to $P$ whenever $\dim(P) \ge 2$. -/
def PaddedPoset (P : Type u) (m : ℕ) : Type u :=
  P ⊕ (Σ _ : Fin m, Unit)

/-- Definitional unfolding of `Order.PaddedPoset`. -/
lemma paddedPoset_def (P : Type u) (m : ℕ) :
    PaddedPoset P m = (P ⊕ (Σ _ : Fin m, Unit)) := rfl

/-- Partial order instance on `Order.PaddedPoset P m` inherited from the disjoint sum. -/
instance instPartialOrderPaddedPoset (P : Type u) [PartialOrder P] (m : ℕ) :
    PartialOrder (PaddedPoset P m) :=
  inferInstanceAs (PartialOrder (P ⊕ (Σ _ : Fin m, Unit)))

/-- Finiteness instance on `Order.PaddedPoset P m` for finite $P$. -/
instance instFinitePaddedPoset (P : Type u) [Finite P] (m : ℕ) :
    Finite (PaddedPoset P m) :=
  inferInstanceAs (Finite (P ⊕ (Σ _ : Fin m, Unit)))

/-- Nonemptiness instance on `Order.PaddedPoset P m` for nonempty $P$. -/
instance instNonemptyPaddedPoset (P : Type u) [Nonempty P] (m : ℕ) :
    Nonempty (PaddedPoset P m) :=
  ⟨Sum.inl (Classical.arbitrary P)⟩

/-- The cardinality of `Order.PaddedPoset P m` is $|P| + m$. -/
theorem natCard_paddedPoset (P : Type u) [Finite P] (m : ℕ) :
    Nat.card (PaddedPoset P m) = Nat.card P + m := by
  classical
  have : Fintype P := Fintype.ofFinite P
  have eqv : PaddedPoset P m ≃ P ⊕ Fin m :=
    Equiv.sumCongr (Equiv.refl P)
      { toFun := fun p ↦ p.1
        invFun := fun i ↦ ⟨i, ()⟩
        left_inv := fun ⟨_, ⟨⟩⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin,
    ← Nat.card_eq_fintype_card]

/-- **Infinite family of $\approx$-equivalent posets**: for any finite nonempty partial order $P$
satisfying $2 \le \dim(P)$ and every $m \in \mathbb{N}$, adjoining $m$ isolated singleton subposets
yields `PaddedPoset P m ≈ P`. -/
theorem dimBehaviorEquiv_paddedPoset {P : Type u} [PartialOrder P] [Finite P] [Nonempty P]
    (hP : 2 ≤ posetDim P) (m : ℕ) :
    DimBehaviorEquiv (PaddedPoset P m) P := by
  have hinl : P ↪o PaddedPoset P m :=
    OrderEmbedding.ofMapLEIff (fun x : P ↦ (Sum.inl x : PaddedPoset P m))
      fun x y ↦ (Sum.inl_le_inl_iff (a := x) (b := y) (β := Σ _ : Fin m, Unit))
  rcases m with _ | k
  · let iso₀ : PaddedPoset P 0 ≃o P :=
      { toFun := fun s ↦ match s with | Sum.inl p => p | Sum.inr q => q.1.elim0
        invFun := Sum.inl
        left_inv := fun s ↦ match s with | Sum.inl _ => rfl | Sum.inr q => q.1.elim0
        right_inv := fun _ ↦ rfl
        map_rel_iff' := fun {a b} ↦ match a, b with
          | Sum.inl x, Sum.inl y =>
            (Sum.inl_le_inl_iff (a := x) (b := y) (β := Σ _ : Fin 0, Unit)).symm
          | Sum.inr q, _ => q.1.elim0
          | _, Sum.inr q => q.1.elim0 }
    exact iso₀.dimBehaviorEquiv
  · refine ⟨dimBehaviorLE_iff.mpr fun Q _ _ _ ↦ ?_, hinl.dimBehaviorLE⟩
    change posetDim ((P ⊕ (Σ _ : Fin (k + 1), Unit)) × Q) ≤ posetDim (P × Q)
    rw [posetDim_sum_prod]
    have h2 : 2 ≤ posetDim (P × Q) := hP.trans (posetDim_left_le_prod P Q)
    have hunit : posetDim ((Σ _ : Fin (k + 1), Unit) × Q) ≤ posetDim (P × Q) := by
      rcases k with _ | k'
      · have hiso : (Σ _ : Fin 1, Unit) × Q ≃o Unit × Q :=
          prodCongrIso (OrderIso.uniqueSigma fun _ : Fin 1 ↦ Unit) (OrderIso.refl Q)
        rw [hiso.posetDim_eq, posetDim_prod_of_subsingleton_left]
        exact posetDim_right_le_prod P Q
      · rw [posetDim_sigma_prod_of_two_le (by omega) Q]
        refine max_le h2 (Finset.sup_le fun _ _ ↦ ?_)
        rw [posetDim_prod_of_subsingleton_left]
        exact posetDim_right_le_prod P Q
    exact max_le h2 (max_le le_rfl hunit)

/-- Two padded copies `PaddedPoset P m₁` and `PaddedPoset P m₂` of a finite partial order $P$ are
order-isomorphic if and only if $m_1 = m_2$; hence `{PaddedPoset P m | m : ℕ}` represents
infinitely many distinct order-isomorphism classes whenever $\dim(P) \ge 2$. -/
theorem nonempty_orderIso_paddedPoset_iff {P : Type u} [PartialOrder P] [Finite P]
    {m₁ m₂ : ℕ} :
    Nonempty (PaddedPoset P m₁ ≃o PaddedPoset P m₂) ↔ m₁ = m₂ := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ h ▸ ⟨OrderIso.refl _⟩⟩
  have hcard : Nat.card (PaddedPoset P m₁) = Nat.card (PaddedPoset P m₂) :=
    Nat.card_congr e.toEquiv
  rw [natCard_paddedPoset, natCard_paddedPoset] at hcard
  omega

/-- **Sharpness of the $\dim \ge 2$ hypothesis in the $\preccurlyeq$-maximal summand criterion**:
for $P = \mathbf{2}$ (`fun _ : Fin 1 ↦ Fin 2`) and $P' = \mathbf{2} \sqcup \mathbf{2}$
(`fun _ : Fin 2 ↦ Fin 2`), every $\preccurlyeq$-maximal summand of $P$ is $\approx$-equivalent to a
$\preccurlyeq$-maximal summand of $P'$ and vice versa, and $\dim(P') = 2$, yet $\dim(P) = 1$ and
$P \not\approx P'$. -/
theorem sharpness_two_le_posetDim_sigma_of_maximal :
    let P : Fin 1 → Type := fun _ ↦ Fin 2
    let P' : Fin 2 → Type := fun _ ↦ Fin 2
    (∀ i, IsDimBehaviorMaximal P i →
      ∃ i', IsDimBehaviorMaximal P' i' ∧ DimBehaviorEquiv (P i) (P' i')) ∧
      (∀ i', IsDimBehaviorMaximal P' i' →
        ∃ i, IsDimBehaviorMaximal P i ∧ DimBehaviorEquiv (P' i') (P i)) ∧
      posetDim (Σ i, P i) = 1 ∧
      posetDim (Σ i', P' i') = 2 ∧
      ¬ DimBehaviorEquiv (Σ i, P i) (Σ i', P' i') := by
  dsimp only
  have hdim1 : posetDim (Σ _ : Fin 1, Fin 2) = 1 :=
    (OrderIso.uniqueSigma fun _ : Fin 1 ↦ Fin 2).posetDim_eq.trans posetDim_fin_two
  have hdim2 : posetDim (Σ _ : Fin 2, Fin 2) = 2 := by
    rw [posetDim_sigma_of_two_le (le_refl 2)]
    have hsup : (Finset.univ.sup fun _ : Fin 2 ↦ posetDim (Fin 2)) ≤ 2 :=
      Finset.sup_le fun _ _ ↦ posetDim_fin_two.trans_le (by omega)
    omega
  refine ⟨fun _ _ ↦ ⟨0, isDimBehaviorMaximal_iff.mpr fun _ _ ↦ DimBehaviorLE.refl (Fin 2),
      DimBehaviorEquiv.refl (Fin 2)⟩,
    fun _ _ ↦ ⟨0, isDimBehaviorMaximal_iff.mpr fun _ _ ↦ DimBehaviorLE.refl (Fin 2),
      DimBehaviorEquiv.refl (Fin 2)⟩,
    hdim1, hdim2, fun heqv ↦ ?_⟩
  have heq := heqv.posetDim_eq
  omega

/-- For every $n \ge 3$, the standard example `Order.StandardExample n` is a connected poset. -/
theorem isConnectedPoset_standardExample {n : ℕ} (hn : 3 ≤ n) :
    IsConnectedPoset (StandardExample n) := by
  have hex_ne : ∀ i j : Fin n, ∃ k : Fin n, k ≠ i ∧ k ≠ j := fun i j ↦ by
    by_cases h0 : (⟨0, by omega⟩ : Fin n) ≠ i ∧ (⟨0, by omega⟩ : Fin n) ≠ j
    · exact ⟨⟨0, by omega⟩, h0⟩
    · by_cases h1 : (⟨1, by omega⟩ : Fin n) ≠ i ∧ (⟨1, by omega⟩ : Fin n) ≠ j
      · exact ⟨⟨1, by omega⟩, h1⟩
      · refine ⟨⟨2, by omega⟩, ?_⟩
        simp only [ne_eq, Fin.ext_iff] at h0 h1 ⊢
        omega
  let rel : StandardExample n → StandardExample n → Prop := fun u v ↦ u ≤ v ∨ v ≤ u
  have hatom_walk : ∀ i j : Fin n,
      Relation.ReflTransGen rel (StandardExample.atom i) (StandardExample.atom j) := fun i j ↦ by
    obtain ⟨k, hki, hkj⟩ := hex_ne i j
    exact Relation.ReflTransGen.tail
      (Relation.ReflTransGen.single (r := rel)
        (Or.inl (StandardExample.atom_le_coatom_iff.mpr hki.symm)))
      (Or.inr (StandardExample.atom_le_coatom_iff.mpr hkj.symm))
  refine isConnectedPoset_iff_reflTransGen.mpr fun x y ↦ ?_
  rcases StandardExample.eq_atom_or_coatom x with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases StandardExample.eq_atom_or_coatom y with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact hatom_walk i j
  · obtain ⟨k, hkj, -⟩ := hex_ne j j
    exact Relation.ReflTransGen.tail (hatom_walk i k)
      (Or.inl (StandardExample.atom_le_coatom_iff.mpr hkj))
  · obtain ⟨k, hki, -⟩ := hex_ne i i
    exact Relation.ReflTransGen.head
      (Or.inr (StandardExample.atom_le_coatom_iff.mpr hki)) (hatom_walk k j)
  · obtain ⟨k, hki, hkj⟩ := hex_ne i j
    exact Relation.ReflTransGen.tail
      (Relation.ReflTransGen.single (r := rel)
        (Or.inr (StandardExample.atom_le_coatom_iff.mpr hki)))
      (Or.inl (StandardExample.atom_le_coatom_iff.mpr hkj))

/-- Concrete connected incomparability witness: the $6$-element crown `StandardExample 3`
($\dim = 3$, $\mathrm{abs} \ge 2$) and the $4$-element Boolean square `Fin 2 × Fin 2`
($\dim = 2$, $\mathrm{abs} = 0$) are both connected and strictly incomparable under
`Order.DimBehaviorLE`. -/
theorem dimBehaviorIncomp_standardExample_three_fin_two_prod :
    IsConnectedPoset (StandardExample 3) ∧
      IsConnectedPoset (Fin 2 × Fin 2) ∧
      DimBehaviorIncomp (StandardExample 3) (Fin 2 × Fin 2) := by
  refine ⟨isConnectedPoset_standardExample (le_refl 3),
    isConnectedPoset_of_orderBot (Fin 2 × Fin 2), dimBehaviorIncomp_iff.mpr ⟨?_, ?_⟩⟩
  · intro hle
    have h := hle.posetDim_le
    rw [posetDim_standardExample (by omega), posetDim_fin_two_prod_fin_two] at h
    omega
  · intro hle
    have h := hle.posetDim_prod_le (Fin 2 × Fin 2)
    rw [posetDim_prod_of_boundedOrder, posetDim_fin_two_prod_fin_two,
      posetDim_prod_comm (StandardExample 3) (Fin 2 × Fin 2),
      posetDim_fin_two_prod_fin_two_prod_standardExample (le_refl 3)] at h
    omega

/-- Non-degenerate intended-domain witness for `Order.dimBehaviorEquiv_sigma_of_maximal`:
comparing $P = S_3 \sqcup (\mathbf{2} \times \mathbf{2})$ (cardinality $10$, dimension $3$, two
$\preccurlyeq$-incomparable maximal connected components) with
$P' = S_3 \sqcup (\mathbf{2} \times \mathbf{2}) \sqcup \mathbf{2}$ (cardinality $12$, dimension $3$,
with an additional strictly dominated component $\mathbf{2} \prec \mathbf{2} \times \mathbf{2}$
that is not $\preccurlyeq$-maximal), all hypotheses of the $\preccurlyeq$-maximal summand criterion
hold simultaneously and establish $P \approx P'$ while $P \not\simeq_o P'$. -/
theorem noniso_dim_three_sigma_maximal_witness :
    ∃ (P : Fin 2 → Type) (P' : Fin 3 → Type)
      (_ : ∀ i, PartialOrder (P i)) (_ : ∀ i, Finite (P i)) (_ : ∀ i, Nonempty (P i))
      (_ : ∀ i', PartialOrder (P' i')) (_ : ∀ i', Finite (P' i')) (_ : ∀ i', Nonempty (P' i')),
      (∀ i, IsConnectedPoset (P i)) ∧
      (∀ i', IsConnectedPoset (P' i')) ∧
      posetDim (Σ i, P i) = 3 ∧
      posetDim (Σ i', P' i') = 3 ∧
      IsDimBehaviorMaximal P 0 ∧
      IsDimBehaviorMaximal P 1 ∧
      ¬ IsDimBehaviorMaximal P' 2 ∧
      DimBehaviorEquiv (Σ i, P i) (Σ i', P' i') ∧
      IsEmpty ((Σ i, P i) ≃o (Σ i', P' i')) := by
  let P : Fin 2 → Type := twoFamily (StandardExample 3) (Fin 2 × Fin 2)
  let P' : Fin 3 → Type := threeFamily (StandardExample 3) (Fin 2 × Fin 2) (Fin 2)
  obtain ⟨hcS3, hcSq, hinc⟩ := dimBehaviorIncomp_standardExample_three_fin_two_prod
  obtain ⟨hnot01, hnot10⟩ := dimBehaviorIncomp_iff.mp hinc
  have h2_le_sq : DimBehaviorLE (Fin 2) (Fin 2 × Fin 2) :=
    (OrderEmbedding.ofMapLEIff (fun x : Fin 2 ↦ (x, (0 : Fin 2))) fun _ _ ↦
      Prod.mk_le_mk.trans (and_iff_left le_rfl)).dimBehaviorLE
  have hsq_not_le_2 : ¬ DimBehaviorLE (Fin 2 × Fin 2) (Fin 2) := fun h ↦ by
    have hd := h.posetDim_le
    rw [posetDim_fin_two_prod_fin_two, posetDim_fin_two] at hd
    omega
  have hs3_not_le_2 : ¬ DimBehaviorLE (StandardExample 3) (Fin 2) := fun h ↦
    hnot01 (h.trans h2_le_sq)
  have hconnP : ∀ i, IsConnectedPoset (P i) := fun i ↦ by fin_cases i; exacts [hcS3, hcSq]
  have hconnP' : ∀ i', IsConnectedPoset (P' i') := fun i' ↦ by
    fin_cases i'; exacts [hcS3, hcSq, isConnectedPoset_of_orderBot (Fin 2)]
  have hdimP : posetDim (Σ i, P i) = 3 := by
    rw [← (sumEquivSigmaTwoFamily (StandardExample 3) (Fin 2 × Fin 2)).posetDim_eq, posetDim_sum,
      posetDim_standardExample (by omega), posetDim_fin_two_prod_fin_two]
    rfl
  have hdimP' : posetDim (Σ i', P' i') = 3 := by
    rw [posetDim_sigma_of_two_le (by omega)]
    have hsup : (Finset.univ.sup fun i' : Fin 3 ↦ posetDim (P' i')) = 3 := by
      refine le_antisymm (Finset.sup_le fun i' _ ↦ ?_) ?_
      · fin_cases i'
        · exact (posetDim_standardExample (n := 3) (by omega)).le
        · exact posetDim_fin_two_prod_fin_two.trans_le (by omega)
        · exact posetDim_fin_two.trans_le (by omega)
      · exact (posetDim_standardExample (n := 3) (by omega)).symm.trans_le
          (Finset.le_sup (f := fun i' ↦ posetDim (P' i')) (Finset.mem_univ 0))
    omega
  have hmaxP0 : IsDimBehaviorMaximal P 0 := isDimBehaviorMaximal_iff.mpr fun j hj ↦ by
    fin_cases j; exacts [DimBehaviorLE.refl _, absurd hj hnot01]
  have hmaxP1 : IsDimBehaviorMaximal P 1 := isDimBehaviorMaximal_iff.mpr fun j hj ↦ by
    fin_cases j; exacts [absurd hj hnot10, DimBehaviorLE.refl _]
  have hmaxP'0 : IsDimBehaviorMaximal P' 0 := isDimBehaviorMaximal_iff.mpr fun j hj ↦ by
    fin_cases j; exacts [DimBehaviorLE.refl _, absurd hj hnot01, absurd hj hs3_not_le_2]
  have hmaxP'1 : IsDimBehaviorMaximal P' 1 := isDimBehaviorMaximal_iff.mpr fun j hj ↦ by
    fin_cases j; exacts [absurd hj hnot10, DimBehaviorLE.refl _, absurd hj hsq_not_le_2]
  have hnotmaxP'2 : ¬ IsDimBehaviorMaximal P' 2 := fun hmax2 ↦
    hsq_not_le_2 (isDimBehaviorMaximal_iff.mp hmax2 1 h2_le_sq)
  have heqv : DimBehaviorEquiv (Σ i, P i) (Σ i', P' i') := by
    refine dimBehaviorEquiv_sigma_of_maximal (by omega) (by omega) (fun i _ ↦ ?_) (fun i' hi' ↦ ?_)
    · fin_cases i
      · exact ⟨0, hmaxP'0, DimBehaviorEquiv.refl (StandardExample 3)⟩
      · exact ⟨1, hmaxP'1, DimBehaviorEquiv.refl (Fin 2 × Fin 2)⟩
    · fin_cases i'
      · exact ⟨0, hmaxP0, DimBehaviorEquiv.refl (StandardExample 3)⟩
      · exact ⟨1, hmaxP1, DimBehaviorEquiv.refl (Fin 2 × Fin 2)⟩
      · exact absurd hi' hnotmaxP'2
  have hiso_empty : IsEmpty ((Σ i, P i) ≃o (Σ i', P' i')) := ⟨fun e ↦ by
    have hcard : Nat.card (Σ i, P i) = Nat.card (Σ i', P' i') := Nat.card_congr e.toEquiv
    have hc1 : Nat.card (Σ i, P i) = 10 := by
      rw [← Nat.card_congr (sumEquivSigmaTwoFamily (StandardExample 3) (Fin 2 × Fin 2)).toEquiv]
      simp
    have hc2 : Nat.card (Σ i', P' i') = 12 := by
      rw [← Nat.card_congr (sumSumEquivThreeFamily (StandardExample 3) (Fin 2 × Fin 2) (Fin 2))]
      simp
    omega⟩
  exact ⟨P, P', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hconnP, hconnP', hdimP, hdimP', hmaxP0, hmaxP1, hnotmaxP'2, heqv, hiso_empty⟩

end FamiliesAndWitnesses

/-! ### Open questions of Section 4 and logical implications among them -/

section OpenQuestions

/-- Open question (G. M. Bergman, *Some frustrating questions on dimensions of products of posets*,
Discrete Mathematics **349** (2026), no. 6, 115002; `arXiv:2312.12615`): are all finite chains of
cardinality greater than $1$ dimension-behavior equivalent? -/
def ChainDimBehaviorEquivQuestion : Prop :=
  ∀ (C₁ C₂ : Type) [LinearOrder C₁] [Finite C₁] [Nontrivial C₁]
    [LinearOrder C₂] [Finite C₂] [Nontrivial C₂],
    DimBehaviorEquiv C₁ C₂

/-- Definitional unfolding of `Order.ChainDimBehaviorEquivQuestion`. -/
lemma chainDimBehaviorEquivQuestion_def :
    ChainDimBehaviorEquivQuestion =
      ∀ (C₁ C₂ : Type) [LinearOrder C₁] [Finite C₁] [Nontrivial C₁]
        [LinearOrder C₂] [Finite C₂] [Nontrivial C₂],
        DimBehaviorEquiv C₁ C₂ := rfl

@[simp, grind =]
lemma chainDimBehaviorEquivQuestion_iff :
    ChainDimBehaviorEquivQuestion ↔
      ∀ (C₁ C₂ : Type) [LinearOrder C₁] [Finite C₁] [Nontrivial C₁]
        [LinearOrder C₂] [Finite C₂] [Nontrivial C₂],
        DimBehaviorEquiv C₁ C₂ := Iff.rfl

/-- Open question: are every pair of finite nonempty posets having equal order dimension and equal
absorbency dimension-behavior equivalent? -/
def EqualDimAbsorbencyEquivQuestion : Prop :=
  ∀ (P P' : Type) [PartialOrder P] [Finite P] [Nonempty P]
    [PartialOrder P'] [Finite P'] [Nonempty P'],
    posetDim P = posetDim P' → posetAbsorbency P = posetAbsorbency P' →
      DimBehaviorEquiv P P'

/-- Definitional unfolding of `Order.EqualDimAbsorbencyEquivQuestion`. -/
lemma equalDimAbsorbencyEquivQuestion_def :
    EqualDimAbsorbencyEquivQuestion =
      ∀ (P P' : Type) [PartialOrder P] [Finite P] [Nonempty P]
        [PartialOrder P'] [Finite P'] [Nonempty P'],
        posetDim P = posetDim P' → posetAbsorbency P = posetAbsorbency P' →
          DimBehaviorEquiv P P' := rfl

@[simp, grind =]
lemma equalDimAbsorbencyEquivQuestion_iff :
    EqualDimAbsorbencyEquivQuestion ↔
      ∀ (P P' : Type) [PartialOrder P] [Finite P] [Nonempty P]
        [PartialOrder P'] [Finite P'] [Nonempty P'],
        posetDim P = posetDim P' → posetAbsorbency P = posetAbsorbency P' →
          DimBehaviorEquiv P P' := Iff.rfl

/-- Open question: are dimension-behavior-equivalent finite nonempty connected posets always
order-isomorphic? -/
def ConnectedDimBehaviorEquivIsoQuestion : Prop :=
  ∀ (P P' : Type) [PartialOrder P] [Finite P] [Nonempty P]
    [PartialOrder P'] [Finite P'] [Nonempty P'],
    IsConnectedPoset P → IsConnectedPoset P' → DimBehaviorEquiv P P' →
      Nonempty (P ≃o P')

/-- Definitional unfolding of `Order.ConnectedDimBehaviorEquivIsoQuestion`. -/
lemma connectedDimBehaviorEquivIsoQuestion_def :
    ConnectedDimBehaviorEquivIsoQuestion =
      ∀ (P P' : Type) [PartialOrder P] [Finite P] [Nonempty P]
        [PartialOrder P'] [Finite P'] [Nonempty P'],
        IsConnectedPoset P → IsConnectedPoset P' → DimBehaviorEquiv P P' →
          Nonempty (P ≃o P') := rfl

@[simp, grind =]
lemma connectedDimBehaviorEquivIsoQuestion_iff :
    ConnectedDimBehaviorEquivIsoQuestion ↔
      ∀ (P P' : Type) [PartialOrder P] [Finite P] [Nonempty P]
        [PartialOrder P'] [Finite P'] [Nonempty P'],
        IsConnectedPoset P → IsConnectedPoset P' → DimBehaviorEquiv P P' →
          Nonempty (P ≃o P') := Iff.rfl

private lemma posetAbsorbency_of_linearOrder (C : Type*) [LinearOrder C] [Finite C] [Nonempty C] :
    posetAbsorbency C = 0 := by
  classical
  have : Fintype C := Fintype.ofFinite C
  exact posetAbsorbency_eq_zero_of_exists_isBot_isTop
    ⟨Finset.univ.min' Finset.univ_nonempty, fun x ↦ Finset.min'_le _ _ (Finset.mem_univ x)⟩
    ⟨Finset.univ.max' Finset.univ_nonempty, fun x ↦ Finset.le_max' _ _ (Finset.mem_univ x)⟩

/-- Since every finite nontrivial chain has dimension $1$ and absorbency $0$, an affirmative answer
to `Order.EqualDimAbsorbencyEquivQuestion` implies `Order.ChainDimBehaviorEquivQuestion`. -/
theorem equalDimAbsorbencyEquivQuestion_imp_chain
    (h : EqualDimAbsorbencyEquivQuestion) : ChainDimBehaviorEquivQuestion :=
  chainDimBehaviorEquivQuestion_iff.mpr fun C₁ C₂ _ _ _ _ _ _ ↦
    equalDimAbsorbencyEquivQuestion_iff.mp h C₁ C₂
      ((posetDim_of_linearOrder C₁).trans (posetDim_of_linearOrder C₂).symm)
      ((posetAbsorbency_of_linearOrder C₁).trans (posetAbsorbency_of_linearOrder C₂).symm)

/-- Testing on the connected chains `Fin 2` and `Fin 3` shows that
`Order.ChainDimBehaviorEquivQuestion` and `Order.ConnectedDimBehaviorEquivIsoQuestion` cannot both
hold. -/
theorem not_chainEquiv_and_connectedIso :
    ¬ (ChainDimBehaviorEquivQuestion ∧ ConnectedDimBehaviorEquivIsoQuestion) := by
  rintro ⟨hchain, hiso⟩
  have heqv : DimBehaviorEquiv (Fin 2) (Fin 3) :=
    chainDimBehaviorEquivQuestion_iff.mp hchain (Fin 2) (Fin 3)
  obtain ⟨e⟩ := connectedDimBehaviorEquivIsoQuestion_iff.mp hiso (Fin 2) (Fin 3)
    (isConnectedPoset_of_orderBot (Fin 2)) (isConnectedPoset_of_orderBot (Fin 3)) heqv
  have hcard : Fintype.card (Fin 2) = Fintype.card (Fin 3) := Fintype.card_congr e.toEquiv
  simp at hcard

/-- **Incompatibility of the two opposite-extreme questions**:
`Order.EqualDimAbsorbencyEquivQuestion` and `Order.ConnectedDimBehaviorEquivIsoQuestion` cannot
both have affirmative answers (witnessed already by `Fin 2` and `Fin 3`). -/
theorem not_equalDimAbsorbency_and_connectedIso :
    ¬ (EqualDimAbsorbencyEquivQuestion ∧ ConnectedDimBehaviorEquivIsoQuestion) :=
  fun ⟨heq, hiso⟩ ↦ not_chainEquiv_and_connectedIso ⟨equalDimAbsorbencyEquivQuestion_imp_chain heq,
    hiso⟩

/-- Under `Order.ConnectedDimBehaviorEquivIsoQuestion`, the $3$-element connected poset
`WithBot (Unit ⊕ Unit)` (one bottom element below a $2$-element antichain) is not
dimension-behavior equivalent to its order dual (which has a greatest element and no least
element). -/
theorem not_dimBehaviorEquiv_orderDual_of_connectedIso
    (h : ConnectedDimBehaviorEquivIsoQuestion) :
    ¬ DimBehaviorEquiv (WithBot (Unit ⊕ Unit))ᵒᵈ (WithBot (Unit ⊕ Unit)) := by
  intro heqv
  have hconn : IsConnectedPoset (WithBot (Unit ⊕ Unit)) := isConnectedPoset_withBot (Unit ⊕ Unit)
  obtain ⟨e⟩ := connectedDimBehaviorEquivIsoQuestion_iff.mp h
    (WithBot (Unit ⊕ Unit))ᵒᵈ (WithBot (Unit ⊕ Unit))
    (isConnectedPoset_orderDual_iff.mpr hconn) hconn heqv
  let topDual : (WithBot (Unit ⊕ Unit))ᵒᵈ := OrderDual.toDual (⊥ : WithBot (Unit ⊕ Unit))
  have htop : ∀ z : WithBot (Unit ⊕ Unit), z ≤ e topDual := fun z ↦ by
    have hbot : e.symm z ≤ topDual :=
      (bot_le : (⊥ : WithBot (Unit ⊕ Unit)) ≤ OrderDual.ofDual (e.symm z))
    simpa only [OrderIso.apply_symm_apply] using e.monotone hbot
  have hl := htop ((Sum.inl () : Unit ⊕ Unit) : WithBot (Unit ⊕ Unit))
  have hr := htop ((Sum.inr () : Unit ⊕ Unit) : WithBot (Unit ⊕ Unit))
  rcases eq_or_ne (e topDual) ⊥ with hbot | hne
  · rw [hbot] at hl
    exact WithBot.not_coe_le_bot _ hl
  · obtain ⟨w, hw⟩ := WithBot.ne_bot_iff_exists.mp hne
    rw [← hw, WithBot.coe_le_coe] at hl hr
    rcases w with ⟨⟩ | ⟨⟩
    · exact Sum.not_inr_le_inl hr
    · exact Sum.not_inl_le_inr hl

/-- General converse question to the $\preccurlyeq$-maximal summand criterion on connected
decompositions: whenever $P = \Sigma_{i : \mathrm{Fin}\,n} P_i$ and
$P' = \Sigma_{i' : \mathrm{Fin}\,n'} P'_{i'}$ are $\approx$-equivalent finite disjoint sums of
connected posets each having dimension at least $2$, must every $\preccurlyeq$-maximal member $P_i$
be $\approx$-equivalent to some $\preccurlyeq$-maximal member $P'_{i'}$ (and vice versa)? -/
def ConnectedDecompositionMaximalConverseQuestion : Prop :=
  ∀ {n n' : ℕ} (P : Fin n → Type) (P' : Fin n' → Type)
    [∀ i, PartialOrder (P i)] [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i', PartialOrder (P' i')] [∀ i', Finite (P' i')] [∀ i', Nonempty (P' i')],
    (∀ i, IsConnectedPoset (P i)) → (∀ i', IsConnectedPoset (P' i')) →
    2 ≤ posetDim (Σ i, P i) → 2 ≤ posetDim (Σ i', P' i') →
    DimBehaviorEquiv (Σ i, P i) (Σ i', P' i') →
    (∀ i, IsDimBehaviorMaximal P i →
      ∃ i', IsDimBehaviorMaximal P' i' ∧ DimBehaviorEquiv (P i) (P' i')) ∧
      (∀ i', IsDimBehaviorMaximal P' i' →
        ∃ i, IsDimBehaviorMaximal P i ∧ DimBehaviorEquiv (P' i') (P i))

/-- Definitional unfolding of `Order.ConnectedDecompositionMaximalConverseQuestion`. -/
lemma connectedDecompositionMaximalConverseQuestion_def :
    ConnectedDecompositionMaximalConverseQuestion =
      ∀ {n n' : ℕ} (P : Fin n → Type) (P' : Fin n' → Type)
        [∀ i, PartialOrder (P i)] [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
        [∀ i', PartialOrder (P' i')] [∀ i', Finite (P' i')] [∀ i', Nonempty (P' i')],
        (∀ i, IsConnectedPoset (P i)) → (∀ i', IsConnectedPoset (P' i')) →
        2 ≤ posetDim (Σ i, P i) → 2 ≤ posetDim (Σ i', P' i') →
        DimBehaviorEquiv (Σ i, P i) (Σ i', P' i') →
        (∀ i, IsDimBehaviorMaximal P i →
          ∃ i', IsDimBehaviorMaximal P' i' ∧ DimBehaviorEquiv (P i) (P' i')) ∧
          (∀ i', IsDimBehaviorMaximal P' i' →
            ∃ i, IsDimBehaviorMaximal P i ∧ DimBehaviorEquiv (P' i') (P i)) := rfl

@[simp, grind =]
lemma connectedDecompositionMaximalConverseQuestion_iff :
    ConnectedDecompositionMaximalConverseQuestion ↔
      ∀ {n n' : ℕ} (P : Fin n → Type) (P' : Fin n' → Type)
        [∀ i, PartialOrder (P i)] [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
        [∀ i', PartialOrder (P' i')] [∀ i', Finite (P' i')] [∀ i', Nonempty (P' i')],
        (∀ i, IsConnectedPoset (P i)) → (∀ i', IsConnectedPoset (P' i')) →
        2 ≤ posetDim (Σ i, P i) → 2 ≤ posetDim (Σ i', P' i') →
        DimBehaviorEquiv (Σ i, P i) (Σ i', P' i') →
        (∀ i, IsDimBehaviorMaximal P i →
          ∃ i', IsDimBehaviorMaximal P' i' ∧ DimBehaviorEquiv (P i) (P' i')) ∧
          (∀ i', IsDimBehaviorMaximal P' i' →
            ∃ i, IsDimBehaviorMaximal P i ∧ DimBehaviorEquiv (P' i') (P i)) := Iff.rfl

/-- Open question on two-piece decompositions into $\preccurlyeq$-incomparable connected posets: if
$P_0, P_1, P'_0, P'_1$ are finite nonempty connected posets with
$P_0 \oplus P_1 \approx P'_0 \oplus P'_1$, $P_0$ $\preccurlyeq$-incomparable with $P_1$, and $P'_0$
$\preccurlyeq$-incomparable with $P'_1$, must either ($P_0 \approx P'_0$ and $P_1 \approx P'_1$) or
($P_0 \approx P'_1$ and $P_1 \approx P'_0$)? -/
def TwoPieceDecompositionUniqueQuestion : Prop :=
  ∀ (P₀ P₁ P'₀ P'₁ : Type) [PartialOrder P₀] [Finite P₀] [Nonempty P₀]
    [PartialOrder P₁] [Finite P₁] [Nonempty P₁]
    [PartialOrder P'₀] [Finite P'₀] [Nonempty P'₀]
    [PartialOrder P'₁] [Finite P'₁] [Nonempty P'₁],
    IsConnectedPoset P₀ → IsConnectedPoset P₁ →
    IsConnectedPoset P'₀ → IsConnectedPoset P'₁ →
    DimBehaviorEquiv (P₀ ⊕ P₁) (P'₀ ⊕ P'₁) →
    DimBehaviorIncomp P₀ P₁ → DimBehaviorIncomp P'₀ P'₁ →
    (DimBehaviorEquiv P₀ P'₀ ∧ DimBehaviorEquiv P₁ P'₁) ∨
      (DimBehaviorEquiv P₀ P'₁ ∧ DimBehaviorEquiv P₁ P'₀)

/-- Definitional unfolding of `Order.TwoPieceDecompositionUniqueQuestion`. -/
lemma twoPieceDecompositionUniqueQuestion_def :
    TwoPieceDecompositionUniqueQuestion =
      ∀ (P₀ P₁ P'₀ P'₁ : Type) [PartialOrder P₀] [Finite P₀] [Nonempty P₀]
        [PartialOrder P₁] [Finite P₁] [Nonempty P₁]
        [PartialOrder P'₀] [Finite P'₀] [Nonempty P'₀]
        [PartialOrder P'₁] [Finite P'₁] [Nonempty P'₁],
        IsConnectedPoset P₀ → IsConnectedPoset P₁ →
        IsConnectedPoset P'₀ → IsConnectedPoset P'₁ →
        DimBehaviorEquiv (P₀ ⊕ P₁) (P'₀ ⊕ P'₁) →
        DimBehaviorIncomp P₀ P₁ → DimBehaviorIncomp P'₀ P'₁ →
        (DimBehaviorEquiv P₀ P'₀ ∧ DimBehaviorEquiv P₁ P'₁) ∨
          (DimBehaviorEquiv P₀ P'₁ ∧ DimBehaviorEquiv P₁ P'₀) := rfl

@[simp, grind =]
lemma twoPieceDecompositionUniqueQuestion_iff :
    TwoPieceDecompositionUniqueQuestion ↔
      ∀ (P₀ P₁ P'₀ P'₁ : Type) [PartialOrder P₀] [Finite P₀] [Nonempty P₀]
        [PartialOrder P₁] [Finite P₁] [Nonempty P₁]
        [PartialOrder P'₀] [Finite P'₀] [Nonempty P'₀]
        [PartialOrder P'₁] [Finite P'₁] [Nonempty P'₁],
        IsConnectedPoset P₀ → IsConnectedPoset P₁ →
        IsConnectedPoset P'₀ → IsConnectedPoset P'₁ →
        DimBehaviorEquiv (P₀ ⊕ P₁) (P'₀ ⊕ P'₁) →
        DimBehaviorIncomp P₀ P₁ → DimBehaviorIncomp P'₀ P'₁ →
        (DimBehaviorEquiv P₀ P'₀ ∧ DimBehaviorEquiv P₁ P'₁) ∨
          (DimBehaviorEquiv P₀ P'₁ ∧ DimBehaviorEquiv P₁ P'₀) := Iff.rfl

/-- Open question: can a finite nonempty connected poset $P$ satisfy $P \approx P'_0 \oplus P'_1$
for finite nonempty posets $P'_0, P'_1$ neither of which is $\approx$-equivalent to $P$? -/
def ConnectedEquivTwoPieceQuestion : Prop :=
  ∃ (P P'₀ P'₁ : Type) (_ : PartialOrder P) (_ : Finite P) (_ : Nonempty P)
    (_ : PartialOrder P'₀) (_ : Finite P'₀) (_ : Nonempty P'₀)
    (_ : PartialOrder P'₁) (_ : Finite P'₁) (_ : Nonempty P'₁),
    IsConnectedPoset P ∧ DimBehaviorEquiv P (P'₀ ⊕ P'₁) ∧
      ¬ DimBehaviorEquiv P'₀ P ∧ ¬ DimBehaviorEquiv P'₁ P

/-- Definitional unfolding of `Order.ConnectedEquivTwoPieceQuestion`. -/
lemma connectedEquivTwoPieceQuestion_def :
    ConnectedEquivTwoPieceQuestion =
      ∃ (P P'₀ P'₁ : Type) (_ : PartialOrder P) (_ : Finite P) (_ : Nonempty P)
        (_ : PartialOrder P'₀) (_ : Finite P'₀) (_ : Nonempty P'₀)
        (_ : PartialOrder P'₁) (_ : Finite P'₁) (_ : Nonempty P'₁),
        IsConnectedPoset P ∧ DimBehaviorEquiv P (P'₀ ⊕ P'₁) ∧
          ¬ DimBehaviorEquiv P'₀ P ∧ ¬ DimBehaviorEquiv P'₁ P := rfl

@[simp, grind =]
lemma connectedEquivTwoPieceQuestion_iff :
    ConnectedEquivTwoPieceQuestion ↔
      ∃ (P P'₀ P'₁ : Type) (_ : PartialOrder P) (_ : Finite P) (_ : Nonempty P)
        (_ : PartialOrder P'₀) (_ : Finite P'₀) (_ : Nonempty P'₀)
        (_ : PartialOrder P'₁) (_ : Finite P'₁) (_ : Nonempty P'₁),
        IsConnectedPoset P ∧ DimBehaviorEquiv P (P'₀ ⊕ P'₁) ∧
          ¬ DimBehaviorEquiv P'₀ P ∧ ¬ DimBehaviorEquiv P'₁ P := Iff.rfl

private def sumFamily {α β : Type*} (C₀ : α → Type u) (C₁ : β → Type u) : α ⊕ β → Type u
  | Sum.inl a => C₀ a
  | Sum.inr b => C₁ b

private instance instPartialOrderSumFamily {α β : Type*} {C₀ : α → Type u} {C₁ : β → Type u}
    [∀ a, PartialOrder (C₀ a)] [∀ b, PartialOrder (C₁ b)] :
    ∀ s, PartialOrder (sumFamily C₀ C₁ s)
  | Sum.inl a => inferInstanceAs (PartialOrder (C₀ a))
  | Sum.inr b => inferInstanceAs (PartialOrder (C₁ b))

private instance instFiniteSumFamily {α β : Type*} {C₀ : α → Type u} {C₁ : β → Type u}
    [∀ a, Finite (C₀ a)] [∀ b, Finite (C₁ b)] :
    ∀ s, Finite (sumFamily C₀ C₁ s)
  | Sum.inl a => inferInstanceAs (Finite (C₀ a))
  | Sum.inr b => inferInstanceAs (Finite (C₁ b))

private instance instNonemptySumFamily {α β : Type*} {C₀ : α → Type u} {C₁ : β → Type u}
    [∀ a, Nonempty (C₀ a)] [∀ b, Nonempty (C₁ b)] :
    ∀ s, Nonempty (sumFamily C₀ C₁ s)
  | Sum.inl a => inferInstanceAs (Nonempty (C₀ a))
  | Sum.inr b => inferInstanceAs (Nonempty (C₁ b))

private def sumSigmaDistribOrderIso {α β : Type*} (C₀ : α → Type u) (C₁ : β → Type u)
    [∀ a, PartialOrder (C₀ a)] [∀ b, PartialOrder (C₁ b)] :
    ((Σ a, C₀ a) ⊕ (Σ b, C₁ b)) ≃o Σ s : α ⊕ β, sumFamily C₀ C₁ s where
  toFun := Sum.elim (fun p ↦ ⟨Sum.inl p.1, p.2⟩) (fun q ↦ ⟨Sum.inr q.1, q.2⟩)
  invFun
    | ⟨Sum.inl a, x⟩ => Sum.inl ⟨a, x⟩
    | ⟨Sum.inr b, y⟩ => Sum.inr ⟨b, y⟩
  left_inv := by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> rfl
  right_inv := by rintro ⟨_ | _, _⟩ <;> rfl
  map_rel_iff' := by
    rintro (⟨a₁, x₁⟩ | ⟨b₁, y₁⟩) (⟨a₂, x₂⟩ | ⟨b₂, y₂⟩) <;>
      dsimp only [Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]
    · refine ⟨fun h ↦ Sum.inl_le_inl_iff.mpr ?_, fun h ↦ ?_⟩
      · rcases Sigma.le_def.mp h with ⟨heq, hle⟩
        cases Sum.inl.inj heq
        exact Sigma.mk_le_mk_iff.mpr hle
      · rcases Sigma.le_def.mp (Sum.inl_le_inl_iff.mp h) with ⟨heq, hle⟩
        dsimp only at heq hle; subst heq
        exact Sigma.mk_le_mk_iff.mpr hle
    · exact iff_of_false (fun h ↦ Sum.inl_ne_inr (Sigma.le_def.mp h).1) Sum.not_inl_le_inr
    · exact iff_of_false (fun h ↦ Sum.inr_ne_inl (Sigma.le_def.mp h).1) Sum.not_inr_le_inl
    · refine ⟨fun h ↦ Sum.inr_le_inr_iff.mpr ?_, fun h ↦ ?_⟩
      · rcases Sigma.le_def.mp h with ⟨heq, hle⟩
        cases Sum.inr.inj heq
        exact Sigma.mk_le_mk_iff.mpr hle
      · rcases Sigma.le_def.mp (Sum.inr_le_inr_iff.mp h) with ⟨heq, hle⟩
        dsimp only at heq hle; subst heq
        exact Sigma.mk_le_mk_iff.mpr hle

private def sumFinEquiv (n₀ n₁ : ℕ) : Fin n₀ ⊕ Fin n₁ ≃ Fin (n₀ + n₁) where
  toFun
    | Sum.inl i => Fin.castAdd n₁ i
    | Sum.inr j => Fin.natAdd n₀ j
  invFun k := if hk : (k : ℕ) < n₀ then Sum.inl ⟨k, hk⟩ else Sum.inr ⟨k - n₀, by omega⟩
  left_inv := by
    rintro (i | j)
    · simp only [Fin.val_castAdd, i.2, ↓reduceDIte]
    · have hnot : ¬ (n₀ + (j : ℕ) < n₀) := by omega
      simp only [Fin.val_natAdd, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
  right_inv k := by
    by_cases hk : (k : ℕ) < n₀
    · simp only [hk, ↓reduceDIte]; ext; rfl
    · simp only [hk, ↓reduceDIte]; ext; simp only [Fin.val_natAdd]; omega

/-- An affirmative answer to `Order.ConnectedDecompositionMaximalConverseQuestion` implies
`Order.TwoPieceDecompositionUniqueQuestion`. -/
theorem connectedDecompositionMaximalConverse_imp_twoPieceUnique
    (hconv : ConnectedDecompositionMaximalConverseQuestion) :
    TwoPieceDecompositionUniqueQuestion := by
  refine twoPieceDecompositionUniqueQuestion_iff.mpr
    fun P₀ P₁ P'₀ P'₁ _ _ _ _ _ _ _ _ _ _ _ _ hC₀ hC₁ hC'₀ hC'₁ heqv hinc _ ↦ ?_
  let F : Fin 2 → Type := twoFamily P₀ P₁
  let F' : Fin 2 → Type := twoFamily P'₀ P'₁
  have hCF : ∀ i, IsConnectedPoset (F i) := fun i ↦ by fin_cases i; exacts [hC₀, hC₁]
  have hCF' : ∀ i', IsConnectedPoset (F' i') := fun i' ↦ by fin_cases i'; exacts [hC'₀, hC'₁]
  have hdimF : 2 ≤ posetDim (Σ i, F i) := by
    rw [posetDim_sigma_of_two_le (le_refl 2)]; exact le_max_left _ _
  have hdimF' : 2 ≤ posetDim (Σ i', F' i') := by
    rw [posetDim_sigma_of_two_le (le_refl 2)]; exact le_max_left _ _
  have heqvF : DimBehaviorEquiv (Σ i, F i) (Σ i', F' i') :=
    (sumEquivSigmaTwoFamily P₀ P₁).symm.dimBehaviorEquiv.trans
      (heqv.trans (sumEquivSigmaTwoFamily P'₀ P'₁).dimBehaviorEquiv)
  obtain ⟨hnot01, hnot10⟩ := dimBehaviorIncomp_iff.mp hinc
  have hmax0 : IsDimBehaviorMaximal F 0 := isDimBehaviorMaximal_iff.mpr fun j hj ↦ by
    fin_cases j
    · exact DimBehaviorLE.refl P₀
    · exact absurd hj hnot01
  have hmax1 : IsDimBehaviorMaximal F 1 := isDimBehaviorMaximal_iff.mpr fun j hj ↦ by
    fin_cases j
    · exact absurd hj hnot10
    · exact DimBehaviorLE.refl P₁
  obtain ⟨hFF', -⟩ := connectedDecompositionMaximalConverseQuestion_iff.mp hconv F F'
    hCF hCF' hdimF hdimF' heqvF
  obtain ⟨i₀, -, h0eqv⟩ := hFF' 0 hmax0
  obtain ⟨i₁, -, h1eqv⟩ := hFF' 1 hmax1
  fin_cases i₀ <;> fin_cases i₁
  · exact absurd (h0eqv.trans h1eqv.symm).1 hnot01
  · exact Or.inl ⟨h0eqv, h1eqv⟩
  · exact Or.inr ⟨h0eqv, h1eqv⟩
  · exact absurd (h0eqv.trans h1eqv.symm).1 hnot01

/-- An affirmative answer to `Order.ConnectedDecompositionMaximalConverseQuestion` implies a
negative answer to `Order.ConnectedEquivTwoPieceQuestion` (decomposing $P'_0$ and $P'_1$ into their
connected components). -/
theorem connectedDecompositionMaximalConverse_imp_not_connectedEquivTwoPiece
    (hconv : ConnectedDecompositionMaximalConverseQuestion) :
    ¬ ConnectedEquivTwoPieceQuestion := by
  rintro ⟨P, P'₀, P'₁, _, _, _, _, _, _, _, _, _, hconnP, heqv, hnot₀, hnot₁⟩
  obtain ⟨n₀, _, C₀, _, _, _, hconn₀, ⟨iso₀⟩⟩ := exists_orderIso_sigma_connected P'₀
  obtain ⟨n₁, _, C₁, _, _, _, hconn₁, ⟨iso₁⟩⟩ := exists_orderIso_sigma_connected P'₁
  let eIdx := sumFinEquiv n₀ n₁
  let S : Fin n₀ ⊕ Fin n₁ → Type := sumFamily C₀ C₁
  have hconnS : ∀ s, IsConnectedPoset (S s) := fun s ↦ Sum.rec hconn₀ hconn₁ s
  let F : Fin 1 → Type := fun _ ↦ P
  let F' : Fin (n₀ + n₁) → Type := fun k ↦ S (eIdx.symm k)
  have hconnF' : ∀ k, IsConnectedPoset (F' k) := fun k ↦ hconnS (eIdx.symm k)
  let isoSum₀ : (P'₀ ⊕ P'₁) ≃o ((Σ i, C₀ i) ⊕ (Σ j, C₁ j)) :=
    { toEquiv := Equiv.sumCongr iso₀.toEquiv iso₁.toEquiv
      map_rel_iff' := by
        rintro (x₁ | y₁) (x₂ | y₂)
        · exact Sum.inl_le_inl_iff.trans (iso₀.le_iff_le.trans Sum.inl_le_inl_iff.symm)
        · exact iff_of_false Sum.not_inl_le_inr Sum.not_inl_le_inr
        · exact iff_of_false Sum.not_inr_le_inl Sum.not_inr_le_inl
        · exact Sum.inr_le_inr_iff.trans (iso₁.le_iff_le.trans Sum.inr_le_inr_iff.symm) }
  let isoReindex : (Σ s, S s) ≃o Σ k, F' k :=
    OrderIso.sigmaCongr eIdx fun s ↦ OrderIso.castFiber S (eIdx.symm_apply_apply s).symm
  let isoSum : (P'₀ ⊕ P'₁) ≃o Σ k, F' k :=
    isoSum₀.trans ((sumSigmaDistribOrderIso C₀ C₁).trans isoReindex)
  have hdimSum : 2 ≤ posetDim (P'₀ ⊕ P'₁) := by
    rw [posetDim_sum]; exact le_max_left _ _
  have hdimF : 2 ≤ posetDim (Σ i, F i) := by
    rw [(OrderIso.uniqueSigma F).posetDim_eq, heqv.posetDim_eq]
    exact hdimSum
  have hdimF' : 2 ≤ posetDim (Σ k, F' k) := isoSum.posetDim_eq ▸ hdimSum
  have heqvFF' : DimBehaviorEquiv (Σ i, F i) (Σ k, F' k) :=
    (OrderIso.uniqueSigma F).dimBehaviorEquiv.trans (heqv.trans isoSum.dimBehaviorEquiv)
  have hmaxF0 : IsDimBehaviorMaximal F 0 :=
    isDimBehaviorMaximal_iff.mpr fun _ _ ↦ DimBehaviorLE.refl P
  obtain ⟨hFF', -⟩ := connectedDecompositionMaximalConverseQuestion_iff.mp hconv F F'
    (fun _ ↦ hconnP) hconnF' hdimF hdimF' heqvFF'
  obtain ⟨k, -, hkeqv⟩ := hFF' 0 hmaxF0
  rcases hks : eIdx.symm k with i | j
  · have hi' : DimBehaviorEquiv P (C₀ i) := by
      change DimBehaviorEquiv P (S (eIdx.symm k)) at hkeqv
      rwa [hks] at hkeqv
    have hle₁ : DimBehaviorLE P P'₀ :=
      hi'.1.trans
        ((OrderEmbedding.sigmaMk i).dimBehaviorLE.trans iso₀.symm.toOrderEmbedding.dimBehaviorLE)
    have hle₂ : DimBehaviorLE P'₀ P :=
      (OrderEmbedding.ofMapLEIff (Sum.inl : P'₀ → P'₀ ⊕ P'₁)
        fun _ _ ↦ Sum.inl_le_inl_iff).dimBehaviorLE.trans heqv.2
    exact hnot₀ ⟨hle₂, hle₁⟩
  · have hj' : DimBehaviorEquiv P (C₁ j) := by
      change DimBehaviorEquiv P (S (eIdx.symm k)) at hkeqv
      rwa [hks] at hkeqv
    have hle₁ : DimBehaviorLE P P'₁ :=
      hj'.1.trans
        ((OrderEmbedding.sigmaMk j).dimBehaviorLE.trans iso₁.symm.toOrderEmbedding.dimBehaviorLE)
    have hle₂ : DimBehaviorLE P'₁ P :=
      (OrderEmbedding.ofMapLEIff (Sum.inr : P'₁ → P'₀ ⊕ P'₁)
        fun _ _ ↦ Sum.inr_le_inr_iff).dimBehaviorLE.trans heqv.2
    exact hnot₁ ⟨hle₂, hle₁⟩

end OpenQuestions

end Order
