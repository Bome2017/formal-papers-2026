module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keigo Oka, "Counting Linear Extensions
   Faster than $2^n$", arXiv:2608.19505, https://arxiv.org/abs/2608.19505. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Antichain
public import Mathlib.Order.UpperLower.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Extension.Linear
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Counting Linear Extensions Faster than $2^n$

This module defines finite posets (`FinitePoset`), linear extensions (`LinearExtensionRel`,
`LinearExtensionRank`, `LinearExtensionSeq`), the linear-extension count `numLinearExtensions`
($e(P)$), order ideals (`orderIdeals`), poset width (`posetWidth`), and the binary encoding
`encFinitePoset` used by the multi-tape Turing-machine realization of Theorem 1
(`arXiv:2608.19505`, `main.tex`).

## Main definitions

* `LinearExtensionRel`, `LinearExtensionRank`, `LinearExtensionSeq`, `numLinearExtensionsOf`:
  linear extensions of an arbitrary finite partial order and their exact count $e(P)$.
* `FinitePoset`, `FinitePoset.Elem`, `FinitePoset.ofEquiv`, `FinitePoset.reverse`:
  computational carrier for an $n$-element poset, carrying a genuine Mathlib `PartialOrder`
  on `FinitePoset.Elem`.
* `orderIdeals`, `posetWidth`: order ideals $\mathcal{I}(P)$ and width $\mathrm{width}(P)$.
* `encFinitePoset`: canonical bit-string encoding of a `FinitePoset` as its framed $n \times n$
  strict comparability matrix (`encList encBits`).

## Main results

* `linearExtensionRankEquivRel`, `linearExtensionSeqEquivRank`: canonical bijections between
  total-order extensions, order-preserving rankings, and topological enumerations.
* `numLinearExtensions_ofEquiv`, `numLinearExtensions_reverse`,
  `numLinearExtensions_le_factorial`, `numLinearExtensions_pos`: invariance and basic bounds.
* `length_encFinitePoset`: exact encoded length $n (2 n + 1)$.
-/

public section

namespace Papers.arxiv_2608_19505

/-! ## Linear extensions of an arbitrary finite poset -/

/-- A linear extension of a partial order `V`, defined directly as a total order relation
`rel : V → V → Prop` extending `(· ≤ ·)`. -/
@[ext]
structure LinearExtensionRel (V : Type*) [PartialOrder V] where
  /-- The total order relation. -/
  rel : V → V → Prop
  /-- The relation is a linear order on `V`. -/
  isLinearOrder : IsLinearOrder V rel
  /-- The relation respects the partial order on `V`. -/
  extends_le : ∀ x y : V, x ≤ y → rel x y

/-- A linear extension of a finite partial order `V`, represented as an order-preserving
bijection `V ≃ Fin (Fintype.card V)`. -/
@[ext]
structure LinearExtensionRank (V : Type*) [Fintype V] [PartialOrder V] where
  /-- Position of each element in the linear extension. -/
  rank : V ≃ Fin (Fintype.card V)
  /-- Order preservation: $x \le_P y \implies \mathrm{rank}(x) \le \mathrm{rank}(y)$. -/
  monotone : ∀ x y : V, x ≤ y → rank x ≤ rank y

/-- A linear extension of a finite partial order `V`, represented as a topological enumeration
`Fin (Fintype.card V) ≃ V` listing elements from smallest to largest. -/
@[ext]
structure LinearExtensionSeq (V : Type*) [Fintype V] [PartialOrder V] where
  /-- Ordering of the elements from position `0` to `n - 1`. -/
  seq : Fin (Fintype.card V) ≃ V
  /-- Topological compatibility: $\pi(i) \le_P \pi(j) \implies i \le j$. -/
  order_compatible : ∀ i j, seq i ≤ seq j → i ≤ j

/-- A linear extension sequence is equivalent to a linear extension ranking by taking inverses. -/
def linearExtensionSeqEquivRank (V : Type*) [Fintype V] [PartialOrder V] :
    LinearExtensionSeq V ≃ LinearExtensionRank V where
  toFun π := ⟨π.seq.symm, fun x y hxy => π.order_compatible _ _ (by simpa using hxy)⟩
  invFun f := ⟨f.rank.symm, fun i j hij => by simpa using f.monotone _ _ hij⟩
  left_inv π := LinearExtensionSeq.ext (Equiv.symm_symm π.seq)
  right_inv f := LinearExtensionRank.ext (Equiv.symm_symm f.rank)

private structure WithRel (V : Type*) (r : V → V → Prop) where
  val : V

private def withRelEquiv (V : Type*) (r : V → V → Prop) : WithRel V r ≃ V where
  toFun := WithRel.val
  invFun := WithRel.mk
  left_inv _ := rfl
  right_inv _ := rfl

@[instance_reducible]
private noncomputable def withRelFintype (V : Type*) [Fintype V] (r : V → V → Prop) :
    Fintype (WithRel V r) :=
  Fintype.ofEquiv V (withRelEquiv V r).symm

@[instance_reducible]
private noncomputable def withRelLinearOrder {V : Type*} (r : V → V → Prop)
    (hr : IsLinearOrder V r) : LinearOrder (WithRel V r) := by
  classical
  exact
    { le := fun x y => r x.val y.val
      le_refl := fun x => hr.toIsPartialOrder.toIsPreorder.toRefl.refl x.val
      le_trans := fun _ _ _ => hr.toIsPartialOrder.toIsPreorder.toIsTrans.trans _ _ _
      le_antisymm := fun x y h₁ h₂ =>
        congrArg WithRel.mk (hr.toIsPartialOrder.toAntisymm.antisymm x.val y.val h₁ h₂)
      le_total := fun x y => hr.toTotal.total x.val y.val
      toDecidableLE := Classical.decRel (fun (x y : WithRel V r) => r x.val y.val) }

private theorem orderIso_fin_eq_refl {n : ℕ} (e : Fin n ≃o Fin n) : e = OrderIso.refl (Fin n) := by
  ext i
  have hmono : ∀ k : ℕ, (hk : k < n) → (e ⟨k, hk⟩).val = k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      have hge : k ≤ (e ⟨k, hk⟩).val := by
        by_contra hlt
        push Not at hlt
        have heq := ih (e ⟨k, hk⟩).val hlt (e ⟨k, hk⟩).isLt
        have hinj : e ⟨(e ⟨k, hk⟩).val, (e ⟨k, hk⟩).isLt⟩ = e ⟨k, hk⟩ := Fin.ext heq
        have hval : (e ⟨k, hk⟩).val = k := congrArg Fin.val (e.injective hinj)
        omega
      have hle : (e ⟨k, hk⟩).val ≤ k := by
        by_contra hgt
        push Not at hgt
        set j : Fin n := e.symm ⟨k, hk⟩
        have hjk : e j = ⟨k, hk⟩ := e.apply_symm_apply _
        by_cases hj : j.val < k
        · have hval : (e j).val = j.val := ih j.val hj j.isLt
          rw [hjk] at hval
          dsimp only at hval
          omega
        · have hjge : (⟨k, hk⟩ : Fin n) ≤ j := by
            change k ≤ j.val
            omega
          have hmono' : e ⟨k, hk⟩ ≤ e j := e.monotone hjge
          rw [hjk] at hmono'
          exact absurd hmono' (not_le.mpr hgt)
      omega
  exact hmono i.val i.isLt

/-- Canonical bijection between order-preserving rankings `V ≃ Fin |V|` and total-order
extensions of a finite partial order `V`. -/
noncomputable def linearExtensionRankEquivRel (V : Type*) [Fintype V] [PartialOrder V] :
    LinearExtensionRank V ≃ LinearExtensionRel V where
  toFun f :=
    ⟨fun x y => f.rank x ≤ f.rank y,
      { refl := fun _ => le_rfl
        trans := fun _ _ _ => le_trans
        antisymm := fun _ _ h₁ h₂ => f.rank.injective (le_antisymm h₁ h₂)
        total := fun x y => le_total (f.rank x) (f.rank y) },
      fun x y hxy => f.monotone x y hxy⟩
  invFun r := by
    let _ : LinearOrder (WithRel V r.rel) := withRelLinearOrder r.rel r.isLinearOrder
    let _ : Fintype (WithRel V r.rel) := withRelFintype V r.rel
    have hcard : Fintype.card (WithRel V r.rel) = Fintype.card V :=
      Fintype.card_congr (withRelEquiv V r.rel)
    let iso : WithRel V r.rel ≃o Fin (Fintype.card V) :=
      (Fintype.orderIsoFinOfCardEq (WithRel V r.rel) hcard).symm
    refine ⟨(withRelEquiv V r.rel).symm.trans iso.toEquiv, fun x y hxy => ?_⟩
    exact iso.monotone
      (show (WithRel.mk x : WithRel V r.rel) ≤ WithRel.mk y from r.extends_le x y hxy)
  left_inv f := by
    apply LinearExtensionRank.ext
    ext x
    let lin : IsLinearOrder V (fun a b => f.rank a ≤ f.rank b) :=
      { refl := fun _ => le_rfl
        trans := fun _ _ _ => le_trans
        antisymm := fun _ _ h₁ h₂ => f.rank.injective (le_antisymm h₁ h₂)
        total := fun a b => le_total (f.rank a) (f.rank b) }
    let _ : LinearOrder (WithRel V (fun a b => f.rank a ≤ f.rank b)) :=
      withRelLinearOrder _ lin
    let _ : Fintype (WithRel V (fun a b => f.rank a ≤ f.rank b)) :=
      withRelFintype V _
    have hcard : Fintype.card (WithRel V (fun a b => f.rank a ≤ f.rank b)) = Fintype.card V :=
      Fintype.card_congr (withRelEquiv V _)
    let iso : WithRel V (fun a b => f.rank a ≤ f.rank b) ≃o Fin (Fintype.card V) :=
      (Fintype.orderIsoFinOfCardEq (WithRel V _) hcard).symm
    let fIso : WithRel V (fun a b => f.rank a ≤ f.rank b) ≃o Fin (Fintype.card V) :=
      { toEquiv := (withRelEquiv V _).trans f.rank
        map_rel_iff' := Iff.rfl }
    have hcomp : fIso.symm.trans iso = OrderIso.refl (Fin (Fintype.card V)) :=
      orderIso_fin_eq_refl _
    have h := congrArg (fun e : Fin (Fintype.card V) ≃o Fin (Fintype.card V) => e (f.rank x)) hcomp
    have h' : iso ⟨x⟩ = f.rank x := by simpa [fIso, withRelEquiv, OrderIso.trans_apply] using h
    exact congrArg Fin.val h'
  right_inv r := by
    ext x y
    let _ : LinearOrder (WithRel V r.rel) := withRelLinearOrder r.rel r.isLinearOrder
    let _ : Fintype (WithRel V r.rel) := withRelFintype V r.rel
    have hcard : Fintype.card (WithRel V r.rel) = Fintype.card V :=
      Fintype.card_congr (withRelEquiv V r.rel)
    let iso : WithRel V r.rel ≃o Fin (Fintype.card V) :=
      (Fintype.orderIsoFinOfCardEq (WithRel V r.rel) hcard).symm
    exact iso.le_iff_le (x := WithRel.mk x) (y := WithRel.mk y)

/-- `LinearExtensionRank V` is finite whenever `V` is a `Fintype`. -/
instance instFiniteLinearExtensionRank (V : Type*) [Fintype V] [PartialOrder V] :
    Finite (LinearExtensionRank V) :=
  Finite.of_injective LinearExtensionRank.rank fun _ _ h => LinearExtensionRank.ext h

/-- `LinearExtensionSeq V` is finite whenever `V` is a `Fintype`. -/
instance instFiniteLinearExtensionSeq (V : Type*) [Fintype V] [PartialOrder V] :
    Finite (LinearExtensionSeq V) :=
  Finite.of_injective LinearExtensionSeq.seq fun _ _ h => LinearExtensionSeq.ext h

/-- The number $e(V)$ of linear extensions of a finite partial order `V`. -/
noncomputable def numLinearExtensionsOf (V : Type*) [PartialOrder V] : ℕ :=
  Nat.card (LinearExtensionRel V)

/-- `numLinearExtensionsOf V` is the cardinality of `LinearExtensionRel V`. -/
theorem numLinearExtensionsOf_eq_card_rel (V : Type*) [PartialOrder V] :
    numLinearExtensionsOf V = Nat.card (LinearExtensionRel V) := by rfl

/-- `numLinearExtensionsOf V` equals the cardinality of `LinearExtensionRank V`. -/
theorem numLinearExtensionsOf_eq_card_rank (V : Type*) [Fintype V] [PartialOrder V] :
    numLinearExtensionsOf V = Nat.card (LinearExtensionRank V) :=
  Nat.card_congr (linearExtensionRankEquivRel V).symm

/-- `numLinearExtensionsOf V` equals the cardinality of `LinearExtensionSeq V`. -/
theorem numLinearExtensionsOf_eq_card_seq (V : Type*) [Fintype V] [PartialOrder V] :
    numLinearExtensionsOf V = Nat.card (LinearExtensionSeq V) :=
  (numLinearExtensionsOf_eq_card_rank V).trans
    (Nat.card_congr (linearExtensionSeqEquivRank V).symm)

/-- `numLinearExtensionsOf V` equals the `Fintype.card` of `LinearExtensionRank V`. -/
theorem numLinearExtensionsOf_eq_fintypeCard_rank (V : Type*) [Fintype V] [PartialOrder V]
    [Fintype (LinearExtensionRank V)] :
    numLinearExtensionsOf V = Fintype.card (LinearExtensionRank V) := by
  rw [numLinearExtensionsOf_eq_card_rank, Nat.card_eq_fintype_card]

/-- `numLinearExtensionsOf V` equals the `Fintype.card` of `LinearExtensionSeq V`. -/
theorem numLinearExtensionsOf_eq_fintypeCard_seq (V : Type*) [Fintype V] [PartialOrder V]
    [Fintype (LinearExtensionSeq V)] :
    numLinearExtensionsOf V = Fintype.card (LinearExtensionSeq V) := by
  rw [numLinearExtensionsOf_eq_card_seq, Nat.card_eq_fintype_card]

/-- Order-isomorphic posets have the same number of linear extensions. -/
theorem numLinearExtensionsOf_congr {V W : Type*} [PartialOrder V] [PartialOrder W]
    (e : V ≃o W) : numLinearExtensionsOf V = numLinearExtensionsOf W := by
  refine Nat.card_congr ?_
  exact
    { toFun := fun r =>
        ⟨fun w₁ w₂ => r.rel (e.symm w₁) (e.symm w₂),
          { refl := fun w => r.isLinearOrder.toIsPartialOrder.toIsPreorder.toRefl.refl (e.symm w)
            trans := fun _ _ _ =>
              r.isLinearOrder.toIsPartialOrder.toIsPreorder.toIsTrans.trans _ _ _
            antisymm := fun _ _ h₁ h₂ =>
              e.symm.injective
                (r.isLinearOrder.toIsPartialOrder.toAntisymm.antisymm _ _ h₁ h₂)
            total := fun w₁ w₂ => r.isLinearOrder.toTotal.total (e.symm w₁) (e.symm w₂) },
          fun _ _ h => r.extends_le _ _ (e.symm.monotone h)⟩
      invFun := fun r =>
        ⟨fun v₁ v₂ => r.rel (e v₁) (e v₂),
          { refl := fun v => r.isLinearOrder.toIsPartialOrder.toIsPreorder.toRefl.refl (e v)
            trans := fun _ _ _ =>
              r.isLinearOrder.toIsPartialOrder.toIsPreorder.toIsTrans.trans _ _ _
            antisymm := fun _ _ h₁ h₂ =>
              e.injective (r.isLinearOrder.toIsPartialOrder.toAntisymm.antisymm _ _ h₁ h₂)
            total := fun v₁ v₂ => r.isLinearOrder.toTotal.total (e v₁) (e v₂) },
          fun _ _ h => r.extends_le _ _ (e.monotone h)⟩
      left_inv := fun r => by ext x y; simp
      right_inv := fun r => by ext x y; simp }

/-- Reversing a partial order preserves its number of linear extensions:
$e(P^{\mathrm{op}}) = e(P)$. -/
theorem numLinearExtensionsOf_orderDual (V : Type*) [PartialOrder V] :
    numLinearExtensionsOf Vᵒᵈ = numLinearExtensionsOf V := by
  refine Nat.card_congr ?_
  exact
    { toFun := fun r =>
        ⟨fun x y => r.rel (OrderDual.toDual y) (OrderDual.toDual x),
          { refl := fun _ => r.isLinearOrder.toIsPartialOrder.toIsPreorder.toRefl.refl _
            trans := fun _ _ _ h₁ h₂ =>
              r.isLinearOrder.toIsPartialOrder.toIsPreorder.toIsTrans.trans _ _ _ h₂ h₁
            antisymm := fun _ _ h₁ h₂ =>
              OrderDual.toDual.injective
                (r.isLinearOrder.toIsPartialOrder.toAntisymm.antisymm _ _ h₂ h₁)
            total := fun x y =>
              (r.isLinearOrder.toTotal.total (OrderDual.toDual x) (OrderDual.toDual y)).symm },
          fun _ _ hxy => r.extends_le _ _ hxy⟩
      invFun := fun r =>
        ⟨fun x y => r.rel (OrderDual.ofDual y) (OrderDual.ofDual x),
          { refl := fun _ => r.isLinearOrder.toIsPartialOrder.toIsPreorder.toRefl.refl _
            trans := fun _ _ _ h₁ h₂ =>
              r.isLinearOrder.toIsPartialOrder.toIsPreorder.toIsTrans.trans _ _ _ h₂ h₁
            antisymm := fun _ _ h₁ h₂ =>
              OrderDual.ofDual.injective
                (r.isLinearOrder.toIsPartialOrder.toAntisymm.antisymm _ _ h₂ h₁)
            total := fun x y =>
              (r.isLinearOrder.toTotal.total (OrderDual.ofDual x) (OrderDual.ofDual y)).symm },
          fun _ _ hxy => r.extends_le _ _ hxy⟩
      left_inv := fun _ => by ext x y; rfl
      right_inv := fun _ => by ext x y; rfl }

/-- Every finite partial order has at most $|V|!$ linear extensions. -/
theorem numLinearExtensionsOf_le_factorial (V : Type*) [Fintype V] [PartialOrder V] :
    numLinearExtensionsOf V ≤ (Fintype.card V).factorial := by
  classical
  let _ : Fintype (LinearExtensionRank V) := Fintype.ofFinite _
  rw [numLinearExtensionsOf_eq_fintypeCard_rank]
  have hle : Fintype.card (LinearExtensionRank V) ≤ Fintype.card (V ≃ Fin (Fintype.card V)) :=
    Fintype.card_le_of_injective LinearExtensionRank.rank fun _ _ h => LinearExtensionRank.ext h
  have heq : Fintype.card (V ≃ Fin (Fintype.card V)) = (Fintype.card V).factorial :=
    Fintype.card_equiv (Fintype.equivFin V)
  exact hle.trans_eq heq

/-- Every finite partial order admits at least one linear extension. -/
theorem numLinearExtensionsOf_pos (V : Type*) [Finite V] [PartialOrder V] :
    0 < numLinearExtensionsOf V := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype (LinearExtensionRank V) := Fintype.ofFinite _
  rw [numLinearExtensionsOf_eq_fintypeCard_rank]
  have hne : Nonempty (LinearExtensionRel V) := by
    refine ⟨⟨fun x y => toLinearExtension x ≤ toLinearExtension y, ?_, ?_⟩⟩
    · exact
        { refl := fun _ => le_rfl
          trans := fun _ _ _ => le_trans
          antisymm := fun _ _ h₁ h₂ => le_antisymm (α := LinearExtension V) h₁ h₂
          total := fun x y => le_total (toLinearExtension x) (toLinearExtension y) }
    · exact fun _ _ h => toLinearExtension.monotone h
  have : Nonempty (LinearExtensionRank V) :=
    ⟨(linearExtensionRankEquivRel V).symm (Classical.choice hne)⟩
  exact Fintype.card_pos

/-! ## Order ideals and poset width -/

/-- The finite set of all order ideals (downward-closed subsets) $\mathcal{I}(V)$ of a finite
partial order `V`. -/
noncomputable def orderIdeals (V : Type*) [Fintype V] [PartialOrder V] : Finset (Finset V) := by
  classical
  exact Finset.univ.filter fun I : Finset V => IsLowerSet (I : Set V)

/-- Membership characterization for `orderIdeals V`. -/
theorem mem_orderIdeals {V : Type*} [Fintype V] [PartialOrder V] {I : Finset V} :
    I ∈ orderIdeals V ↔ IsLowerSet (I : Set V) := by
  classical
  simp [orderIdeals]

/-- The number of order ideals $|\mathcal{I}(V)|$ of a finite partial order `V`. -/
noncomputable def numOrderIdeals (V : Type*) [Fintype V] [PartialOrder V] : ℕ :=
  (orderIdeals V).card

/-- `numOrderIdeals V` is the cardinality of `orderIdeals V`. -/
theorem card_orderIdeals (V : Type*) [Fintype V] [PartialOrder V] :
    (orderIdeals V).card = numOrderIdeals V := by rfl

/-- The width $\mathrm{width}(V)$ of a finite partial order: the maximum cardinality of an
antichain in `V`. -/
noncomputable def posetWidth (V : Type*) [Fintype V] [PartialOrder V] : ℕ := by
  classical
  exact (Finset.univ.filter fun A : Finset V => IsAntichain (· ≤ ·) (A : Set V)).sup Finset.card

/-- Every antichain in `V` has cardinality at most `posetWidth V`. -/
theorem card_le_posetWidth_of_isAntichain {V : Type*} [Fintype V] [PartialOrder V]
    {A : Finset V} (hA : IsAntichain (· ≤ ·) (A : Set V)) : A.card ≤ posetWidth V := by
  classical
  unfold posetWidth
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ A, hA⟩)

/-- Every finite partial order has a maximum antichain of size `posetWidth V`. -/
theorem exists_max_antichain (V : Type*) [Fintype V] [PartialOrder V] :
    ∃ A : Finset V, IsAntichain (· ≤ ·) (A : Set V) ∧ A.card = posetWidth V := by
  classical
  let S := Finset.univ.filter fun A : Finset V => IsAntichain (· ≤ ·) (A : Set V)
  have hne : S.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  obtain ⟨A, hAS, hmax⟩ := Finset.exists_mem_eq_sup S hne Finset.card
  exact ⟨A, (Finset.mem_filter.mp hAS).2, hmax.symm⟩

/-- `posetWidth V ≤ Fintype.card V`. -/
theorem posetWidth_le_card (V : Type*) [Fintype V] [PartialOrder V] :
    posetWidth V ≤ Fintype.card V := by
  obtain ⟨A, -, hA⟩ := exists_max_antichain V
  rw [← hA]
  exact Finset.card_le_univ A

/-- `posetWidth` is invariant under order isomorphisms. -/
theorem posetWidth_congr {V W : Type*} [Fintype V] [Fintype W] [PartialOrder V] [PartialOrder W]
    (e : V ≃o W) : posetWidth V = posetWidth W := by
  apply le_antisymm
  · obtain ⟨A, hA, hcard⟩ := exists_max_antichain V
    rw [← hcard]
    have hA' : IsAntichain (· ≤ ·) ((A.map e.toEmbedding : Finset W) : Set W) := by
      intro x hx y hy hne hle
      rw [Finset.mem_coe, Finset.mem_map] at hx hy
      obtain ⟨x', hx', rfl⟩ := hx
      obtain ⟨y', hy', rfl⟩ := hy
      exact hA hx' hy' (fun h => hne (congrArg e h)) (e.le_iff_le.mp hle)
    simpa [Finset.card_map] using card_le_posetWidth_of_isAntichain hA'
  · obtain ⟨B, hB, hcard⟩ := exists_max_antichain W
    rw [← hcard]
    have hB' : IsAntichain (· ≤ ·) ((B.map e.symm.toEmbedding : Finset V) : Set V) := by
      intro x hx y hy hne hle
      rw [Finset.mem_coe, Finset.mem_map] at hx hy
      obtain ⟨x', hx', rfl⟩ := hx
      obtain ⟨y', hy', rfl⟩ := hy
      exact hB hx' hy' (fun h => hne (congrArg e.symm h)) (e.symm.le_iff_le.mp hle)
    simpa [Finset.card_map] using card_le_posetWidth_of_isAntichain hB'

/-! ## Computational carrier `FinitePoset` and binary encoding -/

/-- A finite poset on `Fin n`, specified by its decidable strict comparability relation `lt`
satisfying strict irreflexivity and strict transitivity. -/
@[ext]
structure FinitePoset where
  /-- Number of elements $n = |V|$. -/
  n : ℕ
  /-- Strict comparability relation: `lt (i, j) = true` iff $i <_P j$. -/
  lt : Fin n × Fin n → Bool
  /-- No element is strictly less than itself. -/
  irrefl : ∀ i : Fin n, lt (i, i) = false
  /-- Transitivity of the strict order. -/
  trans : ∀ i j k : Fin n, lt (i, j) = true → lt (j, k) = true → lt (i, k) = true

namespace FinitePoset

/-- Strict asymmetry follows from strict irreflexivity and transitivity. -/
theorem asymm (P : FinitePoset) {i j : Fin P.n} (hij : P.lt (i, j) = true) :
    P.lt (j, i) = false := by
  by_contra h
  have hji : P.lt (j, i) = true := Bool.eq_true_of_not_eq_false h
  have hii := P.trans i j i hij hji
  rw [P.irrefl i] at hii
  cases hii

/-- Element type of a `FinitePoset`, wrapping `Fin P.n` so it carries `P`'s genuine `PartialOrder`
without colliding with the standard `LinearOrder (Fin n)`. -/
@[ext]
structure Elem (P : FinitePoset) where
  /-- Underlying index in `Fin P.n`. -/
  val : Fin P.n
  deriving DecidableEq

/-- Equivalence between `P.Elem` and `Fin P.n`. -/
@[expose] def elemEquivFin (P : FinitePoset) : P.Elem ≃ Fin P.n where
  toFun := Elem.val
  invFun := Elem.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `P.elemEquivFin.symm`. -/
theorem elemEquivFin_symm_apply (P : FinitePoset) (i : Fin P.n) :
    P.elemEquivFin.symm i = ⟨i⟩ := by rfl

instance instFintypeElem (P : FinitePoset) : Fintype P.Elem :=
  Fintype.ofEquiv (Fin P.n) P.elemEquivFin.symm

@[simp]
theorem card_elem (P : FinitePoset) : Fintype.card P.Elem = P.n := by
  rw [Fintype.card_congr P.elemEquivFin, Fintype.card_fin]

instance instPartialOrderElem (P : FinitePoset) : PartialOrder P.Elem where
  le x y := x = y ∨ P.lt (x.val, y.val) = true
  lt x y := P.lt (x.val, y.val) = true
  le_refl x := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | hxy
    · exact hyz
    · rcases hyz with rfl | hyz
      · exact Or.inr hxy
      · exact Or.inr (P.trans x.val y.val z.val hxy hyz)
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | hxy
    · rfl
    · rcases hyx with rfl | hyx
      · rfl
      · exfalso
        have := P.asymm hxy
        rw [hyx] at this
        cases this
  lt_iff_le_not_ge x y := by
    constructor
    · intro hxy
      refine ⟨Or.inr hxy, ?_⟩
      rintro (rfl | hyx)
      · rw [P.irrefl] at hxy; cases hxy
      · have := P.asymm hxy; rw [hyx] at this; cases this
    · rintro ⟨rfl | hxy, hnot⟩
      · exact (hnot (Or.inl rfl)).elim
      · exact hxy

instance instDecidableLEElem (P : FinitePoset) : DecidableLE P.Elem :=
  fun x y => inferInstanceAs (Decidable (x = y ∨ P.lt (x.val, y.val) = true))

instance instDecidableLTElem (P : FinitePoset) : DecidableLT P.Elem :=
  fun x y => inferInstanceAs (Decidable (P.lt (x.val, y.val) = true))

@[simp]
theorem elem_lt_iff (P : FinitePoset) (x y : P.Elem) :
    x < y ↔ P.lt (x.val, y.val) = true := Iff.rfl

@[simp]
theorem elem_le_iff (P : FinitePoset) (x y : P.Elem) :
    x ≤ y ↔ x = y ∨ P.lt (x.val, y.val) = true := Iff.rfl

/-- Construct a `FinitePoset` from any enumerated finite partial order `e : Fin n ≃ V`. -/
@[expose] def ofEquiv {V : Type*} {n : ℕ} [PartialOrder V] [DecidableLT V] (e : Fin n ≃ V) :
    FinitePoset where
  n := n
  lt p := decide (e p.1 < e p.2)
  irrefl i := by simp
  trans i j k hij hjk := by
    simp only [decide_eq_true_eq] at hij hjk ⊢
    exact lt_trans hij hjk

/-- The canonical order isomorphism `(FinitePoset.ofEquiv e).Elem ≃o V`. -/
def ofEquivOrderIso {V : Type*} {n : ℕ} [PartialOrder V] [DecidableLT V] (e : Fin n ≃ V) :
    (ofEquiv e).Elem ≃o V where
  toEquiv := (ofEquiv e).elemEquivFin.trans e
  map_rel_iff' {x y} := by
    change e x.val ≤ e y.val ↔ x = y ∨ decide (e x.val < e y.val) = true
    rw [le_iff_eq_or_lt, decide_eq_true_eq]
    constructor
    · rintro (heq | hlt)
      · exact Or.inl (Elem.ext (e.injective heq))
      · exact Or.inr hlt
    · rintro (rfl | hlt)
      · exact Or.inl rfl
      · exact Or.inr hlt

/-- The dual (reversed) `FinitePoset` obtained by reversing all strict comparabilities. -/
@[expose] def reverse (P : FinitePoset) : FinitePoset where
  n := P.n
  lt p := P.lt (p.2, p.1)
  irrefl i := P.irrefl i
  trans i j k hij hjk := P.trans k j i hjk hij

/-- Element count of `P.reverse`. -/
theorem reverse_n (P : FinitePoset) : P.reverse.n = P.n := by rfl

/-- Strict comparability predicate of `P.reverse`. -/
theorem reverse_lt (P : FinitePoset) (p : Fin P.n × Fin P.n) :
    P.reverse.lt p = P.lt (p.2, p.1) := by rfl

/-- Order isomorphism between `P.reverse.Elem` and `P.Elemᵒᵈ`. -/
def reverseOrderIso (P : FinitePoset) : P.reverse.Elem ≃o P.Elemᵒᵈ where
  toFun x := OrderDual.toDual ⟨x.val⟩
  invFun x := ⟨(OrderDual.ofDual x).val⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    change (⟨y.val⟩ : P.Elem) ≤ ⟨x.val⟩ ↔ x = y ∨ P.lt (y.val, x.val) = true
    rw [elem_le_iff]
    constructor
    · rintro (h | h)
      · exact Or.inl (Elem.ext (congrArg Elem.val h).symm)
      · exact Or.inr h
    · rintro (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr h

/-- Number of linear extensions $e(P)$ of a `FinitePoset`. -/
noncomputable def numLinearExtensions (P : FinitePoset) : ℕ :=
  numLinearExtensionsOf P.Elem

/-- Width $r = \mathrm{width}(P)$ of a `FinitePoset`. -/
noncomputable def width (P : FinitePoset) : ℕ :=
  posetWidth P.Elem

/-- Core size $k = n - \mathrm{width}(P)$ of a `FinitePoset`. -/
noncomputable def coreSize (P : FinitePoset) : ℕ :=
  P.n - P.width

/-- Semantic equation for `FinitePoset.numLinearExtensions`. -/
theorem numLinearExtensions_eq (P : FinitePoset) :
    P.numLinearExtensions = numLinearExtensionsOf P.Elem := by rfl

/-- Semantic equation for `FinitePoset.width`. -/
theorem width_eq (P : FinitePoset) : P.width = posetWidth P.Elem := by rfl

/-- Semantic equation for `FinitePoset.coreSize`. -/
theorem coreSize_eq (P : FinitePoset) : P.coreSize = P.n - P.width := by rfl

/-- `numLinearExtensions (FinitePoset.ofEquiv e)` equals `numLinearExtensionsOf V`. -/
theorem numLinearExtensions_ofEquiv {V : Type*} {n : ℕ} [PartialOrder V] [DecidableLT V]
    (e : Fin n ≃ V) : numLinearExtensions (ofEquiv e) = numLinearExtensionsOf V :=
  numLinearExtensionsOf_congr (ofEquivOrderIso e)

/-- Reversing a `FinitePoset` preserves its linear-extension count: $e(P^{\mathrm{op}}) = e(P)$. -/
theorem numLinearExtensions_reverse (P : FinitePoset) :
    numLinearExtensions P.reverse = numLinearExtensions P :=
  (numLinearExtensionsOf_congr P.reverseOrderIso).trans (numLinearExtensionsOf_orderDual P.Elem)

/-- Every $n$-element poset has at most $n!$ linear extensions. -/
theorem numLinearExtensions_le_factorial (P : FinitePoset) :
    numLinearExtensions P ≤ P.n.factorial := by
  simpa [numLinearExtensions] using numLinearExtensionsOf_le_factorial P.Elem

/-- Every finite poset has at least one linear extension. -/
theorem numLinearExtensions_pos (P : FinitePoset) : 0 < numLinearExtensions P :=
  numLinearExtensionsOf_pos P.Elem

/-- The strict comparability matrix of `P` as an `n × n` list of Boolean rows. -/
@[expose] def adjMatrix (P : FinitePoset) : List (List Bool) :=
  (List.finRange P.n).map fun i => (List.finRange P.n).map fun j => P.lt (i, j)

@[simp]
theorem length_adjMatrix (P : FinitePoset) : P.adjMatrix.length = P.n := by
  simp [adjMatrix]

theorem length_adjMatrix_row (P : FinitePoset) {row : List Bool} (hrow : row ∈ P.adjMatrix) :
    row.length = P.n := by
  simp only [adjMatrix, List.mem_map, List.mem_finRange, true_and] at hrow
  obtain ⟨_, rfl⟩ := hrow
  simp

theorem adjMatrix_getD (P : FinitePoset) (i j : Fin P.n) :
    (P.adjMatrix.getD i.val []).getD j.val false = P.lt (i, j) := by
  have hi : i.val < P.adjMatrix.length := by simp
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem hi, Option.getD_some]
  have hrow : P.adjMatrix[i.val] = (List.finRange P.n).map fun j => P.lt (i, j) := by
    simp [adjMatrix]
  rw [hrow]
  have hj : j.val < ((List.finRange P.n).map fun j => P.lt (i, j)).length := by simp
  rw [List.getElem?_eq_getElem hj, Option.getD_some]
  simp

/-- Row `i` of `P.adjMatrix` lists the outgoing strict comparabilities from `⟨i, hi⟩`. -/
theorem adjMatrix_getElem (P : FinitePoset) {i : ℕ} (hi : i < P.n) :
    P.adjMatrix[i]'(by simp [hi]) = (List.finRange P.n).map fun j => P.lt (⟨i, hi⟩, j) := by
  simp [adjMatrix]

/-- Row `i` of `P.reverse.adjMatrix` lists the incoming strict comparabilities into `⟨i, hi⟩`. -/
theorem reverse_adjMatrix_getElem (P : FinitePoset) {i : ℕ} (hi : i < P.n) :
    P.reverse.adjMatrix[i]'(by simp [reverse_n, hi]) =
      (List.finRange P.n).map fun j => P.lt (j, ⟨i, hi⟩) := by
  simp [adjMatrix, reverse]

/-- Flattening `P.adjMatrix` and mapping `Bool` to `{0, 1}` yields the row-major `0/1` encoding. -/
theorem adjMatrix_flatten_map (P : FinitePoset) :
    P.adjMatrix.flatten.map (fun b => if b then 1 else 0) =
      (List.finRange P.n).flatMap fun i =>
        (List.finRange P.n).map fun j => if P.lt (i, j) then 1 else 0 := by
  simp only [adjMatrix, List.flatten_eq_flatMap, List.flatMap_map, List.map_flatMap, id_eq,
    List.map_map, Function.comp_def]

theorem adjMatrix_injective : Function.Injective adjMatrix := by
  intro P₁ P₂ h
  have hn : P₁.n = P₂.n := by
    have := congrArg List.length h
    simpa using this
  cases P₁ with | mk n₁ lt₁ irrefl₁ trans₁ =>
  cases P₂ with | mk n₂ lt₂ irrefl₂ trans₂ =>
  dsimp only at hn
  subst hn
  congr 1
  funext ⟨i, j⟩
  have h1 := adjMatrix_getD ⟨n₁, lt₁, irrefl₁, trans₁⟩ i j
  have h2 := adjMatrix_getD ⟨n₁, lt₂, irrefl₂, trans₂⟩ i j
  dsimp only at h h1 h2
  rw [← h1, h, h2]

end FinitePoset

/-- Canonical binary encoding of a `FinitePoset` as its framed $n \times n$ strict comparability
matrix (`encList encBits P.adjMatrix`). -/
@[expose] def encFinitePoset : FinitePoset ↪ List Bool :=
  ⟨fun P => Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits P.adjMatrix,
    (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits).injective.comp
      FinitePoset.adjMatrix_injective⟩

/-- Exact bit length of `encFinitePoset P`: $n (2 n + 1)$. -/
theorem length_encFinitePoset (P : FinitePoset) :
    (encFinitePoset P).length = P.n * (2 * P.n + 1) := by
  change (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits P.adjMatrix).length = _
  rw [Turing.MultiTapeTM.length_encList]
  have hmap : P.adjMatrix.map (fun a => 2 * (Turing.MultiTapeTM.encBits a).length + 1) =
      List.replicate P.n (2 * P.n + 1) := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      have hi' : i < P.adjMatrix.length := by simpa using hi
      simp only [List.getElem_map, Turing.MultiTapeTM.encBits_apply, List.getElem_replicate]
      rw [P.length_adjMatrix_row (List.getElem_mem hi')]
  rw [hmap, List.sum_replicate, smul_eq_mul]

/-- The element count $n$ is at most the encoded bit length of `P`. -/
theorem n_le_length_encFinitePoset (P : FinitePoset) :
    P.n ≤ (encFinitePoset P).length := by
  rw [length_encFinitePoset]
  exact Nat.le_mul_of_pos_right P.n (Nat.succ_pos _)

/-- The encoded bit length of `P` is at most $3 n^2$. -/
theorem length_encFinitePoset_le (P : FinitePoset) :
    (encFinitePoset P).length ≤ 3 * P.n * P.n := by
  rw [length_encFinitePoset]
  rcases Nat.eq_zero_or_pos P.n with h0 | hpos
  · simp [h0]
  · nlinarith

end Papers.arxiv_2608_19505
