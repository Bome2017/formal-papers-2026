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

public import Mathlib.Data.Nat.Choose.Multinomial
public import Papers.arxiv_2602_07426.Trees
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Infix

/-!
# Labeled Histories, Recursive and Closed-Form Formulas, and Log-Sum Equivalence

This module formalizes labeled histories for rooted $r$-furcating trees and topologies from
Sections 2 and 3 of Emily H. Dickey and Noah A. Rosenberg,
*"Maximally probable tree topologies with $r$-furcation"* (`arXiv:2602.07426`), in Lean with
standard axioms.

## Main declarations

- `IsStrictPrefix`, `LabeledHistory`, `LabeledHistory.instFintype`.
- `PlanarLabeledTree.numLabeledHistories`, `PlanarLabeledTree.numLabeledHistories_node`,
  `SameTopology.numLabeledHistories_eq`, `UnlabeledTopology.numLabeledHistories`,
  `UnlabeledTopology.numLabeledHistories_node`,
  `UnlabeledTopology.numLabeledHistories_node_eq_multinomial_leafCount`,
  `LabeledTopology.numLabeledHistories`, `LabeledTopology.numLabeledHistories_eq_shape`.
- `UnlabeledTopology.numLabeledHistories_mul_prod_eq_factorial`,
  `UnlabeledTopology.prop_explicit_num_LH` (Proposition 2).
- `UnlabeledTopology.numLabeledHistories_le_iff_sumLogSubOne_ge`,
  `UnlabeledTopology.numLabeledHistories_lt_iff_sumLogSubOne_gt` (log-sum minimization equivalence).
- Concrete witnesses `witness_r2_U2_join_U3`, `witness_r2_U1_join_U4`, `witness_r3_trees`.

## Source correspondence

- `appendix_paper.tex`:
  - Section 2 (`\label{app:def}`): `LabeledHistory`, `numLabeledHistories`,
    `SameTopology.numLabeledHistories_eq`, `LabeledTopology.numLabeledHistories_eq_shape`.
  - Section 3 (`\label{app:previous_results}`): `numLabeledHistories_node` (Eq. 3.6),
    `numLabeledHistories_mul_prod_eq_factorial`, `prop_explicit_num_LH`
    (`\label{prop:explicit_num_LH}`), `numLabeledHistories_le_iff_sumLogSubOne_ge`,
    `numLabeledHistories_lt_iff_sumLogSubOne_gt` (`\label{eq:min}`).

-/

@[expose] public section

open Finset
open scoped Nat

namespace Papers.arxiv_2602_07426

/-! ### 1. Strict Prefix Order and Labeled Histories -/

/-- Proper prefix relation on node addresses: `IsStrictPrefix v u` holds when `v` is a proper
prefix of `u` (meaning internal node `u` is a proper descendant of internal node `v`). -/
def IsStrictPrefix {γ : Type*} (v u : List γ) : Prop := v <+: u ∧ v ≠ u

theorem isStrictPrefix_iff {γ : Type*} (v u : List γ) :
    IsStrictPrefix v u ↔ v <+: u ∧ v ≠ u := Iff.rfl
instance instDecidableIsStrictPrefix {γ : Type*} [DecidableEq γ] (v u : List γ) :
    Decidable (IsStrictPrefix v u) := inferInstanceAs (Decidable (v <+: u ∧ v ≠ u))
@[simp] theorem not_isStrictPrefix_nil {γ : Type*} (v : List γ) : ¬ IsStrictPrefix v [] := by
  rintro ⟨hp, hne⟩; exact hne (List.prefix_nil.mp hp)
@[simp] theorem nil_isStrictPrefix_cons {γ : Type*} (a : γ) (u : List γ) :
    IsStrictPrefix [] (a :: u) := ⟨List.nil_prefix, by simp⟩
@[simp] theorem cons_isStrictPrefix_cons {γ : Type*} (a b : γ) (v u : List γ) :
    IsStrictPrefix (a :: v) (b :: u) ↔ a = b ∧ IsStrictPrefix v u := by
  simp only [IsStrictPrefix, List.cons_prefix_cons, ne_eq, List.cons.injEq, not_and]; tauto

/-- A labeled history for a planar labeled $r$-furcating tree `t` is a bijection
$V^0(t) \simeq \mathrm{Fin}\,w(t)$ strictly monotone with respect to the proper descendant
relation `IsStrictPrefix` (assigning strictly smaller indices to proper descendants). -/
structure LabeledHistory {r : ℕ} {α : Type*} (t : PlanarLabeledTree r α) where
  /-- Bijection assigning each internal node of `t` a distinct index in `Fin w(t)`. -/
  toEquiv : t.internalAddrs ≃ Fin t.internalCount
  /-- Strict descendant monotonicity: proper descendants receive strictly smaller indices. -/
  mono' : ∀ {u v : t.internalAddrs}, IsStrictPrefix v.1 u.1 → toEquiv u < toEquiv v

namespace LabeledHistory
variable {r : ℕ} {α : Type*} {t : PlanarLabeledTree r α}

instance : CoeFun (LabeledHistory t) (fun _ ↦ t.internalAddrs → Fin t.internalCount) :=
  ⟨fun f ↦ f.toEquiv⟩
@[ext] theorem ext {f g : LabeledHistory t} (h : ∀ v, f.toEquiv v = g.toEquiv v) : f = g := by
  cases f; cases g; congr 1; exact Equiv.ext h

noncomputable instance instFintype : Fintype (LabeledHistory t) := by
  classical
  exact Fintype.ofEquiv
    { f : t.internalAddrs ≃ Fin t.internalCount //
      ∀ u v : t.internalAddrs, IsStrictPrefix v.1 u.1 → f u < f v }
    { toFun := fun f ↦ ⟨f.1, fun h ↦ f.property _ _ h⟩,
      invFun := fun f ↦ ⟨f.1, fun _ _ h ↦ f.mono' h⟩,
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
end LabeledHistory

/-! ### 2. Recursive Multinomial Formula for Labeled Histories -/

namespace PlanarLabeledTree
variable {r : ℕ} {α β : Type*}

/-- Number of labeled histories $N(t)$ of a planar labeled $r$-furcating tree. -/
noncomputable def numLabeledHistories (t : PlanarLabeledTree r α) : ℕ :=
  Fintype.card (LabeledHistory t)
theorem numLabeledHistories_def (t : PlanarLabeledTree r α) :
    t.numLabeledHistories = Fintype.card (LabeledHistory t) := rfl

/-- Mapping leaf labels preserves labeled histories up to canonical equivalence. -/
def labeledHistoryMapEquiv (f : α → β) (t : PlanarLabeledTree r α) :
    LabeledHistory (t.map f) ≃ LabeledHistory t where
  toFun h :=
    { toEquiv := (Equiv.subtypeEquivRight fun x ↦ by simp).trans
        (h.toEquiv.trans (finCongr (internalCount_map f t)))
      mono' := fun {u v} huv ↦ Fin.mk_lt_mk.mpr (h.mono' huv) }
  invFun h :=
    { toEquiv := (Equiv.subtypeEquivRight fun x ↦ by simp).symm.trans
        (h.toEquiv.trans (finCongr (internalCount_map f t).symm))
      mono' := fun {u v} huv ↦ Fin.mk_lt_mk.mpr (h.mono' huv) }
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

@[simp] theorem numLabeledHistories_map (f : α → β) (t : PlanarLabeledTree r α) :
    (t.map f).numLabeledHistories = t.numLabeledHistories :=
  Fintype.card_congr (labeledHistoryMapEquiv f t)
@[simp] theorem numLabeledHistories_shape (t : PlanarLabeledTree r α) :
    t.shape.numLabeledHistories = t.numLabeledHistories := numLabeledHistories_map _ t

@[simp] theorem numLabeledHistories_leaf (a : α) :
    (.leaf a : PlanarLabeledTree r α).numLabeledHistories = 1 := by
  let _ : IsEmpty ↥(PlanarLabeledTree.leaf a : PlanarLabeledTree r α).internalAddrs :=
    ⟨fun ⟨u, hu⟩ ↦ Finset.notMem_empty u hu⟩
  let _ : IsEmpty (Fin (PlanarLabeledTree.leaf a : PlanarLabeledTree r α).internalCount) :=
    inferInstanceAs (IsEmpty (Fin 0))
  rw [numLabeledHistories, Fintype.card_eq_one_iff]
  exact ⟨⟨Equiv.equivOfIsEmpty _ _, fun {u} ↦ (Finset.notMem_empty u.1 u.2).elim⟩,
    fun h ↦ LabeledHistory.ext fun u ↦ (Finset.notMem_empty u.1 u.2).elim⟩

private def internalAddrsNodeEquiv (cs : Fin r → PlanarLabeledTree r α) :
    (PlanarLabeledTree.node cs).internalAddrs ≃ Unit ⊕ (Σ i : Fin r, (cs i).internalAddrs) where
  toFun
    | ⟨[], _⟩ => Sum.inl ()
    | ⟨i :: v, hu⟩ => Sum.inr ⟨i, ⟨v, (cons_mem_internalAddrs_node cs i v).mp hu⟩⟩
  invFun
    | Sum.inl () => ⟨[], nil_mem_internalAddrs_node cs⟩
    | Sum.inr ⟨i, ⟨v, hv⟩⟩ => ⟨i :: v, (cons_mem_internalAddrs_node cs i v).mpr hv⟩
  left_inv u := by rcases u with ⟨_ | ⟨i, v⟩, hu⟩ <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨i, ⟨v, hv⟩⟩ <;> rfl

private def sumUnitEquivFinSucc {W : ℕ} {γ : Type*} (e : γ ≃ Fin W) :
    Unit ⊕ γ ≃ Fin (W + 1) where
  toFun | Sum.inl () => Fin.last W | Sum.inr b => Fin.castSucc (e b)
  invFun k := Fin.lastCases (Sum.inl ()) (fun j ↦ Sum.inr (e.symm j)) k
  left_inv x := by rcases x with ⟨⟩ | b <;> simp
  right_inv k := by induction k using Fin.lastCases <;> simp

private def equivFinSuccOfRoot {W : ℕ} {γ : Type*}
    (e : (Unit ⊕ γ) ≃ Fin (W + 1)) (hroot : e (Sum.inl ()) = Fin.last W) : γ ≃ Fin W where
  toFun b := ⟨(e (Sum.inr b)).1, Fin.val_lt_last
    (fun heq ↦ absurd (e.injective (heq.trans hroot.symm)) (by simp))⟩
  invFun j := match h : e.symm (Fin.castSucc j) with
    | Sum.inl _ => False.elim (Fin.castSucc_ne_last j (by rw [← hroot, ← h, e.apply_symm_apply]))
    | Sum.inr b => b
  left_inv b := by
    have h1 : e (Sum.inr b) = Fin.castSucc ⟨(e (Sum.inr b)).1, Fin.val_lt_last
        (fun heq ↦ absurd (e.injective (heq.trans hroot.symm)) (by simp))⟩ := Fin.ext rfl
    have h2 : e.symm (Fin.castSucc ⟨(e (Sum.inr b)).1, Fin.val_lt_last
        (fun heq ↦ absurd (e.injective (heq.trans hroot.symm)) (by simp))⟩) = Sum.inr b := by
      rw [← h1, e.symm_apply_apply]
    dsimp only; split
    next h => exact False.elim (by rw [h2] at h; cases h)
    next b' h => rw [h2] at h; cases h; rfl
  right_inv j := by
    dsimp only; split
    next h => exact False.elim (Fin.castSucc_ne_last j (by rw [← hroot, ← h, e.apply_symm_apply]))
    next b h =>
      have hb : e (Sum.inr b) = Fin.castSucc j := by rw [← h, e.apply_symm_apply]
      exact Fin.ext (by simp [hb])

private theorem sumUnit_equivFinSuccOfRoot {W : ℕ} {γ : Type*}
    (e : (Unit ⊕ γ) ≃ Fin (W + 1)) (hroot : e (Sum.inl ()) = Fin.last W) :
    sumUnitEquivFinSucc (equivFinSuccOfRoot e hroot) = e := by
  apply Equiv.ext; intro x; rcases x with ⟨⟩ | b
  · exact hroot.symm
  · exact Fin.ext rfl

private theorem equivFinSuccOfRoot_sumUnit {W : ℕ} {γ : Type*}
    {e : (Unit ⊕ γ) ≃ Fin (W + 1)} {g : γ ≃ Fin W}
    (he : ∀ x, e x = sumUnitEquivFinSucc g x) (hroot : e (Sum.inl ()) = Fin.last W) :
    equivFinSuccOfRoot e hroot = g := by
  ext b; have h1 : e (Sum.inr b) = Fin.castSucc (g b) := he (Sum.inr b)
  simp [equivFinSuccOfRoot, h1]

private def SubtreeHistories (cs : Fin r → PlanarLabeledTree r α) : Type _ :=
  { g : (Σ i : Fin r, (cs i).internalAddrs) ≃ Fin (∑ i, (cs i).internalCount) //
    ∀ i (v₁ v₂ : (cs i).internalAddrs), IsStrictPrefix v₂.1 v₁.1 → g ⟨i, v₁⟩ < g ⟨i, v₂⟩ }

private def labeledHistoryNodeEquivSubtree (cs : Fin r → PlanarLabeledTree r α) :
    LabeledHistory (PlanarLabeledTree.node cs) ≃ SubtreeHistories cs where
  toFun f :=
    let W := ∑ i : Fin r, (cs i).internalCount
    let e : (Unit ⊕ (Σ i : Fin r, (cs i).internalAddrs)) ≃ Fin (W + 1) :=
      (internalAddrsNodeEquiv cs).symm.trans (f.toEquiv.trans (finCongr (internalCount_node cs)))
    have hroot : e (Sum.inl ()) = Fin.last W := by
      set k := e (Sum.inl ())
      have hcard' : Fintype.card (Σ i : Fin r, (cs i).internalAddrs) ≤
          Fintype.card ↥(Finset.Iio k) :=
        Fintype.card_le_of_injective
          (fun x ↦ ⟨e (Sum.inr x), Finset.mem_Iio.mpr
            (f.mono' (u := ⟨x.1 :: x.2.1, (cons_mem_internalAddrs_node cs x.1 x.2.1).mpr x.2.2⟩)
              (v := ⟨[], nil_mem_internalAddrs_node cs⟩) (nil_isStrictPrefix_cons x.1 x.2.1))⟩)
          (fun x y hxy ↦ (e.injective.comp Sum.inr_injective) (congrArg Subtype.val hxy))
      rw [Fintype.card_coe] at hcard'
      have hcard : W ≤ (Finset.Iio k).card := by simpa [W] using hcard'
      rw [Fin.card_Iio] at hcard; have hk := k.isLt
      exact Fin.ext (by rw [Fin.val_last]; omega)
    ⟨equivFinSuccOfRoot e hroot, fun i v₁ v₂ huv ↦ by
      rw [← Fin.castSucc_lt_castSucc_iff]
      exact f.mono' (u := ⟨i :: v₁.1, (cons_mem_internalAddrs_node cs i v₁.1).mpr v₁.2⟩)
        (v := ⟨i :: v₂.1, (cons_mem_internalAddrs_node cs i v₂.1).mpr v₂.2⟩)
        ((cons_isStrictPrefix_cons i i v₂.1 v₁.1).mpr ⟨rfl, huv⟩)⟩
  invFun
    | ⟨g, hg⟩ =>
      { toEquiv := (internalAddrsNodeEquiv cs).trans
          ((sumUnitEquivFinSucc g).trans (finCongr (internalCount_node cs).symm))
        mono' := fun {u v} huv ↦ by
          rcases u with ⟨_ | ⟨i₁, u'⟩, hu⟩ <;> rcases v with ⟨_ | ⟨i₂, v'⟩, hv⟩
          · exact False.elim (not_isStrictPrefix_nil [] huv)
          · exact False.elim (not_isStrictPrefix_nil (i₂ :: v') huv)
          · exact Fin.mk_lt_mk.mpr (Fin.castSucc_lt_last _)
          · simp only [internalAddrsNodeEquiv, sumUnitEquivFinSucc]
            rcases (cons_isStrictPrefix_cons i₂ i₁ v' u').mp huv with ⟨rfl, huv'⟩
            exact Fin.mk_lt_mk.mpr (Fin.castSucc_lt_castSucc_iff.mpr (hg i₂ _ _ huv')) }
  left_inv f := by
    apply LabeledHistory.ext; intro u; dsimp only; generalize_proofs hcnt hroot
    have h1 := sumUnit_equivFinSuccOfRoot
      ((internalAddrsNodeEquiv cs).symm.trans (f.toEquiv.trans (finCongr hcnt))) hroot
    change ((internalAddrsNodeEquiv cs).trans
      ((sumUnitEquivFinSucc (equivFinSuccOfRoot _ hroot)).trans
        (finCongr (internalCount_node cs).symm))) u = f.toEquiv u
    rw [h1]
    simp only [Equiv.trans_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self,
      Equiv.symm_apply_apply]
  right_inv
    | ⟨g, hg⟩ => by
      apply Subtype.ext; dsimp only; generalize_proofs hcnt1 hcnt2 hroot
      refine equivFinSuccOfRoot_sumUnit (fun x ↦ ?_) hroot; rcases x with ⟨⟩ | y <;> rfl

private abbrev FiberPartition (w : Fin r → ℕ) : Type :=
  { c : Fin (∑ i, w i) → Fin r // ∀ i, (Finset.univ.filter fun k ↦ c k = i).card = w i }

private theorem sigma_apply_cast {ι : Type*} {β : ι → Type*} {γ : Type*}
    (f : (Σ i, β i) → γ) {i₁ i₂ : ι} (h : i₁ = i₂) (x : β i₁) :
    f ⟨i₂, h ▸ x⟩ = f ⟨i₁, x⟩ := by subst h; rfl

private theorem sigma_snd_cast {ι : Type*} {β : ι → Type*} {x y : Σ i, β i}
    (h : x = y) (hfst : x.1 = y.1) : hfst ▸ x.2 = y.2 := by subst h; rfl

private theorem subtreeToFun_left_inv (cs : Fin r → PlanarLabeledTree r α)
    (g : (Σ i : Fin r, (cs i).internalAddrs) ≃ Fin (∑ i, (cs i).internalCount))
    {i : Fin r} {S : Finset (Fin (∑ i, (cs i).internalCount))}
    (iso : Fin (cs i).internalCount ≃o S) (v : (cs i).internalAddrs) (hv : g ⟨i, v⟩ ∈ S)
    (hck : (g.symm (iso (iso.symm ⟨g ⟨i, v⟩, hv⟩)).1).1 = i) :
    hck ▸ (g.symm (iso (iso.symm ⟨g ⟨i, v⟩, hv⟩)).1).2 = v := by
  have h1 : (iso (iso.symm ⟨g ⟨i, v⟩, hv⟩)).1 = g ⟨i, v⟩ :=
    congrArg Subtype.val (iso.apply_symm_apply ⟨g ⟨i, v⟩, hv⟩)
  have h2 : g.symm (iso (iso.symm ⟨g ⟨i, v⟩, hv⟩)).1 = ⟨i, v⟩ := by
    rw [h1, g.symm_apply_apply]
  exact sigma_snd_cast h2 hck

private theorem orderIsoOfFin_symm_eq {γ : Type*} [LinearOrder γ]
    {s t : Finset γ} {n : ℕ} (h : s = t) (hs : s.card = n) (ht : t.card = n) (x : s) (y : t)
    (hxy : x.1 = y.1) :
    (Finset.orderIsoOfFin s hs).symm x = (Finset.orderIsoOfFin t ht).symm y := by
  subst h; obtain rfl : x = y := Subtype.ext hxy; rfl

private def subtreeHistoriesToFun (cs : Fin r → PlanarLabeledTree r α) (x : SubtreeHistories cs) :
    FiberPartition (fun i ↦ (cs i).internalCount) × (∀ i : Fin r, LabeledHistory (cs i)) :=
  let g := x.1; let hg := x.2; let W := ∑ i : Fin r, (cs i).internalCount
  let c : Fin W → Fin r := fun k ↦ (g.symm k).1
  have hc : ∀ i, (Finset.univ.filter fun k ↦ c k = i).card = (cs i).internalCount := fun i ↦ by
    let S := Finset.univ.filter fun (k : Fin W) ↦ c k = i
    have e : (cs i).internalAddrs ≃ S :=
      { toFun := fun v ↦ ⟨g ⟨i, v⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [c]⟩⟩
        invFun := fun ⟨k, hk⟩ ↦ (Finset.mem_filter.mp hk).2 ▸ (g.symm k).2
        left_inv := fun v ↦ sigma_snd_cast (g.symm_apply_apply ⟨i, v⟩) _
        right_inv := fun ⟨k, hk⟩ ↦ by
          have hck : (g.symm k).1 = i := (Finset.mem_filter.mp hk).2
          ext; dsimp only; rw [sigma_apply_cast g hck (g.symm k).2, g.apply_symm_apply] }
    rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_coe, card_internalAddrs]
  let hs : ∀ i : Fin r, LabeledHistory (cs i) := fun i ↦
    let S := Finset.univ.filter fun (k : Fin W) ↦ c k = i
    let iso : Fin (cs i).internalCount ≃o S := Finset.orderIsoOfFin S (hc i)
    { toEquiv :=
        { toFun := fun v ↦
            iso.symm ⟨g ⟨i, v⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [c]⟩⟩
          invFun := fun m ↦ (Finset.mem_filter.mp (iso m).2).2 ▸ (g.symm (iso m).1).2
          left_inv := fun v ↦ subtreeToFun_left_inv cs g iso v _ _
          right_inv := fun m ↦ by
            have hck : (g.symm (iso m).1).1 = i := (Finset.mem_filter.mp (iso m).2).2
            have hval : g ⟨i, hck ▸ (g.symm (iso m).1).2⟩ = (iso m).1 := by
              rw [sigma_apply_cast g hck (g.symm (iso m).1).2, g.apply_symm_apply]
            have hsub : (⟨g ⟨i, hck ▸ (g.symm (iso m).1).2⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [c]⟩⟩ : S) = iso m :=
              Subtype.ext hval
            dsimp only; rw [hsub, iso.symm_apply_apply] }
      mono' := fun {v₁ v₂} huv ↦ iso.symm.strictMono (hg i v₁ v₂ huv) }
  (⟨c, hc⟩, hs)

private theorem subtreeInv_left_inv_aux
    (cs : Fin r → PlanarLabeledTree r α) (c : Fin (∑ i, (cs i).internalCount) → Fin r)
    (iso : ∀ i, Fin (cs i).internalCount ≃o
      ↥(Finset.univ.filter fun (k : Fin (∑ i, (cs i).internalCount)) ↦ c k = i))
    (hs : ∀ i, LabeledHistory (cs i)) (i : Fin r) (v : (cs i).internalAddrs)
    (k : Fin (∑ i, (cs i).internalCount)) (hk_eq : k = (iso i (hs i v)).1) (hck : c k = i) :
    (⟨c k, (hs (c k)).toEquiv.symm ((iso (c k)).symm
      ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)⟩ :
      Σ j, (cs j).internalAddrs) = ⟨i, v⟩ := by
  subst hck; congr 1
  have hsub : (⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩ :
      ↥(Finset.univ.filter fun k' ↦ c k' = c k)) = iso (c k) (hs (c k) v) := Subtype.ext hk_eq
  rw [hsub, OrderIso.symm_apply_apply, Equiv.symm_apply_apply]

private def subtreeHistoriesInvFun (cs : Fin r → PlanarLabeledTree r α)
    (y : FiberPartition (fun i ↦ (cs i).internalCount) ×
      (∀ i : Fin r, LabeledHistory (cs i))) : SubtreeHistories cs :=
  let c := y.1.1; let hc := y.1.2; let hs := y.2; let W := ∑ i : Fin r, (cs i).internalCount
  let S : Fin r → Finset (Fin W) := fun i ↦ Finset.univ.filter fun k ↦ c k = i
  let iso : ∀ i, Fin (cs i).internalCount ≃o S i := fun i ↦ Finset.orderIsoOfFin (S i) (hc i)
  let g : (Σ i : Fin r, (cs i).internalAddrs) ≃ Fin W :=
    { toFun := fun ⟨i, v⟩ ↦ (iso i (hs i v)).1
      invFun := fun k ↦ ⟨c k, (hs (c k)).toEquiv.symm ((iso (c k)).symm
        ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)⟩
      left_inv := fun ⟨i, v⟩ ↦ subtreeInv_left_inv_aux cs c iso hs i v (iso i (hs i v)).1 rfl
        (Finset.mem_filter.mp (iso i (hs i v)).2).2
      right_inv := fun k ↦ by simp only [Equiv.apply_symm_apply, OrderIso.apply_symm_apply] }
  ⟨g, fun i v₁ v₂ huv ↦ (iso i).strictMono ((hs i).mono' huv)⟩

private theorem subtree_right_inv_aux (cs : Fin r → PlanarLabeledTree r α)
    (c : Fin (∑ i, (cs i).internalCount) → Fin r)
    (hc : ∀ i, (Finset.univ.filter fun k ↦ c k = i).card = (cs i).internalCount)
    (hs : ∀ i, LabeledHistory (cs i)) (i : Fin r) (v : (cs i).internalAddrs) :
    (subtreeHistoriesToFun cs (subtreeHistoriesInvFun cs (⟨c, hc⟩, hs))).2 i v = hs i v := by
  have hSeq : (Finset.univ.filter fun k ↦
      ((subtreeHistoriesInvFun cs (⟨c, hc⟩, hs)).1.symm k).1 = i) =
      Finset.univ.filter fun k ↦ c k = i := rfl
  refine (orderIsoOfFin_symm_eq hSeq (by rw [hSeq]; exact hc i) (hc i) ⟨_, _⟩
    (Finset.orderIsoOfFin (Finset.univ.filter fun k ↦ c k = i) (hc i) ((hs i).toEquiv v))
    rfl).trans ?_
  exact (Finset.orderIsoOfFin _ (hc i)).symm_apply_apply (hs i v)

private def subtreeHistoriesEquiv (cs : Fin r → PlanarLabeledTree r α) :
    SubtreeHistories cs ≃
      FiberPartition (fun i ↦ (cs i).internalCount) × (∀ i : Fin r, LabeledHistory (cs i)) where
  toFun := subtreeHistoriesToFun cs
  invFun := subtreeHistoriesInvFun cs
  left_inv x := by
    rcases x with ⟨g, hg⟩; apply Subtype.ext; apply Equiv.ext; rintro ⟨i, v⟩
    dsimp only [subtreeHistoriesToFun, subtreeHistoriesInvFun]
    exact congrArg Subtype.val ((Finset.orderIsoOfFin (Finset.univ.filter fun k ↦ (g.symm k).1 = i)
      ((subtreeHistoriesToFun cs ⟨g, hg⟩).1.2 i)).apply_symm_apply
      ⟨g ⟨i, v⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩)
  right_inv y := by
    rcases y with ⟨⟨c, hc⟩, hs⟩
    exact Prod.ext (Subtype.ext rfl) (funext fun i ↦ LabeledHistory.ext fun v ↦
      subtree_right_inv_aux cs c hc hs i v)

private theorem card_fiberPartition_zero (w : Fin 0 → ℕ) : Fintype.card (FiberPartition w) = 1 := by
  rw [Fintype.card_eq_one_iff]
  exact ⟨⟨fun k ↦ Fin.elim0 k, fun i ↦ Fin.elim0 i⟩,
    fun ⟨_, _⟩ ↦ Subtype.ext (funext fun k ↦ Fin.elim0 k)⟩

private theorem orderIsoOfFin_val_eq_of_eq {γ : Type*} [LinearOrder γ]
    {s t : Finset γ} {n : ℕ} (h : s = t) (hs : s.card = n) (ht : t.card = n) (m : Fin n) :
    (Finset.orderIsoOfFin s hs m).1 = (Finset.orderIsoOfFin t ht m).1 := by subst h; rfl

private theorem card_univ_sdiff_eq {W w0 W' : ℕ} (S₀ : Finset (Fin W))
    (hS₀ : S₀.card = w0) (hW : W = w0 + W') : (Finset.univ \ S₀).card = W' := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin, hS₀, hW,
    Nat.add_sub_cancel_left]

private def fiberSuccToFun (r : ℕ) (w : Fin (r + 1) → ℕ) (x : FiberPartition w) :
    Σ _S₀ : Finset.powersetCard (w 0) (Finset.univ : Finset (Fin (∑ i, w i))),
      FiberPartition (w ∘ Fin.succ) :=
  let c := x.1; let hc := x.2; let W := ∑ i, w i; let W' := ∑ j : Fin r, w j.succ
  let S₀ : Finset (Fin W) := Finset.univ.filter fun k ↦ c k = 0
  have hS₀ : S₀ ∈ Finset.powersetCard (w 0) Finset.univ :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc 0⟩
  have hS₀c : (Finset.univ \ S₀).card = W' := card_univ_sdiff_eq S₀ (hc 0) (Fin.sum_univ_succ w)
  let e : Fin W' ≃o ↥(Finset.univ \ S₀) := Finset.orderIsoOfFin (Finset.univ \ S₀) hS₀c
  let c' : Fin W' → Fin r := fun m ↦ (c (e m).1).pred (fun h0 ↦
    (Finset.mem_sdiff.mp (e m).2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩))
  have hc' : ∀ j : Fin r, (Finset.univ.filter fun m ↦ c' m = j).card = w j.succ := fun j ↦ by
    have heq : {m : Fin W' // c' m = j} ≃ {k : Fin W // c k = j.succ} :=
      { toFun := fun ⟨m, hm⟩ ↦ ⟨(e m).1, by dsimp only [c'] at hm; rw [← hm, Fin.succ_pred]⟩
        invFun := fun ⟨k, hk⟩ ↦
          have hk0 : k ∈ Finset.univ \ S₀ :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [S₀, hk]⟩
          ⟨e.symm ⟨k, hk0⟩, by
            have h1 : (e (e.symm ⟨k, hk0⟩)).1 = k :=
              congrArg Subtype.val (e.apply_symm_apply ⟨k, hk0⟩)
            dsimp only [c']; generalize_proofs hp; simp only [h1] at hp ⊢; simp [hk]⟩
        left_inv := fun ⟨m, _⟩ ↦ Subtype.ext (by simp)
        right_inv := fun ⟨k, _⟩ ↦ Subtype.ext (by simp) }
    rw [← Fintype.card_subtype, Fintype.card_congr heq, Fintype.card_subtype]; exact hc j.succ
  ⟨⟨S₀, hS₀⟩, ⟨c', hc'⟩⟩

private def fiberSuccInvFun (r : ℕ) (w : Fin (r + 1) → ℕ)
    (y : Σ _S₀ : Finset.powersetCard (w 0) (Finset.univ : Finset (Fin (∑ i, w i))),
      FiberPartition (w ∘ Fin.succ)) : FiberPartition w :=
  let S₀ := y.1.1; let hS₀ := y.1.2; let c' := y.2.1; let hc' := y.2.2
  let W := ∑ i, w i; let W' := ∑ j : Fin r, w j.succ
  have hS₀card : S₀.card = w 0 := (Finset.mem_powersetCard.mp hS₀).2
  have hS₀c : (Finset.univ \ S₀).card = W' := card_univ_sdiff_eq S₀ hS₀card (Fin.sum_univ_succ w)
  let e : Fin W' ≃o ↥(Finset.univ \ S₀) := Finset.orderIsoOfFin (Finset.univ \ S₀) hS₀c
  let c : Fin W → Fin (r + 1) := fun k ↦
    if hk : k ∈ S₀ then 0
    else (c' (e.symm ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk⟩⟩)).succ
  have hc0 : (Finset.univ.filter fun k ↦ c k = 0).card = w 0 := by
    have hfilt : (Finset.univ.filter fun k ↦ c k = 0) = S₀ := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, c]
      split_ifs with hk <;> simp [hk, Fin.succ_ne_zero]
    rw [hfilt, hS₀card]
  have hcj : ∀ j : Fin r, (Finset.univ.filter fun k ↦ c k = j.succ).card = w j.succ := fun j ↦ by
    have heq : {k : Fin W // c k = j.succ} ≃ {m : Fin W' // c' m = j} :=
      { toFun := fun ⟨k, hk⟩ ↦
          have hk0 : k ∉ S₀ := fun hmem ↦ by
            have h1 := hk; simp only [c, dite_eq_left hmem] at h1
            exact Fin.succ_ne_zero j h1.symm
          ⟨e.symm ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk0⟩⟩, by
            simp only [c, dite_eq_right hk0, Fin.succ_inj] at hk; exact hk⟩
        invFun := fun ⟨m, hm⟩ ↦
          have hm0 : (e m).1 ∉ S₀ := (Finset.mem_sdiff.mp (e m).2).2
          have he : (⟨(e m).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hm0⟩⟩ :
              ↥(Finset.univ \ S₀)) = e m := Subtype.ext rfl
          ⟨(e m).1, by dsimp only [c]; rw [dite_eq_right hm0, he, e.symm_apply_apply, hm]⟩
        left_inv := fun ⟨k, _⟩ ↦ Subtype.ext (by simp)
        right_inv := fun ⟨m, _⟩ ↦ Subtype.ext (by simp) }
    rw [← Fintype.card_subtype, Fintype.card_congr heq, Fintype.card_subtype]; exact hc' j
  ⟨c, fun i ↦ Fin.cases hc0 hcj i⟩

private theorem fiberSucc_left_inv_aux (r : ℕ) (w : Fin (r + 1) → ℕ)
    (c : Fin (∑ i, w i) → Fin (r + 1))
    (hc : ∀ i, (Finset.univ.filter fun k ↦ c k = i).card = w i) (k : Fin (∑ i, w i)) :
    (fiberSuccInvFun r w (fiberSuccToFun r w ⟨c, hc⟩)).1 k = c k := by
  dsimp only [fiberSuccToFun, fiberSuccInvFun]
  split_ifs with hk
  · exact (Finset.mem_filter.mp hk).2.symm
  · rw [Fin.succ_pred]
    exact congrArg (fun x : ↥(Finset.univ \ Finset.univ.filter fun k ↦ c k = 0) ↦ c x.1)
      ((Finset.orderIsoOfFin _ _).apply_symm_apply _)

private theorem fiberSucc_right_inv_aux (r : ℕ) (w : Fin (r + 1) → ℕ)
    (S₀ : Finset.powersetCard (w 0) (Finset.univ : Finset (Fin (∑ i, w i))))
    (c' : FiberPartition (w ∘ Fin.succ))
    (hS₀eq : (fiberSuccToFun r w (fiberSuccInvFun r w ⟨S₀, c'⟩)).1.1 = S₀.1)
    (m : Fin (∑ j : Fin r, w j.succ)) :
    (fiberSuccToFun r w (fiberSuccInvFun r w ⟨S₀, c'⟩)).2.1 m = c'.1 m := by
  have hS₀card : S₀.1.card = w 0 := (Finset.mem_powersetCard.mp S₀.2).2
  have hc2 := card_univ_sdiff_eq S₀.1 hS₀card (Fin.sum_univ_succ w)
  have hc1 : (Finset.univ \ (fiberSuccToFun r w (fiberSuccInvFun r w ⟨S₀, c'⟩)).1.1).card =
      ∑ j : Fin r, w j.succ := by rw [hS₀eq]; exact hc2
  have hval := orderIsoOfFin_val_eq_of_eq (congrArg (fun x ↦ Finset.univ \ x) hS₀eq) hc1 hc2 m
  dsimp only [fiberSuccToFun]; apply Fin.ext; rw [Fin.val_pred]; erw [hval]
  dsimp only [fiberSuccInvFun]
  set e := Finset.orderIsoOfFin (Finset.univ \ S₀.1) hc2
  have hm0 : (e m).1 ∉ S₀.1 := (Finset.mem_sdiff.mp (e m).2).2
  have he : (⟨(e m).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hm0⟩⟩ :
      ↥(Finset.univ \ S₀.1)) = e m := Subtype.ext rfl
  have hc_eq : (if hk : (e m).1 ∈ S₀.1 then (0 : Fin (r + 1)) else
      (c'.1 (e.symm ⟨(e m).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk⟩⟩)).succ) =
      (c'.1 m).succ := by
    rw [dite_eq_right hm0, he, e.symm_apply_apply]
  rw [hc_eq, Fin.val_succ, Nat.add_sub_cancel]

private def fiberPartitionSuccEquiv (r : ℕ) (w : Fin (r + 1) → ℕ) :
    FiberPartition w ≃
      Σ _S₀ : Finset.powersetCard (w 0) (Finset.univ : Finset (Fin (∑ i, w i))),
        FiberPartition (w ∘ Fin.succ) where
  toFun := fiberSuccToFun r w
  invFun := fiberSuccInvFun r w
  left_inv x := by
    rcases x with ⟨c, hc⟩; exact Subtype.ext (funext (fiberSucc_left_inv_aux r w c hc))
  right_inv y := by
    rcases y with ⟨S₀, c'⟩
    have hS₀eq : (fiberSuccToFun r w (fiberSuccInvFun r w ⟨S₀, c'⟩)).1.1 = S₀.1 := by
      ext k
      simp only [fiberSuccToFun, fiberSuccInvFun, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with hk <;> simp [hk, Fin.succ_ne_zero]
    exact Sigma.ext (Subtype.ext hS₀eq)
      (heq_of_eq (Subtype.ext (funext (fiberSucc_right_inv_aux r w S₀ c' hS₀eq))))

private theorem multinomial_univ_succ (r : ℕ) (w : Fin (r + 1) → ℕ) :
    Nat.multinomial Finset.univ w =
      (w 0 + ∑ j : Fin r, w j.succ).choose (w 0) * Nat.multinomial Finset.univ (w ∘ Fin.succ) := by
  rw [Fin.univ_succ, Nat.multinomial_cons]; simp [Nat.multinomial]

private theorem card_fiberPartition_eq_multinomial (r : ℕ) (w : Fin r → ℕ) :
    Fintype.card (FiberPartition w) = Nat.multinomial Finset.univ w := by
  induction r with
  | zero => rw [card_fiberPartition_zero]; simp [Nat.multinomial]
  | succ r ih =>
    rw [Fintype.card_congr (fiberPartitionSuccEquiv r w), Fintype.card_sigma,
      Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, ih (w ∘ Fin.succ), multinomial_univ_succ,
      Fin.sum_univ_succ]

/-- Recursive multinomial formula for the number of labeled histories of a planar labeled
$r$-furcating tree. -/
theorem numLabeledHistories_node (cs : Fin r → PlanarLabeledTree r α) :
    (PlanarLabeledTree.node cs).numLabeledHistories =
      Nat.multinomial Finset.univ (fun i ↦ (cs i).internalCount) *
        ∏ i, (cs i).numLabeledHistories := by
  rw [numLabeledHistories,
    Fintype.card_congr ((labeledHistoryNodeEquivSubtree cs).trans (subtreeHistoriesEquiv cs)),
    Fintype.card_prod, card_fiberPartition_eq_multinomial, Fintype.card_pi]; rfl
end PlanarLabeledTree

namespace SameTopology
variable {r : ℕ} {α : Type*}

/-- `SameTopology` preserves the number of labeled histories. -/
theorem numLabeledHistories_eq {t₁ t₂ : PlanarLabeledTree r α} (h : SameTopology t₁ t₂) :
    t₁.numLabeledHistories = t₂.numLabeledHistories := by
  induction h with
  | leaf _ => rfl
  | @node cs₁ cs₂ σ hcs ih =>
    rw [PlanarLabeledTree.numLabeledHistories_node, PlanarLabeledTree.numLabeledHistories_node]
    congr 1
    · simp only [Nat.multinomial]
      have hsum : (∑ i : Fin r, (cs₁ i).internalCount) = ∑ j : Fin r, (cs₂ j).internalCount :=
        (Finset.sum_congr rfl fun i _ ↦ (hcs i).internalCount_eq).trans
          (Equiv.sum_comp σ fun j ↦ (cs₂ j).internalCount)
      have hprod : (∏ i : Fin r, (cs₁ i).internalCount !) =
          ∏ j : Fin r, (cs₂ j).internalCount ! :=
        (Finset.prod_congr rfl fun i _ ↦ congrArg Nat.factorial (hcs i).internalCount_eq).trans
          (Equiv.prod_comp σ fun j ↦ (cs₂ j).internalCount !)
      rw [hsum, hprod]
    · exact (Finset.prod_congr rfl fun i _ ↦ ih i).trans
        (Equiv.prod_comp σ fun j ↦ (cs₂ j).numLabeledHistories)
end SameTopology

/-! ### 3. Unlabeled & Labeled Topology Histories, Proposition 2, and Log-Sum Equivalence -/

namespace UnlabeledTopology
variable {r : ℕ}

/-- Number of labeled histories $N(U)$ of an unlabeled $r$-furcating topology (well-defined
across all planar representatives and all leaf labelings). -/
noncomputable def numLabeledHistories : UnlabeledTopology r → ℕ :=
  Quotient.lift PlanarLabeledTree.numLabeledHistories (fun _ _ h ↦ h.numLabeledHistories_eq)

@[simp, grind =] theorem numLabeledHistories_mk (t : PlanarTree r) :
    UnlabeledTopology.numLabeledHistories (Quotient.mk (sameTopologySetoid r Unit) t) =
      t.numLabeledHistories := rfl
@[simp, grind =] theorem numLabeledHistories_leaf :
    (leaf : UnlabeledTopology r).numLabeledHistories = 1 :=
  PlanarLabeledTree.numLabeledHistories_leaf ()

/-- Recursive multinomial formula for the number of labeled histories of an internal node
topology. -/
theorem numLabeledHistories_node (cs : Fin r → UnlabeledTopology r) :
    (node cs).numLabeledHistories =
      Nat.multinomial Finset.univ (fun i ↦ (cs i).internalCount) *
        ∏ i, (cs i).numLabeledHistories := by
  obtain ⟨ts, hts⟩ := exists_rep_fn cs
  have hcs : cs = fun i ↦ Quotient.mk (sameTopologySetoid r Unit) (ts i) := funext hts
  rw [hcs, node_mk, numLabeledHistories_mk, PlanarLabeledTree.numLabeledHistories_node]; rfl

/-- Leaf-count form of the recursive multinomial formula for $r \ge 2$. -/
theorem numLabeledHistories_node_eq_multinomial_leafCount (hr : 2 ≤ r)
    (cs : Fin r → UnlabeledTopology r) :
    (node cs).numLabeledHistories =
      Nat.multinomial Finset.univ (fun i ↦ ((cs i).leafCount - 1) / (r - 1)) *
        ∏ i, (cs i).numLabeledHistories := by
  rw [numLabeledHistories_node]; congr 1
  refine Nat.multinomial_congr fun i _ ↦ ?_
  rw [(cs i).leafCount_eq_internalCount_mul_add_one (by omega), Nat.add_sub_cancel,
    Nat.mul_div_cancel _ (by omega)]

private theorem list_multinomial_ofFn {n : ℕ} (f : Fin n → ℕ) :
    (List.ofFn f).multinomial = Nat.multinomial Finset.univ f := by
  induction n with
  | zero => simp [List.multinomial, Finsupp.multinomial]
  | succ _ ih =>
    rw [List.ofFn_succ, List.multinomial_cons, ih (fun j ↦ f j.succ),
      PlanarLabeledTree.multinomial_univ_succ, list_sum_ofFn]; rfl

@[simp] theorem numLabeledHistories_ofChildList (cs : List (UnlabeledTopology r))
    (h : cs.length = r) :
    (ofChildList cs h).numLabeledHistories =
      (cs.map internalCount).multinomial * (cs.map numLabeledHistories).prod := by
  rw [ofChildList_def, numLabeledHistories_node]
  have hmult :
      Nat.multinomial Finset.univ (fun i : Fin r ↦ (cs[i.1]'(by omega)).internalCount) =
        (cs.map internalCount).multinomial := by
    have hsum : (∑ i : Fin r, (cs[i.1]'(by omega)).internalCount) =
        ∑ j : Fin cs.length, cs[j.1].internalCount := by
      simpa using Equiv.sum_comp (finCongr h.symm)
        (fun j : Fin cs.length ↦ cs[j.1].internalCount)
    have hprod : (∏ i : Fin r, ((cs[i.1]'(by omega)).internalCount)!) =
        ∏ j : Fin cs.length, (cs[j.1].internalCount)! := by
      simpa using Equiv.prod_comp (finCongr h.symm)
        (fun j : Fin cs.length ↦ (cs[j.1].internalCount)!)
    rw [list_map_eq_ofFn, list_multinomial_ofFn, Nat.multinomial, Nat.multinomial, hsum, hprod]
  have hprod : (∏ i : Fin r, (cs[i.1]'(by omega)).numLabeledHistories) =
      (cs.map numLabeledHistories).prod := by
    have hp : (∏ i : Fin r, (cs[i.1]'(by omega)).numLabeledHistories) =
        ∏ j : Fin cs.length, cs[j.1].numLabeledHistories := by
      simpa using Equiv.prod_comp (finCongr h.symm)
        (fun j : Fin cs.length ↦ cs[j.1].numLabeledHistories)
    rw [hp, list_map_eq_ofFn, list_prod_ofFn]
  rw [hmult, hprod]

/-- Exact natural-number product form of Proposition 2: for $r \ge 2$,
$N(U) \prod_{v \in V^0(U)} \frac{m(v) - 1}{r - 1} = w(U)!$. -/
theorem numLabeledHistories_mul_prod_eq_factorial (hr : 2 ≤ r) (U : UnlabeledTopology r) :
    U.numLabeledHistories *
      (U.internalLeafCounts.map fun m ↦ (m - 1) / (r - 1)).prod = U.internalCount ! := by
  induction U using UnlabeledTopology.ind with
  | leaf => simp
  | node cs ih =>
    rw [numLabeledHistories_node, internalLeafCounts_node, Multiset.map_cons,
      Multiset.prod_cons, PlanarLabeledTree.multiset_map_finset_sum,
      multiset_prod_finset_sum, internalCount_node]
    have hroot : ((node cs).leafCount - 1) / (r - 1) = (∑ i, (cs i).internalCount) + 1 := by
      rw [(node cs).leafCount_eq_internalCount_mul_add_one (by omega), Nat.add_sub_cancel,
        Nat.mul_div_cancel _ (by omega), internalCount_node]
    rw [hroot]
    have hprod :
        (∏ i, (cs i).numLabeledHistories) *
          (∏ i, ((cs i).internalLeafCounts.map fun m ↦ (m - 1) / (r - 1)).prod) =
        ∏ i, ((cs i).numLabeledHistories *
          ((cs i).internalLeafCounts.map fun m ↦ (m - 1) / (r - 1)).prod) :=
      Finset.prod_mul_distrib.symm
    have hprod_ih :
        (∏ i : Fin r, ((cs i).numLabeledHistories *
          ((cs i).internalLeafCounts.map fun m ↦ (m - 1) / (r - 1)).prod)) =
        ∏ i : Fin r, (cs i).internalCount ! := Finset.prod_congr rfl fun i _ ↦ ih i
    calc (Nat.multinomial Finset.univ (fun i ↦ (cs i).internalCount) *
            ∏ i, (cs i).numLabeledHistories) *
          (((∑ i, (cs i).internalCount) + 1) *
            ∏ i, ((cs i).internalLeafCounts.map fun m ↦ (m - 1) / (r - 1)).prod)
        = ((∑ i, (cs i).internalCount) + 1) *
            (((∏ i, (cs i).numLabeledHistories) *
              (∏ i, ((cs i).internalLeafCounts.map fun m ↦ (m - 1) / (r - 1)).prod)) *
              Nat.multinomial Finset.univ (fun i ↦ (cs i).internalCount)) := by ring
      _ = ((∑ i, (cs i).internalCount) + 1) * (∑ i, (cs i).internalCount)! := by
        rw [hprod, hprod_ih, Nat.multinomial_spec]
      _ = ((∑ i, (cs i).internalCount) + 1)! := (Nat.factorial_succ _).symm

theorem numLabeledHistories_mul_prod_eq_leafCount_factorial (hr : 2 ≤ r)
    (U : UnlabeledTopology r) :
    U.numLabeledHistories *
      (U.internalLeafCounts.map fun m ↦ (m - 1) / (r - 1)).prod =
        ((U.leafCount - 1) / (r - 1))! := by
  rw [U.leafCount_eq_internalCount_mul_add_one (by omega), Nat.add_sub_cancel,
    Nat.mul_div_cancel _ (by omega)]
  exact numLabeledHistories_mul_prod_eq_factorial hr U

private theorem multiset_prod_nat_cast {M : Multiset ℕ} :
    ((M.map fun m : ℕ ↦ (m : ℝ)).prod) = (M.prod : ℝ) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, Nat.cast_mul, ih]

private theorem cast_div_sub_one_eq {r m : ℕ} (hr : 2 ≤ r) (hm1 : 1 ≤ m)
    (hdvd : (r - 1) ∣ (m - 1)) :
    (((m - 1) / (r - 1) : ℕ) : ℝ) = ((m : ℝ) - 1) / ((r : ℝ) - 1) := by
  have hr1 : (r : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ r := Nat.cast_le.mpr hr; linarith
  have hmul : ((r - 1 : ℕ) : ℝ) * (((m - 1) / (r - 1) : ℕ) : ℝ) = ((m - 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' hdvd
  rw [Nat.cast_sub hm1, Nat.cast_sub (by omega), Nat.cast_one] at hmul
  exact (eq_div_iff_mul_eq hr1).mpr (by rw [mul_comm]; exact hmul)

/-- Explicit closed-form formula for the number of labeled histories (Proposition 2): for $r \ge 2$
and an unlabeled $r$-furcating topology $U$ with $n = |U|$ leaves,
$$N(U) = \frac{\left(\frac{n - 1}{r - 1}\right)!}{\prod_{v \in V^0(U)} \frac{m(v) - 1}{r - 1}}.$$ -/
theorem prop_explicit_num_LH (hr : 2 ≤ r) (U : UnlabeledTopology r) :
    (U.numLabeledHistories : ℝ) =
      (((U.leafCount - 1) / (r - 1))! : ℝ) /
        ((U.internalLeafCounts.map
          fun m : ℕ ↦ (((m : ℝ) - 1) / ((r : ℝ) - 1))).prod) := by
  have hcast_eq :
      (U.internalLeafCounts.map fun m : ℕ ↦ (((m : ℝ) - 1) / ((r : ℝ) - 1))).prod =
        ((U.internalLeafCounts.map fun m ↦ (m - 1) / (r - 1)).prod : ℝ) := by
    rw [← multiset_prod_nat_cast (M := U.internalLeafCounts.map fun m ↦ (m - 1) / (r - 1)),
      Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun m hm ↦ ?_)
    obtain ⟨hm1, hdvd⟩ := dvd_sub_one_of_mem_internalLeafCounts (by omega) hm
    exact (cast_div_sub_one_eq hr hm1 hdvd).symm
  have hpos : 0 < (U.internalLeafCounts.map fun m ↦ (m - 1) / (r - 1)).prod := by
    refine Multiset.prod_pos fun q hq ↦ ?_
    rw [Multiset.mem_map] at hq; rcases hq with ⟨m, hm, rfl⟩
    have hmr : r ≤ m := mem_internalLeafCounts_ge hm; exact Nat.div_pos (by omega) (by omega)
  rw [hcast_eq]
  refine eq_div_of_mul_eq (Nat.cast_ne_zero.mpr hpos.ne') ?_
  exact_mod_cast numLabeledHistories_mul_prod_eq_leafCount_factorial hr U

private noncomputable def prodSubOne (U : UnlabeledTopology r) : ℝ :=
  (U.internalLeafCounts.map fun m : ℕ ↦ (m : ℝ) - 1).prod

private theorem prodSubOne_pos (hr : 2 ≤ r) (U : UnlabeledTopology r) : 0 < prodSubOne U := by
  refine Multiset.prod_pos fun x hx ↦ ?_
  rw [Multiset.mem_map] at hx; rcases hx with ⟨m, hm, rfl⟩
  have hmr : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (hr.trans (mem_internalLeafCounts_ge hm))
  linarith

private theorem log_multiset_prod {M : Multiset ℝ} (hpos : ∀ x ∈ M, 0 < x) :
    Real.log M.prod = (M.map Real.log).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    have ha : 0 < a := hpos a (Multiset.mem_cons_self _ _)
    have hM : ∀ x ∈ M, 0 < x := fun x hx ↦ hpos x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.prod_cons, Real.log_mul ha.ne' (Multiset.prod_pos hM).ne',
      Multiset.map_cons, Multiset.sum_cons, ih hM]

private theorem log_prodSubOne_eq (hr : 2 ≤ r) (U : UnlabeledTopology r) :
    Real.log (prodSubOne U) = U.sumLogSubOne := by
  rw [prodSubOne, log_multiset_prod, Multiset.map_map, sumLogSubOne_def]
  · rfl
  · intro x hx; rw [Multiset.mem_map] at hx; rcases hx with ⟨m, hm, rfl⟩
    have hmr : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (hr.trans (mem_internalLeafCounts_ge hm))
    linarith

private theorem multiset_prod_mul_const {M : Multiset ℕ} (f : ℕ → ℝ) (c : ℝ) :
    (M.map fun m ↦ f m * c).prod = (M.map f).prod * c ^ M.card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.map_cons, Multiset.prod_cons,
      Multiset.card_cons, pow_succ']
    ring

private theorem prodSubOne_eq (hr : 2 ≤ r) (U : UnlabeledTopology r) :
    prodSubOne U =
      ((U.internalLeafCounts.map fun m ↦ (m - 1) / (r - 1)).prod : ℝ) *
        ((r : ℝ) - 1) ^ U.internalCount := by
  rw [← U.card_internalLeafCounts, ← multiset_prod_nat_cast,
    ← Multiset.card_map (fun m ↦ (m - 1) / (r - 1)) U.internalLeafCounts,
    ← multiset_prod_mul_const, Multiset.map_map, prodSubOne]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun m hm ↦ ?_)
  obtain ⟨hm1, hdvd⟩ := dvd_sub_one_of_mem_internalLeafCounts (by omega) hm
  have hr1 : (r : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ r := Nat.cast_le.mpr hr; linarith
  rw [Function.comp_apply, cast_div_sub_one_eq hr hm1 hdvd, div_mul_cancel₀ _ hr1]

/-- Log-sum minimization equivalence: for $r \ge 2$ and two unlabeled topologies $U_1, U_2$
with the same number of leaves, $N(U_1) \le N(U_2)$ if and only if
$\sum_{v \in V^0(U_2)} \log(m(v) - 1) \le \sum_{v \in V^0(U_1)} \log(m(v) - 1)$. -/
theorem numLabeledHistories_le_iff_sumLogSubOne_ge (hr : 2 ≤ r)
    {U₁ U₂ : UnlabeledTopology r} (hn : U₁.leafCount = U₂.leafCount) :
    U₁.numLabeledHistories ≤ U₂.numLabeledHistories ↔ U₂.sumLogSubOne ≤ U₁.sumLogSubOne := by
  have hw : U₁.internalCount = U₂.internalCount := by
    have h1 := U₁.leafCount_eq_internalCount_mul_add_one (by omega)
    have h2 := U₂.leafCount_eq_internalCount_mul_add_one (by omega)
    have hr1 : 0 < r - 1 := by omega
    rw [hn, h2] at h1; exact (Nat.eq_of_mul_eq_mul_right hr1 (Nat.add_right_cancel h1)).symm
  let D₁ := (U₁.internalLeafCounts.map fun m ↦ (m - 1) / (r - 1)).prod
  let D₂ := (U₂.internalLeafCounts.map fun m ↦ (m - 1) / (r - 1)).prod
  have hfac₁ : U₁.numLabeledHistories * D₁ = U₁.internalCount ! :=
    numLabeledHistories_mul_prod_eq_factorial hr U₁
  have hfac₂ : U₂.numLabeledHistories * D₂ = U₁.internalCount ! := by
    rw [hw]; exact numLabeledHistories_mul_prod_eq_factorial hr U₂
  have hN₁ : 0 < U₁.numLabeledHistories := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, zero_mul] at hfac₁; exact Nat.factorial_ne_zero _ hfac₁.symm
  have hD₂ : 0 < D₂ := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, mul_zero] at hfac₂; exact Nat.factorial_ne_zero _ hfac₂.symm
  have hnat : U₁.numLabeledHistories ≤ U₂.numLabeledHistories ↔ D₂ ≤ D₁ :=
    ⟨fun hle ↦ Nat.le_of_mul_le_mul_left (calc
      U₁.numLabeledHistories * D₂ ≤ U₂.numLabeledHistories * D₂ := Nat.mul_le_mul_right D₂ hle
      _ = U₁.internalCount ! := hfac₂
      _ = U₁.numLabeledHistories * D₁ := hfac₁.symm) hN₁,
    fun hle ↦ Nat.le_of_mul_le_mul_right (calc
      U₁.numLabeledHistories * D₂ ≤ U₁.numLabeledHistories * D₁ :=
        Nat.mul_le_mul_left U₁.numLabeledHistories hle
      _ = U₁.internalCount ! := hfac₁
      _ = U₂.numLabeledHistories * D₂ := hfac₂.symm) hD₂⟩
  have hr1 : 0 < ((r : ℝ) - 1) ^ U₁.internalCount := by
    have : (1 : ℝ) ≤ (r : ℝ) - 1 := by have : (2 : ℝ) ≤ r := Nat.cast_le.mpr hr; linarith
    positivity
  have hreal : D₂ ≤ D₁ ↔ prodSubOne U₂ ≤ prodSubOne U₁ := by
    dsimp only [D₁, D₂]; rw [prodSubOne_eq hr U₂, prodSubOne_eq hr U₁, ← hw]
    exact Nat.cast_le.symm.trans (mul_le_mul_iff_left₀ hr1).symm
  rw [hnat, hreal, ← log_prodSubOne_eq hr U₂, ← log_prodSubOne_eq hr U₁]
  exact (Real.log_le_log_iff (prodSubOne_pos hr U₂) (prodSubOne_pos hr U₁)).symm

/-- Strict log-sum minimization equivalence: for $r \ge 2$ and two unlabeled topologies $U_1, U_2$
with the same number of leaves, $N(U_1) < N(U_2)$ if and only if
$\sum_{v \in V^0(U_2)} \log(m(v) - 1) < \sum_{v \in V^0(U_1)} \log(m(v) - 1)$. -/
theorem numLabeledHistories_lt_iff_sumLogSubOne_gt (hr : 2 ≤ r)
    {U₁ U₂ : UnlabeledTopology r} (hn : U₁.leafCount = U₂.leafCount) :
    U₁.numLabeledHistories < U₂.numLabeledHistories ↔ U₂.sumLogSubOne < U₁.sumLogSubOne := by
  have hle1 := numLabeledHistories_le_iff_sumLogSubOne_ge hr hn
  have hle2 := numLabeledHistories_le_iff_sumLogSubOne_ge hr hn.symm
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, hle1, hle2]
end UnlabeledTopology

namespace LabeledTopology
variable {r : ℕ} {α : Type*}

/-- Number of labeled histories $N(T)$ of a leaf-labeled $r$-furcating topology. -/
noncomputable def numLabeledHistories : LabeledTopology r α → ℕ :=
  Quotient.lift (fun t ↦ t.1.numLabeledHistories) (fun _ _ h ↦ h.numLabeledHistories_eq)

/-- Every leaf-labeled topology has the exact same number of labeled histories as its underlying
unlabeled topology. -/
@[simp] theorem numLabeledHistories_eq_shape (L : LabeledTopology r α) :
    L.numLabeledHistories = L.shape.numLabeledHistories :=
  Quotient.inductionOn L fun t ↦ t.1.numLabeledHistories_shape.symm

theorem numLabeledHistories_eq_of_shape_eq {β : Type*}
    {L₁ : LabeledTopology r α} {L₂ : LabeledTopology r β} (h : L₁.shape = L₂.shape) :
    L₁.numLabeledHistories = L₂.numLabeledHistories := by
  rw [L₁.numLabeledHistories_eq_shape, L₂.numLabeledHistories_eq_shape, h]

theorem numLabeledHistories_mul_prod_eq_factorial (hr : 2 ≤ r) (L : LabeledTopology r α) :
    L.numLabeledHistories *
      (L.shape.internalLeafCounts.map fun m ↦ (m - 1) / (r - 1)).prod = L.internalCount ! := by
  rw [L.numLabeledHistories_eq_shape, ← L.internalCount_shape]
  exact L.shape.numLabeledHistories_mul_prod_eq_factorial hr

theorem prop_explicit_num_LH (hr : 2 ≤ r) (L : LabeledTopology r α) :
    (L.numLabeledHistories : ℝ) =
      (((L.leafCount - 1) / (r - 1))! : ℝ) /
        ((L.shape.internalLeafCounts.map
          fun m : ℕ ↦ (((m : ℝ) - 1) / ((r : ℝ) - 1))).prod) := by
  rw [L.numLabeledHistories_eq_shape, ← L.leafCount_shape]; exact L.shape.prop_explicit_num_LH hr
end LabeledTopology

/-! ### 4. Concrete Witnesses on $r = 2$ and $r = 3$ -/

section Witnesses

/-- Binary subtree join $T_1 \oplus T_2$ for $r = 2$. -/
def binJoin (T₁ T₂ : UnlabeledTopology 2) : UnlabeledTopology 2 :=
  UnlabeledTopology.ofChildList [T₁, T₂] rfl

theorem binJoin_def (T₁ T₂ : UnlabeledTopology 2) :
    binJoin T₁ T₂ = UnlabeledTopology.ofChildList [T₁, T₂] rfl := rfl

private theorem numLabeledHistories_binJoin (T₁ T₂ : UnlabeledTopology 2) :
    (binJoin T₁ T₂).numLabeledHistories =
      (T₁.internalCount + T₂.internalCount).choose T₁.internalCount *
        T₁.numLabeledHistories * T₂.numLabeledHistories := by
  rw [binJoin, UnlabeledTopology.numLabeledHistories_ofChildList]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    List.multinomial_cons]
  have h0 : ([].multinomial : ℕ) = 1 := rfl
  simp [h0, mul_assoc]

/-- Maximally probable bifurcating unlabeled topology on `1` leaf. -/
def binU1 : UnlabeledTopology 2 := UnlabeledTopology.leaf
theorem binU1_def : binU1 = UnlabeledTopology.leaf := rfl
/-- Maximally probable bifurcating unlabeled topology on `2` leaves. -/
def binU2 : UnlabeledTopology 2 := binJoin binU1 binU1
theorem binU2_def : binU2 = binJoin binU1 binU1 := rfl
/-- Maximally probable bifurcating unlabeled topology on `3` leaves. -/
def binU3 : UnlabeledTopology 2 := binJoin binU1 binU2
theorem binU3_def : binU3 = binJoin binU1 binU2 := rfl
/-- Maximally probable bifurcating unlabeled topology on `4` leaves. -/
def binU4 : UnlabeledTopology 2 := binJoin binU2 binU2
theorem binU4_def : binU4 = binJoin binU2 binU2 := rfl

/-- Witness for $r = 2$: $N(U_2^* \oplus U_3^*) = 3$ on $n = 5$ leaves. -/
theorem witness_r2_U2_join_U3 : (binJoin binU2 binU3).numLabeledHistories = 3 := by
  have hc1 : binU1.internalCount = 0 := rfl
  have hc2 : binU2.internalCount = 1 := by simp [binU2, binJoin, hc1]
  have hc3 : binU3.internalCount = 2 := by simp [binU3, binJoin, hc1, hc2]
  have hn1 : binU1.numLabeledHistories = 1 := by simp [binU1]
  have hn2 : binU2.numLabeledHistories = 1 := by
    rw [binU2, numLabeledHistories_binJoin, hc1, hn1]; norm_num
  have hn3 : binU3.numLabeledHistories = 1 := by
    rw [binU3, numLabeledHistories_binJoin, hc1, hc2, hn1, hn2]; norm_num
  rw [numLabeledHistories_binJoin, hc2, hc3, hn2, hn3]; norm_num

/-- Witness for $r = 2$: $N(U_1^* \oplus U_4^*) = 2$ on $n = 5$ leaves. -/
theorem witness_r2_U1_join_U4 : (binJoin binU1 binU4).numLabeledHistories = 2 := by
  have hc1 : binU1.internalCount = 0 := rfl
  have hc2 : binU2.internalCount = 1 := by simp [binU2, binJoin, hc1]
  have hc4 : binU4.internalCount = 3 := by simp [binU4, binJoin, hc2]
  have hn1 : binU1.numLabeledHistories = 1 := by simp [binU1]
  have hn2 : binU2.numLabeledHistories = 1 := by
    rw [binU2, numLabeledHistories_binJoin, hc1, hn1]; norm_num
  have hn4 : binU4.numLabeledHistories = 2 := by
    rw [binU4, numLabeledHistories_binJoin, hc2, hn2]; norm_num
  rw [numLabeledHistories_binJoin, hc1, hc4, hn1, hn4]; norm_num

/-- Ternary subtree join $T_1 \oplus T_2 \oplus T_3$ for $r = 3$. -/
def triJoin (T₁ T₂ T₃ : UnlabeledTopology 3) : UnlabeledTopology 3 :=
  UnlabeledTopology.ofChildList [T₁, T₂, T₃] rfl

theorem triJoin_def (T₁ T₂ T₃ : UnlabeledTopology 3) :
    triJoin T₁ T₂ T₃ = UnlabeledTopology.ofChildList [T₁, T₂, T₃] rfl := rfl

private theorem numLabeledHistories_triJoin (T₁ T₂ T₃ : UnlabeledTopology 3) :
    (triJoin T₁ T₂ T₃).numLabeledHistories =
      Nat.multinomial Finset.univ ![T₁.internalCount, T₂.internalCount, T₃.internalCount] *
        T₁.numLabeledHistories * T₂.numLabeledHistories * T₃.numLabeledHistories := by
  rw [triJoin, UnlabeledTopology.ofChildList_def, UnlabeledTopology.numLabeledHistories_node]
  have hfn : (fun i : Fin 3 ↦ ([T₁, T₂, T₃][i.1]'i.2).internalCount) =
      ![T₁.internalCount, T₂.internalCount, T₃.internalCount] := by ext i; fin_cases i <;> rfl
  rw [hfn, Fin.prod_univ_three]
  change Nat.multinomial Finset.univ ![T₁.internalCount, T₂.internalCount, T₃.internalCount] *
      (T₁.numLabeledHistories * T₂.numLabeledHistories * T₃.numLabeledHistories) = _
  ring

/-- Maximally probable trifurcating unlabeled topology on `1` leaf. -/
def triU1 : UnlabeledTopology 3 := UnlabeledTopology.leaf
theorem triU1_def : triU1 = UnlabeledTopology.leaf := rfl
/-- Maximally probable trifurcating unlabeled topology on `3` leaves. -/
def triU3 : UnlabeledTopology 3 := triJoin triU1 triU1 triU1
theorem triU3_def : triU3 = triJoin triU1 triU1 triU1 := rfl
/-- Maximally probable trifurcating unlabeled topology on `5` leaves. -/
def triU5 : UnlabeledTopology 3 := triJoin triU1 triU1 triU3
theorem triU5_def : triU5 = triJoin triU1 triU1 triU3 := rfl
/-- Maximally probable trifurcating unlabeled topology on `7` leaves. -/
def triU7 : UnlabeledTopology 3 := triJoin triU1 triU3 triU3
theorem triU7_def : triU7 = triJoin triU1 triU3 triU3 := rfl

/-- Witness for $r = 3$: the fully symmetric trifurcating tree $U_3^* \oplus U_3^* \oplus U_3^*$
on $9$ leaves has $6$ labeled histories, while $U_1^* \oplus U_3^* \oplus U_5^*$ has $3$ and
$U_1^* \oplus U_1^* \oplus U_7^*$ has $2$. -/
theorem witness_r3_trees :
    (triJoin triU3 triU3 triU3).numLabeledHistories = 6 ∧
    (triJoin triU1 triU3 triU5).numLabeledHistories = 3 ∧
    (triJoin triU1 triU1 triU7).numLabeledHistories = 2 := by
  have hc1 : triU1.internalCount = 0 := rfl
  have hc3 : triU3.internalCount = 1 := by simp [triU3, triJoin, hc1]
  have hc5 : triU5.internalCount = 2 := by simp [triU5, triJoin, hc1, hc3]
  have hc7 : triU7.internalCount = 3 := by simp [triU7, triJoin, hc1, hc3]
  have hn1 : triU1.numLabeledHistories = 1 := by simp [triU1]
  have hn3 : triU3.numLabeledHistories = 1 := by
    rw [triU3, numLabeledHistories_triJoin, hc1, Nat.multinomial_univ_three, hn1]; norm_num
  have hn5 : triU5.numLabeledHistories = 1 := by
    rw [triU5, numLabeledHistories_triJoin, hc1, hc3, Nat.multinomial_univ_three, hn1, hn3]
    norm_num
  have hn7 : triU7.numLabeledHistories = 2 := by
    rw [triU7, numLabeledHistories_triJoin, hc1, hc3, Nat.multinomial_univ_three, hn1, hn3]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [numLabeledHistories_triJoin, hc3, Nat.multinomial_univ_three, hn3]; norm_num
  · rw [numLabeledHistories_triJoin, hc1, hc3, hc5, Nat.multinomial_univ_three, hn1, hn3, hn5]
    norm_num
  · rw [numLabeledHistories_triJoin, hc1, hc7, Nat.multinomial_univ_three, hn1, hn7]; norm_num
end Witnesses

end Papers.arxiv_2602_07426
