module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henry Ashley, Håvard Bakke Bjerkevik,
   Justin Curry, Riley Decker, Robert Green, "Counting Barcodes with the same Betti Curve",
   arXiv:2602.09011, https://arxiv.org/abs/2602.09011v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09011.TypeAQuivers
import Mathlib.Data.List.Count

/-!
# Barcode Decomposition and Dimension Fibers for Line Quivers

This module formalizes the barcode classification and dimension-fiber equivalences in
Sections 1.2 and 2.1 of *Counting Barcodes with the same Betti Curve* (`arXiv:2602.09011v1`),
proving under standard Lean axioms:

* Every pointwise finite-dimensional representation of `TauCeti.LineQuiver n` decomposes uniquely up
  to permutation as a biproduct `repOfBarcode k B` of interval representations
  (`nonempty_iso_repOfBarcode_iff`, `existsUnique_barcode_iso_of_isFinDim`,
  `skeletonFinDimLineQuiverEquivBarcode`);
* Dimension-vector fibers of isomorphism classes of representations of `TauCeti.LineQuiver n` and
  of finite-dimensional functors `Fin n ⥤ ModuleCat k` (`[n] → vect`) are equivalent to
  `BarcFiber β` (`skeletonFinDimLineQuiverFiberEquivBarcFiber`, `functorFinFiberEquivBarcFiber`),
  matching their cardinalities (`card_skeletonFinDimLineQuiverFiber_eq`, `card_functorFinFiber_eq`).

## Main declarations

* `Papers.arxiv_2602_09011.repOfBarcode`,
  `Papers.arxiv_2602_09011.isFinDim_repOfBarcode`, and
  `Papers.arxiv_2602_09011.dimVector_repOfBarcode`: the representation attached to a barcode.
* `Papers.arxiv_2602_09011.nonempty_iso_repOfBarcode_iff`,
  `Papers.arxiv_2602_09011.existsUnique_barcode_iso_of_isFinDim`, and
  `Papers.arxiv_2602_09011.skeletonFinDimLineQuiverEquivBarcode`: barcode classification of
  finite-dimensional representations of `LineQuiver n`.
* `Papers.arxiv_2602_09011.skeletonFinDimLineQuiverFiberEquivBarcFiber`,
  `Papers.arxiv_2602_09011.functorFinFiberEquivBarcFiber`,
  `Papers.arxiv_2602_09011.card_skeletonFinDimLineQuiverFiber_eq`, and
  `Papers.arxiv_2602_09011.card_functorFinFiber_eq`: dimension-fiber equivalences and counts.

## Source correspondence

`arxiv-version-v1.tex`:
* `\label{sec:problem_statement}`: functors $\mathbf{[n]} \to \mathbf{vect}$, dimension functions,
  and fibers over $\beta \in \mathbf{Betti}(n)$.
* `\label{sec_rep_theory}`: barcode decomposition via Theorem 2.1 (Krull–Schmidt) and Theorem 2.2
  (Gabriel's theorem for type $A_n$ quivers).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_09011

open CategoryTheory CategoryTheory.Limits TauCeti
open scoped BigOperators

universe u v w t

/-! ### Section 1.2 & Section 2.1: Barcode Decomposition and Dimension Fibers -/

section BarcodeDecomposition

private theorem dimVector_biproduct_fin {k : Type u} {Q : Type v} [Field k] [Quiver.{w} Q]
    {m : ℕ} (P : Fin m → QuiverRep.{u, v, w, t} k Q) (hP : ∀ i, IsFinDim k Q (P i)) :
    dimVector (⨁ P) = ∑ i : Fin m, dimVector (P i) := by
  induction m with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    refine dimVector_eq_zero_of_isZero ((Limits.IsZero.iff_id_eq_zero _).mpr ?_)
    exact biproduct.hom_ext' _ _ fun i ↦ Fin.elim0 i
  | succ m ih =>
    let tail : Fin m → QuiverRep.{u, v, w, t} k Q := fun i ↦ P i.succ
    have htail : ∀ i, IsFinDim k Q (tail i) := fun i ↦ hP i.succ
    have e : (⨁ P) ≅ P 0 ⊞ ⨁ tail :=
      { hom := biproduct.desc fun i ↦ Fin.cases biprod.inl
          (fun j ↦ biproduct.ι tail j ≫ biprod.inr) i
        inv := biprod.desc (biproduct.ι P 0)
          (biproduct.desc fun j ↦ biproduct.ι P j.succ)
        hom_inv_id := by
          refine biproduct.hom_ext' _ _ fun i ↦ ?_
          refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [tail]
        inv_hom_id := by
          refine biprod.hom_ext' _ _ ?_ (biproduct.hom_ext' _ _ fun j ↦ ?_) <;> simp [tail] }
    rw [dimVector_eq_of_iso e,
      dimVector_biprod _ _ (fun v ↦ isFinDim_iff.mp (hP 0) ((Paths.of Q).obj v))
        (fun v ↦ isFinDim_iff.mp (isFinDim_biproduct tail htail) ((Paths.of Q).obj v)),
      ih tail htail, Fin.sum_univ_succ]

private theorem card_filter_fin_list {α : Type*} (l : List α) (p : α → Bool) :
    (Finset.univ.filter fun i : Fin l.length ↦ p l[i]).card = (l.filter p).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [Finset.card_filter]
    dsimp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    simp only [Fin.getElem_fin] at ih ⊢
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
      ← Finset.card_filter, ih]
    by_cases ha : p a <;> simp [ha, Nat.add_comm]

private theorem card_eq_count_list {α : Type*} [DecidableEq α] (l : List α) (x : α) :
    Fintype.card {i : Fin l.length // l[i] = x} = l.count x := by
  rw [Fintype.card_subtype, List.count_eq_length_filter]
  have hfn : (fun y : α ↦ y == x) = (fun y : α ↦ decide (y = x)) :=
    funext fun y ↦ Bool.eq_iff_iff.mpr (beq_iff_eq.trans decide_eq_true_iff.symm)
  rw [hfn]
  exact card_filter_fin_list l (fun y ↦ decide (y = x))

/-- The finite-dimensional representation of `TauCeti.LineQuiver n` attached to a barcode
`B : Barcode n`, given as the biproduct of interval representations over the bars in `B`. -/
noncomputable def repOfBarcode (k : Type u) [Field k] {n : ℕ} (B : Barcode n) :
    QuiverRep.{u, 0, 0, u} k (LineQuiver n) :=
  ⨁ fun i : Fin B.toList.length ↦ intervalRepOfInterval k (B.toList[i])

theorem isFinDim_repOfBarcode (k : Type u) [Field k] {n : ℕ} (B : Barcode n) :
    IsFinDim k (LineQuiver n) (repOfBarcode k B) :=
  isFinDim_biproduct _ fun i ↦ isFinDim_intervalRepOfInterval k (B.toList[i])

theorem dimVector_repOfBarcode (k : Type u) [Field k] {n : ℕ} (B : Barcode n) (j : Fin n) :
    dimVector (repOfBarcode k B) (lineQuiverVertexEquiv n j) = bettiCurve B j := by
  rw [repOfBarcode, dimVector_biproduct_fin _ (fun i ↦ isFinDim_intervalRepOfInterval k _),
    Finset.sum_apply]
  simp_rw [dimVector_intervalRepOfInterval]
  rw [Finset.sum_boole, Nat.cast_id, bettiCurve_apply]
  have h1 : (Finset.univ.filter fun i : Fin B.toList.length ↦
      Interval.contains (B.toList[i]) j).card =
      (B.toList.filter (fun I ↦ decide (Interval.contains I j))).length := by
    simpa using card_filter_fin_list B.toList (fun I ↦ decide (Interval.contains I j))
  rw [h1, ← Multiset.coe_card, ← Multiset.filter_coe, Multiset.coe_toList]

/-- Two barcodes give isomorphic representations of `TauCeti.LineQuiver n` if and only if they
are equal as multisets of intervals. -/
theorem nonempty_iso_repOfBarcode_iff (k : Type u) [Field k] {n : ℕ} (B₁ B₂ : Barcode n) :
    Nonempty (repOfBarcode k B₁ ≅ repOfBarcode k B₂) ↔ B₁ = B₂ := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ h ▸ ⟨Iso.refl _⟩⟩
  ext I
  obtain ⟨σ, hσ⟩ := QuiverRep.exists_equiv_iso_of_iso_biproduct
    (isFinDim_repOfBarcode k B₁) (Iso.refl _) e
    (fun i ↦ indecomposable_intervalRepOfInterval k (B₁.toList[i]))
    (fun j ↦ indecomposable_intervalRepOfInterval k (B₂.toList[j]))
  have hmatch : ∀ i : Fin B₁.toList.length, B₁.toList[i] = B₂.toList[σ i] := fun i ↦ by
    have h := (LineQuiver.nonempty_intervalRep_iso_iff
      (intervalEndpointsOfInterval_le (B₁.toList[i]))
      (intervalEndpointsOfInterval_le (B₂.toList[σ i]))).mp (hσ i)
    exact intervalEndpointsOfInterval_injective (Prod.ext h.1 h.2)
  have heqCard : Fintype.card {i : Fin B₁.toList.length // B₁.toList[i] = I} =
      Fintype.card {j : Fin B₂.toList.length // B₂.toList[j] = I} :=
    Fintype.card_congr (Equiv.subtypeEquiv σ fun i ↦ by rw [hmatch i])
  rw [card_eq_count_list, card_eq_count_list, ← Multiset.coe_count, ← Multiset.coe_count,
    Multiset.coe_toList, Multiset.coe_toList] at heqCard
  exact heqCard

/-- Every pointwise finite-dimensional representation of `TauCeti.LineQuiver n` is isomorphic to
`repOfBarcode k B` for a unique barcode `B : Barcode n`. -/
theorem existsUnique_barcode_iso_of_isFinDim (k : Type u) [Field k] {n : ℕ}
    (M : QuiverRep.{u, 0, 0, u} k (LineQuiver n)) (hM : IsFinDim k (LineQuiver n) M) :
    ∃! B : Barcode n, Nonempty (M ≅ repOfBarcode k B) := by
  obtain ⟨m, P, hP, hPfd, ⟨eM⟩⟩ := exists_indecomposable_iso_biproduct_finDim M hM
  have hPind : ∀ i : Fin m, ∃ I : Interval n, Nonempty (P i ≅ intervalRepOfInterval k I) :=
    fun i ↦ by
      obtain ⟨a, b, hab, ⟨e⟩⟩ := exists_iso_intervalRep_of_indecomposable (P i) (hP i) (hPfd i)
      refine ⟨intervalOfEndpoints hab, ⟨e ≪≫ eqToIso ?_⟩⟩
      rw [intervalRepOfInterval_def, intervalEndpointsOfInterval_intervalOfEndpoints hab]
  choose I hI using hPind
  let B : Barcode n := Multiset.ofList (List.ofFn I)
  have hcard : ∀ x : Interval n,
      Fintype.card {j : Fin B.toList.length // B.toList[j] = x} =
        Fintype.card {i : Fin m // I i = x} := fun x ↦ by
    rw [card_eq_count_list, ← Multiset.coe_count, Multiset.coe_toList]
    have h1 : B.count x = Fintype.card {i : Fin (List.ofFn I).length // (List.ofFn I)[i] = x} :=
      (Multiset.coe_count x (List.ofFn I)).trans (card_eq_count_list (List.ofFn I) x).symm
    rw [h1]
    refine Fintype.card_congr (Equiv.subtypeEquiv (finCongr (List.length_ofFn)) fun j ↦ ?_)
    simp only [Fin.getElem_fin, List.getElem_ofFn]
    rfl
  let τ : Fin B.toList.length ≃ Fin m :=
    (Equiv.sigmaFiberEquiv (fun j : Fin B.toList.length ↦ B.toList[j])).symm.trans
      ((Equiv.sigmaCongrRight fun x ↦ Fintype.equivOfCardEq (hcard x)).trans
        (Equiv.sigmaFiberEquiv I))
  have hτ : ∀ j : Fin B.toList.length, B.toList[j] = I (τ j) := fun j ↦ by
    let z := (Equiv.sigmaCongrRight fun x ↦ Fintype.equivOfCardEq (hcard x))
      ((Equiv.sigmaFiberEquiv (fun j : Fin B.toList.length ↦ B.toList[j])).symm j)
    have hz1 : z.1 = B.toList[j] := rfl
    have hz2 : I ((Equiv.sigmaFiberEquiv I) z) = z.1 := z.2.property
    exact hz1.symm.trans hz2.symm
  have eBip : (⨁ P) ≅ repOfBarcode k B :=
    (biproduct.mapIso fun i ↦ (hI i).some) ≪≫
      (biproduct.reindex τ (fun i ↦ intervalRepOfInterval k (I i))).symm ≪≫
      eqToIso (by
        dsimp [repOfBarcode]
        congr 1
        funext j
        change intervalRepOfInterval k (I (τ j)) = intervalRepOfInterval k B.toList[j]
        rw [hτ j])
  refine ⟨B, ⟨eM ≪≫ eBip⟩, fun B' ⟨eB'⟩ ↦ ?_⟩
  exact ((nonempty_iso_repOfBarcode_iff k B B').mp ⟨(eM ≪≫ eBip).symm ≪≫ eB'⟩).symm

/-- Equivalence between isomorphism classes of pointwise finite-dimensional representations of
`TauCeti.LineQuiver n` and `Barcode n`. -/
noncomputable def skeletonFinDimLineQuiverEquivBarcode (k : Type u) [Field k] (n : ℕ) :
    Skeleton (ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} k (LineQuiver n))) ≃
      Barcode n where
  toFun X := Classical.choose
    (existsUnique_barcode_iso_of_isFinDim k ((fromSkeleton _).obj X).obj
      ((fromSkeleton _).obj X).property).exists
  invFun B := toSkeleton ⟨repOfBarcode k B, isFinDim_repOfBarcode k B⟩
  left_inv X := by
    let Pprop : ObjectProperty (QuiverRep.{u, 0, 0, u} k (LineQuiver n)) :=
      IsFinDim.{u, 0, 0, u} k (LineQuiver n)
    let B := Classical.choose
      (existsUnique_barcode_iso_of_isFinDim k ((fromSkeleton Pprop.FullSubcategory).obj X).obj
        ((fromSkeleton Pprop.FullSubcategory).obj X).property).exists
    have hB : Nonempty (((fromSkeleton Pprop.FullSubcategory).obj X).obj ≅ repOfBarcode k B) :=
      Classical.choose_spec
        (existsUnique_barcode_iso_of_isFinDim k ((fromSkeleton Pprop.FullSubcategory).obj X).obj
          ((fromSkeleton Pprop.FullSubcategory).obj X).property).exists
    have hcls : (toSkeleton (⟨repOfBarcode k B, isFinDim_repOfBarcode k B⟩ :
        Pprop.FullSubcategory)) =
        toSkeleton ((fromSkeleton Pprop.FullSubcategory).obj X) :=
      (ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso Pprop
        (isFinDim_repOfBarcode k B) ((fromSkeleton Pprop.FullSubcategory).obj X).property).mpr
        ⟨hB.some.symm⟩
    exact hcls.trans (toSkeleton_fromSkeleton_obj X)
  right_inv B := by
    let Pprop : ObjectProperty (QuiverRep.{u, 0, 0, u} k (LineQuiver n)) :=
      IsFinDim.{u, 0, 0, u} k (LineQuiver n)
    let X : Skeleton Pprop.FullSubcategory :=
      toSkeleton ⟨repOfBarcode k B, isFinDim_repOfBarcode k B⟩
    let B' := Classical.choose
      (existsUnique_barcode_iso_of_isFinDim k ((fromSkeleton Pprop.FullSubcategory).obj X).obj
        ((fromSkeleton Pprop.FullSubcategory).obj X).property).exists
    have hB' : Nonempty (((fromSkeleton Pprop.FullSubcategory).obj X).obj ≅ repOfBarcode k B') :=
      Classical.choose_spec
        (existsUnique_barcode_iso_of_isFinDim k ((fromSkeleton Pprop.FullSubcategory).obj X).obj
          ((fromSkeleton Pprop.FullSubcategory).obj X).property).exists
    have hX : ((fromSkeleton Pprop.FullSubcategory).obj X).obj ≅ repOfBarcode k B :=
      Pprop.ι.mapIso (fromSkeletonToSkeletonIso _)
    exact ((nonempty_iso_repOfBarcode_iff k B B').mp ⟨hX.symm ≪≫ hB'.some⟩).symm

/-- Equivalence between isomorphism classes of finite-dimensional representations of
`TauCeti.LineQuiver n` with dimension vector `β` and `BarcFiber β`. -/
noncomputable def skeletonFinDimLineQuiverFiberEquivBarcFiber (k : Type u) [Field k] {n : ℕ}
    (β : BettiCurve n) :
    {X : Skeleton (ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} k (LineQuiver n))) //
      (fun i : Fin n ↦ dimVector ((fromSkeleton _).obj X).obj (lineQuiverVertexEquiv n i)) = β} ≃
      BarcFiber β :=
  Equiv.subtypeEquiv (skeletonFinDimLineQuiverEquivBarcode k n) fun X ↦ by
    let Pprop : ObjectProperty (QuiverRep.{u, 0, 0, u} k (LineQuiver n)) :=
      IsFinDim.{u, 0, 0, u} k (LineQuiver n)
    let B := skeletonFinDimLineQuiverEquivBarcode k n X
    have hB : Nonempty (((fromSkeleton Pprop.FullSubcategory).obj X).obj ≅ repOfBarcode k B) :=
      Classical.choose_spec
        (existsUnique_barcode_iso_of_isFinDim k ((fromSkeleton Pprop.FullSubcategory).obj X).obj
          ((fromSkeleton Pprop.FullSubcategory).obj X).property).exists
    have hdim : (fun i : Fin n ↦
        dimVector ((fromSkeleton Pprop.FullSubcategory).obj X).obj (lineQuiverVertexEquiv n i)) =
        bettiCurve B := by
      funext i
      rw [dimVector_eq_of_iso hB.some, dimVector_repOfBarcode]
    rw [hdim]

private noncomputable def skeletonLineQuiverEquivSkeletonFunctorFin (k : Type u) [Field k] (n : ℕ) :
    Skeleton (ObjectProperty.FullSubcategory (IsFinDim.{u, 0, 0, u} k (LineQuiver n))) ≃
      Skeleton (ObjectProperty.FullSubcategory
        (fun F : Fin n ⥤ ModuleCat.{u} k ↦ ∀ i, FiniteDimensional k (F.obj i))) := by
  let P₁ : ObjectProperty (QuiverRep.{u, 0, 0, u} k (LineQuiver n)) :=
    IsFinDim.{u, 0, 0, u} k (LineQuiver n)
  let P₂ : ObjectProperty (Fin n ⥤ ModuleCat.{u} k) :=
    fun F ↦ ∀ i, FiniteDimensional k (F.obj i)
  let E := quiverRepLineQuiverEquivFunctorFin.{u, u} k n
  have h12 : ∀ M : QuiverRep.{u, 0, 0, u} k (LineQuiver n), P₁ M → P₂ (E.functor.obj M) :=
    fun M hM i ↦ isFinDim_iff.mp hM ((pathsLineQuiverEquivFin n).inverse.obj i)
  have h21 : ∀ F : Fin n ⥤ ModuleCat.{u} k, P₂ F → P₁ (E.inverse.obj F) :=
    fun F hF ↦ isFinDim_iff.mpr fun v ↦ hF ((pathsLineQuiverEquivFin n).functor.obj v)
  refine
    { toFun := fun X ↦ toSkeleton ⟨E.functor.obj ((fromSkeleton P₁.FullSubcategory).obj X).obj,
        h12 _ ((fromSkeleton P₁.FullSubcategory).obj X).property⟩
      invFun := fun Y ↦ toSkeleton ⟨E.inverse.obj ((fromSkeleton P₂.FullSubcategory).obj Y).obj,
        h21 _ ((fromSkeleton P₂.FullSubcategory).obj Y).property⟩
      left_inv := fun X ↦ ?_
      right_inv := fun Y ↦ ?_ }
  · let Y := toSkeleton (⟨E.functor.obj ((fromSkeleton P₁.FullSubcategory).obj X).obj,
      h12 _ ((fromSkeleton P₁.FullSubcategory).obj X).property⟩ : P₂.FullSubcategory)
    have eY : ((fromSkeleton P₂.FullSubcategory).obj Y).obj ≅
        E.functor.obj ((fromSkeleton P₁.FullSubcategory).obj X).obj :=
      P₂.ι.mapIso (fromSkeletonToSkeletonIso _)
    have eX : E.inverse.obj ((fromSkeleton P₂.FullSubcategory).obj Y).obj ≅
        ((fromSkeleton P₁.FullSubcategory).obj X).obj :=
      E.inverse.mapIso eY ≪≫ (E.unitIso.app _).symm
    exact ((ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso P₁
      (h21 _ ((fromSkeleton P₂.FullSubcategory).obj Y).property)
      ((fromSkeleton P₁.FullSubcategory).obj X).property).mpr ⟨eX⟩).trans
      (toSkeleton_fromSkeleton_obj X)
  · let X := toSkeleton (⟨E.inverse.obj ((fromSkeleton P₂.FullSubcategory).obj Y).obj,
      h21 _ ((fromSkeleton P₂.FullSubcategory).obj Y).property⟩ : P₁.FullSubcategory)
    have eX : ((fromSkeleton P₁.FullSubcategory).obj X).obj ≅
        E.inverse.obj ((fromSkeleton P₂.FullSubcategory).obj Y).obj :=
      P₁.ι.mapIso (fromSkeletonToSkeletonIso _)
    have eY : E.functor.obj ((fromSkeleton P₁.FullSubcategory).obj X).obj ≅
        ((fromSkeleton P₂.FullSubcategory).obj Y).obj :=
      E.functor.mapIso eX ≪≫ E.counitIso.app _
    exact ((ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso P₂
      (h12 _ ((fromSkeleton P₁.FullSubcategory).obj X).property)
      ((fromSkeleton P₂.FullSubcategory).obj Y).property).mpr ⟨eY⟩).trans
      (toSkeleton_fromSkeleton_obj Y)

/-- Equivalence between isomorphism classes of finite-dimensional functors `Fin n ⥤ ModuleCat k`
with dimension function `β` and `BarcFiber β` (Section 1.2). -/
noncomputable def functorFinFiberEquivBarcFiber (k : Type u) [Field k] {n : ℕ}
    (β : BettiCurve n) :
    {Y : Skeleton (ObjectProperty.FullSubcategory
        (fun F : Fin n ⥤ ModuleCat.{u} k ↦ ∀ i, FiniteDimensional k (F.obj i))) //
      (fun i : Fin n ↦ Module.finrank k (((fromSkeleton _).obj Y).obj.obj i)) = β} ≃
      BarcFiber β :=
  (Equiv.subtypeEquiv (skeletonLineQuiverEquivSkeletonFunctorFin k n).symm fun Y ↦ by
    let P₁ : ObjectProperty (QuiverRep.{u, 0, 0, u} k (LineQuiver n)) :=
      IsFinDim.{u, 0, 0, u} k (LineQuiver n)
    let P₂ : ObjectProperty (Fin n ⥤ ModuleCat.{u} k) :=
      fun F ↦ ∀ i, FiniteDimensional k (F.obj i)
    let E := quiverRepLineQuiverEquivFunctorFin.{u, u} k n
    let X := (skeletonLineQuiverEquivSkeletonFunctorFin k n).symm Y
    have eX : ((fromSkeleton P₁.FullSubcategory).obj X).obj ≅
        E.inverse.obj ((fromSkeleton P₂.FullSubcategory).obj Y).obj :=
      P₁.ι.mapIso (fromSkeletonToSkeletonIso _)
    have hdim : (fun i : Fin n ↦
        dimVector ((fromSkeleton P₁.FullSubcategory).obj X).obj (lineQuiverVertexEquiv n i)) =
        (fun i : Fin n ↦ Module.finrank k (((fromSkeleton P₂.FullSubcategory).obj Y).obj.obj i))
          := by
      funext i
      rw [dimVector_eq_of_iso eX, dimVector_apply]
      change Module.finrank k (((fromSkeleton P₂.FullSubcategory).obj Y).obj.obj
        ((lineQuiverVertexEquiv n).symm (lineQuiverVertexEquiv n i))) = _
      rw [(lineQuiverVertexEquiv n).symm_apply_apply]
    rw [hdim]).trans (skeletonFinDimLineQuiverFiberEquivBarcFiber k β)

/-- The number of isomorphism classes of finite-dimensional representations of
`TauCeti.LineQuiver n` with dimension vector `β` equals `Fintype.card (BarcFiber β)`. -/
theorem card_skeletonFinDimLineQuiverFiber_eq (k : Type u) [Field k] {n : ℕ}
    (β : BettiCurve n) :
    Nat.card {X : Skeleton (ObjectProperty.FullSubcategory
        (IsFinDim.{u, 0, 0, u} k (LineQuiver n))) //
      (fun i : Fin n ↦
        dimVector ((fromSkeleton _).obj X).obj (lineQuiverVertexEquiv n i)) = β} =
      Fintype.card (BarcFiber β) :=
  (Nat.card_congr (skeletonFinDimLineQuiverFiberEquivBarcFiber k β)).trans
    Nat.card_eq_fintype_card

/-- The number of isomorphism classes of functors `Fin n ⥤ ModuleCat k` with pointwise
finite-dimensional spaces and dimension function `β` equals `Fintype.card (BarcFiber β)`
(Section 1.2). -/
theorem card_functorFinFiber_eq (k : Type u) [Field k] {n : ℕ} (β : BettiCurve n) :
    Nat.card {Y : Skeleton (ObjectProperty.FullSubcategory
        (fun F : Fin n ⥤ ModuleCat.{u} k ↦ ∀ i, FiniteDimensional k (F.obj i))) //
      (fun i : Fin n ↦ Module.finrank k (((fromSkeleton _).obj Y).obj.obj i)) = β} =
      Fintype.card (BarcFiber β) :=
  (Nat.card_congr (functorFinFiberEquivBarcFiber k β)).trans
    Nat.card_eq_fintype_card

end BarcodeDecomposition

end Papers.arxiv_2602_09011
