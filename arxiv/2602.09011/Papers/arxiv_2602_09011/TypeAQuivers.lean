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

public import Papers.arxiv_2602_09011.Barcodes
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.A
public import TauCeti.RepresentationTheory.Quiver.FiniteRepType.Correspondence
public import TauCeti.RepresentationTheory.Quiver.Representation.HomDifferential
public import TauCeti.RepresentationTheory.Quiver.Representation.KrullSchmidt
public import TauCeti.RepresentationTheory.Quiver.TypeA.Interval

/-!
# Type-A Quiver Representations and Gabriel's Theorem

This module formalizes the representation-theoretic foundations in Sections 1.2 and 2.1 of
*Counting Barcodes with the same Betti Curve* (`arXiv:2602.09011v1`), proving under standard
Lean axioms:

* **Persistence modules as type-$A_n$ quiver representations** (Section 1.2): the path category
  `Paths (LineQuiver n)` is equivalent to the finite linear order `Fin n`
  (`pathsLineQuiverEquivFin`), inducing an equivalence between `QuiverRep k (LineQuiver n)` and
  functor representations `Fin n ⥤ ModuleCat k` (`quiverRepLineQuiverEquivFunctorFin`);
* **Azumaya–Krull–Remak–Schmidt** (Section 2.1, Theorem 2.1): pointwise finite-dimensional
  representations of a finite quiver over a field form a Krull–Schmidt category
  (`isKrullSchmidt_finDimQuiverRep`), decomposing uniquely up to permutation and isomorphism into
  finite biproducts of indecomposables (`exists_indecomposable_iso_biproduct_finDim`,
  `exists_equiv_iso_of_iso_biproduct_finDim`);
* **Gabriel's theorem for equioriented type $A_n$ quivers** (Section 2.1, Theorem 2.2): every
  finite-dimensional indecomposable representation of `LineQuiver n` is isomorphic to a unique
  interval representation (`exists_iso_intervalRep_of_indecomposable`,
  `existsUnique_iso_intervalRep_of_indecomposable`), yielding explicit bijections with
  `Interval n` and the positive roots of type $A_n$ (`indecomposableLineQuiverEquivInterval`,
  `indecomposableLineQuiverEquivPosRootsTypeA`, `root_intervalEquivPosRootsTypeA_eq_sum_dimVector`).

## Main declarations

* `Papers.arxiv_2602_09011.isKrullSchmidt_finDimQuiverRep`,
  `Papers.arxiv_2602_09011.exists_indecomposable_iso_biproduct_finDim`, and
  `Papers.arxiv_2602_09011.exists_equiv_iso_of_iso_biproduct_finDim`: Theorem 2.1.
* `Papers.arxiv_2602_09011.pathsLineQuiverEquivFin` and
  `Papers.arxiv_2602_09011.quiverRepLineQuiverEquivFunctorFin`: equivalence between
  `QuiverRep k (LineQuiver n)` and `Fin n ⥤ ModuleCat k`.
* `Papers.arxiv_2602_09011.exists_iso_intervalRep_of_indecomposable`,
  `Papers.arxiv_2602_09011.existsUnique_iso_intervalRep_of_indecomposable`,
  `Papers.arxiv_2602_09011.indecomposableLineQuiverEquivInterval`, and
  `Papers.arxiv_2602_09011.indecomposableLineQuiverEquivPosRootsTypeA`: Theorem 2.2.
* `Papers.arxiv_2602_09011.linearIndependent_typeASimpleIndex_root`: linear independence of
  Bourbaki simple roots of type $A_n$.

## Source correspondence

`arxiv-version-v1.tex`:
* `\label{sec:problem_statement}`: functors $\mathbf{[n]} \to \mathbf{vect}$.
* `\label{sec_rep_theory}`: Theorem 2.1 (Azumaya–Krull–Remak–Schmidt) and Theorem 2.2 (Gabriel's
  Theorem for type $A_n$ quivers).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_09011

open CategoryTheory CategoryTheory.Limits TauCeti TauCeti.DynkinType
open scoped BigOperators

universe u v w t

/-! ### Section 2.1: Azumaya–Krull–Remak–Schmidt for Quiver Representations (Theorem 2.1) -/

section KrullSchmidt

/-- Pointwise finite-dimensional representations of a finite quiver `Q` over a field `k` form a
Krull–Schmidt category. -/
theorem isKrullSchmidt_finDimQuiverRep (k : Type u) (Q : Type v) [Field k] [Quiver.{w} Q]
    [Finite Q] :
    IsKrullSchmidt (ObjectProperty.FullSubcategory (IsFinDim.{u, v, w, t} k Q)) :=
  QuiverRep.isKrullSchmidt_isFinDim

/-- **Theorem 2.1 (Existence)**: every pointwise finite-dimensional representation `M` of a finite
quiver `Q` over a field `k` decomposes as a finite biproduct of indecomposable pointwise
finite-dimensional representations. -/
theorem exists_indecomposable_iso_biproduct_finDim {k : Type u} {Q : Type v} [Field k]
    [Quiver.{w} Q] [Finite Q] (M : QuiverRep.{u, v, w, t} k Q) (hM : IsFinDim k Q M) :
    ∃ (m : ℕ) (P : Fin m → QuiverRep.{u, v, w, t} k Q),
      (∀ i, Indecomposable (P i)) ∧ (∀ i, IsFinDim k Q (P i)) ∧ Nonempty (M ≅ ⨁ P) :=
  QuiverRep.exists_indecomposable_iso_biproduct M hM

/-- **Theorem 2.1 (Uniqueness)**: any two decompositions of a pointwise finite-dimensional
representation `M` of a finite quiver `Q` into finite biproducts of indecomposable representations
are matched by a bijection of index sets under which corresponding summands are isomorphic. -/
theorem exists_equiv_iso_of_iso_biproduct_finDim {k : Type u} {Q : Type v} [Field k]
    [Quiver.{w} Q] [Finite Q] {M : QuiverRep.{u, v, w, t} k Q} (hM : IsFinDim k Q M)
    {ι : Type*} {κ : Type*} [Finite ι] [Finite κ]
    {P : ι → QuiverRep.{u, v, w, t} k Q} {R : κ → QuiverRep.{u, v, w, t} k Q}
    (eP : M ≅ ⨁ P) (eR : M ≅ ⨁ R)
    (hP : ∀ i, Indecomposable (P i)) (hR : ∀ j, Indecomposable (R j)) :
    ∃ σ : ι ≃ κ, ∀ i, Nonempty (P i ≅ R (σ i)) := by
  obtain ⟨m, ⟨eι⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨n, ⟨eκ⟩⟩ := Finite.exists_equiv_fin κ
  have eP' : M ≅ ⨁ fun i : Fin m ↦ P (eι.symm i) :=
    eP ≪≫ (biproduct.whiskerEquiv eι.symm fun i ↦ Iso.refl (P (eι.symm i))).symm
  have eR' : M ≅ ⨁ fun j : Fin n ↦ R (eκ.symm j) :=
    eR ≪≫ (biproduct.whiskerEquiv eκ.symm fun j ↦ Iso.refl (R (eκ.symm j))).symm
  obtain ⟨σ, hσ⟩ := QuiverRep.exists_equiv_iso_of_iso_biproduct hM eP' eR'
    (fun i ↦ hP (eι.symm i)) (fun j ↦ hR (eκ.symm j))
  exact ⟨eι.trans (σ.trans eκ.symm), fun i ↦ by simpa using hσ (eι i)⟩

end KrullSchmidt

/-! ### Section 1.2 & Section 2.1: Equivalence Between Line-Quiver Representations and Functors -/

section FunctorEquivalence

/-- Canonical equivalence between `Fin n` and the vertices of `TauCeti.LineQuiver n`. -/
@[expose] def lineQuiverVertexEquiv (n : ℕ) : Fin n ≃ LineQuiver n :=
  DoubledQuiver.OrientedQuiver.vertexEquiv (SimpleGraph.pathGraph n)
    (DoubledQuiver.Orientation.ofLinearOrder _)

@[simp]
theorem lineQuiverVertexEquiv_le_iff {n : ℕ} (i j : Fin n) :
    lineQuiverVertexEquiv n i ≤ lineQuiverVertexEquiv n j ↔ i ≤ j :=
  (LineQuiver.le_iff (lineQuiverVertexEquiv n i) (lineQuiverVertexEquiv n j)).trans
    (by simp [lineQuiverVertexEquiv])

@[simp]
theorem lineQuiverVertexEquiv_lt_iff {n : ℕ} (i j : Fin n) :
    lineQuiverVertexEquiv n i < lineQuiverVertexEquiv n j ↔ i < j :=
  (LineQuiver.lt_iff (lineQuiverVertexEquiv n i) (lineQuiverVertexEquiv n j)).trans
    (by simp [lineQuiverVertexEquiv])

/-- Equivalence of categories between the path category `Paths (LineQuiver n)` and the finite
linearly ordered category `Fin n`. -/
@[expose] noncomputable def pathsLineQuiverEquivFin (n : ℕ) : Paths (LineQuiver n) ≌ Fin n where
  functor :=
    { obj := fun v ↦ (lineQuiverVertexEquiv n).symm (v : LineQuiver n)
      map := fun {u v} p ↦ homOfLE ((lineQuiverVertexEquiv_le_iff _ _).mp (by
        rw [(lineQuiverVertexEquiv n).apply_symm_apply (u : LineQuiver n),
          (lineQuiverVertexEquiv n).apply_symm_apply (v : LineQuiver n)]
        exact (LineQuiver.nonempty_path_iff_le (u : LineQuiver n) (v : LineQuiver n)).mp ⟨p⟩))
      map_id := fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
  inverse :=
    { obj := fun i ↦ (lineQuiverVertexEquiv n i : Paths (LineQuiver n))
      map := fun {i j} f ↦ Classical.choice
        ((LineQuiver.nonempty_path_iff_le _ _).mpr ((lineQuiverVertexEquiv_le_iff i j).mpr
          (leOfHom f)))
      map_id := fun _ ↦ Subsingleton.elim (α := Quiver.Path (V := LineQuiver n) _ _) _ _
      map_comp := fun _ _ ↦ Subsingleton.elim (α := Quiver.Path (V := LineQuiver n) _ _) _ _ }
  unitIso := NatIso.ofComponents
    (fun v ↦ eqToIso (((lineQuiverVertexEquiv n).apply_symm_apply (v : LineQuiver n)).symm))
    (fun _ ↦ Subsingleton.elim (α := Quiver.Path (V := LineQuiver n) _ _) _ _)
  counitIso := NatIso.ofComponents
    (fun i ↦ eqToIso ((lineQuiverVertexEquiv n).symm_apply_apply i))
    (fun _ ↦ Subsingleton.elim _ _)
  functor_unitIso_comp := fun _ ↦ Subsingleton.elim _ _

/-- Equivalence between representations `QuiverRep k (LineQuiver n)` and functors
`Fin n ⥤ ModuleCat k` (`[n] → vect` in Section 1.2). -/
@[expose] noncomputable def quiverRepLineQuiverEquivFunctorFin (k : Type u) [Ring k] (n : ℕ) :
    QuiverRep.{u, 0, 0, t} k (LineQuiver n) ≌ (Fin n ⥤ ModuleCat.{t} k) :=
  (pathsLineQuiverEquivFin n).congrLeft

@[simp]
theorem quiverRepLineQuiverEquivFunctorFin_functor_obj_obj (k : Type u) [Ring k] {n : ℕ}
    (M : QuiverRep.{u, 0, 0, t} k (LineQuiver n)) (i : Fin n) :
    ((quiverRepLineQuiverEquivFunctorFin.{u, t} k n).functor.obj M).obj i =
      M.obj (lineQuiverVertexEquiv n i) := rfl

@[simp]
theorem quiverRepLineQuiverEquivFunctorFin_inverse_obj_obj (k : Type u) [Ring k] {n : ℕ}
    (F : Fin n ⥤ ModuleCat.{t} k) (v : Paths (LineQuiver n)) :
    ((quiverRepLineQuiverEquivFunctorFin.{u, t} k n).inverse.obj F).obj v =
      F.obj ((lineQuiverVertexEquiv n).symm (v : LineQuiver n)) := rfl

end FunctorEquivalence

/-! ### Section 2.1: Gabriel's Theorem for Type $A_n$ Quivers (Theorem 2.2) -/

section TypeAGabriel

private theorem card_hom_lineQuiver (n : ℕ) (i j : Fin n) :
    Fintype.card (lineQuiverVertexEquiv n i ⟶ lineQuiverVertexEquiv n j) =
      if i.val + 1 = j.val then 1 else 0 := by
  classical
  have hne : Nonempty (lineQuiverVertexEquiv n i ⟶ lineQuiverVertexEquiv n j) ↔
      i.val + 1 = j.val := by
    rw [LineQuiver.nonempty_hom_iff]; simp [lineQuiverVertexEquiv]
  by_cases h : i.val + 1 = j.val
  · have hne' := hne.mpr h
    simp only [h, ↓reduceIte]
    exact Fintype.card_eq_one_iff.mpr ⟨hne'.some, fun f ↦ Subsingleton.elim f hne'.some⟩
  · have : IsEmpty (lineQuiverVertexEquiv n i ⟶ lineQuiverVertexEquiv n j) :=
      not_nonempty_iff.mp fun h0 ↦ h (hne.mp h0)
    simp [h]

private def padLineVec {n : ℕ} (d : LineQuiver n → ℤ) (j : Fin (n + 2)) : ℤ :=
  if h : 0 < j.val ∧ j.val ≤ n then d (lineQuiverVertexEquiv n ⟨j.val - 1, by omega⟩) else 0

@[simp] private theorem padLineVec_zero {n : ℕ} (d : LineQuiver n → ℤ) : padLineVec d 0 = 0 := by
  simp [padLineVec]

@[simp] private theorem padLineVec_last {n : ℕ} (d : LineQuiver n → ℤ) :
    padLineVec d (Fin.last (n + 1)) = 0 := by
  simp [padLineVec]

private theorem padLineVec_succ_castSucc {n : ℕ} (d : LineQuiver n → ℤ) (i : Fin n) :
    padLineVec d i.castSucc.succ = d (lineQuiverVertexEquiv n i) := by
  simp only [padLineVec, Fin.val_succ, Fin.val_castSucc]
  rw [dite_eq_left (by omega)]; rfl

private theorem two_mul_titsForm_lineQuiver_pad (n : ℕ) (d : LineQuiver n → ℤ) :
    2 * titsForm (LineQuiver n) d =
      ∑ j : Fin (n + 1), (padLineVec d j.castSucc - padLineVec d j.succ) ^ 2 := by
  cases n with
  | zero =>
    have hd0 : d = 0 := funext fun v ↦ isEmptyElim ((lineQuiverVertexEquiv 0).symm v)
    simp [hd0, padLineVec]
  | succ m =>
    let e := lineQuiverVertexEquiv (m + 1)
    let x : Fin (m + 1) → ℤ := fun i ↦ d (e i)
    rw [titsForm_def, eulerForm_eq_sum_card]
    have hdiag : (∑ v : LineQuiver (m + 1), d v * d v) = ∑ i : Fin (m + 1), x i ^ 2 :=
      (Fintype.sum_equiv e (fun i ↦ x i ^ 2) _ fun i ↦ by simp [x, sq]).symm
    have harr : (∑ a : LineQuiver (m + 1), ∑ b : LineQuiver (m + 1),
        (Fintype.card (a ⟶ b) : ℤ) * (d a * d b)) = ∑ i : Fin m, x i.castSucc * x i.succ := by
      rw [← Fintype.sum_equiv e (fun i ↦ ∑ b, (Fintype.card (e i ⟶ b) : ℤ) * (d (e i) * d b))
        _ fun _ ↦ rfl]
      simp_rw [fun i : Fin (m + 1) ↦ (Fintype.sum_equiv e
        (fun j ↦ (if i.val + 1 = j.val then (1 : ℤ) else 0) * (x i * x j))
        (fun b ↦ (Fintype.card (e i ⟶ b) : ℤ) * (d (e i) * d b))
        fun j ↦ by simp [e, x, card_hom_lineQuiver]).symm]
      rw [Fin.sum_univ_castSucc, show (∑ j : Fin (m + 1), (if (Fin.last m : Fin (m + 1)).val + 1 =
        j.val then (1 : ℤ) else 0) * (x (Fin.last m) * x j)) = 0 from Finset.sum_eq_zero
        fun j _ ↦ by simp only [Fin.val_last]; rw [ite_eq_right_iff.mpr (by omega), zero_mul],
        add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i.succ (fun j _ hj ↦ by
        simp [show i.val + 1 ≠ j.val from fun h ↦ hj (Fin.ext (by simpa using h.symm))])
        (fun hmem ↦ absurd (Finset.mem_univ i.succ) hmem)]
      simp
    have h1 := Fin.sum_univ_castSucc fun i : Fin (m + 1) ↦ x i ^ 2
    have h2 := Fin.sum_univ_succ fun i : Fin (m + 1) ↦ x i ^ 2
    have hpad_eq : ∑ j : Fin (m + 2), (padLineVec d j.castSucc - padLineVec d j.succ) ^ 2 =
        x 0 ^ 2 + x (Fin.last m) ^ 2 + ∑ i : Fin m, (x i.castSucc - x i.succ) ^ 2 := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      have hmid : ∑ i : Fin m,
          (padLineVec d i.castSucc.succ.castSucc - padLineVec d i.castSucc.succ.succ) ^ 2 =
          ∑ i : Fin m, (x i.castSucc - x i.succ) ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
        rw [show i.castSucc.succ.castSucc = i.castSucc.castSucc.succ from Fin.ext (by simp),
          padLineVec_succ_castSucc d i.castSucc,
          show i.castSucc.succ.succ = i.succ.castSucc.succ from Fin.ext (by simp),
          padLineVec_succ_castSucc d i.succ]
      have h0 : padLineVec d (0 : Fin (m + 2)).succ = x 0 :=
        (congrArg (padLineVec d) (Fin.ext (by simp) :
          (0 : Fin (m + 2)).succ = (0 : Fin (m + 1)).castSucc.succ)).trans
          (padLineVec_succ_castSucc d 0)
      have hl : padLineVec d (Fin.last m).succ.castSucc = x (Fin.last m) :=
        (congrArg (padLineVec d) (Fin.ext (by simp) :
          (Fin.last m).succ.castSucc = (Fin.last m).castSucc.succ)).trans
          (padLineVec_succ_castSucc d (Fin.last m))
      rw [Fin.castSucc_zero, padLineVec_zero, h0, hl, Fin.succ_last, Fin.succ_last,
        padLineVec_last, hmid, zero_sub, neg_sq, sub_zero]; ring
    have hsq : ∑ i : Fin m, (x i.castSucc - x i.succ) ^ 2 =
        (∑ i : Fin m, x i.castSucc ^ 2) + (∑ i : Fin m, x i.succ ^ 2) -
          2 * ∑ i : Fin m, x i.castSucc * x i.succ := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]; ring_nf
    rw [hdiag, harr, hpad_eq]; linarith

/-- The Tits form of the equioriented type-$A_n$ quiver `TauCeti.LineQuiver n` is positive
definite. -/
theorem titsForm_lineQuiver_posDef (n : ℕ) : (titsForm (LineQuiver n)).PosDef := by
  intro d hd; by_contra hle
  have h2 := two_mul_titsForm_lineQuiver_pad n d
  have hsum : ∑ j : Fin (n + 1), (padLineVec d j.castSucc - padLineVec d j.succ) ^ 2 ≤ 0 := by
    linarith
  have hdiff (j : Fin (n + 1)) : padLineVec d j.castSucc = padLineVec d j.succ := by
    have hj := Finset.single_le_sum
      (fun x _ ↦ sq_nonneg (padLineVec d x.castSucc - padLineVec d x.succ)) (Finset.mem_univ j)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (hj.trans hsum) (sq_nonneg _)))
  have hzero (j : Fin (n + 2)) : padLineVec d j = 0 :=
    Fin.induction (padLineVec_zero d) (fun k ih ↦ (hdiff k).symm.trans ih) j
  refine hd (funext fun v ↦ ?_)
  obtain ⟨i, rfl⟩ := (lineQuiverVertexEquiv n).surjective v
  rw [← padLineVec_succ_castSucc d i]; exact hzero i.castSucc.succ

/-- The closed interval `[a, b]` in `TauCeti.LineQuiver n` corresponding to
`[i, j) : Interval n`. -/
@[expose] def intervalEndpointsOfInterval {n : ℕ} (I : Interval n) :
    LineQuiver n × LineQuiver n :=
  (lineQuiverVertexEquiv n (Interval.birthFin I),
    lineQuiverVertexEquiv n ⟨(Interval.death I).val - 1, by
      have h1 : (Interval.birth I).val < (Interval.death I).val := Interval.birth_lt_death I
      have h2 : (Interval.death I).val ≤ n := Nat.lt_succ_iff.mp (Interval.death I).isLt
      omega⟩)

theorem intervalEndpointsOfInterval_le {n : ℕ} (I : Interval n) :
    (intervalEndpointsOfInterval I).1 ≤ (intervalEndpointsOfInterval I).2 := by
  simp only [intervalEndpointsOfInterval, lineQuiverVertexEquiv_le_iff, Fin.le_def,
    Interval.val_birthFin]
  have h1 : (Interval.birth I).val < (Interval.death I).val := Interval.birth_lt_death I
  omega

theorem intervalEndpointsOfInterval_injective {n : ℕ} :
    Function.Injective (intervalEndpointsOfInterval (n := n)) := by
  intro I J h
  have h1 := congrArg (fun p ↦ ((lineQuiverVertexEquiv n).symm p.1).val) h
  have h2 := congrArg (fun p ↦ ((lineQuiverVertexEquiv n).symm p.2).val) h
  simp only [intervalEndpointsOfInterval, Equiv.symm_apply_apply, Interval.val_birthFin,
    Interval.death_def] at h1 h2
  have hIb : I.1.1.val < I.1.2.val := Interval.birth_lt_death I
  have hJb : J.1.1.val < J.1.2.val := Interval.birth_lt_death J
  exact Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext (by omega)))

/-- Construct an interval `[a, b) : Interval n` from ordered vertices `a ≤ b` in `LineQuiver n`. -/
def intervalOfEndpoints {n : ℕ} {a b : LineQuiver n} (hab : a ≤ b) : Interval n :=
  let ia := (lineQuiverVertexEquiv n).symm a
  let ib := (lineQuiverVertexEquiv n).symm b
  have hiab : ia.val ≤ ib.val := (lineQuiverVertexEquiv_le_iff ia ib).mp (by
    simpa [ia, ib] using hab)
  Interval.mk' ia.castSucc ⟨ib.val + 1, Nat.succ_lt_succ ib.isLt⟩
    (Fin.lt_def.mpr (by simp [Fin.val_castSucc]; omega))

theorem intervalEndpointsOfInterval_intervalOfEndpoints {n : ℕ}
    {a b : LineQuiver n} (hab : a ≤ b) :
    intervalEndpointsOfInterval (intervalOfEndpoints hab) = (a, b) := by
  ext <;> apply (lineQuiverVertexEquiv n).symm.injective <;> ext <;>
    simp [intervalEndpointsOfInterval, intervalOfEndpoints]

/-- The interval representation of `TauCeti.LineQuiver n` attached to `I : Interval n`. -/
@[expose] noncomputable def intervalRepOfInterval (k : Type*) [CommRing k] {n : ℕ}
    (I : Interval n) : QuiverRep k (LineQuiver n) :=
  LineQuiver.intervalRep k (intervalEndpointsOfInterval I).1 (intervalEndpointsOfInterval I).2

theorem intervalRepOfInterval_def (k : Type*) [CommRing k] {n : ℕ} (I : Interval n) :
    intervalRepOfInterval k I =
      LineQuiver.intervalRep k (intervalEndpointsOfInterval I).1
        (intervalEndpointsOfInterval I).2 := rfl

theorem contains_iff_between_intervalEndpoints {n : ℕ} (I : Interval n) (j : Fin n) :
    Interval.contains I j ↔
      (intervalEndpointsOfInterval I).1 ≤ lineQuiverVertexEquiv n j ∧
        lineQuiverVertexEquiv n j ≤ (intervalEndpointsOfInterval I).2 := by
  simp only [Interval.contains_def, intervalEndpointsOfInterval, lineQuiverVertexEquiv_le_iff,
    Fin.le_def, Fin.lt_def, Fin.val_castSucc, Interval.val_birthFin]
  have h1 : (Interval.birth I).val < (Interval.death I).val := Interval.birth_lt_death I
  omega

theorem dimVector_intervalRepOfInterval (k : Type*) [Field k] {n : ℕ} (I : Interval n)
    (j : Fin n) :
    dimVector (intervalRepOfInterval k I) (lineQuiverVertexEquiv n j) =
      if Interval.contains I j then 1 else 0 := by
  rw [intervalRepOfInterval_def, dimVector_apply, LineQuiver.finrank_intervalRep_obj]
  by_cases hj : Interval.contains I j
  · simp [hj, (contains_iff_between_intervalEndpoints I j).mp hj]
  · have hj' : ¬ ((intervalEndpointsOfInterval I).1 ≤ lineQuiverVertexEquiv n j ∧
        lineQuiverVertexEquiv n j ≤ (intervalEndpointsOfInterval I).2) :=
      fun h ↦ hj ((contains_iff_between_intervalEndpoints I j).mpr h)
    simp [hj, hj']

theorem isFinDim_intervalRepOfInterval (k : Type*) [Field k] {n : ℕ} (I : Interval n) :
    IsFinDim k (LineQuiver n) (intervalRepOfInterval k I) :=
  isFinDim_iff.mpr fun v ↦ LineQuiver.finiteDimensional_intervalRep_obj k _ _ v

theorem indecomposable_intervalRepOfInterval (k : Type*) [Field k] {n : ℕ} (I : Interval n) :
    Indecomposable (intervalRepOfInterval k I) :=
  LineQuiver.indecomposable_intervalRep (intervalEndpointsOfInterval_le I)

/-- The indicator vector on `TauCeti.LineQuiver n` associated to `I : Interval n`. -/
@[expose] def intervalIndicatorVector {n : ℕ} (I : Interval n) : LineQuiver n → ℤ :=
  fun v ↦ if Interval.contains I ((lineQuiverVertexEquiv n).symm v) then 1 else 0

private theorem sum_fin_succ_sub_line {m : ℕ} (s : Fin (m + 1) → ℤ) :
    ∑ j : Fin m, (s j.castSucc - s j.succ) = s 0 - s (Fin.last m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc,
      (Finset.sum_congr rfl fun i _ ↦ by rw [Fin.succ_castSucc]).trans (ih fun k ↦ s k.castSucc)]
    simp [Fin.last]

private theorem titsForm_intervalIndicatorVector {n : ℕ} (I : Interval n) :
    titsForm (LineQuiver n) (intervalIndicatorVector I) = 1 := by
  have hp := two_mul_titsForm_lineQuiver_pad n (intervalIndicatorVector I)
  have hs_iff (k : Fin (n + 2)) : padLineVec (intervalIndicatorVector I) k =
      if (Interval.birth I).val < k.val ∧ k.val ≤ (Interval.death I).val then 1 else 0 := by
    dsimp [padLineVec, intervalIndicatorVector]
    by_cases h0 : 0 < k.val ∧ k.val ≤ n
    · simp only [dite_eq_left h0, Equiv.symm_apply_apply, Interval.contains_def,
        Fin.le_def, Fin.lt_def, Fin.val_castSucc]
      exact if_congr (by omega) rfl rfl
    · rw [dite_eq_right h0, ite_eq_right_iff.mpr (by omega)]
  have hstep (j : Fin (n + 1)) : (padLineVec (intervalIndicatorVector I) j.castSucc -
        padLineVec (intervalIndicatorVector I) j.succ) ^ 2 =
      if j.val = (Interval.birth I).val ∨ j.val = (Interval.death I).val then 1 else 0 := by
    rw [hs_iff j.castSucc, hs_iff j.succ]
    have hlt : (Interval.birth I).val < (Interval.death I).val := Interval.birth_lt_death I
    simp only [Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega
  have hsum : ∑ j : Fin (n + 1), (padLineVec (intervalIndicatorVector I) j.castSucc -
      padLineVec (intervalIndicatorVector I) j.succ) ^ 2 = 2 := by
    simp_rw [hstep, Finset.sum_boole]
    rw [show (Finset.univ.filter fun j : Fin (n + 1) ↦ j.val = (Interval.birth I).val ∨
        j.val = (Interval.death I).val) = {Interval.birth I, Interval.death I} by
      ext j; simp [Fin.ext_iff], Finset.card_pair (Interval.birth_lt_death I).ne]
    norm_num
  linarith

private theorem titsForm_lineQuiver_eq_one_iff_pm (n : ℕ) (d : LineQuiver n → ℤ) :
    titsForm (LineQuiver n) d = 1 ↔
      ∃ I : Interval n,
        d = intervalIndicatorVector I ∨ d = -intervalIndicatorVector I := by
  refine ⟨fun htits ↦ ?_, fun ⟨I, hI⟩ ↦ ?_⟩
  · have hpad := two_mul_titsForm_lineQuiver_pad n d
    let Δ : Fin (n + 1) → ℤ := fun j ↦ padLineVec d j.castSucc - padLineVec d j.succ
    have hsum2 : ∑ j : Fin (n + 1), (Δ j) ^ 2 = 2 := by linarith
    have htele : ∑ j : Fin (n + 1), Δ j = 0 := by
      simpa [Δ] using sum_fin_succ_sub_line (padLineVec d)
    have hΔ_bd (j : Fin (n + 1)) : -1 ≤ Δ j ∧ Δ j ≤ 1 := by
      have hle :=
        (Finset.single_le_sum (fun x _ ↦ sq_nonneg (Δ x)) (Finset.mem_univ j)).trans hsum2.le
      constructor <;>
        (by_contra h; rcases (by omega : Δ j ≤ -2 ∨ 2 ≤ Δ j) with h' | h' <;> nlinarith)
    have h01 (j : Fin (n + 1)) : (Δ j) ^ 2 = if Δ j = 0 then 0 else 1 := by
      rcases (by have := hΔ_bd j; omega : Δ j = -1 ∨ Δ j = 0 ∨ Δ j = 1) with h | h | h <;> simp [h]
    have hcard : (Finset.univ.filter fun j : Fin (n + 1) ↦ Δ j ≠ 0).card = 2 :=
      Int.ofNat.inj (by simpa [h01, Finset.sum_ite, Finset.filter_not] using hsum2)
    obtain ⟨j₁, j₂, hjne, hjset⟩ := Finset.card_eq_two.mp hcard
    wlog hjlt : j₁ < j₂ generalizing j₁ j₂
    · exact this j₂ j₁ hjne.symm (hjset.trans (Finset.pair_comm j₁ j₂))
        (lt_of_le_of_ne (not_lt.mp hjlt) hjne.symm)
    have hj_zero (j : Fin (n + 1)) (hj1 : j ≠ j₁) (hj2 : j ≠ j₂) : Δ j = 0 := by
      by_contra hnz
      rcases Finset.mem_insert.mp (hjset ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnz⟩) with
        rfl | h
      · exact hj1 rfl
      · exact hj2 (Finset.mem_singleton.mp h)
    have hsumΔ : Δ j₁ + Δ j₂ = 0 := by
      have hf : ∑ j ∈ ({j₁, j₂} : Finset (Fin (n + 1))), Δ j = 0 := by
        rw [← hjset, Finset.sum_filter]
        exact (Finset.sum_congr rfl fun j _ ↦ by
          split_ifs with h <;> [rfl; exact (not_not.mp h).symm]).trans htele
      rwa [Finset.sum_pair hjne] at hf
    have hs_eq (k : Fin (n + 2)) :
        padLineVec d k = - ∑ j : Fin (n + 1), if j.val < k.val then Δ j else 0 := by
      induction k using Fin.induction with
      | zero => simp
      | succ j ih =>
        have hstep : padLineVec d j.succ = padLineVec d j.castSucc - Δ j := by dsimp [Δ]; ring
        have hsj : (∑ x : Fin (n + 1), if x.val < j.succ.val then Δ x else 0) -
            (∑ x : Fin (n + 1), if x.val < j.castSucc.val then Δ x else 0) = Δ j := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
          · simp
          · intro x _ hxj
            have : x.val ≠ j.val := fun h ↦ hxj (Fin.ext h)
            simp [show (x.val < j.val + 1) ↔ (x.val < j.val) by omega]
          · exact fun hj ↦ absurd (Finset.mem_univ j) hj
        linarith
    have hj1_nz : Δ j₁ ≠ 0 := (Finset.mem_filter.mp
      (hjset.symm ▸ Finset.mem_insert_self j₁ {j₂} :
        j₁ ∈ Finset.univ.filter fun j : Fin (n + 1) ↦ Δ j ≠ 0)).2
    have hj1_cases : Δ j₁ = -1 ∨ Δ j₁ = 1 := by have := hΔ_bd j₁; omega
    have hs_val (k : Fin (n + 2)) :
        padLineVec d k = if j₁.val < k.val ∧ k.val ≤ j₂.val then -Δ j₁ else 0 := by
      rw [hs_eq k]
      have hcol : (∑ j : Fin (n + 1), if j.val < k.val then Δ j else 0) =
          (if j₁.val < k.val then Δ j₁ else 0) + (if j₂.val < k.val then Δ j₂ else 0) := by
        rw [← Finset.sum_subset (Finset.subset_univ {j₁, j₂}) (fun j _ hj ↦ ?_),
          Finset.sum_pair hjne]
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        split_ifs <;> [exact hj_zero j hj.1 hj.2; rfl]
      rw [hcol, eq_neg_of_add_eq_zero_right hsumΔ]
      have hjlt' : j₁.val < j₂.val := hjlt
      rcases hj1_cases with hd1 | hd1 <;> simp only [hd1] <;> split_ifs <;> omega
    let I : Interval n := Interval.mk' j₁ j₂ hjlt
    refine ⟨I, ?_⟩
    have hsmul : d = (-Δ j₁) • intervalIndicatorVector I := funext fun v ↦ by
      obtain ⟨i, rfl⟩ := (lineQuiverVertexEquiv n).surjective v
      rw [← padLineVec_succ_castSucc d i, hs_val, Pi.smul_apply, smul_eq_mul,
        intervalIndicatorVector, Equiv.symm_apply_apply]
      have hcond : (j₁.val < i.castSucc.succ.val ∧ i.castSucc.succ.val ≤ j₂.val) ↔
          Interval.contains I i := by
        simp only [I, Interval.mk'_contains_iff, Fin.le_def, Fin.lt_def, Fin.val_castSucc,
          Fin.val_succ]; omega
      by_cases hc : Interval.contains I i
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hcond.mpr hc) h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hc h), mul_one]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hcond.mp h) hc),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hc), mul_zero]
    rcases hj1_cases with hd1 | hd1
    · exact Or.inl (by simpa [hd1] using hsmul)
    · exact Or.inr (by simpa [hd1] using hsmul)
  · rcases hI with rfl | rfl <;>
      [exact titsForm_intervalIndicatorVector I;
       exact (QuadraticMap.map_neg _ _).trans (titsForm_intervalIndicatorVector I)]

/-- A nonnegative integer vector is a root of the Tits form of `TauCeti.LineQuiver n` if and only
if it is the indicator vector of a nonempty interval `I : Interval n`. -/
theorem titsForm_lineQuiver_eq_one_iff (n : ℕ) (d : LineQuiver n → ℤ) :
    (0 ≤ d ∧ titsForm (LineQuiver n) d = 1) ↔ ∃ I : Interval n, d = intervalIndicatorVector I := by
  refine ⟨fun ⟨hd, ht⟩ ↦ ?_, fun ⟨I, hI⟩ ↦ ?_⟩
  · obtain ⟨I, rfl | hneg⟩ := (titsForm_lineQuiver_eq_one_iff_pm n d).mp ht
    · exact ⟨I, rfl⟩
    · have ha := hd (lineQuiverVertexEquiv n (Interval.birthFin I))
      simp only [hneg, Pi.neg_apply, intervalIndicatorVector, Equiv.symm_apply_apply,
        Interval.contains_birthFin I, ↓reduceIte] at ha
      norm_num at ha
  · subst hI
    exact ⟨fun _ ↦ by dsimp [intervalIndicatorVector]; split_ifs <;> norm_num,
      (titsForm_lineQuiver_eq_one_iff_pm n _).mpr ⟨I, Or.inl rfl⟩⟩

/-- **Theorem 2.2 (Part 1, Gabriel's classification for equioriented type $A_n$ quivers)**: every
finite-dimensional indecomposable representation `M` of `TauCeti.LineQuiver n` over a field `k` is
isomorphic to `TauCeti.LineQuiver.intervalRep k a b` for endpoints `a ≤ b`. -/
theorem exists_iso_intervalRep_of_indecomposable {k : Type*} [Field k] {n : ℕ}
    (M : QuiverRep k (LineQuiver n)) (hM : Indecomposable M) (hfd : IsFinDim k (LineQuiver n) M) :
    ∃ a b : LineQuiver n, a ≤ b ∧ Nonempty (M ≅ LineQuiver.intervalRep k a b) := by
  have hpd := titsForm_lineQuiver_posDef n
  have htits := titsForm_dimVector_eq_one_of_indecomposable hpd M hM hfd
  obtain ⟨I, heq⟩ :=
    (titsForm_lineQuiver_eq_one_iff n _).mp ⟨fun _ ↦ Int.natCast_nonneg _, htits⟩
  have hdim : dimVector M = dimVector (intervalRepOfInterval k I) := funext fun v ↦ by
    obtain ⟨j, rfl⟩ := (lineQuiverVertexEquiv n).surjective v
    have hv := congrFun heq (lineQuiverVertexEquiv n j)
    simp only [intervalIndicatorVector, Equiv.symm_apply_apply] at hv
    rw [dimVector_intervalRepOfInterval]
    by_cases hj : Interval.contains I j <;> simp only [hj, ↓reduceIte] at hv ⊢ <;>
      exact Int.ofNat.inj hv
  exact ⟨(intervalEndpointsOfInterval I).1, (intervalEndpointsOfInterval I).2,
    intervalEndpointsOfInterval_le I,
    nonempty_iso_of_dimVector_eq_of_indecomposable hpd M (intervalRepOfInterval k I) hM
      (indecomposable_intervalRepOfInterval k I) hfd (isFinDim_intervalRepOfInterval k I) hdim⟩

/-- **Theorem 2.2 (Part 1, uniqueness of endpoints)**: the endpoints `(a, b)` with `a ≤ b` of an
interval representation isomorphic to a given finite-dimensional indecomposable representation `M`
of `TauCeti.LineQuiver n` are unique. -/
theorem existsUnique_iso_intervalRep_of_indecomposable {k : Type*} [Field k] {n : ℕ}
    (M : QuiverRep k (LineQuiver n)) (hM : Indecomposable M) (hfd : IsFinDim k (LineQuiver n) M) :
    ∃! p : LineQuiver n × LineQuiver n,
      p.1 ≤ p.2 ∧ Nonempty (M ≅ LineQuiver.intervalRep k p.1 p.2) := by
  obtain ⟨a, b, hab, ⟨e⟩⟩ := exists_iso_intervalRep_of_indecomposable M hM hfd
  refine ⟨(a, b), ⟨hab, ⟨e⟩⟩, ?_⟩
  rintro ⟨c, d⟩ ⟨hcd, ⟨e'⟩⟩
  have h := (LineQuiver.nonempty_intervalRep_iso_iff hab hcd).mp ⟨e.symm ≪≫ e'⟩
  exact Prod.ext h.1.symm h.2.symm

/-- Equivalence between `Interval n` and the positive roots of the Tits form of
`TauCeti.LineQuiver n`. -/
noncomputable def intervalEquivPositiveTitsRoot (n : ℕ) :
    Interval n ≃ {d : LineQuiver n → ℤ // 0 ≤ d ∧ titsForm (LineQuiver n) d = 1} where
  toFun I := ⟨intervalIndicatorVector I, (titsForm_lineQuiver_eq_one_iff n _).mpr ⟨I, rfl⟩⟩
  invFun d := Classical.choose ((titsForm_lineQuiver_eq_one_iff n d.1).mp d.2)
  left_inv I := by
    let hex := (titsForm_lineQuiver_eq_one_iff n (intervalIndicatorVector I)).mp
      ((titsForm_lineQuiver_eq_one_iff n _).mpr ⟨I, rfl⟩)
    have hspec := Classical.choose_spec hex
    exact Interval.ext_contains fun j ↦ by
      have hj := congrFun hspec (lineQuiverVertexEquiv n j)
      simp only [intervalIndicatorVector, Equiv.symm_apply_apply] at hj
      by_cases hI : Interval.contains I j <;>
        by_cases hK : Interval.contains (Classical.choose hex) j <;> simp [hI, hK] at hj ⊢
  right_inv d := Subtype.ext (Classical.choose_spec
    ((titsForm_lineQuiver_eq_one_iff n d.1).mp d.2)).symm

/-- **Theorem 2.2 (Part 2a)**: explicit equivalence between isomorphism classes of
finite-dimensional indecomposable representations of `TauCeti.LineQuiver n` and `Interval n`. -/
noncomputable def indecomposableLineQuiverEquivInterval (k : Type u) [Field k] (n : ℕ) :
    Skeleton (ObjectProperty.FullSubcategory
        (fun M : QuiverRep.{u, 0, 0, max u t} k (LineQuiver n) ↦
          IsFinDim k (LineQuiver n) M ∧ Indecomposable M)) ≃
      Interval n :=
  (gabrielIndecomposableEquivPositiveRoot.{u, 0, 0, t} (k := k)
    (titsForm_lineQuiver_posDef n)).trans (intervalEquivPositiveTitsRoot n).symm

/-- The Bourbaki simple roots of type $A_n$ are `ℤ`-linearly independent. -/
theorem linearIndependent_typeASimpleIndex_root (n : ℕ) :
    LinearIndependent ℤ fun i : Fin n ↦
      (typeASimplyConnectedRootDatum n).root (typeASimpleIndex n i) := by
  have hli := (typeASimplyConnectedBase n).linearIndepOn_root
  let f : Fin n → (typeASimplyConnectedBase n).support :=
    fun i ↦ ⟨typeASimpleIndex n i, mem_typeASimplyConnectedBase_support.mpr (by simp [i.isLt])⟩
  exact hli.comp f fun _ _ h ↦ typeASimpleIndex_injective (congrArg Subtype.val h)

private theorem sum_typeASimpleSupport {α : Type*} [AddCommMonoid α] (m : ℕ)
    (f : Fin (m * (m + 1)) → α) :
    ∑ r ∈ (typeASimplyConnectedBase m).support, f r = ∑ r : Fin m, f (typeASimpleIndex m r) :=
  Finset.sum_bij (fun r hr ↦ ⟨r.val, mem_typeASimplyConnectedBase_support.mp hr⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun r _ ↦ ⟨typeASimpleIndex m r,
      mem_typeASimplyConnectedBase_support.mpr (by simp [r.isLt]), Fin.ext (by simp)⟩)
    (fun _ _ ↦ congrArg f (Fin.ext (by simp)))

private theorem root_typeAIndexEquiv_eq_sum_simple {n : ℕ} {p : TypeAIndex n}
    (hp : p.val.1 < p.val.2) :
    (typeASimplyConnectedRootDatum n).root (typeAIndexEquiv n p) =
      ∑ r ∈ (typeASimplyConnectedBase n).support,
        (if p.val.1.val ≤ r.val ∧ r.val < p.val.2.val then (1 : ℤ) else 0) •
          (typeASimplyConnectedRootDatum n).root r := by
  rw [sum_typeASimpleSupport]; funext k; rw [Finset.sum_apply, root_typeAIndexEquiv]
  let w : ℕ → ℤ := fun a ↦ (if a = k.val then 1 else 0) - (if a = k.val + 1 then 1 else 0)
  have hterm (r : Fin n) :
      ((if p.val.1.val ≤ (typeASimpleIndex n r).val ∧ (typeASimpleIndex n r).val < p.val.2.val
          then (1 : ℤ) else 0) • (typeASimplyConnectedRootDatum n).root (typeASimpleIndex n r)) k =
      if p.val.1.val ≤ r.val ∧ r.val < p.val.2.val then w r.val - w (r.val + 1) else 0 := by
    have hidx : typeAIndexEquiv n ⟨(r.castSucc, r.succ), by simp [Fin.ext_iff]⟩ =
        typeASimpleIndex n r := (typeAIndexEquiv n).symm.injective (by
      rw [Equiv.symm_apply_apply, typeAIndexEquiv_symm_typeASimpleIndex]; rfl)
    rw [Pi.smul_apply, smul_eq_mul, typeASimpleIndex_val, ← hidx, root_typeAIndexEquiv]
    by_cases h : p.val.1.val ≤ r.val ∧ r.val < p.val.2.val <;>
      simp [h, w, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  simp_rw [hterm, ← Finset.sum_filter]
  have hIco : ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ p.val.1.val ≤ r.val ∧ r.val < p.val.2.val),
      (w r.val - w (r.val + 1)) = ∑ r ∈ Finset.Ico p.val.1.val p.val.2.val, (w r - w (r + 1)) :=
    Finset.sum_bij (fun r _ ↦ r.val) (fun r hr ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hr).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun a ha ↦ ⟨⟨a, by have := (Finset.mem_Ico.mp ha).2; have := p.val.2.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp ha⟩, rfl⟩) (fun _ _ ↦ rfl)
  rw [hIco, Finset.sum_Ico_eq_sum_range]
  have hsub : p.val.1.val + (p.val.2.val - p.val.1.val) = p.val.2.val := by
    have : p.val.1.val < p.val.2.val := hp; omega
  rw [show (∑ t ∈ Finset.range (p.val.2.val - p.val.1.val),
      (w (p.val.1.val + t) - w (p.val.1.val + t + 1))) = w p.val.1.val - w p.val.2.val by
    simpa [Nat.add_zero, Nat.add_assoc, hsub] using
      Finset.sum_range_sub' (fun t ↦ w (p.val.1.val + t)) (p.val.2.val - p.val.1.val)]
  simp [w, Fin.ext_iff]

private theorem isPos_typeASimplyConnectedBase_typeAIndexEquiv_iff {n : ℕ} (p : TypeAIndex n) :
    (typeASimplyConnectedBase n).IsPos (typeAIndexEquiv n p) ↔ p.val.1 < p.val.2 := by
  have hpos_of_lt : ∀ {q : TypeAIndex n}, q.val.1 < q.val.2 →
      0 < (typeASimplyConnectedBase n).height (typeAIndexEquiv n q) := fun {q} hq ↦ by
    rw [(typeASimplyConnectedBase n).height_eq_sum (root_typeAIndexEquiv_eq_sum_simple hq),
      sum_typeASimpleSupport]
    have hlt : q.val.1.val < q.val.2.val := hq
    let r₀ : Fin n := ⟨q.val.1.val, by have := q.val.2.isLt; omega⟩
    have h1 : (1 : ℤ) ≤ ∑ r : Fin n, if q.val.1.val ≤ (typeASimpleIndex n r).val ∧
        (typeASimpleIndex n r).val < q.val.2.val then 1 else 0 := by
      calc (1 : ℤ)
        _ = if q.val.1.val ≤ (typeASimpleIndex n r₀).val ∧
              (typeASimpleIndex n r₀).val < q.val.2.val then 1 else 0 := by simp [r₀, hlt]
        _ ≤ ∑ r : Fin n, if q.val.1.val ≤ (typeASimpleIndex n r).val ∧
              (typeASimpleIndex n r).val < q.val.2.val then 1 else 0 :=
          Finset.single_le_sum (f := fun r : Fin n ↦ if q.val.1.val ≤ (typeASimpleIndex n r).val ∧
            (typeASimpleIndex n r).val < q.val.2.val then (1 : ℤ) else 0)
            (fun _ _ ↦ by split_ifs <;> omega) (Finset.mem_univ r₀)
    omega
  refine ⟨fun hp ↦ ?_, fun hlt ↦ (typeASimplyConnectedBase n).isPos_iff.mpr (hpos_of_lt hlt)⟩
  by_contra hle
  have hgt : p.val.2 < p.val.1 := lt_of_le_of_ne (not_lt.mp hle) p.2.symm
  let q : TypeAIndex n := ⟨(p.val.2, p.val.1), p.2.symm⟩
  have hqgt : q.val.1 < q.val.2 := hgt
  have hneg : (typeASimplyConnectedRootDatum n).root (typeAIndexEquiv n p) =
      ∑ r ∈ (typeASimplyConnectedBase n).support,
        (-(if q.val.1.val ≤ r.val ∧ r.val < q.val.2.val then (1 : ℤ) else 0)) •
          (typeASimplyConnectedRootDatum n).root r := by
    simp_rw [neg_smul, Finset.sum_neg_distrib, ← root_typeAIndexEquiv_eq_sum_simple hqgt]
    funext k; simp [root_typeAIndexEquiv, q]
  have hht := (typeASimplyConnectedBase n).height_eq_sum hneg
  rw [Finset.sum_neg_distrib,
    ← (typeASimplyConnectedBase n).height_eq_sum (root_typeAIndexEquiv_eq_sum_simple hqgt)] at hht
  have hpos := (typeASimplyConnectedBase n).isPos_iff.mp hp
  have hposq := hpos_of_lt hqgt
  omega

/-- Equivalence between `Interval n` and the positive roots of the pinned simply connected root
datum of type $A_n$. -/
def intervalEquivPosRootsTypeA (n : ℕ) :
    Interval n ≃ {r : Fin (n * (n + 1)) //
      r ∈ posRoots (typeASimplyConnectedRootDatum n) (typeASimplyConnectedBase n)} where
  toFun I :=
    let p : TypeAIndex n := ⟨(Interval.birth I, Interval.death I), (Interval.birth_lt_death I).ne⟩
    ⟨typeAIndexEquiv n p, (mem_posRoots _ _ _).mpr
      ((isPos_typeASimplyConnectedBase_typeAIndexEquiv_iff p).mpr (Interval.birth_lt_death I))⟩
  invFun r :=
    let p := (typeAIndexEquiv n).symm r.1
    have hp : p.val.1 < p.val.2 := by
      have hpos := (mem_posRoots _ _ r.1).mp r.2
      rw [← Equiv.apply_symm_apply (typeAIndexEquiv n) r.1,
        isPos_typeASimplyConnectedBase_typeAIndexEquiv_iff] at hpos
      exact hpos
    Interval.mk' p.val.1 p.val.2 hp
  left_inv I := by ext <;> simp [Interval.mk'_def, Interval.birth_def, Interval.death_def]
  right_inv r := by ext; simp [Interval.mk'_def, Interval.birth_def, Interval.death_def]

/-- **Theorem 2.2 (Part 2b)**: explicit equivalence between isomorphism classes of
finite-dimensional indecomposable representations of `TauCeti.LineQuiver n` and positive roots of
the root system of type $A_n$. -/
noncomputable def indecomposableLineQuiverEquivPosRootsTypeA (k : Type u) [Field k] (n : ℕ) :
    Skeleton (ObjectProperty.FullSubcategory
        (fun M : QuiverRep.{u, 0, 0, max u t} k (LineQuiver n) ↦
          IsFinDim k (LineQuiver n) M ∧ Indecomposable M)) ≃
      {r : Fin (n * (n + 1)) //
        r ∈ posRoots (typeASimplyConnectedRootDatum n) (typeASimplyConnectedBase n)} :=
  (indecomposableLineQuiverEquivInterval.{u, t} k n).trans (intervalEquivPosRootsTypeA n)

/-- Gabriel's bijection sends the isomorphism class of `intervalRepOfInterval k I` back to `I`. -/
@[simp]
theorem indecomposableLineQuiverEquivInterval_intervalRep (k : Type u) [Field k] {n : ℕ}
    (I : Interval n) :
    indecomposableLineQuiverEquivInterval.{u, 0} k n (toSkeleton ⟨intervalRepOfInterval k I,
      isFinDim_intervalRepOfInterval k I, indecomposable_intervalRepOfInterval k I⟩) = I := by
  dsimp [indecomposableLineQuiverEquivInterval]; rw [Equiv.symm_apply_eq]; ext v
  obtain ⟨j, rfl⟩ := (lineQuiverVertexEquiv n).surjective v
  have h1 := congrFun (coe_gabrielIndecomposableEquivPositiveRoot_apply.{u, 0, 0, 0} (k := k)
    (titsForm_lineQuiver_posDef n) (toSkeleton ⟨intervalRepOfInterval k I,
      isFinDim_intervalRepOfInterval k I, indecomposable_intervalRepOfInterval k I⟩))
    (lineQuiverVertexEquiv n j)
  rw [isoClassDimVector_toSkeleton _ (isFinDim_iff.mp (isFinDim_intervalRepOfInterval k I))
    (indecomposable_intervalRepOfInterval k I)] at h1
  change ((gabrielIndecomposableEquivPositiveRoot.{u, 0, 0, 0} (k := k)
      (titsForm_lineQuiver_posDef n) (toSkeleton ⟨intervalRepOfInterval k I,
        isFinDim_intervalRepOfInterval k I, indecomposable_intervalRepOfInterval k I⟩)).1
      (lineQuiverVertexEquiv n j)) = intervalIndicatorVector I (lineQuiverVertexEquiv n j)
  rw [h1]; dsimp only; rw [dimVector_intervalRepOfInterval]
  simp only [intervalIndicatorVector, Equiv.symm_apply_apply]; split_ifs <;> simp

/-- Gabriel's bijection sends the isomorphism class of `intervalRepOfInterval k I` to the
corresponding positive root of type $A_n$. -/
@[simp]
theorem indecomposableLineQuiverEquivPosRootsTypeA_intervalRep (k : Type u) [Field k] {n : ℕ}
    (I : Interval n) :
    indecomposableLineQuiverEquivPosRootsTypeA.{u, 0} k n (toSkeleton ⟨intervalRepOfInterval k I,
      isFinDim_intervalRepOfInterval k I, indecomposable_intervalRepOfInterval k I⟩) =
      intervalEquivPosRootsTypeA n I := by
  dsimp [indecomposableLineQuiverEquivPosRootsTypeA]
  rw [indecomposableLineQuiverEquivInterval_intervalRep]

/-- Under the bijection of Theorem 2.2, the positive root attached to an interval representation
$\mathbbm{k}[i, j)$ equals the expansion of its dimension vector in the simple root basis. -/
theorem root_intervalEquivPosRootsTypeA_eq_sum_dimVector (k : Type*) [Field k] {n : ℕ}
    (I : Interval n) :
    (typeASimplyConnectedRootDatum n).root (intervalEquivPosRootsTypeA n I).1 =
      ∑ i : Fin n,
        (dimVector (intervalRepOfInterval k I) (lineQuiverVertexEquiv n i) : ℤ) •
          (typeASimplyConnectedRootDatum n).root (typeASimpleIndex n i) := by
  dsimp [intervalEquivPosRootsTypeA]
  rw [root_typeAIndexEquiv_eq_sum_simple (Interval.birth_lt_death I), sum_typeASimpleSupport]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dimVector_intervalRepOfInterval]
  simp only [Interval.contains_def, Fin.le_def, Fin.lt_def, Fin.val_castSucc, typeASimpleIndex_val]
  split_ifs <;> simp

end TypeAGabriel

end Papers.arxiv_2602_09011
