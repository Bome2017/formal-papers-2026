module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huanyi Zhou, "Asymptotic Rank of Weighted
   Graph Tensors via Completely Positive Bounds", arXiv:2610.34273,
   https://arxiv.org/abs/2610.34273. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.BigOperators
public import PaperLib.Optimization.Conic.StrongDuality
public import Papers.arxiv_2610_34273.CompleteGraph

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Data.Matrix.Mul
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.1–5.3 & Section 1 (`thm:weighted-main`, `cor:intro-graph`): Completely Positive Covers

This module formalizes Section 5.1–5.3 (Lemma 5.1 `lem:quadratic-spectral-constraint`,
Definition 5.2 `def:cp-cover`, Proposition 5.3 `prop:cp-duality`, Lemma 5.4
`lem:spectral-triangle`, Definition 5.5 `def:path-cp-bound`, and Theorem 5.6 `thm:weighted-cp`)
together with Section 1 Theorem 1.2 (`thm:weighted-main`) and Corollary 1.3 (`cor:intro-graph`) of
Huanyi Zhou, *Asymptotic Rank of Weighted Graph Tensors via Completely Positive Bounds*
(`arXiv:2610.34273`).
-/

public section

namespace Papers.arxiv_2610_34273

open PaperLib Matrix
open scoped RealInnerProductSpace

/-! ### Leg-Grouping Calculus on `TensorArray` and `TensorSemiring` -/

/-- Grouped dimension `∏_{u : g u = i} dims u` on leg `i : Fin n` (`1` when the fiber is empty). -/
@[expose] def groupedDim {A n : ℕ} (g : Fin A → Fin n) (dims : Fin A → ℕ) (i : Fin n) : ℕ :=
  ∏ u : {u : Fin A // g u = i}, dims u.1

theorem groupedDim_pos {A n : ℕ} (g : Fin A → Fin n) {dims : Fin A → ℕ}
    (hpos : ∀ u, 0 < dims u) (i : Fin n) : 0 < groupedDim g dims i :=
  Finset.prod_pos fun u _ ↦ hpos u.1

/-- Canonical bijection between grouped coordinates `Fin (groupedDim g dims i)` and fiber tuples
`∀ u : {u : Fin A // g u = i}, Fin (dims u.1)`. -/
@[expose] noncomputable def groupedCoordEquiv {A n : ℕ} (g : Fin A → Fin n) (dims : Fin A → ℕ)
    (i : Fin n) :
    Fin (groupedDim g dims i) ≃ (∀ u : {u : Fin A // g u = i}, Fin (dims u.1)) :=
  (finCongr (by simp [groupedDim])).trans (Fintype.equivFin _).symm

/-- Ungroup a grouped coordinate tuple `idx : ∀ i : Fin n, Fin (groupedDim g dims i)` into an
`A`-leg coordinate tuple `∀ u : Fin A, Fin (dims u)`. -/
@[expose] noncomputable def ungroupIdx {A n : ℕ} (g : Fin A → Fin n) (dims : Fin A → ℕ)
    (idx : ∀ i : Fin n, Fin (groupedDim g dims i)) : ∀ u : Fin A, Fin (dims u) :=
  fun u ↦ groupedCoordEquiv g dims (g u) (idx (g u)) ⟨u, rfl⟩

/-- Group an `A`-leg coordinate tuple `raw : ∀ u : Fin A, Fin (dims u)` into a grouped coordinate
tuple `∀ i : Fin n, Fin (groupedDim g dims i)`. -/
@[expose] noncomputable def groupIdx {A n : ℕ} (g : Fin A → Fin n) (dims : Fin A → ℕ)
    (raw : ∀ u : Fin A, Fin (dims u)) : ∀ i : Fin n, Fin (groupedDim g dims i) :=
  fun i ↦ (groupedCoordEquiv g dims i).symm (fun u ↦ raw u.1)

@[simp]
theorem ungroupIdx_groupIdx {A n : ℕ} (g : Fin A → Fin n) (dims : Fin A → ℕ)
    (raw : ∀ u : Fin A, Fin (dims u)) :
    ungroupIdx g dims (groupIdx g dims raw) = raw := by
  funext u
  simp [ungroupIdx, groupIdx]

@[simp]
theorem groupIdx_ungroupIdx {A n : ℕ} (g : Fin A → Fin n) (dims : Fin A → ℕ)
    (idx : ∀ i : Fin n, Fin (groupedDim g dims i)) :
    groupIdx g dims (ungroupIdx g dims idx) = idx := by
  funext i
  dsimp [groupIdx, ungroupIdx]
  have hfn : (fun u : {u : Fin A // g u = i} ↦
      groupedCoordEquiv g dims (g u.1) (idx (g u.1)) ⟨u.1, rfl⟩) =
      groupedCoordEquiv g dims i (idx i) := by
    funext ⟨u, hu⟩
    subst hu
    rfl
  rw [hfn, Equiv.symm_apply_apply]

/-- Equivalence between grouped index tuples and ungrouped index tuples. -/
@[expose] noncomputable def ungroupEquiv {A n : ℕ} (g : Fin A → Fin n) (dims : Fin A → ℕ) :
    (∀ i : Fin n, Fin (groupedDim g dims i)) ≃ (∀ u : Fin A, Fin (dims u)) where
  toFun := ungroupIdx g dims
  invFun := groupIdx g dims
  left_inv := groupIdx_ungroupIdx g dims
  right_inv := ungroupIdx_groupIdx g dims

private theorem prod_fiber_eq {M : Type*} [CommMonoid M] {A n : ℕ} (g : Fin A → Fin n)
    (f : Fin A → M) :
    (∏ i : Fin n, ∏ u : {u : Fin A // g u = i}, f u.1) = ∏ u : Fin A, f u :=
  (Fintype.prod_sigma (f := fun p : Σ i : Fin n, {u : Fin A // g u = i} ↦ f p.2.1)).symm.trans
    (Fintype.prod_equiv (Equiv.sigmaFiberEquiv g) (fun p ↦ f p.2.1) f (fun _ ↦ rfl))

/-- Leg-grouped tensor array obtained from `T : TensorArray A R` along `g : Fin A → Fin n`. -/
@[expose] noncomputable def groupLegsArray {R : Type*} {A n : ℕ} (g : Fin A → Fin n)
    (T : TensorArray A R) : TensorArray n R where
  dims := groupedDim g T.dims
  dims_pos := groupedDim_pos g T.dims_pos
  entry idx := T.entry (ungroupIdx g T.dims idx)

theorem groupLegsArray_isNonzero_iff {R : Type*} [Zero R] {A n : ℕ} (g : Fin A → Fin n)
    {T : TensorArray A R} :
    (groupLegsArray g T).IsNonzero ↔ T.IsNonzero := by
  rw [PaperLib.TensorArray.isNonzero_iff, PaperLib.TensorArray.isNonzero_iff]
  constructor
  · rintro ⟨idx, hnz⟩
    exact ⟨ungroupIdx g T.dims idx, hnz⟩
  · rintro ⟨raw, hnz⟩
    exact ⟨groupIdx g T.dims raw, by simpa [groupLegsArray] using hnz⟩

theorem groupLegsArray_coordPermEquiv {R : Type*} {A n : ℕ} (g : Fin A → Fin n)
    {T₁ T₂ : TensorArray A R} (h : T₁.CoordPermEquiv T₂) :
    (groupLegsArray g T₁).CoordPermEquiv (groupLegsArray g T₂) := by
  obtain ⟨σ, hσ⟩ := h
  unfold groupLegsArray
  refine ⟨fun i ↦ (groupedCoordEquiv g T₂.dims i).trans
    ((Equiv.piCongrRight fun (u : {u : Fin A // g u = i}) ↦ σ u.1).trans
      (groupedCoordEquiv g T₁.dims i).symm), fun idx ↦ ?_⟩
  rw [hσ (ungroupIdx g T₂.dims idx)]
  congr 1
  funext u
  dsimp only [ungroupIdx, Equiv.trans_apply]
  rw [Equiv.apply_symm_apply]
  rfl

theorem groupLegsArray_restrictsTo {R : Type*} [CommSemiring R] {A n : ℕ} (g : Fin A → Fin n)
    {S T : TensorArray A R} (h : S.RestrictsTo T) :
    (groupLegsArray g S).RestrictsTo (groupLegsArray g T) := by
  rcases S with ⟨sdims, shpos, sentry⟩
  obtain ⟨L, hL⟩ := h
  have hent_S : (T.applyLocal shpos L).entry = sentry := by
    change TensorArray.mk sdims shpos (T.applyLocal shpos L).entry =
      TensorArray.mk sdims shpos sentry at hL
    injection hL
  unfold groupLegsArray
  dsimp only
  let L_grp : ∀ i : Fin n,
      Matrix (Fin (groupedDim g sdims i)) (Fin (groupedDim g T.dims i)) R := fun i ↦
    Matrix.of fun x y ↦
      ∏ u : {u : Fin A // g u = i},
        L u.1 (groupedCoordEquiv g sdims i x u) (groupedCoordEquiv g T.dims i y u)
  refine ⟨L_grp, congrArg (TensorArray.mk _ _) (funext fun idx ↦ ?_)⟩
  have hterm : ∀ y : ∀ i : Fin n, Fin (groupedDim g T.dims i),
      T.entry (ungroupIdx g T.dims y) * (∏ i : Fin n, L_grp i (idx i) (y i)) =
        T.entry (ungroupEquiv g T.dims y) *
          ∏ u : Fin A, L u (ungroupIdx g sdims idx u) (ungroupEquiv g T.dims y u) := by
    intro y
    congr 1
    have h1 : (∏ i : Fin n, L_grp i (idx i) (y i)) =
        ∏ i : Fin n, ∏ u : {u : Fin A // g u = i},
          L u.1 (ungroupIdx g sdims idx u.1) (ungroupIdx g T.dims y u.1) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only [L_grp]
      simp only [Matrix.of_apply]
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      rcases u with ⟨u, hu⟩
      subst hu
      rfl
    exact h1.trans <|
      prod_fiber_eq g fun u ↦ L u (ungroupIdx g sdims idx u) (ungroupIdx g T.dims y u)
  exact (Fintype.sum_equiv (ungroupEquiv g T.dims) _ _ hterm).trans
    (congrFun hent_S (ungroupIdx g sdims idx))

theorem groupLegsArray_kroneckerMul_coordPermEquiv {R : Type*} [CommSemiring R] {A n : ℕ}
    (g : Fin A → Fin n) (T₁ T₂ : TensorArray A R) :
    (groupLegsArray g (T₁.kroneckerMul T₂)).CoordPermEquiv
      ((groupLegsArray g T₁).kroneckerMul (groupLegsArray g T₂)) := by
  let zipPi (i : Fin n) :
      ((∀ u : {u : Fin A // g u = i}, Fin (T₁.dims u.1)) ×
       (∀ u : {u : Fin A // g u = i}, Fin (T₂.dims u.1))) ≃
      (∀ u : {u : Fin A // g u = i}, Fin (T₁.dims u.1) × Fin (T₂.dims u.1)) :=
    { toFun := fun pq u ↦ (pq.1 u, pq.2 u)
      invFun := fun f ↦ (fun u ↦ (f u).1, fun u ↦ (f u).2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let σ : ∀ i : Fin n,
      Fin (groupedDim g T₁.dims i * groupedDim g T₂.dims i) ≃
        Fin (groupedDim g (fun d ↦ T₁.dims d * T₂.dims d) i) := fun i ↦
    finProdFinEquiv.symm.trans <|
      (Equiv.prodCongr (groupedCoordEquiv g T₁.dims i) (groupedCoordEquiv g T₂.dims i)).trans <|
        (zipPi i).trans <|
          (Equiv.piCongrRight fun (u : {u : Fin A // g u = i}) ↦ finProdFinEquiv).trans
            (groupedCoordEquiv g (fun d ↦ T₁.dims d * T₂.dims d) i).symm
  refine ⟨σ, fun idx ↦ ?_⟩
  refine (PaperLib.TensorArray.kroneckerMul_entry
      (groupLegsArray g T₁) (groupLegsArray g T₂) idx).trans
    (Eq.trans ?_ (PaperLib.TensorArray.kroneckerMul_entry T₁ T₂ _).symm)
  have h1 : ∀ u : Fin A,
      ungroupIdx g (T₁.kroneckerMul T₂).dims (fun d ↦ σ d (idx d)) u =
        finProdFinEquiv
          (ungroupIdx g T₁.dims (fun d ↦ (finProdFinEquiv.symm (idx d)).1) u,
           ungroupIdx g T₂.dims (fun d ↦ (finProdFinEquiv.symm (idx d)).2) u) := by
    intro u
    change (groupedCoordEquiv g (fun d ↦ T₁.dims d * T₂.dims d) (g u))
      ((groupedCoordEquiv g (fun d ↦ T₁.dims d * T₂.dims d) (g u)).symm
        ((Equiv.piCongrRight fun _ ↦ finProdFinEquiv)
          (zipPi (g u)
            (((groupedCoordEquiv g T₁.dims (g u)).prodCongr
              (groupedCoordEquiv g T₂.dims (g u)))
              (finProdFinEquiv.symm (idx (g u))))))) ⟨u, rfl⟩ = _
    rw [Equiv.apply_symm_apply]
    rfl
  exact congrArg₂ (· * ·)
    (congrArg T₁.entry (funext fun u ↦
      ((congrArg (fun x ↦ (finProdFinEquiv.symm x).1) (h1 u)).trans
        (congrArg Prod.fst (Equiv.symm_apply_apply finProdFinEquiv _))).symm))
    (congrArg T₂.entry (funext fun u ↦
      ((congrArg (fun x ↦ (finProdFinEquiv.symm x).2) (h1 u)).trans
        (congrArg Prod.snd (Equiv.symm_apply_apply finProdFinEquiv _))).symm))

/-- Leg-grouping map on `TensorSemiring A F → TensorSemiring n F`. -/
@[expose] noncomputable def groupLegs {F : Type*} [Field F] {A n : ℕ} (g : Fin A → Fin n) :
    TensorSemiring A F → TensorSemiring n F
  | Option.none => 0
  | Option.some q =>
    Option.some <| Quotient.lift
      (fun T : {X : TensorArray A F // X.IsNonzero} ↦
        ⟦⟨groupLegsArray g T.1, (groupLegsArray_isNonzero_iff g).mpr T.2⟩⟧)
      (fun _ _ h ↦ Quotient.sound (groupLegsArray_coordPermEquiv g h))
      q

@[simp]
theorem groupLegs_zero {F : Type*} [Field F] {A n : ℕ} (g : Fin A → Fin n) :
    groupLegs g (0 : TensorSemiring A F) = 0 := rfl

theorem groupLegs_ofArray {F : Type*} [Field F] {A n : ℕ} (g : Fin A → Fin n)
    (T : TensorArray A F) :
    groupLegs g (ofArray T) = ofArray (groupLegsArray g T) := by
  by_cases hT : T.IsNonzero
  · have hgrp : (groupLegsArray g T).IsNonzero := (groupLegsArray_isNonzero_iff g).mpr hT
    have h1 : ofArray T = Option.some ⟦⟨T, hT⟩⟧ :=
      PaperLib.TensorSemiring.ofArray_eq_some hT
    have h2 : ofArray (groupLegsArray g T) = Option.some ⟦⟨groupLegsArray g T, hgrp⟩⟧ :=
      PaperLib.TensorSemiring.ofArray_eq_some hgrp
    rw [h1, h2]
    rfl
  · have h0 : ofArray T = 0 := PaperLib.TensorSemiring.ofArray_eq_zero_iff.mpr hT
    have hg0 : ofArray (groupLegsArray g T) = 0 :=
      PaperLib.TensorSemiring.ofArray_eq_zero_iff.mpr (mt (groupLegsArray_isNonzero_iff g).mp hT)
    rw [h0, hg0, groupLegs_zero]

theorem groupLegs_ne_zero_iff {F : Type*} [Field F] {A n : ℕ} (g : Fin A → Fin n)
    {X : TensorSemiring A F} :
    groupLegs g X ≠ 0 ↔ X ≠ 0 := by
  by_cases hX : X = 0
  · subst hX; simp
  · obtain ⟨T, hT, rfl⟩ := PaperLib.TensorSemiring.exists_rep_of_ne_zero hX
    rw [groupLegs_ofArray]
    refine iff_of_true ?_ hX
    intro hg0
    exact (PaperLib.TensorSemiring.ofArray_eq_zero_iff.mp hg0)
      ((groupLegsArray_isNonzero_iff g).mpr hT)

theorem groupLegs_mono {F : Type*} [Field F] {A n : ℕ} (g : Fin A → Fin n)
    {X Y : TensorSemiring A F} (h : X ≤ Y) :
    groupLegs g X ≤ groupLegs g Y := by
  rcases X with _ | qX <;> rcases Y with _ | qY
  · exact le_rfl
  · exact PaperLib.TensorSemiring.zero_le_all _
  · exact False.elim h
  · obtain ⟨TX, rfl⟩ := Quotient.exists_rep qX
    obtain ⟨TY, rfl⟩ := Quotient.exists_rep qY
    exact groupLegsArray_restrictsTo g h

theorem groupLegs_one {F : Type*} [Field F] {A n : ℕ}
    (g : Fin A → Fin n) :
    groupLegs g (1 : TensorSemiring A F) = 1 := by
  have h1A : (1 : TensorSemiring A F) =
      PaperLib.TensorSemiring.ofArray (PaperLib.TensorArray.diagArray A 1 Nat.one_pos) :=
    PaperLib.TensorSemiring.diagTensor_pos Nat.one_pos
  have h1n : (1 : TensorSemiring n F) =
      PaperLib.TensorSemiring.ofArray (PaperLib.TensorArray.diagArray n 1 Nat.one_pos) :=
    PaperLib.TensorSemiring.diagTensor_pos Nat.one_pos
  have hg : groupLegs g (PaperLib.TensorSemiring.ofArray
      (PaperLib.TensorArray.diagArray (R := F) A 1 Nat.one_pos)) = _ :=
    groupLegs_ofArray g (PaperLib.TensorArray.diagArray (R := F) A 1 Nat.one_pos)
  rw [h1A, h1n, hg]
  refine PaperLib.TensorSemiring.ofArray_eq_of_coordPermEquiv ?_
  have hd1 : ∀ i : Fin n,
      (groupLegsArray g (PaperLib.TensorArray.diagArray (R := F) A 1 Nat.one_pos)).dims i =
        (PaperLib.TensorArray.diagArray (R := F) n 1 Nat.one_pos).dims i :=
    fun i ↦ by dsimp [groupLegsArray, groupedDim]; simp
  refine ⟨fun i ↦ finCongr (hd1 i).symm, fun idx ↦ ?_⟩
  exact (PaperLib.TensorArray.diagArray_one_entry n idx).trans
    (PaperLib.TensorArray.diagArray_one_entry A _).symm

theorem groupLegs_mul {F : Type*} [Field F] {A n : ℕ} (g : Fin A → Fin n)
    (X Y : TensorSemiring A F) :
    groupLegs g (X * Y) = groupLegs g X * groupLegs g Y := by
  by_cases hX : X = 0
  · subst hX; simp
  · by_cases hY : Y = 0
    · subst hY; simp
    · obtain ⟨TX, _, rfl⟩ := PaperLib.TensorSemiring.exists_rep_of_ne_zero hX
      obtain ⟨TY, _, rfl⟩ := PaperLib.TensorSemiring.exists_rep_of_ne_zero hY
      rw [← PaperLib.TensorSemiring.ofArray_kroneckerMul, groupLegs_ofArray, groupLegs_ofArray,
        groupLegs_ofArray, ← PaperLib.TensorSemiring.ofArray_kroneckerMul]
      exact PaperLib.TensorSemiring.ofArray_eq_of_coordPermEquiv
        (groupLegsArray_kroneckerMul_coordPermEquiv g TX TY)

theorem groupLegs_pow {F : Type*} [Field F] {A n : ℕ}
    (g : Fin A → Fin n) (X : TensorSemiring A F) (N : ℕ) :
    groupLegs g (X ^ N) = (groupLegs g X) ^ N := by
  induction N with
  | zero => simp [groupLegs_one]
  | succ m ih => rw [pow_succ, groupLegs_mul, ih, pow_succ]

theorem groupLegs_prod {F : Type*} [Field F] {A n : ℕ}
    (g : Fin A → Fin n) {ι : Type*} (s : Finset ι) (f : ι → TensorSemiring A F) :
    groupLegs g (∏ x ∈ s, f x) = ∏ x ∈ s, groupLegs g (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [groupLegs_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, groupLegs_mul, ih, Finset.prod_insert ha]

theorem groupLegs_natCast_le {F : Type*} [Field F] {A n : ℕ} [NeZero A] [NeZero n]
    (g : Fin A → Fin n) (r : ℕ) :
    groupLegs g (r : TensorSemiring A F) ≤ (r : TensorSemiring n F) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · rw [PaperLib.TensorSemiring.natCast_eq_diagTensor, PaperLib.TensorSemiring.diagTensor_pos hr,
      PaperLib.TensorSemiring.natCast_eq_diagTensor, PaperLib.TensorSemiring.diagTensor_pos hr]
    have hg : groupLegs g (PaperLib.TensorSemiring.ofArray
        (PaperLib.TensorArray.diagArray (R := F) A r hr)) = _ :=
      groupLegs_ofArray g (PaperLib.TensorArray.diagArray (R := F) A r hr)
    rw [hg]
    refine PaperLib.TensorSemiring.ofArray_le_ofArray_of_restrictsTo ?_
    let DA := PaperLib.TensorArray.diagArray (R := F) A r hr
    let Dn := PaperLib.TensorArray.diagArray (R := F) n r hr
    let u₀ : Fin A := ⟨0, NeZero.pos A⟩
    let n₀ : Fin n := ⟨0, NeZero.pos n⟩
    let rDimsA : Fin A → ℕ := fun _ ↦ r
    let constDA (i : Fin n) (c : Fin r) : ∀ _ : {u : Fin A // g u = i}, Fin r := fun _ ↦ c
    let L : ∀ i : Fin n, Matrix (Fin (groupedDim g rDimsA i)) (Fin r) F :=
      fun i ↦ Matrix.of fun x c ↦
        if x = (groupedCoordEquiv g rDimsA i).symm (constDA i c) then 1 else 0
    refine ⟨L, congrArg (TensorArray.mk _ _) (funext fun idx ↦ ?_)⟩
    change (∑ j : Fin n → Fin r, Dn.entry j * ∏ i : Fin n, L i (idx i) (j i)) =
      DA.entry (ungroupIdx g rDimsA idx)
    let diagEmb : Fin r ↪ (Fin n → Fin r) :=
      ⟨fun c _ ↦ c, fun _ _ h ↦ congrFun h n₀⟩
    have hvanish : ∀ j : Fin n → Fin r, j ∉ Finset.univ.map diagEmb →
        Dn.entry j * (∏ i : Fin n, L i (idx i) (j i)) = 0 := by
      intro j hj
      have hjeq : Dn.entry j = if ∀ h : Fin n, j h = j ⟨0, NeZero.pos n⟩ then (1 : F) else 0 :=
        PaperLib.TensorArray.diagArray_entry_eq_ite hr j
      rw [hjeq, ifNeg, zero_mul]
      intro hall
      exact hj (Finset.mem_map.mpr ⟨j n₀, Finset.mem_univ _, funext fun i ↦ (hall i).symm⟩)
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map diagEmb))
      (fun j _ hj ↦ hvanish j hj), Finset.sum_map]
    have hDA_eq : DA.entry (ungroupIdx g rDimsA idx) =
        if ∀ u : Fin A, ungroupIdx g rDimsA idx u = ungroupIdx g rDimsA idx u₀ then (1 : F)
        else 0 :=
      PaperLib.TensorArray.diagArray_entry_eq_ite hr (ungroupIdx g rDimsA idx)
    rw [hDA_eq]
    set c₀ : Fin r := ungroupIdx g rDimsA idx u₀
    have hiff : (∀ u : Fin A, ungroupIdx g rDimsA idx u = c₀) ↔
        ∀ i : Fin n, idx i = (groupedCoordEquiv g rDimsA i).symm (constDA i c₀) := by
      constructor
      · intro hall i
        have h1 : groupedCoordEquiv g rDimsA i (idx i) = constDA i c₀ := by
          funext ⟨u, hu⟩; subst hu; exact hall u
        exact (groupedCoordEquiv g rDimsA i).eq_symm_apply.mpr h1
      · intro hall u
        dsimp [ungroupIdx]
        rw [hall (g u), Equiv.apply_symm_apply]
    by_cases hc : ∀ u : Fin A, ungroupIdx g rDimsA idx u = c₀
    · rw [ifPos hc, Finset.sum_eq_single c₀]
      · have hd1 : Dn.entry (diagEmb c₀) = 1 := by
          have heq := PaperLib.TensorArray.diagArray_entry_eq_ite (R := F) hr (diagEmb c₀)
          have hall0 : ∀ h : Fin n, diagEmb c₀ h = diagEmb c₀ ⟨0, NeZero.pos n⟩ := fun _ ↦ rfl
          rwa [ifPos hall0] at heq
        rw [hd1, one_mul]
        exact Finset.prod_eq_one fun i _ ↦ ifPos (hiff.mp hc i)
      · intro c _ hc_ne
        have hi0 : idx (g u₀) ≠ (groupedCoordEquiv g rDimsA (g u₀)).symm (constDA (g u₀) c) := by
          intro heq
          apply hc_ne
          have hval : c₀ = c := by
            dsimp [c₀, ungroupIdx]; rw [heq, Equiv.apply_symm_apply]
          exact hval.symm
        have hL0 : L (g u₀) (idx (g u₀)) (diagEmb c (g u₀)) = 0 := ifNeg hi0
        rw [Finset.prod_eq_zero (Finset.mem_univ (g u₀)) hL0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ifNeg hc]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      have hnot_all : ¬ ∀ i : Fin n,
          idx i = (groupedCoordEquiv g rDimsA i).symm (constDA i c) := by
        intro hall
        have hc_eq : c = c₀ := by
          dsimp [c₀, ungroupIdx]; rw [hall (g u₀), Equiv.apply_symm_apply]
        subst hc_eq; exact hc (hiff.mpr hall)
      push Not at hnot_all
      obtain ⟨i₁, hi₁⟩ := hnot_all
      have hL0 : L i₁ (idx i₁) (diagEmb c i₁) = 0 := ifNeg hi₁
      rw [Finset.prod_eq_zero (Finset.mem_univ i₁) hL0, mul_zero]

theorem tensorRank_groupLegs_le {F : Type*} [Field F] {A n : ℕ} [Fact (2 ≤ A)] [Fact (2 ≤ n)]
    (g : Fin A → Fin n) (X : TensorSemiring A F) :
    tensorRank (groupLegs g X) ≤ tensorRank X := by
  have : NeZero A := ⟨by have : 2 ≤ A := Fact.out; omega⟩
  have : NeZero n := ⟨by have : 2 ≤ n := Fact.out; omega⟩
  refine PaperLib.StrassenPreorder.abstractRank_le_iff.mpr ?_
  exact (groupLegs_mono g (PaperLib.StrassenPreorder.le_natCast_abstractRank X)).trans
    (groupLegs_natCast_le g (tensorRank X))

theorem asymptoticRank_groupLegs_le {F : Type*} [Field F] {A n : ℕ} [Fact (2 ≤ A)] [Fact (2 ≤ n)]
    (g : Fin A → Fin n) (X : TensorSemiring A F) :
    asymptoticRank (groupLegs g X) ≤ asymptoticRank X := by
  have : NeZero A := ⟨by have : 2 ≤ A := Fact.out; omega⟩
  have : NeZero n := ⟨by have : 2 ≤ n := Fact.out; omega⟩
  refine le_of_tendsto_of_tendsto
    (PaperLib.TensorSemiring.tendsto_asymptoticRank (groupLegs g X))
    (PaperLib.TensorSemiring.tendsto_asymptoticRank X)
    ((Filter.eventually_ge_atTop 1).mono fun N _ ↦ ?_)
  dsimp only
  rw [← groupLegs_pow g X N]
  refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (inv_nonneg.mpr (Nat.cast_nonneg N))
  exact_mod_cast tensorRank_groupLegs_le g (X ^ N)

/-- Grouping a binary edge `edgeTensor F A u v 2` across distinct blocks `g u ≠ g v` yields
`edgeTensor F n (g u) (g v) 2`. -/
theorem groupLegs_edgeTensor_of_ne {F : Type*} [Field F] {A n : ℕ} (g : Fin A → Fin n)
    {u v : Fin A} (hguv : g u ≠ g v) {q : ℕ} (hq : 0 < q) :
    groupLegs g (edgeTensor F A u v q) = edgeTensor F n (g u) (g v) q := by
  have huv : u ≠ v := fun h ↦ hguv (congrArg g h)
  rw [edgeTensor_pos F A u v hq, edgeTensor_pos F n (g u) (g v) hq, groupLegs_ofArray]
  refine PaperLib.TensorSemiring.ofArray_eq_of_coordPermEquiv ?_
  set EA := subsetGhzArray (F := F) A {u, v} q hq
  set En := subsetGhzArray (F := F) n {g u, g v} q hq
  have hu_mem : u ∈ ({u, v} : Finset (Fin A)) := Finset.mem_insert_self u {v}
  have hv_mem : v ∈ ({u, v} : Finset (Fin A)) :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
  have hgu_mem : g u ∈ ({g u, g v} : Finset (Fin n)) := Finset.mem_insert_self (g u) {g v}
  have hgv_mem : g v ∈ ({g u, g v} : Finset (Fin n)) :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self (g v))
  have hdim_eq : ∀ i : Fin n, groupedDim g EA.dims i = En.dims i := by
    intro i
    by_cases hiu : i = g u
    · subst hiu
      dsimp only [groupedDim, En]
      rw [subsetGhzArray_dims, ifPos hgu_mem,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨u, rfl⟩)]
      have h1 : EA.dims u = q := by simp [EA, hu_mem]
      have hrest : ∏ w ∈ Finset.univ.erase (⟨u, rfl⟩ : {w : Fin A // g w = g u}), EA.dims w.1 = 1 :=
        Finset.prod_eq_one fun w hw ↦ by
          have hwu : w.1 ≠ u := fun heq ↦ (Finset.ne_of_mem_erase hw) (Subtype.ext heq)
          have hwv : w.1 ≠ v := fun heq ↦ hguv (w.2.symm.trans (congrArg g heq))
          simp [EA, hwu, hwv]
      rw [h1, hrest, mul_one]
    · by_cases hiv : i = g v
      · subst hiv
        dsimp only [groupedDim, En]
        rw [subsetGhzArray_dims, ifPos hgv_mem,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨v, rfl⟩)]
        have h1 : EA.dims v = q := by simp [EA, hv_mem]
        have hrest : ∏ w ∈ Finset.univ.erase (⟨v, rfl⟩ : {w : Fin A // g w = g v}), EA.dims w.1 =
          1 :=
          Finset.prod_eq_one fun w hw ↦ by
            have hwv : w.1 ≠ v := fun heq ↦ (Finset.ne_of_mem_erase hw) (Subtype.ext heq)
            have hwu : w.1 ≠ u := fun heq ↦ hguv ((congrArg g heq).symm.trans w.2)
            simp [EA, hwu, hwv]
        rw [h1, hrest, mul_one]
      · dsimp only [groupedDim, En]
        have hnot : i ∉ ({g u, g v} : Finset (Fin n)) := by simp [hiu, hiv]
        rw [subsetGhzArray_dims, ifNeg hnot]
        exact Finset.prod_eq_one fun w _ ↦ by
          have hwu : w.1 ≠ u := fun heq ↦ hiu (w.2.symm.trans (congrArg g heq))
          have hwv : w.1 ≠ v := fun heq ↦ hiv (w.2.symm.trans (congrArg g heq))
          simp [EA, hwu, hwv]
  -- Build coordinate bijection σ_i : Fin (En.dims i) ≃ Fin (groupedDim g EA.dims i)!
  let σ : ∀ i : Fin n, Fin (En.dims i) ≃ Fin (groupedDim g EA.dims i) := fun i ↦
    if hiu : i = g u then
      { toFun := fun a ↦ (groupedCoordEquiv g EA.dims i).symm fun w ↦
          if hw : w.1 = u then
            Fin.cast (by simp [EA, En, hw, hiu, hu_mem, hgu_mem]) a
          else ⟨0, EA.dims_pos w.1⟩
        invFun := fun x ↦
          Fin.cast (by simp [EA, En, hiu, hu_mem, hgu_mem])
            (groupedCoordEquiv g EA.dims i x ⟨u, hiu.symm⟩)
        left_inv := fun a ↦ by simp
        right_inv := fun x ↦ by
          apply (groupedCoordEquiv g EA.dims i).injective
          rw [Equiv.apply_symm_apply]
          funext w
          by_cases hw : w.1 = u
          · have hweq : w = ⟨u, hiu.symm⟩ := Subtype.ext hw
            subst hweq; simp
          · have hwv : w.1 ≠ v :=
              fun heq ↦ hguv ((w.2.trans hiu).symm.trans (congrArg g heq))
            have hdim1 : EA.dims w.1 = 1 := by simp [EA, hw, hwv]
            ext; rw [difNeg hw]; dsimp; have := (groupedCoordEquiv g EA.dims i x w).2; omega }
    else if hiv : i = g v then
      { toFun := fun a ↦ (groupedCoordEquiv g EA.dims i).symm fun w ↦
          if hw : w.1 = v then
            Fin.cast (by simp [EA, En, hw, hiv, hv_mem, hgv_mem]) a
          else ⟨0, EA.dims_pos w.1⟩
        invFun := fun x ↦
          Fin.cast (by simp [EA, En, hiv, hv_mem, hgv_mem])
            (groupedCoordEquiv g EA.dims i x ⟨v, hiv.symm⟩)
        left_inv := fun a ↦ by simp
        right_inv := fun x ↦ by
          apply (groupedCoordEquiv g EA.dims i).injective
          rw [Equiv.apply_symm_apply]
          funext w
          by_cases hw : w.1 = v
          · have hweq : w = ⟨v, hiv.symm⟩ := Subtype.ext hw
            subst hweq; simp
          · have hwu : w.1 ≠ u :=
              fun heq ↦ hguv ((congrArg g heq).symm.trans (w.2.trans hiv))
            have hdim1 : EA.dims w.1 = 1 := by simp [EA, hwu, hw]
            ext; rw [difNeg hw]; dsimp; have := (groupedCoordEquiv g EA.dims i x w).2; omega }
    else
      finCongr (hdim_eq i).symm
  refine ⟨fun i ↦ (σ i).trans (finCongr rfl), fun idx ↦ ?_⟩
  change En.entry idx = EA.entry (ungroupIdx g EA.dims fun i ↦ σ i (idx i))
  rw [subsetGhzArray_entry_eq_ite hgu_mem hq, subsetGhzArray_entry_eq_ite hu_mem hq]
  have hval_u : (ungroupIdx g EA.dims (fun i ↦ σ i (idx i)) u).1 = (idx (g u)).1 := by
    dsimp [ungroupIdx, σ]
    rw [difPos rfl]
    simp
  have hval_v : (ungroupIdx g EA.dims (fun i ↦ σ i (idx i)) v).1 = (idx (g v)).1 := by
    dsimp [ungroupIdx, σ]
    rw [difNeg hguv.symm, difPos rfl]
    simp
  have hcond_iff : (∀ d ∈ ({g u, g v} : Finset (Fin n)), (idx d).1 = (idx (g u)).1) ↔
      (∀ w ∈ ({u, v} : Finset (Fin A)),
        (ungroupIdx g EA.dims (fun i ↦ σ i (idx i)) w).1 =
          (ungroupIdx g EA.dims (fun i ↦ σ i (idx i)) u).1) := by
    rw [hval_u]
    constructor
    · intro h w hw
      rcases Finset.mem_insert.mp hw with rfl | hwv
      · exact hval_u
      · rw [Finset.mem_singleton.mp hwv, hval_v]; exact h (g v) hgv_mem
    · intro h d hd
      rcases Finset.mem_insert.mp hd with rfl | hdv
      · rfl
      · rw [Finset.mem_singleton.mp hdv, ← hval_v]; exact h v hv_mem
  by_cases hc : ∀ d ∈ ({g u, g v} : Finset (Fin n)), (idx d).1 = (idx (g u)).1
  · rw [ifPos hc, ifPos (hcond_iff.mp hc)]
  · rw [ifNeg hc, ifNeg (mt hcond_iff.mpr hc)]

/-- Contiguous block partition map `Fin (∑ i, a i) → Fin n` assigning block `i` to the `a i` indices
in `[sectorOffset a i, sectorOffset a i + a i)`. -/
private theorem blockPartitionExists {n : ℕ} (a : Fin n → ℕ) (u : Fin (∑ i : Fin n, a i)) :
    ∃ i : Fin n, PaperLib.TensorArray.sectorOffset a i ≤ u.1 ∧
      u.1 < PaperLib.TensorArray.sectorOffset a i + a i := by
  classical
  have hne : (Finset.univ.filter fun i : Fin n ↦
      PaperLib.TensorArray.sectorOffset a i ≤ u.1).Nonempty := by
    have h0 : 0 < n := by
      by_contra hn0
      have h0' : n = 0 := by omega
      subst h0'
      exact Nat.not_lt_zero u.1 (by simpa using u.2)
    refine ⟨⟨0, h0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have h0_off : PaperLib.TensorArray.sectorOffset a ⟨0, h0⟩ = 0 :=
      Finset.sum_eq_zero fun t ht ↦ absurd (Finset.mem_filter.mp ht).2 (by simp [Fin.lt_def])
    rw [h0_off]
    exact Nat.zero_le _
  set S := Finset.univ.filter fun i : Fin n ↦ PaperLib.TensorArray.sectorOffset a i ≤ u.1
  set imax := S.max' hne
  have himax_le : PaperLib.TensorArray.sectorOffset a imax ≤ u.1 :=
    (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
  refine ⟨imax, himax_le, ?_⟩
  by_contra hge
  have hge' : PaperLib.TensorArray.sectorOffset a imax + a imax ≤ u.1 := by omega
  by_cases hlast : imax.1 + 1 < n
  · let inext : Fin n := ⟨imax.1 + 1, hlast⟩
    have hoff_next : PaperLib.TensorArray.sectorOffset a inext =
        PaperLib.TensorArray.sectorOffset a imax + a imax :=
      PaperLib.TensorArray.sectorOffset_add_one a imax hlast
    have hin_S : inext ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hoff_next ▸ hge'⟩
    have hle_max : inext ≤ imax := Finset.le_max' S inext hin_S
    rw [Fin.le_def] at hle_max
    dsimp [inext] at hle_max
    omega
  · have hsum_eq : ∑ i : Fin n, a i = PaperLib.TensorArray.sectorOffset a imax + a imax := by
      rw [← Finset.add_sum_erase Finset.univ a (Finset.mem_univ imax), add_comm (a imax)]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext x
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and,
        Fin.lt_def]
      refine ⟨fun hne_x ↦ ?_, fun hlt h ↦ lt_irrefl _ (congrArg Fin.val h ▸ hlt)⟩
      exact lt_of_le_of_ne
        (Nat.le_of_lt_succ (lt_of_lt_of_le x.2 (Nat.not_lt.mp hlast)))
        (Fin.val_ne_of_ne hne_x)
    exact absurd (hsum_eq.trans_le hge') (not_le_of_gt u.2)

private theorem sectorOffset_add_le_of_lt {n : ℕ} (a : Fin n → ℕ) {j k : Fin n} (hjk : j < k) :
    PaperLib.TensorArray.sectorOffset a j + a j ≤ PaperLib.TensorArray.sectorOffset a k :=
  PaperLib.TensorArray.sectorOffset_add_le_of_lt a hjk

/-- Unique block index `i : Fin n` containing `u : Fin (∑ i, a i)` in the block partition. -/
noncomputable def blockMap {n : ℕ} (a : Fin n → ℕ) (u : Fin (∑ i : Fin n, a i)) : Fin n :=
  Classical.choose (blockPartitionExists a u)

theorem blockMap_spec {n : ℕ} (a : Fin n → ℕ) (u : Fin (∑ i : Fin n, a i)) :
    PaperLib.TensorArray.sectorOffset a (blockMap a u) ≤ u.1 ∧
      u.1 < PaperLib.TensorArray.sectorOffset a (blockMap a u) + a (blockMap a u) :=
  Classical.choose_spec (blockPartitionExists a u)

theorem blockMap_eq_iff {n : ℕ} (a : Fin n → ℕ) (u : Fin (∑ i : Fin n, a i)) (i : Fin n) :
    blockMap a u = i ↔
      PaperLib.TensorArray.sectorOffset a i ≤ u.1 ∧
        u.1 < PaperLib.TensorArray.sectorOffset a i + a i := by
  refine ⟨fun h ↦ h ▸ blockMap_spec a u, fun ⟨h1, h2⟩ ↦ ?_⟩
  obtain ⟨k1, k2⟩ := blockMap_spec a u
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle_off := sectorOffset_add_le_of_lt a hlt
    omega
  · have hle_off := sectorOffset_add_le_of_lt a hgt
    omega

theorem blockMap_mono {n : ℕ} (a : Fin n → ℕ) : Monotone (blockMap a) := by
  intro u v huv
  by_contra hnot
  have hlt : blockMap a v < blockMap a u := not_le.mp hnot
  obtain ⟨hu1, _⟩ := blockMap_spec a u
  obtain ⟨_, hv2⟩ := blockMap_spec a v
  have hle_off := sectorOffset_add_le_of_lt a hlt
  have : u.1 ≤ v.1 := huv
  omega

theorem card_blockMap_fiber {n : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    Fintype.card {u : Fin (∑ j : Fin n, a j) // blockMap a u = i} = a i := by
  let e : Fin (a i) ≃ {u : Fin (∑ j : Fin n, a j) // blockMap a u = i} :=
    { toFun := fun t ↦
        ⟨⟨PaperLib.TensorArray.sectorOffset a i + t.1,
          PaperLib.TensorArray.sectorOffset_add_lt_sum i t.2⟩,
         (blockMap_eq_iff a _ i).mpr ⟨by dsimp only; omega, by dsimp only; have := t.2; omega⟩⟩
      invFun := fun u ↦
        ⟨u.1.1 - PaperLib.TensorArray.sectorOffset a i, by
          obtain ⟨h1, h2⟩ := (blockMap_eq_iff a u.1 i).mp u.2
          omega⟩
      left_inv := fun t ↦ by ext; dsimp; omega
      right_inv := fun u ↦ by
        obtain ⟨h1, _⟩ := (blockMap_eq_iff a u.1 i).mp u.2
        ext; dsimp; omega }
  simpa using (Fintype.card_congr e).symm

/-! ### Section 5.1: Quadratic Spectral Constraint (`lem:quadratic-spectral-constraint`) -/

/-- The all-one `n × n` real matrix `J = 1 1ᵀ`. -/
@[expose] def allOnesMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun _ _ ↦ 1

@[simp] theorem allOnesMatrix_apply (n : ℕ) (i j : Fin n) : allOnesMatrix n i j = 1 := rfl

theorem allOnesMatrix_isSymm (n : ℕ) : (allOnesMatrix n).IsSymm := by
  ext _ _; rfl

/-- **Lemma 5.1 (`lem:quadratic-spectral-constraint`)**: for every spectral point
`φ : TensorSpectrum n F` and every nonnegative real vector `a : Fin n → ℝ`,
`4 * ∑_{i < j} a_i a_j P_{i,j}^{(φ)} ≤ (∑_i a_i)^2`. -/
theorem lem_quadratic_spectral_constraint {n : ℕ} [Fact (2 ≤ n)] {F : Type*} [Field F]
    (φ : TensorSpectrum n F) (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    4 * (∑ p ∈ upperPairs n, a p.1 * a p.2 * spectralEdgeWeight φ p.1 p.2) ≤
      (∑ i : Fin n, a i) ^ 2 := by
  have hn2 : 2 ≤ n := Fact.out
  have : NeZero n := ⟨by omega⟩
  -- Step 1: Prove the inequality for natural-number vectors b : Fin n → ℕ!
  have hnat : ∀ b : Fin n → ℕ,
      4 * (∑ p ∈ upperPairs n, (b p.1 : ℝ) * (b p.2 : ℝ) * spectralEdgeWeight φ p.1 p.2) ≤
        (∑ i : Fin n, (b i : ℝ)) ^ 2 := by
    intro b
    set A : ℕ := ∑ i : Fin n, b i
    by_cases hA : A ≤ 1
    · have hzero : ∑ p ∈ upperPairs n,
          (b p.1 : ℝ) * (b p.2 : ℝ) * spectralEdgeWeight φ p.1 p.2 = 0 := by
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hlt := mem_upperPairs.mp hp
        have hsum2 : b p.1 + b p.2 ≤ A := by
          dsimp [A]
          rw [← Finset.sum_pair hlt.ne]
          exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        have hmul0 : b p.1 * b p.2 = 0 := by
          by_cases h1 : b p.1 = 0
          · simp [h1]
          · have : b p.2 = 0 := by omega
            simp [this]
        have hmulR : (b p.1 : ℝ) * (b p.2 : ℝ) = 0 := by exact_mod_cast hmul0
        rw [hmulR, zero_mul]
      rw [hzero, mul_zero]
      exact sq_nonneg _
    · have hA2 : 2 ≤ A := by omega
      have : Fact (2 ≤ A) := ⟨hA2⟩
      have : NeZero A := ⟨by omega⟩
      let g : Fin A → Fin n := blockMap b
      let Q_b : Matrix (Fin n) (Fin n) ℕ :=
        Matrix.of fun i j ↦ if i = j then 1 else 2 ^ (b i * b j)
      have hQ_b : IsDimMatrix Q_b := {
        symm := by
          ext i j
          simp only [Matrix.transpose_apply, Q_b, Matrix.of_apply]
          by_cases hij : i = j
          · subst hij; rfl
          · rw [ifNeg (Ne.symm hij), ifNeg hij, mul_comm]
        diag_one := fun i ↦ by simp [Q_b]
        entry_pos := fun i j ↦ by
          dsimp [Q_b]; split_ifs
          · exact le_rfl
          · exact Nat.one_le_pow _ 2 (by decide)
      }
      -- Show weightedGraphTensor F Q_b ≤ groupLegs g (graphTensor F ⊤ 2)!
      have hwt_le : weightedGraphTensor F Q_b ≤
          groupLegs g (graphTensor F (⊤ : _root_.SimpleGraph (Fin A)) 2) := by
        have hKA_eq : graphTensor F (⊤ : _root_.SimpleGraph (Fin A)) 2 =
            ∏ p ∈ upperPairs A, edgeTensor F A p.1 p.2 2 := by
          classical
          rw [graphTensor_eq_weightedGraphTensor, weightedGraphTensor_eq_prod]
          refine Finset.prod_congr rfl fun p hp ↦ ?_
          simp [(mem_upperPairs.mp hp).ne]
        rw [hKA_eq, groupLegs_prod]
        -- Partition upperPairs A into internal pairs (g p.1 = g p.2) and cross pairs (g p.1 ≠ g
        -- p.2).
        rw [← Finset.prod_filter_mul_prod_filter_not (upperPairs A) (fun p ↦ g p.1 = g p.2)]
        have hint_ge1 : (1 : TensorSemiring n F) ≤
            ∏ p ∈ (upperPairs A).filter (fun p ↦ g p.1 = g p.2),
              groupLegs g (edgeTensor F A p.1 p.2 2) := by
          have hall : ∀ s : Finset (Fin A × Fin A),
              (∀ p ∈ s, (1 : TensorSemiring n F) ≤ groupLegs g (edgeTensor F A p.1 p.2 2)) →
              (1 : TensorSemiring n F) ≤ ∏ p ∈ s, groupLegs g (edgeTensor F A p.1 p.2 2) := by
            intro s hs
            classical
            induction s using Finset.induction_on with
            | empty => simp
            | insert p s hp ih =>
              rw [Finset.prod_insert hp, ← one_mul (1 : TensorSemiring n F)]
              exact PaperLib.StrassenPreorder.mul_le_mul
                (hs p (Finset.mem_insert_self p s))
                (ih fun x hx ↦ hs x (Finset.mem_insert_of_mem hx))
          refine hall _ fun p _ ↦ PaperLib.TensorSemiring.one_le_of_ne_zero ?_
          exact (groupLegs_ne_zero_iff g).mpr (edgeTensor_ne_zero F p.1 p.2 zero_lt_two)
        -- Identify cross pairs product with weightedGraphTensor F Q_b!
        have hcross_eq : ∏ p ∈ (upperPairs A).filter (fun p ↦ ¬ g p.1 = g p.2),
            groupLegs g (edgeTensor F A p.1 p.2 2) = weightedGraphTensor F Q_b := by
          set crossSet := (upperPairs A).filter (fun p ↦ ¬ g p.1 = g p.2)
          have hmaps : ∀ p ∈ crossSet, (g p.1, g p.2) ∈ upperPairs n := fun p hp ↦ by
            obtain ⟨hp_up, hne⟩ := Finset.mem_filter.mp hp
            have hle : g p.1 ≤ g p.2 := blockMap_mono b (mem_upperPairs.mp hp_up).le
            exact mem_upperPairs.mpr (lt_of_le_of_ne hle hne)
          rw [← Finset.prod_fiberwise_of_maps_to hmaps, weightedGraphTensor_eq_prod]
          refine Finset.prod_congr rfl fun q hq ↦ ?_
          have hq_lt := mem_upperPairs.mp hq
          have hfac : ∀ p ∈ crossSet.filter (fun p ↦ (g p.1, g p.2) = q),
              groupLegs g (edgeTensor F A p.1 p.2 2) = edgeTensor F n q.1 q.2 2 := by
            intro p hp
            obtain ⟨hp_c, hp_eq⟩ := Finset.mem_filter.mp hp
            have h1 : g p.1 = q.1 := congrArg Prod.fst hp_eq
            have h2 : g p.2 = q.2 := congrArg Prod.snd hp_eq
            rw [groupLegs_edgeTensor_of_ne g (Finset.mem_filter.mp hp_c).2 zero_lt_two, h1, h2]
          rw [Finset.prod_congr rfl hfac, Finset.prod_const]
          -- Count card of fiber over q = (q.1, q.2) as b q.1 * b q.2!
          have hcard_fib : (crossSet.filter (fun p ↦ (g p.1, g p.2) = q)).card = b q.1 * b q.2 := by
            let fibEquiv : {p : Fin A × Fin A // p ∈ crossSet.filter (fun p ↦ (g p.1, g p.2) = q)} ≃
                {u : Fin A // g u = q.1} × {v : Fin A // g v = q.2} :=
              { toFun := fun ⟨p, hp⟩ ↦
                  have heq := (Finset.mem_filter.mp hp).2
                  (⟨p.1, congrArg Prod.fst heq⟩, ⟨p.2, congrArg Prod.snd heq⟩)
                invFun := fun ⟨u, v⟩ ↦
                  ⟨(u.1, v.1), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                    ⟨mem_upperPairs.mpr (by
                      by_contra hnot
                      have hle : g v.1 ≤ g u.1 := blockMap_mono b (not_lt.mp hnot)
                      rw [u.2, v.2] at hle
                      exact not_le_of_gt hq_lt hle),
                     by rw [u.2, v.2]; exact hq_lt.ne⟩,
                    Prod.ext u.2 v.2⟩⟩
                left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
                right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
            have hc := Fintype.card_congr fibEquiv
            simp only [Fintype.card_coe, Fintype.card_prod] at hc
            rw [hc, card_blockMap_fiber b q.1, card_blockMap_fiber b q.2]
          rw [hcard_fib]
          -- Show (edgeTensor F n q.1 q.2 2) ^ (b q.1 * b q.2) = edgeTensor F n q.1 q.2 (2 ^ (b q.1
          -- * b q.2))!
          have hpow_edge : ∀ m : ℕ,
              (edgeTensor F n q.1 q.2 2) ^ m = edgeTensor F n q.1 q.2 (2 ^ m) := by
            intro m
            induction m with
            | zero => simp
            | succ m ih =>
              rw [pow_succ, ih, edgeTensor_mul_eq F (Nat.one_le_pow m 2 (by decide))
                zero_lt_two, pow_succ]
          rw [hpow_edge]
          simp [Q_b, hq_lt.ne]
        rw [hcross_eq]
        conv_lhs => rw [← one_mul (weightedGraphTensor F Q_b)]
        exact PaperLib.StrassenPreorder.mul_le_mul hint_ge1 le_rfl
      -- Deduce log_2 aR(WT(Q_b)) ≤ A^2 / 4!
      have haR_le : asymptoticRank (weightedGraphTensor F Q_b) ≤
          asymptoticRank (graphTensor F (⊤ : _root_.SimpleGraph (Fin A)) 2) :=
        (PaperLib.TensorSemiring.asymptoticRank_mono hwt_le).trans (asymptoticRank_groupLegs_le g _)
      have haR_pos : 0 < asymptoticRank (weightedGraphTensor F Q_b) :=
        lt_of_lt_of_le zero_lt_one (PaperLib.TensorSemiring.asymptoticRank_pos_of_ne_zero
          (weightedGraphTensor_ne_zero F hQ_b))
      have hlog_le : Real.logb 2 (asymptoticRank (weightedGraphTensor F Q_b)) ≤
          (A : ℝ) ^ 2 / 4 := by
        have h1 : Real.logb 2 (asymptoticRank (weightedGraphTensor F Q_b)) ≤
            Real.logb 2 (asymptoticRank (graphTensor F (⊤ : _root_.SimpleGraph (Fin A)) 2)) := by
          dsimp [Real.logb]
          exact div_le_div_of_nonneg_right (Real.log_le_log haR_pos haR_le)
            (Real.log_pos one_lt_two).le
        exact h1.trans (thm_complete_graph_bound F (n := A)).2
      rw [← (lem_weighted_spectral_formula F).1 hQ_b] at hlog_le
      obtain ⟨_, hmax_w⟩ := isGreatest_weightedGraphExponent F (logWeightMatrix Q_b)
      have hφ_le : ∑ p ∈ upperPairs n,
          logWeightMatrix Q_b p.1 p.2 * spectralEdgeWeight φ p.1 p.2 ≤ (A : ℝ) ^ 2 / 4 :=
        (hmax_w ⟨φ, rfl⟩).trans hlog_le
      have hlogW : ∀ p ∈ upperPairs n, logWeightMatrix Q_b p.1 p.2 =
          (b p.1 : ℝ) * (b p.2 : ℝ) := fun p hp ↦ by
        have hne : p.1 ≠ p.2 := (mem_upperPairs.mp hp).ne
        simp only [logWeightMatrix_apply, Q_b, Matrix.of_apply, ifNeg hne, Nat.cast_pow,
          Nat.cast_ofNat]
        rw [← Real.rpow_natCast, Real.logb_rpow zero_lt_two (by norm_num)]
        push_cast; rfl
      have hsum_eq : ∑ p ∈ upperPairs n,
          (b p.1 : ℝ) * (b p.2 : ℝ) * spectralEdgeWeight φ p.1 p.2 =
          ∑ p ∈ upperPairs n, logWeightMatrix Q_b p.1 p.2 * spectralEdgeWeight φ p.1 p.2 :=
        Finset.sum_congr rfl fun p hp ↦ by rw [hlogW p hp]
      have hAR_eq : (A : ℝ) = ∑ i : Fin n, (b i : ℝ) := by dsimp [A]; push_cast; rfl
      rw [hAR_eq] at hφ_le
      linarith
  -- Step 2: Approximate a : Fin n → ℝ ≥ 0 by floor(m * a_i) / m as m → ∞!
  have hseq : ∀ m : ℕ, 1 ≤ m →
      4 * (∑ p ∈ upperPairs n,
        ((Nat.floor ((m : ℝ) * a p.1) : ℝ) / (m : ℝ)) *
        ((Nat.floor ((m : ℝ) * a p.2) : ℝ) / (m : ℝ)) * spectralEdgeWeight φ p.1 p.2) ≤
      (∑ i : Fin n, (Nat.floor ((m : ℝ) * a i) : ℝ) / (m : ℝ)) ^ 2 := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    let b : Fin n → ℕ := fun i ↦ Nat.floor ((m : ℝ) * a i)
    have hb := hnat b
    have hdiv := div_le_div_of_nonneg_right hb (sq_nonneg (m : ℝ))
    have hlhs : (4 * ∑ p ∈ upperPairs n,
        (b p.1 : ℝ) * (b p.2 : ℝ) * spectralEdgeWeight φ p.1 p.2) / (m : ℝ) ^ 2 =
        4 * ∑ p ∈ upperPairs n,
          ((b p.1 : ℝ) / (m : ℝ)) * ((b p.2 : ℝ) / (m : ℝ)) * spectralEdgeWeight φ p.1 p.2 := by
      rw [mul_div_assoc, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      field_simp [hm_pos.ne']
    have hrhs : (∑ i : Fin n, (b i : ℝ)) ^ 2 / (m : ℝ) ^ 2 =
        (∑ i : Fin n, (b i : ℝ) / (m : ℝ)) ^ 2 := by
      rw [← div_pow, Finset.sum_div]
    rwa [hlhs, hrhs] at hdiv
  have hcoord_tend : ∀ i : Fin n,
      Filter.Tendsto (fun m : ℕ ↦ (Nat.floor ((m : ℝ) * a i) : ℝ) / (m : ℝ))
        Filter.atTop (nhds (a i)) := by
    intro i
    have hlow : Filter.Tendsto (fun m : ℕ ↦ a i - ((m : ℝ))⁻¹) Filter.atTop (nhds (a i - 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
    simp only [sub_zero] at hlow
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
      ((Filter.eventually_ge_atTop 1).mono fun m hm ↦ ?_)
      ((Filter.eventually_ge_atTop 1).mono fun m hm ↦ ?_)
    · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hgt := Nat.lt_floor_add_one ((m : ℝ) * a i)
      rw [le_div_iff₀ hm_pos, sub_mul, inv_mul_cancel₀ hm_pos.ne']
      linarith
    · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      rw [div_le_iff₀ hm_pos]
      exact (Nat.floor_le (mul_nonneg hm_pos.le (ha i))).trans_eq (mul_comm _ _)
  have hlhs_tend : Filter.Tendsto
      (fun m : ℕ ↦ 4 * ∑ p ∈ upperPairs n,
        ((Nat.floor ((m : ℝ) * a p.1) : ℝ) / (m : ℝ)) *
        ((Nat.floor ((m : ℝ) * a p.2) : ℝ) / (m : ℝ)) * spectralEdgeWeight φ p.1 p.2)
      Filter.atTop
      (nhds (4 * ∑ p ∈ upperPairs n, a p.1 * a p.2 * spectralEdgeWeight φ p.1 p.2)) :=
    tendsto_const_nhds.mul <| tendsto_finsetSum _ fun p _ ↦
      ((hcoord_tend p.1).mul (hcoord_tend p.2)).mul tendsto_const_nhds
  have hrhs_tend : Filter.Tendsto
      (fun m : ℕ ↦ (∑ i : Fin n, (Nat.floor ((m : ℝ) * a i) : ℝ) / (m : ℝ)) ^ 2)
      Filter.atTop (nhds ((∑ i : Fin n, a i) ^ 2)) :=
    (tendsto_finsetSum _ fun i _ ↦ hcoord_tend i).pow 2
  exact le_of_tendsto_of_tendsto hlhs_tend hrhs_tend
    ((Filter.eventually_ge_atTop 1).mono hseq)

/-- Partition of `Fin n × Fin n` into `upperPairs n`, swapped `upperPairs n`, and the diagonal. -/
private theorem upperPairs_partition (n : ℕ) :
    (Finset.univ : Finset (Fin n × Fin n)) =
      (upperPairs n ∪ (upperPairs n).image Prod.swap) ∪
        Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 = p.2) ∧
    Disjoint (upperPairs n) ((upperPairs n).image Prod.swap) ∧
    Disjoint (upperPairs n ∪ (upperPairs n).image Prod.swap)
      (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 = p.2)) := by
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨i, j⟩
    simp only [Finset.mem_univ, Finset.mem_union, mem_upperPairs, Finset.mem_image, Prod.swap,
      Prod.mk.injEq, Finset.mem_filter, true_and, true_iff]
    rcases lt_trichotomy i j with h | rfl | h
    · exact .inl (.inl h)
    · exact .inr rfl
    · exact .inl (.inr ⟨(j, i), h, rfl, rfl⟩)
  · rw [Finset.disjoint_left]
    intro ⟨i, j⟩ h1 h2
    rw [Finset.mem_image] at h2; obtain ⟨⟨u, v⟩, huv, heq⟩ := h2; cases heq
    exact lt_asymm (mem_upperPairs.mp h1) (mem_upperPairs.mp huv)
  · rw [Finset.disjoint_right]
    intro ⟨i, j⟩ hd hmem
    have hij : i = j := (Finset.mem_filter.mp hd).2; subst hij
    rcases Finset.mem_union.mp hmem with h1 | h2
    · exact lt_irrefl i (mem_upperPairs.mp h1)
    · rw [Finset.mem_image] at h2; obtain ⟨⟨u, v⟩, huv, heq⟩ := h2; cases heq
      exact lt_irrefl u (mem_upperPairs.mp huv)

/-- Expansion of `a ⬝ᵥ ((J - 2 P) *ᵥ a)` for symmetric zero-diagonal `P`:
`aᵀ (J - 2 P) a = (∑_i a_i)^2 - 4 ∑_{i < j} a_i a_j P_{i,j}`. -/
theorem quadForm_allOnes_sub_two {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : P.IsSymm) (hDiag : ∀ i, P i i = 0) (a : Fin n → ℝ) :
    a ⬝ᵥ ((allOnesMatrix n - (2 : ℝ) • P) *ᵥ a) =
      (∑ i : Fin n, a i) ^ 2 - 4 * ∑ p ∈ upperPairs n, a p.1 * a p.2 * P p.1 p.2 := by
  have hall1 : a ⬝ᵥ (allOnesMatrix n *ᵥ a) = (∑ i : Fin n, a i) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, allOnesMatrix, Matrix.of_apply, one_mul,
      ← Finset.sum_mul, sq]
  have hP_sum : a ⬝ᵥ (P *ᵥ a) = 2 * ∑ p ∈ upperPairs n, a p.1 * a p.2 * P p.1 p.2 := by
    conv_lhs => simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [← Finset.sum_product', Finset.univ_product_univ]
    obtain ⟨hpart, hdisj1, hdisj2⟩ := upperPairs_partition n
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    have hdiag0 : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 = p.2),
        a p.1 * (P p.1 p.2 * a p.2) = 0 :=
      Finset.sum_eq_zero fun ⟨i, j⟩ h ↦ by
        have hij : i = j := (Finset.mem_filter.mp h).2
        subst hij; simp [hDiag i]
    have hswap : ∑ p ∈ (upperPairs n).image Prod.swap, a p.1 * (P p.1 p.2 * a p.2) =
        ∑ p ∈ upperPairs n, a p.1 * a p.2 * P p.1 p.2 := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ Prod.swap_injective h)]
      refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_
      have hsym : P j i = P i j := Matrix.IsSymm.ext_iff.mp hSymm i j
      dsimp [Prod.swap]
      rw [hsym]; ring
    have hup : ∑ p ∈ upperPairs n, a p.1 * (P p.1 p.2 * a p.2) =
        ∑ p ∈ upperPairs n, a p.1 * a p.2 * P p.1 p.2 :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hdiag0, add_zero, hswap, hup, ← two_mul]
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    hall1, hP_sum]
  ring

/-- Spectral copositivity (`eq:spectral-copositivity`): `J - 2 P^{(φ)} ∈ COP_n`. -/
theorem allOnes_sub_two_spectralEdgeWeight_isCopositive {n : ℕ} [Fact (2 ≤ n)]
    {F : Type*} [Field F] (φ : TensorSpectrum n F) :
    (allOnesMatrix n - (2 : ℝ) • spectralEdgeWeight φ).IsCopositive := by
  intro a ha
  rw [quadForm_allOnes_sub_two (spectralEdgeWeight_symm φ) (spectralEdgeWeight_diag φ) a]
  linarith [lem_quadratic_spectral_constraint φ a ha]

/-! ### Section 5.2: Completely Positive Covers & Duality (`def:cp-cover`, `prop:cp-duality`) -/

/-- Feasible set `{Z ∈ CP_n | ∀ i < j, W i j ≤ Z i j}` of completely positive covers of `W`. -/
@[expose] def cpCoverFeasible {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
  : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {Z | Z.IsCompletelyPositiveMatrix ∧ ∀ i j : Fin n, i < j → W i j ≤ Z i j}

/-- **Definition 5.2 (`def:cp-cover`)**: completely positive covering bound
`U_CP(W) = (1 / 4) inf {⟨J, Z⟩ | Z ∈ CP_n, ∀ i < j, W_{i,j} ≤ Z_{i,j}}`. -/
@[expose] noncomputable def uCp {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (1 / 4 : ℝ) * sInf ((fun Z : Matrix (Fin n) (Fin n) ℝ ↦ ∑ i : Fin n, ∑ j : Fin n, Z i j) ''
    cpCoverFeasible W)

/-- **Definition 5.2 (`def:cp-cover`)**: unweighted graph completely positive bound
`U_CP(G) = U_CP(A_G)`. -/
@[expose] noncomputable def uCpGraph {n : ℕ} (G : _root_.SimpleGraph (Fin n)) : ℝ :=
  uCp (graphWeightMatrix G)

theorem uCpGraph_eq_uCp {n : ℕ} (G : _root_.SimpleGraph (Fin n)) :
    uCpGraph G = uCp (graphWeightMatrix G) := rfl

/-- Dual feasible set `{P | P = Pᵀ, P_{i,i} = 0, P_{i,j} ≥ 0, J - 2 P ∈ COP_n}` of `U_CP`. -/
@[expose] def cpDualSet (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {P | IsWeightMatrix P ∧ (allOnesMatrix n - (2 : ℝ) • P).IsCopositive}

/-- Every copositive dual matrix `P ∈ cpDualSet n` has entries in `[0, 1]`. -/
theorem cpDualSet_entry_bounds {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P ∈ cpDualSet n)
    (i j : Fin n) : 0 ≤ P i j ∧ P i j ≤ 1 := by
  refine ⟨hP.1.nonneg i j, ?_⟩
  by_cases hij : i = j
  · subst hij; rw [hP.1.diag_zero i]; exact zero_le_one
  · let v : Fin n → ℝ := Pi.single i 1 + Pi.single j 1
    have hv_nn : ∀ k, 0 ≤ v k := fun k ↦
      add_nonneg (by simp [Pi.single_apply]; split_ifs <;> norm_num)
        (by simp [Pi.single_apply]; split_ifs <;> norm_num)
    have hcop := hP.2 v hv_nn
    rw [quadForm_allOnes_sub_two hP.1.symm hP.1.diag_zero v] at hcop
    have hv_sum : ∑ k : Fin n, v k = 2 := by
      have hs : ∀ a : Fin n, ∑ k : Fin n, (Pi.single a (1 : ℝ) : Fin n → ℝ) k = 1 := fun a ↦ by
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; exact Pi.single_eq_of_ne hba _
        · intro ha; exact absurd (Finset.mem_univ a) ha
      simp only [v, Pi.add_apply, Finset.sum_add_distrib]
      linarith [hs i, hs j]
    rw [hv_sum] at hcop
    have hvi : v i = 1 := by simp [v, Pi.single_eq_same, Pi.single_eq_of_ne hij]
    have hvj : v j = 1 := by simp [v, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hij)]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hp_mem : (i, j) ∈ upperPairs n := mem_upperPairs.mpr hlt
      have hsingle : v i * v j * P i j ≤ ∑ p ∈ upperPairs n, v p.1 * v p.2 * P p.1 p.2 :=
        Finset.single_le_sum (fun p _ ↦ mul_nonneg (mul_nonneg (hv_nn p.1) (hv_nn p.2))
          (hP.1.nonneg p.1 p.2)) hp_mem
      rw [hvi, hvj, one_mul, one_mul] at hsingle
      linarith
    · have hp_mem : (j, i) ∈ upperPairs n := mem_upperPairs.mpr hgt
      have hsingle : v j * v i * P j i ≤ ∑ p ∈ upperPairs n, v p.1 * v p.2 * P p.1 p.2 :=
        Finset.single_le_sum (fun p _ ↦ mul_nonneg (mul_nonneg (hv_nn p.1) (hv_nn p.2))
          (hP.1.nonneg p.1 p.2)) hp_mem
      have hsym : P j i = P i j := Matrix.IsSymm.ext_iff.mp hP.1.symm i j
      rw [hvj, hvi, hsym, one_mul, one_mul] at hsingle
      linarith

theorem isCompact_cpDualSet (n : ℕ) : IsCompact (cpDualSet n) := by
  let box : Set (Matrix (Fin n) (Fin n) ℝ) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
  have hbox_comp : IsCompact box :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : cpDualSet n ⊆ box := fun P hP i _ j _ ↦ cpDualSet_entry_bounds hP i j
  have hcont_entry : ∀ i j : Fin n, Continuous (fun P : Matrix (Fin n) (Fin n) ℝ ↦ P i j) :=
    fun i j ↦ (continuous_apply j).comp (continuous_apply i)
  have hc1 : IsClosed {P : Matrix (Fin n) (Fin n) ℝ | P.IsSymm} := by
    have h1 : {P : Matrix (Fin n) (Fin n) ℝ | P.IsSymm} =
        ⋂ i : Fin n, ⋂ j : Fin n, {P | P j i = P i j} := by
      ext P; simp [Matrix.IsSymm.ext_iff]
    rw [h1]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_eq (hcont_entry j i) (hcont_entry i j)
  have hc2 : IsClosed (⋂ i : Fin n, {P : Matrix (Fin n) (Fin n) ℝ | P i i = 0}) :=
    isClosed_iInter fun i ↦ isClosed_eq (hcont_entry i i) continuous_const
  have hc3 : IsClosed
      (⋂ i : Fin n, ⋂ j : Fin n, {P : Matrix (Fin n) (Fin n) ℝ | 0 ≤ P i j}) :=
    isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_le continuous_const (hcont_entry i j)
  have hc4 : IsClosed
      {P : Matrix (Fin n) (Fin n) ℝ | (allOnesMatrix n - (2 : ℝ) • P).IsCopositive} := by
    have h4 : {P : Matrix (Fin n) (Fin n) ℝ | (allOnesMatrix n - (2 : ℝ) • P).IsCopositive} =
        ⋂ v ∈ {v : Fin n → ℝ | ∀ i, 0 ≤ v i},
          {P | 0 ≤ v ⬝ᵥ ((allOnesMatrix n - (2 : ℝ) • P) *ᵥ v)} := by
      ext P; simp [Matrix.IsCopositive]
    rw [h4]
    refine isClosed_biInter fun v _ ↦ isClosed_le continuous_const ?_
    simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact continuous_finset_sum _ fun i _ ↦ continuous_const.mul <|
      continuous_finset_sum _ fun j _ ↦
        (continuous_const.sub (continuous_const.mul (hcont_entry i j))).mul continuous_const
  have heq : cpDualSet n =
      (({P | P.IsSymm} ∩ (⋂ i : Fin n, {P | P i i = 0})) ∩
        (⋂ i : Fin n, ⋂ j : Fin n, {P | 0 ≤ P i j})) ∩
        {P | (allOnesMatrix n - (2 : ℝ) • P).IsCopositive} := by
    ext P
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      exact ⟨⟨⟨h1, Set.mem_iInter.mpr h2⟩, Set.mem_iInter₂.mpr h3⟩, h4⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨⟨h1, fun i ↦ Set.mem_iInter.mp h2 i, fun i j ↦ Set.mem_iInter₂.mp h3 i j⟩, h4⟩
  refine hbox_comp.of_isClosed_subset ?_ hsub
  rw [heq]
  exact ((hc1.inter hc2).inter hc3).inter hc4

theorem isClosed_cpDualSet (n : ℕ) : IsClosed (cpDualSet n) :=
  (isCompact_cpDualSet n).isClosed

theorem convex_cpDualSet (n : ℕ) : Convex ℝ (cpDualSet n) := by
  intro P hP Q hQ a b ha hb hab
  refine ⟨⟨(hP.1.symm.smul a).add (hQ.1.symm.smul b),
    fun i ↦ by simp [hP.1.diag_zero i, hQ.1.diag_zero i],
    fun i j ↦ add_nonneg (mul_nonneg ha (hP.1.nonneg i j)) (mul_nonneg hb (hQ.1.nonneg i j))⟩,
    fun v hv ↦ ?_⟩
  have hlin : allOnesMatrix n - (2 : ℝ) • (a • P + b • Q) =
      a • (allOnesMatrix n - (2 : ℝ) • P) + b • (allOnesMatrix n - (2 : ℝ) • Q) := by
    ext i j
    simp only [allOnesMatrix, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.add_apply, smul_eq_mul]
    linarith
  rw [hlin, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hP.2 v hv)) (mul_nonneg hb (hQ.2 v hv))

theorem zero_mem_cpDualSet (n : ℕ) : (0 : Matrix (Fin n) (Fin n) ℝ) ∈ cpDualSet n := by
  refine ⟨⟨Matrix.isSymm_zero, fun _ ↦ rfl, fun _ _ ↦ le_rfl⟩, fun v _ ↦ ?_⟩
  simp only [smul_zero, sub_zero]
  have h : v ⬝ᵥ (allOnesMatrix n *ᵥ v) = (∑ i : Fin n, v i) ^ 2 := by
    simp [dotProduct, Matrix.mulVec, allOnesMatrix, ← Finset.sum_mul, sq]
  rw [h]
  exact sq_nonneg _

/-- Underlying `n × n` matrix of `X : PaperLib.ConicOptimization.SymmMat n` (semireducible wrapper
preventing `SymmMat` unfolding into raw `Subtype.val` during `implicit`-transparency rewrites). -/
@[expose] def symmMatVal {n : ℕ} (X : PaperLib.ConicOptimization.SymmMat n) :
    Matrix (Fin n) (Fin n) ℝ :=
  Subtype.val X

@[simp] theorem symmMatVal_mk {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm) :
    symmMatVal ⟨M, hM⟩ = M := rfl

@[simp] theorem symmMatVal_zero {n : ℕ} :
    symmMatVal (0 : PaperLib.ConicOptimization.SymmMat n) = 0 := rfl

@[simp] theorem symmMatVal_add {n : ℕ} (X Y : PaperLib.ConicOptimization.SymmMat n) :
    symmMatVal (X + Y) = symmMatVal X + symmMatVal Y := rfl

@[simp] theorem symmMatVal_sub {n : ℕ} (X Y : PaperLib.ConicOptimization.SymmMat n) :
    symmMatVal (X - Y) = symmMatVal X - symmMatVal Y := rfl

@[simp] theorem symmMatVal_smul {n : ℕ} (c : ℝ) (X : PaperLib.ConicOptimization.SymmMat n) :
    symmMatVal (c • X) = c • symmMatVal X := rfl

/-- **Proposition 5.3 (`prop:cp-duality`)**: strong conic duality and primal/dual attainment for
the completely positive covering bound `U_CP(W)` and its copositive dual maximization. -/
theorem prop_cp_duality {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsWeightMatrix W) :
    IsLeast ((fun Z : Matrix (Fin n) (Fin n) ℝ ↦ (1 / 4 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, Z i j) ''
        cpCoverFeasible W)
      (uCp W) ∧
    IsGreatest ((fun P : Matrix (Fin n) (Fin n) ℝ ↦ ∑ p ∈ upperPairs n, W p.1 p.2 * P p.1 p.2) ''
        cpDualSet n)
      (uCp W) ∧
    (∀ P ∈ cpDualSet n, ∀ i j : Fin n, 0 ≤ P i j ∧ P i j ≤ 1) := by
  open PaperLib.ConicOptimization in
  let Idx := {p : Fin n × Fin n // p ∈ upperPairs n}
  let E := EuclideanSpace ℝ Idx
  let V := WithLp 2 (SymmMat n × E)
  let fstL : V →ₗ[ℝ] SymmMat n :=
    LinearMap.fst ℝ (SymmMat n) E ∘ₗ (WithLp.linearEquiv 2 ℝ (SymmMat n × E)).toLinearMap
  let sndL : V →ₗ[ℝ] E :=
    LinearMap.snd ℝ (SymmMat n) E ∘ₗ (WithLp.linearEquiv 2 ℝ (SymmMat n × E)).toLinearMap
  have hcont_fst : Continuous (fun v : V ↦ v.fst) := fstL.continuous_of_finiteDimensional
  have hcont_snd : Continuous (fun v : V ↦ v.snd) := sndL.continuous_of_finiteDimensional
  have hcont_snd_p : ∀ p : Idx, Continuous (fun v : V ↦ v.snd p) :=
    fun p ↦ (PiLp.continuous_apply 2 (fun _ : Idx ↦ ℝ) p).comp hcont_snd
  have hcont_mat : ∀ i j : Fin n, Continuous (fun v : V ↦ symmMatVal v.fst i j) :=
    fun i j ↦ (SymmMat.continuous_entry i j).comp hcont_fst
  let K : Set V := {x : V | x.fst ∈ SymmMat.cpCone n ∧ ∀ p : Idx, 0 ≤ x.snd p}
  have hK : IsClosedConvexCone K := {
    isClosed := by
      have hK_eq : K = (fun v : V ↦ v.fst) ⁻¹' (SymmMat.cpCone n) ∩
          ⋂ p : Idx, {v : V | 0 ≤ v.snd p} := by
        ext x
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, Set.mem_iInter.mpr h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, fun p ↦ Set.mem_iInter.mp h2 p⟩⟩
      rw [hK_eq]
      exact ((SymmMat.isClosedConvexCone_cpCone n).isClosed.preimage hcont_fst).inter
        (isClosed_iInter fun p ↦ isClosed_le continuous_const (hcont_snd_p p))
    convex := fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦
      ⟨(SymmMat.isClosedConvexCone_cpCone n).convex hx₁.1 hx₂.1 ha hb hab,
       fun p ↦ add_nonneg (mul_nonneg ha (hx₁.2 p)) (mul_nonneg hb (hx₂.2 p))⟩
    zero_mem := ⟨(SymmMat.isClosedConvexCone_cpCone n).zero_mem, fun _ ↦ le_rfl⟩
    smul_mem := fun ht _ hx ↦
      ⟨(SymmMat.isClosedConvexCone_cpCone n).smul_mem ht hx.1, fun p ↦ mul_nonneg ht (hx.2 p)⟩
  }
  have hdualK : ∀ s : V, s ∈ dualCone K ↔
      s.fst ∈ SymmMat.copCone n ∧ ∀ p : Idx, 0 ≤ s.snd p := by
    intro s
    constructor
    · intro hs
      refine ⟨?_, fun p ↦ ?_⟩
      · rw [← SymmMat.dualCone_cpCone n]
        intro Z hZ
        have h := hs (WithLp.toLp 2 (Z, 0)) ⟨hZ, fun _ ↦ le_rfl⟩
        rw [WithLp.prod_inner_apply] at h
        simpa using h
      · let ep : E := WithLp.toLp 2 fun q : Idx ↦ if q = p then (1 : ℝ) else 0
        have hep_nn : ∀ q : Idx, 0 ≤ ep q := fun q ↦ by
          change 0 ≤ if q = p then (1 : ℝ) else 0
          split_ifs <;> norm_num
        have h := hs (WithLp.toLp 2 (0, ep)) ⟨Matrix.isCompletelyPositiveMatrix_zero, hep_nn⟩
        rw [WithLp.prod_inner_apply] at h
        change 0 ≤ ⟪s.fst, (0 : SymmMat n)⟫ + ⟪s.snd, ep⟫ at h
        rw [inner_zero_right, zero_add, PiLp.inner_apply, Finset.sum_eq_single p] at h
        · simp only [ep, ↓reduceIte, RCLike.inner_apply, conj_trivial, one_mul] at h
          exact h
        · intro q _ hqp
          simp [ep, hqp]
        · intro hp; exact absurd (Finset.mem_univ p) hp
    · rintro ⟨hs1, hs2⟩ x ⟨hx1, hx2⟩
      rw [WithLp.prod_inner_apply]
      rw [← SymmMat.dualCone_cpCone n] at hs1
      refine add_nonneg (hs1 x.fst hx1) ?_
      rw [PiLp.inner_apply]
      exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (hx2 p) (hs2 p)
  let A_fst : SymmMat n →ₗ[ℝ] E :=
    { toFun := fun Z ↦ WithLp.toLp 2 fun p : Idx ↦ symmMatVal Z p.1.1 p.1.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let A : V →ₗ[ℝ] E := A_fst.comp fstL - sndL
  let b : E := WithLp.toLp 2 fun p : Idx ↦ W p.1.1 p.1.2
  let J_sym : SymmMat n := ⟨allOnesMatrix n, allOnesMatrix_isSymm n⟩
  let c : V := WithLp.toLp 2 ((1 / 4 : ℝ) • J_sym, 0)
  let symmFromUpper (y : E) : SymmMat n :=
    ⟨Matrix.of fun i j ↦
      if hij : i < j then (1 / 2 : ℝ) * y ⟨(i, j), mem_upperPairs.mpr hij⟩
      else if hji : j < i then (1 / 2 : ℝ) * y ⟨(j, i), mem_upperPairs.mpr hji⟩
      else 0,
     by
       ext i j
       simp only [Matrix.transpose_apply, Matrix.of_apply]
       rcases lt_trichotomy i j with h | rfl | h
       · rw [difNeg (lt_asymm h), difPos h, difPos h]
       · simp
       · rw [difPos h, difNeg (lt_asymm h), difPos h]⟩
  have hadj_eq : ∀ y : E, A.adjoint y = WithLp.toLp 2 (symmFromUpper y, -y) := by
    intro y
    apply ext_inner_left ℝ
    rintro ⟨⟨Z, s⟩⟩
    rw [LinearMap.adjoint_inner_right, WithLp.prod_inner_apply]
    have hZ_inner : ⟪Z, symmFromUpper y⟫ = ∑ p : Idx, symmMatVal Z p.1.1 p.1.2 * y p := by
      rw [SymmMat.inner_eq_sum]
      change (∑ i : Fin n, ∑ j : Fin n,
          symmMatVal Z i j * symmMatVal (symmFromUpper y) i j) = _
      rw [← Finset.sum_product', Finset.univ_product_univ]
      obtain ⟨hpart, hd1, hd2⟩ := upperPairs_partition n
      conv_lhs => rw [hpart]
      rw [Finset.sum_union hd2, Finset.sum_union hd1]
      have h0 : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 = p.2),
          symmMatVal Z p.1 p.2 * symmMatVal (symmFromUpper y) p.1 p.2 = 0 :=
        Finset.sum_eq_zero fun ⟨i, j⟩ h ↦ by
          have hij : i = j := (Finset.mem_filter.mp h).2; subst hij; simp [symmFromUpper]
      have h1 : ∑ p ∈ upperPairs n, symmMatVal Z p.1 p.2 * symmMatVal (symmFromUpper y) p.1 p.2 =
          (1 / 2 : ℝ) * ∑ p : Idx, symmMatVal Z p.1.1 p.1.2 * y p := by
        rw [← Finset.sum_coe_sort (upperPairs n), Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp only [symmFromUpper, symmMatVal_mk, Matrix.of_apply, difPos (mem_upperPairs.mp p.2)]
        ring
      have h2 : ∑ p ∈ (upperPairs n).image Prod.swap,
          symmMatVal Z p.1 p.2 * symmMatVal (symmFromUpper y) p.1 p.2 =
          (1 / 2 : ℝ) * ∑ p : Idx, symmMatVal Z p.1.1 p.1.2 * y p := by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ Prod.swap_injective h),
          ← Finset.sum_coe_sort (upperPairs n), Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hlt := mem_upperPairs.mp p.2
        have hZsym : symmMatVal Z p.1.2 p.1.1 = symmMatVal Z p.1.1 p.1.2 :=
          Matrix.IsSymm.ext_iff.mp Z.2 _ _
        simp only [Prod.swap, symmFromUpper, symmMatVal_mk, Matrix.of_apply,
          difNeg (lt_asymm hlt), difPos hlt, hZsym]
        ring
      rw [h0, add_zero, h1, h2]
      ring
    rw [hZ_inner, PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    change y p * (symmMatVal Z p.1.1 p.1.2 - s p) = symmMatVal Z p.1.1 p.1.2 * y p + (-y p) * s p
    ring
  set M_tot : ℝ := ∑ p ∈ upperPairs n, W p.1 p.2
  have hM_nn : 0 ≤ M_tot := Finset.sum_nonneg fun p _ ↦ hW.nonneg p.1 p.2
  let Z_feas : SymmMat n := M_tot • J_sym
  have hZ_cp : Z_feas ∈ SymmMat.cpCone n := by
    have hJ_cp : (allOnesMatrix n).IsCompletelyPositiveMatrix := by
      have heq : allOnesMatrix n = Matrix.vecMulVec (fun _ : Fin n ↦ (1 : ℝ)) (fun _ ↦ 1) := by
        ext _ _; simp [allOnesMatrix, Matrix.vecMulVec_apply]
      rw [heq]
      exact Matrix.isCompletelyPositiveMatrix_vecMulVec_self fun _ ↦ zero_le_one
    exact hJ_cp.smul hM_nn
  have hW_le_Z : ∀ p : Idx, W p.1.1 p.1.2 ≤ symmMatVal Z_feas p.1.1 p.1.2 := fun p ↦ by
    have hle : W p.1.1 p.1.2 ≤ M_tot :=
      Finset.single_le_sum (fun q _ ↦ hW.nonneg q.1 q.2) p.2
    change W p.1.1 p.1.2 ≤ M_tot * 1
    linarith
  let x_feas : V :=
    WithLp.toLp 2 (Z_feas,
      WithLp.toLp 2 fun p : Idx ↦ symmMatVal Z_feas p.1.1 p.1.2 - W p.1.1 p.1.2)
  have hx_feas : x_feas ∈ primalFeasible K A b := by
    refine ⟨⟨hZ_cp, fun p ↦ sub_nonneg.mpr (hW_le_Z p)⟩, ?_⟩
    ext p
    change symmMatVal Z_feas p.1.1 p.1.2 - (symmMatVal Z_feas p.1.1 p.1.2 - W p.1.1 p.1.2) =
      W p.1.1 p.1.2
    ring
  let y₀ : E := WithLp.toLp 2 fun _ : Idx ↦ (1 / 4 : ℝ)
  have hy₀_int : c - A.adjoint y₀ ∈ interior (dualCone K) := by
    let U : Set V :=
      (⋂ i : Fin n, ⋂ j : Fin n, {v : V | 0 < symmMatVal v.fst i j}) ∩
      (⋂ p : Idx, {v : V | 0 < v.snd p})
    have hU_open : IsOpen U :=
      (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
        isOpen_lt continuous_const (hcont_mat i j)).inter
        (isOpen_iInter_of_finite fun p ↦ isOpen_lt continuous_const (hcont_snd_p p))
    have hU_sub : U ⊆ dualCone K := by
      intro v hv
      rw [hdualK]
      obtain ⟨hv1, hv2⟩ := hv
      refine ⟨fun w hw ↦ ?_, fun p ↦ (Set.mem_iInter.mp hv2 p).le⟩
      simp only [dotProduct, Matrix.mulVec]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) <|
        Finset.sum_nonneg fun j _ ↦
          mul_nonneg (Set.mem_iInter₂.mp hv1 i j).le (hw j)
    refine interior_maximal hU_sub hU_open ?_
    rw [hadj_eq]
    refine ⟨Set.mem_iInter₂.mpr fun i j ↦ ?_, Set.mem_iInter.mpr fun p ↦ ?_⟩
    · change 0 < (1 / 4 : ℝ) * 1 -
        (if hij : i < j then (1 / 2 : ℝ) * (1 / 4 : ℝ)
         else if hji : j < i then (1 / 2 : ℝ) * (1 / 4 : ℝ) else 0)
      split_ifs <;> norm_num
    · change 0 < (0 : ℝ) - (-(1 / 4 : ℝ))
      norm_num
  obtain ⟨⟨x_opt, hx_opt_feas, hx_opt_val⟩, hprim_eq_dual⟩ :=
    strong_duality_of_dual_slater hK ⟨x_feas, hx_feas⟩ hy₀_int
  have hobj_x : ∀ x : V, ⟪c, x⟫ = (1 / 4 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, symmMatVal x.fst i j := by
    intro x
    rw [WithLp.prod_inner_apply]
    change ⟪(1 / 4 : ℝ) • J_sym, x.fst⟫ + ⟪(0 : E), x.snd⟫ = _
    rw [inner_zero_left, add_zero, inner_smul_left, SymmMat.inner_eq_sum]
    change (1 / 4 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, 1 * symmMatVal x.fst i j = _
    simp
  have hx_opt_cover : symmMatVal x_opt.fst ∈ cpCoverFeasible W := by
    refine ⟨hx_opt_feas.1.1, fun i j hij ↦ ?_⟩
    have hp : (i, j) ∈ upperPairs n := mem_upperPairs.mpr hij
    have hAp := congrFun (congrArg WithLp.ofLp hx_opt_feas.2) ⟨(i, j), hp⟩
    have hslack := hx_opt_feas.1.2 ⟨(i, j), hp⟩
    change symmMatVal x_opt.fst i j - x_opt.snd ⟨(i, j), hp⟩ = W i j at hAp
    linarith
  have hprim_le_cover : ∀ Z ∈ cpCoverFeasible W,
      primalVal K A b c ≤ (1 / 4 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, Z i j := by
    intro Z ⟨hZcp, hZge⟩
    let xz : V := WithLp.toLp 2 (⟨Z, hZcp.isSymm⟩,
      WithLp.toLp 2 fun p : Idx ↦ Z p.1.1 p.1.2 - W p.1.1 p.1.2)
    have hxz_feas : xz ∈ primalFeasible K A b :=
      ⟨⟨hZcp, fun p ↦ sub_nonneg.mpr (hZge p.1.1 p.1.2 (mem_upperPairs.mp p.2))⟩,
       by ext p; change Z p.1.1 p.1.2 - (Z p.1.1 p.1.2 - W p.1.1 p.1.2) = W p.1.1 p.1.2; ring⟩
    have hbdd_prim : BddBelow ((fun x : V ↦ ⟪c, x⟫) '' primalFeasible K A b) :=
      ⟨0, by
        rintro _ ⟨x, hx, rfl⟩
        dsimp only
        rw [hobj_x x]
        exact mul_nonneg (by norm_num) <|
          Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hx.1.1.nonneg i j⟩
    exact (csInf_le hbdd_prim ⟨xz, hxz_feas, rfl⟩).trans_eq (hobj_x xz)
  have huCp_eq_prim : uCp W = primalVal K A b c := by
    dsimp [uCp]
    have hbdd_S : BddBelow ((fun Z : Matrix (Fin n) (Fin n) ℝ ↦
        ∑ i : Fin n, ∑ j : Fin n, Z i j) '' cpCoverFeasible W) :=
      ⟨0, by
        rintro _ ⟨Z, hZ, rfl⟩
        exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hZ.1.nonneg i j⟩
    have h1 : sInf ((fun Z : Matrix (Fin n) (Fin n) ℝ ↦
        ∑ i : Fin n, ∑ j : Fin n, Z i j) '' cpCoverFeasible W) ≤
        ∑ i : Fin n, ∑ j : Fin n, symmMatVal x_opt.fst i j :=
      csInf_le hbdd_S ⟨symmMatVal x_opt.fst, hx_opt_cover, rfl⟩
    have h2 : 4 * primalVal K A b c ≤
        sInf ((fun Z : Matrix (Fin n) (Fin n) ℝ ↦
          ∑ i : Fin n, ∑ j : Fin n, Z i j) '' cpCoverFeasible W) := by
      refine le_csInf ⟨_, ⟨symmMatVal x_opt.fst, hx_opt_cover, rfl⟩⟩ ?_
      rintro _ ⟨Z, hZ, rfl⟩
      linarith [hprim_le_cover Z hZ]
    rw [hobj_x] at hx_opt_val
    linarith
  have hprimal_least : IsLeast
      ((fun Z : Matrix (Fin n) (Fin n) ℝ ↦ (1 / 4 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, Z i j) ''
        cpCoverFeasible W) (uCp W) := by
    refine ⟨⟨symmMatVal x_opt.fst, hx_opt_cover, ?_⟩, ?_⟩
    · rw [huCp_eq_prim, ← hx_opt_val, hobj_x]
    · rintro _ ⟨Z, hZ, rfl⟩
      rw [huCp_eq_prim]
      exact hprim_le_cover Z hZ
  have hdual_iff : ∀ y : E, y ∈ dualFeasible K A c ↔
      ((2 : ℝ) • symmMatVal (symmFromUpper y)) ∈ cpDualSet n := by
    intro y
    change c - A.adjoint y ∈ dualCone K ↔ _
    rw [hdualK, hadj_eq]
    have h1 : (c - WithLp.toLp 2 (symmFromUpper y, -y)).fst =
        (1 / 4 : ℝ) • ⟨allOnesMatrix n - (2 : ℝ) • ((2 : ℝ) • symmMatVal (symmFromUpper y)),
          (allOnesMatrix_isSymm n).sub ((symmFromUpper y).2.smul 2 |>.smul 2)⟩ := by
      ext i j
      change (1 / 4 : ℝ) * 1 - symmMatVal (symmFromUpper y) i j =
        (1 / 4 : ℝ) * (1 - 2 * (2 * symmMatVal (symmFromUpper y) i j))
      ring
    have h2 : ∀ p : Idx, (c - WithLp.toLp 2 (symmFromUpper y, -y)).snd p = y p := fun p ↦ by
      change (0 : ℝ) - (-y p) = y p; ring
    simp_rw [h1, h2]
    constructor
    · rintro ⟨hcop, hy_nn⟩
      refine ⟨⟨(symmFromUpper y).2.smul 2,
        fun i ↦ by simp [symmFromUpper], fun i j ↦ ?_⟩, ?_⟩
      · simp only [Matrix.smul_apply, smul_eq_mul, symmFromUpper, symmMatVal_mk, Matrix.of_apply]
        split_ifs with hlt hgt
        · exact mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (hy_nn _))
        · exact mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (hy_nn _))
        · norm_num
      · intro v hv
        have h : 0 ≤ v ⬝ᵥ (((1 / 4 : ℝ) •
            (allOnesMatrix n - (2 : ℝ) • ((2 : ℝ) • symmMatVal (symmFromUpper y)))) *ᵥ v) :=
          hcop v hv
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at h
        linarith
    · rintro ⟨hPW, hPcop⟩
      refine ⟨fun v hv ↦ ?_, fun p ↦ ?_⟩
      · change 0 ≤ v ⬝ᵥ (((1 / 4 : ℝ) •
            (allOnesMatrix n - (2 : ℝ) • ((2 : ℝ) • symmMatVal (symmFromUpper y)))) *ᵥ v)
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        exact mul_nonneg (by norm_num) (hPcop v hv)
      · have hnn := hPW.nonneg p.1.1 p.1.2
        have hlt := mem_upperPairs.mp p.2
        simp only [Matrix.smul_apply, smul_eq_mul, symmFromUpper, symmMatVal_mk, Matrix.of_apply,
          difPos hlt] at hnn
        linarith
  have hcont_dual : ContinuousOn
      (fun P : Matrix (Fin n) (Fin n) ℝ ↦ ∑ p ∈ upperPairs n, W p.1 p.2 * P p.1 p.2)
      (cpDualSet n) :=
    (continuous_finset_sum _ fun p _ ↦
      continuous_const.mul ((continuous_apply p.2).comp (continuous_apply p.1))).continuousOn
  obtain ⟨P_opt, hP_opt, hmax_P⟩ :=
    (isCompact_cpDualSet n).exists_isMaxOn ⟨0, zero_mem_cpDualSet n⟩ hcont_dual
  have hset_eq :
      ((fun P : Matrix (Fin n) (Fin n) ℝ ↦ ∑ p ∈ upperPairs n, W p.1 p.2 * P p.1 p.2) ''
        cpDualSet n) =
      ((fun y : E ↦ ⟪b, y⟫) '' dualFeasible K A c) := by
    ext val
    constructor
    · rintro ⟨P, hP, rfl⟩
      let yP : E := WithLp.toLp 2 fun p : Idx ↦ P p.1.1 p.1.2
      have h2sym : (2 : ℝ) • symmMatVal (symmFromUpper yP) = P := by
        ext i j
        simp only [Matrix.smul_apply, smul_eq_mul, symmFromUpper, symmMatVal_mk, Matrix.of_apply]
        split_ifs with hlt hgt
        · change 2 * ((1 / 2 : ℝ) * P i j) = P i j; ring
        · have hsym : P j i = P i j := Matrix.IsSymm.ext_iff.mp hP.1.symm i j
          change 2 * ((1 / 2 : ℝ) * P j i) = P i j
          rw [hsym]; ring
        · have hij : i = j := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
          subst hij; simp [hP.1.diag_zero i]
      refine ⟨yP, (hdual_iff yP).mpr (h2sym ▸ hP), ?_⟩
      dsimp only
      rw [PiLp.inner_apply, ← Finset.sum_coe_sort (upperPairs n)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      change P p.1.1 p.1.2 * W p.1.1 p.1.2 = W p.1.1 p.1.2 * P p.1.1 p.1.2
      ring
    · rintro ⟨y, hy, rfl⟩
      refine ⟨(2 : ℝ) • symmMatVal (symmFromUpper y), (hdual_iff y).mp hy, ?_⟩
      dsimp only
      rw [PiLp.inner_apply, ← Finset.sum_coe_sort (upperPairs n)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hlt := mem_upperPairs.mp p.2
      simp only [Matrix.smul_apply, smul_eq_mul, symmFromUpper, symmMatVal_mk, Matrix.of_apply,
        difPos hlt]
      change W p.1.1 p.1.2 * (2 * (1 / 2 * y p)) = y p * W p.1.1 p.1.2
      ring
  have huCp_eq_sup : uCp W = sSup
      ((fun P : Matrix (Fin n) (Fin n) ℝ ↦ ∑ p ∈ upperPairs n, W p.1 p.2 * P p.1 p.2) ''
        cpDualSet n) := by
    rw [hset_eq, ← dualVal, ← hprim_eq_dual, huCp_eq_prim]
  have hbdd_P : BddAbove
      ((fun P : Matrix (Fin n) (Fin n) ℝ ↦ ∑ p ∈ upperPairs n, W p.1 p.2 * P p.1 p.2) ''
        cpDualSet n) :=
    ⟨∑ p ∈ upperPairs n, W p.1 p.2 * P_opt p.1 p.2, by rintro _ ⟨P, hP, rfl⟩; exact hmax_P hP⟩
  have hP_opt_val : ∑ p ∈ upperPairs n, W p.1 p.2 * P_opt p.1 p.2 = uCp W := by
    rw [huCp_eq_sup]
    refine le_antisymm (le_csSup hbdd_P ⟨P_opt, hP_opt, rfl⟩)
      (csSup_le ⟨_, ⟨0, zero_mem_cpDualSet n, rfl⟩⟩ ?_)
    rintro _ ⟨P, hP, rfl⟩
    exact hmax_P hP
  refine ⟨hprimal_least, ⟨⟨P_opt, hP_opt, hP_opt_val⟩, ?_⟩,
    fun P hP i j ↦ cpDualSet_entry_bounds hP i j⟩
  rintro _ ⟨P, hP, rfl⟩
  rw [← hP_opt_val]
  exact hmax_P hP

end Papers.arxiv_2610_34273
