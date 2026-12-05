module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luciano Melodia, "Groupoid Homology and
   Classifying-Space Homology Are Not Isomorphic", arXiv:2602.13375 (v3),
   https://arxiv.org/abs/2602.13375v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Instances.CantorSet
public import Papers.arxiv_2602_13375.CantorCylinders
public import Papers.arxiv_2602_13375.ClassifyingSpace
public import Papers.arxiv_2602_13375.GroupoidHomology

import Mathlib.Algebra.Homology.AlternatingConst

/-!
# Main Non-Isomorphism Theorem and Unit-Groupoid Moore Homology

This module completes the formalization of
`melodia-groupoid-homology-arxiv.tex` (`arXiv:2602.13375v3`),
in Lean with standard Lean axioms:

1. **Moore homology of the unit groupoid**:
   `unitNervePi`, `unitNerveIota`, `unitPushforwardEquiv`, `unitPushforwardIso`, `lem_faces`,
   `mooreDifferential_eq_sum_id`, `mooreDifferential_odd_eq_zero`, `mooreDifferential_even_eq_id`,
   `mooreHomologyZeroIso`, `mooreHomology_higher_isZero`, `unitMooreContractingHomotopy`,
   `rem_homotopy_succ`, `rem_homotopy_pos`, and `rem_homotopy_zero_fails`.
2. **Main proposition and positive-degree agreement**:
   `prop_main_nat_bool`, `prop_main_cantorSet`, `prop_main_brouwer_cantor`, and
   `rem_onlydeg0_agreement`.
-/

public section

namespace Papers.arxiv_2602_13375

open Cardinal CategoryTheory CategoryTheory.Limits Opposite Topology
open scoped CompactlySupported Simplicial

/-- Scoped étale-category instance for unit groupoids `Discrete X`. -/
scoped instance instIsEtaleCategoryDiscrete (X : Type*) [TopologicalSpace X] :
    IsEtaleCategory (Discrete X) where
  isLocalHomeomorph_source := TauCeti.UnitGroupoid.isLocalHomeomorph_source X
  isLocalHomeomorph_target := TauCeti.UnitGroupoid.isLocalHomeomorph_target X

open scoped Papers.arxiv_2602_13375

section MooreComplex

/-- Canonical homeomorphism `ρ_n : N_n(Discrete X) ≃ₜ X` reading the initial vertex. -/
@[expose] noncomputable def unitNervePi (X : Type) [TopologicalSpace X] (n : ℕ) :
    ↑((TauCeti.topologicalNerve (Discrete X)) _⦋n⦌) ≃ₜ X :=
  TopCat.homeoOfIso ((lem_iso X).app (Opposite.op ⦋n⦌))

/-- Definitional unfolding of `unitNervePi`. -/
theorem unitNervePi_def (X : Type) [TopologicalSpace X] (n : ℕ) :
    unitNervePi X n = TopCat.homeoOfIso ((lem_iso X).app (Opposite.op ⦋n⦌)) := rfl

/-- Applying `unitNervePi X n` reads the initial vertex. -/
@[simp, grind =]
theorem unitNervePi_apply (X : Type) [TopologicalSpace X] (n : ℕ)
    (F : ↑((TauCeti.topologicalNerve (Discrete X)) _⦋n⦌)) :
    unitNervePi X n F = (F.obj 0).as :=
  lem_iso_hom_app_apply (Opposite.op ⦋n⦌) F

/-- Canonical homeomorphism `ι_n : X ≃ₜ N_n(Discrete X)` sending `x` to the constant simplex. -/
@[expose] noncomputable def unitNerveIota (X : Type) [TopologicalSpace X] (n : ℕ) :
    X ≃ₜ ↑((TauCeti.topologicalNerve (Discrete X)) _⦋n⦌) :=
  (unitNervePi X n).symm

/-- Definitional unfolding of `unitNerveIota`. -/
theorem unitNerveIota_def (X : Type) [TopologicalSpace X] (n : ℕ) :
    unitNerveIota X n = (unitNervePi X n).symm := rfl

/-- Applying `unitNerveIota X n` yields the constant `n`-simplex at `Discrete.mk x`. -/
@[simp, grind =]
theorem unitNerveIota_apply (X : Type) [TopologicalSpace X] (n : ℕ) (x : X) :
    unitNerveIota X n x = (Functor.const (Fin (n + 1))).obj (Discrete.mk x) :=
  lem_iso_inv_app_apply (Opposite.op ⦋n⦌) x

/-- Additive equivalence `C_c(N_n(Discrete X), ℤ) ≃+ C(X, ℤ)` for compact Hausdorff `X`. -/
@[expose] noncomputable def unitPushforwardEquiv (X : Type) [TopologicalSpace X] [T2Space X]
    [CompactSpace X] (n : ℕ) :
    C_c((TauCeti.topologicalNerve (Discrete X)) _⦋n⦌, ℤ) ≃+ C(X, ℤ) where
  toFun f := CompactlySupportedContinuousMap.continuousMapEquiv.symm
    (fiberPushforwardHom (unitNervePi X n).isLocalHomeomorph f)
  invFun g := fiberPushforwardHom
    (unitNerveIota X n).isLocalHomeomorph
    (CompactlySupportedContinuousMap.continuousMapEquiv g)
  left_inv f := by
    dsimp only
    rw [Equiv.apply_symm_apply, fiberPushforwardHom_apply, fiberPushforwardHom_apply,
      ← fiberPushforward_comp]
    exact (fiberPushforward_congr _
      IsOpenEmbedding.id.isLocalHomeomorph
      (fun F ↦ (unitNervePi X n).symm_apply_apply F) f).trans
      (fiberPushforward_id IsOpenEmbedding.id.isLocalHomeomorph f)
  right_inv g := by
    dsimp only
    apply CompactlySupportedContinuousMap.continuousMapEquiv.injective
    rw [Equiv.apply_symm_apply, fiberPushforwardHom_apply, fiberPushforwardHom_apply,
      ← fiberPushforward_comp]
    exact (fiberPushforward_congr _
      IsOpenEmbedding.id.isLocalHomeomorph
      (fun x ↦ (unitNervePi X n).apply_symm_apply x) _).trans
      (fiberPushforward_id IsOpenEmbedding.id.isLocalHomeomorph _)
  map_add' _ _ := by simp only [map_add]; rfl

/-- Definitional unfolding of `unitPushforwardEquiv`. -/
theorem unitPushforwardEquiv_def (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (n : ℕ) (f : C_c((TauCeti.topologicalNerve (Discrete X)) _⦋n⦌, ℤ)) :
    unitPushforwardEquiv X n f =
      CompactlySupportedContinuousMap.continuousMapEquiv.symm
        (fiberPushforwardHom (unitNervePi X n).isLocalHomeomorph f) := rfl

/-- Evaluating `unitPushforwardEquiv X n f` at `x` evaluates `f` at `unitNerveIota X n x`. -/
@[simp, grind =]
theorem unitPushforwardEquiv_apply (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (n : ℕ) (f : C_c((TauCeti.topologicalNerve (Discrete X)) _⦋n⦌, ℤ)) (x : X) :
    unitPushforwardEquiv X n f x = f (unitNerveIota X n x) := by
  change (fiberPushforwardHom (unitNervePi X n).isLocalHomeomorph f) x = _
  rw [fiberPushforwardHom_apply, fiberPushforward_homeomorph_apply]
  rfl

/-- Evaluating `(unitPushforwardEquiv X n).symm g` at `F` evaluates `g` at `unitNervePi X n F`. -/
@[simp, grind =]
theorem unitPushforwardEquiv_symm_apply (X : Type) [TopologicalSpace X] [T2Space X]
    [CompactSpace X] (n : ℕ) (g : C(X, ℤ))
    (F : ↑((TauCeti.topologicalNerve (Discrete X)) _⦋n⦌)) :
    (unitPushforwardEquiv X n).symm g F = g (unitNervePi X n F) := by
  change (fiberPushforwardHom (unitNerveIota X n).isLocalHomeomorph
    (CompactlySupportedContinuousMap.continuousMapEquiv g)) F = _
  rw [fiberPushforwardHom_apply, fiberPushforward_homeomorph_apply]
  rfl

/-- The `AddCommGrpCat` isomorphism identifying `(matuiMooreComplex (Discrete X) ℤ).X n` with
`AddCommGrpCat.of C(X, ℤ)`. -/
@[expose] noncomputable def unitPushforwardIso (X : Type) [TopologicalSpace X] [T2Space X]
    [CompactSpace X] (n : ℕ) :
    (matuiMooreComplex (Discrete X) ℤ).X n ≅ AddCommGrpCat.of C(X, ℤ) :=
  (unitPushforwardEquiv X n).toAddCommGrpIso

/-- Definitional unfolding of `unitPushforwardIso`. -/
theorem unitPushforwardIso_def (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (n : ℕ) : unitPushforwardIso X n = (unitPushforwardEquiv X n).toAddCommGrpIso := rfl

/-- Forward application of `unitPushforwardIso X n` agrees with `unitPushforwardEquiv X n`. -/
@[simp, grind =]
theorem unitPushforwardIso_hom_apply (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (n : ℕ) (f : (matuiMooreComplex (Discrete X) ℤ).X n) :
    (unitPushforwardIso X n).hom f = unitPushforwardEquiv X n f := rfl

/-- Inverse application of `unitPushforwardIso X n` agrees with `(unitPushforwardEquiv X n).symm`.
-/
@[simp, grind =]
theorem unitPushforwardIso_inv_apply (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (n : ℕ) (g : C(X, ℤ)) :
    (unitPushforwardIso X n).inv g = (unitPushforwardEquiv X n).symm g := rfl

private theorem unitNerve_delta_eq_iota_comp_pi (X : Type) [TopologicalSpace X] {n : ℕ}
    (i : Fin (n + 2)) (F : ↑((TauCeti.topologicalNerve (Discrete X)) _⦋n + 1⦌)) :
    SimplicialObject.δ (TauCeti.topologicalNerve (Discrete X)) i F =
      unitNerveIota X n (unitNervePi X (n + 1) F) := by
  have hpi :
      unitNervePi X n (SimplicialObject.δ (TauCeti.topologicalNerve (Discrete X)) i F) =
        unitNervePi X (n + 1) F :=
    ConcreteCategory.congr_hom ((lem_iso X).hom.naturality (SimplexCategory.δ i).op) F
  exact (unitNervePi X n).injective (hpi.trans ((unitNervePi X n).apply_symm_apply _).symm)

/-- Lemma `\label{lem:faces}`: under `unitPushforwardIso`, every face map on the Matui simplicial
group of `Discrete X` identifies with `𝟙 (AddCommGrpCat.of C(X, ℤ))`. -/
theorem lem_faces (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (n : ℕ) (i : Fin (n + 2)) :
    (unitPushforwardIso X (n + 1)).inv ≫ (matuiSimplicialObj (Discrete X) ℤ).δ i ≫
        (unitPushforwardIso X n).hom = 𝟙 (AddCommGrpCat.of C(X, ℤ)) := by
  apply AddCommGrpCat.hom_ext
  ext g x
  let f : C_c((TauCeti.topologicalNerve (Discrete X)) _⦋n + 1⦌, ℤ) :=
    (unitPushforwardEquiv X (n + 1)).symm g
  have hpush :
      fiberPushforward (isLocalHomeomorph_topologicalNerve_δ (Discrete X) i) f =
        fiberPushforward (unitNerveIota X n).isLocalHomeomorph
          (fiberPushforward (unitNervePi X (n + 1)).isLocalHomeomorph f) :=
    (fiberPushforward_congr _
      ((unitNerveIota X n).isLocalHomeomorph.comp (unitNervePi X (n + 1)).isLocalHomeomorph)
      (unitNerve_delta_eq_iota_comp_pi X i) f).trans
      (fiberPushforward_comp
        (unitNervePi X (n + 1)).isLocalHomeomorph (unitNerveIota X n).isLocalHomeomorph f)
  have hf_eq :
      fiberPushforward (unitNervePi X (n + 1)).isLocalHomeomorph f =
        CompactlySupportedContinuousMap.continuousMapEquiv g := by
    ext y
    rw [fiberPushforward_homeomorph_apply]
    exact (unitPushforwardEquiv_symm_apply X (n + 1) g _).trans
      (congrArg g ((unitNervePi X (n + 1)).apply_symm_apply y))
  change unitPushforwardEquiv X n
      (fiberPushforwardHom (isLocalHomeomorph_topologicalNerve_δ (Discrete X) i) f) x = g x
  rw [fiberPushforwardHom_apply, hpush, hf_eq, unitPushforwardEquiv_apply,
    fiberPushforward_homeomorph_apply]
  exact congrArg g ((unitNerveIota X n).symm_apply_apply x)

private theorem sum_neg_one_pow_fin (m : ℕ) :
    (∑ i : Fin m, (-1 : ℤ) ^ (i : ℕ)) = if Even m then 0 else 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    by_cases hm : Even m
    · have hm1 : ¬ Even (m + 1) := by simpa [Nat.even_add_one] using hm
      rw [ite_eq_left hm, ite_eq_right hm1, hm.neg_one_pow]
      ring
    · have hm1 : Even (m + 1) := by simpa [Nat.even_add_one] using hm
      have hod : Odd m := Nat.not_even_iff_odd.mp hm
      rw [ite_eq_right hm, ite_eq_left hm1, hod.neg_one_pow]
      ring

/-- Under `unitPushforwardIso`, the Moore differential `∂_{n+1}` conjugates to
`(∑ i : Fin (n + 2), (-1)^i) • 𝟙 (AddCommGrpCat.of C(X, ℤ))`. -/
theorem mooreDifferential_eq_sum_id (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (n : ℕ) :
    (unitPushforwardIso X (n + 1)).inv ≫ (matuiMooreComplex (Discrete X) ℤ).d (n + 1) n ≫
        (unitPushforwardIso X n).hom =
      (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ)) • 𝟙 (AddCommGrpCat.of C(X, ℤ)) := by
  let δ' (i : Fin (n + 2)) :
      (matuiMooreComplex (Discrete X) ℤ).X (n + 1) ⟶ (matuiMooreComplex (Discrete X) ℤ).X n :=
    (matuiSimplicialObj (Discrete X) ℤ).δ i
  have hd :
      (matuiMooreComplex (Discrete X) ℤ).d (n + 1) n =
        ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • δ' i := by
    change ((AlgebraicTopology.alternatingFaceMapComplex AddCommGrpCat).obj
      (matuiSimplicialObj (Discrete X) ℤ)).d (n + 1) n = _
    rw [AlgebraicTopology.alternatingFaceMapComplex_obj_d,
      AlgebraicTopology.AlternatingFaceMapComplex.objD]
    rfl
  rw [hd, Preadditive.sum_comp, Preadditive.comp_sum]
  simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact congrArg ((-1 : ℤ) ^ (i : ℕ) • ·) (lem_faces X n i)

/-- When `n + 1` is odd, the conjugated Moore differential vanishes
(`\eqref{eq:moore-differential}`). -/
theorem mooreDifferential_odd_eq_zero (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {n : ℕ} (hn : Odd (n + 1)) :
    (unitPushforwardIso X (n + 1)).inv ≫ (matuiMooreComplex (Discrete X) ℤ).d (n + 1) n ≫
        (unitPushforwardIso X n).hom = 0 := by
  rw [mooreDifferential_eq_sum_id, sum_neg_one_pow_fin]
  have hev : Even (n + 2) := Nat.even_iff.mpr (by have := Nat.odd_iff.mp hn; omega)
  rw [ite_eq_left hev, zero_zsmul]

/-- When `n + 1` is even, the conjugated Moore differential equals `𝟙 (AddCommGrpCat.of C(X, ℤ))`
(`\eqref{eq:moore-differential}`). -/
theorem mooreDifferential_even_eq_id (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {n : ℕ} (hn : Even (n + 1)) :
    (unitPushforwardIso X (n + 1)).inv ≫ (matuiMooreComplex (Discrete X) ℤ).d (n + 1) n ≫
        (unitPushforwardIso X n).hom = 𝟙 (AddCommGrpCat.of C(X, ℤ)) := by
  rw [mooreDifferential_eq_sum_id, sum_neg_one_pow_fin]
  have hodd : ¬ Even (n + 2) := by rw [Nat.even_add_one]; exact fun h ↦ h hn
  rw [ite_eq_right hodd, one_zsmul]

private noncomputable def unitSimplicialIsoConst (X : Type) [TopologicalSpace X] [T2Space X] :
    matuiSimplicialObj (Discrete X) ℤ ≅
      (Functor.const SimplexCategoryᵒᵖ).obj (AddCommGrpCat.of C_c(X, ℤ)) :=
  let isoHomeo (Δ : SimplexCategoryᵒᵖ) :
      ↑((TauCeti.topologicalNerve (Discrete X)).obj Δ) ≃ₜ X :=
    TopCat.homeoOfIso ((lem_iso X).app Δ)
  { hom :=
      { app := fun Δ ↦ AddCommGrpCat.ofHom
          (fiberPushforwardHom (isoHomeo Δ).isLocalHomeomorph)
        naturality := fun {Δ Δ'} f ↦ by
          change AddCommGrpCat.ofHom (fiberPushforwardHom
              (isLocalHomeomorph_topologicalNerve_map (Discrete X) f.unop)) ≫
            AddCommGrpCat.ofHom (fiberPushforwardHom (isoHomeo Δ').isLocalHomeomorph) =
            AddCommGrpCat.ofHom (fiberPushforwardHom (isoHomeo Δ).isLocalHomeomorph) ≫
              𝟙 (AddCommGrpCat.of C_c(X, ℤ))
          rw [Category.comp_id, ← AddCommGrpCat.ofHom_comp]
          exact congrArg AddCommGrpCat.ofHom
            ((fiberPushforwardHom_comp _ _).symm.trans
              (fiberPushforwardHom_congr _ _ fun F ↦
                ConcreteCategory.congr_hom ((lem_iso X).hom.naturality f) F)) }
    inv :=
      { app := fun Δ ↦ AddCommGrpCat.ofHom
          (fiberPushforwardHom (isoHomeo Δ).symm.isLocalHomeomorph)
        naturality := fun {Δ Δ'} f ↦ by
          change 𝟙 (AddCommGrpCat.of C_c(X, ℤ)) ≫
              AddCommGrpCat.ofHom (fiberPushforwardHom (isoHomeo Δ').symm.isLocalHomeomorph) =
            AddCommGrpCat.ofHom (fiberPushforwardHom (isoHomeo Δ).symm.isLocalHomeomorph) ≫
              AddCommGrpCat.ofHom (fiberPushforwardHom
                (isLocalHomeomorph_topologicalNerve_map (Discrete X) f.unop))
          rw [Category.id_comp, ← AddCommGrpCat.ofHom_comp]
          exact congrArg AddCommGrpCat.ofHom ((fiberPushforwardHom_congr
            (isoHomeo Δ').symm.isLocalHomeomorph
            ((isLocalHomeomorph_topologicalNerve_map (Discrete X) f.unop).comp
              (isoHomeo Δ).symm.isLocalHomeomorph) fun x ↦
            ConcreteCategory.congr_hom ((lem_iso X).inv.naturality f) x).trans
            (fiberPushforwardHom_comp _ _)) }
    hom_inv_id := NatTrans.ext <| funext fun Δ ↦ by
      change AddCommGrpCat.ofHom (fiberPushforwardHom (isoHomeo Δ).isLocalHomeomorph) ≫
        AddCommGrpCat.ofHom (fiberPushforwardHom (isoHomeo Δ).symm.isLocalHomeomorph) =
        𝟙 (AddCommGrpCat.of C_c((TauCeti.topologicalNerve (Discrete X)).obj Δ, ℤ))
      rw [← AddCommGrpCat.ofHom_comp, ← AddCommGrpCat.ofHom_id]
      exact congrArg AddCommGrpCat.ofHom ((fiberPushforwardHom_comp _ _).symm.trans
        ((fiberPushforwardHom_congr _ IsOpenEmbedding.id.isLocalHomeomorph
          fun x ↦ (isoHomeo Δ).symm_apply_apply x).trans
          (fiberPushforwardHom_id IsOpenEmbedding.id.isLocalHomeomorph)))
    inv_hom_id := NatTrans.ext <| funext fun Δ ↦ by
      change AddCommGrpCat.ofHom (fiberPushforwardHom (isoHomeo Δ).symm.isLocalHomeomorph) ≫
        AddCommGrpCat.ofHom (fiberPushforwardHom (isoHomeo Δ).isLocalHomeomorph) =
        𝟙 (AddCommGrpCat.of C_c(X, ℤ))
      rw [← AddCommGrpCat.ofHom_comp, ← AddCommGrpCat.ofHom_id]
      exact congrArg AddCommGrpCat.ofHom ((fiberPushforwardHom_comp _ _).symm.trans
        ((fiberPushforwardHom_congr _ IsOpenEmbedding.id.isLocalHomeomorph
          fun x ↦ (isoHomeo Δ).apply_symm_apply x).trans
          (fiberPushforwardHom_id IsOpenEmbedding.id.isLocalHomeomorph))) }

private noncomputable def unitMooreIsoAlternatingConst (X : Type) [TopologicalSpace X] [T2Space X] :
    matuiMooreComplex (Discrete X) ℤ ≅
      ChainComplex.alternatingConst.obj (AddCommGrpCat.of C_c(X, ℤ)) :=
  (AlgebraicTopology.alternatingFaceMapComplex AddCommGrpCat).mapIso (unitSimplicialIsoConst X) ≪≫
    AlgebraicTopology.alternatingFaceMapComplexConst.app (AddCommGrpCat.of C_c(X, ℤ))

/-- Degree-zero Matui homology of `Discrete X` on compact Hausdorff `X`. -/
noncomputable def mooreHomologyZeroIso (X : Type) [TopologicalSpace X] [T2Space X]
    [CompactSpace X] :
    matuiHomology (Discrete X) ℤ 0 ≅ AddCommGrpCat.of C(X, ℤ) :=
  let e : C_c(X, ℤ) ≃+ C(X, ℤ) :=
    { CompactlySupportedContinuousMap.continuousMapEquiv.symm with map_add' := fun _ _ ↦ rfl }
  (HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.down ℕ) 0).mapIso
      (unitMooreIsoAlternatingConst X) ≪≫
    ChainComplex.alternatingConstHomologyZero (AddCommGrpCat.of C_c(X, ℤ)) ≪≫ e.toAddCommGrpIso

/-- Vanishing of positive-degree Matui homology of `Discrete X`. -/
theorem mooreHomology_higher_isZero (X : Type) [TopologicalSpace X] [T2Space X] :
    ∀ n : ℕ, 1 ≤ n → IsZero (matuiHomology (Discrete X) ℤ n) := fun n hn ↦
  ((ChainComplex.alternatingConst_exactAt (AddCommGrpCat.of C_c(X, ℤ)) n
    (Nat.one_le_iff_ne_zero.mp hn)).of_iso (unitMooreIsoAlternatingConst X).symm).isZero_homology

/-- Contracting homotopy `h_n : C_n(Discrete X; ℤ) → C_{n+1}(Discrete X; ℤ)`. -/
@[expose] noncomputable def unitMooreContractingHomotopy (X : Type) [TopologicalSpace X] [T2Space X]
    [CompactSpace X] (n : ℕ) :
    (matuiMooreComplex (Discrete X) ℤ).X n ⟶ (matuiMooreComplex (Discrete X) ℤ).X (n + 1) :=
  if Odd n then (unitPushforwardIso X n).hom ≫ (unitPushforwardIso X (n + 1)).inv else 0

/-- Definitional unfolding of `unitMooreContractingHomotopy`. -/
theorem unitMooreContractingHomotopy_def (X : Type) [TopologicalSpace X] [T2Space X]
    [CompactSpace X] (n : ℕ) :
    unitMooreContractingHomotopy X n =
      if Odd n then (unitPushforwardIso X n).hom ≫ (unitPushforwardIso X (n + 1)).inv else 0 := rfl

/-- Contracting homotopy relation `\eqref{eq:contraction-identity}` in positive degree `n + 1`. -/
theorem rem_homotopy_succ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] (n : ℕ) :
    unitMooreContractingHomotopy X (n + 1) ≫
        (matuiMooreComplex (Discrete X) ℤ).d (n + 2) (n + 1) +
      (matuiMooreComplex (Discrete X) ℤ).d (n + 1) n ≫ unitMooreContractingHomotopy X n =
      𝟙 ((matuiMooreComplex (Discrete X) ℤ).X (n + 1)) := by
  simp only [unitMooreContractingHomotopy_def]
  have conj_d (m : ℕ) (hm : Even (m + 1)) :
      (matuiMooreComplex (Discrete X) ℤ).d (m + 1) m =
        (unitPushforwardIso X (m + 1)).hom ≫ (unitPushforwardIso X m).inv := by
    have h := congrArg (fun φ ↦ (unitPushforwardIso X (m + 1)).hom ≫ φ ≫
      (unitPushforwardIso X m).inv) (mooreDifferential_even_eq_id X hm)
    simpa [Category.assoc] using h
  rcases Nat.even_or_odd (n + 1) with hev | hodd
  · have hnot : ¬ Odd (n + 1) := Nat.not_odd_iff_even.mpr hev
    have hoddn : Odd n := Nat.odd_iff.mpr (by have := Nat.even_iff.mp hev; omega)
    rw [ite_eq_right hnot, ite_eq_left hoddn, zero_comp, zero_add, conj_d n hev]
    simp [Category.assoc]
  · have hnotn : ¬ Odd n := fun hn ↦ by
      have := Nat.odd_iff.mp hodd; have := Nat.odd_iff.mp hn; omega
    have hev1 : Even (n + 2) := Nat.even_iff.mpr (by have := Nat.odd_iff.mp hodd; omega)
    rw [ite_eq_left hodd, ite_eq_right hnotn, comp_zero, add_zero, conj_d (n + 1) hev1]
    simp [Category.assoc]

/-- Contracting homotopy relation `\eqref{eq:contraction-identity}` for every `n ≥ 1`. -/
theorem rem_homotopy_pos (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {n : ℕ} (hn : 1 ≤ n) :
    unitMooreContractingHomotopy X n ≫ (matuiMooreComplex (Discrete X) ℤ).d (n + 1) n +
        (matuiMooreComplex (Discrete X) ℤ).d n (n - 1) ≫
          unitMooreContractingHomotopy X (n - 1) ≫
          eqToHom (congrArg (matuiMooreComplex (Discrete X) ℤ).X (Nat.sub_add_cancel hn)) =
      𝟙 ((matuiMooreComplex (Discrete X) ℤ).X n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  simpa using rem_homotopy_succ X k

/-- The contracting homotopy relation fails in degree `0` for nonempty `X`.
-/
theorem rem_homotopy_zero_fails (X : Type) [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [Nonempty X] :
    unitMooreContractingHomotopy X 0 ≫ (matuiMooreComplex (Discrete X) ℤ).d 1 0 ≠
      𝟙 ((matuiMooreComplex (Discrete X) ℤ).X 0) := by
  rw [unitMooreContractingHomotopy_def, ite_eq_right (by decide : ¬ Odd 0), zero_comp]
  intro h
  have h1 : (0 : C(X, ℤ)) = ContinuousMap.const X 1 := by
    have hz := ConcreteCategory.congr_hom h ((unitPushforwardIso X 0).inv (ContinuousMap.const X 1))
    simpa using congrArg (unitPushforwardIso X 0).hom hz
  exact zero_ne_one (congrArg (fun f : C(X, ℤ) ↦ f (Classical.arbitrary X)) h1)

end MooreComplex

section MainProposition

private theorem prop_main_of_isEmpty (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X]
    (hcount : Countable C(X, ℤ) ∧ #C(X, ℤ) = ℵ₀) (hcont : #(X →₀ ℤ) = 𝔠)
    (hsep : IsEmpty (AddCommGrpCat.of C(X, ℤ) ≅ AddCommGrpCat.of (X →₀ ℤ))) :
    Nonempty (matuiHomology (Discrete X) ℤ 0 ≅ AddCommGrpCat.of C(X, ℤ)) ∧
    (∀ n : ℕ, 1 ≤ n → IsZero (matuiHomology (Discrete X) ℤ n)) ∧
    Nonempty
      (((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{0} 0).obj
        (AddCommGrpCat.of ℤ)).obj (classifyingSpace (Discrete X)) ≅
        AddCommGrpCat.of (X →₀ ℤ)) ∧
    (Countable C(X, ℤ) ∧ #C(X, ℤ) = ℵ₀) ∧
    #(X →₀ ℤ) = 𝔠 ∧
    IsEmpty
      (matuiHomology (Discrete X) ℤ 0 ≅
        ((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{0} 0).obj
          (AddCommGrpCat.of ℤ)).obj (classifyingSpace (Discrete X))) ∧
    IsEmpty
      (matuiHomology (Discrete X) ℤ 0 ≃+
        ((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{0} 0).obj
          (AddCommGrpCat.of ℤ)).obj (classifyingSpace (Discrete X))) := by
  have h0 :
      IsEmpty
        (matuiHomology (Discrete X) ℤ 0 ≅
          ((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{0} 0).obj
            (AddCommGrpCat.of ℤ)).obj (classifyingSpace (Discrete X))) :=
    ⟨fun iso ↦
      hsep.false ((mooreHomologyZeroIso X).symm ≪≫ iso ≪≫
        singularHomologyZeroClassifyingSpaceUnitGroupoid X)⟩
  exact ⟨⟨mooreHomologyZeroIso X⟩, mooreHomology_higher_isZero X,
    ⟨singularHomologyZeroClassifyingSpaceUnitGroupoid X⟩, hcount, hcont, h0,
    ⟨fun e ↦ h0.false e.toAddCommGrpIso⟩⟩

/-- Proposition `\label{prop:main}` on Cantor space `ℕ → Bool`. -/
theorem prop_main_nat_bool :
    Nonempty (matuiHomology (Discrete (ℕ → Bool)) ℤ 0 ≅ AddCommGrpCat.of C(ℕ → Bool, ℤ)) ∧
    (∀ n : ℕ, 1 ≤ n → IsZero (matuiHomology (Discrete (ℕ → Bool)) ℤ n)) ∧
    Nonempty
      (((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{0} 0).obj
        (AddCommGrpCat.of ℤ)).obj (classifyingSpace (Discrete (ℕ → Bool))) ≅
        AddCommGrpCat.of ((ℕ → Bool) →₀ ℤ)) ∧
    (Countable C(ℕ → Bool, ℤ) ∧ #C(ℕ → Bool, ℤ) = ℵ₀) ∧
    #((ℕ → Bool) →₀ ℤ) = 𝔠 ∧
    IsEmpty
      (matuiHomology (Discrete (ℕ → Bool)) ℤ 0 ≅
        ((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{0} 0).obj
          (AddCommGrpCat.of ℤ)).obj (classifyingSpace (Discrete (ℕ → Bool)))) ∧
    IsEmpty
      (matuiHomology (Discrete (ℕ → Bool)) ℤ 0 ≃+
        ((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{0} 0).obj
          (AddCommGrpCat.of ℤ)).obj (classifyingSpace (Discrete (ℕ → Bool)))) :=
  prop_main_of_isEmpty (ℕ → Bool)
    ⟨countable_continuous_nat_bool_int, mk_continuous_nat_bool_int⟩
    mk_finsupp_int_nat_bool isEmpty_addCommGrpIso_continuous_nat_bool_finsupp

/-- Proposition `\label{prop:main}` on the ternary Cantor set `cantorSet`. -/
theorem prop_main_cantorSet :
    Nonempty (matuiHomology (Discrete cantorSet) ℤ 0 ≅ AddCommGrpCat.of C(cantorSet, ℤ)) ∧
    (∀ n : ℕ, 1 ≤ n → IsZero (matuiHomology (Discrete cantorSet) ℤ n)) ∧
    Nonempty
      (((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{0} 0).obj
        (AddCommGrpCat.of ℤ)).obj (classifyingSpace (Discrete cantorSet)) ≅
        AddCommGrpCat.of (cantorSet →₀ ℤ)) ∧
    (Countable C(cantorSet, ℤ) ∧ #C(cantorSet, ℤ) = ℵ₀) ∧
    #(cantorSet →₀ ℤ) = 𝔠 ∧
    IsEmpty
      (matuiHomology (Discrete cantorSet) ℤ 0 ≅
        ((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{0} 0).obj
          (AddCommGrpCat.of ℤ)).obj (classifyingSpace (Discrete cantorSet))) ∧
    IsEmpty
      (matuiHomology (Discrete cantorSet) ℤ 0 ≃+
        ((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{0} 0).obj
          (AddCommGrpCat.of ℤ)).obj (classifyingSpace (Discrete cantorSet))) := by
  have : CompactSpace cantorSet := cantorSetHomeomorphNatToBool.symm.compactSpace
  have : TotallyDisconnectedSpace cantorSet :=
    cantorSetHomeomorphNatToBool.symm.totallyDisconnectedSpace
  exact prop_main_of_isEmpty cantorSet
    ⟨countable_continuous_cantorSet_int, mk_continuous_cantorSet_int⟩
    mk_finsupp_int_cantorSet isEmpty_addCommGrpIso_continuous_cantorSet_finsupp

/-- Proposition `\label{prop:main}` for any Brouwer-Cantor space `X`. -/
theorem prop_main_brouwer_cantor (X : Type) [TopologicalSpace X] [Nonempty X] [CompactSpace X]
    [T2Space X] [SecondCountableTopology X] [TotallyDisconnectedSpace X]
    (hiso : ∀ x : X, ¬ IsOpen ({x} : Set X)) :
    Nonempty (matuiHomology (Discrete X) ℤ 0 ≅ AddCommGrpCat.of C(X, ℤ)) ∧
    (∀ n : ℕ, 1 ≤ n → IsZero (matuiHomology (Discrete X) ℤ n)) ∧
    Nonempty
      (((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{0} 0).obj
        (AddCommGrpCat.of ℤ)).obj (classifyingSpace (Discrete X)) ≅
        AddCommGrpCat.of (X →₀ ℤ)) ∧
    (Countable C(X, ℤ) ∧ #C(X, ℤ) = ℵ₀) ∧
    #(X →₀ ℤ) = 𝔠 ∧
    IsEmpty
      (matuiHomology (Discrete X) ℤ 0 ≅
        ((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{0} 0).obj
          (AddCommGrpCat.of ℤ)).obj (classifyingSpace (Discrete X))) ∧
    IsEmpty
      (matuiHomology (Discrete X) ℤ 0 ≃+
        ((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{0} 0).obj
          (AddCommGrpCat.of ℤ)).obj (classifyingSpace (Discrete X))) :=
  prop_main_of_isEmpty X
    ⟨countable_continuous_int_of_compact_secondCountable X, mk_continuous_brouwerCantor_int X hiso⟩
    (mk_finsupp_int_brouwerCantor X hiso)
    (isEmpty_addCommGrpIso_continuous_brouwerCantor_finsupp X hiso)

/-- Positive-degree agreement (`\label{rem:onlydeg0}`, `\eqref{eq:sing-vanish}`): for any Hausdorff
totally disconnected space `X` and `n ≥ 1`, both Matui homology and classifying-space singular
homology vanish and are isomorphic. -/
theorem rem_onlydeg0_agreement (X : Type) [TopologicalSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] {n : ℕ} (hn : 1 ≤ n) :
    IsZero (matuiHomology (Discrete X) ℤ n) ∧
    IsZero
      (((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{0} n).obj
        (AddCommGrpCat.of ℤ)).obj (classifyingSpace (Discrete X))) ∧
    Nonempty
      (matuiHomology (Discrete X) ℤ n ≅
        ((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{0} n).obj
          (AddCommGrpCat.of ℤ)).obj (classifyingSpace (Discrete X))) :=
  let hM := mooreHomology_higher_isZero X n hn
  let hS := singularHomology_higher_isZero_classifyingSpaceUnitGroupoid X n hn
  ⟨hM, hS, ⟨hM.iso hS⟩⟩

end MainProposition

end Papers.arxiv_2602_13375
