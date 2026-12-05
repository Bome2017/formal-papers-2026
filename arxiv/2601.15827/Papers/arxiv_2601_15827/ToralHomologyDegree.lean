module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuntal Banerjee, Anubrato Bhattacharyya,
   Krishnendu Gongopadhyay, Subhamoy Mondal, "Reversibility and symmetry of affine toral
   automorphisms", arXiv:2601.15827 (v2), https://arxiv.org/abs/2601.15827. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15827.Preliminaries
public import Papers.arxiv_2601_15827.ToralCovering
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Degree
public import TauCeti.Dynamics.CatMap

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import TauCeti.AlgebraicTopology.Singular.Torus.ZLattice
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Homological Degree of Linear Toral Endomorphisms and Arnold's Cat Map

This module formalizes the homological degree computation of Lemma 4.1
and the Arnold's cat map specialization of Figure `\ref{fig: proj}` in *Reversibility and
symmetry of affine toral automorphisms* (`arXiv:2601.15827v2`):

- For any real `2`-dimensional charted model on `Torus2` and any homological orientation
  `o : TauCeti.HomologicalOrientation Torus2 E 2`, the signed homological degree
  `o.degree o hE ⟨matAct M, matAct_continuous M⟩` equals `M.det` (`matAct_homologicalDegree`),
  and its absolute value equals `|M.det|` (`abs_matAct_homologicalDegree`).
- Arnold's cat matrix `catMapMat = !![2, 1; 1, 1]` coincides with `TauCeti.catMap` and induces a
  bijective covering map of covering degree `1` and homological degree `1`.

## Main declarations

* `Papers.arxiv_2601_15827.matAct_homologicalDegree`,
  `Papers.arxiv_2601_15827.abs_matAct_homologicalDegree`
* `Papers.arxiv_2601_15827.catMapMat`, `Papers.arxiv_2601_15827.catMapMat_def`,
  `Papers.arxiv_2601_15827.catMapMat_det`
* `Papers.arxiv_2601_15827.catMapMat_surjective`,
  `Papers.arxiv_2601_15827.catMapMat_bijective`,
  `Papers.arxiv_2601_15827.catMapMat_coveringDegree`,
  `Papers.arxiv_2601_15827.catMapMat_homologicalDegree`,
  `Papers.arxiv_2601_15827.catMapMat_eq_tauCeti_catMap`

## Source correspondence

* `main.tex` (Section 4):
  - `\label{onto endomorphism}` (Lemma 4.1): `matAct_homologicalDegree`,
    `abs_matAct_homologicalDegree`.
  - Figure `\label{fig: proj}`: `catMapMat`, `catMapMat_eq_tauCeti_catMap`,
    `catMapMat_surjective`, `catMapMat_bijective`, `catMapMat_coveringDegree`,
    `catMapMat_homologicalDegree`.
-/

public section

noncomputable section

open CategoryTheory
open scoped Matrix

namespace Papers.arxiv_2601_15827

/-! ### Homological Degree of `matAct` and Arnold's Cat Map -/

/-- For any real `2`-dimensional charted model on `Torus2` and any homological orientation
`o : TauCeti.HomologicalOrientation Torus2 E 2`, the homological degree of `matAct M` equals
`M.det`. -/
theorem matAct_homologicalDegree {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E Torus2]
    (o : TauCeti.HomologicalOrientation Torus2 E 2) (hE : Module.finrank ℝ E = 2)
    (M : Matrix (Fin 2) (Fin 2) ℤ) :
    o.degree o hE ⟨matAct M, matAct_continuous M⟩ = M.det := by
  let L : Submodule ℤ (Fin 2 → ℝ) := Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2)))
  have hmemL : ∀ v : Fin 2 → ℝ, v ∈ L ↔ ∃ k : Fin 2 → ℤ, v = fun i ↦ (k i : ℝ) := fun v ↦ by
    constructor
    · intro hv
      rw [Submodule.mem_span_range_iff_exists_fun] at hv
      obtain ⟨c, hc⟩ := hv
      refine ⟨c, ?_⟩
      rw [← hc]
      ext i
      rw [Fin.sum_univ_two]
      fin_cases i <;> simp [Pi.basisFun_apply]
    · rintro ⟨k, rfl⟩
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨k, ?_⟩
      ext i
      rw [Fin.sum_univ_two]
      fin_cases i <;> simp [Pi.basisFun_apply]
  let eL : (Fin 2 → ℤ) ≃ₗ[ℤ] L :=
    LinearEquiv.ofBijective
      { toFun := fun k ↦ ⟨fun i ↦ (k i : ℝ), (hmemL _).mpr ⟨k, rfl⟩⟩
        map_add' := fun a b ↦ Subtype.ext (by ext i; simp)
        map_smul' := fun r a ↦ Subtype.ext (by ext i; simp [zsmul_eq_mul]) }
      ⟨fun a b hab ↦ by
          ext i
          have h := congrFun (congrArg Subtype.val hab) i
          dsimp at h
          exact_mod_cast h,
        fun ⟨v, hv⟩ ↦ by
          obtain ⟨k, rfl⟩ := (hmemL v).mp hv
          exact ⟨k, rfl⟩⟩
  let bL : Module.Basis (Fin 2) ℤ L := (Pi.basisFun ℤ (Fin 2)).map eL
  have hbL_apply : ∀ j : Fin 2,
      (bL j : Fin 2 → ℝ) = fun i ↦ ((Pi.single (M := fun _ ↦ ℤ) j 1 i : ℤ) : ℝ) :=
    fun j ↦ by
      change (eL (Pi.basisFun ℤ (Fin 2) j) : Fin 2 → ℝ) = _
      simp only [Pi.basisFun_apply]
      rfl
  let f : (Fin 2 → ℝ) →ₗ[ℤ] (Fin 2 → ℝ) :=
    (Matrix.toLin' (M.map (Int.cast : ℤ → ℝ))).restrictScalars ℤ
  have hf_cont : Continuous f :=
    (LinearMap.toContinuousLinearMap (Matrix.toLin' (M.map (Int.cast : ℤ → ℝ)))).continuous
  have hfL : L ≤ L.comap f := by
    intro v hv
    rw [Submodule.mem_comap, hmemL]
    obtain ⟨k, rfl⟩ := (hmemL v).mp hv
    refine ⟨M *ᵥ k, ?_⟩
    ext i
    change ((M.map (Int.cast : ℤ → ℝ)) *ᵥ fun j ↦ (k j : ℝ)) i = ((M *ᵥ k) i : ℝ)
    simp [Matrix.mulVec, dotProduct, Matrix.map_apply]
  have hfL' : ∀ v ∈ L, f v ∈ L := fun v hv ↦ hfL hv
  have hrel : ∀ x y : Fin 2 → ℝ,
      (toTorus2 x = toTorus2 y) ↔ (AddAction.orbitRel L (Fin 2 → ℝ)) x y :=
    fun x y ↦ by
      rw [AddAction.orbitRel_apply, ← sub_eq_zero, ← map_sub, toTorus2_eq_zero_iff, ← hmemL]
      constructor
      · intro h
        exact ⟨⟨x - y, h⟩, sub_add_cancel x y⟩
      · rintro ⟨⟨w, hw⟩, hwy⟩
        have hwx : w = x - y := eq_sub_of_add_eq hwy
        exact hwx ▸ hw
  let fwdQ : Torus2 → AddAction.orbitRel.Quotient L (Fin 2 → ℝ) := fun q ↦
    Quotient.mk'' (toTorus2_surjective q).choose
  have hfwdQ_mk : ∀ v : Fin 2 → ℝ, fwdQ (toTorus2 v) = Quotient.mk'' v := fun v ↦ by
    dsimp [fwdQ]
    exact Quotient.sound' ((hrel _ v).mp (toTorus2_surjective (toTorus2 v)).choose_spec)
  let bwdQ : AddAction.orbitRel.Quotient L (Fin 2 → ℝ) → Torus2 :=
    Quotient.lift toTorus2 fun x y h ↦ (hrel x y).mpr h
  let eT : Torus2 ≃ₜ AddAction.orbitRel.Quotient L (Fin 2 → ℝ) :=
    { toFun := fwdQ
      invFun := bwdQ
      left_inv := fun q ↦ by
        obtain ⟨v, rfl⟩ := toTorus2_surjective q
        rw [hfwdQ_mk]
        rfl
      right_inv := fun z ↦ by
        induction z using Quotient.ind with
        | _ v => exact hfwdQ_mk v
      continuous_toFun := toTorus2_isOpenQuotientMap.isQuotientMap.continuous_iff.mpr (by
        have hfun : fwdQ ∘ toTorus2 = Quotient.mk'' := funext hfwdQ_mk
        rw [hfun]
        exact continuous_quot_mk)
      continuous_invFun := (isQuotientMap_quotient_mk').continuous_iff.mpr
        toTorus2_isOpenQuotientMap.continuous }
  let gT : C(Torus2, Torus2) := ⟨matAct M, matAct_continuous M⟩
  let gQ :
      C(AddAction.orbitRel.Quotient L (Fin 2 → ℝ), AddAction.orbitRel.Quotient L (Fin 2 → ℝ)) :=
    ⟨L.orbitRelQuotientMap L f hfL, L.continuous_orbitRelQuotientMap L hfL hf_cont⟩
  let eTMap : C(Torus2, AddAction.orbitRel.Quotient L (Fin 2 → ℝ)) := ⟨eT, eT.continuous⟩
  let eTInv : C(AddAction.orbitRel.Quotient L (Fin 2 → ℝ), Torus2) := ⟨eT.symm, eT.symm.continuous⟩
  have hconj : gQ.comp eTMap = eTMap.comp gT := by
    ext q
    obtain ⟨v, rfl⟩ := toTorus2_surjective q
    change L.orbitRelQuotientMap L f hfL (fwdQ (toTorus2 v)) =
      fwdQ (matAct M (toTorus2 v))
    rw [hfwdQ_mk, matAct_toTorus2, hfwdQ_mk]
    exact L.orbitRelQuotientMap_mk L f hfL v
  have hdeg_act : ∀ c : ((TauCeti.singularChains ℤ).obj (TopCat.of Torus2)).homology 2,
      ContinuousMap.singularHomologyMap ℤ 2 gT c = o.degree o hE gT • c := by
    intro c
    let α := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).mapIso
      (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso
    let eα := α.app (TopCat.of Torus2)
    obtain ⟨γ, rfl⟩ := (ConcreteCategory.bijective_of_isIso eα.hom).2 c
    have hnat : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom gT) ≫ eα.hom =
        eα.hom ≫ ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom gT) :=
      α.hom.naturality (TopCat.ofHom gT)
    have hnat_γ := congrArg (fun φ ↦ φ.hom γ) hnat
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat_γ
    change (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom gT)).hom (eα.hom.hom γ) = _
    rw [← hnat_γ, o.singularHomologyMap_eq_degree_smul hE gT γ, map_zsmul]
    rfl
  have hmat : LinearMap.toMatrix bL bL (f.restrict hfL') = M := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    have hval : (f.restrict hfL' (bL j) : Fin 2 → ℝ) =
        fun l ↦ ((M *ᵥ Pi.single j 1 : Fin 2 → ℤ) l : ℝ) := by
      ext l
      change ((M.map (Int.cast : ℤ → ℝ)) *ᵥ (bL j : Fin 2 → ℝ)) l = _
      rw [hbL_apply]
      simp [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.single_apply]
    have hmem_col : (fun l ↦ ((M *ᵥ Pi.single j 1 : Fin 2 → ℤ) l : ℝ)) ∈ L :=
      (hmemL _).mpr ⟨M *ᵥ Pi.single j 1, rfl⟩
    have h1 : f.restrict hfL' (bL j) = ⟨_, hmem_col⟩ := Subtype.ext hval
    have hmk : (⟨_, hmem_col⟩ : L) = ∑ r : Fin 2, (M *ᵥ Pi.single j 1) r • bL r := by
      apply Subtype.ext
      rw [Submodule.coe_sum, Fin.sum_univ_two]
      ext l
      fin_cases l <;> simp [SetLike.val_smul, hbL_apply, Pi.single_apply]
    rw [h1, hmk, map_sum]
    simp only [map_zsmul, Module.Basis.repr_self, Pi.smul_apply, Matrix.mulVec_single]
    rw [Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp
  have hdet_eq : LinearMap.det (f.restrict hfL') = M.det := by
    rw [← LinearMap.det_toMatrix bL, hmat]
  let cQ := (L.orbitRelQuotientHomologyEquiv 2).symm (bL.exteriorPowerTopEquiv.symm 1)
  let c₀ := ContinuousMap.singularHomologyMap ℤ 2 eTInv cQ
  have heTc₀ : ContinuousMap.singularHomologyMap ℤ 2 eTMap c₀ = cQ := by
    rw [← ContinuousMap.singularHomologyMap_comp]
    have hcomp : eTMap.comp eTInv = ContinuousMap.id _ := by
      ext x; exact eT.apply_symm_apply x
    rw [hcomp, ContinuousMap.singularHomologyMap_id]
  have h1 : L.orbitRelQuotientHomologyEquiv 2
      (ContinuousMap.singularHomologyMap ℤ 2 (eTMap.comp gT) c₀) =
      o.degree o hE gT • bL.exteriorPowerTopEquiv.symm 1 := by
    rw [ContinuousMap.singularHomologyMap_comp, hdeg_act c₀, map_zsmul, map_zsmul, heTc₀,
      LinearEquiv.apply_symm_apply]
  have h2 : L.orbitRelQuotientHomologyEquiv 2
      (ContinuousMap.singularHomologyMap ℤ 2 (gQ.comp eTMap) c₀) =
      M.det • bL.exteriorPowerTopEquiv.symm 1 := by
    rw [ContinuousMap.singularHomologyMap_comp, heTc₀,
      L.orbitRelQuotientHomologyEquiv_singularHomologyMap L hf_cont hfL 2 cQ,
      LinearEquiv.apply_symm_apply, bL.map_exteriorPower_top_eq_det_smul (f.restrict hfL'),
      hdet_eq, LinearMap.smul_apply, LinearMap.id_apply]
  rw [hconj] at h2
  have heq := congrArg bL.exteriorPowerTopEquiv (h1.symm.trans h2)
  rw [map_zsmul, map_zsmul, LinearEquiv.apply_symm_apply, zsmul_eq_mul, zsmul_eq_mul,
    mul_one, mul_one] at heq
  exact heq

/-- Absolute homological degree of `matAct M` equals `|M.det|`. -/
theorem abs_matAct_homologicalDegree {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E Torus2]
    (o : TauCeti.HomologicalOrientation Torus2 E 2) (hE : Module.finrank ℝ E = 2)
    (M : Matrix (Fin 2) (Fin 2) ℤ) :
    |o.degree o hE ⟨matAct M, matAct_continuous M⟩| = |M.det| := by
  rw [matAct_homologicalDegree o hE M]

/-- Integer matrix of Arnold's cat map `[[2, 1], [1, 1]]`. -/
@[expose]
def catMapMat : Matrix (Fin 2) (Fin 2) ℤ := !![2, 1; 1, 1]

/-- Definitional unfolding of `catMapMat`. -/
theorem catMapMat_def : catMapMat = !![2, 1; 1, 1] :=
  rfl

/-- `catMapMat` has determinant `1`. -/
@[simp]
theorem catMapMat_det : catMapMat.det = 1 := by
  decide

/-- Arnold's cat map on `Torus2` is surjective. -/
theorem catMapMat_surjective : Function.Surjective (matAct catMapMat) :=
  matAct_surjective (by decide)

/-- Arnold's cat map on `Torus2` is bijective. -/
theorem catMapMat_bijective : Function.Bijective (matAct catMapMat) := by
  refine ⟨fun x y hxy ↦ ?_, catMapMat_surjective⟩
  let invM : Matrix (Fin 2) (Fin 2) ℤ := !![1, -1; -1, 2]
  have hmul : invM * catMapMat = 1 := by decide
  calc x = matAct (invM * catMapMat) x := by rw [hmul, matAct_one]
    _ = matAct invM (matAct catMapMat y) := by rw [matAct_mul, hxy]
    _ = y := by rw [← matAct_mul, hmul, matAct_one]

/-- Arnold's cat map on `Torus2` has covering degree `1` at every point. -/
theorem catMapMat_coveringDegree (y : Torus2) :
    (matAct_isCoveringMap (M := catMapMat) (by decide)).degree y = 1 := by
  simpa using matAct_coveringDegree (M := catMapMat) (by decide) y

/-- Arnold's cat map on `Torus2` has homological degree `1`. -/
theorem catMapMat_homologicalDegree {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E Torus2]
    (o : TauCeti.HomologicalOrientation Torus2 E 2) (hE : Module.finrank ℝ E = 2) :
    o.degree o hE ⟨matAct catMapMat, matAct_continuous catMapMat⟩ = 1 := by
  simpa using matAct_homologicalDegree o hE catMapMat

/-- `catMapMat` coincides with TauCeti's canonical `TauCeti.catMap`. -/
theorem catMapMat_eq_tauCeti_catMap : catMapMat = TauCeti.catMap := by
  rw [catMapMat_def, TauCeti.catMap_def]

end Papers.arxiv_2601_15827
