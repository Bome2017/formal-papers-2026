module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Jens
Agerberg, Wojciech Chachólski, and Christina Kapatsori, "Choosing the Geometry: valuations, norms,
and contours.", arXiv:2608.14915 (v1), https://arxiv.org/abs/2608.14915v1. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Topology.EMetricSpace.Basic
public import Papers.arxiv_2608_14915.GafvertTheorem

import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Tactic.FinCases

/-!
# Distances Induced by Simple Norms

Sections 8.1–8.3 of Agerberg–Chachólski–Kapatsori (`arXiv:2608.14915v1`) under
standard Lean axioms: free powers `K(v, -)^{⊕ n}`, the span comparison lemma bounding `β₀` supports
and pointwise dimensions, the exact `d_N`-distance formula on free powers and parameters, separation
up to isomorphism for unital contours, and the induced extended (pseudo)metric and topology on
isomorphism classes `TameIsoClass K ℓ`.
* Source (`arxiv.tex`, `arXiv:2608.14915v1`): `\label{asfgdfhgf}`
  (`span_betti0_and_finrank_le_of_contourNorm_lt_top`); `\label{asfhgfgdjgh}` (`tameFreePower`,
  `contourNorm_dist_tameFreePower`, `contourNorm_dist_tameFreeOne`, `extParamDist_contourNorm`,
  `paramDist_contourNorm`, `extParamDist_contourNorm_eq_zero_iff_eq_iff_isUnital`);
  `\label{asdgadsfth}` (`contourNorm_dist_eq_zero_iff_nonempty_iso`, `TameIsoClass`, `tameIsoDist`,
  `tameIsoPseudoEMetricSpace`, `tameIsoEMetricSpace`, `tameIsoTopology`).
* Source discrepancies: None.
-/

@[expose] public section
open scoped NNReal ENNReal
noncomputable section
namespace Papers.arxiv_2608_14915.Persistence
open CategoryTheory CategoryTheory.Limits ZeroObject

local instance instSubsingletonDistancesParamPosetHom {ℓ : ℕ} {u v : ParamPoset ℓ} :
    Subsingleton (u ⟶ v) := ⟨fun _ _ ↦ funext fun _ ↦ Subsingleton.elim _ _⟩

universe u

section FreePowers
/-- Direct sum `K(v, -)^{⊕ n}` of `n` copies of `tameFreeOne K ℓ v` in `TameFunctor K ℓ`. -/
abbrev tameFreePower (K : Type u) [Field K] (ℓ : ℕ) (v : ExtParamPoset ℓ) (n : ℕ) :
    TameFunctor K ℓ := ⨁ fun _ : Fin n ↦ tameFreeOne K ℓ v
lemma tameFreePower_def (K : Type u) [Field K] (ℓ : ℕ) (v : ExtParamPoset ℓ) (n : ℕ) :
    tameFreePower K ℓ v n = ⨁ fun _ : Fin n ↦ tameFreeOne K ℓ v := rfl

section BasicFreePower
variable (K : Type u) [Field K] (ℓ : ℕ)
/-- For `n = 0`, `tameFreePower K ℓ v 0` is a zero object. -/
theorem isZero_tameFreePower_zero (v : ExtParamPoset ℓ) : IsZero (tameFreePower K ℓ v 0) :=
  ⟨fun _ ↦ ⟨⟨0⟩, fun _ ↦ biproduct.hom_ext' _ _ fun i ↦ Fin.elim0 i⟩,
    fun _ ↦ ⟨⟨0⟩, fun _ ↦ biproduct.hom_ext _ _ fun i ↦ Fin.elim0 i⟩⟩
/-- At `v = ⊤`, `tameFreePower K ℓ ⊤ n` is a zero object for every `n`. -/
theorem isZero_tameFreePower_top (n : ℕ) : IsZero (tameFreePower K ℓ ⊤ n) :=
  ⟨fun _ ↦ ⟨⟨0⟩, fun _ ↦ biproduct.hom_ext' _ _ fun _ ↦ isZero_tameFreeOne_top.eq_of_src _ _⟩,
    fun _ ↦ ⟨⟨0⟩, fun _ ↦ biproduct.hom_ext _ _ fun _ ↦ isZero_tameFreeOne_top.eq_of_tgt _ _⟩⟩
/-- Canonical isomorphism `tameFreePower K ℓ v 1 ≅ tameFreeOne K ℓ v`. -/
def tameFreePowerOneIso (v : ExtParamPoset ℓ) : tameFreePower K ℓ v 1 ≅ tameFreeOne K ℓ v where
  hom := biproduct.π (fun _ : Fin 1 ↦ tameFreeOne K ℓ v) 0
  inv := biproduct.ι (fun _ : Fin 1 ↦ tameFreeOne K ℓ v) 0
  hom_inv_id := biproduct.hom_ext' _ _ fun i ↦ by fin_cases i; simp
  inv_hom_id := biproduct.ι_π_self _ 0
/-- Canonical biproduct decomposition
`tameFreePower K ℓ v m ⊞ tameFreePower K ℓ v k ≅ tameFreePower K ℓ v (m + k)`. -/
def tameFreePowerAddIso (v : ExtParamPoset ℓ) (m k : ℕ) :
    tameFreePower K ℓ v m ⊞ tameFreePower K ℓ v k ≅ tameFreePower K ℓ v (m + k) where
  hom := biprod.desc
    (biproduct.desc fun i : Fin m ↦
      biproduct.ι (fun _ : Fin (m + k) ↦ tameFreeOne K ℓ v) (Fin.castAdd k i))
    (biproduct.desc fun j : Fin k ↦
      biproduct.ι (fun _ : Fin (m + k) ↦ tameFreeOne K ℓ v) (Fin.natAdd m j))
  inv := biproduct.desc fun r : Fin (m + k) ↦ Fin.addCases
    (fun i : Fin m ↦ biproduct.ι (fun _ : Fin m ↦ tameFreeOne K ℓ v) i ≫ biprod.inl)
    (fun j : Fin k ↦ biproduct.ι (fun _ : Fin k ↦ tameFreeOne K ℓ v) j ≫ biprod.inr) r
  hom_inv_id := by
    apply biprod.hom_ext'
    · rw [biprod.inl_desc_assoc, Category.comp_id]
      exact biproduct.hom_ext' _ _ fun i ↦ by simp [Fin.addCases_left]
    · rw [biprod.inr_desc_assoc, Category.comp_id]
      exact biproduct.hom_ext' _ _ fun j ↦ by simp [Fin.addCases_right]
  inv_hom_id := biproduct.hom_ext' _ _ fun r ↦
    Fin.addCases (fun i ↦ by simp [Fin.addCases_left]) (fun j ↦ by simp [Fin.addCases_right]) r
/-- Diagonal parameter inclusion `K(w, -)^{⊕ m} ↪ K(v, -)^{⊕ m}` for `v ≤ w`. -/
def tameFreePowerIncl {v w : ExtParamPoset ℓ} (hvw : v ≤ w) (m : ℕ) :
    tameFreePower K ℓ w m ⟶ tameFreePower K ℓ v m :=
  biproduct.map fun _ : Fin m ↦ tameFreeOneIncl K ℓ hvw
instance instMonoTameFreePowerIncl {v w : ExtParamPoset ℓ} (hvw : v ≤ w) (m : ℕ) :
    Mono (tameFreePowerIncl K ℓ hvw m) :=
  ⟨fun _ _ h ↦ biproduct.hom_ext _ _ fun i ↦ (cancel_mono (tameFreeOneIncl K ℓ hvw)).mp
    (by simpa [tameFreePowerIncl] using congrArg (· ≫ biproduct.π _ i) h)⟩
private lemma app_biproduct_total {n : ℕ} (F : Fin n → TameFunctor K ℓ) (u : ParamPoset ℓ)
    (z : (⨁ F).obj.obj u) :
    ∑ i : Fin n, Rep.appMap (biproduct.ι F i).hom u (Rep.appMap (biproduct.π F i).hom u z) = z := by
  let homAdd : (⨁ F ⟶ ⨁ F) →+ ((⨁ F).obj ⟶ (⨁ F).obj) :=
    { toFun := (·.hom), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have h := congrArg (fun k : ⨁ F ⟶ ⨁ F ↦ Rep.appMap (homAdd k) u z) (biproduct.total (f := F))
  rw [map_sum homAdd, Rep.appMap_sum, LinearMap.coe_sum, Finset.sum_apply] at h; exact h
private def tameFreePowerObjLinearEquiv (v : ExtParamPoset ℓ) (n : ℕ) (x : ParamPoset ℓ) :
    (tameFreePower K ℓ v n).obj.obj x ≃ₗ[K] (Fin n → (freeOne K ℓ v).obj x) where
  toFun z i := Rep.appMap (biproduct.π (fun _ : Fin n ↦ tameFreeOne K ℓ v) i).hom x z
  map_add' z₁ z₂ := funext fun i ↦ map_add _ z₁ z₂
  map_smul' r z := funext fun i ↦ map_smul _ r z
  invFun φ := ∑ i : Fin n,
    Rep.appMap (biproduct.ι (fun _ : Fin n ↦ tameFreeOne K ℓ v) i).hom x (φ i)
  left_inv z := app_biproduct_total K ℓ _ x z
  right_inv φ := funext fun j ↦ by
    let F : Fin n → TameFunctor K ℓ := fun _ ↦ tameFreeOne K ℓ v
    change (Rep.appMap (biproduct.π F j).hom x)
      (∑ i : Fin n, Rep.appMap (biproduct.ι F i).hom x (φ i)) = φ j
    rw [map_sum]
    have hsum := Finset.sum_eq_single j
      (fun i _ hij ↦ congrArg (fun k : F i ⟶ F j ↦ Rep.appMap k.hom x (φ i))
        (biproduct.ι_π_ne F hij))
      (fun hj ↦ absurd (Finset.mem_univ j) hj)
    exact hsum.trans (congrArg (fun k : F j ⟶ F j ↦ Rep.appMap k.hom x (φ j))
      (biproduct.ι_π_self F j))
/-- Transition maps of `tameFreePower K ℓ v n` are injective for all `x ≤ y` in `[0, ∞)^ℓ`. -/
theorem injective_evalMap_tameFreePower (v : ExtParamPoset ℓ) (n : ℕ) {x y : ParamPoset ℓ}
    (hxy : x ≤ y) : Function.Injective (Rep.evalMap (tameFreePower K ℓ v n).obj hxy) := by
  have hinj1 : Function.Injective (Rep.evalMap (freeOne K ℓ v) hxy) := by
    by_cases hvx : v ≤ (x : ExtParamPoset ℓ)
    · have := isIso_freeOne_map_of_le K ℓ hxy hvx
      exact (FGModuleCat.isoToLinearEquiv
        (asIso ((freeOne K ℓ v).map (ParamPoset.homOfLE hxy)))).injective
    · have := subsingleton_freeOne_obj_of_not_le K ℓ (v := v) (x := x) hvx
      exact fun _ _ _ ↦ Subsingleton.elim _ _
  let F : Fin n → TameFunctor K ℓ := fun _ ↦ tameFreeOne K ℓ v
  intro z₁ z₂ hz
  rw [← app_biproduct_total K ℓ F x z₁, ← app_biproduct_total K ℓ F x z₂]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (Rep.appMap (biproduct.ι F i).hom x) (hinj1 ?_)
  change Rep.evalMap (F i).obj hxy (Rep.appMap (biproduct.π F i).hom x z₁) =
    Rep.evalMap (F i).obj hxy (Rep.appMap (biproduct.π F i).hom x z₂)
  rw [← Rep.appMap_evalMap (biproduct.π F i).hom hxy z₁,
    ← Rep.appMap_evalMap (biproduct.π F i).hom hxy z₂, hz]
/-- When `v ≤ ↑x`, `(tameFreePower K ℓ v n)(x)` has dimension `n`. -/
theorem finrank_tameFreePower_obj_of_le {v : ExtParamPoset ℓ} {x : ParamPoset ℓ}
    (hvx : v ≤ (x : ExtParamPoset ℓ)) (n : ℕ) :
    Module.finrank K ((tameFreePower K ℓ v n).obj.obj x) = n := by
  rw [(tameFreePowerObjLinearEquiv K ℓ v n x).finrank_eq, Module.finrank_pi_fintype K]
  simp [finrank_freeOne_obj_of_le K ℓ hvx]
/-- At every parameter `x`, `(tameFreePower K ℓ v n)(x)` has dimension at most `n`. -/
theorem finrank_tameFreePower_obj_le (v : ExtParamPoset ℓ) (n : ℕ) (x : ParamPoset ℓ) :
    Module.finrank K ((tameFreePower K ℓ v n).obj.obj x) ≤ n := by
  by_cases hvx : v ≤ (x : ExtParamPoset ℓ)
  · exact (finrank_tameFreePower_obj_of_le K ℓ hvx n).le
  · rw [(tameFreePowerObjLinearEquiv K ℓ v n x).finrank_eq, Module.finrank_pi_fintype K]
    simp [finrank_freeOne_obj_of_not_le K ℓ hvx]
/-- Zeroth Betti diagram of `tameFreePower K ℓ ↑v n` for a finite parameter `v ∈ [0, ∞)^ℓ`. -/
@[simp] theorem betti0_tameFreePower_coe (v : ParamPoset ℓ) (n : ℕ) :
    betti0 (tameFreePower K ℓ (v : ExtParamPoset ℓ) n) = Finsupp.single v n := by
  classical
  have : PreservesBinaryBiproducts (isTame K ℓ).ι :=
    preservesBinaryBiproducts_of_preservesBinaryProducts (isTame K ℓ).ι
  have : (isTame K ℓ).ι.Additive := Functor.additive_of_preservesBinaryBiproducts (isTame K ℓ).ι
  let tup : ParamTuple ℓ n := fun _ ↦ v
  let eRep : (isTame K ℓ).ι.obj (tameFreePower K ℓ ↑v n) ≅
      (isTame K ℓ).ι.obj (tameFreeByDiagram K ℓ (diagramOfTuple ℓ tup)) :=
    (isTame K ℓ).ι.mapBiproduct (fun _ : Fin n ↦ tameFreeOne K ℓ ↑v) ≪≫
      freeTupleIsoFreeByDiagram K ℓ tup
  rw [(betti_eq_of_iso ((isTame K ℓ).ι.preimageIso eRep)).1]; ext u; rw [betti0_apply]
  change Module.finrank K (topQuot (freeByDiagram K ℓ (diagramOfTuple ℓ tup)) u) = _
  rw [finrank_topQuot_freeByDiagram, diagramOfTuple_apply, Finsupp.single_apply]
  by_cases hvu : v = u <;> simp [tup, hvu]
end BasicFreePower

section FreePowerNorm
variable {K : Type u} [Field K] {ℓ : ℕ}
/-- Contour norm of a single-generator free functor: `N_*(K(v, -)) = δ(v, ⊤)`. -/
@[simp] theorem contourNorm_tameFreeOne (c : Contour ℓ) (v : ExtParamPoset ℓ) :
    contourNorm K c (tameFreeOne K ℓ v) = c.stepFunction v ⊤ :=
  ENNReal.eq_of_forall_le_nnreal_iff fun t ↦ by
    rw [contourNorm_le_coe_iff, contourZeroSet_tameFreeOne, Set.mem_ofPred_eq,
      Contour.stepFunction_le_coe_iff, top_le_iff]
/-- For `n > 0`, `N_*(K(v, -)^{⊕ n}) = δ(v, ⊤)`. -/
theorem contourNorm_tameFreePower_of_pos (c : Contour ℓ) (v : ExtParamPoset ℓ) :
    ∀ {n : ℕ}, 0 < n → contourNorm K c (tameFreePower K ℓ v n) = c.stepFunction v ⊤
  | 0, hn => absurd hn (lt_irrefl 0)
  | 1, _ => ((contourNorm K c).map_eq_of_iso (tameFreePowerOneIso K ℓ v)).trans
      (contourNorm_tameFreeOne c v)
  | n + 2, _ => by
      rw [← (contourNorm K c).map_eq_of_iso (tameFreePowerAddIso K ℓ v (n + 1) 1),
        contourNorm_biprod, contourNorm_tameFreePower_of_pos c v (Nat.succ_pos n),
        (contourNorm K c).map_eq_of_iso (tameFreePowerOneIso K ℓ v), contourNorm_tameFreeOne,
        max_self]
private lemma contourNorm_toValuation_eq_contourValuation_of_mono (c : Contour ℓ)
    {X Y : TameFunctor K ℓ} (f : X ⟶ Y) [Mono f] :
    (contourNorm K c).toValuation f = contourValuation K c f := by
  have hk : IsZero (kernel f) := KernelFork.IsLimit.isZero_of_mono (limit.isLimit _)
  rw [AbelianNorm.toValuation_apply, (contourNorm K c).map_eq_zero_of_isZero hk, zero_add,
    contourNorm_apply, contourValuation_eq_contourNormVal_cokernel_of_mono]
private lemma contourValuation_tameFreePowerIncl_le (c : Contour ℓ) {v w : ExtParamPoset ℓ}
    (hvw : v ≤ w) : ∀ m : ℕ, contourValuation K c (tameFreePowerIncl K ℓ hvw m) ≤
      contourValuation K c (tameFreeOneIncl K ℓ hvw)
  | 0 => by
      have : IsIso (tameFreePowerIncl K ℓ hvw 0) :=
        (isZero_tameFreePower_zero K ℓ w).isIso (isZero_tameFreePower_zero K ℓ v) _
      rw [(contourValuation K c).map_of_isIso]; simp
  | m + 1 => by
      have hcs : (contourValuation K c).IsCompSubadditive := isCompSubadditive_contourValuation c
      let g1 : tameFreePower K ℓ w 1 ⟶ tameFreePower K ℓ v 1 :=
        (tameFreePowerOneIso K ℓ w).hom ≫
          (tameFreeOneIncl K ℓ hvw ≫ (tameFreePowerOneIso K ℓ v).symm.hom)
      have hfac : tameFreePowerIncl K ℓ hvw (m + 1) =
          (tameFreePowerAddIso K ℓ w m 1).symm.hom ≫
            (biprod.map (tameFreePowerIncl K ℓ hvw m) g1 ≫
              (tameFreePowerAddIso K ℓ v m 1).hom) := by
        apply biproduct.hom_ext'; intro r; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r
        · simp [tameFreePowerAddIso, tameFreePowerIncl, Fin.addCases_left]
        · fin_cases j
          simp [tameFreePowerAddIso, tameFreePowerIncl, tameFreePowerOneIso, g1, Fin.addCases_right]
      rw [hfac, (contourValuation K c).map_eq_of_comp_iso_left (tameFreePowerAddIso K ℓ w m 1).symm
        _ hcs, (contourValuation K c).map_eq_of_comp_iso_right _ (tameFreePowerAddIso K ℓ v m 1)
        hcs, contourValuation_biprod_map]
      refine max_le (contourValuation_tameFreePowerIncl_le c hvw m) ?_; dsimp only [g1]
      rw [(contourValuation K c).map_eq_of_comp_iso_left (tameFreePowerOneIso K ℓ w) _ hcs,
        (contourValuation K c).map_eq_of_comp_iso_right _ (tameFreePowerOneIso K ℓ v).symm hcs]
end FreePowerNorm
end FreePowers

section SpanLemma
variable {K : Type u} [Field K] {ℓ : ℕ}
private lemma mem_range_appMap_of_cokernel_appMap_eq_zero {W X : TameFunctor K ℓ} (f : W ⟶ X)
    (u : ParamPoset ℓ) {y : X.obj.obj u} (hy : Rep.appMap (cokernel.π f).hom u y = 0) :
    y ∈ LinearMap.range (Rep.appMap f.hom u) := by
  let E := tameEval (K := K) u
  let hc := isColimitCoforkMapOfIsColimit' E (cokernel.condition f) (cokernelIsCokernel f)
  let R := LinearMap.range (Rep.appMap f.hom u)
  let q : E.obj X ⟶ FGModuleCat.of K (X.obj.obj u ⧸ R) := FGModuleCat.ofHom (Submodule.mkQ R)
  have hfq : E.map f ≫ q = 0 := FGModuleCat.hom_ext <| LinearMap.ext fun w ↦
    (Submodule.Quotient.mk_eq_zero R).mpr ⟨w, rfl⟩
  let d : E.obj (cokernel f) ⟶ FGModuleCat.of K (X.obj.obj u ⧸ R) :=
    hc.desc (CokernelCofork.ofπ q hfq)
  have hfac : E.map (cokernel.π f) ≫ d = q := hc.fac (CokernelCofork.ofπ q hfq) .one
  let dLin : (cokernel f).obj.obj u →ₗ[K] X.obj.obj u ⧸ R := d.hom.hom
  have h : Submodule.mkQ R y = dLin (Rep.appMap (cokernel.π f).hom u y) :=
    congrArg (fun k : E.obj X ⟶ FGModuleCat.of K (X.obj.obj u ⧸ R) ↦ k.hom.hom y) hfac.symm
  exact (Submodule.Quotient.mk_eq_zero R).mp (by change R.mkQ y = 0; rw [h, hy, map_zero])
private lemma exists_kernel_appMap_of_appMap_eq_zero {W Y : TameFunctor K ℓ} (g : W ⟶ Y)
    (u : ParamPoset ℓ) {w : W.obj.obj u} (hw : Rep.appMap g.hom u w = 0) :
    ∃ z : (kernel g).obj.obj u, Rep.appMap (kernel.ι g).hom u z = w := by
  let E := tameEval (K := K) u
  let hk := isLimitForkMapOfIsLimit' E (kernel.condition g) (kernelIsKernel g)
  let l : FGModuleCat.of K K ⟶ E.obj W :=
    FGModuleCat.ofHom (LinearMap.toSpanSingleton K (W.obj.obj u) w)
  have hlg : l ≫ E.map g = 0 := FGModuleCat.hom_ext <| LinearMap.ext fun r ↦ by
    change Rep.appMap g.hom u (r • w) = 0; rw [map_smul, hw, smul_zero]
  let lift : FGModuleCat.of K K ⟶ E.obj (kernel g) := hk.lift (KernelFork.ofι l hlg)
  have hfac : lift ≫ E.map (kernel.ι g) = l := hk.fac (KernelFork.ofι l hlg) .zero
  let liftLin : K →ₗ[K] (kernel g).obj.obj u := lift.hom.hom
  refine ⟨liftLin 1, ?_⟩
  have h := congrArg (fun k : FGModuleCat.of K K ⟶ E.obj W ↦ k.hom.hom (1 : K)) hfac
  change Rep.appMap (kernel.ι g).hom u (liftLin 1) = (1 : K) • w at h; rwa [one_smul] at h
private lemma exists_mem_support_betti0_le_of_ne_zero {Y : TameFunctor K ℓ} {u : ParamPoset ℓ}
    {y : Y.obj.obj u} (hy : y ≠ 0) : ∃ b ∈ (betti0 Y).support, b ≤ u := by
  by_contra! hall; let tup := tupleOfDiagram ℓ (betti0 Y)
  let q : freeTuple K ℓ tup ⟶ Y.obj := (freeTupleOfDiagramIso K ℓ (betti0 Y)).hom ≫ minCover Y
  have : Epi q := epi_comp _ _; obtain ⟨z, rfl⟩ := (Rep.epi_iff q).mp inferInstance u y
  have htot := congrArg (fun k : freeTuple K ℓ tup ⟶ freeTuple K ℓ tup ↦ Rep.appMap k u z)
    (biproduct.total (f := fun i ↦ freeOne K ℓ ↑(tup i)))
  rw [Rep.appMap_sum, LinearMap.coe_sum, Finset.sum_apply, Rep.appMap_id, LinearMap.id_apply]
    at htot
  have hz : z = 0 := by
    rw [← htot]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hnot : ¬ (tup i : ExtParamPoset ℓ) ≤ ↑u := by
      simpa [WithTop.coe_le_coe] using hall (tup i) (tupleOfDiagram_mem_support ℓ (betti0 Y) i)
    have := subsingleton_freeOne_obj_of_not_le K ℓ (v := ↑(tup i)) (x := u) hnot
    rw [Rep.appMap_comp_apply, Subsingleton.elim (Rep.appMap (biproduct.π _ i) u z) 0, map_zero]
  exact hy (by rw [hz, map_zero])
private lemma actENNReal_mono_right (c : Contour ℓ) (v : ExtParamPoset ℓ) {r s : ℝ≥0∞}
    (hrs : r ≤ s) : c.actENNReal v r ≤ c.actENNReal v s := by
  cases s with
  | top => simp
  | coe t =>
    cases r with
    | top => exact absurd hrs ENNReal.not_top_le_coe
    | coe q => exact c.mono_right v (ENNReal.coe_le_coe.mp hrs)
/-- For a span `X ←^f W →^g Y` of tame functors with `N_*(cokernel f) < ⊤`,
`N_*(kernel g) < ⊤`, and injective transition maps on `X`, every `a ∈ supp(β₀ X)` with
`c.actENNReal ↑a (N_*(cokernel f) + N_*(kernel g)) < ⊤` has finite shifted parameter
`a' = a * N_*(cokernel f)` satisfying `(1)` `∃ b ∈ supp(β₀ Y), b ≤ a'` and
`(2)` `finrank K (X a) ≤ finrank K (Y a')`. -/
theorem span_betti0_and_finrank_le_of_contourNorm_lt_top (c : Contour ℓ)
    {X W Y : TameFunctor K ℓ} (f : W ⟶ X) (g : W ⟶ Y)
    (hf : contourNorm K c (cokernel f) < ⊤) (hg : contourNorm K c (kernel g) < ⊤)
    (hX : ∀ ⦃v w : ParamPoset ℓ⦄ (h : v ≤ w), Function.Injective (Rep.evalMap X.obj h))
    {a : ParamPoset ℓ} (ha : a ∈ (betti0 X).support)
    (hact : c.actENNReal (a : ExtParamPoset ℓ)
      (contourNorm K c (cokernel f) + contourNorm K c (kernel g)) < ⊤) :
    ∃ a' : ParamPoset ℓ,
      c.actENNReal (a : ExtParamPoset ℓ) (contourNorm K c (cokernel f)) = ↑a' ∧
      (∃ b ∈ (betti0 Y).support, b ≤ a') ∧
      Module.finrank K (X.obj.obj a) ≤ Module.finrank K (Y.obj.obj a') := by
  set tf : ℝ≥0 := (contourNorm K c (cokernel f)).toNNReal
  set tg : ℝ≥0 := (contourNorm K c (kernel g)).toNNReal
  have htf_coe : (tf : ℝ≥0∞) = contourNorm K c (cokernel f) := ENNReal.coe_toNNReal hf.ne
  have htg_coe : (tg : ℝ≥0∞) = contourNorm K c (kernel g) := ENNReal.coe_toNNReal hg.ne
  have hact_sum : c (a : ExtParamPoset ℓ) (tf + tg) < ⊤ := by
    simpa [← htf_coe, ← htg_coe, ← ENNReal.coe_add] using hact
  have ha''_lt : c (c (a : ExtParamPoset ℓ) tf) tg < ⊤ :=
    lt_of_le_of_lt (c.act_act_le_apply (a : ExtParamPoset ℓ) tf tg) hact_sum
  obtain ⟨a'', ha''⟩ := WithTop.ne_top_iff_exists.mp ha''_lt.ne
  have ha'_lt : c (a : ExtParamPoset ℓ) tf < ⊤ := lt_of_le_of_lt (c.le_act_apply _ tg) ha''_lt
  obtain ⟨a', ha'⟩ := WithTop.ne_top_iff_exists.mp ha'_lt.ne
  have ha'_eq : c (a : ExtParamPoset ℓ) tf = ↑a' := ha'.symm
  have ha''_eq : c (a' : ExtParamPoset ℓ) tg = ↑a'' := ha' ▸ ha''.symm
  have haa' : a ≤ a' :=
    WithTop.coe_le_coe.mp ((c.le_act_apply (a : ExtParamPoset ℓ) tf).trans_eq ha'_eq)
  have ha'a'' : a' ≤ a'' :=
    WithTop.coe_le_coe.mp ((c.le_act_apply (a' : ExtParamPoset ℓ) tg).trans_eq ha''_eq)
  have htf_zero : tf ∈ contourZeroSet c (cokernel f) :=
    (contourNorm_le_coe_iff c (cokernel f) tf).mp htf_coe.ge
  have htg_zero : tg ∈ contourZeroSet c (kernel g) :=
    (contourNorm_le_coe_iff c (kernel g) tg).mp htg_coe.ge
  have hlift_all : ∀ x : X.obj.obj a,
      ∃ w : W.obj.obj a', Rep.appMap f.hom a' w = Rep.evalMap X.obj haa' x := fun x ↦
    mem_range_appMap_of_cokernel_appMap_eq_zero f a' <| by
      rw [Rep.appMap_evalMap, htf_zero a a' ha'_eq, LinearMap.zero_apply]
  let B := Module.finBasis K (X.obj.obj a); choose wB hwB using fun i ↦ hlift_all (B i)
  let s : X.obj.obj a →ₗ[K] W.obj.obj a' := B.constr K wB
  have hfs : (Rep.appMap f.hom a').comp s = Rep.evalMap X.obj haa' :=
    B.ext fun i ↦ by simp [s, hwB i]
  let φ : X.obj.obj a →ₗ[K] Y.obj.obj a' := (Rep.appMap g.hom a').comp s
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro x (hx : Rep.appMap g.hom a' (s x) = 0)
    obtain ⟨z, hz⟩ := exists_kernel_appMap_of_appMap_eq_zero g a' hx
    have hW0 : Rep.evalMap W.obj ha'a'' (s x) = 0 := by
      rw [← hz, ← Rep.appMap_evalMap, htg_zero a' a'' ha''_eq, LinearMap.zero_apply, map_zero]
    have hX0 : Rep.evalMap X.obj (haa'.trans ha'a'') x = 0 := by
      rw [← Rep.evalMap_comp_apply X.obj haa' ha'a'' x, ← LinearMap.congr_fun hfs x,
        LinearMap.comp_apply, ← Rep.appMap_evalMap, hW0, map_zero]
    exact hX (haa'.trans ha'a'') (hX0.trans (map_zero _).symm)
  have hx_ne : ∃ x : X.obj.obj a, x ≠ 0 := by
    by_contra! hall0
    have : Subsingleton (topQuot X.obj a) := ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂' q₁ q₂ fun x y ↦
      congrArg Submodule.Quotient.mk ((hall0 x).trans (hall0 y).symm)⟩
    exact (Finsupp.mem_support_iff.mp ha)
      ((betti0_apply X a).trans Module.finrank_zero_of_subsingleton)
  obtain ⟨x₀, hx₀⟩ := hx_ne
  have hφx₀ : φ x₀ ≠ 0 := fun h0 ↦ hx₀ (hφ_inj (h0.trans (map_zero φ).symm))
  refine ⟨a', ?_, exists_mem_support_betti0_le_of_ne_zero hφx₀,
    LinearMap.finrank_le_finrank_of_injective hφ_inj⟩
  rw [← htf_coe, Contour.actENNReal_coe, ha'_eq]
end SpanLemma

section Prop81
lemma valuation_dist_congr_iso {M : Type*} [Category* M] [Abelian M] (ω : Valuation M)
    {X X' Y Y' : M} (eX : X ≅ X') (eY : Y ≅ Y') : ω.dist X Y = ω.dist X' Y' := by
  refine le_antisymm ?_ ?_
  · calc ω.dist X Y ≤ ω.dist X X' + (ω.dist X' Y' + ω.dist Y' Y) :=
        (ω.dist_triangle X X' Y).trans (add_le_add le_rfl (ω.dist_triangle X' Y' Y))
      _ = ω.dist X' Y' := by simp [ω.dist_eq_zero_of_iso eX, ω.dist_eq_zero_of_iso eY.symm]
  · calc ω.dist X' Y' ≤ ω.dist X' X + (ω.dist X Y + ω.dist Y Y') :=
        (ω.dist_triangle X' X Y').trans (add_le_add le_rfl (ω.dist_triangle X Y Y'))
      _ = ω.dist X Y := by simp [ω.dist_eq_zero_of_iso eX.symm, ω.dist_eq_zero_of_iso eY]

section Prop81Body
variable {K : Type u} [Field K] {ℓ : ℕ}
private lemma mono_biprod_map {A B C D : TameFunctor K ℓ} (f : A ⟶ B) (g : C ⟶ D)
    [Mono f] [Mono g] : Mono (biprod.map f g) :=
  ⟨fun _ _ h ↦ biprod.hom_ext _ _
    ((cancel_mono f).mp (by simpa [biprod.map_fst] using congrArg (· ≫ biprod.fst) h))
    ((cancel_mono g).mp (by simpa [biprod.map_snd] using congrArg (· ≫ biprod.snd) h))⟩
private lemma stepFunction_sup_right_eq (c : Contour ℓ) (v w : ExtParamPoset ℓ) :
    c.stepFunction v (v ⊔ w) = c.stepFunction v w :=
  Contour.stepFunction_eq_of_threshold_eq fun t ↦
    ⟨fun h ↦ le_sup_right.trans h, fun hw ↦ sup_le (c.le_act_apply v t) hw⟩
private lemma dist_tameFreePower_le (c : Contour ℓ) (v w : ExtParamPoset ℓ)
    {n m : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    (contourNorm K c).toValuation.dist (tameFreePower K ℓ v n) (tameFreePower K ℓ w m) ≤
      if n = m then c.stepFunction v w + c.stepFunction w v
      else c.stepFunction v ⊤ + c.stepFunction w v := by
  let N := contourNorm K c
  have hcs : N.toValuation.IsCompSubadditive := N.toValuation_isCompSubadditive
  let f₁ := tameFreePowerIncl K ℓ (le_sup_left : v ≤ v ⊔ w) m
  let f₂ := tameFreePowerIncl K ℓ (le_sup_right : w ≤ v ⊔ w) m
  have hf₁_le : N.toValuation f₁ ≤ c.stepFunction v w := by
    rw [contourNorm_toValuation_eq_contourValuation_of_mono]
    refine (contourValuation_tameFreePowerIncl_le c le_sup_left m).trans_eq ?_
    rw [contourValuation_eq_contourNormVal_cokernel_of_mono,
      contourNormVal_cokernel_tameFreeOneIncl, stepFunction_sup_right_eq]
  have hf₂_le : N.toValuation f₂ ≤ c.stepFunction w v := by
    rw [contourNorm_toValuation_eq_contourValuation_of_mono]
    refine (contourValuation_tameFreePowerIncl_le c le_sup_right m).trans_eq ?_
    rw [contourValuation_eq_contourNormVal_cokernel_of_mono,
      contourNormVal_cokernel_tameFreeOneIncl, sup_comm v w, stepFunction_sup_right_eq]
  split_ifs with hnm
  · subst hnm
    calc N.toValuation.dist (tameFreePower K ℓ v n) (tameFreePower K ℓ w n)
        ≤ (Zigzag.bwd f₁ (.fwd f₂ (.nil _))).cost N.toValuation.toFun :=
          N.toValuation.dist_le_cost _
      _ = N.toValuation f₁ + N.toValuation f₂ := by simp
      _ ≤ c.stepFunction v w + c.stepFunction w v := add_le_add hf₁_le hf₂_le
  · have hlt : m < n := lt_of_le_of_ne hmn (Ne.symm hnm)
    let k := n - m; have hk : 0 < k := Nat.sub_pos_of_lt hlt
    let z0 : (0 : TameFunctor K ℓ) ⟶ tameFreePower K ℓ v k := 0
    have : Mono z0 := ⟨fun _ _ _ ↦ (isZero_zero _).eq_of_tgt _ _⟩
    have : Mono (biprod.map f₁ z0) := mono_biprod_map f₁ z0
    let eL : tameFreePower K ℓ (v ⊔ w) m ≅ tameFreePower K ℓ (v ⊔ w) m ⊞ 0 :=
      { hom := biprod.inl, inv := biprod.fst, hom_inv_id := biprod.inl_fst
        inv_hom_id := biprod.hom_ext _ _ (by simp) ((isZero_zero _).eq_of_tgt _ _) }
    let eR : tameFreePower K ℓ v m ⊞ tameFreePower K ℓ v k ≅ tameFreePower K ℓ v n :=
      tameFreePowerAddIso K ℓ v m k ≪≫
        eqToIso (congrArg (tameFreePower K ℓ v) (Nat.add_sub_of_le hmn))
    let inc₁ : tameFreePower K ℓ (v ⊔ w) m ⟶ tameFreePower K ℓ v n :=
      eL.hom ≫ (biprod.map f₁ z0 ≫ eR.hom)
    have hinc₁_le : N.toValuation inc₁ ≤ c.stepFunction v ⊤ := by
      dsimp only [inc₁]
      rw [N.toValuation.map_eq_of_comp_iso_left eL _ hcs,
        N.toValuation.map_eq_of_comp_iso_right _ eR hcs,
        contourNorm_toValuation_eq_contourValuation_of_mono, contourValuation_biprod_map,
        ← contourNorm_toValuation_eq_contourValuation_of_mono c f₁,
        ← contourNormVal_eq_val_zero_left, ← contourNorm_apply,
        contourNorm_tameFreePower_of_pos c v hk]
      exact max_le (hf₁_le.trans (c.stepFunction_mono_right v le_top)) le_rfl
    calc N.toValuation.dist (tameFreePower K ℓ v n) (tameFreePower K ℓ w m)
        ≤ (Zigzag.bwd inc₁ (.fwd f₂ (.nil _))).cost N.toValuation.toFun :=
          N.toValuation.dist_le_cost _
      _ = N.toValuation inc₁ + N.toValuation f₂ := by simp
      _ ≤ c.stepFunction v ⊤ + c.stepFunction w v := add_le_add hinc₁_le hf₂_le
private lemma stepFunction_le_of_span_tameFreePower (c : Contour ℓ) (v₀ w₀ : ParamPoset ℓ)
    {n m : ℕ} (hn : 0 < n) (_hm : 0 < m) {W : TameFunctor K ℓ}
    (f : W ⟶ tameFreePower K ℓ (v₀ : ExtParamPoset ℓ) n)
    (g : W ⟶ tameFreePower K ℓ (w₀ : ExtParamPoset ℓ) m)
    (hf : contourNorm K c (cokernel f) < ⊤) (hg : contourNorm K c (kernel g) < ⊤) :
    c.stepFunction (v₀ : ExtParamPoset ℓ) (w₀ : ExtParamPoset ℓ) ≤
      contourNorm K c (cokernel f) + contourNorm K c (kernel g) := by
  classical
  rw [← c.le_actENNReal_iff_stepFunction_le]
  rcases eq_top_or_lt_top (c.actENNReal (v₀ : ExtParamPoset ℓ)
    (contourNorm K c (cokernel f) + contourNorm K c (kernel g))) with htop | hlt
  · rw [htop]; exact le_top
  · have hv₀_mem : v₀ ∈ (betti0 (tameFreePower K ℓ (v₀ : ExtParamPoset ℓ) n)).support := by
      rw [betti0_tameFreePower_coe]; simp [hn.ne']
    obtain ⟨a', ha', ⟨b, hb, hba'⟩, _⟩ :=
      span_betti0_and_finrank_le_of_contourNorm_lt_top c f g hf hg
        (fun _ _ h ↦ injective_evalMap_tameFreePower K ℓ (v₀ : ExtParamPoset ℓ) n h) hv₀_mem hlt
    rw [betti0_tameFreePower_coe] at hb
    have hbw : b = w₀ := by by_contra hne; exact (Finsupp.mem_support_iff.mp hb) (by simp [hne])
    subst hbw
    have ha'_le : (a' : ExtParamPoset ℓ) ≤ c.actENNReal (v₀ : ExtParamPoset ℓ)
        (contourNorm K c (cokernel f) + contourNorm K c (kernel g)) := by
      rw [← ha']; exact actENNReal_mono_right c _ le_self_add
    exact (WithTop.coe_le_coe.mpr hba').trans ha'_le
/-- Exact `d_N`-distance formula between free powers `K(v, -)^{⊕ n}` and `K(w, -)^{⊕ m}`
for `v, w ∈ [0, ∞)^ℓ_∞` and positive integers `n ≥ m > 0`. -/
theorem contourNorm_dist_tameFreePower (c : Contour ℓ) (v w : ExtParamPoset ℓ)
    {n m : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    (contourNorm K c).toValuation.dist (tameFreePower K ℓ v n) (tameFreePower K ℓ w m) =
      if n = m then c.stepFunction v w + c.stepFunction w v
      else c.stepFunction v ⊤ + c.stepFunction w v := by
  let N := contourNorm K c; have hn : 0 < n := lt_of_lt_of_le hm hmn
  have hcs : N.toValuation.IsCompSubadditive := N.toValuation_isCompSubadditive
  induction v using WithTop.recTopCoe with
  | top =>
    have hZ : tameFreePower K ℓ ⊤ n ≅ 0 := (isZero_tameFreePower_top K ℓ n).isoZero
    rw [valuation_dist_congr_iso N.toValuation hZ (Iso.refl _), N.toValuation.dist_zero_left hcs,
      N.toValuation_zero_left, contourNorm_tameFreePower_of_pos c w hm,
      c.stepFunction_top_left, c.stepFunction_top_left, zero_add]; split_ifs <;> rfl
  | coe v₀ =>
    induction w using WithTop.recTopCoe with
    | top =>
      have hZ : tameFreePower K ℓ ⊤ m ≅ 0 := (isZero_tameFreePower_top K ℓ m).isoZero
      rw [valuation_dist_congr_iso N.toValuation (Iso.refl _) hZ, N.toValuation.dist_zero_right hcs,
        N.toValuation.map_zero_symm, N.toValuation_zero_left,
        contourNorm_tameFreePower_of_pos c (v₀ : ExtParamPoset ℓ) hn,
        c.stepFunction_top_left, add_zero]; split_ifs <;> rfl
    | coe w₀ =>
      refine le_antisymm (dist_tameFreePower_le c ↑v₀ ↑w₀ hm hmn) ?_
      rw [N.toValuation.dist_eq_sInf_span N.toValuation_isPullbackNonExpansive hcs]
      refine le_sInf ?_; rintro _ ⟨W, f, g, rfl⟩
      rcases eq_top_or_lt_top (N (kernel f)) with hkf | hkf
      · simp [N, AbelianNorm.toValuation_apply, hkf]
      rcases eq_top_or_lt_top (N (cokernel f)) with hcf | hcf
      · simp [N, AbelianNorm.toValuation_apply, hcf]
      rcases eq_top_or_lt_top (N (kernel g)) with hkg | hkg
      · simp [N, AbelianNorm.toValuation_apply, hkg]
      rcases eq_top_or_lt_top (N (cokernel g)) with hcg | hcg
      · simp [N, AbelianNorm.toValuation_apply, hcg]
      have h₂ : c.stepFunction (w₀ : ExtParamPoset ℓ) (v₀ : ExtParamPoset ℓ) ≤
          N (cokernel g) + N (kernel f) :=
        stepFunction_le_of_span_tameFreePower c w₀ v₀ hm hn g f hcg hkf
      split_ifs with hnm
      · have h₁ : c.stepFunction (v₀ : ExtParamPoset ℓ) (w₀ : ExtParamPoset ℓ) ≤
            N (cokernel f) + N (kernel g) :=
          stepFunction_le_of_span_tameFreePower c v₀ w₀ hn hm f g hcf hkg
        calc c.stepFunction ↑v₀ ↑w₀ + c.stepFunction ↑w₀ ↑v₀
            ≤ (N (cokernel f) + N (kernel g)) + (N (cokernel g) + N (kernel f)) :=
              add_le_add h₁ h₂
          _ = N.toValuation f + N.toValuation g := by
              simp only [AbelianNorm.toValuation_apply]; ac_rfl
      · have hlt : m < n := lt_of_le_of_ne hmn (Ne.symm hnm)
        have htop_act :
            c.actENNReal (v₀ : ExtParamPoset ℓ) (N (cokernel f) + N (kernel g)) = ⊤ := by
          by_contra hne_top
          have hlt_top : c.actENNReal (v₀ : ExtParamPoset ℓ) (N (cokernel f) + N (kernel g)) < ⊤ :=
            lt_top_iff_ne_top.mpr hne_top
          have hv₀_mem : v₀ ∈ (betti0 (tameFreePower K ℓ (v₀ : ExtParamPoset ℓ) n)).support := by
            rw [betti0_tameFreePower_coe]; simp [hn.ne']
          obtain ⟨a', _, _, hdim⟩ :=
            span_betti0_and_finrank_le_of_contourNorm_lt_top c f g hcf hkg
              (fun _ _ h ↦ injective_evalMap_tameFreePower K ℓ (v₀ : ExtParamPoset ℓ) n h)
              hv₀_mem hlt_top
          rw [finrank_tameFreePower_obj_of_le K ℓ (le_rfl : (v₀ : ExtParamPoset ℓ) ≤ ↑v₀) n] at hdim
          exact not_lt_of_ge (hdim.trans (finrank_tameFreePower_obj_le K ℓ ↑w₀ m a')) hlt
        have h₁ : c.stepFunction (v₀ : ExtParamPoset ℓ) ⊤ ≤ N (cokernel f) + N (kernel g) := by
          rw [← c.le_actENNReal_iff_stepFunction_le, htop_act]
        calc c.stepFunction ↑v₀ ⊤ + c.stepFunction ↑w₀ ↑v₀
            ≤ (N (cokernel f) + N (kernel g)) + (N (cokernel g) + N (kernel f)) :=
              add_le_add h₁ h₂
          _ = N.toValuation f + N.toValuation g := by
              simp only [AbelianNorm.toValuation_apply]; ac_rfl
/-- Specialization of `contourNorm_dist_tameFreePower` to `n = m = 1`:
`d_N(K(v, -), K(w, -)) = δ(v, w) + δ(w, v)`. -/
@[simp] theorem contourNorm_dist_tameFreeOne (c : Contour ℓ) (v w : ExtParamPoset ℓ) :
    (contourNorm K c).toValuation.dist (tameFreeOne K ℓ v) (tameFreeOne K ℓ w) =
      c.symmDist v w := by
  rw [← valuation_dist_congr_iso (contourNorm K c).toValuation
    (tameFreePowerOneIso K ℓ v) (tameFreePowerOneIso K ℓ w),
    contourNorm_dist_tameFreePower c v w Nat.one_pos le_rfl]; simp [c.symmDist_def]
/-- Extended parameter distance induced by `(contourNorm K c).toValuation` equals `c.symmDist`. -/
@[simp] theorem extParamDist_contourNorm (c : Contour ℓ) (v w : ExtParamPoset ℓ) :
    extParamDist (contourNorm K c).toValuation v w = c.symmDist v w :=
  contourNorm_dist_tameFreeOne c v w
/-- Finite-parameter distance induced by `(contourNorm K c).toValuation` equals `c.symmDist`
restricted to `[0, ∞)^ℓ`. -/
@[simp] theorem paramDist_contourNorm (c : Contour ℓ) (v w : ParamPoset ℓ) :
    paramDist (contourNorm K c).toValuation v w = c.symmDist (v : ExtParamPoset ℓ) ↑w :=
  extParamDist_contourNorm c ↑v ↑w
end Prop81Body

/-- `extParamDist (contourNorm K c).toValuation` separates points on `[0, ∞)^ℓ_∞` if and only if
`c` is unital. -/
theorem extParamDist_contourNorm_eq_zero_iff_eq_iff_isUnital (K : Type u) [Field K] {ℓ : ℕ}
    (c : Contour ℓ) :
    (∀ v w : ExtParamPoset ℓ,
      extParamDist (contourNorm K c).toValuation v w = 0 ↔ v = w) ↔ c.IsUnital := by
  simp only [extParamDist_contourNorm]
  refine ⟨fun h ↦ c.isUnital_iff_stepFunction_eq_zero.mpr fun v w hwv hvw ↦ ?_,
    fun hc v w ↦ c.symmDist_eq_zero_iff_of_isUnital hc v w⟩
  exact (h v w).mp (by rw [c.symmDist_def, hvw, hwv, add_zero])
end Prop81

section Prop83
variable {K : Type u} [Field K] {ℓ : ℕ}
private lemma exists_pos_scale_sublattice_of_isUnital {c : Contour ℓ} (hc : c.IsUnital)
    (L : Finset (ParamPoset ℓ)) :
    ∃ η : ℝ≥0, 0 < η ∧ (∀ p ∈ L, c (p : ExtParamPoset ℓ) (η + η) < ⊤) ∧
      (∀ p ∈ L, ∀ q ∈ L, q ≤ p ↔ (q : ExtParamPoset ℓ) ≤ c (p : ExtParamPoset ℓ) (η + η)) := by
  classical
  let B₁ : ℝ≥0∞ := L.inf fun p ↦ c.stepFunction (p : ExtParamPoset ℓ) ⊤
  let B₂ : ℝ≥0∞ := L.inf fun p ↦ L.inf fun q ↦
    if q ≤ p then ⊤ else c.stepFunction (p : ExtParamPoset ℓ) (q : ExtParamPoset ℓ)
  have hB₁_pos : 0 < B₁ := by
    rw [Finset.lt_inf_iff ENNReal.zero_lt_top]; intro p _; rw [pos_iff_ne_zero]
    exact fun h0 ↦
      WithTop.not_top_le_coe p ((c.stepFunction_eq_zero_iff_of_apply_zero (hc ↑p) ⊤).mp h0)
  have hB₂_pos : 0 < B₂ := by
    rw [Finset.lt_inf_iff ENNReal.zero_lt_top]; intro p _
    rw [Finset.lt_inf_iff ENNReal.zero_lt_top]; intro q _
    split_ifs with hqp
    · exact ENNReal.zero_lt_top
    · rw [pos_iff_ne_zero]; exact fun h0 ↦ hqp (WithTop.coe_le_coe.mp
        ((c.stepFunction_eq_zero_iff_of_apply_zero (hc ↑p) ↑q).mp h0))
  obtain ⟨t, ht0, htB⟩ :=
    ENNReal.lt_iff_exists_nnreal_btwn.mp (lt_inf_iff.mpr ⟨hB₁_pos, hB₂_pos⟩)
  let η : ℝ≥0 := t / 2; have h2η : ((η + η : ℝ≥0) : ℝ≥0∞) < B₁ ⊓ B₂ := by rwa [add_halves t]
  refine ⟨η, half_pos (ENNReal.coe_pos.mp ht0), fun p hp ↦ ?_, fun p hp q hq ↦ ?_⟩
  · have hlt : ((η + η : ℝ≥0) : ℝ≥0∞) < c.stepFunction (p : ExtParamPoset ℓ) ⊤ :=
      lt_of_lt_of_le (lt_of_lt_of_le h2η inf_le_left)
        (Finset.inf_le (f := fun r : ParamPoset ℓ ↦ c.stepFunction (r : ExtParamPoset ℓ) ⊤) hp)
    have hnot : ¬ (⊤ : ExtParamPoset ℓ) ≤ c (p : ExtParamPoset ℓ) (η + η) :=
      fun htop ↦ not_le_of_gt hlt ((c.stepFunction_le_coe_iff ↑p ⊤ (η + η)).mpr htop)
    exact lt_top_iff_ne_top.mpr fun heq ↦ hnot (heq ▸ le_rfl)
  · refine ⟨fun hqp ↦ (WithTop.coe_le_coe.mpr hqp).trans (c.le_act_apply ↑p (η + η)), fun hle ↦ ?_⟩
    by_contra hnot
    have hlt : ((η + η : ℝ≥0) : ℝ≥0∞) <
        (if q ≤ p then ⊤ else c.stepFunction (p : ExtParamPoset ℓ) ↑q) :=
      lt_of_lt_of_le (lt_of_lt_of_le (lt_of_lt_of_le h2η inf_le_right)
        (Finset.inf_le (f := fun r : ParamPoset ℓ ↦
          L.inf fun s ↦ if s ≤ r then ⊤ else c.stepFunction ↑r ↑s) hp))
        (Finset.inf_le (f := fun s : ParamPoset ℓ ↦
          if s ≤ p then ⊤ else c.stepFunction ↑p ↑s) hq)
    simp only [hnot, ↓reduceIte] at hlt
    exact not_le_of_gt hlt ((c.stepFunction_le_coe_iff ↑p ↑q (η + η)).mpr hle)
private lemma isIso_map_of_between_contour_scale (c : Contour ℓ) (L : Finset (ParamPoset ℓ))
    (h0 : (0 : ParamPoset ℓ) ∈ L) (hsup : ∀ a ∈ L, ∀ b ∈ L, a ⊔ b ∈ L) {η : ℝ≥0}
    (hsep : ∀ p ∈ L, ∀ q ∈ L, q ≤ p ↔ (q : ExtParamPoset ℓ) ≤ c (p : ExtParamPoset ℓ) (η + η))
    (X : TameFunctor K ℓ) [IsIso (lanCounit K L h0 hsup X.obj)]
    {p v w : ParamPoset ℓ} (hp : p ∈ L) (hpv : p ≤ v) (hvw : v ≤ w)
    (hw : (w : ExtParamPoset ℓ) ≤ c (p : ExtParamPoset ℓ) (η + η)) :
    IsIso (X.obj.map (ParamPoset.homOfLE hvw)) := by
  let fl := sublatticeFloor L h0 hsup
  have hfl : fl w = fl v := le_antisymm
    ((coe_le_iff_le_sublatticeFloor L h0 hsup (fl w) v).mp <|
      ((hsep p hp (fl w).1 (fl w).2).mpr
        ((WithTop.coe_le_coe.mpr (sublatticeFloor_le L h0 hsup w)).trans hw)).trans hpv)
    (sublatticeFloor_mono L h0 hsup hvw)
  let fv := ParamPoset.homOfLE (sublatticeFloor_le L h0 hsup v)
  let fw := ParamPoset.homOfLE (sublatticeFloor_le L h0 hsup w)
  have : IsIso (X.obj.map fv) := inferInstanceAs (IsIso ((lanCounit K L h0 hsup X.obj).app v))
  have : IsIso (X.obj.map fw) := inferInstanceAs (IsIso ((lanCounit K L h0 hsup X.obj).app w))
  have : IsIso (X.obj.map fv ≫ X.obj.map (ParamPoset.homOfLE hvw)) := by
    rw [← X.obj.map_comp, show fv ≫ ParamPoset.homOfLE hvw =
      eqToHom (congrArg Subtype.val hfl.symm) ≫ fw from Subsingleton.elim _ _, X.obj.map_comp]
    exact IsIso.comp_isIso
  exact IsIso.of_isIso_comp_left (X.obj.map fv) _
private lemma injective_appMap_of_mem_contourZeroSet_kernel (c : Contour ℓ)
    {X Z : TameFunctor K ℓ} (f : X ⟶ Z) {η : ℝ≥0} (hk : η ∈ contourZeroSet c (kernel f))
    {v v' : ParamPoset ℓ} (hv' : c (v : ExtParamPoset ℓ) η = ↑v') (hvv' : v ≤ v')
    [IsIso (X.obj.map (ParamPoset.homOfLE hvv'))] :
    Function.Injective (Rep.appMap f.hom v) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro x (hx : Rep.appMap f.hom v x = 0)
  obtain ⟨z, hz⟩ := exists_kernel_appMap_of_appMap_eq_zero f v hx
  have h0 : Rep.evalMap X.obj hvv' x = 0 := by
    rw [← hz, ← Rep.appMap_evalMap, hk v v' hv', LinearMap.zero_apply, map_zero]
  let eX := FGModuleCat.isoToLinearEquiv (asIso (X.obj.map (ParamPoset.homOfLE hvv')))
  exact eX.injective (h0.trans (map_zero eX).symm)
private def cospanSection (c : Contour ℓ) {X Z : TameFunctor K ℓ} (f : X ⟶ Z) {η : ℝ≥0}
    (hcok : η ∈ contourZeroSet c (cokernel f)) {p p₁ : ParamPoset ℓ}
    (hp₁ : c (p : ExtParamPoset ℓ) η = ↑p₁) (hpp₁ : p ≤ p₁)
    (hinj : Function.Injective (Rep.appMap f.hom p₁)) : Z.obj.obj p →ₗ[K] X.obj.obj p₁ :=
  (LinearEquiv.ofInjective (Rep.appMap f.hom p₁) hinj).symm.toLinearMap.comp <|
    (Rep.evalMap Z.obj hpp₁).codRestrict (LinearMap.range (Rep.appMap f.hom p₁)) fun z ↦
      mem_range_appMap_of_cokernel_appMap_eq_zero f p₁ <| by
        rw [Rep.appMap_evalMap, hcok p p₁ hp₁, LinearMap.zero_apply]
private lemma appMap_cospanSection (c : Contour ℓ) {X Z : TameFunctor K ℓ} (f : X ⟶ Z)
    {η : ℝ≥0} (hcok : η ∈ contourZeroSet c (cokernel f)) {p p₁ : ParamPoset ℓ}
    (hp₁ : c (p : ExtParamPoset ℓ) η = ↑p₁) (hpp₁ : p ≤ p₁)
    (hinj : Function.Injective (Rep.appMap f.hom p₁)) (z : Z.obj.obj p) :
    Rep.appMap f.hom p₁ (cospanSection c f hcok hp₁ hpp₁ hinj z) = Rep.evalMap Z.obj hpp₁ z := by
  let e := LinearEquiv.ofInjective (Rep.appMap f.hom p₁) hinj
  exact congrArg Subtype.val <| e.apply_symm_apply ⟨Rep.evalMap Z.obj hpp₁ z,
    mem_range_appMap_of_cokernel_appMap_eq_zero f p₁
      (by rw [Rep.appMap_evalMap, hcok p p₁ hp₁, LinearMap.zero_apply])⟩
/-- When the contour `c` is unital, the `d_N`-distance between two tame functors vanishes
if and only if they are isomorphic. -/
theorem contourNorm_dist_eq_zero_iff_nonempty_iso {c : Contour ℓ} (hc : c.IsUnital)
    (X Y : TameFunctor K ℓ) :
    (contourNorm K c).toValuation.dist X Y = 0 ↔ Nonempty (X ≅ Y) := by
  refine ⟨fun hdist ↦ ?_, fun ⟨e⟩ ↦ (contourNorm K c).toValuation.dist_eq_zero_of_iso e⟩
  classical
  let N := contourNorm K c
  let S := (betti0 X).support ∪ (betti1 X).support ∪ ((betti0 Y).support ∪ (betti1 Y).support)
  let L := gridFinset S; have h0 : (0 : ParamPoset ℓ) ∈ L := zero_mem_gridFinset S
  have hsup : ∀ a ∈ L, ∀ b ∈ L, a ⊔ b ∈ L := fun _ ha _ hb ↦ sup_mem_gridFinset ha hb
  have hL_left : (betti0 X).support ∪ (betti1 X).support ⊆ L :=
    Finset.subset_union_left.trans (subset_gridFinset S)
  have hL_right : (betti0 Y).support ∪ (betti1 Y).support ⊆ L :=
    Finset.subset_union_right.trans (subset_gridFinset S)
  have hX0 : (betti0 X).support ⊆ L := Finset.subset_union_left.trans hL_left
  have hX1 : (betti1 X).support ⊆ L := Finset.subset_union_right.trans hL_left
  have hY0 : (betti0 Y).support ⊆ L := Finset.subset_union_left.trans hL_right
  have hY1 : (betti1 Y).support ⊆ L := Finset.subset_union_right.trans hL_right
  have : IsIso (lanCounit K L h0 hsup X.obj) := isIso_lanCounit_of_betti_subset L h0 hsup X hX0 hX1
  have : IsIso (lanCounit K L h0 hsup Y.obj) := isIso_lanCounit_of_betti_subset L h0 hsup Y hY0 hY1
  obtain ⟨η, hη_pos, hfin2η, hsep⟩ := exists_pos_scale_sublattice_of_isUnital hc L
  have hcospan : sInf { r : ℝ≥0∞ | ∃ (Z : TameFunctor K ℓ) (f : X ⟶ Z) (g : Y ⟶ Z),
      N.toValuation f + N.toValuation g = r } < (η : ℝ≥0∞) := by
    rw [← N.toValuation.dist_eq_sInf_cospan N.toValuation_isPushoutNonExpansive
      N.toValuation_isCompSubadditive X Y, hdist]; exact ENNReal.coe_pos.mpr hη_pos
  obtain ⟨_, ⟨Z, f, g, rfl⟩, hfg_lt⟩ := sInf_lt_iff.mp hcospan
  have hfg_le : (N (kernel f) + N (cokernel f)) + (N (kernel g) + N (cokernel g)) ≤ (η : ℝ≥0∞) :=
    hfg_lt.le
  have hkf : η ∈ contourZeroSet c (kernel f) := (contourNorm_le_coe_iff c _ η).mp <|
    le_self_add.trans (le_self_add.trans hfg_le)
  have hcf : η ∈ contourZeroSet c (cokernel f) := (contourNorm_le_coe_iff c _ η).mp <|
    le_add_self.trans (le_self_add.trans hfg_le)
  have hkg : η ∈ contourZeroSet c (kernel g) := (contourNorm_le_coe_iff c _ η).mp <|
    le_self_add.trans (le_add_self.trans hfg_le)
  have hcg : η ∈ contourZeroSet c (cokernel g) := (contourNorm_le_coe_iff c _ η).mp <|
    le_add_self.trans (le_add_self.trans hfg_le)
  have hp₁_lt (p : ↥L) : c (p.1 : ExtParamPoset ℓ) η < ⊤ :=
    lt_of_le_of_lt (c.mono_right _ le_self_add) (hfin2η p.1 p.2)
  let p₁ (p : ↥L) : ParamPoset ℓ := (c (p.1 : ExtParamPoset ℓ) η).untop (hp₁_lt p).ne
  have hp₁_eq (p : ↥L) : c (p.1 : ExtParamPoset ℓ) η = ↑(p₁ p) := (WithTop.coe_untop _ _).symm
  have hpp₁ (p : ↥L) : p.1 ≤ p₁ p :=
    WithTop.coe_le_coe.mp ((c.le_act_apply (p.1 : ExtParamPoset ℓ) η).trans_eq (hp₁_eq p))
  have hp₂_lt (p : ↥L) : c (p₁ p : ExtParamPoset ℓ) η < ⊤ := by
    rw [← hp₁_eq p]; exact lt_of_le_of_lt (c.act_act_le_apply _ η η) (hfin2η p.1 p.2)
  let p₂ (p : ↥L) : ParamPoset ℓ := (c (p₁ p : ExtParamPoset ℓ) η).untop (hp₂_lt p).ne
  have hp₂_eq (p : ↥L) : c (p₁ p : ExtParamPoset ℓ) η = ↑(p₂ p) := (WithTop.coe_untop _ _).symm
  have hp₁p₂ (p : ↥L) : p₁ p ≤ p₂ p :=
    WithTop.coe_le_coe.mp ((c.le_act_apply (p₁ p : ExtParamPoset ℓ) η).trans_eq (hp₂_eq p))
  have hp₁_le_2η (p : ↥L) : (p₁ p : ExtParamPoset ℓ) ≤ c (p.1 : ExtParamPoset ℓ) (η + η) := by
    rw [← hp₁_eq p]; exact c.mono_right _ le_self_add
  have hp₂_le_2η (p : ↥L) : (p₂ p : ExtParamPoset ℓ) ≤ c (p.1 : ExtParamPoset ℓ) (η + η) := by
    rw [← hp₂_eq p, ← hp₁_eq p]; exact c.act_act_le_apply _ η η
  have hisoX₁ (p : ↥L) : IsIso (X.obj.map (ParamPoset.homOfLE (hpp₁ p))) :=
    isIso_map_of_between_contour_scale c L h0 hsup hsep X p.2 le_rfl (hpp₁ p) (hp₁_le_2η p)
  have hisoY₁ (p : ↥L) : IsIso (Y.obj.map (ParamPoset.homOfLE (hpp₁ p))) :=
    isIso_map_of_between_contour_scale c L h0 hsup hsep Y p.2 le_rfl (hpp₁ p) (hp₁_le_2η p)
  have hinj_fp₁ (p : ↥L) : Function.Injective (Rep.appMap f.hom (p₁ p)) := by
    have : IsIso (X.obj.map (ParamPoset.homOfLE (hp₁p₂ p))) :=
      isIso_map_of_between_contour_scale c L h0 hsup hsep X p.2 (hpp₁ p) (hp₁p₂ p) (hp₂_le_2η p)
    exact injective_appMap_of_mem_contourZeroSet_kernel c f hkf (hp₂_eq p) (hp₁p₂ p)
  have hinj_gp₁ (p : ↥L) : Function.Injective (Rep.appMap g.hom (p₁ p)) := by
    have : IsIso (Y.obj.map (ParamPoset.homOfLE (hp₁p₂ p))) :=
      isIso_map_of_between_contour_scale c L h0 hsup hsep Y p.2 (hpp₁ p) (hp₁p₂ p) (hp₂_le_2η p)
    exact injective_appMap_of_mem_contourZeroSet_kernel c g hkg (hp₂_eq p) (hp₁p₂ p)
  let s₁ (p : ↥L) : Z.obj.obj p.1 →ₗ[K] X.obj.obj (p₁ p) :=
    cospanSection c f hcf (hp₁_eq p) (hpp₁ p) (hinj_fp₁ p)
  let s₂ (p : ↥L) : Z.obj.obj p.1 →ₗ[K] Y.obj.obj (p₁ p) :=
    cospanSection c g hcg (hp₁_eq p) (hpp₁ p) (hinj_gp₁ p)
  let eX (p : ↥L) : X.obj.obj p.1 ≃ₗ[K] X.obj.obj (p₁ p) :=
    @FGModuleCat.isoToLinearEquiv K _ _ _ (@asIso _ _ _ _ _ (hisoX₁ p))
  let eY (p : ↥L) : Y.obj.obj p.1 ≃ₗ[K] Y.obj.obj (p₁ p) :=
    @FGModuleCat.isoToLinearEquiv K _ _ _ (@asIso _ _ _ _ _ (hisoY₁ p))
  have hinj_s₁g (p : ↥L) : Function.Injective ((s₁ p).comp (Rep.appMap g.hom p.1)) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro y (hy : s₁ p (Rep.appMap g.hom p.1 y) = 0)
    have hZ0 : Rep.evalMap Z.obj (hpp₁ p) (Rep.appMap g.hom p.1 y) = 0 := by
      rw [← appMap_cospanSection c f hcf (hp₁_eq p) (hpp₁ p) (hinj_fp₁ p), hy, map_zero]
    rw [← Rep.appMap_evalMap] at hZ0
    exact (eY p).injective ((hinj_gp₁ p (hZ0.trans (map_zero _).symm)).trans (map_zero _).symm)
  have hinj_s₂f (p : ↥L) : Function.Injective ((s₂ p).comp (Rep.appMap f.hom p.1)) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro x (hx : s₂ p (Rep.appMap f.hom p.1 x) = 0)
    have hZ0 : Rep.evalMap Z.obj (hpp₁ p) (Rep.appMap f.hom p.1 x) = 0 := by
      rw [← appMap_cospanSection c g hcg (hp₁_eq p) (hpp₁ p) (hinj_gp₁ p), hx, map_zero]
    rw [← Rep.appMap_evalMap] at hZ0
    exact (eX p).injective ((hinj_fp₁ p (hZ0.trans (map_zero _).symm)).trans (map_zero _).symm)
  let θ_lin (p : ↥L) : Y.obj.obj p.1 →ₗ[K] X.obj.obj p.1 :=
    (eX p).symm.toLinearMap.comp ((s₁ p).comp (Rep.appMap g.hom p.1))
  let θ'_lin (p : ↥L) : X.obj.obj p.1 →ₗ[K] Y.obj.obj p.1 :=
    (eY p).symm.toLinearMap.comp ((s₂ p).comp (Rep.appMap f.hom p.1))
  have hθ_inj (p : ↥L) : Function.Injective (θ_lin p) := (eX p).symm.injective.comp (hinj_s₁g p)
  have hθ'_inj (p : ↥L) : Function.Injective (θ'_lin p) := (eY p).symm.injective.comp (hinj_s₂f p)
  have hrank_eq (p : ↥L) : Module.finrank K (Y.obj.obj p.1) = Module.finrank K (X.obj.obj p.1) :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective (hθ_inj p))
      (LinearMap.finrank_le_finrank_of_injective (hθ'_inj p))
  let θ_iso (p : ↥L) : Y.obj.obj p.1 ≅ X.obj.obj p.1 := by
    let eqv := LinearEquiv.ofBijective (θ_lin p) ⟨hθ_inj p,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hrank_eq p)).mp (hθ_inj p)⟩
    exact
      { hom := FGModuleCat.ofHom eqv.toLinearMap, inv := FGModuleCat.ofHom eqv.symm.toLinearMap
        hom_inv_id := FGModuleCat.hom_ext <| LinearMap.ext eqv.symm_apply_apply
        inv_hom_id := FGModuleCat.hom_ext <| LinearMap.ext eqv.apply_symm_apply }
  have hθ_char (p : ↥L) (y : Y.obj.obj p.1) :
      Rep.appMap f.hom (p₁ p) (Rep.evalMap X.obj (hpp₁ p) ((θ_iso p).hom.hom.hom y)) =
        Rep.evalMap Z.obj (hpp₁ p) (Rep.appMap g.hom p.1 y) := by
    have heX : Rep.evalMap X.obj (hpp₁ p) ((θ_iso p).hom.hom.hom y) =
        s₁ p (Rep.appMap g.hom p.1 y) := (eX p).apply_symm_apply (s₁ p (Rep.appMap g.hom p.1 y))
    rw [heX]
    exact appMap_cospanSection c f hcf (hp₁_eq p) (hpp₁ p) (hinj_fp₁ p) (Rep.appMap g.hom p.1 y)
  let θ_nat : sublatticeIncl L ⋙ Y.obj ≅ sublatticeIncl L ⋙ X.obj :=
    NatIso.ofComponents θ_iso fun {p q} φ ↦ FGModuleCat.hom_ext <| LinearMap.ext
      fun (y : Y.obj.obj p.1) ↦ by
        have hpq : p.1 ≤ q.1 := leOfHom φ
        have hp₁q₁ : p₁ p ≤ p₁ q := WithTop.coe_le_coe.mp <| by
          rw [← hp₁_eq p, ← hp₁_eq q]; exact c.mono_left (WithTop.coe_le_coe.mpr hpq) η
        change (θ_iso q).hom.hom.hom (Rep.evalMap Y.obj hpq y) =
          Rep.evalMap X.obj hpq ((θ_iso p).hom.hom.hom y)
        apply (eX q).injective; apply hinj_fp₁ q
        change Rep.appMap f.hom (p₁ q)
            (Rep.evalMap X.obj (hpp₁ q) ((θ_iso q).hom.hom.hom (Rep.evalMap Y.obj hpq y))) =
          Rep.appMap f.hom (p₁ q)
            (Rep.evalMap X.obj (hpp₁ q) (Rep.evalMap X.obj hpq ((θ_iso p).hom.hom.hom y)))
        rw [hθ_char q, Rep.appMap_evalMap g.hom hpq y, Rep.evalMap_comp_apply Z.obj hpq (hpp₁ q),
          Rep.evalMap_comp_apply X.obj hpq (hpp₁ q),
          show hpq.trans (hpp₁ q) = (hpp₁ p).trans hp₁q₁ from rfl,
          ← Rep.evalMap_comp_apply X.obj (hpp₁ p) hp₁q₁, Rep.appMap_evalMap f.hom hp₁q₁,
          hθ_char p, Rep.evalMap_comp_apply Z.obj (hpp₁ p) hp₁q₁]
  exact ⟨(isTame K ℓ).ι.preimageIso <|
    (lanSublatticeRestrictIso L h0 hsup X hX0 hX1).symm ≪≫
      ((lanSublattice K L h0 hsup).mapIso θ_nat).symm ≪≫
      lanSublatticeRestrictIso L h0 hsup Y hY0 hY1⟩
end Prop83

section TameIsoClass
/-- Equivalence relation on `TameFunctor K ℓ` identifying isomorphic tame functors. -/
def tameIsoSetoid (K : Type u) [Field K] (ℓ : ℕ) : Setoid (TameFunctor K ℓ) where
  r X Y := Nonempty (X ≅ Y)
  iseqv := ⟨fun X ↦ ⟨Iso.refl X⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁ ≪≫ e₂⟩⟩
/-- Carrier of isomorphism classes of tame functors `[0, ∞)^ℓ ⥤ FGModuleCat K`. -/
def TameIsoClass (K : Type u) [Field K] (ℓ : ℕ) : Type (u + 1) := Quotient (tameIsoSetoid K ℓ)

namespace TameIsoClass
section Implicit
variable {K : Type u} [Field K] {ℓ : ℕ}
/-- Canonical quotient map sending a tame functor `X` to its isomorphism class `[X]`. -/
def mk (X : TameFunctor K ℓ) : TameIsoClass K ℓ := Quotient.mk (tameIsoSetoid K ℓ) X
@[simp, grind =] theorem mk_eq_mk_iff {X Y : TameFunctor K ℓ} : mk X = mk Y ↔ Nonempty (X ≅ Y) :=
  Quotient.eq (r := tameIsoSetoid K ℓ)
theorem mk_eq_of_iso {X Y : TameFunctor K ℓ} (e : X ≅ Y) : mk X = mk Y := mk_eq_mk_iff.mpr ⟨e⟩
@[elab_as_elim] theorem ind {motive : TameIsoClass K ℓ → Prop}
    (h : ∀ X : TameFunctor K ℓ, motive (mk X)) (q : TameIsoClass K ℓ) : motive q :=
  Quotient.ind h q
@[elab_as_elim] theorem ind₂ {motive : TameIsoClass K ℓ → TameIsoClass K ℓ → Prop}
    (h : ∀ X Y : TameFunctor K ℓ, motive (mk X) (mk Y)) (q₁ q₂ : TameIsoClass K ℓ) :
    motive q₁ q₂ := Quotient.ind₂ h q₁ q₂
/-- Zeroth Betti diagram descended to isomorphism classes of tame functors. -/
def betti0 (q : TameIsoClass K ℓ) : ParamPoset ℓ →₀ ℕ :=
  Quotient.lift (s := tameIsoSetoid K ℓ) (fun X : TameFunctor K ℓ ↦ Persistence.betti0 X)
    (fun _ _ h ↦ let ⟨e⟩ := h; (betti_eq_of_iso e).1) q
@[simp] theorem betti0_mk (X : TameFunctor K ℓ) : betti0 (mk X) = Persistence.betti0 X := rfl
/-- First Betti diagram descended to isomorphism classes of tame functors. -/
def betti1 (q : TameIsoClass K ℓ) : ParamPoset ℓ →₀ ℕ :=
  Quotient.lift (s := tameIsoSetoid K ℓ) (fun X : TameFunctor K ℓ ↦ Persistence.betti1 X)
    (fun _ _ h ↦ let ⟨e⟩ := h; (betti_eq_of_iso e).2) q
@[simp] theorem betti1_mk (X : TameFunctor K ℓ) : betti1 (mk X) = Persistence.betti1 X := rfl
/-- Total zeroth Betti number descended to isomorphism classes of tame functors. -/
def totalBetti0 (q : TameIsoClass K ℓ) : ℕ :=
  Quotient.lift (s := tameIsoSetoid K ℓ) (fun X : TameFunctor K ℓ ↦ Persistence.totalBetti0 X)
    (fun _ _ h ↦ let ⟨e⟩ := h; totalBetti0_eq_of_iso e) q
@[simp] theorem totalBetti0_mk (X : TameFunctor K ℓ) :
    totalBetti0 (mk X) = Persistence.totalBetti0 X := rfl
/-- Total first Betti number descended to isomorphism classes of tame functors. -/
def totalBetti1 (q : TameIsoClass K ℓ) : ℕ := (betti1 q).sum fun _ k ↦ k
@[simp] theorem totalBetti1_mk (X : TameFunctor K ℓ) :
    totalBetti1 (mk X) = Persistence.totalBetti1 X := rfl
end Implicit
theorem mk_surjective (K : Type u) [Field K] (ℓ : ℕ) :
    Function.Surjective (mk (K := K) (ℓ := ℓ)) := Quotient.mk_surjective
instance instInhabited (K : Type u) [Field K] (ℓ : ℕ) : Inhabited (TameIsoClass K ℓ) := ⟨mk 0⟩
end TameIsoClass

section DistImplicit
variable {K : Type u} [Field K] {ℓ : ℕ}
/-- Extended distance `d_N` descended to `TameIsoClass K ℓ`. -/
def tameIsoDist (c : Contour ℓ) : TameIsoClass K ℓ → TameIsoClass K ℓ → ℝ≥0∞ :=
  Quotient.lift₂ (s₁ := tameIsoSetoid K ℓ) (s₂ := tameIsoSetoid K ℓ)
    (fun X Y : TameFunctor K ℓ ↦ (contourNorm K c).toValuation.dist X Y)
    fun _ _ _ _ h₁ h₂ ↦
      let ⟨e₁⟩ := h₁; let ⟨e₂⟩ := h₂
      valuation_dist_congr_iso (contourNorm K c).toValuation e₁ e₂
@[simp, grind =] theorem tameIsoDist_mk (c : Contour ℓ) (X Y : TameFunctor K ℓ) :
    tameIsoDist c (TameIsoClass.mk X) (TameIsoClass.mk Y) =
      (contourNorm K c).toValuation.dist X Y := rfl
@[simp] theorem tameIsoDist_self (c : Contour ℓ) (x : TameIsoClass K ℓ) : tameIsoDist c x x = 0 :=
  TameIsoClass.ind (fun X ↦ (contourNorm K c).toValuation.dist_self X) x
theorem tameIsoDist_comm (c : Contour ℓ) (x y : TameIsoClass K ℓ) :
    tameIsoDist c x y = tameIsoDist c y x :=
  TameIsoClass.ind₂ (fun X Y ↦ (contourNorm K c).toValuation.dist_comm X Y) x y
theorem tameIsoDist_triangle (c : Contour ℓ) (x y z : TameIsoClass K ℓ) :
    tameIsoDist c x z ≤ tameIsoDist c x y + tameIsoDist c y z := by
  induction x using TameIsoClass.ind with | _ X => ?_
  induction y using TameIsoClass.ind with | _ Y => ?_
  induction z using TameIsoClass.ind with | _ Z => ?_
  exact (contourNorm K c).toValuation.dist_triangle X Y Z
/-- When `c` is unital, `tameIsoDist c` separates isomorphism classes. -/
theorem tameIsoDist_eq_zero_iff_of_isUnital {c : Contour ℓ} (hc : c.IsUnital)
    (x y : TameIsoClass K ℓ) : tameIsoDist c x y = 0 ↔ x = y := by
  induction x using TameIsoClass.ind with | _ X => ?_
  induction y using TameIsoClass.ind with | _ Y => ?_
  rw [tameIsoDist_mk, TameIsoClass.mk_eq_mk_iff]
  exact contourNorm_dist_eq_zero_iff_nonempty_iso hc X Y
end DistImplicit

section MetricAndTopology
variable (K : Type u) [Field K] {ℓ : ℕ}
/-- Extended pseudometric space structure on `TameIsoClass K ℓ` induced by `contourNorm K c`. -/
@[instance_reducible] noncomputable def tameIsoPseudoEMetricSpace (c : Contour ℓ) :
    PseudoEMetricSpace (TameIsoClass K ℓ) where
  edist := tameIsoDist c
  edist_self := tameIsoDist_self c
  edist_comm := tameIsoDist_comm c
  edist_triangle := tameIsoDist_triangle c
@[simp] theorem tameIsoPseudoEMetricSpace_edist (c : Contour ℓ) (x y : TameIsoClass K ℓ) :
    @edist (TameIsoClass K ℓ) (tameIsoPseudoEMetricSpace K c).toEDist x y = tameIsoDist c x y := rfl
theorem tameIsoPseudoEMetricSpace_edist_mk (c : Contour ℓ) (X Y : TameFunctor K ℓ) :
    @edist (TameIsoClass K ℓ) (tameIsoPseudoEMetricSpace K c).toEDist
      (TameIsoClass.mk X) (TameIsoClass.mk Y) = (contourNorm K c).toValuation.dist X Y := rfl
/-- When `c` is unital, `contourNorm K c` defines an `EMetricSpace` on `TameIsoClass K ℓ`. -/
@[instance_reducible] noncomputable def tameIsoEMetricSpace {c : Contour ℓ} (hc : c.IsUnital) :
    EMetricSpace (TameIsoClass K ℓ) where
  toPseudoEMetricSpace := tameIsoPseudoEMetricSpace K c
  eq_of_edist_eq_zero h := (tameIsoDist_eq_zero_iff_of_isUnital hc _ _).mp h
theorem tameIsoEMetricSpace_toPseudoEMetricSpace {c : Contour ℓ} (hc : c.IsUnital) :
    (tameIsoEMetricSpace K hc).toPseudoEMetricSpace = tameIsoPseudoEMetricSpace K c := rfl
theorem tameIsoEMetricSpace_edist {c : Contour ℓ} (hc : c.IsUnital) (x y : TameIsoClass K ℓ) :
    @edist (TameIsoClass K ℓ) (tameIsoEMetricSpace K hc).toEDist x y = tameIsoDist c x y := rfl
theorem tameIsoEMetricSpace_edist_mk {c : Contour ℓ} (hc : c.IsUnital) (X Y : TameFunctor K ℓ) :
    @edist (TameIsoClass K ℓ) (tameIsoEMetricSpace K hc).toEDist
      (TameIsoClass.mk X) (TameIsoClass.mk Y) = (contourNorm K c).toValuation.dist X Y := rfl
/-- Topology on `TameIsoClass K ℓ` induced by `tameIsoPseudoEMetricSpace K c`. -/
@[instance_reducible] noncomputable def tameIsoTopology (c : Contour ℓ) :
    TopologicalSpace (TameIsoClass K ℓ) :=
  (tameIsoPseudoEMetricSpace K c).toUniformSpace.toTopologicalSpace
lemma tameIsoTopology_def (c : Contour ℓ) :
    tameIsoTopology K c = (tameIsoPseudoEMetricSpace K c).toUniformSpace.toTopologicalSpace := rfl
theorem tameIsoEMetricSpace_toTopologicalSpace {c : Contour ℓ} (hc : c.IsUnital) :
    (tameIsoEMetricSpace K hc).toUniformSpace.toTopologicalSpace = tameIsoTopology K c := rfl
end MetricAndTopology
end TameIsoClass
end Papers.arxiv_2608_14915.Persistence
end
