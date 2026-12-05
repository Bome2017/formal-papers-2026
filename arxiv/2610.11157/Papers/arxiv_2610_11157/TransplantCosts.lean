module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo Epstein, Mohammadjavad Javadi,
   "Uniformity theory of weighted composites", arXiv:2610.11157 (v1),
   https://arxiv.org/abs/2610.11157. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.HigherDimensional.DoubleGroupoidExtension
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2610_11157.CompositeDoubleGroupoids
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weighted Material Double Groupoids, Non-Slim Extensions, and Transplant Costs

This module formalizes Sections 4.3, 5.0, and 5.1 of Marcelo Epstein and Mohammadjavad Javadi,
*"Uniformity theory of weighted composites"*, `arXiv:2610.11157v1`, under standard Lean axioms.

## Source correspondence (`weighted_4.tex`)

- Section 4.3 (lines 543–575, Figure 5) and coupling with Section 4.4 (lines 583–584):
  - Weighted material double groupoid over `B × ℝ` and strict isomorphism with the commuting
    double groupoid of extended constituent side groupoids `ℋ_ℝ, 𝒱_ℝ`:
    `WeightedMaterialDoubleGroupoid`, `extendedMaterialSubgroupoid`,
    `isWide_extendedMaterialSubgroupoid`, `ExtendedSideDoubleGroupoid`,
    `weightedMaterialToExtendedSideDouble`, `extendedSideDoubleToWeightedMaterial`,
    `weightedMaterialToExtendedSide_comp_inv`, and `extendedSideToWeightedMaterial_comp_inv`.
  - Slimness, frame projection, `ℝ⁴` corner-lift fiber bijection, non-uniqueness over projected
    base sides, and canonical logarithmic volume-fraction section functor:
    `isSlim_weightedMaterialDoubleGroupoid`, `hasFillingCondition_weightedAmbientCoarseDouble`,
    `weightedMaterialFrameProj`, `weightedMaterialCornerLiftEquivTuple`,
    `weightedMaterialCornerLiftEquivFin4`, `nontrivial_weightedMaterialCornerLift`,
    `not_subsingleton_weightedMaterialCornerLift`, `weightedMaterialSectionFunctor`, and
    `weightedMaterialSectionFunctor_evolveBinaryComposite_snd`.
- Section 5.0 (`\label{sec:nonslim}`, lines 586–601):
  - Slim frame embedding into the coarse side double groupoid `□(ℋ, 𝒱)`, non-injectivity of the
    frame projection for non-slim double groupoids, frame sections, and Cartesian product abelian
    extensions: `doubleFrameToCoarse`, `proj_comp_doubleFrameToCoarse`,
    `doubleFrameToCoarse_faithful`, `not_isSlim_iff_frameProj_not_injective`,
    `frameProj_mapSq_section`, `abelianKernelDouble_vCompSq_eq`, and
    `abelianKernelDouble_hCompSq_eq`.
- Section 5.1 (`\label{sec:fees}`, lines 605–700, Equations (15)–(17), Figures 6–7):
  - 1-ary transplant cost groupoid extension over a base groupoid, additive harvesting/implanting
    composition law, and infinite multi-step partial transplant processes over a single frame
    arrow: `TransplantCostGroupoid`, `transplantFrameFunctor`, `transplantHomFiberEquiv`,
    `elementaryTransplant`, `elementaryTransplant_comp`, `elementaryTransplant_comp_eq_iff`,
    `partialTransplantChain`, `transplantFrameFunctor_map_partialTransplantChain`,
    `partialTransplantChain_snd`, `injective_partialTransplantChain`,
    `infinite_range_partialTransplantChain`, and `infinite_transplantFiber_of_partialChain`.
  - Binary composite transplant non-slim double groupoid with `ℝ⁸` side-sharing square fibers,
    corner-cost sections, and intended-domain joint non-vacuity on `gradedOrthotropicComposite`:
    `cornerCostLinearEquiv`, `CompositeTransplantDoubleGroupoid`, `compositeTransplantFrameProj`,
    `not_isSlim_compositeTransplantDoubleGroupoid`, `compositeTransplantSqEquivFin8`,
    `compositeTransplantSqFiberEquivFin8`, `cornerCostVector`, `elementaryCornerCostSq`,
    `elementaryCornerCostSection`, and `gradedOrthotropicComposite_transplant_nonvacuity`.

## Formalization notes

None in the sections formalized here.
-/

public section

namespace Papers.arxiv_2610_11157

open CategoryTheory StrictDoubleCategory
open scoped Matrix

universe w v₁ v₂ v u

/-! ### 1. Weighted Material Double Groupoid of a Binary Composite (Section 4.3) -/

section WeightedMaterialDouble

variable {B : Type u}

/-- Weighted material double groupoid `𝒬_ℝ` of a binary weighted composite `C`, defined by pulling
back the slim frame `MaterialDoubleGroupoid C` along the trivial volume-fraction bundle projection
`Prod.fst : MaterialDoubleGroupoid C × ℝ → MaterialDoubleGroupoid C`. -/
abbrev WeightedMaterialDoubleGroupoid (C : WeightedComposite B 2) : Type u :=
  PullbackDouble (fun p : MaterialDoubleGroupoid C × ℝ ↦ p.1)

/-- Extended constituent subgroupoid `𝒢_ℝ ⇉ B × ℝ` obtained by pulling `materialSubgroupoid f`
back along the bundle projection `Prod.fst : GaugePoint B × ℝ → GaugePoint B` onto the weighted
ambient gauge groupoid `WeightedGroupoid (GaugePoint B) Prod.fst`. -/
def extendedMaterialSubgroupoid (f : ElasticConstitutiveLaw B) :
    Subgroupoid (WeightedGroupoid (GaugePoint B) (Prod.fst : GaugePoint B × ℝ → GaugePoint B)) :=
  (materialSubgroupoid f).comap (inducedFunctor (Prod.fst : GaugePoint B × ℝ → GaugePoint B))

/-- Every extended constituent subgroupoid `extendedMaterialSubgroupoid f` is wide on `B × ℝ`. -/
theorem isWide_extendedMaterialSubgroupoid (f : ElasticConstitutiveLaw B) :
    (extendedMaterialSubgroupoid f).IsWide :=
  (isWide_materialSubgroupoid f).comap
    (inducedFunctor (Prod.fst : GaugePoint B × ℝ → GaugePoint B))

/-- Presentation of the weighted material double groupoid directly from the extended constituent
side groupoids `ℋ_ℝ` (`constituent 0`) and `𝒱_ℝ` (`constituent 1`) inside the weighted ambient
gauge groupoid over `B × ℝ`. -/
abbrev ExtendedSideDoubleGroupoid (C : WeightedComposite B 2) : Type u :=
  CommutingSubdouble
    (extendedMaterialSubgroupoid (C.constituent 0))
    (extendedMaterialSubgroupoid (C.constituent 1))
    (isWide_extendedMaterialSubgroupoid (C.constituent 0))
    (isWide_extendedMaterialSubgroupoid (C.constituent 1))

private def weightedToRawPullback (C : WeightedComposite B 2) :
    StrictDoubleFunctor (WeightedMaterialDoubleGroupoid C)
      (PullbackDouble
        (fun e : GaugePoint B × ℝ ↦ (CommutingSubdouble.mk e.1 : MaterialDoubleGroupoid C))) where
  obj x := PullbackDouble.mk (x.pt.1.as, x.pt.2)
  map u := u
  mapPro M := M
  mapPro_hId _ := rfl
  mapPro_hComp _ _ := rfl
  mapSq α := α
  mapSq_vIdSq _ := HEq.rfl
  mapSq_vCompSq _ _ := HEq.rfl
  mapSq_hIdSq _ := HEq.rfl
  mapSq_hCompSq _ _ := HEq.rfl

private def rawPullbackToWeighted (C : WeightedComposite B 2) :
    StrictDoubleFunctor
      (PullbackDouble
        (fun e : GaugePoint B × ℝ ↦ (CommutingSubdouble.mk e.1 : MaterialDoubleGroupoid C)))
      (WeightedMaterialDoubleGroupoid C) where
  obj x := PullbackDouble.mk (CommutingSubdouble.mk x.pt.1, x.pt.2)
  map u := u
  mapPro M := M
  mapPro_hId _ := rfl
  mapPro_hComp _ _ := rfl
  mapSq α := α
  mapSq_vIdSq _ := HEq.rfl
  mapSq_vCompSq _ _ := HEq.rfl
  mapSq_hIdSq _ := HEq.rfl
  mapSq_hCompSq _ _ := HEq.rfl

/-- Canonical strict double isomorphism from `WeightedMaterialDoubleGroupoid C` (pullback of the
frame `MaterialDoubleGroupoid C` along `B × ℝ → B`) onto `ExtendedSideDoubleGroupoid C` (commuting
double groupoid of the extended side groupoids `ℋ_ℝ, 𝒱_ℝ`). -/
def weightedMaterialToExtendedSideDouble (C : WeightedComposite B 2) :
    StrictDoubleFunctor (WeightedMaterialDoubleGroupoid C) (ExtendedSideDoubleGroupoid C) :=
  (weightedToRawPullback C).comp <|
    PullbackDouble.toComapCommutingSubdouble
      (materialSubgroupoid (C.constituent 0))
      (materialSubgroupoid (C.constituent 1))
      (isWide_materialSubgroupoid (C.constituent 0))
      (isWide_materialSubgroupoid (C.constituent 1))
      (Prod.fst : GaugePoint B × ℝ → GaugePoint B)

/-- Inverse strict double isomorphism from `ExtendedSideDoubleGroupoid C` back to
`WeightedMaterialDoubleGroupoid C`. -/
def extendedSideDoubleToWeightedMaterial (C : WeightedComposite B 2) :
    StrictDoubleFunctor (ExtendedSideDoubleGroupoid C) (WeightedMaterialDoubleGroupoid C) :=
  (PullbackDouble.fromComapCommutingSubdouble
      (materialSubgroupoid (C.constituent 0))
      (materialSubgroupoid (C.constituent 1))
      (isWide_materialSubgroupoid (C.constituent 0))
      (isWide_materialSubgroupoid (C.constituent 1))
      (Prod.fst : GaugePoint B × ℝ → GaugePoint B)).comp
    (rawPullbackToWeighted C)

@[simp]
theorem weightedMaterialToExtendedSide_comp_inv (C : WeightedComposite B 2) :
    (weightedMaterialToExtendedSideDouble C).comp (extendedSideDoubleToWeightedMaterial C) =
      StrictDoubleFunctor.id (WeightedMaterialDoubleGroupoid C) := by
  rfl

@[simp]
theorem extendedSideToWeightedMaterial_comp_inv (C : WeightedComposite B 2) :
    (extendedSideDoubleToWeightedMaterial C).comp (weightedMaterialToExtendedSideDouble C) =
      StrictDoubleFunctor.id (ExtendedSideDoubleGroupoid C) := by
  rfl

/-- As a double groupoid over `B × ℝ`, `WeightedMaterialDoubleGroupoid C` remains technically slim
because each lifted boundary quadruple over fixed `(X_i, r_i)` projects to a unique commuting
diagram in `GaugePoint B`. -/
theorem isSlim_weightedMaterialDoubleGroupoid (C : WeightedComposite B 2) :
    DoubleGroupoid.IsSlim (WeightedMaterialDoubleGroupoid C) :=
  PullbackDouble.isSlim_of_isSlim _ (isSlim_materialDoubleGroupoid C)

/-- Pulling the ambient coarse gauge double groupoid back along `B × ℝ → B` preserves the
Brown–Mackenzie corner filling condition because `Prod.fst` is surjective (`ℝ` is nonempty). -/
theorem hasFillingCondition_weightedAmbientCoarseDouble :
    DoubleGroupoid.HasFillingCondition
      (PullbackDouble
        (fun p : CoarseDouble (GaugePoint B) (GaugePoint B) id × ℝ ↦ p.1)) :=
  PullbackDouble.hasFillingCondition_of_surjective
    (fun d ↦ ⟨(d, 0), rfl⟩)
    hasFillingCondition_ambientGaugeCoarseDouble

/-- Canonical strict double functor projecting `WeightedMaterialDoubleGroupoid C` (`𝒬_ℝ`) onto its
non-weighted frame `MaterialDoubleGroupoid C` (`𝒬`). -/
abbrev weightedMaterialFrameProj (C : WeightedComposite B 2) :
    StrictDoubleFunctor (WeightedMaterialDoubleGroupoid C) (MaterialDoubleGroupoid C) :=
  PullbackDouble.proj (fun p : MaterialDoubleGroupoid C × ℝ ↦ p.1)

private def tuple4EquivFin4 : (ℝ × ℝ × ℝ × ℝ) ≃ (Fin 4 → ℝ) where
  toFun t := ![t.1, t.2.1, t.2.2.1, t.2.2.2]
  invFun f := (f 0, f 1, f 2, f 3)
  left_inv _ := rfl
  right_inv f := by ext i; fin_cases i <;> rfl

/-- Bijection between squares of `WeightedMaterialDoubleGroupoid C` hovering over a single frame
square `𝔸` of `MaterialDoubleGroupoid C` and quadruples `(r₀, r₁, r₂, r₃) ∈ ℝ × ℝ × ℝ × ℝ` of
real structural weights at the four corners. -/
def weightedMaterialCornerLiftEquivTuple (C : WeightedComposite B 2)
    {a b a' b' : MaterialDoubleGroupoid C}
    {M : Pro a b} {u : a ⟶ a'} {v : b ⟶ b'} {M' : Pro a' b'} (𝔸 : Sq M u v M') :
    PullbackDouble.CornerLift (fun p : MaterialDoubleGroupoid C × ℝ ↦ p.1) 𝔸 ≃
      ℝ × ℝ × ℝ × ℝ :=
  PullbackDouble.prodCornerLiftEquiv ℝ 𝔸

/-- Bijection between squares of `WeightedMaterialDoubleGroupoid C` hovering over a fixed frame
square `𝔸` and `Fin 4 → ℝ` (`ℝ⁴`). -/
def weightedMaterialCornerLiftEquivFin4 (C : WeightedComposite B 2)
    {a b a' b' : MaterialDoubleGroupoid C}
    {M : Pro a b} {u : a ⟶ a'} {v : b ⟶ b'} {M' : Pro a' b'} (𝔸 : Sq M u v M') :
    PullbackDouble.CornerLift (fun p : MaterialDoubleGroupoid C × ℝ ↦ p.1) 𝔸 ≃ (Fin 4 → ℝ) :=
  (weightedMaterialCornerLiftEquivTuple C 𝔸).trans tuple4EquivFin4

/-- To an observer who sees only the projected sides `(M, u, v, M')` in the frame `𝒬`, lifted
squares in `𝒬_ℝ` over `𝔸` form a nontrivial `ℝ⁴`-fibre and are not uniquely determined by their
projected base sides. -/
theorem nontrivial_weightedMaterialCornerLift (C : WeightedComposite B 2)
    {a b a' b' : MaterialDoubleGroupoid C}
    {M : Pro a b} {u : a ⟶ a'} {v : b ⟶ b'} {M' : Pro a' b'} (𝔸 : Sq M u v M') :
    Nontrivial (PullbackDouble.CornerLift (fun p : MaterialDoubleGroupoid C × ℝ ↦ p.1) 𝔸) := by
  refine ⟨(weightedMaterialCornerLiftEquivFin4 C 𝔸).symm 0,
    (weightedMaterialCornerLiftEquivFin4 C 𝔸).symm (fun _ ↦ 1), ?_⟩
  intro h
  have h0 : ((0 : Fin 4 → ℝ) 0) = ((fun _ : Fin 4 ↦ (1 : ℝ)) 0) :=
    congrFun ((weightedMaterialCornerLiftEquivFin4 C 𝔸).symm.injective h) 0
  norm_num at h0

/-- Failure of subsingleton uniqueness for squares of `WeightedMaterialDoubleGroupoid C` hovering
over a single frame square `𝔸`. -/
theorem not_subsingleton_weightedMaterialCornerLift (C : WeightedComposite B 2)
    {a b a' b' : MaterialDoubleGroupoid C}
    {M : Pro a b} {u : a ⟶ a'} {v : b ⟶ b'} {M' : Pro a' b'} (𝔸 : Sq M u v M') :
    ¬ Subsingleton
        (PullbackDouble.CornerLift (fun p : MaterialDoubleGroupoid C × ℝ ↦ p.1) 𝔸) := by
  intro hSub
  obtain ⟨L₁, L₂, hne⟩ := nontrivial_weightedMaterialCornerLift C 𝔸
  exact hne (hSub.elim L₁ L₂)

/-- Canonical strict double functor lifting `MaterialDoubleGroupoid C` into
`WeightedMaterialDoubleGroupoid C` along the composite's logarithmic volume-fraction section
`X ↦ (X, log r(X))`. -/
noncomputable def weightedMaterialSectionFunctor (C : WeightedComposite B 2) :
    StrictDoubleFunctor (MaterialDoubleGroupoid C) (WeightedMaterialDoubleGroupoid C) where
  obj a := PullbackDouble.mk (a, logStructuralRatio C a.as.pt)
  map u := u
  mapPro M := M
  mapPro_hId _ := rfl
  mapPro_hComp _ _ := rfl
  mapSq 𝔸 := 𝔸
  mapSq_vIdSq _ := HEq.rfl
  mapSq_vCompSq _ _ := HEq.rfl
  mapSq_hIdSq _ := HEq.rfl
  mapSq_hCompSq _ _ := HEq.rfl

@[simp]
theorem weightedMaterialSectionFunctor_obj_pt (C : WeightedComposite B 2)
    (a : MaterialDoubleGroupoid C) :
    ((weightedMaterialSectionFunctor C).obj a).pt = (a, logStructuralRatio C a.as.pt) := by
  rfl

/-- Composing `weightedMaterialSectionFunctor C` with `weightedMaterialFrameProj C` recovers the
strict identity double functor on `MaterialDoubleGroupoid C`. -/
@[simp]
theorem weightedMaterialSectionFunctor_comp_frameProj (C : WeightedComposite B 2) :
    (weightedMaterialSectionFunctor C).comp (weightedMaterialFrameProj C) =
      StrictDoubleFunctor.id (MaterialDoubleGroupoid C) := by
  rfl

/-- Under coupled composite evolution `evolveBinaryComposite C₀ P₀ P₁ s t` (Section 4.4), the
vertical `ℝ`-coordinate of `weightedMaterialSectionFunctor` at every point `a` moves identically
along the prescribed volume-fraction law `s t a.as.pt`. -/
theorem weightedMaterialSectionFunctor_evolveBinaryComposite_snd (C₀ : WeightedComposite B 2)
    {Time : Type*} (P₀ P₁ : Time → B → Matrix.GeneralLinearGroup (Fin 3) ℝ)
    (s : Time → B → ℝ) (t : Time)
    (a : MaterialDoubleGroupoid (evolveBinaryComposite C₀ P₀ P₁ s t)) :
    ((weightedMaterialSectionFunctor (evolveBinaryComposite C₀ P₀ P₁ s t)).obj a).pt.2 =
      s t a.as.pt := by
  rw [weightedMaterialSectionFunctor_obj_pt]
  exact logStructuralRatio_evolveBinaryComposite C₀ P₀ P₁ s t a.as.pt

end WeightedMaterialDouble

/-! ### 2. Non-Slim Double Groupoids, Slim Frames, Sections, and Abelian Extensions (Section 5) -/

section NonSlimFrames

/-- Canonical faithful strict double functor realizing the slim frame `DoubleFrame Q` of any
double groupoid `Q` as a sub-double-groupoid of the coarse double groupoid `□(ℋ, 𝒱)` determined by
its side groupoids. -/
def doubleFrameToCoarse (Q : Type u) [DoubleGroupoid.{w, v₁, v₂} Q] :
    StrictDoubleFunctor (DoubleFrame Q) (CoarseDouble Q (HorGroupoid Q) HorGroupoid.mk) where
  obj a := CoarseDouble.mk a.as
  map u := u
  mapPro M := HorGroupoid.ofPro M
  mapPro_hId _ := rfl
  mapPro_hComp _ _ := rfl
  mapSq _ := PUnit.unit
  mapSq_vIdSq _ := HEq.rfl
  mapSq_vCompSq _ _ := HEq.rfl
  mapSq_hIdSq _ := HEq.rfl
  mapSq_hCompSq _ _ := HEq.rfl

/-- Canonical factorization of `DoubleGroupoid.toCoarse Q : Q → □(ℋ, 𝒱)` into the square-surjective
frame projection `DoubleFrame.proj Q : Q → DoubleFrame Q` followed by `doubleFrameToCoarse Q`. -/
@[simp]
theorem proj_comp_doubleFrameToCoarse (Q : Type u) [DoubleGroupoid.{w, v₁, v₂} Q] :
    (DoubleFrame.proj Q).comp (doubleFrameToCoarse Q) = DoubleGroupoid.toCoarse Q := by
  rfl

/-- `doubleFrameToCoarse Q` is slim and injective on vertical morphisms, horizontal proarrows, and
squares, identifying `DoubleFrame Q` with the inhabited-boundary squares inside `□(ℋ, 𝒱)`. -/
theorem doubleFrameToCoarse_faithful (Q : Type u) [DoubleGroupoid.{w, v₁, v₂} Q]
    {a b a' b' : DoubleFrame Q} (M : Pro a b) (u : a ⟶ a') (v : b ⟶ b') (M' : Pro a' b') :
    DoubleGroupoid.IsSlim (DoubleFrame Q) ∧
      Function.Injective (fun f : a ⟶ a' ↦ (doubleFrameToCoarse Q).map f) ∧
      Function.Injective (fun m : Pro a b ↦ (doubleFrameToCoarse Q).mapPro m) ∧
      Function.Injective (fun 𝔸 : Sq M u v M' ↦ (doubleFrameToCoarse Q).mapSq 𝔸) :=
  ⟨DoubleFrame.isSlim,
   fun _ _ h ↦ h,
   fun _ _ h ↦ congrArg HorGroupoid.toPro h,
   fun 𝔸₁ 𝔸₂ _ ↦ DoubleFrame.isSlim.sq_eq 𝔸₁ 𝔸₂⟩

/-- A double groupoid `Q` is non-slim if and only if the frame projection `Π = DoubleFrame.proj Q`
fails to be injective on squares for some boundary quadruple `(M, u, v, M')`. -/
theorem not_isSlim_iff_frameProj_not_injective (Q : Type u) [DoubleGroupoid.{w, v₁, v₂} Q] :
    ¬ DoubleGroupoid.IsSlim Q ↔
      ∃ (a b a' b' : Q) (M : Pro a b) (u : a ⟶ a') (v : b ⟶ b') (M' : Pro a' b'),
        ¬ Function.Injective (fun α : Sq M u v M' ↦ (DoubleFrame.proj Q).mapSq α) :=
  DoubleFrame.not_isSlim_iff_exists_not_injective_proj Q

/-- Every cross-section `μ : DoubleFrame.Section Q` assigns to each frame square `𝔸` a square
`𝔸' = μ.toFun 𝔸` in `Q` satisfying `Π(𝔸') = 𝔸`. -/
theorem frameProj_mapSq_section {Q : Type u} [DoubleGroupoid.{w, v₁, v₂} Q]
    (μ : DoubleFrame.Section Q) {a b a' b' : Q}
    {M : Pro a b} {u : a ⟶ a'} {v : b ⟶ b'} {M' : Pro a' b'}
    (𝔸 : Sq (D := DoubleFrame Q) M u v M') :
    (DoubleFrame.proj Q).mapSq (μ.toFun 𝔸) = 𝔸 :=
  DoubleFrame.proj_mapSq_section μ 𝔸

/-- In the Cartesian product extension `AbelianKernelDouble F K`, vertical pasting of two squares
pairs vertical composition in the frame `F` with addition in the abelian group `K`. -/
theorem abelianKernelDouble_vCompSq_eq {F : Type u} {K : Type*}
    [DoubleGroupoid.{w, v₁, v₂} F] [AddCommGroup K]
    {a b a' b' a'' b'' : F}
    {M : Pro a b} {M' : Pro a' b'} {M'' : Pro a'' b''}
    {u : a ⟶ a'} {v : b ⟶ b'} {u' : a' ⟶ a''} {v' : b' ⟶ b''}
    (p : Sq (D := AbelianKernelDouble F K)
      (a := AbelianKernelDouble.mk a) (b := AbelianKernelDouble.mk b)
      (a' := AbelianKernelDouble.mk a') (b' := AbelianKernelDouble.mk b') M u v M')
    (q : Sq (D := AbelianKernelDouble F K)
      (a := AbelianKernelDouble.mk a') (b := AbelianKernelDouble.mk b')
      (a' := AbelianKernelDouble.mk a'') (b' := AbelianKernelDouble.mk b'') M' u' v' M'') :
    vCompSq (D := AbelianKernelDouble F K) p q = (vCompSq (D := F) p.1 q.1, p.2 + q.2) := by
  rfl

/-- In the Cartesian product extension `AbelianKernelDouble F K`, horizontal pasting of two squares
pairs horizontal composition in the frame `F` with addition in the abelian group `K`. -/
theorem abelianKernelDouble_hCompSq_eq {F : Type u} {K : Type*}
    [DoubleGroupoid.{w, v₁, v₂} F] [AddCommGroup K]
    {a b c a' b' c' : F}
    {M : Pro a b} {N : Pro b c} {M' : Pro a' b'} {N' : Pro b' c'}
    {u : a ⟶ a'} {v : b ⟶ b'} {w_hom : c ⟶ c'}
    (p : Sq (D := AbelianKernelDouble F K)
      (a := AbelianKernelDouble.mk a) (b := AbelianKernelDouble.mk b)
      (a' := AbelianKernelDouble.mk a') (b' := AbelianKernelDouble.mk b') M u v M')
    (q : Sq (D := AbelianKernelDouble F K)
      (a := AbelianKernelDouble.mk b) (b := AbelianKernelDouble.mk c)
      (a' := AbelianKernelDouble.mk b') (b' := AbelianKernelDouble.mk c') N v w_hom N') :
    hCompSq (D := AbelianKernelDouble F K) p q = (hCompSq (D := F) p.1 q.1, p.2 + q.2) := by
  rfl

end NonSlimFrames

/-! ### 3. 1-Ary Transplant Cost Groupoid Extension (Section 5.1, Equations 15–17) -/

/-- Object wrapper for the 1-ary transplant cost groupoid extension `𝒬 ⇉ B` over a material frame
groupoid `Z`, sharing the same base objects while equipping each arrow with additive harvesting and
implanting energetic cost parameters `(ω_U, χ_U) ∈ ℝ × ℝ`. -/
@[ext]
structure TransplantCostGroupoid (Z : Type u) : Type u where
  /-- Wrap a point of `Z` as an object of `TransplantCostGroupoid Z`. -/
  mk ::
  /-- Underlying point in the frame groupoid `Z`. -/
  obj : Z

section UnaryTransplantCost

@[simp]
theorem TransplantCostGroupoid.mk_obj {Z : Type u} (a : TransplantCostGroupoid Z) :
    TransplantCostGroupoid.mk a.obj = a := by rfl

instance instNonemptyTransplantCostGroupoid {Z : Type u} [Nonempty Z] :
    Nonempty (TransplantCostGroupoid Z) :=
  let ⟨z⟩ := ‹Nonempty Z›; ⟨⟨z⟩⟩

/-- Groupoid structure on `TransplantCostGroupoid Z` implementing Equation (17):
arrows are pairs `[u, (ω_U, χ_U)] ∈ (a.obj ⟶ b.obj) × (ℝ × ℝ)` with diagrammatic composition
`U ≫ V = [u ≫ v, (ω_U + ω_V, χ_U + χ_V)]` (`V ∘ U = [vu, (ω(U) + ω(V), χ(U) + χ(V))]`). -/
instance instGroupoidTransplantCostGroupoid (Z : Type u) [Groupoid.{v} Z] :
    Groupoid.{v} (TransplantCostGroupoid Z) where
  Hom a b := (a.obj ⟶ b.obj) × (ℝ × ℝ)
  id a := (𝟙 a.obj, 0)
  comp U V := (U.1 ≫ V.1, U.2 + V.2)
  id_comp U := Prod.ext (Category.id_comp U.1) (zero_add U.2)
  comp_id U := Prod.ext (Category.comp_id U.1) (add_zero U.2)
  assoc U V W := Prod.ext (Category.assoc U.1 V.1 W.1) (add_assoc U.2 V.2 W.2)
  inv U := (Groupoid.inv U.1, -U.2)
  inv_comp U := Prod.ext (Groupoid.inv_comp U.1) (neg_add_cancel U.2)
  comp_inv U := Prod.ext (Groupoid.comp_inv U.1) (add_neg_cancel U.2)

@[simp]
theorem TransplantCostGroupoid.id_fst {Z : Type u} [Groupoid.{v} Z]
    (a : TransplantCostGroupoid Z) :
    (𝟙 a : a ⟶ a).1 = 𝟙 a.obj := by rfl

@[simp]
theorem TransplantCostGroupoid.id_snd {Z : Type u} [Groupoid.{v} Z]
    (a : TransplantCostGroupoid Z) :
    (𝟙 a : a ⟶ a).2 = (0, 0) := by rfl

@[simp]
theorem TransplantCostGroupoid.comp_fst {Z : Type u} [Groupoid.{v} Z]
    {a b c : TransplantCostGroupoid Z} (U : a ⟶ b) (V : b ⟶ c) :
    (U ≫ V).1 = U.1 ≫ V.1 := by rfl

@[simp]
theorem TransplantCostGroupoid.comp_snd {Z : Type u} [Groupoid.{v} Z]
    {a b c : TransplantCostGroupoid Z} (U : a ⟶ b) (V : b ⟶ c) :
    (U ≫ V).2 = (U.2.1 + V.2.1, U.2.2 + V.2.2) := by rfl

theorem TransplantCostGroupoid.groupoid_inv_fst {Z : Type u} [Groupoid.{v} Z]
    {a b : TransplantCostGroupoid Z} (U : a ⟶ b) :
    (Groupoid.inv U).1 = Groupoid.inv U.1 := by rfl

theorem TransplantCostGroupoid.groupoid_inv_snd {Z : Type u} [Groupoid.{v} Z]
    {a b : TransplantCostGroupoid Z} (U : a ⟶ b) :
    (Groupoid.inv U).2 = (-U.2.1, -U.2.2) := by rfl

@[simp]
theorem TransplantCostGroupoid.inv_fst {Z : Type u} [Groupoid.{v} Z]
    {a b : TransplantCostGroupoid Z} (U : a ⟶ b) :
    (CategoryTheory.inv U).1 = CategoryTheory.inv U.1 := by
  rw [← Groupoid.inv_eq_inv, ← Groupoid.inv_eq_inv]; rfl

@[simp]
theorem TransplantCostGroupoid.inv_snd {Z : Type u} [Groupoid.{v} Z]
    {a b : TransplantCostGroupoid Z} (U : a ⟶ b) :
    (CategoryTheory.inv U).2 = (-U.2.1, -U.2.2) := by
  rw [← Groupoid.inv_eq_inv]; rfl

/-- Canonical frame functor forgetting harvesting and implanting costs `TransplantCostGroupoid Z ⥤
Z` while preserving source and target points identically. -/
@[expose]
def transplantFrameFunctor (Z : Type u) [Groupoid.{v} Z] : TransplantCostGroupoid Z ⥤ Z where
  obj a := a.obj
  map U := U.1

@[simp]
theorem transplantFrameFunctor_obj (Z : Type u) [Groupoid.{v} Z] (a : TransplantCostGroupoid Z) :
    (transplantFrameFunctor Z).obj a = a.obj := by rfl

@[simp]
theorem transplantFrameFunctor_map (Z : Type u) [Groupoid.{v} Z]
    {a b : TransplantCostGroupoid Z} (U : a ⟶ b) :
    (transplantFrameFunctor Z).map U = U.1 := by rfl

/-- Bijection between the hom-fiber of `transplantFrameFunctor Z` over any frame arrow `u : a ⟶ b`
and `ℝ × ℝ`. -/
def transplantHomFiberEquiv {Z : Type u} [Groupoid.{v} Z] {a b : Z} (u : a ⟶ b) :
    {U : TransplantCostGroupoid.mk a ⟶ TransplantCostGroupoid.mk b //
      (transplantFrameFunctor Z).map U = u} ≃ ℝ × ℝ where
  toFun U := U.1.2
  invFun c := ⟨(u, c), rfl⟩
  left_inv U := Subtype.ext (Prod.ext U.2.symm rfl)
  right_inv _ := rfl

/-- Elementary single-step transplant operation `U = [u, (ω(α(u)), χ(β(u)))]` (Equations 15–16)
associated to a frame arrow `u : a ⟶ b` under harvesting cost `ω : Z → ℝ` and implanting cost
`χ : Z → ℝ`. -/
def elementaryTransplant {Z : Type u} [Groupoid.{v} Z] (ω χ : Z → ℝ) {a b : Z} (u : a ⟶ b) :
    TransplantCostGroupoid.mk a ⟶ TransplantCostGroupoid.mk b :=
  (u, (ω a, χ b))

@[simp]
theorem elementaryTransplant_fst {Z : Type u} [Groupoid.{v} Z] (ω χ : Z → ℝ)
    {a b : Z} (u : a ⟶ b) :
    (elementaryTransplant ω χ u).1 = u := by rfl

@[simp]
theorem elementaryTransplant_snd {Z : Type u} [Groupoid.{v} Z] (ω χ : Z → ℝ)
    {a b : Z} (u : a ⟶ b) :
    (elementaryTransplant ω χ u).2 = (ω a, χ b) := by rfl

/-- Equation (17): composing two elementary transplants `U = [u, (ω(a), χ(b))]` and
`V = [v, (ω(b), χ(c))]` yields `[u ≫ v, (ω(a) + ω(b), χ(b) + χ(c))]`. -/
theorem elementaryTransplant_comp {Z : Type u} [Groupoid.{v} Z] (ω χ : Z → ℝ)
    {a b c : Z} (u : a ⟶ b) (v : b ⟶ c) :
    elementaryTransplant ω χ u ≫ elementaryTransplant ω χ v =
      (u ≫ v, (ω a + ω b, χ b + χ c)) := by
  rfl

/-- Failure of functoriality of `elementaryTransplant`: the two-step transplant `U ≫ V` through
intermediate site `b` equals the direct transplant `elementaryTransplant ω χ (u ≫ v)` if and only
if both intermediate harvesting and implanting costs at `b` vanish (`ω b = 0 ∧ χ b = 0`). -/
theorem elementaryTransplant_comp_eq_iff {Z : Type u} [Groupoid.{v} Z] (ω χ : Z → ℝ)
    {a b c : Z} (u : a ⟶ b) (v : b ⟶ c) :
    elementaryTransplant ω χ u ≫ elementaryTransplant ω χ v =
        elementaryTransplant ω χ (u ≫ v) ↔
      ω b = 0 ∧ χ b = 0 := by
  rw [elementaryTransplant_comp, elementaryTransplant]
  constructor
  · intro h
    have hsnd := congrArg Prod.snd h
    have h1 := congrArg Prod.fst hsnd
    have h2 := congrArg Prod.snd hsnd
    dsimp at h1 h2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hω, hχ⟩
    rw [hω, hχ, add_zero, zero_add]

/-- Multi-step partial transplant process breaking a fixed frame transplant `u : a ⟶ c` into `m`
intermediate harvesting/implanting round-trips along `e : a ⟶ b` and `e⁻¹ : b ⟶ a` followed by
`u`. -/
def partialTransplantChain {Z : Type u} [Groupoid.{v} Z] (ω χ : Z → ℝ)
    {a b c : Z} (e : a ⟶ b) (u : a ⟶ c) :
    ℕ → (TransplantCostGroupoid.mk a ⟶ TransplantCostGroupoid.mk c)
  | 0 => elementaryTransplant ω χ u
  | m + 1 =>
      elementaryTransplant ω χ e ≫
        elementaryTransplant ω χ (Groupoid.inv e) ≫
          partialTransplantChain ω χ e u m

/-- Every `m`-step partial transplant process in `partialTransplantChain ω χ e u` projects to the
exact same underlying frame arrow `u : a ⟶ c` in `Z`. -/
theorem transplantFrameFunctor_map_partialTransplantChain {Z : Type u} [Groupoid.{v} Z]
    (ω χ : Z → ℝ) {a b c : Z} (e : a ⟶ b) (u : a ⟶ c) (m : ℕ) :
    (transplantFrameFunctor Z).map (partialTransplantChain ω χ e u m) = u := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [partialTransplantChain, transplantFrameFunctor_map,
      TransplantCostGroupoid.comp_fst, elementaryTransplant_fst] at ih ⊢
    rw [ih, ← Category.assoc, Groupoid.comp_inv, Category.id_comp]

/-- Accumulated harvesting and implanting fees of the `m`-step partial transplant process
`partialTransplantChain ω χ e u m`. -/
theorem partialTransplantChain_snd {Z : Type u} [Groupoid.{v} Z]
    (ω χ : Z → ℝ) {a b c : Z} (e : a ⟶ b) (u : a ⟶ c) (m : ℕ) :
    (partialTransplantChain ω χ e u m).2 =
      ((m : ℝ) * (ω a + ω b) + ω a, (m : ℝ) * (χ b + χ a) + χ c) := by
  induction m with
  | zero =>
    simp [partialTransplantChain]
  | succ m ih =>
    simp only [partialTransplantChain, TransplantCostGroupoid.comp_snd,
      elementaryTransplant_snd, ih, Nat.cast_add, Nat.cast_one]
    ext <;> ring

/-- Whenever a round-trip between `a` and `b` has nonzero net harvesting cost `ω a + ω b ≠ 0` or
nonzero net implanting cost `χ b + χ a ≠ 0`, distinct partial-process step counts yield distinct
extended arrows over `u`. -/
theorem injective_partialTransplantChain {Z : Type u} [Groupoid.{v} Z]
    (ω χ : Z → ℝ) {a b c : Z} (e : a ⟶ b) (u : a ⟶ c)
    (hcost : ω a + ω b ≠ 0 ∨ χ b + χ a ≠ 0) :
    Function.Injective (partialTransplantChain ω χ e u) := by
  intro m₁ m₂ hEq
  have hsnd := congrArg Prod.snd hEq
  rw [partialTransplantChain_snd, partialTransplantChain_snd] at hsnd
  rcases hcost with hω | hχ
  · have h1 := congrArg Prod.fst hsnd
    dsimp at h1
    have hmul : (m₁ : ℝ) * (ω a + ω b) = (m₂ : ℝ) * (ω a + ω b) := by linarith
    exact Nat.cast_injective (mul_right_cancel₀ hω hmul)
  · have h2 := congrArg Prod.snd hsnd
    dsimp at h2
    have hmul : (m₁ : ℝ) * (χ b + χ a) = (m₂ : ℝ) * (χ b + χ a) := by linarith
    exact Nat.cast_injective (mul_right_cancel₀ hχ hmul)

/-- Infinitely many distinct multi-step partial transplant processes in `TransplantCostGroupoid Z`
arise from breaking a single frame arrow `u : a ⟶ c` into intermediate stages whenever
`ω a + ω b ≠ 0 ∨ χ b + χ a ≠ 0`. -/
theorem infinite_range_partialTransplantChain {Z : Type u} [Groupoid.{v} Z]
    (ω χ : Z → ℝ) {a b c : Z} (e : a ⟶ b) (u : a ⟶ c)
    (hcost : ω a + ω b ≠ 0 ∨ χ b + χ a ≠ 0) :
    (Set.range (partialTransplantChain ω χ e u)).Infinite :=
  Set.infinite_range_of_injective (injective_partialTransplantChain ω χ e u hcost)

/-- Under nonzero round-trip harvesting or implanting cost, the fiber of extended transplant arrows
projecting to a single fixed frame arrow `u : a ⟶ c` contains infinitely many partial-process
realizations. -/
theorem infinite_transplantFiber_of_partialChain {Z : Type u} [Groupoid.{v} Z]
    (ω χ : Z → ℝ) {a b c : Z} (e : a ⟶ b) (u : a ⟶ c)
    (hcost : ω a + ω b ≠ 0 ∨ χ b + χ a ≠ 0) :
    {U : TransplantCostGroupoid.mk a ⟶ TransplantCostGroupoid.mk c |
      (transplantFrameFunctor Z).map U = u}.Infinite := by
  refine (infinite_range_partialTransplantChain ω χ e u hcost).mono ?_
  rintro _ ⟨m, rfl⟩
  exact transplantFrameFunctor_map_partialTransplantChain ω χ e u m

end UnaryTransplantCost

/-! ### 4. Binary Composite Transplant Non-Slim Double Groupoid (`ℝ⁸` Fiber, Section 5.1) -/

section CompositeTransplantDouble

/-- Explicit `ℝ`-linear isomorphism identifying the abelian group `Fin 4 → ℝ × ℝ` of harvesting and
implanting cost pairs `(ω_i, χ_i)` at the four corner nodes of a square with `ℝ⁸` (`Fin 8 → ℝ`). -/
def cornerCostLinearEquiv : (Fin 4 → ℝ × ℝ) ≃ₗ[ℝ] (Fin 8 → ℝ) where
  toFun k := ![(k 0).1, (k 0).2, (k 1).1, (k 1).2, (k 2).1, (k 2).2, (k 3).1, (k 3).2]
  map_add' k₁ k₂ := by ext i; fin_cases i <;> rfl
  map_smul' r k := by ext i; fin_cases i <;> rfl
  invFun v := ![(v 0, v 1), (v 2, v 3), (v 4, v 5), (v 6, v 7)]
  left_inv k := by ext i <;> fin_cases i <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl

private instance instNontrivialCornerCost : Nontrivial (Fin 4 → ℝ × ℝ) := by
  refine ⟨0, fun _ ↦ (1, 0), ?_⟩
  intro h
  have h0 : ((0 : Fin 4 → ℝ × ℝ) 0).1 = 1 := congrArg (fun k ↦ (k 0).1) h
  norm_num at h0

variable {B : Type u}

/-- Non-slim transplant cost double groupoid of a binary composite `C`, constructed as the
Andruskiewitsch–Natale abelian kernel extension of the slim material double groupoid frame
`MaterialDoubleGroupoid C` by four corner harvesting/implanting cost pairs `Fin 4 → ℝ × ℝ`. -/
abbrev CompositeTransplantDoubleGroupoid (C : WeightedComposite B 2) : Type u :=
  AbelianKernelDouble (MaterialDoubleGroupoid C) (Fin 4 → ℝ × ℝ)

/-- Canonical strict double functor projecting `CompositeTransplantDoubleGroupoid C` onto its slim
material double groupoid frame `MaterialDoubleGroupoid C`. -/
abbrev compositeTransplantFrameProj (C : WeightedComposite B 2) :
    StrictDoubleFunctor (CompositeTransplantDoubleGroupoid C) (MaterialDoubleGroupoid C) :=
  AbelianKernelDouble.proj (MaterialDoubleGroupoid C) (Fin 4 → ℝ × ℝ)

/-- Over any nonempty elastic body `B`, `CompositeTransplantDoubleGroupoid C` is genuinely a
non-slim double groupoid in the sense of Andruskiewitsch–Natale. -/
theorem not_isSlim_compositeTransplantDoubleGroupoid [Nonempty B] (C : WeightedComposite B 2) :
    ¬ DoubleGroupoid.IsSlim (CompositeTransplantDoubleGroupoid C) := by
  have : Nonempty (MaterialDoubleGroupoid C) :=
    let ⟨X⟩ := ‹Nonempty B›; ⟨⟨⟨X⟩⟩⟩
  exact AbelianKernelDouble.not_isSlim

/-- Because the material frame `MaterialDoubleGroupoid C` is slim, the entire set of squares in
`CompositeTransplantDoubleGroupoid C` sharing the four boundary sides `(M, u, v, M')` of any frame
square `𝔸` is in canonical one-to-one correspondence with `ℝ⁸` (`Fin 8 → ℝ`). -/
def compositeTransplantSqEquivFin8 (C : WeightedComposite B 2)
    {a b a' b' : MaterialDoubleGroupoid C}
    {M : Pro a b} {u : a ⟶ a'} {v : b ⟶ b'} {M' : Pro a' b'}
    (𝔸 : Sq (D := MaterialDoubleGroupoid C) M u v M') :
    Sq (D := CompositeTransplantDoubleGroupoid C)
        (a := AbelianKernelDouble.mk a) (b := AbelianKernelDouble.mk b)
        (a' := AbelianKernelDouble.mk a') (b' := AbelianKernelDouble.mk b')
        M u v M' ≃
      (Fin 8 → ℝ) :=
  (AbelianKernelDouble.sqEquivOfIsSlim (isSlim_materialDoubleGroupoid C) 𝔸).trans
    cornerCostLinearEquiv.toEquiv

/-- Fiber bijection between squares `β` of `CompositeTransplantDoubleGroupoid C` projecting to `𝔸`
under `compositeTransplantFrameProj C` and `ℝ⁸` (`Fin 8 → ℝ`). -/
def compositeTransplantSqFiberEquivFin8 (C : WeightedComposite B 2)
    {a b a' b' : MaterialDoubleGroupoid C}
    {M : Pro a b} {u : a ⟶ a'} {v : b ⟶ b'} {M' : Pro a' b'}
    (𝔸 : Sq (D := MaterialDoubleGroupoid C) M u v M') :
    {β : Sq (D := CompositeTransplantDoubleGroupoid C)
        (a := AbelianKernelDouble.mk a) (b := AbelianKernelDouble.mk b)
        (a' := AbelianKernelDouble.mk a') (b' := AbelianKernelDouble.mk b')
        M u v M' //
      (compositeTransplantFrameProj C).mapSq β = 𝔸} ≃
      (Fin 8 → ℝ) :=
  (AbelianKernelDouble.sqFiberEquiv (K := Fin 4 → ℝ × ℝ) 𝔸).trans
    cornerCostLinearEquiv.toEquiv

/-- Corner cost assignment `![(ω X₀, χ X₀), (ω X₁, χ X₁), (ω X₂, χ X₂), (ω X₃, χ X₃)]` attached to
the four corner points `(X₀, X₁, X₂, X₃)` of a composite square. -/
def cornerCostVector (ω χ : B → ℝ) (X₀ X₁ X₂ X₃ : B) : Fin 4 → ℝ × ℝ :=
  ![(ω X₀, χ X₀), (ω X₁, χ X₁), (ω X₂, χ X₂), (ω X₃, χ X₃)]

/-- Elementary lifted square in `CompositeTransplantDoubleGroupoid C` decorating a frame square `𝔸`
with harvesting and implanting weights `(ω, χ)` at its four corner nodes `(a, b, a', b')`. -/
def elementaryCornerCostSq (C : WeightedComposite B 2) (ω χ : B → ℝ)
    {a b a' b' : MaterialDoubleGroupoid C}
    {M : Pro a b} {u : a ⟶ a'} {v : b ⟶ b'} {M' : Pro a' b'}
    (𝔸 : Sq (D := MaterialDoubleGroupoid C) M u v M') :
    Sq (D := CompositeTransplantDoubleGroupoid C)
      (a := AbelianKernelDouble.mk a) (b := AbelianKernelDouble.mk b)
      (a' := AbelianKernelDouble.mk a') (b' := AbelianKernelDouble.mk b')
      M u v M' :=
  (𝔸, cornerCostVector ω χ a.as.pt b.as.pt a'.as.pt b'.as.pt)

@[simp]
theorem compositeTransplantFrameProj_mapSq_elementaryCornerCostSq
    (C : WeightedComposite B 2) (ω χ : B → ℝ)
    {a b a' b' : MaterialDoubleGroupoid C}
    {M : Pro a b} {u : a ⟶ a'} {v : b ⟶ b'} {M' : Pro a' b'}
    (𝔸 : Sq (D := MaterialDoubleGroupoid C) M u v M') :
    (compositeTransplantFrameProj C).mapSq (elementaryCornerCostSq C ω χ 𝔸) = 𝔸 := by
  rfl

/-- Canonical square cross-section `DoubleFrame.Section (CompositeTransplantDoubleGroupoid C)`
determined by node harvesting and implanting functions `ω χ : B → ℝ`. -/
noncomputable def elementaryCornerCostSection (C : WeightedComposite B 2) (ω χ : B → ℝ) :
    DoubleFrame.Section (CompositeTransplantDoubleGroupoid C) where
  toFun {_ _ _ _} {_ _ _ _} α :=
    elementaryCornerCostSq C ω χ (Classical.choice α.down).1

@[simp]
theorem elementaryCornerCostSection_apply_proj (C : WeightedComposite B 2) (ω χ : B → ℝ)
    {a b a' b' : MaterialDoubleGroupoid C}
    {M : Pro a b} {u : a ⟶ a'} {v : b ⟶ b'} {M' : Pro a' b'}
    (𝔸 : Sq (D := MaterialDoubleGroupoid C) M u v M') (k : Fin 4 → ℝ × ℝ) :
    (elementaryCornerCostSection C ω χ).toFun
        ((DoubleFrame.proj (CompositeTransplantDoubleGroupoid C)).mapSq (𝔸, k)) =
      elementaryCornerCostSq C ω χ 𝔸 := by
  dsimp [elementaryCornerCostSection, elementaryCornerCostSq]
  congr 1
  exact (isSlim_materialDoubleGroupoid C).sq_eq _ 𝔸

/-- Concrete intended-domain joint non-vacuity verification on the 3D functionally graded
orthotropic binary composite `gradedOrthotropicComposite` over `EuclideanSpace ℝ (Fin 3)`:
simultaneously satisfies weighted uniformity and core-groupoid transitivity, fails unisymmetry and
classical total-law uniformity, yields a slim weighted double groupoid `𝒬_ℝ` alongside a genuinely
non-slim transplant double groupoid with `ℝ⁸` square fibers, and admits infinitely many multi-step
1-ary partial transplant processes over a single constituent material isomorphism. -/
theorem gradedOrthotropicComposite_transplant_nonvacuity :
    gradedOrthotropicComposite.IsWeightedUniform ∧
      ¬ IsUnisymmetric gradedOrthotropicComposite.totalLaw ∧
      ¬ IsUniformBody gradedOrthotropicComposite.totalLaw ∧
      IsTransitiveGroupoid (CoreGroupoid (MaterialDoubleGroupoid gradedOrthotropicComposite)) ∧
      DoubleGroupoid.IsSlim (WeightedMaterialDoubleGroupoid gradedOrthotropicComposite) ∧
      ¬ DoubleGroupoid.IsSlim (CompositeTransplantDoubleGroupoid gradedOrthotropicComposite) ∧
      (Set.range
        (partialTransplantChain
          (Z := MaterialPoint (gradedOrthotropicComposite.constituent 0))
          (fun _ ↦ 1) (fun _ ↦ 1)
          (𝟙 (MaterialPoint.mk (f := gradedOrthotropicComposite.constituent 0) 0))
          (𝟙 (MaterialPoint.mk (f := gradedOrthotropicComposite.constituent 0) 0)))).Infinite := by
  refine ⟨isWeightedUniform_gradedOrthotropicComposite,
    not_isUnisymmetric_gradedOrthotropicComposite,
    not_isUniformBody_gradedOrthotropicComposite,
    (isWeightedUniform_iff_isTransitiveGroupoid_core gradedOrthotropicComposite).mp
      isWeightedUniform_gradedOrthotropicComposite,
    isSlim_weightedMaterialDoubleGroupoid gradedOrthotropicComposite,
    not_isSlim_compositeTransplantDoubleGroupoid gradedOrthotropicComposite,
    infinite_range_partialTransplantChain _ _
      (𝟙 (MaterialPoint.mk (f := gradedOrthotropicComposite.constituent 0) 0))
      (𝟙 (MaterialPoint.mk (f := gradedOrthotropicComposite.constituent 0) 0))
      (Or.inl (by norm_num))⟩

end CompositeTransplantDouble

end Papers.arxiv_2610_11157
