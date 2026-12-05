module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew S. Scott, "Convexity from order: a
   theory of faces and generalized separation", arXiv:2609.05775,
   https://arxiv.org/abs/2609.05775. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.Geometry.Convex.Cone.Face.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.Tactic.TFAE

/-!
# Compatible Preorders, Oriented Maps, Cone Faces, and Supporting Subspaces

This module formalizes the foundational order-theoretic theory of convex cones, compatible
preorders, oriented linear maps, cone faces, supporting subspaces, and lineality spaces in
real vector spaces, following Matthew S. Scott's *Convexity from order: a theory of faces and
generalized separation* (`arXiv:2609.05775`).

## Main declarations

- **Compatible relations and cones**: `IsCompatibleRel`, `posConeSet`,
  `equivalence_of_convexity_and_transitivity`, `equivalence_of_pointedCone_and_preorder`,
  `equivalence_of_salientCone_and_partialOrder`, `minSet`, `maxSet`, `minSet_cone_eq`,
  `minSet_mono`.
- **Blunt cones and oriented maps**: `IsBluntConvexCone`,
  `convexCone_mapped_with_supporting_kernel_has_pointed_image`,
  `convex_cone_mapped_with_supporting_kernel_has_pointed_image`.
- **Quotient ordered vector space**: `LinealQuotient`, `LinealQuotient.mkQ`,
  `preorders_are_characterized_by_oriented_maps`, `exists_orientedMap_inducing_preorder`.
- **Faces, supporting subspaces, and lineality**: `IsConeFaceByKernel`,
  `IsSupportingSubspace`, `cone_isFaceOf_iff_add_mem`,
  `characterization_of_the_faces_of_convex_cones`, `characterization_of_supporting_subspaces`,
  `characterization_of_the_lineality`.
- **Non-vacuity witnesses on `Fin 3 → ℝ`**: `orthantCone`, `xyPlaneSubspace`, `xyOrthantFace`,
  and `halfSpaceCone`, verifying joint satisfiability in a 3-dimensional real vector space.

## Source correspondence

- `\label{loc:body.notation.compatible_preorders}`: `IsCompatibleRel`, `posConeSet`,
  `equivalence_of_convexity_and_transitivity`, `equivalence_of_pointedCone_and_preorder`,
  `equivalence_of_salientCone_and_partialOrder`.
- `\label{loc:body.positivity_minimization_and_faces}`: `LinealQuotient`,
  `preorders_are_characterized_by_oriented_maps`,
  `convex_cone_mapped_with_supporting_kernel_has_pointed_image`,
  `minSet`, `maxSet`, `IsConeFaceByKernel`, `characterization_of_the_faces_of_convex_cones`,
  `IsSupportingSubspace`, `characterization_of_supporting_subspaces`.
- `\label{loc:body.lattice_minima.the_cross:lineality}` & `\label{sec:appendix}`:
  `characterization_of_the_lineality`.
-/

@[expose] public section

namespace Papers.arxiv_2609_05775

open scoped Pointwise

universe u

section CompatibleRelations

/-- The positive set `{x | R 0 x}` associated with a binary relation `R`. -/
def posConeSet {W : Type u} [Zero W] (R : W → W → Prop) : Set W := {x | R 0 x}

/-- Definitional unfolding of `posConeSet`. -/
theorem posConeSet_def {W : Type u} [Zero W] (R : W → W → Prop) :
    posConeSet R = {x | R 0 x} := rfl

/-- Membership characterization for `posConeSet`. -/
@[simp, grind =]
theorem posCone_mem_iff {W : Type u} [Zero W] {R : W → W → Prop} {x : W} :
    x ∈ posConeSet R ↔ R 0 x := Iff.rfl

variable {W : Type u} [AddCommGroup W] [Module ℝ W]

/-- A binary relation `R` on a real vector space `W` is compatible with the vector space
structure if it is invariant under translations and under multiplication by positive scalars. -/
def IsCompatibleRel (R : W → W → Prop) : Prop :=
  (∀ x y z : W, R x y → R (x + z) (y + z)) ∧
    (∀ r : ℝ, 0 < r → ∀ x y : W, R x y → R (r • x) (r • y))

/-- Definitional unfolding of `IsCompatibleRel`. -/
theorem isCompatibleRel_def (R : W → W → Prop) :
    IsCompatibleRel R =
      ((∀ x y z : W, R x y → R (x + z) (y + z)) ∧
        (∀ r : ℝ, 0 < r → ∀ x y : W, R x y → R (r • x) (r • y))) := rfl

/-- Characterization of `IsCompatibleRel`. -/
theorem isCompatibleRel_iff {R : W → W → Prop} :
    IsCompatibleRel R ↔
      (∀ x y z : W, R x y → R (x + z) (y + z)) ∧
        (∀ r : ℝ, 0 < r → ∀ x y : W, R x y → R (r • x) (r • y)) := Iff.rfl

theorem IsCompatibleRel.add_right {R : W → W → Prop} (hR : IsCompatibleRel R)
    {x y : W} (z : W) (hxy : R x y) : R (x + z) (y + z) :=
  hR.1 x y z hxy

theorem IsCompatibleRel.smul {R : W → W → Prop} (hR : IsCompatibleRel R)
    {r : ℝ} (hr : 0 < r) {x y : W} (hxy : R x y) : R (r • x) (r • y) :=
  hR.2 r hr x y hxy

theorem IsCompatibleRel.sub_zero_iff {R : W → W → Prop} (hR : IsCompatibleRel R)
    (x y : W) : R x y ↔ R 0 (y - x) := by
  constructor
  · intro hxy
    simpa [sub_eq_add_neg] using hR.add_right (-x) hxy
  · intro h0
    simpa [sub_add_cancel] using hR.add_right x h0

/-- A compatible binary relation `R` on `W` is transitive if and only if its positive set
`posConeSet R` is the carrier of a convex cone (possibly without `0`). -/
theorem equivalence_of_convexity_and_transitivity {R : W → W → Prop} (hR : IsCompatibleRel R) :
    IsTrans W R ↔ ∃ K : ConvexCone ℝ W, (K : Set W) = posConeSet R := by
  constructor
  · intro htrans
    refine ⟨{
      carrier := posConeSet R
      smul_mem' := fun c hc x hx => by
        simpa [posCone_mem_iff, smul_zero] using hR.smul hc hx
      add_mem' := fun x hx y hy => by
        have hyx : R y (x + y) := by
          simpa [zero_add, add_comm] using hR.add_right y hx
        exact htrans.trans 0 y (x + y) hy hyx }, rfl⟩
  · rintro ⟨K, hK⟩
    refine ⟨fun a b c hab hbc => ?_⟩
    have hba : b - a ∈ K := by
      rw [← SetLike.mem_coe, hK, posCone_mem_iff]
      exact (hR.sub_zero_iff a b).1 hab
    have hcb : c - b ∈ K := by
      rw [← SetLike.mem_coe, hK, posCone_mem_iff]
      exact (hR.sub_zero_iff b c).1 hbc
    have hca : c - a ∈ K := by
      have heq : c - a = (c - b) + (b - a) := by abel
      rw [heq]
      exact K.add_mem hcb hba
    rw [← SetLike.mem_coe, hK, posCone_mem_iff] at hca
    exact (hR.sub_zero_iff a c).2 hca

/-- A compatible binary relation `R` on `W` is a preorder if and only if `posConeSet R` is
the carrier of a pointed convex cone. -/
theorem equivalence_of_pointedCone_and_preorder {R : W → W → Prop} (hR : IsCompatibleRel R) :
    IsPreorder W R ↔ ∃ K : PointedCone ℝ W, (K : Set W) = posConeSet R := by
  constructor
  · intro hpre
    obtain ⟨C, hC⟩ := (equivalence_of_convexity_and_transitivity hR).1 hpre.toIsTrans
    have h0 : C.Pointed := by
      change (0 : W) ∈ (C : Set W)
      rw [hC, posCone_mem_iff]
      exact hpre.refl 0
    exact ⟨C.toPointedCone h0, hC⟩
  · rintro ⟨K, hK⟩
    have htrans : IsTrans W R :=
      (equivalence_of_convexity_and_transitivity hR).2 ⟨(K : ConvexCone ℝ W), hK⟩
    refine { toIsTrans := htrans, refl := fun x => ?_ }
    have h0 : (0 : W) ∈ posConeSet R := by
      rw [← hK]
      exact K.zero_mem
    exact (hR.sub_zero_iff x x).2 (by simpa using h0)

/-- A compatible binary relation `R` on `W` is a partial order if and only if `posConeSet R`
is the carrier of a salient pointed convex cone. -/
theorem equivalence_of_salientCone_and_partialOrder {R : W → W → Prop} (hR : IsCompatibleRel R) :
    IsPartialOrder W R ↔
      ∃ K : PointedCone ℝ W, (K : ConvexCone ℝ W).Salient ∧ (K : Set W) = posConeSet R := by
  constructor
  · intro hpo
    obtain ⟨K, hK⟩ := (equivalence_of_pointedCone_and_preorder hR).1 hpo.toIsPreorder
    refine ⟨K, fun x hx hne hnx => ?_, hK⟩
    have hx0 : R 0 x := by
      change x ∈ posConeSet R
      rw [← hK]
      exact hx
    have hnx0 : R 0 (-x) := by
      change (-x) ∈ posConeSet R
      rw [← hK]
      exact hnx
    have hx_le0 : R x 0 := by
      simpa using hR.add_right x hnx0
    exact hne (hpo.antisymm 0 x hx0 hx_le0).symm
  · rintro ⟨K, hsal, hK⟩
    have hpre : IsPreorder W R :=
      (equivalence_of_pointedCone_and_preorder hR).2 ⟨K, hK⟩
    refine { toIsPreorder := hpre, antisymm := fun x y hxy hyx => ?_ }
    have hyxK : y - x ∈ K := by
      rw [← SetLike.mem_coe, hK, posCone_mem_iff]
      exact (hR.sub_zero_iff x y).1 hxy
    have hxyK : -(y - x) ∈ K := by
      rw [neg_sub, ← SetLike.mem_coe, hK, posCone_mem_iff]
      exact (hR.sub_zero_iff y x).1 hyx
    by_contra hne
    have hsub : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    exact hsal (y - x) hyxK hsub hxyK

end CompatibleRelations

section MinMaxSets

variable {W : Type u} [AddCommGroup W] [Module ℝ W]

/-- The set of strongly minimal elements of `S` under the preorder induced by `P`. -/
def minSet (P : PointedCone ℝ W) (S : Set W) : Set W :=
  {s ∈ S | ∀ s' ∈ S, s' - s ∈ P}

/-- The set of strongly maximal elements of `S` under the preorder induced by `P`. -/
def maxSet (P : PointedCone ℝ W) (S : Set W) : Set W :=
  {s ∈ S | ∀ s' ∈ S, s - s' ∈ P}

/-- Definitional unfolding of `minSet`. -/
theorem minSet_def (P : PointedCone ℝ W) (S : Set W) :
    minSet P S = {s ∈ S | ∀ s' ∈ S, s' - s ∈ P} := rfl

/-- Definitional unfolding of `maxSet`. -/
theorem maxSet_def (P : PointedCone ℝ W) (S : Set W) :
    maxSet P S = {s ∈ S | ∀ s' ∈ S, s - s' ∈ P} := rfl

/-- Membership characterization for `minSet`. -/
@[simp, grind =]
theorem mem_minSet {P : PointedCone ℝ W} {S : Set W} {s : W} :
    s ∈ minSet P S ↔ s ∈ S ∧ ∀ s' ∈ S, s' - s ∈ P := Iff.rfl

/-- Membership characterization for `maxSet`. -/
@[simp, grind =]
theorem mem_maxSet {P : PointedCone ℝ W} {S : Set W} {s : W} :
    s ∈ maxSet P S ↔ s ∈ S ∧ ∀ s' ∈ S, s - s' ∈ P := Iff.rfl

/-- When `K ≤ P`, the minimum set of `K` under `P` equals `{x ∈ K | -x ∈ P}`. -/
theorem minSet_cone_eq {K P : PointedCone ℝ W} (hKP : K ≤ P) :
    minSet P (K : Set W) = {x ∈ (K : Set W) | -x ∈ P} := by
  ext x
  simp only [mem_minSet, SetLike.mem_coe]
  constructor
  · rintro ⟨hxK, hmin⟩
    refine ⟨hxK, ?_⟩
    simpa using hmin 0 K.zero_mem
  · rintro ⟨hxK, hnxP⟩
    refine ⟨hxK, fun s' hs' => ?_⟩
    rw [sub_eq_add_neg]
    exact P.add_mem (hKP hs') hnxP

/-- When `K ≤ P`, the minimum set of `K` under `P` equals `K ∩ P.lineal`. -/
theorem minSet_cone_eq_inter_lineal {K P : PointedCone ℝ W} (hKP : K ≤ P) :
    minSet P (K : Set W) = (K : Set W) ∩ (P.lineal : Set W) := by
  rw [minSet_cone_eq hKP]
  ext x
  simp only [SetLike.mem_coe, Set.mem_inter_iff, PointedCone.mem_lineal]
  exact ⟨fun ⟨hxK, hnx⟩ => ⟨hxK, hKP hxK, hnx⟩, fun ⟨hxK, _, hnx⟩ => ⟨hxK, hnx⟩⟩

/-- `minSet` is monotone in the preorder cone `P`. -/
theorem minSet_mono {P₁ P₂ : PointedCone ℝ W} (hP : P₁ ≤ P₂) (S : Set W) :
    minSet P₁ S ⊆ minSet P₂ S :=
  fun _ hs => ⟨hs.1, fun s' hs' => hP (hs.2 s' hs')⟩

/-- `maxSet` is monotone in the preorder cone `P`. -/
theorem maxSet_mono {P₁ P₂ : PointedCone ℝ W} (hP : P₁ ≤ P₂) (S : Set W) :
    maxSet P₁ S ⊆ maxSet P₂ S :=
  fun _ hs => ⟨hs.1, fun s' hs' => hP (hs.2 s' hs')⟩

end MinMaxSets

section BluntCones

variable {W : Type u} [AddCommGroup W] [Module ℝ W]

/-- Predicate expressing that `S : Set W` is the underlying set of a blunt convex cone,
i.e. a convex cone not containing `0`. -/
def IsBluntConvexCone (S : Set W) : Prop :=
  ∃ C : ConvexCone ℝ W, C.Blunt ∧ (C : Set W) = S

/-- Definitional unfolding of `IsBluntConvexCone`. -/
theorem isBluntConvexCone_def (S : Set W) :
    IsBluntConvexCone S = ∃ C : ConvexCone ℝ W, C.Blunt ∧ (C : Set W) = S := rfl

/-- Characterization of `IsBluntConvexCone` in terms of bundled blunt convex cones. -/
theorem isBluntConvexCone_iff {S : Set W} :
    IsBluntConvexCone S ↔ ∃ C : ConvexCone ℝ W, C.Blunt ∧ (C : Set W) = S := Iff.rfl

/-- Elementwise characterization of `IsBluntConvexCone`: `0 ∉ S`, closure under addition, and
closure under positive scalar multiplication. -/
theorem isBluntConvexCone_iff_zero_notMem_add_smul {S : Set W} :
    IsBluntConvexCone S ↔
      (0 : W) ∉ S ∧ (∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) ∧
        (∀ r : ℝ, 0 < r → ∀ x ∈ S, r • x ∈ S) := by
  constructor
  · rintro ⟨C, hblunt, rfl⟩
    refine ⟨hblunt, fun x hx y hy => C.add_mem hx hy, fun r hr x hx => C.smul_mem hr hx⟩
  · rintro ⟨h0, hadd, hsmul⟩
    refine ⟨{
      carrier := S
      smul_mem' := fun r hr x hx => hsmul r hr x hx
      add_mem' := fun x hx y hy => hadd x hx y hy }, h0, rfl⟩

/-- A convex cone `K` has salient image under a linear map `ψ` if and only if `K \ ker ψ` is a
blunt convex cone. -/
theorem convexCone_mapped_with_supporting_kernel_has_pointed_image
    {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (K : ConvexCone ℝ W) (ψ : W →ₗ[ℝ] Y) :
    (K.map ψ).Salient ↔ IsBluntConvexCone ((K : Set W) \ (LinearMap.ker ψ : Set W)) := by
  rw [isBluntConvexCone_iff_zero_notMem_add_smul]
  constructor
  · intro hsal
    refine ⟨fun h => h.2 (Submodule.zero_mem _), fun x hx y hy => ?_, fun r hr x hx => ?_⟩
    · refine ⟨K.add_mem hx.1 hy.1, fun hker => ?_⟩
      have hψx : ψ x ∈ K.map ψ := ⟨x, hx.1, rfl⟩
      have hψx0 : ψ x ≠ 0 := hx.2
      have hneg : -ψ x ∈ K.map ψ := by
        refine ⟨y, hy.1, ?_⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, map_add] at hker
        exact eq_neg_of_add_eq_zero_right hker
      exact hsal (ψ x) hψx hψx0 hneg
    · refine ⟨K.smul_mem hr hx.1, fun hker => ?_⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_smul] at hker
      rcases smul_eq_zero.mp hker with hr0 | hx0
      · exact hr.ne' hr0
      · exact hx.2 hx0
  · rintro ⟨_, hadd, _⟩ z ⟨x, hxK, rfl⟩ hz0 ⟨y, hyK, hyz⟩
    have hxker : x ∉ (LinearMap.ker ψ : Set W) := hz0
    have hyker : y ∉ (LinearMap.ker ψ : Set W) := by
      intro hy0
      rw [SetLike.mem_coe, LinearMap.mem_ker] at hy0
      rw [hy0, eq_comm, neg_eq_zero] at hyz
      exact hz0 hyz
    have hxy := hadd x ⟨hxK, hxker⟩ y ⟨hyK, hyker⟩
    apply hxy.2
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_add, hyz, add_neg_cancel]

/-- A pointed cone `K` has salient image under a linear map `ψ` if and only if `K \ ker ψ` is a
blunt convex cone. -/
theorem convex_cone_mapped_with_supporting_kernel_has_pointed_image
    {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (K : PointedCone ℝ W) (ψ : W →ₗ[ℝ] Y) :
    (K.map ψ : ConvexCone ℝ Y).Salient ↔
      IsBluntConvexCone ((K : Set W) \ (LinearMap.ker ψ : Set W)) :=
  convexCone_mapped_with_supporting_kernel_has_pointed_image (K : ConvexCone ℝ W) ψ

end BluntCones

section QuotientOrderSpace

variable {W : Type u} [AddCommGroup W] [Module ℝ W]

/-- The quotient of `W` by the lineality space `P.lineal` of a pointed cone `P`, equipped with
the partial order induced by `P`. -/
def LinealQuotient (P : PointedCone ℝ W) : Type u :=
  W ⧸ P.lineal

/-- Definitional unfolding of `LinealQuotient`. -/
theorem linealQuotient_def (P : PointedCone ℝ W) :
    LinealQuotient P = (W ⧸ P.lineal) := rfl

namespace LinealQuotient

noncomputable instance instAddCommGroup (P : PointedCone ℝ W) :
    AddCommGroup (LinealQuotient P) :=
  inferInstanceAs (AddCommGroup (W ⧸ P.lineal))

noncomputable instance instModule (P : PointedCone ℝ W) : Module ℝ (LinealQuotient P) :=
  inferInstanceAs (Module ℝ (W ⧸ P.lineal))

/-- The canonical quotient linear map from `W` to `LinealQuotient P`. -/
noncomputable def mkQ (P : PointedCone ℝ W) : W →ₗ[ℝ] LinealQuotient P :=
  P.lineal.mkQ

@[simp]
theorem mkQ_apply (P : PointedCone ℝ W) (x : W) :
    mkQ P x = P.lineal.mkQ x := rfl

@[simp]
theorem ker_mkQ (P : PointedCone ℝ W) : LinearMap.ker (mkQ P) = P.lineal :=
  Submodule.ker_mkQ P.lineal

theorem mkQ_surjective (P : PointedCone ℝ W) : Function.Surjective (mkQ P) :=
  Submodule.mkQ_surjective P.lineal

/-- A vector `x : W` maps into `P.map (mkQ P)` if and only if `x ∈ P`. -/
theorem mkQ_mem_map_iff {P : PointedCone ℝ W} {x : W} :
    mkQ P x ∈ P.map (mkQ P) ↔ x ∈ P := by
  constructor
  · rintro ⟨p, hp, hxp⟩
    change mkQ P p = mkQ P x at hxp
    have hdiff : x - p ∈ LinearMap.ker (mkQ P) := by
      rw [LinearMap.mem_ker, map_sub, hxp, sub_self]
    rw [ker_mkQ] at hdiff
    have hsub : x = p + (x - p) := by abel
    rw [hsub]
    exact P.add_mem hp (P.lineal_le hdiff)
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- The quotient cone `P.map (mkQ P)` is salient. -/
theorem salient_map (P : PointedCone ℝ W) :
    ((P.map (mkQ P) : PointedCone ℝ (LinealQuotient P)) :
      ConvexCone ℝ (LinealQuotient P)).Salient := by
  rw [convex_cone_mapped_with_supporting_kernel_has_pointed_image,
    isBluntConvexCone_iff_zero_notMem_add_smul, ker_mkQ]
  refine ⟨fun h => h.2 (Submodule.zero_mem _), fun x hx y hy => ?_, fun r hr x hx => ?_⟩
  · refine ⟨P.add_mem hx.1 hy.1, fun hxy => hx.2 ?_⟩
    rw [SetLike.mem_coe, PointedCone.mem_lineal] at hxy ⊢
    refine ⟨hx.1, ?_⟩
    have hneg : -x = y + -(x + y) := by abel
    rw [hneg]
    exact P.add_mem hy.1 hxy.2
  · refine ⟨P.smul_mem hr.le hx.1, fun hrx => hx.2 ?_⟩
    have hx' : x = r⁻¹ • (r • x) := by rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    rw [hx']
    exact P.lineal.smul_mem r⁻¹ hrx

noncomputable instance instPartialOrder (P : PointedCone ℝ W) :
    PartialOrder (LinealQuotient P) :=
  ConvexCone.toPartialOrder
    ((P.map (mkQ P) : PointedCone ℝ (LinealQuotient P)) : ConvexCone ℝ (LinealQuotient P))
    (PointedCone.pointed_toConvexCone _) (salient_map P)

noncomputable instance instIsOrderedAddMonoid (P : PointedCone ℝ W) :
    IsOrderedAddMonoid (LinealQuotient P) :=
  ConvexCone.to_isOrderedAddMonoid
    ((P.map (mkQ P) : PointedCone ℝ (LinealQuotient P)) : ConvexCone ℝ (LinealQuotient P))
    (PointedCone.pointed_toConvexCone _) (salient_map P)

theorem le_iff_sub_mem {P : PointedCone ℝ W} (q₁ q₂ : LinealQuotient P) :
    q₁ ≤ q₂ ↔ q₂ - q₁ ∈ P.map (mkQ P) := Iff.rfl

instance instIsOrderedModule (P : PointedCone ℝ W) : IsOrderedModule ℝ (LinealQuotient P) :=
  PointedCone.to_isOrderedModule (P.map (mkQ P)) (fun q₁ q₂ => le_iff_sub_mem q₁ q₂)

end LinealQuotient

/-- Order comparison in `LinealQuotient P` characterizes membership in the preorder cone `P`. -/
theorem linealQuotient_le_iff (P : PointedCone ℝ W) (x y : W) :
    y - x ∈ P ↔ LinealQuotient.mkQ P x ≤ LinealQuotient.mkQ P y := by
  rw [LinealQuotient.le_iff_sub_mem, ← map_sub, LinealQuotient.mkQ_mem_map_iff]

/-- The preorder cone `P` is the preimage of the positive cone of `LinealQuotient P` under
`LinealQuotient.mkQ P`. -/
theorem comap_positive_linealQuotient (P : PointedCone ℝ W) :
    P = (PointedCone.positive ℝ (LinealQuotient P)).comap (LinealQuotient.mkQ P) := by
  ext x
  rw [PointedCone.mem_comap, PointedCone.mem_positive, ← map_zero (LinealQuotient.mkQ P),
    ← linealQuotient_le_iff P 0 x, sub_zero]

/-- Every compatible preorder cone `P` on `W` is induced by the oriented quotient map
`LinealQuotient.mkQ P : W →ₗ[ℝ] LinealQuotient P`. -/
theorem preorders_are_characterized_by_oriented_maps (P : PointedCone ℝ W) :
    (∀ x y : W, y - x ∈ P ↔ LinealQuotient.mkQ P x ≤ LinealQuotient.mkQ P y) ∧
      P = (PointedCone.positive ℝ (LinealQuotient P)).comap (LinealQuotient.mkQ P) :=
  ⟨linealQuotient_le_iff P, comap_positive_linealQuotient P⟩

/-- Existential form: every compatible preorder cone `P` on `W` is induced by an oriented
linear map `ψ : W →ₗ[ℝ] Y` into an ordered real vector space `Y`. -/
theorem exists_orientedMap_inducing_preorder (P : PointedCone ℝ W) :
    ∃ (Y : Type u) (_ : AddCommGroup Y) (_ : Module ℝ Y) (_ : PartialOrder Y)
      (_ : IsOrderedAddMonoid Y) (_ : IsOrderedModule ℝ Y) (ψ : W →ₗ[ℝ] Y),
      (∀ x y : W, y - x ∈ P ↔ ψ x ≤ ψ y) ∧ P = (PointedCone.positive ℝ Y).comap ψ :=
  ⟨LinealQuotient P, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    LinealQuotient.mkQ P, preorders_are_characterized_by_oriented_maps P⟩

end QuotientOrderSpace

section FacesAndSupportingSubspaces

variable {W : Type u} [AddCommGroup W] [Module ℝ W]

/-- `F` is cut out of `K` as `K ⊓ ker ψ` for some oriented linear map `ψ : W →ₗ[ℝ] Y` that is
nonnegative on `K`. -/
def IsConeFaceByKernel (K F : PointedCone ℝ W) : Prop :=
  ∃ (Y : Type u) (_ : AddCommGroup Y) (_ : Module ℝ Y) (_ : PartialOrder Y)
    (_ : IsOrderedAddMonoid Y) (_ : IsOrderedModule ℝ Y) (ψ : W →ₗ[ℝ] Y),
    (∀ x ∈ K, 0 ≤ ψ x) ∧ F = K ⊓ PointedCone.ofSubmodule (LinearMap.ker ψ)

/-- Definitional unfolding of `IsConeFaceByKernel`. -/
theorem isConeFaceByKernel_def (K F : PointedCone ℝ W) :
    IsConeFaceByKernel K F =
      ∃ (Y : Type u) (_ : AddCommGroup Y) (_ : Module ℝ Y) (_ : PartialOrder Y)
        (_ : IsOrderedAddMonoid Y) (_ : IsOrderedModule ℝ Y) (ψ : W →ₗ[ℝ] Y),
        (∀ x ∈ K, 0 ≤ ψ x) ∧ F = K ⊓ PointedCone.ofSubmodule (LinearMap.ker ψ) := rfl

/-- Characterization of `IsConeFaceByKernel`. -/
theorem isConeFaceByKernel_iff {K F : PointedCone ℝ W} :
    IsConeFaceByKernel K F ↔
      ∃ (Y : Type u) (_ : AddCommGroup Y) (_ : Module ℝ Y) (_ : PartialOrder Y)
        (_ : IsOrderedAddMonoid Y) (_ : IsOrderedModule ℝ Y) (ψ : W →ₗ[ℝ] Y),
        (∀ x ∈ K, 0 ≤ ψ x) ∧ F = K ⊓ PointedCone.ofSubmodule (LinearMap.ker ψ) := Iff.rfl

/-- `U` is a supporting subspace of `K` if `U = ker ψ` for some oriented linear map
`ψ : W →ₗ[ℝ] Y` that is nonnegative on `K`. -/
def IsSupportingSubspace (K : PointedCone ℝ W) (U : Submodule ℝ W) : Prop :=
  ∃ (Y : Type u) (_ : AddCommGroup Y) (_ : Module ℝ Y) (_ : PartialOrder Y)
    (_ : IsOrderedAddMonoid Y) (_ : IsOrderedModule ℝ Y) (ψ : W →ₗ[ℝ] Y),
    (∀ x ∈ K, 0 ≤ ψ x) ∧ U = LinearMap.ker ψ

/-- Definitional unfolding of `IsSupportingSubspace`. -/
theorem isSupportingSubspace_def (K : PointedCone ℝ W) (U : Submodule ℝ W) :
    IsSupportingSubspace K U =
      ∃ (Y : Type u) (_ : AddCommGroup Y) (_ : Module ℝ Y) (_ : PartialOrder Y)
        (_ : IsOrderedAddMonoid Y) (_ : IsOrderedModule ℝ Y) (ψ : W →ₗ[ℝ] Y),
        (∀ x ∈ K, 0 ≤ ψ x) ∧ U = LinearMap.ker ψ := rfl

/-- Characterization of `IsSupportingSubspace`. -/
theorem isSupportingSubspace_iff {K : PointedCone ℝ W} {U : Submodule ℝ W} :
    IsSupportingSubspace K U ↔
      ∃ (Y : Type u) (_ : AddCommGroup Y) (_ : Module ℝ Y) (_ : PartialOrder Y)
        (_ : IsOrderedAddMonoid Y) (_ : IsOrderedModule ℝ Y) (ψ : W →ₗ[ℝ] Y),
        (∀ x ∈ K, 0 ≤ ψ x) ∧ U = LinearMap.ker ψ := Iff.rfl

/-- A subcone `F ≤ K` is a face of `K` if and only if whenever a sum of two elements of `K`
lies in `F`, both summands lie in `F`. -/
theorem cone_isFaceOf_iff_add_mem {K F : PointedCone ℝ W} (hFK : F ≤ K) :
    F.IsFaceOf K ↔ ∀ x ∈ K, ∀ y ∈ K, x + y ∈ F → x ∈ F ∧ y ∈ F := by
  constructor
  · intro hF x hx y hy hxy
    exact (hF.add_mem_iff_mem hx hy).1 hxy
  · intro h
    exact PointedCone.IsFaceOf.of_mem_of_add_mem_left hFK fun {x y} hx hy hxy =>
      (h x hx y hy hxy).1

/-- Characterization of the faces of a pointed convex cone `K` (`TFAE` of 4 statements). -/
theorem characterization_of_the_faces_of_convex_cones
    {K F : PointedCone ℝ W} (hFK : F ≤ K) :
    List.TFAE
      [ F.IsFaceOf K,
        ∀ z ∈ F, ∀ x ∈ K, z - x ∈ K → x ∈ F,
        ∃ P : PointedCone ℝ W, K ≤ P ∧ (F : Set W) = minSet P K,
        IsConeFaceByKernel K F ] := by
  tfae_have 1 → 2 := by
    intro hF z hz x hx hzx
    have hsum : x + (z - x) = z := add_sub_cancel x z
    exact hF.mem_of_add_mem_left hx hzx (hsum.symm ▸ hz)
  tfae_have 2 → 3 := by
    intro h2
    refine ⟨K ⊔ (-F), le_sup_left, ?_⟩
    rw [minSet_cone_eq (P := K ⊔ (-F)) le_sup_left]
    ext x
    simp only [SetLike.mem_coe]
    constructor
    · intro hxF
      refine ⟨hFK hxF, Submodule.mem_sup_right ?_⟩
      simpa using hxF
    · rintro ⟨hxK, hnx⟩
      obtain ⟨k, hkK, y, hyF, hky⟩ := Submodule.mem_sup.1 hnx
      rw [Submodule.mem_neg] at hyF
      have hzx : (-y) - x = k := by
        calc
          (-y) - x = (-y) + (-x) := sub_eq_add_neg _ _
          _ = (-y) + (k + y) := by rw [← hky]
          _ = k := by abel
      exact h2 (-y) hyF x hxK (hzx.symm ▸ hkK)
  tfae_have 3 → 4 := by
    rintro ⟨P, hKP, hF⟩
    refine ⟨LinealQuotient P, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, LinealQuotient.mkQ P, ?_, ?_⟩
    · intro x hx
      rw [← map_zero (LinealQuotient.mkQ P), ← linealQuotient_le_iff P 0 x, sub_zero]
      exact hKP hx
    · apply SetLike.coe_injective
      rw [hF, minSet_cone_eq_inter_lineal hKP]
      simp [LinealQuotient.ker_mkQ]
  tfae_have 4 → 1 := by
    rintro ⟨Y, _, _, _, _, _, ψ, hψ, rfl⟩
    refine (cone_isFaceOf_iff_add_mem inf_le_left).2 fun x hx y hy hxy => ?_
    have hx0 : 0 ≤ ψ x := hψ x hx
    have hy0 : 0 ≤ ψ y := hψ y hy
    have hker : ψ (x + y) = 0 := hxy.2
    rw [map_add] at hker
    have hψx : ψ x = 0 := le_antisymm (by
      have hneg : ψ x = -ψ y := eq_neg_of_add_eq_zero_left hker
      rw [hneg]
      exact neg_nonpos.mpr hy0) hx0
    have hψy : ψ y = 0 := by simpa [hψx] using hker
    exact ⟨⟨hx, hψx⟩, ⟨hy, hψy⟩⟩
  tfae_finish

/-- Convenience equivalence: `F.IsFaceOf K` iff `F` is downward closed in `K` under `K`. -/
theorem isFaceOf_iff_forall_sub_mem {K F : PointedCone ℝ W} (hFK : F ≤ K) :
    F.IsFaceOf K ↔ ∀ z ∈ F, ∀ x ∈ K, z - x ∈ K → x ∈ F :=
  (characterization_of_the_faces_of_convex_cones hFK).out 1 2

/-- Convenience equivalence: `F.IsFaceOf K` iff `F` is `minSet P K` for some `P ≥ K`. -/
theorem isFaceOf_iff_exists_minSet {K F : PointedCone ℝ W} (hFK : F ≤ K) :
    F.IsFaceOf K ↔ ∃ P : PointedCone ℝ W, K ≤ P ∧ (F : Set W) = minSet P K :=
  (characterization_of_the_faces_of_convex_cones hFK).out 1 3

/-- Convenience equivalence: `F.IsFaceOf K` iff `IsConeFaceByKernel K F`. -/
theorem isFaceOf_iff_isConeFaceByKernel {K F : PointedCone ℝ W} (hFK : F ≤ K) :
    F.IsFaceOf K ↔ IsConeFaceByKernel K F :=
  (characterization_of_the_faces_of_convex_cones hFK).out 1 4

/-- Convenience equivalence between downward closure and `minSet` representation of faces. -/
theorem forall_sub_mem_iff_exists_minSet {K F : PointedCone ℝ W} (hFK : F ≤ K) :
    (∀ z ∈ F, ∀ x ∈ K, z - x ∈ K → x ∈ F) ↔
      ∃ P : PointedCone ℝ W, K ≤ P ∧ (F : Set W) = minSet P K :=
  (characterization_of_the_faces_of_convex_cones hFK).out 2 3

/-- Convenience equivalence between `minSet` representation and kernel representation of faces. -/
theorem exists_minSet_iff_isConeFaceByKernel {K F : PointedCone ℝ W} (hFK : F ≤ K) :
    (∃ P : PointedCone ℝ W, K ≤ P ∧ (F : Set W) = minSet P K) ↔ IsConeFaceByKernel K F :=
  (characterization_of_the_faces_of_convex_cones hFK).out 3 4

/-- Characterization of supporting subspaces of a pointed cone `K` (`TFAE` of 5 statements). -/
theorem characterization_of_supporting_subspaces
    (K : PointedCone ℝ W) (U : Submodule ℝ W) :
    List.TFAE
      [ IsBluntConvexCone ((K : Set W) \ (U : Set W)),
        ∀ y : W, ∀ z ∈ U, y ∈ K → z - y ∈ K → y ∈ U,
        IsSupportingSubspace K U,
        ∃ P : PointedCone ℝ W, K ≤ P ∧ U = P.lineal,
        (K ⊓ PointedCone.ofSubmodule U).IsFaceOf K ] := by
  tfae_have 1 → 3 := by
    intro hblunt
    rw [isBluntConvexCone_iff_zero_notMem_add_smul] at hblunt
    let P : PointedCone ℝ W := K ⊔ PointedCone.ofSubmodule U
    have hKP : K ≤ P := le_sup_left
    have hUP : U = P.lineal := by
      apply le_antisymm
      · rw [← PointedCone.gc_ofSubmodule_lineal.le_iff_le]
        exact le_sup_right
      · intro x hx
        rw [PointedCone.mem_lineal] at hx
        obtain ⟨k₁, hk₁K, u₁, hu₁U, h1⟩ := Submodule.mem_sup.1 hx.1
        obtain ⟨k₂, hk₂K, u₂, hu₂U, h2⟩ := Submodule.mem_sup.1 hx.2
        have hsum : k₁ + k₂ = -(u₁ + u₂) := by
          have h12 : (k₁ + u₁) + (k₂ + u₂) = x + (-x) := congrArg₂ (· + ·) h1 h2
          rw [add_neg_cancel] at h12
          calc
            k₁ + k₂ = (k₁ + u₁ + (k₂ + u₂)) - (u₁ + u₂) := by abel
            _ = 0 - (u₁ + u₂) := by rw [h12]
            _ = -(u₁ + u₂) := zero_sub _
        have hsumU : k₁ + k₂ ∈ U := by
          rw [hsum]
          exact U.neg_mem (U.add_mem hu₁U hu₂U)
        by_cases hk₁U : k₁ ∈ U
        · rw [← h1]
          exact U.add_mem hk₁U hu₁U
        · by_cases hk₂U : k₂ ∈ U
          · have hnegx : -x ∈ U := by
              rw [← h2]
              exact U.add_mem hk₂U hu₂U
            simpa using U.neg_mem hnegx
          · exfalso
            exact (hblunt.2.1 k₁ ⟨hk₁K, hk₁U⟩ k₂ ⟨hk₂K, hk₂U⟩).2 hsumU
    refine ⟨LinealQuotient P, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, LinealQuotient.mkQ P, ?_, ?_⟩
    · intro x hx
      rw [← map_zero (LinealQuotient.mkQ P), ← linealQuotient_le_iff P 0 x, sub_zero]
      exact hKP hx
    · rw [LinealQuotient.ker_mkQ, hUP]
  tfae_have 3 → 4 := by
    rintro ⟨Y, _, _, _, _, _, ψ, hψ, hU⟩
    refine ⟨(PointedCone.positive ℝ Y).comap ψ, fun x hx => hψ x hx, ?_⟩
    ext x
    rw [hU, LinearMap.mem_ker, PointedCone.mem_lineal, PointedCone.mem_comap,
      PointedCone.mem_comap, PointedCone.mem_positive, PointedCone.mem_positive, map_neg,
      neg_nonneg]
    exact ⟨fun hx0 => ⟨hx0.ge, hx0.le⟩, fun ⟨h1, h2⟩ => le_antisymm h2 h1⟩
  tfae_have 4 → 5 := by
    rintro ⟨P, hKP, rfl⟩
    rw [isFaceOf_iff_exists_minSet inf_le_left]
    refine ⟨P, hKP, ?_⟩
    rw [minSet_cone_eq_inter_lineal hKP]
    rfl
  tfae_have 5 → 2 := by
    intro hface y z hzU hyK hzyK
    have hzK : z ∈ K := by
      have heq : z = y + (z - y) := by abel
      rw [heq]
      exact K.add_mem hyK hzyK
    have hzF : z ∈ K ⊓ PointedCone.ofSubmodule U := ⟨hzK, hzU⟩
    have hyF : y ∈ K ⊓ PointedCone.ofSubmodule U :=
      (isFaceOf_iff_forall_sub_mem inf_le_left).1 hface z hzF y hyK hzyK
    exact hyF.2
  tfae_have 2 → 1 := by
    intro h2
    rw [isBluntConvexCone_iff_zero_notMem_add_smul]
    refine ⟨fun h => h.2 (U.zero_mem), fun x₁ hx₁ x₂ hx₂ => ?_, fun r hr x hx => ?_⟩
    · refine ⟨K.add_mem hx₁.1 hx₂.1, fun hsum => hx₁.2 ?_⟩
      have hdiff : (x₁ + x₂) - x₁ = x₂ := by abel
      exact h2 x₁ (x₁ + x₂) hsum hx₁.1 (hdiff.symm ▸ hx₂.1)
    · refine ⟨K.smul_mem hr.le hx.1, fun hsmul => hx.2 ?_⟩
      have hx' : x = r⁻¹ • (r • x) := by rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
      rw [hx']
      exact U.smul_mem r⁻¹ hsmul
  tfae_finish

/-- Convenience equivalence: `K \ U` is a blunt convex cone iff `U` is a supporting subspace
of `K`. -/
theorem isBluntConvexCone_sdiff_iff_isSupportingSubspace
    (K : PointedCone ℝ W) (U : Submodule ℝ W) :
    IsBluntConvexCone ((K : Set W) \ (U : Set W)) ↔ IsSupportingSubspace K U :=
  (characterization_of_supporting_subspaces K U).out 1 3

/-- Convenience equivalence: `U` is a supporting subspace of `K` iff `U` satisfies the
order-ideal property with respect to `K`. -/
theorem isSupportingSubspace_iff_orderIdeal (K : PointedCone ℝ W) (U : Submodule ℝ W) :
    IsSupportingSubspace K U ↔ ∀ y : W, ∀ z ∈ U, y ∈ K → z - y ∈ K → y ∈ U :=
  (characterization_of_supporting_subspaces K U).out 3 2

/-- Convenience equivalence: `U` is a supporting subspace of `K` iff `U = P.lineal` for some
preorder cone `P ≥ K`. -/
theorem isSupportingSubspace_iff_exists_lineal (K : PointedCone ℝ W) (U : Submodule ℝ W) :
    IsSupportingSubspace K U ↔ ∃ P : PointedCone ℝ W, K ≤ P ∧ U = P.lineal :=
  (characterization_of_supporting_subspaces K U).out 3 4

/-- Convenience equivalence: `U` is a supporting subspace of `K` iff `K ⊓ U` is a face of `K`. -/
theorem isSupportingSubspace_iff_inf_isFaceOf (K : PointedCone ℝ W) (U : Submodule ℝ W) :
    IsSupportingSubspace K U ↔ (K ⊓ PointedCone.ofSubmodule U).IsFaceOf K :=
  (characterization_of_supporting_subspaces K U).out 3 5

/-- The lineality space `K.lineal` is a supporting subspace of `K`. -/
theorem lineal_isSupportingSubspace (K : PointedCone ℝ W) :
    IsSupportingSubspace K K.lineal :=
  (isSupportingSubspace_iff_exists_lineal K K.lineal).2 ⟨K, le_rfl, rfl⟩

/-- The lineality space `K.lineal` is contained in every supporting subspace of `K`. -/
theorem lineal_le_of_isSupportingSubspace {K : PointedCone ℝ W} {U : Submodule ℝ W}
    (hU : IsSupportingSubspace K U) : K.lineal ≤ U := by
  intro x hx
  rw [PointedCone.mem_lineal] at hx
  have h2 := (isSupportingSubspace_iff_orderIdeal K U).1 hU
  exact h2 x 0 U.zero_mem hx.1 (by simpa using hx.2)

/-- Characterization of the lineality space `K.lineal` (`TFAE` of 5 descriptions of a submodule
`S : Submodule ℝ W` agreeing with `K.lineal`). -/
theorem characterization_of_the_lineality (K : PointedCone ℝ W) (S : Submodule ℝ W) :
    List.TFAE
      [ PointedCone.ofSubmodule S = K ⊓ -K,
        (S : Set W) = {x ∈ (K : Set W) | x ∈ K ∧ -x ∈ K},
        PointedCone.ofSubmodule S ≤ K ∧
          ∀ U : Submodule ℝ W, PointedCone.ofSubmodule U ≤ K → U ≤ S,
        IsSupportingSubspace K S ∧
          ∀ U : Submodule ℝ W, IsSupportingSubspace K U → S ≤ U,
        (PointedCone.ofSubmodule S).IsFaceOf K ∧
          ∀ F : PointedCone ℝ W, F.IsFaceOf K → PointedCone.ofSubmodule S ≤ F ] := by
  have hlineal3 : PointedCone.ofSubmodule K.lineal ≤ K ∧
      ∀ U : Submodule ℝ W, PointedCone.ofSubmodule U ≤ K → U ≤ K.lineal :=
    ⟨K.lineal_le, fun _ hUK => PointedCone.gc_ofSubmodule_lineal.le_iff_le.1 hUK⟩
  have hlineal4 : IsSupportingSubspace K K.lineal ∧
      ∀ U : Submodule ℝ W, IsSupportingSubspace K U → K.lineal ≤ U :=
    ⟨lineal_isSupportingSubspace K, fun _ hU => lineal_le_of_isSupportingSubspace hU⟩
  have hlineal5 : (PointedCone.ofSubmodule K.lineal).IsFaceOf K ∧
      ∀ F : PointedCone ℝ W, F.IsFaceOf K → PointedCone.ofSubmodule K.lineal ≤ F :=
    ⟨PointedCone.IsFaceOf.lineal K, fun _ hF => hF.lineal_le⟩
  tfae_have 1 → 2 := by
    intro h1
    rw [← PointedCone.coe_ofSubmodule S, h1]
    ext x
    simp only [Submodule.coe_inf, SetLike.mem_coe]
    exact ⟨fun ⟨hx, hnx⟩ => ⟨hx, hx, hnx⟩, fun ⟨hx, _, hnx⟩ => ⟨hx, hnx⟩⟩
  tfae_have 2 → 3 := by
    intro h2
    have hS : S = K.lineal := by
      ext x
      change x ∈ (S : Set W) ↔ x ∈ K.lineal
      rw [h2, Set.mem_sep_iff, SetLike.mem_coe, PointedCone.mem_lineal]
      exact ⟨fun ⟨_, hx, hnx⟩ => ⟨hx, hnx⟩, fun ⟨hx, hnx⟩ => ⟨hx, hx, hnx⟩⟩
    simpa [hS] using hlineal3
  tfae_have 3 → 4 := by
    rintro ⟨hSK, hmax⟩
    have hS : S = K.lineal :=
      le_antisymm (hlineal3.2 S hSK) (hmax K.lineal hlineal3.1)
    simpa [hS] using hlineal4
  tfae_have 4 → 5 := by
    rintro ⟨hSsup, hmin⟩
    have hS : S = K.lineal :=
      le_antisymm (hmin K.lineal hlineal4.1) (hlineal4.2 S hSsup)
    simpa [hS] using hlineal5
  tfae_have 5 → 1 := by
    rintro ⟨hSface, hmin⟩
    have hS : PointedCone.ofSubmodule S = PointedCone.ofSubmodule K.lineal :=
      le_antisymm (hmin (PointedCone.ofSubmodule K.lineal) hlineal5.1) (hlineal5.2 _ hSface)
    simpa [PointedCone.ofSubmodule_lineal] using hS
  tfae_finish

/-- Lattice-infimum formulation: `K.lineal` is the infimum of all supporting subspaces of `K`. -/
theorem lineal_eq_sInf_supportingSubspaces (K : PointedCone ℝ W) :
    K.lineal = sInf {U : Submodule ℝ W | IsSupportingSubspace K U} :=
  le_antisymm (le_sInf fun _ hU => lineal_le_of_isSupportingSubspace hU)
    (sInf_le (lineal_isSupportingSubspace K))

/-- Lattice-infimum formulation: `K.lineal` is the infimum of all faces of `K`. -/
theorem ofSubmodule_lineal_eq_sInf_faces (K : PointedCone ℝ W) :
    PointedCone.ofSubmodule K.lineal = sInf {F : PointedCone ℝ W | F.IsFaceOf K} :=
  le_antisymm (le_sInf fun _ hF => hF.lineal_le)
    (sInf_le (PointedCone.IsFaceOf.lineal K))

end FacesAndSupportingSubspaces

section NonVacuityWitness

/-- The nonnegative orthant in `ℝ³`. -/
def orthantCone : PointedCone ℝ (Fin 3 → ℝ) :=
  PointedCone.positive ℝ (Fin 3 → ℝ)

/-- The `xy`-plane `ker (proj 2)` in `ℝ³`, a 2-dimensional supporting subspace of
`orthantCone`. -/
def xyPlaneSubspace : Submodule ℝ (Fin 3 → ℝ) :=
  LinearMap.ker (LinearMap.proj (2 : Fin 3))

/-- The 2-dimensional coordinate face `orthantCone ⊓ xyPlaneSubspace` in `ℝ³`. -/
def xyOrthantFace : PointedCone ℝ (Fin 3 → ℝ) :=
  orthantCone ⊓ PointedCone.ofSubmodule xyPlaneSubspace

/-- Membership characterization for `orthantCone`. -/
theorem mem_orthantCone_iff (x : Fin 3 → ℝ) :
    x ∈ orthantCone ↔ ∀ i : Fin 3, 0 ≤ x i :=
  (PointedCone.mem_positive (R := ℝ) (E := Fin 3 → ℝ)).trans Pi.le_def

/-- `xyPlaneSubspace` is a supporting subspace of `orthantCone`. -/
theorem xyPlaneSubspace_isSupportingSubspace :
    IsSupportingSubspace orthantCone xyPlaneSubspace := by
  refine ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    LinearMap.proj (2 : Fin 3), fun x hx => ?_, rfl⟩
  exact (mem_orthantCone_iff x).1 hx 2

/-- `xyOrthantFace` is a kernel face and a `PointedCone.IsFaceOf` of `orthantCone`,
and `orthantCone \ xyPlaneSubspace` is a blunt convex cone. -/
theorem xyOrthantFace_witness :
    xyOrthantFace.IsFaceOf orthantCone ∧
      IsConeFaceByKernel orthantCone xyOrthantFace ∧
      IsBluntConvexCone ((orthantCone : Set (Fin 3 → ℝ)) \ (xyPlaneSubspace : Set (Fin 3 → ℝ))) ∧
      (orthantCone : ConvexCone ℝ (Fin 3 → ℝ)).Salient ∧
      orthantCone.lineal = ⊥ := by
  have hface_ker : IsConeFaceByKernel orthantCone xyOrthantFace :=
    ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      LinearMap.proj (2 : Fin 3), fun x hx => (mem_orthantCone_iff x).1 hx 2, rfl⟩
  have hface : xyOrthantFace.IsFaceOf orthantCone :=
    (isFaceOf_iff_isConeFaceByKernel inf_le_left).2 hface_ker
  have hblunt :
      IsBluntConvexCone ((orthantCone : Set (Fin 3 → ℝ)) \ (xyPlaneSubspace : Set (Fin 3 → ℝ))) :=
    (isBluntConvexCone_sdiff_iff_isSupportingSubspace orthantCone xyPlaneSubspace).2
      xyPlaneSubspace_isSupportingSubspace
  have hsal : (orthantCone : ConvexCone ℝ (Fin 3 → ℝ)).Salient := by
    intro x hx hne hnx
    rw [PointedCone.mem_toConvexCone, mem_orthantCone_iff] at hx hnx
    apply hne
    ext i
    exact le_antisymm (neg_nonneg.mp (hnx i)) (hx i)
  have hlin : orthantCone.lineal = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [PointedCone.mem_lineal, mem_orthantCone_iff, mem_orthantCone_iff] at hx
    ext i
    exact le_antisymm (neg_nonneg.mp (hx.2 i)) (hx.1 i)
  exact ⟨hface, hface_ker, hblunt, hsal, hlin⟩

/-- Non-degeneracy of the `ℝ³` witness: `xyOrthantFace` contains the linearly independent pair
`Pi.single 0 1` and `Pi.single 1 1`, while `Pi.single 2 1 ∈ orthantCone \ xyOrthantFace`. -/
theorem xyOrthantFace_nontrivial :
    (Pi.single (0 : Fin 3) (1 : ℝ) ∈ xyOrthantFace) ∧
      (Pi.single (1 : Fin 3) (1 : ℝ) ∈ xyOrthantFace) ∧
      (Pi.single (2 : Fin 3) (1 : ℝ) ∈ orthantCone) ∧
      (Pi.single (2 : Fin 3) (1 : ℝ) ∉ xyOrthantFace) := by
  refine ⟨⟨(mem_orthantCone_iff _).2 fun i => ?_, ?_⟩,
    ⟨(mem_orthantCone_iff _).2 fun i => ?_, ?_⟩,
    (mem_orthantCone_iff _).2 fun i => ?_, fun h => ?_⟩
  · fin_cases i <;> simp
  · simp [xyPlaneSubspace]
  · fin_cases i <;> simp
  · simp [xyPlaneSubspace]
  · fin_cases i <;> simp
  · have h2 : Pi.single (2 : Fin 3) (1 : ℝ) ∈ xyPlaneSubspace := h.2
    rw [xyPlaneSubspace, LinearMap.mem_ker, LinearMap.proj_apply, Pi.single_eq_same] at h2
    exact one_ne_zero h2

/-- A non-salient half-space cone in `ℝ³` whose lineality is the 2-dimensional `xy`-plane,
witnessing nontriviality of `LinealQuotient` and `preorders_are_characterized_by_oriented_maps`. -/
def halfSpaceCone : PointedCone ℝ (Fin 3 → ℝ) :=
  (PointedCone.positive ℝ ℝ).comap (LinearMap.proj (2 : Fin 3))

/-- The lineality of `halfSpaceCone` is `xyPlaneSubspace`, and `LinealQuotient halfSpaceCone`
induces the half-space preorder. -/
theorem halfSpaceCone_witness :
    halfSpaceCone.lineal = xyPlaneSubspace ∧
      halfSpaceCone =
        (PointedCone.positive ℝ (LinealQuotient halfSpaceCone)).comap
          (LinealQuotient.mkQ halfSpaceCone) ∧
      Pi.single (0 : Fin 3) (1 : ℝ) ∈ halfSpaceCone.lineal ∧
      Pi.single (1 : Fin 3) (1 : ℝ) ∈ halfSpaceCone.lineal ∧
      Pi.single (2 : Fin 3) (1 : ℝ) ∉ halfSpaceCone.lineal := by
  have hlin : halfSpaceCone.lineal = xyPlaneSubspace := by
    ext x
    rw [PointedCone.mem_lineal, xyPlaneSubspace, LinearMap.mem_ker, LinearMap.proj_apply]
    change (0 ≤ x 2 ∧ 0 ≤ -x 2) ↔ x 2 = 0
    constructor
    · rintro ⟨h1, h2⟩
      exact le_antisymm (neg_nonneg.mp h2) h1
    · intro hx
      simp [hx]
  refine ⟨hlin, (preorders_are_characterized_by_oriented_maps halfSpaceCone).2, ?_, ?_, ?_⟩
  · simp [hlin, xyPlaneSubspace]
  · simp [hlin, xyPlaneSubspace]
  · simp [hlin, xyPlaneSubspace]

end NonVacuityWitness

end Papers.arxiv_2609_05775
