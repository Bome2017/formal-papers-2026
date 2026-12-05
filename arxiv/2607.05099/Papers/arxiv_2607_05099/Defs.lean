module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong-Jun Ge and Zixiang Xu,
   "The sharp asymptotic density of zero-sum-free spherical sets", arXiv:2607.05099 (v2),
   https://arxiv.org/abs/2607.05099v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Geometry.Convex.OrthogonalGroup
public import PaperLib.Geometry.Sphere.CapMeasure
public import PaperLib.Geometry.Sphere.LinearIsometry

/-!
# Zero-Sum-Free Spherical Sets, Extremal Density, and Hemisphere Lower Bound

Foundational definitions, geometric characterizations, and the open-hemisphere lower bound for
Hong-Jun Ge and Zixiang Xu, *The sharp asymptotic density of zero-sum-free spherical sets*
(`arXiv:2607.05099v2`):

1. **Zero-sum-free subsets and spherical sets**:
   `IsZeroSumFree` for subsets avoiding solutions to `x + y + z = 0`, `IsZeroSumFreeSphere` for
   subsets of the unit sphere `Metric.sphere (0 : E) 1`, invariance under subsets and injective
   additive/linear/isometric maps (`AddMonoidHom`, `AddEquiv`, `LinearMap`, `LinearIsometry`,
   `LinearIsometryEquiv`, `LinearIsometry.unitSphereMap`, `LinearIsometryEquiv.unitSphereEquiv`,
   `LinearIsometryEquiv.sphereEquiv 1`, and `Convex.toHomeomorphSphere`), and the centered regular
   triangle characterization `x + y + z = 0 ↔ ⟪x, y⟫ = -1 / 2 ∧ ⟪y, z⟫ = -1 / 2 ∧ ⟪z, x⟫ = -1 / 2`
   on unit spheres of real inner product spaces.
2. **Extremal spherical zero-sum-free density and open hemisphere lower bound**:
   `maxZeroSumFreeSphereDensity d` ($m_d$) defined as the supremum of normalized uniform sphere
   measures `(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real A` over
   measurable zero-sum-free subsets $A \subseteq \mathbb{S}^{d-1}$, together with zero-sum-free
   certification and exact measure `1 / 2` of open hemispheres `Metric.openHemisphere u`, yielding
   `1 / 2 ≤ maxZeroSumFreeSphereDensity d` for all `d ≥ 2`.

## Main declarations

* `Papers.arxiv_2607_05099.IsZeroSumFree`, `Papers.arxiv_2607_05099.isZeroSumFree_def`,
  `Papers.arxiv_2607_05099.isZeroSumFree_iff`, `Papers.arxiv_2607_05099.IsZeroSumFree.mono`,
  `Papers.arxiv_2607_05099.isZeroSumFree_empty`: zero-sum-free subsets of an additive carrier
  with zero, together with preimage and image invariance under injective homomorphisms and linear
  isometries.
* `Papers.arxiv_2607_05099.IsZeroSumFreeSphere`,
  `Papers.arxiv_2607_05099.isZeroSumFreeSphere_def`,
  `Papers.arxiv_2607_05099.isZeroSumFreeSphere_iff`,
  `Papers.arxiv_2607_05099.isZeroSumFree_image_coe_sphere`,
  `Papers.arxiv_2607_05099.add_eq_zero_iff_inner_eq_neg_one_half`,
  `Papers.arxiv_2607_05099.isZeroSumFreeSphere_iff_forall_inner_ne_neg_one_half`: zero-sum-free
  subsets of the unit sphere, isometric sphere-map invariance, and the centered regular triangle
  characterization.
* `Papers.arxiv_2607_05099.maxZeroSumFreeSphereDensity`,
  `Papers.arxiv_2607_05099.le_maxZeroSumFreeSphereDensity`,
  `Papers.arxiv_2607_05099.maxZeroSumFreeSphereDensity_le_iff`,
  `Papers.arxiv_2607_05099.isZeroSumFreeSphere_openHemisphere`,
  `Papers.arxiv_2607_05099.uniformSphereMeasure_real_openHemisphere`,
  `Papers.arxiv_2607_05099.one_half_le_maxZeroSumFreeSphereDensity`: extremal density $m_d$ on
  $\mathbb{S}^{d-1}$ and the open-hemisphere lower bound $m_d \ge 1 / 2$ for $d \ge 2$.

## Source correspondence

* `v2v2.tex` (`arXiv:2607.05099v2`):
  - Section 1 (Zero-sum-free sets, $m_d$, open hemispheres $A_{\boldsymbol{u}}$, and centered
    regular triangles): `IsZeroSumFree`, `IsZeroSumFreeSphere`,
    `add_eq_zero_iff_inner_eq_neg_one_half`, `maxZeroSumFreeSphereDensity`,
    `isZeroSumFreeSphere_openHemisphere`, `uniformSphereMeasure_real_openHemisphere`,
    `one_half_le_maxZeroSumFreeSphereDensity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_05099

open MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Pointwise

/-! ### 1. Zero-Sum-Free Subsets in General Additive Carriers -/

section AddZero

variable {E : Type*} [Add E] [Zero E]

/-- A subset `S : Set E` is zero-sum-free if no three (not necessarily distinct) elements
`x, y, z ∈ S` satisfy `x + y + z = 0`. -/
def IsZeroSumFree (S : Set E) : Prop :=
  ∀ ⦃x : E⦄, x ∈ S → ∀ ⦃y : E⦄, y ∈ S → ∀ ⦃z : E⦄, z ∈ S → x + y + z ≠ 0

/-- Definitional unfolding of `IsZeroSumFree`. -/
theorem isZeroSumFree_def (S : Set E) :
    IsZeroSumFree S =
      (∀ ⦃x : E⦄, x ∈ S → ∀ ⦃y : E⦄, y ∈ S → ∀ ⦃z : E⦄, z ∈ S → x + y + z ≠ 0) := by
  rfl

/-- Logical characterization of `IsZeroSumFree`. -/
@[grind =]
theorem isZeroSumFree_iff {S : Set E} :
    IsZeroSumFree S ↔
      ∀ ⦃x : E⦄, x ∈ S → ∀ ⦃y : E⦄, y ∈ S → ∀ ⦃z : E⦄, z ∈ S → x + y + z ≠ 0 :=
  Iff.rfl

/-- Zero-sum-freeness is hereditary under passing to subsets. -/
theorem IsZeroSumFree.mono {S T : Set E} (hT : IsZeroSumFree T) (hST : S ⊆ T) :
    IsZeroSumFree S :=
  fun _ hx _ hy _ hz ↦ hT (hST hx) (hST hy) (hST hz)

/-- The empty set is vacuously zero-sum-free. -/
@[simp]
theorem isZeroSumFree_empty : IsZeroSumFree (∅ : Set E) :=
  fun _ hx ↦ False.elim hx

end AddZero

section AddMonoidHom

variable {E F : Type*} [AddZeroClass E] [AddZeroClass F]

/-- Preimages of zero-sum-free sets under arbitrary `AddMonoidHom`s are zero-sum-free: if
`x + y + z = 0` in `E`, then `f x + f y + f z = f (x + y + z) = 0` in `F`. -/
theorem IsZeroSumFree.preimage_addMonoidHom {T : Set F} (hT : IsZeroSumFree T) (f : E →+ F) :
    IsZeroSumFree (f ⁻¹' T) := by
  intro x hx y hy z hz hsum
  apply hT hx hy hz
  calc f x + f y + f z
      = f (x + y + z) := by rw [map_add, map_add]
    _ = 0 := by rw [hsum, map_zero]

/-- Images of zero-sum-free sets under injective `AddMonoidHom`s are zero-sum-free. -/
theorem IsZeroSumFree.image_addMonoidHom {S : Set E} (hS : IsZeroSumFree S) {f : E →+ F}
    (hf : Function.Injective f) : IsZeroSumFree (f '' S) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ hsum
  apply hS hx hy hz
  apply hf
  rw [map_add, map_add, hsum, map_zero]

/-- An injective `AddMonoidHom` preserves and reflects `IsZeroSumFree` on images. -/
theorem isZeroSumFree_image_addMonoidHom_iff {S : Set E} {f : E →+ F}
    (hf : Function.Injective f) :
    IsZeroSumFree (f '' S) ↔ IsZeroSumFree S :=
  ⟨fun h ↦ (h.preimage_addMonoidHom f).mono (subset_preimage_image f S),
    fun h ↦ h.image_addMonoidHom hf⟩

/-- Additive equivalences preserve and reflect `IsZeroSumFree` on preimages. -/
@[simp]
theorem isZeroSumFree_preimage_addEquiv_iff (e : E ≃+ F) {T : Set F} :
    IsZeroSumFree (e ⁻¹' T) ↔ IsZeroSumFree T :=
  ⟨fun h ↦ by simpa [preimage_preimage] using h.preimage_addMonoidHom e.symm.toAddMonoidHom,
    fun h ↦ h.preimage_addMonoidHom e.toAddMonoidHom⟩

/-- Additive equivalences preserve and reflect `IsZeroSumFree` on images. -/
@[simp]
theorem isZeroSumFree_image_addEquiv_iff (e : E ≃+ F) {S : Set E} :
    IsZeroSumFree (e '' S) ↔ IsZeroSumFree S := by
  simpa using isZeroSumFree_image_addMonoidHom_iff (S := S) (f := e.toAddMonoidHom) e.injective

end AddMonoidHom

section Neg

variable {E : Type*} [SubtractionCommMonoid E]

/-- Pointwise negation preserves and reflects `IsZeroSumFree`. -/
@[simp]
theorem isZeroSumFree_neg_iff {S : Set E} : IsZeroSumFree (-S) ↔ IsZeroSumFree S :=
  isZeroSumFree_preimage_addEquiv_iff (AddEquiv.neg E)

end Neg

section LinearMap

variable {R E F : Type*} [Semiring R] [AddCommMonoid E] [AddCommMonoid F]
  [Module R E] [Module R F]

/-- Preimages of zero-sum-free sets under linear maps are zero-sum-free. -/
theorem IsZeroSumFree.preimage_linearMap {T : Set F} (hT : IsZeroSumFree T) (f : E →ₗ[R] F) :
    IsZeroSumFree (f ⁻¹' T) :=
  hT.preimage_addMonoidHom f.toAddMonoidHom

/-- Images of zero-sum-free sets under injective linear maps are zero-sum-free. -/
theorem IsZeroSumFree.image_linearMap {S : Set E} (hS : IsZeroSumFree S) {f : E →ₗ[R] F}
    (hf : Function.Injective f) : IsZeroSumFree (f '' S) := by
  simpa using hS.image_addMonoidHom (f := f.toAddMonoidHom) hf

/-- An injective linear map preserves and reflects `IsZeroSumFree` on images. -/
theorem isZeroSumFree_image_linearMap_iff {S : Set E} {f : E →ₗ[R] F}
    (hf : Function.Injective f) :
    IsZeroSumFree (f '' S) ↔ IsZeroSumFree S := by
  simpa using isZeroSumFree_image_addMonoidHom_iff (S := S) (f := f.toAddMonoidHom) hf

end LinearMap

section LinearIsometry

variable {R E F : Type*} [Semiring R]

/-- Preimages of zero-sum-free sets under linear isometries are zero-sum-free. -/
theorem IsZeroSumFree.preimage_linearIsometry [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] [Module R E] [Module R F] {T : Set F} (hT : IsZeroSumFree T)
    (f : E →ₗᵢ[R] F) : IsZeroSumFree (f ⁻¹' T) :=
  hT.preimage_linearMap f.toLinearMap

/-- Images of zero-sum-free sets under linear isometries from a normed space are zero-sum-free. -/
theorem IsZeroSumFree.image_linearIsometry [NormedAddCommGroup E] [SeminormedAddCommGroup F]
    [Module R E] [Module R F] {S : Set E} (hS : IsZeroSumFree S) (f : E →ₗᵢ[R] F) :
    IsZeroSumFree (f '' S) :=
  hS.image_linearMap f.injective

/-- Linear isometries from a normed space preserve and reflect `IsZeroSumFree` on images. -/
@[simp]
theorem isZeroSumFree_image_linearIsometry_iff [NormedAddCommGroup E] [SeminormedAddCommGroup F]
    [Module R E] [Module R F] (f : E →ₗᵢ[R] F) {S : Set E} :
    IsZeroSumFree (f '' S) ↔ IsZeroSumFree S :=
  isZeroSumFree_image_linearMap_iff f.injective

/-- Linear isometric equivalences preserve and reflect `IsZeroSumFree` on preimages. -/
@[simp]
theorem isZeroSumFree_preimage_linearIsometryEquiv_iff [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] [Module R E] [Module R F] (e : E ≃ₗᵢ[R] F) {T : Set F} :
    IsZeroSumFree (e ⁻¹' T) ↔ IsZeroSumFree T :=
  isZeroSumFree_preimage_addEquiv_iff e.toLinearEquiv.toAddEquiv

/-- Linear isometric equivalences preserve and reflect `IsZeroSumFree` on images. -/
@[simp]
theorem isZeroSumFree_image_linearIsometryEquiv_iff [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] [Module R E] [Module R F] (e : E ≃ₗᵢ[R] F) {S : Set E} :
    IsZeroSumFree (e '' S) ↔ IsZeroSumFree S :=
  isZeroSumFree_image_addEquiv_iff e.toLinearEquiv.toAddEquiv

end LinearIsometry

/-! ### 2. Zero-Sum-Free Spherical Sets, Triangle Characterization, and Extremal Density $m_d$ -/

section SeminormedSphere

variable {E : Type*} [SeminormedAddCommGroup E]

/-- A subset `A` of the unit sphere `Metric.sphere (0 : E) 1` is zero-sum-free if no three points
`x, y, z ∈ A` satisfy `(x : E) + (y : E) + (z : E) = 0` in the ambient space `E`. -/
def IsZeroSumFreeSphere (A : Set (sphere (0 : E) 1)) : Prop :=
  ∀ ⦃x : sphere (0 : E) 1⦄, x ∈ A → ∀ ⦃y : sphere (0 : E) 1⦄, y ∈ A →
    ∀ ⦃z : sphere (0 : E) 1⦄, z ∈ A → (x : E) + (y : E) + (z : E) ≠ 0

/-- Definitional unfolding of `IsZeroSumFreeSphere`. -/
theorem isZeroSumFreeSphere_def (A : Set (sphere (0 : E) 1)) :
    IsZeroSumFreeSphere A =
      (∀ ⦃x : sphere (0 : E) 1⦄, x ∈ A → ∀ ⦃y : sphere (0 : E) 1⦄, y ∈ A →
        ∀ ⦃z : sphere (0 : E) 1⦄, z ∈ A → (x : E) + (y : E) + (z : E) ≠ 0) := by
  rfl

/-- Logical characterization of `IsZeroSumFreeSphere`. -/
@[grind =]
theorem isZeroSumFreeSphere_iff {A : Set (sphere (0 : E) 1)} :
    IsZeroSumFreeSphere A ↔
      ∀ ⦃x : sphere (0 : E) 1⦄, x ∈ A → ∀ ⦃y : sphere (0 : E) 1⦄, y ∈ A →
        ∀ ⦃z : sphere (0 : E) 1⦄, z ∈ A → (x : E) + (y : E) + (z : E) ≠ 0 :=
  Iff.rfl

/-- Coercing a subset `A` of the unit sphere into the ambient space preserves and reflects
zero-sum-freeness. -/
@[simp, grind =]
theorem isZeroSumFree_image_coe_sphere {A : Set (sphere (0 : E) 1)} :
    IsZeroSumFree (((↑) : sphere (0 : E) 1 → E) '' A) ↔ IsZeroSumFreeSphere A := by
  constructor
  · intro h x hx y hy z hz
    exact h (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) (mem_image_of_mem _ hz)
  · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    exact h hx hy hz

/-- Intersecting any ambient zero-sum-free subset `S : Set E` with the unit sphere yields a
zero-sum-free spherical set. -/
theorem IsZeroSumFree.preimage_coe_sphere {S : Set E} (hS : IsZeroSumFree S) :
    IsZeroSumFreeSphere (((↑) : sphere (0 : E) 1 → E) ⁻¹' S) :=
  fun _ hx _ hy _ hz ↦ hS hx hy hz

/-- `IsZeroSumFreeSphere` is hereditary under subsets. -/
theorem IsZeroSumFreeSphere.mono {A B : Set (sphere (0 : E) 1)} (hB : IsZeroSumFreeSphere B)
    (hAB : A ⊆ B) : IsZeroSumFreeSphere A :=
  fun _ hx _ hy _ hz ↦ hB (hAB hx) (hAB hy) (hAB hz)

/-- The empty subset of the unit sphere is zero-sum-free. -/
@[simp]
theorem isZeroSumFreeSphere_empty : IsZeroSumFreeSphere (∅ : Set (sphere (0 : E) 1)) :=
  fun _ hx ↦ False.elim hx

/-- Antipodal negation on `sphere (0 : E) 1` preserves and reflects `IsZeroSumFreeSphere`. -/
@[simp]
theorem isZeroSumFreeSphere_neg_iff {A : Set (sphere (0 : E) 1)} :
    IsZeroSumFreeSphere (-A) ↔ IsZeroSumFreeSphere A := by
  have forward : ∀ B : Set (sphere (0 : E) 1),
      IsZeroSumFreeSphere B → IsZeroSumFreeSphere (-B) := by
    intro B hB x hx y hy z hz hsum
    apply hB (mem_neg.mp hx) (mem_neg.mp hy) (mem_neg.mp hz)
    simp only [coe_neg_sphere]
    calc -(x : E) + -(y : E) + -(z : E)
        = -((x : E) + (y : E) + (z : E)) := by abel
      _ = 0 := by rw [hsum, neg_zero]
  exact ⟨fun h ↦ neg_neg A ▸ forward (-A) h, forward A⟩

end SeminormedSphere

section SphereIsometries

variable {R E F : Type*} [Semiring R]

/-- Preimages of zero-sum-free spherical sets under `LinearIsometry.unitSphereMap` remain
zero-sum-free. -/
theorem IsZeroSumFreeSphere.preimage_unitSphereMap [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] [Module R E] [Module R F] {B : Set (sphere (0 : F) 1)}
    (hB : IsZeroSumFreeSphere B) (f : E →ₗᵢ[R] F) :
    IsZeroSumFreeSphere (f.unitSphereMap ⁻¹' B) := by
  intro x hx y hy z hz hsum
  apply hB hx hy hz
  simp only [LinearIsometry.coe_unitSphereMap_apply]
  calc f x + f y + f z
      = f ((x : E) + (y : E) + (z : E)) := by rw [map_add, map_add]
    _ = 0 := by rw [hsum, map_zero]

/-- Images of zero-sum-free spherical sets under `LinearIsometry.unitSphereMap` from a normed space
are zero-sum-free. -/
theorem IsZeroSumFreeSphere.image_unitSphereMap [NormedAddCommGroup E]
    [SeminormedAddCommGroup F] [Module R E] [Module R F] {A : Set (sphere (0 : E) 1)}
    (hA : IsZeroSumFreeSphere A) (f : E →ₗᵢ[R] F) :
    IsZeroSumFreeSphere (f.unitSphereMap '' A) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ hsum
  apply hA hx hy hz
  apply f.injective
  simpa [LinearIsometry.coe_unitSphereMap_apply, map_add] using hsum

/-- `LinearIsometry.unitSphereMap` from a normed space preserves and reflects
`IsZeroSumFreeSphere` on images. -/
@[simp]
theorem isZeroSumFreeSphere_image_unitSphereMap_iff [NormedAddCommGroup E]
    [SeminormedAddCommGroup F] [Module R E] [Module R F] (f : E →ₗᵢ[R] F)
    {A : Set (sphere (0 : E) 1)} :
    IsZeroSumFreeSphere (f.unitSphereMap '' A) ↔ IsZeroSumFreeSphere A :=
  ⟨fun h ↦ (h.preimage_unitSphereMap f).mono (subset_preimage_image f.unitSphereMap A),
    fun h ↦ h.image_unitSphereMap f⟩

/-- `LinearIsometryEquiv.unitSphereEquiv` preserves and reflects `IsZeroSumFreeSphere` on
preimages. -/
@[simp]
theorem isZeroSumFreeSphere_preimage_unitSphereEquiv_iff [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] [Module R E] [Module R F] (e : E ≃ₗᵢ[R] F)
    {B : Set (sphere (0 : F) 1)} :
    IsZeroSumFreeSphere (e.unitSphereEquiv ⁻¹' B) ↔ IsZeroSumFreeSphere B := by
  have heq : (e.unitSphereEquiv : sphere (0 : E) 1 → sphere (0 : F) 1) =
      e.toLinearIsometry.unitSphereMap := funext fun x ↦ Subtype.ext (by simp)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' : IsZeroSumFreeSphere
        (e.symm.toLinearIsometry.unitSphereMap ⁻¹' (e.unitSphereEquiv ⁻¹' B)) :=
      h.preimage_unitSphereMap e.symm.toLinearIsometry
    convert h' using 1
    ext y
    simp only [mem_preimage]
    have hy : e.unitSphereEquiv (e.symm.toLinearIsometry.unitSphereMap y) = y :=
      Subtype.ext (by simp)
    rw [hy]
  · rw [heq]
    exact h.preimage_unitSphereMap e.toLinearIsometry

/-- `LinearIsometryEquiv.unitSphereEquiv` preserves and reflects `IsZeroSumFreeSphere` on
images. -/
@[simp]
theorem isZeroSumFreeSphere_image_unitSphereEquiv_iff [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] [Module R E] [Module R F] (e : E ≃ₗᵢ[R] F)
    {A : Set (sphere (0 : E) 1)} :
    IsZeroSumFreeSphere (e.unitSphereEquiv '' A) ↔ IsZeroSumFreeSphere A := by
  rw [Equiv.image_eq_preimage_symm, LinearIsometryEquiv.unitSphereEquiv_symm,
    isZeroSumFreeSphere_preimage_unitSphereEquiv_iff]

/-- `LinearIsometryEquiv.sphereEquiv 1` preserves and reflects `IsZeroSumFreeSphere` on
preimages. -/
theorem isZeroSumFreeSphere_preimage_sphereEquiv_one_iff [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] [Module R E] [Module R F] (e : E ≃ₗᵢ[R] F)
    {B : Set (sphere (0 : F) 1)} :
    IsZeroSumFreeSphere (e.sphereEquiv 1 ⁻¹' B) ↔ IsZeroSumFreeSphere B := by
  simp

/-- `LinearIsometryEquiv.sphereEquiv 1` preserves and reflects `IsZeroSumFreeSphere` on
images. -/
theorem isZeroSumFreeSphere_image_sphereEquiv_one_iff [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] [Module R E] [Module R F] (e : E ≃ₗᵢ[R] F)
    {A : Set (sphere (0 : E) 1)} :
    IsZeroSumFreeSphere (e.sphereEquiv 1 '' A) ↔ IsZeroSumFreeSphere A := by
  simp

/-- `Convex.toHomeomorphSphere` preserves and reflects `IsZeroSumFreeSphere` on preimages. -/
@[simp]
theorem isZeroSumFreeSphere_preimage_toHomeomorphSphere_iff [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : E ≃ₗᵢ[ℝ] E) {A : Set (sphere (0 : E) 1)} :
    IsZeroSumFreeSphere (Convex.toHomeomorphSphere g ⁻¹' A) ↔ IsZeroSumFreeSphere A := by
  have heq : (Convex.toHomeomorphSphere g : sphere (0 : E) 1 → sphere (0 : E) 1) =
      g.unitSphereEquiv := funext fun u ↦ Subtype.ext (by simp)
  rw [heq, isZeroSumFreeSphere_preimage_unitSphereEquiv_iff]

/-- `Convex.toHomeomorphSphere` preserves and reflects `IsZeroSumFreeSphere` on images. -/
@[simp]
theorem isZeroSumFreeSphere_image_toHomeomorphSphere_iff [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : E ≃ₗᵢ[ℝ] E) {A : Set (sphere (0 : E) 1)} :
    IsZeroSumFreeSphere (Convex.toHomeomorphSphere g '' A) ↔ IsZeroSumFreeSphere A := by
  have heq : (Convex.toHomeomorphSphere g : sphere (0 : E) 1 → sphere (0 : E) 1) =
      g.unitSphereEquiv := funext fun u ↦ Subtype.ext (by simp)
  rw [heq, isZeroSumFreeSphere_image_unitSphereEquiv_iff]

end SphereIsometries

section InnerProductSphere

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma inner_eq_neg_one_half_of_add_eq_zero (x y z : sphere (0 : V) 1)
    (h : (x : V) + (y : V) + (z : V) = 0) : ⟪(x : V), (y : V)⟫_ℝ = -1 / 2 := by
  have hxy : (x : V) + (y : V) = -(z : V) := eq_neg_of_add_eq_zero_left h
  have hsq : ‖(x : V) + (y : V)‖ ^ 2 = 1 := by
    rw [hxy, norm_neg, norm_eq_of_mem_sphere z, one_pow]
  rw [norm_add_sq_real, norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y] at hsq
  linarith

/-- **Centered regular triangle characterization of spherical zero-sum triples**: three unit
vectors `x, y, z` in a real inner product space satisfy `x + y + z = 0` if and only if all three
pairwise inner products equal `-1 / 2`. -/
theorem add_eq_zero_iff_inner_eq_neg_one_half {x y z : sphere (0 : V) 1} :
    (x : V) + (y : V) + (z : V) = 0 ↔
      ⟪(x : V), (y : V)⟫_ℝ = -1 / 2 ∧
        ⟪(y : V), (z : V)⟫_ℝ = -1 / 2 ∧
        ⟪(z : V), (x : V)⟫_ℝ = -1 / 2 := by
  refine ⟨fun h ↦ ⟨inner_eq_neg_one_half_of_add_eq_zero x y z h,
    inner_eq_neg_one_half_of_add_eq_zero y z x
      ((by abel : (y : V) + (z : V) + (x : V) = (x : V) + (y : V) + (z : V)).trans h),
    inner_eq_neg_one_half_of_add_eq_zero z x y
      ((by abel : (z : V) + (x : V) + (y : V) = (x : V) + (y : V) + (z : V)).trans h)⟩, ?_⟩
  rintro ⟨hxy, hyz, hzx⟩
  have hxx : ⟪(x : V), (x : V)⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow]
  have hyy : ⟪(y : V), (y : V)⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere y, one_pow]
  have hzz : ⟪(z : V), (z : V)⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere z, one_pow]
  have hyx : ⟪(y : V), (x : V)⟫_ℝ = -1 / 2 := by rw [real_inner_comm, hxy]
  have hzy : ⟪(z : V), (y : V)⟫_ℝ = -1 / 2 := by rw [real_inner_comm, hyz]
  have hxz : ⟪(x : V), (z : V)⟫_ℝ = -1 / 2 := by rw [real_inner_comm, hzx]
  have hnorm : ⟪(x : V) + (y : V) + (z : V), (x : V) + (y : V) + (z : V)⟫_ℝ = 0 := by
    simp only [inner_add_left, inner_add_right, hxx, hyy, hzz, hxy, hyz, hzx, hyx, hzy, hxz]
    norm_num
  exact inner_self_eq_zero.mp hnorm

/-- A subset `A` of the unit sphere in a real inner product space is zero-sum-free if and only if
no three points in `A` have all pairwise inner products equal to `-1 / 2`. -/
theorem isZeroSumFreeSphere_iff_forall_inner_ne_neg_one_half {A : Set (sphere (0 : V) 1)} :
    IsZeroSumFreeSphere A ↔
      ∀ ⦃x : sphere (0 : V) 1⦄, x ∈ A → ∀ ⦃y : sphere (0 : V) 1⦄, y ∈ A →
        ∀ ⦃z : sphere (0 : V) 1⦄, z ∈ A →
          ¬ (⟪(x : V), (y : V)⟫_ℝ = -1 / 2 ∧
              ⟪(y : V), (z : V)⟫_ℝ = -1 / 2 ∧
              ⟪(z : V), (x : V)⟫_ℝ = -1 / 2) := by
  simp only [isZeroSumFreeSphere_iff, ne_eq, add_eq_zero_iff_inner_eq_neg_one_half]

/-- Every open hemisphere `Metric.openHemisphere u` in a real inner product space is
zero-sum-free: if `⟪x, u⟫ > 0`, `⟪y, u⟫ > 0`, and `⟪z, u⟫ > 0`, then `⟪x + y + z, u⟫ > 0`. -/
theorem isZeroSumFreeSphere_openHemisphere (u : V) :
    IsZeroSumFreeSphere (openHemisphere u) := by
  intro x hx y hy z hz hsum
  rw [mem_openHemisphere] at hx hy hz
  have h0 : ⟪(x : V) + (y : V) + (z : V), u⟫_ℝ = 0 := by rw [hsum, inner_zero_left]
  rw [inner_add_left, inner_add_left] at h0
  linarith

end InnerProductSphere

section MaxDensity

/-- The extremal zero-sum-free spherical density $m_d$ in `EuclideanSpace ℝ (Fin d)`: the supremum
of `(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real A` over all
measurable zero-sum-free subsets `A` of `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1`. -/
noncomputable def maxZeroSumFreeSphereDensity (d : ℕ) : ℝ :=
  sSup { (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real A |
    (A : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (_ : MeasurableSet A) (_ : IsZeroSumFreeSphere A) }

/-- Definitional unfolding of `maxZeroSumFreeSphereDensity`. -/
theorem maxZeroSumFreeSphereDensity_def (d : ℕ) :
    maxZeroSumFreeSphereDensity d =
      sSup { (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real A |
        (A : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
        (_ : MeasurableSet A) (_ : IsZeroSumFreeSphere A) } := by
  rfl

/-- The set of achievable measurable zero-sum-free spherical densities in dimension `d` is
nonempty (witnessed by `∅`, which has density `0`). -/
theorem nonempty_zeroSumFreeSphereDensities (d : ℕ) :
    { (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real A |
      (A : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
      (_ : MeasurableSet A) (_ : IsZeroSumFreeSphere A) }.Nonempty :=
  ⟨0, ∅, MeasurableSet.empty, isZeroSumFreeSphere_empty, measureReal_empty⟩

/-- The set of achievable measurable zero-sum-free spherical densities in dimension `d` is bounded
above by `1`. -/
theorem bddAbove_zeroSumFreeSphereDensities (d : ℕ) :
    BddAbove { (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real A |
      (A : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
      (_ : MeasurableSet A) (_ : IsZeroSumFreeSphere A) } := by
  refine ⟨1, ?_⟩
  rintro _ ⟨A, -, -, rfl⟩
  rcases subsingleton_or_nontrivial (EuclideanSpace ℝ (Fin d)) with hsub | hnt
  · have : IsEmpty (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      ⟨fun x ↦ by simpa [Subsingleton.elim (x : EuclideanSpace ℝ (Fin d)) 0] using x.2⟩
    simp [Set.eq_empty_of_isEmpty A]
  · simpa [measureReal_def] using ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one

/-- Every measurable zero-sum-free spherical subset `A` of `EuclideanSpace ℝ (Fin d)` has uniform
sphere measure at most `maxZeroSumFreeSphereDensity d`. -/
theorem le_maxZeroSumFreeSphereDensity {d : ℕ}
    {A : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hA_meas : MeasurableSet A) (hA_zsf : IsZeroSumFreeSphere A) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real A ≤
      maxZeroSumFreeSphereDensity d :=
  le_csSup (bddAbove_zeroSumFreeSphereDensities d) ⟨A, hA_meas, hA_zsf, rfl⟩

/-- Upper-bound universal property of `maxZeroSumFreeSphereDensity d`: `m_d ≤ c` if and
only if every measurable zero-sum-free subset `A` has uniform sphere measure at most `c`. -/
theorem maxZeroSumFreeSphereDensity_le_iff {d : ℕ} {c : ℝ} :
    maxZeroSumFreeSphereDensity d ≤ c ↔
      ∀ A : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
        MeasurableSet A → IsZeroSumFreeSphere A →
          (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real A ≤ c := by
  rw [maxZeroSumFreeSphereDensity_def, csSup_le_iff (bddAbove_zeroSumFreeSphereDensities d)
    (nonempty_zeroSumFreeSphereDensities d)]
  exact ⟨fun h A hmeas hzsf ↦ h _ ⟨A, hmeas, hzsf, rfl⟩,
    by rintro h _ ⟨A, hmeas, hzsf, rfl⟩; exact h A hmeas hzsf⟩

/-- `maxZeroSumFreeSphereDensity d` is nonnegative for every `d : ℕ`. -/
theorem maxZeroSumFreeSphereDensity_nonneg (d : ℕ) :
    0 ≤ maxZeroSumFreeSphereDensity d := by
  simpa using le_maxZeroSumFreeSphereDensity (d := d) MeasurableSet.empty isZeroSumFreeSphere_empty

/-- `maxZeroSumFreeSphereDensity d` is at most `1` for every `d : ℕ`. -/
theorem maxZeroSumFreeSphereDensity_le_one (d : ℕ) :
    maxZeroSumFreeSphereDensity d ≤ 1 := by
  rw [maxZeroSumFreeSphereDensity_le_iff]
  intro A _ _
  rcases subsingleton_or_nontrivial (EuclideanSpace ℝ (Fin d)) with hsub | hnt
  · have : IsEmpty (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      ⟨fun x ↦ by simpa [Subsingleton.elim (x : EuclideanSpace ℝ (Fin d)) 0] using x.2⟩
    simp [Set.eq_empty_of_isEmpty A]
  · simpa [measureReal_def] using ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one

/-- For `d ≥ 2` and any nonzero direction `u : EuclideanSpace ℝ (Fin d)`, the open hemisphere
`Metric.openHemisphere u` has real-valued uniform sphere measure `1 / 2`. -/
theorem uniformSphereMeasure_real_openHemisphere {d : ℕ} (hd : 2 ≤ d)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real
      (openHemisphere u) = 1 / 2 := by
  rw [measureReal_def, TauCeti.Probability.uniformSphereMeasure_openHemisphere (by simpa using hd)
    hu]
  norm_num

/-- **Open hemisphere lower bound**: for every dimension `d ≥ 2`,
`1 / 2 ≤ maxZeroSumFreeSphereDensity d`. -/
theorem one_half_le_maxZeroSumFreeSphereDensity {d : ℕ} (hd : 2 ≤ d) :
    (1 / 2 : ℝ) ≤ maxZeroSumFreeSphereDensity d := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let u : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
  have hu : u ≠ 0 := by
    intro h0
    have h1 : u i₀ = 0 := by simp [h0]
    simp [u] at h1
  rw [← uniformSphereMeasure_real_openHemisphere hd hu]
  exact le_maxZeroSumFreeSphereDensity (isOpen_openHemisphere u).measurableSet
    (isZeroSumFreeSphere_openHemisphere u)

end MaxDensity

end Papers.arxiv_2607_05099
