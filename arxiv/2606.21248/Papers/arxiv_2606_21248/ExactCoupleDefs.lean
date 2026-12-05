module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaroslav Kopylov, Max Zinchenko, "Some
   remarks about integral categories", arXiv:2606.21248, https://arxiv.org/abs/2606.21248, DOI:
   https://doi.org/10.1016/j.jalgebra.2026.08.014. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Abelian.Preabelian.Basic
public import PaperLib.CategoryTheory.Abelian.Preabelian.Exactness
public import PaperLib.CategoryTheory.Abelian.Preabelian.Hierarchy
public import PaperLib.CategoryTheory.Abelian.Preabelian.Strictness

/-!
# Exact Couples, Cohomology, and the Eckmann–Hilton Construction

This module formalizes exact couples in preabelian categories, the left and right cohomology
objects $H^-(E, \partial)$ and $H^+(E, \partial)$ of a differential $\partial^2 = 0$ together with
their canonical comparison morphism, and the Eckmann–Hilton derived diagrams associated to an
exact couple whose endomorphism $\alpha$ is strict.

All results in this file are proved under standard Lean axioms.
-/

universe v u

open CategoryTheory CategoryTheory.Limits PaperLib.CategoryTheory.Preabelian Opposite

namespace Papers.arxiv_2606_21248

public section

noncomputable section

/-! ### Exact couples -/

/-- An exact couple `(D, E, α, β, γ)` in a preabelian category, consisting of morphisms
`α : D ⟶ D`, `β : D ⟶ E`, `γ : E ⟶ D` that are preabelian-exact at every vertex. -/
structure ExactCouple (𝒜 : Type u) [Category.{v} 𝒜] [Preadditive 𝒜] [IsPreabelian 𝒜] where
  /-- The auxiliary object of the exact couple. -/
  D : 𝒜
  /-- The differential object of the exact couple. -/
  E : 𝒜
  /-- The endomorphism on `D`. -/
  α : D ⟶ D
  /-- The morphism from `D` to `E`. -/
  β : D ⟶ E
  /-- The morphism from `E` to `D`. -/
  γ : E ⟶ D
  /-- Exactness at the second `D` vertex (`im α = ker β`). -/
  exact_αβ : IsPreabelianExact α β
  /-- Exactness at the `E` vertex (`im β = ker γ`). -/
  exact_βγ : IsPreabelianExact β γ
  /-- Exactness at the first `D` vertex (`im γ = ker α`). -/
  exact_γα : IsPreabelianExact γ α

namespace ExactCouple

variable {𝒜 : Type u} [Category.{v} 𝒜] [Preadditive 𝒜] [IsPreabelian 𝒜]

/-- Coexactness of `(α, β)` via the Yakovlev equivalence. -/
theorem coexact_αβ (c : ExactCouple 𝒜) : IsPreabelianCoexact c.α c.β :=
  (isPreabelianExact_iff_isPreabelianCoexact c.α c.β).mp c.exact_αβ

/-- Coexactness of `(β, γ)` via the Yakovlev equivalence. -/
theorem coexact_βγ (c : ExactCouple 𝒜) : IsPreabelianCoexact c.β c.γ :=
  (isPreabelianExact_iff_isPreabelianCoexact c.β c.γ).mp c.exact_βγ

/-- Coexactness of `(γ, α)` via the Yakovlev equivalence. -/
theorem coexact_γα (c : ExactCouple 𝒜) : IsPreabelianCoexact c.γ c.α :=
  (isPreabelianExact_iff_isPreabelianCoexact c.γ c.α).mp c.exact_γα

/-- Construct an exact couple from coexactness at all three vertices. -/
def ofCoexact (D E : 𝒜) (α : D ⟶ D) (β : D ⟶ E) (γ : E ⟶ D)
    (hαβ : IsPreabelianCoexact α β) (hβγ : IsPreabelianCoexact β γ)
    (hγα : IsPreabelianCoexact γ α) : ExactCouple 𝒜 where
  D := D
  E := E
  α := α
  β := β
  γ := γ
  exact_αβ := (isPreabelianExact_iff_isPreabelianCoexact α β).mpr hαβ
  exact_βγ := (isPreabelianExact_iff_isPreabelianCoexact β γ).mpr hβγ
  exact_γα := (isPreabelianExact_iff_isPreabelianCoexact γ α).mpr hγα

/-- The composition `α ≫ β` vanishes. -/
@[reassoc (attr := simp)]
theorem α_comp_β (c : ExactCouple 𝒜) : c.α ≫ c.β = 0 :=
  c.exact_αβ.comp_eq_zero

/-- The composition `β ≫ γ` vanishes. -/
@[reassoc (attr := simp)]
theorem β_comp_γ (c : ExactCouple 𝒜) : c.β ≫ c.γ = 0 :=
  c.exact_βγ.comp_eq_zero

/-- The composition `γ ≫ α` vanishes. -/
@[reassoc (attr := simp)]
theorem γ_comp_α (c : ExactCouple 𝒜) : c.γ ≫ c.α = 0 :=
  c.exact_γα.comp_eq_zero

/-- The opposite exact couple in `𝒜ᵒᵖ`, exchanging the roles of `β` and `γ`. -/
abbrev op (c : ExactCouple 𝒜) : ExactCouple 𝒜ᵒᵖ where
  D := Opposite.op c.D
  E := Opposite.op c.E
  α := c.α.op
  β := c.γ.op
  γ := c.β.op
  exact_αβ := (isPreabelianExact_op_iff c.γ c.α).mpr c.exact_γα
  exact_βγ := (isPreabelianExact_op_iff c.β c.γ).mpr c.exact_βγ
  exact_γα := (isPreabelianExact_op_iff c.α c.β).mpr c.exact_αβ

/-- The `D` object of the opposite exact couple. -/
@[simp]
theorem op_D (c : ExactCouple 𝒜) : c.op.D = Opposite.op c.D := by rfl

/-- The `E` object of the opposite exact couple. -/
@[simp]
theorem op_E (c : ExactCouple 𝒜) : c.op.E = Opposite.op c.E := by rfl

/-- The `α` morphism of the opposite exact couple. -/
@[simp]
theorem op_α (c : ExactCouple 𝒜) : c.op.α = c.α.op := by rfl

/-- The `β` morphism of the opposite exact couple. -/
@[simp]
theorem op_β (c : ExactCouple 𝒜) : c.op.β = c.γ.op := by rfl

/-- The `γ` morphism of the opposite exact couple. -/
@[simp]
theorem op_γ (c : ExactCouple 𝒜) : c.op.γ = c.β.op := by rfl

/-- The differential `γ ≫ β` on `E` induced by an exact couple. -/
def diff (c : ExactCouple 𝒜) : c.E ⟶ c.E :=
  c.γ ≫ c.β

/-- Definitional expansion of the differential `ExactCouple.diff`. -/
theorem diff_def (c : ExactCouple 𝒜) : c.diff = c.γ ≫ c.β := by rfl

/-- The differential of an exact couple squares to zero. -/
@[reassoc (attr := simp)]
theorem diff_comp_diff (c : ExactCouple 𝒜) : c.diff ≫ c.diff = 0 := by
  rw [diff_def, Category.assoc, c.β_comp_γ_assoc, zero_comp, comp_zero]

/-- The differential of the opposite exact couple is the opposite of the differential. -/
@[simp]
theorem op_diff (c : ExactCouple 𝒜) : c.op.diff = c.diff.op := by rfl

end ExactCouple

/-! ### Left and right cohomology of a differential -/

section Cohomology

variable {𝒜 : Type u} [Category.{v} 𝒜] [Preadditive 𝒜] [IsPreabelian 𝒜]

/-- The canonical morphism `Abelian.image d ⟶ kernel d` for a differential `d ≫ d = 0`. -/
def imageToKernel {E : 𝒜} (d : E ⟶ E) (hd : d ≫ d = 0) :
    Abelian.image d ⟶ kernel d :=
  kernel.lift d (Abelian.image.ι d) <|
    calc Abelian.image.ι d ≫ d
      _ = Abelian.image.ι d ≫ (cokernel.π d ≫ cokernel.desc d d hd) := by rw [cokernel.π_desc]
      _ = (Abelian.image.ι d ≫ cokernel.π d) ≫ cokernel.desc d d hd := by rw [Category.assoc]
      _ = 0 ≫ cokernel.desc d d hd := by rw [kernel.condition (cokernel.π d)]
      _ = 0 := zero_comp

/-- Compatibility of `imageToKernel` with the kernel and image inclusions. -/
@[reassoc (attr := simp)]
theorem imageToKernel_comp_ι {E : 𝒜} (d : E ⟶ E) (hd : d ≫ d = 0) :
    imageToKernel d hd ≫ kernel.ι d = Abelian.image.ι d :=
  kernel.lift_ι _ _ _

/-- Uniqueness characterization of `imageToKernel`. -/
theorem imageToKernel_unique {E : 𝒜} (d : E ⟶ E) (hd : d ≫ d = 0)
    {m : Abelian.image d ⟶ kernel d} (hm : m ≫ kernel.ι d = Abelian.image.ι d) :
    m = imageToKernel d hd := by
  rw [← cancel_mono (kernel.ι d), hm, imageToKernel_comp_ι]

/-- `imageToKernel` is a monomorphism. -/
theorem mono_imageToKernel {E : 𝒜} (d : E ⟶ E) (hd : d ≫ d = 0) :
    Mono (imageToKernel d hd) :=
  mono_of_mono_fac (imageToKernel_comp_ι d hd)

/-- The canonical morphism `cokernel d ⟶ Abelian.coimage d` for a differential `d ≫ d = 0`. -/
def cokernelToCoimage {E : 𝒜} (d : E ⟶ E) (hd : d ≫ d = 0) :
    cokernel d ⟶ Abelian.coimage d :=
  cokernel.desc d (Abelian.coimage.π d) <|
    calc d ≫ Abelian.coimage.π d
      _ = (kernel.lift d d hd ≫ kernel.ι d) ≫ Abelian.coimage.π d := by rw [kernel.lift_ι]
      _ = kernel.lift d d hd ≫ (kernel.ι d ≫ Abelian.coimage.π d) := by rw [Category.assoc]
      _ = kernel.lift d d hd ≫ 0 := by rw [cokernel.condition (kernel.ι d)]
      _ = 0 := comp_zero

/-- Compatibility of `cokernelToCoimage` with the cokernel and coimage projections. -/
@[reassoc (attr := simp)]
theorem π_comp_cokernelToCoimage {E : 𝒜} (d : E ⟶ E) (hd : d ≫ d = 0) :
    cokernel.π d ≫ cokernelToCoimage d hd = Abelian.coimage.π d :=
  cokernel.π_desc _ _ _

/-- Uniqueness characterization of `cokernelToCoimage`. -/
theorem cokernelToCoimage_unique {E : 𝒜} (d : E ⟶ E) (hd : d ≫ d = 0)
    {m : cokernel d ⟶ Abelian.coimage d} (hm : cokernel.π d ≫ m = Abelian.coimage.π d) :
    m = cokernelToCoimage d hd := by
  rw [← cancel_epi (cokernel.π d), hm, π_comp_cokernelToCoimage]

/-- `cokernelToCoimage` is an epimorphism. -/
theorem epi_cokernelToCoimage {E : 𝒜} (d : E ⟶ E) (hd : d ≫ d = 0) :
    Epi (cokernelToCoimage d hd) :=
  epi_of_epi_fac (π_comp_cokernelToCoimage d hd)

/-- `imageToKernel d hd` is a kernel of `kernel.ι d ≫ cokernel.π d`. -/
def isLimitKernelForkImageToKernel {E : 𝒜} (d : E ⟶ E) (hd : d ≫ d = 0) :
    IsLimit (KernelFork.ofι (f := kernel.ι d ≫ cokernel.π d) (imageToKernel d hd) (by
      rw [imageToKernel_comp_ι_assoc, kernel.condition (cokernel.π d)])) :=
  KernelFork.IsLimit.ofι _ _
    (fun {W} u hu ↦ kernel.lift (cokernel.π d) (u ≫ kernel.ι d)
      (by simpa [Category.assoc] using hu))
    (fun {W} u hu ↦ by
      rw [← cancel_mono (kernel.ι d), Category.assoc, imageToKernel_comp_ι]
      exact kernel.lift_ι (cokernel.π d) (u ≫ kernel.ι d) _)
    (fun {W} u hu m hm ↦ by
      rw [← cancel_mono (Abelian.image.ι d), ← imageToKernel_comp_ι d hd, ← Category.assoc, hm,
        imageToKernel_comp_ι]
      exact (kernel.lift_ι (cokernel.π d) (u ≫ kernel.ι d) _).symm)

/-- `cokernelToCoimage d hd` is a cokernel of `kernel.ι d ≫ cokernel.π d`. -/
def isColimitCokernelCoforkCokernelToCoimage {E : 𝒜} (d : E ⟶ E) (hd : d ≫ d = 0) :
    IsColimit (CokernelCofork.ofπ (f := kernel.ι d ≫ cokernel.π d) (cokernelToCoimage d hd) (by
      rw [Category.assoc, π_comp_cokernelToCoimage, cokernel.condition (kernel.ι d)])) :=
  CokernelCofork.IsColimit.ofπ _ _
    (fun {W} u hu ↦ cokernel.desc (kernel.ι d) (cokernel.π d ≫ u)
      (by simpa [Category.assoc] using hu))
    (fun {W} u hu ↦ by
      rw [← cancel_epi (cokernel.π d), ← Category.assoc, π_comp_cokernelToCoimage]
      exact cokernel.π_desc (kernel.ι d) (cokernel.π d ≫ u) _)
    (fun {W} u hu m hm ↦ by
      rw [← cancel_epi (Abelian.coimage.π d), ← π_comp_cokernelToCoimage d hd, Category.assoc, hm,
        π_comp_cokernelToCoimage]
      exact (cokernel.π_desc (kernel.ι d) (cokernel.π d ≫ u) _).symm)

/-- The left cohomology object `H⁻(E, d) = coker (imageToKernel d hd)` of a differential `d`. -/
abbrev leftCohomology {E : 𝒜} (d : E ⟶ E) (hd : d ≫ d = 0) : 𝒜 :=
  cokernel (imageToKernel d hd)

/-- The right cohomology object `H⁺(E, d) = ker (cokernelToCoimage d hd)` of a differential `d`. -/
abbrev rightCohomology {E : 𝒜} (d : E ⟶ E) (hd : d ≫ d = 0) : 𝒜 :=
  kernel (cokernelToCoimage d hd)

/-- Canonical isomorphism `coimage (kernel.ι d ≫ cokernel.π d) ≅ leftCohomology d hd`. -/
def coimageCompIsoLeftCohomology {E : 𝒜} (d : E ⟶ E) (hd : d ≫ d = 0) :
    Abelian.coimage (kernel.ι d ≫ cokernel.π d) ≅ leftCohomology d hd :=
  let eK : kernel (kernel.ι d ≫ cokernel.π d) ≅ Abelian.image d :=
    IsLimit.conePointUniqueUpToIso (limit.isLimit _) (isLimitKernelForkImageToKernel d hd)
  have heK : eK.hom ≫ imageToKernel d hd = kernel.ι (kernel.ι d ≫ cokernel.π d) :=
    IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit _)
      (isLimitKernelForkImageToKernel d hd) WalkingParallelPair.zero
  { hom := cokernel.desc (kernel.ι (kernel.ι d ≫ cokernel.π d))
      (cokernel.π (imageToKernel d hd))
      (by rw [← heK, Category.assoc, cokernel.condition, comp_zero])
    inv := cokernel.desc (imageToKernel d hd) (Abelian.coimage.π (kernel.ι d ≫ cokernel.π d)) (by
      rw [← cancel_epi eK.hom, ← Category.assoc, heK, cokernel.condition, comp_zero])
    hom_inv_id := by
      rw [← cancel_epi (Abelian.coimage.π (kernel.ι d ≫ cokernel.π d))]
      simp
    inv_hom_id := by
      rw [← cancel_epi (cokernel.π (imageToKernel d hd))]
      simp }

/-- Compatibility of `coimageCompIsoLeftCohomology` with the canonical projections. -/
@[reassoc (attr := simp)]
theorem coimage_π_comp_coimageCompIsoLeftCohomology_hom {E : 𝒜} (d : E ⟶ E) (hd : d ≫ d = 0) :
    Abelian.coimage.π (kernel.ι d ≫ cokernel.π d) ≫
      (coimageCompIsoLeftCohomology d hd).hom = cokernel.π (imageToKernel d hd) :=
  cokernel.π_desc _ _ _

/-- Compatibility of `(coimageCompIsoLeftCohomology d hd).inv` with the canonical projections. -/
@[reassoc (attr := simp)]
theorem π_comp_coimageCompIsoLeftCohomology_inv {E : 𝒜} (d : E ⟶ E) (hd : d ≫ d = 0) :
    cokernel.π (imageToKernel d hd) ≫ (coimageCompIsoLeftCohomology d hd).inv =
      Abelian.coimage.π (kernel.ι d ≫ cokernel.π d) :=
  cokernel.π_desc _ _ _

/-- Canonical isomorphism `image (kernel.ι d ≫ cokernel.π d) ≅ rightCohomology d hd`. -/
def imageCompIsoRightCohomology {E : 𝒜} (d : E ⟶ E) (hd : d ≫ d = 0) :
    Abelian.image (kernel.ι d ≫ cokernel.π d) ≅ rightCohomology d hd :=
  let eC : cokernel (kernel.ι d ≫ cokernel.π d) ≅ Abelian.coimage d :=
    IsColimit.coconePointUniqueUpToIso (colimit.isColimit _)
      (isColimitCokernelCoforkCokernelToCoimage d hd)
  have heC : cokernel.π (kernel.ι d ≫ cokernel.π d) ≫ eC.hom = cokernelToCoimage d hd :=
    IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit _)
      (isColimitCokernelCoforkCokernelToCoimage d hd) WalkingParallelPair.one
  { hom := kernel.lift (cokernelToCoimage d hd) (Abelian.image.ι (kernel.ι d ≫ cokernel.π d)) (by
      rw [← heC, ← Category.assoc, kernel.condition, zero_comp])
    inv := kernel.lift (cokernel.π (kernel.ι d ≫ cokernel.π d))
      (kernel.ι (cokernelToCoimage d hd)) (by
        rw [← cancel_mono eC.hom, Category.assoc, heC, kernel.condition, zero_comp])
    hom_inv_id := by
      rw [← cancel_mono (Abelian.image.ι (kernel.ι d ≫ cokernel.π d))]
      simp
    inv_hom_id := by
      rw [← cancel_mono (kernel.ι (cokernelToCoimage d hd))]
      simp }

/-- Compatibility of `imageCompIsoRightCohomology` with the canonical inclusions. -/
@[reassoc (attr := simp)]
theorem imageCompIsoRightCohomology_hom_comp_ι {E : 𝒜} (d : E ⟶ E) (hd : d ≫ d = 0) :
    (imageCompIsoRightCohomology d hd).hom ≫ kernel.ι (cokernelToCoimage d hd) =
      Abelian.image.ι (kernel.ι d ≫ cokernel.π d) :=
  kernel.lift_ι _ _ _

/-- Compatibility of `(imageCompIsoRightCohomology d hd).inv` with the canonical inclusions. -/
@[reassoc (attr := simp)]
theorem imageCompIsoRightCohomology_inv_comp_ι {E : 𝒜} (d : E ⟶ E) (hd : d ≫ d = 0) :
    (imageCompIsoRightCohomology d hd).inv ≫ Abelian.image.ι (kernel.ι d ≫ cokernel.π d) =
      kernel.ι (cokernelToCoimage d hd) :=
  kernel.lift_ι _ _ _

/-- The canonical comparison morphism `leftCohomology d hd ⟶ rightCohomology d hd`. -/
def cohomologyComparison {E : 𝒜} (d : E ⟶ E) (hd : d ≫ d = 0) :
    leftCohomology d hd ⟶ rightCohomology d hd :=
  kernel.lift (cokernelToCoimage d hd)
    (cokernel.desc (imageToKernel d hd) (kernel.ι d ≫ cokernel.π d) (by
      rw [imageToKernel_comp_ι_assoc, kernel.condition (cokernel.π d)]))
    (by
      rw [← cancel_epi (cokernel.π (imageToKernel d hd))]
      simp [Category.assoc, cokernel.condition (kernel.ι d)])

/-- Defining factorization identity for `cohomologyComparison`. -/
@[reassoc (attr := simp)]
theorem π_comp_cohomologyComparison_comp_ι {E : 𝒜} (d : E ⟶ E) (hd : d ≫ d = 0) :
    cokernel.π (imageToKernel d hd) ≫ cohomologyComparison d hd ≫
      kernel.ι (cokernelToCoimage d hd) = kernel.ι d ≫ cokernel.π d := by
  simp [cohomologyComparison]

/-- `cohomologyComparison` is uniquely determined by its factorization identity. -/
theorem cohomologyComparison_unique {E : 𝒜} (d : E ⟶ E) (hd : d ≫ d = 0)
    {ω : leftCohomology d hd ⟶ rightCohomology d hd}
    (hω : cokernel.π (imageToKernel d hd) ≫ ω ≫ kernel.ι (cokernelToCoimage d hd) =
      kernel.ι d ≫ cokernel.π d) :
    ω = cohomologyComparison d hd := by
  rw [← cancel_epi (cokernel.π (imageToKernel d hd)),
    ← cancel_mono (kernel.ι (cokernelToCoimage d hd)), Category.assoc, Category.assoc,
    hω, π_comp_cohomologyComparison_comp_ι]

/-- Conjugacy between `cohomologyComparison d hd` and
`Abelian.coimageImageComparison (kernel.ι d ≫ cokernel.π d)`. -/
theorem cohomologyComparison_eq_coimageImageComparison {E : 𝒜} (d : E ⟶ E) (hd : d ≫ d = 0) :
    cohomologyComparison d hd =
      (coimageCompIsoLeftCohomology d hd).inv ≫
        Abelian.coimageImageComparison (kernel.ι d ≫ cokernel.π d) ≫
        (imageCompIsoRightCohomology d hd).hom := by
  refine (cohomologyComparison_unique d hd ?_).symm
  rw [← Category.assoc, ← Category.assoc, π_comp_coimageCompIsoLeftCohomology_inv,
    Category.assoc, Category.assoc, imageCompIsoRightCohomology_hom_comp_ι,
    Abelian.coimage_image_factorisation]

/-- In a left semi-abelian category, `cohomologyComparison` is a monomorphism. -/
theorem mono_cohomologyComparison [IsLeftSemiAbelian 𝒜] {E : 𝒜} (d : E ⟶ E) (hd : d ≫ d = 0) :
    Mono (cohomologyComparison d hd) := by
  rw [cohomologyComparison_eq_coimageImageComparison]
  have := mono_coimageImageComparison_of_isLeftSemiAbelian (kernel.ι d ≫ cokernel.π d)
  exact mono_comp _ _

/-- In a right semi-abelian category, `cohomologyComparison` is an epimorphism. -/
theorem epi_cohomologyComparison [IsRightSemiAbelian 𝒜] {E : 𝒜} (d : E ⟶ E) (hd : d ≫ d = 0) :
    Epi (cohomologyComparison d hd) := by
  rw [cohomologyComparison_eq_coimageImageComparison]
  have := epi_coimageImageComparison_of_isRightSemiAbelian (kernel.ι d ≫ cokernel.π d)
  exact epi_comp _ _

/-- `cohomologyComparison d hd` is an isomorphism if and only if `kernel.ι d ≫ cokernel.π d`
is a strict morphism. -/
theorem isIso_cohomologyComparison_iff_isStrictMorphism {E : 𝒜} (d : E ⟶ E) (hd : d ≫ d = 0) :
    IsIso (cohomologyComparison d hd) ↔ IsStrictMorphism (kernel.ι d ≫ cokernel.π d) := by
  rw [cohomologyComparison_eq_coimageImageComparison, isStrictMorphism_iff]
  constructor
  · intro h
    have hcomp : Abelian.coimageImageComparison (kernel.ι d ≫ cokernel.π d) =
        (coimageCompIsoLeftCohomology d hd).hom ≫
          ((coimageCompIsoLeftCohomology d hd).inv ≫
            Abelian.coimageImageComparison (kernel.ι d ≫ cokernel.π d) ≫
            (imageCompIsoRightCohomology d hd).hom) ≫
          (imageCompIsoRightCohomology d hd).inv := by simp
    rw [hcomp]
    infer_instance
  · intro _
    infer_instance

private lemma isStrictMorphism_kernel_comp_cokernel_of_isSemiStableKernel {E : 𝒜} (d : E ⟶ E)
    (hd : d ≫ d = 0) (hk : IsSemiStableKernel (kernel.ι d)) :
    IsStrictMorphism (kernel.ι d ≫ cokernel.π d) := by
  let p := cokernel.π (imageToKernel d hd)
  let sq : IsPushout p (kernel.ι d) (pushout.inl p (kernel.ι d)) (pushout.inr p (kernel.ι d)) :=
    IsPushout.of_hasPushout p (kernel.ι d)
  have hmono : Nonempty (NormalMono (pushout.inl p (kernel.ι d))) :=
    ((isSemiStableKernel_iff (kernel.ι d)).mp hk).2 sq.flip
  have hcolim_p : IsColimit (CokernelCofork.ofπ p (cokernel.condition (imageToKernel d hd))) :=
    cokernelIsCokernel (imageToKernel d hd)
  have hcolim_inr : IsColimit (CokernelCofork.ofπ (f := imageToKernel d hd ≫ kernel.ι d)
      (pushout.inr p (kernel.ι d))
      (by rw [Category.assoc, ← sq.w, ← Category.assoc, cokernel.condition, zero_comp])) :=
    isColimitCokernelCoforkInrOfIsPushout sq (cokernel.condition _) hcolim_p
  have hcolim_inr' : IsColimit (CokernelCofork.ofπ (f := Abelian.image.ι d)
      (pushout.inr p (kernel.ι d)) (by
        rw [← imageToKernel_comp_ι d hd, Category.assoc, ← sq.w, ← Category.assoc,
          cokernel.condition, zero_comp])) :=
    CokernelCofork.IsColimit.ofπ _ _
      (fun {W} u hu ↦ hcolim_inr.desc (CokernelCofork.ofπ u
        (by rw [imageToKernel_comp_ι, hu])))
      (fun {W} u hu ↦ hcolim_inr.fac (CokernelCofork.ofπ u _) WalkingParallelPair.one)
      (fun {W} u hu m hm ↦ hcolim_inr.uniq (CokernelCofork.ofπ u _) m (fun j ↦ by
        cases j with
        | zero =>
          dsimp [CokernelCofork.ofπ]
          rw [Category.assoc, hm, imageToKernel_comp_ι, hu]
        | one => exact hm))
  have hne_cok : Nonempty (NormalEpi (cokernel.π d)) :=
    ⟨{ W := E, g := d, w := cokernel.condition d, isColimit := cokernelIsCokernel d }⟩
  have hcolim_cok : Nonempty (IsColimit (CokernelCofork.ofπ (f := Abelian.image.ι d)
      (cokernel.π d) (kernel.condition (cokernel.π d)))) :=
    (nonempty_normalEpi_iff_isColimit_cokernelCofork_kernel (cokernel.π d)).mp hne_cok
  let e : pushout p (kernel.ι d) ≅ cokernel d :=
    IsColimit.coconePointUniqueUpToIso hcolim_inr' hcolim_cok.some
  have he : pushout.inr p (kernel.ι d) ≫ e.hom = cokernel.π d :=
    IsColimit.comp_coconePointUniqueUpToIso_hom hcolim_inr' hcolim_cok.some WalkingParallelPair.one
  have hf₁ : Nonempty (NormalMono (pushout.inl p (kernel.ι d) ≫ e.hom)) := by
    obtain ⟨nm⟩ := hmono
    refine ⟨{ Z := nm.Z, g := e.inv ≫ nm.g, w := by simp [nm.w], isLimit := ?_ }⟩
    exact KernelFork.IsLimit.ofι _ _
      (fun {W} u hu ↦ nm.isLimit.lift
        (KernelFork.ofι (u ≫ e.inv) (by simpa [Category.assoc] using hu)))
      (fun {W} u hu ↦ by
        have h := nm.isLimit.fac (KernelFork.ofι (u ≫ e.inv) (by rw [Category.assoc, hu]))
          WalkingParallelPair.zero
        dsimp at h
        rw [← Category.assoc, h, Category.assoc, Iso.inv_hom_id, Category.comp_id])
      (fun {W} u hu m hm ↦ nm.isLimit.uniq
        (KernelFork.ofι (u ≫ e.inv) (by rw [Category.assoc, hu])) m (fun j ↦ by
        cases j with
        | zero =>
          dsimp
          rw [← cancel_mono e.hom, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
          exact hm
        | one =>
          dsimp [KernelFork.ofι]
          rw [Category.assoc, nm.w, comp_zero, hu]))
  rw [isStrictMorphism_iff_exists_normalEpi_normalMono]
  refine ⟨leftCohomology d hd, p, pushout.inl p (kernel.ι d) ≫ e.hom,
    ⟨{ W := Abelian.image d, g := imageToKernel d hd, w := cokernel.condition _,
       isColimit := cokernelIsCokernel _ }⟩, hf₁, ?_⟩
  rw [← Category.assoc, sq.w, Category.assoc, he]

/-- If `kernel.ι d` is a semi-stable kernel, then `cohomologyComparison d hd` is an isomorphism. -/
theorem isIso_cohomologyComparison_of_isSemiStableKernel {E : 𝒜} (d : E ⟶ E) (hd : d ≫ d = 0)
    (hk : IsSemiStableKernel (kernel.ι d)) : IsIso (cohomologyComparison d hd) :=
  (isIso_cohomologyComparison_iff_isStrictMorphism d hd).mpr
    (isStrictMorphism_kernel_comp_cokernel_of_isSemiStableKernel d hd hk)

omit [IsPreabelian 𝒜] in
private lemma isSemiStableKernel_of_iso_comp {X Y Z : 𝒜} (e : X ≅ Y) {f : Y ⟶ Z}
    (hf : IsSemiStableKernel f) : IsSemiStableKernel (e.hom ≫ f) := by
  rw [isSemiStableKernel_iff] at hf ⊢
  refine ⟨?_, ?_⟩
  · obtain ⟨nm⟩ := hf.1
    refine ⟨{ Z := nm.Z, g := nm.g, w := by simp [nm.w], isLimit := ?_ }⟩
    exact KernelFork.IsLimit.ofι _ _
      (fun {W} u hu ↦ nm.isLimit.lift (KernelFork.ofι u hu) ≫ e.inv)
      (fun {W} u hu ↦ by
        rw [Category.assoc, Iso.inv_hom_id_assoc]
        exact nm.isLimit.fac (KernelFork.ofι u hu) WalkingParallelPair.zero)
      (fun {W} u hu m hm ↦ by
        rw [← cancel_mono e.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
        exact nm.isLimit.uniq (KernelFork.ofι u hu) (m ≫ e.hom) (fun j ↦ by
          cases j with
          | zero => simpa [Category.assoc] using hm
          | one =>
            dsimp [KernelFork.ofι]
            rw [Category.assoc, nm.w, comp_zero, comp_zero, hu]))
  · intro W P g f' g' sq
    have sq' : IsPushout f (e.inv ≫ g) g' f' :=
      { w := by rw [Category.assoc, ← sq.w, ← Category.assoc, Iso.inv_hom_id_assoc]
        isColimit' := ⟨PushoutCocone.IsColimit.mk _
          (fun s ↦ sq.desc s.inl s.inr (by
            rw [Category.assoc, s.condition, ← Category.assoc, Iso.hom_inv_id_assoc]))
          (fun s ↦ sq.inl_desc _ _ _)
          (fun s ↦ sq.inr_desc _ _ _)
          (fun s m h1 h2 ↦ sq.hom_ext
            (by simpa using h1) (by simpa using h2))⟩ }
    exact hf.2 sq'

/-- If `cokernel.π d` is a semi-stable cokernel, then `cohomologyComparison d hd` is an
isomorphism. -/
theorem isIso_cohomologyComparison_of_isSemiStableCokernel {E : 𝒜} (d : E ⟶ E) (hd : d ≫ d = 0)
    (hc : IsSemiStableCokernel (cokernel.π d)) : IsIso (cohomologyComparison d hd) := by
  rw [isIso_cohomologyComparison_iff_isStrictMorphism]
  have hk_op : IsSemiStableKernel (cokernel.π d).op :=
    (isSemiStableCokernel_iff_isSemiStableKernel_op (cokernel.π d)).mp hc
  have hk' : IsSemiStableKernel (kernel.ι d.op) := by
    have h := isSemiStableKernel_of_iso_comp (kernelOpIso d) hk_op
    rwa [kernelOpIso_hom_comp_op_cokernel_π] at h
  have hd_op : d.op ≫ d.op = 0 := by rw [← op_comp, hd, op_zero]
  have hstrict_op : IsStrictMorphism (kernel.ι d.op ≫ cokernel.π d.op) :=
    isStrictMorphism_kernel_comp_cokernel_of_isSemiStableKernel d.op hd_op hk'
  have hstrict : IsStrictMorphism (kernel.ι d ≫ cokernel.π d).op := by
    refine hstrict_op.of_arrowIso (Arrow.isoMk (kernelOpIso d) (cokernelOpIso d) ?_)
    change (kernelOpIso d).hom ≫ (kernel.ι d ≫ cokernel.π d).op =
      (kernel.ι d.op ≫ cokernel.π d.op) ≫ (cokernelOpIso d).hom
    rw [Category.assoc, cokernel_π_comp_cokernelOpIso_hom, op_comp,
      kernelOpIso_hom_comp_op_cokernel_π_assoc]
  exact (isStrictMorphism_op_iff _).mp hstrict

/-- If `kernel.ι d` is a semi-stable kernel or `cokernel.π d` is a semi-stable cokernel, then
`cohomologyComparison d hd` is an isomorphism. -/
theorem isIso_cohomologyComparison_of_isSemiStable {E : 𝒜} (d : E ⟶ E) (hd : d ≫ d = 0)
    (h : IsSemiStableKernel (kernel.ι d) ∨ IsSemiStableCokernel (cokernel.π d)) :
    IsIso (cohomologyComparison d hd) :=
  h.elim (isIso_cohomologyComparison_of_isSemiStableKernel d hd)
    (isIso_cohomologyComparison_of_isSemiStableCokernel d hd)

end Cohomology

/-! ### Eckmann–Hilton construction and derived diagrams -/

namespace ExactCouple

variable {𝒜 : Type u} [Category.{v} 𝒜] [Preadditive 𝒜] [IsPreabelian 𝒜]

/-- The derived `D`-object `D₁ = Im α` of an exact couple. -/
abbrev D₁ (c : ExactCouple 𝒜) : 𝒜 := Abelian.image c.α

/-- The canonical normal monomorphism `ρ : D₁ ⟶ D`, given by `Abelian.image.ι c.α`. -/
def ρ (c : ExactCouple 𝒜) : c.D₁ ⟶ c.D := Abelian.image.ι c.α

/-- Definitional expansion of `ExactCouple.ρ`. -/
theorem ρ_def (c : ExactCouple 𝒜) : c.ρ = Abelian.image.ι c.α := by rfl

/-- The canonical morphism `σ : D ⟶ D₁`, given by
`Abelian.coimage.π c.α ≫ Abelian.coimageImageComparison c.α`. -/
def σ (c : ExactCouple 𝒜) : c.D ⟶ c.D₁ :=
  Abelian.coimage.π c.α ≫ Abelian.coimageImageComparison c.α

/-- Definitional expansion of `ExactCouple.σ`. -/
theorem σ_def (c : ExactCouple 𝒜) :
    c.σ = Abelian.coimage.π c.α ≫ Abelian.coimageImageComparison c.α := by rfl

/-- Factorization `σ ≫ ρ = α`. -/
@[reassoc (attr := simp)]
theorem σ_comp_ρ (c : ExactCouple 𝒜) : c.σ ≫ c.ρ = c.α := by
  rw [σ_def, ρ_def, Category.assoc, Abelian.coimage_image_factorisation]

/-- The derived endomorphism `α₁ = ρ ≫ σ : D₁ ⟶ D₁`. -/
def α₁ (c : ExactCouple 𝒜) : c.D₁ ⟶ c.D₁ := c.ρ ≫ c.σ

/-- Definitional expansion of `ExactCouple.α₁`. -/
theorem α₁_def (c : ExactCouple 𝒜) : c.α₁ = c.ρ ≫ c.σ := by rfl

/-- `ρ` is a normal monomorphism. -/
theorem nonempty_normalMono_ρ (c : ExactCouple 𝒜) : Nonempty (NormalMono c.ρ) :=
  ⟨normalMonoImageIota c.α⟩

/-- `ρ` is a monomorphism. -/
instance mono_ρ (c : ExactCouple 𝒜) : Mono c.ρ :=
  inferInstanceAs (Mono (Abelian.image.ι c.α))

/-- `ρ ≫ β = 0`. -/
@[reassoc (attr := simp)]
theorem ρ_comp_β (c : ExactCouple 𝒜) : c.ρ ≫ c.β = 0 :=
  ((isPreabelianExact_iff c.α c.β).mp c.exact_αβ).choose

/-- `ρ` is a kernel of `β`. -/
def isLimitKernelFork_ρ (c : ExactCouple 𝒜) :
    IsLimit (KernelFork.ofι c.ρ c.ρ_comp_β) :=
  ((isPreabelianExact_iff c.α c.β).mp c.exact_αβ).choose_spec.some

/-- `γ ≫ σ = 0`. -/
@[reassoc (attr := simp)]
theorem γ_comp_σ (c : ExactCouple 𝒜) : c.γ ≫ c.σ = 0 := by
  have hw : c.γ ≫ Abelian.coimage.π c.α = 0 :=
    ((isPreabelianCoexact_iff c.γ c.α).mp c.coexact_γα).choose
  rw [σ_def, ← Category.assoc, hw, zero_comp]

/-- If `α` is strict, then `Abelian.coimageImageComparison c.α` is an isomorphism. -/
theorem isIso_coimageImageComparison_α (c : ExactCouple 𝒜) (hα : IsStrictMorphism c.α) :
    IsIso (Abelian.coimageImageComparison c.α) :=
  (isStrictMorphism_iff c.α).mp hα

/-- If `α` is strict, then `σ` is a cokernel of `γ`. -/
def isColimitCokernelCofork_σ (c : ExactCouple 𝒜) (hα : IsStrictMorphism c.α) :
    IsColimit (CokernelCofork.ofπ c.σ c.γ_comp_σ) := by
  have := c.isIso_coimageImageComparison_α hα
  have hco := (isPreabelianCoexact_iff c.γ c.α).mp c.coexact_γα
  have hcolim := hco.choose_spec.some
  exact CokernelCofork.IsColimit.ofπ _ _
    (fun {W} u hu ↦ inv (Abelian.coimageImageComparison c.α) ≫
      hcolim.desc (CokernelCofork.ofπ u hu))
    (fun {W} u hu ↦ by
      rw [σ_def, Category.assoc, IsIso.hom_inv_id_assoc]
      exact hcolim.fac (CokernelCofork.ofπ u hu) WalkingParallelPair.one)
    (fun {W} u hu m hm ↦ by
      rw [← cancel_epi (Abelian.coimageImageComparison c.α), IsIso.hom_inv_id_assoc]
      exact hcolim.uniq (CokernelCofork.ofπ u hu) (Abelian.coimageImageComparison c.α ≫ m)
        (fun j ↦ by
          cases j with
          | zero =>
            dsimp [CokernelCofork.ofπ]
            rw [Category.assoc, ← Category.assoc (Abelian.coimage.π c.α), ← σ_def, hm]
          | one => simpa [σ_def, Category.assoc] using hm))

/-- If `α` is strict, then `σ` is a normal epimorphism. -/
theorem nonempty_normalEpi_σ (c : ExactCouple 𝒜) (hα : IsStrictMorphism c.α) :
    Nonempty (NormalEpi c.σ) :=
  ⟨{ W := c.E, g := c.γ, w := c.γ_comp_σ, isColimit := c.isColimitCokernelCofork_σ hα }⟩

/-- If `α` is strict, then `σ` is an epimorphism. -/
theorem epi_σ (c : ExactCouple 𝒜) (hα : IsStrictMorphism c.α) : Epi c.σ := by
  have := c.isIso_coimageImageComparison_α hα
  rw [σ_def]
  exact epi_comp _ _

/-! #### Left derived diagram -/

/-- The pullback object `Eρ = pullback c.γ c.ρ` in the left Eckmann–Hilton diagram. -/
abbrev Eρ (c : ExactCouple 𝒜) : 𝒜 := pullback c.γ c.ρ

/-- The left pullback projection `ρ' : Eρ ⟶ E`. -/
def ρ' (c : ExactCouple 𝒜) : c.Eρ ⟶ c.E := pullback.fst c.γ c.ρ

/-- Definitional expansion of `ExactCouple.ρ'`. -/
theorem ρ'_def (c : ExactCouple 𝒜) : c.ρ' = pullback.fst c.γ c.ρ := by rfl

/-- The right pullback projection `γ' : Eρ ⟶ D₁`. -/
def γ' (c : ExactCouple 𝒜) : c.Eρ ⟶ c.D₁ := pullback.snd c.γ c.ρ

/-- Definitional expansion of `ExactCouple.γ'`. -/
theorem γ'_def (c : ExactCouple 𝒜) : c.γ' = pullback.snd c.γ c.ρ := by rfl

/-- The defining pullback square for `Eρ`. -/
theorem isPullback_left (c : ExactCouple 𝒜) : IsPullback c.ρ' c.γ' c.γ c.ρ :=
  IsPullback.of_hasPullback c.γ c.ρ

/-- Commutativity of the left pullback square: `ρ' ≫ γ = γ' ≫ ρ`. -/
@[reassoc]
theorem ρ'_comp_γ (c : ExactCouple 𝒜) : c.ρ' ≫ c.γ = c.γ' ≫ c.ρ :=
  pullback.condition

/-- The induced morphism `β' : D ⟶ Eρ` satisfying `β' ≫ ρ' = β` and `β' ≫ γ' = 0`. -/
def β' (c : ExactCouple 𝒜) : c.D ⟶ c.Eρ :=
  pullback.lift c.β 0 (by simp)

/-- Definitional expansion of `ExactCouple.β'`. -/
theorem β'_def (c : ExactCouple 𝒜) : c.β' = pullback.lift c.β 0 (by simp) := by rfl

/-- `β' ≫ ρ' = β`. -/
@[reassoc (attr := simp)]
theorem β'_comp_ρ' (c : ExactCouple 𝒜) : c.β' ≫ c.ρ' = c.β :=
  pullback.lift_fst _ _ _

/-- `β' ≫ γ' = 0`. -/
@[reassoc (attr := simp)]
theorem β'_comp_γ' (c : ExactCouple 𝒜) : c.β' ≫ c.γ' = 0 :=
  pullback.lift_snd _ _ _

/-- `ρ' ≫ diff = 0`. -/
@[reassoc (attr := simp)]
theorem ρ'_comp_diff (c : ExactCouple 𝒜) : c.ρ' ≫ c.diff = 0 := by
  rw [diff_def, c.ρ'_comp_γ_assoc, c.ρ_comp_β, comp_zero]

/-- `ρ'` is a kernel of `c.diff`. -/
def isLimitKernelFork_ρ' (c : ExactCouple 𝒜) :
    IsLimit (KernelFork.ofι (f := c.diff) c.ρ' c.ρ'_comp_diff) :=
  isLimitKernelForkSndOfIsPullback c.isPullback_left.flip c.ρ_comp_β c.isLimitKernelFork_ρ

/-- `ρ'` is a normal monomorphism. -/
theorem nonempty_normalMono_ρ' (c : ExactCouple 𝒜) : Nonempty (NormalMono c.ρ') :=
  nonempty_normalMono_snd_of_isPullback c.isPullback_left.flip c.nonempty_normalMono_ρ

/-- `ρ'` is a monomorphism. -/
instance mono_ρ' (c : ExactCouple 𝒜) : Mono c.ρ' := by
  obtain ⟨nm⟩ := c.nonempty_normalMono_ρ'
  infer_instance

/-- Canonical isomorphism `Eρ ≅ kernel c.diff` identifying `ρ'` with `kernel.ι c.diff`. -/
def EρIsoKernelDiff (c : ExactCouple 𝒜) : c.Eρ ≅ kernel c.diff :=
  IsLimit.conePointUniqueUpToIso c.isLimitKernelFork_ρ' (limit.isLimit _)

/-- Compatibility of `EρIsoKernelDiff` with `ρ'` and `kernel.ι c.diff`. -/
@[reassoc (attr := simp)]
theorem EρIsoKernelDiff_hom_comp_ι (c : ExactCouple 𝒜) :
    c.EρIsoKernelDiff.hom ≫ kernel.ι c.diff = c.ρ' :=
  IsLimit.conePointUniqueUpToIso_hom_comp c.isLimitKernelFork_ρ' (limit.isLimit _)
    WalkingParallelPair.zero

/-- Compatibility of `EρIsoKernelDiff.inv` with `ρ'` and `kernel.ι c.diff`. -/
@[reassoc (attr := simp)]
theorem EρIsoKernelDiff_inv_comp_ρ' (c : ExactCouple 𝒜) :
    c.EρIsoKernelDiff.inv ≫ c.ρ' = kernel.ι c.diff :=
  IsLimit.conePointUniqueUpToIso_inv_comp c.isLimitKernelFork_ρ' (limit.isLimit _)
    WalkingParallelPair.zero

/-- The left derived object `E₁Left = pushout c.σ c.β'`. -/
abbrev E₁Left (c : ExactCouple 𝒜) : 𝒜 := pushout c.σ c.β'

/-- The morphism `β₁Left : D₁ ⟶ E₁Left` of the left derived diagram. -/
def β₁Left (c : ExactCouple 𝒜) : c.D₁ ⟶ c.E₁Left := pushout.inl c.σ c.β'

/-- Definitional expansion of `ExactCouple.β₁Left`. -/
theorem β₁Left_def (c : ExactCouple 𝒜) : c.β₁Left = pushout.inl c.σ c.β' := by rfl

/-- The pushout morphism `σ' : Eρ ⟶ E₁Left`. -/
def σ' (c : ExactCouple 𝒜) : c.Eρ ⟶ c.E₁Left := pushout.inr c.σ c.β'

/-- Definitional expansion of `ExactCouple.σ'`. -/
theorem σ'_def (c : ExactCouple 𝒜) : c.σ' = pushout.inr c.σ c.β' := by rfl

/-- The defining pushout square for `E₁Left`. -/
theorem isPushout_left (c : ExactCouple 𝒜) : IsPushout c.σ c.β' c.β₁Left c.σ' :=
  IsPushout.of_hasPushout c.σ c.β'

/-- Commutativity of the left pushout square: `σ ≫ β₁Left = β' ≫ σ'`. -/
@[reassoc]
theorem σ_comp_β₁Left (c : ExactCouple 𝒜) : c.σ ≫ c.β₁Left = c.β' ≫ c.σ' :=
  pushout.condition

/-- The morphism `γ₁Left : E₁Left ⟶ D₁` of the left derived diagram. -/
def γ₁Left (c : ExactCouple 𝒜) : c.E₁Left ⟶ c.D₁ :=
  pushout.desc 0 c.γ' (by simp)

/-- Definitional expansion of `ExactCouple.γ₁Left`. -/
theorem γ₁Left_def (c : ExactCouple 𝒜) : c.γ₁Left = pushout.desc 0 c.γ' (by simp) := by rfl

/-- `β₁Left ≫ γ₁Left = 0`. -/
@[reassoc (attr := simp)]
theorem β₁Left_comp_γ₁Left (c : ExactCouple 𝒜) : c.β₁Left ≫ c.γ₁Left = 0 :=
  pushout.inl_desc _ _ _

/-- `σ' ≫ γ₁Left = γ'`. -/
@[reassoc (attr := simp)]
theorem σ'_comp_γ₁Left (c : ExactCouple 𝒜) : c.σ' ≫ c.γ₁Left = c.γ' :=
  pushout.inr_desc _ _ _

/-- `(γ ≫ β') ≫ σ' = 0`. -/
@[reassoc]
theorem γ_comp_β'_comp_σ' (c : ExactCouple 𝒜) : (c.γ ≫ c.β') ≫ c.σ' = 0 := by
  rw [Category.assoc, ← c.σ_comp_β₁Left, c.γ_comp_σ_assoc, zero_comp]

/-- If `α` is strict, then `σ'` is a cokernel of `γ ≫ β'`. -/
def isColimitCokernelCofork_σ' (c : ExactCouple 𝒜) (hα : IsStrictMorphism c.α) :
    IsColimit (CokernelCofork.ofπ (f := c.γ ≫ c.β') c.σ' c.γ_comp_β'_comp_σ') :=
  isColimitCokernelCoforkInrOfIsPushout c.isPushout_left c.γ_comp_σ
    (c.isColimitCokernelCofork_σ hα)

/-- If `α` is strict, then `σ'` is a normal epimorphism. -/
theorem nonempty_normalEpi_σ' (c : ExactCouple 𝒜) (hα : IsStrictMorphism c.α) :
    Nonempty (NormalEpi c.σ') :=
  nonempty_normalEpi_inr_of_isPushout c.isPushout_left (c.nonempty_normalEpi_σ hα)

/-- If `α` is strict, then `σ'` is an epimorphism. -/
theorem epi_σ' (c : ExactCouple 𝒜) (hα : IsStrictMorphism c.α) : Epi c.σ' := by
  obtain ⟨ne⟩ := c.nonempty_normalEpi_σ' hα
  infer_instance

/-! #### Right derived diagram -/

/-- The pushout object `Eσ = pushout c.β c.σ` in the right Eckmann–Hilton diagram. -/
abbrev Eσ (c : ExactCouple 𝒜) : 𝒜 := pushout c.β c.σ

/-- The left pushout injection `σ'' : E ⟶ Eσ`. -/
def σ'' (c : ExactCouple 𝒜) : c.E ⟶ c.Eσ := pushout.inl c.β c.σ

/-- Definitional expansion of `ExactCouple.σ''`. -/
theorem σ''_def (c : ExactCouple 𝒜) : c.σ'' = pushout.inl c.β c.σ := by rfl

/-- The right pushout injection `β'' : D₁ ⟶ Eσ`. -/
def β'' (c : ExactCouple 𝒜) : c.D₁ ⟶ c.Eσ := pushout.inr c.β c.σ

/-- Definitional expansion of `ExactCouple.β''`. -/
theorem β''_def (c : ExactCouple 𝒜) : c.β'' = pushout.inr c.β c.σ := by rfl

/-- The defining pushout square for `Eσ`. -/
theorem isPushout_right (c : ExactCouple 𝒜) : IsPushout c.β c.σ c.σ'' c.β'' :=
  IsPushout.of_hasPushout c.β c.σ

/-- Commutativity of the right pushout square: `β ≫ σ'' = σ ≫ β''`. -/
@[reassoc]
theorem β_comp_σ'' (c : ExactCouple 𝒜) : c.β ≫ c.σ'' = c.σ ≫ c.β'' :=
  pushout.condition

/-- The induced morphism `γ'' : Eσ ⟶ D` satisfying `σ'' ≫ γ'' = γ` and `β'' ≫ γ'' = 0`. -/
def γ'' (c : ExactCouple 𝒜) : c.Eσ ⟶ c.D :=
  pushout.desc c.γ 0 (by simp)

/-- Definitional expansion of `ExactCouple.γ''`. -/
theorem γ''_def (c : ExactCouple 𝒜) : c.γ'' = pushout.desc c.γ 0 (by simp) := by rfl

/-- `σ'' ≫ γ'' = γ`. -/
@[reassoc (attr := simp)]
theorem σ''_comp_γ'' (c : ExactCouple 𝒜) : c.σ'' ≫ c.γ'' = c.γ :=
  pushout.inl_desc _ _ _

/-- `β'' ≫ γ'' = 0`. -/
@[reassoc (attr := simp)]
theorem β''_comp_γ'' (c : ExactCouple 𝒜) : c.β'' ≫ c.γ'' = 0 :=
  pushout.inr_desc _ _ _

/-- `diff ≫ σ'' = 0`. -/
@[reassoc (attr := simp)]
theorem diff_comp_σ'' (c : ExactCouple 𝒜) : c.diff ≫ c.σ'' = 0 := by
  rw [diff_def, Category.assoc, c.β_comp_σ'', c.γ_comp_σ_assoc, zero_comp]

/-- If `α` is strict, then `σ''` is a cokernel of `c.diff`. -/
def isColimitCokernelCofork_σ'' (c : ExactCouple 𝒜) (hα : IsStrictMorphism c.α) :
    IsColimit (CokernelCofork.ofπ (f := c.diff) c.σ'' c.diff_comp_σ'') :=
  isColimitCokernelCoforkInrOfIsPushout c.isPushout_right.flip c.γ_comp_σ
    (c.isColimitCokernelCofork_σ hα)

/-- If `α` is strict, then `σ''` is a normal epimorphism. -/
theorem nonempty_normalEpi_σ'' (c : ExactCouple 𝒜) (hα : IsStrictMorphism c.α) :
    Nonempty (NormalEpi c.σ'') :=
  nonempty_normalEpi_inr_of_isPushout c.isPushout_right.flip (c.nonempty_normalEpi_σ hα)

/-- If `α` is strict, then `σ''` is an epimorphism. -/
theorem epi_σ'' (c : ExactCouple 𝒜) (hα : IsStrictMorphism c.α) : Epi c.σ'' := by
  obtain ⟨ne⟩ := c.nonempty_normalEpi_σ'' hα
  infer_instance

/-- Canonical isomorphism `Eσ ≅ cokernel c.diff` identifying `σ''` with `cokernel.π c.diff`. -/
def EσIsoCokernelDiff (c : ExactCouple 𝒜) (hα : IsStrictMorphism c.α) :
    c.Eσ ≅ cokernel c.diff :=
  IsColimit.coconePointUniqueUpToIso (c.isColimitCokernelCofork_σ'' hα) (colimit.isColimit _)

/-- Compatibility of `EσIsoCokernelDiff` with `σ''` and `cokernel.π c.diff`. -/
@[reassoc (attr := simp)]
theorem σ''_comp_EσIsoCokernelDiff_hom (c : ExactCouple 𝒜) (hα : IsStrictMorphism c.α) :
    c.σ'' ≫ (c.EσIsoCokernelDiff hα).hom = cokernel.π c.diff :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (c.isColimitCokernelCofork_σ'' hα)
    (colimit.isColimit _) WalkingParallelPair.one

/-- Compatibility of `EσIsoCokernelDiff.inv` with `σ''` and `cokernel.π c.diff`. -/
@[reassoc (attr := simp)]
theorem π_comp_EσIsoCokernelDiff_inv (c : ExactCouple 𝒜) (hα : IsStrictMorphism c.α) :
    cokernel.π c.diff ≫ (c.EσIsoCokernelDiff hα).inv = c.σ'' :=
  IsColimit.comp_coconePointUniqueUpToIso_inv (c.isColimitCokernelCofork_σ'' hα)
    (colimit.isColimit _) WalkingParallelPair.one

/-- The right derived object `E₁Right = pullback c.γ'' c.ρ`. -/
abbrev E₁Right (c : ExactCouple 𝒜) : 𝒜 := pullback c.γ'' c.ρ

/-- The pullback morphism `ρ'' : E₁Right ⟶ Eσ`. -/
def ρ'' (c : ExactCouple 𝒜) : c.E₁Right ⟶ c.Eσ := pullback.fst c.γ'' c.ρ

/-- Definitional expansion of `ExactCouple.ρ''`. -/
theorem ρ''_def (c : ExactCouple 𝒜) : c.ρ'' = pullback.fst c.γ'' c.ρ := by rfl

/-- The morphism `γ₁Right : E₁Right ⟶ D₁` of the right derived diagram. -/
def γ₁Right (c : ExactCouple 𝒜) : c.E₁Right ⟶ c.D₁ := pullback.snd c.γ'' c.ρ

/-- Definitional expansion of `ExactCouple.γ₁Right`. -/
theorem γ₁Right_def (c : ExactCouple 𝒜) : c.γ₁Right = pullback.snd c.γ'' c.ρ := by rfl

/-- The defining pullback square for `E₁Right`. -/
theorem isPullback_right (c : ExactCouple 𝒜) : IsPullback c.ρ'' c.γ₁Right c.γ'' c.ρ :=
  IsPullback.of_hasPullback c.γ'' c.ρ

/-- Commutativity of the right pullback square: `ρ'' ≫ γ'' = γ₁Right ≫ ρ`. -/
@[reassoc]
theorem ρ''_comp_γ'' (c : ExactCouple 𝒜) : c.ρ'' ≫ c.γ'' = c.γ₁Right ≫ c.ρ :=
  pullback.condition

/-- `ρ'' ≫ (γ'' ≫ β) = 0`. -/
@[reassoc (attr := simp)]
theorem ρ''_comp_γ''_comp_β (c : ExactCouple 𝒜) : c.ρ'' ≫ (c.γ'' ≫ c.β) = 0 := by
  rw [← Category.assoc, c.ρ''_comp_γ'', Category.assoc, c.ρ_comp_β, comp_zero]

/-- `ρ''` is a kernel of `γ'' ≫ β`. -/
def isLimitKernelFork_ρ'' (c : ExactCouple 𝒜) :
    IsLimit (KernelFork.ofι (f := c.γ'' ≫ c.β) c.ρ'' c.ρ''_comp_γ''_comp_β) :=
  isLimitKernelForkSndOfIsPullback c.isPullback_right.flip c.ρ_comp_β c.isLimitKernelFork_ρ

/-- `ρ''` is a normal monomorphism. -/
theorem nonempty_normalMono_ρ'' (c : ExactCouple 𝒜) : Nonempty (NormalMono c.ρ'') :=
  nonempty_normalMono_snd_of_isPullback c.isPullback_right.flip c.nonempty_normalMono_ρ

/-- `ρ''` is a monomorphism. -/
instance mono_ρ'' (c : ExactCouple 𝒜) : Mono c.ρ'' := by
  obtain ⟨nm⟩ := c.nonempty_normalMono_ρ''
  infer_instance

/-- The morphism `β₁Right : D₁ ⟶ E₁Right` of the right derived diagram. -/
def β₁Right (c : ExactCouple 𝒜) : c.D₁ ⟶ c.E₁Right :=
  pullback.lift c.β'' 0 (by simp)

/-- Definitional expansion of `ExactCouple.β₁Right`. -/
theorem β₁Right_def (c : ExactCouple 𝒜) : c.β₁Right = pullback.lift c.β'' 0 (by simp) := by rfl

/-- `β₁Right ≫ ρ'' = β''`. -/
@[reassoc (attr := simp)]
theorem β₁Right_comp_ρ'' (c : ExactCouple 𝒜) : c.β₁Right ≫ c.ρ'' = c.β'' :=
  pullback.lift_fst _ _ _

/-- `β₁Right ≫ γ₁Right = 0`. -/
@[reassoc (attr := simp)]
theorem β₁Right_comp_γ₁Right (c : ExactCouple 𝒜) : c.β₁Right ≫ c.γ₁Right = 0 :=
  pullback.lift_snd _ _ _

/-! #### Duality between left and right Eckmann–Hilton diagrams -/

/-- Canonical isomorphism `c.op.D₁ ≅ Opposite.op c.D₁` for strict `c.α`. -/
def D₁OpIso (c : ExactCouple 𝒜) (hα : IsStrictMorphism c.α) :
    c.op.D₁ ≅ Opposite.op c.D₁ :=
  have := c.isIso_coimageImageComparison_α hα
  imageOpIso c.α ≪≫ (asIso (Abelian.coimageImageComparison c.α)).op.symm

/-- `D₁OpIso` identifies `c.op.ρ` with `c.σ.op`. -/
@[reassoc (attr := simp)]
theorem D₁OpIso_hom_comp_σ_op (c : ExactCouple 𝒜) (hα : IsStrictMorphism c.α) :
    (c.D₁OpIso hα).hom ≫ c.σ.op = c.op.ρ := by
  have := c.isIso_coimageImageComparison_α hα
  rw [D₁OpIso, σ_def, ρ_def, op_comp, Iso.trans_hom, Iso.symm_hom, Iso.op_inv, asIso_inv,
    Category.assoc]
  rw [← Category.assoc (inv (Abelian.coimageImageComparison c.α)).op, ← op_comp,
    IsIso.hom_inv_id, op_id, Category.id_comp, imageOpIso_hom_comp_op_coimage_π]

/-- `D₁OpIso` identifies `c.op.σ` with `c.ρ.op`. -/
@[reassoc (attr := simp)]
theorem σ_op_comp_D₁OpIso_hom (c : ExactCouple 𝒜) (hα : IsStrictMorphism c.α) :
    c.op.σ ≫ (c.D₁OpIso hα).hom = c.ρ.op := by
  have := c.isIso_coimageImageComparison_α hα
  change (Abelian.coimage.π c.α.op ≫ Abelian.coimageImageComparison c.α.op) ≫
    (imageOpIso c.α ≪≫ (asIso (Abelian.coimageImageComparison c.α)).op.symm).hom =
    (Abelian.image.ι c.α).op
  rw [coimageImageComparison_op, Iso.trans_hom, Iso.symm_hom, Iso.op_inv, asIso_inv,
    Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    ← op_comp, IsIso.inv_hom_id, op_id, Category.comp_id, coimage_π_comp_coimageOpIso_hom]

/-- `D₁OpIso` intertwines `c.op.α₁` and `c.α₁.op`. -/
@[reassoc (attr := simp)]
theorem α₁_op_comp_D₁OpIso_hom (c : ExactCouple 𝒜) (hα : IsStrictMorphism c.α) :
    c.op.α₁ ≫ (c.D₁OpIso hα).hom = (c.D₁OpIso hα).hom ≫ c.α₁.op := by
  rw [α₁_def, α₁_def, Category.assoc, c.σ_op_comp_D₁OpIso_hom hα,
    ← c.D₁OpIso_hom_comp_σ_op hα, Category.assoc, ← op_comp]

private def isLimitEρOp (c : ExactCouple 𝒜) (hα : IsStrictMorphism c.α) :
    IsLimit (PullbackCone.mk (f := c.op.γ) (g := c.op.ρ)
      c.σ''.op (c.β''.op ≫ (c.D₁OpIso hα).inv) (by
        rw [Category.assoc, ← c.D₁OpIso_hom_comp_σ_op hα, Iso.inv_hom_id_assoc,
          ← op_comp, ← op_comp, c.β_comp_σ''])) :=
  let sq := c.isPushout_right.op.flip
  PullbackCone.IsLimit.mk _
    (fun s ↦ sq.lift s.fst (s.snd ≫ (c.D₁OpIso hα).hom) (by
      rw [Category.assoc, c.D₁OpIso_hom_comp_σ_op hα]
      exact s.condition))
    (fun s ↦ sq.lift_fst _ _ _)
    (fun s ↦ by
      rw [← Category.assoc, sq.lift_snd, Category.assoc, Iso.hom_inv_id, Category.comp_id])
    (fun s m h1 h2 ↦ sq.hom_ext
      (by simpa using h1)
      (by
        rw [sq.lift_snd, ← cancel_mono (c.D₁OpIso hα).inv,
          Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
        simpa [Category.assoc] using h2))

/-- Canonical isomorphism `c.op.Eρ ≅ Opposite.op c.Eσ` for strict `c.α`. -/
def EρOpIso (c : ExactCouple 𝒜) (hα : IsStrictMorphism c.α) :
    c.op.Eρ ≅ Opposite.op c.Eσ :=
  IsLimit.conePointUniqueUpToIso (limit.isLimit _) (c.isLimitEρOp hα)

/-- `EρOpIso` identifies `c.op.ρ'` with `c.σ''.op`. -/
@[reassoc (attr := simp)]
theorem EρOpIso_hom_comp_σ''_op (c : ExactCouple 𝒜) (hα : IsStrictMorphism c.α) :
    (c.EρOpIso hα).hom ≫ c.σ''.op = c.op.ρ' :=
  IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit _) (c.isLimitEρOp hα)
    WalkingCospan.left

/-- `EρOpIso` identifies `c.op.γ'` with `c.β''.op` via `D₁OpIso`. -/
@[reassoc (attr := simp)]
theorem EρOpIso_hom_comp_β''_op (c : ExactCouple 𝒜) (hα : IsStrictMorphism c.α) :
    (c.EρOpIso hα).hom ≫ c.β''.op = c.op.γ' ≫ (c.D₁OpIso hα).hom := by
  rw [← Iso.comp_inv_eq, Category.assoc]
  exact IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit _) (c.isLimitEρOp hα)
    WalkingCospan.right

/-- `EρOpIso` identifies `c.op.β'` with `c.γ''.op`. -/
@[reassoc (attr := simp)]
theorem β'_op_comp_EρOpIso_hom (c : ExactCouple 𝒜) (hα : IsStrictMorphism c.α) :
    c.op.β' ≫ (c.EρOpIso hα).hom = c.γ''.op := by
  apply c.isPushout_right.op.flip.hom_ext
  · rw [Category.assoc, c.EρOpIso_hom_comp_σ''_op hα, c.op.β'_comp_ρ', ← op_comp, c.σ''_comp_γ'']
  · rw [Category.assoc, c.EρOpIso_hom_comp_β''_op hα, c.op.β'_comp_γ'_assoc, zero_comp,
      ← op_comp, c.β''_comp_γ'', op_zero]

private def isColimitE₁LeftOp (c : ExactCouple 𝒜) (hα : IsStrictMorphism c.α) :
    IsColimit (PushoutCocone.mk (f := c.op.σ) (g := c.op.β')
      ((c.D₁OpIso hα).hom ≫ c.γ₁Right.op) ((c.EρOpIso hα).hom ≫ c.ρ''.op) (by
        rw [c.σ_op_comp_D₁OpIso_hom_assoc hα, c.β'_op_comp_EρOpIso_hom_assoc hα,
          ← op_comp, ← op_comp, c.ρ''_comp_γ''])) :=
  let sq := c.isPullback_right.op
  PushoutCocone.IsColimit.mk _
    (fun s ↦ sq.desc ((c.D₁OpIso hα).inv ≫ s.inl) ((c.EρOpIso hα).inv ≫ s.inr) (by
      rw [← c.σ_op_comp_D₁OpIso_hom hα, Category.assoc, Iso.hom_inv_id_assoc,
        ← c.β'_op_comp_EρOpIso_hom hα, Category.assoc, Iso.hom_inv_id_assoc, s.condition]))
    (fun s ↦ by
      rw [Category.assoc, sq.inl_desc, Iso.hom_inv_id_assoc])
    (fun s ↦ by
      rw [Category.assoc, sq.inr_desc, Iso.hom_inv_id_assoc])
    (fun s m h1 h2 ↦ sq.hom_ext
      (by
        rw [sq.inl_desc, ← cancel_epi (c.D₁OpIso hα).hom, Iso.hom_inv_id_assoc]
        simpa [Category.assoc] using h1)
      (by
        rw [sq.inr_desc, ← cancel_epi (c.EρOpIso hα).hom, Iso.hom_inv_id_assoc]
        simpa [Category.assoc] using h2))

/-- Canonical isomorphism `c.op.E₁Left ≅ Opposite.op c.E₁Right` for strict `c.α`. -/
def E₁LeftOpIso (c : ExactCouple 𝒜) (hα : IsStrictMorphism c.α) :
    c.op.E₁Left ≅ Opposite.op c.E₁Right :=
  IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) (c.isColimitE₁LeftOp hα)

/-- `E₁LeftOpIso` identifies `c.op.β₁Left` with `c.γ₁Right.op` via `D₁OpIso`. -/
@[reassoc (attr := simp)]
theorem β₁Left_op_comp_E₁LeftOpIso_hom (c : ExactCouple 𝒜) (hα : IsStrictMorphism c.α) :
    c.op.β₁Left ≫ (c.E₁LeftOpIso hα).hom = (c.D₁OpIso hα).hom ≫ c.γ₁Right.op :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit _) (c.isColimitE₁LeftOp hα)
    WalkingSpan.left

/-- `E₁LeftOpIso` identifies `c.op.σ'` with `c.ρ''.op` via `EρOpIso`. -/
@[reassoc (attr := simp)]
theorem σ'_op_comp_E₁LeftOpIso_hom (c : ExactCouple 𝒜) (hα : IsStrictMorphism c.α) :
    c.op.σ' ≫ (c.E₁LeftOpIso hα).hom = (c.EρOpIso hα).hom ≫ c.ρ''.op :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit _) (c.isColimitE₁LeftOp hα)
    WalkingSpan.right

/-- `E₁LeftOpIso` identifies `c.op.γ₁Left` with `c.β₁Right.op` via `D₁OpIso`. -/
@[reassoc (attr := simp)]
theorem E₁LeftOpIso_hom_comp_β₁Right_op (c : ExactCouple 𝒜) (hα : IsStrictMorphism c.α) :
    (c.E₁LeftOpIso hα).hom ≫ c.β₁Right.op = c.op.γ₁Left ≫ (c.D₁OpIso hα).hom := by
  apply c.op.isPushout_left.hom_ext
  · rw [c.β₁Left_op_comp_E₁LeftOpIso_hom_assoc hα, ← op_comp, c.β₁Right_comp_γ₁Right, op_zero,
      comp_zero, c.op.β₁Left_comp_γ₁Left_assoc, zero_comp]
  · rw [c.σ'_op_comp_E₁LeftOpIso_hom_assoc hα, ← op_comp, c.β₁Right_comp_ρ'',
      c.EρOpIso_hom_comp_β''_op hα, c.op.σ'_comp_γ₁Left_assoc]

/-! #### Cohomology identifications and the canonical comparison morphism -/

private def isColimitLeftCohomology [IsRightSemiAbelian 𝒜]
    (c : ExactCouple 𝒜) (hα : IsStrictMorphism c.α) :
    IsColimit (CokernelCofork.ofπ (f := imageToKernel c.diff c.diff_comp_diff)
      (c.EρIsoKernelDiff.inv ≫ c.σ') (by
        have hfac : (c.γ ≫ c.β') ≫ c.EρIsoKernelDiff.hom =
            Abelian.factorThruImage c.diff ≫ imageToKernel c.diff c.diff_comp_diff := by
          rw [← cancel_mono (kernel.ι c.diff), Category.assoc, Category.assoc,
            c.EρIsoKernelDiff_hom_comp_ι, c.β'_comp_ρ', ← c.diff_def,
            Category.assoc, imageToKernel_comp_ι, Abelian.image.fac]
        have : Epi (Abelian.factorThruImage c.diff) := epi_factorThruImage c.diff
        rw [← cancel_epi (Abelian.factorThruImage c.diff), comp_zero, ← Category.assoc, ← hfac,
          Category.assoc, Iso.hom_inv_id_assoc, c.γ_comp_β'_comp_σ'])) := by
  have hfac : (c.γ ≫ c.β') ≫ c.EρIsoKernelDiff.hom =
      Abelian.factorThruImage c.diff ≫ imageToKernel c.diff c.diff_comp_diff := by
    rw [← cancel_mono (kernel.ι c.diff), Category.assoc, Category.assoc,
      c.EρIsoKernelDiff_hom_comp_ι, c.β'_comp_ρ', ← c.diff_def,
      Category.assoc, imageToKernel_comp_ι, Abelian.image.fac]
  have hcolim_σ' := c.isColimitCokernelCofork_σ' hα
  exact CokernelCofork.IsColimit.ofπ _ _
    (fun {W} u hu ↦ hcolim_σ'.desc (CokernelCofork.ofπ (c.EρIsoKernelDiff.hom ≫ u) (by
      rw [← Category.assoc, hfac, Category.assoc, hu, comp_zero])))
    (fun {W} u hu ↦ by
      have hf := hcolim_σ'.fac (CokernelCofork.ofπ (c.EρIsoKernelDiff.hom ≫ u)
        (by rw [← Category.assoc, hfac, Category.assoc, hu, comp_zero]))
        WalkingParallelPair.one
      dsimp at hf
      rw [Category.assoc, hf, Iso.inv_hom_id_assoc])
    (fun {W} u hu m hm ↦ hcolim_σ'.uniq
      (CokernelCofork.ofπ (c.EρIsoKernelDiff.hom ≫ u)
        (by rw [← Category.assoc, hfac, Category.assoc, hu, comp_zero])) m (fun j ↦ by
        cases j with
        | zero =>
          dsimp [CokernelCofork.ofπ]
          rw [← Category.assoc, c.γ_comp_β'_comp_σ', zero_comp, hfac,
            Category.assoc, hu, comp_zero]
        | one =>
          dsimp
          rw [← cancel_epi c.EρIsoKernelDiff.inv, Iso.inv_hom_id_assoc]
          simpa [Category.assoc] using hm))

/-- Canonical isomorphism `c.E₁Left ≅ leftCohomology c.diff c.diff_comp_diff` in a right
semi-abelian category when `c.α` is strict. -/
def leftDerivedObjIsoCohomology [IsRightSemiAbelian 𝒜]
    (c : ExactCouple 𝒜) (hα : IsStrictMorphism c.α) :
    c.E₁Left ≅ leftCohomology c.diff c.diff_comp_diff :=
  IsColimit.coconePointUniqueUpToIso (c.isColimitLeftCohomology hα) (colimit.isColimit _)

/-- Compatibility of `leftDerivedObjIsoCohomology` with `σ'` and the cokernel projection. -/
@[reassoc (attr := simp)]
theorem σ'_comp_leftDerivedObjIsoCohomology_hom [IsRightSemiAbelian 𝒜]
    (c : ExactCouple 𝒜) (hα : IsStrictMorphism c.α) :
    c.σ' ≫ (c.leftDerivedObjIsoCohomology hα).hom =
      c.EρIsoKernelDiff.hom ≫ cokernel.π (imageToKernel c.diff c.diff_comp_diff) := by
  rw [← cancel_epi c.EρIsoKernelDiff.inv, Iso.inv_hom_id_assoc, ← Category.assoc]
  exact IsColimit.comp_coconePointUniqueUpToIso_hom (c.isColimitLeftCohomology hα)
    (colimit.isColimit _) WalkingParallelPair.one

/-- Compatibility of `(leftDerivedObjIsoCohomology c hα).inv` with `σ'`. -/
@[reassoc (attr := simp)]
theorem π_comp_leftDerivedObjIsoCohomology_inv [IsRightSemiAbelian 𝒜]
    (c : ExactCouple 𝒜) (hα : IsStrictMorphism c.α) :
    cokernel.π (imageToKernel c.diff c.diff_comp_diff) ≫
      (c.leftDerivedObjIsoCohomology hα).inv = c.EρIsoKernelDiff.inv ≫ c.σ' := by
  rw [← cancel_epi c.EρIsoKernelDiff.hom, Iso.hom_inv_id_assoc,
    ← c.σ'_comp_leftDerivedObjIsoCohomology_hom_assoc hα, Iso.hom_inv_id, Category.comp_id]

private def isLimitRightCohomology [IsLeftSemiAbelian 𝒜]
    (c : ExactCouple 𝒜) (hα : IsStrictMorphism c.α) :
    IsLimit (KernelFork.ofι (f := cokernelToCoimage c.diff c.diff_comp_diff)
      (c.ρ'' ≫ (c.EσIsoCokernelDiff hα).hom) (by
        have hfac : (c.EσIsoCokernelDiff hα).inv ≫ c.γ'' ≫ c.β =
            cokernelToCoimage c.diff c.diff_comp_diff ≫ Abelian.factorThruCoimage c.diff := by
          rw [← cancel_epi (cokernel.π c.diff), c.π_comp_EσIsoCokernelDiff_inv_assoc hα,
            c.σ''_comp_γ''_assoc, ← c.diff_def, π_comp_cokernelToCoimage_assoc, Abelian.coimage.fac]
        have : Mono (Abelian.factorThruCoimage c.diff) := mono_factorThruCoimage c.diff
        rw [← cancel_mono (Abelian.factorThruCoimage c.diff), zero_comp, Category.assoc,
          Category.assoc, ← hfac, Iso.hom_inv_id_assoc, c.ρ''_comp_γ''_comp_β])) := by
  have hfac : (c.EσIsoCokernelDiff hα).inv ≫ c.γ'' ≫ c.β =
      cokernelToCoimage c.diff c.diff_comp_diff ≫ Abelian.factorThruCoimage c.diff := by
    rw [← cancel_epi (cokernel.π c.diff), c.π_comp_EσIsoCokernelDiff_inv_assoc hα,
      c.σ''_comp_γ''_assoc, ← c.diff_def, π_comp_cokernelToCoimage_assoc, Abelian.coimage.fac]
  have hlim_ρ'' := c.isLimitKernelFork_ρ''
  exact KernelFork.IsLimit.ofι _ _
    (fun {W} u hu ↦ hlim_ρ''.lift (KernelFork.ofι (u ≫ (c.EσIsoCokernelDiff hα).inv) (by
      rw [Category.assoc, hfac, ← Category.assoc, hu, zero_comp])))
    (fun {W} u hu ↦ by
      have hf := hlim_ρ''.fac (KernelFork.ofι (u ≫ (c.EσIsoCokernelDiff hα).inv)
        (by rw [Category.assoc, hfac, ← Category.assoc, hu, zero_comp]))
        WalkingParallelPair.zero
      dsimp at hf
      rw [← Category.assoc, hf, Category.assoc, Iso.inv_hom_id, Category.comp_id])
    (fun {W} u hu m hm ↦ hlim_ρ''.uniq
      (KernelFork.ofι (u ≫ (c.EσIsoCokernelDiff hα).inv)
        (by rw [Category.assoc, hfac, ← Category.assoc, hu, zero_comp])) m (fun j ↦ by
        cases j with
        | zero =>
          dsimp
          rw [← cancel_mono (c.EσIsoCokernelDiff hα).hom, Category.assoc, Category.assoc,
            Iso.inv_hom_id, Category.comp_id]
          exact hm
        | one =>
          dsimp [KernelFork.ofι]
          rw [Category.assoc, c.ρ''_comp_γ''_comp_β, comp_zero, hfac, reassoc_of% hu, zero_comp]))

/-- Canonical isomorphism `c.E₁Right ≅ rightCohomology c.diff c.diff_comp_diff` in a left
semi-abelian category when `c.α` is strict. -/
def rightDerivedObjIsoCohomology [IsLeftSemiAbelian 𝒜]
    (c : ExactCouple 𝒜) (hα : IsStrictMorphism c.α) :
    c.E₁Right ≅ rightCohomology c.diff c.diff_comp_diff :=
  IsLimit.conePointUniqueUpToIso (c.isLimitRightCohomology hα) (limit.isLimit _)

/-- Compatibility of `rightDerivedObjIsoCohomology` with `ρ''` and the kernel inclusion. -/
@[reassoc (attr := simp)]
theorem rightDerivedObjIsoCohomology_hom_comp_ι [IsLeftSemiAbelian 𝒜]
    (c : ExactCouple 𝒜) (hα : IsStrictMorphism c.α) :
    (c.rightDerivedObjIsoCohomology hα).hom ≫
      kernel.ι (cokernelToCoimage c.diff c.diff_comp_diff) =
      c.ρ'' ≫ (c.EσIsoCokernelDiff hα).hom :=
  IsLimit.conePointUniqueUpToIso_hom_comp (c.isLimitRightCohomology hα) (limit.isLimit _)
    WalkingParallelPair.zero

/-- Compatibility of `(rightDerivedObjIsoCohomology c hα).inv` with `ρ''`. -/
@[reassoc (attr := simp)]
theorem rightDerivedObjIsoCohomology_inv_comp_ρ'' [IsLeftSemiAbelian 𝒜]
    (c : ExactCouple 𝒜) (hα : IsStrictMorphism c.α) :
    (c.rightDerivedObjIsoCohomology hα).inv ≫ c.ρ'' =
      kernel.ι (cokernelToCoimage c.diff c.diff_comp_diff) ≫ (c.EσIsoCokernelDiff hα).inv := by
  rw [← cancel_mono (c.EσIsoCokernelDiff hα).hom, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, ← c.rightDerivedObjIsoCohomology_hom_comp_ι hα,
    Iso.inv_hom_id_assoc]

/-- The canonical comparison morphism `ω : E₁Left ⟶ E₁Right` between the left and right derived
objects of an exact couple. -/
def derivedComparison (c : ExactCouple 𝒜) : c.E₁Left ⟶ c.E₁Right :=
  pushout.desc c.β₁Right
    (pullback.lift (c.ρ' ≫ c.σ'') c.γ' (by rw [Category.assoc, c.σ''_comp_γ'', c.ρ'_comp_γ]))
    (by
      apply pullback.hom_ext
      · rw [Category.assoc, ← ρ''_def, c.β₁Right_comp_ρ'', Category.assoc, ρ''_def,
          pullback.lift_fst, c.β'_comp_ρ'_assoc, c.β_comp_σ'']
      · rw [Category.assoc, ← γ₁Right_def, c.β₁Right_comp_γ₁Right, comp_zero, Category.assoc,
          γ₁Right_def, pullback.lift_snd, c.β'_comp_γ'])

/-- `β₁Left ≫ derivedComparison = β₁Right`. -/
@[reassoc (attr := simp)]
theorem β₁_left_comp_derivedComparison (c : ExactCouple 𝒜) :
    c.β₁Left ≫ c.derivedComparison = c.β₁Right :=
  pushout.inl_desc _ _ _

/-- `derivedComparison ≫ γ₁Right = γ₁Left`. -/
@[reassoc (attr := simp)]
theorem derivedComparison_comp_γ₁_right (c : ExactCouple 𝒜) :
    c.derivedComparison ≫ c.γ₁Right = c.γ₁Left := by
  apply pushout.hom_ext
  · rw [← β₁Left_def, c.β₁_left_comp_derivedComparison_assoc, c.β₁Right_comp_γ₁Right,
      c.β₁Left_comp_γ₁Left]
  · rw [← σ'_def, ← Category.assoc, σ'_def, derivedComparison, pushout.inr_desc,
      γ₁Right_def, pullback.lift_snd, ← σ'_def, c.σ'_comp_γ₁Left]

/-- `σ' ≫ derivedComparison ≫ ρ'' = ρ' ≫ σ''`. -/
@[reassoc (attr := simp)]
theorem σ'_comp_derivedComparison_comp_ρ'' (c : ExactCouple 𝒜) :
    c.σ' ≫ c.derivedComparison ≫ c.ρ'' = c.ρ' ≫ c.σ'' := by
  rw [← Category.assoc, σ'_def, derivedComparison, pushout.inr_desc, ρ''_def, pullback.lift_fst]

/-- Uniqueness of `derivedComparison` from `σ' ≫ ω ≫ ρ'' = ρ' ≫ σ''` when `c.α` is strict. -/
theorem derivedComparison_unique (c : ExactCouple 𝒜) (hα : IsStrictMorphism c.α)
    {ω : c.E₁Left ⟶ c.E₁Right} (hω : c.σ' ≫ ω ≫ c.ρ'' = c.ρ' ≫ c.σ'') :
    ω = c.derivedComparison := by
  have := c.epi_σ' hα
  rw [← cancel_epi c.σ', ← cancel_mono c.ρ'', Category.assoc, Category.assoc,
    hω, c.σ'_comp_derivedComparison_comp_ρ'']

/-- Transport of `derivedComparison` across the cohomology identifications equals
`cohomologyComparison c.diff c.diff_comp_diff`. -/
theorem derivedComparison_eq_cohomologyComparison [IsSemiAbelian 𝒜]
    (c : ExactCouple 𝒜) (hα : IsStrictMorphism c.α) :
    (c.leftDerivedObjIsoCohomology hα).inv ≫ c.derivedComparison ≫
      (c.rightDerivedObjIsoCohomology hα).hom =
      cohomologyComparison c.diff c.diff_comp_diff := by
  apply cohomologyComparison_unique
  rw [← Category.assoc, ← Category.assoc, c.π_comp_leftDerivedObjIsoCohomology_inv hα,
    Category.assoc, Category.assoc, Category.assoc,
    c.rightDerivedObjIsoCohomology_hom_comp_ι hα,
    c.σ'_comp_derivedComparison_comp_ρ''_assoc,
    c.EρIsoKernelDiff_inv_comp_ρ'_assoc, c.σ''_comp_EσIsoCokernelDiff_hom hα]

/-- Cohomological form of the defining equation for `derivedComparison`. -/
theorem π_comp_derivedComparison_comp_ι [IsSemiAbelian 𝒜]
    (c : ExactCouple 𝒜) (hα : IsStrictMorphism c.α) :
    cokernel.π (imageToKernel c.diff c.diff_comp_diff) ≫
      ((c.leftDerivedObjIsoCohomology hα).inv ≫ c.derivedComparison ≫
        (c.rightDerivedObjIsoCohomology hα).hom) ≫
      kernel.ι (cokernelToCoimage c.diff c.diff_comp_diff) =
      kernel.ι c.diff ≫ cokernel.π c.diff := by
  rw [c.derivedComparison_eq_cohomologyComparison hα, π_comp_cohomologyComparison_comp_ι]

/-- In a semi-abelian category with strict `α`, `derivedComparison` is a monomorphism. -/
theorem mono_derivedComparison [IsSemiAbelian 𝒜] (c : ExactCouple 𝒜) (hα : IsStrictMorphism c.α) :
    Mono c.derivedComparison := by
  have h : c.derivedComparison =
      (c.leftDerivedObjIsoCohomology hα).hom ≫
        cohomologyComparison c.diff c.diff_comp_diff ≫
        (c.rightDerivedObjIsoCohomology hα).inv := by
    rw [← c.derivedComparison_eq_cohomologyComparison hα]
    simp
  rw [h]
  have := mono_cohomologyComparison c.diff c.diff_comp_diff
  exact mono_comp _ _

/-- In a semi-abelian category with strict `α`, `derivedComparison` is an epimorphism. -/
theorem epi_derivedComparison [IsSemiAbelian 𝒜] (c : ExactCouple 𝒜) (hα : IsStrictMorphism c.α) :
    Epi c.derivedComparison := by
  have h : c.derivedComparison =
      (c.leftDerivedObjIsoCohomology hα).hom ≫
        cohomologyComparison c.diff c.diff_comp_diff ≫
        (c.rightDerivedObjIsoCohomology hα).inv := by
    rw [← c.derivedComparison_eq_cohomologyComparison hα]
    simp
  rw [h]
  have := epi_cohomologyComparison c.diff c.diff_comp_diff
  exact epi_comp _ _

/-- In a semi-abelian category with strict `α`, `derivedComparison` is an isomorphism whenever
`kernel.ι c.diff` is a semi-stable kernel or `cokernel.π c.diff` is a semi-stable cokernel. -/
theorem isIso_derivedComparison_of_isSemiStable [IsSemiAbelian 𝒜]
    (c : ExactCouple 𝒜) (hα : IsStrictMorphism c.α)
    (h : IsSemiStableKernel (kernel.ι c.diff) ∨ IsSemiStableCokernel (cokernel.π c.diff)) :
    IsIso c.derivedComparison := by
  have h' : c.derivedComparison =
      (c.leftDerivedObjIsoCohomology hα).hom ≫
        cohomologyComparison c.diff c.diff_comp_diff ≫
        (c.rightDerivedObjIsoCohomology hα).inv := by
    rw [← c.derivedComparison_eq_cohomologyComparison hα]
    simp
  rw [h']
  have := isIso_cohomologyComparison_of_isSemiStable c.diff c.diff_comp_diff h
  infer_instance

end ExactCouple

end

end

end Papers.arxiv_2606_21248
