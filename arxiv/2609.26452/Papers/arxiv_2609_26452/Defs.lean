module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suyoung Choi, Tao Gong, "On Sections of
   Quotient maps by Isometries", arXiv:2609.26452, https://arxiv.org/abs/2609.26452. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.ReflectionGroup
public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic

/-!
# Core Definitions for Sections of Quotient Maps by Isometries

Foundational definitions for the formalization of Suyoung Choi and Tao Gong,
*On Sections of Quotient maps by Isometries* (`arXiv:2609.26452`):

1. **Strict fundamental domains and continuous sections**: `IsStrictFundamentalDomain`,
   `HasContinuousSection`, and their equivalence
   `hasContinuousSection_iff_exists_isStrictFundamentalDomain`.
2. **Smooth isometric Riemannian group actions**: `IsIsometricRiemannianAction`, linking a
   group action `MulAction G M` on a smooth Riemannian manifold `(M, I)` to
   `TauCeti.RiemannianIsometry`.
3. **Reflections and reflection subgroups**: `IsReflectionOver`, `reflectionSubgroup`,
   `IsGeneratedByReflections`, and `IsDissectingReflection`.
4. **Euclidean and lattice definitions**: `IsRationalPolyhedralCone`,
   `IsDiscreteStrictFundamentalDomain`, and `IsWeylGroupOnLattice`.

## Main declarations

* `Papers.arxiv_2609_26452.IsStrictFundamentalDomain`
* `Papers.arxiv_2609_26452.HasContinuousSection`
* `Papers.arxiv_2609_26452.hasContinuousSection_iff_exists_isStrictFundamentalDomain`
* `Papers.arxiv_2609_26452.IsIsometricRiemannianAction`
* `Papers.arxiv_2609_26452.IsReflectionOver`
* `Papers.arxiv_2609_26452.reflectionSubgroup`
* `Papers.arxiv_2609_26452.IsGeneratedByReflections`
* `Papers.arxiv_2609_26452.IsDissectingReflection`
* `Papers.arxiv_2609_26452.IsRationalPolyhedralCone`
* `Papers.arxiv_2609_26452.IsDiscreteStrictFundamentalDomain`
* `Papers.arxiv_2609_26452.IsWeylGroupOnLattice`

## Source correspondence

* `main.tex`,  (lines 56–76):
  `IsStrictFundamentalDomain`, `HasContinuousSection`,
  `hasContinuousSection_iff_exists_isStrictFundamentalDomain`, `IsReflectionOver`.
* `main.tex`,  (lines 167–171):
  `reflectionSubgroup`, `IsGeneratedByReflections`.
* `main.tex`,  (lines 223–255):
  `IsDissectingReflection`, `IsRationalPolyhedralCone`, `IsDiscreteStrictFundamentalDomain`,
  `IsWeylGroupOnLattice`.

## Formalization Notes

None.
-/

@[expose] public section

open Bundle Function Manifold Set Topology
open scoped ContDiff Manifold

namespace Papers.arxiv_2609_26452

/-! ### 1. Strict Fundamental Domains and Continuous Sections -/

section TopologicalQuotient

variable (G : Type*) {M : Type*} [Group G] [MulAction G M] [TopologicalSpace M]

/-- The orbit projection map `q : M → M / G`. -/
abbrev orbitProj : M → MulAction.orbitRel.Quotient G M :=
  Quotient.mk (MulAction.orbitRel G M)

/-- A subset `D ⊆ M` is a **strict fundamental domain** for the `G`-action on `M` if the
restriction of the orbit quotient map `q : M → M / G` to `D` is a homeomorphism. -/
def IsStrictFundamentalDomain (D : Set M) : Prop :=
  ∃ e : D ≃ₜ MulAction.orbitRel.Quotient G M, ∀ x : D, e x = orbitProj G x.1

variable (M) in
/-- The orbit quotient map `q : M → M / G` **admits a continuous section** if there exists a
continuous map `s : M / G → M` with `q (s y) = y` for all `y : M / G`. -/
def HasContinuousSection : Prop :=
  ∃ s : MulAction.orbitRel.Quotient G M → M,
    Continuous s ∧ ∀ y : MulAction.orbitRel.Quotient G M, orbitProj G (s y) = y

/-- Definitional characterization of `IsStrictFundamentalDomain`. -/
theorem isStrictFundamentalDomain_iff (D : Set M) :
    IsStrictFundamentalDomain G D ↔
      ∃ e : D ≃ₜ MulAction.orbitRel.Quotient G M, ∀ x : D, e x = orbitProj G x.1 :=
  Iff.rfl

/-- Definitional characterization of `HasContinuousSection`. -/
theorem hasContinuousSection_iff :
    HasContinuousSection G M ↔
      ∃ s : MulAction.orbitRel.Quotient G M → M,
        Continuous s ∧ ∀ y : MulAction.orbitRel.Quotient G M, orbitProj G (s y) = y :=
  Iff.rfl

/-- Every point of `M` has an orbit representative in a strict fundamental domain `D`. -/
theorem IsStrictFundamentalDomain.exists_smul_mem {D : Set M}
    (hD : IsStrictFundamentalDomain G D) (x : M) :
    ∃ g : G, g • x ∈ D := by
  obtain ⟨e, he⟩ := hD
  let d : D := e.symm (orbitProj G x)
  have hd : orbitProj G d.1 = orbitProj G x := by
    rw [← he d]
    exact e.apply_symm_apply _
  have hrel : MulAction.orbitRel G M d.1 x := Quotient.exact hd
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hrel
  obtain ⟨g, hg⟩ := hrel
  exact ⟨g, hg ▸ d.2⟩

/-- Distinct points of a strict fundamental domain `D` lie in distinct `G`-orbits. -/
theorem IsStrictFundamentalDomain.eq_of_smul_eq {D : Set M}
    (hD : IsStrictFundamentalDomain G D) {d₁ d₂ : M} (hd₁ : d₁ ∈ D) (hd₂ : d₂ ∈ D)
    {g : G} (hg : g • d₁ = d₂) :
    d₁ = d₂ := by
  obtain ⟨e, he⟩ := hD
  have hq : orbitProj G d₁ = orbitProj G d₂ :=
    Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g⁻¹, inv_smul_eq_iff.mpr hg.symm⟩)
  have heq : (⟨d₁, hd₁⟩ : D) = ⟨d₂, hd₂⟩ :=
    e.injective (by rw [he, he]; exact hq)
  exact congrArg Subtype.val heq

/-- If `s : M / G → M` is a continuous section of the orbit projection, its range `Set.range s` is
a strict fundamental domain. -/
theorem isStrictFundamentalDomain_range_of_section
    {s : MulAction.orbitRel.Quotient G M → M}
    (hs_cont : Continuous s)
    (hs_sec : ∀ y : MulAction.orbitRel.Quotient G M, orbitProj G (s y) = y) :
    IsStrictFundamentalDomain G (Set.range s) := by
  refine ⟨{
    toFun := fun x ↦ orbitProj G x.1
    invFun := fun y ↦ ⟨s y, y, rfl⟩
    left_inv := fun ⟨_, y, hy⟩ ↦ Subtype.ext (by simp [← hy, hs_sec y])
    right_inv := fun y ↦ hs_sec y
    continuous_toFun := continuous_quotient_mk'.comp continuous_subtype_val
    continuous_invFun := hs_cont.subtype_mk _
  }, fun _ ↦ rfl⟩

/-- A strict fundamental domain induces a continuous section of the orbit projection. -/
theorem IsStrictFundamentalDomain.hasContinuousSection {D : Set M}
    (hD : IsStrictFundamentalDomain G D) :
    HasContinuousSection G M := by
  obtain ⟨e, he⟩ := hD
  refine ⟨fun y ↦ (e.symm y).1, continuous_subtype_val.comp e.symm.continuous, fun y ↦ ?_⟩
  rw [← he (e.symm y)]
  exact e.apply_symm_apply y

/-- A strict fundamental domain exists if and only if the orbit projection `q : M → M / G`
admits a continuous section. -/
theorem hasContinuousSection_iff_exists_isStrictFundamentalDomain :
    HasContinuousSection G M ↔ ∃ D : Set M, IsStrictFundamentalDomain G D := by
  refine ⟨fun ⟨s, hs_cont, hs_sec⟩ ↦ ⟨Set.range s,
    isStrictFundamentalDomain_range_of_section G hs_cont hs_sec⟩,
    fun ⟨_, hD⟩ ↦ hD.hasContinuousSection⟩

/-- In a Hausdorff space, the range of a continuous section of `q : M → M / G` is closed. -/
theorem isClosed_range_of_section [T2Space M]
    {s : MulAction.orbitRel.Quotient G M → M}
    (hs_cont : Continuous s)
    (hs_sec : ∀ y : MulAction.orbitRel.Quotient G M, orbitProj G (s y) = y) :
    IsClosed (Set.range s) := by
  have heq : Set.range s = {x : M | s (orbitProj G x) = x} := by
    ext x
    refine ⟨?_, fun hx ↦ ⟨orbitProj G x, hx⟩⟩
    rintro ⟨y, rfl⟩
    simp [hs_sec y]
  rw [heq]
  exact isClosed_eq (hs_cont.comp continuous_quotient_mk') continuous_id

end TopologicalQuotient

/-! ### 2. Smooth Isometric Riemannian Actions and Reflections -/

section IsometricAction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} {M : Type*} [Group G] [MulAction G M]
  [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

variable (I G M) in
/-- A group `G` acts by smooth Riemannian isometries on `(M, I)` if every element `g : G` acts as
the underlying map of a `TauCeti.RiemannianIsometry I I M M`. -/
structure IsIsometricRiemannianAction : Prop where
  /-- Each `g : G` is realized by a smooth Riemannian isometry of `(M, I)`. -/
  exists_riemannianIsometry :
    ∀ g : G, ∃ Φ : TauCeti.RiemannianIsometry I I M M, ∀ x : M, Φ x = g • x

/-- Extract the `TauCeti.RiemannianIsometry` realizing `g : G` under
`IsIsometricRiemannianAction I G M`. -/
noncomputable def IsIsometricRiemannianAction.toRiemannianIsometry
    (hact : IsIsometricRiemannianAction I G M) (g : G) :
    TauCeti.RiemannianIsometry I I M M :=
  (hact.exists_riemannianIsometry g).choose

@[simp]
theorem IsIsometricRiemannianAction.toRiemannianIsometry_apply
    (hact : IsIsometricRiemannianAction I G M) (g : G) (x : M) :
    hact.toRiemannianIsometry g x = g • x :=
  (hact.exists_riemannianIsometry g).choose_spec x

/-- Under `IsIsometricRiemannianAction`, each element `g : G` acts smoothly on `M`. -/
theorem IsIsometricRiemannianAction.contMDiff
    (hact : IsIsometricRiemannianAction I G M) (g : G) :
    ContMDiff I I ∞ (fun x : M ↦ g • x) := by
  have hfun : (fun x : M ↦ g • x) = ⇑(hact.toRiemannianIsometry g) :=
    funext fun x ↦ (hact.toRiemannianIsometry_apply g x).symm
  rw [hfun]
  exact (hact.toRiemannianIsometry g).contMDiff

/-- Under `IsIsometricRiemannianAction`, each element `g : G` acts continuously on `M`. -/
theorem IsIsometricRiemannianAction.continuousConstSMul
    (hact : IsIsometricRiemannianAction I G M) :
    ContinuousConstSMul G M :=
  ⟨fun g ↦ (hact.contMDiff g).continuous⟩

end IsometricAction

section RiemannianReflections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (G : Type*) (M : Type*) [Group G] [MulAction G M]
  [TopologicalSpace M] [ChartedSpace H M]

/-- An element `r : G` is a **reflection over `M`** if `dim M ≥ 1` and some connected component
of the fixed-point set `MulAction.fixedBy M r` is a smooth embedded submanifold of codimension `1`
(dimension `finrank ℝ E - 1`). -/
def IsReflectionOver (r : G) : Prop :=
  1 ≤ Module.finrank ℝ E ∧
    ∃ x ∈ MulAction.fixedBy M r,
      Manifold.IsEmbeddedSubmanifold I ∞ (Module.finrank ℝ E - 1)
        (connectedComponentIn (MulAction.fixedBy M r) x)

/-- Unfolding characterization of `IsReflectionOver`. -/
theorem isReflectionOver_iff (r : G) :
    IsReflectionOver I G M r ↔
      1 ≤ Module.finrank ℝ E ∧
        ∃ x ∈ MulAction.fixedBy M r,
          Manifold.IsEmbeddedSubmanifold I ∞ (Module.finrank ℝ E - 1)
            (connectedComponentIn (MulAction.fixedBy M r) x) :=
  Iff.rfl

/-- The **reflection subgroup** `W ≤ G`, generated by all elements `r : G` that are reflections
over `M`. -/
def reflectionSubgroup : Subgroup G :=
  Subgroup.closure {r : G | IsReflectionOver I G M r}

/-- Defining formula for `reflectionSubgroup`. -/
theorem reflectionSubgroup_def :
    reflectionSubgroup I G M = Subgroup.closure {r : G | IsReflectionOver I G M r} :=
  rfl

/-- `G` is **generated by reflections** over `M` if `reflectionSubgroup I G M = ⊤`. -/
def IsGeneratedByReflections : Prop :=
  reflectionSubgroup I G M = ⊤

/-- Unfolding characterization of `IsGeneratedByReflections`. -/
theorem isGeneratedByReflections_iff :
    IsGeneratedByReflections I G M ↔ reflectionSubgroup I G M = ⊤ :=
  Iff.rfl

/-- Every reflection `r : G` over `M` belongs to `reflectionSubgroup I G M`. -/
theorem mem_reflectionSubgroup_of_isReflectionOver {r : G} (hr : IsReflectionOver I G M r) :
    r ∈ reflectionSubgroup I G M :=
  Subgroup.subset_closure hr

/-- A reflection `r : G` over `M` is **dissecting** if the complement `M \ M^r` of its
fixed-point set is not connected. -/
def IsDissectingReflection (r : G) : Prop :=
  IsReflectionOver I G M r ∧ ¬ ConnectedSpace ((MulAction.fixedBy M r)ᶜ : Set M)

/-- Unfolding characterization of `IsDissectingReflection`. -/
theorem isDissectingReflection_iff (r : G) :
    IsDissectingReflection I G M r ↔
      IsReflectionOver I G M r ∧ ¬ ConnectedSpace ((MulAction.fixedBy M r)ᶜ : Set M) :=
  Iff.rfl

end RiemannianReflections

/-! ### 3. Euclidean and Lattice Definitions for Section 3 -/

section EuclideanAndLattice

/-- A subset `D ⊆ ℝⁿ` (`EuclideanSpace ℝ (Fin n)`) is a **rational polyhedral cone** if it is
cut out by finitely many homogeneous linear inequalities with rational coefficients. -/
def IsRationalPolyhedralCone (n : ℕ) (D : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ (m : ℕ) (A : Fin m → Fin n → ℚ),
    D = {x : EuclideanSpace ℝ (Fin n) |
      ∀ i : Fin m, 0 ≤ ∑ j : Fin n, (A i j : ℝ) * x.ofLp j}

/-- Unfolding characterization of `IsRationalPolyhedralCone`. -/
theorem isRationalPolyhedralCone_iff (n : ℕ) (D : Set (EuclideanSpace ℝ (Fin n))) :
    IsRationalPolyhedralCone n D ↔
      ∃ (m : ℕ) (A : Fin m → Fin n → ℚ),
        D = {x : EuclideanSpace ℝ (Fin n) |
          ∀ i : Fin m, 0 ≤ ∑ j : Fin n, (A i j : ℝ) * x.ofLp j} :=
  Iff.rfl

/-- A subset `S` of a `G`-invariant subset `L` is a **discrete strict fundamental domain** for
the `G`-action on `L` if the restriction of the orbit projection `L → L / G` to `S` is
bijective. -/
def IsDiscreteStrictFundamentalDomain (G : Type*) {X : Type*} [Group G] [MulAction G X]
    (L : SubMulAction G X) (S : Set L) : Prop :=
  Function.Bijective (S.domRestrict (Quotient.mk (MulAction.orbitRel G L)))

/-- Unfolding characterization of `IsDiscreteStrictFundamentalDomain`. -/
theorem isDiscreteStrictFundamentalDomain_iff (G : Type*) {X : Type*} [Group G] [MulAction G X]
    (L : SubMulAction G X) (S : Set L) :
    IsDiscreteStrictFundamentalDomain G L S ↔
      Function.Bijective (S.domRestrict (Quotient.mk (MulAction.orbitRel G L))) :=
  Iff.rfl

/-- A subgroup `G ≤ O(ℝⁿ)` is a **Weyl group** (with respect to the standard integer lattice `ℤⁿ`)
if `G` is generated by linear hyperplane reflections (`EuclideanGeometry.IsLinearReflectionGroup`)
and preserves the integer lattice `ℤⁿ`. -/
def IsWeylGroupOnLattice (n : ℕ)
    (G : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) : Prop :=
  EuclideanGeometry.IsLinearReflectionGroup G ∧
    ∀ (g : G) (x : EuclideanSpace ℝ (Fin n)),
      (∀ i : Fin n, ∃ z : ℤ, x.ofLp i = z) →
        ∀ i : Fin n, ∃ z : ℤ, (g.1 x).ofLp i = z

/-- Unfolding characterization of `IsWeylGroupOnLattice`. -/
theorem isWeylGroupOnLattice_iff (n : ℕ)
    (G : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) :
    IsWeylGroupOnLattice n G ↔
      EuclideanGeometry.IsLinearReflectionGroup G ∧
        ∀ (g : G) (x : EuclideanSpace ℝ (Fin n)),
          (∀ i : Fin n, ∃ z : ℤ, x.ofLp i = z) →
            ∀ i : Fin n, ∃ z : ℤ, (g.1 x).ofLp i = z :=
  Iff.rfl

end EuclideanAndLattice

end Papers.arxiv_2609_26452
