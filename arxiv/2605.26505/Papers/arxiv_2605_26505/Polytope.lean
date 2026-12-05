module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishna Narayanan, Tamon Stephen, "A note
   on the exact partition polytope of Frieze and Teng", arXiv:2605.26505,
   https://arxiv.org/abs/2605.26505. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimplePolytope.NormalFan
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Filter.AtTopBot.Archimedean
import TauCeti.Analysis.Convex.Polyhedron.Extreme
import TauCeti.LinearAlgebra.AffineSpace.Codimension

/-!
# $\mathcal{H}$-Polytopes, Facets, Simplicity, and Vertex Degeneracy

General convex-geometric definitions and theorems for finite-dimensional $\mathcal{H}$-polytopes
(`GeomHPolytope F d`), covering ray-free boundedness, polytope dimension, vertices via extreme
points, active constraint counts, irredundant facets, vertex degeneracy, degenerate polytopes,
and simple polytopes.

## Main declarations

- `isBounded_carrier_iff_no_ray`: equivalence between `Bornology.IsBounded P.carrier` and absence
  of rays $\{x + t y \mid t \ge 0\}$ ($y \ne 0$).
- `polytopeDim`, `polytopeDim_eq_of_strictInterior_nonempty`: affine dimension of an
  $\mathcal{H}$-polytope and full-dimensionality when the strict interior is nonempty.
- `polytopeVertices`, `mem_polytopeVertices_iff`,
  `dim_le_card_activeFacets_of_mem_polytopeVertices`,
  `polytopeVertices_eq_vertices_of_isCompactSimpleHPolytope`,
  `activeFacets_injective_on_polytopeVertices`, `instFintypePolytopeVertices`: vertices as extreme
  points, characterization via active constraint kernels, the lower bound
  $d \le |\mathrm{activeFacets}(v)|$, finiteness, and agreement with `GeomHPolytope.vertices` on
  compact simple $\mathcal{H}$-polytopes.
- `isExtreme_faceSet`, `IsIrredundantFacet`, `IsDegenerateVertex`, `IsDegenerateHPolytope`,
  `IsSimpleHPolytope`, `not_isSimpleHPolytope_iff_exists_isDegenerateVertex`,
  `isDegenerateHPolytope_iff_not_isSimpleHPolytope`,
  `isCompactSimpleHPolytope_iff_isSimpleHPolytope`,
  `polytopeDim_facet_eq_sub_one`, `facet_injective_of_isIrredundantFacet`:
  extremality of face slices, simplicity, vertex and polytope degeneracy, and facet
  dimension/distinctness under irredundancy.

## Source correspondence

- `main_1_.tex` (`arXiv:2605.26505v1`): Section 2 (lines 152--197).

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2605_26505

section GeneralPolytope

variable {F : Type*} {d : ℕ}

private noncomputable def negDotFunctional (v : Fin d → ℝ) : Module.Dual ℝ (Fin d → ℝ) where
  toFun x := -(v ⬝ᵥ x)
  map_add' x y := by simp only [dotProduct_add]; ring
  map_smul' a x := by simp [dotProduct_smul]

@[simp]
private lemma negDotFunctional_apply (v x : Fin d → ℝ) :
    negDotFunctional v x = -(v ⬝ᵥ x) := rfl

private lemma carrier_eq_tauCeti_polyhedron (P : GeomHPolytope F d) :
    P.carrier = TauCeti.polyhedron (fun f ↦ negDotFunctional (P.normal f)) (-P.bound) := by
  ext x
  simp [GeomHPolytope.mem_carrier_iff, TauCeti.mem_polyhedron]

private lemma activeFacets_eq_tauCeti_activeSet [Fintype F] (P : GeomHPolytope F d)
    (x : Fin d → ℝ) :
    (P.activeFacets x : Set F) =
      TauCeti.activeSet (fun f ↦ negDotFunctional (P.normal f)) (-P.bound) x := by
  ext f
  simp [GeomHPolytope.mem_activeFacets_iff, TauCeti.mem_activeSet, neg_inj]

/-- Every face slice `P.faceSet σ` is an extreme subset of `P.carrier`. -/
theorem isExtreme_faceSet (P : GeomHPolytope F d) (σ : Finset F) :
    IsExtreme ℝ P.carrier (P.faceSet σ) := by
  rw [carrier_eq_tauCeti_polyhedron]
  have hfeq : P.faceSet σ =
      TauCeti.polyhedron (fun f ↦ negDotFunctional (P.normal f)) (-P.bound) ∩
        {x | (σ : Set F) ⊆ TauCeti.activeSet (fun f ↦ negDotFunctional (P.normal f))
          (-P.bound) x} := by
    ext x
    simp [GeomHPolytope.mem_faceSet_iff, TauCeti.mem_polyhedron, TauCeti.mem_activeSet,
      Set.subset_def, neg_inj]
  rw [hfeq]
  exact TauCeti.isExtreme_polyhedron_inter_setOf_subset_activeSet (σ : Set F)

/-- The dimension of an $\mathcal{H}$-polytope `P`, defined as the dimension of its affine hull. -/
noncomputable def polytopeDim (P : GeomHPolytope F d) : ℕ :=
  Module.finrank ℝ (vectorSpan ℝ P.carrier)

lemma polytopeDim_def (P : GeomHPolytope F d) :
    polytopeDim P = Module.finrank ℝ (vectorSpan ℝ P.carrier) := by rfl

lemma polytopeDim_le (P : GeomHPolytope F d) : polytopeDim P ≤ d := by
  rw [polytopeDim_def]
  exact (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ)

private lemma continuous_dot (v : Fin d → ℝ) : Continuous (fun x : Fin d → ℝ ↦ v ⬝ᵥ x) := by
  let L : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ v ⬝ᵥ x
      map_add' := fun x y ↦ dotProduct_add v x y
      map_smul' := fun a x ↦ by simp [dotProduct_smul] }
  exact L.continuous_of_finiteDimensional

/-- If `P` has a nonempty strict interior, then `P.carrier` is full-dimensional
(`polytopeDim P = d`). -/
theorem polytopeDim_eq_of_strictInterior_nonempty [Finite F] (P : GeomHPolytope F d)
    (hint : P.strictInterior.Nonempty) : polytopeDim P = d := by
  obtain ⟨x₀, hx₀⟩ := hint
  have hopen : IsOpen P.strictInterior := by
    have heq : P.strictInterior =
        ⋂ f : F, {x : Fin d → ℝ | P.normal f ⬝ᵥ x < P.bound f} := by
      ext x; simp [GeomHPolytope.mem_strictInterior_iff]
    rw [heq]
    exact isOpen_iInter_of_finite fun f ↦
      isOpen_lt (continuous_dot (P.normal f)) continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x₀ hx₀
  have hspan_top : vectorSpan ℝ P.carrier = ⊤ := by
    rw [eq_top_iff]
    intro v _
    by_cases hv : v = 0
    · subst hv; exact Submodule.zero_mem _
    · have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
      set t : ℝ := r / (2 * ‖v‖)
      have ht : 0 < t := div_pos hr (by positivity)
      have hmem_ball : x₀ + t • v ∈ Metric.ball x₀ r := by
        rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg ht.le]
        have hcalc : t * ‖v‖ = r / 2 := by dsimp only [t]; field_simp
        linarith
      have hx₁ : x₀ + t • v ∈ P.carrier := P.strictInterior_subset_carrier (hball hmem_ball)
      have hx₀P : x₀ ∈ P.carrier := P.strictInterior_subset_carrier hx₀
      have hvsub : (x₀ + t • v) -ᵥ x₀ ∈ vectorSpan ℝ P.carrier :=
        vsub_mem_vectorSpan ℝ hx₁ hx₀P
      rw [vsub_eq_sub, add_sub_cancel_left] at hvsub
      have hsmul : t⁻¹ • (t • v) ∈ vectorSpan ℝ P.carrier :=
        Submodule.smul_mem _ t⁻¹ hvsub
      rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at hsmul
  rw [polytopeDim_def, hspan_top, finrank_top, Module.finrank_fin_fun]

/-- The set of vertices of an $\mathcal{H}$-polytope `P`, defined as the extreme points of
`P.carrier`. -/
def polytopeVertices (P : GeomHPolytope F d) : Set (Fin d → ℝ) :=
  Set.extremePoints ℝ P.carrier

lemma polytopeVertices_def (P : GeomHPolytope F d) :
    polytopeVertices P = Set.extremePoints ℝ P.carrier := by rfl

@[simp, grind =]
lemma mem_polytopeVertices_iff_mem_extremePoints {P : GeomHPolytope F d} {v : Fin d → ℝ} :
    v ∈ polytopeVertices P ↔ v ∈ Set.extremePoints ℝ P.carrier := Iff.rfl

/-- A point `v` is a vertex of `P` if and only if `v ∈ P.carrier` and the active constraint normals
at `v` annihilate only `0`. -/
theorem mem_polytopeVertices_iff [Fintype F] {P : GeomHPolytope F d} {v : Fin d → ℝ} :
    v ∈ polytopeVertices P ↔
      v ∈ P.carrier ∧ ∀ w : Fin d → ℝ, (∀ f ∈ P.activeFacets v, P.normal f ⬝ᵥ w = 0) → w = 0 := by
  rw [mem_polytopeVertices_iff_mem_extremePoints, carrier_eq_tauCeti_polyhedron,
    TauCeti.mem_extremePoints_polyhedron_iff, ← carrier_eq_tauCeti_polyhedron]
  refine and_congr_right fun _ ↦ ?_
  simp only [← activeFacets_eq_tauCeti_activeSet, SetLike.mem_coe, negDotFunctional_apply,
    neg_eq_zero]

/-- At any vertex `v` of `P`, at least `d` constraints are active. -/
theorem dim_le_card_activeFacets_of_mem_polytopeVertices [Fintype F]
    {P : GeomHPolytope F d} {v : Fin d → ℝ} (hv : v ∈ polytopeVertices P) :
    d ≤ (P.activeFacets v).card := by
  obtain ⟨_, hker⟩ := mem_polytopeVertices_iff.mp hv
  let L : (Fin d → ℝ) →ₗ[ℝ] (P.activeFacets v → ℝ) :=
    { toFun := fun w f ↦ P.normal f.1 ⬝ᵥ w
      map_add' := fun x y ↦ by ext f; simp [dotProduct_add]
      map_smul' := fun a x ↦ by ext f; simp [dotProduct_smul] }
  have hbot : LinearMap.ker L = ⊥ := by
    rw [eq_bot_iff]
    intro w hw
    rw [Submodule.mem_bot]
    refine hker w fun f hf ↦ ?_
    exact congr_fun (LinearMap.mem_ker.mp hw) ⟨f, hf⟩
  have h1 := L.finrank_range_add_finrank_ker
  rw [hbot, finrank_bot, add_zero] at h1
  have h2 : Module.finrank ℝ (LinearMap.range L) ≤
      Module.finrank ℝ (P.activeFacets v → ℝ) := Submodule.finrank_le _
  rw [Module.finrank_fintype_fun_eq_card] at h1
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h2
  rw [Fintype.card_fin] at h1
  omega

/-- A constraint `f : F` defines an irredundant facet of `P` if some point of `P.carrier` has
`f` as its unique active constraint. -/
def IsIrredundantFacet [Fintype F] (P : GeomHPolytope F d) (f : F) : Prop :=
  ∃ x ∈ P.carrier, P.activeFacets x = {f}

lemma isIrredundantFacet_def [Fintype F] (P : GeomHPolytope F d) (f : F) :
    IsIrredundantFacet P f = (∃ x ∈ P.carrier, P.activeFacets x = {f}) := by rfl

@[simp, grind =]
lemma isIrredundantFacet_iff [Fintype F] {P : GeomHPolytope F d} {f : F} :
    IsIrredundantFacet P f ↔ ∃ x ∈ P.carrier, P.activeFacets x = {f} := Iff.rfl

/-- Distinct irredundant constraint labels define distinct facet subsets of `P`. -/
theorem facet_injective_of_isIrredundantFacet [Fintype F] {P : GeomHPolytope F d}
    {f₁ f₂ : F} (h₁ : IsIrredundantFacet P f₁) (h₂ : IsIrredundantFacet P f₂) :
    P.facet f₁ = P.facet f₂ ↔ f₁ = f₂ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; rfl⟩
  obtain ⟨x, hxP, hact⟩ := h₁
  have hx1 : x ∈ P.facet f₁ := GeomHPolytope.mem_facet_iff.mpr
    ⟨hxP, GeomHPolytope.mem_activeFacets_iff.mp (hact ▸ Finset.mem_singleton_self f₁)⟩
  rw [heq] at hx1
  have hf2 : f₂ ∈ P.activeFacets x :=
    GeomHPolytope.mem_activeFacets_iff.mpr (GeomHPolytope.mem_facet_iff.mp hx1).2
  rw [hact, Finset.mem_singleton] at hf2
  exact hf2.symm

/-- When `P` has nonempty strict interior, every irredundant facet `P.facet f` has affine
dimension `d - 1`. -/
theorem polytopeDim_facet_eq_sub_one [Fintype F] {P : GeomHPolytope F d}
    (hint : P.strictInterior.Nonempty) {f : F} (hf : IsIrredundantFacet P f) :
    Module.finrank ℝ (vectorSpan ℝ (P.facet f)) + 1 = d := by
  obtain ⟨x₀, hx₀⟩ := hint
  obtain ⟨x₁, hx₁P, hact⟩ := hf
  have hx₁_eq : P.normal f ⬝ᵥ x₁ = P.bound f :=
    GeomHPolytope.mem_activeFacets_iff.mp (hact ▸ Finset.mem_singleton_self f)
  have hx₁f : x₁ ∈ P.facet f := GeomHPolytope.mem_facet_iff.mpr ⟨hx₁P, hx₁_eq⟩
  have hfinF : Finite F := Finite.of_fintype F
  have hdimP : Module.finrank ℝ (affineSpan ℝ P.carrier).direction = d := by
    rw [direction_affineSpan]
    exact polytopeDim_eq_of_strictInterior_nonempty P ⟨x₀, hx₀⟩
  let g : (Fin d → ℝ) →ᵃ[ℝ] ℝ :=
    { toFun := fun x ↦ P.normal f ⬝ᵥ x - P.bound f
      linear :=
        { toFun := fun x ↦ P.normal f ⬝ᵥ x
          map_add' := fun x y ↦ dotProduct_add _ x y
          map_smul' := fun a x ↦ by simp [dotProduct_smul] }
      map_vadd' := fun p v ↦ by simp [dotProduct_add]; ring }
  have hfacet_eq : P.facet f = {x ∈ P.carrier | g x = 0} := by
    ext x
    simp [GeomHPolytope.mem_facet_iff, g, sub_eq_zero]
  have hlt : Module.finrank ℝ (affineSpan ℝ (P.facet f)).direction < d := by
    have hlt_sub : Module.finrank ℝ (affineSpan ℝ {x ∈ P.carrier | g x = 0}).direction <
        Module.finrank ℝ (affineSpan ℝ P.carrier).direction := by
      have : FiniteDimensional ℝ (affineSpan ℝ P.carrier).direction := inferInstance
      exact g.finrank_direction_inter_zero_lt ⟨x₁, hfacet_eq ▸ hx₁f⟩
        ⟨x₀, P.strictInterior_subset_carrier hx₀,
          sub_ne_zero.mpr (GeomHPolytope.mem_strictInterior_iff.mp hx₀ f).ne⟩
    rw [← hfacet_eq, hdimP] at hlt_sub
    exact hlt_sub
  have hslack : ∀ f' ≠ f, P.normal f' ⬝ᵥ x₁ < P.bound f' := fun f' hf' ↦
    (GeomHPolytope.mem_carrier_iff.mp hx₁P f').lt_of_ne fun heq ↦
      hf' (Finset.mem_singleton.mp (hact ▸ GeomHPolytope.mem_activeFacets_iff.mpr heq))
  have hge : d - 1 ≤ Module.finrank ℝ (affineSpan ℝ (P.facet f)).direction := by
    have hnf0 : P.normal f ≠ 0 := by
      intro hz
      have h0 := GeomHPolytope.mem_strictInterior_iff.mp hx₀ f
      rw [hz, zero_dotProduct] at h0
      have h1 := hx₁_eq
      rw [hz, zero_dotProduct] at h1
      linarith
    have hker_dim : Module.finrank ℝ g.linear.ker + 1 = d := by
      have hk := Module.Dual.finrank_ker_add_one_of_ne_zero
        (show g.linear ≠ 0 from fun hz ↦ hnf0 (by
          ext i
          have := congr_fun (congr_arg DFunLike.coe hz) (Pi.single i 1)
          simpa [g] using this))
      rwa [Module.finrank_fin_fun] at hk
    have hle_dir : g.linear.ker ≤ (affineSpan ℝ (P.facet f)).direction := by
      intro w hw
      rw [LinearMap.mem_ker] at hw
      have hdotw : P.normal f ⬝ᵥ w = 0 := hw
      by_cases hw0 : w = 0
      · subst hw0; exact Submodule.zero_mem _
      · have hopen_other : IsOpen {x : Fin d → ℝ | ∀ f' ≠ f, P.normal f' ⬝ᵥ x < P.bound f'} := by
          have heq : {x : Fin d → ℝ | ∀ f' ≠ f, P.normal f' ⬝ᵥ x < P.bound f'} =
              ⋂ f' : {f' : F // f' ≠ f}, {x : Fin d → ℝ | P.normal f'.1 ⬝ᵥ x < P.bound f'.1} := by
            ext x; simp
          rw [heq]
          exact isOpen_iInter_of_finite fun f' ↦
            isOpen_lt (continuous_dot (P.normal f'.1)) continuous_const
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen_other x₁ hslack
        have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw0
        set t : ℝ := r / (2 * ‖w‖)
        have ht : 0 < t := div_pos hr (by positivity)
        have hmem_ball : x₁ + t • w ∈ Metric.ball x₁ r := by
          rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg ht.le]
          have hcalc : t * ‖w‖ = r / 2 := by dsimp only [t]; field_simp
          linarith
        have hx2f : x₁ + t • w ∈ P.facet f := by
          refine GeomHPolytope.mem_facet_iff.mpr ⟨GeomHPolytope.mem_carrier_iff.mpr fun f' ↦ ?_, ?_⟩
          · by_cases hf' : f' = f
            · subst hf'
              rw [dotProduct_add, dotProduct_smul, hdotw, smul_eq_mul, mul_zero, add_zero]
              exact hx₁_eq.le
            · exact (hball hmem_ball f' hf').le
          · rw [dotProduct_add, dotProduct_smul, hdotw, smul_eq_mul, mul_zero, add_zero, hx₁_eq]
        rw [direction_affineSpan]
        have hvsub : (x₁ + t • w) -ᵥ x₁ ∈ vectorSpan ℝ (P.facet f) :=
          vsub_mem_vectorSpan ℝ hx2f hx₁f
        rw [vsub_eq_sub, add_sub_cancel_left] at hvsub
        have hsmul := Submodule.smul_mem _ t⁻¹ hvsub
        rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at hsmul
    have hfin := Submodule.finrank_mono hle_dir
    omega
  rw [direction_affineSpan] at hlt hge
  have hd_pos : 0 < d := by
    by_contra! hd0
    have hd_eq : d = 0 := by omega
    subst hd_eq
    have h0 := GeomHPolytope.mem_strictInterior_iff.mp hx₀ f
    have h1 := hx₁_eq
    have hzero : P.normal f = 0 := by ext i; exact Fin.elim0 i
    rw [hzero, zero_dotProduct] at h0 h1
    linarith
  omega

/-- A vertex `v` of `P` is *degenerate* if more than `polytopeDim P` constraints of `P` are
active at `v`. -/
def IsDegenerateVertex [Fintype F] (P : GeomHPolytope F d) (v : Fin d → ℝ) : Prop :=
  v ∈ polytopeVertices P ∧ polytopeDim P < (P.activeFacets v).card

lemma isDegenerateVertex_def [Fintype F] (P : GeomHPolytope F d) (v : Fin d → ℝ) :
    IsDegenerateVertex P v = (v ∈ polytopeVertices P ∧ polytopeDim P < (P.activeFacets v).card) :=
  by rfl

@[simp, grind =]
lemma isDegenerateVertex_iff [Fintype F] {P : GeomHPolytope F d} {v : Fin d → ℝ} :
    IsDegenerateVertex P v ↔ v ∈ polytopeVertices P ∧ polytopeDim P < (P.activeFacets v).card :=
  Iff.rfl

/-- An $\mathcal{H}$-polytope `P` is *degenerate* if it contains at least one degenerate vertex. -/
def IsDegenerateHPolytope [Fintype F] (P : GeomHPolytope F d) : Prop :=
  ∃ v, IsDegenerateVertex P v

lemma isDegenerateHPolytope_def [Fintype F] (P : GeomHPolytope F d) :
    IsDegenerateHPolytope P = (∃ v, IsDegenerateVertex P v) := by rfl

@[simp, grind =]
lemma isDegenerateHPolytope_iff [Fintype F] {P : GeomHPolytope F d} :
    IsDegenerateHPolytope P ↔ ∃ v, IsDegenerateVertex P v := Iff.rfl

/-- An $\mathcal{H}$-polytope `P` is *simple* if every vertex of `P` lies on exactly
`polytopeDim P` active constraints. -/
def IsSimpleHPolytope [Fintype F] (P : GeomHPolytope F d) : Prop :=
  ∀ v ∈ polytopeVertices P, (P.activeFacets v).card = polytopeDim P

lemma isSimpleHPolytope_def [Fintype F] (P : GeomHPolytope F d) :
    IsSimpleHPolytope P = (∀ v ∈ polytopeVertices P, (P.activeFacets v).card = polytopeDim P) :=
  by rfl

@[simp, grind =]
lemma isSimpleHPolytope_iff [Fintype F] {P : GeomHPolytope F d} :
    IsSimpleHPolytope P ↔ ∀ v ∈ polytopeVertices P, (P.activeFacets v).card = polytopeDim P :=
  Iff.rfl

/-- An $\mathcal{H}$-polytope fails to be simple if and only if it admits a degenerate vertex. -/
theorem not_isSimpleHPolytope_iff_exists_isDegenerateVertex [Fintype F]
    (P : GeomHPolytope F d) :
    ¬ IsSimpleHPolytope P ↔ ∃ v, IsDegenerateVertex P v := by
  rw [isSimpleHPolytope_iff]
  push Not
  refine exists_congr fun v ↦ and_congr_right fun hv ↦ ?_
  have hle : polytopeDim P ≤ (P.activeFacets v).card :=
    (polytopeDim_le P).trans (dim_le_card_activeFacets_of_mem_polytopeVertices hv)
  omega

/-- An $\mathcal{H}$-polytope is degenerate if and only if it is not simple. -/
theorem isDegenerateHPolytope_iff_not_isSimpleHPolytope [Fintype F]
    (P : GeomHPolytope F d) :
    IsDegenerateHPolytope P ↔ ¬ IsSimpleHPolytope P :=
  (not_isSimpleHPolytope_iff_exists_isDegenerateVertex P).symm

/-- If `v` is a vertex of `P` with exactly `d` active constraints, then the active constraint
normals at `v` are linearly independent in `Fin d → ℝ`. -/
theorem linearIndependent_activeFacets_of_card_eq [Fintype F]
    {P : GeomHPolytope F d} {v : Fin d → ℝ} (hv : v ∈ polytopeVertices P)
    (hcard : (P.activeFacets v).card = d) :
    LinearIndependent ℝ (fun f : P.activeFacets v ↦ P.normal f.1) := by
  obtain ⟨_, hker⟩ := mem_polytopeVertices_iff.mp hv
  let L : (Fin d → ℝ) →ₗ[ℝ] (P.activeFacets v → ℝ) :=
    { toFun := fun w f ↦ P.normal f.1 ⬝ᵥ w
      map_add' := fun x y ↦ by ext f; simp [dotProduct_add]
      map_smul' := fun a x ↦ by ext f; simp [dotProduct_smul] }
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro w hw
    rw [Submodule.mem_bot]
    exact hker w fun f hf ↦ congr_fun (LinearMap.mem_ker.mp hw) ⟨f, hf⟩
  have hfin_eq : Module.finrank ℝ (Fin d → ℝ) = Module.finrank ℝ (P.activeFacets v → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
      Fintype.card_fin, hcard]
  have hbij : Function.Bijective L :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hinj⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  obtain ⟨w, hw⟩ := hbij.2 g
  have hw_eval : ∀ f' : P.activeFacets v, P.normal f'.1 ⬝ᵥ w = g f' := fun f' ↦ congr_fun hw f'
  have hw0 : w = 0 := by
    refine hker w fun f hf ↦ ?_
    have hdot : (∑ f' : P.activeFacets v, g f' • P.normal f'.1) ⬝ᵥ w = 0 := by
      rw [hg, zero_dotProduct]
    rw [sum_dotProduct] at hdot
    have hsum_eq : ∑ f' : P.activeFacets v, g f' • P.normal f'.1 ⬝ᵥ w =
        ∑ f' : P.activeFacets v, g f' * g f' := by
      refine Finset.sum_congr rfl fun f' _ ↦ ?_
      rw [smul_dotProduct, smul_eq_mul, hw_eval f']
    rw [hsum_eq] at hdot
    have hg_zero : ∀ f' : P.activeFacets v, g f' = 0 := fun f' ↦ by
      have hle : g f' * g f' ≤ 0 := by
        rw [← hdot]
        exact Finset.single_le_sum (fun x _ ↦ mul_self_nonneg (g x)) (Finset.mem_univ f')
      exact mul_self_eq_zero.mp (le_antisymm hle (mul_self_nonneg _))
    rw [hw_eval ⟨f, hf⟩, hg_zero ⟨f, hf⟩]
  intro f
  rw [← hw_eval f, hw0, dotProduct_zero]

lemma exists_slack_step [Finite F] (P : GeomHPolytope F d) (x u : Fin d → ℝ)
    (σ : Finset F) (hσ : ∀ f ∉ σ, P.normal f ⬝ᵥ x < P.bound f) :
    ∃ t : ℝ, 0 < t ∧ ∀ f ∉ σ, P.normal f ⬝ᵥ (x - t • u) < P.bound f := by
  classical
  let _ := Fintype.ofFinite F
  by_cases hc : (Finset.univ \ σ).Nonempty
  · set M := ∑ g : F, |P.normal g ⬝ᵥ u| + 1
    have hsum_nn : 0 ≤ ∑ g : F, |P.normal g ⬝ᵥ u| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hM : 0 < M := by dsimp only [M]; linarith
    set m := Finset.inf' (Finset.univ \ σ) hc fun g ↦ P.bound g - P.normal g ⬝ᵥ x
    have hm : 0 < m := (Finset.lt_inf'_iff hc).mpr fun g hg ↦
      sub_pos.mpr (hσ g (Finset.mem_sdiff.mp hg).2)
    refine ⟨m / (2 * M), by positivity, fun g hg ↦ ?_⟩
    have hgm : m ≤ P.bound g - P.normal g ⬝ᵥ x :=
      Finset.inf'_le _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ g, hg⟩)
    have hgM : |P.normal g ⬝ᵥ u| ≤ M := by
      have h1 := Finset.single_le_sum (f := fun h ↦ |P.normal h ⬝ᵥ u|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ g)
      linarith
    have hprod : |(m / (2 * M)) * (P.normal g ⬝ᵥ u)| ≤ m / 2 := by
      rw [abs_mul, abs_of_pos (by positivity)]
      calc (m / (2 * M)) * |P.normal g ⬝ᵥ u|
          ≤ (m / (2 * M)) * M := mul_le_mul_of_nonneg_left hgM (by positivity)
        _ = m / 2 := by field_simp
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    linarith [neg_abs_le ((m / (2 * M)) * (P.normal g ⬝ᵥ u))]
  · rw [Finset.not_nonempty_iff_eq_empty] at hc
    refine ⟨1, one_pos, fun g hg ↦ ?_⟩
    have hmem : g ∈ Finset.univ \ σ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ g, hg⟩
    rw [hc] at hmem
    exact absurd hmem (Finset.notMem_empty g)

/-- If `v` is a vertex of `P` with exactly `d` active constraints, every constraint active at `v`
is an irredundant facet of `P`. -/
theorem isIrredundantFacet_of_mem_activeFacets_of_card_eq [Fintype F]
    {P : GeomHPolytope F d} {v : Fin d → ℝ} (hv : v ∈ polytopeVertices P)
    (hcard : (P.activeFacets v).card = d) {f : F} (hf : f ∈ P.activeFacets v) :
    IsIrredundantFacet P f := by
  classical
  have hvP : v ∈ P.carrier := (mem_polytopeVertices_iff.mp hv).1
  have hli := linearIndependent_activeFacets_of_card_eq hv hcard
  have hspan : Submodule.span ℝ (Set.range fun g : P.activeFacets v ↦ P.normal g.1) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hli, Fintype.card_coe, hcard, Module.finrank_fin_fun]
  let b : Module.Basis (P.activeFacets v) ℝ (Fin d → ℝ) := Module.Basis.mk hli hspan.ge
  let u : Fin d → ℝ :=
    ∑ g : P.activeFacets v, if g = ⟨f, hf⟩ then 0 else fun i ↦ b.coord g (Pi.single i 1)
  have hu : ∀ g : P.activeFacets v, P.normal g.1 ⬝ᵥ u = if g = ⟨f, hf⟩ then 0 else 1 := by
    intro g
    have hcoord_dot : ∀ (h : P.activeFacets v) (x : Fin d → ℝ),
        x ⬝ᵥ (fun i ↦ b.coord h (Pi.single i 1)) = b.coord h x := fun h x ↦ by
      have hx : x = ∑ i : Fin d, x i • Pi.single i 1 := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hx, map_sum]
      simp [dotProduct, smul_eq_mul]
    have hdot_sum : P.normal g.1 ⬝ᵥ u =
        ∑ h : P.activeFacets v,
          (if h = ⟨f, hf⟩ then (0 : ℝ) else b.coord h (P.normal g.1)) := by
      simp only [u, dotProduct_sum]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      split_ifs
      · simp
      · exact hcoord_dot h (P.normal g.1)
    rw [hdot_sum]
    have hbg : P.normal g.1 = b g := by simp [b]
    rw [hbg]
    by_cases hgf : g = ⟨f, hf⟩
    · subst hgf
      simp only [↓reduceIte]
      refine Finset.sum_eq_zero fun h _ ↦ ?_
      split_ifs with hh
      · rfl
      · rw [b.coord_apply, b.repr_self, Finsupp.single_apply, ite_eq_right_iff]
        intro heq
        exact absurd heq.symm hh
    · simp only [hgf, ↓reduceIte]
      rw [Finset.sum_eq_single g]
      · simp [hgf]
      · intro h _ hhg
        split_ifs
        · rfl
        · rw [b.coord_apply, b.repr_self, Finsupp.single_apply, ite_eq_right_iff]
          intro heq
          exact absurd heq.symm hhg
      · intro hg_mem
        exact absurd (Finset.mem_univ g) hg_mem
  have hslack : ∀ g ∉ P.activeFacets v, P.normal g ⬝ᵥ v < P.bound g := fun g hg ↦
    (GeomHPolytope.mem_carrier_iff.mp hvP g).lt_of_ne fun heq ↦
      hg (GeomHPolytope.mem_activeFacets_iff.mpr heq)
  obtain ⟨t, ht, hslack'⟩ := exists_slack_step P v u (P.activeFacets v) hslack
  have hmem : v - t • u ∈ P.carrier := by
    rw [GeomHPolytope.mem_carrier_iff]
    intro g
    by_cases hgact : g ∈ P.activeFacets v
    · rw [dotProduct_sub, dotProduct_smul, hu ⟨g, hgact⟩, smul_eq_mul,
        GeomHPolytope.mem_activeFacets_iff.mp hgact]
      split_ifs <;> linarith
    · exact (hslack' g hgact).le
  refine ⟨v - t • u, hmem, Finset.ext fun g ↦ ?_⟩
  rw [GeomHPolytope.mem_activeFacets_iff, Finset.mem_singleton]
  refine ⟨fun hact ↦ ?_, fun hgf ↦ ?_⟩
  · have hgact : g ∈ P.activeFacets v := by
      by_contra hn
      exact (hslack' g hn).ne hact
    rw [dotProduct_sub, dotProduct_smul, hu ⟨g, hgact⟩, smul_eq_mul,
      GeomHPolytope.mem_activeFacets_iff.mp hgact] at hact
    split_ifs at hact with heq
    · exact Subtype.mk.inj heq
    · have ht0 : t = 0 := by linarith
      exact absurd ht0 ht.ne'
  · subst hgf
    rw [dotProduct_sub, dotProduct_smul, hu ⟨g, hf⟩, smul_eq_mul,
      GeomHPolytope.mem_activeFacets_iff.mp hf]
    simp

/-- Bridge between `GeomHPolytope.IsCompactSimpleHPolytope` and `IsSimpleHPolytope` for
irredundant full-dimensional bounded $\mathcal{H}$-polytopes. -/
theorem isCompactSimpleHPolytope_iff_isSimpleHPolytope [Fintype F]
    (P : GeomHPolytope F d) :
    P.IsCompactSimpleHPolytope ↔
      Bornology.IsBounded P.carrier ∧ P.strictInterior.Nonempty ∧
      (∀ f : F, IsIrredundantFacet P f) ∧ IsSimpleHPolytope P := by
  have hfinF : Finite F := Finite.of_fintype F
  constructor
  · intro hP
    have hdim : polytopeDim P = d :=
      polytopeDim_eq_of_strictInterior_nonempty P hP.interior_nonempty
    refine ⟨hP.isBounded, hP.interior_nonempty, hP.irredundant, fun v hv ↦ ?_⟩
    have hvP : v ∈ P.carrier := (mem_polytopeVertices_iff.mp hv).1
    have hne : (P.faceSet (P.activeFacets v)).Nonempty :=
      ⟨v, (GeomHPolytope.subset_activeFacets_iff_mem_faceSet hvP).mp Finset.Subset.rfl⟩
    have hle1 : (P.activeFacets v).card ≤ d := hP.card_le_of_nonempty_faceSet hne
    have hle2 : d ≤ (P.activeFacets v).card :=
      dim_le_card_activeFacets_of_mem_polytopeVertices hv
    omega
  · rintro ⟨hbdd, hint, hirr, hsimp⟩
    have hdim : polytopeDim P = d := polytopeDim_eq_of_strictInterior_nonempty P hint
    refine ⟨hbdd, hint, hirr, fun σ hσ ↦ ?_⟩
    obtain ⟨w, hw⟩ := hσ
    have hcomp : IsCompact (P.faceSet σ) :=
      Metric.isCompact_of_isClosed_isBounded (P.isClosed_faceSet σ)
        (hbdd.subset (P.faceSet_subset_carrier σ))
    have hconv := closure_convexHull_extremePoints hcomp (P.convex_faceSet σ)
    have hext_ne : (Set.extremePoints ℝ (P.faceSet σ)).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, convexHull_empty, closure_empty] at hconv
      rw [← hconv] at hw
      exact hw
    obtain ⟨v, hvface⟩ := hext_ne
    have hext_P : IsExtreme ℝ P.carrier (P.faceSet σ) := isExtreme_faceSet P σ
    have hvP : v ∈ polytopeVertices P := by
      refine mem_polytopeVertices_iff_mem_extremePoints.mpr ⟨P.faceSet_subset_carrier σ hvface.1,
        fun x₁ hx₁ x₂ hx₂ hopen ↦ ?_⟩
      exact (mem_extremePoints_iff_left.mp hvface).2
        x₁ (hext_P.left_mem_of_mem_openSegment hx₁ hx₂ hvface.1 hopen)
        x₂ (hext_P.right_mem_of_mem_openSegment hx₁ hx₂ hvface.1 hopen) hopen
    have hcard : (P.activeFacets v).card = d := (hsimp v hvP).trans hdim
    have hli := linearIndependent_activeFacets_of_card_eq hvP hcard
    have hv_mem_face : v ∈ P.faceSet σ := hvface.1
    have hsub : σ ⊆ P.activeFacets v :=
      (GeomHPolytope.subset_activeFacets_iff_mem_faceSet
        (P.faceSet_subset_carrier σ hv_mem_face)).mpr hv_mem_face
    let emb : σ ↪ P.activeFacets v := ⟨fun f ↦ ⟨f.1, hsub f.2⟩, fun a b h ↦
      Subtype.ext (Subtype.mk.inj h)⟩
    exact hli.comp emb emb.injective

/-- An $\mathcal{H}$-polytope carrier is bounded if and only if it contains no ray
`{x + t • y | 0 ≤ t}` with `y ≠ 0`. -/
theorem isBounded_carrier_iff_no_ray (P : GeomHPolytope F d) :
    Bornology.IsBounded P.carrier ↔
      ¬ ∃ (x y : Fin d → ℝ), y ≠ 0 ∧ ∀ t : ℝ, 0 ≤ t → x + t • y ∈ P.carrier := by
  constructor
  · rintro hbdd ⟨x, y, hy, hray⟩
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    set t : ℝ := (|R| + ‖x‖ + 1) / ‖y‖
    have ht : 0 ≤ t := by positivity
    have hmem := hR (x + t • y) (hray t ht)
    have htri : ‖t • y‖ ≤ ‖x + t • y‖ + ‖x‖ := by
      simpa [add_sub_cancel_left] using norm_sub_le (x + t • y) x
    rw [norm_smul, Real.norm_of_nonneg ht] at htri
    have hmul : t * ‖y‖ = |R| + ‖x‖ + 1 := by dsimp only [t]; field_simp
    linarith [le_abs_self R]
  · intro hnoray
    by_contra hunbdd
    have hne : P.carrier.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      exact hunbdd (hemp ▸ Bornology.isBounded_empty)
    obtain ⟨x₀, hx₀⟩ := hne
    have hex : ∀ n : ℕ, ∃ z ∈ P.carrier, ‖x₀‖ + (n : ℝ) + 1 < ‖z‖ := fun n ↦ by
      by_contra! hle
      exact hunbdd (isBounded_iff_forall_norm_le.mpr ⟨‖x₀‖ + (n : ℝ) + 1, hle⟩)
    choose z hzP hzn using hex
    let r : ℕ → ℝ := fun n ↦ ‖z n - x₀‖
    have hr_gt : ∀ n : ℕ, (n : ℝ) + 1 < r n := fun n ↦ by
      have htri : ‖z n‖ ≤ ‖z n - x₀‖ + ‖x₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (z n - x₀) x₀
      dsimp only [r]
      linarith [hzn n]
    have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ by
      linarith [hr_gt n, Nat.cast_nonneg (α := ℝ) n]
    let u : ℕ → Fin d → ℝ := fun n ↦ (r n)⁻¹ • (z n - x₀)
    have hu_sphere : ∀ n : ℕ, u n ∈ Metric.sphere (0 : Fin d → ℝ) 1 := fun n ↦ by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv,
        Real.norm_of_nonneg (hr_pos n).le]
      exact inv_mul_cancel₀ (hr_pos n).ne'
    obtain ⟨y, hy_mem, φ, hφ, hlim⟩ :=
      (isCompact_sphere (0 : Fin d → ℝ) 1).tendsto_subseq hu_sphere
    have hy_ne : y ≠ 0 := by
      intro hy0
      rw [hy0, Metric.mem_sphere, dist_self] at hy_mem
      norm_num at hy_mem
    refine hnoray ⟨x₀, y, hy_ne, fun t ht ↦ GeomHPolytope.mem_carrier_iff.mpr fun f ↦ ?_⟩
    have hfy : P.normal f ⬝ᵥ y ≤ 0 := by
      have hdot_lim : Filter.Tendsto (fun n ↦ P.normal f ⬝ᵥ u (φ n))
          Filter.atTop (nhds (P.normal f ⬝ᵥ y)) :=
        ((continuous_dot (P.normal f)).tendsto y).comp hlim
      have hr_atTop : Filter.Tendsto (fun n ↦ r (φ n)) Filter.atTop Filter.atTop := by
        refine Filter.tendsto_atTop_mono (fun n ↦ ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
        have hφn : (n : ℝ) ≤ (φ n : ℝ) := Nat.cast_le.mpr (hφ.id_le n)
        linarith [hr_gt (φ n)]
      have hr_inv : Filter.Tendsto (fun n ↦ (r (φ n))⁻¹ * (P.bound f - P.normal f ⬝ᵥ x₀))
          Filter.atTop (nhds 0) := by
        simpa using (Filter.Tendsto.inv_tendsto_atTop hr_atTop).mul_const
          (P.bound f - P.normal f ⬝ᵥ x₀)
      refine le_of_tendsto_of_tendsto hdot_lim hr_inv (Filter.Eventually.of_forall fun n ↦ ?_)
      dsimp only [u]
      rw [dotProduct_smul, smul_eq_mul, dotProduct_sub]
      exact mul_le_mul_of_nonneg_left
        (sub_le_sub_right (GeomHPolytope.mem_carrier_iff.mp (hzP (φ n)) f) _)
        (inv_nonneg.mpr (hr_pos (φ n)).le)
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    nlinarith [GeomHPolytope.mem_carrier_iff.mp hx₀ f]

/-- On any `GeomHPolytope.IsCompactSimpleHPolytope`, extreme-point vertices `polytopeVertices P`
coincide with `P.vertices`. -/
theorem polytopeVertices_eq_vertices_of_isCompactSimpleHPolytope [Fintype F]
    {P : GeomHPolytope F d} (hP : P.IsCompactSimpleHPolytope) :
    polytopeVertices P = P.vertices := by
  obtain ⟨_, hint, _, hsimp⟩ := (isCompactSimpleHPolytope_iff_isSimpleHPolytope P).mp hP
  have hfinF : Finite F := Finite.of_fintype F
  have hdim : polytopeDim P = d := polytopeDim_eq_of_strictInterior_nonempty P hint
  ext v
  rw [GeomHPolytope.mem_vertices_iff]
  refine ⟨fun hv ↦ ⟨(mem_polytopeVertices_iff.mp hv).1, (hsimp v hv).trans hdim⟩, ?_⟩
  rintro ⟨hvP, hcard⟩
  have hface_ne : (P.faceSet (P.activeFacets v)).Nonempty :=
    ⟨v, (GeomHPolytope.subset_activeFacets_iff_mem_faceSet hvP).mp Finset.Subset.rfl⟩
  have hli := hP.geomSimple (P.activeFacets v) hface_ne
  have hspan : Submodule.span ℝ (Set.range fun f : P.activeFacets v ↦ P.normal f.1) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hli, Fintype.card_coe, hcard, Module.finrank_fin_fun]
  refine mem_polytopeVertices_iff.mpr ⟨hvP, fun w hw ↦ ?_⟩
  have hmem_top : w ∈ Submodule.span ℝ (Set.range fun f : P.activeFacets v ↦ P.normal f.1) := by
    rw [hspan]; trivial
  have hww : w ⬝ᵥ w = 0 := by
    refine Submodule.span_induction (p := fun u _ ↦ u ⬝ᵥ w = 0) ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [add_dotProduct, hx, hy, add_zero])
      (fun a x _ hx ↦ by rw [smul_dotProduct, hx, smul_eq_mul, mul_zero]) hmem_top
    rintro _ ⟨f, rfl⟩
    exact hw f.1 f.2
  ext i
  have hsum : ∑ j : Fin d, w j * w j = 0 := hww
  have hle : w i * w i ≤ 0 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (w j)) (Finset.mem_univ i)
  exact mul_self_eq_zero.mp (le_antisymm hle (mul_self_nonneg (w i)))

/-- Distinct vertices of `P` have distinct active constraint sets. -/
theorem activeFacets_injective_on_polytopeVertices [Fintype F] (P : GeomHPolytope F d) :
    Function.Injective (fun v : polytopeVertices P ↦ P.activeFacets v.1) := by
  intro v₁ v₂ heq
  dsimp only at heq
  ext1
  have hker := (mem_polytopeVertices_iff.mp v₁.2).2
  refine sub_eq_zero.mp (hker (v₁.1 - v₂.1) fun f hf ↦ ?_)
  have hf₂ : f ∈ P.activeFacets v₂.1 := heq ▸ hf
  rw [dotProduct_sub, GeomHPolytope.mem_activeFacets_iff.mp hf,
    GeomHPolytope.mem_activeFacets_iff.mp hf₂, sub_self]

/-- Every $\mathcal{H}$-polytope on finitely many constraints has finitely many vertices. -/
noncomputable instance instFintypePolytopeVertices [Fintype F] (P : GeomHPolytope F d) :
    Fintype (polytopeVertices P) := by
  classical
  exact Fintype.ofInjective (fun v : polytopeVertices P ↦ P.activeFacets v.1)
    (activeFacets_injective_on_polytopeVertices P)

end GeneralPolytope

end Papers.arxiv_2605_26505
