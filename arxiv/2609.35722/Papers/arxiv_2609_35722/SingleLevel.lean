module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankur Singha, Jacob Finkenrath, Karl
   Jansen, Vipul Arora, Shinichi Nakajima, "Multilevel Plaquette-Space Sampling for Lattice
   Gauge Theories with Local Constraint Solves", arXiv:2609.35722 (v1),
   https://arxiv.org/abs/2609.35722v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Papers.arxiv_2609_35722.Bianchi
public import Papers.arxiv_2609_35722.CochainComplex
public import Papers.arxiv_2609_35722.Refinement
public import Papers.arxiv_2609_35722.TreeReconstruction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FinCases

/-!
# Single-Level Plaquette Constraint Layer, Constant Hausdorff Jacobian, and Torus Integrality

This module formalizes the single-level plaquette-space constraint formulation for compact $U(1)$
lattice gauge theory from `arXiv:2609.35722v1` under standard Lean axioms: ambient measure zero of
valid plaquettes and affine flux slices, the stacked Bianchi-and-flux operator and its refinement
counterpart, exact affine linear solves over free/determined partitions (in general $d \ge 2$ and
explicitly in $d = 2$), the constant Hausdorff volume Jacobian and pushforward log-density shift on
the constraint manifold, torus well-definedness iff `Γ` is integer together with unimodular
sufficiency and the $1 \times 1$ counterexample, defect readout from determined plaquette lifts,
and the weak-coupling Gaussian quadratic expansion with fourth-order Taylor remainder bound.

## Main declarations

- `Papers.arxiv_2609_35722.cochain2EuclideanEquiv`,
  `Papers.arxiv_2609_35722.validPlaquetteSubspace`,
  `Papers.arxiv_2609_35722.volume_validPlaquetteSubspace_eq_zero`,
  `Papers.arxiv_2609_35722.volume_euclideanFluxSlice_eq_zero`: Euclidean plaquette embedding and
  ambient measure-zero theorems.
- `Papers.arxiv_2609_35722.u1SystemMap`, `Papers.arxiv_2609_35722.angleBlockLinearMap`,
  `Papers.arxiv_2609_35722.u1LevelSystemMap`: stacked single-level and refinement-level $U(1)$
  linear constraint systems, kernel/rank counts, and coboundary/flux inheritance.
- `Papers.arxiv_2609_35722.solveMatrix`, `Papers.arxiv_2609_35722.solveDetermined`,
  `Papers.arxiv_2609_35722.exists_admissible_plaquette_partition`,
  `Papers.arxiv_2609_35722.completePlaquette2D`: exact linear solve, admissible partition
  existence, and explicit $d = 2$ single-closure solve.
- `Papers.arxiv_2609_35722.graphEmbedLinear`, `Papers.arxiv_2609_35722.affineConstraintMap`,
  `Papers.arxiv_2609_35722.normDet_graphEmbedLinear`,
  `Papers.arxiv_2609_35722.euclideanHausdorffMeasure_image_affineConstraintMap`,
  `Papers.arxiv_2609_35722.map_withDensity_affineConstraintMap`: constant Hausdorff Jacobian
  $\sqrt{\det(I + \Gamma^\top \Gamma)}$ and pushforward density on the constraint manifold.
- `Papers.arxiv_2609_35722.exists_torusCompletion_iff_forall_exists_int`,
  `Papers.arxiv_2609_35722.isUnit_det_and_solveMatrix_int_of_isUnit_det`,
  `Papers.arxiv_2609_35722.exists_non_unimodular_integer_solveMatrix`: torus integrality iff,
  unimodular sufficiency, and $1 \times 1$ counterexample.
- `Papers.arxiv_2609_35722.singleLevel_monopole_readout`,
  `Papers.arxiv_2609_35722.gaussianAction_quadratic_identity`,
  `Papers.arxiv_2609_35722.abs_u1ShiftedAction_sub_quadratic_le`: determined-lift defect readout
  and weak-coupling Gaussian expansion with fourth-order remainder bound.

## Source correspondence

- `appendix/03_single_level.tex` (`app:singlelevel`, `sec:m.vars`, `eq:frac`, `app:constraint.u1`,
  `eq:rowW`, `eq:system`, `eq:solve`, `prop:abelian`, `eq:density`, `lem:torus`, `sec:m.global`,
  `eq:gauss`), `appendix/04_refinement.tex` (`eq:intertwine`, `eq:levelsystem`),
  `appendix/11_monopoles.tex` (`app:monopoles`, `eq:monopole`)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_35722

open MeasureTheory BigOperators Matrix
open scoped InnerProductSpace RealInnerProductSpace

/-! ### Ambient Plaquette-Manifold Measure Zero -/

/-- Canonical linear equivalence identifying `Cochain2 d L` with Euclidean plaquette space. -/
noncomputable def cochain2EuclideanEquiv (d : ℕ) (L : Fin d → ℕ) :
    Cochain2 d L ≃ₗ[ℝ] EuclideanSpace ℝ (TorusSite d L × FaceIdx d) where
  toFun φ := WithLp.toLp 2 (fun p ↦ φ p.1 p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v x f := v.ofLp (x, f)
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem cochain2EuclideanEquiv_ofLp_apply {d : ℕ} {L : Fin d → ℕ}
    (φ : Cochain2 d L) (p : TorusSite d L × FaceIdx d) :
    (cochain2EuclideanEquiv d L φ).ofLp p = φ p.1 p.2 := by rfl

@[simp, grind =] theorem cochain2EuclideanEquiv_symm_apply {d : ℕ} {L : Fin d → ℕ}
    (v : EuclideanSpace ℝ (TorusSite d L × FaceIdx d)) (x : TorusSite d L) (f : FaceIdx d) :
    (cochain2EuclideanEquiv d L).symm v x f = v.ofLp (x, f) := by rfl

/-- Linear subspace $\mathcal{M}_0 \subset \mathbb{R}^M$ of link-generated plaquette fields. -/
noncomputable def validPlaquetteSubspace (d : ℕ) (L : Fin d → ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (TorusSite d L × FaceIdx d)) :=
  (LinearMap.range (coboundary1 (d := d) (L := L))).map (cochain2EuclideanEquiv d L).toLinearMap

theorem mem_validPlaquetteSubspace_iff {d : ℕ} {L : Fin d → ℕ}
    {v : EuclideanSpace ℝ (TorusSite d L × FaceIdx d)} :
    v ∈ validPlaquetteSubspace d L ↔
      ∃ θ : Cochain1 d L, cochain2EuclideanEquiv d L (coboundary1 θ) = v := by
  simp only [validPlaquetteSubspace, Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe]
  exact ⟨fun ⟨_, ⟨θ, rfl⟩, h⟩ ↦ ⟨θ, h⟩, fun ⟨θ, h⟩ ↦ ⟨_, ⟨θ, rfl⟩, h⟩⟩

/-- Dimension of the ambient Euclidean plaquette space equals $M = \binom{d}{2} V$. -/
theorem finrank_euclidean_plaquetteSpace (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)] :
    Module.finrank ℝ (EuclideanSpace ℝ (TorusSite d L × FaceIdx d)) =
      Nat.choose d 2 * latticeVolume d L := by
  rw [finrank_euclideanSpace, Fintype.card_prod, card_torusSite, card_faceIdx, mul_comm]

/-- Dimension of `validPlaquetteSubspace d L` equals $(d - 1)(V - 1)$. -/
theorem finrank_validPlaquetteSubspace (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)] :
    Module.finrank ℝ (validPlaquetteSubspace d L) = (d - 1) * (latticeVolume d L - 1) := by
  let eSub : LinearMap.range (coboundary1 (d := d) (L := L)) ≃ₗ[ℝ] validPlaquetteSubspace d L :=
    { toFun := fun φ ↦ ⟨cochain2EuclideanEquiv d L φ.1, ⟨φ.1, φ.2, rfl⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun v ↦ ⟨(cochain2EuclideanEquiv d L).symm v.1, by
        rcases v.2 with ⟨φ, hφ, hφv⟩; simpa [← hφv] using hφ⟩
      left_inv := fun φ ↦ Subtype.ext ((cochain2EuclideanEquiv d L).symm_apply_apply φ.1)
      right_inv := fun v ↦ Subtype.ext ((cochain2EuclideanEquiv d L).apply_symm_apply v.1) }
  rw [← eSub.finrank_eq, finrank_range_coboundary1]

/-- For $d \ge 2$, $(d - 1)(V - 1) < \binom{d}{2} V$. -/
theorem finrank_validPlaquetteSubspace_lt {d : ℕ} (hd : 2 ≤ d) (L : Fin d → ℕ)
    [∀ μ, NeZero (L μ)] :
    Module.finrank ℝ (validPlaquetteSubspace d L) <
      Module.finrank ℝ (EuclideanSpace ℝ (TorusSite d L × FaceIdx d)) := by
  have hV := latticeVolume_pos d L
  have hsplit := plaquetteCount_eq_free_add_determined hd hV
  have hdet := determinedPlaquetteCount_eq_formula hd hV
  rw [finrank_validPlaquetteSubspace, finrank_euclidean_plaquetteSpace]
  simp only [plaquetteCount_def, freePlaquetteCount_def] at hsplit; omega

/-- For $d \ge 2$, `validPlaquetteSubspace d L` is a proper subspace of ambient plaquette space. -/
theorem validPlaquetteSubspace_ne_top {d : ℕ} (hd : 2 ≤ d) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)] :
    validPlaquetteSubspace d L ≠ ⊤ := fun htop ↦ by
  have hlt := finrank_validPlaquetteSubspace_lt hd L
  rw [htop, finrank_top] at hlt; exact lt_irrefl _ hlt

/-- For $d \ge 2$, `validPlaquetteSubspace d L` has Lebesgue measure zero in $\mathbb{R}^M$. -/
theorem volume_validPlaquetteSubspace_eq_zero {d : ℕ} (hd : 2 ≤ d) (L : Fin d → ℕ)
    [∀ μ, NeZero (L μ)] :
    MeasureTheory.volume
      (validPlaquetteSubspace d L : Set (EuclideanSpace ℝ (TorusSite d L × FaceIdx d))) = 0 :=
  Measure.addHaar_submodule MeasureTheory.volume (validPlaquetteSubspace d L)
    (validPlaquetteSubspace_ne_top hd L)

/-- Every density proposal `volume.withDensity q` assigns zero mass to `validPlaquetteSubspace`. -/
theorem withDensity_validPlaquetteSubspace_eq_zero {d : ℕ} (hd : 2 ≤ d) (L : Fin d → ℕ)
    [∀ μ, NeZero (L μ)] (q : EuclideanSpace ℝ (TorusSite d L × FaceIdx d) → ENNReal) :
    (MeasureTheory.volume.withDensity q)
      (validPlaquetteSubspace d L : Set (EuclideanSpace ℝ (TorusSite d L × FaceIdx d))) = 0 :=
  withDensity_absolutelyContinuous MeasureTheory.volume q
    (volume_validPlaquetteSubspace_eq_zero hd L)

/-- Ambient affine constraint slice with vanishing cube coboundary and plane fluxes $2\pi w$. -/
noncomputable def euclideanFluxSlice (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)]
    (w : FaceIdx d → ℝ) : Set (EuclideanSpace ℝ (TorusSite d L × FaceIdx d)) :=
  { v | coboundary2 ((cochain2EuclideanEquiv d L).symm v) = 0 ∧
        planeFlux ((cochain2EuclideanEquiv d L).symm v) = (2 * Real.pi) • w }

/-- Every affine flux slice has ambient Lebesgue measure zero for $d \ge 2$. -/
theorem volume_euclideanFluxSlice_eq_zero {d : ℕ} (hd : 2 ≤ d) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)]
    (w : FaceIdx d → ℝ) :
    MeasureTheory.volume (euclideanFluxSlice d L w) = 0 := by
  obtain ⟨⟨φ₀, hφ₀_ker⟩, hφ₀_flux⟩ :=
    surjective_planeFlux_domRestrict_ker_coboundary2 d L ((2 * Real.pi) • w)
  let v₀ := cochain2EuclideanEquiv d L φ₀
  have hslice : euclideanFluxSlice d L w =
      (fun v ↦ v + (-v₀)) ⁻¹' (validPlaquetteSubspace d L : Set _) := by
    ext v
    simp only [euclideanFluxSlice, Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe,
      validPlaquetteSubspace, Submodule.mem_map]
    constructor
    · rintro ⟨hv2, hvf⟩
      have hk2 : (cochain2EuclideanEquiv d L).symm (v + -v₀) ∈ LinearMap.ker coboundary2 := by
        rw [LinearMap.mem_ker, map_add, map_neg, map_add, map_neg, LinearEquiv.symm_apply_apply,
          hv2, LinearMap.mem_ker.mp hφ₀_ker, neg_zero, add_zero]
      have hkf : (cochain2EuclideanEquiv d L).symm (v + -v₀) ∈ LinearMap.ker planeFlux := by
        rw [LinearMap.mem_ker, map_add, map_neg, map_add, map_neg, LinearEquiv.symm_apply_apply,
          hvf]
        change (2 * Real.pi) • w + -(planeFlux φ₀) = 0
        rw [show planeFlux φ₀ = (2 * Real.pi) • w from hφ₀_flux, add_neg_cancel]
      have hm : (cochain2EuclideanEquiv d L).symm (v + -v₀) ∈ LinearMap.range coboundary1 := by
        rw [range_coboundary1_eq_ker_coboundary2_inf_ker_planeFlux]; exact ⟨hk2, hkf⟩
      exact ⟨_, hm, (cochain2EuclideanEquiv d L).apply_symm_apply _⟩
    · rintro ⟨ψ, hψ, hψ_eq⟩
      have hv_eq : (cochain2EuclideanEquiv d L).symm v = ψ + φ₀ := by
        apply (cochain2EuclideanEquiv d L).injective
        rw [LinearEquiv.apply_symm_apply, map_add]
        simpa [v₀] using eq_add_of_sub_eq (by simpa [sub_eq_add_neg] using hψ_eq.symm)
      have hψ_ker : ψ ∈ LinearMap.ker coboundary2 ⊓ LinearMap.ker planeFlux := by
        rwa [← range_coboundary1_eq_ker_coboundary2_inf_ker_planeFlux]
      exact ⟨by rw [hv_eq, map_add, LinearMap.mem_ker.mp hψ_ker.1, LinearMap.mem_ker.mp hφ₀_ker,
          add_zero],
        by rw [hv_eq, map_add, LinearMap.mem_ker.mp hψ_ker.2, zero_add]; exact hφ₀_flux⟩
  rw [hslice, measure_preimage_add_right]
  exact volume_validPlaquetteSubspace_eq_zero hd L

/-- Every density measure `volume.withDensity q` assigns zero mass to `euclideanFluxSlice d L w`. -/
theorem withDensity_euclideanFluxSlice_eq_zero {d : ℕ} (hd : 2 ≤ d) (L : Fin d → ℕ)
    [∀ μ, NeZero (L μ)] (w : FaceIdx d → ℝ)
    (q : EuclideanSpace ℝ (TorusSite d L × FaceIdx d) → ENNReal) :
    (MeasureTheory.volume.withDensity q) (euclideanFluxSlice d L w) = 0 :=
  withDensity_absolutelyContinuous MeasureTheory.volume q
    (volume_euclideanFluxSlice_eq_zero hd L w)

/-! ### Stacked $U(1)$ Constraint Operator and Refinement Level System -/

/-- Stacked single-level $U(1)$ constraint operator combining `coboundary2` and `planeFlux`. -/
def u1SystemMap (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)] :
    Cochain2 d L →ₗ[ℝ] Cochain3 d L × (FaceIdx d → ℝ) :=
  (coboundary2 (d := d) (L := L)).prod (planeFlux (d := d) (L := L))

@[simp, grind =] theorem u1SystemMap_apply {d : ℕ} {L : Fin d → ℕ} [∀ μ, NeZero (L μ)]
    (φ : Cochain2 d L) : u1SystemMap d L φ = (coboundary2 φ, planeFlux φ) := by rfl

/-- The kernel of `u1SystemMap d L` coincides with `LinearMap.range coboundary1`. -/
theorem ker_u1SystemMap (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)] :
    LinearMap.ker (u1SystemMap d L) = LinearMap.range (coboundary1 (d := d) (L := L)) := by
  rw [u1SystemMap, LinearMap.ker_prod, range_coboundary1_eq_ker_coboundary2_inf_ker_planeFlux]

/-- Exact dimension $\dim \ker \mathcal{M} = (d - 1)(V - 1)$ of the single-level free space. -/
theorem finrank_ker_u1SystemMap (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)] :
    Module.finrank ℝ (LinearMap.ker (u1SystemMap d L)) = (d - 1) * (latticeVolume d L - 1) := by
  rw [ker_u1SystemMap, finrank_range_coboundary1]

/-- For $d \ge 2$, $\dim \mathrm{im}\,\mathcal{M} = \mathrm{determinedPlaquetteCount}\,d\,V$. -/
theorem finrank_range_u1SystemMap {d : ℕ} (hd : 2 ≤ d) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)] :
    Module.finrank ℝ (LinearMap.range (u1SystemMap d L)) =
      determinedPlaquetteCount d (latticeVolume d L) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (u1SystemMap d L)
  have hsplit := plaquetteCount_eq_free_add_determined hd (latticeVolume_pos d L)
  rw [finrank_ker_u1SystemMap, finrank_cochain2] at hrn
  simp only [plaquetteCount_def, freePlaquetteCount_def] at hsplit; omega

/-- Every flux vector $b = (0, 2\pi w)$ lies in the range of `u1SystemMap d L`. -/
theorem zero_prod_two_pi_smul_mem_range_u1SystemMap (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)]
    (w : FaceIdx d → ℝ) :
    ((0 : Cochain3 d L), (2 * Real.pi) • w) ∈ LinearMap.range (u1SystemMap d L) := by
  obtain ⟨⟨φ, hφ⟩, hw⟩ :=
    surjective_planeFlux_domRestrict_ker_coboundary2 d L ((2 * Real.pi) • w)
  exact ⟨φ, Prod.ext (LinearMap.mem_ker.mp hφ) hw⟩

/-- Every link field's unwrapped plaquette field satisfies `u1SystemMap d L = 0`. -/
@[grind =] theorem u1SystemMap_plaquetteAngleField {d : ℕ} {L : Fin d → ℕ}
    [∀ μ, NeZero (L μ)] (θ : Cochain1 d L) :
    u1SystemMap d L (plaquetteAngleField θ) = 0 := by
  have heq : plaquetteAngleField θ = coboundary1 θ := by ext x f; simp
  rw [heq, ← LinearMap.mem_ker, ker_u1SystemMap]; exact LinearMap.mem_range_self coboundary1 θ

/-- For $w = 0$, $\{ \varphi \mid \mathcal{M}\varphi = 0 \} = \mathrm{im}\,\mathrm{d}_1$. -/
theorem setOf_u1SystemMap_eq_zero (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)] :
    { φ : Cochain2 d L | u1SystemMap d L φ = 0 } =
      (LinearMap.range (coboundary1 (d := d) (L := L)) : Set (Cochain2 d L)) := by
  ext φ; rw [Set.mem_ofPred_eq, ← LinearMap.mem_ker, ker_u1SystemMap, SetLike.mem_coe]

/-- Plaquette-angle blocking map $\mathcal{M}_{\mathrm{K}} : C^2_{\mathrm{f}} \to C^2_{\mathrm{c}}$
along refinement direction `μ`. -/
def angleBlockLinearMap {d : ℕ} (L : Fin d → ℕ) (μ : Fin d) :
    Cochain2 d (doubleExtent L μ) →ₗ[ℝ] Cochain2 d L :=
  angleBlockMap d L μ

@[simp, grind =] theorem angleBlockLinearMap_apply {d : ℕ} {L : Fin d → ℕ} {μ : Fin d}
    (φ : Cochain2 d (doubleExtent L μ)) :
    angleBlockLinearMap L μ φ = angleBlockMap d L μ φ := by rfl

/-- Linear operator coboundary intertwining identity
$\mathrm{d}_{\mathrm{c}} \circ \mathcal{M}_{\mathrm{K}} = \mathcal{M}'_{\mathrm{K}} \circ
\mathrm{d}_{\mathrm{f}}$. -/
theorem coboundary2_comp_angleBlockLinearMap {d : ℕ} (L : Fin d → ℕ) [∀ α, NeZero (L α)]
    (μ : Fin d) :
    (coboundary2 (d := d) (L := L)).comp (angleBlockLinearMap L μ) =
      (cubeBlockMap d L μ).comp (coboundary2 (d := d) (L := doubleExtent L μ)) := by
  refine LinearMap.ext fun φ ↦ funext fun X ↦ funext fun c ↦ ?_
  have hcb : coboundary2 φ = cubeCoboundary φ := by ext Y c'; exact coboundary2_apply φ Y c'
  simp only [LinearMap.comp_apply, coboundary2_apply, angleBlockLinearMap_apply, hcb]
  exact congrFun (congrFun (cubeCoboundary_angleBlockMap L μ φ) X) c

/-- Stacked refinement-level $U(1)$ linear system combining `coboundary2` and `angleBlockLinearMap`.
-/
def u1LevelSystemMap {d : ℕ} (L : Fin d → ℕ) (μ : Fin d) :
    Cochain2 d (doubleExtent L μ) →ₗ[ℝ] Cochain3 d (doubleExtent L μ) × Cochain2 d L :=
  (coboundary2 (d := d) (L := doubleExtent L μ)).prod (angleBlockLinearMap L μ)

@[simp, grind =] theorem u1LevelSystemMap_apply {d : ℕ} {L : Fin d → ℕ} {μ : Fin d}
    (φ : Cochain2 d (doubleExtent L μ)) :
    u1LevelSystemMap L μ φ = (coboundary2 φ, angleBlockLinearMap L μ φ) := by rfl

/-- Coarse Bianchi and flux inheritance: if `u1LevelSystemMap L μ φ = (0, Φ)`, then
`coboundary2 Φ = 0` and `planeFlux Φ = planeFlux φ`. -/
theorem coboundary2_and_planeFlux_of_u1LevelSystemMap_eq {d : ℕ} (L : Fin d → ℕ)
    [∀ α, NeZero (L α)] (μ : Fin d) {φ : Cochain2 d (doubleExtent L μ)} {Φ : Cochain2 d L}
    (h : u1LevelSystemMap L μ φ = (0, Φ)) :
    coboundary2 Φ = 0 ∧ planeFlux Φ = planeFlux φ := by
  have hB : coboundary2 φ = 0 := congrArg Prod.fst h
  have hK : angleBlockLinearMap L μ φ = Φ := congrArg Prod.snd h
  refine ⟨?_, ?_⟩
  · rw [← hK, ← LinearMap.comp_apply, coboundary2_comp_angleBlockLinearMap, LinearMap.comp_apply,
      hB, map_zero]
  · ext f
    rw [← hK, angleBlockLinearMap_apply, planeFlux_apply, ← planeFluxSum_def,
      planeFluxSum_angleBlockMap, embedEven_zero, planeFluxSum_def, ← planeFlux_apply]

/-! ### Exact Linear Constraint Layer and Admissible Plaquette Partitions -/

/-- Constraint-layer coupling matrix $\Gamma = \mathcal{M}_D^{-1} \mathcal{M}_F$. -/
noncomputable def solveMatrix {D F : Type*} [Fintype D] [DecidableEq D]
    (A_D : Matrix D D ℝ) (A_F : Matrix D F ℝ) : Matrix D F ℝ :=
  A_D⁻¹ * A_F

theorem solveMatrix_def {D F : Type*} [Fintype D] [DecidableEq D]
    (A_D : Matrix D D ℝ) (A_F : Matrix D F ℝ) : solveMatrix A_D A_F = A_D⁻¹ * A_F := by rfl

/-- Deterministic affine constraint layer $\varphi_D = -\Gamma \varphi_F + \mathcal{M}_D^{-1} b$. -/
noncomputable def solveDetermined {D F : Type*} [Fintype D] [DecidableEq D] [Fintype F]
    (A_D : Matrix D D ℝ) (A_F : Matrix D F ℝ) (b : D → ℝ) (φ_F : F → ℝ) : D → ℝ :=
  -(solveMatrix A_D A_F).mulVec φ_F + A_D⁻¹.mulVec b

theorem solveDetermined_def {D F : Type*} [Fintype D] [DecidableEq D] [Fintype F]
    (A_D : Matrix D D ℝ) (A_F : Matrix D F ℝ) (b : D → ℝ) (φ_F : F → ℝ) :
    solveDetermined A_D A_F b φ_F = -(solveMatrix A_D A_F).mulVec φ_F + A_D⁻¹.mulVec b := by rfl

/-- Exactness and uniqueness of the linear constraint solve when `IsUnit A_D.det`. -/
theorem mulVec_add_mulVec_eq_iff_solveDetermined {D F : Type*} [Fintype D] [DecidableEq D]
    [Fintype F] {A_D : Matrix D D ℝ} (hA : IsUnit A_D.det) (A_F : Matrix D F ℝ)
    (b : D → ℝ) (φ_F : F → ℝ) (φ_D : D → ℝ) :
    A_F.mulVec φ_F + A_D.mulVec φ_D = b ↔ φ_D = solveDetermined A_D A_F b φ_F := by
  constructor
  · intro h
    have hinv := congrArg A_D⁻¹.mulVec (eq_neg_add_of_add_eq h)
    rwa [mulVec_mulVec, nonsing_inv_mul _ hA, one_mulVec, mulVec_add, mulVec_neg,
      mulVec_mulVec, ← solveMatrix_def, ← solveDetermined_def] at hinv
  · rintro rfl
    rw [solveDetermined_def, solveMatrix_def, mulVec_add, mulVec_neg, mulVec_mulVec,
      mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hA, Matrix.one_mul, one_mulVec]
    abel

private def singleCochain2 {d : ℕ} {L : Fin d → ℕ} [DecidableEq (TorusSite d L)]
    [DecidableEq (FaceIdx d)] (p : TorusSite d L × FaceIdx d) : Cochain2 d L :=
  fun x f ↦ if (x, f) = p then 1 else 0

private lemma cochain2_eq_sum_singleCochain2 {d : ℕ} {L : Fin d → ℕ} [∀ μ, NeZero (L μ)]
    [DecidableEq (TorusSite d L)] [DecidableEq (FaceIdx d)] (φ : Cochain2 d L) :
    φ = ∑ p : TorusSite d L × FaceIdx d, φ p.1 p.2 • singleCochain2 p := by
  ext x f; simp [singleCochain2]

/-- Existence of an admissible free/determined plaquette partition on every periodic hypercubic
torus ($d \ge 2$): there exists `S` of cardinality $|F| = (d - 1)(V - 1)$ onto which
$\ker \mathcal{M}$ projects bijectively, and choosing any basis of $\mathrm{im}\,\mathcal{M}$
indexed by `Sᶜ` yields an equivalent block system `A_F *ᵥ φ_F + A_D *ᵥ φ_D = 0` with
`IsUnit A_D.det`. -/
theorem exists_admissible_plaquette_partition {d : ℕ} (hd : 2 ≤ d) (L : Fin d → ℕ)
    [∀ μ, NeZero (L μ)] :
    ∃ S : Finset (TorusSite d L × FaceIdx d),
      S.card = freePlaquetteCount d (latticeVolume d L) ∧
      Function.Bijective
        (fun (φ : LinearMap.ker (u1SystemMap d L)) (p : S) ↦ φ.1 p.1.1 p.1.2) ∧
      ∃ (A_F : Matrix (↑Sᶜ) S ℝ) (A_D : Matrix (↑Sᶜ) (↑Sᶜ) ℝ),
        IsUnit A_D.det ∧
        ∀ φ : Cochain2 d L,
          u1SystemMap d L φ = 0 ↔
            A_F.mulVec (fun p : S ↦ φ p.1.1 p.1.2) +
              A_D.mulVec (fun q : ↑Sᶜ ↦ φ q.1.1 q.1.2) = 0 := by
  classical
  let Idx := TorusSite d L × FaceIdx d
  let K := LinearMap.ker (u1SystemMap d L)
  let π : Idx → Module.Dual ℝ K := fun p ↦
    { toFun := fun φ ↦ φ.1 p.1 p.2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hspan_top : Submodule.span ℝ (Set.range π) = ⊤ := by
    rw [eq_top_iff]; intro α _
    obtain ⟨F, hF⟩ := α.exists_extend
    have hα_eq : α = ∑ p : Idx, F (singleCochain2 p) • π p := by
      ext φ
      have hFφ : F φ.1 = α φ := congr($hF φ)
      rw [← hFφ, cochain2_eq_sum_singleCochain2 φ.1, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, π, LinearMap.coe_mk, AddHom.coe_mk]
      ring
    rw [hα_eq]
    exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  let h0 : LinearIndepOn ℝ π ∅ := linearIndepOn_empty ℝ π
  let s0 : Set Idx := h0.extend (Set.empty_subset (Set.univ : Set Idx))
  let S : Finset Idx := s0.toFinset
  let eSet : S ≃ s0 :=
    ⟨fun p ↦ ⟨p.1, Set.mem_toFinset.mp p.2⟩, fun p ↦ ⟨p.1, Set.mem_toFinset.mpr p.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hli_S : LinearIndependent ℝ (fun p : S ↦ π p.1) :=
    (h0.linearIndepOn_extend _).linearIndependent.comp eSet eSet.injective
  have hspan_S : ⊤ ≤ Submodule.span ℝ (Set.range (fun p : S ↦ π p.1)) := by
    have hrng : Set.range (fun p : S ↦ π p.1) = π '' s0 := by ext f; simp [S]
    rw [hrng, h0.span_image_extend_eq_span_image, Set.image_univ, hspan_top]
  let bDual : Module.Basis S ℝ (Module.Dual ℝ K) := Module.Basis.mk hli_S hspan_S
  have hcard_S : S.card = freePlaquetteCount d (latticeVolume d L) := by
    have hfin := Module.finrank_eq_card_basis bDual
    rw [Fintype.card_coe, Subspace.dual_finrank_eq, finrank_ker_u1SystemMap,
      ← freePlaquetteCount_def] at hfin
    exact hfin.symm
  let projS : K →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun φ p ↦ φ.1 p.1.1 p.1.2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hinj_projS : Function.Injective projS := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro φ hφ; by_contra hne
    obtain ⟨f, hf_ne, _⟩ :=
      Submodule.exists_le_ker_of_notMem (p := (⊥ : Submodule ℝ K)) (v := φ) (by simp [hne])
    have hzero : ∀ g ∈ Submodule.span ℝ (Set.range (fun p : S ↦ π p.1)), g φ = 0 := fun g hg ↦
      Submodule.span_induction (fun _ ⟨p, hp⟩ ↦ hp ▸ congrFun (LinearMap.mem_ker.mp hφ) p)
        (by simp) (fun u v _ _ hu hv ↦ by simp [hu, hv]) (fun c u _ hu ↦ by simp [hu]) hg
    exact hf_ne (hzero f (hspan_S Submodule.mem_top))
  have hfin_eq : Module.finrank ℝ K = Module.finrank ℝ (S → ℝ) := by
    rw [finrank_ker_u1SystemMap, Module.finrank_pi, Fintype.card_coe, hcard_S,
      freePlaquetteCount_def]
  have hbij_projS : Function.Bijective projS :=
    ⟨hinj_projS, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hinj_projS⟩
  have hcard_compl : Fintype.card (↑Sᶜ) = determinedPlaquetteCount d (latticeVolume d L) := by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_prod, card_torusSite, card_faceIdx,
      mul_comm, hcard_S]
    have hsplit := plaquetteCount_eq_free_add_determined hd (latticeVolume_pos d L)
    rw [plaquetteCount_def] at hsplit; omega
  let eRng : LinearMap.range (u1SystemMap d L) ≃ₗ[ℝ] (↑Sᶜ → ℝ) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_range_u1SystemMap hd L, Module.finrank_pi,
      hcard_compl])
  let rowMap : Cochain2 d L →ₗ[ℝ] (↑Sᶜ → ℝ) :=
    eRng.toLinearMap.comp (u1SystemMap d L).rangeRestrict
  have hrow_eq_zero (φ : Cochain2 d L) : rowMap φ = 0 ↔ u1SystemMap d L φ = 0 := by
    simp only [rowMap, LinearMap.comp_apply, LinearEquiv.coe_coe, map_eq_zero_iff _ eRng.injective,
      Subtype.ext_iff, LinearMap.codRestrict_apply, ZeroMemClass.coe_zero]
  let embedF (u : S → ℝ) : Cochain2 d L := ∑ p : S, u p • singleCochain2 p.1
  let embedD (v : ↑Sᶜ → ℝ) : Cochain2 d L := ∑ q : ↑Sᶜ, v q • singleCochain2 q.1
  let A_F : Matrix (↑Sᶜ) S ℝ := Matrix.of fun q p ↦ rowMap (singleCochain2 p.1) q
  let A_D : Matrix (↑Sᶜ) (↑Sᶜ) ℝ := Matrix.of fun q r ↦ rowMap (singleCochain2 r.1) q
  have hmulF (u : S → ℝ) : A_F.mulVec u = rowMap (embedF u) := by
    ext q; simp only [embedF, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, A_F,
      mulVec, dotProduct, of_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hmulD (v : ↑Sᶜ → ℝ) : A_D.mulVec v = rowMap (embedD v) := by
    ext q; simp only [embedD, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, A_D,
      mulVec, dotProduct, of_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hembed_eval (T : Finset Idx) (w : T → ℝ) (x : TorusSite d L) (f : FaceIdx d) :
      (∑ p : T, w p • singleCochain2 p.1) x f =
        if h : (x, f) ∈ T then w ⟨(x, f), h⟩ else 0 := by
    simp only [Finset.sum_apply, Pi.smul_apply, singleCochain2, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨(x, f), h⟩]
      · simp
      · intro p _ hp; have hne : (x, f) ≠ p.1 := fun he ↦ hp (Subtype.ext he.symm); simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hne : (x, f) ≠ p.1 := fun he ↦ h (he ▸ p.2); simp [hne]
  have hsplit_φ (φ : Cochain2 d L) :
      φ = embedF (fun p : S ↦ φ p.1.1 p.1.2) + embedD (fun q : ↑Sᶜ ↦ φ q.1.1 q.1.2) := by
    ext x f
    change φ x f = embedF (fun p : S ↦ φ p.1.1 p.1.2) x f +
      embedD (fun q : ↑Sᶜ ↦ φ q.1.1 q.1.2) x f
    dsimp only [embedF, embedD]; rw [hembed_eval S, hembed_eval Sᶜ]
    by_cases h : (x, f) ∈ S
    · simp [h, Finset.notMem_compl.mpr h]
    · simp [h, Finset.mem_compl.mpr h]
  have hinj_AD : Function.Injective A_D.mulVec := by
    intro v₁ v₂ hv
    have hv0 : A_D.mulVec (v₁ - v₂) = 0 := by rw [mulVec_sub, hv, sub_self]
    rw [hmulD, hrow_eq_zero] at hv0
    let ψ : K := ⟨embedD (v₁ - v₂), LinearMap.mem_ker.mpr hv0⟩
    have hψ_proj : projS ψ = 0 := by
      ext p; change embedD (v₁ - v₂) p.1.1 p.1.2 = 0
      dsimp only [embedD]; rw [hembed_eval Sᶜ]; simp [Finset.notMem_compl.mpr p.2]
    have hψ0 : ψ = 0 := hinj_projS (by simpa using hψ_proj)
    ext q
    have hq : embedD (v₁ - v₂) q.1.1 q.1.2 = 0 :=
      congrFun (congrFun (congrArg Subtype.val hψ0) q.1.1) q.1.2
    dsimp only [embedD] at hq; rw [hembed_eval Sᶜ] at hq
    simpa [q.2, sub_eq_zero] using hq
  have hunit_AD : IsUnit A_D.det :=
    (Matrix.isUnit_iff_isUnit_det A_D).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj_AD)
  refine ⟨S, hcard_S, hbij_projS, A_F, A_D, hunit_AD, fun φ ↦ ?_⟩
  rw [← hrow_eq_zero, hmulF, hmulD, ← map_add, ← hsplit_φ]

/-! #### Explicit $d = 2$ Single-Closure Solve -/

/-- The $1 \times 1$ identity determined-plaquette block $\mathcal{M}_D = (1)$ in $d = 2$. -/
def determinedBlock2D : Matrix Unit Unit ℝ := 1

/-- The $1 \times (V - 1)$ row-of-ones free-plaquette block in $d = 2$. -/
def freeBlock2D (L : Fin 2 → ℕ) : Matrix Unit (FreePlaquetteIdx2D L) ℝ := Matrix.of fun _ _ ↦ 1

theorem isUnit_det_determinedBlock2D : IsUnit determinedBlock2D.det := by simp [determinedBlock2D]

/-- In two dimensions, `solveMatrix` on the single global-closure row equals the row of ones. -/
@[simp, grind =] theorem solveMatrix_twoD (L : Fin 2 → ℕ) :
    solveMatrix determinedBlock2D (freeBlock2D L) = freeBlock2D L := by
  simp [solveMatrix, determinedBlock2D]

/-- In two dimensions, `solveDetermined` sets the corner plaquette to $2\pi w - \sum_F \varphi_F$.
-/
theorem solveDetermined_twoD_apply (L : Fin 2 → ℕ) [∀ μ, NeZero (L μ)]
    (w : ℝ) (φ_F : FreePlaquetteIdx2D L → ℝ) :
    solveDetermined determinedBlock2D (freeBlock2D L) (fun _ ↦ 2 * Real.pi * w) φ_F () =
      2 * Real.pi * w - ∑ p : FreePlaquetteIdx2D L, φ_F p := by
  rw [solveDetermined_def, solveMatrix_twoD]
  simp only [determinedBlock2D, inv_one, one_mulVec, freeBlock2D, mulVec, dotProduct, of_apply,
    one_mul, Pi.add_apply, Pi.neg_apply]; ring

/-- The top-right corner site $p_* = (L_0 - 1, L_1 - 1)$ closing the two-torus surface relation. -/
def cornerSite2D (L : Fin 2 → ℕ) : TorusSite 2 L :=
  shiftNat (shiftNat 0 0 (L 0 - 1)) 1 (L 1 - 1)

theorem cornerSite2D_def (L : Fin 2 → ℕ) :
    cornerSite2D L = shiftNat (shiftNat 0 0 (L 0 - 1)) 1 (L 1 - 1) := by rfl

private lemma cornerSite2D_iff {L : Fin 2 → ℕ} [∀ μ, NeZero (L μ)] {x : TorusSite 2 L} :
    (ZMod.val (x 0) + 1 = L 0 ∧ ZMod.val (x 1) + 1 = L 1) ↔ x = cornerSite2D L := by
  have h0 : 1 ≤ L 0 := Nat.pos_of_ne_zero (NeZero.ne (L 0))
  have h1 : 1 ≤ L 1 := Nat.pos_of_ne_zero (NeZero.ne (L 1))
  have hc0 : ZMod.val (cornerSite2D L 0) = L 0 - 1 := by
    simp only [cornerSite2D, shiftNat_def, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Function.update_self, Pi.zero_apply, zero_add]
    exact ZMod.val_natCast_of_lt (by omega)
  have hc1 : ZMod.val (cornerSite2D L 1) = L 1 - 1 := by
    simp only [cornerSite2D, shiftNat_def, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), Pi.zero_apply, zero_add]
    exact ZMod.val_natCast_of_lt (by omega)
  constructor
  · rintro ⟨hx0, hx1⟩; ext μ; fin_cases μ
    · dsimp; apply ZMod.val_injective; omega
    · dsimp; apply ZMod.val_injective; omega
  · rintro rfl; exact ⟨by omega, by omega⟩

/-- Completed two-dimensional unwrapped plaquette field assigning `φ_F` to free plaquettes and
`solveDetermined` ($2\pi w - \sum_F \varphi_F$) to `cornerSite2D L`. -/
noncomputable def completePlaquette2D (L : Fin 2 → ℕ) [∀ μ, NeZero (L μ)]
    (w : ℝ) (φ_F : FreePlaquetteIdx2D L → ℝ) : Cochain2 2 L :=
  fun x _ ↦
    if hx : ZMod.val (x 0) + 1 = L 0 ∧ ZMod.val (x 1) + 1 = L 1 then
      solveDetermined determinedBlock2D (freeBlock2D L) (fun _ ↦ 2 * Real.pi * w) φ_F ()
    else φ_F ⟨x, hx⟩

@[simp, grind =] theorem completePlaquette2D_free {L : Fin 2 → ℕ} [∀ μ, NeZero (L μ)]
    (w : ℝ) (φ_F : FreePlaquetteIdx2D L → ℝ) (p : FreePlaquetteIdx2D L) (f : FaceIdx 2) :
    completePlaquette2D L w φ_F p.1 f = φ_F p := by simp [completePlaquette2D, p.2]

theorem completePlaquette2D_corner {L : Fin 2 → ℕ} [∀ μ, NeZero (L μ)]
    (w : ℝ) (φ_F : FreePlaquetteIdx2D L → ℝ) (f : FaceIdx 2) :
    completePlaquette2D L w φ_F (cornerSite2D L) f =
      2 * Real.pi * w - ∑ p : FreePlaquetteIdx2D L, φ_F p := by
  simp [completePlaquette2D, cornerSite2D_iff.mpr rfl, solveDetermined_twoD_apply]

/-- Exactness of `completePlaquette2D L w φ_F`: sums to $2\pi w$ across $T^2$ and solves
`u1SystemMap 2 L φ = (0, fun _ ↦ 2 * Real.pi * w)`. -/
theorem sum_and_u1SystemMap_completePlaquette2D (L : Fin 2 → ℕ) [∀ μ, NeZero (L μ)]
    (w : ℝ) (φ_F : FreePlaquetteIdx2D L → ℝ) :
    (∑ x : TorusSite 2 L, completePlaquette2D L w φ_F x ⟨(0, 1), by decide⟩) = 2 * Real.pi * w ∧
      u1SystemMap 2 L (completePlaquette2D L w φ_F) = (0, fun _ ↦ 2 * Real.pi * w) := by
  let pStar := cornerSite2D L
  let eSite : FreePlaquetteIdx2D L ⊕ Unit ≃ TorusSite 2 L :=
    { toFun := Sum.elim Subtype.val (fun _ ↦ pStar)
      invFun := fun x ↦
        if hx : ZMod.val (x 0) + 1 = L 0 ∧ ZMod.val (x 1) + 1 = L 1 then Sum.inr ()
        else Sum.inl ⟨x, hx⟩
      left_inv := fun s ↦ by
        rcases s with p | ⟨⟩
        · simp [p.2]
        · simp [pStar, cornerSite2D_iff.mpr rfl]
      right_inv := fun x ↦ by
        by_cases hx : ZMod.val (x 0) + 1 = L 0 ∧ ZMod.val (x 1) + 1 = L 1
        · simp [hx, pStar, (cornerSite2D_iff.mp hx).symm]
        · simp [hx] }
  have hsum : (∑ x : TorusSite 2 L, completePlaquette2D L w φ_F x ⟨(0, 1), by decide⟩) =
      2 * Real.pi * w := by
    rw [← eSite.sum_comp, Fintype.sum_sum_type]; simp [eSite, pStar, completePlaquette2D_corner]
  refine ⟨hsum, ?_⟩
  rw [u1SystemMap_apply]; refine Prod.ext ?_ ?_
  · ext x ⟨⟨μ, ν, ρ⟩, hμν, hνρ⟩
    have := μ.isLt; have := ν.isLt; have := ρ.isLt
    change μ.val < ν.val at hμν; change ν.val < ρ.val at hνρ; omega
  · ext ⟨⟨μ, ν⟩, hμν⟩; dsimp only
    have hlt : μ.val < ν.val := hμν
    have := μ.isLt; have := ν.isLt
    have hμ : μ = 0 := Fin.ext (by omega)
    have hν : ν = 1 := Fin.ext (by omega)
    subst hμ hν
    rw [planeFlux_apply, ← Fintype.sum_prod_type']
    let eProd : ZMod (L 0) × ZMod (L 1) ≃ TorusSite 2 L :=
      { toFun := fun p ↦ Function.update (Function.update 0 0 p.1) 1 p.2
        invFun := fun x ↦ (x 0, x 1)
        left_inv := fun p ↦ by simp
        right_inv := fun x ↦ by ext i; fin_cases i <;> simp }
    exact (eProd.sum_comp fun x ↦ completePlaquette2D L w φ_F x ⟨(0, 1), by decide⟩).trans hsum

/-! ### Constant Jacobian on Hausdorff Measure and Pushforward Log-Density -/

/-- For every matrix `Γ : Matrix D F ℝ`, $I_{|F|} + \Gamma^\top \Gamma$ is positive definite. -/
theorem posDef_one_add_transpose_mul_self {D F : Type*} [Fintype D] [Finite F] [DecidableEq F]
    (Γ : Matrix D F ℝ) : (1 + Γᵀ * Γ).PosDef := by
  cases nonempty_fintype F
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    simp only [conjTranspose_apply, star_trivial, Matrix.add_apply, Matrix.one_apply,
      Matrix.mul_apply, transpose_apply]
    congr 1
    · rcases eq_or_ne i j with rfl | hij
      · simp
      · simp [hij, hij.symm]
    · exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · have hq : dotProduct (star x) ((1 + Γᵀ * Γ).mulVec x) =
        dotProduct x x + dotProduct (Γ.mulVec x) (Γ.mulVec x) := by
      rw [star_trivial, add_mulVec, one_mulVec, dotProduct_add, ← mulVec_mulVec, dotProduct_mulVec,
        vecMul_transpose]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    have hx_pos : 0 < dotProduct x x :=
      Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (x i))
        ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
    have hΓ_nn : 0 ≤ dotProduct (Γ.mulVec x) (Γ.mulVec x) :=
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    linarith

/-- For every matrix `Γ : Matrix D F ℝ`, $\det(I_{|F|} + \Gamma^\top \Gamma) > 0$. -/
theorem det_one_add_transpose_mul_self_pos {D F : Type*} [Fintype D] [Fintype F] [DecidableEq F]
    (Γ : Matrix D F ℝ) : 0 < (1 + Γᵀ * Γ).det :=
  (posDef_one_add_transpose_mul_self Γ).det_pos

/-- Linear graph embedding $B = (I_{|F|}, -\Gamma^\top)^\top$ sending `φ_F` to `(φ_F, -Γ *ᵥ φ_F)`.
-/
noncomputable def graphEmbedLinear {D F : Type*} [Fintype F] (Γ : Matrix D F ℝ) :
    EuclideanSpace ℝ F →ₗ[ℝ] EuclideanSpace ℝ (F ⊕ D) where
  toFun φ_F := WithLp.toLp 2 (Sum.elim φ_F.ofLp (-Γ.mulVec φ_F.ofLp))
  map_add' u v := by
    ext s; rcases s with k | j
    · rfl
    · change (-Γ.mulVec (u.ofLp + v.ofLp)) j = (-Γ.mulVec u.ofLp + -Γ.mulVec v.ofLp) j
      rw [mulVec_add, neg_add]
  map_smul' c u := by
    ext s; rcases s with k | j
    · rfl
    · change (-Γ.mulVec (c • u.ofLp)) j = c * (-Γ.mulVec u.ofLp) j
      rw [mulVec_smul, Pi.neg_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, mul_neg]

@[simp, grind =] theorem graphEmbedLinear_inl {D F : Type*} [Fintype F] (Γ : Matrix D F ℝ)
    (φ_F : EuclideanSpace ℝ F) (k : F) :
    (graphEmbedLinear Γ φ_F).ofLp (Sum.inl k) = φ_F.ofLp k := by rfl

@[simp, grind =] theorem graphEmbedLinear_inr {D F : Type*} [Fintype F] (Γ : Matrix D F ℝ)
    (φ_F : EuclideanSpace ℝ F) (j : D) :
    (graphEmbedLinear Γ φ_F).ofLp (Sum.inr j) = -(Γ.mulVec φ_F.ofLp j) := by rfl

/-- The Gram matrix of `graphEmbedLinear Γ` on `EuclideanSpace.basisFun F ℝ` equals
$I_{|F|} + \Gamma^\top \Gamma$. -/
theorem gram_graphEmbedLinear {D F : Type*} [Fintype D] [Fintype F] [DecidableEq F]
    (Γ : Matrix D F ℝ) :
    Matrix.gram ℝ (fun k : F ↦ graphEmbedLinear Γ (EuclideanSpace.basisFun F ℝ k)) =
      1 + Γᵀ * Γ := by
  ext k₁ k₂
  rw [Matrix.gram_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fintype.sum_sum_type, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply]
  have hsingle (k : F) : (EuclideanSpace.basisFun F ℝ k).ofLp = Pi.single k 1 := by
    ext i; rcases eq_or_ne i k with rfl | hik
    · simp [EuclideanSpace.basisFun_apply]
    · simp [EuclideanSpace.basisFun_apply, hik]
  congr 1
  · simp only [graphEmbedLinear_inl, hsingle, Pi.single_apply]
    rcases eq_or_ne k₁ k₂ with rfl | hk
    · simp
    · simp [hk]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [graphEmbedLinear_inr, hsingle, mulVec, dotProduct, Pi.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, transpose_apply]; ring

/-- The Euclidean volume element (`normDet`) of `graphEmbedLinear Γ` equals
$\sqrt{\det(I_{|F|} + \Gamma^\top \Gamma)}$. -/
theorem normDet_graphEmbedLinear {D F : Type*} [Fintype D] [Fintype F] [DecidableEq F]
    (Γ : Matrix D F ℝ) :
    (graphEmbedLinear Γ).normDet = Real.sqrt (1 + Γᵀ * Γ).det := by
  have h := LinearMap.normDet_sq_eq_det_gram (graphEmbedLinear Γ) (EuclideanSpace.basisFun F ℝ)
  have hsq : (graphEmbedLinear Γ).normDet ^ 2 = (1 + Γᵀ * Γ).det := by
    rw [← gram_graphEmbedLinear Γ]; exact_mod_cast h
  rw [← hsq, Real.sqrt_sq (LinearMap.normDet_nonneg _)]

/-- Affine constraint completion $\varphi_F \mapsto \varphi_0 + B \varphi_F$ in
`EuclideanSpace ℝ (F ⊕ D)`. -/
noncomputable def affineConstraintMap {D F : Type*} [Fintype F]
    (Γ : Matrix D F ℝ) (φ₀ : D → ℝ) (φ_F : EuclideanSpace ℝ F) : EuclideanSpace ℝ (F ⊕ D) :=
  WithLp.toLp 2 (Sum.elim (0 : F → ℝ) φ₀) + graphEmbedLinear Γ φ_F

@[simp, grind =] theorem affineConstraintMap_inl {D F : Type*} [Fintype F]
    (Γ : Matrix D F ℝ) (φ₀ : D → ℝ) (φ_F : EuclideanSpace ℝ F) (k : F) :
    (affineConstraintMap Γ φ₀ φ_F).ofLp (Sum.inl k) = φ_F.ofLp k := by simp [affineConstraintMap]

@[simp, grind =] theorem affineConstraintMap_inr {D F : Type*} [Fintype F]
    (Γ : Matrix D F ℝ) (φ₀ : D → ℝ) (φ_F : EuclideanSpace ℝ F) (j : D) :
    (affineConstraintMap Γ φ₀ φ_F).ofLp (Sum.inr j) = -(Γ.mulVec φ_F.ofLp j) + φ₀ j := by
  change φ₀ j + -(Γ.mulVec φ_F.ofLp j) = -(Γ.mulVec φ_F.ofLp j) + φ₀ j; ring

/-- Orthogonal coordinate projection onto the free coordinates `EuclideanSpace ℝ F`. -/
noncomputable def projFreeEuclidean {D F : Type*} (φ : EuclideanSpace ℝ (F ⊕ D)) :
    EuclideanSpace ℝ F :=
  WithLp.toLp 2 (φ.ofLp ∘ Sum.inl)

@[simp, grind =] theorem projFreeEuclidean_affineConstraintMap {D F : Type*} [Fintype F]
    (Γ : Matrix D F ℝ) (φ₀ : D → ℝ) (φ_F : EuclideanSpace ℝ F) :
    projFreeEuclidean (affineConstraintMap Γ φ₀ φ_F) = φ_F := by ext k; simp [projFreeEuclidean]

/-- Exact constraint satisfaction of `affineConstraintMap` when `IsUnit A_D.det`. -/
theorem affineConstraintMap_satisfies_system {D F : Type*} [Fintype D] [DecidableEq D] [Fintype F]
    {A_D : Matrix D D ℝ} (hA : IsUnit A_D.det) (A_F : Matrix D F ℝ) (b : D → ℝ)
    (φ_F : EuclideanSpace ℝ F) :
    let φ := affineConstraintMap (solveMatrix A_D A_F) (A_D⁻¹.mulVec b) φ_F
    A_F.mulVec (φ.ofLp ∘ Sum.inl) + A_D.mulVec (φ.ofLp ∘ Sum.inr) = b := by
  intro φ
  have hF : (φ.ofLp ∘ Sum.inl) = φ_F.ofLp := funext fun k ↦ affineConstraintMap_inl _ _ _ k
  have hD : (φ.ofLp ∘ Sum.inr) = solveDetermined A_D A_F b φ_F.ofLp :=
    funext fun j ↦ affineConstraintMap_inr _ _ _ j
  rw [hF, hD]; exact (mulVec_add_mulVec_eq_iff_solveDetermined hA A_F b φ_F.ofLp _).mpr rfl

private lemma continuous_projFreeEuclidean {D F : Type*} :
    Continuous (projFreeEuclidean (D := D) (F := F)) :=
  (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun k ↦ (continuous_apply (Sum.inl k)).comp (PiLp.continuous_ofLp 2 _))

private lemma measurableEmbedding_affineConstraintMap {D F : Type*} [Finite D] [Fintype F]
    (Γ : Matrix D F ℝ) (φ₀ : D → ℝ) :
    MeasurableEmbedding (affineConstraintMap Γ φ₀) := by
  cases nonempty_fintype D
  let f := affineConstraintMap Γ φ₀
  let π := projFreeEuclidean (D := D) (F := F)
  have hleft : Function.LeftInverse π f := projFreeEuclidean_affineConstraintMap Γ φ₀
  have hf_cont : Continuous f :=
    continuous_const.add (graphEmbedLinear Γ).continuous_of_finiteDimensional
  have hπ_cont : Continuous π := continuous_projFreeEuclidean
  have hrng_eq : Set.range f = { φ | f (π φ) = φ } :=
    Set.ext fun φ ↦ ⟨fun ⟨φ_F, h⟩ ↦ h ▸ congrArg f (hleft φ_F), fun h ↦ ⟨π φ, h⟩⟩
  have hrng_meas : MeasurableSet (Set.range f) := by
    rw [hrng_eq]; exact (isClosed_eq (hf_cont.comp hπ_cont) continuous_id).measurableSet
  refine ⟨hleft.injective, hf_cont.measurable, fun s hs ↦ ?_⟩
  have himg : f '' s = Set.range f ∩ π ⁻¹' s := Set.ext fun φ ↦
    ⟨fun ⟨φ_F, hφ_F, h⟩ ↦ ⟨⟨φ_F, h⟩, by simpa [← h, f, π] using hφ_F⟩,
      fun ⟨⟨φ_F, h⟩, hπs⟩ ↦ ⟨φ_F, by simpa [← h, f, π] using hπs, h⟩⟩
  rw [himg]; exact hrng_meas.inter (hπ_cont.measurable hs)

/-- Constant Hausdorff volume scaling under `affineConstraintMap Γ φ₀`:
$\mu_{\mathrm{H}}^{|F|}(\mathrm{affineConstraintMap}\,\Gamma\,\varphi_0(s)) =
\sqrt{\det(I_{|F|} + \Gamma^\top \Gamma)} \cdot \mathrm{volume}(s)$. -/
theorem euclideanHausdorffMeasure_image_affineConstraintMap {D F : Type*}
    [Fintype D] [Fintype F] [DecidableEq F]
    (Γ : Matrix D F ℝ) (φ₀ : D → ℝ) (s : Set (EuclideanSpace ℝ F)) :
    μHE[Fintype.card F] (affineConstraintMap Γ φ₀ '' s) =
      ENNReal.ofReal (Real.sqrt (1 + Γᵀ * Γ).det) * MeasureTheory.volume s := by
  let c : EuclideanSpace ℝ (F ⊕ D) := WithLp.toLp 2 (Sum.elim (0 : F → ℝ) φ₀)
  have himg : affineConstraintMap Γ φ₀ '' s =
      IsometryEquiv.vaddConst c '' (graphEmbedLinear Γ '' s) := by
    ext y; simp only [Set.mem_image, IsometryEquiv.vaddConst_apply, vadd_eq_add]
    exact ⟨fun ⟨x, hx, hy⟩ ↦ ⟨graphEmbedLinear Γ x, ⟨x, hx, rfl⟩, by
        simpa [affineConstraintMap, c, add_comm] using hy⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦ ⟨x, hx, by simpa [affineConstraintMap, c, add_comm] using hy⟩⟩
  have hfin : Fintype.card F = Module.finrank ℝ (EuclideanSpace ℝ F) :=
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := F)).symm
  rw [himg, (IsometryEquiv.vaddConst c).isometry.euclideanHausdorffMeasure_image, hfin,
    LinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume, normDet_graphEmbedLinear]

private lemma map_volume_affineConstraintMap {D F : Type*}
    [Fintype D] [Fintype F] [DecidableEq F] (Γ : Matrix D F ℝ) (φ₀ : D → ℝ) :
    Measure.map (affineConstraintMap Γ φ₀) MeasureTheory.volume =
      ENNReal.ofReal (Real.sqrt (1 + Γᵀ * Γ).det)⁻¹ •
        (μHE[Fintype.card F]).restrict (Set.range (affineConstraintMap Γ φ₀)) := by
  let f := affineConstraintMap Γ φ₀
  let J := Real.sqrt (1 + Γᵀ * Γ).det
  have hJ_pos : 0 < J := Real.sqrt_pos.mpr (det_one_add_transpose_mul_self_pos Γ)
  have hf_emb : MeasurableEmbedding f := measurableEmbedding_affineConstraintMap Γ φ₀
  ext t ht
  rw [Measure.map_apply hf_emb.measurable ht, smul_apply, Measure.restrict_apply ht,
    ← Set.image_preimage_eq_inter_range,
    euclideanHausdorffMeasure_image_affineConstraintMap Γ φ₀ (f ⁻¹' t), smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hJ_pos.le), inv_mul_cancel₀ hJ_pos.ne',
    ENNReal.ofReal_one, one_mul]

/-- Pushforward density formula on the constraint manifold with respect to $|F|$-dimensional
Hausdorff measure, dividing `q_F` by $\sqrt{\det(I_{|F|} + \Gamma^\top \Gamma)}$. -/
theorem map_withDensity_affineConstraintMap {D F : Type*}
    [Fintype D] [Fintype F] [DecidableEq F]
    (Γ : Matrix D F ℝ) (φ₀ : D → ℝ) (q_F : EuclideanSpace ℝ F → ℝ) :
    (MeasureTheory.volume.withDensity fun φ_F ↦ ENNReal.ofReal (q_F φ_F)).map
        (affineConstraintMap Γ φ₀) =
      ((μHE[Fintype.card F]).restrict (Set.range (affineConstraintMap Γ φ₀))).withDensity
        fun φ ↦ ENNReal.ofReal
          (q_F (WithLp.toLp 2 (φ.ofLp ∘ Sum.inl)) / Real.sqrt (1 + Γᵀ * Γ).det) := by
  let f := affineConstraintMap Γ φ₀
  let J := Real.sqrt (1 + Γᵀ * Γ).det
  have hJ_pos : 0 < J := Real.sqrt_pos.mpr (det_one_add_transpose_mul_self_pos Γ)
  have hf_emb : MeasurableEmbedding f := measurableEmbedding_affineConstraintMap Γ φ₀
  let g₀ : EuclideanSpace ℝ (F ⊕ D) → ENNReal := fun φ ↦ ENNReal.ofReal (q_F (projFreeEuclidean φ))
  have hcomp : (fun φ_F ↦ ENNReal.ofReal (q_F φ_F)) = g₀ ∘ f := by ext φ_F; simp [g₀, f]
  rw [hcomp, hf_emb.map_withDensity_comp g₀, map_volume_affineConstraintMap Γ φ₀]
  ext t ht
  rw [withDensity_apply _ ht, withDensity_apply _ ht, Measure.restrict_smul,
    lintegral_smul_measure, smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun φ ↦ ?_
  dsimp only [g₀, projFreeEuclidean]
  by_cases hq : 0 ≤ q_F (WithLp.toLp 2 (φ.ofLp ∘ Sum.inl))
  · rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hJ_pos.le), inv_mul_eq_div]
  · have hq_neg : q_F (WithLp.toLp 2 (φ.ofLp ∘ Sum.inl)) < 0 := not_le.mp hq
    rw [ENNReal.ofReal_of_nonpos hq_neg.le,
      ENNReal.ofReal_of_nonpos (div_neg_of_neg_of_pos hq_neg hJ_pos).le, mul_zero]

/-- Constant log-density Jacobian identity on the constraint manifold: whenever `0 < q_F φ_F`,
the log-density shifts by $-\frac{1}{2} \log \det(I_{|F|} + \Gamma^\top \Gamma)$, independent of
`φ_F` and `φ₀` ($= \mathcal{M}_D^{-1} b$). -/
theorem log_constraintDensity_eq {D F : Type*}
    [Fintype D] [Fintype F] [DecidableEq F]
    (Γ : Matrix D F ℝ) (φ₀ : D → ℝ) {q_F : EuclideanSpace ℝ F → ℝ} {φ_F : EuclideanSpace ℝ F}
    (hq : 0 < q_F φ_F) :
    let φ := affineConstraintMap Γ φ₀ φ_F
    Real.log (q_F (WithLp.toLp 2 (φ.ofLp ∘ Sum.inl)) / Real.sqrt (1 + Γᵀ * Γ).det) =
      Real.log (q_F φ_F) - (1 / 2 : ℝ) * Real.log (1 + Γᵀ * Γ).det := by
  intro φ
  have hπ : (WithLp.toLp 2 (φ.ofLp ∘ Sum.inl) : EuclideanSpace ℝ F) = φ_F :=
    projFreeEuclidean_affineConstraintMap Γ φ₀ φ_F
  have hdet := det_one_add_transpose_mul_self_pos Γ
  rw [hπ, Real.log_div hq.ne' (Real.sqrt_pos.mpr hdet).ne', Real.log_sqrt hdet.le]; ring

/-! ### Torus Integrality, Unimodular Sufficiency, and $1 \times 1$ Counterexample -/

private lemma coe_addCircle_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) (p : ℝ) :
    ((∑ i ∈ s, f i : ℝ) : AddCircle p) = ∑ i ∈ s, (f i : AddCircle p) :=
  map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples p)) f s

/-- Necessary and sufficient integrality condition: $\varphi_D = -\Gamma \varphi_F + c$ descends to
$\mathbb{T}^{|F|} \to \mathbb{T}^{|D|}$ (`AddCircle (2 * Real.pi)`) iff every entry of `Γ` is an
integer. -/
theorem exists_torusCompletion_iff_forall_exists_int {D F : Type*} [Fintype F]
    (Γ : Matrix D F ℝ) (c : D → ℝ) :
    (∃ g : (F → AddCircle (2 * Real.pi)) → (D → AddCircle (2 * Real.pi)),
      ∀ (φ_F : F → ℝ) (j : D),
        g (fun k ↦ (φ_F k : AddCircle (2 * Real.pi))) j =
          ((-Γ.mulVec φ_F j + c j : ℝ) : AddCircle (2 * Real.pi))) ↔
      ∀ (j : D) (k : F), ∃ n : ℤ, Γ j k = (n : ℝ) := by
  classical
  constructor
  · rintro ⟨g, hg⟩ j k
    let φ₀ : F → ℝ := 0
    let φ₁ : F → ℝ := Pi.single k (2 * Real.pi)
    have htorus_eq : (fun i : F ↦ (φ₁ i : AddCircle (2 * Real.pi))) =
        fun i : F ↦ (φ₀ i : AddCircle (2 * Real.pi)) := by
      ext i; rcases eq_or_ne i k with rfl | hi
      · simp [φ₁, φ₀, AddCircle.coe_period]
      · simp [φ₁, φ₀, hi]
    have hgj : g (fun i ↦ (φ₁ i : AddCircle (2 * Real.pi))) j =
        g (fun i ↦ (φ₀ i : AddCircle (2 * Real.pi))) j := by rw [htorus_eq]
    have hm₀ : Γ.mulVec φ₀ j = 0 := by simp [φ₀]
    have hm₁ : Γ.mulVec φ₁ j = Γ j k * (2 * Real.pi) := by simp [φ₁, mulVec_single]
    rw [hg φ₁ j, hg φ₀ j, hm₀, hm₁, neg_zero, zero_add] at hgj
    have hsub : ((-(Γ j k * (2 * Real.pi)) : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
      have h1 : ((-(Γ j k * (2 * Real.pi)) + c j : ℝ) : AddCircle (2 * Real.pi)) -
          (c j : AddCircle (2 * Real.pi)) = 0 := sub_eq_zero.mpr hgj
      rwa [AddCircle.coe_add, add_sub_cancel_right] at h1
    rw [AddCircle.coe_neg, neg_eq_zero, AddCircle.coe_eq_zero_iff] at hsub
    obtain ⟨n, hn⟩ := hsub; rw [zsmul_eq_mul] at hn
    exact ⟨n, mul_right_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) hn.symm⟩
  · intro hΓ
    let N : D → F → ℤ := fun j k ↦ (hΓ j k).choose
    have hN : ∀ j k, Γ j k = (N j k : ℝ) := fun j k ↦ (hΓ j k).choose_spec
    refine ⟨fun θ_F j ↦ -(∑ k : F, N j k • θ_F k) + (c j : AddCircle (2 * Real.pi)),
      fun φ_F j ↦ ?_⟩
    have hsum : (∑ k : F, N j k • (φ_F k : AddCircle (2 * Real.pi))) =
        ((Γ.mulVec φ_F j : ℝ) : AddCircle (2 * Real.pi)) := by
      rw [mulVec, dotProduct, coe_addCircle_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← AddCircle.coe_zsmul, zsmul_eq_mul, ← hN j k]
    dsimp only; rw [hsum, ← AddCircle.coe_neg, ← AddCircle.coe_add]

/-- Unimodular sufficiency: if `A_D : Matrix D D ℤ` has unit determinant and `A_F : Matrix D F ℤ`
is integer, then `A_D` is nonsingular over $\mathbb{R}$ and every entry of `solveMatrix` is an
integer. -/
theorem isUnit_det_and_solveMatrix_int_of_isUnit_det {D F : Type*} [Fintype D] [DecidableEq D]
    {A_D : Matrix D D ℤ} (hA : IsUnit A_D.det) (A_F : Matrix D F ℤ) :
    IsUnit (A_D.map (Int.cast : ℤ → ℝ)).det ∧
      ∀ (j : D) (k : F), ∃ n : ℤ,
        solveMatrix (A_D.map (Int.cast : ℤ → ℝ)) (A_F.map (Int.cast : ℤ → ℝ)) j k = (n : ℝ) := by
  let M : Matrix D D ℝ := A_D.map (Int.cast : ℤ → ℝ)
  let N : Matrix D D ℝ := A_D⁻¹.map (Int.cast : ℤ → ℝ)
  have hmap_sq : M = (Int.castRingHom ℝ).mapMatrix A_D := by ext i j; simp [M]
  have hdet_real : M.det = ((A_D.det : ℤ) : ℝ) := by rw [hmap_sq, ← RingHom.map_det]; rfl
  have hunit_real : IsUnit M.det := hdet_real ▸ (Int.castRingHom ℝ).isUnit_map hA
  have hmul_real : M * N = 1 := by
    ext i j
    have hij := congrFun (congrFun (mul_nonsing_inv A_D hA) i) j
    simp only [M, N, Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply] at hij ⊢
    exact_mod_cast hij
  have hinv_eq : M⁻¹ = N := by
    calc M⁻¹ = M⁻¹ * (M * N) := by rw [hmul_real, Matrix.mul_one]
      _ = (M⁻¹ * M) * N := (Matrix.mul_assoc _ _ _).symm
      _ = N := by rw [nonsing_inv_mul M hunit_real, Matrix.one_mul]
  refine ⟨hunit_real, fun j k ↦ ⟨(A_D⁻¹ * A_F) j k, ?_⟩⟩
  change solveMatrix M (A_F.map (Int.cast : ℤ → ℝ)) j k = _
  rw [solveMatrix_def, hinv_eq]; simp [N, Matrix.mul_apply]

/-- Unit-pivot elimination criterion: if `A_D : Matrix (Fin m) (Fin m) ℤ` is upper-triangular and
every diagonal pivot is $\pm 1$, then `IsUnit A_D.det`. -/
theorem isUnit_det_of_blockTriangular_unit_pivots {m : ℕ} {A_D : Matrix (Fin m) (Fin m) ℤ}
    (htri : A_D.BlockTriangular id) (hpiv : ∀ i : Fin m, A_D i i = 1 ∨ A_D i i = -1) :
    IsUnit A_D.det := by
  rw [det_of_isUpperTriangular htri]
  refine Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one fun i _ ↦ ?_
  rcases hpiv i with h1 | hm1
  · rw [h1]; exact isUnit_one
  · rw [hm1]; exact isUnit_one.neg

/-- Unimodularity is sufficient but not necessary for integrality of `Γ`: for $\mathcal{M}_D =
\mathcal{M}_F = (2)$ on `Fin 1`, `¬ IsUnit A_D.det` over $\mathbb{Z}$ yet `Γ = (1)` is integer. -/
theorem exists_non_unimodular_integer_solveMatrix :
    let A_D : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ ↦ 2
    let A_F : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ ↦ 2
    ¬ IsUnit A_D.det ∧
      IsUnit (A_D.map (Int.cast : ℤ → ℝ)).det ∧
      solveMatrix (A_D.map (Int.cast : ℤ → ℝ)) (A_F.map (Int.cast : ℤ → ℝ)) 0 0 =
        ((1 : ℤ) : ℝ) := by
  intro A_D A_F
  have hnot_unit : ¬ IsUnit A_D.det := by
    have hdet : A_D.det = 2 := by simp [A_D]
    rw [hdet, Int.isUnit_iff]; omega
  let M2 : Matrix (Fin 1) (Fin 1) ℝ := A_D.map (Int.cast : ℤ → ℝ)
  have hunit_real : IsUnit M2.det := by
    have hdet : M2.det = 2 := by simp [M2, A_D]
    rw [hdet]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hsolve : solveMatrix M2 M2 = 1 := by rw [solveMatrix_def, nonsing_inv_mul _ hunit_real]
  exact ⟨hnot_unit, hunit_real, by simpa [M2] using congrFun (congrFun hsolve 0) 0⟩

/-! ### Wrapped Lifts, Defect Readout, and Weak-Coupling Gaussian Expansion -/

/-- Single-level monopole readout: when `coboundary2 φ = 0` and all free plaquettes `p ∈ F` lie in
$(-\pi, \pi]$, every free lift vanishes, the wrapped coboundary equals $2\pi\, m_c(x)$, and
`monopoleCurrent φ` is determined solely by `angleLift` on `p ∉ F`. -/
theorem singleLevel_monopole_readout {d : ℕ} {L : Fin d → ℕ} [∀ μ, NeZero (L μ)]
    {φ : Cochain2 d L} (hφ : coboundary2 φ = 0)
    (F : Finset (TorusSite d L × FaceIdx d))
    (hF : ∀ p ∈ F, φ p.1 p.2 ∈ Set.Ioc (-Real.pi) Real.pi) :
    (∀ p ∈ F, liftField φ p.1 p.2 = 0) ∧
    (∀ (x : TorusSite d L) (c : CubeIdx d),
      cubeCoboundary (wrapField φ) x c = 2 * Real.pi * (monopoleCurrent φ x c : ℝ)) ∧
    (∀ (x : TorusSite d L) (c : CubeIdx d),
      monopoleCurrent φ x c =
        -∑ p ∈ Finset.univ \ F, cubeBoundaryWeight x c p * angleLift (φ p.1 p.2)) := by
  refine ⟨fun p hp ↦ liftField_eq_zero_of_mem_Ioc (hF p hp), fun x c ↦ ?_, fun x c ↦ ?_⟩
  · exact cubeCoboundary_wrapField_eq_two_pi_mul_monopoleCurrent
      (by simpa using congrFun (congrFun hφ x) c)
  · simpa only [liftField_apply] using monopoleCurrent_eq_sum_sdiff_of_mem_Ioc φ x c F hF

/-- Two-dimensional topological charge readout from determined lifts when the unwrapped plane sum
vanishes and all free plaquettes `x ∈ F` lie in $(-\pi, \pi]$. -/
theorem singleLevel_topologicalCharge2D_readout {L : Fin 2 → ℕ} [∀ μ, NeZero (L μ)]
    {φ : Cochain2 2 L} (hsum : (∑ x : TorusSite 2 L, φ x ⟨(0, 1), by decide⟩) = 0)
    (F : Finset (TorusSite 2 L))
    (hF : ∀ x ∈ F, φ x ⟨(0, 1), by decide⟩ ∈ Set.Ioc (-Real.pi) Real.pi) :
    (∀ x ∈ F, liftField φ x face01 = 0) ∧
    (∑ x : TorusSite 2 L, wrapAngle (φ x face01)) = 2 * Real.pi * (topologicalCharge2D φ : ℝ) ∧
    topologicalCharge2D φ = -∑ x ∈ Finset.univ \ F, angleLift (φ x face01) := by
  have hsum' : (∑ x : TorusSite 2 L, φ x face01) = 0 := by rwa [face01_def]
  have hF' : ∀ x ∈ F, φ x face01 ∈ Set.Ioc (-Real.pi) Real.pi := by rwa [face01_def]
  refine ⟨fun x hx ↦ liftField_eq_zero_of_mem_Ioc (hF' x hx), ?_, ?_⟩
  · rw [sum_wrapAngle_face01_of_sum_eq_zero hsum', topologicalCharge2D_def, Int.cast_neg]; ring
  · simpa only [liftField_apply] using topologicalCharge2D_eq_sum_sdiff_of_mem_Ioc φ F hF'

/-- For `completePlaquette2D L 0 φ_F` with free angles in $(-\pi, \pi]$, the topological charge $Q$
equals minus the integer lift of the determined corner plaquette $-\sum_{p \in F} \varphi_p$. -/
theorem topologicalCharge2D_completePlaquette2D {L : Fin 2 → ℕ} [∀ μ, NeZero (L μ)]
    {φ_F : FreePlaquetteIdx2D L → ℝ}
    (hF : ∀ p : FreePlaquetteIdx2D L, φ_F p ∈ Set.Ioc (-Real.pi) Real.pi) :
    topologicalCharge2D (completePlaquette2D L 0 φ_F) =
      -angleLift (-∑ p : FreePlaquetteIdx2D L, φ_F p) := by
  classical
  let pStar := cornerSite2D L
  let Fset : Finset (TorusSite 2 L) := Finset.univ.erase pStar
  have hFset : ∀ x ∈ Fset,
      completePlaquette2D L 0 φ_F x face01 ∈ Set.Ioc (-Real.pi) Real.pi := fun x hx ↦ by
    have hnot : ¬ (ZMod.val (x 0) + 1 = L 0 ∧ ZMod.val (x 1) + 1 = L 1) :=
      fun hc ↦ Finset.ne_of_mem_erase hx (cornerSite2D_iff.mp hc)
    simpa [completePlaquette2D, hnot] using hF ⟨x, hnot⟩
  have hsdiff : Finset.univ \ Fset = {pStar} := by ext x; simp [Fset]
  rw [topologicalCharge2D_eq_sum_sdiff_of_mem_Ioc _ Fset hFset, hsdiff, Finset.sum_singleton,
    liftField_apply, completePlaquette2D_corner, mul_zero, zero_sub]

/-- Exact algebraic Gaussian action identity under the affine constraint layer
$\varphi_D = -\Gamma \varphi_F + c$. -/
theorem gaussianAction_quadratic_identity {D F : Type*} [Fintype D] [Fintype F] [DecidableEq F]
    (β : ℝ) (Γ : Matrix D F ℝ) (c : D → ℝ) (φ_F : F → ℝ) :
    (β / 2) * ((∑ k : F, (φ_F k) ^ 2) + ∑ j : D, ((-Γ.mulVec φ_F + c) j) ^ 2) =
      (β / 2) * dotProduct φ_F ((1 + Γᵀ * Γ).mulVec φ_F) -
        β * dotProduct c (Γ.mulVec φ_F) + (β / 2) * dotProduct c c := by
  have hF : (∑ k : F, (φ_F k) ^ 2) = dotProduct φ_F φ_F := by simp [dotProduct, sq]
  have hquad : dotProduct φ_F ((1 + Γᵀ * Γ).mulVec φ_F) =
      dotProduct φ_F φ_F + dotProduct (Γ.mulVec φ_F) (Γ.mulVec φ_F) := by
    rw [add_mulVec, one_mulVec, dotProduct_add, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_transpose]
  have hD : (∑ j : D, ((-Γ.mulVec φ_F + c) j) ^ 2) =
      dotProduct (Γ.mulVec φ_F) (Γ.mulVec φ_F) - 2 * dotProduct c (Γ.mulVec φ_F) +
        dotProduct c c := by
    have hterm (j : D) : ((-Γ.mulVec φ_F + c) j) ^ 2 =
        (Γ.mulVec φ_F j * Γ.mulVec φ_F j - 2 * (c j * Γ.mulVec φ_F j)) + c j * c j := by
      change (-(Γ.mulVec φ_F j) + c j) ^ 2 = _; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
  rw [hF, hD, hquad]; ring

private lemma cos_le_one_sub_sq_div_two_add_pow_four_div_24 (t : ℝ) :
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  have hnonneg (x : ℝ) (hx : 0 ≤ x) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
    let g : ℝ → ℝ := fun u ↦ (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u
    have hderiv (u : ℝ) : HasDerivAt g ((-u + u ^ 3 / 6) - (-Real.sin u)) u := by
      have h1 : HasDerivAt (fun v : ℝ ↦ 1 - v ^ 2 / 2 + v ^ 4 / 24) (-u + u ^ 3 / 6) u := by
        convert ((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).add
          ((hasDerivAt_pow 4 u).div_const 24) using 1; ring
      exact h1.sub (Real.hasDerivAt_cos u)
    have hmono : MonotoneOn g (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun u _ ↦ (hderiv u).continuousAt.continuousWithinAt)
        (fun u _ ↦ (hderiv u).differentiableAt.differentiableWithinAt) fun u hu ↦ by
        rw [(hderiv u).deriv]; linarith [Real.sin_ge_sub_cube (interior_subset hu : 0 ≤ u)]
    have h0x : g 0 ≤ g x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
    simp only [g, Real.cos_zero] at h0x; linarith
  rcases le_total 0 t with ht | ht
  · exact hnonneg t ht
  · have h := hnonneg (-t) (neg_nonneg.mpr ht)
    have h2 : (-t) ^ 2 = t ^ 2 := by ring
    have h4 : (-t) ^ 4 = t ^ 4 := by ring
    rwa [Real.cos_neg, h2, h4] at h

private lemma abs_one_sub_cos_sub_sq_div_two_le (t : ℝ) :
    |(1 - Real.cos t) - t ^ 2 / 2| ≤ t ^ 4 / 24 := by
  have h1 : 1 - t ^ 2 / 2 ≤ Real.cos t := Real.one_sub_sq_div_two_le_cos
  have h2 := cos_le_one_sub_sq_div_two_add_pow_four_div_24 t
  rw [abs_le]; constructor <;> linarith [show 0 ≤ t ^ 4 by positivity]

/-- Weak-coupling fourth-order Taylor remainder bound between `u1ShiftedAction d L β φ` and its
quadratic Gaussian approximation $\frac{\beta}{2} \sum_{x,f} \varphi_{x,f}^2$. -/
theorem abs_u1ShiftedAction_sub_quadratic_le (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)]
    (β : ℝ) (φ : Cochain2 d L) :
    |u1ShiftedAction d L β φ -
        (β / 2) * ∑ x : TorusSite d L, ∑ f : FaceIdx d, (φ x f) ^ 2| ≤
      (|β| / 24) * ∑ x : TorusSite d L, ∑ f : FaceIdx d, (φ x f) ^ 4 := by
  have hshift : u1ShiftedAction d L β φ =
      β * ∑ x : TorusSite d L, ∑ f : FaceIdx d, (1 - Real.cos (φ x f)) := by
    rw [u1ShiftedAction_eq_add_const, u1WilsonAction_def]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_faceIdx,
      card_torusSite, nsmul_eq_mul, Nat.cast_mul]; ring
  have hdiff : u1ShiftedAction d L β φ -
      (β / 2) * ∑ x : TorusSite d L, ∑ f : FaceIdx d, (φ x f) ^ 2 =
      β * ∑ x : TorusSite d L, ∑ f : FaceIdx d, ((1 - Real.cos (φ x f)) - (φ x f) ^ 2 / 2) := by
    rw [hshift]
    have hdiv : (β / 2) * (∑ x : TorusSite d L, ∑ f : FaceIdx d, (φ x f) ^ 2) =
        β * ∑ x : TorusSite d L, ∑ f : FaceIdx d, (φ x f) ^ 2 / 2 := by
      simp_rw [← Finset.sum_div]; ring
    rw [hdiv, ← mul_sub]; congr 1; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ (Finset.sum_sub_distrib _ _).symm
  rw [hdiff, abs_mul]
  calc
    |β| * |∑ x : TorusSite d L, ∑ f : FaceIdx d, ((1 - Real.cos (φ x f)) - (φ x f) ^ 2 / 2)|
      ≤ |β| * ∑ x : TorusSite d L,
          |∑ f : FaceIdx d, ((1 - Real.cos (φ x f)) - (φ x f) ^ 2 / 2)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg β)
    _ ≤ |β| * ∑ x : TorusSite d L, ∑ f : FaceIdx d,
          |(1 - Real.cos (φ x f)) - (φ x f) ^ 2 / 2| :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun x _ ↦ Finset.abs_sum_le_sum_abs _ _) (abs_nonneg β)
    _ ≤ |β| * ∑ x : TorusSite d L, ∑ f : FaceIdx d, (φ x f) ^ 4 / 24 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun f _ ↦
            abs_one_sub_cos_sub_sq_div_two_le (φ x f))
          (abs_nonneg β)
    _ = (|β| / 24) * ∑ x : TorusSite d L, ∑ f : FaceIdx d, (φ x f) ^ 4 := by
        simp_rw [← Finset.sum_div]; ring

end Papers.arxiv_2609_35722
