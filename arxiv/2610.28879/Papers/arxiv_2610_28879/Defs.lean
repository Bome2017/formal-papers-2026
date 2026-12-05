module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Hoeksma, Jesse van Rhijn, Marc Uetz,
   Wick Wijnholds, "Physics-Informed Mixed Integer Programming Methods for Optimal Patch
   Antennas", arXiv:2610.28879v1, https://arxiv.org/abs/2610.28879v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Foundational Carriers and Optimization Programs for Patch Antenna Design

This module formalizes the geometric, electromagnetic Boundary Element Method (BEM), and
mathematical programming carriers introduced in Section 2 (along with the radiation and surface
Gram matrices of Section 3) of Ruben Hoeksma, Jesse van Rhijn, Marc Uetz, and Wick Wijnholds,
*Physics-Informed Mixed Integer Programming Methods for Optimal Patch Antennas*
(`arXiv:2610.28879v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_28879.ComplexVecLE`: componentwise partial order on complex vectors comparing
  real and imaginary parts simultaneously.
* `Papers.arxiv_2610_28879.sphericalPoint`, `radialUnit`, `polarUnit`, `azimuthalUnit`: Cartesian
  position vector and orthonormal spherical frame on `EuclideanSpace ℝ (Fin 3)` and `UnitSphere`,
  together with surjectivity `radialUnit_surjective` and `radialUnit_surjective_angles`.
* `Papers.arxiv_2610_28879.TriangleMesh`, `TriangleMesh.IsSubmesh`: finite 3-uniform triangle
  meshes and their submeshes.
* `Papers.arxiv_2610_28879.BEMDiscretization`: Galerkin Boundary Element Method discretization on
  a triangle mesh and antenna surface `(S, μ_S)`, defining the impedance matrix `Z`, excitation
  vector `excitation`, continuous far-field directional forms `dirFarField`, radiation matrix
  `radiationMatrix`, surface Gram matrix `surfaceGram`, and principal submesh restrictions.
* `Papers.arxiv_2610_28879.BEMDiscretization.NaturalFeasible`,
  `BEMDiscretization.BaseMIPFeasible`, `BEMDiscretization.IsBaseMIPOptimal`: feasible regions and
  optimality predicates for the natural sub-mesh selection problem `(N)` and foundational
  MISOCP `(M)`.

## Source correspondence

* Section 2.1 (`\label{section: notation}`, `eq: spherical coordinates x`–`z`): `ComplexVecLE`,
  `sphericalPoint`, `radialUnit`, `radialUnit_surjective_angles`, `polarUnit`, `azimuthalUnit`.
* Section 2.2 (`\label{section: electromagnetism}`): `TriangleMesh`, `TriangleMesh.IsSubmesh`,
  `BEMDiscretization`, `BEMDiscretization.Z`, `BEMDiscretization.excitation`,
  `BEMDiscretization.dirFarField`.
* Section 2.3 (`eq: natural formulation`): `BEMDiscretization.NaturalFeasible`,
  `BEMDiscretization.naturalObjSet`.
* Section 2.4 (`eq: base mip`): `IsBinaryVec`, `BEMDiscretization.basisIndicator`,
  `BEMDiscretization.BaseMIPFeasible`, `BEMDiscretization.BaseMIPRelaxedFeasible`,
  `BEMDiscretization.IsBaseMIPOptimal`.
* Section 3.1 & 3.3 (`\label{lem: energy conservation}`, `\label{sec: heatingbounds}`):
  `BEMDiscretization.radiationMatrix`, `BEMDiscretization.radiationMatrix_posSemidef`,
  `BEMDiscretization.surfaceGram`, `BEMDiscretization.surfaceGram_posSemidef`.
-/

public section

namespace Papers.arxiv_2610_28879

open MeasureTheory Metric
open scoped Matrix ComplexOrder

/-! ### Section 2.1: Complex vector order and spherical coordinates -/

/-- Componentwise partial order on complex vectors in which both real and imaginary parts are
bounded coordinatewise. -/
def ComplexVecLE {ι : Type*} (x y : ι → ℂ) : Prop :=
  ∀ i, (x i).re ≤ (y i).re ∧ (x i).im ≤ (y i).im

@[simp]
lemma complexVecLE_iff {ι : Type*} {x y : ι → ℂ} :
    ComplexVecLE x y ↔ ∀ i, (x i).re ≤ (y i).re ∧ (x i).im ≤ (y i).im := by
  rfl

lemma complexVecLE_refl {ι : Type*} (x : ι → ℂ) : ComplexVecLE x x :=
  fun _ ↦ ⟨le_rfl, le_rfl⟩

lemma complexVecLE_trans {ι : Type*} {x y z : ι → ℂ}
    (hxy : ComplexVecLE x y) (hyz : ComplexVecLE y z) : ComplexVecLE x z :=
  fun i ↦ ⟨(hxy i).1.trans (hyz i).1, (hxy i).2.trans (hyz i).2⟩

lemma complexVecLE_antisymm {ι : Type*} {x y : ι → ℂ}
    (hxy : ComplexVecLE x y) (hyx : ComplexVecLE y x) : x = y := by
  funext i
  exact Complex.ext (le_antisymm (hxy i).1 (hyx i).1) (le_antisymm (hxy i).2 (hyx i).2)

/-- Canonical unit two-sphere `𝕊²` in `ℝ³`. -/
abbrev UnitSphere : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- Canonical rotation-invariant surface measure on `UnitSphere` induced by Lebesgue volume on
`ℝ³`. -/
noncomputable def sphereMeasure : Measure UnitSphere :=
  (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere

lemma sphereMeasure_def :
    sphereMeasure = (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
  rfl

instance instIsOpenPosMeasureSphereMeasure : sphereMeasure.IsOpenPosMeasure := by
  dsimp [sphereMeasure]
  infer_instance

instance instIsFiniteMeasureSphereMeasure : IsFiniteMeasure sphereMeasure := by
  dsimp [sphereMeasure]
  infer_instance

lemma sphereMeasure_real_univ : sphereMeasure.real Set.univ = 4 * Real.pi := by
  rw [sphereMeasure_def, Measure.toSphere_real_apply_univ, finrank_euclideanSpace, Fintype.card_fin]
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul]
  simp [ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
  ring

/-- Construct a vector in `EuclideanSpace ℝ (Fin 3)` from three Cartesian coordinates. -/
def vec3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x, y, z]

@[simp]
lemma vec3_ofLp_zero (x y z : ℝ) : (vec3 x y z).ofLp 0 = x := by rfl

@[simp]
lemma vec3_ofLp_one (x y z : ℝ) : (vec3 x y z).ofLp 1 = y := by rfl

@[simp]
lemma vec3_ofLp_two (x y z : ℝ) : (vec3 x y z).ofLp 2 = z := by rfl

lemma inner_vec3 (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    inner ℝ (vec3 x₁ y₁ z₁) (vec3 x₂ y₂ z₂) = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm]

lemma norm_sq_vec3 (x₁ y₁ z₁ : ℝ) :
    ‖vec3 x₁ y₁ z₁‖ ^ 2 = x₁ ^ 2 + y₁ ^ 2 + z₁ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_vec3]
  ring

/-- Cartesian point in `ℝ³` associated with spherical coordinates `(r, θ, φ)` where `r` is radial
distance, `θ` is polar angle from the `z`-axis, and `φ` is azimuthal angle from the `x`-axis. -/
noncomputable def sphericalPoint (r θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec3 (r * Real.sin θ * Real.cos φ) (r * Real.sin θ * Real.sin φ) (r * Real.cos θ)

lemma sphericalPoint_def (r θ φ : ℝ) :
    sphericalPoint r θ φ =
      vec3 (r * Real.sin θ * Real.cos φ) (r * Real.sin θ * Real.sin φ) (r * Real.cos θ) := by
  rfl

@[simp]
lemma norm_sphericalPoint_one (θ φ : ℝ) : ‖sphericalPoint 1 θ φ‖ = 1 := by
  have hsq : ‖sphericalPoint 1 θ φ‖ ^ 2 = 1 := by
    rw [sphericalPoint_def, norm_sq_vec3]
    calc
      (1 * Real.sin θ * Real.cos φ) ^ 2 + (1 * Real.sin θ * Real.sin φ) ^ 2 +
          (1 * Real.cos θ) ^ 2
        = Real.sin θ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) + Real.cos θ ^ 2 := by ring
      _ = Real.sin θ ^ 2 * 1 + Real.cos θ ^ 2 := by rw [Real.cos_sq_add_sin_sq]
      _ = 1 := by rw [mul_one, Real.sin_sq_add_cos_sq]
  nlinarith [norm_nonneg (sphericalPoint 1 θ φ)]

/-- Unit radial direction vector `r̂_{θ,φ} ∈ 𝕊²` at polar angle `θ` and azimuthal angle `φ`. -/
noncomputable def radialUnit (θ φ : ℝ) : UnitSphere :=
  ⟨sphericalPoint 1 θ φ, by simp⟩

@[simp]
lemma coe_radialUnit (θ φ : ℝ) :
    ((radialUnit θ φ : UnitSphere) : EuclideanSpace ℝ (Fin 3)) = sphericalPoint 1 θ φ := by
  rfl

lemma sphericalPoint_eq_smul_radialUnit (r θ φ : ℝ) :
    sphericalPoint r θ φ = r • (radialUnit θ φ : EuclideanSpace ℝ (Fin 3)) := by
  ext i
  fin_cases i <;> simp [sphericalPoint_def, vec3, mul_assoc]

/-- Every point on `UnitSphere` arises as `radialUnit θ φ` with `θ ∈ [0, π]` and `φ ∈ [0, 2π)`. -/
theorem radialUnit_surjective_angles (r : UnitSphere) :
    ∃ θ ∈ Set.Icc 0 Real.pi, ∃ φ ∈ Set.Ico 0 (2 * Real.pi), radialUnit θ φ = r := by
  let x : ℝ := (r : EuclideanSpace ℝ (Fin 3)).ofLp 0
  let y : ℝ := (r : EuclideanSpace ℝ (Fin 3)).ofLp 1
  let z : ℝ := (r : EuclideanSpace ℝ (Fin 3)).ofLp 2
  have hr : x ^ 2 + y ^ 2 + z ^ 2 = 1 := by
    have hsq : ‖(r : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
      rw [mem_sphere_zero_iff_norm.mp r.2, one_pow]
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three] at hsq
    simpa [x, y, z, pow_two] using hsq
  let w : ℂ := ⟨x, y⟩
  let θ : ℝ := Real.arccos z
  let φ₀ : ℝ := Complex.arg w
  let φ : ℝ := if 0 ≤ φ₀ then φ₀ else φ₀ + 2 * Real.pi
  have hθ_mem : θ ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg z, Real.arccos_le_pi z⟩
  have hφ_mem : φ ∈ Set.Ico 0 (2 * Real.pi) := by
    have hle : φ₀ ≤ Real.pi := Complex.arg_le_pi w
    have hgt : -Real.pi < φ₀ := Complex.neg_pi_lt_arg w
    dsimp [φ]
    split_ifs with h0
    · exact ⟨h0, by linarith [Real.pi_pos]⟩
    · exact ⟨by linarith, by linarith⟩
  have hcosφ : Real.cos φ = Real.cos φ₀ := by
    dsimp [φ]
    split_ifs
    · rfl
    · exact Real.cos_add_two_pi φ₀
  have hsinφ : Real.sin φ = Real.sin φ₀ := by
    dsimp [φ]
    split_ifs
    · rfl
    · exact Real.sin_add_two_pi φ₀
  have hsin : Real.sin θ = ‖w‖ := by
    rw [Real.sin_arccos, show 1 - z ^ 2 = x ^ 2 + y ^ 2 by linarith,
      Complex.norm_def, Complex.normSq_mk]
    congr 1
    ring
  refine ⟨θ, hθ_mem, φ, hφ_mem, ?_⟩
  ext i
  fin_cases i
  · change (sphericalPoint 1 θ φ).ofLp 0 = x
    rw [sphericalPoint_def, vec3_ofLp_zero, one_mul, hsin, hcosφ]
    exact Complex.norm_mul_cos_arg w
  · change (sphericalPoint 1 θ φ).ofLp 1 = y
    rw [sphericalPoint_def, vec3_ofLp_one, one_mul, hsin, hsinφ]
    exact Complex.norm_mul_sin_arg w
  · change (sphericalPoint 1 θ φ).ofLp 2 = z
    rw [sphericalPoint_def, vec3_ofLp_two, one_mul]
    exact Real.cos_arccos (by nlinarith [sq_nonneg x, sq_nonneg y])
      (by nlinarith [sq_nonneg x, sq_nonneg y])

/-- Every point on `UnitSphere` arises as `radialUnit θ φ` for suitable angles `(θ, φ) ∈ ℝ × ℝ`. -/
lemma radialUnit_surjective : Function.Surjective (fun p : ℝ × ℝ ↦ radialUnit p.1 p.2) := by
  intro r
  rcases radialUnit_surjective_angles r with ⟨θ, _, φ, _, hr⟩
  exact ⟨(θ, φ), hr⟩

/-- The spherical-angle map `(θ, φ) ↦ radialUnit θ φ` covers `UnitSphere`. -/
@[simp]
lemma range_radialUnit : Set.range (fun p : ℝ × ℝ ↦ radialUnit p.1 p.2) = Set.univ :=
  Set.range_eq_univ.mpr radialUnit_surjective

/-- Polar unit tangent vector `e_θ` at spherical angles `(θ, φ)`. -/
noncomputable def polarUnit (θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec3 (Real.cos θ * Real.cos φ) (Real.cos θ * Real.sin φ) (-Real.sin θ)

/-- Azimuthal unit tangent vector `e_φ` at spherical angle `φ`. -/
noncomputable def azimuthalUnit (φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec3 (-Real.sin φ) (Real.cos φ) 0

@[simp]
lemma norm_polarUnit (θ φ : ℝ) : ‖polarUnit θ φ‖ = 1 := by
  have hsq : ‖polarUnit θ φ‖ ^ 2 = 1 := by
    rw [polarUnit, norm_sq_vec3]
    calc
      (Real.cos θ * Real.cos φ) ^ 2 + (Real.cos θ * Real.sin φ) ^ 2 + (-Real.sin θ) ^ 2
        = Real.cos θ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) + Real.sin θ ^ 2 := by ring
      _ = Real.cos θ ^ 2 * 1 + Real.sin θ ^ 2 := by rw [Real.cos_sq_add_sin_sq]
      _ = 1 := by rw [mul_one, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (polarUnit θ φ)]

@[simp]
lemma norm_azimuthalUnit (φ : ℝ) : ‖azimuthalUnit φ‖ = 1 := by
  have hsq : ‖azimuthalUnit φ‖ ^ 2 = 1 := by
    rw [azimuthalUnit, norm_sq_vec3]
    calc
      (-Real.sin φ) ^ 2 + Real.cos φ ^ 2 + 0 ^ 2 = Real.sin φ ^ 2 + Real.cos φ ^ 2 := by ring
      _ = 1 := Real.sin_sq_add_cos_sq φ
  nlinarith [norm_nonneg (azimuthalUnit φ)]

@[simp]
lemma inner_polarUnit_sphericalPoint_one (θ φ : ℝ) :
    inner ℝ (polarUnit θ φ) (sphericalPoint 1 θ φ) = 0 := by
  rw [polarUnit, sphericalPoint_def, inner_vec3]
  calc
    Real.cos θ * Real.cos φ * (1 * Real.sin θ * Real.cos φ) +
        Real.cos θ * Real.sin φ * (1 * Real.sin θ * Real.sin φ) +
        -Real.sin θ * (1 * Real.cos θ)
      = Real.cos θ * Real.sin θ * (Real.cos φ ^ 2 + Real.sin φ ^ 2) -
          Real.cos θ * Real.sin θ := by ring
    _ = 0 := by rw [Real.cos_sq_add_sin_sq]; ring

lemma inner_polarUnit_radialUnit (θ φ : ℝ) :
    inner ℝ (polarUnit θ φ) (radialUnit θ φ : EuclideanSpace ℝ (Fin 3)) = 0 := by
  simp

@[simp]
lemma inner_azimuthalUnit_sphericalPoint_one (θ φ : ℝ) :
    inner ℝ (azimuthalUnit φ) (sphericalPoint 1 θ φ) = 0 := by
  rw [azimuthalUnit, sphericalPoint_def, inner_vec3]
  ring

lemma inner_azimuthalUnit_radialUnit (θ φ : ℝ) :
    inner ℝ (azimuthalUnit φ) (radialUnit θ φ : EuclideanSpace ℝ (Fin 3)) = 0 := by
  simp

@[simp]
lemma inner_polarUnit_azimuthalUnit (θ φ : ℝ) :
    inner ℝ (polarUnit θ φ) (azimuthalUnit φ) = 0 := by
  rw [polarUnit, azimuthalUnit, inner_vec3]
  ring

/-- Projection of a complex 3-vector field value `E ∈ ℂ³` along a real direction vector
`e ∈ EuclideanSpace ℝ (Fin 3)`, i.e. `e · E = ∑ α, e_α E_α`. -/
def realVecDotComplex (e : EuclideanSpace ℝ (Fin 3)) (E : Fin 3 → ℂ) : ℂ :=
  ∑ α : Fin 3, (e.ofLp α : ℂ) * E α

@[simp]
lemma realVecDotComplex_apply (e : EuclideanSpace ℝ (Fin 3)) (E : Fin 3 → ℂ) :
    realVecDotComplex e E = ∑ α : Fin 3, (e.ofLp α : ℂ) * E α := by
  rfl

lemma realVecDotComplex_zero_right (e : EuclideanSpace ℝ (Fin 3)) :
    realVecDotComplex e 0 = 0 := by
  simp

/-! ### Section 2.2: Meshes and Boundary Element Method Discretization -/

/-- A finite triangle mesh `ℳ = (𝒱, T)` consisting of a finite vertex set `verts` and a finite
collection `triangles` of 3-element subsets of `verts`. -/
@[ext]
structure TriangleMesh (V : Type*) [DecidableEq V] where
  /-- Vertex set `𝒱(ℳ)` of the mesh. -/
  verts : Finset V
  /-- Triangle set `T(ℳ) ⊆ (𝒱 choose 3)` of the mesh. -/
  triangles : Finset (Finset V)
  /-- Every triangle has all vertices in `verts`. -/
  triangles_subset : ∀ t ∈ triangles, t ⊆ verts
  /-- Every triangle is a 3-element vertex set. -/
  card_eq_three : ∀ t ∈ triangles, t.card = 3

namespace TriangleMesh

variable {V : Type*} [DecidableEq V]

/-- Submesh relation `ℳ' ⊆ ℳ`: `𝒱(ℳ') ⊆ 𝒱(ℳ)` and `T(ℳ') ⊆ T(ℳ)`. -/
def IsSubmesh (M' M : TriangleMesh V) : Prop :=
  M'.verts ⊆ M.verts ∧ M'.triangles ⊆ M.triangles

@[simp]
lemma isSubmesh_iff {M' M : TriangleMesh V} :
    IsSubmesh M' M ↔ M'.verts ⊆ M.verts ∧ M'.triangles ⊆ M.triangles := by
  rfl

lemma isSubmesh_refl (M : TriangleMesh V) : IsSubmesh M M :=
  ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩

/-- Canonical submesh `(𝒱(ℳ), T')` determined by a subset of triangles `T' ⊆ T(ℳ)`. -/
def submeshOfTriangles (M : TriangleMesh V) (T' : Finset (Finset V))
    (hT' : T' ⊆ M.triangles) : TriangleMesh V where
  verts := M.verts
  triangles := T'
  triangles_subset _ ht := M.triangles_subset _ (hT' ht)
  card_eq_three _ ht := M.card_eq_three _ (hT' ht)

@[simp]
lemma submeshOfTriangles_verts (M : TriangleMesh V) (T' : Finset (Finset V))
    (hT' : T' ⊆ M.triangles) :
    (M.submeshOfTriangles T' hT').verts = M.verts := by
  rfl

@[simp]
lemma submeshOfTriangles_triangles (M : TriangleMesh V) (T' : Finset (Finset V))
    (hT' : T' ⊆ M.triangles) :
    (M.submeshOfTriangles T' hT').triangles = T' := by
  rfl

lemma submeshOfTriangles_isSubmesh (M : TriangleMesh V) (T' : Finset (Finset V))
    (hT' : T' ⊆ M.triangles) :
    IsSubmesh (M.submeshOfTriangles T' hT') M :=
  ⟨Finset.Subset.refl _, hT'⟩

end TriangleMesh

private lemma integrable_and_integral_finset_sum {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    rcases ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) with ⟨hfs, ih_eq⟩
    simp_rw [Finset.sum_insert ha]
    exact ⟨hfa.add hfs, by rw [integral_add hfa hfs, ih_eq]⟩

/-- Galerkin Boundary Element Method (BEM) discretization associated with a base mesh `ℳ` and
antenna surface measure space `(S, surfaceMeasure)`: a finite basis `B` of real surface current
fields `basisField` supported on triangle subsets `basisSupp f ⊆ T(ℳ)`, their scattered electric
fields `scatteredField` on `Σ` and continuous far-field patterns `farFieldCoeff` on `𝕊²` obeying
the far-field Poynting balance, an incident electric field `incidentField` on `Σ`, and nonsingular
principal Galerkin submatrices on all submeshes. -/
structure BEMDiscretization (V B S : Type*) [DecidableEq V] [Fintype B] [DecidableEq B]
    [MeasurableSpace S] where
  /-- Underlying triangle mesh `ℳ = (𝒱, T)`. -/
  mesh : TriangleMesh V
  /-- Surface measure `μ_Σ` on the antenna surface `Σ`. -/
  surfaceMeasure : Measure S
  /-- Triangle support `supp(f) ⊆ T(ℳ)` of each basis function `f ∈ B_ℳ`. -/
  basisSupp : B → Finset (Finset V)
  /-- Every basis support consists of triangles of `mesh`. -/
  basisSupp_subset : ∀ f : B, basisSupp f ⊆ mesh.triangles
  /-- Real vector-valued surface basis functions `ψ_f : Σ → ℝ³`. -/
  basisField : B → S → EuclideanSpace ℝ (Fin 3)
  /-- Pairwise integrability of basis inner products `⟨ψ_f(x), ψ_g(x)⟩` on `(Σ, μ_Σ)`. -/
  basisField_integrable :
    ∀ f g : B, Integrable (fun x ↦ inner ℝ (basisField f x) (basisField g x)) surfaceMeasure
  /-- Scattered electric field `E^out_g : Σ → ℂ³` on `Σ` radiated by unit basis current `ψ_g`. -/
  scatteredField : B → S → Fin 3 → ℂ
  /-- Integrability of the Galerkin scattered-field pairing `ψ_f(x) · E^out_g(x)` on `(Σ, μ_Σ)`. -/
  scatteredField_integrable :
    ∀ f g : B,
      Integrable (fun x ↦ realVecDotComplex (basisField f x) (scatteredField g x)) surfaceMeasure
  /-- Incident electric field `E^inc : Σ → ℂ³` on `Σ`. -/
  incidentField : S → Fin 3 → ℂ
  /-- Integrability of the Galerkin excitation pairing `ψ_f(x) · E^inc(x)` on `(Σ, μ_Σ)`. -/
  incidentField_integrable :
    ∀ f : B,
      Integrable (fun x ↦ realVecDotComplex (basisField f x) (incidentField x)) surfaceMeasure
  /-- Cartesian component far-field linear-form coefficients `c^α_ℳ : 𝕊² → ℂ^{B_ℳ}`. -/
  farFieldCoeff : Fin 3 → UnitSphere → B → ℂ
  /-- Continuity of the far-field coefficient maps `c^α_ℳ` on `𝕊²`. -/
  farFieldCoeff_continuous : ∀ α : Fin 3, Continuous (farFieldCoeff α)
  /-- Positive radiation prefactor `c₀ > 0`. -/
  c0 : ℝ
  /-- Strict positivity of `c₀`. -/
  c0_pos : 0 < c0
  /-- Far-field Poynting identity for basis-generated scattered fields: for every coefficient
  vector `I ∈ ℂ^{B_ℳ}`, the radiated far-field energy equals the negative surface work of the
  scattered electric field `∑_g I_g E^out_g` on `J_I = ∑_f I_f ψ_f`. -/
  scattered_poynting :
    ∀ I : B → ℂ,
      c0 * (∫ r : UnitSphere, (∑ α : Fin 3, ‖farFieldCoeff α r ⬝ᵥ I‖ ^ 2) ∂sphereMeasure) =
        -∫ x : S,
          (∑ α : Fin 3,
            (∑ f : B, I f * ((basisField f x).ofLp α : ℂ)) *
              star (∑ g : B, I g * scatteredField g x α)).re
          ∂surfaceMeasure
  /-- Standing BEM well-posedness: for every triangle subset `T' ⊆ T(ℳ)`, the principal Galerkin
  impedance submatrix on basis functions supported in `T'` is nonsingular. -/
  submatrix_isUnit :
    ∀ T' : Finset (Finset V),
      T' ⊆ mesh.triangles →
        let idx : {f : B // basisSupp f ⊆ T'} → B := Subtype.val
        IsUnit
          ((Matrix.of fun f g : B ↦
              -∫ x : S, realVecDotComplex (basisField f x) (scatteredField g x)
                ∂surfaceMeasure).submatrix idx idx)

namespace BEMDiscretization

variable {V B S : Type*} [DecidableEq V] [Fintype B] [DecidableEq B] [MeasurableSpace S]
  (M : BEMDiscretization V B S)

/-- Galerkin BEM impedance matrix `Z_ℳ ∈ ℂ^{B_ℳ × B_ℳ}` with entries
`Z_{f,g} = -∫_Σ ψ_f(x) · E^out_g(x) dμ_Σ(x)`. -/
noncomputable def Z : Matrix B B ℂ :=
  Matrix.of fun f g ↦
    -∫ x : S, realVecDotComplex (M.basisField f x) (M.scatteredField g x) ∂M.surfaceMeasure

@[simp]
lemma Z_apply (f g : B) :
    M.Z f g =
      -∫ x : S, realVecDotComplex (M.basisField f x) (M.scatteredField g x) ∂M.surfaceMeasure := by
  rfl

/-- Galerkin BEM excitation vector `V_ℳ ∈ ℂ^{B_ℳ}` with entries
`V_f = ∫_Σ ψ_f(x) · E^inc(x) dμ_Σ(x)`. -/
noncomputable def excitation : B → ℂ :=
  fun f ↦ ∫ x : S, realVecDotComplex (M.basisField f x) (M.incidentField x) ∂M.surfaceMeasure

@[simp]
lemma excitation_apply (f : B) :
    M.excitation f =
      ∫ x : S, realVecDotComplex (M.basisField f x) (M.incidentField x) ∂M.surfaceMeasure := by
  rfl

/-- Expanded surface current density `J_I(x) = ∑_{f ∈ B_ℳ} I_f ψ_f(x) ∈ ℂ³` on `Σ`. -/
def surfaceCurrent (I : B → ℂ) (x : S) : Fin 3 → ℂ :=
  fun α ↦ ∑ f : B, I f * ((M.basisField f x).ofLp α : ℂ)

@[simp]
lemma surfaceCurrent_apply (I : B → ℂ) (x : S) (α : Fin 3) :
    M.surfaceCurrent I x α = ∑ f : B, I f * ((M.basisField f x).ofLp α : ℂ) := by
  rfl

/-- Expanded scattered electric field `E^out_I(x) = ∑_{g ∈ B_ℳ} I_g E^out_g(x) ∈ ℂ³` on `Σ`. -/
def totalScatteredField (I : B → ℂ) (x : S) : Fin 3 → ℂ :=
  fun α ↦ ∑ g : B, I g * M.scatteredField g x α

@[simp]
lemma totalScatteredField_apply (I : B → ℂ) (x : S) (α : Fin 3) :
    M.totalScatteredField I x α = ∑ g : B, I g * M.scatteredField g x α := by
  rfl

/-- Surface Gram matrix `G ∈ ℂ^{B_ℳ × B_ℳ}` with entries
`G_{f,g} = ∫_Σ ⟨ψ_f(x), ψ_g(x)⟩ dμ_Σ(x)`. -/
noncomputable def surfaceGram : Matrix B B ℂ :=
  Matrix.of fun f g ↦ ((∫ x : S, inner ℝ (M.basisField f x) (M.basisField g x)
    ∂M.surfaceMeasure : ℝ) : ℂ)

@[simp]
lemma surfaceGram_apply (f g : B) :
    M.surfaceGram f g =
      ((∫ x : S, inner ℝ (M.basisField f x) (M.basisField g x) ∂M.surfaceMeasure : ℝ) : ℂ) := by
  rfl

/-- Subtype of basis indices `B_{ℳ'}` whose triangle support is contained in `T'`. -/
abbrev ActiveBasis (T' : Finset (Finset V)) : Type _ :=
  {f : B // M.basisSupp f ⊆ T'}

/-- Principal submatrix `Z_{ℳ'} ∈ ℂ^{B_{ℳ'} × B_{ℳ'}}` obtained by restricting `Z_ℳ` to basis
elements supported in `T'`. -/
noncomputable def submatrixZ (T' : Finset (Finset V)) :
    Matrix (M.ActiveBasis T') (M.ActiveBasis T') ℂ :=
  M.Z.submatrix Subtype.val Subtype.val

@[simp]
lemma submatrixZ_apply (T' : Finset (Finset V)) (f g : M.ActiveBasis T') :
    M.submatrixZ T' f g = M.Z f.1 g.1 := by
  rfl

/-- Every principal impedance submatrix `Z_{ℳ'}` (`T' ⊆ T(ℳ)`) is invertible. -/
theorem submatrixZ_isUnit {T' : Finset (Finset V)} (hT' : T' ⊆ M.mesh.triangles) :
    IsUnit (M.submatrixZ T') :=
  M.submatrix_isUnit T' hT'

/-- Restricted excitation vector `V_{ℳ'} ∈ ℂ^{B_{ℳ'}}` on basis elements supported in `T'`. -/
noncomputable def subvecV (T' : Finset (Finset V)) : M.ActiveBasis T' → ℂ :=
  fun f ↦ M.excitation f.1

@[simp]
lemma subvecV_apply (T' : Finset (Finset V)) (f : M.ActiveBasis T') :
    M.subvecV T' f = M.excitation f.1 := by
  rfl

/-- Restriction of any ambient coefficient vector `c ∈ ℂ^{B_ℳ}` to `B_{ℳ'}`. -/
def restrictVec (T' : Finset (Finset V)) (c : B → ℂ) : M.ActiveBasis T' → ℂ :=
  fun f ↦ c f.1

@[simp]
lemma restrictVec_apply (T' : Finset (Finset V)) (c : B → ℂ) (f : M.ActiveBasis T') :
    M.restrictVec T' c f = c f.1 := by
  rfl

/-- Zero-extension of a submesh current vector `I ∈ ℂ^{B_{ℳ'}}` to `ℂ^{B_ℳ}`. -/
def extendZero (T' : Finset (Finset V)) (I : M.ActiveBasis T' → ℂ) : B → ℂ :=
  fun f ↦ if h : M.basisSupp f ⊆ T' then I ⟨f, h⟩ else 0

@[simp]
lemma extendZero_of_subset {T' : Finset (Finset V)} (I : M.ActiveBasis T' → ℂ) {f : B}
    (hf : M.basisSupp f ⊆ T') :
    M.extendZero T' I f = I ⟨f, hf⟩ := by
  simp [extendZero, hf]

@[simp]
lemma extendZero_of_not_subset {T' : Finset (Finset V)} (I : M.ActiveBasis T' → ℂ) {f : B}
    (hf : ¬ M.basisSupp f ⊆ T') :
    M.extendZero T' I f = 0 := by
  simp [extendZero, hf]

/-- Far-field electric field vector `E_FF(r) ∈ ℂ³` radiated in direction `r ∈ 𝕊²` by expansion
coefficients `I ∈ ℂ^{B_ℳ}`. -/
def farFieldVec (I : B → ℂ) (r : UnitSphere) : Fin 3 → ℂ :=
  fun α ↦ M.farFieldCoeff α r ⬝ᵥ I

@[simp]
lemma farFieldVec_apply (I : B → ℂ) (r : UnitSphere) (α : Fin 3) :
    M.farFieldVec I r α = M.farFieldCoeff α r ⬝ᵥ I := by
  rfl

@[simp]
lemma farFieldVec_zero (r : UnitSphere) : M.farFieldVec 0 r = 0 := by
  ext α
  simp

/-- Far-field linear-form vector `c_ℳ(r) ∈ ℂ^{B_ℳ}` for the component parallel to `e ∈ ℝ³` in
direction `r ∈ 𝕊²`, satisfying `e · E_FF(r) = c_ℳ(r)ᵀ I`. -/
def dirFarField (e : EuclideanSpace ℝ (Fin 3)) (r : UnitSphere) : B → ℂ :=
  fun f ↦ ∑ α : Fin 3, (e.ofLp α : ℂ) * M.farFieldCoeff α r f

@[simp]
lemma dirFarField_apply (e : EuclideanSpace ℝ (Fin 3)) (r : UnitSphere) (f : B) :
    M.dirFarField e r f = ∑ α : Fin 3, (e.ofLp α : ℂ) * M.farFieldCoeff α r f := by
  rfl

lemma realVecDotComplex_farFieldVec (e : EuclideanSpace ℝ (Fin 3)) (r : UnitSphere) (I : B → ℂ) :
    realVecDotComplex e (M.farFieldVec I r) = M.dirFarField e r ⬝ᵥ I := by
  simp only [realVecDotComplex_apply, farFieldVec_apply, dirFarField_apply, dotProduct]
  calc
    ∑ α : Fin 3, (e.ofLp α : ℂ) * ∑ f : B, M.farFieldCoeff α r f * I f
      = ∑ α : Fin 3, ∑ f : B, (e.ofLp α : ℂ) * M.farFieldCoeff α r f * I f := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun f _ ↦ (mul_assoc _ _ _).symm
    _ = ∑ f : B, ∑ α : Fin 3, (e.ofLp α : ℂ) * M.farFieldCoeff α r f * I f := Finset.sum_comm
    _ = ∑ f : B, (∑ α : Fin 3, (e.ofLp α : ℂ) * M.farFieldCoeff α r f) * I f := by
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          rw [Finset.sum_mul]

/-- Self-adjoint radiation matrix `R ∈ ℂ^{B_ℳ × B_ℳ}` with entries
`R_{f,g} = c₀ ∫_{𝕊²} ∑_α conj(c^α_f(r)) · c^α_g(r) dσ(r)`. -/
noncomputable def radiationMatrix : Matrix B B ℂ :=
  Matrix.of fun f g ↦
    (M.c0 : ℂ) *
      (∫ r : UnitSphere, (∑ α : Fin 3, star (M.farFieldCoeff α r f) * M.farFieldCoeff α r g)
        ∂sphereMeasure)

@[simp]
lemma radiationMatrix_apply (f g : B) :
    M.radiationMatrix f g =
      (M.c0 : ℂ) *
        (∫ r : UnitSphere, (∑ α : Fin 3, star (M.farFieldCoeff α r f) * M.farFieldCoeff α r g)
          ∂sphereMeasure) := by
  rfl

lemma radiationMatrix_isHermitian : M.radiationMatrix.IsHermitian := by
  ext f g
  rw [Matrix.conjTranspose_apply, radiationMatrix_apply, radiationMatrix_apply, star_mul]
  have hc0 : star (M.c0 : ℂ) = (M.c0 : ℂ) := by simp
  rw [hc0, mul_comm _ (M.c0 : ℂ)]
  congr 1
  change (starRingEnd ℂ)
      (∫ r : UnitSphere, (∑ α : Fin 3, star (M.farFieldCoeff α r g) * M.farFieldCoeff α r f)
        ∂sphereMeasure) = _
  rw [← @integral_conj UnitSphere _ sphereMeasure ℂ _]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
  dsimp only
  rw [← Complex.star_def, star_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [star_mul, star_star, mul_comm]

lemma radiationMatrix_quadForm_eq_integral (I : B → ℂ) :
    star I ⬝ᵥ (M.radiationMatrix *ᵥ I) =
      (M.c0 : ℂ) *
        (∫ r : UnitSphere, (∑ α : Fin 3, ((‖M.farFieldCoeff α r ⬝ᵥ I‖ ^ 2 : ℝ) : ℂ))
          ∂sphereMeasure) := by
  have hc := M.farFieldCoeff_continuous
  have hcont_entry : ∀ f g : B,
      Continuous fun r : UnitSphere ↦
        ∑ α : Fin 3, star (M.farFieldCoeff α r f) * M.farFieldCoeff α r g := by
    intro f g
    fun_prop
  have hint_entry : ∀ f g : B,
      Integrable (fun r : UnitSphere ↦
        ∑ α : Fin 3, star (M.farFieldCoeff α r f) * M.farFieldCoeff α r g) sphereMeasure :=
    fun f g ↦
      (hcont_entry f g).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [dotProduct, Matrix.mulVec, radiationMatrix_apply]
  calc
    ∑ f : B, star (I f) * ∑ g : B,
        ((M.c0 : ℂ) *
          (∫ r : UnitSphere, (∑ α : Fin 3, star (M.farFieldCoeff α r f) * M.farFieldCoeff α r g)
            ∂sphereMeasure)) * I g
      = (M.c0 : ℂ) * ∑ f : B, ∑ g : B,
          ∫ r : UnitSphere,
            (star (I f) * I g) *
              (∑ α : Fin 3, star (M.farFieldCoeff α r f) * M.farFieldCoeff α r g)
            ∂sphereMeasure := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [integral_const_mul]
          ring
    _ = (M.c0 : ℂ) *
          (∫ r : UnitSphere,
            (∑ f : B, ∑ g : B,
              (star (I f) * I g) *
                (∑ α : Fin 3, star (M.farFieldCoeff α r f) * M.farFieldCoeff α r g))
            ∂sphereMeasure) := by
          congr 1
          have hinner : ∀ f : B,
              Integrable (fun r : UnitSphere ↦
                ∑ g : B, (star (I f) * I g) *
                  (∑ α : Fin 3, star (M.farFieldCoeff α r f) * M.farFieldCoeff α r g))
                sphereMeasure ∧
              (∫ r : UnitSphere,
                (∑ g : B, (star (I f) * I g) *
                  (∑ α : Fin 3, star (M.farFieldCoeff α r f) * M.farFieldCoeff α r g))
                ∂sphereMeasure) =
              ∑ g : B, ∫ r : UnitSphere,
                (star (I f) * I g) *
                  (∑ α : Fin 3, star (M.farFieldCoeff α r f) * M.farFieldCoeff α r g)
                ∂sphereMeasure :=
            fun f ↦ integrable_and_integral_finset_sum Finset.univ fun g _ ↦
              (hint_entry f g).const_mul _
          rw [(integrable_and_integral_finset_sum Finset.univ fun f _ ↦ (hinner f).1).2]
          exact Finset.sum_congr rfl fun f _ ↦ (hinner f).2.symm
    _ = (M.c0 : ℂ) *
          (∫ r : UnitSphere, (∑ α : Fin 3, ((‖M.farFieldCoeff α r ⬝ᵥ I‖ ^ 2 : ℝ) : ℂ))
            ∂sphereMeasure) := by
          congr 1
          refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
          dsimp only
          have hstep :
              (∑ f : B, ∑ g : B,
                (star (I f) * I g) *
                  (∑ α : Fin 3, star (M.farFieldCoeff α r f) * M.farFieldCoeff α r g)) =
              ∑ α : Fin 3,
                (∑ f : B, star (M.farFieldCoeff α r f * I f)) *
                  (∑ g : B, M.farFieldCoeff α r g * I g) := by
            calc
              (∑ f : B, ∑ g : B,
                  (star (I f) * I g) *
                    (∑ α : Fin 3, star (M.farFieldCoeff α r f) * M.farFieldCoeff α r g))
                = ∑ f : B, ∑ g : B, ∑ α : Fin 3,
                    (star (M.farFieldCoeff α r f * I f)) * (M.farFieldCoeff α r g * I g) := by
                    refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun g _ ↦ ?_
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun α _ ↦ ?_
                    simp only [star_mul]
                    ring
              _ = ∑ f : B, ∑ α : Fin 3, ∑ g : B,
                    (star (M.farFieldCoeff α r f * I f)) * (M.farFieldCoeff α r g * I g) :=
                    Finset.sum_congr rfl fun f _ ↦ Finset.sum_comm
              _ = ∑ α : Fin 3, ∑ f : B, ∑ g : B,
                    (star (M.farFieldCoeff α r f * I f)) * (M.farFieldCoeff α r g * I g) :=
                    Finset.sum_comm
              _ = ∑ α : Fin 3,
                    (∑ f : B, star (M.farFieldCoeff α r f * I f)) *
                      (∑ g : B, M.farFieldCoeff α r g * I g) := by
                    refine Finset.sum_congr rfl fun α _ ↦ ?_
                    rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun f _ ↦ (Finset.mul_sum _ _ _).symm
          rw [hstep]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [← star_sum, Complex.star_def, Complex.conj_mul']
          simp [dotProduct]

lemma radiationMatrix_quadForm_re_eq_integral (I : B → ℂ) :
    (star I ⬝ᵥ (M.radiationMatrix *ᵥ I)).re =
      M.c0 * ∫ r : UnitSphere, (∑ α : Fin 3, ‖M.farFieldCoeff α r ⬝ᵥ I‖ ^ 2) ∂sphereMeasure := by
  rw [M.radiationMatrix_quadForm_eq_integral I]
  have hreal :
      (∫ r : UnitSphere, (∑ α : Fin 3, ((‖M.farFieldCoeff α r ⬝ᵥ I‖ ^ 2 : ℝ) : ℂ))
        ∂sphereMeasure) =
      ((∫ r : UnitSphere, (∑ α : Fin 3, ‖M.farFieldCoeff α r ⬝ᵥ I‖ ^ 2)
        ∂sphereMeasure : ℝ) : ℂ) := by
    simp_rw [← Complex.ofReal_sum]
    exact integral_ofReal
  rw [hreal, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Positive semidefiniteness of the radiation matrix `R`. -/
theorem radiationMatrix_posSemidef : M.radiationMatrix.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg M.radiationMatrix_isHermitian fun I ↦ ?_
  rw [M.radiationMatrix_quadForm_eq_integral I]
  have hreal :
      (∫ r : UnitSphere, (∑ α : Fin 3, ((‖M.farFieldCoeff α r ⬝ᵥ I‖ ^ 2 : ℝ) : ℂ))
        ∂sphereMeasure) =
      ((∫ r : UnitSphere, (∑ α : Fin 3, ‖M.farFieldCoeff α r ⬝ᵥ I‖ ^ 2)
        ∂sphereMeasure : ℝ) : ℂ) := by
    simp_rw [← Complex.ofReal_sum]
    exact integral_ofReal
  rw [hreal, ← Complex.ofReal_mul, Complex.zero_le_real]
  exact mul_nonneg M.c0_pos.le (integral_nonneg fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Principal radiation submatrix `R^{ℳ'} ∈ ℂ^{B_{ℳ'} × B_{ℳ'}}` on active basis indices. -/
noncomputable def submatrixRadiation (T' : Finset (Finset V)) :
    Matrix (M.ActiveBasis T') (M.ActiveBasis T') ℂ :=
  M.radiationMatrix.submatrix Subtype.val Subtype.val

@[simp]
lemma submatrixRadiation_apply (T' : Finset (Finset V)) (f g : M.ActiveBasis T') :
    M.submatrixRadiation T' f g = M.radiationMatrix f.1 g.1 := by
  rfl

private lemma star_re_eq (z : ℂ) : (star z).re = z.re :=
  Complex.conj_re z

private lemma star_mul_star_right (a b : ℂ) : star (a * star b) = star a * b := by
  rw [star_mul, star_star, mul_comm]

private lemma star_mul_ofReal_right (a : ℂ) (r : ℝ) : star (a * (r : ℂ)) = star a * (r : ℂ) := by
  rw [star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm]

/-- Surface scattered-work identity:
`-∫_Σ Re(J_I(x) · conj(E^out_I(x))) dμ_Σ(x) = Re(Iᴴ Z_ℳ I)`. -/
theorem neg_integral_scatteredWork_eq_re_quadForm_Z (I : B → ℂ) :
    -∫ x : S,
        (∑ α : Fin 3, M.surfaceCurrent I x α * star (M.totalScatteredField I x α)).re
        ∂M.surfaceMeasure =
      (star I ⬝ᵥ (M.Z *ᵥ I)).re := by
  have hpoint : ∀ x : S,
      (∑ α : Fin 3, M.surfaceCurrent I x α * star (M.totalScatteredField I x α)).re =
        ∑ f : B, ∑ g : B,
          ((star (I f) * I g) *
            realVecDotComplex (M.basisField f x) (M.scatteredField g x)).re := by
    intro x
    have hconj :
        star (∑ α : Fin 3, M.surfaceCurrent I x α * star (M.totalScatteredField I x α)) =
          ∑ f : B, ∑ g : B,
            (star (I f) * I g) * realVecDotComplex (M.basisField f x) (M.scatteredField g x) := by
      rw [star_sum]
      simp_rw [star_mul_star_right, surfaceCurrent_apply, totalScatteredField_apply,
        realVecDotComplex_apply, star_sum, star_mul_ofReal_right]
      calc
        ∑ α : Fin 3, (∑ f : B, star (I f) * ((M.basisField f x).ofLp α : ℂ)) *
            (∑ g : B, I g * M.scatteredField g x α)
          = ∑ α : Fin 3, ∑ f : B, ∑ g : B,
              (star (I f) * I g) *
                (((M.basisField f x).ofLp α : ℂ) * M.scatteredField g x α) := by
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun f _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun g _ ↦ by ring
        _ = ∑ f : B, ∑ g : B,
              (star (I f) * I g) *
                ∑ α : Fin 3, ((M.basisField f x).ofLp α : ℂ) * M.scatteredField g x α := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun f _ ↦ ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun g _ ↦ (Finset.mul_sum _ _ _).symm
    rw [← star_re_eq, hconj, Complex.re_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Complex.re_sum _ _
  have hint_fg : ∀ f g : B,
      Integrable (fun x : S ↦
        ((star (I f) * I g) * realVecDotComplex (M.basisField f x) (M.scatteredField g x)).re)
        M.surfaceMeasure :=
    fun f g ↦ Complex.reCLM.integrable_comp ((M.scatteredField_integrable f g).const_mul _)
  have hinner : ∀ f : B,
      Integrable (fun x : S ↦ ∑ g : B,
        ((star (I f) * I g) * realVecDotComplex (M.basisField f x) (M.scatteredField g x)).re)
        M.surfaceMeasure ∧
      (∫ x : S, (∑ g : B,
        ((star (I f) * I g) * realVecDotComplex (M.basisField f x) (M.scatteredField g x)).re)
        ∂M.surfaceMeasure) =
      ∑ g : B, ∫ x : S,
        ((star (I f) * I g) * realVecDotComplex (M.basisField f x) (M.scatteredField g x)).re
        ∂M.surfaceMeasure :=
    fun f ↦ integrable_and_integral_finset_sum Finset.univ fun g _ ↦ hint_fg f g
  rw [funext hpoint, (integrable_and_integral_finset_sum Finset.univ fun f _ ↦ (hinner f).1).2]
  simp only [dotProduct, Matrix.mulVec, Z_apply, Complex.re_sum]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [(hinner f).2, ← Finset.sum_neg_distrib, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hc_int :
      ∫ x : S,
          ((star (I f) * I g) * realVecDotComplex (M.basisField f x) (M.scatteredField g x)).re
          ∂M.surfaceMeasure =
        ((star (I f) * I g) *
          ∫ x : S, realVecDotComplex (M.basisField f x) (M.scatteredField g x)
            ∂M.surfaceMeasure).re := by
    have h := (Complex.reCLM.integral_comp_comm
      ((M.scatteredField_integrable f g).const_mul (star (I f) * I g)))
    simpa [integral_const_mul] using h
  rw [hc_int]
  have hring :
      -((star (I f) * I g) *
          ∫ x : S, realVecDotComplex (M.basisField f x) (M.scatteredField g x)
            ∂M.surfaceMeasure) =
        star (I f) *
          ((-∫ x : S, realVecDotComplex (M.basisField f x) (M.scatteredField g x)
            ∂M.surfaceMeasure) * I g) := by
    ring
  exact (Complex.neg_re _).symm.trans (congrArg Complex.re hring)

/-- Surface incident-power identity: `∫_Σ Re(J_I(x) · conj(E^inc(x))) dμ_Σ(x) = Re(V_ℳᴴ I)`. -/
theorem integral_incidentPower_eq_re_excitation (I : B → ℂ) :
    ∫ x : S,
        (∑ α : Fin 3, M.surfaceCurrent I x α * star (M.incidentField x α)).re
        ∂M.surfaceMeasure =
      (star M.excitation ⬝ᵥ I).re := by
  have hpoint : ∀ x : S,
      (∑ α : Fin 3, M.surfaceCurrent I x α * star (M.incidentField x α)).re =
        ∑ f : B, (star (I f) * realVecDotComplex (M.basisField f x) (M.incidentField x)).re := by
    intro x
    have hconj :
        star (∑ α : Fin 3, M.surfaceCurrent I x α * star (M.incidentField x α)) =
          ∑ f : B, star (I f) * realVecDotComplex (M.basisField f x) (M.incidentField x) := by
      rw [star_sum]
      simp_rw [star_mul_star_right, surfaceCurrent_apply, realVecDotComplex_apply,
        star_sum, star_mul_ofReal_right]
      calc
        ∑ α : Fin 3, (∑ f : B, star (I f) * ((M.basisField f x).ofLp α : ℂ)) * M.incidentField x α
          = ∑ α : Fin 3, ∑ f : B,
              star (I f) * (((M.basisField f x).ofLp α : ℂ) * M.incidentField x α) := by
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun f _ ↦ mul_assoc _ _ _
        _ = ∑ f : B, ∑ α : Fin 3,
              star (I f) * (((M.basisField f x).ofLp α : ℂ) * M.incidentField x α) :=
            Finset.sum_comm
        _ = ∑ f : B, star (I f) *
              ∑ α : Fin 3, ((M.basisField f x).ofLp α : ℂ) * M.incidentField x α :=
            Finset.sum_congr rfl fun f _ ↦ (Finset.mul_sum _ _ _).symm
    rw [← star_re_eq, hconj, Complex.re_sum]
  have hint_f : ∀ f : B,
      Integrable (fun x : S ↦
        (star (I f) * realVecDotComplex (M.basisField f x) (M.incidentField x)).re)
        M.surfaceMeasure :=
    fun f ↦ Complex.reCLM.integrable_comp ((M.incidentField_integrable f).const_mul _)
  rw [funext hpoint, (integrable_and_integral_finset_sum Finset.univ fun f _ ↦ hint_f f).2]
  simp only [dotProduct, Pi.star_apply, excitation_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  have hc_int :
      ∫ x : S, (star (I f) * realVecDotComplex (M.basisField f x) (M.incidentField x)).re
          ∂M.surfaceMeasure =
        (star (I f) *
          ∫ x : S, realVecDotComplex (M.basisField f x) (M.incidentField x)
            ∂M.surfaceMeasure).re := by
    have h := Complex.reCLM.integral_comp_comm
      ((M.incidentField_integrable f).const_mul (star (I f)))
    simpa [integral_const_mul] using h
  rw [hc_int]
  have hst :
      star (star (I f) *
          ∫ x : S, realVecDotComplex (M.basisField f x) (M.incidentField x) ∂M.surfaceMeasure) =
        star (∫ x : S, realVecDotComplex (M.basisField f x) (M.incidentField x)
          ∂M.surfaceMeasure) * I f := by
    rw [star_mul, star_star]
  rw [← star_re_eq, hst]

/-- Lossless quadratic-form energy balance derived from `scattered_poynting`:
`Re(Iᴴ Z_ℳ I) = Re(Iᴴ R I)` for every current vector `I ∈ ℂ^{B_ℳ}`. -/
theorem re_quadForm_Z_eq_radiationMatrix (I : B → ℂ) :
    (star I ⬝ᵥ (M.Z *ᵥ I)).re = (star I ⬝ᵥ (M.radiationMatrix *ᵥ I)).re := by
  rw [← M.neg_integral_scatteredWork_eq_re_quadForm_Z I,
    M.radiationMatrix_quadForm_re_eq_integral I]
  exact (M.scattered_poynting I).symm

/-! ### Section 2.3 & 2.4: Natural Sub-Mesh Problem `(N)` and Foundational MISOCP `(M)` -/

/-- Feasibility for the natural sub-mesh selection problem `(N)` (`eq: natural formulation`):
`ℳ' ⊆ ℳ` and `Z_{ℳ'} I = V_{ℳ'}`. -/
def NaturalFeasible (M' : TriangleMesh V) (I : M.ActiveBasis M'.triangles → ℂ) : Prop :=
  TriangleMesh.IsSubmesh M' M.mesh ∧ M.submatrixZ M'.triangles *ᵥ I = M.subvecV M'.triangles

@[simp]
lemma naturalFeasible_iff {M' : TriangleMesh V} {I : M.ActiveBasis M'.triangles → ℂ} :
    M.NaturalFeasible M' I ↔
      TriangleMesh.IsSubmesh M' M.mesh ∧
        M.submatrixZ M'.triangles *ᵥ I = M.subvecV M'.triangles := by
  rfl

/-- Objective value set `{ |c_{ℳ'}ᵀ I| : ℳ' ⊆ ℳ, Z_{ℳ'} I = V_{ℳ'} }` of the natural sub-mesh
selection problem `(N)`. -/
def naturalObjSet (c : B → ℂ) : Set ℝ :=
  {v : ℝ | ∃ (M' : TriangleMesh V) (I : M.ActiveBasis M'.triangles → ℂ),
    M.NaturalFeasible M' I ∧ v = ‖M.restrictVec M'.triangles c ⬝ᵥ I‖}

lemma mem_naturalObjSet_iff {c : B → ℂ} {v : ℝ} :
    v ∈ M.naturalObjSet c ↔
      ∃ (M' : TriangleMesh V) (I : M.ActiveBasis M'.triangles → ℂ),
        M.NaturalFeasible M' I ∧ v = ‖M.restrictVec M'.triangles c ⬝ᵥ I‖ := by
  rfl

end BEMDiscretization

/-- Integrality predicate `x ∈ {0, 1}^T` for triangle indicator variables. -/
def IsBinaryVec {ι : Type*} (x : ι → ℝ) : Prop :=
  ∀ t, x t = 0 ∨ x t = 1

@[simp]
lemma isBinaryVec_iff {ι : Type*} {x : ι → ℝ} :
    IsBinaryVec x ↔ ∀ t, x t = 0 ∨ x t = 1 := by
  rfl

/-- Unit-interval box predicate `x ∈ [0, 1]^T` for continuous relaxations. -/
def IsUnitIntervalVec {ι : Type*} (x : ι → ℝ) : Prop :=
  ∀ t, 0 ≤ x t ∧ x t ≤ 1

@[simp]
lemma isUnitIntervalVec_iff {ι : Type*} {x : ι → ℝ} :
    IsUnitIntervalVec x ↔ ∀ t, 0 ≤ x t ∧ x t ≤ 1 := by
  rfl

lemma IsBinaryVec.isUnitIntervalVec {ι : Type*} {x : ι → ℝ} (hx : IsBinaryVec x) :
    IsUnitIntervalVec x := by
  intro t
  rcases hx t with h0 | h1
  · simp [h0]
  · simp [h1]

namespace BEMDiscretization

variable {V B S : Type*} [DecidableEq V] [Fintype B] [DecidableEq B] [MeasurableSpace S]
  (M : BEMDiscretization V B S)

/-- Product indicator `y_f = ∏_{t ∈ supp(f)} x_t` associating basis activation to triangle
selection variables `x : M.mesh.triangles → ℝ`. -/
def basisIndicator (x : M.mesh.triangles → ℝ) (f : B) : ℝ :=
  ∏ t : M.mesh.triangles, if (t : Finset V) ∈ M.basisSupp f then x t else 1

lemma basisIndicator_def (x : M.mesh.triangles → ℝ) (f : B) :
    M.basisIndicator x f =
      ∏ t : M.mesh.triangles, if (t : Finset V) ∈ M.basisSupp f then x t else 1 := by
  rfl

/-- Selected triangle subset `{ t ∈ T(ℳ) : x_t = 1 }` of a triangle vector `x`. -/
noncomputable def selectedTriangles (x : M.mesh.triangles → ℝ) : Finset (Finset V) :=
  (Finset.univ.filter fun t : M.mesh.triangles ↦ x t = 1).map
    ⟨Subtype.val, Subtype.val_injective⟩

@[simp]
lemma selectedTriangles_subset (x : M.mesh.triangles → ℝ) :
    M.selectedTriangles x ⊆ M.mesh.triangles := by
  intro t ht
  rcases Finset.mem_map.mp ht with ⟨⟨t', ht'⟩, _, rfl⟩
  exact ht'

@[simp]
lemma mem_selectedTriangles_iff (x : M.mesh.triangles → ℝ) {t : Finset V} :
    t ∈ M.selectedTriangles x ↔ ∃ ht : t ∈ M.mesh.triangles, x ⟨t, ht⟩ = 1 := by
  simp [selectedTriangles]

lemma basisIndicator_binary_or (x : M.mesh.triangles → ℝ) (hx : IsBinaryVec x) (f : B) :
    M.basisIndicator x f = 0 ∨ M.basisIndicator x f = 1 := by
  classical
  by_cases hsub : M.basisSupp f ⊆ M.selectedTriangles x
  · right
    rw [basisIndicator_def]
    refine Finset.prod_eq_one fun t _ ↦ ?_
    split_ifs with htf
    · rcases M.mem_selectedTriangles_iff x |>.mp (hsub htf) with ⟨_, hxt⟩
      exact hxt
    · rfl
  · left
    rw [basisIndicator_def, Finset.prod_eq_zero_iff]
    rw [Finset.not_subset] at hsub
    rcases hsub with ⟨t, htf, htsel⟩
    have htm : t ∈ M.mesh.triangles := M.basisSupp_subset f htf
    refine ⟨⟨t, htm⟩, Finset.mem_univ _, ?_⟩
    rcases hx ⟨t, htm⟩ with h0 | h1
    · simp [htf, h0]
    · exfalso
      exact htsel ((M.mem_selectedTriangles_iff x).mpr ⟨htm, h1⟩)

lemma basisIndicator_eq_one_iff_subset {x : M.mesh.triangles → ℝ} (hx : IsBinaryVec x) (f : B) :
    M.basisIndicator x f = 1 ↔ M.basisSupp f ⊆ M.selectedTriangles x := by
  constructor
  · intro hy t htf
    have htm : t ∈ M.mesh.triangles := M.basisSupp_subset f htf
    rw [M.mem_selectedTriangles_iff]
    refine ⟨htm, ?_⟩
    rcases hx ⟨t, htm⟩ with h0 | h1
    · exfalso
      have hzero : M.basisIndicator x f = 0 := by
        rw [basisIndicator_def]
        exact Finset.prod_eq_zero (Finset.mem_univ ⟨t, htm⟩) (by simp [htf, h0])
      linarith
    · exact h1
  · intro hsub
    rw [basisIndicator_def]
    refine Finset.prod_eq_one fun t _ ↦ ?_
    split_ifs with htf
    · rcases (M.mem_selectedTriangles_iff x).mp (hsub htf) with ⟨_, hxt⟩
      exact hxt
    · rfl

lemma basisIndicator_eq_zero_iff_not_subset {x : M.mesh.triangles → ℝ} (hx : IsBinaryVec x)
    (f : B) :
    M.basisIndicator x f = 0 ↔ ¬ M.basisSupp f ⊆ M.selectedTriangles x := by
  rcases M.basisIndicator_binary_or x hx f with h0 | h1
  · simp [h0, ← M.basisIndicator_eq_one_iff_subset hx f]
  · simp [h1, ← M.basisIndicator_eq_one_iff_subset hx f]

/-- Integer feasibility for Program `(M)` (`eq: base mip`): binary `x ∈ {0, 1}^{T(ℳ)}`,
`y_f = ∏_{t ∈ supp(f)} x_t`, indicator BEM equations `y_f = 1 → (Z I)_f = V_f z` and
`y_f = 0 → I_f = 0`, and unit-disk scaling `‖z‖ ≤ 1`. -/
structure BaseMIPFeasible (x : M.mesh.triangles → ℝ) (y : B → ℝ) (I : B → ℂ) (z : ℂ) : Prop where
  /-- Binary integrality `x ∈ {0, 1}^{T(ℳ)}`. -/
  x_binary : IsBinaryVec x
  /-- Product definition `y_f = ∏_{t ∈ supp(f)} x_t`. -/
  y_eq_prod : ∀ f : B, y f = M.basisIndicator x f
  /-- Active BEM row equation `y_f = 1 → Z_{f,*} I = V_f · z`. -/
  active_eq : ∀ f : B, y f = 1 → (M.Z *ᵥ I) f = M.excitation f * z
  /-- Inactive current vanishing `y_f = 0 → I_f = 0`. -/
  inactive_zero : ∀ f : B, y f = 0 → I f = 0
  /-- Complex phase/scaling bound `|z| ≤ 1`. -/
  norm_z_le_one : ‖z‖ ≤ 1

/-- Continuous relaxation feasibility for Program `(M)` where `x ∈ [0, 1]^{T(ℳ)}` and `y ∈ [0, 1]^B`
relax the binary integrality and product constraints (allowing fractional `y_f ∈ (0, 1)` where
neither indicator implication triggers). -/
structure BaseMIPRelaxedFeasible (x : M.mesh.triangles → ℝ) (y : B → ℝ) (I : B → ℂ)
    (z : ℂ) : Prop where
  /-- Relaxed triangle bounds `x ∈ [0, 1]^{T(ℳ)}`. -/
  x_unit : IsUnitIntervalVec x
  /-- Relaxed basis bounds `y ∈ [0, 1]^{B_ℳ}` with McCormick upper bounds `y_f ≤ x_t`. -/
  y_unit : IsUnitIntervalVec y
  /-- Upper bound `y_f ≤ x_t` for `t ∈ supp(f)`. -/
  y_le_x : ∀ (f : B) (t : M.mesh.triangles), (t : Finset V) ∈ M.basisSupp f → y f ≤ x t
  /-- Lower McCormick bound `1 + ∑_{t ∈ supp(f)} (x_t - 1) ≤ y_f`. -/
  mccormick_lower :
    ∀ f : B,
      1 + (∑ t : M.mesh.triangles, if (t : Finset V) ∈ M.basisSupp f then x t - 1 else 0) ≤ y f
  /-- Active BEM row equation `y_f = 1 → Z_{f,*} I = V_f · z`. -/
  active_eq : ∀ f : B, y f = 1 → (M.Z *ᵥ I) f = M.excitation f * z
  /-- Inactive current vanishing `y_f = 0 → I_f = 0`. -/
  inactive_zero : ∀ f : B, y f = 0 → I f = 0
  /-- Complex phase/scaling bound `|z| ≤ 1`. -/
  norm_z_le_one : ‖z‖ ≤ 1

/-- Objective value set `{ Re(c_ℳᵀ I) : (x, y, I, z) feasible for (M) }` of Program `(M)`. -/
def baseMIPObjSet (c : B → ℂ) : Set ℝ :=
  {v : ℝ | ∃ (x : M.mesh.triangles → ℝ) (y : B → ℝ) (I : B → ℂ) (z : ℂ),
    M.BaseMIPFeasible x y I z ∧ v = (c ⬝ᵥ I).re}

lemma mem_baseMIPObjSet_iff {c : B → ℂ} {v : ℝ} :
    v ∈ M.baseMIPObjSet c ↔
      ∃ (x : M.mesh.triangles → ℝ) (y : B → ℝ) (I : B → ℂ) (z : ℂ),
        M.BaseMIPFeasible x y I z ∧ v = (c ⬝ᵥ I).re := by
  rfl

/-- Optimality predicate for a solution `(x*, y*, I*, z*)` of Program `(M)` maximizing
`Re(c_ℳᵀ I)`. -/
def IsBaseMIPOptimal (c : B → ℂ) (x : M.mesh.triangles → ℝ) (y : B → ℝ) (I : B → ℂ)
    (z : ℂ) : Prop :=
  M.BaseMIPFeasible x y I z ∧
    ∀ (x' : M.mesh.triangles → ℝ) (y' : B → ℝ) (I' : B → ℂ) (z' : ℂ),
      M.BaseMIPFeasible x' y' I' z' → (c ⬝ᵥ I').re ≤ (c ⬝ᵥ I).re

lemma isBaseMIPOptimal_iff {c : B → ℂ} {x : M.mesh.triangles → ℝ} {y : B → ℝ} {I : B → ℂ}
    {z : ℂ} :
    M.IsBaseMIPOptimal c x y I z ↔
      M.BaseMIPFeasible x y I z ∧
        ∀ (x' : M.mesh.triangles → ℝ) (y' : B → ℝ) (I' : B → ℂ) (z' : ℂ),
          M.BaseMIPFeasible x' y' I' z' → (c ⬝ᵥ I').re ≤ (c ⬝ᵥ I).re := by
  rfl

end BEMDiscretization

end Papers.arxiv_2610_28879
