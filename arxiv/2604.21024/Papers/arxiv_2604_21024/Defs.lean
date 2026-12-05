module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rayan Mazouz, Marco Quadrelli, Rashied
   Amini, Maria Hakuba, Charles Reynerson, David Wiese, "Modeling and Control for Distributed
   Measurements of the Earth's Energy Imbalance", arXiv:2604.21024,
   https://arxiv.org/abs/2604.21024. Original paper copyright (c) 2026 the author(s) and (c) 2025
   California Institute of Technology (government sponsorship acknowledged), licensed under CC BY
   4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Algebra.Quaternion.AttitudeRotation
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import PaperLib.Dynamics.RigidBody.InertiaTensor

/-!
# Shared Definitions, Coordinate Bridges, and Physical Instances (`arXiv:2604.21024`)

Common mathematical parameters, geometric facets, scalar-last quaternion coordinate bridges, and
concrete non-degenerate parameter witnesses for *Modeling and Control for Distributed Measurements
of the Earth's Energy Imbalance* (`arXiv:2604.21024`):

- **Radiation facets & polyhedra**: `SurfaceFacet`, `SurfaceFacet.IsPhysical`,
  `SurfaceFacet.IsClosedPolyhedron`, and the unit-sphere-inscribed closed octahedron
  `section4Octahedron`.
- **Spacecraft, celestial, actuator, and albedo parameters**: `SpacecraftParams`, `CelestialParams`,
  `GeomagneticDipole`, `ReactionWheel`, `EarthAlbedoElement`, and `AlbedoZonalCoeffs` (with
  `AlbedoZonalCoeffs.albedo` and `AlbedoZonalCoeffs.emissivity` via `Polynomial.legendre`),
  together with `IsPhysical` admissibility predicates and concrete Section 4 / Earth-orbit
  benchmark instances (`section4Spacecraft`, `earthCelestialParams`, `earthGeomagneticDipole`,
  `section4ReactionWheel`, `sampleEarthAlbedoElement`, `knockeAlbedoCoeffs`).
- **Scalar-last quaternion bridge**: `scalarLastQuatEquiv : (Fin 4 → ℝ) ≃ₗ[ℝ] ℍ[ℝ]`,
  `scalarLastToFirst`, and `scalarLastKinematicMatrix`, linking the scalar-last convention
  $[q_1, q_2, q_3, q_4]^\mathsf{T}$ with `Quaternion.finFourLinearEquiv` and
  `Quaternion.kinematicMatrix`.
-/

@[expose] public section

namespace Papers.arxiv_2604_21024

open scoped Matrix Quaternion

/-! ### 1. Radiation facets and closed polyhedral meshes -/

/-- A flat radiation surface facet of a multi-facet spacecraft model, carrying its surface area
`area`, outward unit surface normal `normal`, center-of-mass-relative position `pos`, and optical
material reflectivity `reflectivity`. -/
@[ext]
structure SurfaceFacet where
  /-- Surface area of the facet (`m²`). -/
  area : ℝ
  /-- Outward unit normal vector of the facet in the spacecraft body frame. -/
  normal : Fin 3 → ℝ
  /-- Facet centroid position relative to the spacecraft center of mass in the body frame (`m`). -/
  pos : Fin 3 → ℝ
  /-- Optical material reflectivity coefficient in `[0, 1]`. -/
  reflectivity : ℝ

namespace SurfaceFacet

/-- Physical admissibility of a radiation facet: `normal` is a Euclidean unit vector, `area` is
nonnegative, and `reflectivity ∈ [0, 1]`. -/
def IsPhysical (f : SurfaceFacet) : Prop :=
  f.normal ⬝ᵥ f.normal = 1 ∧ 0 ≤ f.area ∧ 0 ≤ f.reflectivity ∧ f.reflectivity ≤ 1

theorem isPhysical_def (f : SurfaceFacet) :
    f.IsPhysical =
      (f.normal ⬝ᵥ f.normal = 1 ∧ 0 ≤ f.area ∧ 0 ≤ f.reflectivity ∧ f.reflectivity ≤ 1) :=
  rfl

@[simp, grind =]
theorem isPhysical_iff (f : SurfaceFacet) :
    f.IsPhysical ↔
      f.normal ⬝ᵥ f.normal = 1 ∧ 0 ≤ f.area ∧ 0 ≤ f.reflectivity ∧ f.reflectivity ≤ 1 :=
  Iff.rfl

/-- Closed-polyhedron flux-balance condition for a finite facet collection: the area-weighted
outward normal vectors sum to zero ($\sum_j A_j \mathbf{n}_j = 0$). -/
def IsClosedPolyhedron {ι : Type*} [Fintype ι] (facets : ι → SurfaceFacet) : Prop :=
  ∑ j : ι, (facets j).area • (facets j).normal = 0

theorem isClosedPolyhedron_def {ι : Type*} [Fintype ι] (facets : ι → SurfaceFacet) :
    IsClosedPolyhedron facets = (∑ j : ι, (facets j).area • (facets j).normal = 0) :=
  rfl

@[simp, grind =]
theorem isClosedPolyhedron_iff {ι : Type*} [Fintype ι] (facets : ι → SurfaceFacet) :
    IsClosedPolyhedron facets ↔ ∑ j : ι, (facets j).area • (facets j).normal = 0 :=
  Iff.rfl

end SurfaceFacet

/-! ### 2. Spacecraft, celestial, actuator, and albedo parameters -/

/-- Physical and geometric parameters of a spacecraft in low Earth orbit: total mass `mass`,
reference cross-sectional area `refArea`, drag coefficient `dragCoeff`, optical reflectivity
`reflectivity`, Lochry radiation augmentation factor `lochryFactor`, body-frame inertia tensor
`inertia`, and center-of-pressure offset `cpOffset` relative to the center of mass. -/
@[ext]
structure SpacecraftParams where
  /-- Total spacecraft mass (`kg`). -/
  mass : ℝ
  /-- Reference cross-sectional surface area (`m²`). -/
  refArea : ℝ
  /-- Dimensionless aerodynamic drag coefficient `C_D`. -/
  dragCoeff : ℝ
  /-- Optical reflectivity coefficient `ε` (or `η_E`) in `[0, 1]`. -/
  reflectivity : ℝ
  /-- Lochry radiation augmentation factor `K = 1 + η_E`. -/
  lochryFactor : ℝ
  /-- Body-frame `3 × 3` inertia tensor `[J_B]` (`kg m²`). -/
  inertia : Matrix (Fin 3) (Fin 3) ℝ
  /-- Center-of-pressure offset `r_CP` relative to the center of mass in the body frame (`m`). -/
  cpOffset : Fin 3 → ℝ

namespace SpacecraftParams

/-- Physical admissibility of spacecraft parameters: positive mass, nonnegative reference area and
drag coefficient, reflectivity in `[0, 1]`, and a symmetric positive-semidefinite inertia tensor. -/
def IsPhysical (sc : SpacecraftParams) : Prop :=
  0 < sc.mass ∧ 0 ≤ sc.refArea ∧ 0 ≤ sc.dragCoeff ∧
    0 ≤ sc.reflectivity ∧ sc.reflectivity ≤ 1 ∧
    sc.inertia.IsSymm ∧ sc.inertia.PosSemidef

theorem isPhysical_def (sc : SpacecraftParams) :
    sc.IsPhysical =
      (0 < sc.mass ∧ 0 ≤ sc.refArea ∧ 0 ≤ sc.dragCoeff ∧
        0 ≤ sc.reflectivity ∧ sc.reflectivity ≤ 1 ∧
        sc.inertia.IsSymm ∧ sc.inertia.PosSemidef) :=
  rfl

@[simp, grind =]
theorem isPhysical_iff (sc : SpacecraftParams) :
    sc.IsPhysical ↔
      0 < sc.mass ∧ 0 ≤ sc.refArea ∧ 0 ≤ sc.dragCoeff ∧
        0 ≤ sc.reflectivity ∧ sc.reflectivity ≤ 1 ∧
        sc.inertia.IsSymm ∧ sc.inertia.PosSemidef :=
  Iff.rfl

/-- Consistency relation `K = 1 + η_E` for the Lochry radiation augmentation factor in terms of
satellite reflectivity. -/
def HasLochryReflectivity (sc : SpacecraftParams) : Prop :=
  sc.lochryFactor = 1 + sc.reflectivity

theorem hasLochryReflectivity_def (sc : SpacecraftParams) :
    sc.HasLochryReflectivity = (sc.lochryFactor = 1 + sc.reflectivity) :=
  rfl

@[simp, grind =]
theorem hasLochryReflectivity_iff (sc : SpacecraftParams) :
    sc.HasLochryReflectivity ↔ sc.lochryFactor = 1 + sc.reflectivity :=
  Iff.rfl

end SpacecraftParams

/-- Ambient orbital and radiative physical constants: Earth gravitational parameter `mu`, mean
Earth equatorial radius `earthRadius`, speed of light `speedOfLight`, solar radiation pressure at
one astronomical unit `solarPressureOneAU`, astronomical unit `au`, and solar irradiance
`solarIrradiance`. -/
@[ext]
structure CelestialParams where
  /-- Earth standard gravitational parameter `μ = GM_⊕` (`m³ s⁻²`). -/
  mu : ℝ
  /-- Mean Earth equatorial radius `R_E` (`m`). -/
  earthRadius : ℝ
  /-- Speed of light in vacuum `c` (`m s⁻¹`). -/
  speedOfLight : ℝ
  /-- Solar radiation pressure at 1 AU (`N m⁻²`). -/
  solarPressureOneAU : ℝ
  /-- Length of one astronomical unit (`m`). -/
  au : ℝ
  /-- Total solar irradiance at 1 AU (`W m⁻²`). -/
  solarIrradiance : ℝ

namespace CelestialParams

/-- Physical positivity of all ambient celestial and radiative constants. -/
def IsPhysical (cp : CelestialParams) : Prop :=
  0 < cp.mu ∧ 0 < cp.earthRadius ∧ 0 < cp.speedOfLight ∧
    0 < cp.solarPressureOneAU ∧ 0 < cp.au ∧ 0 < cp.solarIrradiance

theorem isPhysical_def (cp : CelestialParams) :
    cp.IsPhysical =
      (0 < cp.mu ∧ 0 < cp.earthRadius ∧ 0 < cp.speedOfLight ∧
        0 < cp.solarPressureOneAU ∧ 0 < cp.au ∧ 0 < cp.solarIrradiance) :=
  rfl

@[simp, grind =]
theorem isPhysical_iff (cp : CelestialParams) :
    cp.IsPhysical ↔
      0 < cp.mu ∧ 0 < cp.earthRadius ∧ 0 < cp.speedOfLight ∧
        0 < cp.solarPressureOneAU ∧ 0 < cp.au ∧ 0 < cp.solarIrradiance :=
  Iff.rfl

end CelestialParams

/-- Tilted-dipole geomagnetic field parameters: equatorial surface magnetic field strength `b0`
and reference planetary radius `refRadius`. -/
@[ext]
structure GeomagneticDipole where
  /-- Equatorial surface magnetic field strength `B₀` (`T`). -/
  b0 : ℝ
  /-- Reference planetary radius `R_E` (`m`). -/
  refRadius : ℝ

namespace GeomagneticDipole

/-- Physical positivity of the geomagnetic dipole strength and reference radius. -/
def IsPhysical (d : GeomagneticDipole) : Prop :=
  0 < d.b0 ∧ 0 < d.refRadius

theorem isPhysical_def (d : GeomagneticDipole) :
    d.IsPhysical = (0 < d.b0 ∧ 0 < d.refRadius) :=
  rfl

@[simp, grind =]
theorem isPhysical_iff (d : GeomagneticDipole) :
    d.IsPhysical ↔ 0 < d.b0 ∧ 0 < d.refRadius :=
  Iff.rfl

end GeomagneticDipole

/-- Reaction wheel actuator parameters characterized by spin-axis moment of inertia `wheelInertia`.
-/
@[ext]
structure ReactionWheel where
  /-- Reaction wheel spin-axis moment of inertia `J_W` (`kg m²`). -/
  wheelInertia : ℝ

namespace ReactionWheel

/-- Physical positivity of the reaction wheel spin-axis moment of inertia. -/
def IsPhysical (w : ReactionWheel) : Prop :=
  0 < w.wheelInertia

theorem isPhysical_def (w : ReactionWheel) :
    w.IsPhysical = (0 < w.wheelInertia) :=
  rfl

@[simp, grind =]
theorem isPhysical_iff (w : ReactionWheel) :
    w.IsPhysical ↔ 0 < w.wheelInertia :=
  Iff.rfl

end ReactionWheel

/-- A discretized Earth surface element contributing to Earth albedo and thermal radiation
pressure: element area `projectedArea`, cosine of solar zenith angle `zenithCos`, cosine of view
angle `viewCos`, equatorial latitude `latitude`, solar illumination indicator `lit`, and unit
direction vector `dir` from the element toward the spacecraft. -/
@[ext]
structure EarthAlbedoElement where
  /-- Surface area `dA` of the discretized Earth element (`m²`). -/
  projectedArea : ℝ
  /-- Cosine of the solar zenith angle `cos θ_s` at the element. -/
  zenithCos : ℝ
  /-- Cosine of the spacecraft view angle `cos α` from the element normal. -/
  viewCos : ℝ
  /-- Equatorial latitude `φ` of the Earth surface element (`rad`). -/
  latitude : ℝ
  /-- Binary solar illumination indicator `ν` (`1` in sunlight, `0` in darkness). -/
  lit : ℝ
  /-- Unit line-of-sight vector `r̂` from the Earth element toward the spacecraft. -/
  dir : Fin 3 → ℝ

namespace EarthAlbedoElement

/-- Physical admissibility of an Earth albedo surface element: nonnegative area, direction cosine
bounds, binary illumination indicator `0` or `1` (requiring sunlit geometry when `1`), and unit
line-of-sight vector `dir`. -/
def IsPhysical (el : EarthAlbedoElement) : Prop :=
  0 ≤ el.projectedArea ∧ -1 ≤ el.zenithCos ∧ el.zenithCos ≤ 1 ∧
    0 ≤ el.viewCos ∧ el.viewCos ≤ 1 ∧
    (el.lit = 0 ∨ el.lit = 1) ∧ (el.lit = 1 → 0 ≤ el.zenithCos) ∧
    el.dir ⬝ᵥ el.dir = 1

theorem isPhysical_def (el : EarthAlbedoElement) :
    el.IsPhysical =
      (0 ≤ el.projectedArea ∧ -1 ≤ el.zenithCos ∧ el.zenithCos ≤ 1 ∧
        0 ≤ el.viewCos ∧ el.viewCos ≤ 1 ∧
        (el.lit = 0 ∨ el.lit = 1) ∧ (el.lit = 1 → 0 ≤ el.zenithCos) ∧
        el.dir ⬝ᵥ el.dir = 1) :=
  rfl

@[simp, grind =]
theorem isPhysical_iff (el : EarthAlbedoElement) :
    el.IsPhysical ↔
      0 ≤ el.projectedArea ∧ -1 ≤ el.zenithCos ∧ el.zenithCos ≤ 1 ∧
        0 ≤ el.viewCos ∧ el.viewCos ≤ 1 ∧
        (el.lit = 0 ∨ el.lit = 1) ∧ (el.lit = 1 → 0 ≤ el.zenithCos) ∧
        el.dir ⬝ᵥ el.dir = 1 :=
  Iff.rfl

end EarthAlbedoElement

/-- Low-degree zonal harmonic coefficients `(a0, a1, a2)` for Earth Bond albedo and
`(e0, e1, e2)` for Earth infrared emissivity up to Legendre degree two. -/
@[ext]
structure AlbedoZonalCoeffs where
  /-- Degree-0 isotropic Earth Bond albedo coefficient `a₀`. -/
  a0 : ℝ
  /-- Degree-1 zonal Earth Bond albedo coefficient `a₁`. -/
  a1 : ℝ
  /-- Degree-2 zonal Earth Bond albedo coefficient `a₂`. -/
  a2 : ℝ
  /-- Degree-0 isotropic Earth infrared emissivity coefficient `e₀`. -/
  e0 : ℝ
  /-- Degree-1 zonal Earth infrared emissivity coefficient `e₁`. -/
  e1 : ℝ
  /-- Degree-2 zonal Earth infrared emissivity coefficient `e₂`. -/
  e2 : ℝ

namespace AlbedoZonalCoeffs

/-- Zonal Earth albedo expansion $a(\phi) = a_0 + a_1 P_1(\sin\phi) + a_2 P_2(\sin\phi)$ in terms
of `Polynomial.legendre`. -/
noncomputable def albedo (c : AlbedoZonalCoeffs) (φ : ℝ) : ℝ :=
  c.a0 + c.a1 * (Polynomial.legendre 1).eval (Real.sin φ) +
    c.a2 * (Polynomial.legendre 2).eval (Real.sin φ)

/-- Zonal Earth infrared emissivity expansion
$e(\phi) = e_0 + e_1 P_1(\sin\phi) + e_2 P_2(\sin\phi)$ in terms of `Polynomial.legendre`. -/
noncomputable def emissivity (c : AlbedoZonalCoeffs) (φ : ℝ) : ℝ :=
  c.e0 + c.e1 * (Polynomial.legendre 1).eval (Real.sin φ) +
    c.e2 * (Polynomial.legendre 2).eval (Real.sin φ)

theorem albedo_def (c : AlbedoZonalCoeffs) (φ : ℝ) :
    c.albedo φ = c.a0 + c.a1 * (Polynomial.legendre 1).eval (Real.sin φ) +
      c.a2 * (Polynomial.legendre 2).eval (Real.sin φ) :=
  rfl

theorem emissivity_def (c : AlbedoZonalCoeffs) (φ : ℝ) :
    c.emissivity φ = c.e0 + c.e1 * (Polynomial.legendre 1).eval (Real.sin φ) +
      c.e2 * (Polynomial.legendre 2).eval (Real.sin φ) :=
  rfl

/-- Explicit polynomial evaluation of `AlbedoZonalCoeffs.albedo` using `P₁(x) = x` and
`P₂(x) = (3x² - 1)/2`. -/
@[simp, grind =]
theorem albedo_eq (c : AlbedoZonalCoeffs) (φ : ℝ) :
    c.albedo φ = c.a0 + c.a1 * Real.sin φ + c.a2 * ((3 * Real.sin φ ^ 2 - 1) / 2) := by
  rw [albedo_def, Polynomial.legendre_one, Polynomial.legendre_two]
  simp only [Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow]
  ring

/-- Explicit polynomial evaluation of `AlbedoZonalCoeffs.emissivity` using `P₁(x) = x` and
`P₂(x) = (3x² - 1)/2`. -/
@[simp, grind =]
theorem emissivity_eq (c : AlbedoZonalCoeffs) (φ : ℝ) :
    c.emissivity φ = c.e0 + c.e1 * Real.sin φ + c.e2 * ((3 * Real.sin φ ^ 2 - 1) / 2) := by
  rw [emissivity_def, Polynomial.legendre_one, Polynomial.legendre_two]
  simp only [Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow]
  ring

/-- Physical admissibility of zonal albedo and emissivity coefficients: both `albedo φ` and
`emissivity φ` take values in `[0, 1]` for every latitude `φ : ℝ`. -/
def IsPhysical (c : AlbedoZonalCoeffs) : Prop :=
  ∀ φ : ℝ, 0 ≤ c.albedo φ ∧ c.albedo φ ≤ 1 ∧ 0 ≤ c.emissivity φ ∧ c.emissivity φ ≤ 1

theorem isPhysical_def (c : AlbedoZonalCoeffs) :
    c.IsPhysical =
      (∀ φ : ℝ, 0 ≤ c.albedo φ ∧ c.albedo φ ≤ 1 ∧ 0 ≤ c.emissivity φ ∧ c.emissivity φ ≤ 1) :=
  rfl

@[simp, grind =]
theorem isPhysical_iff (c : AlbedoZonalCoeffs) :
    c.IsPhysical ↔
      ∀ φ : ℝ, 0 ≤ c.albedo φ ∧ c.albedo φ ≤ 1 ∧ 0 ≤ c.emissivity φ ∧ c.emissivity φ ≤ 1 :=
  Iff.rfl

end AlbedoZonalCoeffs

/-! ### 3. Scalar-last quaternion coordinate bridge -/

/-- `ℝ`-linear equivalence between scalar-last `ℝ⁴` coordinates `![q₀, q₁, q₂, q₃]` (where `q₃`
is the scalar component and `![q₀, q₁, q₂]` is the vector part) and `ℍ[ℝ]`. -/
def scalarLastQuatEquiv : (Fin 4 → ℝ) ≃ₗ[ℝ] ℍ[ℝ] where
  toFun v := ⟨v 3, v 0, v 1, v 2⟩
  invFun q := ![q.imI, q.imJ, q.imK, q.re]
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv q := by ext <;> rfl
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

theorem scalarLastQuatEquiv_def :
    scalarLastQuatEquiv =
      { toFun := fun v : Fin 4 → ℝ ↦ (⟨v 3, v 0, v 1, v 2⟩ : ℍ[ℝ])
        invFun := fun q : ℍ[ℝ] ↦ ![q.imI, q.imJ, q.imK, q.re]
        left_inv := fun v ↦ by ext i; fin_cases i <;> rfl
        right_inv := fun q ↦ by ext <;> rfl
        map_add' := fun _ _ ↦ by ext <;> simp
        map_smul' := fun _ _ ↦ by ext <;> simp } :=
  rfl

@[simp, grind =]
theorem scalarLastQuatEquiv_apply (v : Fin 4 → ℝ) :
    scalarLastQuatEquiv v = ⟨v 3, v 0, v 1, v 2⟩ :=
  rfl

@[simp, grind =]
theorem scalarLastQuatEquiv_symm_apply (q : ℍ[ℝ]) :
    scalarLastQuatEquiv.symm q = ![q.imI, q.imJ, q.imK, q.re] :=
  rfl

@[simp, grind =]
theorem scalarLastQuatEquiv_re (v : Fin 4 → ℝ) : (scalarLastQuatEquiv v).re = v 3 :=
  rfl

@[simp, grind =]
theorem scalarLastQuatEquiv_imI (v : Fin 4 → ℝ) : (scalarLastQuatEquiv v).imI = v 0 :=
  rfl

@[simp, grind =]
theorem scalarLastQuatEquiv_imJ (v : Fin 4 → ℝ) : (scalarLastQuatEquiv v).imJ = v 1 :=
  rfl

@[simp, grind =]
theorem scalarLastQuatEquiv_imK (v : Fin 4 → ℝ) : (scalarLastQuatEquiv v).imK = v 2 :=
  rfl

@[simp, grind =]
theorem scalarLastQuatEquiv_symm_zero (q : ℍ[ℝ]) : scalarLastQuatEquiv.symm q 0 = q.imI :=
  rfl

@[simp, grind =]
theorem scalarLastQuatEquiv_symm_one (q : ℍ[ℝ]) : scalarLastQuatEquiv.symm q 1 = q.imJ :=
  rfl

@[simp, grind =]
theorem scalarLastQuatEquiv_symm_two (q : ℍ[ℝ]) : scalarLastQuatEquiv.symm q 2 = q.imK :=
  rfl

@[simp, grind =]
theorem scalarLastQuatEquiv_symm_three (q : ℍ[ℝ]) : scalarLastQuatEquiv.symm q 3 = q.re :=
  rfl

/-- `scalarLastQuatEquiv` is an isometry for Euclidean dot product and quaternion reduced norm. -/
@[grind =]
theorem normSq_scalarLastQuatEquiv (v : Fin 4 → ℝ) :
    Quaternion.normSq (scalarLastQuatEquiv v) = v ⬝ᵥ v := by
  rw [Quaternion.normSq_def', dotProduct, Fin.sum_univ_four]
  simp only [scalarLastQuatEquiv_re, scalarLastQuatEquiv_imI, scalarLastQuatEquiv_imJ,
    scalarLastQuatEquiv_imK]
  ring

/-- Squared Euclidean norm of `scalarLastQuatEquiv.symm q` equals `Quaternion.normSq q`. -/
@[grind =]
theorem dotProduct_symm_scalarLastQuatEquiv (q : ℍ[ℝ]) :
    scalarLastQuatEquiv.symm q ⬝ᵥ scalarLastQuatEquiv.symm q = Quaternion.normSq q := by
  rw [← normSq_scalarLastQuatEquiv, LinearEquiv.apply_symm_apply]

/-- Embedding a `3`-vector `ω` with trailing `0` via `Fin.snoc` yields `Quaternion.pureOfVec ω`. -/
@[grind =]
theorem scalarLastQuatEquiv_snoc_zero (ω : Fin 3 → ℝ) :
    scalarLastQuatEquiv (Fin.snoc ω 0) = Quaternion.pureOfVec ω := by
  ext <;> simp [Fin.snoc]
  rfl

/-- Embedding `![ω 0, ω 1, ω 2, 0]` via `scalarLastQuatEquiv` yields `Quaternion.pureOfVec ω`. -/
theorem scalarLastQuatEquiv_vec_zero (ω : Fin 3 → ℝ) :
    scalarLastQuatEquiv ![ω 0, ω 1, ω 2, 0] = Quaternion.pureOfVec ω := by
  ext <;> simp

/-- Embedding `![x, y, z, 0]` via `scalarLastQuatEquiv` yields `Quaternion.pureOfVec ![x, y, z]`. -/
@[grind =]
theorem scalarLastQuatEquiv_cons_zero (x y z : ℝ) :
    scalarLastQuatEquiv ![x, y, z, 0] = Quaternion.pureOfVec ![x, y, z] := by
  ext <;> simp

/-- `ℝ`-linear permutation converting scalar-last `Fin 4 → ℝ` coordinates `![q₀, q₁, q₂, q₃]` to
scalar-first `Fin 4 → ℝ` coordinates `![q₃, q₀, q₁, q₂]`. -/
def scalarLastToFirst : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) :=
  scalarLastQuatEquiv.trans Quaternion.finFourLinearEquiv.symm

theorem scalarLastToFirst_def :
    scalarLastToFirst = scalarLastQuatEquiv.trans Quaternion.finFourLinearEquiv.symm :=
  rfl

@[simp, grind =]
theorem scalarLastToFirst_apply (v : Fin 4 → ℝ) :
    scalarLastToFirst v = ![v 3, v 0, v 1, v 2] := by
  ext i
  fin_cases i <;> simp [scalarLastToFirst_def]

@[simp, grind =]
theorem scalarLastToFirst_symm_apply (u : Fin 4 → ℝ) :
    scalarLastToFirst.symm u = ![u 1, u 2, u 3, u 0] := by
  ext i
  fin_cases i <;> simp [scalarLastToFirst_def]

/-- `Quaternion.finFourLinearEquiv` composed with `scalarLastToFirst` equals `scalarLastQuatEquiv`.
-/
@[grind =]
theorem finFourLinearEquiv_scalarLastToFirst (v : Fin 4 → ℝ) :
    Quaternion.finFourLinearEquiv (scalarLastToFirst v) = scalarLastQuatEquiv v := by
  rw [scalarLastToFirst_def, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

/-- `scalarLastToFirst` preserves the Euclidean dot product on `ℝ⁴`. -/
@[grind =]
theorem scalarLastToFirst_dotProduct (u v : Fin 4 → ℝ) :
    scalarLastToFirst u ⬝ᵥ scalarLastToFirst v = u ⬝ᵥ v := by
  simp only [dotProduct, Fin.sum_univ_four, scalarLastToFirst_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- Scalar-last `4 × 3` attitude kinematic matrix `Ξ(q)` satisfying
`scalarLastQuatEquiv (Ξ(q) *ᵥ ω) = q * Quaternion.pureOfVec ω`. -/
def scalarLastKinematicMatrix (q : ℍ[ℝ]) : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of
    ![![q.re, -q.imK, q.imJ],
      ![q.imK, q.re, -q.imI],
      ![-q.imJ, q.imI, q.re],
      ![-q.imI, -q.imJ, -q.imK]]

theorem scalarLastKinematicMatrix_def (q : ℍ[ℝ]) :
    scalarLastKinematicMatrix q =
      Matrix.of
        ![![q.re, -q.imK, q.imJ],
          ![q.imK, q.re, -q.imI],
          ![-q.imJ, q.imI, q.re],
          ![-q.imI, -q.imJ, -q.imK]] :=
  rfl

/-- Converting `scalarLastKinematicMatrix q *ᵥ ω` to scalar-first coordinates recovers
`Quaternion.kinematicMatrix q *ᵥ ω`. -/
@[grind =]
theorem scalarLastToFirst_scalarLastKinematicMatrix_mulVec (q : ℍ[ℝ]) (ω : Fin 3 → ℝ) :
    scalarLastToFirst (scalarLastKinematicMatrix q *ᵥ ω) =
      Quaternion.kinematicMatrix q *ᵥ ω := by
  ext i
  fin_cases i <;>
    simp [scalarLastKinematicMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Under `scalarLastQuatEquiv`, `scalarLastKinematicMatrix q *ᵥ ω` equals `q * pureOfVec ω`. -/
@[grind =]
theorem scalarLastQuatEquiv_scalarLastKinematicMatrix_mulVec (q : ℍ[ℝ]) (ω : Fin 3 → ℝ) :
    scalarLastQuatEquiv (scalarLastKinematicMatrix q *ᵥ ω) = q * Quaternion.pureOfVec ω := by
  rw [← finFourLinearEquiv_scalarLastToFirst, scalarLastToFirst_scalarLastKinematicMatrix_mulVec,
    Quaternion.finFourLinearEquiv_kinematicMatrix_mulVec]

/-- Every scalar-last kinematic velocity `scalarLastKinematicMatrix q *ᵥ ω` is orthogonal to `q`
in `ℝ⁴`. -/
theorem dotProduct_self_scalarLastKinematicMatrix_mulVec (q : ℍ[ℝ]) (ω : Fin 3 → ℝ) :
    scalarLastQuatEquiv.symm q ⬝ᵥ (scalarLastKinematicMatrix q *ᵥ ω) = 0 := by
  rw [← scalarLastToFirst_dotProduct, scalarLastToFirst_scalarLastKinematicMatrix_mulVec,
    show scalarLastToFirst (scalarLastQuatEquiv.symm q) = Quaternion.finFourLinearEquiv.symm q by
      rw [scalarLastToFirst_def, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply],
    Quaternion.dotProduct_self_kinematicMatrix_mulVec]

/-! ### 4. Concrete Section 4 and Earth-orbit benchmark instances -/

/-- Six-particle body mass distribution summing to `50` kg for the asymmetric `1` m spacecraft. -/
noncomputable def section4Masses : Fin 6 → ℝ :=
  ![5, 5, 15 / 2, 15 / 2, 25 / 2, 25 / 2]

/-- Six-particle body-frame positions strictly inside radius `1` m with center of mass at the
origin and distinct principal moments of inertia. -/
noncomputable def section4Positions : Fin 6 → Fin 3 → ℝ :=
  ![![4 / 5, 0, 0], ![-(4 / 5), 0, 0],
    ![0, 3 / 5, 0], ![0, -(3 / 5), 0],
    ![0, 0, 2 / 5], ![0, 0, -(2 / 5)]]

theorem section4Masses_def :
    section4Masses = ![5, 5, 15 / 2, 15 / 2, 25 / 2, 25 / 2] :=
  rfl

theorem section4Positions_def :
    section4Positions =
      ![![4 / 5, 0, 0], ![-(4 / 5), 0, 0],
        ![0, 3 / 5, 0], ![0, -(3 / 5), 0],
        ![0, 0, 2 / 5], ![0, 0, -(2 / 5)]] :=
  rfl

/-- Each particle mass in `section4Masses` is strictly positive. -/
theorem section4Masses_pos (i : Fin 6) : 0 < section4Masses i := by
  fin_cases i <;> simp [section4Masses_def]

/-- Total mass of `section4Masses` equals `50` kg. -/
theorem section4Masses_sum : (∑ i : Fin 6, section4Masses i) = 50 := by
  simp only [section4Masses_def, Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  norm_num

/-- Center of mass of `(section4Masses, section4Positions)` lies at the body-frame origin. -/
theorem section4Positions_centerOfMass :
    (∑ i : Fin 6, section4Masses i • section4Positions i) = 0 := by
  ext k
  fin_cases k <;> simp [section4Masses_def, section4Positions_def, Fin.sum_univ_six]

/-- Every particle position in `section4Positions` lies strictly inside the `1` m spacecraft
sphere. -/
theorem section4Positions_within_radius (i : Fin 6) :
    section4Positions i ⬝ᵥ section4Positions i < 1 := by
  fin_cases i <;>
    simp [section4Positions_def, dotProduct, Fin.sum_univ_three] <;>
    norm_num

/-- Concrete `50` kg, `1` m-radius spacecraft parameters with genuinely asymmetric inertia tensor
from `Dynamics.inertiaTensor`, cross-sectional area `π`, drag coefficient `2.2`, reflectivity
`0.3`, Lochry factor `1.3`, and nonzero center-of-pressure asymmetry offset. -/
noncomputable def section4Spacecraft : SpacecraftParams where
  mass := 50
  refArea := Real.pi
  dragCoeff := 22 / 10
  reflectivity := 3 / 10
  lochryFactor := 13 / 10
  inertia := Dynamics.inertiaTensor section4Masses section4Positions
  cpOffset := ![1 / 100, 2 / 100, 0]

@[simp, grind =] theorem section4Spacecraft_mass : section4Spacecraft.mass = 50 := rfl
@[simp, grind =] theorem section4Spacecraft_refArea : section4Spacecraft.refArea = Real.pi := rfl
@[simp, grind =] theorem section4Spacecraft_dragCoeff : section4Spacecraft.dragCoeff = 22 / 10 :=
  rfl
@[simp, grind =]
theorem section4Spacecraft_reflectivity : section4Spacecraft.reflectivity = 3 / 10 := rfl
@[simp, grind =]
theorem section4Spacecraft_lochryFactor : section4Spacecraft.lochryFactor = 13 / 10 := rfl
@[simp, grind =]
theorem section4Spacecraft_inertia :
    section4Spacecraft.inertia = Dynamics.inertiaTensor section4Masses section4Positions :=
  rfl
@[simp, grind =]
theorem section4Spacecraft_cpOffset : section4Spacecraft.cpOffset = ![1 / 100, 2 / 100, 0] := rfl

/-- Exact diagonal inertia tensor `diag ![47 / 5, 52 / 5, 59 / 5]` of `section4Spacecraft`. -/
theorem section4Spacecraft_inertia_eq :
    section4Spacecraft.inertia = Matrix.diagonal ![47 / 5, 52 / 5, 59 / 5] := by
  rw [section4Spacecraft_inertia]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Dynamics.inertiaTensor_apply, section4Masses_def, section4Positions_def, dotProduct,
      Fin.sum_univ_three, Fin.sum_univ_six] <;>
    norm_num

/-- `section4Spacecraft` has strictly positive, strictly distinct principal moments of inertia
(`0 < 47/5 < 52/5 < 59/5`), hence is genuinely non-isotropic. -/
theorem section4Spacecraft_nonisotropic :
    0 < section4Spacecraft.inertia 0 0 ∧
      section4Spacecraft.inertia 0 0 < section4Spacecraft.inertia 1 1 ∧
      section4Spacecraft.inertia 1 1 < section4Spacecraft.inertia 2 2 ∧
      section4Spacecraft.inertia ≠ section4Spacecraft.inertia 0 0 • 1 := by
  rw [section4Spacecraft_inertia_eq]
  refine ⟨by norm_num, by norm_num, by norm_num, fun h ↦ ?_⟩
  have h11 := congrFun₂ h 1 1
  simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one, Matrix.cons_val_one, Matrix.cons_val_zero] at h11
  norm_num at h11

/-- `section4Spacecraft` satisfies `SpacecraftParams.IsPhysical`. -/
theorem section4Spacecraft_isPhysical : section4Spacecraft.IsPhysical := by
  rw [SpacecraftParams.isPhysical_iff, section4Spacecraft_inertia]
  refine ⟨by norm_num, Real.pi_pos.le, by norm_num, by norm_num, by norm_num,
    Dynamics.isSymm_inertiaTensor _ _,
    Dynamics.inertiaTensor_posSemidef (fun i ↦ (section4Masses_pos i).le) _⟩

/-- `section4Spacecraft` satisfies the Lochry relation `K = 1 + η_E`. -/
theorem section4Spacecraft_hasLochryReflectivity : section4Spacecraft.HasLochryReflectivity := by
  rw [SpacecraftParams.hasLochryReflectivity_iff]
  norm_num

/-- `section4Spacecraft` has a nonzero center-of-pressure offset. -/
theorem section4Spacecraft_cpOffset_ne_zero : section4Spacecraft.cpOffset ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp at h0

/-- Triangular face of a regular octahedron inscribed in the unit sphere (`R = 1`) for octant
signs `(s₀, s₁, s₂) ∈ {±1}³`: edge length `√2`, face area `√3 / 2`, unit outward normal
`(s₀, s₁, s₂) / √3`, centroid `(s₀, s₁, s₂) / 3`, and reflectivity `0.3`. -/
noncomputable def octahedronFacet (s₀ s₁ s₂ : ℝ) : SurfaceFacet where
  area := Real.sqrt 3 / 2
  normal := (Real.sqrt 3)⁻¹ • ![s₀, s₁, s₂]
  pos := (1 / 3 : ℝ) • ![s₀, s₁, s₂]
  reflectivity := 3 / 10

@[simp, grind =]
theorem octahedronFacet_area (s₀ s₁ s₂ : ℝ) :
    (octahedronFacet s₀ s₁ s₂).area = Real.sqrt 3 / 2 :=
  rfl

@[simp, grind =]
theorem octahedronFacet_normal (s₀ s₁ s₂ : ℝ) :
    (octahedronFacet s₀ s₁ s₂).normal = (Real.sqrt 3)⁻¹ • ![s₀, s₁, s₂] :=
  rfl

@[simp, grind =]
theorem octahedronFacet_pos (s₀ s₁ s₂ : ℝ) :
    (octahedronFacet s₀ s₁ s₂).pos = (1 / 3 : ℝ) • ![s₀, s₁, s₂] :=
  rfl

@[simp, grind =]
theorem octahedronFacet_reflectivity (s₀ s₁ s₂ : ℝ) :
    (octahedronFacet s₀ s₁ s₂).reflectivity = 3 / 10 :=
  rfl

/-- Every sign triple `(s₀, s₁, s₂)` with `s_k² = 1` yields a physically admissible `SurfaceFacet`.
-/
theorem octahedronFacet_isPhysical {s₀ s₁ s₂ : ℝ} (h0 : s₀ ^ 2 = 1) (h1 : s₁ ^ 2 = 1)
    (h2 : s₂ ^ 2 = 1) : (octahedronFacet s₀ s₁ s₂).IsPhysical := by
  rw [SurfaceFacet.isPhysical_iff, octahedronFacet_normal, octahedronFacet_area,
    octahedronFacet_reflectivity]
  refine ⟨?_, by positivity, by norm_num, by norm_num⟩
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, Matrix.vec3_dotProduct]
  dsimp only [Matrix.cons_val]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  calc
    (Real.sqrt 3)⁻¹ * ((Real.sqrt 3)⁻¹ * (s₀ * s₀ + s₁ * s₁ + s₂ * s₂))
      = (Real.sqrt 3 ^ 2)⁻¹ * (s₀ ^ 2 + s₁ ^ 2 + s₂ ^ 2) := by ring
    _ = 3⁻¹ * (1 + 1 + 1) := by rw [hsq3, h0, h1, h2]
    _ = 1 := by norm_num

/-- Regular closed octahedron of eight flat facets inscribed in the `1` m spacecraft sphere. -/
noncomputable def section4Octahedron : Fin 8 → SurfaceFacet :=
  ![octahedronFacet 1 1 1,
    octahedronFacet 1 1 (-1),
    octahedronFacet 1 (-1) 1,
    octahedronFacet 1 (-1) (-1),
    octahedronFacet (-1) 1 1,
    octahedronFacet (-1) 1 (-1),
    octahedronFacet (-1) (-1) 1,
    octahedronFacet (-1) (-1) (-1)]

theorem section4Octahedron_def :
    section4Octahedron =
      ![octahedronFacet 1 1 1,
        octahedronFacet 1 1 (-1),
        octahedronFacet 1 (-1) 1,
        octahedronFacet 1 (-1) (-1),
        octahedronFacet (-1) 1 1,
        octahedronFacet (-1) 1 (-1),
        octahedronFacet (-1) (-1) 1,
        octahedronFacet (-1) (-1) (-1)] :=
  rfl

/-- Every face of `section4Octahedron` satisfies `SurfaceFacet.IsPhysical`. -/
theorem section4Octahedron_isPhysical (j : Fin 8) : (section4Octahedron j).IsPhysical := by
  fin_cases j <;>
    exact octahedronFacet_isPhysical (by norm_num) (by norm_num) (by norm_num)

/-- `section4Octahedron` satisfies the closed-polyhedron balance `∑ j, A_j n_j = 0`. -/
theorem section4Octahedron_isClosedPolyhedron :
    SurfaceFacet.IsClosedPolyhedron section4Octahedron := by
  rw [SurfaceFacet.isClosedPolyhedron_iff, section4Octahedron_def]
  ext k
  fin_cases k <;> simp [Fin.sum_univ_eight]

/-- Total surface area of `section4Octahedron` equals `4 * √3`. -/
theorem section4Octahedron_totalArea :
    (∑ j : Fin 8, (section4Octahedron j).area) = 4 * Real.sqrt 3 := by
  rw [section4Octahedron_def]
  simp [Fin.sum_univ_eight]
  ring

/-- Standard Earth/Sun celestial constants in SI units (`m`, `kg`, `s`, `W`). -/
noncomputable def earthCelestialParams : CelestialParams where
  mu := 398600441800000
  earthRadius := 6378137
  speedOfLight := 299792458
  solarPressureOneAU := 1361 / 299792458
  au := 149597870700
  solarIrradiance := 1361

@[simp, grind =] theorem earthCelestialParams_mu : earthCelestialParams.mu = 398600441800000 := rfl
@[simp, grind =]
theorem earthCelestialParams_earthRadius : earthCelestialParams.earthRadius = 6378137 := rfl
@[simp, grind =]
theorem earthCelestialParams_speedOfLight : earthCelestialParams.speedOfLight = 299792458 := rfl
@[simp, grind =]
theorem earthCelestialParams_solarPressureOneAU :
    earthCelestialParams.solarPressureOneAU = 1361 / 299792458 :=
  rfl
@[simp, grind =] theorem earthCelestialParams_au : earthCelestialParams.au = 149597870700 := rfl
@[simp, grind =]
theorem earthCelestialParams_solarIrradiance : earthCelestialParams.solarIrradiance = 1361 := rfl

/-- `earthCelestialParams` satisfies `CelestialParams.IsPhysical`. -/
theorem earthCelestialParams_isPhysical : earthCelestialParams.IsPhysical := by
  rw [CelestialParams.isPhysical_iff]
  norm_num

/-- Standard geomagnetic dipole benchmark parameters (`B₀ = 3.12e-5 T`, `R_E = 6371.2 km`). -/
noncomputable def earthGeomagneticDipole : GeomagneticDipole where
  b0 := 312 / 10000000
  refRadius := 6371200

@[simp, grind =]
theorem earthGeomagneticDipole_b0 : earthGeomagneticDipole.b0 = 312 / 10000000 := rfl
@[simp, grind =]
theorem earthGeomagneticDipole_refRadius : earthGeomagneticDipole.refRadius = 6371200 := rfl

/-- `earthGeomagneticDipole` satisfies `GeomagneticDipole.IsPhysical`. -/
theorem earthGeomagneticDipole_isPhysical : earthGeomagneticDipole.IsPhysical := by
  rw [GeomagneticDipole.isPhysical_iff]
  norm_num

/-- Benchmark reaction wheel parameter (`J_W = 1e-3 kg m²`). -/
noncomputable def section4ReactionWheel : ReactionWheel where
  wheelInertia := 1 / 1000

@[simp, grind =]
theorem section4ReactionWheel_wheelInertia : section4ReactionWheel.wheelInertia = 1 / 1000 := rfl

/-- `section4ReactionWheel` satisfies `ReactionWheel.IsPhysical`. -/
theorem section4ReactionWheel_isPhysical : section4ReactionWheel.IsPhysical := by
  rw [ReactionWheel.isPhysical_iff]
  norm_num

/-- Sample sunlit equatorial Earth surface element of area `1 km²`. -/
noncomputable def sampleEarthAlbedoElement : EarthAlbedoElement where
  projectedArea := 1000000
  zenithCos := 1 / 2
  viewCos := 1 / 2
  latitude := 0
  lit := 1
  dir := ![0, 0, 1]

@[simp, grind =]
theorem sampleEarthAlbedoElement_projectedArea :
    sampleEarthAlbedoElement.projectedArea = 1000000 := rfl
@[simp, grind =]
theorem sampleEarthAlbedoElement_zenithCos : sampleEarthAlbedoElement.zenithCos = 1 / 2 := rfl
@[simp, grind =]
theorem sampleEarthAlbedoElement_viewCos : sampleEarthAlbedoElement.viewCos = 1 / 2 := rfl
@[simp, grind =]
theorem sampleEarthAlbedoElement_latitude : sampleEarthAlbedoElement.latitude = 0 := rfl
@[simp, grind =]
theorem sampleEarthAlbedoElement_lit : sampleEarthAlbedoElement.lit = 1 := rfl
@[simp, grind =]
theorem sampleEarthAlbedoElement_dir : sampleEarthAlbedoElement.dir = ![0, 0, 1] := rfl

/-- `sampleEarthAlbedoElement` satisfies `EarthAlbedoElement.IsPhysical`. -/
theorem sampleEarthAlbedoElement_isPhysical : sampleEarthAlbedoElement.IsPhysical := by
  rw [EarthAlbedoElement.isPhysical_iff]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr rfl,
    fun _ ↦ by norm_num, ?_⟩
  simp [dotProduct, Fin.sum_univ_three]

/-- Zonal Earth Bond albedo and infrared emissivity coefficients modeled after Knocke–Ries–Tapley
(1988) with nonzero degree-zero, degree-one, and degree-two harmonics. -/
noncomputable def knockeAlbedoCoeffs : AlbedoZonalCoeffs where
  a0 := 34 / 100
  a1 := 1 / 10
  a2 := 29 / 100
  e0 := 68 / 100
  e1 := -(7 / 100)
  e2 := -(18 / 100)

@[simp, grind =] theorem knockeAlbedoCoeffs_a0 : knockeAlbedoCoeffs.a0 = 34 / 100 := rfl
@[simp, grind =] theorem knockeAlbedoCoeffs_a1 : knockeAlbedoCoeffs.a1 = 1 / 10 := rfl
@[simp, grind =] theorem knockeAlbedoCoeffs_a2 : knockeAlbedoCoeffs.a2 = 29 / 100 := rfl
@[simp, grind =] theorem knockeAlbedoCoeffs_e0 : knockeAlbedoCoeffs.e0 = 68 / 100 := rfl
@[simp, grind =] theorem knockeAlbedoCoeffs_e1 : knockeAlbedoCoeffs.e1 = -(7 / 100) := rfl
@[simp, grind =] theorem knockeAlbedoCoeffs_e2 : knockeAlbedoCoeffs.e2 = -(18 / 100) := rfl

/-- `knockeAlbedoCoeffs` satisfies `AlbedoZonalCoeffs.IsPhysical` at every latitude `φ : ℝ`. -/
theorem knockeAlbedoCoeffs_isPhysical : knockeAlbedoCoeffs.IsPhysical := by
  rw [AlbedoZonalCoeffs.isPhysical_iff]
  intro φ
  have h1 : -1 ≤ Real.sin φ := Real.neg_one_le_sin φ
  have h2 : Real.sin φ ≤ 1 := Real.sin_le_one φ
  have hs : Real.sin φ ^ 2 ≤ 1 := Real.sin_sq_le_one φ
  have hsq : 0 ≤ (Real.sin φ + 10 / 87) ^ 2 := sq_nonneg _
  simp only [AlbedoZonalCoeffs.albedo_eq, AlbedoZonalCoeffs.emissivity_eq, knockeAlbedoCoeffs_a0,
    knockeAlbedoCoeffs_a1, knockeAlbedoCoeffs_a2, knockeAlbedoCoeffs_e0, knockeAlbedoCoeffs_e1,
    knockeAlbedoCoeffs_e2]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

end Papers.arxiv_2604_21024
