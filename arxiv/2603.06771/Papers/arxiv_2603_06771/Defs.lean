module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo D. Viñambres, Miguel Yermo, Silvia R.
   Alcaraz, Oscar G. Lorenzo, Francisco F. Rivera, José C. Cabaleiro, "Efficient Neighbourhood
   Search in 3D Point Clouds Through Space-Filling Curves and Linear Octrees", arXiv:2603.06771,
   https://arxiv.org/abs/2603.06771. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.BoxIntegral.Box.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for 3D Point-Cloud Neighbourhood Search and Space-Filling Curves

This module defines the foundational mathematical objects from `arXiv:2603.06771`
("Efficient Neighbourhood Search in 3D Point Clouds Through Space-Filling Curves and Linear
Octrees", `main.tex`):

- **Section 3.2 (Definition 1, `main.tex:356-365`)**: The four fixed-radius search kernels
  (`Sphere`, `Circle`, `Cube`, `Square`) over 3D point clouds in `EuclideanSpace ℝ (Fin 3)`.
- **Section 3.3 (`main.tex:391-400`)**: Axis-aligned octant boxes (`BoxIntegral.Box (Fin 3)`),
  coordinate-wise clamping `clampToBox`, octant-to-point Euclidean distance `boxDist`, and
  dyadic octant subdivision `subOctant`.
- **Section 4 (`main.tex:429-453`, Definition 2)**: The discrete 3D grid `Grid3D l` ($S_l =
  [0, 2^l)^3$), bounding-box discretisation `discretizePoint`, recursive space-filling curves
  (`IsRecursiveSFC`), and continuous/closed space-filling curves (`IsContinuousSFC`).
* Supporting 3D Euclidean norm helper `norm_sq_three` shared across geometry and witness modules.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2603_06771

/-! ### 1. Orthogonal xy-projection and 3D Search Kernels (Section 3.2, Definition 1) -/

/-- Orthogonal projection of a 3D Euclidean vector onto the `xy`-plane, sending
`(x, y, z)` to `(x, y, 0)`. Used to express the 2D cylindrical (`Circle`) and prismatic
(`Square`) search kernels of Section 3.2 (`main.tex:360,362`). -/
def xyProj (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![v 0, v 1, 0]

@[simp]
theorem xyProj_apply_zero (v : EuclideanSpace ℝ (Fin 3)) : xyProj v 0 = v 0 := by rfl

@[simp]
theorem xyProj_apply_one (v : EuclideanSpace ℝ (Fin 3)) : xyProj v 1 = v 1 := by rfl

@[simp]
theorem xyProj_apply_two (v : EuclideanSpace ℝ (Fin 3)) : xyProj v 2 = 0 := by rfl

/-- Coordinatewise characterization of `xyProj`. -/
theorem xyProj_apply (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    xyProj v i = if i = 2 then 0 else v i := by
  fin_cases i <;> rfl

/-- Squared Euclidean norm of `xyProj v` equals `(v 0)^2 + (v 1)^2`. -/
theorem norm_xyProj_sq (v : EuclideanSpace ℝ (Fin 3)) :
    ‖xyProj v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [xyProj_apply_zero, xyProj_apply_one, xyProj_apply_two, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero]

/-- Squared Euclidean norm in 3D equals `(v 0)^2 + (v 1)^2 + (v 2)^2`. -/
theorem norm_sq_three (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

/-- Euclidean norm of `xyProj v` is at most `‖v‖`. -/
theorem norm_xyProj_le (v : EuclideanSpace ℝ (Fin 3)) : ‖xyProj v‖ ≤ ‖v‖ := by
  have hsq : ‖xyProj v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [norm_xyProj_sq, norm_sq_three]
    nlinarith [sq_nonneg (v 2)]
  nlinarith [norm_nonneg (xyProj v), norm_nonneg v]

/-- Coordinatewise characterization of the `L∞` norm on `Fin 3 → ℝ`. -/
theorem norm_ofLp_lt_iff {v : EuclideanSpace ℝ (Fin 3)} {r : ℝ} :
    ‖WithLp.ofLp v‖ < r ↔ 0 < r ∧ ∀ i : Fin 3, |v i| < r := by
  constructor
  · intro h
    have hr : 0 < r := lt_of_le_of_lt (norm_nonneg _) h
    refine ⟨hr, fun i ↦ lt_of_le_of_lt ?_ h⟩
    exact norm_le_pi_norm (WithLp.ofLp v) i
  · rintro ⟨hr, hi⟩
    rw [pi_norm_lt_iff hr]
    intro i
    exact hi i

/-- The `L∞` norm of `v` is at most its Euclidean `L₂` norm `‖v‖`. -/
theorem norm_ofLp_le_norm (v : EuclideanSpace ℝ (Fin 3)) :
    ‖WithLp.ofLp v‖ ≤ ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg v)]
  intro i
  rw [Real.norm_eq_abs]
  have hsq : |v i| ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [sq_abs, EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i)
  nlinarith [abs_nonneg (v i), norm_nonneg v]

/-- The `L∞` norm of `xyProj v` is at most the `L∞` norm of `v`. -/
theorem norm_ofLp_xyProj_le (v : EuclideanSpace ℝ (Fin 3)) :
    ‖WithLp.ofLp (xyProj v)‖ ≤ ‖WithLp.ofLp v‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg (WithLp.ofLp v))]
  intro i
  fin_cases i
  · exact norm_le_pi_norm (WithLp.ofLp v) 0
  · exact norm_le_pi_norm (WithLp.ofLp v) 1
  · change ‖xyProj v 2‖ ≤ ‖WithLp.ofLp v‖
    rw [xyProj_apply_two, norm_zero]
    exact norm_nonneg _

/-- `xyProj` preserves the zero vector. -/
@[simp]
theorem xyProj_zero : xyProj 0 = 0 := by
  ext i
  fin_cases i <;> simp [xyProj_apply_zero, xyProj_apply_one, xyProj_apply_two]

/-- The four fixed-radius neighbourhood kernel geometries of Section 3.2
(Definition 1, `main.tex:356-365`). -/
inductive KernelKind : Type
  | sphere
  | circle
  | cube
  | square
  deriving DecidableEq, Repr

/-- Membership predicate defining whether point `p` lies in the fixed-radius search kernel
of geometry `k`, centre `c`, and radius `r` (`main.tex:356-365`). -/
def kernelPredicate (k : KernelKind) (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) : Prop :=
  match k with
  | .sphere => ‖p - c‖ < r
  | .circle => ‖xyProj (p - c)‖ < r
  | .cube => ‖WithLp.ofLp (p - c)‖ < r
  | .square => ‖WithLp.ofLp (xyProj (p - c))‖ < r

@[simp]
theorem kernelPredicate_sphere (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) :
    kernelPredicate .sphere c r p ↔ ‖p - c‖ < r := by rfl

@[simp]
theorem kernelPredicate_circle (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) :
    kernelPredicate .circle c r p ↔ ‖xyProj (p - c)‖ < r := by rfl

@[simp]
theorem kernelPredicate_cube (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) :
    kernelPredicate .cube c r p ↔ ‖WithLp.ofLp (p - c)‖ < r := by rfl

@[simp]
theorem kernelPredicate_square (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) :
    kernelPredicate .square c r p ↔ ‖WithLp.ofLp (xyProj (p - c))‖ < r := by rfl

/-- Ambient 3D geometric region `{p | kernelPredicate k c r p}` of a search kernel. -/
def kernelRegion (k : KernelKind) (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | kernelPredicate k c r p}

/-- Membership characterization for `kernelRegion`. -/
theorem mem_kernelRegion_iff {k : KernelKind} {c p : EuclideanSpace ℝ (Fin 3)} {r : ℝ} :
    p ∈ kernelRegion k c r ↔ kernelPredicate k c r p := by rfl

/-- Fixed-radius search kernel map `𝒩 : (P, ℝ³, ℝ) → 𝒫(P)` of Section 3.2
(Definition 1, `main.tex:356-365`), filtering a finite point cloud `P` by `kernelPredicate`. -/
noncomputable def searchKernel (k : KernelKind) (P : Finset (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) : Finset (EuclideanSpace ℝ (Fin 3)) :=
  let _ : DecidablePred (kernelPredicate k c r) := Classical.decPred _
  P.filter (kernelPredicate k c r)

/-- Sphere search kernel `𝒩_Sphere(P, c, r)` (`main.tex:359`). -/
noncomputable abbrev sphereKernel (P : Finset (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) : Finset (EuclideanSpace ℝ (Fin 3)) :=
  searchKernel .sphere P c r

/-- Circle (vertical cylinder) search kernel `𝒩_Circle(P, c, r)` (`main.tex:360`). -/
noncomputable abbrev circleKernel (P : Finset (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) : Finset (EuclideanSpace ℝ (Fin 3)) :=
  searchKernel .circle P c r

/-- Cube (`L∞` ball) search kernel `𝒩_Cube(P, c, r)` (`main.tex:361`). -/
noncomputable abbrev cubeKernel (P : Finset (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) : Finset (EuclideanSpace ℝ (Fin 3)) :=
  searchKernel .cube P c r

/-- Square (vertical prism) search kernel `𝒩_Square(P, c, r)` (`main.tex:362`). -/
noncomputable abbrev squareKernel (P : Finset (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) : Finset (EuclideanSpace ℝ (Fin 3)) :=
  searchKernel .square P c r

/-- Membership characterization for `searchKernel`. -/
theorem mem_searchKernel_iff {k : KernelKind} {P : Finset (EuclideanSpace ℝ (Fin 3))}
    {c p : EuclideanSpace ℝ (Fin 3)} {r : ℝ} :
    p ∈ searchKernel k P c r ↔ p ∈ P ∧ kernelPredicate k c r p := by
  classical
  simp [searchKernel]

/-- Every search kernel returns a subset of the input point cloud. -/
theorem searchKernel_subset (k : KernelKind) (P : Finset (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    searchKernel k P c r ⊆ P := by
  intro p hp
  exact (mem_searchKernel_iff.mp hp).1

/-- Search kernels are empty for any nonpositive radius `r ≤ 0`. -/
theorem searchKernel_eq_empty_of_nonpos (k : KernelKind) (P : Finset (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : r ≤ 0) :
    searchKernel k P c r = ∅ := by
  ext p
  simp only [mem_searchKernel_iff, Finset.notMem_empty, iff_false, not_and]
  intro _
  cases k with
  | sphere => exact not_lt.mpr (le_trans hr (norm_nonneg _))
  | circle => exact not_lt.mpr (le_trans hr (norm_nonneg _))
  | cube => exact not_lt.mpr (le_trans hr (norm_nonneg _))
  | square => exact not_lt.mpr (le_trans hr (norm_nonneg _))

/-- Search kernels are monotone with respect to the search radius `r`. -/
@[gcongr]
theorem searchKernel_mono_radius (k : KernelKind) (P : Finset (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3)) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    searchKernel k P c r₁ ⊆ searchKernel k P c r₂ := by
  intro p hp
  rw [mem_searchKernel_iff] at hp ⊢
  refine ⟨hp.1, ?_⟩
  cases k with
  | sphere => exact lt_of_lt_of_le hp.2 hr
  | circle => exact lt_of_lt_of_le hp.2 hr
  | cube => exact lt_of_lt_of_le hp.2 hr
  | square => exact lt_of_lt_of_le hp.2 hr

/-- Geometric inclusion `𝒩_Sphere ⊆ 𝒩_Circle`. -/
theorem sphereKernel_subset_circleKernel (P : Finset (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    sphereKernel P c r ⊆ circleKernel P c r := by
  intro p hp
  rw [mem_searchKernel_iff] at hp ⊢
  exact ⟨hp.1, lt_of_le_of_lt (norm_xyProj_le (p - c)) hp.2⟩

/-- Geometric inclusion `𝒩_Sphere ⊆ 𝒩_Cube`. -/
theorem sphereKernel_subset_cubeKernel (P : Finset (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    sphereKernel P c r ⊆ cubeKernel P c r := by
  intro p hp
  rw [mem_searchKernel_iff] at hp ⊢
  exact ⟨hp.1, lt_of_le_of_lt (norm_ofLp_le_norm (p - c)) hp.2⟩

/-- Geometric inclusion `𝒩_Circle ⊆ 𝒩_Square`. -/
theorem circleKernel_subset_squareKernel (P : Finset (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    circleKernel P c r ⊆ squareKernel P c r := by
  intro p hp
  rw [mem_searchKernel_iff] at hp ⊢
  exact ⟨hp.1, lt_of_le_of_lt (norm_ofLp_le_norm (xyProj (p - c))) hp.2⟩

/-- Geometric inclusion `𝒩_Cube ⊆ 𝒩_Square`. -/
theorem cubeKernel_subset_squareKernel (P : Finset (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    cubeKernel P c r ⊆ squareKernel P c r := by
  intro p hp
  rw [mem_searchKernel_iff] at hp ⊢
  exact ⟨hp.1, lt_of_le_of_lt (norm_ofLp_xyProj_le (p - c)) hp.2⟩

/-! ### 2. Axis-Aligned Octant Boxes, Clamping, and Subdivision (Sections 3.1, 3.3, 4) -/

/-- Closed axis-aligned 3D octant `[x_m, x_M] × [y_m, y_M] × [z_m, z_M]` in `ℝ³`. -/
def closedBox (B : BoxIntegral.Box (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ∀ i : Fin 3, B.lower i ≤ p i ∧ p i ≤ B.upper i}

/-- Half-open axis-aligned 3D bounding box `[x_m, x_M) × [y_m, y_M) × [z_m, z_M)` in `ℝ³`
(`main.tex:429`). -/
def halfOpenBox (B : BoxIntegral.Box (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ∀ i : Fin 3, B.lower i ≤ p i ∧ p i < B.upper i}

/-- Open axis-aligned 3D octant `(x_m, x_M) × (y_m, y_M) × (z_m, z_M)` in `ℝ³`
(`main.tex:391`). -/
def openBox (B : BoxIntegral.Box (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ∀ i : Fin 3, B.lower i < p i ∧ p i < B.upper i}

/-- Membership characterization for `closedBox`. -/
theorem mem_closedBox_iff {B : BoxIntegral.Box (Fin 3)} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ closedBox B ↔ ∀ i : Fin 3, B.lower i ≤ p i ∧ p i ≤ B.upper i := by rfl

/-- Membership characterization for `halfOpenBox`. -/
theorem mem_halfOpenBox_iff {B : BoxIntegral.Box (Fin 3)} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ halfOpenBox B ↔ ∀ i : Fin 3, B.lower i ≤ p i ∧ p i < B.upper i := by rfl

/-- Membership characterization for `openBox`. -/
theorem mem_openBox_iff {B : BoxIntegral.Box (Fin 3)} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ openBox B ↔ ∀ i : Fin 3, B.lower i < p i ∧ p i < B.upper i := by rfl

/-- The lower corner of `B` belongs to `halfOpenBox B`. -/
theorem lower_mem_halfOpenBox (B : BoxIntegral.Box (Fin 3)) :
    WithLp.toLp 2 B.lower ∈ halfOpenBox B :=
  fun i ↦ ⟨le_rfl, B.lower_lt_upper i⟩

/-- Inclusion `openBox B ⊆ halfOpenBox B`. -/
theorem openBox_subset_halfOpenBox (B : BoxIntegral.Box (Fin 3)) :
    openBox B ⊆ halfOpenBox B :=
  fun _ hp i ↦ ⟨le_of_lt (hp i).1, (hp i).2⟩

/-- Inclusion `halfOpenBox B ⊆ closedBox B`. -/
theorem halfOpenBox_subset_closedBox (B : BoxIntegral.Box (Fin 3)) :
    halfOpenBox B ⊆ closedBox B :=
  fun _ hp i ↦ ⟨(hp i).1, le_of_lt (hp i).2⟩

/-- Coordinate-wise clamping `γ(p, B)` of a point `p ∈ ℝ³` to the closed octant `B`
(`main.tex:391-398`): `γ_i = min(max(p_i, lower_i), upper_i)`. -/
def clampToBox (B : BoxIntegral.Box (Fin 3)) (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i ↦ min (max (p i) (B.lower i)) (B.upper i))

@[simp]
theorem clampToBox_apply (B : BoxIntegral.Box (Fin 3)) (p : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) :
    clampToBox B p i = min (max (p i) (B.lower i)) (B.upper i) := by rfl

/-- Euclidean distance `d = ‖p - γ‖₂` from a point `p` to an octant `B` (`main.tex:400`). -/
noncomputable def boxDist (B : BoxIntegral.Box (Fin 3)) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖p - clampToBox B p‖

/-- Squared Euclidean distance `‖p - γ‖₂²` from `p` to `B`, used as the priority-queue key
for octants in best-first kNN search (`main.tex:381,400`). -/
noncomputable def boxSqDist (B : BoxIntegral.Box (Fin 3)) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  boxDist B p ^ 2

/-- Norm formula for `boxDist`: `boxDist B p = ‖p - clampToBox B p‖`. -/
theorem boxDist_eq_norm (B : BoxIntegral.Box (Fin 3)) (p : EuclideanSpace ℝ (Fin 3)) :
    boxDist B p = ‖p - clampToBox B p‖ := by rfl

/-- Squaring relation `boxSqDist B p = boxDist B p ^ 2`. -/
theorem boxSqDist_eq_sq (B : BoxIntegral.Box (Fin 3)) (p : EuclideanSpace ℝ (Fin 3)) :
    boxSqDist B p = boxDist B p ^ 2 := by rfl

/-- Nonnegativity of `boxDist`. -/
theorem boxDist_nonneg (B : BoxIntegral.Box (Fin 3)) (p : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ boxDist B p :=
  norm_nonneg _

/-- Nonnegativity of `boxSqDist`. -/
theorem boxSqDist_nonneg (B : BoxIntegral.Box (Fin 3)) (p : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ boxSqDist B p :=
  sq_nonneg _

/-- Squared octant distance equals the sum of squared coordinate clamping gaps. -/
theorem boxSqDist_eq_sum (B : BoxIntegral.Box (Fin 3)) (p : EuclideanSpace ℝ (Fin 3)) :
    boxSqDist B p = ∑ i : Fin 3, (p i - clampToBox B p i) ^ 2 := by
  simp only [boxSqDist, boxDist, EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply]

/-- Midpoint coordinate `(lower_i + upper_i) / 2` used to bisect an octant (`main.tex:328`). -/
noncomputable def octantMidpoint (B : BoxIntegral.Box (Fin 3)) (i : Fin 3) : ℝ :=
  (B.lower i + B.upper i) / 2

/-- Extract the binary octant bit (`0` for lower half, `1` for upper half) along coordinate `j`
from an octant index `oct : Fin 8` using MSB-first `(x, y, z)` bit order (`main.tex:505-507`). -/
def octCoordBit (oct : Fin 8) (j : Fin 3) : ℕ :=
  match j with
  | ⟨0, _⟩ => oct.val / 4
  | ⟨1, _⟩ => (oct.val / 2) % 2
  | ⟨2, _⟩ => oct.val % 2

/-- Every octant coordinate bit is strictly less than `2`. -/
theorem octCoordBit_lt_two (oct : Fin 8) (j : Fin 3) : octCoordBit oct j < 2 := by
  fin_cases j <;> simp [octCoordBit] <;> omega

/-- Reconstruct an octant index `Fin 8` from its three coordinate bits `(bx, by, bz)`. -/
def octOfBits (b : Fin 3 → Fin 2) : Fin 8 :=
  ⟨4 * (b 0).val + 2 * (b 1).val + (b 2).val, by
    have h0 := (b 0).isLt
    have h1 := (b 1).isLt
    have h2 := (b 2).isLt
    omega⟩

/-- Left inverse: extracting coordinate bits from `octOfBits b` recovers `b`. -/
theorem octCoordBit_octOfBits (b : Fin 3 → Fin 2) (j : Fin 3) :
    octCoordBit (octOfBits b) j = (b j).val := by
  have h0 := (b 0).isLt
  have h1 := (b 1).isLt
  have h2 := (b 2).isLt
  fin_cases j <;> simp [octCoordBit, octOfBits] <;> omega

/-- Right inverse: rebuilding an octant index from its three coordinate bits recovers `oct`. -/
theorem octOfBits_octCoordBit (oct : Fin 8) :
    octOfBits (fun j ↦ ⟨octCoordBit oct j, octCoordBit_lt_two oct j⟩) = oct := by
  ext
  simp [octOfBits, octCoordBit]
  omega

/-- Bijection between octant indices `Fin 8` and binary triples `Fin 3 → Fin 2`. -/
def octBitsEquiv : Fin 8 ≃ (Fin 3 → Fin 2) where
  toFun oct j := ⟨octCoordBit oct j, octCoordBit_lt_two oct j⟩
  invFun := octOfBits
  left_inv := octOfBits_octCoordBit
  right_inv b := by
    funext j
    ext
    exact octCoordBit_octOfBits b j

/-- Sub-octant of `B` indexed by `oct : Fin 8`, obtained by halving each side of `B`
(`main.tex:328`). -/
noncomputable def subOctant (B : BoxIntegral.Box (Fin 3)) (oct : Fin 8) :
    BoxIntegral.Box (Fin 3) where
  lower i := if octCoordBit oct i = 0 then B.lower i else octantMidpoint B i
  upper i := if octCoordBit oct i = 0 then octantMidpoint B i else B.upper i
  lower_lt_upper i := by
    have hlt := B.lower_lt_upper i
    split_ifs <;> simp only [octantMidpoint] <;> linarith

/-- Lower coordinate of `subOctant B oct` along axis `i`. -/
theorem subOctant_lower (B : BoxIntegral.Box (Fin 3)) (oct : Fin 8) (i : Fin 3) :
    (subOctant B oct).lower i =
      if octCoordBit oct i = 0 then B.lower i else (B.lower i + B.upper i) / 2 := by rfl

/-- Upper coordinate of `subOctant B oct` along axis `i`. -/
theorem subOctant_upper (B : BoxIntegral.Box (Fin 3)) (oct : Fin 8) (i : Fin 3) :
    (subOctant B oct).upper i =
      if octCoordBit oct i = 0 then (B.lower i + B.upper i) / 2 else B.upper i := by rfl

/-- Every sub-octant's side length is half the parent box's side length. -/
theorem subOctant_width (B : BoxIntegral.Box (Fin 3)) (oct : Fin 8) (i : Fin 3) :
    (subOctant B oct).upper i - (subOctant B oct).lower i = (B.upper i - B.lower i) / 2 := by
  simp only [subOctant, octantMidpoint]
  split_ifs <;> ring

/-- Every closed sub-octant is contained in the parent closed box. -/
theorem closedBox_subOctant_subset (B : BoxIntegral.Box (Fin 3)) (oct : Fin 8) :
    closedBox (subOctant B oct) ⊆ closedBox B := by
  intro p hp i
  have hpi := hp i
  have hlt := B.lower_lt_upper i
  simp only [subOctant, octantMidpoint] at hpi
  split_ifs at hpi <;> constructor <;> linarith

/-- Every half-open sub-octant is contained in the parent half-open box. -/
theorem halfOpenBox_subOctant_subset (B : BoxIntegral.Box (Fin 3)) (oct : Fin 8) :
    halfOpenBox (subOctant B oct) ⊆ halfOpenBox B := by
  intro p hp i
  have hpi := hp i
  have hlt := B.lower_lt_upper i
  simp only [subOctant, octantMidpoint] at hpi
  split_ifs at hpi <;> constructor <;> linarith

/-- Distinct half-open sub-octants of `B` are pairwise disjoint. -/
theorem halfOpenBox_subOctant_disjoint (B : BoxIntegral.Box (Fin 3)) {o₁ o₂ : Fin 8}
    (hne : o₁ ≠ o₂) :
    Disjoint (halfOpenBox (subOctant B o₁)) (halfOpenBox (subOctant B o₂)) := by
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  apply hne
  apply octBitsEquiv.injective
  funext i
  ext
  change octCoordBit o₁ i = octCoordBit o₂ i
  have h1 := hp₁ i
  have h2 := hp₂ i
  have hb1 := octCoordBit_lt_two o₁ i
  have hb2 := octCoordBit_lt_two o₂ i
  simp only [subOctant, octantMidpoint] at h1 h2
  split_ifs at h1 h2 with c1 c2
  · omega
  · linarith
  · linarith
  · omega

/-- The eight half-open sub-octants partition `halfOpenBox B`. -/
theorem iUnion_halfOpenBox_subOctant (B : BoxIntegral.Box (Fin 3)) :
    (⋃ oct : Fin 8, halfOpenBox (subOctant B oct)) = halfOpenBox B := by
  ext p
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨oct, hp⟩
    exact halfOpenBox_subOctant_subset B oct hp
  · intro hp
    classical
    let b : Fin 3 → Fin 2 := fun i ↦ if p i < octantMidpoint B i then 0 else 1
    refine ⟨octOfBits b, fun i ↦ ?_⟩
    have hpi := hp i
    simp only [subOctant, octCoordBit_octOfBits]
    by_cases hlt : p i < octantMidpoint B i
    · have hb : (b i).val = 0 := by simp [b, hlt]
      simp only [hb, ↓reduceIte]
      exact ⟨hpi.1, hlt⟩
    · have hb : (b i).val = 1 := by simp [b, hlt]
      simp only [hb, one_ne_zero, ↓reduceIte]
      exact ⟨le_of_not_gt hlt, hpi.2⟩

/-! ### 3. Discrete 3D Grid, Discretisation, and Space-Filling Curves (Section 4, Def. 2) -/

/-- Discrete 3D grid `S_l = [0, 2^l)^3 ⊂ ℕ³` at subdivision level `l` (`main.tex:429`). -/
abbrev Grid3D (l : ℕ) : Type := Fin 3 → Fin (2 ^ l)

/-- Cardinality `|S_l| = 2^(3l)` of the level-`l` discrete 3D grid (`main.tex:429`). -/
theorem card_grid3D (l : ℕ) : Fintype.card (Grid3D l) = 2 ^ (3 * l) := by
  simp only [Grid3D, Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  rw [← pow_mul, Nat.mul_comm]

/-- Embed a level-`l` grid cell `q ∈ S_l` into octant `oct : Fin 8` of the level-`l + 1`
grid `S_{l+1}`. -/
def octantEmbed {l : ℕ} (oct : Fin 8) (q : Grid3D l) : Grid3D (l + 1) :=
  fun j ↦ ⟨octCoordBit oct j * 2 ^ l + (q j).val, by
    have hb : octCoordBit oct j ≤ 1 := Nat.lt_succ_iff.mp (octCoordBit_lt_two oct j)
    have hmul : octCoordBit oct j * 2 ^ l ≤ 1 * 2 ^ l := Nat.mul_le_mul_right (2 ^ l) hb
    have hq := (q j).isLt
    rw [pow_succ]
    omega⟩

/-- Top octant index of a level-`l + 1` grid cell `p ∈ S_{l+1}`. -/
def gridTopOctant {l : ℕ} (p : Grid3D (l + 1)) : Fin 8 :=
  octOfBits (fun j ↦ ⟨(p j).val / 2 ^ l, by
    have hp : (p j).val < 2 ^ l * 2 := by simpa [pow_succ] using (p j).isLt
    exact Nat.div_lt_of_lt_mul (by linarith)⟩)

/-- Local level-`l` grid coordinates of `p ∈ S_{l+1}` within its top octant. -/
def gridLocalCell {l : ℕ} (p : Grid3D (l + 1)) : Grid3D l :=
  fun j ↦ ⟨(p j).val % 2 ^ l, Nat.mod_lt _ (pow_pos (by decide) l)⟩

/-- Bijection `Fin 8 × Grid3D l ≃ Grid3D (l + 1)` decomposing `S_{l+1}` into eight copies of
`S_l`. -/
def octantEmbedEquiv (l : ℕ) : Fin 8 × Grid3D l ≃ Grid3D (l + 1) where
  toFun x := octantEmbed x.1 x.2
  invFun p := (gridTopOctant p, gridLocalCell p)
  left_inv := by
    rintro ⟨oct, q⟩
    ext
    · change (gridTopOctant (octantEmbed oct q)).val = oct.val
      have h1 : gridTopOctant (octantEmbed oct q) = oct := by
        apply octBitsEquiv.injective
        funext j
        ext
        change octCoordBit (gridTopOctant (octantEmbed oct q)) j = octCoordBit oct j
        simp only [gridTopOctant, octCoordBit_octOfBits, octantEmbed]
        have hpos : 0 < 2 ^ l := pow_pos (by decide) l
        have hq := (q j).isLt
        rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hq, Nat.add_zero]
      rw [h1]
    · rename_i j
      change (octCoordBit oct j * 2 ^ l + (q j).val) % 2 ^ l = (q j).val
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (q j).isLt]
  right_inv p := by
    funext j
    ext
    simp only [octantEmbed, gridTopOctant, octCoordBit_octOfBits, gridLocalCell]
    exact Nat.div_add_mod' (p j).val (2 ^ l)

/-- Discretise a continuous point `p ∈ halfOpenBox B` into a level-`l` grid cell in `S_l` by
translating, scaling to `[0, 2^l)^3`, and taking the coordinate-wise floor (`main.tex:431-436`). -/
noncomputable def discretizePoint (B : BoxIntegral.Box (Fin 3)) (l : ℕ)
    (p : EuclideanSpace ℝ (Fin 3)) (hp : p ∈ halfOpenBox B) : Grid3D l :=
  fun i ↦
    ⟨Nat.floor ((2 ^ l : ℝ) * (p i - B.lower i) / (B.upper i - B.lower i)), by
      have hlt : 0 < B.upper i - B.lower i := sub_pos.mpr (B.lower_lt_upper i)
      have hpi := hp i
      have hfrac : (p i - B.lower i) / (B.upper i - B.lower i) < 1 :=
        (div_lt_one hlt).mpr (sub_lt_sub_right hpi.2 (B.lower i))
      have hbound : (2 ^ l : ℝ) * (p i - B.lower i) / (B.upper i - B.lower i) < (2 ^ l : ℕ) := by
        rw [mul_div_assoc]
        have h2 : (0 : ℝ) < (2 ^ l : ℝ) := by positivity
        simpa [Nat.cast_pow, Nat.cast_ofNat] using mul_lt_mul_of_pos_left hfrac h2
      exact (Nat.floor_lt (by
        have hnum : 0 ≤ p i - B.lower i := sub_nonneg.mpr hpi.1
        positivity)).mpr hbound⟩

/-- Coordinate value of `discretizePoint B l p hp` along axis `i` (`main.tex:431-436`). -/
theorem discretizePoint_apply_val (B : BoxIntegral.Box (Fin 3)) (l : ℕ)
    (p : EuclideanSpace ℝ (Fin 3)) (hp : p ∈ halfOpenBox B) (i : Fin 3) :
    (discretizePoint B l p hp i).val =
      Nat.floor ((2 ^ l : ℝ) * (p i - B.lower i) / (B.upper i - B.lower i)) := by rfl

/-- Discretisation maps the lower corner `(x_m, y_m, z_m)` of `B` to `(0, 0, 0)`
(`main.tex:434-436`). -/
theorem discretizePoint_lower_corner (B : BoxIntegral.Box (Fin 3)) (l : ℕ) :
    discretizePoint B l (WithLp.toLp 2 B.lower) (lower_mem_halfOpenBox B) =
      fun _ ↦ ⟨0, pow_pos (by decide) l⟩ := by
  funext i
  ext
  simp [discretizePoint]

/-- Discretising a point in `subOctant B oct` at level `l + 1` equals embedding its
level-`l` discretisation into octant `oct` of `S_{l+1}`. -/
theorem discretizePoint_subOctant (B : BoxIntegral.Box (Fin 3)) (l : ℕ) (oct : Fin 8)
    (p : EuclideanSpace ℝ (Fin 3)) (hp : p ∈ halfOpenBox (subOctant B oct)) :
    discretizePoint B (l + 1) p (halfOpenBox_subOctant_subset B oct hp) =
      octantEmbed oct (discretizePoint (subOctant B oct) l p hp) := by
  funext i
  ext
  simp only [discretizePoint, octantEmbed]
  have hW : 0 < B.upper i - B.lower i := sub_pos.mpr (B.lower_lt_upper i)
  have hpi := hp i
  have hbit := octCoordBit_lt_two oct i
  have hsubW := subOctant_width B oct i
  have hsubPos : 0 < (subOctant B oct).upper i - (subOctant B oct).lower i :=
    sub_pos.mpr ((subOctant B oct).lower_lt_upper i)
  have hnonneg : 0 ≤ (2 ^ l : ℝ) * (p i - (subOctant B oct).lower i) /
      ((subOctant B oct).upper i - (subOctant B oct).lower i) := by
    have h0 : 0 ≤ p i - (subOctant B oct).lower i := sub_nonneg.mpr hpi.1
    positivity
  have h01 : octCoordBit oct i = 0 ∨ octCoordBit oct i = 1 := by omega
  rcases h01 with h0 | h1
  · have hlow : (subOctant B oct).lower i = B.lower i := by simp [subOctant, h0]
    have heq : (2 ^ (l + 1) : ℝ) * (p i - B.lower i) / (B.upper i - B.lower i) =
        (2 ^ l : ℝ) * (p i - (subOctant B oct).lower i) /
          ((subOctant B oct).upper i - (subOctant B oct).lower i) := by
      rw [hsubW, hlow, pow_succ]
      field_simp [hW.ne']
    rw [h0, Nat.zero_mul, Nat.zero_add, heq]
  · have hlow : (subOctant B oct).lower i = (B.lower i + B.upper i) / 2 := by
      simp [subOctant, octantMidpoint, h1]
    have heq : (2 ^ (l + 1) : ℝ) * (p i - B.lower i) / (B.upper i - B.lower i) =
        ((2 ^ l : ℝ) * (p i - (subOctant B oct).lower i) /
          ((subOctant B oct).upper i - (subOctant B oct).lower i)) + (2 ^ l : ℕ) := by
      rw [hsubW, hlow, pow_succ]
      simp only [Nat.cast_pow, Nat.cast_ofNat]
      field_simp [hW.ne']
      ring
    rw [h1, Nat.one_mul, heq, Nat.floor_add_natCast hnonneg, Nat.add_comm]

/-- `L∞` distance between two cells of the discrete 3D grid `S_l` (`main.tex:450-452`). -/
def gridLInfDist {l : ℕ} (u v : Grid3D l) : ℕ :=
  max (Nat.dist (u 0).val (v 0).val)
    (max (Nat.dist (u 1).val (v 1).val) (Nat.dist (u 2).val (v 2).val))

/-- `L₁` (Manhattan / orthogonal) distance between two cells of `S_l`. -/
def gridL1Dist {l : ℕ} (u v : Grid3D l) : ℕ :=
  Nat.dist (u 0).val (v 0).val + Nat.dist (u 1).val (v 1).val + Nat.dist (u 2).val (v 2).val

/-- Symmetry of `gridLInfDist`. -/
theorem gridLInfDist_comm {l : ℕ} (u v : Grid3D l) : gridLInfDist u v = gridLInfDist v u := by
  simp only [gridLInfDist, Nat.dist_comm]

/-- Symmetry of `gridL1Dist`. -/
theorem gridL1Dist_comm {l : ℕ} (u v : Grid3D l) : gridL1Dist u v = gridL1Dist v u := by
  simp only [gridL1Dist, Nat.dist_comm]

/-- Real-valued cast of `gridLInfDist u v` equals the `L∞` norm `‖u - v‖_∞` in `Fin 3 → ℝ`. -/
theorem gridLInfDist_cast_eq_norm {l : ℕ} (u v : Grid3D l) :
    (gridLInfDist u v : ℝ) =
      ‖(fun j : Fin 3 ↦ ((u j).val : ℝ) - ((v j).val : ℝ))‖ := by
  let f : Fin 3 → ℝ := fun j ↦ ((u j).val : ℝ) - ((v j).val : ℝ)
  have hcoord : ∀ j : Fin 3, (Nat.dist (u j).val (v j).val : ℝ) = ‖f j‖ := by
    intro j
    dsimp only [f]
    rw [Real.norm_eq_abs]
    by_cases h : (u j).val ≤ (v j).val
    · have hR : ((u j).val : ℝ) ≤ ((v j).val : ℝ) := Nat.cast_le.mpr h
      rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, abs_of_nonpos (by linarith)]
      ring
    · push Not at h
      have hR : ((v j).val : ℝ) ≤ ((u j).val : ℝ) := Nat.cast_le.mpr h.le
      rw [Nat.dist_eq_sub_of_le_right h.le, Nat.cast_sub h.le, abs_of_nonneg (by linarith)]
  apply le_antisymm
  · rw [gridLInfDist, Nat.cast_max, Nat.cast_max, hcoord 0, hcoord 1, hcoord 2]
    exact max_le (norm_le_pi_norm f 0) (max_le (norm_le_pi_norm f 1) (norm_le_pi_norm f 2))
  · rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]
    intro j
    rw [← hcoord j, gridLInfDist, Nat.cast_max, Nat.cast_max]
    fin_cases j
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)

/-- Two orthogonally adjacent cells (`gridL1Dist u v = 1`) have `gridLInfDist u v = 1`. -/
theorem gridLInfDist_eq_one_of_gridL1Dist_eq_one {l : ℕ} {u v : Grid3D l}
    (h : gridL1Dist u v = 1) : gridLInfDist u v = 1 := by
  simp only [gridL1Dist, gridLInfDist] at h ⊢
  omega

/-- Recursive Space-Filling Curve of level `l` (Section 4, Definition 2, `main.tex:446-448`):
at `l = 0` every map is recursive; at `l + 1`, `C` partitions into eight recursive SFCs
`C_0, ..., C_7` of level `l` with a permutation `π` of `Fin 8` such that octant `π i` receives
the `i`-th contiguous code block `[i * 2^(3l), (i + 1) * 2^(3l))`. -/
def IsRecursiveSFC : (l : ℕ) → (Grid3D l → Fin (2 ^ (3 * l))) → Prop
  | 0, _ => True
  | l + 1, C =>
      ∃ (π : Equiv.Perm (Fin 8)) (Csub : Fin 8 → Grid3D l → Fin (2 ^ (3 * l))),
        (∀ oct : Fin 8, IsRecursiveSFC l (Csub oct)) ∧
        ∀ (i : Fin 8) (q : Grid3D l),
          (C (octantEmbed (π i) q)).val = i.val * 2 ^ (3 * l) + (Csub (π i) q).val

/-- Closed / continuous Space-Filling Curve (Section 4, Definition 2, `main.tex:449-453`):
consecutive inverse points in `[0, 2^(3l))` satisfy `‖C⁻¹(i) - C⁻¹(i - 1)‖_∞ = 1` for all
`1 ≤ i < 2^(3l)`. -/
def IsContinuousSFC {l : ℕ} (C : Grid3D l ≃ Fin (2 ^ (3 * l))) : Prop :=
  ∀ (i : ℕ) (hi : 1 ≤ i) (hlt : i < 2 ^ (3 * l)),
    gridLInfDist (C.symm ⟨i, hlt⟩) (C.symm ⟨i - 1, by omega⟩) = 1

/-- Coordinate-0 (`x`) bit of an octant index `oct : Fin 8`. -/
@[simp]
theorem octCoordBit_zero (oct : Fin 8) : octCoordBit oct 0 = oct.val / 4 := by rfl

/-- Coordinate-1 (`y`) bit of an octant index `oct : Fin 8`. -/
@[simp]
theorem octCoordBit_one (oct : Fin 8) : octCoordBit oct 1 = (oct.val / 2) % 2 := by rfl

/-- Coordinate-2 (`z`) bit of an octant index `oct : Fin 8`. -/
@[simp]
theorem octCoordBit_two (oct : Fin 8) : octCoordBit oct 2 = oct.val % 2 := by rfl

/-- Coordinatewise value of `octantEmbed oct q`. -/
@[simp]
theorem octantEmbed_apply_val {l : ℕ} (oct : Fin 8) (q : Grid3D l) (j : Fin 3) :
    (octantEmbed oct q j).val = octCoordBit oct j * 2 ^ l + (q j).val := by rfl

/-- Extracting the top octant after `octantEmbed` recovers `oct`. -/
@[simp]
theorem gridTopOctant_octantEmbed {l : ℕ} (oct : Fin 8) (q : Grid3D l) :
    gridTopOctant (octantEmbed oct q) = oct := by
  exact congrArg Prod.fst ((octantEmbedEquiv l).left_inv (oct, q))

/-- Extracting the local cell after `octantEmbed` recovers `q`. -/
@[simp]
theorem gridLocalCell_octantEmbed {l : ℕ} (oct : Fin 8) (q : Grid3D l) :
    gridLocalCell (octantEmbed oct q) = q := by
  exact congrArg Prod.snd ((octantEmbedEquiv l).left_inv (oct, q))

/-- Re-embedding the top octant and local cell recovers any level-`l + 1` grid cell. -/
@[simp]
theorem octantEmbed_gridTopOctant_gridLocalCell {l : ℕ} (p : Grid3D (l + 1)) :
    octantEmbed (gridTopOctant p) (gridLocalCell p) = p :=
  (octantEmbedEquiv l).right_inv p

/-- Coordinatewise formula for `gridLInfDist`. -/
theorem gridLInfDist_eq {l : ℕ} (u v : Grid3D l) :
    gridLInfDist u v =
      max (Nat.dist (u 0).val (v 0).val)
        (max (Nat.dist (u 1).val (v 1).val) (Nat.dist (u 2).val (v 2).val)) := by rfl

/-- Coordinatewise formula for `gridL1Dist`. -/
theorem gridL1Dist_eq {l : ℕ} (u v : Grid3D l) :
    gridL1Dist u v =
      Nat.dist (u 0).val (v 0).val + Nat.dist (u 1).val (v 1).val +
        Nat.dist (u 2).val (v 2).val := by rfl

/-- Level-0 space-filling curves are always recursive. -/
@[simp]
theorem isRecursiveSFC_zero (C : Grid3D 0 → Fin (2 ^ (3 * 0))) :
    IsRecursiveSFC 0 C := trivial

/-- Unfolding characterization of `IsRecursiveSFC` at level `l + 1`. -/
theorem isRecursiveSFC_succ_iff {l : ℕ} {C : Grid3D (l + 1) → Fin (2 ^ (3 * (l + 1)))} :
    IsRecursiveSFC (l + 1) C ↔
      ∃ (π : Equiv.Perm (Fin 8)) (Csub : Fin 8 → Grid3D l → Fin (2 ^ (3 * l))),
        (∀ oct : Fin 8, IsRecursiveSFC l (Csub oct)) ∧
        ∀ (i : Fin 8) (q : Grid3D l),
          (C (octantEmbed (π i) q)).val = i.val * 2 ^ (3 * l) + (Csub (π i) q).val := by rfl

/-- Characterization of `IsContinuousSFC`. -/
theorem isContinuousSFC_iff {l : ℕ} {C : Grid3D l ≃ Fin (2 ^ (3 * l))} :
    IsContinuousSFC C ↔
      ∀ (i : ℕ) (hi : 1 ≤ i) (hlt : i < 2 ^ (3 * l)),
        gridLInfDist (C.symm ⟨i, hlt⟩) (C.symm ⟨i - 1, by omega⟩) = 1 := by rfl

end Papers.arxiv_2603_06771

end
