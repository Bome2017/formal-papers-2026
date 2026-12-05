module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanley Rabinowitz, "Average Chord Lengths
   in a Triangle", arXiv:2609.11370 (v1), https://arxiv.org/abs/2609.11370. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Mathlib.Geometry.Euclidean.SignedDist
public import Mathlib.Geometry.Euclidean.Volume.Def
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Centroid
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Geometry.Convex.StarBody
public import PaperLib.Geometry.Convex.DualCurvature.Basic

/-!
# Core Definitions for Average Chord Lengths in a Triangle

This module defines the planar triangle quantities, radial distance function $\rho_P(\theta)$,
chord length $\ell_P(\theta)$, average chord length $M_T(P)$, electrostatic potential integral,
classical triangle centers ($I, G, K, N, G_e, M$), and dual quermassintegral connection on
canonical `Mathlib` and `PaperLib` carriers.

## Main declarations

* `Plane`, `PlaneTriangle`: canonical Euclidean plane $\mathbb{R}^2$ and nondegenerate planar
  triangle `Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))`.
* `vertA`, `vertB`, `vertC`, `sideA`, `sideB`, `sideC`, `perim`, `semiperim`, `area`, `inrad`,
  `circumrad`, `angleA`, `angleB`, `angleC`, `altA`, `altB`, `altC`, `medA`, `medB`, `medC`,
  `distSideA`, `distSideB`, `distSideC`: classical triangle metric and angle invariants.
* `dirVec`, `rayRadius`, `chordLen`, `avgChordLen`, `potentialIntegral`: radial function
  $\rho_P(\theta)$, chord length $\ell_P(\theta)$, average chord length $M_T(P)$, and
  electrostatic potential integral $\int_T \|X - P\|^{-1}\,dA(X)$.
* `incenterPt`, `centroidPt`, `symmedianPt`, `nagelPt`, `gergonnePt`, `mittenpunktPt`,
  `IsEquilateral`: classical triangle centers and equilateral predicate.
* `dualQuermass`: planar dual quermassintegral $\widetilde{W}_i(K)$ bridged to
  `Convex.dualMixedVolume`.

## Source correspondence

* `average-chord-lengths-triangle.tex` (`arXiv:2609.11370v1`),
  Sections 1–4 and Section 7.
-/

public section

noncomputable section

open Affine EuclideanGeometry MeasureTheory Metric Set
open scoped EuclideanGeometry Pointwise Real

namespace Papers.arxiv_2609_11370

/-- The Euclidean plane $\mathbb{R}^2$ realized as `EuclideanSpace ℝ (Fin 2)`. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A nondegenerate planar triangle realized as `Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))`. -/
abbrev PlaneTriangle := Affine.Triangle ℝ Plane

section TriangleInvariants

variable (T : PlaneTriangle)

/-- First vertex $A$ of a planar triangle $T$. -/
def vertA : Plane := T.points 0

/-- Second vertex $B$ of a planar triangle $T$. -/
def vertB : Plane := T.points 1

/-- Third vertex $C$ of a planar triangle $T$. -/
def vertC : Plane := T.points 2

theorem vertA_def : vertA T = T.points 0 := by unfold vertA; rfl
theorem vertB_def : vertB T = T.points 1 := by unfold vertB; rfl
theorem vertC_def : vertC T = T.points 2 := by unfold vertC; rfl

/-- Side length $a = BC$ opposite vertex $A$. -/
def sideA : ℝ := dist (vertB T) (vertC T)

/-- Side length $b = CA$ opposite vertex $B$. -/
def sideB : ℝ := dist (vertC T) (vertA T)

/-- Side length $c = AB$ opposite vertex $C$. -/
def sideC : ℝ := dist (vertA T) (vertB T)

theorem sideA_def : sideA T = dist (vertB T) (vertC T) := by unfold sideA; rfl
theorem sideB_def : sideB T = dist (vertC T) (vertA T) := by unfold sideB; rfl
theorem sideC_def : sideC T = dist (vertA T) (vertB T) := by unfold sideC; rfl

/-- Perimeter $p = a + b + c$ of a planar triangle $T$. -/
def perim : ℝ := sideA T + sideB T + sideC T

theorem perim_def : perim T = sideA T + sideB T + sideC T := by unfold perim; rfl

/-- Semiperimeter $s = (a + b + c) / 2$ of a planar triangle $T$. -/
def semiperim : ℝ := perim T / 2

theorem semiperim_def : semiperim T = perim T / 2 := by unfold semiperim; rfl

/-- Area $\Delta$ of a planar triangle $T$. -/
def area : ℝ := T.volume

theorem area_def : area T = T.volume := by unfold area; rfl

/-- Inradius $r$ of a planar triangle $T$. -/
def inrad : ℝ := T.inradius

theorem inrad_def : inrad T = T.inradius := by unfold inrad; rfl

/-- Circumradius $R$ of a planar triangle $T$. -/
def circumrad : ℝ := T.circumradius

theorem circumrad_def : circumrad T = T.circumradius := by unfold circumrad; rfl

/-- Interior angle $A = \angle BAC$ at vertex $A$. -/
def angleA : ℝ := ∠ (vertB T) (vertA T) (vertC T)

/-- Interior angle $B = \angle CBA$ at vertex $B$. -/
def angleB : ℝ := ∠ (vertC T) (vertB T) (vertA T)

/-- Interior angle $C = \angle ACB$ at vertex $C$. -/
def angleC : ℝ := ∠ (vertA T) (vertC T) (vertB T)

theorem angleA_def : angleA T = ∠ (vertB T) (vertA T) (vertC T) := by unfold angleA; rfl
theorem angleB_def : angleB T = ∠ (vertC T) (vertB T) (vertA T) := by unfold angleB; rfl
theorem angleC_def : angleC T = ∠ (vertA T) (vertC T) (vertB T) := by unfold angleC; rfl

/-- Altitude $h_a$ from vertex $A$ to sideline $BC$. -/
def altA : ℝ := T.height 0

/-- Altitude $h_b$ from vertex $B$ to sideline $CA$. -/
def altB : ℝ := T.height 1

/-- Altitude $h_c$ from vertex $C$ to sideline $AB$. -/
def altC : ℝ := T.height 2

theorem altA_def : altA T = T.height 0 := by unfold altA; rfl
theorem altB_def : altB T = T.height 1 := by unfold altB; rfl
theorem altC_def : altC T = T.height 2 := by unfold altC; rfl

/-- Median length $m_a$ from vertex $A$ to the midpoint of $BC$. -/
def medA : ℝ := dist (vertA T) (midpoint ℝ (vertB T) (vertC T))

/-- Median length $m_b$ from vertex $B$ to the midpoint of $CA$. -/
def medB : ℝ := dist (vertB T) (midpoint ℝ (vertC T) (vertA T))

/-- Median length $m_c$ from vertex $C$ to the midpoint of $AB$. -/
def medC : ℝ := dist (vertC T) (midpoint ℝ (vertA T) (vertB T))

theorem medA_def : medA T = dist (vertA T) (midpoint ℝ (vertB T) (vertC T)) := by unfold medA; rfl
theorem medB_def : medB T = dist (vertB T) (midpoint ℝ (vertC T) (vertA T)) := by unfold medB; rfl
theorem medC_def : medC T = dist (vertC T) (midpoint ℝ (vertA T) (vertB T)) := by unfold medC; rfl

/-- Perpendicular distance $d_a(P) = \mathrm{dist}(P, BC)$ from $P$ to sideline $BC$. -/
def distSideA (P : Plane) : ℝ := |T.signedInfDist 0 P|

/-- Perpendicular distance $d_b(P) = \mathrm{dist}(P, CA)$ from $P$ to sideline $CA$. -/
def distSideB (P : Plane) : ℝ := |T.signedInfDist 1 P|

/-- Perpendicular distance $d_c(P) = \mathrm{dist}(P, AB)$ from $P$ to sideline $AB$. -/
def distSideC (P : Plane) : ℝ := |T.signedInfDist 2 P|

theorem distSideA_def (P : Plane) : distSideA T P = |T.signedInfDist 0 P| := by
  unfold distSideA; rfl
theorem distSideB_def (P : Plane) : distSideB T P = |T.signedInfDist 1 P| := by
  unfold distSideB; rfl
theorem distSideC_def (P : Plane) : distSideC T P = |T.signedInfDist 2 P| := by
  unfold distSideC; rfl

/-- Predicate stating that a planar triangle $T$ is equilateral ($a = b = c$). -/
def IsEquilateral : Prop := sideA T = sideB T ∧ sideB T = sideC T

theorem isEquilateral_iff : IsEquilateral T ↔ sideA T = sideB T ∧ sideB T = sideC T := by
  unfold IsEquilateral; rfl

end TriangleInvariants

section ChordsAndPotential

/-- Unit direction vector $(\cos \theta, \sin \theta)$ in $\mathbb{R}^2$ at angle $\theta$. -/
def dirVec (θ : ℝ) : Plane := !₂[Real.cos θ, Real.sin θ]

theorem dirVec_def (θ : ℝ) : dirVec θ = !₂[Real.cos θ, Real.sin θ] := by unfold dirVec; rfl

@[simp]
theorem dirVec_apply_zero (θ : ℝ) : dirVec θ 0 = Real.cos θ := by rw [dirVec_def]; rfl

@[simp]
theorem dirVec_apply_one (θ : ℝ) : dirVec θ 1 = Real.sin θ := by rw [dirVec_def]; rfl

@[simp]
theorem norm_dirVec (θ : ℝ) : ‖dirVec θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]

theorem dirVec_ne_zero (θ : ℝ) : dirVec θ ≠ 0 := by
  rw [ne_eq, ← norm_eq_zero, norm_dirVec]
  exact one_ne_zero

theorem dirVec_add_pi (θ : ℝ) : dirVec (θ + π) = -dirVec θ := by
  ext i
  fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]

variable (T : PlaneTriangle) (P : Plane)

/-- Radial distance $\rho_P(\theta)$ from $P$ to the boundary of $T$ in direction $\theta$,
defined as the radial function of the translated closed triangle $(-P) +ᵥ T.\mathrm{closedInterior}$
at `dirVec θ`. -/
def rayRadius (θ : ℝ) : ℝ :=
  Convex.radialFun ((-P) +ᵥ T.closedInterior) (dirVec θ)

theorem rayRadius_def (θ : ℝ) :
    rayRadius T P θ = Convex.radialFun ((-P) +ᵥ T.closedInterior) (dirVec θ) := by
  unfold rayRadius; rfl

/-- Length $\ell_P(\theta) = \rho_P(\theta) + \rho_P(\theta + \pi)$ of the chord of $T$ through $P$
making angle $\theta$ with the horizontal axis. -/
def chordLen (θ : ℝ) : ℝ :=
  rayRadius T P θ + rayRadius T P (θ + π)

theorem chordLen_def (θ : ℝ) :
    chordLen T P θ = rayRadius T P θ + rayRadius T P (θ + π) := by
  unfold chordLen; rfl

/-- Average chord length $M_T(P) = \frac{1}{\pi} \int_0^\pi \ell_P(\theta)\,d\theta$ through $P$. -/
def avgChordLen : ℝ :=
  π⁻¹ * ∫ θ in (0 : ℝ)..π, chordLen T P θ

theorem avgChordLen_def :
    avgChordLen T P = π⁻¹ * ∫ θ in (0 : ℝ)..π, chordLen T P θ := by
  unfold avgChordLen; rfl

/-- Electrostatic potential integral $\int_T \frac{dA(X)}{\|X - P\|}$ of a uniformly charged
triangular lamina $T$ evaluated at $P$. -/
def potentialIntegral : ℝ :=
  ∫ X in T.closedInterior, ‖X - P‖⁻¹

theorem potentialIntegral_def :
    potentialIntegral T P = ∫ X in T.closedInterior, ‖X - P‖⁻¹ := by
  unfold potentialIntegral; rfl

end ChordsAndPotential

section ClassicalCenters

variable (T : PlaneTriangle)

/-- Incenter $I$ of a planar triangle $T$. -/
def incenterPt : Plane := T.incenter

theorem incenterPt_def : incenterPt T = T.incenter := by unfold incenterPt; rfl

/-- Centroid $G$ of a planar triangle $T$. -/
def centroidPt : Plane := T.centroid

theorem centroidPt_def : centroidPt T = T.centroid := by unfold centroidPt; rfl

/-- Normalized barycentric weights $(w_0, w_1, w_2)$ for a triple of unnormalized weights
$(u_0, u_1, u_2)$ with nonzero sum. -/
def barycentricPoint (u₀ u₁ u₂ : ℝ) : Plane :=
  let s := u₀ + u₁ + u₂
  Finset.univ.affineCombination ℝ T.points ![u₀ / s, u₁ / s, u₂ / s]

theorem barycentricPoint_def (u₀ u₁ u₂ : ℝ) :
    barycentricPoint T u₀ u₁ u₂ =
      let s := u₀ + u₁ + u₂
      Finset.univ.affineCombination ℝ T.points ![u₀ / s, u₁ / s, u₂ / s] := by
  unfold barycentricPoint; rfl

/-- Symmedian (Lemoine) point $K$ with homogeneous barycentric coordinates $(a^2 : b^2 : c^2)$. -/
def symmedianPt : Plane :=
  barycentricPoint T (sideA T ^ 2) (sideB T ^ 2) (sideC T ^ 2)

theorem symmedianPt_def :
    symmedianPt T = barycentricPoint T (sideA T ^ 2) (sideB T ^ 2) (sideC T ^ 2) := by
  unfold symmedianPt; rfl

/-- Nagel point $N$ with homogeneous barycentric coordinates $(s - a : s - b : s - c)$. -/
def nagelPt : Plane :=
  barycentricPoint T (semiperim T - sideA T) (semiperim T - sideB T) (semiperim T - sideC T)

theorem nagelPt_def :
    nagelPt T =
      barycentricPoint T (semiperim T - sideA T) (semiperim T - sideB T)
        (semiperim T - sideC T) := by
  unfold nagelPt; rfl

/-- Gergonne point $G_e$ with homogeneous barycentric coordinates $(yz : zx : xy)$ where
$x = s - a$, $y = s - b$, $z = s - c$. -/
def gergonnePt : Plane :=
  let x := semiperim T - sideA T
  let y := semiperim T - sideB T
  let z := semiperim T - sideC T
  barycentricPoint T (y * z) (z * x) (x * y)

theorem gergonnePt_def :
    gergonnePt T =
      let x := semiperim T - sideA T
      let y := semiperim T - sideB T
      let z := semiperim T - sideC T
      barycentricPoint T (y * z) (z * x) (x * y) := by
  unfold gergonnePt; rfl

/-- Mittenpunkt $M$ with homogeneous barycentric coordinates $(ax : by : cz)$ where
$x = s - a$, $y = s - b$, $z = s - c$. -/
def mittenpunktPt : Plane :=
  let x := semiperim T - sideA T
  let y := semiperim T - sideB T
  let z := semiperim T - sideC T
  barycentricPoint T (sideA T * x) (sideB T * y) (sideC T * z)

theorem mittenpunktPt_def :
    mittenpunktPt T =
      let x := semiperim T - sideA T
      let y := semiperim T - sideB T
      let z := semiperim T - sideC T
      barycentricPoint T (sideA T * x) (sideB T * y) (sideC T * z) := by
  unfold mittenpunktPt; rfl

end ClassicalCenters

section DualQuermass

/-- Lutwak's $i$-th planar dual quermassintegral $\widetilde{W}_i(K)$ of $K \subset \mathbb{R}^2$,
realized via `Convex.dualMixedVolume (2 - i) K (Metric.closedBall (0 : Plane) 1)`. -/
def dualQuermass (i : ℝ) (K : Set Plane) : ℝ :=
  Convex.dualMixedVolume (2 - i) K (Metric.closedBall (0 : Plane) 1)

theorem dualQuermass_def (i : ℝ) (K : Set Plane) :
    dualQuermass i K = Convex.dualMixedVolume (2 - i) K (Metric.closedBall (0 : Plane) 1) := by
  unfold dualQuermass; rfl

end DualQuermass

end Papers.arxiv_2609_11370
