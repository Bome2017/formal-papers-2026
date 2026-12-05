module

/- Source paper attribution (adapted work):
Title: Validating Hexahedra through their Boundaries
Authors: Paul Zhang
Source: arXiv:2609.19926 (v1), https://arxiv.org/abs/2609.19926v1
Copyright: Copyright (c) 2026 Paul Zhang
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2609_19926.Preliminaries
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.Compact

/-!
# Face Minimization via Quartic Elimination and Bernstein Bounds

This module formalizes the boundary minimization and validity-testing algorithm for trilinear
hexahedral finite elements $F : [0, 1]^3 \to \mathbb{R}^3$ under standard Lean axioms:

1. **Biquadratic face form**: On each of the six faces of $Q = [0, 1]^3$, the Jacobian
   determinant $J$ restricts to a biquadratic polynomial $f(s, t) = a(t)s^2 + b(t)s + c(t)$
   with $a(t) = a_0 + a_1 t$ linear and $b(t), c(t)$ quadratic (the $s^2 t^2$ term vanishes).
2. **Edge minimization**: On each of the four edges of $[0, 1]^2$, $f$ restricts to a univariate
   quadratic minimized among its endpoints and upward-opening interior vertex.
3. **Quartic elimination polynomial**: Eliminating $s = -b(t)/(2a(t))$ from $\partial_s f = 0$
   and $\partial_t f = 0$ yields a polynomial $P(t)$ of degree at most four.
4. **Identically vanishing quartic**: When $P \equiv 0$, tracking the $s$-parabola vertex proves
   that the global minimum of $f$ on $[0, 1]^2$ is already attained on the face perimeter.
5. **Bernstein face bounds and Algorithm 1**: Expressing $f$ in the bivariate quadratic
   Bernstein basis yields a fast lower bound $L_R = \min_{i,j} \beta_{ij}$ for face pruning, and
   combining perimeter candidates, real roots of $P$ in $(0, 1)$, and Bernstein pruning computes
   the exact global minimum of $J$ on $\partial Q$.

## Main declarations

* `Papers.arxiv_2609_19926.facePoint`, `frontier_unitCube_eq_iUnion_faces`: cyclic
  parameterizations of the six faces of $Q = [0, 1]^3$.
* `Papers.arxiv_2609_19926.FaceBiquadraticCoeffs`, `aPoly`, `bPoly`, `cPoly`, `evalFacePoly`,
  `faceCoeffs`, `exists_faceBiquadraticCoeffs`: biquadratic face polynomial representation.
* `Papers.arxiv_2609_19926.quadIntervalCandidates`, `quad_min_attained_in_candidates`,
  `unitSquarePerimeter`, `facePerimeterCandidates`, `facePerimeter_min_attained`: edge
  candidates and perimeter minimization on $[0, 1]^2$.
* `Papers.arxiv_2609_19926.quarticElimPoly`, `quarticElimPoly_natDegree_le_four`,
  `quarticElimPoly_eval`: explicit degree-$\le 4$ quartic elimination polynomial $P(t)$.
* `Papers.arxiv_2609_19926.exists_perimeter_minimizer_of_quarticElimPoly_eq_zero`: Lemma 3,
  showing $P \equiv 0$ implies a global minimizer lies on $\partial([0, 1]^2)$.
* `Papers.arxiv_2609_19926.faceCandidateSet`, `faceCandidateSet_min_attained`,
  `bernsteinQuad`, `bernsteinCoeffMatrix`, `bernsteinLowerBound`,
  `bernsteinLowerBound_le_evalFacePoly`, `boundaryMinimum`, `boundaryMinimum_spec`: finite
  candidate set, Bernstein lower bound pruning, and Algorithm 1 specification.

## Source correspondence

* `\label{face-face-definition}`, `\label{face-face-form}`: `facePoint`,
  `frontier_unitCube_eq_iUnion_faces`, `FaceBiquadraticCoeffs`, `aPoly`, `bPoly`, `cPoly`,
  `evalFacePoly`, `exists_faceBiquadraticCoeffs`.
* `\label{sec:face-edge-minimum}`, `\label{face-edge-vertex}`:
  `quadIntervalCandidates`, `quad_min_attained_in_candidates`, `unitSquarePerimeter`,
  `facePerimeterCandidates`, `facePerimeter_min_attained`.
* `\label{face-stationary-s}`,
  `\label{app:quartic-expansion}`: `quarticElimPoly`, `quarticElimPoly_natDegree_le_four`,
  `quarticElimPoly_eval`.
* `\label{face-lemma-zero}`,
  `\label{face-flat-endpoint-value}`: `exists_perimeter_minimizer_of_quarticElimPoly_eq_zero`.
* `\label{sec:face-minimum}`, `\label{alg:face-minimum}`:
  `faceCandidateSet`,
  `faceCandidateSet_min_attained`, `bernsteinQuad`, `powerCoeffMatrix`, `bernsteinConvMatrix`,
  `bernsteinCoeffMatrix`, `evalFacePoly_eq_sum_bernsteinQuad`, `bernsteinLowerBound`,
  `bernsteinLowerBound_le_evalFacePoly`, `skip_face_of_ge_bernsteinLowerBound`,
  `pos_on_face_of_pos_bernsteinLowerBound`, `boundaryMinimum`, `boundaryMinimum_spec`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_19926

open Matrix Polynomial Set
open scoped Topology

/-! ### 1. Six Faces of the Reference Cube and Biquadratic Face Form -/

/-- Parameterize the face of $Q = [0, 1]^3$ with coordinate `i` fixed to `if side then 1 else 0`
and coordinates `(s, t)` placed in cyclic order. -/
noncomputable def facePoint (i : Fin 3) (side : Bool) (s t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let x₀ : ℝ := if side then 1 else 0
  match i with
  | 0 => vec3 x₀ s t
  | 1 => vec3 t x₀ s
  | 2 => vec3 s t x₀

lemma facePoint_def (i : Fin 3) (side : Bool) (s t : ℝ) :
    facePoint i side s t =
      let x₀ : ℝ := if side then 1 else 0
      match i with
      | 0 => vec3 x₀ s t
      | 1 => vec3 t x₀ s
      | 2 => vec3 s t x₀ := by rfl

@[simp, grind =] lemma facePoint_zero (side : Bool) (s t : ℝ) :
    facePoint 0 side s t = vec3 (if side then 1 else 0) s t := by rfl

@[simp, grind =] lemma facePoint_one (side : Bool) (s t : ℝ) :
    facePoint 1 side s t = vec3 t (if side then 1 else 0) s := by rfl

@[simp, grind =] lemma facePoint_two (side : Bool) (s t : ℝ) :
    facePoint 2 side s t = vec3 s t (if side then 1 else 0) := by rfl

private lemma cycleCoords_facePoint_zero (side : Bool) (s t : ℝ) :
    cycleCoords (facePoint 0 side s t) = facePoint 2 side s t := by
  rw [ext_vec3]; simp

private lemma cycleCoords_facePoint_two (side : Bool) (s t : ℝ) :
    cycleCoords (facePoint 2 side s t) = facePoint 1 side s t := by
  rw [ext_vec3]; simp

/-- Every face point with `(s, t) ∈ [0, 1]^2` lies on the boundary $\partial Q$. -/
lemma facePoint_mem_frontier_unitCube (i : Fin 3) (side : Bool) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    facePoint i side s t ∈ frontier unitCube := by
  have hx : (if side then (1 : ℝ) else 0) ∈ Icc 0 1 := by cases side <;> simp
  rw [mem_frontier_unitCube_iff]
  fin_cases i
  · exact ⟨fun k ↦ by fin_cases k <;> simp [hx, hs, ht], 0, by cases side <;> simp⟩
  · exact ⟨fun k ↦ by fin_cases k <;> simp [hx, hs, ht], 1, by cases side <;> simp⟩
  · exact ⟨fun k ↦ by fin_cases k <;> simp [hx, hs, ht], 2, by cases side <;> simp⟩

/-- The boundary $\partial Q$ of $Q = [0, 1]^3$ is the union of its six square faces. -/
theorem frontier_unitCube_eq_iUnion_faces :
    frontier unitCube =
      ⋃ (i : Fin 3) (side : Bool),
        (fun st : ℝ × ℝ ↦ facePoint i side st.1 st.2) '' (Icc 0 1 ×ˢ Icc 0 1) := by
  ext p
  simp only [mem_frontier_unitCube_iff, mem_iUnion, mem_image, mem_prod, Prod.exists]
  refine ⟨?_, ?_⟩
  · rintro ⟨hp, i, hi⟩
    let side : Bool := decide (p i = 1)
    have hside_eq : (if side then (1 : ℝ) else 0) = p i := by
      rcases hi with h0 | h1
      · simp [side, h0]
      · simp [side, h1]
    fin_cases i
    · refine ⟨0, side, p 1, p 2, ⟨hp 1, hp 2⟩, ?_⟩
      rw [ext_vec3]; simp [hside_eq]
    · refine ⟨1, side, p 2, p 0, ⟨hp 2, hp 0⟩, ?_⟩
      rw [ext_vec3]; simp [hside_eq]
    · refine ⟨2, side, p 0, p 1, ⟨hp 0, hp 1⟩, ?_⟩
      rw [ext_vec3]; simp [hside_eq]
  · rintro ⟨i, side, s, t, ⟨hs, ht⟩, rfl⟩
    exact mem_frontier_unitCube_iff.mp (facePoint_mem_frontier_unitCube i side hs ht)

/-- Eight real coefficients of a biquadratic face polynomial
$f(s, t) = (a_0 + a_1 t)s^2 + (b_0 + b_1 t + b_2 t^2)s + (c_0 + c_1 t + c_2 t^2)$. -/
@[ext]
structure FaceBiquadraticCoeffs where
  /-- Constant coefficient $a_0$ of $a(t)$. -/
  a0 : ℝ
  /-- Linear coefficient $a_1$ of $a(t)$. -/
  a1 : ℝ
  /-- Constant coefficient $b_0$ of $b(t)$. -/
  b0 : ℝ
  /-- Linear coefficient $b_1$ of $b(t)$. -/
  b1 : ℝ
  /-- Quadratic coefficient $b_2$ of $b(t)$. -/
  b2 : ℝ
  /-- Constant coefficient $c_0$ of $c(t)$. -/
  c0 : ℝ
  /-- Linear coefficient $c_1$ of $c(t)$. -/
  c1 : ℝ
  /-- Quadratic coefficient $c_2$ of $c(t)$. -/
  c2 : ℝ

/-- Linear coefficient function $a(t) = a_0 + a_1 t$ in the $s$-quadratic face form. -/
def aPoly (C : FaceBiquadraticCoeffs) (t : ℝ) : ℝ := C.a0 + C.a1 * t

lemma aPoly_def (C : FaceBiquadraticCoeffs) : aPoly C = fun t ↦ C.a0 + C.a1 * t := by rfl

@[simp, grind =] lemma aPoly_apply (C : FaceBiquadraticCoeffs) (t : ℝ) :
    aPoly C t = C.a0 + C.a1 * t := by rfl

/-- Quadratic coefficient function $b(t) = b_0 + b_1 t + b_2 t^2$ in the $s$-quadratic face form. -/
def bPoly (C : FaceBiquadraticCoeffs) (t : ℝ) : ℝ := C.b0 + C.b1 * t + C.b2 * t ^ 2

lemma bPoly_def (C : FaceBiquadraticCoeffs) :
    bPoly C = fun t ↦ C.b0 + C.b1 * t + C.b2 * t ^ 2 := by rfl

@[simp, grind =] lemma bPoly_apply (C : FaceBiquadraticCoeffs) (t : ℝ) :
    bPoly C t = C.b0 + C.b1 * t + C.b2 * t ^ 2 := by rfl

/-- Quadratic coefficient function $c(t) = c_0 + c_1 t + c_2 t^2$ in the $s$-quadratic face form. -/
def cPoly (C : FaceBiquadraticCoeffs) (t : ℝ) : ℝ := C.c0 + C.c1 * t + C.c2 * t ^ 2

lemma cPoly_def (C : FaceBiquadraticCoeffs) :
    cPoly C = fun t ↦ C.c0 + C.c1 * t + C.c2 * t ^ 2 := by rfl

@[simp, grind =] lemma cPoly_apply (C : FaceBiquadraticCoeffs) (t : ℝ) :
    cPoly C t = C.c0 + C.c1 * t + C.c2 * t ^ 2 := by rfl

/-- Biquadratic face polynomial $f(s, t) = a(t) s^2 + b(t) s + c(t)$ on $[0, 1]^2$. -/
def evalFacePoly (C : FaceBiquadraticCoeffs) (s t : ℝ) : ℝ :=
  aPoly C t * s ^ 2 + bPoly C t * s + cPoly C t

lemma evalFacePoly_def (C : FaceBiquadraticCoeffs) :
    evalFacePoly C = fun s t ↦ aPoly C t * s ^ 2 + bPoly C t * s + cPoly C t := by rfl

@[simp, grind =] lemma evalFacePoly_apply (C : FaceBiquadraticCoeffs) (s t : ℝ) :
    evalFacePoly C s t = aPoly C t * s ^ 2 + bPoly C t * s + cPoly C t := by rfl

private noncomputable def faceCoeffsZero
    (G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (side : Bool) :
    FaceBiquadraticCoeffs :=
  let p₀ := facePoint 0 side 0 0
  let u₀ := partialVec G 0 p₀
  let us := mixedPartialVec G 1 0 p₀
  let ut := mixedPartialVec G 2 0 p₀
  let ust := mixedPartialVec (partialVec G 0) 1 2 p₀
  let v₀ := partialVec G 1 p₀
  let w₀ := partialVec G 2 p₀
  let m := mixedPartialVec G 1 2 p₀
  { a0 := det3 us v₀ m
    a1 := det3 ust v₀ m
    b0 := det3 u₀ v₀ m + det3 us v₀ w₀
    b1 := det3 ut v₀ m + det3 ust v₀ w₀ + det3 us m w₀
    b2 := det3 ust m w₀
    c0 := det3 u₀ v₀ w₀
    c1 := det3 ut v₀ w₀ + det3 u₀ m w₀
    c2 := det3 ut m w₀ }

/-- Explicit biquadratic face polynomial coefficients for the restriction of `jacobianDet F` to
face `(i, side)` of $Q$. -/
noncomputable def faceCoeffs (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) (side : Bool) : FaceBiquadraticCoeffs :=
  match i with
  | 0 => faceCoeffsZero F side
  | 1 => faceCoeffsZero (F ∘ cycleCoords ∘ cycleCoords) side
  | 2 => faceCoeffsZero (F ∘ cycleCoords) side

private lemma jacobianDet_facePoint_zero_eq
    {G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hG : IsTrilinearHexMap G)
    (side : Bool) (s t : ℝ) :
    jacobianDet G (facePoint 0 side s t) = evalFacePoly (faceCoeffsZero G side) s t := by
  let p₀ := facePoint 0 side 0 0
  let u₀ := partialVec G 0 p₀
  let us := mixedPartialVec G 1 0 p₀
  let ut := mixedPartialVec G 2 0 p₀
  let ust := mixedPartialVec (partialVec G 0) 1 2 p₀
  let v₀ := partialVec G 1 p₀
  let w₀ := partialVec G 2 p₀
  let m := mixedPartialVec G 1 2 p₀
  have hp_eq : facePoint 0 side s t =
      p₀ + s • EuclideanSpace.single 1 1 + t • EuclideanSpace.single 2 1 := by
    rw [ext_vec3]; simp [p₀]
  have hU : partialVec G 0 (facePoint 0 side s t) =
      u₀ + s • us + t • ut + (s * t) • ust := by
    rw [hp_eq]
    have h1 : partialVec G 0 (p₀ + s • EuclideanSpace.single 1 1) = u₀ + s • us := by
      simpa [u₀, us] using hG.partialVec_add_smul_single p₀ 1 0 s
    have h2 : partialVec G 0
        (p₀ + s • EuclideanSpace.single 1 1 + t • EuclideanSpace.single 2 1) =
        partialVec G 0 (p₀ + s • EuclideanSpace.single 1 1) +
          t • mixedPartialVec G 2 0 (p₀ + s • EuclideanSpace.single 1 1) := by
      simpa using hG.partialVec_add_smul_single (p₀ + s • EuclideanSpace.single 1 1) 2 0 t
    have hm : mixedPartialVec G 2 0 (p₀ + s • EuclideanSpace.single 1 1) = ut + s • ust := by
      simpa [ut, ust, mixedPartialVec_def] using
        (hG.partialVec_isTrilinearHexMap 0).partialVec_add_smul_single p₀ 1 2 s
    rw [h2, h1, hm]; ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hV : partialVec G 1 (facePoint 0 side s t) = v₀ + t • m := by
    rw [hp_eq]
    have h1 : partialVec G 1 (p₀ + s • EuclideanSpace.single 1 1) = v₀ := by
      simpa [v₀] using hG.partialVec_add_smul_single p₀ 1 1 s
    have h2 : partialVec G 1
        (p₀ + s • EuclideanSpace.single 1 1 + t • EuclideanSpace.single 2 1) =
        partialVec G 1 (p₀ + s • EuclideanSpace.single 1 1) +
          t • mixedPartialVec G 2 1 (p₀ + s • EuclideanSpace.single 1 1) := by
      simpa using hG.partialVec_add_smul_single (p₀ + s • EuclideanSpace.single 1 1) 2 1 t
    have hm : mixedPartialVec G 2 1 (p₀ + s • EuclideanSpace.single 1 1) = m := by
      rw [hG.mixedPartialVec_comm 2 1, mixedPartialVec_def]
      simpa [m, mixedPartialVec_def, (hG.partialVec_isTrilinearHexMap 2).partialVec_self_eq_zero]
        using (hG.partialVec_isTrilinearHexMap 2).partialVec_add_smul_single p₀ 1 1 s
    rw [h2, h1, hm]
  have hW : partialVec G 2 (facePoint 0 side s t) = w₀ + s • m := by
    rw [hp_eq]
    have h1 : partialVec G 2 (p₀ + s • EuclideanSpace.single 1 1) = w₀ + s • m := by
      simpa [w₀, m] using hG.partialVec_add_smul_single p₀ 1 2 s
    have h2 : partialVec G 2
        (p₀ + s • EuclideanSpace.single 1 1 + t • EuclideanSpace.single 2 1) =
        partialVec G 2 (p₀ + s • EuclideanSpace.single 1 1) := by
      simpa using hG.partialVec_add_smul_single (p₀ + s • EuclideanSpace.single 1 1) 2 2 t
    rw [h2, h1]
  rw [jacobianDet_eq_det3, hU, hV, hW]
  simp only [evalFacePoly_apply, aPoly_apply, bPoly_apply, cPoly_apply, faceCoeffsZero,
    det3_eq_coords, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- For every trilinear hexahedral map `F` and face `(i, side)`, `jacobianDet F` restricts to
`evalFacePoly (faceCoeffs F i side)`. -/
theorem jacobianDet_facePoint_eq_evalFacePoly
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hF : IsTrilinearHexMap F)
    (i : Fin 3) (side : Bool) (s t : ℝ) :
    jacobianDet F (facePoint i side s t) = evalFacePoly (faceCoeffs F i side) s t := by
  fin_cases i
  · exact jacobianDet_facePoint_zero_eq hF side s t
  · change jacobianDet F (facePoint 1 side s t) =
      evalFacePoly (faceCoeffsZero (F ∘ cycleCoords ∘ cycleCoords) side) s t
    rw [← cycleCoords_facePoint_two, ← cycleCoords_facePoint_zero,
      ← jacobianDet_comp_cycleCoords (hF.differentiable _),
      ← jacobianDet_comp_cycleCoords (hF.comp_cycleCoords.differentiable _)]
    exact jacobianDet_facePoint_zero_eq hF.comp_cycleCoords.comp_cycleCoords side s t
  · change jacobianDet F (facePoint 2 side s t) =
      evalFacePoly (faceCoeffsZero (F ∘ cycleCoords) side) s t
    rw [← cycleCoords_facePoint_zero, ← jacobianDet_comp_cycleCoords (hF.differentiable _)]
    exact jacobianDet_facePoint_zero_eq hF.comp_cycleCoords side s t

/-- Every trilinear hexahedral map admits a biquadratic face representation with vanishing
$s^2 t^2$ term on each of the six faces of $Q$. -/
theorem exists_faceBiquadraticCoeffs
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hF : IsTrilinearHexMap F)
    (i : Fin 3) (side : Bool) :
    ∃ C : FaceBiquadraticCoeffs,
      ∀ s t : ℝ, jacobianDet F (facePoint i side s t) = evalFacePoly C s t :=
  ⟨faceCoeffs F i side, jacobianDet_facePoint_eq_evalFacePoly hF i side⟩

/-! ### 2. Quadratic Edge Minimization on $[0, 1]^2$ -/

/-- Candidate points on $[0, 1]$ for minimizing $q(r) = d_2 r^2 + d_1 r + d_0$: the endpoints
`0, 1` together with $-d_1 / (2 d_2)$ when $d_2 > 0$ and $-d_1 / (2 d_2) \in (0, 1)$. -/
noncomputable def quadIntervalCandidates (d2 d1 : ℝ) : Finset ℝ :=
  {0, 1} ∪ if 0 < d2 ∧ -d1 / (2 * d2) ∈ Ioo (0 : ℝ) 1 then {-d1 / (2 * d2)} else ∅

lemma quadIntervalCandidates_subset_Icc (d2 d1 : ℝ) :
    (quadIntervalCandidates d2 d1 : Set ℝ) ⊆ Icc (0 : ℝ) 1 := by
  intro r hr
  simp only [quadIntervalCandidates, Finset.coe_union, Finset.coe_insert, Finset.coe_singleton,
    mem_union, mem_insert_iff, mem_singleton_iff] at hr
  rcases hr with (rfl | rfl) | hmid
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · split_ifs at hmid with hcond
    · simp only [Finset.coe_singleton, mem_singleton_iff] at hmid
      rw [hmid]
      exact Ioo_subset_Icc_self hcond.2
    · simp at hmid

/-- A univariate quadratic $q(r) = d_2 r^2 + d_1 r + d_0$ attains its minimum on $[0, 1]$ at a
point of `quadIntervalCandidates d2 d1`. -/
theorem quad_min_attained_in_candidates (d2 d1 d0 : ℝ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    ∃ r₀ ∈ quadIntervalCandidates d2 d1,
      r₀ ∈ Icc (0 : ℝ) 1 ∧ d2 * r₀ ^ 2 + d1 * r₀ + d0 ≤ d2 * r ^ 2 + d1 * r + d0 := by
  have h0_mem : (0 : ℝ) ∈ quadIntervalCandidates d2 d1 := by simp [quadIntervalCandidates]
  have h1_mem : (1 : ℝ) ∈ quadIntervalCandidates d2 d1 := by simp [quadIntervalCandidates]
  have h0_Icc : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h1_Icc : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  by_cases hd2 : d2 ≤ 0
  · have hconv : (1 - r) * (d2 * 0 ^ 2 + d1 * 0 + d0) + r * (d2 * 1 ^ 2 + d1 * 1 + d0) ≤
        d2 * r ^ 2 + d1 * r + d0 := by
      have hnonneg : 0 ≤ (-d2) * (r * (1 - r)) :=
        mul_nonneg (neg_nonneg.mpr hd2) (mul_nonneg hr.1 (sub_nonneg.mpr hr.2))
      linarith [show d2 * r ^ 2 + d1 * r + d0 -
        ((1 - r) * (d2 * 0 ^ 2 + d1 * 0 + d0) + r * (d2 * 1 ^ 2 + d1 * 1 + d0)) =
        (-d2) * (r * (1 - r)) by ring]
    by_cases h01 : d2 * 0 ^ 2 + d1 * 0 + d0 ≤ d2 * 1 ^ 2 + d1 * 1 + d0
    · exact ⟨0, h0_mem, h0_Icc, by nlinarith [hr.1, sub_nonneg.mpr hr.2]⟩
    · push Not at h01
      exact ⟨1, h1_mem, h1_Icc, by nlinarith [hr.1, sub_nonneg.mpr hr.2]⟩
  · push Not at hd2
    let rStar := -d1 / (2 * d2)
    have h2d2 : (2 * d2 : ℝ) ≠ 0 := ne_of_gt (by linarith)
    have hvertex : ∀ x : ℝ,
        d2 * x ^ 2 + d1 * x + d0 - (d2 * rStar ^ 2 + d1 * rStar + d0) =
          d2 * (x - rStar) ^ 2 := fun x ↦ by
      dsimp [rStar]; field_simp; ring
    by_cases hmid : rStar ∈ Ioo (0 : ℝ) 1
    · refine ⟨rStar, ?_, Ioo_subset_Icc_self hmid, ?_⟩
      · rw [quadIntervalCandidates, Finset.mem_union,
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨hd2, hmid⟩ h]
        exact Or.inr (Finset.mem_singleton_self _)
      · linarith [hvertex r, mul_nonneg hd2.le (sq_nonneg (r - rStar))]
    · rw [mem_Ioo, not_and_or] at hmid
      rcases hmid with hle0 | hge1
      · push Not at hle0
        have hsq : (0 - rStar) ^ 2 ≤ (r - rStar) ^ 2 := by nlinarith [hr.1]
        have hle : d2 * (0 - rStar) ^ 2 ≤ d2 * (r - rStar) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq hd2.le
        exact ⟨0, h0_mem, h0_Icc, by linarith [hvertex 0, hvertex r]⟩
      · push Not at hge1
        have hsq : (1 - rStar) ^ 2 ≤ (r - rStar) ^ 2 := by nlinarith [hr.2]
        have hle : d2 * (1 - rStar) ^ 2 ≤ d2 * (r - rStar) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq hd2.le
        exact ⟨1, h1_mem, h1_Icc, by linarith [hvertex 1, hvertex r]⟩

/-- Perimeter $\partial([0, 1]^2)$ of the unit parameter square $[0, 1]^2$. -/
def unitSquarePerimeter : Set (ℝ × ℝ) :=
  {st ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 | st.1 = 0 ∨ st.1 = 1 ∨ st.2 = 0 ∨ st.2 = 1}

lemma unitSquarePerimeter_def :
    unitSquarePerimeter =
      {st ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 | st.1 = 0 ∨ st.1 = 1 ∨ st.2 = 0 ∨ st.2 = 1} := by
  rfl

@[simp, grind =] lemma mem_unitSquarePerimeter_iff {st : ℝ × ℝ} :
    st ∈ unitSquarePerimeter ↔
      st ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧ (st.1 = 0 ∨ st.1 = 1 ∨ st.2 = 0 ∨ st.2 = 1) := by
  rfl

/-- Finite set of at most eight perimeter candidates on $\partial([0, 1]^2)$ obtained from the
four edge quadratics of `C`. -/
noncomputable def facePerimeterCandidates (C : FaceBiquadraticCoeffs) : Finset (ℝ × ℝ) :=
  (quadIntervalCandidates C.c2 C.c1).image (fun r ↦ (0, r)) ∪
    (quadIntervalCandidates (C.b2 + C.c2) (C.a1 + C.b1 + C.c1)).image (fun r ↦ (1, r)) ∪
    (quadIntervalCandidates C.a0 C.b0).image (fun r ↦ (r, 0)) ∪
    (quadIntervalCandidates (C.a0 + C.a1) (C.b0 + C.b1 + C.b2)).image (fun r ↦ (r, 1))

lemma facePerimeterCandidates_subset_unitSquarePerimeter (C : FaceBiquadraticCoeffs) :
    (facePerimeterCandidates C : Set (ℝ × ℝ)) ⊆ unitSquarePerimeter := by
  intro st hst
  simp only [facePerimeterCandidates, Finset.coe_union, Finset.coe_image, mem_union,
    mem_image, Finset.mem_coe] at hst
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  rcases hst with ((⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) | ⟨r, hr, rfl⟩) | ⟨r, hr, rfl⟩
  · exact ⟨⟨h0, quadIntervalCandidates_subset_Icc _ _ hr⟩, Or.inl rfl⟩
  · exact ⟨⟨h1, quadIntervalCandidates_subset_Icc _ _ hr⟩, Or.inr (Or.inl rfl)⟩
  · exact ⟨⟨quadIntervalCandidates_subset_Icc _ _ hr, h0⟩, Or.inr (Or.inr (Or.inl rfl))⟩
  · exact ⟨⟨quadIntervalCandidates_subset_Icc _ _ hr, h1⟩, Or.inr (Or.inr (Or.inr rfl))⟩

/-- Every point on $\partial([0, 1]^2)$ is majorized in `evalFacePoly C` by some candidate in
`facePerimeterCandidates C`. -/
theorem facePerimeter_min_attained (C : FaceBiquadraticCoeffs) {st : ℝ × ℝ}
    (hst : st ∈ unitSquarePerimeter) :
    ∃ st₀ ∈ facePerimeterCandidates C,
      st₀ ∈ unitSquarePerimeter ∧ evalFacePoly C st₀.1 st₀.2 ≤ evalFacePoly C st.1 st.2 := by
  rcases hst with ⟨⟨hs, ht⟩, hs0 | hs1 | ht0 | ht1⟩
  · obtain ⟨r₀, hr₀_cand, _, hle⟩ := quad_min_attained_in_candidates C.c2 C.c1 C.c0 ht
    have hmem : (0, r₀) ∈ facePerimeterCandidates C := by
      simp [facePerimeterCandidates, hr₀_cand]
    refine ⟨(0, r₀), hmem, facePerimeterCandidates_subset_unitSquarePerimeter C hmem, ?_⟩
    rw [hs0]
    have h0 : ∀ r : ℝ, evalFacePoly C 0 r = C.c2 * r ^ 2 + C.c1 * r + C.c0 := fun r ↦ by
      simp only [evalFacePoly_apply, aPoly_apply, bPoly_apply, cPoly_apply]; ring
    rw [h0 r₀, h0 st.2]; exact hle
  · obtain ⟨r₀, hr₀_cand, _, hle⟩ :=
      quad_min_attained_in_candidates (C.b2 + C.c2) (C.a1 + C.b1 + C.c1) (C.a0 + C.b0 + C.c0) ht
    have hmem : (1, r₀) ∈ facePerimeterCandidates C := by
      simp only [facePerimeterCandidates, Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inl (Or.inr ⟨r₀, hr₀_cand, rfl⟩))
    refine ⟨(1, r₀), hmem, facePerimeterCandidates_subset_unitSquarePerimeter C hmem, ?_⟩
    rw [hs1]
    have h1 : ∀ r : ℝ, evalFacePoly C 1 r =
        (C.b2 + C.c2) * r ^ 2 + (C.a1 + C.b1 + C.c1) * r + (C.a0 + C.b0 + C.c0) := fun r ↦ by
      simp only [evalFacePoly_apply, aPoly_apply, bPoly_apply, cPoly_apply]; ring
    rw [h1 r₀, h1 st.2]; exact hle
  · obtain ⟨r₀, hr₀_cand, _, hle⟩ := quad_min_attained_in_candidates C.a0 C.b0 C.c0 hs
    have hmem : (r₀, 0) ∈ facePerimeterCandidates C := by
      simp only [facePerimeterCandidates, Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inr ⟨r₀, hr₀_cand, rfl⟩)
    refine ⟨(r₀, 0), hmem, facePerimeterCandidates_subset_unitSquarePerimeter C hmem, ?_⟩
    rw [ht0]
    have h3 : ∀ r : ℝ, evalFacePoly C r 0 = C.a0 * r ^ 2 + C.b0 * r + C.c0 := fun r ↦ by
      simp only [evalFacePoly_apply, aPoly_apply, bPoly_apply, cPoly_apply]; ring
    rw [h3 r₀, h3 st.1]; exact hle
  · obtain ⟨r₀, hr₀_cand, _, hle⟩ :=
      quad_min_attained_in_candidates (C.a0 + C.a1) (C.b0 + C.b1 + C.b2) (C.c0 + C.c1 + C.c2) hs
    have hmem : (r₀, 1) ∈ facePerimeterCandidates C := by
      simp only [facePerimeterCandidates, Finset.mem_union, Finset.mem_image]
      exact Or.inr ⟨r₀, hr₀_cand, rfl⟩
    refine ⟨(r₀, 1), hmem, facePerimeterCandidates_subset_unitSquarePerimeter C hmem, ?_⟩
    rw [ht1]
    have h2 : ∀ r : ℝ, evalFacePoly C r 1 =
        (C.a0 + C.a1) * r ^ 2 + (C.b0 + C.b1 + C.b2) * r + (C.c0 + C.c1 + C.c2) := fun r ↦ by
      simp only [evalFacePoly_apply, aPoly_apply, bPoly_apply, cPoly_apply]; ring
    rw [h2 r₀, h2 st.1]; exact hle

/-! ### 3. Quartic Elimination Polynomial $P(t)$ -/

/-- The quartic elimination polynomial
$P(t) = 4 a(t)^2 c'(t) - 2 a(t) b(t) b'(t) + a'(t) b(t)^2$ in expanded form. -/
noncomputable def quarticElimPoly (C : FaceBiquadraticCoeffs) : ℝ[X] :=
  Polynomial.C (C.a1 * C.b0 ^ 2 - 2 * C.a0 * C.b0 * C.b1 + 4 * C.a0 ^ 2 * C.c1) +
    Polynomial.C (8 * C.a0 ^ 2 * C.c2 + 8 * C.a0 * C.a1 * C.c1 -
      4 * C.a0 * C.b0 * C.b2 - 2 * C.a0 * C.b1 ^ 2) * X +
    Polynomial.C (16 * C.a0 * C.a1 * C.c2 - 6 * C.a0 * C.b1 * C.b2 + 4 * C.a1 ^ 2 * C.c1 -
      2 * C.a1 * C.b0 * C.b2 - C.a1 * C.b1 ^ 2) * X ^ 2 +
    Polynomial.C (8 * C.a1 ^ 2 * C.c2 - 4 * C.a0 * C.b2 ^ 2 - 4 * C.a1 * C.b1 * C.b2) * X ^ 3 +
    Polynomial.C (-3 * C.a1 * C.b2 ^ 2) * X ^ 4

/-- The elimination polynomial $P(t)$ has degree at most four. -/
theorem quarticElimPoly_natDegree_le_four (C : FaceBiquadraticCoeffs) :
    (quarticElimPoly C).natDegree ≤ 4 := by
  unfold quarticElimPoly
  compute_degree!

/-- Evaluation identity $P(t) = 4 a(t)^2 c'(t) - 2 a(t) b(t) b'(t) + a'(t) b(t)^2$. -/
theorem quarticElimPoly_eval (C : FaceBiquadraticCoeffs) (t : ℝ) :
    (quarticElimPoly C).eval t =
      4 * (aPoly C t) ^ 2 * (C.c1 + 2 * C.c2 * t) -
        2 * aPoly C t * bPoly C t * (C.b1 + 2 * C.b2 * t) +
        C.a1 * (bPoly C t) ^ 2 := by
  simp only [quarticElimPoly, eval_add, eval_mul, eval_C, eval_X, eval_pow,
    aPoly_apply, bPoly_apply]
  ring

/-! ### 4. Vanishing Quartic Implies a Global Minimizer on the Face Perimeter -/

private lemma hasDerivAt_aPoly (C : FaceBiquadraticCoeffs) (t : ℝ) :
    HasDerivAt (aPoly C) C.a1 t := by
  have h : HasDerivAt (fun x : ℝ ↦ C.a0 + C.a1 * x) (C.a1 * 1) t :=
    ((hasDerivAt_id t).const_mul C.a1).const_add C.a0
  rw [mul_one] at h
  exact h

private lemma hasDerivAt_bPoly (C : FaceBiquadraticCoeffs) (t : ℝ) :
    HasDerivAt (bPoly C) (C.b1 + 2 * C.b2 * t) t := by
  have h : HasDerivAt (fun x : ℝ ↦ C.b0 + C.b1 * x + C.b2 * x ^ 2)
      (C.b1 * 1 + C.b2 * ((2 : ℕ) * t ^ (2 - 1))) t :=
    (((hasDerivAt_id t).const_mul C.b1).const_add C.b0).fun_add
      ((hasDerivAt_pow 2 t).const_mul C.b2)
  have hd : C.b1 * 1 + C.b2 * ((2 : ℕ) * t ^ (2 - 1)) = C.b1 + 2 * C.b2 * t := by norm_num; ring
  rw [hd] at h
  exact h

private lemma hasDerivAt_cPoly (C : FaceBiquadraticCoeffs) (t : ℝ) :
    HasDerivAt (cPoly C) (C.c1 + 2 * C.c2 * t) t := by
  have h : HasDerivAt (fun x : ℝ ↦ C.c0 + C.c1 * x + C.c2 * x ^ 2)
      (C.c1 * 1 + C.c2 * ((2 : ℕ) * t ^ (2 - 1))) t :=
    (((hasDerivAt_id t).const_mul C.c1).const_add C.c0).fun_add
      ((hasDerivAt_pow 2 t).const_mul C.c2)
  have hd : C.c1 * 1 + C.c2 * ((2 : ℕ) * t ^ (2 - 1)) = C.c1 + 2 * C.c2 * t := by norm_num; ring
  rw [hd] at h
  exact h

private lemma hasDerivAt_evalFacePoly_fst (C : FaceBiquadraticCoeffs) (s t : ℝ) :
    HasDerivAt (fun x ↦ evalFacePoly C x t) (2 * aPoly C t * s + bPoly C t) s := by
  have h1 : HasDerivAt (fun x : ℝ ↦ aPoly C t * x ^ 2) (aPoly C t * ((2 : ℕ) * s ^ (2 - 1))) s :=
    (hasDerivAt_pow 2 s).const_mul (aPoly C t)
  have h2 : HasDerivAt (fun x : ℝ ↦ bPoly C t * x) (bPoly C t * 1) s :=
    (hasDerivAt_id s).const_mul (bPoly C t)
  have h := (h1.fun_add h2).add_const (cPoly C t)
  have hd : aPoly C t * ((2 : ℕ) * s ^ (2 - 1)) + bPoly C t * 1 =
      2 * aPoly C t * s + bPoly C t := by norm_num; ring
  rw [hd] at h
  exact h

private lemma hasDerivAt_evalFacePoly_snd (C : FaceBiquadraticCoeffs) (s t : ℝ) :
    HasDerivAt (fun y ↦ evalFacePoly C s y)
      (C.a1 * s ^ 2 + (C.b1 + 2 * C.b2 * t) * s + (C.c1 + 2 * C.c2 * t)) t := by
  have h := (((hasDerivAt_aPoly C t).mul_const (s ^ 2)).fun_add
    ((hasDerivAt_bPoly C t).mul_const s)).fun_add (hasDerivAt_cPoly C t)
  exact h

private lemma hasDerivAt_vertexValue (C : FaceBiquadraticCoeffs) {t : ℝ} (ha : aPoly C t ≠ 0) :
    HasDerivAt (fun τ ↦ evalFacePoly C (-bPoly C τ / (2 * aPoly C τ)) τ)
      ((quarticElimPoly C).eval t / (4 * (aPoly C t) ^ 2)) t := by
  have h2a : 2 * aPoly C t ≠ 0 := mul_ne_zero two_ne_zero ha
  have hda := hasDerivAt_aPoly C t
  have hdb := hasDerivAt_bPoly C t
  have hdc := hasDerivAt_cPoly C t
  have hds : HasDerivAt (fun τ ↦ -bPoly C τ / (2 * aPoly C τ))
      ((-(C.b1 + 2 * C.b2 * t) * (2 * aPoly C t) - (-bPoly C t) * (2 * C.a1)) /
        (2 * aPoly C t) ^ 2) t :=
    hdb.fun_neg.fun_div (hda.const_mul 2) h2a
  have hcomp : HasDerivAt (fun τ ↦ evalFacePoly C (-bPoly C τ / (2 * aPoly C τ)) τ)
      (C.a1 * (-bPoly C t / (2 * aPoly C t)) ^ 2 +
        aPoly C t * ((2 : ℕ) * (-bPoly C t / (2 * aPoly C t)) ^ (2 - 1) *
          ((-(C.b1 + 2 * C.b2 * t) * (2 * aPoly C t) - (-bPoly C t) * (2 * C.a1)) /
            (2 * aPoly C t) ^ 2)) +
        ((C.b1 + 2 * C.b2 * t) * (-bPoly C t / (2 * aPoly C t)) +
          bPoly C t * ((-(C.b1 + 2 * C.b2 * t) * (2 * aPoly C t) - (-bPoly C t) * (2 * C.a1)) /
            (2 * aPoly C t) ^ 2)) +
        (C.c1 + 2 * C.c2 * t)) t :=
    ((hda.fun_mul (hds.fun_pow 2)).fun_add (hdb.fun_mul hds)).fun_add hdc
  have hd : C.a1 * (-bPoly C t / (2 * aPoly C t)) ^ 2 +
      aPoly C t * ((2 : ℕ) * (-bPoly C t / (2 * aPoly C t)) ^ (2 - 1) *
        ((-(C.b1 + 2 * C.b2 * t) * (2 * aPoly C t) - (-bPoly C t) * (2 * C.a1)) /
          (2 * aPoly C t) ^ 2)) +
      ((C.b1 + 2 * C.b2 * t) * (-bPoly C t / (2 * aPoly C t)) +
        bPoly C t * ((-(C.b1 + 2 * C.b2 * t) * (2 * aPoly C t) - (-bPoly C t) * (2 * C.a1)) /
          (2 * aPoly C t) ^ 2)) +
      (C.c1 + 2 * C.c2 * t) =
      (quarticElimPoly C).eval t / (4 * (aPoly C t) ^ 2) := by
    rw [quarticElimPoly_eval]
    change C.a1 * (-bPoly C t / (2 * aPoly C t)) ^ 2 +
      aPoly C t * (2 * (-bPoly C t / (2 * aPoly C t)) ^ 1 *
        ((-(C.b1 + 2 * C.b2 * t) * (2 * aPoly C t) - (-bPoly C t) * (2 * C.a1)) /
          (2 * aPoly C t) ^ 2)) +
      ((C.b1 + 2 * C.b2 * t) * (-bPoly C t / (2 * aPoly C t)) +
        bPoly C t * ((-(C.b1 + 2 * C.b2 * t) * (2 * aPoly C t) - (-bPoly C t) * (2 * C.a1)) /
          (2 * aPoly C t) ^ 2)) +
      (C.c1 + 2 * C.c2 * t) = _
    field_simp
    ring
  rwa [hd] at hcomp

private lemma continuous_evalFacePoly (C : FaceBiquadraticCoeffs) :
    Continuous (fun st : ℝ × ℝ ↦ evalFacePoly C st.1 st.2) := by
  unfold evalFacePoly aPoly bPoly cPoly
  fun_prop

private lemma exists_global_minimizer_on_square (C : FaceBiquadraticCoeffs) :
    ∃ st₀ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ∀ st ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        evalFacePoly C st₀.1 st₀.2 ≤ evalFacePoly C st.1 st.2 := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hne : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).Nonempty := ⟨(0, 0), by simp⟩
  obtain ⟨st₀, hst₀, hmin⟩ :=
    hK.exists_isMinOn hne (continuous_evalFacePoly C).continuousOn
  exact ⟨st₀, hst₀, fun st hst ↦ hmin hst⟩

/-- If the quartic elimination polynomial $P$ vanishes identically, then the global minimum of
$f(s, t)$ on $[0, 1]^2$ is attained on the perimeter $\partial([0, 1]^2)$. -/
theorem exists_perimeter_minimizer_of_quarticElimPoly_eq_zero
    {C : FaceBiquadraticCoeffs} (hP : quarticElimPoly C = 0) :
    ∃ st₀ ∈ unitSquarePerimeter,
      ∀ st ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        evalFacePoly C st₀.1 st₀.2 ≤ evalFacePoly C st.1 st.2 := by
  obtain ⟨⟨s₀, t₀⟩, hst₀, hmin⟩ := exists_global_minimizer_on_square C
  by_cases hperim : (s₀, t₀) ∈ unitSquarePerimeter
  · exact ⟨(s₀, t₀), hperim, hmin⟩
  have hs₀_ne0 : s₀ ≠ 0 := fun h ↦ hperim ⟨hst₀, Or.inl h⟩
  have hs₀_ne1 : s₀ ≠ 1 := fun h ↦ hperim ⟨hst₀, Or.inr (Or.inl h)⟩
  have ht₀_ne0 : t₀ ≠ 0 := fun h ↦ hperim ⟨hst₀, Or.inr (Or.inr (Or.inl h))⟩
  have ht₀_ne1 : t₀ ≠ 1 := fun h ↦ hperim ⟨hst₀, Or.inr (Or.inr (Or.inr h))⟩
  have hs₀ : s₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hst₀.1.1 hs₀_ne0.symm, lt_of_le_of_ne hst₀.1.2 hs₀_ne1⟩
  have ht₀ : t₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hst₀.2.1 ht₀_ne0.symm, lt_of_le_of_ne hst₀.2.2 ht₀_ne1⟩
  have hloc_s : IsLocalMin (fun x ↦ evalFacePoly C x t₀) s₀ :=
    Filter.mem_of_superset (Ioo_mem_nhds hs₀.1 hs₀.2) fun x hx ↦
      hmin (x, t₀) ⟨Ioo_subset_Icc_self hx, hst₀.2⟩
  have hds₀ : 2 * aPoly C t₀ * s₀ + bPoly C t₀ = 0 :=
    hloc_s.hasDerivAt_eq_zero (hasDerivAt_evalFacePoly_fst C s₀ t₀)
  have ha₀_nonneg : 0 ≤ aPoly C t₀ := by
    have h0 := hmin (0, t₀) ⟨⟨le_rfl, zero_le_one⟩, hst₀.2⟩
    have hid : evalFacePoly C 0 t₀ - evalFacePoly C s₀ t₀ =
        aPoly C t₀ * s₀ ^ 2 - s₀ * (2 * aPoly C t₀ * s₀ + bPoly C t₀) := by
      simp only [evalFacePoly_apply]; ring
    rw [hds₀, mul_zero, sub_zero] at hid
    have hsq_pos : 0 < s₀ ^ 2 := sq_pos_of_pos hs₀.1
    nlinarith
  rcases eq_or_lt_of_le ha₀_nonneg with ha₀_zero | ha₀_pos
  · have hb₀_zero : bPoly C t₀ = 0 := by rw [← ha₀_zero] at hds₀; linarith
    have heq0 : evalFacePoly C 0 t₀ = evalFacePoly C s₀ t₀ := by
      rw [evalFacePoly_apply, evalFacePoly_apply, ← ha₀_zero, hb₀_zero]
      ring
    exact ⟨(0, t₀), ⟨⟨⟨le_rfl, zero_le_one⟩, hst₀.2⟩, Or.inl rfl⟩,
      fun st hst ↦ heq0 ▸ hmin st hst⟩
  · let sStar : ℝ → ℝ := fun t ↦ -bPoly C t / (2 * aPoly C t)
    let h : ℝ → ℝ := fun t ↦ evalFacePoly C (sStar t) t
    have hsStar_t₀ : sStar t₀ = s₀ := by
      dsimp [sStar]
      have h2a : 2 * aPoly C t₀ ≠ 0 := by linarith
      rw [div_eq_iff h2a]; linarith
    have hh_t₀ : h t₀ = evalFacePoly C s₀ t₀ := by dsimp [h]; rw [hsStar_t₀]
    let U : Set ℝ := {τ : ℝ | 0 < aPoly C τ ∧ sStar τ ∈ Ioo (0 : ℝ) 1}
    have hU_open : IsOpen U := by
      have ha_cont : Continuous (aPoly C) := by unfold aPoly; fun_prop
      have hb_cont : Continuous (bPoly C) := by unfold bPoly; fun_prop
      have hopen1 : IsOpen {τ : ℝ | 0 < aPoly C τ} := isOpen_lt continuous_const ha_cont
      have hsStar_contOn : ContinuousOn sStar {τ : ℝ | 0 < aPoly C τ} :=
        hb_cont.neg.continuousOn.div (continuous_const.mul ha_cont).continuousOn
          fun τ hτ ↦ by
            have hτ_pos : 0 < aPoly C τ := hτ
            linarith
      have hopen2 : IsOpen ({τ : ℝ | 0 < aPoly C τ} ∩ sStar ⁻¹' Ioo 0 1) :=
        hsStar_contOn.isOpen_inter_preimage hopen1 isOpen_Ioo
      convert hopen2 using 1
      ext τ; simp [U]
    have ht₀_U : t₀ ∈ U := ⟨ha₀_pos, hsStar_t₀ ▸ hs₀⟩
    let S : Set ℝ := {t ∈ Icc (0 : ℝ) t₀ | ∀ τ ∈ Icc t t₀, τ ∈ U}
    have ht₀_S : t₀ ∈ S := ⟨⟨hst₀.2.1, le_rfl⟩, fun τ hτ ↦ by
      rw [le_antisymm hτ.2 hτ.1]; exact ht₀_U⟩
    have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
    let t₁ : ℝ := sInf S
    have ht₁_nonneg : 0 ≤ t₁ := le_csInf ⟨t₀, ht₀_S⟩ fun t ht ↦ ht.1.1
    have ht₁_le_t₀ : t₁ ≤ t₀ := csInf_le hS_bdd ht₀_S
    obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.isOpen_iff.mp hU_open t₀ ht₀_U
    have ht₁_lt_t₀ : t₁ < t₀ := by
      let t' := max 0 (t₀ - δ₀ / 2)
      have ht'_lt : t' < t₀ := max_lt ht₀.1 (by linarith)
      have ht'_S : t' ∈ S := ⟨⟨le_max_left _ _, ht'_lt.le⟩, fun τ hτ ↦ hδ₀_sub <| by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have h1 : t₀ - δ₀ / 2 ≤ τ := le_trans (le_max_right _ _) hτ.1
        exact ⟨by linarith, by linarith [hτ.2]⟩⟩
      exact lt_of_le_of_lt (csInf_le hS_bdd ht'_S) ht'_lt
    have hIoc_U : ∀ τ ∈ Ioc t₁ t₀, τ ∈ U := by
      intro τ hτ
      obtain ⟨t', ht'_S, ht'_lt⟩ := exists_lt_of_csInf_lt ⟨t₀, ht₀_S⟩ hτ.1
      exact ht'_S.2 τ ⟨ht'_lt.le, hτ.2⟩
    have hconst_h : ∀ τ ∈ Ioc t₁ t₀, h τ = h t₀ := by
      intro τ hτ
      have hV_ha : ∀ x ∈ Ioo t₁ (t₀ + δ₀), aPoly C x ≠ 0 := by
        intro x hx
        by_cases hxt₀ : x ≤ t₀
        · exact ne_of_gt (hIoc_U x ⟨hx.1, hxt₀⟩).1
        · push Not at hxt₀
          refine ne_of_gt (hδ₀_sub ?_).1
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith [hx.2]⟩
      have hV_deriv : ∀ x ∈ Ioo t₁ (t₀ + δ₀), HasDerivAt h 0 x := by
        intro x hx
        have hd := hasDerivAt_vertexValue C (hV_ha x hx)
        rw [hP, Polynomial.eval_zero, zero_div] at hd
        exact hd
      exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun x hx ↦ (hV_deriv x hx).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ (hV_deriv x hx).deriv)
        ⟨hτ.1, lt_of_le_of_lt hτ.2 (by linarith)⟩
        ⟨ht₁_lt_t₀, by linarith⟩
    have hnhds_mem : Ioc t₁ t₀ ∈ 𝓝[>] t₁ := Ioc_mem_nhdsGT ht₁_lt_t₀
    have ha_cont : Continuous (aPoly C) := by unfold aPoly; fun_prop
    have hb_cont : Continuous (bPoly C) := by unfold bPoly; fun_prop
    have hc_cont : Continuous (cPoly C) := by unfold cPoly; fun_prop
    have ha₁_nonneg : 0 ≤ aPoly C t₁ :=
      ge_of_tendsto (ha_cont.continuousWithinAt (s := Ioi t₁))
        (Filter.mem_of_superset hnhds_mem fun τ hτ ↦ (hIoc_U τ hτ).1.le)
    have ht₁_Icc : t₁ ∈ Icc (0 : ℝ) 1 := ⟨ht₁_nonneg, le_trans ht₁_le_t₀ hst₀.2.2⟩
    rcases eq_or_lt_of_le ha₁_nonneg with ha₁_zero | ha₁_pos
    · have ha_tendsto : Filter.Tendsto (aPoly C) (𝓝[>] t₁) (𝓝 0) := by
        have htend : Filter.Tendsto (aPoly C) (𝓝[>] t₁) (𝓝 (aPoly C t₁)) :=
          ha_cont.continuousWithinAt
        rwa [← ha₁_zero] at htend
      have hb₁_zero : bPoly C t₁ = 0 := by
        have hlo : Filter.Tendsto (fun τ ↦ (-2 : ℝ) * aPoly C τ) (𝓝[>] t₁) (𝓝 0) := by
          have htend := ha_tendsto.const_mul (-2 : ℝ)
          rwa [mul_zero] at htend
        have hle_ev : ∀ᶠ τ in 𝓝[>] t₁, (-2 : ℝ) * aPoly C τ ≤ bPoly C τ := by
          refine Filter.eventually_of_mem hnhds_mem fun τ hτ ↦ ?_
          have ha_pos := (hIoc_U τ hτ).1
          have hs_lt1 : -bPoly C τ / (2 * aPoly C τ) < 1 := (hIoc_U τ hτ).2.2
          rw [div_lt_one (by linarith)] at hs_lt1
          linarith
        have hge_ev : ∀ᶠ τ in 𝓝[>] t₁, bPoly C τ ≤ 0 := by
          refine Filter.eventually_of_mem hnhds_mem fun τ hτ ↦ ?_
          have ha_pos := (hIoc_U τ hτ).1
          have hs_pos : 0 < -bPoly C τ / (2 * aPoly C τ) := (hIoc_U τ hτ).2.1
          rw [div_pos_iff_of_pos_right (by linarith)] at hs_pos
          linarith
        exact tendsto_nhds_unique (hb_cont.continuousWithinAt (s := Ioi t₁))
          (tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds hle_ev hge_ev)
      have hc₁_eq : cPoly C t₁ = h t₀ := by
        have hhi : Filter.Tendsto (fun τ ↦ h t₀ + aPoly C τ) (𝓝[>] t₁) (𝓝 (h t₀)) := by
          have htend := ha_tendsto.const_add (h t₀)
          rwa [add_zero] at htend
        have hle_ev : ∀ᶠ τ in 𝓝[>] t₁, h t₀ ≤ cPoly C τ := by
          refine Filter.eventually_of_mem hnhds_mem fun τ hτ ↦ ?_
          have ha_pos := (hIoc_U τ hτ).1
          have h2a : 2 * aPoly C τ ≠ 0 := by linarith
          have hid : cPoly C τ = h τ + aPoly C τ * (sStar τ) ^ 2 := by
            dsimp [h, sStar, evalFacePoly]; field_simp; ring
          rw [hid, hconst_h τ hτ]
          nlinarith [sq_nonneg (sStar τ)]
        have hge_ev : ∀ᶠ τ in 𝓝[>] t₁, cPoly C τ ≤ h t₀ + aPoly C τ := by
          refine Filter.eventually_of_mem hnhds_mem fun τ hτ ↦ ?_
          have ha_pos := (hIoc_U τ hτ).1
          have h2a : 2 * aPoly C τ ≠ 0 := by linarith
          have hs_Ioo := (hIoc_U τ hτ).2
          have hid : cPoly C τ = h τ + aPoly C τ * (sStar τ) ^ 2 := by
            dsimp [h, sStar, evalFacePoly]; field_simp; ring
          rw [hid, hconst_h τ hτ]
          have hsq_le : (sStar τ) ^ 2 ≤ 1 := by nlinarith [hs_Ioo.1, hs_Ioo.2]
          nlinarith [mul_le_of_le_one_right ha_pos.le hsq_le]
        exact tendsto_nhds_unique (hc_cont.continuousWithinAt (s := Ioi t₁))
          (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi hle_ev hge_ev)
      have heval_t₁ : evalFacePoly C 0 t₁ = evalFacePoly C s₀ t₀ := by
        rw [evalFacePoly_apply, hc₁_eq, hh_t₀]
        ring
      exact ⟨(0, t₁), ⟨⟨⟨le_rfl, zero_le_one⟩, ht₁_Icc⟩, Or.inl rfl⟩,
        fun st hst ↦ heval_t₁ ▸ hmin st hst⟩
    · have h2a₁ : 2 * aPoly C t₁ ≠ 0 := by linarith
      have hsStar_contAt : ContinuousAt sStar t₁ :=
        hb_cont.continuousAt.neg.div (continuous_const.mul ha_cont).continuousAt h2a₁
      have hh_contAt : ContinuousAt h t₁ :=
        ((ha_cont.continuousAt.mul (hsStar_contAt.pow 2)).add
          (hb_cont.continuousAt.mul hsStar_contAt)).add hc_cont.continuousAt
      have hsStar_t₁_Icc : sStar t₁ ∈ Icc (0 : ℝ) 1 :=
        isClosed_Icc.mem_of_tendsto hsStar_contAt.continuousWithinAt
          (Filter.eventually_of_mem hnhds_mem fun τ hτ ↦ Ioo_subset_Icc_self (hIoc_U τ hτ).2)
      have hh_t₁ : h t₁ = h t₀ :=
        tendsto_nhds_unique hh_contAt.continuousWithinAt
          (tendsto_const_nhds.congr' (Filter.eventually_of_mem hnhds_mem fun τ hτ ↦
            (hconst_h τ hτ).symm))
      have hperim_t₁ : (sStar t₁, t₁) ∈ unitSquarePerimeter := by
        refine ⟨⟨hsStar_t₁_Icc, ht₁_Icc⟩, ?_⟩
        by_cases ht₁_zero : t₁ = 0
        · exact Or.inr (Or.inr (Or.inl ht₁_zero))
        · have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_nonneg (Ne.symm ht₁_zero)
          by_contra hnot
          push Not at hnot
          have hsStar_Ioo : sStar t₁ ∈ Ioo (0 : ℝ) 1 :=
            ⟨lt_of_le_of_ne hsStar_t₁_Icc.1 (Ne.symm hnot.1),
              lt_of_le_of_ne hsStar_t₁_Icc.2 hnot.2.1⟩
          obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.isOpen_iff.mp hU_open t₁ ⟨ha₁_pos, hsStar_Ioo⟩
          let t' := max 0 (t₁ - δ₁ / 2)
          have ht'_lt : t' < t₁ := max_lt ht₁_pos (by linarith)
          have ht'_S : t' ∈ S := by
            refine ⟨⟨le_max_left _ _, le_trans ht'_lt.le ht₁_le_t₀⟩, fun τ hτ ↦ ?_⟩
            by_cases hτ_le : τ ≤ t₁
            · refine hδ₁_sub ?_
              rw [Metric.mem_ball, Real.dist_eq, abs_lt]
              have h1 : t₁ - δ₁ / 2 ≤ τ := le_trans (le_max_right _ _) hτ.1
              exact ⟨by linarith, by linarith⟩
            · push Not at hτ_le
              exact hIoc_U τ ⟨hτ_le, hτ.2⟩
          exact not_lt_of_ge (csInf_le hS_bdd ht'_S) ht'_lt
      have heval_t₁ : evalFacePoly C (sStar t₁) t₁ = evalFacePoly C s₀ t₀ := by
        change h t₁ = evalFacePoly C s₀ t₀
        rw [hh_t₁, hh_t₀]
      exact ⟨(sStar t₁, t₁), hperim_t₁, fun st hst ↦ heval_t₁ ▸ hmin st hst⟩

/-! ### 5. Finite Face Candidate Set, Bernstein Bounds, and Algorithm 1 -/

/-- Finite set of candidate points $\mathcal{C}$ on $[0, 1]^2$: the perimeter candidates
together with $(s_*(t), t)$ at all real roots $t \in (0, 1)$ of $P$ with $a(t) > 0$ and
$s_*(t) \in (0, 1)$ when $P \not\equiv 0$. -/
noncomputable def faceCandidateSet (C : FaceBiquadraticCoeffs) : Finset (ℝ × ℝ) :=
  facePerimeterCandidates C ∪
    if quarticElimPoly C ≠ 0 then
      ((quarticElimPoly C).roots.toFinset.filter fun t ↦
        t ∈ Ioo (0 : ℝ) 1 ∧ 0 < aPoly C t ∧ -bPoly C t / (2 * aPoly C t) ∈ Ioo (0 : ℝ) 1).image
        fun t ↦ (-bPoly C t / (2 * aPoly C t), t)
    else ∅

lemma faceCandidateSet_subset_square (C : FaceBiquadraticCoeffs) :
    (faceCandidateSet C : Set (ℝ × ℝ)) ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  intro st hst
  rw [Finset.mem_coe, faceCandidateSet, Finset.mem_union] at hst
  rcases hst with hper | hint
  · exact (facePerimeterCandidates_subset_unitSquarePerimeter C hper).1
  · split_ifs at hint with hP
    · obtain ⟨t, ht_filt, rfl⟩ := Finset.mem_image.mp hint
      obtain ⟨_, ht, _, hs⟩ := Finset.mem_filter.mp ht_filt
      exact ⟨Ioo_subset_Icc_self hs, Ioo_subset_Icc_self ht⟩
    · simp at hint

/-- Every point $(s, t) \in [0, 1]^2$ is majorized in `evalFacePoly C` by some candidate in the
finite set `faceCandidateSet C`. -/
theorem faceCandidateSet_min_attained (C : FaceBiquadraticCoeffs) {st : ℝ × ℝ}
    (hst : st ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    ∃ st₀ ∈ faceCandidateSet C,
      st₀ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧
        evalFacePoly C st₀.1 st₀.2 ≤ evalFacePoly C st.1 st.2 := by
  by_cases hP : quarticElimPoly C = 0
  · obtain ⟨st₁, hst₁_per, hmin₁⟩ := exists_perimeter_minimizer_of_quarticElimPoly_eq_zero hP
    obtain ⟨st₀, hst₀_per, _, hmin₀⟩ := facePerimeter_min_attained C hst₁_per
    have hmem : st₀ ∈ faceCandidateSet C := Finset.mem_union_left _ hst₀_per
    exact ⟨st₀, hmem, faceCandidateSet_subset_square C hmem,
      le_trans hmin₀ (hmin₁ st hst)⟩
  · obtain ⟨⟨s₀, t₀⟩, hst₀, hmin⟩ := exists_global_minimizer_on_square C
    by_cases hperim : (s₀, t₀) ∈ unitSquarePerimeter
    · obtain ⟨st₁, hst₁_per, _, hmin₁⟩ := facePerimeter_min_attained C hperim
      have hmem : st₁ ∈ faceCandidateSet C := Finset.mem_union_left _ hst₁_per
      exact ⟨st₁, hmem, faceCandidateSet_subset_square C hmem,
        le_trans hmin₁ (hmin st hst)⟩
    · have hs₀_ne0 : s₀ ≠ 0 := fun h ↦ hperim ⟨hst₀, Or.inl h⟩
      have hs₀_ne1 : s₀ ≠ 1 := fun h ↦ hperim ⟨hst₀, Or.inr (Or.inl h)⟩
      have ht₀_ne0 : t₀ ≠ 0 := fun h ↦ hperim ⟨hst₀, Or.inr (Or.inr (Or.inl h))⟩
      have ht₀_ne1 : t₀ ≠ 1 := fun h ↦ hperim ⟨hst₀, Or.inr (Or.inr (Or.inr h))⟩
      have hs₀ : s₀ ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hst₀.1.1 hs₀_ne0.symm, lt_of_le_of_ne hst₀.1.2 hs₀_ne1⟩
      have ht₀ : t₀ ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hst₀.2.1 ht₀_ne0.symm, lt_of_le_of_ne hst₀.2.2 ht₀_ne1⟩
      have hloc_s : IsLocalMin (fun x ↦ evalFacePoly C x t₀) s₀ :=
        Filter.mem_of_superset (Ioo_mem_nhds hs₀.1 hs₀.2) fun x hx ↦
          hmin (x, t₀) ⟨Ioo_subset_Icc_self hx, hst₀.2⟩
      have hds₀ : 2 * aPoly C t₀ * s₀ + bPoly C t₀ = 0 :=
        hloc_s.hasDerivAt_eq_zero (hasDerivAt_evalFacePoly_fst C s₀ t₀)
      have ha₀_nonneg : 0 ≤ aPoly C t₀ := by
        have h0 := hmin (0, t₀) ⟨⟨le_rfl, zero_le_one⟩, hst₀.2⟩
        have hid : evalFacePoly C 0 t₀ - evalFacePoly C s₀ t₀ =
            aPoly C t₀ * s₀ ^ 2 - s₀ * (2 * aPoly C t₀ * s₀ + bPoly C t₀) := by
          simp only [evalFacePoly_apply]; ring
        rw [hds₀, mul_zero, sub_zero] at hid
        have hsq_pos : 0 < s₀ ^ 2 := sq_pos_of_pos hs₀.1
        nlinarith
      rcases eq_or_lt_of_le ha₀_nonneg with ha₀_zero | ha₀_pos
      · have hb₀_zero : bPoly C t₀ = 0 := by rw [← ha₀_zero] at hds₀; linarith
        have heq0 : evalFacePoly C 0 t₀ = evalFacePoly C s₀ t₀ := by
          rw [evalFacePoly_apply, evalFacePoly_apply, ← ha₀_zero, hb₀_zero]
          ring
        have h0_per : (0, t₀) ∈ unitSquarePerimeter := ⟨⟨⟨le_rfl, zero_le_one⟩, hst₀.2⟩, Or.inl rfl⟩
        obtain ⟨st₁, hst₁_per, _, hmin₁⟩ := facePerimeter_min_attained C h0_per
        have hmem : st₁ ∈ faceCandidateSet C := Finset.mem_union_left _ hst₁_per
        exact ⟨st₁, hmem, faceCandidateSet_subset_square C hmem,
          le_trans hmin₁ (heq0 ▸ hmin st hst)⟩
      · have hloc_t : IsLocalMin (fun y ↦ evalFacePoly C s₀ y) t₀ :=
          Filter.mem_of_superset (Ioo_mem_nhds ht₀.1 ht₀.2) fun y hy ↦
            hmin (s₀, y) ⟨hst₀.1, Ioo_subset_Icc_self hy⟩
        have hdt₀ : C.a1 * s₀ ^ 2 + (C.b1 + 2 * C.b2 * t₀) * s₀ + (C.c1 + 2 * C.c2 * t₀) = 0 :=
          hloc_t.hasDerivAt_eq_zero (hasDerivAt_evalFacePoly_snd C s₀ t₀)
        have h2a : 2 * aPoly C t₀ ≠ 0 := by linarith
        have hs₀_eq : -bPoly C t₀ / (2 * aPoly C t₀) = s₀ := by
          rw [div_eq_iff h2a]; linarith
        have hroot : IsRoot (quarticElimPoly C) t₀ := by
          rw [IsRoot.def, quarticElimPoly_eval]
          have hsub : bPoly C t₀ = -2 * aPoly C t₀ * s₀ := by linarith
          rw [hsub]
          linear_combination 4 * (aPoly C t₀) ^ 2 * hdt₀
        have ht₀_mem_roots : t₀ ∈ (quarticElimPoly C).roots.toFinset :=
          Multiset.mem_toFinset.mpr ((mem_roots hP).mpr hroot)
        have hmem : (s₀, t₀) ∈ faceCandidateSet C := by
          rw [faceCandidateSet, Finset.mem_union, ite_eq_left_iff.mpr fun h ↦ absurd hP h]
          refine Or.inr (Finset.mem_image.mpr ⟨t₀, Finset.mem_filter.mpr
            ⟨ht₀_mem_roots, ht₀, ha₀_pos, hs₀_eq.symm ▸ hs₀⟩, ?_⟩)
          exact Prod.ext hs₀_eq rfl
        exact ⟨(s₀, t₀), hmem, hst₀, hmin st hst⟩

/-- Univariate quadratic Bernstein basis polynomials $B_0(r) = (1 - r)^2$,
$B_1(r) = 2 r (1 - r)$, and $B_2(r) = r^2$. -/
def bernsteinQuad (k : Fin 3) (r : ℝ) : ℝ :=
  match k with
  | 0 => (1 - r) ^ 2
  | 1 => 2 * r * (1 - r)
  | 2 => r ^ 2

lemma bernsteinQuad_def (k : Fin 3) (r : ℝ) :
    bernsteinQuad k r =
      match k with
      | 0 => (1 - r) ^ 2
      | 1 => 2 * r * (1 - r)
      | 2 => r ^ 2 := by
  rfl

@[simp, grind =] lemma bernsteinQuad_zero (r : ℝ) : bernsteinQuad 0 r = (1 - r) ^ 2 := by rfl

@[simp, grind =] lemma bernsteinQuad_one (r : ℝ) : bernsteinQuad 1 r = 2 * r * (1 - r) := by rfl

@[simp, grind =] lemma bernsteinQuad_two (r : ℝ) : bernsteinQuad 2 r = r ^ 2 := by rfl

lemma bernsteinQuad_nonneg {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (k : Fin 3) :
    0 ≤ bernsteinQuad k r := by
  fin_cases k
  · exact sq_nonneg (1 - r)
  · exact mul_nonneg (mul_nonneg zero_le_two hr.1) (sub_nonneg.mpr hr.2)
  · exact sq_nonneg r

lemma sum_bernsteinQuad (r : ℝ) : ∑ k : Fin 3, bernsteinQuad k r = 1 := by
  rw [Fin.sum_univ_three]
  simp only [bernsteinQuad_zero, bernsteinQuad_one, bernsteinQuad_two]
  ring

/-- Power-basis coefficient matrix $D$ of $f(s, t) = \sum_{i,j=0}^2 D_{ij} s^i t^j$. -/
def powerCoeffMatrix (C : FaceBiquadraticCoeffs) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![C.c0, C.c1, C.c2;
     C.b0, C.b1, C.b2;
     C.a0, C.a1, 0]

lemma powerCoeffMatrix_def (C : FaceBiquadraticCoeffs) :
    powerCoeffMatrix C = !![C.c0, C.c1, C.c2; C.b0, C.b1, C.b2; C.a0, C.a1, 0] := by
  rfl

/-- Power-to-Bernstein basis conversion matrix $T$. -/
noncomputable def bernsteinConvMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0;
     1, 1 / 2, 0;
     1, 1, 1]

lemma bernsteinConvMatrix_def :
    bernsteinConvMatrix = !![1, 0, 0; 1, 1 / 2, 0; 1, 1, 1] := by
  rfl

/-- Quadratic Bernstein coefficient matrix $\beta = T D T^{\mathsf T}$ of a face polynomial. -/
noncomputable def bernsteinCoeffMatrix (C : FaceBiquadraticCoeffs) : Matrix (Fin 3) (Fin 3) ℝ :=
  bernsteinConvMatrix * powerCoeffMatrix C * bernsteinConvMatrixᵀ

lemma bernsteinCoeffMatrix_def (C : FaceBiquadraticCoeffs) :
    bernsteinCoeffMatrix C = bernsteinConvMatrix * powerCoeffMatrix C * bernsteinConvMatrixᵀ := by
  rfl

/-- Bivariate quadratic Bernstein expansion
$f(s, t) = \sum_{i=0}^2 \sum_{j=0}^2 \beta_{ij} B_i(s) B_j(t)$. -/
theorem evalFacePoly_eq_sum_bernsteinQuad (C : FaceBiquadraticCoeffs) (s t : ℝ) :
    evalFacePoly C s t =
      ∑ i : Fin 3, ∑ j : Fin 3,
        bernsteinCoeffMatrix C i j * bernsteinQuad i s * bernsteinQuad j t := by
  simp [Fin.sum_univ_three, bernsteinCoeffMatrix_def, bernsteinConvMatrix_def,
    powerCoeffMatrix_def, Matrix.mul_apply]
  ring

/-- Bernstein lower bound $L_R := \min_{0 \le i, j \le 2} \beta_{ij}$ on a face. -/
noncomputable def bernsteinLowerBound (C : FaceBiquadraticCoeffs) : ℝ :=
  (Finset.univ : Finset (Fin 3 × Fin 3)).inf' Finset.univ_nonempty
    fun ij ↦ bernsteinCoeffMatrix C ij.1 ij.2

lemma bernsteinLowerBound_def (C : FaceBiquadraticCoeffs) :
    bernsteinLowerBound C =
      (Finset.univ : Finset (Fin 3 × Fin 3)).inf' Finset.univ_nonempty
        fun ij ↦ bernsteinCoeffMatrix C ij.1 ij.2 := by
  rfl

lemma bernsteinLowerBound_le_entry (C : FaceBiquadraticCoeffs) (i j : Fin 3) :
    bernsteinLowerBound C ≤ bernsteinCoeffMatrix C i j :=
  Finset.inf'_le _ (Finset.mem_univ (i, j))

/-- Convex-combination lower bound $L_R \le f(s, t)$ for all $(s, t) \in [0, 1]^2$. -/
theorem bernsteinLowerBound_le_evalFacePoly (C : FaceBiquadraticCoeffs) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    bernsteinLowerBound C ≤ evalFacePoly C s t := by
  rw [evalFacePoly_eq_sum_bernsteinQuad]
  have hsum_one :
      ∑ i : Fin 3, ∑ j : Fin 3,
        bernsteinLowerBound C * (bernsteinQuad i s * bernsteinQuad j t) =
      bernsteinLowerBound C := by
    simp only [← Finset.mul_sum, sum_bernsteinQuad, mul_one]
  rw [← hsum_one]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have hw : 0 ≤ bernsteinQuad i s * bernsteinQuad j t :=
    mul_nonneg (bernsteinQuad_nonneg hs i) (bernsteinQuad_nonneg ht j)
  calc
    bernsteinLowerBound C * (bernsteinQuad i s * bernsteinQuad j t)
        ≤ bernsteinCoeffMatrix C i j * (bernsteinQuad i s * bernsteinQuad j t) :=
      mul_le_mul_of_nonneg_right (bernsteinLowerBound_le_entry C i j) hw
    _ = bernsteinCoeffMatrix C i j * bernsteinQuad i s * bernsteinQuad j t := by ring

/-- Minimum-query Bernstein pruning rule: if an already-evaluated point `p₀ ∈ ∂Q` satisfies
`jacobianDet F p₀ ≤ bernsteinLowerBound (faceCoeffs F i side)`, then no point of face `(i, side)`
has a smaller Jacobian determinant than `p₀`. -/
theorem skip_face_of_ge_bernsteinLowerBound
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hF : IsTrilinearHexMap F)
    {p₀ : EuclideanSpace ℝ (Fin 3)} (i : Fin 3) (side : Bool)
    (hskip : jacobianDet F p₀ ≤ bernsteinLowerBound (faceCoeffs F i side))
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    jacobianDet F p₀ ≤ jacobianDet F (facePoint i side s t) := by
  rw [jacobianDet_facePoint_eq_evalFacePoly hF]
  exact le_trans hskip (bernsteinLowerBound_le_evalFacePoly _ hs ht)

/-- Validity-query Bernstein pruning rule: if `0 < bernsteinLowerBound C`, then the face
polynomial is strictly positive throughout $[0, 1]^2$. -/
theorem pos_on_face_of_pos_bernsteinLowerBound {C : FaceBiquadraticCoeffs}
    (hpos : 0 < bernsteinLowerBound C) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < evalFacePoly C s t :=
  lt_of_lt_of_le hpos (bernsteinLowerBound_le_evalFacePoly C hs ht)

private noncomputable def updateBoundaryCand
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (acc : EuclideanSpace ℝ (Fin 3) × ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) × ℝ :=
  let v := jacobianDet F q
  if v < acc.2 then (q, v) else acc

private noncomputable def faceStep
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (acc : EuclideanSpace ℝ (Fin 3) × ℝ) (face : Fin 3 × Bool) :
    EuclideanSpace ℝ (Fin 3) × ℝ :=
  let C := faceCoeffs F face.1 face.2
  if acc.2 ≤ bernsteinLowerBound C then
    acc
  else
    (faceCandidateSet C).toList.foldl
      (fun acc' st ↦ updateBoundaryCand F acc' (facePoint face.1 face.2 st.1 st.2)) acc

/-- Compute `(p_*, M_*)` minimizing `jacobianDet F` over $\partial Q$ by scanning face
candidates with Bernstein lower-bound pruning. -/
noncomputable def boundaryMinimum
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × ℝ :=
  let faces : List (Fin 3 × Bool) :=
    [(0, false), (0, true), (1, false), (1, true), (2, false), (2, true)]
  let pInit := facePoint 0 false 0 0
  let acc₀ : EuclideanSpace ℝ (Fin 3) × ℝ := (pInit, jacobianDet F pInit)
  faces.foldl (faceStep F) acc₀

private lemma updateBoundaryCand_spec
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    {acc : EuclideanSpace ℝ (Fin 3) × ℝ}
    (hacc : acc.1 ∈ frontier unitCube ∧ jacobianDet F acc.1 = acc.2)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ frontier unitCube) :
    ((updateBoundaryCand F acc q).1 ∈ frontier unitCube ∧
      jacobianDet F (updateBoundaryCand F acc q).1 = (updateBoundaryCand F acc q).2) ∧
      (updateBoundaryCand F acc q).2 ≤ acc.2 ∧
      (updateBoundaryCand F acc q).2 ≤ jacobianDet F q := by
  dsimp [updateBoundaryCand]
  split_ifs with hlt
  · exact ⟨⟨hq, rfl⟩, hlt.le, le_rfl⟩
  · exact ⟨hacc, le_rfl, not_lt.mp hlt⟩

private lemma foldl_updateBoundaryCand_spec
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (L : List (ℝ × ℝ)) (i : Fin 3) (side : Bool)
    (hL : ∀ st ∈ L, st ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    {acc : EuclideanSpace ℝ (Fin 3) × ℝ}
    (hacc : acc.1 ∈ frontier unitCube ∧ jacobianDet F acc.1 = acc.2) :
    let res := L.foldl (fun a st ↦ updateBoundaryCand F a (facePoint i side st.1 st.2)) acc
    (res.1 ∈ frontier unitCube ∧ jacobianDet F res.1 = res.2) ∧
      res.2 ≤ acc.2 ∧
      ∀ st ∈ L, res.2 ≤ jacobianDet F (facePoint i side st.1 st.2) := by
  induction L generalizing acc with
  | nil =>
    exact ⟨hacc, le_rfl, fun _ h ↦ by simp at h⟩
  | cons hd tl ih =>
    have hhd_sq := hL hd (List.mem_cons_self ..)
    have hhd_fr := facePoint_mem_frontier_unitCube i side hhd_sq.1 hhd_sq.2
    obtain ⟨hacc', hle_acc, hle_hd⟩ := updateBoundaryCand_spec F hacc hhd_fr
    obtain ⟨hres, hle_acc', hle_tl⟩ := ih (fun st hst ↦ hL st (List.mem_cons_of_mem _ hst)) hacc'
    refine ⟨hres, le_trans hle_acc' hle_acc, fun st hst ↦ ?_⟩
    rcases List.mem_cons.mp hst with rfl | hmem
    · exact le_trans hle_acc' hle_hd
    · exact hle_tl st hmem

private lemma faceStep_spec
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hF : IsTrilinearHexMap F)
    {acc : EuclideanSpace ℝ (Fin 3) × ℝ}
    (hacc : acc.1 ∈ frontier unitCube ∧ jacobianDet F acc.1 = acc.2)
    (face : Fin 3 × Bool) :
    (faceStep F acc face).1 ∈ frontier unitCube ∧
      jacobianDet F (faceStep F acc face).1 = (faceStep F acc face).2 ∧
      (faceStep F acc face).2 ≤ acc.2 ∧
      ∀ st ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        (faceStep F acc face).2 ≤ jacobianDet F (facePoint face.1 face.2 st.1 st.2) := by
  dsimp [faceStep]
  split_ifs with hskip
  · refine ⟨hacc.1, hacc.2, le_rfl, fun st hst ↦ ?_⟩
    rw [← hacc.2] at hskip ⊢
    exact skip_face_of_ge_bernsteinLowerBound hF face.1 face.2 hskip hst.1 hst.2
  · obtain ⟨⟨hfr, hval⟩, hle_acc, hle_cand⟩ :=
      foldl_updateBoundaryCand_spec F (faceCandidateSet (faceCoeffs F face.1 face.2)).toList
        face.1 face.2
        (fun st hst ↦ faceCandidateSet_subset_square _ (Finset.mem_toList.mp hst)) hacc
    refine ⟨hfr, hval, hle_acc, fun st hst ↦ ?_⟩
    obtain ⟨st₀, hst₀_cand, _, hmin₀⟩ :=
      faceCandidateSet_min_attained (faceCoeffs F face.1 face.2) hst
    have h1 := hle_cand st₀ (Finset.mem_toList.mpr hst₀_cand)
    rw [jacobianDet_facePoint_eq_evalFacePoly hF] at h1 ⊢
    exact le_trans h1 hmin₀

/-- Correctness of the boundary-minimum procedure: for every trilinear hexahedral map `F`,
`(boundaryMinimum F).1` lies on $\partial Q$, `(boundaryMinimum F).2` equals
`jacobianDet F (boundaryMinimum F).1` and is the global minimum of `jacobianDet F` over
$\partial Q$, and `jacobianDet F > 0` on $\partial Q$ if and only if `0 < (boundaryMinimum F).2`. -/
theorem boundaryMinimum_spec
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hF : IsTrilinearHexMap F) :
    (boundaryMinimum F).1 ∈ frontier unitCube ∧
      jacobianDet F (boundaryMinimum F).1 = (boundaryMinimum F).2 ∧
      (∀ r ∈ frontier unitCube, (boundaryMinimum F).2 ≤ jacobianDet F r) ∧
      ((∀ r ∈ frontier unitCube, 0 < jacobianDet F r) ↔ 0 < (boundaryMinimum F).2) := by
  let faces : List (Fin 3 × Bool) :=
    [(0, false), (0, true), (1, false), (1, true), (2, false), (2, true)]
  have hfold : ∀ (L : List (Fin 3 × Bool)) (acc : EuclideanSpace ℝ (Fin 3) × ℝ),
      (acc.1 ∈ frontier unitCube ∧ jacobianDet F acc.1 = acc.2) →
      let res := L.foldl (faceStep F) acc
      (res.1 ∈ frontier unitCube ∧ jacobianDet F res.1 = res.2) ∧
        res.2 ≤ acc.2 ∧
        ∀ face ∈ L, ∀ st ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
          res.2 ≤ jacobianDet F (facePoint face.1 face.2 st.1 st.2) := by
    intro L
    induction L with
    | nil =>
      intro acc hacc
      exact ⟨hacc, le_rfl, fun _ h ↦ by simp at h⟩
    | cons hd tl ih =>
      intro acc hacc
      obtain ⟨h1, h2, hle_acc, hhd⟩ := faceStep_spec hF hacc hd
      obtain ⟨hres, hle_hd, htl⟩ := ih (faceStep F acc hd) ⟨h1, h2⟩
      refine ⟨hres, le_trans hle_hd hle_acc, fun face hface st hst ↦ ?_⟩
      rcases List.mem_cons.mp hface with rfl | hmem
      · exact le_trans hle_hd (hhd st hst)
      · exact htl face hmem st hst
  have hinit_fr : facePoint 0 false 0 0 ∈ frontier unitCube :=
    facePoint_mem_frontier_unitCube 0 false ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩
  obtain ⟨⟨hfr, hval⟩, _, hfaces⟩ :=
    hfold faces (facePoint 0 false 0 0, jacobianDet F (facePoint 0 false 0 0)) ⟨hinit_fr, rfl⟩
  have hall : ∀ r ∈ frontier unitCube, (boundaryMinimum F).2 ≤ jacobianDet F r := by
    intro r hr
    rw [frontier_unitCube_eq_iUnion_faces] at hr
    simp only [mem_iUnion, mem_image, Prod.exists] at hr
    obtain ⟨i, side, s, t, hst, rfl⟩ := hr
    have hmem : (i, side) ∈ faces := by fin_cases i <;> cases side <;> simp [faces]
    exact hfaces (i, side) hmem (s, t) hst
  refine ⟨hfr, hval, hall, ?_⟩
  refine ⟨fun hpos ↦ hval ▸ hpos _ hfr, fun hm r hr ↦ lt_of_lt_of_le hm (hall r hr)⟩

end Papers.arxiv_2609_19926
