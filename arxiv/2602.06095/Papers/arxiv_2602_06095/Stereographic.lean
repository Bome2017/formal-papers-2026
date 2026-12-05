module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaim Goodman-Strauss, Eugene Sargent, "The
   {\em 4DLO} and other tubing models of $S^3$ symmetry", arXiv:2602.06095 (v2),
   https://arxiv.org/abs/2602.06095. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Quaternion
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.Topology.Homeomorph.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Stereographic

/-!
# Equatorial Stereographic Projection and Great-Circle Tubing Plans

This module formalizes equatorial stereographic projection from the punctured unit sphere
$S^n \setminus \{N\}$ onto $\mathbb{R}^n$ under standard Lean axioms, together with its
quaternionic specialization $S^3 \setminus \{-\mathbf{1}\} \to \mathbb{R}^3$ and the Euclidean
circle geometry of the projected polytope plans.

## Main declarations

* `Papers.«arxiv-2602.06095».southPole`, `Papers.«arxiv-2602.06095».equatorialStereo`,
  `Papers.«arxiv-2602.06095».equatorialStereoInv`,
  `Papers.«arxiv-2602.06095».equatorialStereoHomeomorph`: equatorial stereographic projection and
  its homeomorphism $S^n \setminus \{\mathrm{southPole}(n)\} \simeq_t \mathbb{R}^n$.
* `Papers.«arxiv-2602.06095».mem_affineSpan_southPole_and_last_eq_zero_iff`: line–hyperplane
  intersection characterization of equatorial stereographic projection.
* `Papers.«arxiv-2602.06095».inner_fderiv_equatorialStereoInv`,
  `Papers.«arxiv-2602.06095».inner_fderiv_equatorialStereo`,
  `Papers.«arxiv-2602.06095».angle_fderiv_equatorialStereo`: conformality and angle preservation.
* `Papers.«arxiv-2602.06095».equatorialStereo_image_hyperplane_through_southPole`,
  `Papers.«arxiv-2602.06095».equatorialStereo_image_hyperplane_not_through_southPole`: circle/sphere
  and hyperplane preservation, specialized on $S^2$ to the spherical octahedron.
* `Papers.«arxiv-2602.06095».quatToEuclidean4`, `Papers.«arxiv-2602.06095».quatStereo`,
  `Papers.«arxiv-2602.06095».quatStereo_greatCircle_dist_center`,
  `Papers.«arxiv-2602.06095».quatStereo_greatCircle_through_poles_eq_span`: quaternionic
  stereographic projection, nested cubes, great-circle radius formula, and polytope plan circles.

## Source correspondence

* `4DLO_bridges.tex` (`arXiv:2602.06095v2`), lines 135 and
  141–148, and Figure 3 (`figures/stereoprojectocta.png`): stereographic projection in dimension
  $n + 1$, line–hyperplane intersection, angle and circle preservation, and spherical octahedron.
* `4DLO_bridges.tex` (`arXiv:2602.06095v2`), lines 179, 185–186,
  and 293, Figure 6 (`figures/96cellsRenderingsE.jpg`), and Figure 8 (`figures/diagram.eps`):
  quaternionic coordinates on $S^3$, unit imaginary sphere, nested tesseract cubes, and projected
  plan circles of radii $\sqrt{3}$, $1$, $\sqrt{2}$, and $\sqrt{3/2}$.
-/

public section

noncomputable section

open scoped InnerProductSpace Quaternion

namespace Papers.arxiv_2602_06095

/-! ### Equatorial Stereographic Projection in Dimension `n + 1` -/

private theorem eq_of_sq_eq_sq_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 = y ^ 2) :
    x = y := by nlinarith

/-- The south pole $(0, \dots, 0, -1) \in \mathbb{R}^{n+1}$. -/
def southPole (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  -EuclideanSpace.single (Fin.last n) (1 : ℝ)

theorem southPole_def (n : ℕ) : southPole n = -EuclideanSpace.single (Fin.last n) (1 : ℝ) := by rfl

@[simp, grind =]
theorem southPole_castSucc (n : ℕ) (i : Fin n) : southPole n (Fin.castSucc i) = 0 := by
  simp [southPole, Fin.castSucc_ne_last]

@[simp, grind =]
theorem southPole_last (n : ℕ) : southPole n (Fin.last n) = -1 := by simp [southPole]

/-- The south pole has unit Euclidean norm. -/
@[simp]
theorem norm_southPole (n : ℕ) : ‖southPole n‖ = 1 := by
  rw [southPole, norm_neg]; exact EuclideanSpace.orthonormal_single.norm_eq_one (Fin.last n)

/-- The south pole lies on the unit sphere in $\mathbb{R}^{n+1}$. -/
theorem southPole_mem_sphere (n : ℕ) :
    southPole n ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by simp

@[simp]
private theorem inner_southPole_left {n : ℕ} (p : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪southPole n, p⟫_ℝ = -p (Fin.last n) := by simp [southPole, EuclideanSpace.inner_single_left]

@[simp]
private theorem inner_southPole_right {n : ℕ} (p : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪p, southPole n⟫_ℝ = -p (Fin.last n) := by rw [real_inner_comm, inner_southPole_left]

/-- Orthogonal projection onto the first $n$ coordinates $\mathbb{R}^{n+1} \to \mathbb{R}^n$. -/
def projEquatorial {n : ℕ} (p : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => p (Fin.castSucc i)

theorem projEquatorial_def {n : ℕ} (p : EuclideanSpace ℝ (Fin (n + 1))) :
    projEquatorial p = WithLp.toLp 2 fun i => p (Fin.castSucc i) := by rfl

@[simp, grind =]
theorem projEquatorial_apply {n : ℕ} (p : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) :
    projEquatorial p i = p (Fin.castSucc i) := by rfl

/-- Isometric inclusion of $\mathbb{R}^n$ as the equatorial hyperplane $\{p \mid p_n = 0\}$. -/
def embedEquatorial {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.snoc y.ofLp 0)

theorem embedEquatorial_def {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    embedEquatorial y = WithLp.toLp 2 (Fin.snoc y.ofLp 0) := by rfl

@[simp, grind =]
theorem embedEquatorial_castSucc {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    embedEquatorial y (Fin.castSucc i) = y i := by simp [embedEquatorial]

@[simp, grind =]
theorem embedEquatorial_last {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    embedEquatorial y (Fin.last n) = 0 := by simp [embedEquatorial]

@[simp]
theorem projEquatorial_embedEquatorial {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    projEquatorial (embedEquatorial y) = y := by ext i; simp

private theorem norm_sq_eq_projEquatorial_add_last {n : ℕ} (p : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖p‖ ^ 2 = ‖projEquatorial p‖ ^ 2 + p (Fin.last n) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]; rfl

private theorem inner_eq_projEquatorial_add_last {n : ℕ} (p q : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪p, q⟫_ℝ = ⟪projEquatorial p, projEquatorial q⟫_ℝ + p (Fin.last n) * q (Fin.last n) := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]; simp [mul_comm]

/-- Equatorial inclusion preserves the Euclidean norm. -/
@[simp]
theorem norm_embedEquatorial {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    ‖embedEquatorial y‖ = ‖y‖ := by
  refine eq_of_sq_eq_sq_nonneg (norm_nonneg _) (norm_nonneg _) ?_
  rw [norm_sq_eq_projEquatorial_add_last]; simp

private def embedEquatorialLI (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toFun := embedEquatorial
  map_add' x y := by ext k; refine Fin.lastCases ?_ (fun i => ?_) k <;> simp
  map_smul' r x := by ext k; refine Fin.lastCases ?_ (fun i => ?_) k <;> simp
  norm_map' := norm_embedEquatorial

@[simp]
private theorem embedEquatorialLI_apply {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    embedEquatorialLI n y = embedEquatorial y := rfl

/-- Orthogonal projection onto the first $n$ coordinates as a continuous linear map. -/
def projEquatorialCLM (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := projEquatorial, map_add' := fun _ _ => by ext; simp,
      map_smul' := fun _ _ => by ext; simp }

theorem projEquatorialCLM_def (n : ℕ) :
    projEquatorialCLM n = LinearMap.toContinuousLinearMap
      { toFun := projEquatorial, map_add' := fun _ _ => by ext; simp,
        map_smul' := fun _ _ => by ext; simp } := by rfl

@[simp, grind =]
theorem projEquatorialCLM_apply {n : ℕ} (p : EuclideanSpace ℝ (Fin (n + 1))) :
    projEquatorialCLM n p = projEquatorial p := by rfl

/-- Every point on $S^n$ distinct from the south pole satisfies $0 < 1 + p_n$. -/
theorem one_add_last_pos_of_mem_sphere_ne_southPole {n : ℕ} {p : EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (hp_ne : p ≠ southPole n) :
    0 < 1 + p (Fin.last n) := by
  have hnorm : ‖p‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp hp, one_pow]
  rw [norm_sq_eq_projEquatorial_add_last] at hnorm
  have hge : -1 ≤ p (Fin.last n) := by nlinarith [sq_nonneg ‖projEquatorial p‖]
  rcases lt_or_eq_of_le hge with hlt | heq
  · linarith
  · exfalso; apply hp_ne
    have hp0 : projEquatorial p = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖projEquatorial p‖]))
    ext k; refine Fin.lastCases ?_ (fun i => ?_) k
    · simp [← heq]
    · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i) hp0

/-- The stereographic denominator $1 + p_n$ is nonzero on the punctured unit sphere. -/
theorem one_add_last_ne_zero_of_mem_sphere_ne_southPole {n : ℕ}
    {p : EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (hp_ne : p ≠ southPole n) :
    1 + p (Fin.last n) ≠ 0 :=
  (one_add_last_pos_of_mem_sphere_ne_southPole hp hp_ne).ne'

/-- Equatorial stereographic projection $\mathbb{R}^{n+1} \to \mathbb{R}^n$ from
$\mathrm{southPole}(n)$, sending $p$ to $(p_0, \dots, p_{n-1}) / (1 + p_n)$. -/
def equatorialStereo {n : ℕ} (p : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => p (Fin.castSucc i) / (1 + p (Fin.last n))

theorem equatorialStereo_def {n : ℕ} (p : EuclideanSpace ℝ (Fin (n + 1))) :
    equatorialStereo p = WithLp.toLp 2 fun i => p (Fin.castSucc i) / (1 + p (Fin.last n)) := by rfl

@[simp, grind =]
theorem equatorialStereo_apply {n : ℕ} (p : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) :
    equatorialStereo p i = p (Fin.castSucc i) / (1 + p (Fin.last n)) := by rfl

private theorem equatorialStereo_eq_smul_projEquatorial {n : ℕ}
    (p : EuclideanSpace ℝ (Fin (n + 1))) :
    equatorialStereo p = (1 + p (Fin.last n))⁻¹ • projEquatorial p := by
  ext i; simp [div_eq_inv_mul]

/-- Squared norm of `equatorialStereo p` on the punctured unit sphere. -/
theorem norm_sq_equatorialStereo {n : ℕ} {p : EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (hp_ne : p ≠ southPole n) :
    ‖equatorialStereo p‖ ^ 2 = (1 - p (Fin.last n)) / (1 + p (Fin.last n)) := by
  have hw := one_add_last_ne_zero_of_mem_sphere_ne_southPole hp hp_ne
  have hnorm : ‖projEquatorial p‖ ^ 2 + p (Fin.last n) ^ 2 = 1 := by
    rw [← norm_sq_eq_projEquatorial_add_last, mem_sphere_zero_iff_norm.mp hp, one_pow]
  rw [equatorialStereo_eq_smul_projEquatorial, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hsub : ‖projEquatorial p‖ ^ 2 = (1 - p (Fin.last n)) * (1 + p (Fin.last n)) := by
    nlinarith
  rw [hsub]; field_simp

/-- Inverse equatorial stereographic projection $\mathbb{R}^n \to \mathbb{R}^{n+1}$, sending $y$ to
$(2 y / (1 + \|y\|^2), (1 - \|y\|^2) / (1 + \|y\|^2))$. -/
def equatorialStereoInv {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.snoc (fun i => 2 * y i / (1 + ‖y‖ ^ 2)) ((1 - ‖y‖ ^ 2) / (1 + ‖y‖ ^ 2)))

theorem equatorialStereoInv_def {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    equatorialStereoInv y = WithLp.toLp 2
      (Fin.snoc (fun i => 2 * y i / (1 + ‖y‖ ^ 2)) ((1 - ‖y‖ ^ 2) / (1 + ‖y‖ ^ 2))) := by rfl

@[simp, grind =]
theorem equatorialStereoInv_castSucc {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    equatorialStereoInv y (Fin.castSucc i) = 2 * y i / (1 + ‖y‖ ^ 2) := by
  simp [equatorialStereoInv]

@[simp, grind =]
theorem equatorialStereoInv_last {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    equatorialStereoInv y (Fin.last n) = (1 - ‖y‖ ^ 2) / (1 + ‖y‖ ^ 2) := by
  simp [equatorialStereoInv]

private theorem equatorialStereoInv_eq_stereoInvFunAux {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    equatorialStereoInv y = stereoInvFunAux (southPole n) ((2 : ℝ) • embedEquatorialLI n y) := by
  have hden : 1 + ‖y‖ ^ 2 ≠ 0 := by positivity
  have hnorm : ‖(2 : ℝ) • embedEquatorial y‖ ^ 2 = 4 * ‖y‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_embedEquatorial]; ring
  ext k; refine Fin.lastCases ?_ (fun i => ?_) k
  · simp only [equatorialStereoInv_last, stereoInvFunAux_apply, embedEquatorialLI_apply,
      PiLp.smul_apply, PiLp.add_apply, embedEquatorial_last, southPole_last, smul_eq_mul, hnorm]
    field_simp; ring
  · simp only [equatorialStereoInv_castSucc, stereoInvFunAux_apply, embedEquatorialLI_apply,
      PiLp.smul_apply, PiLp.add_apply, embedEquatorial_castSucc, southPole_castSucc, smul_eq_mul,
      hnorm]
    field_simp; ring

private theorem one_add_equatorialStereoInv_last {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    1 + equatorialStereoInv y (Fin.last n) = 2 / (1 + ‖y‖ ^ 2) := by
  have hden : 1 + ‖y‖ ^ 2 ≠ 0 := by positivity
  rw [equatorialStereoInv_last]; field_simp; ring

/-- Inverse equatorial stereographic projection lands on the unit sphere $S^n$. -/
theorem equatorialStereoInv_mem_sphere {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    equatorialStereoInv y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
  have hden : 1 + ‖y‖ ^ 2 ≠ 0 := by positivity
  have hproj : projEquatorial (equatorialStereoInv y) = (2 / (1 + ‖y‖ ^ 2)) • y := by
    ext i; simp only [projEquatorial_apply, equatorialStereoInv_castSucc, PiLp.smul_apply,
      smul_eq_mul]; ring
  rw [mem_sphere_zero_iff_norm]
  refine eq_of_sq_eq_sq_nonneg (norm_nonneg _) zero_le_one ?_
  rw [norm_sq_eq_projEquatorial_add_last, hproj, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    equatorialStereoInv_last]
  field_simp; ring

/-- Inverse equatorial stereographic projection never hits the south pole. -/
theorem equatorialStereoInv_ne_southPole {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    equatorialStereoInv y ≠ southPole n := by
  intro h
  have hlast := congrArg (fun p : EuclideanSpace ℝ (Fin (n + 1)) => 1 + p (Fin.last n)) h
  simp only [one_add_equatorialStereoInv_last, southPole_last, add_neg_cancel] at hlast
  linarith [show (0 : ℝ) < 2 / (1 + ‖y‖ ^ 2) by positivity]

/-- Left-inverse identity for equatorial stereographic projection on $S^n \setminus \{N\}$. -/
theorem equatorialStereo_left_inv {n : ℕ} {p : EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (hp_ne : p ≠ southPole n) :
    equatorialStereoInv (equatorialStereo p) = p := by
  have hw := one_add_last_ne_zero_of_mem_sphere_ne_southPole hp hp_ne
  have hnsq := norm_sq_equatorialStereo hp hp_ne
  ext k; refine Fin.lastCases ?_ (fun i => ?_) k
  · rw [equatorialStereoInv_last, hnsq]; field_simp; ring
  · rw [equatorialStereoInv_castSucc, equatorialStereo_apply, hnsq]; field_simp; ring

/-- Right-inverse identity for equatorial stereographic projection on $\mathbb{R}^n$. -/
@[simp]
theorem equatorialStereo_right_inv {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    equatorialStereo (equatorialStereoInv y) = y := by
  have hden : 1 + ‖y‖ ^ 2 ≠ 0 := by positivity
  ext i; rw [equatorialStereo_apply, one_add_equatorialStereoInv_last, equatorialStereoInv_castSucc]
  field_simp

/-- Equatorial stereographic projection as a homeomorphism between the punctured unit sphere
$S^n \setminus \{\mathrm{southPole}(n)\}$ and $\mathbb{R}^n$. -/
def equatorialStereoHomeomorph (n : ℕ) :
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 //
      (p : EuclideanSpace ℝ (Fin (n + 1))) ≠ southPole n} ≃ₜ EuclideanSpace ℝ (Fin n) where
  toFun q := equatorialStereo (q.1 : EuclideanSpace ℝ (Fin (n + 1)))
  invFun y := ⟨⟨equatorialStereoInv y, equatorialStereoInv_mem_sphere y⟩,
    equatorialStereoInv_ne_southPole y⟩
  left_inv q := by ext1; ext1; exact equatorialStereo_left_inv q.1.2 q.2
  right_inv := equatorialStereo_right_inv
  continuous_toFun := by
    have hfun : (fun q : {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 //
          (p : EuclideanSpace ℝ (Fin (n + 1))) ≠ southPole n} =>
        equatorialStereo (q.1 : EuclideanSpace ℝ (Fin (n + 1)))) =
        fun q => ((1 : ℝ) + (q.1 : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n))⁻¹ •
          projEquatorialCLM n (q.1 : EuclideanSpace ℝ (Fin (n + 1))) := by
      ext q i; simp [equatorialStereo_eq_smul_projEquatorial]
    rw [hfun]
    have hcv : Continuous (fun q : {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 //
        (p : EuclideanSpace ℝ (Fin (n + 1))) ≠ southPole n} =>
        (q.1 : EuclideanSpace ℝ (Fin (n + 1)))) :=
      continuous_subtype_val.comp continuous_subtype_val
    refine (Continuous.inv₀ (continuous_const.add ?_) (fun q =>
      one_add_last_ne_zero_of_mem_sphere_ne_southPole q.1.2 q.2)).smul
      ((projEquatorialCLM n).continuous.comp hcv)
    exact (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n)).continuous.comp hcv
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    rw [show (equatorialStereoInv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) =
      fun y => stereoInvFunAux (southPole n) ((2 : ℝ) • embedEquatorialLI n y) from
      funext equatorialStereoInv_eq_stereoInvFunAux]
    exact (contDiff_stereoInvFunAux (m := 0)).continuous.comp
      ((continuous_const (y := (2 : ℝ))).smul (embedEquatorialLI n).continuous)

@[simp, grind =]
theorem equatorialStereoHomeomorph_apply {n : ℕ}
    (q : {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 //
      (p : EuclideanSpace ℝ (Fin (n + 1))) ≠ southPole n}) :
    equatorialStereoHomeomorph n q = equatorialStereo (q.1 : EuclideanSpace ℝ (Fin (n + 1))) := by
  rfl

@[simp, grind =]
theorem equatorialStereoHomeomorph_symm_apply {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    (((equatorialStereoHomeomorph n).symm y :
        {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 //
          (p : EuclideanSpace ℝ (Fin (n + 1))) ≠ southPole n}).1 :
      EuclideanSpace ℝ (Fin (n + 1))) = equatorialStereoInv y := by rfl

/-- Geometric line–hyperplane characterization: for $p \in S^n \setminus \{\mathrm{southPole}(n)\}$,
the affine line through $\mathrm{southPole}(n)$ and $p$ meets $\{q \mid q_n = 0\}$ at the unique
point `embedEquatorial (equatorialStereo p)`. -/
theorem mem_affineSpan_southPole_and_last_eq_zero_iff {n : ℕ}
    {p : EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (hp_ne : p ≠ southPole n) (q : EuclideanSpace ℝ (Fin (n + 1))) :
    q ∈ affineSpan ℝ ({southPole n, p} : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧
        q (Fin.last n) = 0 ↔ q = embedEquatorial (equatorialStereo p) := by
  have hw := one_add_last_ne_zero_of_mem_sphere_ne_southPole hp hp_ne
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨⟨r, rfl⟩, hlast⟩
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
      southPole_last, smul_eq_mul] at hlast
    have hr : r = (1 + p (Fin.last n))⁻¹ := eq_inv_of_mul_eq_one_left (by linarith)
    ext k; refine Fin.lastCases ?_ (fun i => ?_) k
    · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
        southPole_last, embedEquatorial_last, smul_eq_mul, hr]; field_simp; ring
    · simp [AffineMap.lineMap_apply_module, hr, div_eq_inv_mul]
  · rintro rfl
    refine ⟨⟨(1 + p (Fin.last n))⁻¹, ?_⟩, embedEquatorial_last _⟩
    ext k; refine Fin.lastCases ?_ (fun i => ?_) k
    · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
        southPole_last, embedEquatorial_last, smul_eq_mul]; field_simp; ring
    · simp [AffineMap.lineMap_apply_module, div_eq_inv_mul]

/-! ### Conformality, Sphere/Hyperplane Preservation, and Spherical Octahedron -/

/-- Fréchet differentiability of `equatorialStereoInv` at every $y \in \mathbb{R}^n$. -/
theorem hasFDerivAt_equatorialStereoInv {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt equatorialStereoInv (fderiv ℝ equatorialStereoInv y) y := by
  have hdiff : DifferentiableAt ℝ equatorialStereoInv y := by
    rw [show (equatorialStereoInv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) =
      fun w => stereoInvFunAux (southPole n) ((2 : ℝ) • embedEquatorialLI n w) from
      funext equatorialStereoInv_eq_stereoInvFunAux]
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
      (2 : ℝ) • (embedEquatorialLI n).toContinuousLinearMap
    exact ((contDiff_stereoInvFunAux (m := 1)).differentiable one_ne_zero (L y)).comp y
      L.differentiableAt
  exact hdiff.hasFDerivAt

/-- Conformality of inverse equatorial stereographic projection: its differential scales the
Euclidean inner product by $(2 / (1 + \|y\|^2))^2$. -/
theorem inner_fderiv_equatorialStereoInv {n : ℕ} (y a b : EuclideanSpace ℝ (Fin n)) :
    ⟪fderiv ℝ equatorialStereoInv y a, fderiv ℝ equatorialStereoInv y b⟫_ℝ =
      (2 / (1 + ‖y‖ ^ 2)) ^ 2 * ⟪a, b⟫_ℝ := by
  rw [show (equatorialStereoInv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) =
    fun w => stereoInvFunAux (southPole n) ((2 : ℝ) • embedEquatorialLI n w) from
    funext equatorialStereoInv_eq_stereoInvFunAux]
  refine TauCeti.inner_fderiv_stereoInvFunAux_two_smul (norm_southPole n)
    (embedEquatorialLI n) (fun c => ?_) y a b
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left]; simp

/-- Inverse equatorial stereographic projection preserves unoriented angles between vectors. -/
theorem angle_fderiv_equatorialStereoInv {n : ℕ} (y a b : EuclideanSpace ℝ (Fin n)) :
    InnerProductGeometry.angle (fderiv ℝ equatorialStereoInv y a)
      (fderiv ℝ equatorialStereoInv y b) = InnerProductGeometry.angle a b := by
  set s : ℝ := 2 / (1 + ‖y‖ ^ 2)
  have hs_pos : 0 < s := by positivity
  have hna : ‖fderiv ℝ equatorialStereoInv y a‖ = s * ‖a‖ :=
    eq_of_sq_eq_sq_nonneg (norm_nonneg _) (by positivity) (by
      rw [← real_inner_self_eq_norm_sq, inner_fderiv_equatorialStereoInv,
        real_inner_self_eq_norm_sq, mul_pow])
  have hnb : ‖fderiv ℝ equatorialStereoInv y b‖ = s * ‖b‖ :=
    eq_of_sq_eq_sq_nonneg (norm_nonneg _) (by positivity) (by
      rw [← real_inner_self_eq_norm_sq, inner_fderiv_equatorialStereoInv,
        real_inner_self_eq_norm_sq, mul_pow])
  rw [InnerProductGeometry.angle, InnerProductGeometry.angle,
    inner_fderiv_equatorialStereoInv, hna, hnb,
    show s * ‖a‖ * (s * ‖b‖) = s ^ 2 * (‖a‖ * ‖b‖) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 hs_pos.ne')]

/-- Explicit continuous linear map for the Fréchet derivative of `equatorialStereo` at $p$. -/
def equatorialStereoFDeriv {n : ℕ} (p : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (1 + p (Fin.last n))⁻¹ • projEquatorialCLM n -
    ((1 + p (Fin.last n)) ^ 2)⁻¹ •
      (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n)).smulRight (projEquatorial p)

theorem equatorialStereoFDeriv_def {n : ℕ} (p : EuclideanSpace ℝ (Fin (n + 1))) :
    equatorialStereoFDeriv p = (1 + p (Fin.last n))⁻¹ • projEquatorialCLM n -
      ((1 + p (Fin.last n)) ^ 2)⁻¹ •
        (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n)).smulRight (projEquatorial p) := by rfl

@[simp, grind =]
theorem equatorialStereoFDeriv_apply {n : ℕ} (p u : EuclideanSpace ℝ (Fin (n + 1))) :
    equatorialStereoFDeriv p u =
      (1 + p (Fin.last n))⁻¹ • projEquatorial u -
        (u (Fin.last n) / (1 + p (Fin.last n)) ^ 2) • projEquatorial p := by
  ext i
  simp only [equatorialStereoFDeriv, FunLike.coe_sub, Pi.sub_apply,
    FunLike.coe_smul, Pi.smul_apply, projEquatorialCLM_apply,
    ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

/-- Fréchet derivative of `equatorialStereo` away from the hyperplane $1 + p_n = 0$. -/
theorem hasFDerivAt_equatorialStereo {n : ℕ} {p : EuclideanSpace ℝ (Fin (n + 1))}
    (hw : 1 + p (Fin.last n) ≠ 0) :
    HasFDerivAt equatorialStereo (equatorialStereoFDeriv p) p := by
  let Llast : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n)
  have hlast : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (n + 1)) => 1 + x (Fin.last n))
      Llast p := by
    have h0 := (hasFDerivAt_const (1 : ℝ) p).add Llast.hasFDerivAt
    rw [zero_add] at h0; exact h0
  have hinv : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (n + 1)) => (1 + x (Fin.last n))⁻¹)
      (-(((1 + p (Fin.last n)) ^ 2)⁻¹ • Llast)) p := by
    refine ((hasDerivAt_inv hw).comp_hasFDerivAt p hlast).congr_fderiv ?_
    ext u; simp [Llast]
  have hprod := hinv.smul (projEquatorialCLM n).hasFDerivAt
  rw [show (equatorialStereo : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin n)) =
    fun x => (1 + x (Fin.last n))⁻¹ • projEquatorialCLM n x by
    ext x i; simp [equatorialStereo_eq_smul_projEquatorial]]
  refine hprod.congr_fderiv ?_
  ext u i
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.smulRight_apply, FunLike.coe_neg,
    Pi.neg_apply, Llast, EuclideanSpace.coe_proj, projEquatorialCLM_apply,
    equatorialStereoFDeriv_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Conformality of forward equatorial stereographic projection on tangent spaces of $S^n$: for
$p \in S^n \setminus \{N\}$ and tangent vectors $u, v$ orthogonal to $p$, the differential scales
inner products by $(1 / (1 + p_n))^2$. -/
theorem inner_fderiv_equatorialStereo {n : ℕ} {p u v : EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (hp_ne : p ≠ southPole n)
    (hu : ⟪p, u⟫_ℝ = 0) (hv : ⟪p, v⟫_ℝ = 0) :
    ⟪fderiv ℝ equatorialStereo p u, fderiv ℝ equatorialStereo p v⟫_ℝ =
      (1 / (1 + p (Fin.last n))) ^ 2 * ⟪u, v⟫_ℝ := by
  have hw := one_add_last_ne_zero_of_mem_sphere_ne_southPole hp hp_ne
  rw [(hasFDerivAt_equatorialStereo hw).fderiv, equatorialStereoFDeriv_apply,
    equatorialStereoFDeriv_apply]
  have hp_norm : ‖projEquatorial p‖ ^ 2 = 1 - p (Fin.last n) ^ 2 := by
    have h := norm_sq_eq_projEquatorial_add_last p
    rw [mem_sphere_zero_iff_norm.mp hp, one_pow] at h; linarith
  have hup : ⟪projEquatorial u, projEquatorial p⟫_ℝ = -p (Fin.last n) * u (Fin.last n) := by
    rw [real_inner_comm]; rw [inner_eq_projEquatorial_add_last] at hu; linarith
  have hpv : ⟪projEquatorial p, projEquatorial v⟫_ℝ = -p (Fin.last n) * v (Fin.last n) := by
    rw [inner_eq_projEquatorial_add_last] at hv; linarith
  have huv_split := inner_eq_projEquatorial_add_last u v
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hp_norm, hup, hpv, huv_split]
  field_simp; ring

/-- Equatorial stereographic projection preserves unoriented angles between tangent vectors to the
unit sphere. -/
theorem angle_fderiv_equatorialStereo {n : ℕ} {p u v : EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (hp_ne : p ≠ southPole n)
    (hu : ⟪p, u⟫_ℝ = 0) (hv : ⟪p, v⟫_ℝ = 0) :
    InnerProductGeometry.angle (fderiv ℝ equatorialStereo p u)
      (fderiv ℝ equatorialStereo p v) = InnerProductGeometry.angle u v := by
  have hw_pos := one_add_last_pos_of_mem_sphere_ne_southPole hp hp_ne
  set s : ℝ := 1 / (1 + p (Fin.last n))
  have hs_pos : 0 < s := by positivity
  have hnu : ‖fderiv ℝ equatorialStereo p u‖ = s * ‖u‖ :=
    eq_of_sq_eq_sq_nonneg (norm_nonneg _) (by positivity) (by
      rw [← real_inner_self_eq_norm_sq, inner_fderiv_equatorialStereo hp hp_ne hu hu,
        real_inner_self_eq_norm_sq, mul_pow])
  have hnv : ‖fderiv ℝ equatorialStereo p v‖ = s * ‖v‖ :=
    eq_of_sq_eq_sq_nonneg (norm_nonneg _) (by positivity) (by
      rw [← real_inner_self_eq_norm_sq, inner_fderiv_equatorialStereo hp hp_ne hv hv,
        real_inner_self_eq_norm_sq, mul_pow])
  rw [InnerProductGeometry.angle, InnerProductGeometry.angle,
    inner_fderiv_equatorialStereo hp hp_ne hu hv, hnu, hnv,
    show s * ‖u‖ * (s * ‖v‖) = s ^ 2 * (‖u‖ * ‖v‖) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 hs_pos.ne')]

private theorem mem_equatorialStereo_image_puncturedSphere_inter_iff {n : ℕ}
    (H : Set (EuclideanSpace ℝ (Fin (n + 1)))) (y : EuclideanSpace ℝ (Fin n)) :
    y ∈ equatorialStereo ''
      ({p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 | p ≠ southPole n} ∩ H) ↔
      equatorialStereoInv y ∈ H := by
  constructor
  · rintro ⟨p, ⟨⟨hp_sph, hp_ne⟩, hpH⟩, rfl⟩; rwa [equatorialStereo_left_inv hp_sph hp_ne]
  · intro hy
    exact ⟨equatorialStereoInv y,
      ⟨⟨equatorialStereoInv_mem_sphere y, equatorialStereoInv_ne_southPole y⟩, hy⟩,
      equatorialStereo_right_inv y⟩

private theorem inner_equatorialStereoInv_eq_iff {n : ℕ}
    (a : EuclideanSpace ℝ (Fin (n + 1))) (c : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ⟪a, equatorialStereoInv y⟫_ℝ = c ↔
      (c + a (Fin.last n)) * ‖y‖ ^ 2 - 2 * ⟪projEquatorial a, y⟫_ℝ +
        (c - a (Fin.last n)) = 0 := by
  have hden : 1 + ‖y‖ ^ 2 ≠ 0 := by positivity
  have hproj : projEquatorial (equatorialStereoInv y) = (2 / (1 + ‖y‖ ^ 2)) • y := by
    ext i; simp only [projEquatorial_apply, equatorialStereoInv_castSucc, PiLp.smul_apply,
      smul_eq_mul]; ring
  rw [inner_eq_projEquatorial_add_last, hproj, real_inner_smul_right, equatorialStereoInv_last]
  constructor <;> intro h
  · have hmul := congrArg (· * (1 + ‖y‖ ^ 2)) h
    have hsimp : (2 / (1 + ‖y‖ ^ 2) * ⟪projEquatorial a, y⟫_ℝ +
        a (Fin.last n) * ((1 - ‖y‖ ^ 2) / (1 + ‖y‖ ^ 2))) * (1 + ‖y‖ ^ 2) =
        2 * ⟪projEquatorial a, y⟫_ℝ + a (Fin.last n) * (1 - ‖y‖ ^ 2) := by field_simp
    linarith
  · field_simp; linarith

/-- Hyperplane slices of $S^n$ passing through the south pole project onto affine hyperplanes in
$\mathbb{R}^n$. -/
theorem equatorialStereo_image_hyperplane_through_southPole {n : ℕ}
    (a : EuclideanSpace ℝ (Fin (n + 1))) (c : ℝ)
    (hs : southPole n ∈ {p : EuclideanSpace ℝ (Fin (n + 1)) | ⟪a, p⟫_ℝ = c}) :
    equatorialStereo ''
      ({p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 | p ≠ southPole n} ∩
        {p | ⟪a, p⟫_ℝ = c}) =
      {y : EuclideanSpace ℝ (Fin n) | ⟪projEquatorial a, y⟫_ℝ = c} := by
  have hlast : a (Fin.last n) = -c := by
    simp only [Set.mem_ofPred_eq, inner_southPole_right] at hs; linarith
  ext y
  rw [mem_equatorialStereo_image_puncturedSphere_inter_iff, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
    inner_equatorialStereoInv_eq_iff, hlast]
  constructor <;> intro h <;> linarith

/-- Hyperplane slices of $S^n$ avoiding the south pole and intersecting $S^n$ nontrivially project
onto Euclidean spheres in $\mathbb{R}^n$. -/
theorem equatorialStereo_image_hyperplane_not_through_southPole {n : ℕ}
    (a : EuclideanSpace ℝ (Fin (n + 1))) (c : ℝ)
    (hs : southPole n ∉ {p : EuclideanSpace ℝ (Fin (n + 1)) | ⟪a, p⟫_ℝ = c})
    (hc : c ^ 2 < ‖a‖ ^ 2) :
    equatorialStereo ''
      ({p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 | p ≠ southPole n} ∩
        {p | ⟪a, p⟫_ℝ = c}) =
      Metric.sphere ((1 / (c + a (Fin.last n))) • projEquatorial a)
        (Real.sqrt (‖a‖ ^ 2 - c ^ 2) / |c + a (Fin.last n)|) := by
  have hd : c + a (Fin.last n) ≠ 0 := by
    intro h0; apply hs; simp only [Set.mem_ofPred_eq, inner_southPole_right]; linarith
  have hsub_nonneg : 0 ≤ ‖a‖ ^ 2 - c ^ 2 := by linarith
  set y₀ : EuclideanSpace ℝ (Fin n) := (1 / (c + a (Fin.last n))) • projEquatorial a
  set r : ℝ := Real.sqrt (‖a‖ ^ 2 - c ^ 2) / |c + a (Fin.last n)|
  have hr_sq : r ^ 2 = (‖a‖ ^ 2 - c ^ 2) / (c + a (Fin.last n)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hsub_nonneg, sq_abs]
  have ha_sq := norm_sq_eq_projEquatorial_add_last a
  ext y
  rw [mem_equatorialStereo_image_puncturedSphere_inter_iff, Set.mem_ofPred_eq,
    inner_equatorialStereoInv_eq_iff, Metric.mem_sphere, dist_eq_norm]
  have hnorm_diff : ‖y - y₀‖ ^ 2 =
      ‖y‖ ^ 2 - 2 / (c + a (Fin.last n)) * ⟪projEquatorial a, y⟫_ℝ +
        ‖projEquatorial a‖ ^ 2 / (c + a (Fin.last n)) ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right,
      real_inner_comm y]
    field_simp
  constructor
  · intro hquad
    refine eq_of_sq_eq_sq_nonneg (norm_nonneg _) (by positivity) ?_
    have hquad_mul := congrArg ((c + a (Fin.last n)) * ·) hquad
    rw [hnorm_diff, hr_sq, ha_sq]
    field_simp
    linarith [show (c + a (Fin.last n)) *
      ((c + a (Fin.last n)) * ‖y‖ ^ 2 - 2 * ⟪projEquatorial a, y⟫_ℝ + (c - a (Fin.last n))) =
      (c + a (Fin.last n)) ^ 2 * ‖y‖ ^ 2 -
        2 * (c + a (Fin.last n)) * ⟪projEquatorial a, y⟫_ℝ +
        (c ^ 2 - a (Fin.last n) ^ 2) by ring, hquad_mul]
  · intro hdist
    have hsq : ‖y - y₀‖ ^ 2 = r ^ 2 := by rw [hdist]
    rw [hnorm_diff, hr_sq, ha_sq] at hsq
    have hmul := congrArg (· * (c + a (Fin.last n)) ^ 2) hsq
    have hsimp1 : (‖y‖ ^ 2 - 2 / (c + a (Fin.last n)) * ⟪projEquatorial a, y⟫_ℝ +
        ‖projEquatorial a‖ ^ 2 / (c + a (Fin.last n)) ^ 2) * (c + a (Fin.last n)) ^ 2 =
        (c + a (Fin.last n)) ^ 2 * ‖y‖ ^ 2 -
          2 * (c + a (Fin.last n)) * ⟪projEquatorial a, y⟫_ℝ +
          ‖projEquatorial a‖ ^ 2 := by field_simp
    have hsimp2 : (‖projEquatorial a‖ ^ 2 + a (Fin.last n) ^ 2 - c ^ 2) /
        (c + a (Fin.last n)) ^ 2 * (c + a (Fin.last n)) ^ 2 =
        ‖projEquatorial a‖ ^ 2 + a (Fin.last n) ^ 2 - c ^ 2 := by field_simp
    rw [hsimp1, hsimp2] at hmul
    exact (mul_eq_zero.mp (show (c + a (Fin.last n)) *
      ((c + a (Fin.last n)) * ‖y‖ ^ 2 - 2 * ⟪projEquatorial a, y⟫_ℝ +
        (c - a (Fin.last n))) = 0 by linarith)).resolve_left hd

/-- The three coordinate great circles on $S^2 \subset \mathbb{R}^3$ forming the edges of the
standard spherical octahedron. -/
def coordGreatCircleS2 (i : Fin 3) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | p i = 0}

theorem coordGreatCircleS2_def (i : Fin 3) :
    coordGreatCircleS2 i = {p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | p i = 0} := by rfl

@[simp, grind =]
theorem mem_coordGreatCircleS2_iff (i : Fin 3) (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ coordGreatCircleS2 i ↔ p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧ p i = 0 := by
  rfl

/-- Distinct coordinate great circles of the spherical octahedron on $S^2$ have orthogonal unit
normals, meeting at right angles. -/
theorem coordGreatCircleS2_normals_orthogonal {i j : Fin 3} (hij : i ≠ j) :
    ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ = 0 ∧
      InnerProductGeometry.angle (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) = Real.pi / 2 := by
  have horth := EuclideanSpace.orthonormal_single.inner_eq_zero (𝕜 := ℝ) hij
  exact ⟨horth, (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).mp horth⟩

private theorem punctured_coordGreatCircleS2_eq (i : Fin 3) :
    {p ∈ coordGreatCircleS2 i | p ≠ southPole 2} =
      {p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | p ≠ southPole 2} ∩
        {p | ⟪EuclideanSpace.single i (1 : ℝ), p⟫_ℝ = 0} := by
  ext p; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_coordGreatCircleS2_iff,
    EuclideanSpace.inner_single_left, conj_trivial, one_mul]; tauto

/-- Stereographic image of $\{p \in S^2 \mid p_0 = 0\} \setminus \{N\}$ is $\{y \mid y_0 = 0\}$. -/
theorem equatorialStereo_image_coordGreatCircleS2_zero :
    equatorialStereo '' ({p ∈ coordGreatCircleS2 0 | p ≠ southPole 2}) =
      {y : EuclideanSpace ℝ (Fin 2) | y 0 = 0} := by
  rw [punctured_coordGreatCircleS2_eq, equatorialStereo_image_hyperplane_through_southPole]
  · have hproj : projEquatorial (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) =
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by ext k; fin_cases k <;> simp [projEquatorial]
    ext y; simp [hproj, EuclideanSpace.inner_single_left]
  · simp [EuclideanSpace.inner_single_left, southPole, Fin.last]

/-- Stereographic image of $\{p \in S^2 \mid p_1 = 0\} \setminus \{N\}$ is $\{y \mid y_1 = 0\}$. -/
theorem equatorialStereo_image_coordGreatCircleS2_one :
    equatorialStereo '' ({p ∈ coordGreatCircleS2 1 | p ≠ southPole 2}) =
      {y : EuclideanSpace ℝ (Fin 2) | y 1 = 0} := by
  rw [punctured_coordGreatCircleS2_eq, equatorialStereo_image_hyperplane_through_southPole]
  · have hproj : projEquatorial (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) =
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by ext k; fin_cases k <;> simp [projEquatorial]
    ext y; simp [hproj, EuclideanSpace.inner_single_left]
  · simp [EuclideanSpace.inner_single_left, southPole, Fin.last]

/-- Stereographic image of the equatorial great circle $\{p \in S^2 \mid p_2 = 0\}$ is $S^1$. -/
theorem equatorialStereo_image_coordGreatCircleS2_two :
    equatorialStereo '' ({p ∈ coordGreatCircleS2 2 | p ≠ southPole 2}) =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  have hnorm : ‖EuclideanSpace.single (2 : Fin 3) (1 : ℝ)‖ = 1 :=
    EuclideanSpace.orthonormal_single.norm_eq_one 2
  rw [punctured_coordGreatCircleS2_eq, equatorialStereo_image_hyperplane_not_through_southPole]
  · have hproj : projEquatorial (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0 := by
      ext k; fin_cases k <;> simp [projEquatorial]
    simp [hproj, hnorm, Fin.last]
  · simp [EuclideanSpace.inner_single_left, southPole, Fin.last]
  · rw [hnorm]; norm_num

/-- In the stereographic projection of the spherical octahedron onto $\mathbb{R}^2$, the two
coordinate axes are orthogonal and meet the unit circle orthogonally at $(\pm 1, 0)$ and
$(0, \pm 1)$. -/
theorem sphericalOctahedron_projected_right_angles {s : ℝ} (hs : s ∈ ({-1, 1} : Set ℝ))
    (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪(!₂[1, 0] : EuclideanSpace ℝ (Fin 2)), !₂[0, 1]⟫_ℝ = 0 ∧
      (⟪(!₂[s, 0] : EuclideanSpace ℝ (Fin 2)), v⟫_ℝ = 0 ↔
        ⟪(!₂[1, 0] : EuclideanSpace ℝ (Fin 2)), v⟫_ℝ = 0) ∧
      (⟪(!₂[0, s] : EuclideanSpace ℝ (Fin 2)), v⟫_ℝ = 0 ↔
        ⟪(!₂[0, 1] : EuclideanSpace ℝ (Fin 2)), v⟫_ℝ = 0) := by
  have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  refine ⟨?_, ?_, ?_⟩ <;> simp [PiLp.inner_apply, Fin.sum_univ_two, hs_ne]

/-! ### Quaternionic Stereographic Projection and Projected Great-Circle Plans -/

@[simp]
private theorem mat3_apply_two (x y z : ℝ) : ![x, y, z] 2 = z := rfl

@[simp]
private theorem mat4_apply_two (x y z w : ℝ) : ![x, y, z, w] 2 = z := rfl

@[simp]
private theorem mat4_apply_three (x y z w : ℝ) : ![x, y, z, w] 3 = w := rfl

private theorem norm_vec3_eq {x y z r : ℝ} (hr : 0 ≤ r) (h : x ^ 2 + y ^ 2 + z ^ 2 = r ^ 2) :
    ‖(!₂[x, y, z] : EuclideanSpace ℝ (Fin 3))‖ = r := by
  refine eq_of_sq_eq_sq_nonneg (norm_nonneg _) hr ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simpa only [Fin.isValue, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    mat3_apply_two] using h

private theorem dist_vec3_eq {x₁ y₁ z₁ x₂ y₂ z₂ r : ℝ} (hr : 0 ≤ r)
    (h : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 + (z₁ - z₂) ^ 2 = r ^ 2) :
    dist (!₂[x₁, y₁, z₁] : EuclideanSpace ℝ (Fin 3)) !₂[x₂, y₂, z₂] = r := by
  refine eq_of_sq_eq_sq_nonneg dist_nonneg hr ?_
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
  simpa only [Fin.isValue, Real.dist_eq, sq_abs, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, mat3_apply_two] using h

/-- Linear isometric equivalence $\mathbb{H} \simeq_{\ell_2} \mathbb{R}^4$ sending
$q \mapsto (q_{\mathbf{i}}, q_{\mathbf{j}}, q_{\mathbf{k}}, \mathrm{re}(q))$, so that
$-\mathbf{1} \mapsto (0, 0, 0, -1)$. -/
def quatToEuclidean4 : ℍ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun q := !₂[q.imI, q.imJ, q.imK, q.re]
  invFun x := ⟨x 3, x 0, x 1, x 2⟩
  map_add' p q := by ext k; fin_cases k <;> simp
  map_smul' r q := by ext k; fin_cases k <;> simp
  left_inv q := by ext <;> simp
  right_inv x := by ext k; fin_cases k <;> simp
  norm_map' q := by
    refine eq_of_sq_eq_sq_nonneg (norm_nonneg _) (norm_nonneg _) ?_
    change ‖(!₂[q.imI, q.imJ, q.imK, q.re] : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = ‖q‖ ^ 2
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, ← real_inner_self_eq_norm_sq,
      Quaternion.inner_self, Quaternion.normSq_def']
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      mat4_apply_two, mat4_apply_three]
    ring

theorem quatToEuclidean4_def (q : ℍ) : quatToEuclidean4 q = !₂[q.imI, q.imJ, q.imK, q.re] := by rfl

@[simp, grind =]
theorem quatToEuclidean4_apply_zero (q : ℍ) : quatToEuclidean4 q 0 = q.imI := by rfl

@[simp, grind =]
theorem quatToEuclidean4_apply_one (q : ℍ) : quatToEuclidean4 q 1 = q.imJ := by rfl

@[simp, grind =]
theorem quatToEuclidean4_apply_two (q : ℍ) : quatToEuclidean4 q 2 = q.imK := by rfl

@[simp, grind =]
theorem quatToEuclidean4_apply_three (q : ℍ) : quatToEuclidean4 q 3 = q.re := by rfl

@[simp]
theorem quatToEuclidean4_symm_apply (x : EuclideanSpace ℝ (Fin 4)) :
    quatToEuclidean4.symm x = ⟨x 3, x 0, x 1, x 2⟩ := by rfl

/-- Under `quatToEuclidean4`, the unit quaternion $-\mathbf{1}$ maps to `southPole 3`. -/
@[simp]
theorem quatToEuclidean4_neg_one : quatToEuclidean4 (-1 : ℍ) = southPole 3 := by
  ext k; fin_cases k <;> simp [quatToEuclidean4_def, southPole, Fin.last]

/-- Quaternionic stereographic projection $\mathbb{H} \to \mathbb{R}^3$ from $-\mathbf{1}$, sending
$q = d + a\mathbf{i} + b\mathbf{j} + c\mathbf{k}$ to $(a, b, c) / (1 + d)$. -/
def quatStereo (q : ℍ) : EuclideanSpace ℝ (Fin 3) :=
  equatorialStereo (quatToEuclidean4 q)

theorem quatStereo_def (q : ℍ) : quatStereo q = equatorialStereo (quatToEuclidean4 q) := by rfl

@[simp, grind =]
theorem quatStereo_apply_zero (q : ℍ) : quatStereo q 0 = q.imI / (1 + q.re) := by rfl

@[simp, grind =]
theorem quatStereo_apply_one (q : ℍ) : quatStereo q 1 = q.imJ / (1 + q.re) := by rfl

@[simp, grind =]
theorem quatStereo_apply_two (q : ℍ) : quatStereo q 2 = q.imK / (1 + q.re) := by rfl

private theorem dist_quatStereo_eq (q : ℍ) {x₀ y₀ z₀ r : ℝ} (hr : 0 ≤ r)
    (h : (q.imI / (1 + q.re) - x₀) ^ 2 + (q.imJ / (1 + q.re) - y₀) ^ 2 +
      (q.imK / (1 + q.re) - z₀) ^ 2 = r ^ 2) :
    dist (quatStereo q) !₂[x₀, y₀, z₀] = r := by
  refine eq_of_sq_eq_sq_nonneg dist_nonneg hr ?_
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
  simpa only [Fin.isValue, Real.dist_eq, sq_abs, quatStereo_apply_zero, quatStereo_apply_one,
    quatStereo_apply_two, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    mat3_apply_two] using h

/-- Every unit quaternion $q \neq -\mathbf{1}$ satisfies $0 < 1 + \mathrm{re}(q)$. -/
theorem one_add_re_pos_of_mem_sphere_ne_neg_one {q : ℍ}
    (hq : q ∈ Metric.sphere (0 : ℍ) 1) (hq_ne : q ≠ -1) : 0 < 1 + q.re := by
  have hsph : quatToEuclidean4 q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.mp hq
  have hne : quatToEuclidean4 q ≠ southPole 3 := by
    rw [← quatToEuclidean4_neg_one]; exact quatToEuclidean4.injective.ne hq_ne
  exact one_add_last_pos_of_mem_sphere_ne_southPole hsph hne

/-- Stereographic projection sends $\mathbf{1} \in \mathbb{H}$ to $0 \in \mathbb{R}^3$. -/
@[simp]
theorem quatStereo_one : quatStereo (1 : ℍ) = 0 := by ext k; fin_cases k <;> simp

private theorem norm_sq_quatStereo {q : ℍ}
    (hq : q ∈ Metric.sphere (0 : ℍ) 1) (hq_ne : q ≠ -1) :
    ‖quatStereo q‖ ^ 2 = (1 - q.re) / (1 + q.re) := by
  have hsph : quatToEuclidean4 q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.mp hq
  have hne : quatToEuclidean4 q ≠ southPole 3 := by
    rw [← quatToEuclidean4_neg_one]; exact quatToEuclidean4.injective.ne hq_ne
  exact norm_sq_equatorialStereo hsph hne

/-- A punctured unit quaternion projects to $S^2 \subset \mathbb{R}^3$ iff $\mathrm{re}(q) = 0$. -/
@[grind =]
theorem norm_quatStereo_eq_one_iff {q : ℍ}
    (hq : q ∈ Metric.sphere (0 : ℍ) 1) (hq_ne : q ≠ -1) :
    ‖quatStereo q‖ = 1 ↔ q.re = 0 := by
  have hw := one_add_re_pos_of_mem_sphere_ne_neg_one hq hq_ne
  have hsq := norm_sq_quatStereo hq hq_ne
  constructor
  · intro hn; rw [hn, one_pow, eq_div_iff hw.ne'] at hsq; linarith
  · intro hre; rw [hre, sub_zero, add_zero, div_one] at hsq
    exact eq_of_sq_eq_sq_nonneg (norm_nonneg _) zero_le_one (by linarith)

/-- A punctured unit quaternion projects inside $S^2$ iff $0 < \mathrm{re}(q)$. -/
@[grind =]
theorem norm_quatStereo_lt_one_iff {q : ℍ}
    (hq : q ∈ Metric.sphere (0 : ℍ) 1) (hq_ne : q ≠ -1) :
    ‖quatStereo q‖ < 1 ↔ 0 < q.re := by
  have hw := one_add_re_pos_of_mem_sphere_ne_neg_one hq hq_ne
  have hsq := norm_sq_quatStereo hq hq_ne
  have hlt : ‖quatStereo q‖ < 1 ↔ ‖quatStereo q‖ ^ 2 < 1 := by
    constructor <;> intro h <;> nlinarith [norm_nonneg (quatStereo q)]
  rw [hlt, hsq, div_lt_iff₀ hw]; constructor <;> intro h <;> linarith

/-- A punctured unit quaternion projects outside $S^2$ iff $\mathrm{re}(q) < 0$. -/
@[grind =]
theorem one_lt_norm_quatStereo_iff {q : ℍ}
    (hq : q ∈ Metric.sphere (0 : ℍ) 1) (hq_ne : q ≠ -1) :
    1 < ‖quatStereo q‖ ↔ q.re < 0 := by
  have hw := one_add_re_pos_of_mem_sphere_ne_neg_one hq hq_ne
  have hsq := norm_sq_quatStereo hq hq_ne
  have hlt : 1 < ‖quatStereo q‖ ↔ 1 < ‖quatStereo q‖ ^ 2 := by
    constructor <;> intro h <;> nlinarith [norm_nonneg (quatStereo q)]
  rw [hlt, hsq, lt_div_iff₀ hw]; constructor <;> intro h <;> linarith

/-- Stereographic images of $\pm\mathbf{i}, \pm\mathbf{j}, \pm\mathbf{k}$ are $\pm e_m$. -/
theorem quatStereo_signed_basis :
    quatStereo ⟨0, 1, 0, 0⟩ = EuclideanSpace.single 0 1 ∧
      quatStereo (-⟨0, 1, 0, 0⟩) = -EuclideanSpace.single 0 1 ∧
      quatStereo ⟨0, 0, 1, 0⟩ = EuclideanSpace.single 1 1 ∧
      quatStereo (-⟨0, 0, 1, 0⟩) = -EuclideanSpace.single 1 1 ∧
      quatStereo ⟨0, 0, 0, 1⟩ = EuclideanSpace.single 2 1 ∧
      quatStereo (-⟨0, 0, 0, 1⟩) = -EuclideanSpace.single 2 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (ext k; fin_cases k <;> simp)

/-- Tesseract vertices $\langle 1/2, s_1/2, s_2/2, s_3/2 \rangle$ ($s_m \in \{-1, 1\}$) project to
the inner cube $(\pm 1/3, \pm 1/3, \pm 1/3)$ of norm $\sqrt{3}/3 < 1$, side $2/3$, and face
diagonal $2\sqrt{2}/3$. -/
theorem quatStereo_innerCube {s₁ s₂ s₃ : ℝ}
    (hs₁ : s₁ ∈ ({-1, 1} : Set ℝ)) (hs₂ : s₂ ∈ ({-1, 1} : Set ℝ))
    (hs₃ : s₃ ∈ ({-1, 1} : Set ℝ)) :
    quatStereo ⟨1 / 2, s₁ / 2, s₂ / 2, s₃ / 2⟩ = !₂[s₁ / 3, s₂ / 3, s₃ / 3] ∧
      ‖quatStereo ⟨1 / 2, s₁ / 2, s₂ / 2, s₃ / 2⟩‖ = Real.sqrt 3 / 3 ∧
      ‖quatStereo ⟨1 / 2, s₁ / 2, s₂ / 2, s₃ / 2⟩‖ < 1 ∧
      dist (!₂[1 / 3, s₂ / 3, s₃ / 3] : EuclideanSpace ℝ (Fin 3))
        !₂[-1 / 3, s₂ / 3, s₃ / 3] = 2 / 3 ∧
      dist (!₂[1 / 3, 1 / 3, s₃ / 3] : EuclideanSpace ℝ (Fin 3))
        !₂[-1 / 3, -1 / 3, s₃ / 3] = 2 * Real.sqrt 2 / 3 := by
  have hs₁_sq : s₁ ^ 2 = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
  have hs₂_sq : s₂ ^ 2 = 1 := by rcases hs₂ with rfl | rfl <;> norm_num
  have hs₃_sq : s₃ ^ 2 = 1 := by rcases hs₃ with rfl | rfl <;> norm_num
  have heq : quatStereo ⟨1 / 2, s₁ / 2, s₂ / 2, s₃ / 2⟩ = !₂[s₁ / 3, s₂ / 3, s₃ / 3] := by
    ext k; fin_cases k <;> simp <;> ring
  have hnorm : ‖(!₂[s₁ / 3, s₂ / 3, s₃ / 3] : EuclideanSpace ℝ (Fin 3))‖ = Real.sqrt 3 / 3 := by
    refine norm_vec3_eq (by positivity) ?_
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hlt : Real.sqrt 3 / 3 < 1 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  refine ⟨heq, heq ▸ hnorm, heq ▸ hnorm.symm ▸ hlt,
    dist_vec3_eq (by norm_num) (by ring), dist_vec3_eq (by positivity) ?_⟩
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring

/-- Tesseract vertices $\langle -1/2, s_1/2, s_2/2, s_3/2 \rangle$ ($s_m \in \{-1, 1\}$) project to
the outer cube $(\pm 1, \pm 1, \pm 1)$ of norm $\sqrt{3} > 1$, side $2$, and face diagonal
$2\sqrt{2}$. -/
theorem quatStereo_outerCube {s₁ s₂ s₃ : ℝ}
    (hs₁ : s₁ ∈ ({-1, 1} : Set ℝ)) (hs₂ : s₂ ∈ ({-1, 1} : Set ℝ))
    (hs₃ : s₃ ∈ ({-1, 1} : Set ℝ)) :
    quatStereo ⟨-1 / 2, s₁ / 2, s₂ / 2, s₃ / 2⟩ = !₂[s₁, s₂, s₃] ∧
      ‖quatStereo ⟨-1 / 2, s₁ / 2, s₂ / 2, s₃ / 2⟩‖ = Real.sqrt 3 ∧
      1 < ‖quatStereo ⟨-1 / 2, s₁ / 2, s₂ / 2, s₃ / 2⟩‖ ∧
      dist (!₂[1, s₂, s₃] : EuclideanSpace ℝ (Fin 3)) !₂[-1, s₂, s₃] = 2 ∧
      dist (!₂[1, 1, s₃] : EuclideanSpace ℝ (Fin 3)) !₂[-1, -1, s₃] = 2 * Real.sqrt 2 := by
  have hs₁_sq : s₁ ^ 2 = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
  have hs₂_sq : s₂ ^ 2 = 1 := by rcases hs₂ with rfl | rfl <;> norm_num
  have hs₃_sq : s₃ ^ 2 = 1 := by rcases hs₃ with rfl | rfl <;> norm_num
  have heq : quatStereo ⟨-1 / 2, s₁ / 2, s₂ / 2, s₃ / 2⟩ = !₂[s₁, s₂, s₃] := by
    ext k; fin_cases k <;> simp <;> ring
  have hnorm : ‖(!₂[s₁, s₂, s₃] : EuclideanSpace ℝ (Fin 3))‖ = Real.sqrt 3 :=
    norm_vec3_eq (Real.sqrt_nonneg _) (by rw [Real.sq_sqrt (by norm_num)]; nlinarith)
  have hgt : 1 < Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  refine ⟨heq, heq ▸ hnorm, heq ▸ hnorm.symm ▸ hgt,
    dist_vec3_eq (by norm_num) (by ring), dist_vec3_eq (by positivity) ?_⟩
  rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring

/-- Vector part $(q_{\mathbf{i}}, q_{\mathbf{j}}, q_{\mathbf{k}}) \in \mathbb{R}^3$ of a
quaternion $q \in \mathbb{H}$. -/
def quatImVec (q : ℍ) : EuclideanSpace ℝ (Fin 3) := !₂[q.imI, q.imJ, q.imK]

theorem quatImVec_def (q : ℍ) : quatImVec q = !₂[q.imI, q.imJ, q.imK] := by rfl

@[simp, grind =]
theorem quatImVec_apply_zero (q : ℍ) : quatImVec q 0 = q.imI := by rfl

@[simp, grind =]
theorem quatImVec_apply_one (q : ℍ) : quatImVec q 1 = q.imJ := by rfl

@[simp, grind =]
theorem quatImVec_apply_two (q : ℍ) : quatImVec q 2 = q.imK := by rfl

private theorem quatStereo_eq_smul_quatImVec (q : ℍ) :
    quatStereo q = (1 + q.re)⁻¹ • quatImVec q := by
  ext k; fin_cases k <;> simp [div_eq_inv_mul]

private theorem inner_quat_eq_re_add_quatImVec (p q : ℍ) :
    ⟪p, q⟫_ℝ = p.re * q.re + ⟪quatImVec p, quatImVec q⟫_ℝ := by
  rw [← quatToEuclidean4.inner_map_map p q, PiLp.inner_apply, Fin.sum_univ_four,
    PiLp.inner_apply, Fin.sum_univ_three]
  simp only [quatToEuclidean4_apply_zero, quatToEuclidean4_apply_one, quatToEuclidean4_apply_two,
    quatToEuclidean4_apply_three, quatImVec_apply_zero, quatImVec_apply_one, quatImVec_apply_two,
    RCLike.inner_apply, conj_trivial]
  ring

private theorem norm_sq_quat_eq_re_add_quatImVec (q : ℍ) :
    ‖q‖ ^ 2 = q.re ^ 2 + ‖quatImVec q‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq, sq] using inner_quat_eq_re_add_quatImVec q q

private theorem re_im_sq_sum_eq_one_of_mem_sphere {q : ℍ} (hq : q ∈ Metric.sphere (0 : ℍ) 1) :
    q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 := by
  have h := norm_sq_quat_eq_re_add_quatImVec q
  rw [mem_sphere_zero_iff_norm.mp hq, one_pow, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three] at h
  simpa only [quatImVec_apply_zero, quatImVec_apply_one, quatImVec_apply_two, add_assoc] using
    h.symm

/-- General great-circle radius and center theorem on $S^3 \subset \mathbb{H}$: for orthonormal
$u, v \in \mathbb{H}$ with $\mathrm{re}(u) = 0$ and $|\mathrm{re}(v)| < 1$, every point
$q(t) = \cos t \cdot u + \sin t \cdot v$ lies on $S^3 \setminus \{-\mathbf{1}\}$ and projects into
$\mathrm{span}_{\mathbb{R}}(\mathrm{quatImVec}(u), \mathrm{quatImVec}(v))$ at constant Euclidean
distance $1 / \sqrt{1 - \mathrm{re}(v)^2}$ from
$-(\mathrm{re}(v) / (1 - \mathrm{re}(v)^2)) \cdot \mathrm{quatImVec}(v)$. -/
theorem quatStereo_greatCircle_dist_center {u v : ℍ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0)
    (hu_re : u.re = 0) (hv_re : |v.re| < 1) (t : ℝ) :
    let q := Real.cos t • u + Real.sin t • v
    q ∈ Metric.sphere (0 : ℍ) 1 ∧ q ≠ -1 ∧
      quatStereo q ∈ Submodule.span ℝ ({quatImVec u, quatImVec v} : Set _) ∧
      dist (quatStereo q) (-(v.re / (1 - v.re ^ 2)) • quatImVec v) =
        1 / Real.sqrt (1 - v.re ^ 2) := by
  intro q
  have hq_norm : ‖q‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      real_inner_smul_left, real_inner_smul_right, huv, hu, hv]
    simp only [mul_zero, mul_one, add_zero, sq_abs]
    exact Real.cos_sq_add_sin_sq t
  have hq_sph : q ∈ Metric.sphere (0 : ℍ) 1 :=
    mem_sphere_zero_iff_norm.mpr (eq_of_sq_eq_sq_nonneg (norm_nonneg _) zero_le_one
      (by rw [hq_norm, one_pow]))
  have hv_sq_lt : v.re ^ 2 < 1 := by
    have := abs_lt.mp hv_re; nlinarith
  have h1_sub_pos : 0 < 1 - v.re ^ 2 := by linarith
  have hq_re : q.re = Real.sin t * v.re := by simp [q, hu_re]
  have hden_pos : 0 < 1 + q.re := by
    have habs : |q.re| < 1 := by
      rw [hq_re, abs_mul]; nlinarith [Real.abs_sin_le_one t, abs_nonneg v.re]
    linarith [abs_lt.mp habs]
  have hq_ne : q ≠ -1 := by intro h; rw [h] at hden_pos; simp at hden_pos
  have hq_im : quatImVec q = Real.cos t • quatImVec u + Real.sin t • quatImVec v := by
    ext k; fin_cases k <;> simp [q, quatImVec]
  have hmem_plane : quatStereo q ∈ Submodule.span ℝ ({quatImVec u, quatImVec v} : Set _) := by
    rw [quatStereo_eq_smul_quatImVec, hq_im, smul_add, smul_smul, smul_smul]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hu_im_norm : ‖quatImVec u‖ ^ 2 = 1 := by
    have h := norm_sq_quat_eq_re_add_quatImVec u; rw [hu, hu_re] at h; linarith
  have hv_im_norm : ‖quatImVec v‖ ^ 2 = 1 - v.re ^ 2 := by
    have h := norm_sq_quat_eq_re_add_quatImVec v; rw [hv] at h; linarith
  have huv_im : ⟪quatImVec u, quatImVec v⟫_ℝ = 0 := by
    have h := inner_quat_eq_re_add_quatImVec u v
    rw [huv, hu_re, zero_mul, zero_add] at h; exact h.symm
  refine ⟨hq_sph, hq_ne, hmem_plane, eq_of_sq_eq_sq_nonneg dist_nonneg (by positivity) ?_⟩
  have hdiff : quatStereo q - (-(v.re / (1 - v.re ^ 2)) • quatImVec v) =
      (Real.cos t / (1 + q.re)) • quatImVec u +
        (Real.sin t / (1 + q.re) + v.re / (1 - v.re ^ 2)) • quatImVec v := by
    rw [quatStereo_eq_smul_quatImVec, hq_im]
    ext k; fin_cases k <;> simp [div_eq_inv_mul, sub_eq_add_neg, add_assoc] <;> ring
  rw [dist_eq_norm, hdiff, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, real_inner_smul_left, real_inner_smul_right, huv_im, mul_pow, mul_pow,
    sq_abs, sq_abs, hu_im_norm, hv_im_norm, div_pow (1 : ℝ), one_pow,
    Real.sq_sqrt h1_sub_pos.le, hq_re]
  have hden_ne : 1 + Real.sin t * v.re ≠ 0 := hq_re ▸ hden_pos.ne'
  have h1_sub_ne : 1 - v.re ^ 2 ≠ 0 := h1_sub_pos.ne'
  have htrig : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := by linarith [Real.cos_sq_add_sin_sq t]
  simp only [mul_zero, mul_one, add_zero]
  field_simp; rw [htrig]; ring

/-- A great circle on $S^3$ passing through $\pm\mathbf{1}$ (spanned by a unit imaginary quaternion
$u$ and $v \in \{-1, 1\}$) projects away from $-\mathbf{1}$ onto the line
$\mathbb{R} \cdot \mathrm{quatStereo}(u)$. -/
theorem quatStereo_greatCircle_through_poles_eq_span {u v : ℍ}
    (hu : ‖u‖ = 1) (hu_re : u.re = 0) (hv : v = 1 ∨ v = -1) :
    {y : EuclideanSpace ℝ (Fin 3) |
        ∃ q ∈ Metric.sphere (0 : ℍ) 1 ∩ (Submodule.span ℝ ({u, v} : Set ℍ) : Set ℍ),
          q ≠ -1 ∧ quatStereo q = y} =
      (Submodule.span ℝ ({quatStereo u} : Set _) : Set (EuclideanSpace ℝ (Fin 3))) := by
  have hspan_eq : Submodule.span ℝ ({u, v} : Set ℍ) = Submodule.span ℝ ({u, (1 : ℍ)} : Set ℍ) := by
    rcases hv with rfl | rfl
    · rfl
    · apply le_antisymm <;> rw [Submodule.span_le]
      · rintro x (rfl | rfl)
        · exact Submodule.subset_span (by simp)
        · exact Submodule.neg_mem _ (Submodule.subset_span (by simp))
      · rintro x (rfl | rfl)
        · exact Submodule.subset_span (by simp)
        · have hm : (-1 : ℍ) ∈ ({u, (-1 : ℍ)} : Set ℍ) := by simp
          simpa using Submodule.neg_mem _ (Submodule.subset_span hm)
  have hu_stereo : quatStereo u = quatImVec u := by
    rw [quatStereo_eq_smul_quatImVec, hu_re, add_zero, inv_one, one_smul]
  ext y; rw [hspan_eq]; constructor
  · rintro ⟨q, ⟨_, hq_span⟩, _, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_span_pair] at hq_span
    rcases hq_span with ⟨a, b, rfl⟩
    have him : quatImVec (a • u + b • (1 : ℍ)) = a • quatImVec u := by
      ext k; fin_cases k <;> simp [quatImVec]
    rw [SetLike.mem_coe, hu_stereo, quatStereo_eq_smul_quatImVec, him, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · intro hy
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hy
    rcases hy with ⟨t, rfl⟩
    set q : ℍ := (2 * t / (1 + t ^ 2)) • u + ((1 - t ^ 2) / (1 + t ^ 2)) • (1 : ℍ)
    have hden : 1 + t ^ 2 ≠ 0 := by positivity
    have hq_span : q ∈ Submodule.span ℝ ({u, (1 : ℍ)} : Set ℍ) :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have hu1 : ⟪u, (1 : ℍ)⟫_ℝ = 0 := by rw [Quaternion.inner_def]; simp [hu_re]
    have hq_sph : q ∈ Metric.sphere (0 : ℍ) 1 := by
      rw [mem_sphere_zero_iff_norm]
      refine eq_of_sq_eq_sq_nonneg (norm_nonneg _) zero_le_one ?_
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        real_inner_smul_left, real_inner_smul_right, hu1, hu, norm_one, mul_pow, mul_pow,
        sq_abs, sq_abs]
      simp only [mul_zero, add_zero]; field_simp; ring
    have hq_re : 1 + q.re = 2 / (1 + t ^ 2) := by
      simp only [q, Quaternion.re_add, Quaternion.re_smul, hu_re, smul_eq_mul, mul_zero,
        zero_add, Quaternion.re_one, mul_one]; field_simp; ring
    have hq_ne : q ≠ -1 := by
      intro h; rw [h] at hq_re; simp at hq_re
      linarith [show (0 : ℝ) < 2 / (1 + t ^ 2) by positivity]
    refine ⟨q, ⟨hq_sph, hq_span⟩, hq_ne, ?_⟩
    have hq_im : quatImVec q = (2 * t / (1 + t ^ 2)) • quatImVec u := by
      ext k; fin_cases k <;> simp [q, quatImVec]
    rw [quatStereo_eq_smul_quatImVec, hq_re, hq_im, smul_smul, ← hu_stereo]
    congr 1; field_simp

/-- **Cell-down 24-cell coordinate-plane plan circle**: for $u = \frac{1}{\sqrt{2}}(\mathbf{i} +
\mathbf{j})$ and $q_1 = \frac{1}{\sqrt{2}}(\mathbf{1} + \mathbf{i})$, the six dual-24-cell vertices
$\pm q_1, \pm(u - q_1), \pm u$ project onto $(\sqrt{2} - 1, 0, 0)$, $(-(\sqrt{2} + 1), 0, 0)$,
$(0, \sqrt{2} + 1, 0)$, $(0, -(\sqrt{2} - 1), 0)$, and $\pm(1/\sqrt{2}, 1/\sqrt{2}, 0)$ in
$\{y \mid y_2 = 0\}$, and every punctured unit quaternion in $\mathrm{span}_{\mathbb{R}}(u, q_1)$
projects to $y_2 = 0$ at Euclidean distance $\sqrt{3}$ from $(-1, 1, 0)$. -/
theorem cellDown_coordPlane_planCircle :
    let u : ℍ := (1 / Real.sqrt 2) • (⟨0, 1, 0, 0⟩ + ⟨0, 0, 1, 0⟩)
    let q1 : ℍ := (1 / Real.sqrt 2) • (1 + ⟨0, 1, 0, 0⟩)
    quatStereo q1 = !₂[Real.sqrt 2 - 1, 0, 0] ∧
      quatStereo (-q1) = !₂[-(Real.sqrt 2 + 1), 0, 0] ∧
      quatStereo (u - q1) = !₂[0, Real.sqrt 2 + 1, 0] ∧
      quatStereo (q1 - u) = !₂[0, -(Real.sqrt 2 - 1), 0] ∧
      quatStereo u = !₂[1 / Real.sqrt 2, 1 / Real.sqrt 2, 0] ∧
      quatStereo (-u) = !₂[-1 / Real.sqrt 2, -1 / Real.sqrt 2, 0] ∧
      ∀ q ∈ Metric.sphere (0 : ℍ) 1 ∩ (Submodule.span ℝ ({u, q1} : Set ℍ) : Set ℍ),
        q ≠ -1 → quatStereo q 2 = 0 ∧ dist (quatStereo q) !₂[-1, 1, 0] = Real.sqrt 3 := by
  intro u q1
  have h2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hplus_eq : (1 / Real.sqrt 2) / (1 + 1 / Real.sqrt 2) = Real.sqrt 2 - 1 := by
    rw [div_eq_iff (by positivity)]; field_simp; nlinarith
  have hminus_eq : (1 / Real.sqrt 2) / (1 - 1 / Real.sqrt 2) = Real.sqrt 2 + 1 := by
    have hd : 1 - 1 / Real.sqrt 2 ≠ 0 := by intro h; field_simp at h; nlinarith
    rw [div_eq_iff hd]; field_simp; nlinarith
  have hq1 : quatStereo q1 = !₂[Real.sqrt 2 - 1, 0, 0] := by
    ext k; fin_cases k
    · change q1.imI / (1 + q1.re) = Real.sqrt 2 - 1; simpa [q1] using hplus_eq
    · simp [q1]
    · simp [q1]
  have hnq1 : quatStereo (-q1) = !₂[-(Real.sqrt 2 + 1), 0, 0] := by
    ext k; fin_cases k
    · change (-q1).imI / (1 + (-q1).re) = -(Real.sqrt 2 + 1)
      simpa [q1, sub_eq_add_neg] using show -(1 / Real.sqrt 2) / (1 - 1 / Real.sqrt 2) =
        -(Real.sqrt 2 + 1) by rw [neg_div, hminus_eq]
    · simp [q1]
    · simp [q1]
  have hu_sub_q1 : quatStereo (u - q1) = !₂[0, Real.sqrt 2 + 1, 0] := by
    ext k; fin_cases k
    · simp [u, q1]
    · change (u - q1).imJ / (1 + (u - q1).re) = Real.sqrt 2 + 1
      simpa [u, q1, sub_eq_add_neg] using hminus_eq
    · simp [u, q1]
  have hq1_sub_u : quatStereo (q1 - u) = !₂[0, -(Real.sqrt 2 - 1), 0] := by
    ext k; fin_cases k
    · simp [u, q1]
    · change (q1 - u).imJ / (1 + (q1 - u).re) = -(Real.sqrt 2 - 1)
      simpa [u, q1] using show -(1 / Real.sqrt 2) / (1 + 1 / Real.sqrt 2) =
        -(Real.sqrt 2 - 1) by rw [neg_div, hplus_eq]
    · simp [u, q1]
  refine ⟨hq1, hnq1, hu_sub_q1, hq1_sub_u,
    by ext k; fin_cases k <;> simp [u], by ext k; fin_cases k <;> simp [u, neg_div], ?_⟩
  rintro q ⟨hq_sph, hq_span⟩ hq_ne
  have hw := (one_add_re_pos_of_mem_sphere_ne_neg_one hq_sph hq_ne).ne'
  rw [SetLike.mem_coe, Submodule.mem_span_pair] at hq_span
  rcases hq_span with ⟨a, b, rfl⟩
  set s : ℝ := 1 / Real.sqrt 2
  have hs_sq : s ^ 2 = 1 / 2 := by simp [s, hsq2]
  have hre : (a • u + b • q1).re = b * s := by simp [u, q1, s]
  have himI : (a • u + b • q1).imI = (a + b) * s := by simp [u, q1, s]; ring
  have himJ : (a • u + b • q1).imJ = a * s := by simp [u, q1, s]
  have himK : (a • u + b • q1).imK = 0 := by simp [u, q1]
  have hnorm1 := re_im_sq_sum_eq_one_of_mem_sphere hq_sph
  rw [hre, himI, himJ, himK] at hnorm1
  have hab : a ^ 2 + a * b + b ^ 2 = 1 := by nlinarith
  refine ⟨by simp [himK], dist_quatStereo_eq _ (Real.sqrt_nonneg _) ?_⟩
  rw [Real.sq_sqrt (by norm_num), himI, himJ, himK, hre]
  have hw' : 1 + b * s ≠ 0 := by rwa [← hre]
  field_simp; nlinarith [hab, hs_sq]

/-- **Cell-down 24-cell diagonal-perpendicular plan circle**: the great circle on $S^3$ spanned by
$\frac{1}{\sqrt{2}}(\mathbf{i} - \mathbf{j})$ and $\frac{1}{\sqrt{2}}(\mathbf{i} - \mathbf{k})$
avoids $-\mathbf{1}$ everywhere and projects onto the exact unit circle in
$\{y \in \mathbb{R}^3 \mid y_0 + y_1 + y_2 = 0\}$ centered at the origin. -/
theorem cellDown_diagPerp_planCircle :
    let w1 : ℍ := (1 / Real.sqrt 2) • (⟨0, 1, 0, 0⟩ - ⟨0, 0, 1, 0⟩)
    let w2 : ℍ := (1 / Real.sqrt 2) • (⟨0, 1, 0, 0⟩ - ⟨0, 0, 0, 1⟩)
    (∀ q ∈ Metric.sphere (0 : ℍ) 1 ∩ (Submodule.span ℝ ({w1, w2} : Set ℍ) : Set ℍ),
      q ≠ -1 ∧ quatStereo q 0 + quatStereo q 1 + quatStereo q 2 = 0 ∧
        dist (quatStereo q) 0 = 1) ∧
      quatStereo '' (Metric.sphere (0 : ℍ) 1 ∩ (Submodule.span ℝ ({w1, w2} : Set ℍ) : Set ℍ)) =
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∩ {y | y 0 + y 1 + y 2 = 0} := by
  intro w1 w2
  have h2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hsub : ∀ q ∈ Metric.sphere (0 : ℍ) 1 ∩ (Submodule.span ℝ ({w1, w2} : Set ℍ) : Set ℍ),
      q ≠ -1 ∧ quatStereo q 0 + quatStereo q 1 + quatStereo q 2 = 0 ∧
        dist (quatStereo q) 0 = 1 := by
    rintro q ⟨hq_sph, hq_span⟩
    rw [SetLike.mem_coe, Submodule.mem_span_pair] at hq_span
    rcases hq_span with ⟨a, b, rfl⟩
    have hre : (a • w1 + b • w2).re = 0 := by simp [w1, w2]
    have hne : a • w1 + b • w2 ≠ -1 := by intro h; rw [h] at hre; simp at hre
    have hsum : quatStereo (a • w1 + b • w2) 0 + quatStereo (a • w1 + b • w2) 1 +
        quatStereo (a • w1 + b • w2) 2 = 0 := by simp [w1, w2]
    refine ⟨hne, hsum, ?_⟩
    rw [dist_zero_right]; exact (norm_quatStereo_eq_one_iff hq_sph hne).mpr hre
  refine ⟨hsub, ?_⟩
  ext y; constructor
  · rintro ⟨q, hq, rfl⟩; rcases hsub q hq with ⟨_, hsum, hdist⟩
    exact ⟨Metric.mem_sphere.mpr hdist, hsum⟩
  · rintro ⟨hy_sph, hy_sum⟩
    rw [Set.mem_ofPred_eq] at hy_sum
    set q : ℍ := ⟨0, y 0, y 1, y 2⟩
    have hq_sph : q ∈ Metric.sphere (0 : ℍ) 1 := by
      rw [mem_sphere_zero_iff_norm]
      refine eq_of_sq_eq_sq_nonneg (norm_nonneg _) zero_le_one ?_
      rw [norm_sq_quat_eq_re_add_quatImVec]
      have hy_norm : ‖y‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp hy_sph, one_pow]
      have him : quatImVec q = y := by ext k; fin_cases k <;> rfl
      simp [q, him, hy_norm]
    have hq_span : q ∈ Submodule.span ℝ ({w1, w2} : Set ℍ) := by
      rw [Submodule.mem_span_pair]
      refine ⟨-(Real.sqrt 2 * y 1), -(Real.sqrt 2 * y 2), ?_⟩
      ext
      · simp [q, w1, w2]
      · simp only [q, w1, w2, Quaternion.imI_add, Quaternion.imI_smul, Quaternion.imI_sub,
          smul_eq_mul]; field_simp; linarith
      · simp only [q, w1, w2, Quaternion.imJ_add, Quaternion.imJ_smul, Quaternion.imJ_sub,
          smul_eq_mul]; field_simp; ring
      · simp only [q, w1, w2, Quaternion.imK_add, Quaternion.imK_smul, Quaternion.imK_sub,
          smul_eq_mul]; field_simp; ring
    refine ⟨q, ⟨hq_sph, hq_span⟩, ?_⟩; ext k; fin_cases k <;> simp [q]

/-- **Two$\cdot$three 16-cells plan circle**: the great circle on $S^3$ spanned by
$p_1 = \langle 1/2, 1/2, 1/2, 1/2 \rangle$ and $p_2 = \langle 1/2, -1/2, -1/2, 1/2 \rangle$ avoids
$-\mathbf{1}$ everywhere, maps $\pm p_1, \pm p_2$ to $(1/3, 1/3, 1/3)$, $(-1/3, -1/3, 1/3)$,
$(-1, -1, -1)$, and $(1, 1, -1)$, and projects into $\{y \mid y_0 = y_1\}$ at exact Euclidean
distance $\sqrt{2}$ from $(0, 0, -1)$, with diameter $2\sqrt{2}$ along $y_2 = -1$. -/
theorem twoThree16Cells_planCircle :
    let p1 : ℍ := ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩
    let p2 : ℍ := ⟨1 / 2, -1 / 2, -1 / 2, 1 / 2⟩
    quatStereo p1 = !₂[1 / 3, 1 / 3, 1 / 3] ∧
      quatStereo p2 = !₂[-1 / 3, -1 / 3, 1 / 3] ∧
      quatStereo (-p1) = !₂[-1, -1, -1] ∧
      quatStereo (-p2) = !₂[1, 1, -1] ∧
      dist (!₂[-1, -1, -1] : EuclideanSpace ℝ (Fin 3)) !₂[1, 1, -1] = 2 * Real.sqrt 2 ∧
      ∀ q ∈ Metric.sphere (0 : ℍ) 1 ∩ (Submodule.span ℝ ({p1, p2} : Set ℍ) : Set ℍ),
        q ≠ -1 ∧ quatStereo q 0 = quatStereo q 1 ∧
          dist (quatStereo q) !₂[0, 0, -1] = Real.sqrt 2 := by
  intro p1 p2
  refine ⟨by ext k; fin_cases k <;> simp [p1] <;> norm_num,
    by ext k; fin_cases k <;> simp [p2] <;> norm_num,
    by ext k; fin_cases k <;> simp [p1] <;> norm_num,
    by ext k; fin_cases k <;> simp [p2] <;> norm_num,
    dist_vec3_eq (by positivity) (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num), ?_⟩
  rintro q ⟨hq_sph, hq_span⟩
  rw [SetLike.mem_coe, Submodule.mem_span_pair] at hq_span
  rcases hq_span with ⟨a, b, rfl⟩
  have hnorm1 := re_im_sq_sum_eq_one_of_mem_sphere hq_sph
  have hab : a ^ 2 + b ^ 2 = 1 := by
    simp only [p1, p2, Quaternion.re_add, Quaternion.re_smul, Quaternion.imI_add,
      Quaternion.imI_smul, Quaternion.imJ_add, Quaternion.imJ_smul, Quaternion.imK_add,
      Quaternion.imK_smul, smul_eq_mul] at hnorm1; linarith
  have hne : a • p1 + b • p2 ≠ -1 := by
    intro h
    have himK := congrArg (fun x : ℍ => x.imK) h
    have hre := congrArg (fun x : ℍ => x.re) h
    simp [p1, p2] at himK hre; linarith
  have hpos := one_add_re_pos_of_mem_sphere_ne_neg_one hq_sph hne
  refine ⟨hne, by simp [p1, p2], dist_quatStereo_eq _ (Real.sqrt_nonneg _) ?_⟩
  rw [Real.sq_sqrt (by norm_num)]
  have hre : (a • p1 + b • p2).re = (a + b) / 2 := by simp [p1, p2]; ring
  have himI : (a • p1 + b • p2).imI = (a - b) / 2 := by simp [p1, p2]; ring
  have himJ : (a • p1 + b • p2).imJ = (a - b) / 2 := by simp [p1, p2]; ring
  have himK : (a • p1 + b • p2).imK = (a + b) / 2 := by simp [p1, p2]; ring
  rw [hre] at hpos
  have hw2 : 2 + (a + b) ≠ 0 := by linarith
  rw [hre, himI, himJ, himK]
  field_simp; nlinarith [hab]

/-- **Vertex-down 24-cell diagonal-plane plan circle**: the great circle on $S^3$ spanned by
$k_0 = \mathbf{k} = \langle 0, 0, 0, 1 \rangle$ and
$w_0 = \langle -1/2, 1/2, -1/2, 1/2 \rangle$ avoids $-\mathbf{1}$ everywhere, maps the six 24-cell
vertices $\pm k_0, \pm w_0, \pm(w_0 - k_0)$ to $(0, 0, \pm 1)$, $(1, -1, \pm 1)$, and
$(-1/3, 1/3, \pm 1/3)$ in $\{y \mid y_0 + y_1 = 0\}$, and projects at exact Euclidean distance
$\sqrt{3/2}$ from $(1/2, -1/2, 0)$. -/
theorem vertexDown_diagPlane_planCircle :
    let k0 : ℍ := ⟨0, 0, 0, 1⟩
    let w0 : ℍ := ⟨-1 / 2, 1 / 2, -1 / 2, 1 / 2⟩
    quatStereo k0 = !₂[0, 0, 1] ∧
      quatStereo (-k0) = !₂[0, 0, -1] ∧
      quatStereo w0 = !₂[1, -1, 1] ∧
      quatStereo (w0 - k0) = !₂[1, -1, -1] ∧
      quatStereo (k0 - w0) = !₂[-1 / 3, 1 / 3, 1 / 3] ∧
      quatStereo (-w0) = !₂[-1 / 3, 1 / 3, -1 / 3] ∧
      ∀ q ∈ Metric.sphere (0 : ℍ) 1 ∩ (Submodule.span ℝ ({k0, w0} : Set ℍ) : Set ℍ),
        q ≠ -1 ∧ quatStereo q 0 + quatStereo q 1 = 0 ∧
          dist (quatStereo q) !₂[1 / 2, -1 / 2, 0] = Real.sqrt (3 / 2) := by
  intro k0 w0
  refine ⟨by ext m; fin_cases m <;> simp [k0],
    by ext m; fin_cases m <;> simp [k0],
    by ext m; fin_cases m <;> simp [w0] <;> norm_num,
    by ext m; fin_cases m <;> simp [k0, w0] <;> norm_num,
    by ext m; fin_cases m <;> simp [k0, w0] <;> norm_num,
    by ext m; fin_cases m <;> simp [w0] <;> norm_num, ?_⟩
  rintro q ⟨hq_sph, hq_span⟩
  rw [SetLike.mem_coe, Submodule.mem_span_pair] at hq_span
  rcases hq_span with ⟨a, b, rfl⟩
  have hnorm1 := re_im_sq_sum_eq_one_of_mem_sphere hq_sph
  have hab : a ^ 2 + a * b + b ^ 2 = 1 := by
    simp only [k0, w0, Quaternion.re_add, Quaternion.re_smul, Quaternion.imI_add,
      Quaternion.imI_smul, Quaternion.imJ_add, Quaternion.imJ_smul, Quaternion.imK_add,
      Quaternion.imK_smul, smul_eq_mul] at hnorm1; linarith
  have hne : a • k0 + b • w0 ≠ -1 := by
    intro h
    have himI := congrArg (fun x : ℍ => x.imI) h
    have hre := congrArg (fun x : ℍ => x.re) h
    simp [k0, w0] at himI hre; linarith
  have hpos := one_add_re_pos_of_mem_sphere_ne_neg_one hq_sph hne
  refine ⟨hne, by simp [k0, w0]; ring, dist_quatStereo_eq _ (Real.sqrt_nonneg _) ?_⟩
  rw [Real.sq_sqrt (by norm_num)]
  have hre : (a • k0 + b • w0).re = -b / 2 := by simp [k0, w0]; ring
  have himI : (a • k0 + b • w0).imI = b / 2 := by simp [k0, w0]; ring
  have himJ : (a • k0 + b • w0).imJ = -b / 2 := by simp [k0, w0]; ring
  have himK : (a • k0 + b • w0).imK = a + b / 2 := by simp [k0, w0]; ring
  rw [hre] at hpos
  have hw2 : 2 + -b ≠ 0 := by linarith
  rw [hre, himI, himJ, himK]
  field_simp; nlinarith [hab]

/-- In the diagonal plane $\{c \in \mathbb{R}^3 \mid c_0 + c_1 = 0\}$, the point $(1/2, -1/2, 0)$
and radius $\sqrt{3/2}$ are the unique center and nonnegative radius equidistant from the
projected vertex-down 24-cell vertices $(0, 0, 1)$, $(0, 0, -1)$, and $(1, -1, 1)$. -/
theorem vertexDownPlanCircle_unique_planar_center_radius
    (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 ≤ r) (hc_plane : c 0 + c 1 = 0) :
    dist (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) c = r ∧
        dist (!₂[0, 0, -1] : EuclideanSpace ℝ (Fin 3)) c = r ∧
        dist (!₂[1, -1, 1] : EuclideanSpace ℝ (Fin 3)) c = r ↔
      c = !₂[1 / 2, -1 / 2, 0] ∧ r = Real.sqrt (3 / 2) := by
  constructor
  · rintro ⟨hd1, hd2, hd3⟩
    have hsq1 : c 0 ^ 2 + c 1 ^ 2 + (1 - c 2) ^ 2 = r ^ 2 := by
      have h := congrArg (· ^ 2) hd1; rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three] at h
      simpa [Real.dist_eq, sq_abs] using h
    have hsq2 : c 0 ^ 2 + c 1 ^ 2 + (-1 - c 2) ^ 2 = r ^ 2 := by
      have h := congrArg (· ^ 2) hd2; rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three] at h
      simpa [Real.dist_eq, sq_abs] using h
    have hsq3 : (1 - c 0) ^ 2 + (-1 - c 1) ^ 2 + (1 - c 2) ^ 2 = r ^ 2 := by
      have h := congrArg (· ^ 2) hd3; rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three] at h
      simpa [Real.dist_eq, sq_abs] using h
    have hc2 : c 2 = 0 := by linarith
    have hc1 : c 1 = -c 0 := by linarith
    rw [hc2, hc1] at hsq1 hsq3
    have hc0 : c 0 = 1 / 2 := by linarith
    have hcext : c = !₂[1 / 2, -1 / 2, 0] := by
      ext m; fin_cases m
      · exact hc0
      · simp; linarith
      · simpa using hc2
    exact ⟨hcext, eq_of_sq_eq_sq_nonneg hr (Real.sqrt_nonneg _)
      (by rw [Real.sq_sqrt (by norm_num)]; nlinarith)⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, ?_, ?_⟩ <;>
      (refine dist_vec3_eq (Real.sqrt_nonneg _) ?_; rw [Real.sq_sqrt (by norm_num)]; norm_num)

/-- No circle of Euclidean radius $\sqrt{2}$ centered in the diagonal plane
$\{c \in \mathbb{R}^3 \mid c_0 + c_1 = 0\}$ passes through the projected vertex-down 24-cell
vertices $(0, 0, 1)$, $(0, 0, -1)$, $(1, -1, 1)$, and $(-1/3, 1/3, 1/3)$ (whose unique planar
circumradius is $\sqrt{3/2}$). -/
theorem not_exists_planar_center_radius_sqrt_two_vertexDownPlanCircle :
    ¬ ∃ c : EuclideanSpace ℝ (Fin 3),
      c 0 + c 1 = 0 ∧
        dist (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) c = Real.sqrt 2 ∧
        dist (!₂[0, 0, -1] : EuclideanSpace ℝ (Fin 3)) c = Real.sqrt 2 ∧
        dist (!₂[1, -1, 1] : EuclideanSpace ℝ (Fin 3)) c = Real.sqrt 2 ∧
        dist (!₂[-1 / 3, 1 / 3, 1 / 3] : EuclideanSpace ℝ (Fin 3)) c = Real.sqrt 2 := by
  rintro ⟨c, hc_plane, hd1, hd2, hd3, _⟩
  have huniq := (vertexDownPlanCircle_unique_planar_center_radius c (Real.sqrt_nonneg 2)
    hc_plane).mp ⟨hd1, hd2, hd3⟩
  have hsq : Real.sqrt 2 ^ 2 = Real.sqrt (3 / 2) ^ 2 := congrArg (· ^ 2) huniq.2
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

end Papers.arxiv_2602_06095
