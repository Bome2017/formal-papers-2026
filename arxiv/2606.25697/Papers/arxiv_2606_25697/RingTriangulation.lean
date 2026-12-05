module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ema Češek, Aleš Vavpetič, "A Quadratic
   $G^1$ Spline Approximation of the Sphere over Uniform Polyhedra", arXiv:2606.25697,
   https://arxiv.org/abs/2606.25697. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25697.Preliminaries
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ring Triangulation: Control Nets, Parameters, and Tangent Normals

Control nets, explicit one-parameter family of parameters, unit-sphere interpolation, vertex
tangency, and exact normal-vector formulas for the three representative quadratic triangular Bézier
patches over $\Delta_1 := V_1 W_1 V_2$, $\Delta_2 := V_1 W_1 W_n$, and $\Delta_3 := W_1 C W_n$
in the $3n$-triangle subdivision of a regular $n$-gonal face.

## Main declarations

- `Papers.arxiv_2606_25697.reflectSigma`, `Papers.arxiv_2606_25697.reflectSigma_involutive`,
  `Papers.arxiv_2606_25697.reflectSigma_eq_reflectPlane`: orthogonal reflection
  `\mathcal{R}_\Sigma` across `\Sigma = \{ \sqrt{1 - c^2} x + c y = 0 \}`.
- `Papers.arxiv_2606_25697.ringZ1`, `Papers.arxiv_2606_25697.ringX2`,
  `Papers.arxiv_2606_25697.ringY2`, `Papers.arxiv_2606_25697.ringX3`,
  `Papers.arxiv_2606_25697.ringZ3`, `Papers.arxiv_2606_25697.ringX4`,
  `Papers.arxiv_2606_25697.ringZ4`, `Papers.arxiv_2606_25697.ringParams_pos`: explicit
  one-parameter family of control-point parameters and strict positivity for `0 < x_1 < c r`.
- `Papers.arxiv_2606_25697.ringPatch1Control`, `Papers.arxiv_2606_25697.ringPatch2Control`,
  `Papers.arxiv_2606_25697.ringPatch3Control`, `Papers.arxiv_2606_25697.ringPatch1`,
  `Papers.arxiv_2606_25697.ringPatch2`, `Papers.arxiv_2606_25697.ringPatch3`: representative
  control nets and quadratic triangular Bézier patches on `\Delta_1, \Delta_2, \Delta_3`.
- `Papers.arxiv_2606_25697.ringPatch_sphere_and_tangency`: unit-sphere interpolation and
  tangency constraints at the vertices.
- `Papers.arxiv_2606_25697.ringPatch1_normal_eq`,
  `Papers.arxiv_2606_25697.ringPatch2_normal_eq`,
  `Papers.arxiv_2606_25697.ringPatch3_normal_eq`,
  `Papers.arxiv_2606_25697.ringPatch_normals_ne_zero`,
  `Papers.arxiv_2606_25697.ringPatch_limit_x1_eq_cr`: exact tangent normal formulas,
  regularity for `0 < x_1 < c r`, and limiting degeneration at `x_1 = c r`.

## Source correspondence

- `Archimedean.tex` (`arXiv:2606.25697`), Section 4, lines 271–370.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_25697

open scoped RealInnerProductSpace

private lemma sq_sqrt_one_sub {t : ℝ} (ht : t ^ 2 ≤ 1) :
    Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 :=
  Real.sq_sqrt (sub_nonneg.mpr ht)

/-- Basic algebraic identities for `\sqrt{1 - c^2}`, `\sqrt{1 - r^2}`, and
`1 - (1 - c^2) r^2` under `c^2 \le 1` and `r^2 < 1`. -/
lemma ring_basis_identities {c r : ℝ} (hc : c ^ 2 ≤ 1) (hr : r ^ 2 < 1) :
    Real.sqrt (1 - c ^ 2) ^ 2 = 1 - c ^ 2 ∧
    Real.sqrt (1 - r ^ 2) ^ 2 = 1 - r ^ 2 ∧
    Real.sqrt (1 - r ^ 2) ≠ 0 ∧
    1 - (1 - c ^ 2) * r ^ 2 ≠ 0 := by
  refine ⟨sq_sqrt_one_sub hc, sq_sqrt_one_sub (le_of_lt hr),
    Real.sqrt_ne_zero'.mpr (by linarith), ?_⟩
  have h1 : (1 - c ^ 2) * r ^ 2 ≤ 1 * r ^ 2 := by nlinarith [sq_nonneg c, sq_nonneg r]
  linarith

/-- First partial derivatives `quadPatch_dxi` and `quadPatch_deta` of a quadratic triangular
Bézier patch at any `(\xi, \eta) \in \mathbb{R}^2`. -/
theorem quadPatch_dxi_deta_eq (P : ℕ × ℕ × ℕ → Vec3) (ξ η : ℝ) :
    quadPatch_dxi P ξ η =
      (2 * (1 - ξ - η)) • (P (1, 0, 1) - P (0, 0, 2)) +
      (2 * ξ) • (P (2, 0, 0) - P (1, 0, 1)) +
      (2 * η) • (P (1, 1, 0) - P (0, 1, 1)) ∧
    quadPatch_deta P ξ η =
      (2 * (1 - ξ - η)) • (P (0, 1, 1) - P (0, 0, 2)) +
      (2 * ξ) • (P (1, 1, 0) - P (1, 0, 1)) +
      (2 * η) • (P (0, 2, 0) - P (0, 1, 1)) := by
  have hfst : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (ξ, η) :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun z : ℝ × ℝ ↦ z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (ξ, η) :=
    hasFDerivAt_snd
  have hlin : HasFDerivAt (fun z : ℝ × ℝ ↦ 1 - z.1 - z.2)
      (-ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) (ξ, η) := by
    convert ((hasFDerivAt_const (1 : ℝ) (ξ, η)).sub hfst).sub hsnd using 1
    ext <;> simp
  have h1 : HasFDerivAt (fun z : ℝ × ℝ ↦ (1 - z.1 - z.2) ^ 2)
      ((2 * (1 - ξ - η)) • (-ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ))
      (ξ, η) := by
    convert hlin.mul hlin using 1
    · ext z; simp [sq]
    · ext <;> simp <;> ring
  have h2 : HasFDerivAt (fun z : ℝ × ℝ ↦ 2 * z.1 * (1 - z.1 - z.2))
      ((2 * (1 - ξ - η) - 2 * ξ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (-2 * ξ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (ξ, η) := by
    convert (hfst.const_mul 2).mul hlin using 1
    ext <;> simp; ring
  have h3 : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1 ^ 2)
      ((2 * ξ) • ContinuousLinearMap.fst ℝ ℝ ℝ) (ξ, η) := by
    convert hfst.mul hfst using 1
    · ext z; simp [sq]
    · ext <;> simp; ring
  have h4 : HasFDerivAt (fun z : ℝ × ℝ ↦ 2 * z.2 * (1 - z.1 - z.2))
      ((-2 * η) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (2 * (1 - ξ - η) - 2 * η) • ContinuousLinearMap.snd ℝ ℝ ℝ) (ξ, η) := by
    convert (hsnd.const_mul 2).mul hlin using 1
    ext <;> simp; ring
  have h5 : HasFDerivAt (fun z : ℝ × ℝ ↦ 2 * z.1 * z.2)
      ((2 * η) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (2 * ξ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (ξ, η) := by
    convert (hfst.const_mul 2).mul hsnd using 1
    ext <;> simp; ring
  have h6 : HasFDerivAt (fun z : ℝ × ℝ ↦ z.2 ^ 2)
      ((2 * η) • ContinuousLinearMap.snd ℝ ℝ ℝ) (ξ, η) := by
    convert hsnd.mul hsnd using 1
    · ext z; simp [sq]
    · ext <;> simp; ring
  have hsum : HasFDerivAt (fun z : ℝ × ℝ ↦ quadPatch P z.1 z.2)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
          ((2 * (1 - ξ - η)) • (P (1, 0, 1) - P (0, 0, 2)) +
           (2 * ξ) • (P (2, 0, 0) - P (1, 0, 1)) +
           (2 * η) • (P (1, 1, 0) - P (0, 1, 1))) +
       (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          ((2 * (1 - ξ - η)) • (P (0, 1, 1) - P (0, 0, 2)) +
           (2 * ξ) • (P (1, 1, 0) - P (1, 0, 1)) +
           (2 * η) • (P (0, 2, 0) - P (0, 1, 1)))) (ξ, η) := by
    have hs :=
      (((((h1.smul_const (P (0, 0, 2))).add (h2.smul_const (P (1, 0, 1)))).add
        (h3.smul_const (P (2, 0, 0)))).add (h4.smul_const (P (0, 1, 1)))).add
        (h5.smul_const (P (1, 1, 0)))).add (h6.smul_const (P (0, 2, 0)))
    rw [show (fun z : ℝ × ℝ ↦ quadPatch P z.1 z.2) = _ from
      funext fun z ↦ quadPatch_apply P z.1 z.2]
    refine hs.congr_fderiv ?_
    ext <;> (simp; ring)
  have huniq := (hasFDerivAt_quadPatch P ξ η).unique hsum
  exact ⟨by simpa using congrArg (fun L ↦ L (1, 0)) huniq,
    by simpa using congrArg (fun L ↦ L (0, 1)) huniq⟩

/-! ### Reflection `\mathcal{R}_\Sigma` across `\Sigma = \{\sqrt{1 - c^2} x + c y = 0\}` -/

/-- Orthogonal reflection `\mathcal{R}_\Sigma` across the vertical plane
`\Sigma = \{ (x, y, z)^T \in \mathbb{R}^3 \mid \sqrt{1 - c^2}\, x + c\, y = 0 \}` containing
the `z`-axis and `\mathbf{b}^1_{0,0,2}`. -/
@[expose] noncomputable def reflectSigma (c : ℝ) (X : Vec3) : Vec3 :=
  let s₀ := Real.sqrt (1 - c ^ 2)
  let d := s₀ * X 0 + c * X 1
  vec3 (X 0 - 2 * s₀ * d) (X 1 - 2 * c * d) (X 2)

lemma reflectSigma_def (c : ℝ) (X : Vec3) :
    reflectSigma c X =
      vec3 (X 0 - 2 * Real.sqrt (1 - c ^ 2) * (Real.sqrt (1 - c ^ 2) * X 0 + c * X 1))
        (X 1 - 2 * c * (Real.sqrt (1 - c ^ 2) * X 0 + c * X 1)) (X 2) :=
  rfl

@[simp]
lemma reflectSigma_apply_zero (c : ℝ) (X : Vec3) :
    reflectSigma c X 0 =
      X 0 - 2 * Real.sqrt (1 - c ^ 2) * (Real.sqrt (1 - c ^ 2) * X 0 + c * X 1) :=
  rfl

@[simp]
lemma reflectSigma_apply_one (c : ℝ) (X : Vec3) :
    reflectSigma c X 1 =
      X 1 - 2 * c * (Real.sqrt (1 - c ^ 2) * X 0 + c * X 1) :=
  rfl

@[simp]
lemma reflectSigma_apply_two (c : ℝ) (X : Vec3) :
    reflectSigma c X 2 = X 2 :=
  rfl

/-- `\mathcal{R}_\Sigma` is an involution whenever `c^2 \le 1`. -/
theorem reflectSigma_involutive {c : ℝ} (hc : c ^ 2 ≤ 1) (X : Vec3) :
    reflectSigma c (reflectSigma c X) = X := by
  have hs : Real.sqrt (1 - c ^ 2) ^ 2 = 1 - c ^ 2 := sq_sqrt_one_sub hc
  have hs3 : Real.sqrt (1 - c ^ 2) ^ 3 = (1 - c ^ 2) * Real.sqrt (1 - c ^ 2) := by
    rw [pow_succ', hs]
    ring
  have hs4 : Real.sqrt (1 - c ^ 2) ^ 4 = (1 - c ^ 2) ^ 2 := by
    calc
      Real.sqrt (1 - c ^ 2) ^ 4 = (Real.sqrt (1 - c ^ 2) ^ 2) ^ 2 := by ring
      _ = (1 - c ^ 2) ^ 2 := by rw [hs]
  refine vec3_ext ?_ ?_ rfl <;>
    · simp only [reflectSigma_apply_zero, reflectSigma_apply_one]
      ring_nf
      simp only [hs4, hs3, hs]
      ring

/-- `\mathcal{R}_\Sigma` coincides with `reflectPlane` across `\Sigma` spanned by
`(c, -\sqrt{1 - c^2}, 0)^T` and `(0, 0, 1)^T` (equivalently spanned by `\mathbf{b}^1_{0,0,2}`
and the `z`-axis for `r \ne 0`). -/
theorem reflectSigma_eq_reflectPlane {c r : ℝ} (hc : c ^ 2 ≤ 1) (hr : r ≠ 0) (X : Vec3) :
    reflectSigma c X =
      reflectPlane 0 (vec3 c (-Real.sqrt (1 - c ^ 2)) 0) (vec3 0 0 1) X ∧
    reflectSigma c X =
      reflectPlane 0 (vec3 (r * c) (-r * Real.sqrt (1 - c ^ 2)) (Real.sqrt (1 - r ^ 2)))
        (vec3 0 0 1) X := by
  have hs : Real.sqrt (1 - c ^ 2) ^ 2 = 1 - c ^ 2 := sq_sqrt_one_sub hc
  have hnorm1 :
      ‖cross3 (vec3 c (-Real.sqrt (1 - c ^ 2)) 0) (vec3 0 0 1)‖ ^ 2 = 1 := by
    rw [cross3_vec3, norm_sq_eq_coord]
    simp only [vec3_apply_zero, vec3_apply_one, vec3_apply_two]
    linear_combination hs
  have hnorm2 :
      ‖cross3 (vec3 (r * c) (-r * Real.sqrt (1 - c ^ 2)) (Real.sqrt (1 - r ^ 2)))
        (vec3 0 0 1)‖ ^ 2 = r ^ 2 := by
    rw [cross3_vec3, norm_sq_eq_coord]
    simp only [vec3_apply_zero, vec3_apply_one, vec3_apply_two]
    linear_combination r ^ 2 * hs
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  constructor
  · rw [reflectPlane_def, orthProjPlane_def, hnorm1]
    refine vec3_ext ?_ ?_ ?_ <;>
      · simp [inner_eq_coord, cross3_vec3]
        ring
  · rw [reflectPlane_def, orthProjPlane_def, hnorm2]
    refine vec3_ext ?_ ?_ ?_ <;>
      · simp [inner_eq_coord, cross3_vec3]
        field_simp [hr2]
        ring

/-- Reflection `\mathcal{R}_\Sigma` of a point `(x, 0, z)^T` in the `xz`-plane. -/
lemma reflectSigma_vec3_zero_y {c : ℝ} (hc : c ^ 2 ≤ 1) (x z : ℝ) :
    reflectSigma c (vec3 x 0 z) =
      vec3 ((2 * c ^ 2 - 1) * x) (-2 * c * Real.sqrt (1 - c ^ 2) * x) z := by
  have hs : Real.sqrt (1 - c ^ 2) ^ 2 = 1 - c ^ 2 := sq_sqrt_one_sub hc
  refine vec3_ext ?_ ?_ rfl
  · simp only [reflectSigma_apply_zero, vec3_apply_zero, vec3_apply_one]
    linear_combination (-2 * x) * hs
  · simp only [reflectSigma_apply_one, vec3_apply_zero, vec3_apply_one]
    ring

/-! ### Explicit Parameters and Positivity -/

/-- Parameter `z_1` for the inner polygon vertex `\mathbf{b}^1_{0,2,0} = (x_1, 0, z_1)^T`. -/
@[expose] noncomputable def ringZ1 (c r x₁ : ℝ) : ℝ :=
  (2 - 2 * c * r * x₁ + (c ^ 2 - 1) * r ^ 2) / (2 * Real.sqrt (1 - r ^ 2))

/-- Parameter `x_2` for the interior control points `\mathbf{b}^1_{0,1,1}` and
`\mathbf{b}^1_{1,1,0}`. -/
@[expose] noncomputable def ringX2 (c r x₁ : ℝ) : ℝ :=
  (c * r + x₁) / 2

/-- Parameter `y_2` for the interior control points `\mathbf{b}^1_{0,1,1}` and
`\mathbf{b}^1_{1,1,0}`. -/
@[expose] noncomputable def ringY2 (c r : ℝ) : ℝ :=
  r * Real.sqrt (1 - c ^ 2) / 2

/-- Parameter `x_3` for `\mathbf{b}^2_{1,1,0}`. -/
@[expose] noncomputable def ringX3 (c x₁ : ℝ) : ℝ :=
  c ^ 2 * x₁

/-- Parameter `z_3` for `\mathbf{b}^2_{1,1,0}`. -/
@[expose] noncomputable def ringZ3 (c r x₁ : ℝ) : ℝ :=
  (2 - 2 * c ^ 3 * r * x₁ + (c ^ 2 - 1) * r ^ 2) / (2 * Real.sqrt (1 - r ^ 2))

/-- Parameter `x_4` for `\mathbf{b}^3_{1,0,1}`. -/
@[expose] noncomputable def ringX4 (x₁ : ℝ) : ℝ :=
  x₁ / 2

/-- Parameter `z_4` for `\mathbf{b}^3_{1,0,1}` and `\mathbf{b}^3_{2,0,0}`. -/
@[expose] noncomputable def ringZ4 (c r x₁ : ℝ) : ℝ :=
  (2 - c * r * x₁ + (c ^ 2 - 1) * r ^ 2) / (2 * Real.sqrt (1 - r ^ 2))

/-- All eight parameters `x_1, z_1, x_2, y_2, x_3, z_3, x_4, z_4` are strictly positive
whenever `0 < c < 1`, `0 < r < 1`, and `0 < x_1 < c r`. -/
theorem ringParams_pos {c r x₁ : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hr0 : 0 < r) (hr1 : r < 1)
    (hx0 : 0 < x₁) (hx1 : x₁ < c * r) :
    0 < x₁ ∧ 0 < ringZ1 c r x₁ ∧ 0 < ringX2 c r x₁ ∧ 0 < ringY2 c r ∧
    0 < ringX3 c x₁ ∧ 0 < ringZ3 c r x₁ ∧ 0 < ringX4 x₁ ∧ 0 < ringZ4 c r x₁ := by
  have hc2 : c ^ 2 < 1 := by nlinarith
  have hr2 : r ^ 2 < 1 := by nlinarith
  have hz0 : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hs0 : 0 < Real.sqrt (1 - c ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hcr_pos : 0 < c * r := mul_pos hc0 hr0
  have hnum1 : 0 < 2 - 2 * c * r * x₁ + (c ^ 2 - 1) * r ^ 2 := by
    have h1 : c * r * x₁ < c ^ 2 * r ^ 2 := by nlinarith
    have h2 : (1 + c ^ 2) * r ^ 2 < 2 := by nlinarith
    linarith
  have hnum3 : 0 < 2 - 2 * c ^ 3 * r * x₁ + (c ^ 2 - 1) * r ^ 2 := by
    have hc3 : c ^ 3 < c := by nlinarith
    have hrx : 0 < r * x₁ := mul_pos hr0 hx0
    have h1 : c ^ 3 * r * x₁ < c * r * x₁ := by nlinarith
    linarith
  have hnum4 : 0 < 2 - c * r * x₁ + (c ^ 2 - 1) * r ^ 2 := by nlinarith
  refine ⟨hx0, div_pos hnum1 (by positivity), by dsimp [ringX2]; linarith,
    by dsimp [ringY2]; positivity, by dsimp [ringX3]; positivity,
    div_pos hnum3 (by positivity), by dsimp [ringX4]; linarith,
    div_pos hnum4 (by positivity)⟩

/-! ### Control Points and Bézier Patches over `\Delta_1, \Delta_2, \Delta_3` -/

/-- Control net `\mathbf{b}^1_{i,j,k}` for the representative patch `\mathbf{p}_1` over
`\Delta_1 := V_1 W_1 V_2`. -/
@[expose] noncomputable def ringPatch1Control (c r x₁ : ℝ) : ℕ × ℕ × ℕ → Vec3
  | (0, 0, 2) => vec3 (r * c) (-r * Real.sqrt (1 - c ^ 2)) (Real.sqrt (1 - r ^ 2))
  | (0, 2, 0) => vec3 x₁ 0 (ringZ1 c r x₁)
  | (2, 0, 0) => vec3 (r * c) (r * Real.sqrt (1 - c ^ 2)) (Real.sqrt (1 - r ^ 2))
  | (0, 1, 1) =>
      let x₂ := ringX2 c r x₁
      let y₂ := ringY2 c r
      vec3 x₂ (-y₂)
        ((1 - r * (c * x₂ + y₂ * Real.sqrt (1 - c ^ 2))) / Real.sqrt (1 - r ^ 2))
  | (1, 0, 1) =>
      let denom := 1 - (1 - c ^ 2) * r ^ 2
      vec3 (c * r / denom) 0 (Real.sqrt (1 - r ^ 2) / denom)
  | (1, 1, 0) =>
      let x₂ := ringX2 c r x₁
      let y₂ := ringY2 c r
      vec3 x₂ y₂
        ((1 - r * (c * x₂ + y₂ * Real.sqrt (1 - c ^ 2))) / Real.sqrt (1 - r ^ 2))
  | _ => 0

/-- Control net `\mathbf{b}^2_{i,j,k}` for the representative patch `\mathbf{p}_2` over
`\Delta_2 := V_1 W_1 W_n`. -/
@[expose] noncomputable def ringPatch2Control (c r x₁ : ℝ) : ℕ × ℕ × ℕ → Vec3
  | (0, 0, 2) => ringPatch1Control c r x₁ (0, 0, 2)
  | (0, 1, 1) => ringPatch1Control c r x₁ (0, 1, 1)
  | (0, 2, 0) => ringPatch1Control c r x₁ (0, 2, 0)
  | (1, 0, 1) => reflectSigma c (ringPatch1Control c r x₁ (0, 1, 1))
  | (1, 1, 0) =>
      vec3 (ringX3 c x₁) (-(Real.sqrt (1 - c ^ 2) / c) * ringX3 c x₁) (ringZ3 c r x₁)
  | (2, 0, 0) => reflectSigma c (ringPatch1Control c r x₁ (0, 2, 0))
  | _ => 0

/-- Control net `\mathbf{b}^3_{i,j,k}` for the representative patch `\mathbf{p}_3` over
`\Delta_3 := W_1 C W_n`. -/
@[expose] noncomputable def ringPatch3Control (c r x₁ : ℝ) : ℕ × ℕ × ℕ → Vec3
  | (0, 0, 2) => ringPatch2Control c r x₁ (0, 2, 0)
  | (0, 1, 1) => ringPatch2Control c r x₁ (1, 1, 0)
  | (0, 2, 0) => ringPatch2Control c r x₁ (2, 0, 0)
  | (1, 0, 1) => vec3 (ringX4 x₁) 0 (ringZ4 c r x₁)
  | (1, 1, 0) => reflectSigma c (vec3 (ringX4 x₁) 0 (ringZ4 c r x₁))
  | (2, 0, 0) => vec3 0 0 (ringZ4 c r x₁)
  | _ => 0

private lemma ringPatch1Control_011_z {c r : ℝ} (hc : c ^ 2 ≤ 1) (x₁ : ℝ) :
    (1 - r * (c * ringX2 c r x₁ + ringY2 c r * Real.sqrt (1 - c ^ 2))) /
        Real.sqrt (1 - r ^ 2) =
      (2 - r ^ 2 - c * r * x₁) / (2 * Real.sqrt (1 - r ^ 2)) := by
  have hs : Real.sqrt (1 - c ^ 2) ^ 2 = 1 - c ^ 2 := sq_sqrt_one_sub hc
  dsimp [ringX2, ringY2]
  have hnum : 1 - r * (c * ((c * r + x₁) / 2) + r * Real.sqrt (1 - c ^ 2) / 2 *
      Real.sqrt (1 - c ^ 2)) = (2 - r ^ 2 - c * r * x₁) / 2 := by
    ring_nf
    simp only [hs]
    ring
  rw [hnum, div_div, mul_comm (2 : ℝ)]

private lemma ringPatch1Control_011_eq {c r : ℝ} (hc : c ^ 2 ≤ 1) (x₁ : ℝ) :
    ringPatch1Control c r x₁ (0, 1, 1) =
      vec3 ((c * r + x₁) / 2) (-r * Real.sqrt (1 - c ^ 2) / 2)
        ((2 - r ^ 2 - c * r * x₁) / (2 * Real.sqrt (1 - r ^ 2))) := by
  simp only [ringPatch1Control]
  refine vec3_ext ?_ ?_ ?_
  · simp [ringX2]
  · simp [ringY2]; ring
  · simp only [vec3_apply_two, ringPatch1Control_011_z hc x₁]

/-- Action of `\mathcal{R}_\Sigma` on `\mathbf{b}^1_{0,0,2}`, `\mathbf{b}^1_{0,2,0}`,
`\mathbf{b}^1_{0,1,1}`, and `\mathbf{b}^3_{1,0,1}`. -/
theorem reflectSigma_ringPatch_controls {c r : ℝ} (hc : c ^ 2 ≤ 1) (x₁ : ℝ) :
    reflectSigma c (ringPatch1Control c r x₁ (0, 0, 2)) =
      ringPatch1Control c r x₁ (0, 0, 2) ∧
    reflectSigma c (ringPatch1Control c r x₁ (0, 2, 0)) =
      vec3 ((2 * c ^ 2 - 1) * x₁) (-2 * c * Real.sqrt (1 - c ^ 2) * x₁) (ringZ1 c r x₁) ∧
    reflectSigma c (ringPatch1Control c r x₁ (0, 1, 1)) =
      vec3 ((c * r + (2 * c ^ 2 - 1) * x₁) / 2)
        (-Real.sqrt (1 - c ^ 2) * (r + 2 * c * x₁) / 2)
        ((2 - r ^ 2 - c * r * x₁) / (2 * Real.sqrt (1 - r ^ 2))) ∧
    reflectSigma c (ringPatch3Control c r x₁ (1, 0, 1)) =
      vec3 ((2 * c ^ 2 - 1) * ringX4 x₁)
        (-2 * c * Real.sqrt (1 - c ^ 2) * ringX4 x₁) (ringZ4 c r x₁) := by
  have hs : Real.sqrt (1 - c ^ 2) ^ 2 = 1 - c ^ 2 := sq_sqrt_one_sub hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine vec3_ext ?_ ?_ rfl
    · simp only [ringPatch1Control, reflectSigma_apply_zero, vec3_apply_zero, vec3_apply_one]
      ring
    · simp only [ringPatch1Control, reflectSigma_apply_one, vec3_apply_zero, vec3_apply_one]
      ring
  · simpa [ringPatch1Control] using reflectSigma_vec3_zero_y hc x₁ (ringZ1 c r x₁)
  · rw [ringPatch1Control_011_eq hc]
    refine vec3_ext ?_ ?_ rfl
    · simp only [reflectSigma_apply_zero, vec3_apply_zero, vec3_apply_one]
      ring_nf
      simp only [hs]
      ring
    · simp only [reflectSigma_apply_one, vec3_apply_zero, vec3_apply_one]
      ring
  · simpa [ringPatch3Control] using reflectSigma_vec3_zero_y hc (ringX4 x₁) (ringZ4 c r x₁)

/-- Expanded coordinate formula for `\mathbf{b}^2_{1,0,1}` under `c^2 \le 1`. -/
lemma ringPatch2Control_101_eq {c r : ℝ} (hc : c ^ 2 ≤ 1) (x₁ : ℝ) :
    ringPatch2Control c r x₁ (1, 0, 1) =
      vec3 ((c * r + (2 * c ^ 2 - 1) * x₁) / 2)
        (-Real.sqrt (1 - c ^ 2) * (r + 2 * c * x₁) / 2)
        ((2 - r ^ 2 - c * r * x₁) / (2 * Real.sqrt (1 - r ^ 2))) :=
  (reflectSigma_ringPatch_controls hc x₁).2.2.1

/-- Expanded coordinate formula for `\mathbf{b}^2_{2,0,0}` under `c^2 \le 1`. -/
lemma ringPatch2Control_200_eq {c r : ℝ} (hc : c ^ 2 ≤ 1) (x₁ : ℝ) :
    ringPatch2Control c r x₁ (2, 0, 0) =
      vec3 ((2 * c ^ 2 - 1) * x₁) (-2 * c * Real.sqrt (1 - c ^ 2) * x₁) (ringZ1 c r x₁) :=
  (reflectSigma_ringPatch_controls hc x₁).2.1

/-- Expanded coordinate formula for `\mathbf{b}^3_{1,1,0}` under `c^2 \le 1`. -/
lemma ringPatch3Control_110_eq {c r : ℝ} (hc : c ^ 2 ≤ 1) (x₁ : ℝ) :
    ringPatch3Control c r x₁ (1, 1, 0) =
      vec3 ((2 * c ^ 2 - 1) * ringX4 x₁)
        (-2 * c * Real.sqrt (1 - c ^ 2) * ringX4 x₁) (ringZ4 c r x₁) :=
  (reflectSigma_ringPatch_controls hc x₁).2.2.2

/-- Quadratic triangular Bézier patch `\mathbf{p}_1(\xi, \eta)` over `\Delta_1 := V_1 W_1 V_2`. -/
@[expose] noncomputable def ringPatch1 (c r x₁ ξ η : ℝ) : Vec3 :=
  quadPatch (ringPatch1Control c r x₁) ξ η

lemma ringPatch1_apply (c r x₁ ξ η : ℝ) :
    ringPatch1 c r x₁ ξ η = quadPatch (ringPatch1Control c r x₁) ξ η := rfl

/-- Quadratic triangular Bézier patch `\mathbf{p}_2(\xi, \eta)` over `\Delta_2 := V_1 W_1 W_n`. -/
@[expose] noncomputable def ringPatch2 (c r x₁ ξ η : ℝ) : Vec3 :=
  quadPatch (ringPatch2Control c r x₁) ξ η

lemma ringPatch2_apply (c r x₁ ξ η : ℝ) :
    ringPatch2 c r x₁ ξ η = quadPatch (ringPatch2Control c r x₁) ξ η := rfl

/-- Quadratic triangular Bézier patch `\mathbf{p}_3(\xi, \eta)` over `\Delta_3 := W_1 C W_n`. -/
@[expose] noncomputable def ringPatch3 (c r x₁ ξ η : ℝ) : Vec3 :=
  quadPatch (ringPatch3Control c r x₁) ξ η

lemma ringPatch3_apply (c r x₁ ξ η : ℝ) :
    ringPatch3 c r x₁ ξ η = quadPatch (ringPatch3Control c r x₁) ξ η := rfl

/-! ### Sphere Interpolation and Vertex Tangency Conditions -/

/-- The outer vertices `\mathbf{b}^1_{0,0,2}` and `\mathbf{b}^1_{2,0,0}` lie on the unit sphere
`\mathcal{S}`, `\mathbf{b}^1_{1,0,1}` lies in the plane through `\mathbf{b}^1_{0,0,2},
\mathbf{b}^1_{2,0,0}, 0` and in both vertex sphere tangent planes, `\mathbf{b}^1_{0,1,1}` and
`\mathbf{b}^1_{1,1,0}` lie in the sphere tangent planes at `\mathbf{b}^1_{0,0,2}` and
`\mathbf{b}^1_{2,0,0}`, and `\mathbf{b}^3_{1,0,1} - \mathbf{b}^3_{2,0,0}` is orthogonal to
`\mathbf{b}^3_{2,0,0}`. -/
theorem ringPatch_sphere_and_tangency {c r : ℝ}
    (hc : c ^ 2 ≤ 1) (hr : r ^ 2 < 1) (x₁ : ℝ) :
    let b1 := ringPatch1Control c r x₁
    let b3 := ringPatch3Control c r x₁
    b1 (0, 0, 2) ∈ unitSphere3 ∧
    b1 (2, 0, 0) ∈ unitSphere3 ∧
    b1 (1, 0, 1) =
      (1 / (2 * (1 - (1 - c ^ 2) * r ^ 2))) • (b1 (0, 0, 2) + b1 (2, 0, 0)) ∧
    ⟪b1 (1, 0, 1) - b1 (0, 0, 2), b1 (0, 0, 2)⟫ = 0 ∧
    ⟪b1 (1, 0, 1) - b1 (2, 0, 0), b1 (2, 0, 0)⟫ = 0 ∧
    ⟪b1 (0, 1, 1) - b1 (0, 0, 2), b1 (0, 0, 2)⟫ = 0 ∧
    ⟪b1 (1, 1, 0) - b1 (2, 0, 0), b1 (2, 0, 0)⟫ = 0 ∧
    ⟪b3 (1, 0, 1) - b3 (2, 0, 0), b3 (2, 0, 0)⟫ = 0 := by
  rcases ring_basis_identities hc hr with ⟨hs, hz, hz0, hD⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_unitSphere3_iff]
    simp only [ringPatch1Control, vec3_apply_zero, vec3_apply_one, vec3_apply_two]
    linear_combination r ^ 2 * hs + hz
  · rw [mem_unitSphere3_iff]
    simp only [ringPatch1Control, vec3_apply_zero, vec3_apply_one, vec3_apply_two]
    linear_combination r ^ 2 * hs + hz
  · refine vec3_ext ?_ ?_ ?_ <;>
      · simp only [ringPatch1Control, vec3_add, smul_vec3, vec3_apply_zero, vec3_apply_one,
          vec3_apply_two]
        set D : ℝ := 1 - (1 - c ^ 2) * r ^ 2
        field_simp [hD]
        ring
  · simp only [ringPatch1Control, inner_eq_coord, vec3_sub, vec3_apply_zero, vec3_apply_one,
      vec3_apply_two]
    set D : ℝ := 1 - (1 - c ^ 2) * r ^ 2
    field_simp [hD]
    dsimp [D]
    ring_nf
    simp only [hs, hz]
    ring
  · simp only [ringPatch1Control, inner_eq_coord, vec3_sub, vec3_apply_zero, vec3_apply_one,
      vec3_apply_two]
    set D : ℝ := 1 - (1 - c ^ 2) * r ^ 2
    field_simp [hD]
    dsimp [D]
    ring_nf
    simp only [hs, hz]
    ring
  · simp only [ringPatch1Control, inner_eq_coord, vec3_sub, vec3_apply_zero, vec3_apply_one,
      vec3_apply_two]
    field_simp [hz0]
    ring_nf
    simp only [hs, hz]
    ring
  · simp only [ringPatch1Control, inner_eq_coord, vec3_sub, vec3_apply_zero, vec3_apply_one,
      vec3_apply_two]
    field_simp [hz0]
    ring_nf
    simp only [hs, hz]
    ring
  · simp [ringPatch3Control, inner_eq_coord]

/-! ### Exact Normal Vector Formulas and Regularity -/

/-- Exact formula for `\mathbf{n}_1(\xi, \eta) = \partial_\xi \mathbf{p}_1(\xi, \eta) \times
\partial_\eta \mathbf{p}_1(\xi, \eta)`. -/
theorem ringPatch1_normal_eq {c r : ℝ}
    (hc : c ^ 2 ≤ 1) (hr : r ^ 2 < 1) (x₁ ξ η : ℝ) :
    cross3 (quadPatch_dxi (ringPatch1Control c r x₁) ξ η)
        (quadPatch_deta (ringPatch1Control c r x₁) ξ η) =
      ((2 * Real.sqrt (1 - c ^ 2) * r) /
          ((1 - (1 - c ^ 2) * r ^ 2) * Real.sqrt (1 - r ^ 2)) *
        ((c * r - x₁) + (1 - c ^ 2) * r ^ 2 * (x₁ - c * r * η))) •
      vec3 (c * r) (Real.sqrt (1 - c ^ 2) * r * (η + 2 * ξ - 1)) (Real.sqrt (1 - r ^ 2)) := by
  rcases ring_basis_identities hc hr with ⟨hs, hz, hz0, hD⟩
  have hs3 : Real.sqrt (1 - c ^ 2) ^ 3 = Real.sqrt (1 - c ^ 2) * (1 - c ^ 2) := by
    rw [pow_succ, hs]; ring
  rcases quadPatch_dxi_deta_eq (ringPatch1Control c r x₁) ξ η with ⟨hdxi, hdeta⟩
  rw [hdxi, hdeta]
  simp only [ringPatch1Control, ringX2, ringY2, ringZ1, vec3_sub]
  refine vec3_ext ?_ ?_ ?_
  · simp only [cross3_apply_zero, smul_vec3, PiLp.add_apply,
      vec3_apply_zero, vec3_apply_one, vec3_apply_two]
    set D : ℝ := 1 - (1 - c ^ 2) * r ^ 2
    field_simp [hz0, hD]
    dsimp [D]
    ring_nf
    simp only [hs3, hz]
    ring
  · simp only [cross3_apply_one, smul_vec3, PiLp.add_apply,
      vec3_apply_zero, vec3_apply_one, vec3_apply_two]
    set D : ℝ := 1 - (1 - c ^ 2) * r ^ 2
    field_simp [hz0, hD]
    dsimp [D]
    ring_nf
    simp only [hs, hz]
    ring
  · simp only [cross3_apply_two, smul_vec3, PiLp.add_apply,
      vec3_apply_zero, vec3_apply_one, vec3_apply_two]
    set D : ℝ := 1 - (1 - c ^ 2) * r ^ 2
    field_simp [hD]
    dsimp [D]
    ring

/-- Exact formula for `\mathbf{n}_2(\xi, \eta) = \partial_\xi \mathbf{p}_2(\xi, \eta) \times
\partial_\eta \mathbf{p}_2(\xi, \eta)`. -/
theorem ringPatch2_normal_eq {c r : ℝ}
    (hc : c ^ 2 ≤ 1) (hr : r ^ 2 < 1) (x₁ ξ η : ℝ) :
    cross3 (quadPatch_dxi (ringPatch2Control c r x₁) ξ η)
        (quadPatch_deta (ringPatch2Control c r x₁) ξ η) =
      ((2 * Real.sqrt (1 - c ^ 2)) / Real.sqrt (1 - r ^ 2) * x₁ * (c * x₁ - r)) •
      vec3 (c * r * (1 - 2 * (1 - c ^ 2) * ξ))
        (Real.sqrt (1 - c ^ 2) * r * (η + (1 - 2 * c ^ 2) * ξ - 1))
        (Real.sqrt (1 - r ^ 2)) := by
  rcases ring_basis_identities hc hr with ⟨hs, hz, hz0, _⟩
  have hs3 : Real.sqrt (1 - c ^ 2) ^ 3 = Real.sqrt (1 - c ^ 2) * (1 - c ^ 2) := by
    rw [pow_succ, hs]; ring
  rcases quadPatch_dxi_deta_eq (ringPatch2Control c r x₁) ξ η with ⟨hdxi, hdeta⟩
  rw [hdxi, hdeta, ringPatch2Control_101_eq hc, ringPatch2Control_200_eq hc]
  simp only [ringPatch2Control, ringPatch1Control, ringX2, ringY2, ringX3, ringZ1, ringZ3,
    vec3_sub]
  refine vec3_ext ?_ ?_ ?_
  · simp only [cross3_apply_zero, smul_vec3, PiLp.add_apply,
      vec3_apply_zero, vec3_apply_one, vec3_apply_two]
    field_simp [hz0]
    ring_nf
    simp only [hs3, hz]
    ring
  · simp only [cross3_apply_one, smul_vec3, PiLp.add_apply,
      vec3_apply_zero, vec3_apply_one, vec3_apply_two]
    field_simp [hz0]
    ring_nf
    simp only [hs, hz]
    ring
  · simp only [cross3_apply_two, smul_vec3, PiLp.add_apply,
      vec3_apply_zero, vec3_apply_one, vec3_apply_two]
    field_simp [hz0]
    ring_nf

/-- Exact formula for `\mathbf{n}_3(\xi, \eta) = \partial_\xi \mathbf{p}_3(\xi, \eta) \times
\partial_\eta \mathbf{p}_3(\xi, \eta)`. -/
theorem ringPatch3_normal_eq {c r : ℝ}
    (hc : c ^ 2 ≤ 1) (hr : r ^ 2 < 1) (x₁ ξ η : ℝ) :
    cross3 (quadPatch_dxi (ringPatch3Control c r x₁) ξ η)
        (quadPatch_deta (ringPatch3Control c r x₁) ξ η) =
      (2 * (c * Real.sqrt (1 - c ^ 2)) / Real.sqrt (1 - r ^ 2) * x₁ ^ 2) •
      vec3 (c * r * (1 - 2 * (1 - c ^ 2) * η - ξ))
        (-2 * c ^ 2 * Real.sqrt (1 - c ^ 2) * r * η)
        (Real.sqrt (1 - r ^ 2)) := by
  rcases ring_basis_identities hc hr with ⟨hs, _, hz0, _⟩
  rcases quadPatch_dxi_deta_eq (ringPatch3Control c r x₁) ξ η with ⟨hdxi, hdeta⟩
  rw [hdxi, hdeta]
  simp only [ringPatch3Control, ringPatch2Control, ringPatch1Control, ringX3, ringX4, ringZ1,
    ringZ3, ringZ4, reflectSigma_vec3_zero_y hc, vec3_sub]
  refine vec3_ext ?_ ?_ ?_
  · simp only [cross3_apply_zero, smul_vec3, PiLp.add_apply,
      vec3_apply_zero, vec3_apply_one, vec3_apply_two]
    field_simp [hz0]
    ring
  · simp only [cross3_apply_one, smul_vec3, PiLp.add_apply,
      vec3_apply_zero, vec3_apply_one, vec3_apply_two]
    field_simp [hz0]
    ring_nf
    simp only [hs]
    ring
  · simp only [cross3_apply_two, smul_vec3, PiLp.add_apply,
      vec3_apply_zero, vec3_apply_one, vec3_apply_two]
    field_simp [hz0]
    ring

/-- All three tangent normal vectors `\mathbf{n}_1, \mathbf{n}_2, \mathbf{n}_3` are nonzero
everywhere on the standard 2-simplex `Polynomial.stdSimplex2D` whenever `0 < c < 1`,
`0 < r < 1`, and `0 < x_1 < c r`. -/
theorem ringPatch_normals_ne_zero {c r x₁ ξ η : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hr0 : 0 < r) (hr1 : r < 1)
    (hx0 : 0 < x₁) (hx1 : x₁ < c * r) (hΔ : (ξ, η) ∈ Polynomial.stdSimplex2D) :
    cross3 (quadPatch_dxi (ringPatch1Control c r x₁) ξ η)
        (quadPatch_deta (ringPatch1Control c r x₁) ξ η) ≠ 0 ∧
    cross3 (quadPatch_dxi (ringPatch2Control c r x₁) ξ η)
        (quadPatch_deta (ringPatch2Control c r x₁) ξ η) ≠ 0 ∧
    cross3 (quadPatch_dxi (ringPatch3Control c r x₁) ξ η)
        (quadPatch_deta (ringPatch3Control c r x₁) ξ η) ≠ 0 := by
  have hc2 : c ^ 2 < 1 := by nlinarith
  have hr2 : r ^ 2 < 1 := by nlinarith
  have hs0 : 0 < Real.sqrt (1 - c ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hz0 : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hD : 0 < 1 - (1 - c ^ 2) * r ^ 2 := by
    have h1 : (1 - c ^ 2) * r ^ 2 < 1 * 1 := by nlinarith
    linarith
  rcases Polynomial.mem_stdSimplex2D.mp hΔ with ⟨hξ, _, hξη⟩
  have hη1 : η ≤ 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have h2 := congrArg (fun v : Vec3 ↦ v 2) h0
    rw [ringPatch1_normal_eq (le_of_lt hc2) hr2] at h2
    simp only [smul_vec3, vec3_apply_two, PiLp.zero_apply] at h2
    have hlin : 0 < (c * r - x₁) + (1 - c ^ 2) * r ^ 2 * (x₁ - c * r * η) := by
      have hcrη : c * r * η ≤ c * r := by nlinarith [mul_pos hc0 hr0]
      have hmono : (1 - c ^ 2) * r ^ 2 * (x₁ - c * r) ≤
          (1 - c ^ 2) * r ^ 2 * (x₁ - c * r * η) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hfac : 0 < (c * r - x₁) * (1 - (1 - c ^ 2) * r ^ 2) :=
        mul_pos (by linarith) hD
      linarith
    have hpos : 0 < (2 * Real.sqrt (1 - c ^ 2) * r) /
        ((1 - (1 - c ^ 2) * r ^ 2) * Real.sqrt (1 - r ^ 2)) *
        ((c * r - x₁) + (1 - c ^ 2) * r ^ 2 * (x₁ - c * r * η)) * Real.sqrt (1 - r ^ 2) := by
      positivity
    linarith
  · intro h0
    have h2 := congrArg (fun v : Vec3 ↦ v 2) h0
    rw [ringPatch2_normal_eq (le_of_lt hc2) hr2] at h2
    simp only [smul_vec3, vec3_apply_two, PiLp.zero_apply] at h2
    have hcxr : c * x₁ - r < 0 := by nlinarith
    have hneg : (2 * Real.sqrt (1 - c ^ 2)) / Real.sqrt (1 - r ^ 2) * x₁ * (c * x₁ - r) *
        Real.sqrt (1 - r ^ 2) < 0 := by
      have hpre : 0 < (2 * Real.sqrt (1 - c ^ 2)) / Real.sqrt (1 - r ^ 2) * x₁ *
          Real.sqrt (1 - r ^ 2) := by positivity
      nlinarith
    linarith
  · intro h0
    have h2 := congrArg (fun v : Vec3 ↦ v 2) h0
    rw [ringPatch3_normal_eq (le_of_lt hc2) hr2] at h2
    simp only [smul_vec3, vec3_apply_two, PiLp.zero_apply] at h2
    have hpos : 0 < 2 * (c * Real.sqrt (1 - c ^ 2)) / Real.sqrt (1 - r ^ 2) * x₁ ^ 2 *
        Real.sqrt (1 - r ^ 2) := by positivity
    linarith

/-- In the limiting case `x_1 = c r`, the tangent normal `\mathbf{n}_1(\xi, \eta)` vanishes
on `Polynomial.stdSimplex2D` if and only if `(\xi, \eta) = (0, 1)` (i.e. at `\mathbf{p}_1(0, 1) =
\mathbf{p}_2(0, 1) = \mathbf{p}_3(0, 0)`), while `\mathbf{n}_2` and `\mathbf{n}_3` remain
nowhere zero on `Polynomial.stdSimplex2D`. -/
theorem ringPatch_limit_x1_eq_cr {c r ξ η : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hr0 : 0 < r) (hr1 : r < 1)
    (hΔ : (ξ, η) ∈ Polynomial.stdSimplex2D) :
    (cross3 (quadPatch_dxi (ringPatch1Control c r (c * r)) ξ η)
        (quadPatch_deta (ringPatch1Control c r (c * r)) ξ η) = 0 ↔ ξ = 0 ∧ η = 1) ∧
    cross3 (quadPatch_dxi (ringPatch2Control c r (c * r)) ξ η)
        (quadPatch_deta (ringPatch2Control c r (c * r)) ξ η) ≠ 0 ∧
    cross3 (quadPatch_dxi (ringPatch3Control c r (c * r)) ξ η)
        (quadPatch_deta (ringPatch3Control c r (c * r)) ξ η) ≠ 0 := by
  have hc2 : c ^ 2 < 1 := by nlinarith
  have hr2 : r ^ 2 < 1 := by nlinarith
  have hs0 : 0 < Real.sqrt (1 - c ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hz0 : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hD : 0 < 1 - (1 - c ^ 2) * r ^ 2 := by
    have h1 : (1 - c ^ 2) * r ^ 2 < 1 * 1 := by nlinarith
    linarith
  rcases Polynomial.mem_stdSimplex2D.mp hΔ with ⟨hξ0, _, hξη⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [ringPatch1_normal_eq (le_of_lt hc2) hr2]
    constructor
    · intro h0
      have h2 := congrArg (fun v : Vec3 ↦ v 2) h0
      simp only [smul_vec3, vec3_apply_two, PiLp.zero_apply] at h2
      have hfac :
          ((2 * Real.sqrt (1 - c ^ 2) * r) /
            ((1 - (1 - c ^ 2) * r ^ 2) * Real.sqrt (1 - r ^ 2)) *
            ((c * r - c * r) + (1 - c ^ 2) * r ^ 2 * (c * r - c * r * η))) *
            Real.sqrt (1 - r ^ 2) =
          (2 * Real.sqrt (1 - c ^ 2) * (1 - c ^ 2) * c * r ^ 4 /
            (1 - (1 - c ^ 2) * r ^ 2)) * (1 - η) := by
        field_simp [ne_of_gt hD, ne_of_gt hz0]
        ring
      rw [hfac] at h2
      have hpre : 0 < 2 * Real.sqrt (1 - c ^ 2) * (1 - c ^ 2) * c * r ^ 4 /
          (1 - (1 - c ^ 2) * r ^ 2) := by positivity
      have hη1 : η = 1 := by
        rcases mul_eq_zero.mp h2 with hp | h1η
        · linarith
        · linarith
      exact ⟨by linarith, hη1⟩
    · rintro ⟨_, rfl⟩
      have hzero : (c * r - c * r) + (1 - c ^ 2) * r ^ 2 * (c * r - c * r * 1) = 0 := by ring
      rw [hzero, mul_zero, zero_smul]
  · intro h0
    have h2 := congrArg (fun v : Vec3 ↦ v 2) h0
    rw [ringPatch2_normal_eq (le_of_lt hc2) hr2] at h2
    simp only [smul_vec3, vec3_apply_two, PiLp.zero_apply] at h2
    have hneg : (2 * Real.sqrt (1 - c ^ 2)) / Real.sqrt (1 - r ^ 2) * (c * r) *
        (c * (c * r) - r) * Real.sqrt (1 - r ^ 2) < 0 := by
      have h1 : c * (c * r) - r = -r * (1 - c ^ 2) := by ring
      have h2' : 0 < (2 * Real.sqrt (1 - c ^ 2)) / Real.sqrt (1 - r ^ 2) * (c * r) *
          (r * (1 - c ^ 2)) * Real.sqrt (1 - r ^ 2) := by positivity
      linarith
    linarith
  · intro h0
    have h2 := congrArg (fun v : Vec3 ↦ v 2) h0
    rw [ringPatch3_normal_eq (le_of_lt hc2) hr2] at h2
    simp only [smul_vec3, vec3_apply_two, PiLp.zero_apply] at h2
    have hpos : 0 < 2 * (c * Real.sqrt (1 - c ^ 2)) / Real.sqrt (1 - r ^ 2) * (c * r) ^ 2 *
        Real.sqrt (1 - r ^ 2) := by positivity
    linarith

@[simp]
lemma ringZ1_eq (c r x₁ : ℝ) :
    ringZ1 c r x₁ =
      (2 - 2 * c * r * x₁ + (c ^ 2 - 1) * r ^ 2) / (2 * Real.sqrt (1 - r ^ 2)) := rfl

@[simp]
lemma ringX2_eq (c r x₁ : ℝ) : ringX2 c r x₁ = (c * r + x₁) / 2 := rfl

@[simp]
lemma ringY2_eq (c r : ℝ) : ringY2 c r = r * Real.sqrt (1 - c ^ 2) / 2 := rfl

@[simp]
lemma ringX3_eq (c x₁ : ℝ) : ringX3 c x₁ = c ^ 2 * x₁ := rfl

@[simp]
lemma ringZ3_eq (c r x₁ : ℝ) :
    ringZ3 c r x₁ =
      (2 - 2 * c ^ 3 * r * x₁ + (c ^ 2 - 1) * r ^ 2) / (2 * Real.sqrt (1 - r ^ 2)) := rfl

@[simp]
lemma ringX4_eq (x₁ : ℝ) : ringX4 x₁ = x₁ / 2 := rfl

@[simp]
lemma ringZ4_eq (c r x₁ : ℝ) :
    ringZ4 c r x₁ =
      (2 - c * r * x₁ + (c ^ 2 - 1) * r ^ 2) / (2 * Real.sqrt (1 - r ^ 2)) := rfl

@[simp]
lemma ringPatch1Control_002 (c r x₁ : ℝ) :
    ringPatch1Control c r x₁ (0, 0, 2) =
      vec3 (r * c) (-r * Real.sqrt (1 - c ^ 2)) (Real.sqrt (1 - r ^ 2)) := rfl

@[simp]
lemma ringPatch1Control_020 (c r x₁ : ℝ) :
    ringPatch1Control c r x₁ (0, 2, 0) = vec3 x₁ 0 (ringZ1 c r x₁) := rfl

@[simp]
lemma ringPatch1Control_200 (c r x₁ : ℝ) :
    ringPatch1Control c r x₁ (2, 0, 0) =
      vec3 (r * c) (r * Real.sqrt (1 - c ^ 2)) (Real.sqrt (1 - r ^ 2)) := rfl

@[simp]
lemma ringPatch1Control_011 (c r x₁ : ℝ) :
    ringPatch1Control c r x₁ (0, 1, 1) =
      vec3 (ringX2 c r x₁) (-ringY2 c r)
        ((1 - r * (c * ringX2 c r x₁ + ringY2 c r * Real.sqrt (1 - c ^ 2))) /
          Real.sqrt (1 - r ^ 2)) := rfl

@[simp]
lemma ringPatch1Control_101 (c r x₁ : ℝ) :
    ringPatch1Control c r x₁ (1, 0, 1) =
      vec3 (c * r / (1 - (1 - c ^ 2) * r ^ 2)) 0
        (Real.sqrt (1 - r ^ 2) / (1 - (1 - c ^ 2) * r ^ 2)) := rfl

@[simp]
lemma ringPatch1Control_110 (c r x₁ : ℝ) :
    ringPatch1Control c r x₁ (1, 1, 0) =
      vec3 (ringX2 c r x₁) (ringY2 c r)
        ((1 - r * (c * ringX2 c r x₁ + ringY2 c r * Real.sqrt (1 - c ^ 2))) /
          Real.sqrt (1 - r ^ 2)) := rfl

@[simp]
lemma ringPatch2Control_002 (c r x₁ : ℝ) :
    ringPatch2Control c r x₁ (0, 0, 2) = ringPatch1Control c r x₁ (0, 0, 2) := rfl

@[simp]
lemma ringPatch2Control_011 (c r x₁ : ℝ) :
    ringPatch2Control c r x₁ (0, 1, 1) = ringPatch1Control c r x₁ (0, 1, 1) := rfl

@[simp]
lemma ringPatch2Control_020 (c r x₁ : ℝ) :
    ringPatch2Control c r x₁ (0, 2, 0) = ringPatch1Control c r x₁ (0, 2, 0) := rfl

@[simp]
lemma ringPatch2Control_101 (c r x₁ : ℝ) :
    ringPatch2Control c r x₁ (1, 0, 1) =
      reflectSigma c (ringPatch1Control c r x₁ (0, 1, 1)) := rfl

@[simp]
lemma ringPatch2Control_110 (c r x₁ : ℝ) :
    ringPatch2Control c r x₁ (1, 1, 0) =
      vec3 (ringX3 c x₁) (-(Real.sqrt (1 - c ^ 2) / c) * ringX3 c x₁) (ringZ3 c r x₁) := rfl

@[simp]
lemma ringPatch2Control_200 (c r x₁ : ℝ) :
    ringPatch2Control c r x₁ (2, 0, 0) =
      reflectSigma c (ringPatch1Control c r x₁ (0, 2, 0)) := rfl

@[simp]
lemma ringPatch3Control_002 (c r x₁ : ℝ) :
    ringPatch3Control c r x₁ (0, 0, 2) = ringPatch2Control c r x₁ (0, 2, 0) := rfl

@[simp]
lemma ringPatch3Control_011 (c r x₁ : ℝ) :
    ringPatch3Control c r x₁ (0, 1, 1) = ringPatch2Control c r x₁ (1, 1, 0) := rfl

@[simp]
lemma ringPatch3Control_020 (c r x₁ : ℝ) :
    ringPatch3Control c r x₁ (0, 2, 0) = ringPatch2Control c r x₁ (2, 0, 0) := rfl

@[simp]
lemma ringPatch3Control_101 (c r x₁ : ℝ) :
    ringPatch3Control c r x₁ (1, 0, 1) = vec3 (ringX4 x₁) 0 (ringZ4 c r x₁) := rfl

@[simp]
lemma ringPatch3Control_110 (c r x₁ : ℝ) :
    ringPatch3Control c r x₁ (1, 1, 0) =
      reflectSigma c (vec3 (ringX4 x₁) 0 (ringZ4 c r x₁)) := rfl

@[simp]
lemma ringPatch3Control_200 (c r x₁ : ℝ) :
    ringPatch3Control c r x₁ (2, 0, 0) = vec3 0 0 (ringZ4 c r x₁) := rfl

end Papers.arxiv_2606_25697
