module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Duraisamy, "Fully Discrete Active
   Flux Method based on Transported Acoustic Increments for the Compressible Euler Equations",
   arXiv:2605.12915, https://arxiv.org/abs/2605.12915. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_12915.CellCenterAcoustic
public import Papers.arxiv_2605_12915.VerticalEdgeStencil

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Four-Quadrant Vertex Acoustic Evolution Operator and $Q_2$ Consistency

Formalization of the four-quadrant vertex acoustic evolution operator used at Cartesian mesh corners
(`main.tex` Sec. 3.1 L397, Sec. 4 L722--726, App. A L2134 of Duraisamy, `arXiv:2605.12915v1`):

1. **Quadrant $Q_2$ coordinate maps and Poisson wedge symmetries**:
   `quadrantNodalToCoeffs` converting local $3 \times 3$ quadrant cell nodes to origin-centered
   biquadratic (`AcousticWave.q2Eval`) polynomial coefficients, exact quadrant reflection identities
   mapping `(π/2, π)`, `(π, 3π/2)`, and `(3π/2, 2π)` to `(0, π/2)`, and closed-form polynomial
   formulas for `poissonWedgeMean` on all four quadrants.
2. **Desingularized ray boundary integrals and 4-quadrant acoustic evolution**:
   `rayPoissonTrace` and `rayPoissonTimeIntTrace` capturing the distributional normal-flux and
   normal-divergence jumps across the four coordinate rays (`±x`, `±y`), `quadVertexAcousticPi`,
   `quadVertexAcousticU`, `quadVertexAcousticV`, `vertexAcousticUpdate`, and `gridVertexAcoustic`.
3. **Exact consistency, 1D Riemann jump, and vertical-edge reduction**:
   exact agreement with `poissonAcoustic{Pi,U,V}` on smooth global `q2Eval` data, uniform-state
   preservation, exact 1D acoustic Riemann jump law, and exact agreement of `vertexAcousticUpdate`
   with `vertEdgeAcoustic{U,V,P,Rho}` on $y$-independent nodal arrays.

## Main declarations

* `Papers.arxiv_2605_12915.quadrantNodalToCoeffs`,
  `Papers.arxiv_2605_12915.q2Reconstruct_quadrant_eq_q2Eval`,
  `Papers.arxiv_2605_12915.quadrantNodalToCoeffs_q2Eval`
* `Papers.arxiv_2605_12915.poissonWedgeMean_ne_q2Eval`,
  `Papers.arxiv_2605_12915.poissonWedgeMean_nw_q2Eval`,
  `Papers.arxiv_2605_12915.poissonWedgeMean_sw_q2Eval`,
  `Papers.arxiv_2605_12915.poissonWedgeMean_se_q2Eval`
* `Papers.arxiv_2605_12915.rayPoissonTrace`,
  `Papers.arxiv_2605_12915.rayPoissonTimeIntTrace`
* `Papers.arxiv_2605_12915.quadVertexAcousticPi`,
  `Papers.arxiv_2605_12915.quadVertexAcousticU`,
  `Papers.arxiv_2605_12915.quadVertexAcousticV`,
  `Papers.arxiv_2605_12915.quadVertexAcoustic_global_q2Eval`,
  `Papers.arxiv_2605_12915.quadVertexAcoustic_riemann_jump_x`
* `Papers.arxiv_2605_12915.vertexAcousticUpdate`,
  `Papers.arxiv_2605_12915.gridVertexAcoustic`,
  `Papers.arxiv_2605_12915.gridVertexAcoustic_uniform`,
  `Papers.arxiv_2605_12915.gridVertexAcoustic_eq_poissonAcoustic_globalQ2`,
  `Papers.arxiv_2605_12915.vertexAcousticUpdate_eq_vertEdge_y_indep`

## Source correspondence

* `main.tex` (`arXiv:2605.12915v1`):
  - Section 3.1 (L397), Section 4 (L722--726), Appendix A (L2134): 4-quadrant wedge vertex
    acoustic evolution operator on piecewise-$Q_2$ Active Flux reconstructions.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_12915

open AcousticWave FiniteElement MeasureTheory

private lemma fin4_cases (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> decide

/-! ### 1. Quadrant $Q_2$ Coordinate Maps and Coefficient Reflections -/

section QuadrantQ2Coeffs

/-- Translate $Q_2$ polynomial coefficients `d` by `(x₀, y₀)` so that
`q2Eval d (x₀ + x) (y₀ + y) = q2Eval (q2ShiftCoeffs x₀ y₀ d) x y`. -/
def q2ShiftCoeffs (x₀ y₀ : ℝ) (d : Fin 3 → Fin 3 → ℝ) (a b : Fin 3) : ℝ :=
  match a, b with
  | 0, 0 => q2Eval d x₀ y₀
  | 2, 0 => (1 / 2) * q2Eval (q2Dx (q2Dx d)) x₀ y₀
  | 0, 2 => (1 / 2) * q2Eval (q2Dy (q2Dy d)) x₀ y₀
  | 2, 2 => d 2 2
  | 1, 0 => q2Eval (q2Dx d) x₀ y₀
  | 0, 1 => q2Eval (q2Dy d) x₀ y₀
  | 1, 1 => q2Eval (q2Dx (q2Dy d)) x₀ y₀
  | 2, 1 => (1 / 2) * q2Eval (q2Dx (q2Dx (q2Dy d))) x₀ y₀
  | 1, 2 => (1 / 2) * q2Eval (q2Dx (q2Dy (q2Dy d))) x₀ y₀

/-- Definitional equation for `q2ShiftCoeffs`. -/
theorem q2ShiftCoeffs_def (x₀ y₀ : ℝ) (d : Fin 3 → Fin 3 → ℝ) (a b : Fin 3) :
    q2ShiftCoeffs x₀ y₀ d a b = match a, b with
      | 0, 0 => q2Eval d x₀ y₀
      | 2, 0 => (1 / 2) * q2Eval (q2Dx (q2Dx d)) x₀ y₀
      | 0, 2 => (1 / 2) * q2Eval (q2Dy (q2Dy d)) x₀ y₀
      | 2, 2 => d 2 2
      | 1, 0 => q2Eval (q2Dx d) x₀ y₀
      | 0, 1 => q2Eval (q2Dy d) x₀ y₀
      | 1, 1 => q2Eval (q2Dx (q2Dy d)) x₀ y₀
      | 2, 1 => (1 / 2) * q2Eval (q2Dx (q2Dx (q2Dy d))) x₀ y₀
      | 1, 2 => (1 / 2) * q2Eval (q2Dx (q2Dy (q2Dy d))) x₀ y₀ := by rfl

/-- Exact translation identity `q2Eval d (x₀ + x) (y₀ + y) = q2Eval (q2ShiftCoeffs x₀ y₀ d) x y`.
-/
theorem q2Eval_q2ShiftCoeffs (x₀ y₀ : ℝ) (d : Fin 3 → Fin 3 → ℝ) (x y : ℝ) :
    q2Eval d (x₀ + x) (y₀ + y) = q2Eval (q2ShiftCoeffs x₀ y₀ d) x y := by
  simp only [q2Eval_def, q2ShiftCoeffs, q2Dx_def, q2Dy_def, Fin.sum_univ_three,
    Fin.val_zero, Fin.val_one, Fin.val_two]; ring

private def localCenterNodalToCoeffs (h : ℝ) (nodal : Fin 3 → Fin 3 → ℝ) (a b : Fin 3) : ℝ :=
  (match a, b with
    | 0, 0 => nodal 1 1 | 1, 0 => (nodal 2 1 - nodal 0 1) / 2
    | 0, 1 => (nodal 1 2 - nodal 1 0) / 2
    | 2, 0 => (nodal 2 1 - 2 * nodal 1 1 + nodal 0 1) / 2
    | 0, 2 => (nodal 1 2 - 2 * nodal 1 1 + nodal 1 0) / 2
    | 1, 1 => (nodal 2 2 - nodal 2 0 - nodal 0 2 + nodal 0 0) / 4
    | 2, 1 => ((nodal 2 2 - 2 * nodal 1 2 + nodal 0 2) -
        (nodal 2 0 - 2 * nodal 1 0 + nodal 0 0)) / 4
    | 1, 2 => ((nodal 2 2 - 2 * nodal 2 1 + nodal 2 0) -
        (nodal 0 2 - 2 * nodal 0 1 + nodal 0 0)) / 4
    | 2, 2 => ((nodal 2 2 + nodal 2 0 + nodal 0 2 + nodal 0 0) -
        2 * (nodal 2 1 + nodal 0 1 + nodal 1 2 + nodal 1 0) + 4 * nodal 1 1) / 4) *
    (2 / h) ^ ((a : ℕ) + (b : ℕ))

private lemma q2Reconstruct_scaled_local {h : ℝ} (hh : h ≠ 0) (nodal : Fin 3 → Fin 3 → ℝ)
    (x y : ℝ) :
    q2Reconstruct nodal (2 * x / h) (2 * y / h) =
      q2Eval (localCenterNodalToCoeffs h nodal) x y := by
  simp only [q2Reconstruct_def, q2Eval_def, localCenterNodalToCoeffs, Fin.sum_univ_three,
    lagrangeQuadBasis_zero, lagrangeQuadBasis_one, lagrangeQuadBasis_two,
    Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, div_pow, smul_eq_mul]
  field_simp [hh]; ring

/-- Origin-centered $Q_2$ polynomial coefficients for a quadrant cell centered at
`(sx * (h / 2), sy * (h / 2))` (`sx, sy ∈ {-1, 1}`) with nodal values `nodal`. -/
def quadrantNodalToCoeffs (h sx sy : ℝ) (nodal : Fin 3 → Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  q2ShiftCoeffs (-sx * (h / 2)) (-sy * (h / 2)) (localCenterNodalToCoeffs h nodal)

/-- Definitional equation for `quadrantNodalToCoeffs`. -/
private lemma quadrantNodalToCoeffs_def (h sx sy : ℝ) (nodal : Fin 3 → Fin 3 → ℝ) :
    quadrantNodalToCoeffs h sx sy nodal =
      q2ShiftCoeffs (-sx * (h / 2)) (-sy * (h / 2)) (localCenterNodalToCoeffs h nodal) := by rfl

/-- Constant-array evaluation of `quadrantNodalToCoeffs` for any `h, sx, sy : ℝ` (including
`h = 0`). -/
@[simp] theorem quadrantNodalToCoeffs_const (h sx sy k : ℝ) :
    quadrantNodalToCoeffs h sx sy (fun _ _ ↦ k) =
      fun a b ↦ match a, b with | 0, 0 => k | _, _ => 0 := by
  have hnc : localCenterNodalToCoeffs h (fun _ _ ↦ k) =
      fun a b ↦ match a, b with | 0, 0 => k | _, _ => 0 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [localCenterNodalToCoeffs, -mul_eq_zero] <;> ring
  ext a b
  rw [quadrantNodalToCoeffs_def, hnc]
  fin_cases a <;> fin_cases b <;>
    simp [q2ShiftCoeffs, q2Eval_def, q2Dx_def, q2Dy_def, Fin.sum_univ_three]

/-- Exact quadrant polynomial bridge: `q2Reconstruct nodal (2 * x / h - sx) (2 * y / h - sy)` equals
`q2Eval (quadrantNodalToCoeffs h sx sy nodal) x y` whenever `h ≠ 0`. -/
theorem q2Reconstruct_quadrant_eq_q2Eval {h : ℝ} (hh : h ≠ 0) (sx sy : ℝ)
    (nodal : Fin 3 → Fin 3 → ℝ) (x y : ℝ) :
    q2Reconstruct nodal (2 * x / h - sx) (2 * y / h - sy) =
      q2Eval (quadrantNodalToCoeffs h sx sy nodal) x y := by
  have hx : 2 * x / h - sx = 2 * (-sx * (h / 2) + x) / h := by field_simp [hh]; ring
  have hy : 2 * y / h - sy = 2 * (-sy * (h / 2) + y) / h := by field_simp [hh]; ring
  rw [hx, hy, q2Reconstruct_scaled_local hh, q2Eval_q2ShiftCoeffs, quadrantNodalToCoeffs_def]

private lemma q2Eval_inj_of_eq {c₁ c₂ : Fin 3 → Fin 3 → ℝ}
    (h : ∀ x y : ℝ, q2Eval c₁ x y = q2Eval c₂ x y) : c₁ = c₂ := by
  have h00 := h 0 0; have hp0 := h 1 0; have hm0 := h (-1) 0
  have h0p := h 0 1; have h0m := h 0 (-1)
  have hpp := h 1 1; have hpm := h 1 (-1); have hmp := h (-1) 1; have hmm := h (-1) (-1)
  simp only [q2Eval_def, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two] at *
  norm_num at h00 hp0 hm0 h0p h0m hpp hpm hmp hmm
  ext a b; fin_cases a <;> fin_cases b <;> dsimp <;> linarith

/-- Sampling a global `q2Eval c` on the quadrant centered at `(sx * (h / 2), sy * (h / 2))` and
converting back via `quadrantNodalToCoeffs` recovers `c` identically for `h ≠ 0`. -/
theorem quadrantNodalToCoeffs_q2Eval {h : ℝ} (hh : h ≠ 0) (sx sy : ℝ) (c : Fin 3 → Fin 3 → ℝ) :
    quadrantNodalToCoeffs h sx sy (fun a b ↦
        q2Eval c ((sx + nodeRef a) * (h / 2)) ((sy + nodeRef b) * (h / 2))) = c := by
  refine q2Eval_inj_of_eq fun x y ↦ ?_
  rw [← q2Reconstruct_quadrant_eq_q2Eval hh sx sy]
  simp only [q2Reconstruct_def, q2Eval_def, lagrangeQuadBasis_zero, lagrangeQuadBasis_one,
    lagrangeQuadBasis_two, nodeRef_zero, nodeRef_one, nodeRef_two, Fin.sum_univ_three,
    Fin.val_zero, Fin.val_one, Fin.val_two, smul_eq_mul]
  field_simp [hh]; ring

/-- Sample a scalar field on the quadrant centered at `(sx * (h / 2), sy * (h / 2))` and convert
to origin-centered `Q₂` coefficients, matching `y`-independent arrays cleanly. -/
theorem quadrantNodalToCoeffs_y_indep (h sx sy : ℝ) (u : Fin 3 → ℝ) :
    ∀ a : Fin 3, ∀ b : Fin 3, b ≠ 0 →
      quadrantNodalToCoeffs h sx sy (fun i _ ↦ u i) a b = 0 := by
  intro a b hb
  fin_cases a <;> fin_cases b <;> first | contradiction |
    (simp only [quadrantNodalToCoeffs, q2ShiftCoeffs, localCenterNodalToCoeffs, q2Eval_def,
      q2Dx_def, q2Dy_def, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]; ring)

private def yIndepCoeffs (c0 c1 c2 : ℝ) (a b : Fin 3) : ℝ :=
  match a, b with
  | 0, 0 => c0
  | 1, 0 => c1
  | 2, 0 => c2
  | _, _ => 0

private lemma q2Dx_yIndepCoeffs (c0 c1 c2 : ℝ) :
    q2Dx (yIndepCoeffs c0 c1 c2) = yIndepCoeffs c1 (2 * c2) 0 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [q2Dx_def, yIndepCoeffs]

private lemma q2Dy_yIndepCoeffs (c0 c1 c2 : ℝ) :
    q2Dy (yIndepCoeffs c0 c1 c2) = 0 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [q2Dy_def, yIndepCoeffs]

private lemma add_zero_yIndepCoeffs (c0 c1 c2 : ℝ) :
    (fun a b : Fin 3 ↦ yIndepCoeffs c0 c1 c2 a b + (0 : Fin 3 → Fin 3 → ℝ) a b) =
      yIndepCoeffs c0 c1 c2 := by
  ext a b; simp

private lemma q2Eval_yIndepCoeffs_origin (c0 c1 c2 : ℝ) :
    q2Eval (yIndepCoeffs c0 c1 c2) 0 0 = c0 := by
  simp [q2Eval_def, yIndepCoeffs, Fin.sum_univ_three]

private lemma mk_vec4_proj {W : Fin 3 → Fin 3 → (Fin 4 → ℝ)} {f0 f1 f2 f3 : Fin 3 → Fin 3 → ℝ}
    (h : ∀ a b : Fin 3, W a b = ![f0 a b, f1 a b, f2 a b, f3 a b]) :
    (∀ a b, W a b 0 = f0 a b) ∧ (∀ a b, W a b 1 = f1 a b) ∧
    (∀ a b, W a b 2 = f2 a b) ∧ (∀ a b, W a b 3 = f3 a b) :=
  ⟨fun a b ↦ by simp [h], fun a b ↦ by simp [h],
   fun a b ↦ by simp [h], fun a b ↦ by simp [h]⟩

private lemma quadrantNodalToCoeffs_y_indep_right {h : ℝ} (hh : h ≠ 0) (sy : ℝ)
    (u : Fin 3 → ℝ) :
    quadrantNodalToCoeffs h 1 sy (fun a _ ↦ u a) =
      yIndepCoeffs (u 0) ((-3 * u 0 + 4 * u 1 - u 2) / h)
        (2 * (u 0 - 2 * u 1 + u 2) / h ^ 2) := by
  refine q2Eval_inj_of_eq fun x y ↦ ?_
  rw [← q2Reconstruct_quadrant_eq_q2Eval hh 1 sy]
  simp only [q2Reconstruct_def, q2Eval_def, yIndepCoeffs, lagrangeQuadBasis_zero,
    lagrangeQuadBasis_one, lagrangeQuadBasis_two, Fin.sum_univ_three, Fin.val_zero, Fin.val_one,
    Fin.val_two, smul_eq_mul]
  field_simp [hh]; ring

private lemma quadrantNodalToCoeffs_y_indep_left {h : ℝ} (hh : h ≠ 0) (sy : ℝ)
    (u : Fin 3 → ℝ) :
    quadrantNodalToCoeffs h (-1) sy (fun a _ ↦ u a) =
      yIndepCoeffs (u 2) ((u 0 - 4 * u 1 + 3 * u 2) / h)
        (2 * (u 0 - 2 * u 1 + u 2) / h ^ 2) := by
  refine q2Eval_inj_of_eq fun x y ↦ ?_
  rw [← q2Reconstruct_quadrant_eq_q2Eval hh (-1) sy]
  simp only [q2Reconstruct_def, q2Eval_def, yIndepCoeffs, lagrangeQuadBasis_zero,
    lagrangeQuadBasis_one, lagrangeQuadBasis_two, Fin.sum_univ_three, Fin.val_zero, Fin.val_one,
    Fin.val_two, smul_eq_mul]
  field_simp [hh]; ring

/-- Reflect $Q_2$ polynomial coefficients across $x = 0$: `(x, y) ↦ (-x, y)`. -/
def q2ReflectX (c : Fin 3 → Fin 3 → ℝ) (a b : Fin 3) : ℝ :=
  ((-1 : ℝ) ^ (a : ℕ)) * c a b

/-- Definitional equation for `q2ReflectX`. -/
theorem q2ReflectX_def (c : Fin 3 → Fin 3 → ℝ) (a b : Fin 3) :
    q2ReflectX c a b = ((-1 : ℝ) ^ (a : ℕ)) * c a b := by rfl

/-- Reflect $Q_2$ polynomial coefficients across $y = 0$: `(x, y) ↦ (x, -y)`. -/
def q2ReflectY (c : Fin 3 → Fin 3 → ℝ) (a b : Fin 3) : ℝ :=
  ((-1 : ℝ) ^ (b : ℕ)) * c a b

/-- Definitional equation for `q2ReflectY`. -/
theorem q2ReflectY_def (c : Fin 3 → Fin 3 → ℝ) (a b : Fin 3) :
    q2ReflectY c a b = ((-1 : ℝ) ^ (b : ℕ)) * c a b := by rfl

/-- Reflect $Q_2$ polynomial coefficients across the origin `(x, y) ↦ (-x, -y)`. -/
def q2ReflectXY (c : Fin 3 → Fin 3 → ℝ) (a b : Fin 3) : ℝ :=
  ((-1 : ℝ) ^ ((a : ℕ) + (b : ℕ))) * c a b

/-- Definitional equation for `q2ReflectXY`. -/
theorem q2ReflectXY_def (c : Fin 3 → Fin 3 → ℝ) (a b : Fin 3) :
    q2ReflectXY c a b = ((-1 : ℝ) ^ ((a : ℕ) + (b : ℕ))) * c a b := by rfl

/-- Pointwise evaluation identity for `q2ReflectX`. -/
theorem q2Eval_q2ReflectX (c : Fin 3 → Fin 3 → ℝ) (x y : ℝ) :
    q2Eval c (-x) y = q2Eval (q2ReflectX c) x y := by
  simp only [q2Eval_def, q2ReflectX_def, Fin.sum_univ_three, Fin.val_zero, Fin.val_one,
    Fin.val_two]; ring

/-- Pointwise evaluation identity for `q2ReflectY`. -/
theorem q2Eval_q2ReflectY (c : Fin 3 → Fin 3 → ℝ) (x y : ℝ) :
    q2Eval c x (-y) = q2Eval (q2ReflectY c) x y := by
  simp only [q2Eval_def, q2ReflectY_def, Fin.sum_univ_three, Fin.val_zero, Fin.val_one,
    Fin.val_two]; ring

/-- Pointwise evaluation identity for `q2ReflectXY`. -/
theorem q2Eval_q2ReflectXY (c : Fin 3 → Fin 3 → ℝ) (x y : ℝ) :
    q2Eval c (-x) (-y) = q2Eval (q2ReflectXY c) x y := by
  simp only [q2Eval_def, q2ReflectXY_def, Fin.sum_univ_three, Fin.val_zero, Fin.val_one,
    Fin.val_two]; ring

end QuadrantQ2Coeffs

/-! ### 2. Quadrant Poisson Wedge Means and Ray Boundary Integrals -/

section QuadrantPoissonWedge

private lemma continuous_poissonIntegrand_local {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (R : ℝ) :
    Continuous fun p : ℝ × ℝ ↦
      f (R * Real.sin p.2 * Real.cos p.1) (R * Real.sin p.2 * Real.sin p.1) * Real.sin p.2 :=
  (hf.comp ((continuous_const.mul (Real.continuous_sin.comp continuous_snd) |>.mul
    (Real.continuous_cos.comp continuous_fst)).prodMk
    (continuous_const.mul (Real.continuous_sin.comp continuous_snd) |>.mul
      (Real.continuous_sin.comp continuous_fst)))).mul
    (Real.continuous_sin.comp continuous_snd)

/-- Symmetry reducing the NW quadrant `(π/2, π)` wedge mean to the NE quadrant `(0, π/2)`. -/
theorem poissonWedgeMean_nw_eq (f : ℝ → ℝ → ℝ) (R : ℝ) :
    poissonWedgeMean f R (Real.pi / 2) Real.pi =
      poissonWedgeMean (fun x y ↦ f (-x) y) R 0 (Real.pi / 2) := by
  rw [poissonWedgeMean_def, poissonWedgeMean_def]
  refine congrArg ((R / (2 * Real.pi)) * ·) ?_
  have hsub := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := Real.pi / 2)
    (fun θ ↦ ∫ φ in (0 : ℝ)..(Real.pi / 2),
      f (R * Real.sin φ * Real.cos θ) (R * Real.sin φ * Real.sin θ) * Real.sin φ) Real.pi
  rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun θ _ ↦ intervalIntegral.integral_congr fun φ _ ↦ ?_
  simp only [Real.cos_pi_sub, Real.sin_pi_sub, mul_neg]

/-- Symmetry reducing the SW quadrant `(π, 3π/2)` wedge mean to the NE quadrant `(0, π/2)`. -/
theorem poissonWedgeMean_sw_eq (f : ℝ → ℝ → ℝ) (R : ℝ) :
    poissonWedgeMean f R Real.pi (3 * Real.pi / 2) =
      poissonWedgeMean (fun x y ↦ f (-x) (-y)) R 0 (Real.pi / 2) := by
  rw [poissonWedgeMean_def, poissonWedgeMean_def]
  refine congrArg ((R / (2 * Real.pi)) * ·) ?_
  have hadd := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := Real.pi / 2)
    (fun θ ↦ ∫ φ in (0 : ℝ)..(Real.pi / 2),
      f (R * Real.sin φ * Real.cos θ) (R * Real.sin φ * Real.sin θ) * Real.sin φ) Real.pi
  rw [zero_add, show Real.pi / 2 + Real.pi = 3 * Real.pi / 2 by ring] at hadd
  rw [← hadd]
  refine intervalIntegral.integral_congr fun θ _ ↦ intervalIntegral.integral_congr fun φ _ ↦ ?_
  simp only [Real.cos_add_pi, Real.sin_add_pi, mul_neg]

/-- Symmetry reducing the SE quadrant `(3π/2, 2π)` wedge mean to the NE quadrant `(0, π/2)`. -/
theorem poissonWedgeMean_se_eq (f : ℝ → ℝ → ℝ) (R : ℝ) :
    poissonWedgeMean f R (3 * Real.pi / 2) (2 * Real.pi) =
      poissonWedgeMean (fun x y ↦ f x (-y)) R 0 (Real.pi / 2) := by
  rw [poissonWedgeMean_def, poissonWedgeMean_def]
  refine congrArg ((R / (2 * Real.pi)) * ·) ?_
  have hsub := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := Real.pi / 2)
    (fun θ ↦ ∫ φ in (0 : ℝ)..(Real.pi / 2),
      f (R * Real.sin φ * Real.cos θ) (R * Real.sin φ * Real.sin θ) * Real.sin φ) (2 * Real.pi)
  rw [sub_zero, show 2 * Real.pi - Real.pi / 2 = 3 * Real.pi / 2 by ring] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun θ _ ↦ intervalIntegral.integral_congr fun φ _ ↦ ?_
  simp only [Real.cos_two_pi_sub, Real.sin_two_pi_sub, mul_neg]

/-- Summing the four quadrant wedge means equals `poissonFullDiskMean` for any continuous field. -/
theorem poissonWedgeMean_quadrant_sum {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (R : ℝ) :
    poissonWedgeMean f R 0 (Real.pi / 2) +
      poissonWedgeMean f R (Real.pi / 2) Real.pi +
      poissonWedgeMean f R Real.pi (3 * Real.pi / 2) +
      poissonWedgeMean f R (3 * Real.pi / 2) (2 * Real.pi) =
      poissonFullDiskMean f R := by
  let g : ℝ → ℝ := fun θ ↦ ∫ φ in (0 : ℝ)..(Real.pi / 2),
    f (R * Real.sin φ * Real.cos θ) (R * Real.sin φ * Real.sin θ) * Real.sin φ
  have hg : Continuous g := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (continuous_poissonIntegrand_local hf R) _ _
  have h12 := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) 0 (Real.pi / 2))
    (hg.intervalIntegrable (μ := volume) (Real.pi / 2) Real.pi)
  have h123 := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) 0 Real.pi)
    (hg.intervalIntegrable (μ := volume) Real.pi (3 * Real.pi / 2))
  have h1234 := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) 0 (3 * Real.pi / 2))
    (hg.intervalIntegrable (μ := volume) (3 * Real.pi / 2) (2 * Real.pi))
  rw [poissonFullDiskMean_def, poissonWedgeMean_def, poissonWedgeMean_def,
    poissonWedgeMean_def, poissonWedgeMean_def, poissonWedgeMean_def]
  change (R / (2 * Real.pi)) * (∫ θ in (0 : ℝ)..(Real.pi / 2), g θ) +
    (R / (2 * Real.pi)) * (∫ θ in (Real.pi / 2)..Real.pi, g θ) +
    (R / (2 * Real.pi)) * (∫ θ in Real.pi..(3 * Real.pi / 2), g θ) +
    (R / (2 * Real.pi)) * (∫ θ in (3 * Real.pi / 2)..(2 * Real.pi), g θ) =
    (R / (2 * Real.pi)) * (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ)
  rw [← mul_add, ← mul_add, ← mul_add, h12, h123, h1234]

private lemma int_sin_half_pi_1 : ∫ x in (0 : ℝ)..(Real.pi / 2), Real.sin x = 1 := by
  rw [integral_sin, Real.cos_zero, Real.cos_pi_div_two, sub_zero]

private lemma int_sin_half_pi_2 :
    ∫ x in (0 : ℝ)..(Real.pi / 2), Real.sin x ^ 2 = Real.pi / 4 := by
  have h := @integral_sin_pow 0 (Real.pi / 2) 0
  simp only [Nat.cast_zero, pow_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    mul_one, Real.sin_zero, Real.cos_zero, Real.sin_pi_div_two, Real.cos_pi_div_two,
    zero_add, pow_one, mul_zero, sub_self] at h; linarith

private lemma int_sin_half_pi_3 : ∫ x in (0 : ℝ)..(Real.pi / 2), Real.sin x ^ 3 = 2 / 3 := by
  have h := @integral_sin_pow 0 (Real.pi / 2) 1
  simp only [Nat.cast_one, pow_one, int_sin_half_pi_1, Real.sin_zero, Real.cos_zero,
    Real.sin_pi_div_two, Real.cos_pi_div_two, zero_pow (by decide : 1 + 1 ≠ 0),
    mul_zero, sub_self, mul_one] at h; linarith

private lemma int_sin_half_pi_4 :
    ∫ x in (0 : ℝ)..(Real.pi / 2), Real.sin x ^ 4 = 3 * Real.pi / 16 := by
  have h := @integral_sin_pow 0 (Real.pi / 2) 2
  simp only [Nat.cast_ofNat, int_sin_half_pi_2, Real.sin_zero, Real.cos_zero,
    Real.sin_pi_div_two, Real.cos_pi_div_two, zero_pow (by decide : 2 + 1 ≠ 0),
    zero_mul, mul_zero, sub_self] at h; linarith

private lemma int_sin_half_pi_5 : ∫ x in (0 : ℝ)..(Real.pi / 2), Real.sin x ^ 5 = 8 / 15 := by
  have h := @integral_sin_pow 0 (Real.pi / 2) 3
  simp only [Nat.cast_ofNat, int_sin_half_pi_3, Real.sin_zero, Real.cos_zero,
    Real.sin_pi_div_two, Real.cos_pi_div_two, zero_pow (by decide : 3 + 1 ≠ 0),
    zero_mul, mul_zero, sub_self] at h; linarith

private lemma int_cos_half_pi_2 :
    ∫ x in (0 : ℝ)..(Real.pi / 2), Real.cos x ^ 2 = Real.pi / 4 := by
  have h := @integral_cos_pow 0 (Real.pi / 2) 0
  simp only [Nat.cast_zero, pow_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    mul_one, Real.sin_zero, Real.cos_zero, Real.sin_pi_div_two, Real.cos_pi_div_two,
    zero_add, pow_one, mul_zero, sub_self] at h; linarith

private lemma int_cos_sq_mul_sin_sq_half_pi :
    ∫ x in (0 : ℝ)..(Real.pi / 2), Real.cos x ^ 2 * Real.sin x ^ 2 = Real.pi / 16 := by
  simp_rw [mul_comm (Real.cos _ ^ 2)]
  rw [integral_sin_sq_mul_cos_sq, show 4 * (Real.pi / 2) = (2 : ℕ) * Real.pi by ring,
    Real.sin_nat_mul_pi 2, mul_zero, Real.sin_zero, sub_self, zero_div, sub_zero]; ring

/-- Closed-form NE quadrant `(0, π/2)` Poisson mean on all nine biquadratic monomials
`x ^ a * y ^ b` (`a, b : Fin 3`). -/
theorem poissonWedgeMean_ne_monomial_fin3 (a b : Fin 3) (R : ℝ) :
    poissonWedgeMean (fun x y ↦ x ^ (a : ℕ) * y ^ (b : ℕ)) R 0 (Real.pi / 2) =
      match a, b with
      | 0, 0 => R / 4
      | 1, 0 => R ^ 2 / 8
      | 0, 1 => R ^ 2 / 8
      | 2, 0 => R ^ 3 / 12
      | 0, 2 => R ^ 3 / 12
      | 1, 1 => R ^ 3 / (6 * Real.pi)
      | 2, 1 => R ^ 4 / 32
      | 1, 2 => R ^ 4 / 32
      | 2, 2 => R ^ 5 / 60 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  fin_cases a <;> fin_cases b
  · rw [poissonWedgeMean_monomial]
    simp only [pow_zero, mul_one, zero_add, pow_one, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, int_sin_half_pi_1]
    field_simp [hpi]; ring
  · rw [poissonWedgeMean_monomial]
    simp only [pow_zero, pow_one, one_mul, zero_add, int_sin_half_pi_1, int_sin_half_pi_2]
    field_simp [hpi]; ring
  · rw [poissonWedgeMean_monomial]
    simp only [pow_zero, one_mul, zero_add, int_sin_half_pi_2, int_sin_half_pi_3]
    field_simp [hpi]; ring
  · rw [poissonWedgeMean_monomial]
    simp only [pow_one, pow_zero, mul_one, add_zero, integral_cos, Real.sin_zero,
      Real.sin_pi_div_two, sub_zero, int_sin_half_pi_2]
    field_simp [hpi]; ring
  · rw [poissonWedgeMean_monomial]
    have hang : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ * Real.sin θ = 1 / 2 := by
      have h := @integral_sin_pow_mul_cos_pow_odd 0 (Real.pi / 2) 1 0
      simp only [mul_zero, zero_add, pow_zero, pow_one, mul_comm (Real.sin _)] at h
      rw [h, Real.sin_zero, Real.sin_pi_div_two]; simp_rw [mul_one]
      rw [integral_id]; norm_num
    simp only [pow_one]
    rw [hang, int_sin_half_pi_3]
    field_simp [hpi]; ring
  · rw [poissonWedgeMean_monomial]
    have hang : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ * Real.sin θ ^ 2 = 1 / 3 := by
      have h := @integral_sin_pow_mul_cos_pow_odd 0 (Real.pi / 2) 2 0
      simp only [mul_zero, zero_add, pow_zero, pow_one, mul_comm (Real.sin _ ^ 2)] at h
      rw [h, Real.sin_zero, Real.sin_pi_div_two]; simp_rw [mul_one]
      rw [integral_pow]; push_cast; ring
    simp only [pow_one]
    rw [hang, int_sin_half_pi_4]
    field_simp [hpi]; ring
  · rw [poissonWedgeMean_monomial]
    simp only [pow_zero, mul_one, add_zero, int_cos_half_pi_2, int_sin_half_pi_3]
    field_simp [hpi]; ring
  · rw [poissonWedgeMean_monomial]
    have hang : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 2 * Real.sin θ = 1 / 3 := by
      have h := @integral_sin_pow_odd_mul_cos_pow 0 (Real.pi / 2) 0 2
      simp only [mul_zero, zero_add, pow_zero, pow_one, mul_comm (Real.sin _)] at h
      rw [h, Real.cos_zero, Real.cos_pi_div_two]; simp_rw [mul_one]
      rw [integral_pow]; push_cast; ring
    simp only [pow_one]
    rw [hang, int_sin_half_pi_4]
    field_simp [hpi]; ring
  · rw [poissonWedgeMean_monomial]
    simp only [Nat.reduceAdd]
    rw [int_cos_sq_mul_sin_sq_half_pi, int_sin_half_pi_5]
    field_simp [hpi]; ring

/-- Closed-form NE quadrant `(0, π/2)` Poisson mean on an arbitrary `q2Eval c`. -/
theorem poissonWedgeMean_ne_q2Eval (c : Fin 3 → Fin 3 → ℝ) (R : ℝ) :
    poissonWedgeMean (q2Eval c) R 0 (Real.pi / 2) =
      c 0 0 * (R / 4) + (c 1 0 + c 0 1) * (R ^ 2 / 8) +
        (c 2 0 + c 0 2) * (R ^ 3 / 12) + c 1 1 * (R ^ 3 / (6 * Real.pi)) +
        (c 2 1 + c 1 2) * (R ^ 4 / 32) + c 2 2 * (R ^ 5 / 60) := by
  have hm : ∀ a b : Fin 3,
      poissonWedgeMean (fun x y ↦ c a b * x ^ (a : ℕ) * y ^ (b : ℕ)) R 0 (Real.pi / 2) =
        c a b * poissonWedgeMean (fun x y ↦ x ^ (a : ℕ) * y ^ (b : ℕ)) R 0 (Real.pi / 2) :=
    fun a b ↦ by
      simpa only [mul_assoc] using
        poissonWedgeMean_smul (c a b) (fun x y ↦ x ^ (a : ℕ) * y ^ (b : ℕ)) R 0 (Real.pi / 2)
  have hrow : ∀ a : Fin 3,
      poissonWedgeMean (fun x y ↦ ∑ b : Fin 3, c a b * x ^ (a : ℕ) * y ^ (b : ℕ)) R 0
          (Real.pi / 2) =
        ∑ b : Fin 3, c a b *
          poissonWedgeMean (fun x y ↦ x ^ (a : ℕ) * y ^ (b : ℕ)) R 0 (Real.pi / 2) := fun a ↦ by
    simp_rw [Fin.sum_univ_three]
    rw [poissonWedgeMean_add (by fun_prop) (by fun_prop),
      poissonWedgeMean_add (by fun_prop) (by fun_prop), hm, hm, hm]
  have hq : q2Eval c = fun x y ↦
      (∑ b : Fin 3, c 0 b * x ^ ((0 : Fin 3) : ℕ) * y ^ (b : ℕ)) +
      (∑ b : Fin 3, c 1 b * x ^ ((1 : Fin 3) : ℕ) * y ^ (b : ℕ)) +
      (∑ b : Fin 3, c 2 b * x ^ ((2 : Fin 3) : ℕ) * y ^ (b : ℕ)) := by
    ext x y; simp only [q2Eval_def, Fin.sum_univ_three]
  rw [hq, poissonWedgeMean_add (by fun_prop) (by fun_prop),
    poissonWedgeMean_add (by fun_prop) (by fun_prop), hrow 0, hrow 1, hrow 2]
  simp only [Fin.sum_univ_three, poissonWedgeMean_ne_monomial_fin3]; ring

/-- Closed-form NW quadrant `(π/2, π)` Poisson mean on an arbitrary `q2Eval c`. -/
theorem poissonWedgeMean_nw_q2Eval (c : Fin 3 → Fin 3 → ℝ) (R : ℝ) :
    poissonWedgeMean (q2Eval c) R (Real.pi / 2) Real.pi =
      c 0 0 * (R / 4) + (-c 1 0 + c 0 1) * (R ^ 2 / 8) +
        (c 2 0 + c 0 2) * (R ^ 3 / 12) - c 1 1 * (R ^ 3 / (6 * Real.pi)) +
        (c 2 1 - c 1 2) * (R ^ 4 / 32) + c 2 2 * (R ^ 5 / 60) := by
  rw [poissonWedgeMean_nw_eq]
  simp_rw [q2Eval_q2ReflectX]
  rw [poissonWedgeMean_ne_q2Eval]
  simp only [q2ReflectX_def, Fin.val_zero, Fin.val_one, Fin.val_two]; ring

/-- Closed-form SW quadrant `(π, 3π/2)` Poisson mean on an arbitrary `q2Eval c`. -/
theorem poissonWedgeMean_sw_q2Eval (c : Fin 3 → Fin 3 → ℝ) (R : ℝ) :
    poissonWedgeMean (q2Eval c) R Real.pi (3 * Real.pi / 2) =
      c 0 0 * (R / 4) + (-c 1 0 - c 0 1) * (R ^ 2 / 8) +
        (c 2 0 + c 0 2) * (R ^ 3 / 12) + c 1 1 * (R ^ 3 / (6 * Real.pi)) +
        (-c 2 1 - c 1 2) * (R ^ 4 / 32) + c 2 2 * (R ^ 5 / 60) := by
  rw [poissonWedgeMean_sw_eq]
  simp_rw [q2Eval_q2ReflectXY]
  rw [poissonWedgeMean_ne_q2Eval]
  simp only [q2ReflectXY_def, Fin.val_zero, Fin.val_one, Fin.val_two]; ring

/-- Closed-form SE quadrant `(3π/2, 2π)` Poisson mean on an arbitrary `q2Eval c`. -/
theorem poissonWedgeMean_se_q2Eval (c : Fin 3 → Fin 3 → ℝ) (R : ℝ) :
    poissonWedgeMean (q2Eval c) R (3 * Real.pi / 2) (2 * Real.pi) =
      c 0 0 * (R / 4) + (c 1 0 - c 0 1) * (R ^ 2 / 8) +
        (c 2 0 + c 0 2) * (R ^ 3 / 12) - c 1 1 * (R ^ 3 / (6 * Real.pi)) +
        (-c 2 1 + c 1 2) * (R ^ 4 / 32) + c 2 2 * (R ^ 5 / 60) := by
  rw [poissonWedgeMean_se_eq]
  simp_rw [q2Eval_q2ReflectY]
  rw [poissonWedgeMean_ne_q2Eval]
  simp only [q2ReflectY_def, Fin.val_zero, Fin.val_one, Fin.val_two]; ring

/-- Desingularized Poisson half-ray integral `(1 / (2 * π)) * ∫ α in 0..(π/2), g (R * sin α)`
along an interface ray radiating from the origin. -/
def rayPoissonTrace (g : ℝ → ℝ) (R : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ α in (0 : ℝ)..(Real.pi / 2), g (R * Real.sin α)

/-- Definitional equation for `rayPoissonTrace`. -/
theorem rayPoissonTrace_def (g : ℝ → ℝ) (R : ℝ) :
    rayPoissonTrace g R =
      (1 / (2 * Real.pi)) * ∫ α in (0 : ℝ)..(Real.pi / 2), g (R * Real.sin α) := by rfl

@[simp] theorem rayPoissonTrace_zero (R : ℝ) : rayPoissonTrace (fun _ ↦ 0) R = 0 := by
  simp [rayPoissonTrace]

/-- Closed-form `rayPoissonTrace` on a quadratic ray trace `a₀ + a₁ * s + a₂ * s^2`. -/
theorem rayPoissonTrace_quadratic (a₀ a₁ a₂ R : ℝ) :
    rayPoissonTrace (fun s ↦ a₀ + a₁ * s + a₂ * s ^ 2) R =
      a₀ / 4 + a₁ * (R / (2 * Real.pi)) + a₂ * (R ^ 2 / 8) := by
  have hfn : (fun α : ℝ ↦ a₀ + a₁ * (R * Real.sin α) + a₂ * (R * Real.sin α) ^ 2) =
      fun α : ℝ ↦ (a₀ + (a₁ * R) * Real.sin α) + (a₂ * R ^ 2) * Real.sin α ^ 2 := by
    ext α; ring
  have h01 : IntervalIntegrable (fun α ↦ a₀ + (a₁ * R) * Real.sin α) volume 0 (Real.pi / 2) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun α ↦ (a₂ * R ^ 2) * Real.sin α ^ 2) volume 0 (Real.pi / 2) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have h0 : IntervalIntegrable (fun _ : ℝ ↦ a₀) volume 0 (Real.pi / 2) :=
    continuous_const.intervalIntegrable _ _
  have h1 : IntervalIntegrable (fun α ↦ (a₁ * R) * Real.sin α) volume 0 (Real.pi / 2) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [rayPoissonTrace_def, hfn, intervalIntegral.integral_add h01 h2,
    intervalIntegral.integral_add h0 h1, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    int_sin_half_pi_1, int_sin_half_pi_2]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [sub_zero, smul_eq_mul]; field_simp [hpi]; ring

/-- Radial time-integrated ray Poisson trace `∫ r in 0..R, rayPoissonTrace g r`. -/
def rayPoissonTimeIntTrace (g : ℝ → ℝ) (R : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..R, rayPoissonTrace g r

/-- Definitional equation for `rayPoissonTimeIntTrace`. -/
theorem rayPoissonTimeIntTrace_def (g : ℝ → ℝ) (R : ℝ) :
    rayPoissonTimeIntTrace g R = ∫ r in (0 : ℝ)..R, rayPoissonTrace g r := by rfl

@[simp] theorem rayPoissonTimeIntTrace_zero (R : ℝ) :
    rayPoissonTimeIntTrace (fun _ ↦ 0) R = 0 := by
  simp [rayPoissonTimeIntTrace]

/-- Closed-form `rayPoissonTimeIntTrace` on a quadratic ray trace `a₀ + a₁ * s + a₂ * s^2`. -/
theorem rayPoissonTimeIntTrace_quadratic (a₀ a₁ a₂ R : ℝ) :
    rayPoissonTimeIntTrace (fun s ↦ a₀ + a₁ * s + a₂ * s ^ 2) R =
      a₀ * (R / 4) + a₁ * (R ^ 2 / (4 * Real.pi)) + a₂ * (R ^ 3 / 24) := by
  simp_rw [rayPoissonTimeIntTrace_def, rayPoissonTrace_quadratic]
  have hfn : (fun r : ℝ ↦ a₀ / 4 + a₁ * (r / (2 * Real.pi)) + a₂ * (r ^ 2 / 8)) =
      fun r : ℝ ↦ (a₀ / 4 + (a₁ / (2 * Real.pi)) * r) + (a₂ / 8) * r ^ 2 := by
    ext r; ring
  have h01 : IntervalIntegrable (fun r : ℝ ↦ a₀ / 4 + (a₁ / (2 * Real.pi)) * r) volume 0 R :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun r : ℝ ↦ (a₂ / 8) * r ^ 2) volume 0 R :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have h0 : IntervalIntegrable (fun _ : ℝ ↦ a₀ / 4) volume 0 R :=
    continuous_const.intervalIntegrable _ _
  have h1 : IntervalIntegrable (fun r : ℝ ↦ (a₁ / (2 * Real.pi)) * r) volume 0 R :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [hfn, intervalIntegral.integral_add h01 h2, intervalIntegral.integral_add h0 h1,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [sub_zero, smul_eq_mul]; push_cast; field_simp [hpi]; ring

end QuadrantPoissonWedge

/-! ### 3. Four-Quadrant Vertex Acoustic Evolution Operator -/

section QuadVertexAcoustic

/-- Acoustic scalar $\pi_{\mathrm{ac}}(0, 0, t)$ (`R = c₀ * t`) from four quadrant $Q_2$ initial
polynomials `(cu_q, cv_q, cpi_q)` (`q ∈ {NE, NW, SW, SE}`), combining the four Poisson wedge
evolution operators with the four desingularized interface normal-velocity jump traces. -/
def quadVertexAcousticPi
    (cuNE cuNW cuSW cuSE cvNE cvNW cvSW cvSE cpiNE cpiNW cpiSW cpiSE : Fin 3 → Fin 3 → ℝ)
    (R : ℝ) : ℝ :=
  let dNE := fun a b ↦ q2Dx cuNE a b + q2Dy cvNE a b
  let dNW := fun a b ↦ q2Dx cuNW a b + q2Dy cvNW a b
  let dSW := fun a b ↦ q2Dx cuSW a b + q2Dy cvSW a b
  let dSE := fun a b ↦ q2Dx cuSE a b + q2Dy cvSE a b
  (deriv (fun r ↦ poissonWedgeMean (q2Eval cpiNE) r 0 (Real.pi / 2)) R -
      poissonWedgeMean (q2Eval dNE) R 0 (Real.pi / 2)) +
    (deriv (fun r ↦ poissonWedgeMean (q2Eval cpiNW) r (Real.pi / 2) Real.pi) R -
      poissonWedgeMean (q2Eval dNW) R (Real.pi / 2) Real.pi) +
    (deriv (fun r ↦ poissonWedgeMean (q2Eval cpiSW) r Real.pi (3 * Real.pi / 2)) R -
      poissonWedgeMean (q2Eval dSW) R Real.pi (3 * Real.pi / 2)) +
    (deriv (fun r ↦ poissonWedgeMean (q2Eval cpiSE) r (3 * Real.pi / 2) (2 * Real.pi)) R -
      poissonWedgeMean (q2Eval dSE) R (3 * Real.pi / 2) (2 * Real.pi)) -
    rayPoissonTrace (fun y ↦ q2Eval cuNE 0 y - q2Eval cuNW 0 y) R -
    rayPoissonTrace (fun y ↦ q2Eval cuSE 0 (-y) - q2Eval cuSW 0 (-y)) R -
    rayPoissonTrace (fun x ↦ q2Eval cvNE x 0 - q2Eval cvSE x 0) R -
    rayPoissonTrace (fun x ↦ q2Eval cvNW (-x) 0 - q2Eval cvSW (-x) 0) R

/-- Horizontal velocity $u_{\mathrm{ac}}(0, 0, t)$ (`R = c₀ * t`) from four quadrant $Q_2$ initial
polynomials, combining the four Poisson wedge operators with the pressure and normal-divergence
jump traces across $x = 0$. -/
def quadVertexAcousticU
    (cuNE cuNW cuSW cuSE cvNE cvNW cvSW cvSE cpiNE cpiNW cpiSW cpiSE : Fin 3 → Fin 3 → ℝ)
    (R : ℝ) : ℝ :=
  let dNE := fun a b ↦ q2Dx cuNE a b + q2Dy cvNE a b
  let dNW := fun a b ↦ q2Dx cuNW a b + q2Dy cvNW a b
  let dSW := fun a b ↦ q2Dx cuSW a b + q2Dy cvSW a b
  let dSE := fun a b ↦ q2Dx cuSE a b + q2Dy cvSE a b
  (1 / 4) * (q2Eval cuNE 0 0 + q2Eval cuNW 0 0 + q2Eval cuSW 0 0 + q2Eval cuSE 0 0) -
    (poissonWedgeMean (q2Eval (q2Dx cpiNE)) R 0 (Real.pi / 2) +
      poissonWedgeMean (q2Eval (q2Dx cpiNW)) R (Real.pi / 2) Real.pi +
      poissonWedgeMean (q2Eval (q2Dx cpiSW)) R Real.pi (3 * Real.pi / 2) +
      poissonWedgeMean (q2Eval (q2Dx cpiSE)) R (3 * Real.pi / 2) (2 * Real.pi)) -
    rayPoissonTrace (fun y ↦ q2Eval cpiNE 0 y - q2Eval cpiNW 0 y) R -
    rayPoissonTrace (fun y ↦ q2Eval cpiSE 0 (-y) - q2Eval cpiSW 0 (-y)) R +
    ((∫ r in (0 : ℝ)..R, poissonWedgeMean (q2Eval (q2Dx dNE)) r 0 (Real.pi / 2)) +
      (∫ r in (0 : ℝ)..R, poissonWedgeMean (q2Eval (q2Dx dNW)) r (Real.pi / 2) Real.pi) +
      (∫ r in (0 : ℝ)..R, poissonWedgeMean (q2Eval (q2Dx dSW)) r Real.pi (3 * Real.pi / 2)) +
      (∫ r in (0 : ℝ)..R, poissonWedgeMean (q2Eval (q2Dx dSE)) r (3 * Real.pi / 2) (2 * Real.pi))) +
    rayPoissonTimeIntTrace (fun y ↦ q2Eval dNE 0 y - q2Eval dNW 0 y) R +
    rayPoissonTimeIntTrace (fun y ↦ q2Eval dSE 0 (-y) - q2Eval dSW 0 (-y)) R

/-- Vertical velocity $v_{\mathrm{ac}}(0, 0, t)$ (`R = c₀ * t`) from four quadrant $Q_2$ initial
polynomials, combining the four Poisson wedge operators with the pressure and normal-divergence
jump traces across $y = 0$. -/
def quadVertexAcousticV
    (cuNE cuNW cuSW cuSE cvNE cvNW cvSW cvSE cpiNE cpiNW cpiSW cpiSE : Fin 3 → Fin 3 → ℝ)
    (R : ℝ) : ℝ :=
  let dNE := fun a b ↦ q2Dx cuNE a b + q2Dy cvNE a b
  let dNW := fun a b ↦ q2Dx cuNW a b + q2Dy cvNW a b
  let dSW := fun a b ↦ q2Dx cuSW a b + q2Dy cvSW a b
  let dSE := fun a b ↦ q2Dx cuSE a b + q2Dy cvSE a b
  (1 / 4) * (q2Eval cvNE 0 0 + q2Eval cvNW 0 0 + q2Eval cvSW 0 0 + q2Eval cvSE 0 0) -
    (poissonWedgeMean (q2Eval (q2Dy cpiNE)) R 0 (Real.pi / 2) +
      poissonWedgeMean (q2Eval (q2Dy cpiNW)) R (Real.pi / 2) Real.pi +
      poissonWedgeMean (q2Eval (q2Dy cpiSW)) R Real.pi (3 * Real.pi / 2) +
      poissonWedgeMean (q2Eval (q2Dy cpiSE)) R (3 * Real.pi / 2) (2 * Real.pi)) -
    rayPoissonTrace (fun x ↦ q2Eval cpiNE x 0 - q2Eval cpiSE x 0) R -
    rayPoissonTrace (fun x ↦ q2Eval cpiNW (-x) 0 - q2Eval cpiSW (-x) 0) R +
    ((∫ r in (0 : ℝ)..R, poissonWedgeMean (q2Eval (q2Dy dNE)) r 0 (Real.pi / 2)) +
      (∫ r in (0 : ℝ)..R, poissonWedgeMean (q2Eval (q2Dy dNW)) r (Real.pi / 2) Real.pi) +
      (∫ r in (0 : ℝ)..R, poissonWedgeMean (q2Eval (q2Dy dSW)) r Real.pi (3 * Real.pi / 2)) +
      (∫ r in (0 : ℝ)..R, poissonWedgeMean (q2Eval (q2Dy dSE)) r (3 * Real.pi / 2) (2 * Real.pi))) +
    rayPoissonTimeIntTrace (fun x ↦ q2Eval dNE x 0 - q2Eval dSE x 0) R +
    rayPoissonTimeIntTrace (fun x ↦ q2Eval dNW (-x) 0 - q2Eval dSW (-x) 0) R

private lemma hasDerivAt_wedge_poly (c0 c1 c2 c3 c4 R : ℝ) :
    HasDerivAt (fun r : ℝ ↦ c0 * (r / 4) + c1 * (r ^ 2 / 8) + c2 * (r ^ 3 / 12) +
        c3 * (r ^ 4 / 32) + c4 * (r ^ 5 / 60))
      (c0 / 4 + c1 * (R / 4) + c2 * (R ^ 2 / 4) + c3 * (R ^ 3 / 8) + c4 * (R ^ 4 / 12)) R :=
  (((((hasDerivAt_id R).div_const 4 |>.const_mul c0).add
    ((hasDerivAt_pow 2 R).div_const 8 |>.const_mul c1)).add
    ((hasDerivAt_pow 3 R).div_const 12 |>.const_mul c2)).add
    ((hasDerivAt_pow 4 R).div_const 32 |>.const_mul c3)).add
    ((hasDerivAt_pow 5 R).div_const 60 |>.const_mul c4) |>.congr_deriv (by ring)

private lemma hasDerivAt_wedge_poly_mixed (c0 c1 c2 cm c3 c4 R : ℝ) :
    HasDerivAt (fun r : ℝ ↦ c0 * (r / 4) + c1 * (r ^ 2 / 8) + c2 * (r ^ 3 / 12) +
        cm * (r ^ 3 / (6 * Real.pi)) + c3 * (r ^ 4 / 32) + c4 * (r ^ 5 / 60))
      (c0 / 4 + c1 * (R / 4) + c2 * (R ^ 2 / 4) + cm * (R ^ 2 / (2 * Real.pi)) +
        c3 * (R ^ 3 / 8) + c4 * (R ^ 4 / 12)) R := by
  have h := (hasDerivAt_wedge_poly c0 c1 c2 c3 c4 R).add
    ((hasDerivAt_pow 3 R).div_const (6 * Real.pi) |>.const_mul cm)
  have heq : (fun r : ℝ ↦ c0 * (r / 4) + c1 * (r ^ 2 / 8) + c2 * (r ^ 3 / 12) +
      cm * (r ^ 3 / (6 * Real.pi)) + c3 * (r ^ 4 / 32) + c4 * (r ^ 5 / 60)) =
      fun r : ℝ ↦ (c0 * (r / 4) + c1 * (r ^ 2 / 8) + c2 * (r ^ 3 / 12) +
        c3 * (r ^ 4 / 32) + c4 * (r ^ 5 / 60)) + cm * (r ^ 3 / (6 * Real.pi)) := by
    ext r; ring
  rw [heq]; refine h.congr_deriv ?_; ring

private lemma deriv_poissonWedgeMean_ne_q2Eval (c : Fin 3 → Fin 3 → ℝ) (R : ℝ) :
    deriv (fun r ↦ poissonWedgeMean (q2Eval c) r 0 (Real.pi / 2)) R =
      c 0 0 / 4 + (c 1 0 + c 0 1) * (R / 4) + (c 2 0 + c 0 2) * (R ^ 2 / 4) +
        c 1 1 * (R ^ 2 / (2 * Real.pi)) + (c 2 1 + c 1 2) * (R ^ 3 / 8) +
        c 2 2 * (R ^ 4 / 12) := by
  simp_rw [poissonWedgeMean_ne_q2Eval]
  exact (hasDerivAt_wedge_poly_mixed (c 0 0) (c 1 0 + c 0 1) (c 2 0 + c 0 2) (c 1 1)
    (c 2 1 + c 1 2) (c 2 2) R).deriv

private lemma deriv_poissonWedgeMean_nw_q2Eval (c : Fin 3 → Fin 3 → ℝ) (R : ℝ) :
    deriv (fun r ↦ poissonWedgeMean (q2Eval c) r (Real.pi / 2) Real.pi) R =
      c 0 0 / 4 + (-c 1 0 + c 0 1) * (R / 4) + (c 2 0 + c 0 2) * (R ^ 2 / 4) -
        c 1 1 * (R ^ 2 / (2 * Real.pi)) + (c 2 1 - c 1 2) * (R ^ 3 / 8) +
        c 2 2 * (R ^ 4 / 12) := by
  have hfn : (fun r ↦ poissonWedgeMean (q2Eval c) r (Real.pi / 2) Real.pi) = fun r ↦
      c 0 0 * (r / 4) + (-c 1 0 + c 0 1) * (r ^ 2 / 8) + (c 2 0 + c 0 2) * (r ^ 3 / 12) +
        (-c 1 1) * (r ^ 3 / (6 * Real.pi)) + (c 2 1 - c 1 2) * (r ^ 4 / 32) +
        c 2 2 * (r ^ 5 / 60) := by
    ext r; rw [poissonWedgeMean_nw_q2Eval]; ring
  have hd : HasDerivAt (fun r ↦ poissonWedgeMean (q2Eval c) r (Real.pi / 2) Real.pi)
      (c 0 0 / 4 + (-c 1 0 + c 0 1) * (R / 4) + (c 2 0 + c 0 2) * (R ^ 2 / 4) -
        c 1 1 * (R ^ 2 / (2 * Real.pi)) + (c 2 1 - c 1 2) * (R ^ 3 / 8) +
        c 2 2 * (R ^ 4 / 12)) R := by
    rw [hfn]
    exact (hasDerivAt_wedge_poly_mixed (c 0 0) (-c 1 0 + c 0 1) (c 2 0 + c 0 2) (-c 1 1)
      (c 2 1 - c 1 2) (c 2 2) R).congr_deriv (by ring)
  exact hd.deriv

private lemma deriv_poissonWedgeMean_sw_q2Eval (c : Fin 3 → Fin 3 → ℝ) (R : ℝ) :
    deriv (fun r ↦ poissonWedgeMean (q2Eval c) r Real.pi (3 * Real.pi / 2)) R =
      c 0 0 / 4 + (-c 1 0 - c 0 1) * (R / 4) + (c 2 0 + c 0 2) * (R ^ 2 / 4) +
        c 1 1 * (R ^ 2 / (2 * Real.pi)) + (-c 2 1 - c 1 2) * (R ^ 3 / 8) +
        c 2 2 * (R ^ 4 / 12) := by
  simp_rw [poissonWedgeMean_sw_q2Eval]
  exact (hasDerivAt_wedge_poly_mixed (c 0 0) (-c 1 0 - c 0 1) (c 2 0 + c 0 2) (c 1 1)
    (-c 2 1 - c 1 2) (c 2 2) R).deriv

private lemma deriv_poissonWedgeMean_se_q2Eval (c : Fin 3 → Fin 3 → ℝ) (R : ℝ) :
    deriv (fun r ↦ poissonWedgeMean (q2Eval c) r (3 * Real.pi / 2) (2 * Real.pi)) R =
      c 0 0 / 4 + (c 1 0 - c 0 1) * (R / 4) + (c 2 0 + c 0 2) * (R ^ 2 / 4) -
        c 1 1 * (R ^ 2 / (2 * Real.pi)) + (-c 2 1 + c 1 2) * (R ^ 3 / 8) +
        c 2 2 * (R ^ 4 / 12) := by
  have hfn : (fun r ↦ poissonWedgeMean (q2Eval c) r (3 * Real.pi / 2) (2 * Real.pi)) = fun r ↦
      c 0 0 * (r / 4) + (c 1 0 - c 0 1) * (r ^ 2 / 8) + (c 2 0 + c 0 2) * (r ^ 3 / 12) +
        (-c 1 1) * (r ^ 3 / (6 * Real.pi)) + (-c 2 1 + c 1 2) * (r ^ 4 / 32) +
        c 2 2 * (r ^ 5 / 60) := by
    ext r; rw [poissonWedgeMean_se_q2Eval]; ring
  have hd : HasDerivAt (fun r ↦ poissonWedgeMean (q2Eval c) r (3 * Real.pi / 2) (2 * Real.pi))
      (c 0 0 / 4 + (c 1 0 - c 0 1) * (R / 4) + (c 2 0 + c 0 2) * (R ^ 2 / 4) -
        c 1 1 * (R ^ 2 / (2 * Real.pi)) + (-c 2 1 + c 1 2) * (R ^ 3 / 8) +
        c 2 2 * (R ^ 4 / 12)) R := by
    rw [hfn]
    exact (hasDerivAt_wedge_poly_mixed (c 0 0) (c 1 0 - c 0 1) (c 2 0 + c 0 2) (-c 1 1)
      (-c 2 1 + c 1 2) (c 2 2) R).congr_deriv (by ring)
  exact hd.deriv

private lemma integral_wedge_poly (c0 c1 c2 cm c3 c4 R : ℝ) :
    (∫ r in (0 : ℝ)..R, c0 * (r / 4) + c1 * (r ^ 2 / 8) + c2 * (r ^ 3 / 12) +
        cm * (r ^ 3 / (6 * Real.pi)) + c3 * (r ^ 4 / 32) + c4 * (r ^ 5 / 60)) =
      c0 * (R ^ 2 / 8) + c1 * (R ^ 3 / 24) + c2 * (R ^ 4 / 48) +
        cm * (R ^ 4 / (24 * Real.pi)) + c3 * (R ^ 5 / 160) + c4 * (R ^ 6 / 360) := by
  have hi : ∀ k : ℕ, ∀ a : ℝ, IntervalIntegrable (fun r : ℝ ↦ a * r ^ k) volume 0 R :=
    fun k a ↦ (by fun_prop : Continuous _).intervalIntegrable _ _
  have heq : (fun r : ℝ ↦ c0 * (r / 4) + c1 * (r ^ 2 / 8) + c2 * (r ^ 3 / 12) +
      cm * (r ^ 3 / (6 * Real.pi)) + c3 * (r ^ 4 / 32) + c4 * (r ^ 5 / 60)) =
      fun r : ℝ ↦ (c0 / 4) * r ^ 1 + (c1 / 8) * r ^ 2 +
        (c2 / 12 + cm / (6 * Real.pi)) * r ^ 3 + (c3 / 32) * r ^ 4 + (c4 / 60) * r ^ 5 := by
    ext r; ring
  rw [heq, intervalIntegral.integral_add ((hi 1 _).add (hi 2 _) |>.add (hi 3 _) |>.add (hi 4 _))
      (hi 5 _),
    intervalIntegral.integral_add ((hi 1 _).add (hi 2 _) |>.add (hi 3 _)) (hi 4 _),
    intervalIntegral.integral_add ((hi 1 _).add (hi 2 _)) (hi 3 _),
    intervalIntegral.integral_add (hi 1 _) (hi 2 _)]
  simp only [intervalIntegral.integral_const_mul, integral_pow, Nat.cast_ofNat]
  push_cast; ring

private lemma integral_poissonWedgeMean_ne_q2Eval (c : Fin 3 → Fin 3 → ℝ) (R : ℝ) :
    (∫ r in (0 : ℝ)..R, poissonWedgeMean (q2Eval c) r 0 (Real.pi / 2)) =
      c 0 0 * (R ^ 2 / 8) + (c 1 0 + c 0 1) * (R ^ 3 / 24) +
        (c 2 0 + c 0 2) * (R ^ 4 / 48) + c 1 1 * (R ^ 4 / (24 * Real.pi)) +
        (c 2 1 + c 1 2) * (R ^ 5 / 160) + c 2 2 * (R ^ 6 / 360) := by
  simp_rw [poissonWedgeMean_ne_q2Eval]
  exact integral_wedge_poly (c 0 0) (c 1 0 + c 0 1) (c 2 0 + c 0 2) (c 1 1)
    (c 2 1 + c 1 2) (c 2 2) R

private lemma integral_poissonWedgeMean_nw_q2Eval (c : Fin 3 → Fin 3 → ℝ) (R : ℝ) :
    (∫ r in (0 : ℝ)..R, poissonWedgeMean (q2Eval c) r (Real.pi / 2) Real.pi) =
      c 0 0 * (R ^ 2 / 8) + (-c 1 0 + c 0 1) * (R ^ 3 / 24) +
        (c 2 0 + c 0 2) * (R ^ 4 / 48) - c 1 1 * (R ^ 4 / (24 * Real.pi)) +
        (c 2 1 - c 1 2) * (R ^ 5 / 160) + c 2 2 * (R ^ 6 / 360) := by
  simp_rw [poissonWedgeMean_nw_q2Eval]
  simpa [sub_eq_add_neg, neg_mul] using
    integral_wedge_poly (c 0 0) (-c 1 0 + c 0 1) (c 2 0 + c 0 2) (-c 1 1)
      (c 2 1 - c 1 2) (c 2 2) R

private lemma integral_poissonWedgeMean_sw_q2Eval (c : Fin 3 → Fin 3 → ℝ) (R : ℝ) :
    (∫ r in (0 : ℝ)..R, poissonWedgeMean (q2Eval c) r Real.pi (3 * Real.pi / 2)) =
      c 0 0 * (R ^ 2 / 8) + (-c 1 0 - c 0 1) * (R ^ 3 / 24) +
        (c 2 0 + c 0 2) * (R ^ 4 / 48) + c 1 1 * (R ^ 4 / (24 * Real.pi)) +
        (-c 2 1 - c 1 2) * (R ^ 5 / 160) + c 2 2 * (R ^ 6 / 360) := by
  simp_rw [poissonWedgeMean_sw_q2Eval]
  exact integral_wedge_poly (c 0 0) (-c 1 0 - c 0 1) (c 2 0 + c 0 2) (c 1 1)
    (-c 2 1 - c 1 2) (c 2 2) R

private lemma integral_poissonWedgeMean_se_q2Eval (c : Fin 3 → Fin 3 → ℝ) (R : ℝ) :
    (∫ r in (0 : ℝ)..R, poissonWedgeMean (q2Eval c) r (3 * Real.pi / 2) (2 * Real.pi)) =
      c 0 0 * (R ^ 2 / 8) + (c 1 0 - c 0 1) * (R ^ 3 / 24) +
        (c 2 0 + c 0 2) * (R ^ 4 / 48) - c 1 1 * (R ^ 4 / (24 * Real.pi)) +
        (-c 2 1 + c 1 2) * (R ^ 5 / 160) + c 2 2 * (R ^ 6 / 360) := by
  simp_rw [poissonWedgeMean_se_q2Eval]
  simpa [sub_eq_add_neg, neg_mul] using
    integral_wedge_poly (c 0 0) (c 1 0 - c 0 1) (c 2 0 + c 0 2) (-c 1 1)
      (-c 2 1 + c 1 2) (c 2 2) R

private lemma q2Eval_zero_y_sub (c₁ c₂ : Fin 3 → Fin 3 → ℝ) (s : ℝ) :
    q2Eval c₁ 0 s - q2Eval c₂ 0 s =
      (c₁ 0 0 - c₂ 0 0) + (c₁ 0 1 - c₂ 0 1) * s + (c₁ 0 2 - c₂ 0 2) * s ^ 2 := by
  simp only [q2Eval_def, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]; ring

private lemma q2Eval_zero_neg_y_sub (c₁ c₂ : Fin 3 → Fin 3 → ℝ) (s : ℝ) :
    q2Eval c₁ 0 (-s) - q2Eval c₂ 0 (-s) =
      (c₁ 0 0 - c₂ 0 0) + (-(c₁ 0 1 - c₂ 0 1)) * s + (c₁ 0 2 - c₂ 0 2) * s ^ 2 := by
  simp only [q2Eval_def, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]; ring

private lemma q2Eval_x_zero_sub (c₁ c₂ : Fin 3 → Fin 3 → ℝ) (s : ℝ) :
    q2Eval c₁ s 0 - q2Eval c₂ s 0 =
      (c₁ 0 0 - c₂ 0 0) + (c₁ 1 0 - c₂ 1 0) * s + (c₁ 2 0 - c₂ 2 0) * s ^ 2 := by
  simp only [q2Eval_def, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]; ring

private lemma q2Eval_neg_x_zero_sub (c₁ c₂ : Fin 3 → Fin 3 → ℝ) (s : ℝ) :
    q2Eval c₁ (-s) 0 - q2Eval c₂ (-s) 0 =
      (c₁ 0 0 - c₂ 0 0) + (-(c₁ 1 0 - c₂ 1 0)) * s + (c₁ 2 0 - c₂ 2 0) * s ^ 2 := by
  simp only [q2Eval_def, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]; ring

private lemma rayPoissonTrace_q2_zero_y (c₁ c₂ : Fin 3 → Fin 3 → ℝ) (R : ℝ) :
    rayPoissonTrace (fun y ↦ q2Eval c₁ 0 y - q2Eval c₂ 0 y) R =
      (c₁ 0 0 - c₂ 0 0) / 4 + (c₁ 0 1 - c₂ 0 1) * (R / (2 * Real.pi)) +
        (c₁ 0 2 - c₂ 0 2) * (R ^ 2 / 8) := by
  simp_rw [q2Eval_zero_y_sub]; exact rayPoissonTrace_quadratic _ _ _ R

private lemma rayPoissonTrace_q2_zero_neg_y (c₁ c₂ : Fin 3 → Fin 3 → ℝ) (R : ℝ) :
    rayPoissonTrace (fun y ↦ q2Eval c₁ 0 (-y) - q2Eval c₂ 0 (-y)) R =
      (c₁ 0 0 - c₂ 0 0) / 4 + (-(c₁ 0 1 - c₂ 0 1)) * (R / (2 * Real.pi)) +
        (c₁ 0 2 - c₂ 0 2) * (R ^ 2 / 8) := by
  simp_rw [q2Eval_zero_neg_y_sub]; exact rayPoissonTrace_quadratic _ _ _ R

private lemma rayPoissonTrace_q2_x_zero (c₁ c₂ : Fin 3 → Fin 3 → ℝ) (R : ℝ) :
    rayPoissonTrace (fun x ↦ q2Eval c₁ x 0 - q2Eval c₂ x 0) R =
      (c₁ 0 0 - c₂ 0 0) / 4 + (c₁ 1 0 - c₂ 1 0) * (R / (2 * Real.pi)) +
        (c₁ 2 0 - c₂ 2 0) * (R ^ 2 / 8) := by
  simp_rw [q2Eval_x_zero_sub]; exact rayPoissonTrace_quadratic _ _ _ R

private lemma rayPoissonTrace_q2_neg_x_zero (c₁ c₂ : Fin 3 → Fin 3 → ℝ) (R : ℝ) :
    rayPoissonTrace (fun x ↦ q2Eval c₁ (-x) 0 - q2Eval c₂ (-x) 0) R =
      (c₁ 0 0 - c₂ 0 0) / 4 + (-(c₁ 1 0 - c₂ 1 0)) * (R / (2 * Real.pi)) +
        (c₁ 2 0 - c₂ 2 0) * (R ^ 2 / 8) := by
  simp_rw [q2Eval_neg_x_zero_sub]; exact rayPoissonTrace_quadratic _ _ _ R

private lemma rayPoissonTimeIntTrace_q2_zero_y (c₁ c₂ : Fin 3 → Fin 3 → ℝ) (R : ℝ) :
    rayPoissonTimeIntTrace (fun y ↦ q2Eval c₁ 0 y - q2Eval c₂ 0 y) R =
      (c₁ 0 0 - c₂ 0 0) * (R / 4) + (c₁ 0 1 - c₂ 0 1) * (R ^ 2 / (4 * Real.pi)) +
        (c₁ 0 2 - c₂ 0 2) * (R ^ 3 / 24) := by
  simp_rw [q2Eval_zero_y_sub]; exact rayPoissonTimeIntTrace_quadratic _ _ _ R

private lemma rayPoissonTimeIntTrace_q2_zero_neg_y (c₁ c₂ : Fin 3 → Fin 3 → ℝ) (R : ℝ) :
    rayPoissonTimeIntTrace (fun y ↦ q2Eval c₁ 0 (-y) - q2Eval c₂ 0 (-y)) R =
      (c₁ 0 0 - c₂ 0 0) * (R / 4) + (-(c₁ 0 1 - c₂ 0 1)) * (R ^ 2 / (4 * Real.pi)) +
        (c₁ 0 2 - c₂ 0 2) * (R ^ 3 / 24) := by
  simp_rw [q2Eval_zero_neg_y_sub]; exact rayPoissonTimeIntTrace_quadratic _ _ _ R

private lemma rayPoissonTimeIntTrace_q2_x_zero (c₁ c₂ : Fin 3 → Fin 3 → ℝ) (R : ℝ) :
    rayPoissonTimeIntTrace (fun x ↦ q2Eval c₁ x 0 - q2Eval c₂ x 0) R =
      (c₁ 0 0 - c₂ 0 0) * (R / 4) + (c₁ 1 0 - c₂ 1 0) * (R ^ 2 / (4 * Real.pi)) +
        (c₁ 2 0 - c₂ 2 0) * (R ^ 3 / 24) := by
  simp_rw [q2Eval_x_zero_sub]; exact rayPoissonTimeIntTrace_quadratic _ _ _ R

private lemma rayPoissonTimeIntTrace_q2_neg_x_zero (c₁ c₂ : Fin 3 → Fin 3 → ℝ) (R : ℝ) :
    rayPoissonTimeIntTrace (fun x ↦ q2Eval c₁ (-x) 0 - q2Eval c₂ (-x) 0) R =
      (c₁ 0 0 - c₂ 0 0) * (R / 4) + (-(c₁ 1 0 - c₂ 1 0)) * (R ^ 2 / (4 * Real.pi)) +
        (c₁ 2 0 - c₂ 2 0) * (R ^ 3 / 24) := by
  simp_rw [q2Eval_neg_x_zero_sub]; exact rayPoissonTimeIntTrace_quadratic _ _ _ R

/-- **Exact equivalence with `poissonAcoustic{Pi,U,V}` on smooth global $Q_2$ initial data**:
when all four quadrants carry the same `q2Eval` polynomials `(cu, cv, cpi)`, all ray jumps vanish
and the four-quadrant operator reproduces `poissonAcoustic{Pi,U,V}` at `(0, 0, t)` identically. -/
theorem quadVertexAcoustic_global_q2Eval (cu cv cpi : Fin 3 → Fin 3 → ℝ) (c₀ t : ℝ) :
    let R := c₀ * t
    quadVertexAcousticPi cu cu cu cu cv cv cv cv cpi cpi cpi cpi R =
      poissonAcousticPi (q2Eval cu) (q2Eval cv) (q2Eval cpi) c₀ 0 0 t ∧
    quadVertexAcousticU cu cu cu cu cv cv cv cv cpi cpi cpi cpi R =
      poissonAcousticU (q2Eval cu) (q2Eval cv) (q2Eval cpi) c₀ 0 0 t ∧
    quadVertexAcousticV cu cu cu cu cv cv cv cv cpi cpi cpi cpi R =
      poissonAcousticV (q2Eval cu) (q2Eval cv) (q2Eval cpi) c₀ 0 0 t := by
  dsimp only [quadVertexAcousticPi, quadVertexAcousticU, quadVertexAcousticV]
  simp_rw [deriv_poissonWedgeMean_ne_q2Eval, deriv_poissonWedgeMean_nw_q2Eval,
    deriv_poissonWedgeMean_sw_q2Eval, deriv_poissonWedgeMean_se_q2Eval,
    integral_poissonWedgeMean_ne_q2Eval, integral_poissonWedgeMean_nw_q2Eval,
    integral_poissonWedgeMean_sw_q2Eval, integral_poissonWedgeMean_se_q2Eval]
  simp only [sub_self, rayPoissonTrace_zero, rayPoissonTimeIntTrace_zero, sub_zero, add_zero,
    poissonWedgeMean_ne_q2Eval, poissonWedgeMean_nw_q2Eval,
    poissonWedgeMean_sw_q2Eval, poissonWedgeMean_se_q2Eval,
    poissonAcousticPi_q2Eval, poissonAcousticU_q2Eval, poissonAcousticV_q2Eval,
    q2Eval_def, q2Lap_def, q2Dx_def, q2Dy_def, Fin.sum_univ_three,
    Fin.val_zero, Fin.val_one, Fin.val_two]
  refine ⟨by ring, by ring, by ring⟩

/-- Exact stationary preservation of `quadVertexAcoustic{Pi,U,V}` on uniform constants. -/
@[simp] theorem quadVertexAcoustic_const (u₀ v₀ π₀ R : ℝ) :
    let cu : Fin 3 → Fin 3 → ℝ := fun a b ↦ match a, b with | 0, 0 => u₀ | _, _ => 0
    let cv : Fin 3 → Fin 3 → ℝ := fun a b ↦ match a, b with | 0, 0 => v₀ | _, _ => 0
    let cpi : Fin 3 → Fin 3 → ℝ := fun a b ↦ match a, b with | 0, 0 => π₀ | _, _ => 0
    quadVertexAcousticPi cu cu cu cu cv cv cv cv cpi cpi cpi cpi R = π₀ ∧
    quadVertexAcousticU cu cu cu cu cv cv cv cv cpi cpi cpi cpi R = u₀ ∧
    quadVertexAcousticV cu cu cu cu cv cv cv cv cpi cpi cpi cpi R = v₀ := by
  intro cu cv cpi
  obtain ⟨hpi, hu, hv⟩ := quadVertexAcoustic_global_q2Eval cu cv cpi 1 R
  rw [one_mul] at hpi hu hv
  rw [hpi, hu, hv]
  have huEq : q2Eval cu = fun _ _ ↦ u₀ := by
    ext x y; simp [cu, q2Eval_def, Fin.sum_univ_three]
  have hvEq : q2Eval cv = fun _ _ ↦ v₀ := by
    ext x y; simp [cv, q2Eval_def, Fin.sum_univ_three]
  have hpiEq : q2Eval cpi = fun _ _ ↦ π₀ := by
    ext x y; simp [cpi, q2Eval_def, Fin.sum_univ_three]
  rw [huEq, hvEq, hpiEq, poissonAcousticPi_const, poissonAcousticU_const, poissonAcousticV_const]
  exact ⟨rfl, rfl, rfl⟩

/-- Exact 1D $x$-normal acoustic Riemann jump law for `quadVertexAcoustic{Pi,U,V}` on
piecewise-constant left/right states (`NE = SE = const_R`, `NW = SW = const_L`). -/
theorem quadVertexAcoustic_riemann_jump_x (uL vL πL uR vR πR R : ℝ) :
    let mkC := fun k : ℝ ↦ fun a b : Fin 3 ↦ match a, b with | 0, 0 => k | _, _ => 0
    quadVertexAcousticPi (mkC uR) (mkC uL) (mkC uL) (mkC uR)
        (mkC vR) (mkC vL) (mkC vL) (mkC vR) (mkC πR) (mkC πL) (mkC πL) (mkC πR) R =
      (πL + πR) / 2 - (uR - uL) / 2 ∧
    quadVertexAcousticU (mkC uR) (mkC uL) (mkC uL) (mkC uR)
        (mkC vR) (mkC vL) (mkC vL) (mkC vR) (mkC πR) (mkC πL) (mkC πL) (mkC πR) R =
      (uL + uR) / 2 - (πR - πL) / 2 ∧
    quadVertexAcousticV (mkC uR) (mkC uL) (mkC uL) (mkC uR)
        (mkC vR) (mkC vL) (mkC vL) (mkC vR) (mkC πR) (mkC πL) (mkC πL) (mkC πR) R =
      (vL + vR) / 2 := by
  intro mkC
  simp only [quadVertexAcousticPi, quadVertexAcousticU, quadVertexAcousticV]
  have hdx : ∀ (k : ℝ), q2Dx (mkC k) = fun _ _ ↦ 0 := fun k ↦ by
    ext a b; fin_cases a <;> fin_cases b <;> simp [q2Dx_def, mkC]
  have hdy : ∀ (k : ℝ), q2Dy (mkC k) = fun _ _ ↦ 0 := fun k ↦ by
    ext a b; fin_cases a <;> fin_cases b <;> simp [q2Dy_def, mkC]
  simp only [hdx, hdy, sub_self]
  simp_rw [deriv_poissonWedgeMean_ne_q2Eval, deriv_poissonWedgeMean_nw_q2Eval,
    deriv_poissonWedgeMean_sw_q2Eval, deriv_poissonWedgeMean_se_q2Eval,
    integral_poissonWedgeMean_ne_q2Eval, integral_poissonWedgeMean_nw_q2Eval,
    integral_poissonWedgeMean_sw_q2Eval, integral_poissonWedgeMean_se_q2Eval,
    poissonWedgeMean_ne_q2Eval, poissonWedgeMean_nw_q2Eval,
    poissonWedgeMean_sw_q2Eval, poissonWedgeMean_se_q2Eval,
    rayPoissonTrace_q2_zero_y, rayPoissonTrace_q2_zero_neg_y,
    rayPoissonTrace_zero, rayPoissonTimeIntTrace_zero]
  simp only [q2Eval_def, q2Dx_def, q2Dy_def, mkC, Fin.sum_univ_three, Fin.val_zero, Fin.val_one,
    Fin.val_two]
  refine ⟨by ring, by ring, by ring⟩

/-- Four-quadrant vertex primitive acoustic point update combining the local $Q_2$ reconstructions
on the four adjacent quadrants `(WNE, WNW, WSW, WSE)` at acoustic Courant number
$\nu = c_* \tau / h$. -/
def vertexAcousticUpdate (ρStar cStar h ν : ℝ)
    (WNE WNW WSW WSE : Fin 3 → Fin 3 → (Fin 4 → ℝ)) : Fin 4 → ℝ :=
  let Zstar := ρStar * cStar
  let R := ν * h
  let cuNE := quadrantNodalToCoeffs h 1 1 (fun a b ↦ WNE a b 1)
  let cuNW := quadrantNodalToCoeffs h (-1) 1 (fun a b ↦ WNW a b 1)
  let cuSW := quadrantNodalToCoeffs h (-1) (-1) (fun a b ↦ WSW a b 1)
  let cuSE := quadrantNodalToCoeffs h 1 (-1) (fun a b ↦ WSE a b 1)
  let cvNE := quadrantNodalToCoeffs h 1 1 (fun a b ↦ WNE a b 2)
  let cvNW := quadrantNodalToCoeffs h (-1) 1 (fun a b ↦ WNW a b 2)
  let cvSW := quadrantNodalToCoeffs h (-1) (-1) (fun a b ↦ WSW a b 2)
  let cvSE := quadrantNodalToCoeffs h 1 (-1) (fun a b ↦ WSE a b 2)
  let cpNE := quadrantNodalToCoeffs h 1 1 (fun a b ↦ WNE a b 3 / Zstar)
  let cpNW := quadrantNodalToCoeffs h (-1) 1 (fun a b ↦ WNW a b 3 / Zstar)
  let cpSW := quadrantNodalToCoeffs h (-1) (-1) (fun a b ↦ WSW a b 3 / Zstar)
  let cpSE := quadrantNodalToCoeffs h 1 (-1) (fun a b ↦ WSE a b 3 / Zstar)
  let pAc := Zstar * quadVertexAcousticPi cuNE cuNW cuSW cuSE cvNE cvNW cvSW cvSE
    cpNE cpNW cpSW cpSE R
  let uAc := quadVertexAcousticU cuNE cuNW cuSW cuSE cvNE cvNW cvSW cvSE
    cpNE cpNW cpSW cpSE R
  let vAc := quadVertexAcousticV cuNE cuNW cuSW cuSE cvNE cvNW cvSW cvSE
    cpNE cpNW cpSW cpSE R
  let ρV := (WNE 0 0 0 + WNW 2 0 0 + WSW 2 2 0 + WSE 0 2 0) / 4
  let pV := (WNE 0 0 3 + WNW 2 0 3 + WSW 2 2 3 + WSE 0 2 3) / 4
  ![ρV + (pAc - pV) / cStar ^ 2, uAc, vAc, pAc]

/-- Definitional equation for `vertexAcousticUpdate`. -/
theorem vertexAcousticUpdate_def (ρStar cStar h ν : ℝ)
    (WNE WNW WSW WSE : Fin 3 → Fin 3 → (Fin 4 → ℝ)) :
    vertexAcousticUpdate ρStar cStar h ν WNE WNW WSW WSE =
      let Zstar := ρStar * cStar
      let R := ν * h
      let cuNE := quadrantNodalToCoeffs h 1 1 (fun a b ↦ WNE a b 1)
      let cuNW := quadrantNodalToCoeffs h (-1) 1 (fun a b ↦ WNW a b 1)
      let cuSW := quadrantNodalToCoeffs h (-1) (-1) (fun a b ↦ WSW a b 1)
      let cuSE := quadrantNodalToCoeffs h 1 (-1) (fun a b ↦ WSE a b 1)
      let cvNE := quadrantNodalToCoeffs h 1 1 (fun a b ↦ WNE a b 2)
      let cvNW := quadrantNodalToCoeffs h (-1) 1 (fun a b ↦ WNW a b 2)
      let cvSW := quadrantNodalToCoeffs h (-1) (-1) (fun a b ↦ WSW a b 2)
      let cvSE := quadrantNodalToCoeffs h 1 (-1) (fun a b ↦ WSE a b 2)
      let cpNE := quadrantNodalToCoeffs h 1 1 (fun a b ↦ WNE a b 3 / Zstar)
      let cpNW := quadrantNodalToCoeffs h (-1) 1 (fun a b ↦ WNW a b 3 / Zstar)
      let cpSW := quadrantNodalToCoeffs h (-1) (-1) (fun a b ↦ WSW a b 3 / Zstar)
      let cpSE := quadrantNodalToCoeffs h 1 (-1) (fun a b ↦ WSE a b 3 / Zstar)
      let pAc := Zstar * quadVertexAcousticPi cuNE cuNW cuSW cuSE cvNE cvNW cvSW cvSE
        cpNE cpNW cpSW cpSE R
      let uAc := quadVertexAcousticU cuNE cuNW cuSW cuSE cvNE cvNW cvSW cvSE
        cpNE cpNW cpSW cpSE R
      let vAc := quadVertexAcousticV cuNE cuNW cuSW cuSE cvNE cvNW cvSW cvSE
        cpNE cpNW cpSW cpSE R
      let ρV := (WNE 0 0 0 + WNW 2 0 0 + WSW 2 2 0 + WSE 0 2 0) / 4
      let pV := (WNE 0 0 3 + WNW 2 0 3 + WSW 2 2 3 + WSE 0 2 3) / 4
      ![ρV + (pAc - pV) / cStar ^ 2, uAc, vAc, pAc] := by rfl

/-- Uniform-state preservation of `vertexAcousticUpdate` (`ρStar ≠ 0`, `cStar ≠ 0`). -/
theorem vertexAcousticUpdate_uniform {ρStar cStar : ℝ} (hρ : ρStar ≠ 0) (hc : cStar ≠ 0)
    (h ν : ℝ) (W₀ : Fin 4 → ℝ) :
    vertexAcousticUpdate ρStar cStar h ν
        (fun _ _ ↦ W₀) (fun _ _ ↦ W₀) (fun _ _ ↦ W₀) (fun _ _ ↦ W₀) = W₀ := by
  have hZ : ρStar * cStar ≠ 0 := mul_ne_zero hρ hc
  rw [vertexAcousticUpdate_def]
  simp only [quadrantNodalToCoeffs_const]
  obtain ⟨hpi, hu, hv⟩ := quadVertexAcoustic_const (W₀ 1) (W₀ 2) (W₀ 3 / (ρStar * cStar)) (ν * h)
  rw [hpi, hu, hv, mul_div_cancel₀ _ hZ]
  ext k; rcases fin4_cases k with rfl | rfl | rfl | rfl <;> dsimp; ring

/-- Grid-level locally frozen four-quadrant vertex acoustic update at mesh corner `(i, j)`,
evaluating the exact 4-quadrant acoustic evolution on `localPrimNodes γ Z` in cells `(i, j)`,
`(i - 1, j)`, `(i - 1, j - 1)`, and `(i, j - 1)` (`main.tex` L397, L722--726, L2134). -/
def gridVertexAcoustic {Nx Ny : ℕ} (γ h τ : ℝ) (Z : ActiveFluxField2D Nx Ny)
    (i : ZMod Nx) (j : ZMod Ny) : Fin 4 → ℝ :=
  let Wstar := Z.vertex i j
  let cStar := soundSpeed2D γ Wstar
  vertexAcousticUpdate (Wstar 0) cStar h (cStar * τ / h)
    (localPrimNodes γ Z i j) (localPrimNodes γ Z (i - 1) j)
    (localPrimNodes γ Z (i - 1) (j - 1)) (localPrimNodes γ Z i (j - 1))

/-- Definitional equation for `gridVertexAcoustic`. -/
theorem gridVertexAcoustic_def {Nx Ny : ℕ} (γ h τ : ℝ) (Z : ActiveFluxField2D Nx Ny)
    (i : ZMod Nx) (j : ZMod Ny) :
    gridVertexAcoustic γ h τ Z i j =
      let Wstar := Z.vertex i j
      let cStar := soundSpeed2D γ Wstar
      vertexAcousticUpdate (Wstar 0) cStar h (cStar * τ / h)
        (localPrimNodes γ Z i j) (localPrimNodes γ Z (i - 1) j)
        (localPrimNodes γ Z (i - 1) (j - 1)) (localPrimNodes γ Z i (j - 1)) := by rfl

/-- Uniform-state preservation of `gridVertexAcoustic` on any physical state `W₀`. -/
theorem gridVertexAcoustic_uniform (Nx Ny : ℕ) {γ : ℝ} {W₀ : Fin 4 → ℝ}
    (hW₀ : IsPhysicalPrim2D γ W₀) (h τ : ℝ) (i : ZMod Nx) (j : ZMod Ny) :
    gridVertexAcoustic γ h τ (uniformActiveFluxField2D Nx Ny γ W₀) i j = W₀ := by
  rcases (isPhysicalPrim2D_iff γ W₀).mp hW₀ with ⟨hγ, hρ, _⟩
  rw [gridVertexAcoustic_def]; dsimp only
  rw [localPrimNodes_uniform Nx Ny hγ.ne' hρ.ne' i j,
    localPrimNodes_uniform Nx Ny hγ.ne' hρ.ne' (i - 1) j,
    localPrimNodes_uniform Nx Ny hγ.ne' hρ.ne' (i - 1) (j - 1),
    localPrimNodes_uniform Nx Ny hγ.ne' hρ.ne' i (j - 1),
    uniformActiveFluxField2D_vertex,
    vertexAcousticUpdate_uniform hρ.ne' (soundSpeed2D_pos hW₀).ne']

/-- **Exact consistency of `gridVertexAcoustic` with classical 2D Poisson acoustic evolution on
smooth global $Q_2$ data**: when the four cells surrounding `(i, j)` sample a single global
`q2Eval` field `(crho, cu, cv, cp)` centered at vertex `(i, j)`, `gridVertexAcoustic` agrees
identically with `AcousticWave.poissonAcoustic{U,V,Pi}` at `(0, 0, τ)`. -/
theorem gridVertexAcoustic_eq_poissonAcoustic_globalQ2 {Nx Ny : ℕ} (γ : ℝ) {h : ℝ} (hh : h ≠ 0)
    (τ : ℝ) (Z : ActiveFluxField2D Nx Ny) (i : ZMod Nx) (j : ZMod Ny)
    (crho cu cv cp : Fin 3 → Fin 3 → ℝ)
    (hNE : ∀ a b : Fin 3, localPrimNodes γ Z i j a b =
      ![q2Eval crho ((1 + nodeRef a) * (h / 2)) ((1 + nodeRef b) * (h / 2)),
        q2Eval cu ((1 + nodeRef a) * (h / 2)) ((1 + nodeRef b) * (h / 2)),
        q2Eval cv ((1 + nodeRef a) * (h / 2)) ((1 + nodeRef b) * (h / 2)),
        q2Eval cp ((1 + nodeRef a) * (h / 2)) ((1 + nodeRef b) * (h / 2))])
    (hNW : ∀ a b : Fin 3, localPrimNodes γ Z (i - 1) j a b =
      ![q2Eval crho ((-1 + nodeRef a) * (h / 2)) ((1 + nodeRef b) * (h / 2)),
        q2Eval cu ((-1 + nodeRef a) * (h / 2)) ((1 + nodeRef b) * (h / 2)),
        q2Eval cv ((-1 + nodeRef a) * (h / 2)) ((1 + nodeRef b) * (h / 2)),
        q2Eval cp ((-1 + nodeRef a) * (h / 2)) ((1 + nodeRef b) * (h / 2))])
    (hSW : ∀ a b : Fin 3, localPrimNodes γ Z (i - 1) (j - 1) a b =
      ![q2Eval crho ((-1 + nodeRef a) * (h / 2)) ((-1 + nodeRef b) * (h / 2)),
        q2Eval cu ((-1 + nodeRef a) * (h / 2)) ((-1 + nodeRef b) * (h / 2)),
        q2Eval cv ((-1 + nodeRef a) * (h / 2)) ((-1 + nodeRef b) * (h / 2)),
        q2Eval cp ((-1 + nodeRef a) * (h / 2)) ((-1 + nodeRef b) * (h / 2))])
    (hSE : ∀ a b : Fin 3, localPrimNodes γ Z i (j - 1) a b =
      ![q2Eval crho ((1 + nodeRef a) * (h / 2)) ((-1 + nodeRef b) * (h / 2)),
        q2Eval cu ((1 + nodeRef a) * (h / 2)) ((-1 + nodeRef b) * (h / 2)),
        q2Eval cv ((1 + nodeRef a) * (h / 2)) ((-1 + nodeRef b) * (h / 2)),
        q2Eval cp ((1 + nodeRef a) * (h / 2)) ((-1 + nodeRef b) * (h / 2))]) :
    let Wstar := Z.vertex i j
    let cStar := soundSpeed2D γ Wstar
    let Zstar := Wstar 0 * cStar
    let cpi : Fin 3 → Fin 3 → ℝ := fun a b ↦ (1 / Zstar) * cp a b
    let pAc := Zstar * poissonAcousticPi (q2Eval cu) (q2Eval cv) (q2Eval cpi) cStar 0 0 τ
    gridVertexAcoustic γ h τ Z i j =
      ![Wstar 0 + (pAc - Wstar 3) / cStar ^ 2,
        poissonAcousticU (q2Eval cu) (q2Eval cv) (q2Eval cpi) cStar 0 0 τ,
        poissonAcousticV (q2Eval cu) (q2Eval cv) (q2Eval cpi) cStar 0 0 τ, pAc] := by
  intro Wstar cStar Zstar cpi pAc
  obtain ⟨hNE0, hNE1, hNE2, hNE3⟩ := mk_vec4_proj hNE
  obtain ⟨hNW0, hNW1, hNW2, hNW3⟩ := mk_vec4_proj hNW
  obtain ⟨hSW0, hSW1, hSW2, hSW3⟩ := mk_vec4_proj hSW
  obtain ⟨hSE0, hSE1, hSE2, hSE3⟩ := mk_vec4_proj hSE
  have hpiDiv : ∀ x y, q2Eval cp x y / (Z.vertex i j 0 * soundSpeed2D γ (Z.vertex i j)) =
      q2Eval cpi x y := fun x y ↦ by
    change q2Eval cp x y / Zstar = q2Eval cpi x y
    simp only [cpi, q2Eval_smul]; ring
  have hV0 : Z.vertex i j 0 = crho 0 0 := by
    have h := hNE0 0 0
    simpa [localPrimNodes_zero_zero, nodeRef_zero, q2Eval_def, Fin.sum_univ_three] using h
  have hV3 : Z.vertex i j 3 = cp 0 0 := by
    have h := hNE3 0 0
    simpa [localPrimNodes_zero_zero, nodeRef_zero, q2Eval_def, Fin.sum_univ_three] using h
  rw [gridVertexAcoustic_def, vertexAcousticUpdate_def]
  dsimp only
  simp only [hNE0, hNE1, hNE2, hNE3, hNW0, hNW1, hNW2, hNW3, hSW0, hSW1, hSW2, hSW3,
    hSE0, hSE1, hSE2, hSE3]
  simp_rw [hpiDiv]
  simp_rw [quadrantNodalToCoeffs_q2Eval hh]
  rw [div_mul_cancel₀ _ hh]
  obtain ⟨hpi, hu, hv⟩ := quadVertexAcoustic_global_q2Eval cu cv cpi cStar τ
  have hp00 : (q2Eval cp ((1 + nodeRef 0) * (h / 2)) ((1 + nodeRef 0) * (h / 2)) +
      q2Eval cp ((-1 + nodeRef 2) * (h / 2)) ((1 + nodeRef 0) * (h / 2)) +
      q2Eval cp ((-1 + nodeRef 2) * (h / 2)) ((-1 + nodeRef 2) * (h / 2)) +
      q2Eval cp ((1 + nodeRef 0) * (h / 2)) ((-1 + nodeRef 2) * (h / 2))) / 4 =
      Z.vertex i j 3 := by
    simp only [nodeRef_zero, nodeRef_two, q2Eval_def, Fin.sum_univ_three, Fin.val_zero,
      Fin.val_one, Fin.val_two]
    rw [hV3]; ring
  have hr00 : (q2Eval crho ((1 + nodeRef 0) * (h / 2)) ((1 + nodeRef 0) * (h / 2)) +
      q2Eval crho ((-1 + nodeRef 2) * (h / 2)) ((1 + nodeRef 0) * (h / 2)) +
      q2Eval crho ((-1 + nodeRef 2) * (h / 2)) ((-1 + nodeRef 2) * (h / 2)) +
      q2Eval crho ((1 + nodeRef 0) * (h / 2)) ((-1 + nodeRef 2) * (h / 2))) / 4 =
      Z.vertex i j 0 := by
    simp only [nodeRef_zero, nodeRef_two, q2Eval_def, Fin.sum_univ_three, Fin.val_zero,
      Fin.val_one, Fin.val_two]
    rw [hV0]; ring
  dsimp only [Wstar, cStar, Zstar, pAc] at hpi hu hv ⊢
  rw [hp00, hr00, hpi, hu, hv]

/-- **Exact agreement of `vertexAcousticUpdate` with `vertEdgeAcoustic{U,V,P,Rho}` on
$y$-independent local nodal arrays**: whenever all four quadrant nodal arrays depend only on the
$x$-index (`WR a _ = wR a` on NE/SE, `WL a _ = wL a` on NW/SW) with shared vertical interface
`wR 0 = wL 2`, the four-quadrant vertex update coincides identically with the two-half-plane
vertical-edge update. -/
theorem vertexAcousticUpdate_eq_vertEdge_y_indep {ρStar cStar h ν : ℝ} (hh : h ≠ 0)
    (hZ : ρStar * cStar ≠ 0) (wL wR : Fin 3 → (Fin 4 → ℝ)) (hC0 : wR 0 = wL 2) :
    let Zstar := ρStar * cStar
    let pAc := vertEdgeAcousticP ν Zstar (fun a _ ↦ wR a 1) (fun a _ ↦ wR a 2)
      (fun a _ ↦ wR a 3) (fun a _ ↦ wL a 1) (fun a _ ↦ wL a 2) (fun a _ ↦ wL a 3)
    vertexAcousticUpdate ρStar cStar h ν
        (fun a _ ↦ wR a) (fun a _ ↦ wL a) (fun a _ ↦ wL a) (fun a _ ↦ wR a) =
      ![vertEdgeAcousticRho (wR 0 0) (wR 0 3) cStar pAc,
        vertEdgeAcousticU ν Zstar (fun a _ ↦ wR a 1) (fun a _ ↦ wR a 2) (fun a _ ↦ wR a 3)
          (fun a _ ↦ wL a 1) (fun a _ ↦ wL a 2) (fun a _ ↦ wL a 3),
        vertEdgeAcousticV ν Zstar (fun a _ ↦ wR a 1) (fun a _ ↦ wR a 2) (fun a _ ↦ wR a 3)
          (fun a _ ↦ wL a 1) (fun a _ ↦ wL a 2) (fun a _ ↦ wL a 3), pAc] := by
  intro Zstar pAc
  have ⟨hρ, hc⟩ := mul_ne_zero_iff.mp hZ
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hC0_0 : wR 0 0 = wL 2 0 := congr_fun hC0 0
  have hC0_1 : wR 0 1 = wL 2 1 := congr_fun hC0 1
  have hC0_2 : wR 0 2 = wL 2 2 := congr_fun hC0 2
  have hC0_3 : wR 0 3 = wL 2 3 := congr_fun hC0 3
  have hρV : (wR 0 0 + wL 2 0 + wL 2 0 + wR 0 0) / 4 = wR 0 0 := by rw [hC0_0]; ring
  have hpV : (wR 0 3 + wL 2 3 + wL 2 3 + wR 0 3) / 4 = wR 0 3 := by rw [hC0_3]; ring
  rw [vertexAcousticUpdate_def]; dsimp only
  rw [hρV, hpV]
  have hPiEq : (ρStar * cStar) * quadVertexAcousticPi
      (quadrantNodalToCoeffs h 1 1 (fun a _ ↦ wR a 1))
      (quadrantNodalToCoeffs h (-1) 1 (fun a _ ↦ wL a 1))
      (quadrantNodalToCoeffs h (-1) (-1) (fun a _ ↦ wL a 1))
      (quadrantNodalToCoeffs h 1 (-1) (fun a _ ↦ wR a 1))
      (quadrantNodalToCoeffs h 1 1 (fun a _ ↦ wR a 2))
      (quadrantNodalToCoeffs h (-1) 1 (fun a _ ↦ wL a 2))
      (quadrantNodalToCoeffs h (-1) (-1) (fun a _ ↦ wL a 2))
      (quadrantNodalToCoeffs h 1 (-1) (fun a _ ↦ wR a 2))
      (quadrantNodalToCoeffs h 1 1 (fun a _ ↦ wR a 3 / (ρStar * cStar)))
      (quadrantNodalToCoeffs h (-1) 1 (fun a _ ↦ wL a 3 / (ρStar * cStar)))
      (quadrantNodalToCoeffs h (-1) (-1) (fun a _ ↦ wL a 3 / (ρStar * cStar)))
      (quadrantNodalToCoeffs h 1 (-1) (fun a _ ↦ wR a 3 / (ρStar * cStar))) (ν * h) = pAc := by
    dsimp only [pAc, Zstar]
    rw [vertEdgeAcousticP_def, vertEdgePR_def, vertEdgePL_def, quadVertexAcousticPi]
    simp only [quadrantNodalToCoeffs_y_indep_right hh, quadrantNodalToCoeffs_y_indep_left hh,
      q2Dx_yIndepCoeffs, q2Dy_yIndepCoeffs, add_zero_yIndepCoeffs]
    simp_rw [deriv_poissonWedgeMean_ne_q2Eval, deriv_poissonWedgeMean_nw_q2Eval,
      deriv_poissonWedgeMean_sw_q2Eval, deriv_poissonWedgeMean_se_q2Eval,
      rayPoissonTrace_q2_zero_y, rayPoissonTrace_q2_zero_neg_y,
      rayPoissonTrace_q2_x_zero, rayPoissonTrace_q2_neg_x_zero]
    simp only [stencilPair_def, poissonWedgeMean_ne_q2Eval, poissonWedgeMean_nw_q2Eval,
      poissonWedgeMean_sw_q2Eval, poissonWedgeMean_se_q2Eval, yIndepCoeffs,
      stencilARup_def, stencilARvp_def, stencilARpp_def, stencilALup_def, stencilALvp_def,
      stencilALpp_def, Fin.sum_univ_three]
    rw [hC0_1, hC0_2, hC0_3]
    field_simp [hh, hρ, hc, hpi]; ring
  have hUEq : quadVertexAcousticU
      (quadrantNodalToCoeffs h 1 1 (fun a _ ↦ wR a 1))
      (quadrantNodalToCoeffs h (-1) 1 (fun a _ ↦ wL a 1))
      (quadrantNodalToCoeffs h (-1) (-1) (fun a _ ↦ wL a 1))
      (quadrantNodalToCoeffs h 1 (-1) (fun a _ ↦ wR a 1))
      (quadrantNodalToCoeffs h 1 1 (fun a _ ↦ wR a 2))
      (quadrantNodalToCoeffs h (-1) 1 (fun a _ ↦ wL a 2))
      (quadrantNodalToCoeffs h (-1) (-1) (fun a _ ↦ wL a 2))
      (quadrantNodalToCoeffs h 1 (-1) (fun a _ ↦ wR a 2))
      (quadrantNodalToCoeffs h 1 1 (fun a _ ↦ wR a 3 / (ρStar * cStar)))
      (quadrantNodalToCoeffs h (-1) 1 (fun a _ ↦ wL a 3 / (ρStar * cStar)))
      (quadrantNodalToCoeffs h (-1) (-1) (fun a _ ↦ wL a 3 / (ρStar * cStar)))
      (quadrantNodalToCoeffs h 1 (-1) (fun a _ ↦ wR a 3 / (ρStar * cStar))) (ν * h) =
      vertEdgeAcousticU ν Zstar (fun a _ ↦ wR a 1) (fun a _ ↦ wR a 2) (fun a _ ↦ wR a 3)
        (fun a _ ↦ wL a 1) (fun a _ ↦ wL a 2) (fun a _ ↦ wL a 3) := by
    dsimp only [Zstar]
    rw [vertEdgeAcousticU_def, vertEdgeUR_def, vertEdgeUL_def, quadVertexAcousticU]
    simp only [quadrantNodalToCoeffs_y_indep_right hh, quadrantNodalToCoeffs_y_indep_left hh,
      q2Dx_yIndepCoeffs, q2Dy_yIndepCoeffs, add_zero_yIndepCoeffs, q2Eval_yIndepCoeffs_origin]
    simp_rw [integral_poissonWedgeMean_ne_q2Eval, integral_poissonWedgeMean_nw_q2Eval,
      integral_poissonWedgeMean_sw_q2Eval, integral_poissonWedgeMean_se_q2Eval,
      rayPoissonTrace_q2_zero_y, rayPoissonTrace_q2_zero_neg_y,
      rayPoissonTimeIntTrace_q2_zero_y, rayPoissonTimeIntTrace_q2_zero_neg_y]
    simp only [stencilPair_def, poissonWedgeMean_ne_q2Eval, poissonWedgeMean_nw_q2Eval,
      poissonWedgeMean_sw_q2Eval, poissonWedgeMean_se_q2Eval, yIndepCoeffs,
      stencilARuu_def, stencilARuv_def, stencilARup_def, stencilALuu_def, stencilALuv_def,
      stencilALup_def, Fin.sum_univ_three]
    rw [hC0_1, hC0_2, hC0_3]
    field_simp [hh, hρ, hc, hpi]; ring
  have hVEq : quadVertexAcousticV
      (quadrantNodalToCoeffs h 1 1 (fun a _ ↦ wR a 1))
      (quadrantNodalToCoeffs h (-1) 1 (fun a _ ↦ wL a 1))
      (quadrantNodalToCoeffs h (-1) (-1) (fun a _ ↦ wL a 1))
      (quadrantNodalToCoeffs h 1 (-1) (fun a _ ↦ wR a 1))
      (quadrantNodalToCoeffs h 1 1 (fun a _ ↦ wR a 2))
      (quadrantNodalToCoeffs h (-1) 1 (fun a _ ↦ wL a 2))
      (quadrantNodalToCoeffs h (-1) (-1) (fun a _ ↦ wL a 2))
      (quadrantNodalToCoeffs h 1 (-1) (fun a _ ↦ wR a 2))
      (quadrantNodalToCoeffs h 1 1 (fun a _ ↦ wR a 3 / (ρStar * cStar)))
      (quadrantNodalToCoeffs h (-1) 1 (fun a _ ↦ wL a 3 / (ρStar * cStar)))
      (quadrantNodalToCoeffs h (-1) (-1) (fun a _ ↦ wL a 3 / (ρStar * cStar)))
      (quadrantNodalToCoeffs h 1 (-1) (fun a _ ↦ wR a 3 / (ρStar * cStar))) (ν * h) =
      vertEdgeAcousticV ν Zstar (fun a _ ↦ wR a 1) (fun a _ ↦ wR a 2) (fun a _ ↦ wR a 3)
        (fun a _ ↦ wL a 1) (fun a _ ↦ wL a 2) (fun a _ ↦ wL a 3) := by
    dsimp only [Zstar]
    rw [vertEdgeAcousticV_def, vertEdgeVR_def, vertEdgeVL_def, quadVertexAcousticV]
    simp only [quadrantNodalToCoeffs_y_indep_right hh, quadrantNodalToCoeffs_y_indep_left hh,
      q2Dx_yIndepCoeffs, q2Dy_yIndepCoeffs, add_zero_yIndepCoeffs, q2Eval_yIndepCoeffs_origin]
    simp_rw [integral_poissonWedgeMean_ne_q2Eval, integral_poissonWedgeMean_nw_q2Eval,
      integral_poissonWedgeMean_sw_q2Eval, integral_poissonWedgeMean_se_q2Eval,
      rayPoissonTrace_q2_x_zero, rayPoissonTrace_q2_neg_x_zero,
      rayPoissonTimeIntTrace_q2_x_zero, rayPoissonTimeIntTrace_q2_neg_x_zero]
    simp only [stencilPair_def, poissonWedgeMean_ne_q2Eval, poissonWedgeMean_nw_q2Eval,
      poissonWedgeMean_sw_q2Eval, poissonWedgeMean_se_q2Eval, yIndepCoeffs, Pi.zero_apply,
      stencilARuv_def, stencilARvv_def, stencilARvp_def, stencilALuv_def, stencilALvv_def,
      stencilALvp_def, Fin.sum_univ_three]
    rw [hC0_1, hC0_2, hC0_3]
    field_simp [hh, hρ, hc, hpi]; ring
  rw [hPiEq, hUEq, hVEq, vertEdgeAcousticRho_def]

end QuadVertexAcoustic

end Papers.arxiv_2605_12915

end
