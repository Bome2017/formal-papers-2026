module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "Separable surfaces that are
   critical points of the Dirichlet energy", arXiv:2605.13033, https://arxiv.org/abs/2605.13033.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Papers.arxiv_2605_13033.Definitions

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Comparison
import TauCeti.Analysis.PDE.PoissonIntegral.Ball

/-!
# Planar Reflections and Odd Schwarz Reflection for Harmonic Graphs

Planar coordinate and line reflections, orthonormal line frames, horizontal `180°` rotations and
vertical plane reflections in `ℝ³`, and the odd Schwarz reflection principle for harmonic functions
across horizontal lines, formalized under standard Lean axioms from Section 5 of Rafael López,
*"Separable surfaces that are critical points of the Dirichlet energy"* (`arXiv:2605.13033`).

## Main declarations

* Planar reflections and isometric line frames: `reflectX`, `reflectXLinear`, `reflectXAffine`,
  `reflectY`, `reflectYLinear`, `reflectYAffine`, `lineNormal`, `reflectLine`,
  `reflectLineLinear`, `reflectLineAffine`, `lineFrameLinear`, `lineFrameAffine`,
  `rot180HorizLine`, `reflectVertPlane`.
* Odd Schwarz reflection (`180°` rotation about a horizontal line): `oddExtendX`, `oddExtendY`,
  `oddExtendLine`, `continuousOn_oddExtendX`, `harmonicOnNhd_oddExtendX`,
  `harmonicOnNhd_oddExtendY`, `harmonicOnNhd_oddExtend_line`,
  `satisfiesDirichletPDE_zero_oddExtend_line`, `graph_oddExtendLine_rot180_invariant`.
* Non-degenerate witness: `exists_nondegenerate_odd_reflection_witness`.

## Source correspondence

* `separable-harmonic-for-arxiv.tex`, Section 5 ("Explicit examples
  of separable surfaces"), item (1), lines 478–480.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_13033

open InnerProductSpace MeasureTheory Metric Set Filter Topology
open scoped ContDiff Laplacian RealInnerProductSpace

/-! ### Part 1: Planar reflections and isometric line frames -/

section PlanarReflections

/-- Reflection of `(x, y) ∈ ℝ²` across the vertical line `x = a`. -/
def reflectX (a : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  pt (2 * a - p 0) (p 1)

theorem reflectX_def (a : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    reflectX a p = pt (2 * a - p 0) (p 1) := by rfl

@[simp, grind =] theorem reflectX_zero (a : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    reflectX a p 0 = 2 * a - p 0 := by simp [reflectX]

@[simp, grind =] theorem reflectX_one (a : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    reflectX a p 1 = p 1 := by simp [reflectX]

@[simp] theorem reflectX_reflectX (a : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    reflectX a (reflectX a p) = p := by ext i; fin_cases i <;> simp

theorem reflectX_eq_self_iff (a : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    reflectX a p = p ↔ p 0 = a := by
  refine ⟨fun h ↦ ?_, fun h ↦ by ext i; fin_cases i <;> simp [h]; ring⟩
  have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) h; simp only [reflectX_zero] at h0
  linarith

/-- Linear reflection `(x, y) ↦ (-x, y)` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def reflectXLinear : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := pt (-p 0) (p 1)
  invFun p := pt (-p 0) (p 1)
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp
  map_add' p q := by ext i; fin_cases i <;> simp [neg_add_rev]; ring
  map_smul' c p := by ext i; fin_cases i <;> simp
  norm_map' p := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]; simp)

@[simp] theorem reflectXLinear_apply (p : EuclideanSpace ℝ (Fin 2)) :
    reflectXLinear p = pt (-p 0) (p 1) := by rfl

/-- `reflectX a` as an affine isometry equivalence of `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def reflectXAffine (a : ℝ) : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  reflectXLinear.toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 2)) (pt (2 * a) 0))

@[simp] theorem reflectXAffine_apply (a : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    reflectXAffine a p = reflectX a p := by
  rw [reflectXAffine, AffineIsometryEquiv.coe_trans, Function.comp_apply,
    AffineIsometryEquiv.coe_constVAdd, LinearIsometryEquiv.coe_toAffineIsometryEquiv,
    reflectXLinear_apply]
  ext i; fin_cases i <;> simp [vadd_eq_add, sub_eq_add_neg]

@[simp] theorem reflectXAffine_symm (a : ℝ) : (reflectXAffine a).symm = reflectXAffine a := by
  ext p : 1; rw [AffineIsometryEquiv.symm_apply_eq]; simp

/-- Reflection of `(x, y) ∈ ℝ²` across the horizontal line `y = b`. -/
def reflectY (b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  pt (p 0) (2 * b - p 1)

theorem reflectY_def (b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    reflectY b p = pt (p 0) (2 * b - p 1) := by rfl

@[simp, grind =] theorem reflectY_zero (b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    reflectY b p 0 = p 0 := by simp [reflectY]

@[simp, grind =] theorem reflectY_one (b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    reflectY b p 1 = 2 * b - p 1 := by simp [reflectY]

@[simp] theorem reflectY_reflectY (b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    reflectY b (reflectY b p) = p := by ext i; fin_cases i <;> simp

theorem reflectY_eq_self_iff (b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    reflectY b p = p ↔ p 1 = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ by ext i; fin_cases i <;> simp [h]; ring⟩
  have h1 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) h; simp only [reflectY_one] at h1
  linarith

/-- Linear reflection `(x, y) ↦ (x, -y)` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def reflectYLinear : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := pt (p 0) (-p 1)
  invFun p := pt (p 0) (-p 1)
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp
  map_add' p q := by ext i; fin_cases i <;> simp [neg_add_rev]; ring
  map_smul' c p := by ext i; fin_cases i <;> simp
  norm_map' p := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]; simp)

@[simp] theorem reflectYLinear_apply (p : EuclideanSpace ℝ (Fin 2)) :
    reflectYLinear p = pt (p 0) (-p 1) := by rfl

/-- `reflectY b` as an affine isometry equivalence of `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def reflectYAffine (b : ℝ) : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  reflectYLinear.toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 2)) (pt 0 (2 * b)))

@[simp] theorem reflectYAffine_apply (b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    reflectYAffine b p = reflectY b p := by
  rw [reflectYAffine, AffineIsometryEquiv.coe_trans, Function.comp_apply,
    AffineIsometryEquiv.coe_constVAdd, LinearIsometryEquiv.coe_toAffineIsometryEquiv,
    reflectYLinear_apply]
  ext i; fin_cases i <;> simp [vadd_eq_add, sub_eq_add_neg]

@[simp] theorem reflectYAffine_symm (b : ℝ) : (reflectYAffine b).symm = reflectYAffine b := by
  ext p : 1; rw [AffineIsometryEquiv.symm_apply_eq]; simp

/-- Canonical norm-preserving normal `(dir₁, -dir₀)` to `dir` in `ℝ²`. -/
def lineNormal (dir : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := pt (dir 1) (-dir 0)

theorem lineNormal_def (dir : EuclideanSpace ℝ (Fin 2)) :
    lineNormal dir = pt (dir 1) (-dir 0) := by rfl

@[simp, grind =] theorem lineNormal_zero (dir : EuclideanSpace ℝ (Fin 2)) :
    lineNormal dir 0 = dir 1 := by simp [lineNormal]

@[simp, grind =] theorem lineNormal_one (dir : EuclideanSpace ℝ (Fin 2)) :
    lineNormal dir 1 = -dir 0 := by simp [lineNormal]

@[simp] theorem inner_lineNormal_self (dir : EuclideanSpace ℝ (Fin 2)) :
    ⟪lineNormal dir, dir⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp; ring

@[simp] theorem norm_lineNormal (dir : EuclideanSpace ℝ (Fin 2)) : ‖lineNormal dir‖ = ‖dir‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]; simp; ring)

@[simp] theorem lineNormal_pt_zero_one : lineNormal (pt 0 1) = pt 1 0 := by
  ext i; fin_cases i <;> simp

@[simp] theorem lineNormal_pt_neg_one_zero : lineNormal (pt (-1) 0) = pt 0 1 := by
  ext i; fin_cases i <;> simp

private lemma norm_pt_zero_one : ‖pt (0 : ℝ) 1‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    (by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp)

private lemma norm_pt_neg_one_zero : ‖pt (-1 : ℝ) 0‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    (by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp)

private lemma inner_sub_pt_zero_one (a : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ⟪p - pt a 0, lineNormal (pt 0 1)⟫_ℝ = p 0 - a := by
  rw [lineNormal_pt_zero_one, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp

private lemma inner_sub_pt_neg_one_zero (b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ⟪p - pt 0 b, lineNormal (pt (-1) 0)⟫_ℝ = p 1 - b := by
  rw [lineNormal_pt_neg_one_zero, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two]; simp

/-- Reflection across the affine line `{p₀ + t • dir | t : ℝ}` (for unit `dir`). -/
def reflectLine (p₀ dir p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  2 • p₀ + (2 * ⟪p - p₀, dir⟫_ℝ) • dir - p

theorem reflectLine_def (p₀ dir p : EuclideanSpace ℝ (Fin 2)) :
    reflectLine p₀ dir p = 2 • p₀ + (2 * ⟪p - p₀, dir⟫_ℝ) • dir - p := by rfl

private lemma inner_lineNormal_sq_add_inner_dir_sq (dir v : EuclideanSpace ℝ (Fin 2))
    (hdir : ‖dir‖ = 1) : v = ⟪v, lineNormal dir⟫_ℝ • lineNormal dir + ⟪v, dir⟫_ℝ • dir := by
  have hsq : dir 0 ^ 2 + dir 1 ^ 2 = 1 := by
    have h := congrArg (fun t : ℝ ↦ t ^ 2) hdir
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h; simpa using h
  have h0 : v 0 = (⟪v, lineNormal dir⟫_ℝ • lineNormal dir + ⟪v, dir⟫_ℝ • dir) 0 := by
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [star_trivial, lineNormal_zero, lineNormal_one]
    calc v 0 = v 0 * (dir 0 ^ 2 + dir 1 ^ 2) := by rw [hsq, mul_one]
      _ = _ := by ring
  have h1 : v 1 = (⟪v, lineNormal dir⟫_ℝ • lineNormal dir + ⟪v, dir⟫_ℝ • dir) 1 := by
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [star_trivial, lineNormal_zero, lineNormal_one]
    calc v 1 = v 1 * (dir 0 ^ 2 + dir 1 ^ 2) := by rw [hsq, mul_one]
      _ = _ := by ring
  ext i; fin_cases i
  · exact h0
  · exact h1

theorem reflectLine_eq_sub_normal {p₀ dir : EuclideanSpace ℝ (Fin 2)} (hdir : ‖dir‖ = 1)
    (p : EuclideanSpace ℝ (Fin 2)) :
    reflectLine p₀ dir p = p - (2 * ⟪p - p₀, lineNormal dir⟫_ℝ) • lineNormal dir := by
  have hdec := inner_lineNormal_sq_add_inner_dir_sq dir (p - p₀) hdir
  ext i; have hi := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q i) hdec
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi
  simp only [reflectLine, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, nsmul_eq_mul,
    smul_eq_mul, Nat.cast_ofNat]; linarith

theorem reflectLine_reflectLine {p₀ dir : EuclideanSpace ℝ (Fin 2)} (hdir : ‖dir‖ = 1)
    (p : EuclideanSpace ℝ (Fin 2)) : reflectLine p₀ dir (reflectLine p₀ dir p) = p := by
  have hnorm : ⟪lineNormal dir, lineNormal dir⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_lineNormal, hdir, one_pow]
  rw [reflectLine_eq_sub_normal hdir, reflectLine_eq_sub_normal hdir]
  have hsub : (p - (2 * ⟪p - p₀, lineNormal dir⟫_ℝ) • lineNormal dir) - p₀ =
      (p - p₀) - (2 * ⟪p - p₀, lineNormal dir⟫_ℝ) • lineNormal dir := by abel
  rw [hsub, inner_sub_left (p - p₀), real_inner_smul_left, hnorm, mul_one]
  ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem reflectLine_eq_self_iff {p₀ dir : EuclideanSpace ℝ (Fin 2)} (hdir : ‖dir‖ = 1)
    (p : EuclideanSpace ℝ (Fin 2)) : reflectLine p₀ dir p = p ↔ ⟪p - p₀, lineNormal dir⟫_ℝ = 0 := by
  have hne : lineNormal dir ≠ 0 := fun h ↦ by
    have hn := norm_lineNormal dir; rw [h, norm_zero, hdir] at hn; norm_num at hn
  rw [reflectLine_eq_sub_normal hdir, sub_eq_self, smul_eq_zero, mul_eq_zero]; simp [hne]

@[simp] theorem reflectLine_pt_zero_one (a : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    reflectLine (pt a 0) (pt 0 1) p = reflectX a p := by
  rw [reflectLine_eq_sub_normal norm_pt_zero_one, inner_sub_pt_zero_one, lineNormal_pt_zero_one]
  ext i; fin_cases i
  · simp; ring
  · simp

@[simp] theorem reflectLine_pt_neg_one_zero (b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    reflectLine (pt 0 b) (pt (-1) 0) p = reflectY b p := by
  rw [reflectLine_eq_sub_normal norm_pt_neg_one_zero, inner_sub_pt_neg_one_zero,
    lineNormal_pt_neg_one_zero]
  ext i; fin_cases i
  · simp
  · simp; ring

/-- Linear reflection across `ℝ ∙ dir` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def reflectLineLinear (dir : EuclideanSpace ℝ (Fin 2)) (hdir : ‖dir‖ = 1) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := (2 * ⟪v, dir⟫_ℝ) • dir - v
  invFun v := (2 * ⟪v, dir⟫_ℝ) • dir - v
  left_inv v := by
    have hsq : ⟪dir, dir⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hdir, one_pow]
    dsimp only; rw [inner_sub_left, real_inner_smul_left, hsq, mul_one]
    ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  right_inv v := by
    have hsq : ⟪dir, dir⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hdir, one_pow]
    dsimp only; rw [inner_sub_left, real_inner_smul_left, hsq, mul_one]
    ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  map_add' u v := by rw [inner_add_left, mul_add, add_smul]; abel
  map_smul' c u := by
    rw [real_inner_smul_left, smul_sub, smul_smul]; congr 2; simp [RingHom.id_apply]; ring
  norm_map' v := by
    change ‖(2 * ⟪v, dir⟫_ℝ) • dir - v‖ = ‖v‖
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hsq : ‖dir‖ ^ 2 = 1 := by rw [hdir, one_pow]
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hsq, mul_one,
      real_inner_smul_left, real_inner_comm dir v]; ring

@[simp] theorem reflectLineLinear_apply (dir : EuclideanSpace ℝ (Fin 2)) (hdir : ‖dir‖ = 1)
    (v : EuclideanSpace ℝ (Fin 2)) :
    reflectLineLinear dir hdir v = (2 * ⟪v, dir⟫_ℝ) • dir - v := by rfl

/-- Reflection across `{p₀ + t • dir | t : ℝ}` as an affine isometry equivalence. -/
@[expose] def reflectLineAffine (p₀ dir : EuclideanSpace ℝ (Fin 2)) (hdir : ‖dir‖ = 1) :
    EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 2)) (-p₀)).trans
    (reflectLineLinear dir hdir).toAffineIsometryEquiv).trans
    (AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 2)) p₀)

@[simp] theorem reflectLineAffine_apply (p₀ dir : EuclideanSpace ℝ (Fin 2)) (hdir : ‖dir‖ = 1)
    (p : EuclideanSpace ℝ (Fin 2)) : reflectLineAffine p₀ dir hdir p = reflectLine p₀ dir p := by
  rw [reflectLineAffine, AffineIsometryEquiv.coe_trans, Function.comp_apply,
    AffineIsometryEquiv.coe_trans, Function.comp_apply, AffineIsometryEquiv.coe_constVAdd,
    AffineIsometryEquiv.coe_constVAdd, LinearIsometryEquiv.coe_toAffineIsometryEquiv,
    reflectLineLinear_apply]
  dsimp only; rw [vadd_eq_add, vadd_eq_add, add_comm (-p₀) p, ← sub_eq_add_neg]
  ext i; simp only [reflectLine, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat]; ring

@[simp] theorem reflectLineAffine_symm (p₀ dir : EuclideanSpace ℝ (Fin 2)) (hdir : ‖dir‖ = 1) :
    (reflectLineAffine p₀ dir hdir).symm = reflectLineAffine p₀ dir hdir := by
  ext p : 1; rw [AffineIsometryEquiv.symm_apply_eq]; simp [reflectLine_reflectLine hdir]

/-- Orthonormal linear frame sending `(1, 0)` to `lineNormal dir` and `(0, 1)` to `dir`. -/
@[expose] def lineFrameLinear (dir : EuclideanSpace ℝ (Fin 2)) (hdir : ‖dir‖ = 1) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun q := q 0 • lineNormal dir + q 1 • dir
  invFun v := pt ⟪v, lineNormal dir⟫_ℝ ⟪v, dir⟫_ℝ
  left_inv q := by
    have hdn : ⟪dir, lineNormal dir⟫_ℝ = 0 := by rw [real_inner_comm, inner_lineNormal_self]
    ext i; fin_cases i
    · simp [inner_add_left, real_inner_smul_left, hdir, hdn]
    · simp [inner_add_left, real_inner_smul_left, hdir, inner_lineNormal_self]
  right_inv v := by
    dsimp only; simp only [pt_zero, pt_one]
    exact (inner_lineNormal_sq_add_inner_dir_sq dir v hdir).symm
  map_add' p q := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c p := by ext i; fin_cases i <;> simp [RingHom.id_apply] <;> ring
  norm_map' q := by
    change ‖q 0 • lineNormal dir + q 1 • dir‖ = ‖q‖
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
      mul_pow, sq_abs, sq_abs, norm_lineNormal, hdir, one_pow, mul_one, mul_one,
      real_inner_smul_left, real_inner_smul_right, inner_lineNormal_self, mul_zero, mul_zero,
      mul_zero, add_zero, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

@[simp] theorem lineFrameLinear_apply (dir : EuclideanSpace ℝ (Fin 2)) (hdir : ‖dir‖ = 1)
    (q : EuclideanSpace ℝ (Fin 2)) :
    lineFrameLinear dir hdir q = q 0 • lineNormal dir + q 1 • dir := by rfl

/-- Orthonormal affine frame mapping `(0, t)` to `p₀ + t • dir` and `(s, t)` to
`p₀ + s • lineNormal dir + t • dir`. -/
@[expose] def lineFrameAffine (p₀ dir : EuclideanSpace ℝ (Fin 2)) (hdir : ‖dir‖ = 1) :
    EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (lineFrameLinear dir hdir).toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 2)) p₀)

theorem lineFrameAffine_apply (p₀ dir : EuclideanSpace ℝ (Fin 2)) (hdir : ‖dir‖ = 1)
    (q : EuclideanSpace ℝ (Fin 2)) :
    lineFrameAffine p₀ dir hdir q = p₀ + q 0 • lineNormal dir + q 1 • dir := by
  rw [lineFrameAffine, AffineIsometryEquiv.coe_trans, Function.comp_apply,
    AffineIsometryEquiv.coe_constVAdd, LinearIsometryEquiv.coe_toAffineIsometryEquiv,
    lineFrameLinear_apply]; dsimp only; rw [vadd_eq_add]; abel

theorem lineFrameAffine_symm_apply (p₀ dir : EuclideanSpace ℝ (Fin 2)) (hdir : ‖dir‖ = 1)
    (p : EuclideanSpace ℝ (Fin 2)) :
    (lineFrameAffine p₀ dir hdir).symm p = pt ⟪p - p₀, lineNormal dir⟫_ℝ ⟪p - p₀, dir⟫_ℝ := by
  rw [AffineIsometryEquiv.symm_apply_eq, lineFrameAffine_apply, pt_zero, pt_one]
  rw [add_assoc, ← inner_lineNormal_sq_add_inner_dir_sq dir (p - p₀) hdir]; abel

@[simp] theorem lineFrameAffine_pt_zero (p₀ dir : EuclideanSpace ℝ (Fin 2)) (hdir : ‖dir‖ = 1)
    (t : ℝ) : lineFrameAffine p₀ dir hdir (pt 0 t) = p₀ + t • dir := by simp [lineFrameAffine_apply]

@[simp] theorem lineFrameAffine_reflectX (p₀ dir : EuclideanSpace ℝ (Fin 2)) (hdir : ‖dir‖ = 1)
    (q : EuclideanSpace ℝ (Fin 2)) :
    lineFrameAffine p₀ dir hdir (reflectX 0 q) =
      reflectLine p₀ dir (lineFrameAffine p₀ dir hdir q) := by
  have hnn : ⟪lineNormal dir, lineNormal dir⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_lineNormal, hdir, one_pow]
  have hdn : ⟪dir, lineNormal dir⟫_ℝ = 0 := by rw [real_inner_comm, inner_lineNormal_self]
  rw [reflectLine_eq_sub_normal hdir, lineFrameAffine_apply, lineFrameAffine_apply]
  have hsub : (p₀ + q 0 • lineNormal dir + q 1 • dir) - p₀ =
      q 0 • lineNormal dir + q 1 • dir := by abel
  rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left, hnn, hdn, mul_one,
    mul_zero, add_zero]
  simp only [reflectX_zero, mul_zero, zero_sub, reflectX_one, neg_smul]
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
  ring

@[simp] theorem inner_lineFrameAffine_sub (p₀ dir : EuclideanSpace ℝ (Fin 2)) (hdir : ‖dir‖ = 1)
    (q : EuclideanSpace ℝ (Fin 2)) :
    ⟪lineFrameAffine p₀ dir hdir q - p₀, lineNormal dir⟫_ℝ = q 0 := by
  have hnn : ⟪lineNormal dir, lineNormal dir⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_lineNormal, hdir, one_pow]
  have hdn : ⟪dir, lineNormal dir⟫_ℝ = 0 := by rw [real_inner_comm, inner_lineNormal_self]
  rw [lineFrameAffine_apply]
  have hsub : (p₀ + q 0 • lineNormal dir + q 1 • dir) - p₀ =
      q 0 • lineNormal dir + q 1 • dir := by abel
  rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left, hnn, hdn, mul_one,
    mul_zero, add_zero]

/-- `180°` rotation in `ℝ³` about the horizontal line `{(p₀ + t • dir, z₀) | t : ℝ}`. -/
def rot180HorizLine (p₀ dir : EuclideanSpace ℝ (Fin 2)) (z₀ : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let r := reflectLine p₀ dir (pt q.1 q.2.1); (r 0, r 1, 2 * z₀ - q.2.2)

theorem rot180HorizLine_def (p₀ dir : EuclideanSpace ℝ (Fin 2)) (z₀ : ℝ) (q : ℝ × ℝ × ℝ) :
    rot180HorizLine p₀ dir z₀ q =
      let r := reflectLine p₀ dir (pt q.1 q.2.1); (r 0, r 1, 2 * z₀ - q.2.2) := by rfl

/-- Orthogonal reflection in `ℝ³` across the vertical plane containing
`{(p₀ + t • dir, z) | t, z : ℝ}`. -/
def reflectVertPlane (p₀ dir : EuclideanSpace ℝ (Fin 2)) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let r := reflectLine p₀ dir (pt q.1 q.2.1); (r 0, r 1, q.2.2)

theorem reflectVertPlane_def (p₀ dir : EuclideanSpace ℝ (Fin 2)) (q : ℝ × ℝ × ℝ) :
    reflectVertPlane p₀ dir q =
      let r := reflectLine p₀ dir (pt q.1 q.2.1); (r 0, r 1, q.2.2) := by rfl

end PlanarReflections

/-! ### Part 2: Half-plane pasting helpers -/

section Helpers

private lemma continuousOn_union_halfPlanes {β : Type*} [TopologicalSpace β]
    {a : ℝ} {U : Set (EuclideanSpace ℝ (Fin 2))} {w : EuclideanSpace ℝ (Fin 2) → β}
    (h1 : ContinuousOn w (U ∩ {p | a ≤ p 0})) (h2 : ContinuousOn w (U ∩ {p | p 0 ≤ a})) :
    ContinuousOn w U := by
  have hU_eq : U = (U ∩ {p | a ≤ p 0}) ∪ (U ∩ {p | p 0 ≤ a}) := by
    ext p; simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun hp ↦ by rcases le_total a (p 0) with h | h <;> tauto,
      fun h ↦ by rcases h with h | h <;> exact h.1⟩
  have hcl1 : IsClosed {p : EuclideanSpace ℝ (Fin 2) | a ≤ p 0} :=
    isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hcl2 : IsClosed {p : EuclideanSpace ℝ (Fin 2) | p 0 ≤ a} :=
    isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const
  rw [hU_eq]; intro p hp; refine continuousWithinAt_union.2 ⟨?_, ?_⟩
  · by_cases hp1 : a ≤ p 0
    · exact h1 p ⟨by rcases hp with h | h <;> exact h.1, hp1⟩
    · have hnc : p ∉ closure (U ∩ {q : EuclideanSpace ℝ (Fin 2) | a ≤ q 0}) := fun h ↦
        hp1 ((hcl1.closure_subset_iff.2 inter_subset_right) h)
      rw [ContinuousWithinAt, notMem_closure_iff_nhdsWithin_eq_bot.mp hnc]; exact tendsto_bot
  · by_cases hp2 : p 0 ≤ a
    · exact h2 p ⟨by rcases hp with h | h <;> exact h.1, hp2⟩
    · have hnc : p ∉ closure (U ∩ {q : EuclideanSpace ℝ (Fin 2) | q 0 ≤ a}) := fun h ↦
        hp2 ((hcl2.closure_subset_iff.2 inter_subset_right) h)
      rw [ContinuousWithinAt, notMem_closure_iff_nhdsWithin_eq_bot.mp hnc]; exact tendsto_bot

private lemma isOpen_inter_gt (a : ℝ) {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) :
    IsOpen (U ∩ {p | a < p 0}) :=
  hU.inter (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous)

private lemma isOpen_inter_lt (a : ℝ) {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) :
    IsOpen (U ∩ {p | p 0 < a}) :=
  hU.inter (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const)

private lemma interior_closedBall_inter_ge {p : EuclideanSpace ℝ (Fin 2)} {a r : ℝ} (hr : 0 < r) :
    interior (Metric.closedBall p r ∩ {q | a ≤ q 0}) = Metric.ball p r ∩ {q | a < q 0} := by
  apply Set.Subset.antisymm
  · intro q hq; refine ⟨?_, ?_⟩
    · have hq1 := interior_mono Set.inter_subset_left hq
      rwa [interior_closedBall p hr.ne'] at hq1
    · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior q
        (interior_mono Set.inter_subset_right hq)
      let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
      have hs : ‖e₀‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [e₀])
      have hge : a ≤ (q - (δ / 2) • e₀) 0 := interior_subset (hball (by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (by positivity), hs, mul_one]; linarith))
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e₀, PiLp.single_apply,
        ↓reduceIte, mul_one] at hge
      change a < q 0; linarith
  · exact interior_maximal
      (fun q hq ↦ ⟨ball_subset_closedBall hq.1, show a ≤ q 0 from (hq.2 : a < q 0).le⟩)
      (isOpen_inter_gt a Metric.isOpen_ball)

end Helpers

/-! ### Part 3: Odd Schwarz reflection (`180°` rotation about a horizontal line) -/

section OddSchwarzReflection

/-- Odd extension across `x = a` with boundary value `z₀`. -/
def oddExtendX (a z₀ : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if a ≤ p 0 then u p else 2 * z₀ - u (reflectX a p)

theorem oddExtendX_def (a z₀ : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    oddExtendX a z₀ u p = if a ≤ p 0 then u p else 2 * z₀ - u (reflectX a p) := by rfl

@[simp] theorem oddExtendX_of_le (a z₀ : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : a ≤ p 0) : oddExtendX a z₀ u p = u p := by
  simp [oddExtendX, hp]

theorem oddExtendX_of_lt (a z₀ : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p 0 < a) :
    oddExtendX a z₀ u p = 2 * z₀ - u (reflectX a p) := by simp [oddExtendX, not_le.mpr hp]

theorem oddExtendX_reflectX {a z₀ : ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (hbd : p 0 = a → u p = z₀) :
    oddExtendX a z₀ u (reflectX a p) = 2 * z₀ - oddExtendX a z₀ u p := by
  rcases lt_trichotomy a (p 0) with hlt | heq | hgt
  · have h1 : reflectX a p 0 < a := by simp only [reflectX_zero]; linarith
    rw [oddExtendX_of_lt a z₀ u h1, oddExtendX_of_le a z₀ u hlt.le, reflectX_reflectX]
  · rw [(reflectX_eq_self_iff a p).2 heq.symm, oddExtendX_of_le a z₀ u heq.le, hbd heq.symm]; ring
  · have h1 : a ≤ reflectX a p 0 := by simp only [reflectX_zero]; linarith
    rw [oddExtendX_of_le a z₀ u h1, oddExtendX_of_lt a z₀ u hgt]; ring

/-- Odd extension across `y = b` with boundary value `z₀`. -/
def oddExtendY (b z₀ : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if b ≤ p 1 then u p else 2 * z₀ - u (reflectY b p)

theorem oddExtendY_def (b z₀ : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    oddExtendY b z₀ u p = if b ≤ p 1 then u p else 2 * z₀ - u (reflectY b p) := by rfl

@[simp] theorem oddExtendY_of_le (b z₀ : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : b ≤ p 1) : oddExtendY b z₀ u p = u p := by
  simp [oddExtendY, hp]

theorem oddExtendY_of_lt (b z₀ : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p 1 < b) :
    oddExtendY b z₀ u p = 2 * z₀ - u (reflectY b p) := by simp [oddExtendY, not_le.mpr hp]

theorem oddExtendY_reflectY {b z₀ : ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (hbd : p 1 = b → u p = z₀) :
    oddExtendY b z₀ u (reflectY b p) = 2 * z₀ - oddExtendY b z₀ u p := by
  rcases lt_trichotomy b (p 1) with hlt | heq | hgt
  · have h1 : reflectY b p 1 < b := by simp only [reflectY_one]; linarith
    rw [oddExtendY_of_lt b z₀ u h1, oddExtendY_of_le b z₀ u hlt.le, reflectY_reflectY]
  · rw [(reflectY_eq_self_iff b p).2 heq.symm, oddExtendY_of_le b z₀ u heq.le, hbd heq.symm]; ring
  · have h1 : b ≤ reflectY b p 1 := by simp only [reflectY_one]; linarith
    rw [oddExtendY_of_le b z₀ u h1, oddExtendY_of_lt b z₀ u hgt]; ring

/-- Odd extension across `{p₀ + t • dir | t : ℝ}` with boundary value `z₀`. -/
def oddExtendLine (p₀ dir : EuclideanSpace ℝ (Fin 2)) (z₀ : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if 0 ≤ ⟪p - p₀, lineNormal dir⟫_ℝ then u p else 2 * z₀ - u (reflectLine p₀ dir p)

theorem oddExtendLine_def (p₀ dir : EuclideanSpace ℝ (Fin 2)) (z₀ : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    oddExtendLine p₀ dir z₀ u p =
      if 0 ≤ ⟪p - p₀, lineNormal dir⟫_ℝ then u p else 2 * z₀ - u (reflectLine p₀ dir p) := by rfl

@[simp] theorem oddExtendLine_of_nonneg (p₀ dir : EuclideanSpace ℝ (Fin 2)) (z₀ : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : 0 ≤ ⟪p - p₀, lineNormal dir⟫_ℝ) : oddExtendLine p₀ dir z₀ u p = u p := by
  simp [oddExtendLine, hp]

theorem oddExtendLine_of_neg (p₀ dir : EuclideanSpace ℝ (Fin 2)) (z₀ : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : ⟪p - p₀, lineNormal dir⟫_ℝ < 0) :
    oddExtendLine p₀ dir z₀ u p = 2 * z₀ - u (reflectLine p₀ dir p) := by
  simp [oddExtendLine, not_le.mpr hp]

theorem oddExtendLine_reflectLine {p₀ dir : EuclideanSpace ℝ (Fin 2)} (hdir : ‖dir‖ = 1)
    {z₀ : ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hbd : ⟪p - p₀, lineNormal dir⟫_ℝ = 0 → u p = z₀) :
    oddExtendLine p₀ dir z₀ u (reflectLine p₀ dir p) =
      2 * z₀ - oddExtendLine p₀ dir z₀ u p := by
  let E := lineFrameAffine p₀ dir hdir
  obtain ⟨q, rfl⟩ : ∃ q, E q = p := ⟨E.symm p, E.apply_symm_apply p⟩
  have hcomp : ∀ r, oddExtendLine p₀ dir z₀ u (E r) = oddExtendX 0 z₀ (u ∘ E) r := fun r ↦ by
    dsimp only [oddExtendLine, oddExtendX, Function.comp_apply]
    rw [inner_lineFrameAffine_sub, lineFrameAffine_reflectX]
  rw [← lineFrameAffine_reflectX, hcomp, hcomp]
  exact oddExtendX_reflectX fun hq ↦ hbd (by simpa [E] using hq)

@[simp] theorem oddExtendLine_pt_zero_one (a z₀ : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    oddExtendLine (pt a 0) (pt 0 1) z₀ u p = oddExtendX a z₀ u p := by
  simp only [oddExtendLine, inner_sub_pt_zero_one, sub_nonneg, reflectLine_pt_zero_one, oddExtendX]

@[simp] theorem oddExtendLine_pt_neg_one_zero (b z₀ : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    oddExtendLine (pt 0 b) (pt (-1) 0) z₀ u p = oddExtendY b z₀ u p := by
  simp only [oddExtendLine, inner_sub_pt_neg_one_zero, sub_nonneg, reflectLine_pt_neg_one_zero,
    oddExtendY]

/-- Continuity of `oddExtendX a z₀ u` on `U` when `u` is continuous on `U ∩ {a ≤ p 0}` and
equals `z₀` on `U ∩ {p 0 = a}`. -/
theorem continuousOn_oddExtendX {a z₀ : ℝ} {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hUsym : ∀ p ∈ U, reflectX a p ∈ U) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (huc : ContinuousOn u (U ∩ {p | a ≤ p 0})) (hub : ∀ p ∈ U, p 0 = a → u p = z₀) :
    ContinuousOn (oddExtendX a z₀ u) U := by
  have hrx_cont : Continuous (reflectX a) := by
    simpa only [← funext (reflectXAffine_apply a)] using (reflectXAffine a).continuous
  have hcont_left : ContinuousOn (fun p ↦ 2 * z₀ - u (reflectX a p)) (U ∩ {p | p 0 ≤ a}) :=
    continuousOn_const.sub (huc.comp hrx_cont.continuousOn fun p hp ↦ ⟨hUsym p hp.1, by
      have hp2 : p 0 ≤ a := hp.2; simp only [mem_ofPred_eq, reflectX_zero]; linarith⟩)
  have hcont_neg : ContinuousOn (oddExtendX a z₀ u) (U ∩ {p | p 0 ≤ a}) := by
    refine hcont_left.congr fun p hp ↦ ?_
    have hp2 : p 0 ≤ a := hp.2
    rcases hp2.eq_or_lt with heq | hlt
    · dsimp only
      rw [oddExtendX_of_le a z₀ u heq.ge, (reflectX_eq_self_iff a p).2 heq, hub p hp.1 heq]; ring
    · exact oddExtendX_of_lt a z₀ u hlt
  exact continuousOn_union_halfPlanes (huc.congr fun _ hp ↦ oddExtendX_of_le a z₀ u hp.2) hcont_neg

/-- **Odd Schwarz reflection across `x = a`**. -/
theorem harmonicOnNhd_oddExtendX {a z₀ : ℝ} {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hUsym : ∀ p ∈ U, reflectX a p ∈ U) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (huc : ContinuousOn u (U ∩ {p | a ≤ p 0})) (huh : HarmonicOnNhd u (U ∩ {p | a < p 0}))
    (hub : ∀ p ∈ U, p 0 = a → u p = z₀) : HarmonicOnNhd (oddExtendX a z₀ u) U := by
  let w := oddExtendX a z₀ u
  have hw_cont : ContinuousOn w U := continuousOn_oddExtendX hUsym huc hub
  have hw_right : HarmonicOnNhd w (U ∩ {p | a < p 0}) := fun p hp ↦
    (harmonicAt_congr_nhds (eventually_of_mem ((isOpen_inter_gt a hU).mem_nhds hp)
      fun q hq ↦ oddExtendX_of_le a z₀ u hq.2.le)).2 (huh p hp)
  have hw_left : HarmonicOnNhd w (U ∩ {p | p 0 < a}) := fun p hp ↦ by
    have hp2 : p 0 < a := hp.2
    have hrx_gt : a < reflectX a p 0 := by simp only [reflectX_zero]; linarith
    have hcomp_rx : HarmonicAt (fun q ↦ u (reflectX a q)) p := by
      have h0 := (TauCeti.harmonicAt_comp_affineIsometryEquiv_right_iff (reflectXAffine a)).2
        (by simpa [reflectXAffine_apply] using huh (reflectX a p) ⟨hUsym p hp.1, hrx_gt⟩)
      simpa only [Function.comp_def, reflectXAffine_apply] using h0
    exact (harmonicAt_congr_nhds (eventually_of_mem ((isOpen_inter_lt a hU).mem_nhds hp)
      fun q hq ↦ oddExtendX_of_lt a z₀ u hq.2)).2 ((harmonicAt_const (2 * z₀)).sub hcomp_rx)
  intro p hpU
  rcases lt_trichotomy a (p 0) with hgt | heq | hlt
  · exact hw_right p ⟨hpU, hgt⟩
  · obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hpU)
    obtain ⟨v, hv_harm, hv_cont, hv_bdry⟩ :=
      TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
        (hw_cont.mono (sphere_subset_closedBall.trans hrU))
    have hrefl_self : reflectXAffine a p = p := by
      rw [reflectXAffine_apply, reflectX_eq_self_iff]; exact heq.symm
    have hball_maps : ∀ {q}, q ∈ closedBall p r → reflectX a q ∈ closedBall p r := fun {q} hq ↦ by
      rw [mem_closedBall] at hq ⊢
      rw [← reflectXAffine_apply a q, ← hrefl_self, (reflectXAffine a).dist_map]; exact hq
    have hsphere_maps : ∀ {q}, q ∈ sphere p r → reflectX a q ∈ sphere p r := fun {q} hq ↦ by
      rw [mem_sphere] at hq ⊢
      rw [← reflectXAffine_apply a q, ← hrefl_self, (reflectXAffine a).dist_map]; exact hq
    have hrx_cont : Continuous (reflectX a) := by
      simpa only [← funext (reflectXAffine_apply a)] using (reflectXAffine a).continuous
    have hv_sum_eq : Set.EqOn (fun q ↦ v q + v (reflectX a q)) (fun _ ↦ 2 * z₀)
        (closedBall p r) := by
      refine TauCeti.eqOn_of_harmonicOnNhd_of_eqOn_frontier (isCompact_closedBall p r)
        (hv_cont.add (hv_cont.comp hrx_cont.continuousOn fun _ hq ↦ hball_maps hq))
        continuousOn_const ?_ (harmonicOnNhd_const _) ?_
      · rw [interior_closedBall p hr.ne']; intro q hq
        have hq' : reflectXAffine a q ∈ ball p r := by
          rw [mem_ball] at hq ⊢; rw [← hrefl_self, (reflectXAffine a).dist_map]; exact hq
        have hcomp : HarmonicAt (fun z ↦ v (reflectX a z)) q := by
          have h0 := (TauCeti.harmonicAt_comp_affineIsometryEquiv_right_iff (reflectXAffine a)
            (f := v) (x := q)).2 (hv_harm (reflectXAffine a q) hq')
          simpa only [Function.comp_def, reflectXAffine_apply] using h0
        exact (hv_harm q hq).add hcomp
      · intro q hq; rw [frontier_closedBall p hr.ne'] at hq
        rw [hv_bdry hq, hv_bdry (hsphere_maps hq)]
        have hodd := oddExtendX_reflectX (u := u) (a := a) (z₀ := z₀)
          (hub q (hrU (sphere_subset_closedBall hq)))
        change w q + w (reflectX a q) = 2 * z₀
        change w (reflectX a q) = 2 * z₀ - w q at hodd; linarith
    let Kpos : Set (EuclideanSpace ℝ (Fin 2)) := closedBall p r ∩ {q | a ≤ q 0}
    have hKpos_comp : IsCompact Kpos := (isCompact_closedBall p r).inter_right
      (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous)
    have hw_eq_v_pos : Set.EqOn w v Kpos := by
      refine TauCeti.eqOn_of_harmonicOnNhd_of_eqOn_frontier hKpos_comp
        (hw_cont.mono (inter_subset_left.trans hrU)) (hv_cont.mono inter_subset_left) ?_ ?_ ?_
      · rw [interior_closedBall_inter_ge hr]
        exact fun q hq ↦ hw_right q ⟨hrU (ball_subset_closedBall hq.1), hq.2⟩
      · rw [interior_closedBall_inter_ge hr]; exact hv_harm.mono inter_subset_left
      · intro q hq
        have hmem : q ∈ Kpos := hKpos_comp.isClosed.frontier_subset hq
        have hnot_int : q ∉ ball p r ∩ {q | a < q 0} := fun hm ↦
          hq.2 ((interior_closedBall_inter_ge hr).symm ▸ hm)
        have hdist : dist q p ≤ r := hmem.1
        rcases hdist.eq_or_lt with hsph | hball
        · exact (hv_bdry (mem_sphere.mpr hsph)).symm
        · have hqa : q 0 = a := by
            have hnot_gt : ¬ a < q 0 := fun hlt' ↦ hnot_int ⟨hball, hlt'⟩
            have hq2 : a ≤ q 0 := hmem.2; linarith
          have hvq : v q + v (reflectX a q) = 2 * z₀ := hv_sum_eq hmem.1
          rw [(reflectX_eq_self_iff a q).2 hqa] at hvq
          have hwq : w q = z₀ := by
            dsimp only [w]; rw [oddExtendX_of_le a z₀ u hqa.ge, hub q (hrU hmem.1) hqa]
          linarith
    have hev : w =ᶠ[𝓝 p] v := eventually_of_mem (ball_mem_nhds p hr) fun q hq ↦ by
      by_cases hqa : a ≤ q 0
      · exact hw_eq_v_pos ⟨ball_subset_closedBall hq, hqa⟩
      · have hqr : reflectX a q ∈ Kpos := ⟨hball_maps (ball_subset_closedBall hq),
          by simp only [mem_ofPred_eq, reflectX_zero]; linarith⟩
        have hsum : v q + v (reflectX a q) = 2 * z₀ := hv_sum_eq (ball_subset_closedBall hq)
        have hodd := oddExtendX_reflectX (u := u) (a := a) (z₀ := z₀)
          (hub q (hrU (ball_subset_closedBall hq)))
        have hwv := hw_eq_v_pos hqr
        change w q = v q; change w (reflectX a q) = v (reflectX a q) at hwv
        change w (reflectX a q) = 2 * z₀ - w q at hodd; linarith
    exact (harmonicAt_congr_nhds hev).2 (hv_harm p (mem_ball_self hr))
  · exact hw_left p ⟨hpU, hlt⟩

/-- **Odd Schwarz reflection across an arbitrary horizontal line**. -/
theorem harmonicOnNhd_oddExtend_line {p₀ dir : EuclideanSpace ℝ (Fin 2)} (hdir : ‖dir‖ = 1)
    {z₀ : ℝ} {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    (hUsym : ∀ p ∈ U, reflectLine p₀ dir p ∈ U) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (huc : ContinuousOn u (U ∩ {p | 0 ≤ ⟪p - p₀, lineNormal dir⟫_ℝ}))
    (huh : HarmonicOnNhd u (U ∩ {p | 0 < ⟪p - p₀, lineNormal dir⟫_ℝ}))
    (hub : ∀ p ∈ U, ⟪p - p₀, lineNormal dir⟫_ℝ = 0 → u p = z₀) :
    HarmonicOnNhd (oddExtendLine p₀ dir z₀ u) U := by
  let E := lineFrameAffine p₀ dir hdir
  have hcomp : ∀ q, oddExtendLine p₀ dir z₀ u (E q) = oddExtendX 0 z₀ (u ∘ E) q := fun q ↦ by
    dsimp only [oddExtendLine, oddExtendX, Function.comp_apply]
    rw [inner_lineFrameAffine_sub, lineFrameAffine_reflectX]
  rw [← TauCeti.harmonicOnNhd_comp_affineIsometryEquiv_right_iff E]
  have hconv : HarmonicOnNhd (oddExtendX 0 z₀ (u ∘ E)) (E ⁻¹' U) := by
    refine harmonicOnNhd_oddExtendX (E.continuous.isOpen_preimage U hU) (fun q hq ↦ ?_) ?_ ?_ ?_
    · rw [mem_preimage, lineFrameAffine_reflectX]; exact hUsym (E q) hq
    · exact huc.comp E.continuous.continuousOn fun q hq ↦ ⟨hq.1, by simpa [E] using hq.2⟩
    · rw [← TauCeti.harmonicOnNhd_comp_affineIsometryEquiv_right_iff E] at huh
      exact huh.mono fun q hq ↦ ⟨hq.1, by simpa [E] using hq.2⟩
    · exact fun q hq hq0 ↦ hub (E q) hq (by simpa [E] using hq0)
  exact fun q hq ↦ (harmonicAt_congr_nhds (Eventually.of_forall hcomp)).2 (hconv q hq)

/-- **Odd Schwarz reflection across `y = b`**. -/
theorem harmonicOnNhd_oddExtendY {b z₀ : ℝ} {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hUsym : ∀ p ∈ U, reflectY b p ∈ U) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (huc : ContinuousOn u (U ∩ {p | b ≤ p 1})) (huh : HarmonicOnNhd u (U ∩ {p | b < p 1}))
    (hub : ∀ p ∈ U, p 1 = b → u p = z₀) : HarmonicOnNhd (oddExtendY b z₀ u) U := by
  rw [show oddExtendY b z₀ u = oddExtendLine (pt 0 b) (pt (-1) 0) z₀ u from
    funext fun p ↦ (oddExtendLine_pt_neg_one_zero b z₀ u p).symm]
  refine harmonicOnNhd_oddExtend_line norm_pt_neg_one_zero hU
    (fun p hp ↦ by rw [reflectLine_pt_neg_one_zero]; exact hUsym p hp)
    (huc.mono fun p hp ↦ ⟨hp.1, sub_nonneg.mp (by rw [← inner_sub_pt_neg_one_zero]; exact hp.2)⟩)
    (huh.mono fun p hp ↦ ⟨hp.1, sub_pos.mp (by rw [← inner_sub_pt_neg_one_zero]; exact hp.2)⟩)
    fun p hpU hp0 ↦ hub p hpU (sub_eq_zero.mp (by rw [← inner_sub_pt_neg_one_zero]; exact hp0))

theorem satisfiesDirichletPDE_zero_oddExtend_line {p₀ dir : EuclideanSpace ℝ (Fin 2)}
    (hdir : ‖dir‖ = 1) {z₀ : ℝ} {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    (hUsym : ∀ p ∈ U, reflectLine p₀ dir p ∈ U) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (huc : ContinuousOn u (U ∩ {p | 0 ≤ ⟪p - p₀, lineNormal dir⟫_ℝ}))
    (huh : HarmonicOnNhd u (U ∩ {p | 0 < ⟪p - p₀, lineNormal dir⟫_ℝ}))
    (hub : ∀ p ∈ U, ⟪p - p₀, lineNormal dir⟫_ℝ = 0 → u p = z₀) :
    SatisfiesDirichletPDE 0 U (oddExtendLine p₀ dir z₀ u) :=
  (satisfiesDirichletPDE_zero_iff_harmonicOnNhd hU).2
    (harmonicOnNhd_oddExtend_line hdir hU hUsym huc huh hub)

theorem graph_oddExtendLine_rot180_invariant {p₀ dir : EuclideanSpace ℝ (Fin 2)}
    (hdir : ‖dir‖ = 1) {z₀ : ℝ} {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hUsym : ∀ p ∈ U, reflectLine p₀ dir p ∈ U) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hub : ∀ p ∈ U, ⟪p - p₀, lineNormal dir⟫_ℝ = 0 → u p = z₀)
    {x y z : ℝ} (hxy : pt x y ∈ U) :
    (rot180HorizLine p₀ dir z₀ (x, y, z) ∈
        {(x', y', z') : ℝ × ℝ × ℝ |
          pt x' y' ∈ U ∧ z' = oddExtendLine p₀ dir z₀ u (pt x' y')}) ↔
      (pt x y ∈ U ∧ z = oddExtendLine p₀ dir z₀ u (pt x y)) := by
  simp only [rot180HorizLine_def, mem_ofPred_eq, pt_eta]
  constructor
  · rintro ⟨_, hz⟩; refine ⟨hxy, ?_⟩
    have hodd := oddExtendLine_reflectLine hdir (u := u) (z₀ := z₀) (fun h ↦ hub (pt x y) hxy h)
    linarith
  · rintro ⟨_, rfl⟩
    exact ⟨hUsym (pt x y) hxy,
      (oddExtendLine_reflectLine hdir (u := u) (z₀ := z₀) (fun h ↦ hub (pt x y) hxy h)).symm⟩

end OddSchwarzReflection

/-! ### Part 4: Non-degenerate odd reflection witness -/

section Witness

/-- Non-degenerate odd Schwarz reflection witness: `u(x, y) = x` across `x = 0`. -/
theorem exists_nondegenerate_odd_reflection_witness :
    ∃ (u : EuclideanSpace ℝ (Fin 2) → ℝ) (U : Set (EuclideanSpace ℝ (Fin 2))),
      IsOpen U ∧ U.Nonempty ∧ (∀ p ∈ U, reflectX 0 p ∈ U) ∧
      ContinuousOn u (U ∩ {p | 0 ≤ p 0}) ∧ HarmonicOnNhd u (U ∩ {p | 0 < p 0}) ∧
      (∀ p ∈ U, p 0 = 0 → u p = 0) ∧ HarmonicOnNhd (oddExtendX 0 0 u) U := by
  let u : EuclideanSpace ℝ (Fin 2) → ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  have hu_harm : HarmonicOnNhd u univ := by
    rw [← laplacian_eq_zero_iff_harmonicOnNhd isOpen_univ]
    refine ⟨(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff (n := 2) |>.contDiffOn,
      fun p _ ↦ ?_⟩
    have hfd : fderiv ℝ u = fun _ ↦ EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) :=
      funext fun q ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.fderiv
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
      (EuclideanSpace.basisFun (Fin 2) ℝ)]
    dsimp only; rw [Fin.sum_univ_two]
    have h0 : ∀ v : EuclideanSpace ℝ (Fin 2), iteratedFDeriv ℝ 2 u p ![v, v] = 0 := fun v ↦ by
      rw [iteratedFDeriv_two_apply, hfd, (hasFDerivAt_const _ p).fderiv]; simp
    rw [h0, h0, add_zero]
  refine ⟨u, univ, isOpen_univ, ⟨0, mem_univ _⟩, fun _ _ ↦ mem_univ _,
    hu_harm.contDiffOn.continuousOn.mono inter_subset_left,
    hu_harm.mono inter_subset_left, fun p _ hp ↦ hp, ?_⟩
  exact harmonicOnNhd_oddExtendX isOpen_univ (fun _ _ ↦ mem_univ _)
    (hu_harm.contDiffOn.continuousOn.mono inter_subset_left)
    (hu_harm.mono inter_subset_left) (fun p _ hp ↦ hp)

end Witness

end Papers.arxiv_2605_13033

end
