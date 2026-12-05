module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Kalmanovich, Gabriel Nivasch,
   "All-even sets in $\mathbb{R}^2$ and $\mathbb{R}^3$", arXiv:2610.38864 (v1),
   https://arxiv.org/abs/2610.38864. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.AllEven.Defs
public import Papers.arxiv_2610_38864.AllowableSequences.Table2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Planar Sweep Geometry and Flip-Vector Permutation Action

Foundational planar sweep coordinates (`rotX`, `rotY`, `rotEquiv`, `reflectXEquiv`, `critAngle`)
and permutation-action lemmas (`flipIndex`, `applyFlipVector_getElem!`,
`isValidHalfTurnSeq_rotate1`, `isValidHalfTurnSeq_mirrorSeq`, `FlipSeqFwdEquiv`) for Appendix A
of Kalmanovich and Nivasch (*All-even sets in $\mathbb{R}^2$ and $\mathbb{R}^3$*,
`arXiv:2610.38864v1`, `AE_paper_v4.tex`, lines 1154–1222).
-/

public section

namespace Papers.arxiv_2610_38864

open EuclideanGeometry

/-! ### Planar Rotations, Vertical Reflection, and Critical Angles -/

section PlanarSweep

/-- First coordinate of `p ∈ ℝ²` after counterclockwise rotation by angle `θ`. -/
noncomputable def rotX (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  p 0 * Real.cos θ - p 1 * Real.sin θ

/-- Second coordinate of `p ∈ ℝ²` after counterclockwise rotation by angle `θ`. -/
noncomputable def rotY (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  p 0 * Real.sin θ + p 1 * Real.cos θ

/-- Counterclockwise planar rotation by `θ` as a linear isometry equivalence of `ℝ²`. -/
noncomputable def rotEquiv (θ : ℝ) : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![rotX θ p, rotY θ p]
  invFun p := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![rotX (-θ) p, rotY (-θ) p]
  left_inv p := by
    ext i; fin_cases i
    · change (p 0 * Real.cos θ - p 1 * Real.sin θ) * Real.cos (-θ) -
          (p 0 * Real.sin θ + p 1 * Real.cos θ) * Real.sin (-θ) = p 0
      rw [Real.cos_neg, Real.sin_neg]
      calc (p 0 * Real.cos θ - p 1 * Real.sin θ) * Real.cos θ -
            (p 0 * Real.sin θ + p 1 * Real.cos θ) * -Real.sin θ
          = p 0 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
        _ = p 0 := by rw [Real.sin_sq_add_cos_sq, mul_one]
    · change (p 0 * Real.cos θ - p 1 * Real.sin θ) * Real.sin (-θ) +
          (p 0 * Real.sin θ + p 1 * Real.cos θ) * Real.cos (-θ) = p 1
      rw [Real.cos_neg, Real.sin_neg]
      calc (p 0 * Real.cos θ - p 1 * Real.sin θ) * -Real.sin θ +
            (p 0 * Real.sin θ + p 1 * Real.cos θ) * Real.cos θ
          = p 1 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
        _ = p 1 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  right_inv p := by
    ext i; fin_cases i
    · change (p 0 * Real.cos (-θ) - p 1 * Real.sin (-θ)) * Real.cos θ -
          (p 0 * Real.sin (-θ) + p 1 * Real.cos (-θ)) * Real.sin θ = p 0
      rw [Real.cos_neg, Real.sin_neg]
      calc (p 0 * Real.cos θ - p 1 * -Real.sin θ) * Real.cos θ -
            (p 0 * -Real.sin θ + p 1 * Real.cos θ) * Real.sin θ
          = p 0 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
        _ = p 0 := by rw [Real.sin_sq_add_cos_sq, mul_one]
    · change (p 0 * Real.cos (-θ) - p 1 * Real.sin (-θ)) * Real.sin θ +
          (p 0 * Real.sin (-θ) + p 1 * Real.cos (-θ)) * Real.cos θ = p 1
      rw [Real.cos_neg, Real.sin_neg]
      calc (p 0 * Real.cos θ - p 1 * -Real.sin θ) * Real.sin θ +
            (p 0 * -Real.sin θ + p 1 * Real.cos θ) * Real.cos θ
          = p 1 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
        _ = p 1 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  map_add' p q := by
    ext i; fin_cases i
    · change rotX θ (p + q) = rotX θ p + rotX θ q
      simp only [rotX, PiLp.add_apply]; ring
    · change rotY θ (p + q) = rotY θ p + rotY θ q
      simp only [rotY, PiLp.add_apply]; ring
  map_smul' c p := by
    ext i; fin_cases i
    · change rotX θ (c • p) = c * rotX θ p
      simp only [rotX, PiLp.smul_apply, smul_eq_mul]; ring
    · change rotY θ (c • p) = c * rotY θ p
      simp only [rotY, PiLp.smul_apply, smul_eq_mul]; ring
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    change rotX θ p ^ 2 + rotY θ p ^ 2 = p 0 ^ 2 + p 1 ^ 2
    calc rotX θ p ^ 2 + rotY θ p ^ 2
        = (p 0 ^ 2 + p 1 ^ 2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by simp only [rotX, rotY]; ring
      _ = p 0 ^ 2 + p 1 ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- Reflection across the vertical axis `(x, y) ↦ (-x, y)` as a linear isometry equivalence of
`ℝ²`. -/
noncomputable def reflectXEquiv : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-p 0, p 1]
  invFun p := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-p 0, p 1]
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp
  map_add' p q := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c p := by ext i; fin_cases i <;> simp
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [sq]

/-- Formula for `rotX θ p`. -/
theorem rotX_apply (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    rotX θ p = p 0 * Real.cos θ - p 1 * Real.sin θ := by
  rfl

/-- Formula for `rotY θ p`. -/
theorem rotY_apply (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    rotY θ p = p 0 * Real.sin θ + p 1 * Real.cos θ := by
  rfl

/-- First coordinate of `rotEquiv θ p` is `rotX θ p`. -/
@[simp] theorem rotEquiv_apply_zero (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    (rotEquiv θ p) 0 = rotX θ p := by
  simp [rotEquiv]

/-- Second coordinate of `rotEquiv θ p` is `rotY θ p`. -/
@[simp] theorem rotEquiv_apply_one (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    (rotEquiv θ p) 1 = rotY θ p := by
  simp [rotEquiv]

/-- First coordinate of `reflectXEquiv p` is `-p 0`. -/
@[simp] theorem reflectXEquiv_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    (reflectXEquiv p) 0 = -p 0 := by
  simp [reflectXEquiv]

/-- Second coordinate of `reflectXEquiv p` is `p 1`. -/
@[simp] theorem reflectXEquiv_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    (reflectXEquiv p) 1 = p 1 := by
  simp [reflectXEquiv]

/-- `reflectXEquiv` is an involution. -/
@[simp] theorem reflectXEquiv_reflectXEquiv (p : EuclideanSpace ℝ (Fin 2)) :
    reflectXEquiv (reflectXEquiv p) = p := by
  ext i; fin_cases i <;> simp [reflectXEquiv]

/-- Linearity of `rotX θ` under subtraction. -/
theorem rotX_sub (θ : ℝ) (p q : EuclideanSpace ℝ (Fin 2)) :
    rotX θ (q - p) = rotX θ q - rotX θ p := by
  simp only [rotX, PiLp.sub_apply]; ring

/-- Linearity of `rotY θ` under subtraction. -/
theorem rotY_sub (θ : ℝ) (p q : EuclideanSpace ℝ (Fin 2)) :
    rotY θ (q - p) = rotY θ q - rotY θ p := by
  simp only [rotY, PiLp.sub_apply]; ring

/-- Composition of `rotX` with `rotEquiv`. -/
theorem rotX_rotEquiv (θ₁ θ₂ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    rotX θ₂ (rotEquiv θ₁ p) = rotX (θ₁ + θ₂) p := by
  change rotX θ₁ p * Real.cos θ₂ - rotY θ₁ p * Real.sin θ₂ = rotX (θ₁ + θ₂) p
  simp only [rotX, rotY, Real.cos_add, Real.sin_add]; ring

/-- Composition of `rotY` with `rotEquiv`. -/
theorem rotY_rotEquiv (θ₁ θ₂ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    rotY θ₂ (rotEquiv θ₁ p) = rotY (θ₁ + θ₂) p := by
  change rotX θ₁ p * Real.sin θ₂ + rotY θ₁ p * Real.cos θ₂ = rotY (θ₁ + θ₂) p
  simp only [rotX, rotY, Real.cos_add, Real.sin_add]; ring

/-- Half-turn shift `θ + π` negates `rotX`. -/
theorem rotX_add_pi (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    rotX (θ + Real.pi) p = -rotX θ p := by
  simp only [rotX, Real.cos_add_pi, Real.sin_add_pi]; ring

/-- Half-turn shift `θ + π` negates `rotY`. -/
theorem rotY_add_pi (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    rotY (θ + Real.pi) p = -rotY θ p := by
  simp only [rotY, Real.cos_add_pi, Real.sin_add_pi]; ring

/-- Vertical reflection followed by rotation by `π - θ` preserves `rotX θ`. -/
theorem rotX_pi_sub_reflectX (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    rotX (Real.pi - θ) (reflectXEquiv p) = rotX θ p := by
  change (-p 0) * Real.cos (Real.pi - θ) - p 1 * Real.sin (Real.pi - θ) = rotX θ p
  simp only [rotX, Real.cos_pi_sub, Real.sin_pi_sub]; ring

/-- Vertical reflection followed by rotation by `π - θ` negates `rotY θ`. -/
theorem rotY_pi_sub_reflectX (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    rotY (Real.pi - θ) (reflectXEquiv p) = -rotY θ p := by
  change (-p 0) * Real.sin (Real.pi - θ) + p 1 * Real.cos (Real.pi - θ) = -rotY θ p
  simp only [rotY, Real.cos_pi_sub, Real.sin_pi_sub]; ring

/-- Trigonometric relation between `rotX` and `rotY`. -/
theorem sin_mul_rotY_eq (α : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    Real.sin α * rotY α u = u 0 - Real.cos α * rotX α u := by
  calc Real.sin α * rotY α u
      = u 0 * (Real.sin α ^ 2 + Real.cos α ^ 2) - Real.cos α * rotX α u := by
        simp only [rotX, rotY]; ring
    _ = u 0 - Real.cos α * rotX α u := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- Trigonometric cross-rotation identity for `rotX`. -/
theorem sin_sub_rotX_eq (α θ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    Real.sin α * rotX θ u - Real.sin θ * rotX α u = u 0 * Real.sin (α - θ) := by
  simp only [rotX, Real.sin_sub]; ring

/-- Rotation-shift expansion `rotX (δ + α) u`. -/
theorem rotX_add_eq (δ α : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    rotX (δ + α) u = Real.cos δ * rotX α u - Real.sin δ * rotY α u := by
  simp only [rotX, rotY, Real.cos_add, Real.sin_add]; ring

/-- Unique critical angle in `[0, π)` at which a nonzero planar vector `u` rotates onto the
vertical axis (`rotX (critAngle u) u = 0`). -/
noncomputable def critAngle (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if u 0 = 0 then 0 else Real.pi / 2 - Real.arctan (u 1 / u 0)

/-- Definitional formula for `critAngle u`. -/
theorem critAngle_def (u : EuclideanSpace ℝ (Fin 2)) :
    critAngle u = if u 0 = 0 then 0 else Real.pi / 2 - Real.arctan (u 1 / u 0) := by
  rfl

/-- Nonnegativity of `critAngle`. -/
theorem critAngle_nonneg (u : EuclideanSpace ℝ (Fin 2)) : 0 ≤ critAngle u := by
  rw [critAngle_def]
  split_ifs with h0
  · exact le_rfl
  · linarith [Real.arctan_lt_pi_div_two (u 1 / u 0)]

/-- Upper bound `critAngle u < π`. -/
theorem critAngle_lt_pi (u : EuclideanSpace ℝ (Fin 2)) : critAngle u < Real.pi := by
  rw [critAngle_def]
  split_ifs with h0
  · exact Real.pi_pos
  · linarith [Real.neg_pi_div_two_lt_arctan (u 1 / u 0)]

/-- Positivity of `critAngle u` when `u 0 ≠ 0`. -/
theorem critAngle_pos_of_zero_ne {u : EuclideanSpace ℝ (Fin 2)} (hu0 : u 0 ≠ 0) :
    0 < critAngle u := by
  simp only [critAngle_def, hu0, ↓reduceIte]
  linarith [Real.arctan_lt_pi_div_two (u 1 / u 0)]

/-- At `critAngle u`, the rotated `x`-coordinate vanishes. -/
theorem rotX_critAngle (u : EuclideanSpace ℝ (Fin 2)) : rotX (critAngle u) u = 0 := by
  rw [critAngle_def]
  split_ifs with hu0
  · simp [rotX, hu0]
  · simp only [rotX, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
      Real.sin_arctan, Real.cos_arctan]
    have hpos : 0 < Real.sqrt (1 + (u 1 / u 0) ^ 2) := by positivity
    field_simp; ring

/-- Positivity of `rotX θ u` for `0 ≤ θ < critAngle u` when `u 0 > 0`. -/
theorem rotX_pos_of_lt_critAngle {u : EuclideanSpace ℝ (Fin 2)} (hu0 : 0 < u 0)
    {θ : ℝ} (h0 : 0 ≤ θ) (hlt : θ < critAngle u) : 0 < rotX θ u := by
  have hsin_α : 0 < Real.sin (critAngle u) :=
    Real.sin_pos_of_pos_of_lt_pi (critAngle_pos_of_zero_ne (ne_of_gt hu0)) (critAngle_lt_pi u)
  have hsin_d : 0 < Real.sin (critAngle u - θ) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [critAngle_lt_pi u])
  have hid := sin_sub_rotX_eq (critAngle u) θ u
  rw [rotX_critAngle, mul_zero, sub_zero] at hid
  nlinarith

/-- Negativity of `rotX θ u` for `critAngle u < θ < π` when `u 0 > 0`. -/
theorem rotX_neg_of_critAngle_lt {u : EuclideanSpace ℝ (Fin 2)} (hu0 : 0 < u 0)
    {θ : ℝ} (hgt : critAngle u < θ) (hpi : θ < Real.pi) : rotX θ u < 0 := by
  have hsin_α : 0 < Real.sin (critAngle u) :=
    Real.sin_pos_of_pos_of_lt_pi (critAngle_pos_of_zero_ne (ne_of_gt hu0)) (critAngle_lt_pi u)
  have hsin_d : Real.sin (critAngle u - θ) < 0 := by
    rw [← neg_neg (critAngle u - θ), Real.sin_neg, neg_lt_zero]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith)
      (by linarith [critAngle_pos_of_zero_ne (ne_of_gt hu0)])
  have hid := sin_sub_rotX_eq (critAngle u) θ u
  rw [rotX_critAngle, mul_zero, sub_zero] at hid
  nlinarith

/-- Positivity of `rotY (critAngle u) u` when `u 0 > 0`. -/
theorem rotY_pos_of_zero_lt {u : EuclideanSpace ℝ (Fin 2)} (hu0 : 0 < u 0) :
    0 < rotY (critAngle u) u := by
  have hsin_α : 0 < Real.sin (critAngle u) :=
    Real.sin_pos_of_pos_of_lt_pi (critAngle_pos_of_zero_ne (ne_of_gt hu0)) (critAngle_lt_pi u)
  have hy := sin_mul_rotY_eq (critAngle u) u
  rw [rotX_critAngle, mul_zero, sub_zero] at hy
  nlinarith

/-- Characterization of `rotX θ u = 0` on `[0, π)` as `θ = critAngle u`. -/
theorem rotX_eq_zero_iff_eq_critAngle {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0)
    {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ < Real.pi) :
    rotX θ u = 0 ↔ θ = critAngle u := by
  refine ⟨fun hθ ↦ ?_, fun h ↦ h ▸ rotX_critAngle u⟩
  have hid := sin_sub_rotX_eq (critAngle u) θ u
  rw [hθ, rotX_critAngle] at hid
  simp only [mul_zero, sub_zero] at hid
  by_cases hu0 : u 0 = 0
  · have hu1 : u 1 ≠ 0 := fun h1 ↦ hu (by ext i; fin_cases i <;> assumption)
    have hcrit : critAngle u = 0 := by simp [critAngle, hu0]
    rw [hcrit]
    by_contra hne
    have hsin := Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne h0 (Ne.symm hne)) hpi
    simp only [rotX, hu0, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hθ
    exact hθ.elim hu1 (ne_of_gt hsin)
  · have hsin0 : Real.sin (critAngle u - θ) = 0 := (mul_eq_zero.mp hid.symm).resolve_left hu0
    have hgt : -Real.pi < critAngle u - θ := by linarith [critAngle_pos_of_zero_ne hu0]
    have hlt : critAngle u - θ < Real.pi := by linarith [critAngle_lt_pi u]
    by_contra hne
    rcases lt_or_gt_of_ne (sub_ne_zero.mpr (Ne.symm hne)) with hneg | hpos
    · linarith [Real.sin_neg_of_neg_of_neg_pi_lt hneg hgt]
    · linarith [Real.sin_pos_of_pos_of_lt_pi hpos hlt]

/-- Two nonzero planar vectors share `critAngle` iff they are parallel. -/
theorem critAngle_eq_iff_areParallelVec {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    critAngle u = critAngle v ↔ AreParallelVec u v := by
  constructor
  · intro heq
    set α := critAngle u
    have huα : rotX α u = 0 := rotX_critAngle u
    have hvα : rotX α v = 0 := heq ▸ rotX_critAngle v
    by_cases hs : Real.sin α = 0
    · have hc : Real.cos α ≠ 0 := fun hc0 ↦ by
        have h1 := Real.sin_sq_add_cos_sq α; rw [hs, hc0] at h1; norm_num at h1
      have hu0 : u 0 = 0 := by
        simp only [rotX, hs, mul_zero, sub_zero, mul_eq_zero] at huα; exact huα.resolve_right hc
      have hv0 : v 0 = 0 := by
        simp only [rotX, hs, mul_zero, sub_zero, mul_eq_zero] at hvα; exact hvα.resolve_right hc
      have hv1 : v 1 ≠ 0 := fun h1 ↦ hv (by ext i; fin_cases i <;> assumption)
      refine ⟨u 1 / v 1, div_ne_zero (fun h1 ↦ hu (by ext i; fin_cases i <;> assumption)) hv1, ?_⟩
      ext i; fin_cases i
      · simp [hu0, hv0]
      · change u 1 = (u 1 / v 1) * v 1; field_simp
    · have hv0 : v 0 ≠ 0 := fun hv0_eq ↦ by
        simp only [rotX, hv0_eq, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hvα
        exact hvα.elim (fun h1 ↦ hv (by ext i; fin_cases i <;> assumption)) hs
      refine ⟨u 0 / v 0, div_ne_zero (fun h0 ↦ by
        simp only [rotX, h0, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at huα
        exact huα.elim (fun h1 ↦ hu (by ext i; fin_cases i <;> assumption)) hs) hv0, ?_⟩
      ext i; fin_cases i
      · change u 0 = (u 0 / v 0) * v 0; field_simp
      · change u 1 = (u 0 / v 0) * v 1
        simp only [rotX] at huα hvα
        have hcross : u 1 * v 0 = u 0 * v 1 := by
          have h1 : (u 0 * Real.cos α - u 1 * Real.sin α) * v 0 -
              (v 0 * Real.cos α - v 1 * Real.sin α) * u 0 = 0 := by rw [huα, hvα]; ring
          have h3 := (mul_eq_zero.mp (show (u 0 * v 1 - u 1 * v 0) * Real.sin α = 0 by
            linarith)).resolve_right hs
          linarith
        field_simp; linarith
  · rintro ⟨c, hc, rfl⟩
    rw [eq_comm, ← rotX_eq_zero_iff_eq_critAngle hu (critAngle_nonneg v) (critAngle_lt_pi v)]
    simp only [rotX, PiLp.smul_apply, smul_eq_mul]
    calc (c * v 0) * Real.cos (critAngle v) - (c * v 1) * Real.sin (critAngle v)
        = c * rotX (critAngle v) v := by simp only [rotX]; ring
      _ = 0 := by rw [rotX_critAngle, mul_zero]

end PlanarSweep

/-! ### Permutation Action of Flip Vectors and Symmetry Order -/

section PermutationAction

/-- Index involution induced by a flip vector `v` on positions `0, …, n - 1`. -/
@[expose] def flipIndex : FlipVector → ℕ → ℕ
  | [], i => i
  | lr :: rest, i => if lr.1 ≤ i ∧ i ≤ lr.2 then lr.1 + lr.2 - i else flipIndex rest i

/-- `flipIndex v i = i` when `i` lies in no block of `v`. -/
theorem flipIndex_eq_self_of_forall_not_mem {v : FlipVector} {i : ℕ}
    (h : ∀ lr ∈ v, ¬ (lr.1 ≤ i ∧ i ≤ lr.2)) :
    flipIndex v i = i := by
  induction v with
  | nil => rfl
  | cons lr rest ih =>
    have hlr := h lr (by simp)
    simp only [flipIndex, hlr, ↓reduceIte]
    exact ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)

/-- `flipIndex v i = lr.1 + lr.2 - i` when `i` lies in block `lr ∈ v` of a pairwise-disjoint
block list. -/
theorem flipIndex_eq_sub_of_mem {v : FlipVector}
    (hpair : List.Pairwise (fun a b : BlockInterval ↦ a.2 < b.1) v)
    {lr : BlockInterval} (hlr_mem : lr ∈ v) {i : ℕ} (hin : lr.1 ≤ i ∧ i ≤ lr.2) :
    flipIndex v i = lr.1 + lr.2 - i := by
  induction v with
  | nil => exact absurd hlr_mem (List.not_mem_nil)
  | cons x rest ih =>
    rcases List.pairwise_cons.mp hpair with ⟨hhead, hrest⟩
    rcases List.mem_cons.mp hlr_mem with rfl | hmem
    · simp only [flipIndex, hin, and_self, ↓reduceIte]
    · have hlt := hhead lr hmem
      have hnot : ¬ (x.1 ≤ i ∧ i ≤ x.2) := by omega
      simp only [flipIndex, hnot, ↓reduceIte]
      exact ih hrest hmem

/-- Dichotomy for `flipIndex v i`: either `i` is fixed outside all blocks or reversed inside a
unique block. -/
theorem flipIndex_spec {v : FlipVector}
    (hpair : List.Pairwise (fun a b : BlockInterval ↦ a.2 < b.1) v) (i : ℕ) :
    (∀ lr ∈ v, ¬ (lr.1 ≤ i ∧ i ≤ lr.2)) ∧ flipIndex v i = i ∨
      ∃ lr ∈ v, lr.1 ≤ i ∧ i ≤ lr.2 ∧ flipIndex v i = lr.1 + lr.2 - i := by
  by_cases hex : ∃ lr ∈ v, lr.1 ≤ i ∧ i ≤ lr.2
  · rcases hex with ⟨lr, hmem, hin⟩
    exact Or.inr ⟨lr, hmem, hin.1, hin.2, flipIndex_eq_sub_of_mem hpair hmem hin⟩
  · have hnot : ∀ lr ∈ v, ¬ (lr.1 ≤ i ∧ i ≤ lr.2) := fun lr hmem hin ↦ hex ⟨lr, hmem, hin⟩
    exact Or.inl ⟨hnot, flipIndex_eq_self_of_forall_not_mem hnot⟩

private theorem reverseInterval_length {perm : List ℕ} {lr : BlockInterval}
    (hlr : lr.1 ≤ lr.2) (hr : lr.2 < perm.length) :
    (reverseInterval perm lr).length = perm.length := by
  have h1 : lr.1 ≤ perm.length := by omega
  have h2 : lr.2 + 1 - lr.1 ≤ (perm.drop lr.1).length := by
    rw [List.length_drop]; omega
  simp only [reverseInterval_def, List.length_append, List.length_reverse, List.length_drop,
    List.length_take_of_le h1, List.length_take_of_le h2]
  omega

private theorem reverseInterval_getElem! {perm : List ℕ} {lr : BlockInterval}
    (hlr : lr.1 ≤ lr.2) (hr : lr.2 < perm.length) {i : ℕ} (hi : i < perm.length) :
    (reverseInterval perm lr)[i]! =
      if lr.1 ≤ i ∧ i ≤ lr.2 then perm[lr.1 + lr.2 - i]! else perm[i]! := by
  have hlen : (reverseInterval perm lr).length = perm.length := reverseInterval_length hlr hr
  have hlt1 : (perm.take lr.1).length = lr.1 := List.length_take_of_le (by omega)
  have hlt2 : ((perm.drop lr.1).take (lr.2 + 1 - lr.1)).length = lr.2 + 1 - lr.1 := by
    simp only [List.length_take, List.length_drop]; omega
  have hlt12 : (perm.take lr.1 ++ ((perm.drop lr.1).take (lr.2 + 1 - lr.1)).reverse).length =
      lr.2 + 1 := by
    rw [List.length_append, List.length_reverse, hlt1, hlt2]; omega
  rw [getElem!_pos (reverseInterval perm lr) i (hlen ▸ hi)]
  simp only [reverseInterval_def]
  by_cases hi1 : i < lr.1
  · have hcond : ¬ (lr.1 ≤ i ∧ i ≤ lr.2) := by omega
    simp only [hcond, ↓reduceIte]
    rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
      List.getElem_take, getElem!_pos perm i hi]
  · by_cases hi2 : i ≤ lr.2
    · have hcond : lr.1 ≤ i ∧ i ≤ lr.2 := ⟨by omega, hi2⟩
      simp only [hcond, and_self, ↓reduceIte]
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
        List.getElem_reverse, List.getElem_take, List.getElem_drop]
      have hidx : lr.1 + (((perm.drop lr.1).take (lr.2 + 1 - lr.1)).length - 1 -
          (i - (perm.take lr.1).length)) = lr.1 + lr.2 - i := by rw [hlt1, hlt2]; omega
      rw [getElem!_pos perm (lr.1 + lr.2 - i) (by omega)]
      congr 1
    · have hcond : ¬ (lr.1 ≤ i ∧ i ≤ lr.2) := by omega
      simp only [hcond, ↓reduceIte]
      rw [List.getElem_append_right (by omega), List.getElem_drop]
      have hidx : lr.2 + 1 +
          (i - (perm.take lr.1 ++
            ((perm.drop lr.1).take (lr.2 + 1 - lr.1)).reverse).length) = i := by rw [hlt12]; omega
      rw [getElem!_pos perm i hi]
      congr 1

private theorem applyFlipVector_length_aux :
    ∀ {v : FlipVector} {n : ℕ}, (∀ lr ∈ v, lr.1 < lr.2 ∧ lr.2 < n) →
      ∀ {perm : List ℕ}, perm.length = n → (applyFlipVector perm v).length = n
  | [], _, _, perm, hlen => hlen
  | lr :: rest, n, hbounds, perm, hlen => by
    have hlr := hbounds lr (by simp)
    simp only [applyFlipVector_def, List.foldl_cons]
    exact applyFlipVector_length_aux
      (fun x hx ↦ hbounds x (List.mem_cons_of_mem _ hx))
      ((reverseInterval_length (by omega) (by omega)).trans hlen)

/-- `applyFlipVector perm v` preserves list length `n` when `IsValidFlipVector n v`. -/
theorem applyFlipVector_length {n : ℕ} {v : FlipVector} (hv : IsValidFlipVector n v)
    {perm : List ℕ} (hlen : perm.length = n) :
    (applyFlipVector perm v).length = n :=
  applyFlipVector_length_aux hv.2.2 hlen

private theorem applyFlipVector_getElem!_aux :
    ∀ {v : FlipVector},
      List.Pairwise (fun a b : BlockInterval ↦ a.2 < b.1) v →
      ∀ {n : ℕ}, (∀ lr ∈ v, lr.1 < lr.2 ∧ lr.2 < n) →
      ∀ {perm : List ℕ}, perm.length = n →
      ∀ {i : ℕ}, i < n →
      (applyFlipVector perm v)[i]! = perm[flipIndex v i]!
  | [], _, _, _, perm, _, _, _ => by
    simp [applyFlipVector_def, flipIndex]
  | lr :: rest, hpair, n, hbounds, perm, hlen, i, hi => by
    rcases List.pairwise_cons.mp hpair with ⟨hhead, hrest⟩
    have hlr := hbounds lr (by simp)
    have hrest_bounds : ∀ x ∈ rest, x.1 < x.2 ∧ x.2 < n :=
      fun x hx ↦ hbounds x (List.mem_cons_of_mem _ hx)
    have hlen' : (reverseInterval perm lr).length = n :=
      (reverseInterval_length (by omega) (by omega)).trans hlen
    simp only [applyFlipVector_def, List.foldl_cons, flipIndex]
    change (applyFlipVector (reverseInterval perm lr) rest)[i]! = _
    rw [applyFlipVector_getElem!_aux hrest hrest_bounds hlen' hi]
    by_cases hin : lr.1 ≤ i ∧ i ≤ lr.2
    · have hfix : flipIndex rest i = i :=
        flipIndex_eq_self_of_forall_not_mem fun x hx ↦ by have := hhead x hx; omega
      rw [hfix, reverseInterval_getElem! (by omega) (by omega) (by omega)]
      simp [hin]
    · have hfi_lt : flipIndex rest i < n := by
        rcases flipIndex_spec hrest i with ⟨_, heq⟩ | ⟨x, hx_mem, _, _, heq⟩
        · rw [heq]; exact hi
        · have hxb := hrest_bounds x hx_mem; omega
      have hnot' : ¬ (lr.1 ≤ flipIndex rest i ∧ flipIndex rest i ≤ lr.2) := by
        rcases flipIndex_spec hrest i with ⟨_, heq⟩ | ⟨x, hx_mem, hx_in, hx_in2, heq⟩
        · rw [heq]; exact hin
        · have hlt := hhead x hx_mem; have hxb := hrest_bounds x hx_mem; omega
      rw [reverseInterval_getElem! (by omega) (by omega) (by omega)]
      simp [hin, hnot']

/-- Entrywise formula `(applyFlipVector perm v)[i]! = perm[flipIndex v i]!`. -/
theorem applyFlipVector_getElem! {n : ℕ} {v : FlipVector} (hv : IsValidFlipVector n v)
    {perm : List ℕ} (hlen : perm.length = n) {i : ℕ} (hi : i < n) :
    (applyFlipVector perm v)[i]! = perm[flipIndex v i]! :=
  applyFlipVector_getElem!_aux hv.2.1 hv.2.2 hlen hi

/-- `flipIndex v` maps `{0, …, n - 1}` into `{0, …, n - 1}`. -/
theorem flipIndex_lt {n : ℕ} {v : FlipVector} (hv : IsValidFlipVector n v)
    {i : ℕ} (hi : i < n) : flipIndex v i < n := by
  rcases flipIndex_spec hv.2.1 i with ⟨_, heq⟩ | ⟨lr, hmem, _, _, heq⟩
  · omega
  · have hb := hv.2.2 lr hmem; omega

/-- `flipIndex v` is an involution on `ℕ`. -/
theorem flipIndex_invol {n : ℕ} {v : FlipVector} (hv : IsValidFlipVector n v) (i : ℕ) :
    flipIndex v (flipIndex v i) = i := by
  rcases flipIndex_spec hv.2.1 i with ⟨hall, heq⟩ | ⟨lr, hmem, hin1, hin2, heq⟩
  · rw [heq]; exact flipIndex_eq_self_of_forall_not_mem hall
  · rw [heq, flipIndex_eq_sub_of_mem hv.2.1 hmem (by omega)]; omega

/-- Applying a valid flip vector twice restores the list. -/
theorem applyFlipVector_involutive {n : ℕ} {v : FlipVector} (hv : IsValidFlipVector n v)
    {perm : List ℕ} (hlen : perm.length = n) :
    applyFlipVector (applyFlipVector perm v) v = perm := by
  have hlen1 := applyFlipVector_length hv hlen
  have hlen2 := applyFlipVector_length hv hlen1
  refine List.ext_getElem (hlen2.trans hlen.symm) fun i hi1 hi2 ↦ ?_
  rw [← getElem!_pos _ i hi1, ← getElem!_pos _ i hi2,
    applyFlipVector_getElem! hv hlen1 (hlen2 ▸ hi1),
    applyFlipVector_getElem! hv hlen (flipIndex_lt hv (hlen2 ▸ hi1)),
    flipIndex_invol hv]

private theorem reverseInterval_perm {perm : List ℕ} {lr : BlockInterval} (hlr : lr.1 ≤ lr.2) :
    (reverseInterval perm lr).Perm perm := by
  simp only [reverseInterval_def]
  have h1 : ((perm.drop lr.1).take (lr.2 + 1 - lr.1)).reverse.Perm
      ((perm.drop lr.1).take (lr.2 + 1 - lr.1)) := List.reverse_perm _
  have h2 := (h1.append_right (perm.drop (lr.2 + 1))).append_left (perm.take lr.1)
  have hdrop : (perm.drop lr.1).take (lr.2 + 1 - lr.1) ++ perm.drop (lr.2 + 1) =
      perm.drop lr.1 := by
    have heq : lr.1 + (lr.2 + 1 - lr.1) = lr.2 + 1 := by omega
    have htd := List.take_append_drop (lr.2 + 1 - lr.1) (perm.drop lr.1)
    rwa [List.drop_drop, heq] at htd
  rw [← List.append_assoc] at h2
  rwa [hdrop, List.take_append_drop] at h2

private theorem applyFlipVector_perm_aux :
    ∀ {v : FlipVector}, (∀ lr ∈ v, lr.1 ≤ lr.2) → ∀ (perm : List ℕ),
      (applyFlipVector perm v).Perm perm
  | [], _, perm => List.Perm.refl perm
  | lr :: rest, hle, perm => by
    simp only [applyFlipVector_def, List.foldl_cons]
    exact (applyFlipVector_perm_aux (fun x hx ↦ hle x (List.mem_cons_of_mem _ hx)) _).trans
      (reverseInterval_perm (hle lr (by simp)))

/-- `applyFlipVector perm v` is a permutation of `perm`. -/
theorem applyFlipVector_perm {n : ℕ} {v : FlipVector} (hv : IsValidFlipVector n v)
    (perm : List ℕ) : (applyFlipVector perm v).Perm perm :=
  applyFlipVector_perm_aux (fun lr hlr ↦ le_of_lt (hv.2.2 lr hlr).1) perm

/-- `applyFlipSeq perm seq` is a permutation of `perm`. -/
theorem applyFlipSeq_perm {n : ℕ} {seq : FlipSeq}
    (hvalid : ∀ v ∈ seq, IsValidFlipVector n v) (perm : List ℕ) :
    (applyFlipSeq perm seq).Perm perm := by
  induction seq generalizing perm with
  | nil => exact List.Perm.refl perm
  | cons v rest ih =>
    simp only [applyFlipSeq_def, List.foldl_cons]
    exact (ih (fun w hw ↦ hvalid w (List.mem_cons_of_mem _ hw)) _).trans
      (applyFlipVector_perm (hvalid v (by simp)) perm)

/-- `mirrorFlipVector n` preserves `IsValidFlipVector n`. -/
theorem isValidFlipVector_mirrorFlipVector {n : ℕ} {v : FlipVector}
    (hv : IsValidFlipVector n v) :
    IsValidFlipVector n (mirrorFlipVector n v) := by
  rcases hv with ⟨hne, hpair, hbounds⟩
  refine ⟨by simp [mirrorFlipVector_def, hne], ?_, ?_⟩
  · simp only [mirrorFlipVector_def]
    rw [List.pairwise_map, List.pairwise_reverse, List.pairwise_iff_getElem]
    rw [List.pairwise_iff_getElem] at hpair
    intro i j hi hj hij
    have hlt := hpair i j hi hj hij
    have hi_b := hbounds v[i] (List.getElem_mem _)
    have hj_b := hbounds v[j] (List.getElem_mem _)
    dsimp only; omega
  · intro lr hlr
    simp only [mirrorFlipVector_def, List.mem_map, List.mem_reverse] at hlr
    rcases hlr with ⟨x, hx, rfl⟩
    have hx_b := hbounds x hx
    dsimp only; omega

/-- Conjugation of `flipIndex` by `i ↦ n - 1 - i` under `mirrorFlipVector n`. -/
theorem flipIndex_mirrorFlipVector {n : ℕ} {v : FlipVector} (hv : IsValidFlipVector n v)
    {i : ℕ} (hi : i < n) :
    flipIndex (mirrorFlipVector n v) i = n - 1 - flipIndex v (n - 1 - i) := by
  have hmir := isValidFlipVector_mirrorFlipVector hv
  rcases flipIndex_spec hv.2.1 (n - 1 - i) with ⟨hall, heq⟩ | ⟨lr, hmem, hin1, hin2, heq⟩
  · rw [heq]
    have hhall_mir : ∀ y ∈ mirrorFlipVector n v, ¬ (y.1 ≤ i ∧ i ≤ y.2) := by
      intro y hy
      simp only [mirrorFlipVector_def, List.mem_map, List.mem_reverse] at hy
      rcases hy with ⟨x, hx, rfl⟩
      have hb := hv.2.2 x hx
      have hno := hall x hx
      dsimp only; omega
    rw [flipIndex_eq_self_of_forall_not_mem hhall_mir]
    omega
  · rw [heq]
    have hb := hv.2.2 lr hmem
    have hmem_mir : (n - 1 - lr.2, n - 1 - lr.1) ∈ mirrorFlipVector n v := by
      simp only [mirrorFlipVector_def, List.mem_map, List.mem_reverse]
      exact ⟨lr, hmem, rfl⟩
    rw [flipIndex_eq_sub_of_mem hmir.2.1 hmem_mir (by dsimp only; omega)]
    dsimp only; omega

/-- `mirrorFlipVector n` is involutive on valid flip vectors. -/
theorem mirrorFlipVector_mirrorFlipVector {n : ℕ} {v : FlipVector}
    (hv : IsValidFlipVector n v) :
    mirrorFlipVector n (mirrorFlipVector n v) = v := by
  simp only [mirrorFlipVector_def, List.map_reverse, List.reverse_reverse, List.map_map]
  have hmap : List.map ((fun lr : BlockInterval ↦ (n - 1 - lr.2, n - 1 - lr.1)) ∘
      (fun lr : BlockInterval ↦ (n - 1 - lr.2, n - 1 - lr.1))) v = List.map id v := by
    refine List.map_congr_left fun x hx ↦ ?_
    have hb := hv.2.2 x hx
    simp only [Function.comp_apply, id_eq]
    ext <;> omega
  rw [hmap, List.map_id]

private theorem mirrorSeq_mirrorSeq (s : FlipSeq) : mirrorSeq (mirrorSeq s) = s := by
  simp [mirrorSeq_def]

private theorem rotate1_iterate_length {n : ℕ} :
    ∀ (as bs : FlipSeq),
      (rotate1 n)^[as.length] (as ++ bs) = bs ++ as.map (mirrorFlipVector n)
  | [], bs => by simp
  | a :: as, bs => by
    rw [List.length_cons, Function.iterate_succ_apply, List.cons_append, rotate1_cons,
      List.append_assoc, rotate1_iterate_length as (bs ++ [mirrorFlipVector n a])]
    simp

private theorem rotate1_iterate_two_mul_length {n : ℕ} {seq : FlipSeq}
    (hvalid : ∀ v ∈ seq, IsValidFlipVector n v) :
    (rotate1 n)^[2 * seq.length] seq = seq := by
  have h2 : 2 * seq.length = seq.length + seq.length := Nat.two_mul _
  rw [h2, Function.iterate_add_apply]
  have h1 : (rotate1 n)^[seq.length] seq = seq.map (mirrorFlipVector n) := by
    simpa using rotate1_iterate_length seq []
  rw [h1]
  have hlen : (seq.map (mirrorFlipVector n)).length = seq.length :=
    List.length_map (mirrorFlipVector n)
  have h3 : (rotate1 n)^[seq.length] (seq.map (mirrorFlipVector n)) =
      (seq.map (mirrorFlipVector n)).map (mirrorFlipVector n) := by
    rw [← hlen]
    simpa using rotate1_iterate_length (seq.map (mirrorFlipVector n)) []
  rw [h3, List.map_map]
  have hid : List.map (mirrorFlipVector n ∘ mirrorFlipVector n) seq = List.map id seq :=
    List.map_congr_left fun v hv ↦ mirrorFlipVector_mirrorFlipVector (hvalid v hv)
  rw [hid, List.map_id]

/-- Directed dihedral action of `rotate1 n` and `mirrorSeq` on flip-vector sequences. -/
inductive FlipSeqFwdEquiv (n : ℕ) : FlipSeq → FlipSeq → Prop
  | refl (s : FlipSeq) : FlipSeqFwdEquiv n s s
  | rot {s t : FlipSeq} : FlipSeqFwdEquiv n (rotate1 n s) t → FlipSeqFwdEquiv n s t
  | mirror {s t : FlipSeq} : FlipSeqFwdEquiv n (mirrorSeq s) t → FlipSeqFwdEquiv n s t

private theorem flipSeqFwdEquiv_trans {n : ℕ} {s t u : FlipSeq}
    (h1 : FlipSeqFwdEquiv n s t) (h2 : FlipSeqFwdEquiv n t u) :
    FlipSeqFwdEquiv n s u := by
  induction h1 with
  | refl _ => exact h2
  | rot _ ih => exact FlipSeqFwdEquiv.rot (ih h2)
  | mirror _ ih => exact FlipSeqFwdEquiv.mirror (ih h2)

private theorem flipSeqFwdEquiv_of_iterate_rotate1 (n : ℕ) :
    ∀ (k : ℕ) (s : FlipSeq), FlipSeqFwdEquiv n s ((rotate1 n)^[k] s)
  | 0, s => FlipSeqFwdEquiv.refl s
  | k + 1, s => by
    rw [Function.iterate_succ_apply]
    exact FlipSeqFwdEquiv.rot (flipSeqFwdEquiv_of_iterate_rotate1 n k (rotate1 n s))

private theorem flipSeqFwdEquiv_symm_of_valid {n : ℕ} {s t : FlipSeq}
    (hs : ∀ v ∈ s, IsValidFlipVector n v) (hst : FlipSeqFwdEquiv n s t) :
    FlipSeqFwdEquiv n t s := by
  induction hst with
  | refl _ => exact FlipSeqFwdEquiv.refl _
  | @rot a b hab ih =>
    have ha_valid : ∀ v ∈ rotate1 n a, IsValidFlipVector n v := by
      cases a with
      | nil => simp [rotate1_nil]
      | cons v rest =>
        simp only [rotate1_cons, List.mem_append, List.mem_singleton]
        rintro w (hw | rfl)
        · exact hs w (List.mem_cons_of_mem _ hw)
        · exact isValidFlipVector_mirrorFlipVector (hs v (by simp))
    have hback : FlipSeqFwdEquiv n (rotate1 n a) a := by
      cases ha_len : a.length with
      | zero =>
        have ha_nil : a = [] := List.length_eq_zero_iff.mp ha_len
        subst ha_nil
        simp [rotate1_nil, FlipSeqFwdEquiv.refl]
      | succ m =>
        have hcy := rotate1_iterate_two_mul_length hs
        have h2m : 2 * a.length = (2 * m + 1) + 1 := by omega
        rw [h2m, Function.iterate_succ_apply] at hcy
        conv_rhs => rw [← hcy]
        exact flipSeqFwdEquiv_of_iterate_rotate1 n (2 * m + 1) (rotate1 n a)
    exact flipSeqFwdEquiv_trans (ih ha_valid) hback
  | @mirror a b hab ih =>
    have ha_valid : ∀ v ∈ mirrorSeq a, IsValidFlipVector n v := fun v hv ↦
      hs v (List.mem_reverse.mp hv)
    have hback : FlipSeqFwdEquiv n (mirrorSeq a) a := by
      refine FlipSeqFwdEquiv.mirror ?_
      rw [mirrorSeq_mirrorSeq]
      exact FlipSeqFwdEquiv.refl a
    exact flipSeqFwdEquiv_trans (ih ha_valid) hback

private theorem all_valid_iff_of_flipSeqEquiv {n : ℕ} {s t : FlipSeq}
    (hst : FlipSeqEquiv n s t) :
    (∀ v ∈ s, IsValidFlipVector n v) ↔ (∀ v ∈ t, IsValidFlipVector n v) := by
  induction hst with
  | refl _ => exact Iff.rfl
  | rot x hvalid =>
    refine ⟨fun _ ↦ ?_, fun _ ↦ hvalid⟩
    cases x with
    | nil => simp [rotate1_nil]
    | cons v rest =>
      simp only [rotate1_cons, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      rintro w (hw | rfl)
      · exact hvalid w (List.mem_cons_of_mem _ hw)
      · exact isValidFlipVector_mirrorFlipVector (hvalid v (by simp))
  | mirror x hvalid =>
    refine ⟨fun _ v hv ↦ hvalid v (List.mem_reverse.mp hv), fun _ ↦ hvalid⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Every `FlipSeqEquiv n s t` on a valid flip sequence factors into a directed sequence of
`rotate1 n` and `mirrorSeq` steps (`FlipSeqFwdEquiv n s t`). -/
theorem flipSeqFwdEquiv_of_flipSeqEquiv {n : ℕ} {s t : FlipSeq}
    (hs : ∀ v ∈ s, IsValidFlipVector n v) (hst : FlipSeqEquiv n s t) :
    FlipSeqFwdEquiv n s t := by
  induction hst with
  | refl s => exact FlipSeqFwdEquiv.refl s
  | rot s _ => exact FlipSeqFwdEquiv.rot (FlipSeqFwdEquiv.refl _)
  | mirror s _ => exact FlipSeqFwdEquiv.mirror (FlipSeqFwdEquiv.refl _)
  | symm hab ih =>
    have hb := (all_valid_iff_of_flipSeqEquiv hab).mpr hs
    exact flipSeqFwdEquiv_symm_of_valid hb (ih hb)
  | trans hab _ ih1 ih2 =>
    exact flipSeqFwdEquiv_trans (ih1 hs) (ih2 ((all_valid_iff_of_flipSeqEquiv hab).mp hs))

private theorem reverseInterval_map (f : ℕ → ℕ) (perm : List ℕ) (lr : BlockInterval) :
    (reverseInterval perm lr).map f = reverseInterval (perm.map f) lr := by
  simp [reverseInterval_def, List.map_take, List.map_drop, List.map_reverse]

private theorem applyFlipVector_map (f : ℕ → ℕ) :
    ∀ (perm : List ℕ) (v : FlipVector),
      (applyFlipVector perm v).map f = applyFlipVector (perm.map f) v
  | _, [] => rfl
  | perm, lr :: rest => by
    change (applyFlipVector (reverseInterval perm lr) rest).map f =
      applyFlipVector (reverseInterval (perm.map f) lr) rest
    rw [applyFlipVector_map f (reverseInterval perm lr) rest, reverseInterval_map]

/-- Mapping labels commutes with `applyFlipSeq`. -/
theorem applyFlipSeq_map (f : ℕ → ℕ) :
    ∀ (perm : List ℕ) (seq : FlipSeq),
      (applyFlipSeq perm seq).map f = applyFlipSeq (perm.map f) seq
  | _, [] => rfl
  | perm, v :: rest => by
    change (applyFlipSeq (applyFlipVector perm v) rest).map f =
      applyFlipSeq (applyFlipVector (perm.map f) v) rest
    rw [applyFlipSeq_map f (applyFlipVector perm v) rest, applyFlipVector_map]

/-- `applyFlipSeq perm seq` preserves list length `n` when all steps are valid. -/
theorem applyFlipSeq_length {n : ℕ} {seq : FlipSeq}
    (hvalid : ∀ v ∈ seq, IsValidFlipVector n v) :
    ∀ {perm : List ℕ}, perm.length = n → (applyFlipSeq perm seq).length = n := by
  induction seq with
  | nil => intro _ h; exact h
  | cons v rest ih =>
    intro perm hlen
    simp only [applyFlipSeq_def, List.foldl_cons]
    exact ih (fun w hw ↦ hvalid w (List.mem_cons_of_mem _ hw))
      (applyFlipVector_length (hvalid v (by simp)) hlen)

private theorem isValidFlipVector_not_singlePair_mirrorFlipVector {n : ℕ} {v : FlipVector}
    (hv : IsValidFlipVector n v) (hns : ¬ FlipVector.IsSinglePair v) :
    ¬ FlipVector.IsSinglePair (mirrorFlipVector n v) := by
  rintro ⟨l, hmir⟩
  have hvv := mirrorFlipVector_mirrorFlipVector hv
  rw [hmir] at hvv
  simp only [mirrorFlipVector_def, List.reverse_singleton, List.map_singleton] at hvv
  have h1 : n - 1 - (l + 1) < n - 1 - l :=
    (hv.2.2 (n - 1 - (l + 1), n - 1 - l) (by simp [← hvv])).1
  exact hns ⟨n - 1 - (l + 1), by rw [← hvv]; congr 2; omega⟩

/-- `flipIndex v` preserves order on pairs not contained in a common block of `v`. -/
theorem flipIndex_lt_iff_of_not_same_block {n : ℕ} {v : FlipVector}
    (hv : IsValidFlipVector n v) {a b : ℕ} (_ha : a < n) (_hb : b < n)
    (hnot : ∀ lr ∈ v, ¬ (lr.1 ≤ a ∧ a ≤ lr.2 ∧ lr.1 ≤ b ∧ b ≤ lr.2)) :
    flipIndex v a < flipIndex v b ↔ a < b := by
  rcases flipIndex_spec hv.2.1 a with ⟨halla, heqa⟩ | ⟨lra, hmema, ha1, ha2, heqa⟩
  · rcases flipIndex_spec hv.2.1 b with ⟨_, heqb⟩ | ⟨lrb, hmemb, _, _, heqb⟩
    · rw [heqa, heqb]
    · rw [heqa, heqb]
      have hno := halla lrb hmemb
      have hbb := hv.2.2 lrb hmemb
      omega
  · rcases flipIndex_spec hv.2.1 b with ⟨hallb, heqb⟩ | ⟨lrb, hmemb, hb1, hb2, heqb⟩
    · rw [heqa, heqb]
      have hno := hallb lra hmema
      have hba := hv.2.2 lra hmema
      omega
    · rw [heqa, heqb]
      have hne : lra ≠ lrb := fun h ↦ hnot lra hmema ⟨ha1, ha2, h ▸ hb1, h ▸ hb2⟩
      have hba := hv.2.2 lra hmema
      have hbb := hv.2.2 lrb hmemb
      have hpw := List.pairwise_iff_getElem.mp hv.2.1
      obtain ⟨ia, hia, rfl⟩ := List.mem_iff_getElem.mp hmema
      obtain ⟨ib, hib, rfl⟩ := List.mem_iff_getElem.mp hmemb
      have hiab : ia ≠ ib := fun h ↦ hne (by subst h; rfl)
      rcases lt_or_gt_of_ne hiab with hlt | hgt
      · have := hpw ia ib hia hib hlt; omega
      · have := hpw ib ia hib hia hgt; omega

private theorem inv_preserved_of_steps {n a b : ℕ} (hab : a < b) :
    ∀ {perm : List ℕ} {seq : FlipSeq},
      perm.length = n →
      (∀ v ∈ seq, IsValidFlipVector n v) →
      (∀ k < seq.length, isApplicable (applyFlipSeq perm (seq.take k)) seq[k]!) →
      (∃ i j : ℕ, i < j ∧ j < n ∧ perm[i]! = b ∧ perm[j]! = a) →
      ∃ i j : ℕ, i < j ∧ j < n ∧ (applyFlipSeq perm seq)[i]! = b ∧ (applyFlipSeq perm seq)[j]! = a
  | _, [], _, _, _, hex => hex
  | perm, w :: rest, hlen, hval, happ, ⟨i, j, hij, hj, hpi, hpj⟩ => by
    have hw : IsValidFlipVector n w := hval w (by simp)
    have happ_w : isApplicable perm w := by
      simpa [applyFlipSeq_def] using happ 0 (Nat.zero_lt_succ _)
    simp only [applyFlipSeq_def, List.foldl_cons]
    refine inv_preserved_of_steps hab (applyFlipVector_length hw hlen)
      (fun u hu ↦ hval u (List.mem_cons_of_mem _ hu))
      (fun k hk ↦ by
        have hk' := happ (k + 1) (Nat.succ_lt_succ hk)
        simpa [applyFlipSeq_def] using hk') ?_
    set i' := flipIndex w i
    set j' := flipIndex w j
    have hi' : i' < n := flipIndex_lt hw (by omega)
    have hj' : j' < n := flipIndex_lt hw hj
    have hpi' : (applyFlipVector perm w)[i']! = b := by
      rw [applyFlipVector_getElem! hw hlen hi', flipIndex_invol hw, hpi]
    have hpj' : (applyFlipVector perm w)[j']! = a := by
      rw [applyFlipVector_getElem! hw hlen hj', flipIndex_invol hw, hpj]
    have hij' : i' < j' := by
      refine (flipIndex_lt_iff_of_not_same_block hw (by omega) hj ?_).mpr hij
      rintro lrw hlrw ⟨h1, h2, h3, h4⟩
      have hinc : ∀ k : ℕ, lrw.1 ≤ k → k < lrw.2 → perm[k]! < perm[k + 1]! := fun k hk1 hk2 ↦ by
        apply happ_w lrw hlrw k
        rw [List.mem_iff_getElem]
        refine ⟨k - lrw.1, ?_, ?_⟩
        · rw [List.length_drop, List.length_range]; omega
        · rw [List.getElem_drop, List.getElem_range]; omega
      have hmono : ∀ d : ℕ, i + d ≤ j → perm[i]! ≤ perm[i + d]! := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          exact le_trans (ih (by omega)) (le_of_lt (hinc (i + d) (by omega) (by omega)))
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (le_of_lt hij)
      have hle := hmono d le_rfl
      omega
    exact ⟨i', j', hij', hj', hpi', hpj'⟩

/-- Stepwise characterization of `IsValidHalfTurnSeqFrom`. -/
theorem isValidHalfTurnSeqFrom_iff_steps {n : ℕ} :
    ∀ (perm : List ℕ) (seq : FlipSeq),
      IsValidHalfTurnSeqFrom n perm seq ↔
        (∀ v ∈ seq, IsValidFlipVector n v ∧ ¬ FlipVector.IsSinglePair v) ∧
        (∀ k < seq.length, isApplicable (applyFlipSeq perm (seq.take k)) seq[k]!) ∧
        applyFlipSeq perm seq = finalPermList n
  | perm, [] => by simp [isValidHalfTurnSeqFrom_nil, applyFlipSeq_def]
  | perm, w :: rest => by
    simp only [isValidHalfTurnSeqFrom_cons, List.mem_cons, forall_eq_or_imp, List.length_cons]
    rw [isValidHalfTurnSeqFrom_iff_steps (applyFlipVector perm w) rest]
    refine ⟨fun ⟨hv, hns, happ, h1, h2, h3⟩ ↦ ⟨⟨⟨hv, hns⟩, h1⟩, fun k hk ↦ ?_, h3⟩,
      fun ⟨⟨⟨hv, hns⟩, h1⟩, h2, h3⟩ ↦
        ⟨hv, hns, by simpa [applyFlipSeq_def] using h2 0 (Nat.zero_lt_succ _),
          h1, fun k hk ↦ by simpa [applyFlipSeq_def] using h2 (k + 1) (Nat.succ_lt_succ hk), h3⟩⟩
    cases k with
    | zero => simpa [applyFlipSeq_def] using happ
    | succ k => simpa [applyFlipSeq_def] using h2 k (Nat.lt_of_succ_lt_succ hk)

/-- Half-turn rotation `rotate1 n` preserves `IsValidHalfTurnSeq n`. -/
theorem isValidHalfTurnSeq_rotate1 {n : ℕ} {seq : FlipSeq}
    (hseq : IsValidHalfTurnSeq n seq) :
    IsValidHalfTurnSeq n (rotate1 n seq) := by
  cases seq with
  | nil => exact hseq
  | cons v rest =>
    rw [isValidHalfTurnSeq_def, isValidHalfTurnSeqFrom_iff_steps] at hseq ⊢
    rcases hseq with ⟨hall_v, hall_app, hall_fin⟩
    have hv : IsValidFlipVector n v := (hall_v v (by simp)).1
    have hns : ¬ FlipVector.IsSinglePair v := (hall_v v (by simp)).2
    have hrest_v : ∀ w ∈ rest, IsValidFlipVector n w ∧ ¬ FlipVector.IsSinglePair w :=
      fun w hw ↦ hall_v w (List.mem_cons_of_mem _ hw)
    have hvalid_rest : ∀ w ∈ rest, IsValidFlipVector n w := fun w hw ↦ (hrest_v w hw).1
    set perm₁ := applyFlipVector (initialPermList n) v
    have hlen₁ : perm₁.length = n := applyFlipVector_length hv (by simp [initialPermList_def])
    have hperm₁_get : ∀ i < n, perm₁[i]! = flipIndex v i := by
      intro i hi
      rw [applyFlipVector_getElem! hv (by simp [initialPermList_def]) hi,
        initialPermList_def,
        getElem!_pos (List.range n) (flipIndex v i) (by simp [flipIndex_lt hv hi]),
        List.getElem_range]
    have hperm₁_eq : perm₁ = (initialPermList n).map (flipIndex v) := by
      refine List.ext_getElem (by simp [hlen₁, initialPermList_def]) fun i hi1 hi2 ↦ ?_
      rw [← getElem!_pos perm₁ i hi1, hperm₁_get i (hlen₁ ▸ hi1)]
      simp [initialPermList_def]
    have hrest_app : ∀ k < rest.length,
        isApplicable (applyFlipSeq perm₁ (rest.take k)) rest[k]! := by
      intro k hk
      have hk' := hall_app (k + 1) (Nat.succ_lt_succ hk)
      simpa [applyFlipSeq_def, perm₁] using hk'
    have hrest_fin : applyFlipSeq perm₁ rest = finalPermList n := by
      simpa [applyFlipSeq_def, perm₁] using hall_fin
    have hreach : ∀ s : ℕ, s ≤ rest.length →
        applyFlipSeq perm₁ (rest.take s) =
          (applyFlipSeq (initialPermList n) (rest.take s)).map (flipIndex v) := by
      intro s _
      rw [hperm₁_eq, applyFlipSeq_map]
    refine ⟨?_, ?_, ?_⟩
    · simp only [rotate1_cons, List.mem_append, List.mem_singleton]
      rintro w (hw | rfl)
      · exact hrest_v w hw
      · exact ⟨isValidFlipVector_mirrorFlipVector hv,
          isValidFlipVector_not_singlePair_mirrorFlipVector hv hns⟩
    · intro k hk
      simp only [rotate1_cons, List.length_append, List.length_singleton] at hk
      by_cases hlt : k < rest.length
      · have htake_eq : (rotate1 n (v :: rest)).take k = rest.take k := by
          simp [rotate1_cons, List.take_append_of_le_length (Nat.le_of_lt hlt)]
        have hget_eq : (rotate1 n (v :: rest))[k]! = rest[k]! := by
          rw [rotate1_cons, getElem!_pos _ k (by simp; omega),
            List.getElem_append_left hlt, ← getElem!_pos rest k hlt]
        rw [htake_eq, hget_eq]
        set L := applyFlipSeq (initialPermList n) (rest.take k)
        have hperm_L : L.Perm (initialPermList n) :=
          applyFlipSeq_perm (fun u hu ↦ hvalid_rest u (List.mem_of_mem_take hu)) _
        have hlen_L : L.length = n := hperm_L.length_eq.trans (by simp [initialPermList_def])
        have hnodup_L : L.Nodup := hperm_L.nodup_iff.mpr List.nodup_range
        intro lr hlr idx hidx
        have hvk := hvalid_rest rest[k] (List.getElem_mem hlt)
        have hlr' : lr ∈ rest[k] := by rwa [getElem!_pos rest k hlt] at hlr
        have hlr_b := hvk.2.2 lr hlr'
        obtain ⟨j', hj', rfl⟩ := List.mem_iff_getElem.mp hidx
        rw [List.length_drop, List.length_range] at hj'
        rw [List.getElem_drop, List.getElem_range] at hidx ⊢
        have happ_k := hrest_app k hlt lr hlr (lr.1 + j') hidx
        have hlen_L' : (applyFlipSeq (initialPermList n) (rest.take k)).length = n := hlen_L
        rw [hreach k (Nat.le_of_lt hlt),
          getElem!_pos _ (lr.1 + j') (by rw [List.length_map, hlen_L']; omega),
          getElem!_pos _ (lr.1 + j' + 1) (by rw [List.length_map, hlen_L']; omega),
          List.getElem_map, List.getElem_map,
          ← getElem!_pos L (lr.1 + j') (by omega),
          ← getElem!_pos L (lr.1 + j' + 1) (by omega)] at happ_k
        set x := L[lr.1 + j']!
        set y := L[lr.1 + j' + 1]!
        have hx_lt : x < n := List.mem_range.mp (hperm_L.mem_iff.mp (by
          dsimp only [x]; rw [getElem!_pos L (lr.1 + j') (by omega)]; exact List.getElem_mem _))
        have hy_lt : y < n := List.mem_range.mp (hperm_L.mem_iff.mp (by
          dsimp only [y]; rw [getElem!_pos L (lr.1 + j' + 1) (by omega)]; exact List.getElem_mem _))
        have hxy_ne : x ≠ y := fun heq ↦ by
          dsimp only [x, y] at heq
          rw [getElem!_pos L (lr.1 + j') (by omega),
            getElem!_pos L (lr.1 + j' + 1) (by omega)] at heq
          have := (List.Nodup.getElem_inj_iff hnodup_L).mp heq
          omega
        refine (flipIndex_lt_iff_of_not_same_block hv hx_lt hy_lt ?_).mp happ_k
        rintro lrv hlrv ⟨hx1, hx2, hy1, hy2⟩
        rcases lt_or_gt_of_ne hxy_ne with hxy | hyx
        · have hfx := flipIndex_eq_sub_of_mem hv.2.1 hlrv ⟨hx1, hx2⟩
          have hfy := flipIndex_eq_sub_of_mem hv.2.1 hlrv ⟨hy1, hy2⟩
          omega
        · have hinv := inv_preserved_of_steps happ_k hlen₁
            (fun u hu ↦ hvalid_rest u (List.mem_of_mem_take hu))
            (fun r hr ↦ by
              rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt)] at hr
              rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hr),
                getElem!_pos _ r (by simp [List.length_take]; omega),
                List.getElem_take, ← getElem!_pos rest r (by omega)]
              exact hrest_app r (by omega))
            ⟨y, x, hyx, hx_lt, hperm₁_get y hy_lt, hperm₁_get x hx_lt⟩
          obtain ⟨i₁, j₁, hij₁, hj₁, hpi₁, hpj₁⟩ := hinv
          rw [hreach k (Nat.le_of_lt hlt)] at hpi₁ hpj₁
          have hnodup_map : (L.map (flipIndex v)).Nodup :=
            (hreach k (Nat.le_of_lt hlt) ▸ (applyFlipSeq_perm
              (fun u hu ↦ hvalid_rest u (List.mem_of_mem_take hu)) perm₁)).nodup_iff.mpr
              ((applyFlipVector_perm hv (initialPermList n)).nodup_iff.mpr List.nodup_range)
          have hlen_map' : ((applyFlipSeq (initialPermList n) (rest.take k)).map
              (flipIndex v)).length = n := by simp [hlen_L']
          rw [getElem!_pos _ i₁ (by rw [hlen_map']; omega)] at hpi₁
          rw [getElem!_pos _ j₁ (by rw [hlen_map']; omega)] at hpj₁
          have hidx1 : (L.map (flipIndex v))[lr.1 + j']'(by simp [hlen_L]; omega) =
              flipIndex v x := by
            rw [List.getElem_map]; dsimp only [x]; rw [getElem!_pos L (lr.1 + j') (by omega)]
          have hidx2 : (L.map (flipIndex v))[lr.1 + j' + 1]'(by simp [hlen_L]; omega) =
              flipIndex v y := by
            rw [List.getElem_map]; dsimp only [y]; rw [getElem!_pos L (lr.1 + j' + 1) (by omega)]
          have hi_eq := (List.Nodup.getElem_inj_iff hnodup_map).mp (hpi₁.trans hidx2.symm)
          have hj_eq := (List.Nodup.getElem_inj_iff hnodup_map).mp (hpj₁.trans hidx1.symm)
          omega
      · have hk_eq : k = rest.length := by omega
        subst hk_eq
        have htake_eq : (rotate1 n (v :: rest)).take rest.length = rest := by simp [rotate1_cons]
        have hget_eq : (rotate1 n (v :: rest))[rest.length]! = mirrorFlipVector n v := by
          rw [rotate1_cons, getElem!_pos _ rest.length (by simp),
            List.getElem_append_right le_rfl]
          simp
        rw [htake_eq, hget_eq]
        set L := applyFlipSeq (initialPermList n) rest
        have hlen_L : L.length = n :=
          applyFlipSeq_length hvalid_rest (by simp [initialPermList_def])
        have hL_val : ∀ i < n, L[i]! = flipIndex v (n - 1 - i) := by
          intro i hi
          have h1 : (applyFlipSeq perm₁ rest)[i]! = n - 1 - i := by
            rw [hrest_fin, finalPermList_def, getElem!_pos _ i (by simp [hi]), List.getElem_reverse]
            simp
          have hreach_m := hreach rest.length le_rfl
          rw [List.take_length] at hreach_m
          rw [hreach_m, getElem!_pos _ i (by rw [List.length_map]; exact hlen_L.symm ▸ hi),
            List.getElem_map, ← getElem!_pos (applyFlipSeq (initialPermList n) rest) i
              (hlen_L.symm ▸ hi)] at h1
          have h2 := congrArg (flipIndex v) h1
          rwa [flipIndex_invol hv] at h2
        have hmir_v := isValidFlipVector_mirrorFlipVector hv
        intro lr hlr idx hidx
        obtain ⟨hlr1, hlr2⟩ := hmir_v.2.2 lr hlr
        obtain ⟨j', hj', rfl⟩ := List.mem_iff_getElem.mp hidx
        rw [List.length_drop, List.length_range] at hj'
        rw [List.getElem_drop, List.getElem_range]
        have hxy_lt : n - 1 - (lr.1 + j' + 1) < n - 1 - (lr.1 + j') := by
          rw [← Nat.sub_sub]
          exact Nat.sub_lt (by have := hlr1; have := hlr2; omega) Nat.one_pos
        rw [hL_val _ (by omega), hL_val _ (by omega)]
        simp only [mirrorFlipVector_def, List.mem_map, List.mem_reverse] at hlr
        rcases hlr with ⟨lrv, hlrv, rfl⟩
        obtain ⟨hlrv1, hlrv2⟩ := hv.2.2 lrv hlrv
        dsimp only at hlr1 hlr2 hj' hxy_lt ⊢
        rw [flipIndex_eq_sub_of_mem hv.2.1 hlrv (by omega),
          flipIndex_eq_sub_of_mem hv.2.1 hlrv (by omega)]
        omega
    · have htake_eq : (rotate1 n (v :: rest)).take rest.length = rest := by simp [rotate1_cons]
      have hfold : applyFlipSeq (initialPermList n) (rotate1 n (v :: rest)) =
          applyFlipVector (applyFlipSeq (initialPermList n) rest) (mirrorFlipVector n v) := by
        simp [rotate1_cons, applyFlipSeq_def]
      rw [hfold]
      set L := applyFlipSeq (initialPermList n) rest
      have hlen_L : L.length = n := applyFlipSeq_length hvalid_rest (by simp [initialPermList_def])
      have hL_val : ∀ i < n, L[i]! = flipIndex v (n - 1 - i) := by
        intro i hi
        have h1 : (applyFlipSeq perm₁ rest)[i]! = n - 1 - i := by
          rw [hrest_fin, finalPermList_def, getElem!_pos _ i (by simp [hi]), List.getElem_reverse]
          simp
        have hreach_m := hreach rest.length le_rfl
        rw [List.take_length] at hreach_m
        rw [hreach_m, getElem!_pos _ i (by rw [List.length_map]; exact hlen_L.symm ▸ hi),
          List.getElem_map, ← getElem!_pos (applyFlipSeq (initialPermList n) rest) i
            (hlen_L.symm ▸ hi)] at h1
        have h2 := congrArg (flipIndex v) h1
        rwa [flipIndex_invol hv] at h2
      have hmir_v := isValidFlipVector_mirrorFlipVector hv
      have hlen_fv : (applyFlipVector L (mirrorFlipVector n v)).length = n :=
        applyFlipVector_length hmir_v hlen_L
      refine List.ext_getElem (by simp [hlen_fv, finalPermList_def]) fun i hi1 hi2 ↦ ?_
      have hi_lt : i < n := by
        simp only [finalPermList_def, List.length_reverse, List.length_range] at hi2; exact hi2
      have hsub_invol : n - 1 - (n - 1 - flipIndex v (n - 1 - i)) = flipIndex v (n - 1 - i) := by
        have := flipIndex_lt hv (show n - 1 - i < n by omega); omega
      rw [← getElem!_pos (applyFlipVector L (mirrorFlipVector n v)) i hi1,
        ← getElem!_pos (finalPermList n) i hi2,
        applyFlipVector_getElem! hmir_v hlen_L hi_lt,
        hL_val _ (flipIndex_lt hmir_v hi_lt),
        flipIndex_mirrorFlipVector hv hi_lt,
        hsub_invol, flipIndex_invol hv, finalPermList_def,
        getElem!_pos (List.range n).reverse i (by simp [hi_lt]), List.getElem_reverse]
      simp

/-- Prefix permutation formula for `mirrorSeq seq`. -/
theorem applyFlipSeq_mirrorSeq_take {n : ℕ} {seq : FlipSeq}
    (hvalid : ∀ v ∈ seq, IsValidFlipVector n v)
    (hfin : applyFlipSeq (initialPermList n) seq = finalPermList n) :
    ∀ s ≤ seq.length,
      applyFlipSeq (initialPermList n) ((mirrorSeq seq).take s) =
        (applyFlipSeq (initialPermList n) (seq.take (seq.length - s))).map (fun k ↦ n - 1 - k)
  | 0, _ => by
    have h0 : applyFlipSeq (initialPermList n) ((mirrorSeq seq).take 0) = initialPermList n := by
      simp [applyFlipSeq_def]
    rw [h0, Nat.sub_zero, List.take_length, hfin]
    refine List.ext_getElem (by simp [initialPermList_def, finalPermList_def]) fun i hi1 hi2 ↦ ?_
    simp only [initialPermList_def, finalPermList_def, List.getElem_range, List.getElem_map,
      List.getElem_reverse, List.length_range] at hi1 ⊢
    omega
  | s + 1, hs => by
    set m := seq.length
    have hslt : s < m := by omega
    have htake1 : (mirrorSeq seq).take (s + 1) =
        (mirrorSeq seq).take s ++ [seq[m - 1 - s]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp [mirrorSeq_def]; omega)]
      simp [mirrorSeq_def, m]
    have htake2 : seq.take (m - s) =
        seq.take (m - (s + 1)) ++ [seq[m - 1 - s]] := by
      have heq : m - s = (m - (s + 1)) + 1 := by omega
      rw [heq, List.take_add_one, List.getElem?_eq_getElem (by omega)]
      simp only [Option.toList_some, List.append_cancel_left_eq, List.singleton_inj]
      congr 1; omega
    have hfold1 : applyFlipSeq (initialPermList n) ((mirrorSeq seq).take (s + 1)) =
        applyFlipVector (applyFlipSeq (initialPermList n) ((mirrorSeq seq).take s))
          seq[m - 1 - s] := by
      rw [htake1]; simp [applyFlipSeq_def]
    rw [hfold1, applyFlipSeq_mirrorSeq_take hvalid hfin s (by omega), ← applyFlipVector_map]
    have hv := hvalid seq[m - 1 - s] (List.getElem_mem _)
    have hlen : (applyFlipSeq (initialPermList n) (seq.take (m - (s + 1)))).length = n :=
      applyFlipSeq_length (fun w hw ↦ hvalid w (List.mem_of_mem_take hw))
        (by simp [initialPermList_def])
    have hstep_eq : applyFlipSeq (initialPermList n) (seq.take (m - s)) =
        applyFlipVector (applyFlipSeq (initialPermList n) (seq.take (m - (s + 1))))
          seq[m - 1 - s] := by
      rw [htake2]; simp [applyFlipSeq_def]
    rw [hstep_eq, applyFlipVector_involutive hv hlen]

/-- Reversing `seq` (`mirrorSeq`) preserves `IsValidHalfTurnSeq n`. -/
theorem isValidHalfTurnSeq_mirrorSeq {n : ℕ} {seq : FlipSeq}
    (hseq : IsValidHalfTurnSeq n seq) :
    IsValidHalfTurnSeq n (mirrorSeq seq) := by
  rw [isValidHalfTurnSeq_def, isValidHalfTurnSeqFrom_iff_steps] at hseq ⊢
  rcases hseq with ⟨hall_v, hall_app, hall_fin⟩
  have hvalid : ∀ v ∈ seq, IsValidFlipVector n v := fun v hv ↦ (hall_v v hv).1
  have hstep_map := applyFlipSeq_mirrorSeq_take hvalid hall_fin
  refine ⟨fun v hv ↦ hall_v v (List.mem_reverse.mp hv), ?_, ?_⟩
  · intro s hs
    simp only [mirrorSeq_def, List.length_reverse] at hs
    have hget : (mirrorSeq seq)[s]! = seq[seq.length - 1 - s]! := by
      rw [mirrorSeq_def, getElem!_pos _ s (by simp [hs]), List.getElem_reverse,
        getElem!_pos seq _ (by omega)]
    rw [hget, hstep_map s (Nat.le_of_lt hs)]
    set s' := seq.length - 1 - s
    have hs'_lt : s' < seq.length := by omega
    have hv := hvalid seq[s'] (List.getElem_mem hs'_lt)
    have happ_s'_raw := hall_app s' hs'_lt
    rw [getElem!_pos seq s' hs'_lt] at happ_s'_raw ⊢
    set L := applyFlipSeq (initialPermList n) (seq.take s')
    have hperm_L : L.Perm (initialPermList n) :=
      applyFlipSeq_perm (fun w hw ↦ hvalid w (List.mem_of_mem_take hw)) _
    have hlen_L : L.length = n := hperm_L.length_eq.trans (by simp [initialPermList_def])
    have hsucc : applyFlipSeq (initialPermList n) (seq.take (seq.length - s)) =
        applyFlipVector L seq[s'] := by
      have heq : seq.length - s = s' + 1 := by omega
      rw [heq, List.take_add_one, List.getElem?_eq_getElem hs'_lt]
      simp only [Option.toList_some, applyFlipSeq_def, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      rfl
    rw [hsucc]
    intro lr hlr idx hidx
    have hlr_b := hv.2.2 lr hlr
    obtain ⟨j', hj', rfl⟩ := List.mem_iff_getElem.mp hidx
    rw [List.length_drop, List.length_range] at hj'
    rw [List.getElem_drop, List.getElem_range]
    have hlen_fv : (applyFlipVector L seq[s']).length = n := applyFlipVector_length hv hlen_L
    rw [getElem!_pos _ (lr.1 + j') (by simp [hlen_fv]; omega),
      getElem!_pos _ (lr.1 + j' + 1) (by simp [hlen_fv]; omega),
      List.getElem_map, List.getElem_map,
      ← getElem!_pos (applyFlipVector L seq[s']) (lr.1 + j') (by omega),
      ← getElem!_pos (applyFlipVector L seq[s']) (lr.1 + j' + 1) (by omega),
      applyFlipVector_getElem! hv hlen_L (by omega),
      applyFlipVector_getElem! hv hlen_L (by omega),
      flipIndex_eq_sub_of_mem hv.2.1 hlr (by omega),
      flipIndex_eq_sub_of_mem hv.2.1 hlr (by omega)]
    have happ_s' := happ_s'_raw lr hlr (lr.1 + lr.2 - (lr.1 + j' + 1)) (by
      rw [List.mem_iff_getElem]
      refine ⟨lr.2 - (lr.1 + j' + 1), ?_, ?_⟩
      · rw [List.length_drop, List.length_range]; omega
      · rw [List.getElem_drop, List.getElem_range]; omega)
    have hidx_eq : lr.1 + lr.2 - (lr.1 + j' + 1) + 1 = lr.1 + lr.2 - (lr.1 + j') := by omega
    rw [hidx_eq] at happ_s'
    have hL_lt : L[lr.1 + lr.2 - (lr.1 + j')]! < n := List.mem_range.mp (hperm_L.mem_iff.mp (by
      rw [getElem!_pos L _ (by omega)]; exact List.getElem_mem _))
    omega
  · have hlast := hstep_map (mirrorSeq seq).length (by simp [mirrorSeq_def])
    rw [List.take_length] at hlast
    have h0 : applyFlipSeq (initialPermList n) (seq.take (seq.length - (mirrorSeq seq).length)) =
        initialPermList n := by
      simp [mirrorSeq_def, applyFlipSeq_def]
    rw [h0] at hlast
    rw [hlast]
    refine List.ext_getElem (by simp [initialPermList_def, finalPermList_def]) fun i hi1 hi2 ↦ ?_
    simp only [initialPermList_def, finalPermList_def, List.getElem_map, List.getElem_range,
      List.getElem_reverse, List.length_range] at hi1 ⊢

end PermutationAction

end Papers.arxiv_2610_38864
