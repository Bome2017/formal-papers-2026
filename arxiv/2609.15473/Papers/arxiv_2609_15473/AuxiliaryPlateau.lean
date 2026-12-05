module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Castillo, S. Sadigova, "The lower
   envelope of ultraspherical polynomials", arXiv:2609.15473, https://arxiv.org/abs/2609.15473.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_15473/README.md.
-/

public import Papers.arxiv_2609_15473.AuxiliaryConnection
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Upper Bounds for the Auxiliary Recurrence Polynomials

Formalizes the auxiliary polynomial upper bounds on `[0, π / 2] ∩ [0, 4 * π * lam / c]` from
K. Castillo and S. Sadigova, *"The lower envelope of ultraspherical polynomials"*
(`arXiv:2609.15473`):

* Exceptional low-degree bounds at `lam = 1 / 2` for `0 < K ≤ 6`:
  `exceptional_auxiliary_degree_four`, `exceptional_auxiliary_degree_four_lt` on `[0, 1]`, and
  `exceptional_auxiliary_degree_five`, `exceptional_auxiliary_degree_five_lt` on `[0, 1 / 2]`.
* The `lam = 1 / 2` plateau upper bound `legendre_plateau` (`auxW K (1 / 2) N (Real.cos θ) ≤ 1`
  for `0 ≤ θ ≤ min (π / 2) (2 * π / K)` and `-1 ≤ N`) and strict degree-one bound
  `auxW_half_one_lt`, proved by combining a rotation convex-combination representation for initial
  degrees with a two-step quadratic energy dissipation estimate for later degrees.
* Transfer to general `1 / 2 ≤ lam` via the positive connection formula:
  `auxiliary_upper_bound` (`auxW c lam N (Real.cos θ) ≤ 1`) and `auxiliary_strict_upper_bound`
  (`auxW c lam N (Real.cos θ) < 1` for `1 / 2 < lam`, `0 < θ`, and `1 ≤ N`).
-/

@[expose] public section

noncomputable section

open Finset

namespace Papers.arxiv_2609_15473

section ExceptionalDegrees

private lemma auxW_half_step {K : ℝ} (hK : 0 < K) (n : ℕ) (x : ℝ) :
    (K + n + 1) * auxW K (1 / 2) (n + 1 : ℕ) x =
      (2 * K + 2 * n + 1) * x * auxW K (1 / 2) n x -
        (K + n) * auxW K (1 / 2) ((n : ℤ) - 1) x := by
  have h := auxW_recurrence hK (by norm_num : (0 : ℝ) < 1 / 2) n x
  rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; rfl]
  linear_combination h

private def polyH4 (K x : ℝ) : ℝ :=
  (2 * x * (4 * x ^ 2 + 2 * x - 1)) * K ^ 3 +
    (44 * x ^ 3 + 24 * x ^ 2 - 9 * x + 1) * K ^ 2 +
    (62 * x ^ 3 + 41 * x ^ 2 - 7 * x + 4) * K +
    (21 * x ^ 3 + 21 * x ^ 2 + 3 * x + 3)

private def polyH5 (K x : ℝ) : ℝ :=
  (2 * x - 1) * (2 * x + 1) * (4 * x ^ 2 + 2 * x - 1) * K ^ 4 +
    (160 * x ^ 4 + 84 * x ^ 3 - 76 * x ^ 2 - 19 * x + 11) * K ^ 3 +
    (520 * x ^ 4 + 298 * x ^ 3 - 226 * x ^ 2 - 58 * x + 41) * K ^ 2 +
    (600 * x ^ 4 + 411 * x ^ 3 - 209 * x ^ 2 - 62 * x + 58) * K +
    (189 * x ^ 4 + 189 * x ^ 3 - 21 * x ^ 2 - 21 * x + 24)

private lemma cleared_auxW_four_and_five {K : ℝ} (hK : 0 < K) (x : ℝ) :
    (K + 1) * (K + 2) * (K + 3) * (K + 4) * (1 - auxW K (1 / 2) 4 x) =
      (2 * K + 5) * (1 - x) * polyH4 K x ∧
    (K + 1) * (K + 2) * (K + 3) * (K + 4) * (K + 5) * (1 - auxW K (1 / 2) 5 x) =
      (2 * K + 5) * (1 - x) * polyH5 K x := by
  set P1 : ℝ := (2 * K + 1) * x - K
  set P2 : ℝ := (2 * K + 3) * x * P1 - (K + 1) ^ 2
  set P3 : ℝ := (2 * K + 5) * x * P2 - (K + 2) ^ 2 * P1
  set P4 : ℝ := (2 * K + 7) * x * P3 - (K + 3) ^ 2 * P2
  set P5 : ℝ := (2 * K + 9) * x * P4 - (K + 4) ^ 2 * P3
  have h1 : (K + 1) * auxW K (1 / 2) 1 x = P1 := by
    rw [auxW_one]; field_simp [(by linarith : K + 2 * (1 / 2 : ℝ) ≠ 0)]; dsimp [P1]; ring
  have h2 : (K + 1) * (K + 2) * auxW K (1 / 2) 2 x = P2 := by
    have hs := auxW_half_step hK 1 x
    rw [show (((1 : ℕ) : ℤ) - 1) = 0 by norm_num, auxW_zero, mul_one] at hs
    have hs' : (K + 2) * auxW K (1 / 2) 2 x =
        (2 * K + 3) * x * auxW K (1 / 2) 1 x - (K + 1) := by linear_combination hs
    calc (K + 1) * (K + 2) * auxW K (1 / 2) 2 x
        = (2 * K + 3) * x * ((K + 1) * auxW K (1 / 2) 1 x) - (K + 1) ^ 2 := by
          rw [mul_assoc (K + 1), hs']; ring
      _ = P2 := by rw [h1]
  have h3 : (K + 1) * (K + 2) * (K + 3) * auxW K (1 / 2) 3 x = P3 := by
    have hs := auxW_half_step hK 2 x
    rw [show (((2 : ℕ) : ℤ) - 1) = 1 by norm_num] at hs
    have hs' : (K + 3) * auxW K (1 / 2) 3 x =
        (2 * K + 5) * x * auxW K (1 / 2) 2 x - (K + 2) * auxW K (1 / 2) 1 x := by
      linear_combination hs
    calc (K + 1) * (K + 2) * (K + 3) * auxW K (1 / 2) 3 x
        = (2 * K + 5) * x * ((K + 1) * (K + 2) * auxW K (1 / 2) 2 x) -
            (K + 2) ^ 2 * ((K + 1) * auxW K (1 / 2) 1 x) := by
          rw [mul_assoc ((K + 1) * (K + 2)), hs']; ring
      _ = P3 := by rw [h2, h1]
  have h4 : (K + 1) * (K + 2) * (K + 3) * (K + 4) * auxW K (1 / 2) 4 x = P4 := by
    have hs := auxW_half_step hK 3 x
    rw [show (((3 : ℕ) : ℤ) - 1) = 2 by norm_num] at hs
    have hs' : (K + 4) * auxW K (1 / 2) 4 x =
        (2 * K + 7) * x * auxW K (1 / 2) 3 x - (K + 3) * auxW K (1 / 2) 2 x := by
      linear_combination hs
    calc (K + 1) * (K + 2) * (K + 3) * (K + 4) * auxW K (1 / 2) 4 x
        = (2 * K + 7) * x * ((K + 1) * (K + 2) * (K + 3) * auxW K (1 / 2) 3 x) -
            (K + 3) ^ 2 * ((K + 1) * (K + 2) * auxW K (1 / 2) 2 x) := by
          rw [mul_assoc ((K + 1) * (K + 2) * (K + 3)), hs']; ring
      _ = P4 := by rw [h3, h2]
  have h5 : (K + 1) * (K + 2) * (K + 3) * (K + 4) * (K + 5) * auxW K (1 / 2) 5 x = P5 := by
    have hs := auxW_half_step hK 4 x
    rw [show (((4 : ℕ) : ℤ) - 1) = 3 by norm_num] at hs
    have hs' : (K + 5) * auxW K (1 / 2) 5 x =
        (2 * K + 9) * x * auxW K (1 / 2) 4 x - (K + 4) * auxW K (1 / 2) 3 x := by
      linear_combination hs
    calc (K + 1) * (K + 2) * (K + 3) * (K + 4) * (K + 5) * auxW K (1 / 2) 5 x
        = (2 * K + 9) * x * ((K + 1) * (K + 2) * (K + 3) * (K + 4) * auxW K (1 / 2) 4 x) -
            (K + 4) ^ 2 * ((K + 1) * (K + 2) * (K + 3) * auxW K (1 / 2) 3 x) := by
          rw [mul_assoc ((K + 1) * (K + 2) * (K + 3) * (K + 4)), hs']; ring
      _ = P5 := by rw [h4, h3]
  refine ⟨?_, ?_⟩
  · rw [mul_sub, mul_one, h4]; dsimp [P4, P3, P2, P1, polyH4]; ring
  · rw [mul_sub, mul_one, h5]; dsimp [P5, P4, P3, P2, P1, polyH5]; ring

private lemma polyH4_pos {K x : ℝ} (hK0 : 0 < K) (hK6 : K ≤ 6) (hx0 : 0 ≤ x) :
    0 < polyH4 K x := by
  set h3 : ℝ := 2 * x * (4 * x ^ 2 + 2 * x - 1)
  set h2 : ℝ := 44 * x ^ 3 + 24 * x ^ 2 - 9 * x + 1
  set h1 : ℝ := 62 * x ^ 3 + 41 * x ^ 2 - 7 * x + 4
  set h0 : ℝ := 21 * x ^ 3 + 21 * x ^ 2 + 3 * x + 3
  have hh2 : 0 < h2 := by have := sq_nonneg (x - 3 / 16); dsimp [h2]; nlinarith
  have hh1 : 0 < h1 := by have := sq_nonneg (x - 7 / 82); dsimp [h1]; nlinarith
  have hh0 : 0 < h0 := by dsimp [h0]; nlinarith
  have hb3 : 0 < 216 * h3 + 36 * h2 + 6 * h1 + h0 := by
    set u : ℝ := 7 * x - 1
    have hu : -1 ≤ u := by dsimp [u]; linarith
    have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
    have hid : 343 * (216 * h3 + 36 * h2 + 6 * h1 + h0) =
        3 * (u ^ 2 * (1235 * u + 8360) + (30 * u + 108)) := by dsimp [u, h3, h2, h1, h0]; ring
    nlinarith
  set t : ℝ := K / 6
  have ht0 : 0 < t := by dsimp [t]; positivity
  have ht1 : 0 ≤ 1 - t := by dsimp [t]; linarith
  rw [show polyH4 K x = t ^ 3 * (216 * h3 + 36 * h2 + 6 * h1 + h0) +
      t ^ 2 * (1 - t) * (36 * h2 + 12 * h1 + 3 * h0) +
      t * (1 - t) ^ 2 * (6 * h1 + 3 * h0) + (1 - t) ^ 3 * h0 by
    dsimp [polyH4, t, h3, h2, h1, h0]; ring]
  positivity

private lemma polyH5_pos {K x : ℝ} (hK0 : 0 < K) (hK6 : K ≤ 6) (hx0 : 0 ≤ x) :
    0 < polyH5 K x := by
  set g4 : ℝ := (2 * x - 1) * (2 * x + 1) * (4 * x ^ 2 + 2 * x - 1)
  set g3 : ℝ := 160 * x ^ 4 + 84 * x ^ 3 - 76 * x ^ 2 - 19 * x + 11
  set g2 : ℝ := 520 * x ^ 4 + 298 * x ^ 3 - 226 * x ^ 2 - 58 * x + 41
  set g1 : ℝ := 600 * x ^ 4 + 411 * x ^ 3 - 209 * x ^ 2 - 62 * x + 58
  set g0 : ℝ := 189 * x ^ 4 + 189 * x ^ 3 - 21 * x ^ 2 - 21 * x + 24
  set v : ℝ := 5 * x - 2
  have hv2 : 0 ≤ v ^ 2 := sq_nonneg v
  have hg3 : 0 < g3 := by
    have hq1 : 0 < 32 * (5 * x) ^ 2 + 212 * (5 * x) + 333 := by positivity
    have hq2 : 0 < 7 * v ^ 2 + 37 * v + 89 := by have := sq_nonneg (v + 37 / 14); linarith
    have hid : 125 * g3 = v ^ 2 * (32 * (5 * x) ^ 2 + 212 * (5 * x) + 333) +
        (7 * v ^ 2 + 37 * v + 89) := by dsimp [g3, v]; ring
    nlinarith
  have hg2 : 0 < g2 := by
    have := sq_nonneg (x - 1 / 4)
    have hid : g2 - 3 * g3 = 40 * x ^ 4 + 46 * x ^ 3 + 2 * x ^ 2 - x + 8 := by dsimp [g2, g3]; ring
    nlinarith [sq_nonneg x]
  have hg1 : 0 < g1 := by
    have := sq_nonneg (x - 5 / 38)
    have hid : g1 - 3 * g3 = 120 * x ^ 4 + 159 * x ^ 3 + 19 * x ^ 2 - 5 * x + 25 := by
      dsimp [g1, g3]; ring
    nlinarith [sq_nonneg x]
  have hg0 : 0 < g0 := by
    have := sq_nonneg (x - 1 / 55)
    have hid : g0 - g3 = 29 * x ^ 4 + 105 * x ^ 3 + 55 * x ^ 2 - 2 * x + 13 := by
      dsimp [g0, g3]; ring
    nlinarith [sq_nonneg x]
  have hb4 : 0 < 1296 * g4 + 216 * g3 + 36 * g2 + 6 * g1 + g0 := by
    have hq1 : 0 < 5187 * (5 * x) ^ 2 + 34713 * (5 * x) + 54826 := by positivity
    have hq2 : 0 < 2953 * v ^ 2 + 15789 * v + 30462 := by
      have := sq_nonneg (v + 15789 / 5906); linarith
    have hid : 125 * (1296 * g4 + 216 * g3 + 36 * g2 + 6 * g1 + g0) =
        3 * (v ^ 2 * (5187 * (5 * x) ^ 2 + 34713 * (5 * x) + 54826) +
          (2953 * v ^ 2 + 15789 * v + 30462)) := by dsimp [v, g4, g3, g2, g1, g0]; ring
    nlinarith
  set t : ℝ := K / 6
  have ht0 : 0 < t := by dsimp [t]; positivity
  have ht1 : 0 ≤ 1 - t := by dsimp [t]; linarith
  rw [show polyH5 K x = t ^ 4 * (1296 * g4 + 216 * g3 + 36 * g2 + 6 * g1 + g0) +
      t ^ 3 * (1 - t) * (216 * g3 + 72 * g2 + 18 * g1 + 4 * g0) +
      t ^ 2 * (1 - t) ^ 2 * (36 * g2 + 18 * g1 + 6 * g0) +
      t * (1 - t) ^ 3 * (6 * g1 + 4 * g0) + (1 - t) ^ 4 * g0 by
    dsimp [polyH5, t, g4, g3, g2, g1, g0]; ring]
  positivity

/-- Exceptional degree-four upper bound: for `0 < K ≤ 6` and `0 ≤ x ≤ 1`,
`auxW K (1 / 2) 4 x ≤ 1`. -/
theorem exceptional_auxiliary_degree_four {K x : ℝ} (hK0 : 0 < K) (hK6 : K ≤ 6)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    auxW K (1 / 2) 4 x ≤ 1 := by
  have hrhs : 0 ≤ (2 * K + 5) * (1 - x) * polyH4 K x :=
    mul_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hx1)) (polyH4_pos hK0 hK6 hx0).le
  rw [← (cleared_auxW_four_and_five hK0 x).1] at hrhs
  linarith [nonneg_of_mul_nonneg_right hrhs
    (by positivity : 0 < (K + 1) * (K + 2) * (K + 3) * (K + 4))]

/-- Strict exceptional degree-four upper bound: for `0 < K ≤ 6` and `0 ≤ x < 1`,
`auxW K (1 / 2) 4 x < 1`. -/
theorem exceptional_auxiliary_degree_four_lt {K x : ℝ} (hK0 : 0 < K) (hK6 : K ≤ 6)
    (hx0 : 0 ≤ x) (hx1 : x < 1) :
    auxW K (1 / 2) 4 x < 1 := by
  have hrhs : 0 < (2 * K + 5) * (1 - x) * polyH4 K x :=
    mul_pos (mul_pos (by linarith) (sub_pos.mpr hx1)) (polyH4_pos hK0 hK6 hx0)
  rw [← (cleared_auxW_four_and_five hK0 x).1] at hrhs
  linarith [pos_of_mul_pos_right hrhs
    (by positivity : 0 ≤ (K + 1) * (K + 2) * (K + 3) * (K + 4))]

/-- Strict exceptional degree-five upper bound: for `0 < K ≤ 6` and `0 ≤ x ≤ 1 / 2`,
`auxW K (1 / 2) 5 x < 1`. -/
theorem exceptional_auxiliary_degree_five_lt {K x : ℝ} (hK0 : 0 < K) (hK6 : K ≤ 6)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    auxW K (1 / 2) 5 x < 1 := by
  have hrhs : 0 < (2 * K + 5) * (1 - x) * polyH5 K x :=
    mul_pos (mul_pos (by linarith) (by linarith)) (polyH5_pos hK0 hK6 hx0)
  rw [← (cleared_auxW_four_and_five hK0 x).2] at hrhs
  linarith [pos_of_mul_pos_right hrhs
    (by positivity : 0 ≤ (K + 1) * (K + 2) * (K + 3) * (K + 4) * (K + 5))]

/-- Exceptional degree-five upper bound: for `0 < K ≤ 6` and `0 ≤ x ≤ 1 / 2`,
`auxW K (1 / 2) 5 x ≤ 1`. -/
theorem exceptional_auxiliary_degree_five {K x : ℝ} (hK0 : 0 < K) (hK6 : K ≤ 6)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    auxW K (1 / 2) 5 x ≤ 1 :=
  (exceptional_auxiliary_degree_five_lt hK0 hK6 hx0 hx1).le

end ExceptionalDegrees

section RotationEstimate

private lemma cos_lt_one_of_pos_of_le_pi {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi) :
    Real.cos θ < 1 := by
  rw [← Real.cos_zero]
  exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ0.le, hθpi⟩ hθ0

private def rotVec (θ : ℝ) (m : ℤ) : ℝ × ℝ :=
  (Real.cos ((m + 1 / 2 : ℝ) * θ), -Real.sin ((m + 1 / 2 : ℝ) * θ))

private def rotStep (θ ρ : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos θ * v.1 + Real.sin θ * (ρ * v.2),
    -Real.sin θ * v.1 + Real.cos θ * (ρ * v.2))

private lemma rotStep_add (θ ρ : ℝ) (u v : ℝ × ℝ) :
    rotStep θ ρ (u + v) = rotStep θ ρ u + rotStep θ ρ v := by
  ext <;> simp [rotStep] <;> ring

private lemma rotStep_smul (θ ρ c : ℝ) (v : ℝ × ℝ) :
    rotStep θ ρ (c • v) = c • rotStep θ ρ v := by
  ext <;> simp [rotStep] <;> ring

private lemma rotStep_rotVec (θ ρ : ℝ) (m : ℤ) :
    rotStep θ ρ (rotVec θ m) =
      ((1 + ρ) / 2) • rotVec θ (m + 1) + ((1 - ρ) / 2) • rotVec θ (-m) := by
  set φ : ℝ := ((m : ℝ) + 1 / 2) * θ
  have h1 : (((m + 1 : ℤ) : ℝ) + 1 / 2) * θ = φ + θ := by dsimp [φ]; push_cast; ring
  have h2 : (((-m : ℤ) : ℝ) + 1 / 2) * θ = θ - φ := by dsimp [φ]; push_cast; ring
  ext
  · simp only [rotStep, rotVec, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    rw [h1, h2, Real.cos_add, Real.cos_sub]; ring
  · simp only [rotStep, rotVec, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rw [h1, h2, Real.sin_add, Real.sin_sub]; ring

private def phaseVec (K θ : ℝ) (n : ℕ) : ℝ × ℝ :=
  (Real.sin θ * auxW K (1 / 2) n (Real.cos θ),
    Real.cos θ * auxW K (1 / 2) n (Real.cos θ) - auxW K (1 / 2) ((n : ℤ) - 1) (Real.cos θ))

private lemma phaseVec_zero (K θ : ℝ) :
    phaseVec K θ 0 = (2 * Real.sin (θ / 2)) • rotVec θ 0 := by
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h := Real.sin_two_mul (θ / 2)
    rwa [show 2 * (θ / 2) = θ by ring] at h
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h1 := Real.cos_two_mul' (θ / 2)
    have h2 := Real.cos_sq_add_sin_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h1
    linear_combination h1 + h2
  ext
  · simp only [phaseVec, rotVec, Nat.cast_zero, auxW_zero, mul_one, Prod.smul_fst, smul_eq_mul,
      Int.cast_zero, zero_add]
    rw [show (1 / 2 : ℝ) * θ = θ / 2 by ring, hsin]
  · simp only [phaseVec, rotVec, Nat.cast_zero, auxW_zero, mul_one, show (0 : ℤ) - 1 = -1 by rfl,
      auxW_neg_one, Prod.smul_snd, smul_eq_mul, Int.cast_zero, zero_add]
    rw [show (1 / 2 : ℝ) * θ = θ / 2 by ring, hcos]; ring

private lemma phaseVec_succ {K : ℝ} (hK : 0 < K) (θ : ℝ) (n : ℕ) :
    phaseVec K θ (n + 1) = rotStep θ ((K + n) / (K + n + 1)) (phaseVec K θ n) := by
  set x : ℝ := Real.cos θ
  set σ : ℝ := Real.sin θ
  set q0 : ℝ := auxW K (1 / 2) n x
  set q1 : ℝ := auxW K (1 / 2) ((n : ℤ) + 1) x
  set qm : ℝ := auxW K (1 / 2) ((n : ℤ) - 1) x
  set s : ℝ := K + n
  have hs : s + 1 ≠ 0 := by dsimp [s]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hrec : (s + 1) * q1 = (2 * s + 1) * x * q0 - s * qm := by
    have h := auxW_half_step hK n x
    rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; rfl] at h
    dsimp [s, q1, q0, qm]
    linear_combination h
  have hq1 : q1 = x * q0 + (s / (s + 1)) * (x * q0 - qm) := by
    field_simp [hs]
    linear_combination hrec
  have htrig : x ^ 2 + σ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  ext
  · simp only [phaseVec, rotStep, show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; rfl]
    change σ * q1 = x * (σ * q0) + σ * ((s / (s + 1)) * (x * q0 - qm))
    rw [hq1]; ring
  · simp only [phaseVec, rotStep, show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; rfl,
      add_sub_cancel_right]
    change x * q1 - q0 = -σ * (σ * q0) + x * ((s / (s + 1)) * (x * q0 - qm))
    have hq0 : (x ^ 2 - 1) * q0 = -σ ^ 2 * q0 := by linear_combination q0 * htrig
    rw [hq1]
    calc x * (x * q0 + s / (s + 1) * (x * q0 - qm)) - q0
        = (x ^ 2 - 1) * q0 + x * (s / (s + 1) * (x * q0 - qm)) := by ring
      _ = -σ ^ 2 * q0 + x * (s / (s + 1) * (x * q0 - qm)) := by rw [hq0]
      _ = -σ * (σ * q0) + x * (s / (s + 1) * (x * q0 - qm)) := by ring

private lemma sum_Icc_rotStep {M : ℤ} (θ ρ : ℝ) (f : ℤ → ℝ × ℝ) :
    rotStep θ ρ (∑ m ∈ Finset.Icc (-M - 1) M, f m) =
      ∑ m ∈ Finset.Icc (-M - 1) M, rotStep θ ρ (f m) := by
  classical
  induction Finset.Icc (-M - 1) M using Finset.induction_on with
  | empty => ext <;> simp [rotStep]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, rotStep_add, ih]

private lemma sum_Icc_shift_add_one {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℤ → M) :
    (∑ k ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ) - 1) ((n + 1 : ℕ) : ℤ),
      if k - 1 ∈ Finset.Icc (-(n : ℤ) - 1) (n : ℤ) then f (k - 1) else 0) =
    ∑ m ∈ Finset.Icc (-(n : ℤ) - 1) (n : ℤ), f m := by
  classical
  set In : Finset ℤ := Finset.Icc (-(n : ℤ) - 1) (n : ℤ)
  set In1 : Finset ℤ := Finset.Icc (-((n + 1 : ℕ) : ℤ) - 1) ((n + 1 : ℕ) : ℤ)
  have hsub : In.image (· + 1) ⊆ In1 := by
    intro k hk; rw [Finset.mem_image] at hk; rcases hk with ⟨m, hm, rfl⟩
    simp only [In, In1, Finset.mem_Icc] at hm ⊢; omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun a _ b _ (h : a + 1 = b + 1) ↦ by omega)]
    exact Finset.sum_congr rfl fun m hm ↦ by rw [add_sub_cancel_right, ite_eq_left hm]
  · intro k _ hnk
    rw [ite_eq_right (fun hmem ↦ hnk (Finset.mem_image.mpr ⟨k - 1, hmem, sub_add_cancel k 1⟩))]

private lemma sum_Icc_shift_neg {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℤ → M) :
    (∑ k ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ) - 1) ((n + 1 : ℕ) : ℤ),
      if -k ∈ Finset.Icc (-(n : ℤ) - 1) (n : ℤ) then f (-k) else 0) =
    ∑ m ∈ Finset.Icc (-(n : ℤ) - 1) (n : ℤ), f m := by
  classical
  set In : Finset ℤ := Finset.Icc (-(n : ℤ) - 1) (n : ℤ)
  set In1 : Finset ℤ := Finset.Icc (-((n + 1 : ℕ) : ℤ) - 1) ((n + 1 : ℕ) : ℤ)
  have hsub : In.image Neg.neg ⊆ In1 := by
    intro k hk; rw [Finset.mem_image] at hk; rcases hk with ⟨m, hm, rfl⟩
    simp only [In, In1, Finset.mem_Icc] at hm ⊢; omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun a _ b _ (h : -a = -b) ↦ by omega)]
    exact Finset.sum_congr rfl fun m hm ↦ by rw [neg_neg, ite_eq_left hm]
  · intro k _ hnk
    rw [ite_eq_right (fun hmem ↦ hnk (Finset.mem_image.mpr ⟨-k, hmem, neg_neg k⟩))]

private lemma phaseVec_convex_comb {K : ℝ} (hK : 0 < K) (θ : ℝ) (n : ℕ) :
    ∃ w : ℤ → ℝ,
      (∀ m ∈ Finset.Icc (-(n : ℤ) - 1) (n : ℤ), 0 ≤ w m) ∧
      (∑ m ∈ Finset.Icc (-(n : ℤ) - 1) (n : ℤ), w m = 1) ∧
      phaseVec K θ n =
        (2 * Real.sin (θ / 2)) • ∑ m ∈ Finset.Icc (-(n : ℤ) - 1) (n : ℤ), w m • rotVec θ m := by
  classical
  induction n with
  | zero =>
    refine ⟨fun m ↦ if m = 0 then 1 else 0, ?_, ?_, ?_⟩
    · intro m _; change 0 ≤ if m = 0 then 1 else 0; split_ifs <;> norm_num
    · rw [Nat.cast_zero, show Finset.Icc (-0 - 1 : ℤ) 0 = {-1, 0} by decide,
        Finset.sum_pair (by decide)]
      norm_num
    · rw [phaseVec_zero, Nat.cast_zero, show Finset.Icc (-0 - 1 : ℤ) 0 = {-1, 0} by decide,
        Finset.sum_pair (by decide)]
      simp
  | succ n ih =>
    rcases ih with ⟨w, hw_nn, hw_sum, hw_eq⟩
    set ρ : ℝ := (K + n) / (K + n + 1)
    have hρ0 : 0 ≤ ρ := by dsimp [ρ]; positivity
    have hρ1 : ρ ≤ 1 := by
      dsimp [ρ]; rw [div_le_one (by linarith [Nat.cast_nonneg (α := ℝ) n])]; linarith
    set In : Finset ℤ := Finset.Icc (-(n : ℤ) - 1) (n : ℤ)
    set In1 : Finset ℤ := Finset.Icc (-((n + 1 : ℕ) : ℤ) - 1) ((n + 1 : ℕ) : ℤ)
    let w' : ℤ → ℝ := fun k ↦
      ((1 + ρ) / 2) * (if k - 1 ∈ In then w (k - 1) else 0) +
      ((1 - ρ) / 2) * (if -k ∈ In then w (-k) else 0)
    refine ⟨w', ?_, ?_, ?_⟩
    · intro k _
      have h1 : 0 ≤ (if k - 1 ∈ In then w (k - 1) else 0) := by
        split_ifs with h; exacts [hw_nn _ h, le_rfl]
      have h2 : 0 ≤ (if -k ∈ In then w (-k) else 0) := by
        split_ifs with h; exacts [hw_nn _ h, le_rfl]
      exact add_nonneg (mul_nonneg (by linarith) h1) (mul_nonneg (by linarith) h2)
    · change ∑ k ∈ In1, w' k = 1
      simp only [w', Finset.sum_add_distrib]
      rw [← Finset.mul_sum, ← Finset.mul_sum, sum_Icc_shift_add_one n w,
        sum_Icc_shift_neg n w, hw_sum]
      ring
    · change phaseVec K θ (n + 1) = (2 * Real.sin (θ / 2)) • ∑ k ∈ In1, w' k • rotVec θ k
      have hsum_vec : (∑ k ∈ In1, w' k • rotVec θ k) =
          ∑ m ∈ In, w m • rotStep θ ρ (rotVec θ m) := by
        have hsplit : (∑ k ∈ In1, w' k • rotVec θ k) =
            ((1 + ρ) / 2) • (∑ k ∈ In1, (if k - 1 ∈ In then w (k - 1) • rotVec θ k else 0)) +
            ((1 - ρ) / 2) • (∑ k ∈ In1, (if -k ∈ In then w (-k) • rotVec θ k else 0)) := by
          simp only [w', add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
          congr 2
          · exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
          · exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
        have hs1 : (∑ k ∈ In1, (if k - 1 ∈ In then w (k - 1) • rotVec θ k else 0)) =
            ∑ m ∈ In, w m • rotVec θ (m + 1) := by
          rw [show (∑ k ∈ In1, (if k - 1 ∈ In then w (k - 1) • rotVec θ k else 0)) =
              ∑ k ∈ In1, (if k - 1 ∈ In then w (k - 1) • rotVec θ (k - 1 + 1) else 0) from
            Finset.sum_congr rfl fun k _ ↦ by rw [sub_add_cancel]]
          exact sum_Icc_shift_add_one n (fun m ↦ w m • rotVec θ (m + 1))
        have hs2 : (∑ k ∈ In1, (if -k ∈ In then w (-k) • rotVec θ k else 0)) =
            ∑ m ∈ In, w m • rotVec θ (-m) := by
          rw [show (∑ k ∈ In1, (if -k ∈ In then w (-k) • rotVec θ k else 0)) =
              ∑ k ∈ In1, (if -k ∈ In then w (-k) • rotVec θ (-(-k)) else 0) from
            Finset.sum_congr rfl fun k _ ↦ by rw [neg_neg]]
          exact sum_Icc_shift_neg n (fun m ↦ w m • rotVec θ (-m))
        rw [hsplit, hs1, hs2]
        simp only [rotStep_rotVec, smul_add, Finset.sum_add_distrib, smul_smul]
        refine congrArg₂ (· + ·) ?_ ?_
        · rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun m _ ↦ by rw [smul_smul, mul_comm]
        · rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun m _ ↦ by rw [smul_smul, mul_comm]
      have hstep_sum : rotStep θ ρ (∑ m ∈ In, w m • rotVec θ m) =
          ∑ m ∈ In, w m • rotStep θ ρ (rotVec θ m) := by
        rw [sum_Icc_rotStep]
        exact Finset.sum_congr rfl fun m _ ↦ rotStep_smul θ ρ (w m) (rotVec θ m)
      rw [phaseVec_succ hK, hw_eq, rotStep_smul, hstep_sum, hsum_vec]

private lemma cos_half_add_le_cos_half {θ : ℝ} (hθ0 : 0 < θ) {n : ℕ}
    (hn : ((n : ℝ) + 1) * θ ≤ 2 * Real.pi) {m : ℤ}
    (hm : m ∈ Finset.Icc (-(n : ℤ) - 1) (n : ℤ)) :
    Real.cos ((m + 1 / 2 : ℝ) * θ) ≤ Real.cos (θ / 2) := by
  rw [Finset.mem_Icc] at hm
  have hm_lo : -((n : ℝ) + 1) ≤ (m : ℝ) := by
    have : -((n : ℤ) + 1) ≤ m := by omega
    exact_mod_cast this
  have hm_hi : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm.2
  have habs_lo : 1 / 2 ≤ |(m : ℝ) + 1 / 2| := by
    rcases le_or_gt 0 m with hm0 | hm0
    · have hm0' : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
      rw [abs_of_neg (by linarith)]; linarith
  have habs_hi : |(m : ℝ) + 1 / 2| ≤ (n : ℝ) + 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  set φ : ℝ := |(m : ℝ) + 1 / 2| * θ
  have hφ_lo : θ / 2 ≤ φ := by dsimp [φ]; nlinarith
  have hφ_hi : φ ≤ 2 * Real.pi - θ / 2 := by dsimp [φ]; nlinarith
  have hcos_abs : Real.cos ((m + 1 / 2 : ℝ) * θ) = Real.cos φ := by
    rw [← Real.cos_abs ((m + 1 / 2 : ℝ) * θ), abs_mul, abs_of_pos hθ0]
  rw [hcos_abs]
  rcases le_or_gt φ Real.pi with hpi | hpi
  · exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hpi hφ_lo
  · rw [← Real.cos_two_pi_sub φ]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)

private lemma auxW_le_one_of_mul_theta_le {K θ : ℝ} (hK : 0 < K) (hθ0 : 0 < θ)
    (hθpi : θ ≤ Real.pi / 2) {n : ℕ} (hn : ((n : ℝ) + 1) * θ ≤ 2 * Real.pi) :
    auxW K (1 / 2) n (Real.cos θ) ≤ 1 := by
  rcases phaseVec_convex_comb hK θ n with ⟨w, hw_nn, hw_sum, hw_eq⟩
  have hfst := congrArg Prod.fst hw_eq
  simp only [phaseVec, Prod.smul_fst, smul_eq_mul, Prod.fst_sum] at hfst
  have hsin_half : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsum_le : (∑ m ∈ Finset.Icc (-(n : ℤ) - 1) (n : ℤ),
      w m * Real.cos ((m + 1 / 2 : ℝ) * θ)) ≤ Real.cos (θ / 2) := by
    calc (∑ m ∈ Finset.Icc (-(n : ℤ) - 1) (n : ℤ),
            w m * Real.cos ((m + 1 / 2 : ℝ) * θ))
        ≤ ∑ m ∈ Finset.Icc (-(n : ℤ) - 1) (n : ℤ), w m * Real.cos (θ / 2) :=
          Finset.sum_le_sum fun m hm ↦
            mul_le_mul_of_nonneg_left (cos_half_add_le_cos_half hθ0 hn hm) (hw_nn m hm)
      _ = (∑ m ∈ Finset.Icc (-(n : ℤ) - 1) (n : ℤ), w m) * Real.cos (θ / 2) := by
          rw [← Finset.sum_mul]
      _ = Real.cos (θ / 2) := by rw [hw_sum, one_mul]
  have hsin2 : 2 * Real.sin (θ / 2) * Real.cos (θ / 2) = Real.sin θ := by
    have h := (Real.sin_two_mul (θ / 2)).symm
    rwa [show 2 * (θ / 2) = θ by ring] at h
  have hprod_le : Real.sin θ * auxW K (1 / 2) n (Real.cos θ) ≤ Real.sin θ := by
    calc Real.sin θ * auxW K (1 / 2) n (Real.cos θ)
        = (2 * Real.sin (θ / 2)) *
            ∑ m ∈ Finset.Icc (-(n : ℤ) - 1) (n : ℤ), (w m • rotVec θ m).1 := hfst
      _ = (2 * Real.sin (θ / 2)) *
            ∑ m ∈ Finset.Icc (-(n : ℤ) - 1) (n : ℤ),
              w m * Real.cos ((m + 1 / 2 : ℝ) * θ) := by rfl
      _ ≤ (2 * Real.sin (θ / 2)) * Real.cos (θ / 2) :=
          mul_le_mul_of_nonneg_left hsum_le (by linarith)
      _ = Real.sin θ := hsin2
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  exact le_of_mul_le_mul_left (by simpa using hprod_le) hsin

end RotationEstimate

section ProductConvexity

private lemma prod_range_le_of_le {n : ℕ} {f g : ℕ → ℝ}
    (hf0 : ∀ i < n, 0 ≤ f i) (hfg : ∀ i < n, f i ≤ g i) :
    ∏ i ∈ Finset.range n, f i ≤ ∏ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    refine mul_le_mul (ih (fun i hi ↦ hf0 i (by omega)) (fun i hi ↦ hfg i (by omega)))
      (hfg n (Nat.lt_succ_self n)) (hf0 n (Nat.lt_succ_self n)) ?_
    exact Finset.prod_nonneg fun i hi ↦ by
      rw [Finset.mem_range] at hi
      exact le_trans (hf0 i (by omega)) (hfg i (by omega))

private lemma aux_prod_range_le_one {n : ℕ} {f : ℕ → ℝ}
    (hf0 : ∀ i < n, 0 ≤ f i) (hf1 : ∀ i < n, f i ≤ 1) :
    ∏ i ∈ Finset.range n, f i ≤ 1 := by
  simpa using prod_range_le_of_le hf0 hf1

private lemma prod_one_sub_mul_unit_le {n : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {c : ℕ → ℝ} (hc0 : ∀ i < n, 0 ≤ c i) (hc1 : ∀ i < n, c i ≤ 1) :
    ∏ i ∈ Finset.range n, (1 - c i * t) ≤
      1 - (1 - ∏ i ∈ Finset.range n, (1 - c i)) * t := by
  induction n with
  | zero => simp
  | succ n ih =>
    set P : ℝ := ∏ i ∈ Finset.range n, (1 - c i * t)
    set Q : ℝ := ∏ i ∈ Finset.range n, (1 - c i)
    have hP0 : 0 ≤ P := Finset.prod_nonneg fun i hi ↦ by
      have hi' : i < n := Finset.mem_range.mp hi
      have hct : c i * t ≤ 1 := by nlinarith [hc1 i (by omega)]
      linarith
    have hQ0 : 0 ≤ Q := Finset.prod_nonneg fun i hi ↦
      sub_nonneg.mpr (hc1 i (by rw [Finset.mem_range] at hi; omega))
    have hQ1 : Q ≤ 1 := aux_prod_range_le_one
      (fun i hi ↦ sub_nonneg.mpr (hc1 i (by omega)))
      (fun i hi ↦ sub_le_self 1 (hc0 i (by omega)))
    have hcn0 : 0 ≤ c n := hc0 n (Nat.lt_succ_self n)
    have hcn1 : c n ≤ 1 := hc1 n (Nat.lt_succ_self n)
    have hcnt : 0 ≤ 1 - c n * t := by nlinarith
    have ih' := ih (fun i hi ↦ hc0 i (by omega)) (fun i hi ↦ hc1 i (by omega))
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hmul := mul_le_mul_of_nonneg_right ih' hcnt
    have hrem : 0 ≤ c n * (1 - Q) * t * (1 - t) := by
      have h1Q : 0 ≤ 1 - Q := sub_nonneg.mpr hQ1
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
      positivity
    calc P * (1 - c n * t)
        ≤ (1 - (1 - Q) * t) * (1 - c n * t) := hmul
      _ = 1 - (1 - Q * (1 - c n)) * t - c n * (1 - Q) * t * (1 - t) := by ring
      _ ≤ 1 - (1 - Q * (1 - c n)) * t := by linarith

private lemma prod_one_sub_mul_le {n : ℕ} {b y : ℝ} (hb : 0 < b) (hy0 : 0 ≤ y) (hyb : y ≤ b)
    {a : ℕ → ℝ} (ha0 : ∀ i < n, 0 ≤ a i) (hab : ∀ i < n, a i * b ≤ 1) :
    ∏ i ∈ Finset.range n, (1 - a i * y) ≤
      1 - ((1 - ∏ i ∈ Finset.range n, (1 - a i * b)) / b) * y := by
  have hunit := prod_one_sub_mul_unit_le (div_nonneg hy0 hb.le) (div_le_one_of_le₀ hyb hb.le)
    (fun i hi ↦ mul_nonneg (ha0 i hi) hb.le) hab
  have hL : (∏ i ∈ Finset.range n, (1 - a i * y)) =
      ∏ i ∈ Finset.range n, (1 - (a i * b) * (y / b)) :=
    Finset.prod_congr rfl fun i _ ↦ by field_simp [hb.ne']
  have hR : ((1 - ∏ i ∈ Finset.range n, (1 - a i * b)) / b) * y =
      (1 - ∏ i ∈ Finset.range n, (1 - a i * b)) * (y / b) := by ring
  rw [hL, hR]
  exact hunit

private lemma even_energy_bound_of_prod_le {θ b : ℝ} (hb : 0 < b)
    (hy_le : 1 - Real.cos θ ≤ b) {M : ℕ} {c : ℕ → ℝ}
    (hc0 : ∀ j < M, 0 ≤ c j) (hc_b : ∀ j < M, c j * b ≤ 1)
    (hprod : ∏ j ∈ Finset.range M, (1 - c j * b) ≤ 1 - b / 2) :
    2 * (1 - Real.cos θ) * ∏ j ∈ Finset.range M, (1 - (1 - Real.cos θ) * c j) ≤
      (Real.sin θ) ^ 2 := by
  set y : ℝ := 1 - Real.cos θ
  have hy0 : 0 ≤ y := sub_nonneg.mpr (Real.cos_le_one θ)
  have hconv := prod_one_sub_mul_le hb hy0 hy_le hc0 hc_b
  have hlin : 1 - ((1 - ∏ j ∈ Finset.range M, (1 - c j * b)) / b) * y ≤ 1 - y / 2 := by
    have hdiv : 1 / 2 ≤ (1 - ∏ j ∈ Finset.range M, (1 - c j * b)) / b := by
      rw [le_div_iff₀ hb]; linarith
    nlinarith
  have hprod_y : (∏ j ∈ Finset.range M, (1 - y * c j)) ≤ 1 - y / 2 := by
    rw [show (∏ j ∈ Finset.range M, (1 - y * c j)) = ∏ j ∈ Finset.range M, (1 - c j * y) from
      Finset.prod_congr rfl fun j _ ↦ by ring]
    exact le_trans hconv hlin
  have hsin2 : (Real.sin θ) ^ 2 = 2 * y * (1 - y / 2) := by
    have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    dsimp [y]; linear_combination htrig
  rw [hsin2]
  exact mul_le_mul_of_nonneg_left hprod_y (by linarith)

private lemma odd_energy_bound_of_prod_le {θ b d0 : ℝ} (hb : 0 < b)
    (hy_le : 1 - Real.cos θ ≤ b) (hd0 : 0 ≤ d0) (hd0_b : d0 * b ≤ 1)
    {M : ℕ} {c : ℕ → ℝ} (hc0 : ∀ j < M, 0 ≤ c j) (hc_b : ∀ j < M, c j * b ≤ 1)
    (hprod : (1 - d0 * b) * ∏ j ∈ Finset.range M, (1 - c j * b) ≤ 1 - b / 2) :
    2 * (1 - Real.cos θ) * (1 - (1 - Real.cos θ) * d0) *
      ∏ j ∈ Finset.range M, (1 - (1 - Real.cos θ) * c j) ≤ (Real.sin θ) ^ 2 := by
  set y : ℝ := 1 - Real.cos θ
  have hy0 : 0 ≤ y := sub_nonneg.mpr (Real.cos_le_one θ)
  let a : ℕ → ℝ := fun i ↦ if i = 0 then d0 else c (i - 1)
  have ha0 : ∀ i < M + 1, 0 ≤ a i := fun i hi ↦ by
    cases i with
    | zero => simpa [a] using hd0
    | succ j => simpa [a] using hc0 j (by omega)
  have ha_b : ∀ i < M + 1, a i * b ≤ 1 := fun i hi ↦ by
    cases i with
    | zero => simpa [a] using hd0_b
    | succ j => simpa [a] using hc_b j (by omega)
  have hconv := prod_one_sub_mul_le hb hy0 hy_le ha0 ha_b
  have hsplit : ∀ t : ℝ,
      (1 - d0 * t) * (∏ j ∈ Finset.range M, (1 - c j * t)) =
      ∏ i ∈ Finset.range (M + 1), (1 - a i * t) := by
    intro t; rw [Finset.prod_range_succ', mul_comm]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_tsub_cancel_right, a]
  rw [hsplit b] at hprod
  have hlin : 1 - ((1 - ∏ i ∈ Finset.range (M + 1), (1 - a i * b)) / b) * y ≤ 1 - y / 2 := by
    have hdiv : 1 / 2 ≤ (1 - ∏ i ∈ Finset.range (M + 1), (1 - a i * b)) / b := by
      rw [le_div_iff₀ hb]; linarith
    nlinarith
  have hprod_y : (1 - y * d0) * ∏ j ∈ Finset.range M, (1 - y * c j) ≤ 1 - y / 2 := by
    have heq : (1 - y * d0) * ∏ j ∈ Finset.range M, (1 - y * c j) =
        (1 - d0 * y) * ∏ j ∈ Finset.range M, (1 - c j * y) := by
      rw [show 1 - y * d0 = 1 - d0 * y by ring]
      exact congrArg _ (Finset.prod_congr rfl fun j _ ↦ by ring)
    rw [heq, hsplit y]
    exact le_trans hconv hlin
  have hsin2 : (Real.sin θ) ^ 2 = 2 * y * (1 - y / 2) := by
    have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    dsimp [y]; linear_combination htrig
  rw [hsin2, mul_assoc (2 * y)]
  exact mul_le_mul_of_nonneg_left hprod_y (by linarith)

end ProductConvexity

section EnergyDissipation

private def rho (s : ℝ) : ℝ := s / (s + 1)

private def delta (s : ℝ) : ℝ := 1 - (rho s) ^ 2

private lemma delta_eq {s : ℝ} (hs : 0 < s) :
    delta s = (2 * s + 1) / (s + 1) ^ 2 := by
  rw [delta, rho]; field_simp [(by linarith : s + 1 ≠ 0)]; ring

private lemma delta_pos {s : ℝ} (hs : 0 < s) : 0 < delta s := by
  rw [delta_eq hs]; positivity

private lemma delta_le_one (s : ℝ) : delta s ≤ 1 := by
  rw [delta]; exact sub_le_self 1 (sq_nonneg _)

private lemma delta_antitone {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (h12 : s₁ ≤ s₂) :
    delta s₂ ≤ delta s₁ := by
  have hs₂ : 0 < s₂ := lt_of_lt_of_le hs₁ h12
  rw [delta_eq hs₁, delta_eq hs₂, div_le_div_iff₀ (by positivity) (by positivity)]
  have hdiff : (2 * s₁ + 1) * (s₂ + 1) ^ 2 - (2 * s₂ + 1) * (s₁ + 1) ^ 2 =
      (s₂ - s₁) * (2 * s₁ * s₂ + s₁ + s₂) := by ring
  have hpos : 0 ≤ (s₂ - s₁) * (2 * s₁ * s₂ + s₁ + s₂) :=
    mul_nonneg (sub_nonneg.mpr h12) (by nlinarith)
  linarith

private lemma one_sub_delta_le {s : ℝ} (hs : 0 < s) :
    1 - delta s ≤ s / (s + 2) := by
  rw [delta_eq hs, one_sub_div (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  have hdiff : s * (s + 1) ^ 2 - ((s + 1) ^ 2 - (2 * s + 1)) * (s + 2) = s := by ring
  linarith

private lemma two_div_le_delta {s : ℝ} (hs : 0 < s) :
    2 / (s + 2) ≤ delta s := by
  rw [delta_eq hs, div_le_div_iff₀ (by positivity) (by positivity)]
  have hdiff : (2 * s + 1) * (s + 2) - 2 * (s + 1) ^ 2 = s := by ring
  linarith

private def energy (K θ : ℝ) (n : ℕ) : ℝ :=
  (phaseVec K θ n).1 ^ 2 + (phaseVec K θ n).2 ^ 2

private lemma energy_succ {K : ℝ} (hK : 0 < K) (θ : ℝ) (n : ℕ) :
    energy K θ (n + 1) = energy K θ n - delta (K + n) * (phaseVec K θ n).2 ^ 2 := by
  rw [energy, phaseVec_succ hK, rotStep]
  simp only [energy, delta, rho]
  have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  calc (Real.cos θ * (phaseVec K θ n).1 +
          Real.sin θ * ((K + n) / (K + n + 1) * (phaseVec K θ n).2)) ^ 2 +
        (-Real.sin θ * (phaseVec K θ n).1 +
          Real.cos θ * ((K + n) / (K + n + 1) * (phaseVec K θ n).2)) ^ 2
      = (Real.cos θ ^ 2 + Real.sin θ ^ 2) *
          ((phaseVec K θ n).1 ^ 2 + ((K + n) / (K + n + 1) * (phaseVec K θ n).2) ^ 2) := by ring
    _ = (phaseVec K θ n).1 ^ 2 + ((K + n) / (K + n + 1)) ^ 2 * (phaseVec K θ n).2 ^ 2 := by
          rw [htrig, one_mul, mul_pow]
    _ = (phaseVec K θ n).1 ^ 2 + (phaseVec K θ n).2 ^ 2 -
          (1 - ((K + n) / (K + n + 1)) ^ 2) * (phaseVec K θ n).2 ^ 2 := by ring

private lemma energy_antitone {K : ℝ} (hK : 0 < K) (θ : ℝ) {m n : ℕ} (hmn : m ≤ n) :
    energy K θ n ≤ energy K θ m := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = m + d := ⟨n - m, by omega⟩
  induction d with
  | zero => simp
  | succ d ih =>
    refine le_trans ?_ (ih (by omega))
    rw [← add_assoc, energy_succ hK]
    have hd : 0 < delta (K + (m + d : ℕ)) :=
      delta_pos (by linarith [Nat.cast_nonneg (α := ℝ) (m + d)])
    linarith [mul_nonneg hd.le (sq_nonneg (phaseVec K θ (m + d)).2)]

private lemma auxW_le_one_of_energy_le {K θ : ℝ} (hK : 0 < K) (hθ0 : 0 < θ)
    (hθpi : θ ≤ Real.pi / 2) {N n : ℕ} (hNn : N ≤ n)
    (hE : energy K θ N ≤ (Real.sin θ) ^ 2) :
    auxW K (1 / 2) n (Real.cos θ) ≤ 1 := by
  have h1 : (Real.sin θ * auxW K (1 / 2) n (Real.cos θ)) ^ 2 ≤ (Real.sin θ) ^ 2 :=
    le_trans (le_add_of_nonneg_right (sq_nonneg _)) (le_trans (energy_antitone hK θ hNn) hE)
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hsq : (auxW K (1 / 2) n (Real.cos θ)) ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_pos_of_pos hsin]
  exact (abs_le_of_sq_le_sq' hsq zero_le_one).2

private lemma energy_zero (K θ : ℝ) :
    energy K θ 0 = 2 * (1 - Real.cos θ) := by
  rw [energy]
  simp only [phaseVec, Nat.cast_zero, auxW_zero, mul_one, show (0 : ℤ) - 1 = -1 by rfl,
    auxW_neg_one]
  linear_combination Real.cos_sq_add_sin_sq θ

private lemma energy_one {K : ℝ} (hK : 0 < K) (θ : ℝ) :
    energy K θ 1 = 2 * (1 - Real.cos θ) * (1 - (1 - Real.cos θ) * delta K / 2) := by
  rw [energy_succ hK, energy_zero]
  simp only [phaseVec, Nat.cast_zero, auxW_zero, mul_one, show (0 : ℤ) - 1 = -1 by rfl,
    auxW_neg_one, add_zero]
  ring

private lemma weak_two_step_quad {K : ℝ} (hK : 0 < K) {θ : ℝ} (hθ0 : 0 < θ)
    (hθpi : θ ≤ Real.pi / 2) (n : ℕ) :
    (1 - Real.cos θ) * energy K θ n ≤
      (phaseVec K θ n).2 ^ 2 + (phaseVec K θ (n + 1)).2 ^ 2 := by
  set x : ℝ := Real.cos θ
  set σ : ℝ := Real.sin θ
  set y : ℝ := 1 - x
  set s : ℝ := K + n
  set u : ℝ := (phaseVec K θ n).1
  set v : ℝ := (phaseVec K θ n).2
  have hs : 0 < s := by dsimp [s]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hx0 : 0 ≤ x := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hθpi⟩
  have hx1 : x < 1 := cos_lt_one_of_pos_of_le_pi hθ0 (by linarith [Real.pi_pos])
  have hy0 : 0 < y := sub_pos.mpr hx1
  have htrig : x ^ 2 + σ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hσ2 : σ ^ 2 = y * (2 - y) := by dsimp [y]; linear_combination htrig
  have hv1 : (phaseVec K θ (n + 1)).2 = -σ * u + x * (rho s * v) := by
    rw [phaseVec_succ hK]; dsimp only [rotStep, rho, s, x, σ, u, v]
  have hid : y * (v ^ 2 + (-σ * u + x * (rho s * v)) ^ 2 - y * (u ^ 2 + v ^ 2)) =
      x * ((y * u - σ * rho s * v) ^ 2 + y * delta s * v ^ 2) := by
    rw [delta]
    have hyx : y = 1 - x := rfl
    calc y * (v ^ 2 + (-σ * u + x * (rho s * v)) ^ 2 - y * (u ^ 2 + v ^ 2))
        = y * ((σ ^ 2 - y) * u ^ 2 - 2 * σ * x * rho s * u * v +
            (1 - y + x ^ 2 * rho s ^ 2) * v ^ 2) := by ring
      _ = y * ((y * (2 - y) - y) * u ^ 2 - 2 * σ * x * rho s * u * v +
            (x + x ^ 2 * rho s ^ 2) * v ^ 2) := by rw [hσ2]; nth_rw 4 [hyx]; ring
      _ = x * ((y * u - σ * rho s * v) ^ 2 +
            (y * (1 + x * rho s ^ 2) - σ ^ 2 * rho s ^ 2) * v ^ 2) := by
          nth_rw 3 [hyx]; ring
      _ = x * ((y * u - σ * rho s * v) ^ 2 + y * (1 - rho s ^ 2) * v ^ 2) := by
          rw [hσ2]; nth_rw 2 [hyx]; ring
  have hrhs : 0 ≤ x * ((y * u - σ * rho s * v) ^ 2 + y * delta s * v ^ 2) :=
    mul_nonneg hx0 (add_nonneg (sq_nonneg _)
      (mul_nonneg (mul_nonneg hy0.le (delta_pos hs).le) (sq_nonneg _)))
  rw [← hid] at hrhs
  have hdiff := nonneg_of_mul_nonneg_right hrhs hy0
  rw [hv1, energy]; linarith

private lemma energy_add_two_weak {K : ℝ} (hK : 0 < K) {θ : ℝ} (hθ0 : 0 < θ)
    (hθpi : θ ≤ Real.pi / 2) (n : ℕ) :
    energy K θ (n + 2) ≤ (1 - (1 - Real.cos θ) * delta (K + n + 1)) * energy K θ n := by
  set s : ℝ := K + n
  have hs0 : 0 < s := by dsimp [s]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs1 : 0 < s + 1 := by linarith
  have hanti : delta (s + 1) ≤ delta s := delta_antitone hs0 (by linarith)
  have he1 : energy K θ (n + 1) = energy K θ n - delta s * (phaseVec K θ n).2 ^ 2 :=
    energy_succ hK θ n
  have he2 : energy K θ (n + 2) =
      energy K θ (n + 1) - delta (s + 1) * (phaseVec K θ (n + 1)).2 ^ 2 := by
    have h := energy_succ hK θ (n + 1)
    rw [show n + 1 + 1 = n + 2 by omega,
      show K + ((n + 1 : ℕ) : ℝ) = s + 1 by dsimp [s]; push_cast; ring] at h
    exact h
  have hquad := weak_two_step_quad hK hθ0 hθpi n
  have hterm0 : delta (s + 1) * (phaseVec K θ n).2 ^ 2 ≤ delta s * (phaseVec K θ n).2 ^ 2 :=
    mul_le_mul_of_nonneg_right hanti (sq_nonneg _)
  have hterm1 : delta (s + 1) * ((1 - Real.cos θ) * energy K θ n) ≤
      delta (s + 1) * ((phaseVec K θ n).2 ^ 2 + (phaseVec K θ (n + 1)).2 ^ 2) :=
    mul_le_mul_of_nonneg_left hquad (delta_pos hs1).le
  dsimp [s] at he1 he2 hterm0 hterm1 ⊢
  linarith

private lemma prod_telescoping_add_two (a : ℝ) (ha : 0 < a) (M : ℕ) :
    ∏ j ∈ Finset.range M, ((a + 2 * (j : ℝ)) / (a + 2 * (j : ℝ) + 2)) =
      a / (a + 2 * (M : ℝ)) := by
  induction M with
  | zero => simp [ha.ne']
  | succ M ih =>
    rw [Finset.prod_range_succ, ih]
    field_simp [(by linarith [Nat.cast_nonneg (α := ℝ) M] : a + 2 * (M : ℝ) ≠ 0),
      (by positivity : a + 2 * ((M + 1 : ℕ) : ℝ) ≠ 0)]
    push_cast; ring

private lemma energy_even_weak_le {K : ℝ} (hK : 0 < K) {θ : ℝ} (hθ0 : 0 < θ)
    (hθpi : θ ≤ Real.pi / 2) (M : ℕ) :
    energy K θ (2 * M) ≤
      2 * (1 - Real.cos θ) *
        ∏ j ∈ Finset.range M, (1 - (1 - Real.cos θ) * delta (K + 2 * (j : ℝ) + 1)) := by
  induction M with
  | zero => simp [energy_zero]
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 2 by omega, Finset.prod_range_succ]
    have hstep := energy_add_two_weak hK hθ0 hθpi (2 * M)
    have hfac : 0 ≤ 1 - (1 - Real.cos θ) * delta (K + (2 * M : ℕ) + 1) := by
      have hx0 := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hθpi⟩
      have hx1 := Real.cos_le_one θ
      have hd := delta_le_one (K + (2 * M : ℕ) + 1)
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left ih hfac
    push_cast at hstep hmul ⊢
    linarith

private lemma energy_odd_weak_le {K : ℝ} (hK : 0 < K) {θ : ℝ} (hθ0 : 0 < θ)
    (hθpi : θ ≤ Real.pi / 2) (M : ℕ) :
    energy K θ (2 * M + 1) ≤
      2 * (1 - Real.cos θ) * (1 - (1 - Real.cos θ) * (delta K / 2)) *
        ∏ j ∈ Finset.range M, (1 - (1 - Real.cos θ) * delta (K + 2 * (j : ℝ) + 2)) := by
  induction M with
  | zero =>
    simp only [mul_zero, zero_add, Finset.prod_range_zero, mul_one, energy_one hK]
    ring_nf; rfl
  | succ M ih =>
    rw [show 2 * (M + 1) + 1 = (2 * M + 1) + 2 by omega, Finset.prod_range_succ]
    have hstep := energy_add_two_weak hK hθ0 hθpi (2 * M + 1)
    have hfac : 0 ≤ 1 - (1 - Real.cos θ) * delta (K + ((2 * M + 1 : ℕ) : ℝ) + 1) := by
      have hx0 := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hθpi⟩
      have hx1 := Real.cos_le_one θ
      have hd := delta_le_one (K + ((2 * M + 1 : ℕ) : ℝ) + 1)
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left ih hfac
    have heq : delta (K + ((2 * M + 1 : ℕ) : ℝ) + 1) = delta (K + 2 * (M : ℝ) + 2) := by
      push_cast; ring_nf
    rw [heq] at hstep
    calc energy K θ (2 * M + 1 + 2)
        ≤ (1 - (1 - Real.cos θ) * delta (K + 2 * (M : ℝ) + 2)) * energy K θ (2 * M + 1) := hstep
      _ ≤ (1 - (1 - Real.cos θ) * delta (K + ((2 * M + 1 : ℕ) : ℝ) + 1)) *
            (2 * (1 - Real.cos θ) * (1 - (1 - Real.cos θ) * (delta K / 2)) *
              ∏ j ∈ Finset.range M, (1 - (1 - Real.cos θ) * delta (K + 2 * (j : ℝ) + 2))) := by
          rw [← heq]; exact hmul
      _ = 2 * (1 - Real.cos θ) * (1 - (1 - Real.cos θ) * (delta K / 2)) *
            ((∏ j ∈ Finset.range M, (1 - (1 - Real.cos θ) * delta (K + 2 * (j : ℝ) + 2))) *
              (1 - (1 - Real.cos θ) * delta (K + 2 * (M : ℝ) + 2))) := by rw [heq]; ring

private lemma energy_le_sin_sq_of_add_one_le {K : ℝ} (hK : 0 < K) {θ : ℝ} (hθ0 : 0 < θ)
    (hθpi : θ ≤ Real.pi / 2) {N : ℕ} (hN : K + 1 ≤ (N : ℝ)) :
    energy K θ N ≤ (Real.sin θ) ^ 2 := by
  have hy1 : 1 - Real.cos θ ≤ 1 := by
    linarith [Real.cos_nonneg_of_mem_Icc ⟨by linarith, hθpi⟩]
  rcases Nat.even_or_odd N with ⟨M, rfl⟩ | ⟨M, rfl⟩
  · have hE := energy_even_weak_le hK hθ0 hθpi M
    rw [show M + M = 2 * M by omega]
    let c : ℕ → ℝ := fun j ↦ delta (K + 2 * (j : ℝ) + 1)
    have hc0 : ∀ j < M, 0 ≤ c j := fun j _ ↦
      (delta_pos (by linarith [Nat.cast_nonneg (α := ℝ) j])).le
    have hc1 : ∀ j < M, c j * 1 ≤ 1 := fun j _ ↦ by rw [mul_one]; exact delta_le_one _
    have hprod : (∏ j ∈ Finset.range M, (1 - c j * 1)) ≤ 1 - 1 / 2 := by
      calc (∏ j ∈ Finset.range M, (1 - c j * 1))
          ≤ ∏ j ∈ Finset.range M, ((K + 1 + 2 * (j : ℝ)) / (K + 1 + 2 * (j : ℝ) + 2)) := by
            refine prod_range_le_of_le (fun j hj ↦ sub_nonneg.mpr (hc1 j hj)) fun j _ ↦ ?_
            dsimp [c]; rw [mul_one, show K + 2 * (j : ℝ) + 1 = K + 1 + 2 * (j : ℝ) by ring]
            exact one_sub_delta_le (by linarith [Nat.cast_nonneg (α := ℝ) j])
        _ = (K + 1) / (K + 1 + 2 * (M : ℝ)) := prod_telescoping_add_two (K + 1) (by linarith) M
        _ ≤ 1 - 1 / 2 := by
            rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
              div_le_div_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) M]) (by norm_num)]
            push_cast at hN; linarith
    exact le_trans hE (even_energy_bound_of_prod_le one_pos hy1 hc0 hc1 hprod)
  · have hE := energy_odd_weak_le hK hθ0 hθpi M
    let c : ℕ → ℝ := fun j ↦ delta (K + 2 * (j : ℝ) + 2)
    have hc0 : ∀ j < M, 0 ≤ c j := fun j _ ↦
      (delta_pos (by linarith [Nat.cast_nonneg (α := ℝ) j])).le
    have hc1 : ∀ j < M, c j * 1 ≤ 1 := fun j _ ↦ by rw [mul_one]; exact delta_le_one _
    have hd0 : 0 ≤ delta K / 2 := div_nonneg (delta_pos hK).le (by norm_num)
    have hd0_1 : (delta K / 2) * 1 ≤ 1 := by linarith [delta_le_one K]
    have hprod : (1 - (delta K / 2) * 1) * ∏ j ∈ Finset.range M, (1 - c j * 1) ≤ 1 - 1 / 2 := by
      rw [mul_one]
      have hfirst : 1 - delta K / 2 ≤ (K + 1) / (K + 2) := by
        have hd := two_div_le_delta hK
        have heq : (K + 1) / (K + 2) = 1 - (2 / (K + 2)) / 2 := by
          field_simp [(by linarith : K + 2 ≠ 0)]; ring
        linarith
      have hrest : (∏ j ∈ Finset.range M, (1 - c j * 1)) ≤
          (K + 2) / (K + 2 + 2 * (M : ℝ)) := by
        calc (∏ j ∈ Finset.range M, (1 - c j * 1))
            ≤ ∏ j ∈ Finset.range M, ((K + 2 + 2 * (j : ℝ)) / (K + 2 + 2 * (j : ℝ) + 2)) := by
              refine prod_range_le_of_le (fun j hj ↦ sub_nonneg.mpr (hc1 j hj)) fun j _ ↦ ?_
              dsimp [c]; rw [mul_one, show K + 2 * (j : ℝ) + 2 = K + 2 + 2 * (j : ℝ) by ring]
              exact one_sub_delta_le (by linarith [Nat.cast_nonneg (α := ℝ) j])
          _ = (K + 2) / (K + 2 + 2 * (M : ℝ)) := prod_telescoping_add_two (K + 2) (by linarith) M
      have hrest_nn : 0 ≤ ∏ j ∈ Finset.range M, (1 - c j * 1) :=
        Finset.prod_nonneg fun j hj ↦ sub_nonneg.mpr (hc1 j (Finset.mem_range.mp hj))
      calc (1 - delta K / 2) * ∏ j ∈ Finset.range M, (1 - c j * 1)
          ≤ ((K + 1) / (K + 2)) * ((K + 2) / (K + 2 + 2 * (M : ℝ))) :=
            mul_le_mul hfirst hrest hrest_nn (by positivity)
        _ = (K + 1) / (K + 2 + 2 * (M : ℝ)) := by
            field_simp [(by linarith : K + 2 ≠ 0),
              (by linarith [Nat.cast_nonneg (α := ℝ) M] : K + 2 + 2 * (M : ℝ) ≠ 0)]
        _ ≤ 1 - 1 / 2 := by
            rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
              div_le_div_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) M]) (by norm_num)]
            push_cast at hN; linarith
    exact le_trans hE (odd_energy_bound_of_prod_le one_pos hy1 hd0 hd0_1 hc0 hc1 hprod)

end EnergyDissipation

section StrongEnergyAndPlateau

private lemma strong_two_step_quad {s x σ u v : ℝ} (hs : 0 < s) (hx_half : 1 / 2 ≤ x)
    (hx1 : x < 1) (htrig : x ^ 2 + σ ^ 2 = 1) :
    (2 * (s + 2) / (2 * s + 3)) * (1 - x) * (u ^ 2 + v ^ 2) ≤
      v ^ 2 + (-σ * u + x * (rho s * v)) ^ 2 := by
  set y : ℝ := 1 - x
  set c : ℝ := 2 * (s + 2) / (2 * s + 3)
  set A : ℝ := y * (x - 1 / (2 * s + 3))
  set B : ℝ := -σ * x * rho s
  set C : ℝ := 1 + x ^ 2 * (rho s) ^ 2 - c * y
  have hy0 : 0 < y := sub_pos.mpr hx1
  have h2s3 : (0 : ℝ) < 2 * s + 3 := by linarith
  have hs1 : (0 : ℝ) < s + 1 := by linarith
  have hA0 : 0 < A := by
    have hx_sub : 0 < x - 1 / (2 * s + 3) := by
      have hle : 1 / (2 * s + 3) < 1 / 2 := by rw [div_lt_div_iff₀ h2s3 (by norm_num)]; linarith
      linarith
    exact mul_pos hy0 hx_sub
  have hσ2 : σ ^ 2 = y * (1 + x) := by dsimp [y]; linear_combination htrig
  have hid1 : A * (v ^ 2 + (-σ * u + x * (rho s * v)) ^ 2 - c * y * (u ^ 2 + v ^ 2)) =
      (A * u + B * v) ^ 2 + (A * C - B ^ 2) * v ^ 2 := by
    have hcoeff : A * C - B ^ 2 =
        A * (1 + x ^ 2 * (rho s) ^ 2 - c * y) - σ ^ 2 * x ^ 2 * (rho s) ^ 2 := by
      dsimp [C, B]; ring
    have hu2 : A * (σ ^ 2 - c * y) = A ^ 2 := by
      have hsc : σ ^ 2 - c * y = y * (x - 1 / (2 * s + 3)) := by
        rw [hσ2]; dsimp [c]; field_simp [h2s3.ne']; ring
      rw [hsc]; dsimp [A]; ring
    calc A * (v ^ 2 + (-σ * u + x * (rho s * v)) ^ 2 - c * y * (u ^ 2 + v ^ 2))
        = A * (σ ^ 2 - c * y) * u ^ 2 + 2 * A * (-σ * x * rho s) * u * v +
            A * (1 + x ^ 2 * (rho s) ^ 2 - c * y) * v ^ 2 := by ring
      _ = A ^ 2 * u ^ 2 + 2 * A * B * u * v + (B ^ 2 + (A * C - B ^ 2)) * v ^ 2 := by
          rw [hu2, hcoeff]; dsimp [B]; ring
      _ = (A * u + B * v) ^ 2 + (A * C - B ^ 2) * v ^ 2 := by ring
  have hid2 : A * C - B ^ 2 =
      y * ((3 * s ^ 2 + 5 * s + 1) / (2 * (s + 1) ^ 2 * (2 * s + 3) ^ 2) +
        ((4 * s ^ 3 + 17 * s ^ 2 + 20 * s + 5) / ((s + 1) ^ 2 * (2 * s + 3) ^ 2)) *
          (x - 1 / 2) + c * delta s * (x - 1 / 2) ^ 2) := by
    have hB2 : B ^ 2 = σ ^ 2 * x ^ 2 * (rho s) ^ 2 := by dsimp [B]; ring
    dsimp [A, C, c]; rw [hB2, hσ2, delta, rho]
    have hyx : y = 1 - x := rfl
    rw [hyx]; field_simp [h2s3.ne', hs1.ne']; ring
  have hdet : 0 ≤ A * C - B ^ 2 := by
    rw [hid2]
    have hx_sub : 0 ≤ x - 1 / 2 := sub_nonneg.mpr hx_half
    have hc_pos : 0 < c := by dsimp [c]; positivity
    have hd_pos : 0 < delta s := delta_pos hs
    positivity
  have hprod : 0 ≤ A * (v ^ 2 + (-σ * u + x * (rho s * v)) ^ 2 - c * y * (u ^ 2 + v ^ 2)) := by
    rw [hid1]; exact add_nonneg (sq_nonneg _) (mul_nonneg hdet (sq_nonneg _))
  linarith [nonneg_of_mul_nonneg_right hprod hA0]

private lemma energy_add_two_strong {K : ℝ} (hK : 0 < K) {θ : ℝ} (hθ0 : 0 < θ)
    (hθpi : θ ≤ Real.pi / 2) (hx_half : 1 / 2 ≤ Real.cos θ) (n : ℕ) :
    energy K θ (n + 2) ≤ (1 - 2 * (1 - Real.cos θ) / (K + n + 2)) * energy K θ n := by
  set s : ℝ := K + n
  have hs0 : 0 < s := by dsimp [s]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs1 : 0 < s + 1 := by linarith
  have hs2 : 0 < s + 2 := by linarith
  have hanti : delta (s + 1) ≤ delta s := delta_antitone hs0 (by linarith)
  have he1 : energy K θ (n + 1) = energy K θ n - delta s * (phaseVec K θ n).2 ^ 2 :=
    energy_succ hK θ n
  have he2 : energy K θ (n + 2) =
      energy K θ (n + 1) - delta (s + 1) * (phaseVec K θ (n + 1)).2 ^ 2 := by
    have h := energy_succ hK θ (n + 1)
    rw [show n + 1 + 1 = n + 2 by omega,
      show K + ((n + 1 : ℕ) : ℝ) = s + 1 by dsimp [s]; push_cast; ring] at h
    exact h
  have hv1 : (phaseVec K θ (n + 1)).2 =
      -Real.sin θ * (phaseVec K θ n).1 + Real.cos θ * (rho s * (phaseVec K θ n).2) := by
    rw [phaseVec_succ hK]; dsimp only [rotStep, rho, s]
  have hx1 : Real.cos θ < 1 := cos_lt_one_of_pos_of_le_pi hθ0 (by linarith [Real.pi_pos])
  have hquad := strong_two_step_quad hs0 hx_half hx1 (Real.cos_sq_add_sin_sq θ)
    (u := (phaseVec K θ n).1) (v := (phaseVec K θ n).2)
  rw [← hv1] at hquad
  have hterm0 : delta (s + 1) * (phaseVec K θ n).2 ^ 2 ≤ delta s * (phaseVec K θ n).2 ^ 2 :=
    mul_le_mul_of_nonneg_right hanti (sq_nonneg _)
  have hterm1 : delta (s + 1) * ((2 * (s + 2) / (2 * s + 3)) * (1 - Real.cos θ) *
        ((phaseVec K θ n).1 ^ 2 + (phaseVec K θ n).2 ^ 2)) ≤
      delta (s + 1) * ((phaseVec K θ n).2 ^ 2 + (phaseVec K θ (n + 1)).2 ^ 2) :=
    mul_le_mul_of_nonneg_left hquad (delta_pos hs1).le
  have hcd : delta (s + 1) * (2 * (s + 2) / (2 * s + 3)) = 2 / (s + 2) := by
    rw [delta_eq hs1]; field_simp [(by linarith : 2 * s + 3 ≠ 0), hs2.ne']; ring
  have hE : ((phaseVec K θ n).1 ^ 2 + (phaseVec K θ n).2 ^ 2) = energy K θ n := rfl
  rw [hE] at hterm1
  have hmul_assoc : delta (s + 1) * ((2 * (s + 2) / (2 * s + 3)) * (1 - Real.cos θ) *
        energy K θ n) = (2 * (1 - Real.cos θ) / (s + 2)) * energy K θ n := by
    calc delta (s + 1) * ((2 * (s + 2) / (2 * s + 3)) * (1 - Real.cos θ) * energy K θ n)
        = (delta (s + 1) * (2 * (s + 2) / (2 * s + 3))) * (1 - Real.cos θ) * energy K θ n := by ring
      _ = (2 / (s + 2)) * (1 - Real.cos θ) * energy K θ n := by rw [hcd]
      _ = (2 * (1 - Real.cos θ) / (s + 2)) * energy K θ n := by ring
  rw [hmul_assoc] at hterm1
  dsimp [s] at he1 he2 hterm0 hterm1 ⊢
  linarith

private lemma energy_even_strong_le {K : ℝ} (hK : 0 < K) {θ : ℝ} (hθ0 : 0 < θ)
    (hθpi : θ ≤ Real.pi / 2) (hx_half : 1 / 2 ≤ Real.cos θ) (M : ℕ) :
    energy K θ (2 * M) ≤
      2 * (1 - Real.cos θ) *
        ∏ j ∈ Finset.range M, (1 - (1 - Real.cos θ) * (2 / (K + 2 * (j : ℝ) + 2))) := by
  induction M with
  | zero => simp [energy_zero]
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 2 by omega, Finset.prod_range_succ]
    have hstep := energy_add_two_strong hK hθ0 hθpi hx_half (2 * M)
    have hfac : 0 ≤ 1 - (1 - Real.cos θ) * (2 / (K + 2 * (M : ℝ) + 2)) := by
      have hy1 : 1 - Real.cos θ ≤ 1 / 2 := by linarith
      have hden : (1 : ℝ) ≤ K + 2 * (M : ℝ) + 2 := by
        linarith [Nat.cast_nonneg (α := ℝ) M]
      have hdiv : (1 - Real.cos θ) * (2 / (K + 2 * (M : ℝ) + 2)) ≤ 1 := by
        rw [mul_div_assoc', div_le_one (by linarith)]; linarith
      linarith
    have heq : 2 * (1 - Real.cos θ) / (K + (2 * M : ℕ) + 2) =
        (1 - Real.cos θ) * (2 / (K + 2 * (M : ℝ) + 2)) := by push_cast; ring
    rw [heq] at hstep
    calc energy K θ (2 * M + 2)
        ≤ (1 - (1 - Real.cos θ) * (2 / (K + 2 * (M : ℝ) + 2))) * energy K θ (2 * M) := hstep
      _ ≤ (1 - (1 - Real.cos θ) * (2 / (K + 2 * (M : ℝ) + 2))) *
            (2 * (1 - Real.cos θ) *
              ∏ j ∈ Finset.range M, (1 - (1 - Real.cos θ) * (2 / (K + 2 * (j : ℝ) + 2)))) :=
          mul_le_mul_of_nonneg_left ih hfac
      _ = 2 * (1 - Real.cos θ) *
            ((∏ j ∈ Finset.range M, (1 - (1 - Real.cos θ) * (2 / (K + 2 * (j : ℝ) + 2)))) *
              (1 - (1 - Real.cos θ) * (2 / (K + 2 * (M : ℝ) + 2)))) := by ring

private lemma energy_odd_strong_le {K : ℝ} (hK : 0 < K) {θ : ℝ} (hθ0 : 0 < θ)
    (hθpi : θ ≤ Real.pi / 2) (hx_half : 1 / 2 ≤ Real.cos θ) (M : ℕ) :
    energy K θ (2 * M + 1) ≤
      2 * (1 - Real.cos θ) * (1 - (1 - Real.cos θ) * (delta K / 2)) *
        ∏ j ∈ Finset.range M, (1 - (1 - Real.cos θ) * (2 / (K + 2 * (j : ℝ) + 3))) := by
  induction M with
  | zero =>
    simp only [mul_zero, zero_add, Finset.prod_range_zero, mul_one, energy_one hK]
    ring_nf; rfl
  | succ M ih =>
    rw [show 2 * (M + 1) + 1 = (2 * M + 1) + 2 by omega, Finset.prod_range_succ]
    have hstep := energy_add_two_strong hK hθ0 hθpi hx_half (2 * M + 1)
    have hfac : 0 ≤ 1 - (1 - Real.cos θ) * (2 / (K + 2 * (M : ℝ) + 3)) := by
      have hden : (1 : ℝ) ≤ K + 2 * (M : ℝ) + 3 := by
        linarith [Nat.cast_nonneg (α := ℝ) M]
      have hdiv : (1 - Real.cos θ) * (2 / (K + 2 * (M : ℝ) + 3)) ≤ 1 := by
        rw [mul_div_assoc', div_le_one (by linarith)]; linarith
      linarith
    have heq : 2 * (1 - Real.cos θ) / (K + ((2 * M + 1 : ℕ) : ℝ) + 2) =
        (1 - Real.cos θ) * (2 / (K + 2 * (M : ℝ) + 3)) := by push_cast; ring
    rw [heq] at hstep
    calc energy K θ (2 * M + 1 + 2)
        ≤ (1 - (1 - Real.cos θ) * (2 / (K + 2 * (M : ℝ) + 3))) * energy K θ (2 * M + 1) := hstep
      _ ≤ (1 - (1 - Real.cos θ) * (2 / (K + 2 * (M : ℝ) + 3))) *
            (2 * (1 - Real.cos θ) * (1 - (1 - Real.cos θ) * (delta K / 2)) *
              ∏ j ∈ Finset.range M, (1 - (1 - Real.cos θ) * (2 / (K + 2 * (j : ℝ) + 3)))) :=
          mul_le_mul_of_nonneg_left ih hfac
      _ = 2 * (1 - Real.cos θ) * (1 - (1 - Real.cos θ) * (delta K / 2)) *
            ((∏ j ∈ Finset.range M, (1 - (1 - Real.cos θ) * (2 / (K + 2 * (j : ℝ) + 3)))) *
              (1 - (1 - Real.cos θ) * (2 / (K + 2 * (M : ℝ) + 3)))) := by ring

private def compFactor (k : ℕ) : ℝ :=
  (2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 3)

private def compC (M : ℕ) : ℝ :=
  ∏ j ∈ Finset.range M, compFactor (M + j)

private lemma compFactor_pos (k : ℕ) : 0 < compFactor k := by
  rw [compFactor]; positivity

private lemma compC_nonneg (M : ℕ) : 0 ≤ compC M :=
  Finset.prod_nonneg fun j _ ↦ (compFactor_pos (M + j)).le

private lemma compC_three : compC 3 = 320 / 429 := by
  rw [compC, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_zero]
  simp only [compFactor]; norm_num

private lemma compC_shift_prod (M : ℕ) :
    (∏ j ∈ Finset.range M, compFactor (M + 1 + j)) * compFactor M =
      compC M * compFactor (2 * M) := by
  induction M with
  | zero => simp [compC]
  | succ M _ =>
    have hL : (∏ j ∈ Finset.range (M + 1), compFactor (M + 1 + 1 + j)) =
        (∏ j ∈ Finset.range M, compFactor (M + 2 + j)) * compFactor (2 * M + 2) := by
      rw [Finset.prod_range_succ]
      refine congrArg₂ (· * ·)
        (Finset.prod_congr rfl fun j _ ↦ congrArg compFactor (by omega))
        (congrArg compFactor (by omega))
    have hR : compC (M + 1) =
        (∏ j ∈ Finset.range M, compFactor (M + 2 + j)) * compFactor (M + 1) := by
      rw [compC, Finset.prod_range_succ', add_zero]
      exact congrArg₂ (· * ·)
        (Finset.prod_congr rfl fun j _ ↦ congrArg compFactor (by omega)) rfl
    rw [show 2 * (M + 1) = 2 * M + 2 by omega, hL, hR]; ring

private lemma compC_succ_le {M : ℕ} (hM : 1 ≤ M) : compC (M + 1) ≤ compC M := by
  have h1 : compC (M + 1) =
      (∏ j ∈ Finset.range M, compFactor (M + 1 + j)) * compFactor (2 * M + 1) := by
    rw [compC, Finset.prod_range_succ, show M + 1 + M = 2 * M + 1 by omega]
  have h2 := compC_shift_prod M
  have hfacM : 0 < compFactor M := compFactor_pos M
  have hratio : compFactor (2 * M) * compFactor (2 * M + 1) ≤ compFactor M := by
    simp only [compFactor]; push_cast
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hdiff : (2 * (M : ℝ) + 2) * ((2 * (2 * (M : ℝ)) + 3) * (2 * (2 * (M : ℝ) + 1) + 3)) -
        (2 * (2 * (M : ℝ)) + 2) * (2 * (2 * (M : ℝ) + 1) + 2) * (2 * (M : ℝ) + 3) =
        6 * (M : ℝ) + 6 := by ring
    linarith
  have hmul : compC (M + 1) * compFactor M =
      compC M * (compFactor (2 * M) * compFactor (2 * M + 1)) := by
    calc compC (M + 1) * compFactor M
        = ((∏ j ∈ Finset.range M, compFactor (M + 1 + j)) * compFactor M) *
            compFactor (2 * M + 1) := by rw [h1]; ring
      _ = compC M * (compFactor (2 * M) * compFactor (2 * M + 1)) := by rw [h2]; ring
  have hle : compC (M + 1) * compFactor M ≤ compC M * compFactor M := by
    rw [hmul]; exact mul_le_mul_of_nonneg_left hratio (compC_nonneg M)
  exact le_of_mul_le_mul_right hle hfacM

private lemma compC_le_three_fourths {M : ℕ} (hM : 3 ≤ M) : compC M ≤ 3 / 4 := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, M = 3 + d := ⟨M - 3, by omega⟩
  have hle3 : compC (3 + d) ≤ compC 3 := by
    induction d with
    | zero => simp
    | succ d ih => rw [← add_assoc]; exact le_trans (compC_succ_le (by omega)) (ih (by omega))
  rw [compC_three] at hle3; linarith

private lemma strong_odd_factor_le (M : ℕ) :
    (1 - delta (2 * (M : ℝ) + 2) / 4) * compFactor (2 * M) ≤ compFactor M := by
  have h2M2 : (0 : ℝ) < 2 * (M : ℝ) + 2 := by positivity
  have h1 : (1 - delta (2 * (M : ℝ) + 2) / 4) * compFactor (2 * M) =
      ((4 * (2 * (M : ℝ) + 3) ^ 2 - (4 * (M : ℝ) + 5)) * (2 * (M : ℝ) + 1)) /
        (2 * (2 * (M : ℝ) + 3) ^ 2 * (4 * (M : ℝ) + 3)) := by
    rw [delta_eq h2M2, compFactor]; push_cast
    set m : ℝ := (M : ℝ)
    have hm : 0 ≤ m := Nat.cast_nonneg M
    field_simp [(by linarith : 2 * m + 2 + 1 ≠ 0), (by linarith : 2 * (2 * m) + 3 ≠ 0),
      (by linarith : 4 * m + 3 ≠ 0)]
    ring
  rw [h1, compFactor]
  set m : ℝ := (M : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg M
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hdiff : (2 * m + 2) * (2 * (2 * m + 3) ^ 2 * (4 * m + 3)) -
      (4 * (2 * m + 3) ^ 2 - (4 * m + 5)) * (2 * m + 1) * (2 * m + 3) =
      (2 * m + 3) * (2 * m + 5) := by ring
  have hpos : 0 ≤ (2 * m + 3) * (2 * m + 5) := by positivity
  linarith

private lemma strong_odd_prod_le (M : ℕ) :
    (1 - delta (2 * (M : ℝ) + 2) / 4) *
      ∏ j ∈ Finset.range M, compFactor (M + 1 + j) ≤ compC M := by
  have hmul : ((1 - delta (2 * (M : ℝ) + 2) / 4) *
        ∏ j ∈ Finset.range M, compFactor (M + 1 + j)) * compFactor M =
      compC M * ((1 - delta (2 * (M : ℝ) + 2) / 4) * compFactor (2 * M)) := by
    rw [mul_assoc _ _ (compFactor M), compC_shift_prod M]; ring
  have hle : ((1 - delta (2 * (M : ℝ) + 2) / 4) *
        ∏ j ∈ Finset.range M, compFactor (M + 1 + j)) * compFactor M ≤
      compC M * compFactor M := by
    rw [hmul]; exact mul_le_mul_of_nonneg_left (strong_odd_factor_le M) (compC_nonneg M)
  exact le_of_mul_le_mul_right hle (compFactor_pos M)

private lemma one_sub_div_le_compFactor {S : ℝ} (hS : 0 < S) (k : ℕ)
    (hSk : S ≤ 2 * (k : ℝ) + 3) :
    1 - (2 / S) * (1 / 2) ≤ compFactor k := by
  rw [compFactor, show 1 - (2 / S) * (1 / 2) = 1 - 1 / S by ring,
    show (2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 3) = 1 - 1 / (2 * (k : ℝ) + 3) by
      field_simp [(by positivity : 2 * (k : ℝ) + 3 ≠ 0)]; ring]
  exact sub_le_sub_left (one_div_le_one_div_of_le hS hSk) 1

private lemma energy_floor_le_sin_sq {K : ℝ} (hK6 : 6 ≤ K) {θ : ℝ} (hθ0 : 0 < θ)
    (hθpi : θ ≤ Real.pi / 2) (hθK : θ ≤ 2 * Real.pi / K) :
    energy K θ (Nat.floor K) ≤ (Real.sin θ) ^ 2 := by
  have hK : 0 < K := by linarith
  have hθ_third : θ ≤ Real.pi / 3 := by
    calc θ ≤ 2 * Real.pi / K := hθK
      _ ≤ 2 * Real.pi / 6 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hK6
      _ = Real.pi / 3 := by ring
  have hx_half : 1 / 2 ≤ Real.cos θ := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hθ_third
  have hy_half : 1 - Real.cos θ ≤ 1 / 2 := by linarith
  set N : ℕ := Nat.floor K
  have hN6 : 6 ≤ N := Nat.le_floor hK6
  have hKN : K < (N : ℝ) + 1 := Nat.lt_floor_add_one K
  rcases Nat.even_or_odd N with ⟨M, hNM⟩ | ⟨M, hNM⟩
  · have hM3 : 3 ≤ M := by omega
    have hE := energy_even_strong_le hK hθ0 hθpi hx_half M
    rw [show M + M = 2 * M by omega] at hNM
    rw [← hNM] at hE
    let c : ℕ → ℝ := fun j ↦ 2 / (K + 2 * (j : ℝ) + 2)
    have hc0 : ∀ j < M, 0 ≤ c j := fun j _ ↦ by dsimp [c]; positivity
    have hc_half : ∀ j < M, c j * (1 / 2) ≤ 1 := fun j _ ↦ by
      dsimp [c]
      rw [show (2 / (K + 2 * (j : ℝ) + 2)) * (1 / 2) = 1 / (K + 2 * (j : ℝ) + 2) by ring,
        div_le_one (by linarith [Nat.cast_nonneg (α := ℝ) j])]
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have hprod : (∏ j ∈ Finset.range M, (1 - c j * (1 / 2))) ≤ 1 - (1 / 2) / 2 := by
      calc (∏ j ∈ Finset.range M, (1 - c j * (1 / 2)))
          ≤ compC M := by
            rw [compC]
            refine prod_range_le_of_le (fun j hj ↦ sub_nonneg.mpr (hc_half j hj)) fun j _ ↦ ?_
            have hKN' : K < 2 * (M : ℝ) + 1 := by rw [hNM] at hKN; push_cast at hKN; linarith
            refine one_sub_div_le_compFactor (by linarith [Nat.cast_nonneg (α := ℝ) j]) (M + j) ?_
            push_cast; linarith
        _ ≤ 1 - (1 / 2) / 2 := by
            rw [show (1 - (1 / 2 : ℝ) / 2 : ℝ) = 3 / 4 by norm_num]
            exact compC_le_three_fourths hM3
    exact le_trans hE (even_energy_bound_of_prod_le (by norm_num) hy_half hc0 hc_half hprod)
  · have hM3 : 3 ≤ M := by omega
    have hE := energy_odd_strong_le hK hθ0 hθpi hx_half M
    rw [← hNM] at hE
    let c : ℕ → ℝ := fun j ↦ 2 / (K + 2 * (j : ℝ) + 3)
    have hc0 : ∀ j < M, 0 ≤ c j := fun j _ ↦ by dsimp [c]; positivity
    have hc_half : ∀ j < M, c j * (1 / 2) ≤ 1 := fun j _ ↦ by
      dsimp [c]
      rw [show (2 / (K + 2 * (j : ℝ) + 3)) * (1 / 2) = 1 / (K + 2 * (j : ℝ) + 3) by ring,
        div_le_one (by linarith [Nat.cast_nonneg (α := ℝ) j])]
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have hd0 : 0 ≤ delta K / 2 := div_nonneg (delta_pos hK).le (by norm_num)
    have hd0_half : (delta K / 2) * (1 / 2) ≤ 1 := by linarith [delta_le_one K]
    have hKN' : K < 2 * (M : ℝ) + 2 := by rw [hNM] at hKN; push_cast at hKN; linarith
    have hprod : (1 - (delta K / 2) * (1 / 2)) *
        ∏ j ∈ Finset.range M, (1 - c j * (1 / 2)) ≤ 1 - (1 / 2) / 2 := by
      have hfirst : 1 - (delta K / 2) * (1 / 2) ≤ 1 - delta (2 * (M : ℝ) + 2) / 4 := by
        linarith [delta_antitone hK hKN'.le]
      have hrest : (∏ j ∈ Finset.range M, (1 - c j * (1 / 2))) ≤
          ∏ j ∈ Finset.range M, compFactor (M + 1 + j) := by
        refine prod_range_le_of_le (fun j hj ↦ sub_nonneg.mpr (hc_half j hj)) fun j _ ↦ ?_
        refine one_sub_div_le_compFactor
          (by linarith [Nat.cast_nonneg (α := ℝ) j]) (M + 1 + j) ?_
        push_cast; linarith
      have hrest_nn : 0 ≤ ∏ j ∈ Finset.range M, (1 - c j * (1 / 2)) :=
        Finset.prod_nonneg fun j hj ↦ sub_nonneg.mpr (hc_half j (Finset.mem_range.mp hj))
      have hfirst_nn : 0 ≤ 1 - delta (2 * (M : ℝ) + 2) / 4 := by
        linarith [delta_le_one (2 * (M : ℝ) + 2)]
      calc (1 - (delta K / 2) * (1 / 2)) * ∏ j ∈ Finset.range M, (1 - c j * (1 / 2))
          ≤ (1 - delta (2 * (M : ℝ) + 2) / 4) *
              ∏ j ∈ Finset.range M, compFactor (M + 1 + j) :=
            mul_le_mul hfirst hrest hrest_nn hfirst_nn
        _ ≤ compC M := strong_odd_prod_le M
        _ ≤ 1 - (1 / 2) / 2 := by
            rw [show (1 - (1 / 2 : ℝ) / 2 : ℝ) = 3 / 4 by norm_num]
            exact compC_le_three_fourths hM3
    exact le_trans hE
      (odd_energy_bound_of_prod_le (by norm_num) hy_half hd0 hd0_half hc0 hc_half hprod)

private lemma three_tenths_lt_cos_two_pi_div_five :
    (3 / 10 : ℝ) < Real.cos (2 * Real.pi / 5) := by
  set α : ℝ := 2 * Real.pi / 5
  set c : ℝ := Real.cos α
  have hα0 : 0 < α := by dsimp [α]; positivity
  have hαpi : α < Real.pi / 2 := by dsimp [α]; linarith [Real.pi_pos]
  have hc0 : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith, hαpi⟩
  have hc1 : c < 1 := cos_lt_one_of_pos_of_le_pi hα0 (by linarith [Real.pi_pos])
  have hcos_eq : Real.cos (3 * α) = Real.cos (2 * α) := by
    rw [show 3 * α = 2 * Real.pi - 2 * α by dsimp [α]; ring, Real.cos_two_pi_sub]
  rw [Real.cos_three_mul, Real.cos_two_mul] at hcos_eq
  change 4 * c ^ 3 - 3 * c = 2 * c ^ 2 - 1 at hcos_eq
  have hfac : (c - 1) * (4 * c ^ 2 + 2 * c - 1) = 0 := by linear_combination hcos_eq
  have hquad : 4 * c ^ 2 + 2 * c - 1 = 0 :=
    (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hc1.ne)
  nlinarith

private lemma degree_six_plateau_of_five_to_six {K : ℝ} (hK5 : 5 < K) (_hK6 : K < 6)
    {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2) (hθK : θ ≤ 2 * Real.pi / K) :
    auxW K (1 / 2) 6 (Real.cos θ) ≤ 1 := by
  have hK : 0 < K := by linarith
  have hθ_five : θ ≤ 2 * Real.pi / 5 :=
    le_trans hθK (div_le_div_of_nonneg_left (by positivity) (by norm_num) hK5.le)
  have hx_lo : (3 / 10 : ℝ) < Real.cos θ := by
    have hcos_le := Real.cos_le_cos_of_nonneg_of_le_pi hθ0.le (by linarith [Real.pi_pos]) hθ_five
    linarith [three_tenths_lt_cos_two_pi_div_five]
  have hy_hi : 1 - Real.cos θ ≤ 7 / 10 := by linarith
  let c : ℕ → ℝ := fun i ↦ if i = 0 then 15 / 64 else if i = 1 then 19 / 100 else 23 / 144
  have hc0 : ∀ i < 3, 0 ≤ c i := fun i _ ↦ by rcases i with _ | _ | _ <;> norm_num [c]
  have hc_b : ∀ i < 3, c i * (7 / 10) ≤ 1 := fun i _ ↦ by
    rcases i with _ | _ | _ <;> norm_num [c]
  have hE6 : energy K θ 6 ≤
      2 * (1 - Real.cos θ) * ∏ i ∈ Finset.range 3, (1 - (1 - Real.cos θ) * c i) := by
    have hweak := energy_even_weak_le hK hθ0 hθpi 3
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_zero, one_mul] at hweak
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero, add_zero, mul_one] at hweak
    rw [show (2 : ℝ) * 2 = 4 by norm_num] at hweak
    have hd1 : c 0 ≤ delta (K + 1) := by
      rw [show c 0 = delta 7 by rw [delta_eq (by norm_num)]; norm_num [c]]
      exact delta_antitone (by linarith) (by linarith)
    have hd3 : c 1 ≤ delta (K + 2 + 1) := by
      rw [show c 1 = delta 9 by rw [delta_eq (by norm_num)]; norm_num [c]]
      exact delta_antitone (by linarith) (by linarith)
    have hd5 : c 2 ≤ delta (K + 4 + 1) := by
      rw [show c 2 = delta 11 by rw [delta_eq (by norm_num)]; norm_num [c]]
      exact delta_antitone (by linarith) (by linarith)
    have hy0 : 0 ≤ 1 - Real.cos θ := sub_nonneg.mpr (Real.cos_le_one θ)
    have hf1 : 1 - (1 - Real.cos θ) * delta (K + 1) ≤ 1 - (1 - Real.cos θ) * c 0 := by nlinarith
    have hf3 : 1 - (1 - Real.cos θ) * delta (K + 2 + 1) ≤ 1 - (1 - Real.cos θ) * c 1 := by
      nlinarith
    have hf5 : 1 - (1 - Real.cos θ) * delta (K + 4 + 1) ≤ 1 - (1 - Real.cos θ) * c 2 := by
      nlinarith
    have hf1_nn : 0 ≤ 1 - (1 - Real.cos θ) * delta (K + 1) := by
      have := delta_le_one (K + 1); nlinarith
    have hf3_nn : 0 ≤ 1 - (1 - Real.cos θ) * delta (K + 2 + 1) := by
      have := delta_le_one (K + 2 + 1); nlinarith
    have hf5_nn : 0 ≤ 1 - (1 - Real.cos θ) * delta (K + 4 + 1) := by
      have := delta_le_one (K + 4 + 1); nlinarith
    have hprod123 := mul_le_mul (mul_le_mul hf1 hf3 hf3_nn (le_trans hf1_nn hf1)) hf5 hf5_nn
      (mul_nonneg (le_trans hf1_nn hf1) (le_trans hf3_nn hf3))
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_zero, one_mul]
    exact le_trans hweak (mul_le_mul_of_nonneg_left hprod123 (by linarith))
  have hprod_b : (∏ i ∈ Finset.range 3, (1 - c i * (7 / 10))) ≤ 1 - (7 / 10) / 2 := by
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_zero, one_mul]
    norm_num [c]
  exact auxW_le_one_of_energy_le hK hθ0 hθpi le_rfl
    (le_trans hE6 (even_energy_bound_of_prod_le (by norm_num) hy_hi hc0 hc_b hprod_b))

/-- Strict degree-one upper bound for `lam = 1 / 2`: for `0 < K` and `0 < θ ≤ π / 2`,
`auxW K (1 / 2) 1 (Real.cos θ) < 1`. -/
theorem auxW_half_one_lt {K θ : ℝ} (hK : 0 < K) (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2) :
    auxW K (1 / 2) 1 (Real.cos θ) < 1 := by
  have hsub := W_one_sub_one hK (by norm_num : (0 : ℝ) < 1 / 2) (Real.cos θ)
  have h1x : 0 < 1 - Real.cos θ :=
    sub_pos.mpr (cos_lt_one_of_pos_of_le_pi hθ0 (by linarith [Real.pi_pos]))
  linarith [mul_pos (by positivity : 0 < 2 * (K + 1 / 2) / (K + 2 * (1 / 2 : ℝ))) h1x]

private lemma legendre_plateau_nat {K θ : ℝ} (hK : 0 < K) (hθ0 : 0 < θ)
    (hθpi : θ ≤ Real.pi / 2) (hθK : θ ≤ 2 * Real.pi / K) (n : ℕ) :
    auxW K (1 / 2) n (Real.cos θ) ≤ 1 := by
  have hKθ : K * θ ≤ 2 * Real.pi := (le_div_iff₀' hK).mp hθK
  rcases le_or_gt 6 K with hK6 | hK6
  · set N : ℕ := Nat.floor K
    rcases lt_or_ge n N with hnN | hnN
    · have hn_le : ((n : ℝ) + 1) * θ ≤ 2 * Real.pi := by
        have hnN' : ((n : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast hnN
        nlinarith [Nat.floor_le hK.le]
      exact auxW_le_one_of_mul_theta_le hK hθ0 hθpi hn_le
    · exact auxW_le_one_of_energy_le hK hθ0 hθpi hnN
        (energy_floor_le_sin_sq hK6 hθ0 hθpi hθK)
  · have hx0 : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hθpi⟩
    have hx1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
    rcases lt_or_ge n 4 with hn4 | hn4
    · have hn4' : ((n : ℝ) + 1) ≤ 4 := by exact_mod_cast hn4
      exact auxW_le_one_of_mul_theta_le hK hθ0 hθpi (by nlinarith)
    · rcases eq_or_lt_of_le hn4 with rfl | hn5
      · exact exceptional_auxiliary_degree_four hK hK6.le hx0 hx1
      · rcases eq_or_lt_of_le (by omega : 5 ≤ n) with rfl | hn6
        · rcases le_or_gt (1 / 2 : ℝ) (Real.cos θ) with hx_half | hx_half
          · have hθ_third : θ ≤ Real.pi / 3 := by
              rw [← Real.cos_pi_div_three] at hx_half
              exact (Real.strictAntiOn_cos.le_iff_ge
                ⟨by linarith, by linarith [Real.pi_pos]⟩
                ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).mp hx_half
            exact auxW_le_one_of_mul_theta_le hK hθ0 hθpi (by push_cast; linarith)
          · exact exceptional_auxiliary_degree_five hK hK6.le hx0 hx_half.le
        · rcases eq_or_lt_of_le (by omega : 6 ≤ n) with rfl | hn7
          · rcases le_or_gt K 5 with hK5 | hK5
            · exact auxW_le_one_of_energy_le hK hθ0 hθpi le_rfl
                (energy_le_sin_sq_of_add_one_le hK hθ0 hθpi (by push_cast; linarith))
            · exact degree_six_plateau_of_five_to_six hK5 hK6 hθ0 hθpi hθK
          · have hn7' : (7 : ℝ) ≤ n := by exact_mod_cast hn7
            exact auxW_le_one_of_energy_le hK hθ0 hθpi le_rfl
              (energy_le_sin_sq_of_add_one_le hK hθ0 hθpi (by linarith))

/-- **Legendre plateau upper bound**: for `0 < K`, `0 ≤ θ ≤ min (π / 2) (2 * π / K)`, and
every integer `N ≥ -1`, `auxW K (1 / 2) N (Real.cos θ) ≤ 1`. -/
theorem legendre_plateau {K θ : ℝ} (hK : 0 < K) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ min (Real.pi / 2) (2 * Real.pi / K)) {N : ℤ} (hN : -1 ≤ N) :
    auxW K (1 / 2) N (Real.cos θ) ≤ 1 := by
  rcases eq_or_lt_of_le hN with rfl | hN0
  · rw [auxW_neg_one]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, N = (n : ℤ) := ⟨N.toNat, by omega⟩
    rcases eq_or_lt_of_le hθ0 with rfl | hθpos
    · rw [Real.cos_zero, auxW_eval_one hK (by norm_num) (n : ℤ) hN]
    · exact legendre_plateau_nat hK hθpos (le_trans hθ1 (min_le_left _ _))
        (le_trans hθ1 (min_le_right _ _)) n

end StrongEnergyAndPlateau

section GeneralAuxiliaryUpperBound

/-- **General auxiliary upper bound**: for `1 / 2 ≤ lam`, `0 < c`,
`0 ≤ θ ≤ min (π / 2) (4 * π * lam / c)`, and every integer `N ≥ -1`,
`auxW c lam N (Real.cos θ) ≤ 1`. -/
theorem auxiliary_upper_bound {lam c θ : ℝ} (hlam : 1 / 2 ≤ lam) (hc : 0 < c)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ min (Real.pi / 2) (4 * Real.pi * lam / c))
    {N : ℤ} (hN : -1 ≤ N) :
    auxW c lam N (Real.cos θ) ≤ 1 := by
  rcases eq_or_lt_of_le hN with rfl | hN0
  · rw [auxW_neg_one]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, N = (n : ℤ) := ⟨N.toNat, by omega⟩
    set K : ℝ := c / (2 * lam)
    have hlam_pos : 0 < lam := by linarith
    have hK : 0 < K := div_pos hc (by linarith)
    have hθK : θ ≤ min (Real.pi / 2) (2 * Real.pi / K) := by
      rw [show 2 * Real.pi / K = 4 * Real.pi * lam / c by
        dsimp [K]; field_simp [hc.ne', hlam_pos.ne']; ring]
      exact hθ1
    rcases positive_connection hlam hc rfl n with ⟨d, hd_nn, hd_sum, hd_eval, _⟩
    rw [hd_eval (Real.cos θ)]
    have hsum : ∑ j ∈ Finset.range (n + 1), d j * auxW K (1 / 2) j (Real.cos θ) ≤
        ∑ j ∈ Finset.range (n + 1), d j :=
      Finset.sum_le_sum fun j hj ↦
        mul_le_of_le_one_right (hd_nn j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
          (legendre_plateau hK hθ0 hθK (by omega))
    linarith

private lemma one_sub_auxW_two {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) (x : ℝ) :
    1 - auxW c lam 2 x =
      2 * (c + lam + 1) * (1 - x) * (2 * (c + lam) * x + c + 2 * lam) /
        ((c + 2 * lam) * (c + 2 * lam + 1)) := by
  have h1 := auxW_one c lam x
  have h2 : (c + 1 + 2 * lam) * auxW c lam 2 x =
      2 * (c + 1 + lam) * x * auxW c lam 1 x - (c + 1) := by
    simpa using auxW_recurrence hc hlam 1 x
  have hd1 : c + 2 * lam ≠ 0 := by linarith
  have hd2 : c + 1 + 2 * lam ≠ 0 := by linarith
  rw [show auxW c lam 2 x =
      (2 * (c + lam + 1) * x * ((2 * (c + lam) * x - c) / (c + 2 * lam)) - (c + 1)) /
        (c + 1 + 2 * lam) by rw [← h1]; field_simp [hd2]; linear_combination h2]
  field_simp [hd1, hd2, (by linarith : c + 2 * lam + 1 ≠ 0)]; ring

/-- **Strict general auxiliary upper bound**: for `1 / 2 < lam`, `0 < c`,
`0 < θ ≤ min (π / 2) (4 * π * lam / c)`, and every integer `N ≥ 1`,
`auxW c lam N (Real.cos θ) < 1`. -/
theorem auxiliary_strict_upper_bound {lam c θ : ℝ} (hlam : 1 / 2 < lam) (hc : 0 < c)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ min (Real.pi / 2) (4 * Real.pi * lam / c))
    {N : ℤ} (hN : 1 ≤ N) :
    auxW c lam N (Real.cos θ) < 1 := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, N = (n : ℤ) := ⟨N.toNat, by omega⟩
  have hn1 : 1 ≤ n := by omega
  have hθpi : θ ≤ Real.pi / 2 := le_trans hθ1 (min_le_left _ _)
  have hx0 : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hθpi⟩
  have hx1 : Real.cos θ < 1 := cos_lt_one_of_pos_of_le_pi hθ0 (by linarith [Real.pi_pos])
  have hlam_pos : 0 < lam := by linarith
  rcases eq_or_lt_of_le hn1 with rfl | hn2
  · push_cast
    have hsub := W_one_sub_one hc hlam_pos (Real.cos θ)
    have h1x : 0 < 1 - Real.cos θ := sub_pos.mpr hx1
    linarith [mul_pos (by positivity : 0 < 2 * (c + lam) / (c + 2 * lam)) h1x]
  · rcases eq_or_lt_of_le (by omega : 2 ≤ n) with rfl | hn3
    · push_cast
      have hsub := one_sub_auxW_two hc hlam_pos (Real.cos θ)
      have hnum : 0 < 2 * (c + lam + 1) * (1 - Real.cos θ) *
          (2 * (c + lam) * Real.cos θ + c + 2 * lam) :=
        mul_pos (mul_pos (by linarith) (sub_pos.mpr hx1)) (by nlinarith)
      linarith [div_pos hnum (by positivity : 0 < (c + 2 * lam) * (c + 2 * lam + 1))]
    · set K : ℝ := c / (2 * lam)
      have hK : 0 < K := div_pos hc (by linarith)
      have hK_eq : 2 * Real.pi / K = 4 * Real.pi * lam / c := by
        dsimp [K]; field_simp [hc.ne', hlam_pos.ne']; ring
      have hθK : θ ≤ min (Real.pi / 2) (2 * Real.pi / K) := by rw [hK_eq]; exact hθ1
      rcases positive_connection hlam.le hc rfl n with ⟨d, hd_nn, hd_sum, hd_eval, hd_one⟩
      rw [hd_eval (Real.cos θ)]
      have hlt : ∑ j ∈ Finset.range (n + 1), d j * auxW K (1 / 2) j (Real.cos θ) <
          ∑ j ∈ Finset.range (n + 1), d j := by
        refine Finset.sum_lt_sum
          (fun j hj ↦ mul_le_of_le_one_right
            (hd_nn j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
            (legendre_plateau hK hθ0.le hθK (by omega)))
          ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
        rw [Nat.cast_one]
        exact mul_lt_of_lt_one_right (hd_one hlam hn3) (auxW_half_one_lt hK hθ0 hθpi)
      linarith

end GeneralAuxiliaryUpperBound

end Papers.arxiv_2609_15473
