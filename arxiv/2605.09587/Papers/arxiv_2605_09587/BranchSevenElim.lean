module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun Maeta, "Biharmonic rotational surfaces
   in the four-dimensional Euclidean space are minimal", arXiv:2605.09587 (v1),
   https://arxiv.org/abs/2605.09587v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_09587/README.md.
-/

public import Papers.arxiv_2605_09587.TaylorCoefficients

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Resultant Elimination for Case (VII)

This module carries out the algebraic elimination of $(A, B, u, p)$ on the non-zero branch
$p \ne 0, t \ne 0$ of the Case (VII) polynomial system $E_0 = E_2 = E_3 = E_4 = E_5 = E_6 = 0$:

1. Substituting $u = p v$, $P = p^2 > 0$, $B(v, t)$, and $A(v, P, t)$ into
   $E_4, E_5, E_6, E_0$ yields polynomials `caseVII_F4`, `caseVII_F5`, `caseVII_F6`, `caseVII_F0`.
2. Eliminating $P$ between `caseVII_F4` and `{caseVII_F6, caseVII_F5, caseVII_F0}` gives
   bivariate polynomials `caseVII_R46`, `caseVII_R45`, `caseVII_R40` in $(v, t)$.

## Source correspondence

- Section `\label{secB4}` (`Proposition \ref{prop-caseB4}`): elimination of $(A, B, u, p)$.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_09587

/-- Reduced order-4 polynomial $F_4(v, P, t)$ after eliminating $u, B, A$. -/
def caseVII_F4 (v P t : ℝ) : ℝ :=
    45 * t ^ 2 * v - 9 * t * v ^ 2 - 70 * t * v * P - 18 * t ^ 2 + 110 * t * v + 32 * t * P
      - 6 * v ^ 2 - 32 * v * P - 32 * t + 32 * v

@[simp] theorem caseVII_F4_apply (v P t : ℝ) :
    caseVII_F4 v P t =
      45 * t ^ 2 * v - 9 * t * v ^ 2 - 70 * t * v * P - 18 * t ^ 2 + 110 * t * v + 32 * t * P
        - 6 * v ^ 2 - 32 * v * P - 32 * t + 32 * v := rfl

/-- Reduced order-5 polynomial $F_5(v, P, t)$ after eliminating $u, B, A$. -/
def caseVII_F5 (v P t : ℝ) : ℝ :=
    15 * t ^ 3 * v + 20 * t ^ 2 * v * P - 6 * t * v ^ 2 * P - 70 * t * v * P ^ 2 - 6 * t ^ 3
      + 40 * t ^ 2 * v + 4 * t ^ 2 * P + 96 * t * v * P + 20 * t * P ^ 2 + 4 * v ^ 2 * P
      - 20 * v * P ^ 2 - 8 * t ^ 2 + 38 * t * v - 8 * t * P + 8 * v * P - 12 * t + 12 * v

@[simp] theorem caseVII_F5_apply (v P t : ℝ) :
    caseVII_F5 v P t =
      15 * t ^ 3 * v + 20 * t ^ 2 * v * P - 6 * t * v ^ 2 * P - 70 * t * v * P ^ 2 - 6 * t ^ 3
        + 40 * t ^ 2 * v + 4 * t ^ 2 * P + 96 * t * v * P + 20 * t * P ^ 2 + 4 * v ^ 2 * P
        - 20 * v * P ^ 2 - 8 * t ^ 2 + 38 * t * v - 8 * t * P + 8 * v * P - 12 * t + 12 * v := rfl

/-- Reduced order-6 polynomial $F_6(v, P, t)$ after eliminating $u, B, A$. -/
def caseVII_F6 (v P t : ℝ) : ℝ :=
    115 * t ^ 3 * v - 3 * t ^ 2 * v ^ 2 - 185 * t ^ 2 * v * P - 7 * t * v ^ 2 * P - 30 * t ^ 3
      + 371 * t ^ 2 * v + 70 * t ^ 2 * P - 5 * t * v ^ 2 - 160 * t * v * P + 34 * v ^ 2 * P
      - 54 * t ^ 2 + 336 * t * v + 64 * t * P - 2 * v ^ 2 - 64 * v * P - 64 * t + 64 * v

@[simp] theorem caseVII_F6_apply (v P t : ℝ) :
    caseVII_F6 v P t =
      115 * t ^ 3 * v - 3 * t ^ 2 * v ^ 2 - 185 * t ^ 2 * v * P - 7 * t * v ^ 2 * P - 30 * t ^ 3
        + 371 * t ^ 2 * v + 70 * t ^ 2 * P - 5 * t * v ^ 2 - 160 * t * v * P + 34 * v ^ 2 * P
        - 54 * t ^ 2 + 336 * t * v + 64 * t * P - 2 * v ^ 2 - 64 * v * P - 64 * t + 64 * v := rfl

/-- Reduced order-0 polynomial $F_0(v, P, t)$ after eliminating $u, B, A$. -/
def caseVII_F0 (v P t : ℝ) : ℝ :=
    -54 * t ^ 4 * v ^ 2 - 81 * t ^ 3 * v ^ 3 + 36 * t ^ 3 * v ^ 2 * P + 108 * t ^ 2 * v ^ 3 * P
      + 60 * t ^ 2 * v ^ 2 * P ^ 2 + 24 * t ^ 4 * v - 90 * t ^ 3 * v ^ 2 - 44 * t ^ 3 * v * P
      - 162 * t ^ 2 * v ^ 3 - 72 * t ^ 2 * v ^ 2 * P + 32 * t ^ 2 * v * P ^ 2
      + 108 * t * v ^ 3 * P + 80 * t * v ^ 2 * P ^ 2 - 24 * t ^ 4 + 28 * t ^ 3 * v
      + 40 * t ^ 3 * P - 12 * t ^ 2 * v ^ 2 - 40 * t ^ 2 * v * P - 16 * t ^ 2 * P ^ 2
      - 108 * t * v ^ 3 - 120 * t * v ^ 2 * P + 24 * v ^ 3 * P + 16 * v ^ 2 * P ^ 2 - 40 * t ^ 3
      + 8 * t ^ 2 * v + 32 * t ^ 2 * P + 40 * t * v ^ 2 - 24 * v ^ 3 - 32 * v ^ 2 * P
      - 16 * t ^ 2 + 16 * v ^ 2

@[simp] theorem caseVII_F0_apply (v P t : ℝ) :
    caseVII_F0 v P t =
      -54 * t ^ 4 * v ^ 2 - 81 * t ^ 3 * v ^ 3 + 36 * t ^ 3 * v ^ 2 * P
        + 108 * t ^ 2 * v ^ 3 * P + 60 * t ^ 2 * v ^ 2 * P ^ 2 + 24 * t ^ 4 * v
        - 90 * t ^ 3 * v ^ 2 - 44 * t ^ 3 * v * P - 162 * t ^ 2 * v ^ 3 - 72 * t ^ 2 * v ^ 2 * P
        + 32 * t ^ 2 * v * P ^ 2 + 108 * t * v ^ 3 * P + 80 * t * v ^ 2 * P ^ 2 - 24 * t ^ 4
        + 28 * t ^ 3 * v + 40 * t ^ 3 * P - 12 * t ^ 2 * v ^ 2 - 40 * t ^ 2 * v * P
        - 16 * t ^ 2 * P ^ 2 - 108 * t * v ^ 3 - 120 * t * v ^ 2 * P + 24 * v ^ 3 * P
        + 16 * v ^ 2 * P ^ 2 - 40 * t ^ 3 + 8 * t ^ 2 * v + 32 * t ^ 2 * P + 40 * t * v ^ 2
        - 24 * v ^ 3 - 32 * v ^ 2 * P - 16 * t ^ 2 + 16 * v ^ 2 := rfl

/-- Primitive $P$-resultant $R_{46}(v, t)$ of $F_4$ and $F_6$. -/
def caseVII_R46 (v t : ℝ) : ℝ :=
    275 * t ^ 4 * v ^ 2 - 1140 * t ^ 3 * v ^ 3 - 63 * t ^ 2 * v ^ 4 - 700 * t ^ 4 * v
      - 1692 * t ^ 3 * v ^ 2 - 2864 * t ^ 2 * v ^ 3 + 264 * t * v ^ 4 + 300 * t ^ 4
      - 2768 * t ^ 3 * v - 7768 * t ^ 2 * v ^ 2 - 4752 * t * v ^ 3 + 204 * v ^ 4 + 1664 * t ^ 3
      + 1408 * t ^ 2 * v - 1664 * t * v ^ 2 - 1408 * v ^ 3

@[simp] theorem caseVII_R46_apply (v t : ℝ) :
    caseVII_R46 v t =
      275 * t ^ 4 * v ^ 2 - 1140 * t ^ 3 * v ^ 3 - 63 * t ^ 2 * v ^ 4 - 700 * t ^ 4 * v
        - 1692 * t ^ 3 * v ^ 2 - 2864 * t ^ 2 * v ^ 3 + 264 * t * v ^ 4 + 300 * t ^ 4
        - 2768 * t ^ 3 * v - 7768 * t ^ 2 * v ^ 2 - 4752 * t * v ^ 3 + 204 * v ^ 4
        + 1664 * t ^ 3 + 1408 * t ^ 2 * v - 1664 * t * v ^ 2 - 1408 * v ^ 3 := rfl

/-- Primitive $P$-resultant $R_{45}(v, t)$ of $F_4$ and $F_5$. -/
def caseVII_R45 (v t : ℝ) : ℝ :=
    -2625 * t ^ 5 * v ^ 3 + 12600 * t ^ 4 * v ^ 4 - 945 * t ^ 3 * v ^ 5 + 7950 * t ^ 5 * v ^ 2
      - 2270 * t ^ 4 * v ^ 3 + 37806 * t ^ 3 * v ^ 4 - 3726 * t ^ 2 * v ^ 5 - 6060 * t ^ 5 * v
      + 31408 * t ^ 4 * v ^ 2 + 50296 * t ^ 3 * v ^ 3 + 55216 * t ^ 2 * v ^ 4 - 3180 * t * v ^ 5
      + 1320 * t ^ 5 - 31400 * t ^ 4 * v - 26768 * t ^ 3 * v ^ 2 + 28048 * t ^ 2 * v ^ 3
      + 29544 * t * v ^ 4 - 744 * v ^ 5 + 7168 * t ^ 4 - 2048 * t ^ 3 * v
      - 12288 * t ^ 2 * v ^ 2 + 2048 * t * v ^ 3 + 5120 * v ^ 4

@[simp] theorem caseVII_R45_apply (v t : ℝ) :
    caseVII_R45 v t =
      -2625 * t ^ 5 * v ^ 3 + 12600 * t ^ 4 * v ^ 4 - 945 * t ^ 3 * v ^ 5 + 7950 * t ^ 5 * v ^ 2
        - 2270 * t ^ 4 * v ^ 3 + 37806 * t ^ 3 * v ^ 4 - 3726 * t ^ 2 * v ^ 5 - 6060 * t ^ 5 * v
        + 31408 * t ^ 4 * v ^ 2 + 50296 * t ^ 3 * v ^ 3 + 55216 * t ^ 2 * v ^ 4
        - 3180 * t * v ^ 5 + 1320 * t ^ 5 - 31400 * t ^ 4 * v - 26768 * t ^ 3 * v ^ 2
        + 28048 * t ^ 2 * v ^ 3 + 29544 * t * v ^ 4 - 744 * v ^ 5 + 7168 * t ^ 4
        - 2048 * t ^ 3 * v - 12288 * t ^ 2 * v ^ 2 + 2048 * t * v ^ 3 + 5120 * v ^ 4 := rfl

/-- Primitive $P$-resultant $R_{40}(v, t)$ of $F_4$ and $F_0$. -/
def caseVII_R40 (v t : ℝ) : ℝ :=
    -2475 * t ^ 6 * v ^ 4 - 10665 * t ^ 5 * v ^ 5 - 5265 * t ^ 4 * v ^ 6 + 7610 * t ^ 6 * v ^ 3
      + 23184 * t ^ 5 * v ^ 4 + 684 * t ^ 4 * v ^ 5 - 10962 * t ^ 3 * v ^ 6
      - 6640 * t ^ 6 * v ^ 2 - 5152 * t ^ 5 * v ^ 3 + 27248 * t ^ 4 * v ^ 4
      + 16128 * t ^ 3 * v ^ 5 - 8352 * t ^ 2 * v ^ 6 + 2920 * t ^ 6 * v + 200 * t ^ 5 * v ^ 2
      - 5536 * t ^ 4 * v ^ 3 + 9728 * t ^ 3 * v ^ 4 + 9784 * t ^ 2 * v ^ 5 - 2760 * t * v ^ 6
      - 560 * t ^ 6 - 384 * t ^ 5 * v - 240 * t ^ 4 * v ^ 2 - 1280 * t ^ 3 * v ^ 3
      + 1136 * t ^ 2 * v ^ 4 + 1664 * t * v ^ 5 - 336 * v ^ 6

@[simp] theorem caseVII_R40_apply (v t : ℝ) :
    caseVII_R40 v t =
      -2475 * t ^ 6 * v ^ 4 - 10665 * t ^ 5 * v ^ 5 - 5265 * t ^ 4 * v ^ 6
        + 7610 * t ^ 6 * v ^ 3 + 23184 * t ^ 5 * v ^ 4 + 684 * t ^ 4 * v ^ 5
        - 10962 * t ^ 3 * v ^ 6 - 6640 * t ^ 6 * v ^ 2 - 5152 * t ^ 5 * v ^ 3
        + 27248 * t ^ 4 * v ^ 4 + 16128 * t ^ 3 * v ^ 5 - 8352 * t ^ 2 * v ^ 6
        + 2920 * t ^ 6 * v + 200 * t ^ 5 * v ^ 2 - 5536 * t ^ 4 * v ^ 3 + 9728 * t ^ 3 * v ^ 4
        + 9784 * t ^ 2 * v ^ 5 - 2760 * t * v ^ 6 - 560 * t ^ 6 - 384 * t ^ 5 * v
        - 240 * t ^ 4 * v ^ 2 - 1280 * t ^ 3 * v ^ 3 + 1136 * t ^ 2 * v ^ 4 + 1664 * t * v ^ 5
        - 336 * v ^ 6 := rfl

/-- Quadratic polynomial $Q_2(t) = 1575 t^2 + 5728 t + 2048$ in Case (VII). -/
def caseVII_Q2 (t : ℝ) : ℝ :=
    1575 * t ^ 2 + 5728 * t + 2048

@[simp] theorem caseVII_Q2_apply (t : ℝ) :
    caseVII_Q2 t =
      1575 * t ^ 2 + 5728 * t + 2048 := rfl

/-- Derivation of $F_4 = F_5 = F_6 = F_0 = 0$ from $E_0 = E_2 = E_3 = E_4 = E_5 = E_6 = 0$
when $p \ne 0$. -/
theorem caseVII_F_system {A B u p t : ℝ} (hp : p ≠ 0)
    (hE0 : polyE0 A B u p t = 0) (hE2 : polyE2 A B u p t = 0)
    (hE3 : polyE3 A B u p t = 0) (hE4 : polyE4 A B u p t = 0)
    (hE5 : polyE5 A B u p t = 0) (hE6 : polyE6 A B u p t = 0) :
    let v := u / p; let P := p ^ 2
    caseVII_F4 v P t = 0 ∧ caseVII_F5 v P t = 0 ∧
      caseVII_F6 v P t = 0 ∧ caseVII_F0 v P t = 0 := by
  intro v P
  have hu : u = p * v := by dsimp [v]; field_simp [hp]
  have hB_val : B = (-2 * t ^ 2 - 2 * t - (3 * t + 2) * v) / 2 := by
    have h2 : p * (2 * B + 2 * t ^ 2 + 2 * t + (3 * t + 2) * v) = 0 := by
      rw [← hE2, hu, polyE2_apply]; ring
    linarith [(mul_eq_zero.mp h2).resolve_left hp]
  have hA_val : A = -(4 * B * P + 4 * B * (t + 1) + 4 * P * t ^ 2 +
      (20 * t + 8) * P * v + 4 * t ^ 3 + 14 * t ^ 2 + 8 * t + 6 * P * v ^ 2) / 6 := by
    have h3 : 2 * polyE3 A B u p t = 0 := by rw [hE3]; norm_num
    dsimp [P]; rw [hu, polyE3_apply] at h3; linarith
  have hF4 : caseVII_F4 v P t = 0 := by
    have h4 : p * caseVII_F4 v P t = 6 * polyE4 A B u p t := by
      dsimp [P]; rw [hu, hA_val, hB_val]; field_simp; ring
    rw [hE4, mul_zero] at h4
    exact (mul_eq_zero.mp h4).resolve_left hp
  have hF5 : caseVII_F5 v P t = 0 := by
    have h5 : caseVII_F5 v P t = 2 * polyE5 A B u p t := by
      dsimp [P]; rw [hu, hA_val, hB_val]; field_simp; ring
    rw [h5, hE5, mul_zero]
  have hF6 : caseVII_F6 v P t = 0 := by
    have h6 : p * caseVII_F6 v P t = polyE6 A B u p t := by
      dsimp [P]; rw [hu, hA_val, hB_val]; field_simp; ring
    rw [hE6] at h6
    exact (mul_eq_zero.mp h6).resolve_left hp
  have hF0 : caseVII_F0 v P t = 0 := by
    have h0 : caseVII_F0 v P t = 24 * polyE0 A B u p t := by
      dsimp [P]; rw [hu, hA_val, hB_val]; field_simp; ring
    rw [h0, hE0, mul_zero]
  exact ⟨hF4, hF5, hF6, hF0⟩

/-- Elimination of $P$ from $F_4 = F_5 = F_6 = F_0 = 0$. -/
theorem caseVII_R_system {v P t : ℝ}
    (hF4 : caseVII_F4 v P t = 0) (hF5 : caseVII_F5 v P t = 0)
    (hF6 : caseVII_F6 v P t = 0) (hF0 : caseVII_F0 v P t = 0) :
    caseVII_R46 v t = 0 ∧ caseVII_R45 v t = 0 ∧ caseVII_R40 v t = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have id46 : 1 * caseVII_R46 v t =
        (
        32 * t - 32 * v - 70 * t * v) * caseVII_F6 v P t -
        (
        64 * t + 70 * t ^ 2 - 64 * v - 160 * t * v - 185 * t ^ 2 * v + 34 * v ^ 2
          - 7 * t * v ^ 2) * caseVII_F4 v P t := by
      rw [caseVII_R46_apply, caseVII_F6_apply, caseVII_F4_apply]; ring
    have hmul : (1 : ℝ) * caseVII_R46 v t = 0 := by rw [id46, hF6, hF4]; ring
    linarith
  · have id45 : 2 * caseVII_R45 v t =
        (
        1024 * t ^ 2 - 2048 * t * v - 4480 * t ^ 2 * v + 1024 * v ^ 2 + 4480 * t * v ^ 2
          + 4900 * t ^ 2 * v ^ 2) * caseVII_F5 v P t -
        (
        384 * t ^ 2 + 488 * t ^ 3 + 640 * t ^ 2 * P - 768 * t * v - 1296 * t ^ 2 * v
          - 1800 * t ^ 3 * v - 1280 * t * v * P - 3640 * t ^ 2 * v * P + 384 * v ^ 2
          + 1056 * t * v ^ 2 + 1228 * t ^ 2 * v ^ 2 + 1750 * t ^ 3 * v ^ 2 + 640 * v ^ 2 * P
          + 3640 * t * v ^ 2 * P + 4900 * t ^ 2 * v ^ 2 * P - 248 * v ^ 3 - 688 * t * v ^ 3
          - 210 * t ^ 2 * v ^ 3) * caseVII_F4 v P t := by
      rw [caseVII_R45_apply, caseVII_F5_apply, caseVII_F4_apply]; ring
    have hmul : (2 : ℝ) * caseVII_R45 v t = 0 := by rw [id45, hF5, hF4]; ring
    linarith
  · have id40 : 12 * caseVII_R40 v t =
        (
        1024 * t ^ 2 - 2048 * t * v - 4480 * t ^ 2 * v + 1024 * v ^ 2 + 4480 * t * v ^ 2
          + 4900 * t ^ 2 * v ^ 2) * caseVII_F0 v P t -
        (
        512 * t ^ 3 + 992 * t ^ 4 - 512 * t ^ 3 * P - 512 * t ^ 2 * v - 2016 * t ^ 3 * v
          - 2912 * t ^ 4 * v + 512 * t ^ 2 * v * P + 2144 * t ^ 3 * v * P - 512 * t * v ^ 2
          - 832 * t ^ 2 * v ^ 2 + 1600 * t ^ 3 * v ^ 2 + 3872 * t ^ 4 * v ^ 2
          + 512 * t * v ^ 2 * P + 1536 * t ^ 2 * v ^ 2 * P - 320 * t ^ 3 * v ^ 2 * P
          + 512 * v ^ 3 + 2528 * t * v ^ 3 + 2912 * t ^ 2 * v ^ 3 - 2568 * t ^ 3 * v ^ 3
          - 5220 * t ^ 4 * v ^ 3 - 512 * v ^ 3 * P - 3680 * t * v ^ 3 * P
          - 7520 * t ^ 2 * v ^ 3 * P - 4200 * t ^ 3 * v ^ 3 * P - 672 * v ^ 4 - 4512 * t * v ^ 4
          - 9936 * t ^ 2 * v ^ 4 - 7020 * t ^ 3 * v ^ 4) * caseVII_F4 v P t := by
      rw [caseVII_R40_apply, caseVII_F0_apply, caseVII_F4_apply]; ring
    have hmul : (12 : ℝ) * caseVII_R40 v t = 0 := by rw [id40, hF0, hF4]; ring
    linarith

end Papers.arxiv_2605_09587
