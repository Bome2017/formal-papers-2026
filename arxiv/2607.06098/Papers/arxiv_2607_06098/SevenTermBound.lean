module

/-
Source paper attribution (adapted work):
* Title: "Small sums of roots of unity"
* Author: Alexandros Kalogirou
* Source: arXiv:2607.06098 (v1), https://arxiv.org/abs/2607.06098v1
* Copyright © 2026 Alexandros Kalogirou.
* License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
* Disclaimer of warranties: Provided without warranties per Section 5 of CC BY 4.0.
* Adaptation notice: This Lean 4 formalization is an AI-generated mathematical adaptation
  derived from the source preprint above.
* Non-endorsement notice: Nothing in this formalization constitutes or implies endorsement
  by the original author or licensor.
-/

public import Papers.arxiv_2607_06098.RootOfUnitySum

import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2607_06098.InhomogeneousApproximation

/-!
# The Seven-Term Root-of-Unity Sum Bound $f(7, N) = O(N^{-3/2})$

This module formalizes Section 2 of Alexandros Kalogirou, *Small sums of roots of unity*
(`arXiv:2607.06098v1`), establishing the upper bound $f(7, N) = O(N^{-3/2})$ for the smallest
non-vanishing sum of $7$ complex $N$-th roots of unity, proved under standard Lean axioms:

- **Implicit zero-sum branch and sine-ratio map (`zeroSumCosImplicitZ`,
  `zeroSumSinRatioMap`)**: explicit parameterization of the unique solution $z \in [0, 1/2]$
  to $1 + 2 c(x) + 2 c(y) + 2 c(z) = 0$ near $(1/3, 1/6)$ and open-ball surjectivity around
  $(1, 1)$ on symmetric neighborhoods $[1/3 - \delta, 1/3 + \delta] \times
  [1/6 - \delta, 1/6 + \delta]$ (`exists_ball_one_one_subset_image_symmBox`) via the Inverse
  Function Theorem, alongside the boundary counterexample on the literal one-sided quadrant box
  $[1/3, 1/3 + \delta] \times [1/6, 1/6 + \delta]$ (`sinUnit_div_le_one_on_oneSidedBox`,
  `not_exists_ball_one_one_subset_image_oneSidedBox`).
- **Badly approximable zero-sum configuration
  (`exists_zeroSum_angles_inhomogeneous_approx`)**: existence of $\vec{\alpha} \in
  \mathbb{R}^3$ with $1 + \sum_{i=1}^3 (e(\alpha_i) + e(-\alpha_i)) = 0$ and $s(\alpha_3) \neq 0$
  whose sine-ratio linear form admits uniform $O(X^{-2})$ inhomogeneous integer approximations.
- **Unconditional $7$-term upper bound (`exists_minNonzeroRootSumNorm_seven_le`,
  `minNonzeroRootSumNorm_seven_isBigO`)**: combining the rational vanishing-sum perturbation
  case with the irrational real perturbation at scale $Q = N^{1/4}$ to prove
  $f(7, N) = O(N^{-3/2})$.

## Main declarations

- `zeroSumCosImplicitZ`, `zeroSumSinRatioMap`: implicit $z \in [0, 1/2]$ branch of
  $1 + 2 c(x) + 2 c(y) + 2 c(z) = 0$ and the induced planar sine-ratio map.
- `sinUnit_div_le_one_on_oneSidedBox`,
  `not_exists_ball_one_one_subset_image_oneSidedBox`: one-sided box upper bound
  $s(y)/s(z) \le 1$ and non-containment of open balls centered at $(1, 1)$.
- `exists_ball_one_one_subset_image_symmBox`: open-ball containment around $(1, 1)$ on
  symmetric neighborhoods $[1/3 - \delta, 1/3 + \delta] \times [1/6 - \delta, 1/6 + \delta]$.
- `exists_zeroSum_angles_inhomogeneous_approx`: zero-sum triple $(\alpha_0, \alpha_1,
  \alpha_2)$ with uniform $O(X^{-2})$ inhomogeneous linear-form approximation.
- `exists_minNonzeroRootSumNorm_seven_le`, `minNonzeroRootSumNorm_seven_isBigO`:
  $f(7, N) \le C N^{-3/2}$ for all $N \ge 1$ and $f(7, N) = O(N^{-3/2})$ as $N \to \infty$.

## Source correspondence

- `arXiv:2607.06098v1`, Section 2, Lemma 2 (pp. 3–4): `zeroSumCosImplicitZ`,
  `zeroSumSinRatioMap`, `sinUnit_div_le_one_on_oneSidedBox`,
  `not_exists_ball_one_one_subset_image_oneSidedBox`,
  `exists_ball_one_one_subset_image_symmBox`.
- `arXiv:2607.06098v1`, Section 2, Proposition 1 (p. 4):
  `exists_zeroSum_angles_inhomogeneous_approx`.
- `arXiv:2607.06098v1`, Section 1, Theorem 1 (p. 2) and Section 2 (p. 5):
  `exists_minNonzeroRootSumNorm_seven_le`, `minNonzeroRootSumNorm_seven_isBigO`.

## Formalization notes

- Statement discrepancy in Section 2, Lemma 2 (`arXiv:2607.06098v1`, p. 3): the domain
  of $(x, y)$ is written as the one-sided product $[1/3, 1/3 + \delta] \times [1/6, 1/6 + \delta]$
  while the conclusion states that the image of $F(x, y) = (s(x)/s(z), s(y)/s(z))$ contains an open
  $\mathbb{R}^2$ ball of $(1, 1)$. Because $(1/3, 1/6)$ lies on the boundary of the one-sided box,
  every point of $[1/3, 1/3 + \delta] \times [1/6, 1/6 + \delta]$ ($\delta \le 1/24$) with
  $z \in [0, 1/2]$ and $1 + 2 c(x) + 2 c(y) + 2 c(z) = 0$ satisfies $s(y) / s(z) \le 1$
  (`sinUnit_div_le_one_on_oneSidedBox`), precluding any open ball centered at $(1, 1)$
  (`not_exists_ball_one_one_subset_image_oneSidedBox`). Matching the paper's local
  diffeomorphism proof at $(1/3, 1/6)$, replacing the domain by the symmetric neighborhood
  $[1/3 - \delta, 1/3 + \delta] \times [1/6 - \delta, 1/6 + \delta]$ yields an open ball centered
  at $(1, 1)$ in the image (`exists_ball_one_one_subset_image_symmBox`).
-/

public section

open Filter Topology
open scoped Asymptotics

namespace Papers.arxiv_2607_06098

/-! ### Implicit Zero-Sum Branch and Sine-Ratio Local Diffeomorphism -/

/-- The unique branch $z(x, y) = \arccos(-1/2 - c(x) - c(y)) / (2\pi) \in [0, 1/2]$ solving
$1 + 2 c(x) + 2 c(y) + 2 c(z) = 0$ when $-1/2 - c(x) - c(y) \in [-1, 1]$. -/
noncomputable def zeroSumCosImplicitZ (x y : ℝ) : ℝ :=
  Real.arccos (-1 / 2 - cosUnit x - cosUnit y) / (2 * Real.pi)

/-- Definitional unfolding of `Real.zeroSumCosImplicitZ`. -/
theorem zeroSumCosImplicitZ_def (x y : ℝ) :
    zeroSumCosImplicitZ x y = Real.arccos (-1 / 2 - cosUnit x - cosUnit y) / (2 * Real.pi) := by
  rfl

/-- At the basepoint $(1/3, 1/6)$, `Real.zeroSumCosImplicitZ` evaluates to $1/3$. -/
theorem zeroSumCosImplicitZ_one_div_three_one_div_six :
    zeroSumCosImplicitZ (1 / 3) (1 / 6) = 1 / 3 := by
  have hcos : Real.cos (2 * Real.pi * (1 / 3 : ℝ)) = -1 / 2 := by
    rw [← cosUnit_def, cosUnit_one_div_three]
  rw [zeroSumCosImplicitZ_def, cosUnit_one_div_three, cosUnit_one_div_six,
    show (-1 : ℝ) / 2 - (-1 / 2) - 1 / 2 = Real.cos (2 * Real.pi * (1 / 3 : ℝ)) by linarith,
    Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  field_simp [Real.pi_ne_zero]

/-- For all $x, y \in \mathbb{R}$, `zeroSumCosImplicitZ x y` lies in $[0, 1/2]$. -/
theorem zeroSumCosImplicitZ_mem_Icc (x y : ℝ) :
    zeroSumCosImplicitZ x y ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  rw [zeroSumCosImplicitZ_def]
  refine ⟨div_nonneg (Real.arccos_nonneg _) (by positivity), ?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith [Real.arccos_le_pi (-1 / 2 - cosUnit x - cosUnit y)]

/-- Cosine evaluation $c(z(x, y)) = -1/2 - c(x) - c(y)$ whenever
$-1/2 - c(x) - c(y) \in [-1, 1]$. -/
theorem cosUnit_zeroSumCosImplicitZ {x y : ℝ}
    (hlo : -1 ≤ -1 / 2 - cosUnit x - cosUnit y)
    (hhi : -1 / 2 - cosUnit x - cosUnit y ≤ 1) :
    cosUnit (zeroSumCosImplicitZ x y) = -1 / 2 - cosUnit x - cosUnit y := by
  rw [cosUnit_def, zeroSumCosImplicitZ_def, mul_div_cancel₀ _ (by positivity),
    Real.cos_arccos hlo hhi]

/-- Zero-sum identity $1 + 2 c(x) + 2 c(y) + 2 c(z(x, y)) = 0$ whenever
$-1/2 - c(x) - c(y) \in [-1, 1]$. -/
theorem zeroSum_zeroSumCosImplicitZ {x y : ℝ}
    (hlo : -1 ≤ -1 / 2 - cosUnit x - cosUnit y)
    (hhi : -1 / 2 - cosUnit x - cosUnit y ≤ 1) :
    1 + 2 * cosUnit x + 2 * cosUnit y + 2 * cosUnit (zeroSumCosImplicitZ x y) = 0 := by
  rw [cosUnit_zeroSumCosImplicitZ hlo hhi]; ring

/-- Uniqueness of the implicit branch on $[0, 1/2]$: any $z \in [0, 1/2]$ satisfying
$1 + 2 c(x) + 2 c(y) + 2 c(z) = 0$ equals `zeroSumCosImplicitZ x y`. -/
theorem eq_zeroSumCosImplicitZ_of_mem_Icc {x y z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hrel : 1 + 2 * cosUnit x + 2 * cosUnit y + 2 * cosUnit z = 0) :
    z = zeroSumCosImplicitZ x y := by
  have hcos : Real.cos (2 * Real.pi * z) = -1 / 2 - cosUnit x - cosUnit y := by
    rw [← cosUnit_def]; linarith
  have h0 : 0 ≤ 2 * Real.pi * z := mul_nonneg (by positivity) hz.1
  have hpi : 2 * Real.pi * z ≤ Real.pi := by nlinarith [Real.pi_pos, hz.2]
  rw [zeroSumCosImplicitZ_def, ← hcos, Real.arccos_cos h0 hpi]
  field_simp [Real.pi_ne_zero]

/-- Explicit radical formula $s(z(x, y)) = \sqrt{1 - (-1/2 - c(x) - c(y))^2}$ for the normalized
sine along `Real.zeroSumCosImplicitZ`. -/
theorem sinUnit_zeroSumCosImplicitZ (x y : ℝ) :
    sinUnit (zeroSumCosImplicitZ x y) =
      Real.sqrt (1 - (-1 / 2 - cosUnit x - cosUnit y) ^ 2) := by
  rw [sinUnit_def, zeroSumCosImplicitZ_def, mul_div_cancel₀ _ (by positivity), Real.sin_arccos]

/-- The planar sine-ratio map $F(x, y) = (s(x) / s(z(x, y)), s(y) / s(z(x, y)))$ on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def zeroSumSinRatioMap (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![sinUnit (p 0) / sinUnit (zeroSumCosImplicitZ (p 0) (p 1)),
      sinUnit (p 1) / sinUnit (zeroSumCosImplicitZ (p 0) (p 1))]

/-- Definitional unfolding of `Real.zeroSumSinRatioMap`. -/
theorem zeroSumSinRatioMap_def (p : EuclideanSpace ℝ (Fin 2)) :
    zeroSumSinRatioMap p =
      WithLp.toLp 2
        ![sinUnit (p 0) / sinUnit (zeroSumCosImplicitZ (p 0) (p 1)),
          sinUnit (p 1) / sinUnit (zeroSumCosImplicitZ (p 0) (p 1))] := by
  rfl

/-- First coordinate of `Real.zeroSumSinRatioMap`. -/
@[simp, grind =]
theorem zeroSumSinRatioMap_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    zeroSumSinRatioMap p 0 = sinUnit (p 0) / sinUnit (zeroSumCosImplicitZ (p 0) (p 1)) := by
  rfl

/-- Second coordinate of `Real.zeroSumSinRatioMap`. -/
@[simp, grind =]
theorem zeroSumSinRatioMap_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    zeroSumSinRatioMap p 1 = sinUnit (p 1) / sinUnit (zeroSumCosImplicitZ (p 0) (p 1)) := by
  rfl

/-- At $(1/3, 1/6)$, `Real.zeroSumSinRatioMap` evaluates to $(1, 1)$. -/
theorem zeroSumSinRatioMap_one_div_three_one_div_six :
    zeroSumSinRatioMap (WithLp.toLp 2 ![1 / 3, 1 / 6]) = WithLp.toLp 2 ![1, 1] := by
  have hs_ne : Real.sqrt 3 / 2 ≠ 0 := by positivity
  rw [PiLp.ext_iff, Fin.forall_fin_two]
  refine ⟨?_, ?_⟩
  · change sinUnit (1 / 3) / sinUnit (zeroSumCosImplicitZ (1 / 3) (1 / 6)) = 1
    rw [zeroSumCosImplicitZ_one_div_three_one_div_six, sinUnit_one_div_three, div_self hs_ne]
  · change sinUnit (1 / 6) / sinUnit (zeroSumCosImplicitZ (1 / 3) (1 / 6)) = 1
    rw [zeroSumCosImplicitZ_one_div_three_one_div_six, sinUnit_one_div_six,
      sinUnit_one_div_three, div_self hs_ne]

section BoxBoundsAndDiffeo

private lemma sqrt_two_mul_three_sub_sqrt_three_lt_two :
    Real.sqrt 2 * (3 - Real.sqrt 3) < 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_gt : 5 / 3 < Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  have hsqrt3_lt : Real.sqrt 3 < 3 := by nlinarith [Real.sqrt_nonneg 3]
  have hsq : (Real.sqrt 2 * (3 - Real.sqrt 3)) ^ 2 < 2 ^ 2 := by
    calc (Real.sqrt 2 * (3 - Real.sqrt 3)) ^ 2
        = 2 * (3 - Real.sqrt 3) ^ 2 := by rw [mul_pow, h2]
      _ < 2 * (4 / 3 : ℝ) ^ 2 := by nlinarith
      _ < 2 ^ 2 := by norm_num
  have hpos : 0 ≤ Real.sqrt 2 * (3 - Real.sqrt 3) :=
    mul_nonneg (Real.sqrt_nonneg 2) (by linarith)
  nlinarith

private lemma cos_three_pi_div_four :
    Real.cos (3 * Real.pi / 4) = -Real.sqrt 2 / 2 := by
  rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
  ring

private lemma cos_five_pi_div_twelve :
    Real.cos (5 * Real.pi / 12) = Real.sqrt 2 * (Real.sqrt 3 - 1) / 4 := by
  rw [show 5 * Real.pi / 12 = Real.pi / 4 + Real.pi / 6 by ring, Real.cos_add,
    Real.cos_pi_div_four, Real.sin_pi_div_four, Real.cos_pi_div_six, Real.sin_pi_div_six]
  ring

private lemma cos_seven_pi_div_twelve :
    Real.cos (7 * Real.pi / 12) = Real.sqrt 2 * (1 - Real.sqrt 3) / 4 := by
  rw [show 7 * Real.pi / 12 = Real.pi / 4 + Real.pi / 3 by ring, Real.cos_add,
    Real.cos_pi_div_four, Real.sin_pi_div_four, Real.cos_pi_div_three, Real.sin_pi_div_three]
  ring

private lemma neg_one_lt_target_cos_lt_zero_on_symmBox {x y : ℝ}
    (hx : x ∈ Set.Icc (1 / 3 - 1 / 24 : ℝ) (1 / 3 + 1 / 24))
    (hy : y ∈ Set.Icc (1 / 6 - 1 / 24 : ℝ) (1 / 6 + 1 / 24)) :
    -1 < -1 / 2 - cosUnit x - cosUnit y ∧ -1 / 2 - cosUnit x - cosUnit y < 0 := by
  have hx_lo : 7 * Real.pi / 12 ≤ 2 * Real.pi * x := by nlinarith [Real.pi_pos, hx.1]
  have hx_hi : 2 * Real.pi * x ≤ 3 * Real.pi / 4 := by nlinarith [Real.pi_pos, hx.2]
  have hy_lo : Real.pi / 4 ≤ 2 * Real.pi * y := by nlinarith [Real.pi_pos, hy.1]
  have hy_hi : 2 * Real.pi * y ≤ 5 * Real.pi / 12 := by nlinarith [Real.pi_pos, hy.2]
  have hcx_le : cosUnit x ≤ Real.cos (7 * Real.pi / 12) := by
    rw [cosUnit_def]
    exact Real.antitoneOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos, hx_lo], by linarith [Real.pi_pos, hx_hi]⟩ hx_lo
  have hcx_ge : Real.cos (3 * Real.pi / 4) ≤ cosUnit x := by
    rw [cosUnit_def]
    exact Real.antitoneOn_cos ⟨by linarith [Real.pi_pos, hx_lo], by linarith [Real.pi_pos, hx_hi]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hx_hi
  have hcy_le : cosUnit y ≤ Real.cos (Real.pi / 4) := by
    rw [cosUnit_def]
    exact Real.antitoneOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos, hy_lo], by linarith [Real.pi_pos, hy_hi]⟩ hy_lo
  have hcy_ge : Real.cos (5 * Real.pi / 12) ≤ cosUnit y := by
    rw [cosUnit_def]
    exact Real.antitoneOn_cos ⟨by linarith [Real.pi_pos, hy_lo], by linarith [Real.pi_pos, hy_hi]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hy_hi
  rw [cos_seven_pi_div_twelve] at hcx_le
  rw [cos_three_pi_div_four] at hcx_ge
  rw [Real.cos_pi_div_four] at hcy_le
  rw [cos_five_pi_div_twelve] at hcy_ge
  have hrad := sqrt_two_mul_three_sub_sqrt_three_lt_two
  exact ⟨by linarith, by linarith⟩

/-- **One-Sided Box Ratio Bound**: for $\delta \le 1/24$, every triple $(x, y, z)$ with
$x \in [1/3, 1/3 + \delta]$, $y \in [1/6, 1/6 + \delta]$, $z \in [0, 1/2]$, and
$1 + 2 c(x) + 2 c(y) + 2 c(z) = 0$ satisfies $s(y) / s(z) \le 1$. -/
theorem sinUnit_div_le_one_on_oneSidedBox
    {δ x y z : ℝ} (hδ : δ ≤ 1 / 24)
    (hx : x ∈ Set.Icc (1 / 3 : ℝ) (1 / 3 + δ))
    (hy : y ∈ Set.Icc (1 / 6 : ℝ) (1 / 6 + δ))
    (hz : z ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hrel : 1 + 2 * cosUnit x + 2 * cosUnit y + 2 * cosUnit z = 0) :
    sinUnit y / sinUnit z ≤ 1 := by
  have hx_symm : x ∈ Set.Icc (1 / 3 - 1 / 24 : ℝ) (1 / 3 + 1 / 24) :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hy_symm : y ∈ Set.Icc (1 / 6 - 1 / 24 : ℝ) (1 / 6 + 1 / 24) :=
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have htarget := neg_one_lt_target_cos_lt_zero_on_symmBox hx_symm hy_symm
  have hcx_le_half : cosUnit x ≤ -1 / 2 := by
    rw [← cosUnit_one_div_three, cosUnit_def, cosUnit_def]
    exact Real.antitoneOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨by nlinarith [Real.pi_pos, hx.1], by nlinarith [Real.pi_pos, hx_symm.2]⟩
      (by nlinarith [Real.pi_pos, hx.1])
  set w : ℝ := 1 / 2 - z
  have hw_mem : 2 * Real.pi * w ∈ Set.Icc (0 : ℝ) Real.pi := by
    dsimp [w]; exact ⟨by nlinarith [Real.pi_pos, hz.2], by nlinarith [Real.pi_pos, hz.1]⟩
  have hy_mem : 2 * Real.pi * y ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨by nlinarith [Real.pi_pos, hy.1], by nlinarith [Real.pi_pos, hy_symm.2]⟩
  have hcos_w : Real.cos (2 * Real.pi * w) = 1 / 2 + cosUnit x + cosUnit y := by
    have h1 : Real.cos (2 * Real.pi * w) = -cosUnit z := by
      dsimp [w]
      rw [show 2 * Real.pi * (1 / 2 - z) = Real.pi - 2 * Real.pi * z by ring, Real.cos_pi_sub,
        ← cosUnit_def]
    linarith
  have hsin_w : Real.sin (2 * Real.pi * w) = sinUnit z := by
    dsimp [w]
    rw [show 2 * Real.pi * (1 / 2 - z) = Real.pi - 2 * Real.pi * z by ring, Real.sin_pi_sub,
      ← sinUnit_def]
  have hcos_w_pos : 0 < Real.cos (2 * Real.pi * w) := by linarith [htarget.2]
  have hw_lt_pi_half : 2 * Real.pi * w < Real.pi / 2 := by
    by_contra! hge
    have hle0 : Real.cos (2 * Real.pi * w) ≤ 0 := by
      rw [← Real.cos_pi_div_two]
      exact Real.antitoneOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩ hw_mem hge
    linarith
  have hcos_w_le_y : Real.cos (2 * Real.pi * w) ≤ Real.cos (2 * Real.pi * y) := by
    rw [hcos_w, ← cosUnit_def]
    linarith
  have hy_le_w : 2 * Real.pi * y ≤ 2 * Real.pi * w := by
    by_contra! hlt
    exact (Real.strictAntiOn_cos hw_mem hy_mem hlt).not_ge hcos_w_le_y
  have hsin_y_pos : 0 < sinUnit y := by
    rw [sinUnit_def]
    exact Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hy.1])
      (by linarith [hy_le_w, hw_lt_pi_half, Real.pi_pos])
  have hsin_y_le_z : sinUnit y ≤ sinUnit z := by
    rw [sinUnit_def, ← hsin_w]
    exact Real.monotoneOn_sin
      ⟨by linarith [Real.pi_pos, hy_mem.1], by linarith [hy_le_w, hw_lt_pi_half]⟩
      ⟨by linarith [Real.pi_pos, hw_mem.1], by linarith [hw_lt_pi_half]⟩ hy_le_w
  exact div_le_one_of_le₀ hsin_y_le_z (hsin_y_pos.le.trans hsin_y_le_z)

/-- **Non-Containment of Open Balls Around $(1, 1)$ on the One-Sided Box**: for $\delta \le 1/24$,
the image of the one-sided quadrant box $[1/3, 1/3 + \delta] \times [1/6, 1/6 + \delta]$ under
$(x, y) \mapsto (s(x)/s(z), s(y)/s(z))$ ($z \in [0, 1/2]$, $1 + 2c(x) + 2c(y) + 2c(z) = 0$) does
not contain any open ball centered at $(1, 1)$. -/
theorem not_exists_ball_one_one_subset_image_oneSidedBox {δ : ℝ} (hδ_le : δ ≤ 1 / 24) :
    ¬ ∃ ε > (0 : ℝ),
      Metric.ball (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2)) ε ⊆
        {q : EuclideanSpace ℝ (Fin 2) |
          ∃ x ∈ Set.Icc (1 / 3 : ℝ) (1 / 3 + δ),
          ∃ y ∈ Set.Icc (1 / 6 : ℝ) (1 / 6 + δ),
          ∃ z ∈ Set.Icc (0 : ℝ) (1 / 2),
            1 + 2 * cosUnit x + 2 * cosUnit y + 2 * cosUnit z = 0 ∧
            q = WithLp.toLp 2 ![sinUnit x / sinUnit z, sinUnit y / sinUnit z]} := by
  rintro ⟨ε, hε, hsub⟩
  let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1 + ε / 2]
  have hq_ball : q ∈ Metric.ball (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2)) ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsq : ‖q - WithLp.toLp 2 ![1, 1]‖ ^ 2 < ε ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Fin.sum_univ_two]
      simp only [q, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, sub_self, Real.norm_eq_abs, abs_zero]
      nlinarith [sq_abs (1 + ε / 2 - 1)]
    nlinarith [norm_nonneg (q - WithLp.toLp 2 ![1, 1])]
  obtain ⟨x, hx, y, hy, z, hz, hrel, hq_eq⟩ := hsub hq_ball
  have hcoord1 : 1 + ε / 2 = sinUnit y / sinUnit z :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hq_eq
  linarith [sinUnit_div_le_one_on_oneSidedBox hδ_le hx hy hz hrel]

private noncomputable def ratioJacobianCle :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let a : ℝ := -4 * Real.pi / Real.sqrt 3
  let b : ℝ := -2 * Real.pi / Real.sqrt 3
  have hb : b ≠ 0 := div_ne_zero (by linarith [Real.pi_pos]) (by positivity)
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v ↦ WithLp.toLp 2 ![a * v 0 + b * v 1, b * v 0]
      map_add' := fun v w ↦ by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r v ↦ by
        ext i; fin_cases i <;> simp <;> ring
      invFun := fun w ↦ WithLp.toLp 2 ![b⁻¹ * w 1, b⁻¹ * (w 0 - a * (b⁻¹ * w 1))]
      left_inv := fun v ↦ by
        rw [PiLp.ext_iff, Fin.forall_fin_two]
        refine ⟨by simp [inv_mul_cancel_left₀ hb], ?_⟩
        change b⁻¹ * ((a * v 0 + b * v 1) - a * (b⁻¹ * (b * v 0))) = v 1
        field_simp [hb]; ring
      right_inv := fun w ↦ by
        rw [PiLp.ext_iff, Fin.forall_fin_two]
        refine ⟨?_, by simp [mul_inv_cancel_left₀ hb]⟩
        change a * (b⁻¹ * w 1) + b * (b⁻¹ * (w 0 - a * (b⁻¹ * w 1))) = w 0
        field_simp [hb]; ring }

private lemma ratioJacobianCle_apply_zero (v : EuclideanSpace ℝ (Fin 2)) :
    ratioJacobianCle v 0 =
      (-4 * Real.pi / Real.sqrt 3) * v 0 + (-2 * Real.pi / Real.sqrt 3) * v 1 := rfl

private lemma ratioJacobianCle_apply_one (v : EuclideanSpace ℝ (Fin 2)) :
    ratioJacobianCle v 1 = (-2 * Real.pi / Real.sqrt 3) * v 0 := rfl

private lemma hasStrictFDerivAt_zeroSumSinRatioMap_basepoint :
    HasStrictFDerivAt zeroSumSinRatioMap
      (ratioJacobianCle : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (WithLp.toLp 2 ![1 / 3, 1 / 6]) := by
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 3, 1 / 6]
  let e₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let e₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hp₀0 : p₀ 0 = 1 / 3 := rfl
  have hp₀1 : p₀ 1 = 1 / 6 := rfl
  have h2p0 : HasStrictFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) ↦ 2 * Real.pi * p 0)
      ((2 * Real.pi) • e₀) p₀ := e₀.hasStrictFDerivAt.const_mul (2 * Real.pi)
  have h2p1 : HasStrictFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) ↦ 2 * Real.pi * p 1)
      ((2 * Real.pi) • e₁) p₀ := e₁.hasStrictFDerivAt.const_mul (2 * Real.pi)
  have hsin0 : HasStrictFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) ↦ sinUnit (p 0))
      (Real.cos (2 * Real.pi * p₀ 0) • ((2 * Real.pi) • e₀)) p₀ := by
    simpa only [Function.comp_def, ← sinUnit_def] using
      (Real.hasStrictDerivAt_sin (2 * Real.pi * p₀ 0)).comp_hasStrictFDerivAt p₀ h2p0
  have hsin1 : HasStrictFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) ↦ sinUnit (p 1))
      (Real.cos (2 * Real.pi * p₀ 1) • ((2 * Real.pi) • e₁)) p₀ := by
    simpa only [Function.comp_def, ← sinUnit_def] using
      (Real.hasStrictDerivAt_sin (2 * Real.pi * p₀ 1)).comp_hasStrictFDerivAt p₀ h2p1
  have hcos0 : HasStrictFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) ↦ cosUnit (p 0))
      ((-Real.sin (2 * Real.pi * p₀ 0)) • ((2 * Real.pi) • e₀)) p₀ := by
    simpa only [Function.comp_def, ← cosUnit_def] using
      (Real.hasStrictDerivAt_cos (2 * Real.pi * p₀ 0)).comp_hasStrictFDerivAt p₀ h2p0
  have hcos1 : HasStrictFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) ↦ cosUnit (p 1))
      ((-Real.sin (2 * Real.pi * p₀ 1)) • ((2 * Real.pi) • e₁)) p₀ := by
    simpa only [Function.comp_def, ← cosUnit_def] using
      (Real.hasStrictDerivAt_cos (2 * Real.pi * p₀ 1)).comp_hasStrictFDerivAt p₀ h2p1
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ -1 / 2 - cosUnit (p 0) - cosUnit (p 1)
  have hg_val : g p₀ = -1 / 2 := by
    dsimp [g]; rw [hp₀0, hp₀1, cosUnit_one_div_three, cosUnit_one_div_six]; ring
  have hg : HasStrictFDerivAt g
      (0 - (-Real.sin (2 * Real.pi * p₀ 0)) • ((2 * Real.pi) • e₀) -
        (-Real.sin (2 * Real.pi * p₀ 1)) • ((2 * Real.pi) • e₁)) p₀ :=
    ((hasStrictFDerivAt_const (-1 / 2 : ℝ) p₀).sub hcos0).sub hcos1
  let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ 1 - g p ^ 2
  have hh_val : h p₀ = 3 / 4 := by dsimp [h]; rw [hg_val]; norm_num
  have hh : HasStrictFDerivAt h
      (0 - (g p₀ • (0 - (-Real.sin (2 * Real.pi * p₀ 0)) • ((2 * Real.pi) • e₀) -
          (-Real.sin (2 * Real.pi * p₀ 1)) • ((2 * Real.pi) • e₁)) +
        g p₀ • (0 - (-Real.sin (2 * Real.pi * p₀ 0)) • ((2 * Real.pi) • e₀) -
          (-Real.sin (2 * Real.pi * p₀ 1)) • ((2 * Real.pi) • e₁)))) p₀ := by
    have hsq_eq : h = fun p ↦ 1 - g p * g p := by ext p; dsimp [h]; ring
    rw [hsq_eq]
    exact (hasStrictFDerivAt_const (1 : ℝ) p₀).sub (hg.mul hg)
  let s : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ sinUnit (zeroSumCosImplicitZ (p 0) (p 1))
  have hs_eq_sqrt : s = fun p ↦ Real.sqrt (h p) := by
    ext p; exact sinUnit_zeroSumCosImplicitZ (p 0) (p 1)
  have hs_val : s p₀ = Real.sqrt 3 / 2 := by
    dsimp [s]
    rw [hp₀0, hp₀1, zeroSumCosImplicitZ_one_div_three_one_div_six, sinUnit_one_div_three]
  have hs_ne : s p₀ ≠ 0 := by rw [hs_val]; positivity
  have hh_ne : h p₀ ≠ 0 := by rw [hh_val]; norm_num
  set dh := 0 - (g p₀ • (0 - (-Real.sin (2 * Real.pi * p₀ 0)) • ((2 * Real.pi) • e₀) -
      (-Real.sin (2 * Real.pi * p₀ 1)) • ((2 * Real.pi) • e₁)) +
    g p₀ • (0 - (-Real.sin (2 * Real.pi * p₀ 0)) • ((2 * Real.pi) • e₀) -
      (-Real.sin (2 * Real.pi * p₀ 1)) • ((2 * Real.pi) • e₁)))
  have hs : HasStrictFDerivAt s ((1 / (2 * Real.sqrt (h p₀))) • dh) p₀ := by
    rw [hs_eq_sqrt]
    exact (Real.hasStrictDerivAt_sqrt hh_ne).comp_hasStrictFDerivAt p₀ hh
  set ds := (1 / (2 * Real.sqrt (h p₀))) • dh
  have hsinv : HasStrictFDerivAt (fun p ↦ (s p)⁻¹) ((-(s p₀ ^ 2)⁻¹) • ds) p₀ :=
    (hasStrictDerivAt_inv hs_ne).comp_hasStrictFDerivAt p₀ hs
  have hf0_mul := hsin0.mul hsinv
  have hf1_mul := hsin1.mul hsinv
  have hsqrt34 : Real.sqrt (3 / 4 : ℝ) = Real.sqrt 3 / 2 := by
    rw [Real.sqrt_div (by norm_num), show Real.sqrt (4 : ℝ) = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := by positivity
  rw [hasStrictFDerivAt_piLp, Fin.forall_fin_two]
  refine ⟨?_, ?_⟩
  · have hfn0 : (fun x : EuclideanSpace ℝ (Fin 2) ↦ zeroSumSinRatioMap x 0) =
        ((fun p ↦ sinUnit (p 0)) * fun p ↦ (s p)⁻¹) := by
      ext p; exact div_eq_mul_inv _ _
    have hdf0 : sinUnit (p₀ 0) • ((-(s p₀ ^ 2)⁻¹) • ds) +
        (s p₀)⁻¹ • (Real.cos (2 * Real.pi * p₀ 0) • ((2 * Real.pi) • e₀)) =
        e₀.comp (ratioJacobianCle : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, add_apply,
        sub_apply, smul_apply, zero_apply, PiLp.proj_apply, ratioJacobianCle_apply_zero,
        smul_eq_mul, e₀, e₁, ds, dh, hs_val, hh_val, hg_val, hsqrt34, ← cosUnit_def,
        ← sinUnit_def, hp₀0, hp₀1, cosUnit_one_div_three, sinUnit_one_div_three,
        sinUnit_one_div_six]
      field_simp [hsqrt3_ne]; ring
    rw [hfn0, ← hdf0]
    exact hf0_mul
  · have hfn1 : (fun x : EuclideanSpace ℝ (Fin 2) ↦ zeroSumSinRatioMap x 1) =
        ((fun p ↦ sinUnit (p 1)) * fun p ↦ (s p)⁻¹) := by
      ext p; exact div_eq_mul_inv _ _
    have hdf1 : sinUnit (p₀ 1) • ((-(s p₀ ^ 2)⁻¹) • ds) +
        (s p₀)⁻¹ • (Real.cos (2 * Real.pi * p₀ 1) • ((2 * Real.pi) • e₁)) =
        e₁.comp (ratioJacobianCle : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, add_apply,
        sub_apply, smul_apply, zero_apply, PiLp.proj_apply, ratioJacobianCle_apply_one,
        smul_eq_mul, e₀, e₁, ds, dh, hs_val, hh_val, hg_val, hsqrt34, ← cosUnit_def,
        ← sinUnit_def, hp₀0, hp₀1, cosUnit_one_div_six, sinUnit_one_div_three,
        sinUnit_one_div_six]
      field_simp [hsqrt3_ne]; ring
    rw [hfn1, ← hdf1]
    exact hf1_mul

/-- **Open-Ball Containment Around $(1, 1)$ on Symmetric Neighborhoods**: for every
$0 < \delta \le 1/24$, the image of $[1/3 - \delta, 1/3 + \delta] \times
[1/6 - \delta, 1/6 + \delta]$ under $(x, y) \mapsto (s(x)/s(z), s(y)/s(z))$ (with $z \in [0, 1/2]$,
$s(z) > 0$, and $1 + 2c(x) + 2c(y) + 2c(z) = 0$) contains an open Euclidean ball centered at
$(1, 1)$. -/
theorem exists_ball_one_one_subset_image_symmBox
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 24) :
    ∃ ε > (0 : ℝ),
      Metric.ball (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2)) ε ⊆
        {q : EuclideanSpace ℝ (Fin 2) |
          ∃ x ∈ Set.Icc (1 / 3 - δ : ℝ) (1 / 3 + δ),
          ∃ y ∈ Set.Icc (1 / 6 - δ : ℝ) (1 / 6 + δ),
          ∃ z ∈ Set.Icc (0 : ℝ) (1 / 2),
            0 < sinUnit z ∧
            1 + 2 * cosUnit x + 2 * cosUnit y + 2 * cosUnit z = 0 ∧
            q = WithLp.toLp 2 ![sinUnit x / sinUnit z, sinUnit y / sinUnit z]} := by
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 3, 1 / 6]
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p 0 ∈ Set.Icc (1 / 3 - δ : ℝ) (1 / 3 + δ) ∧
      p 1 ∈ Set.Icc (1 / 6 - δ : ℝ) (1 / 6 + δ)}
  have hS_nhds : S ∈ 𝓝 p₀ := by
    refine Filter.mem_of_superset (Metric.ball_mem_nhds p₀ hδ_pos) fun p hp ↦ ?_
    rw [Metric.mem_ball, dist_eq_norm] at hp
    have hsq : (p 0 - 1 / 3) ^ 2 + (p 1 - 1 / 6) ^ 2 = ‖p - p₀‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Fin.sum_univ_two]
      simp [p₀, Real.norm_eq_abs, sq_abs]
    have h0 : |p 0 - 1 / 3| ≤ δ := by
      have hle : |p 0 - 1 / 3| ^ 2 ≤ δ ^ 2 := by
        rw [sq_abs]
        nlinarith [sq_nonneg (p 1 - 1 / 6), norm_nonneg (p - p₀)]
      nlinarith [abs_nonneg (p 0 - 1 / 3)]
    have h1 : |p 1 - 1 / 6| ≤ δ := by
      have hle : |p 1 - 1 / 6| ^ 2 ≤ δ ^ 2 := by
        rw [sq_abs]
        nlinarith [sq_nonneg (p 0 - 1 / 3), norm_nonneg (p - p₀)]
      nlinarith [abs_nonneg (p 1 - 1 / 6)]
    exact ⟨⟨by linarith [(abs_le.1 h0).1], by linarith [(abs_le.1 h0).2]⟩,
      ⟨by linarith [(abs_le.1 h1).1], by linarith [(abs_le.1 h1).2]⟩⟩
  have hmap_eq := hasStrictFDerivAt_zeroSumSinRatioMap_basepoint.map_nhds_eq_of_equiv
  rw [zeroSumSinRatioMap_one_div_three_one_div_six] at hmap_eq
  have himg_nhds : zeroSumSinRatioMap '' S ∈ 𝓝 (WithLp.toLp 2 ![1, 1]) := by
    rw [← hmap_eq]
    exact Filter.image_mem_map hS_nhds
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 himg_nhds
  refine ⟨ε, hε, fun q hq ↦ ?_⟩
  obtain ⟨p, ⟨hx, hy⟩, rfl⟩ := hball hq
  have hx24 : p 0 ∈ Set.Icc (1 / 3 - 1 / 24 : ℝ) (1 / 3 + 1 / 24) :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hy24 : p 1 ∈ Set.Icc (1 / 6 - 1 / 24 : ℝ) (1 / 6 + 1 / 24) :=
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  obtain ⟨ht_lo, ht_hi⟩ := neg_one_lt_target_cos_lt_zero_on_symmBox hx24 hy24
  let z := zeroSumCosImplicitZ (p 0) (p 1)
  have hsin_pos : 0 < sinUnit z := by
    rw [sinUnit_zeroSumCosImplicitZ]
    exact Real.sqrt_pos.2 (by nlinarith)
  exact ⟨p 0, hx, p 1, hy, z, zeroSumCosImplicitZ_mem_Icc (p 0) (p 1), hsin_pos,
    zeroSum_zeroSumCosImplicitZ ht_lo.le (by linarith), rfl⟩

end BoxBoundsAndDiffeo

/-! ### Badly Approximable Zero-Sum Configuration and the $f(7, N) = O(N^{-3/2})$ Theorem -/

/-- Existence of a real triple $\vec{\alpha} = (\alpha_0, \alpha_1, \alpha_2) \in \mathbb{R}^3$
satisfying $1 + \sum_{i=0}^2 (e(\alpha_i) + e(-\alpha_i)) = 0$ and $s(\alpha_2) \neq 0$ whose
sine-ratio linear form $x_0 s(\alpha_0)/s(\alpha_2) + x_1 s(\alpha_1)/s(\alpha_2)$ approximates
every $\theta \in \mathbb{R}$ modulo $\mathbb{Z}$ within $C X^{-2}$ for integer vectors
$|x_0|, |x_1| \le X$. -/
theorem exists_zeroSum_angles_inhomogeneous_approx :
    ∃ α : Fin 3 → ℝ,
      1 + ∑ i : Fin 3, (CircleMethod.stdExp (α i) + CircleMethod.stdExp (-α i)) = 0 ∧
      sinUnit (α 2) ≠ 0 ∧
      ∃ C > (0 : ℝ), ∀ (X : ℝ), 0 < X → ∀ θ : ℝ,
        ∃ x : Fin 2 → ℤ, ‖fun j ↦ (x j : ℝ)‖ ≤ X ∧
          Real.distInt ((x 0 : ℝ) * (sinUnit (α 0) / sinUnit (α 2)) +
            (x 1 : ℝ) * (sinUnit (α 1) / sinUnit (α 2)) - θ) ≤
            C * X ^ (-2 : ℝ) := by
  obtain ⟨ε, hε, hball_sub⟩ :=
    exists_ball_one_one_subset_image_symmBox (δ := 1 / 24) (by norm_num) le_rfl
  obtain ⟨t, ht_ball, c, hc_pos, hc_bad⟩ :=
    exists_mem_ball_badlyApproximablePair_euclidean (WithLp.toLp 2 ![1, 1]) hε
  obtain ⟨α₀, -, α₁, -, α₂, -, hsin_pos, hcos_rel, ht_eq⟩ := hball_sub ht_ball
  have ht0 : t 0 = sinUnit α₀ / sinUnit α₂ :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) ht_eq
  have ht1 : t 1 = sinUnit α₁ / sinUnit α₂ :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) ht_eq
  let α : Fin 3 → ℝ := ![α₀, α₁, α₂]
  have hsum_exp :
      1 + ∑ i : Fin 3, (CircleMethod.stdExp (α i) + CircleMethod.stdExp (-α i)) = 0 := by
    rw [Fin.sum_univ_three]
    change 1 + ((CircleMethod.stdExp α₀ + CircleMethod.stdExp (-α₀)) +
      (CircleMethod.stdExp α₁ + CircleMethod.stdExp (-α₁)) +
      (CircleMethod.stdExp α₂ + CircleMethod.stdExp (-α₂))) = 0
    rw [stdExp_add_stdExp_neg, stdExp_add_stdExp_neg, stdExp_add_stdExp_neg]
    have hcos_rel' : (1 : ℝ) + (2 * cosUnit α₀ + 2 * cosUnit α₁ +
        2 * cosUnit α₂) = 0 := by linarith
    exact_mod_cast hcos_rel'
  refine ⟨α, hsum_exp, hsin_pos.ne', 729 / c ^ 2, by positivity, fun X hX θ ↦ ?_⟩
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ t j
  set Y : ℝ := (c * X / 9) ^ 2
  have hY_pos : 0 < Y := by positivity
  have hM : ∀ y : Fin 1 → ℤ, y ≠ 0 → ‖fun i ↦ (y i : ℝ)‖ ≤ Y →
      bugeaudLaurentConst 2 1 * X⁻¹ ≤ colFormDist A (fun i ↦ (y i : ℝ)) := by
    intro y hy_ne hy_norm
    have hy0_ne : y 0 ≠ 0 := fun h0 ↦ hy_ne (by ext i; fin_cases i; exact h0)
    have hy0_abs : |(y 0 : ℝ)| ≤ Y := by
      simpa only [Real.norm_eq_abs] using
        (norm_le_pi_norm (fun i : Fin 1 ↦ (y i : ℝ)) 0).trans hy_norm
    have hbad := hc_bad Y hY_pos (y 0) hy0_ne hy0_abs
    have hY_rpow : c * Y ^ (-(1 / 2 : ℝ)) = bugeaudLaurentConst 2 1 * X⁻¹ := by
      rw [bugeaudLaurentConst_two_one, Real.rpow_neg hY_pos.le, ← Real.sqrt_eq_rpow]
      have hsqrt : Real.sqrt Y = c * X / 9 := Real.sqrt_sq (by positivity)
      rw [hsqrt]
      field_simp [hc_pos.ne', hX.ne']
    rw [hY_rpow] at hbad
    refine hbad.trans (max_le ?_ ?_)
    · rw [colFormDist_def]
      have h0 := distInt_le_distIntVec (A.transpose.mulVec fun i ↦ (y i : ℝ)) 0
      simpa [A, Matrix.mulVec, dotProduct] using h0
    · rw [colFormDist_def]
      have h1 := distInt_le_distIntVec (A.transpose.mulVec fun i ↦ (y i : ℝ)) 1
      simpa [A, Matrix.mulVec, dotProduct] using h1
  obtain ⟨x, hxX, hxθ⟩ :=
    exists_int_forall_distInt_rowForm_sub_le_of_colFormDist_ge
      (le_refl 1) (by omega : 1 ≤ 2) A hX hY_pos hM ![θ]
  refine ⟨x, hxX, ?_⟩
  have hxθ0 := hxθ 0
  rw [bugeaudLaurentConst_two_one, rowForm_apply, Fin.sum_univ_two] at hxθ0
  simp only [A, Matrix.of_apply, Matrix.cons_val_zero, ht0, ht1] at hxθ0
  have hform : sinUnit α₀ / sinUnit α₂ * (x 0 : ℝ) +
      sinUnit α₁ / sinUnit α₂ * (x 1 : ℝ) - θ =
      (x 0 : ℝ) * (sinUnit (α 0) / sinUnit (α 2)) +
        (x 1 : ℝ) * (sinUnit (α 1) / sinUnit (α 2)) - θ := by
    have h0 : α 0 = α₀ := rfl
    have h1 : α 1 = α₁ := rfl
    have h2 : α 2 = α₂ := rfl
    rw [h0, h1, h2]; ring
  rw [hform] at hxθ0
  have hrhs : 9 * Y⁻¹ = 729 / c ^ 2 * X ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hX.le, Real.rpow_natCast]
    dsimp [Y]
    field_simp [hc_pos.ne', hX.ne']
    ring
  exact hxθ0.trans_eq hrhs

private lemma rpow_seven_perturbation_identities {N : ℕ} (hN : 1 ≤ N) :
    let Q := (N : ℝ) ^ ((1 : ℝ) / 4)
    1 ≤ Q ∧
      Q ^ (-2 : ℝ) / (N : ℝ) = (N : ℝ) ^ (-(3 / 2 : ℝ)) ∧
      (Q / (N : ℝ)) ^ 2 = (N : ℝ) ^ (-(3 / 2 : ℝ)) := by
  intro Q
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hQ1 : 1 ≤ Q := by
    calc (1 : ℝ) = (1 : ℝ) ^ ((1 : ℝ) / 4) := by norm_num
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow zero_le_one hN1 (by norm_num)
  have hid1 : Q ^ (-2 : ℝ) / (N : ℝ) = (N : ℝ) ^ (-(3 / 2 : ℝ)) := by
    dsimp [Q]
    rw [← Real.rpow_mul hN_pos.le, div_eq_mul_inv, ← Real.rpow_neg_one (N : ℝ),
      ← Real.rpow_add hN_pos]
    norm_num
  have hid2 : (Q / (N : ℝ)) ^ 2 = (N : ℝ) ^ (-(3 / 2 : ℝ)) := by
    dsimp [Q]
    rw [div_eq_mul_inv, ← Real.rpow_neg_one (N : ℝ), ← Real.rpow_add hN_pos,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul hN_pos.le]
    norm_num
  exact ⟨hQ1, hid1, hid2⟩

private lemma exists_minNonzeroRootSumNorm_seven_le_of_forall_ne_zero :
    ∃ C₂ > (0 : ℝ), ∀ N : ℕ, 1 ≤ N →
      (¬ ∃ z : Fin 7 → ℤ, ∑ j : Fin 7, CircleMethod.stdExp ((z j : ℝ) / (N : ℝ)) = 0) →
      minNonzeroRootSumNorm 7 N ≤ C₂ * (N : ℝ) ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨α, hsum_exp, hsin2, C₀, hC₀_pos, happrox⟩ :=
    exists_zeroSum_angles_inhomogeneous_approx
  have hcos_sum : 1 + 2 * ∑ i : Fin 3, cosUnit (α i) = 0 := by
    have h1 := hsum_exp
    rw [Fin.sum_univ_three] at h1 ⊢
    simp only [stdExp_add_stdExp_neg] at h1
    have hcast :
        ((1 + 2 * (cosUnit (α 0) + cosUnit (α 1) + cosUnit (α 2)) : ℝ) : ℂ) = 0 := by
      push_cast; linear_combination h1
    exact Complex.ofReal_eq_zero.1 hcast
  set t₀ : ℝ := sinUnit (α 0) / sinUnit (α 2)
  set t₁ : ℝ := sinUnit (α 1) / sinUnit (α 2)
  set K_θ : ℝ := (|t₀| + |t₁| + 1) / 2
  set M : ℝ := |t₀| + |t₁| + K_θ + 2
  have hM_pos : 0 < M := by dsimp [M, K_θ]; positivity
  set C₂ : ℝ := 4 * Real.pi * |sinUnit (α 2)| * C₀ + 12 * Real.pi ^ 2 * M ^ 2
  refine ⟨C₂, by dsimp [C₂]; positivity, fun N hN hrat ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  obtain ⟨hQ1, hQ_lin, hQ_quad⟩ := rpow_seven_perturbation_identities hN
  set Q : ℝ := (N : ℝ) ^ ((1 : ℝ) / 4)
  have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ1
  let x : Fin 3 → ℤ := fun i ↦ round ((N : ℝ) * α i)
  have hx_err (i : Fin 3) : |(x i : ℝ) - (N : ℝ) * α i| ≤ 1 / 2 := by
    rw [abs_sub_comm, ← Real.distInt_def]; exact Real.distInt_le_half _
  let θ : ℝ := -(t₀ * ((x 0 : ℝ) - (N : ℝ) * α 0) +
    t₁ * ((x 1 : ℝ) - (N : ℝ) * α 1) + ((x 2 : ℝ) - (N : ℝ) * α 2))
  have hθ_abs : |θ| ≤ K_θ := by
    dsimp [θ, K_θ]; rw [abs_neg]
    calc |t₀ * ((x 0 : ℝ) - (N : ℝ) * α 0) +
            t₁ * ((x 1 : ℝ) - (N : ℝ) * α 1) + ((x 2 : ℝ) - (N : ℝ) * α 2)|
        ≤ |t₀ * ((x 0 : ℝ) - (N : ℝ) * α 0) + t₁ * ((x 1 : ℝ) - (N : ℝ) * α 1)| +
            |(x 2 : ℝ) - (N : ℝ) * α 2| := abs_add_le _ _
      _ ≤ |t₀| * |(x 0 : ℝ) - (N : ℝ) * α 0| + |t₁| * |(x 1 : ℝ) - (N : ℝ) * α 1| +
            |(x 2 : ℝ) - (N : ℝ) * α 2| := by
          rw [← abs_mul, ← abs_mul]; gcongr; exact abs_add_le _ _
      _ ≤ |t₀| * (1 / 2) + |t₁| * (1 / 2) + 1 / 2 := by
          gcongr; exacts [hx_err 0, hx_err 1, hx_err 2]
      _ = (|t₀| + |t₁| + 1) / 2 := by ring
  obtain ⟨u, huQ, hu_dist⟩ := happrox Q hQ_pos θ
  have hu0_abs : |(u 0 : ℝ)| ≤ Q := by
    simpa only [Real.norm_eq_abs] using
      (norm_le_pi_norm (fun j : Fin 2 ↦ (u j : ℝ)) 0).trans huQ
  have hu1_abs : |(u 1 : ℝ)| ≤ Q := by
    simpa only [Real.norm_eq_abs] using
      (norm_le_pi_norm (fun j : Fin 2 ↦ (u j : ℝ)) 1).trans huQ
  set w : ℝ := (u 0 : ℝ) * t₀ + (u 1 : ℝ) * t₁ - θ
  let u₂ : ℤ := -round w
  have hw_u₂_err : |w + (u₂ : ℝ)| ≤ C₀ * Q ^ (-2 : ℝ) := by
    rw [show w + (u₂ : ℝ) = w - (round w : ℝ) by dsimp [u₂]; push_cast; ring, ← Real.distInt_def]
    exact hu_dist
  have hw_abs : |w| ≤ (|t₀| + |t₁| + K_θ) * Q := by
    dsimp [w]
    calc |(u 0 : ℝ) * t₀ + (u 1 : ℝ) * t₁ - θ|
        ≤ |(u 0 : ℝ) * t₀ + (u 1 : ℝ) * t₁| + |θ| := abs_sub _ _
      _ ≤ |(u 0 : ℝ)| * |t₀| + |(u 1 : ℝ)| * |t₁| + |θ| := by
          rw [← abs_mul, ← abs_mul]; gcongr; exact abs_add_le _ _
      _ ≤ Q * |t₀| + Q * |t₁| + K_θ * Q := by
          have hK_pos : 0 ≤ K_θ := by dsimp [K_θ]; positivity
          exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hu0_abs (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hu1_abs (abs_nonneg _)))
            (hθ_abs.trans (le_mul_of_one_le_right hK_pos hQ1))
      _ = (|t₀| + |t₁| + K_θ) * Q := by ring
  have hu₂_abs : |(u₂ : ℝ)| ≤ (|t₀| + |t₁| + K_θ + 1 / 2) * Q := by
    have hhalf : |w - (round w : ℝ)| ≤ 1 / 2 := by
      rw [← Real.distInt_def]; exact Real.distInt_le_half w
    have hround : |(u₂ : ℝ)| ≤ |w| + |w - (round w : ℝ)| := by
      have h1 : |(u₂ : ℝ)| = |w - (w - (round w : ℝ))| := by
        dsimp [u₂]; push_cast
        rw [show -(round w : ℝ) = -(w - (w - (round w : ℝ))) by ring, abs_neg]
      rw [h1]; exact abs_sub _ _
    linarith
  let y : Fin 3 → ℤ := ![x 0 + u 0, x 1 + u 1, x 2 + u₂]
  let h : Fin 3 → ℝ := fun i ↦ (y i : ℝ) / (N : ℝ) - α i
  have hh_abs : ∀ i : Fin 3, |h i| ≤ M * (Q / (N : ℝ)) := by
    have hnum : ∀ i : Fin 3, |(y i : ℝ) - (N : ℝ) * α i| ≤ M * Q := by
      intro i
      match i with
      | ⟨0, _⟩ =>
        change |((x 0 + u 0 : ℤ) : ℝ) - (N : ℝ) * α 0| ≤ M * Q
        push_cast
        calc |(x 0 : ℝ) + (u 0 : ℝ) - (N : ℝ) * α 0|
            = |((x 0 : ℝ) - (N : ℝ) * α 0) + (u 0 : ℝ)| := by ring_nf
          _ ≤ 1 / 2 + Q := (abs_add_le _ _).trans (add_le_add (hx_err 0) hu0_abs)
          _ ≤ M * Q := by dsimp [M, K_θ]; nlinarith [abs_nonneg t₀, abs_nonneg t₁]
      | ⟨1, _⟩ =>
        change |((x 1 + u 1 : ℤ) : ℝ) - (N : ℝ) * α 1| ≤ M * Q
        push_cast
        calc |(x 1 : ℝ) + (u 1 : ℝ) - (N : ℝ) * α 1|
            = |((x 1 : ℝ) - (N : ℝ) * α 1) + (u 1 : ℝ)| := by ring_nf
          _ ≤ 1 / 2 + Q := (abs_add_le _ _).trans (add_le_add (hx_err 1) hu1_abs)
          _ ≤ M * Q := by dsimp [M, K_θ]; nlinarith [abs_nonneg t₀, abs_nonneg t₁]
      | ⟨2, _⟩ =>
        change |((x 2 + u₂ : ℤ) : ℝ) - (N : ℝ) * α 2| ≤ M * Q
        push_cast
        calc |(x 2 : ℝ) + (u₂ : ℝ) - (N : ℝ) * α 2|
            = |((x 2 : ℝ) - (N : ℝ) * α 2) + (u₂ : ℝ)| := by ring_nf
          _ ≤ 1 / 2 + (|t₀| + |t₁| + K_θ + 1 / 2) * Q :=
              (abs_add_le _ _).trans (add_le_add (hx_err 2) hu₂_abs)
          _ ≤ M * Q := by dsimp [M]; nlinarith
    intro i
    rw [show h i = ((y i : ℝ) - (N : ℝ) * α i) / (N : ℝ) by dsimp [h]; field_simp [hN_pos.ne'],
      abs_div, abs_of_pos hN_pos]
    exact (div_le_div_of_nonneg_right (hnum i) hN_pos.le).trans_eq (by ring)
  let rem : Fin 3 → ℝ := fun i ↦
    cosUnit ((y i : ℝ) / (N : ℝ)) -
      (cosUnit (α i) - 2 * Real.pi * sinUnit (α i) * h i)
  have hrem_abs (i : Fin 3) : |rem i| ≤ 2 * Real.pi ^ 2 * M ^ 2 * (N : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have htaylor := abs_cosUnit_add_sub_le (α i) (h i)
    rw [show α i + h i = (y i : ℝ) / (N : ℝ) by dsimp [h]; ring] at htaylor
    have hsq : h i ^ 2 ≤ M ^ 2 * (N : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [← sq_abs (h i), ← hQ_quad, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hh_abs i) 2
    exact htaylor.trans ((mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by ring))
  have hlin_sum : ∑ i : Fin 3, sinUnit (α i) * h i =
      sinUnit (α 2) * (w + (u₂ : ℝ)) / (N : ℝ) := by
    rw [Fin.sum_univ_three]; dsimp [h, y, w, θ]
    rw [show sinUnit (α 0) = t₀ * sinUnit (α 2) from (div_mul_cancel₀ _ hsin2).symm,
      show sinUnit (α 1) = t₁ * sinUnit (α 2) from (div_mul_cancel₀ _ hsin2).symm]
    push_cast; field_simp [hN_pos.ne']; ring
  have htotal_real_abs :
      |1 + 2 * ∑ i : Fin 3, cosUnit ((y i : ℝ) / (N : ℝ))| ≤
        C₂ * (N : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have hdecomp : 1 + 2 * ∑ i : Fin 3, cosUnit ((y i : ℝ) / (N : ℝ)) =
        (1 + 2 * ∑ i : Fin 3, cosUnit (α i)) -
          4 * Real.pi * (∑ i : Fin 3, sinUnit (α i) * h i) +
          2 * (rem 0 + rem 1 + rem 2) := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]; dsimp [rem]; ring
    rw [hdecomp, hcos_sum, zero_sub, hlin_sum]
    have hterm1 : |-(4 * Real.pi * (sinUnit (α 2) * (w + (u₂ : ℝ)) / (N : ℝ)))| ≤
        4 * Real.pi * |sinUnit (α 2)| * C₀ * (N : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [abs_neg, show 4 * Real.pi * (sinUnit (α 2) * (w + (u₂ : ℝ)) / (N : ℝ)) =
        (4 * Real.pi * sinUnit (α 2)) * ((w + (u₂ : ℝ)) / (N : ℝ)) by ring,
        abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi),
        abs_div, abs_of_pos hN_pos]
      calc 4 * Real.pi * |sinUnit (α 2)| * (|w + (u₂ : ℝ)| / (N : ℝ))
          ≤ 4 * Real.pi * |sinUnit (α 2)| * ((C₀ * Q ^ (-2 : ℝ)) / (N : ℝ)) := by gcongr
        _ = 4 * Real.pi * |sinUnit (α 2)| * C₀ * (N : ℝ) ^ (-(3 / 2 : ℝ)) := by
            rw [← hQ_lin]; ring
    have hterm2 : |2 * (rem 0 + rem 1 + rem 2)| ≤
        12 * Real.pi ^ 2 * M ^ 2 * (N : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [abs_mul, abs_of_pos two_pos]
      have h3 : |rem 0 + rem 1 + rem 2| ≤ |rem 0| + |rem 1| + |rem 2| := by
        calc |rem 0 + rem 1 + rem 2|
            ≤ |rem 0 + rem 1| + |rem 2| := abs_add_le _ _
          _ ≤ (|rem 0| + |rem 1|) + |rem 2| := by gcongr; exact abs_add_le _ _
      linarith [hrem_abs 0, hrem_abs 1, hrem_abs 2]
    exact (abs_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by dsimp [C₂]; ring))
  let z : Fin 7 → ℤ := ![0, y 0, -y 0, y 1, -y 1, y 2, -y 2]
  let ζ : Fin 7 → ℂ := fun j ↦ CircleMethod.stdExp ((z j : ℝ) / (N : ℝ))
  have hζ_pow : ∀ j : Fin 7, ζ j ^ N = 1 := fun j ↦ stdExp_div_natCast_pow (z j) hN
  have hζ_ne : ∑ j : Fin 7, ζ j ≠ 0 := fun h0 ↦ hrat ⟨z, h0⟩
  have hζ_sum : ∑ j : Fin 7, ζ j =
      ((1 + 2 * ∑ i : Fin 3, cosUnit ((y i : ℝ) / (N : ℝ)) : ℝ) : ℂ) := by
    rw [Fin.sum_univ_seven, Fin.sum_univ_three]; dsimp [ζ, z]
    have hneg_pair (m : ℤ) :
        CircleMethod.stdExp ((m : ℝ) / (N : ℝ)) +
          CircleMethod.stdExp (-(m : ℝ) / (N : ℝ)) =
          2 * (cosUnit ((m : ℝ) / (N : ℝ)) : ℂ) := by
      rw [show -(m : ℝ) / (N : ℝ) = -((m : ℝ) / (N : ℝ)) by ring]
      exact stdExp_add_stdExp_neg _
    rw [show CircleMethod.stdExp (((0 : ℤ) : ℝ) / (N : ℝ)) = 1 by simp]
    push_cast
    linear_combination hneg_pair (y 0) + hneg_pair (y 1) + hneg_pair (y 2)
  calc minNonzeroRootSumNorm 7 N
      ≤ ‖∑ j : Fin 7, ζ j‖ := minNonzeroRootSumNorm_le_of_sum_ne_zero hζ_pow hζ_ne
    _ = |1 + 2 * ∑ i : Fin 3, cosUnit ((y i : ℝ) / (N : ℝ))| := by
        rw [hζ_sum, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ C₂ * (N : ℝ) ^ (-(3 / 2 : ℝ)) := htotal_real_abs

/-- **Explicit Uniform Upper Bound on $f(7, N)$**: there exists an absolute constant $C > 0$ such
that $f(7, N) \le C N^{-3/2}$ for every positive integer $N \ge 1$. -/
theorem exists_minNonzeroRootSumNorm_seven_le :
    ∃ C > (0 : ℝ), ∀ N : ℕ, 1 ≤ N →
      minNonzeroRootSumNorm 7 N ≤ C * (N : ℝ) ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    exists_minNonzeroRootSumNorm_le_of_exists_sum_stdExp_eq_zero 7 (by omega)
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_minNonzeroRootSumNorm_seven_le_of_forall_ne_zero
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁_pos (le_max_left _ _), fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hrpow_pos : 0 < (N : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos hN_pos _
  by_cases hrat : ∃ z : Fin 7 → ℤ, ∑ j : Fin 7, CircleMethod.stdExp ((z j : ℝ) / (N : ℝ)) = 0
  · have hbound := hC₁ N hrat
    have hexp : (2 * ((7 : ℕ) : ℝ) - 2) / (((7 : ℕ) : ℝ) + 1) = 3 / 2 := by norm_num
    rw [hexp, div_eq_mul_inv, ← Real.rpow_neg hN_pos.le] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hrpow_pos.le)
  · exact (hC₂ N hN hrat).trans (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hrpow_pos.le)

/-- **Asymptotic Seven-Term Root-of-Unity Sum Bound ($f(7, N) = O(N^{-3/2})$)**: the minimum
modulus of a non-vanishing sum of $7$ complex $N$-th roots of unity is $O(N^{-3/2})$ as
$N \to \infty$. -/
theorem minNonzeroRootSumNorm_seven_isBigO :
    (fun N : ℕ ↦ minNonzeroRootSumNorm 7 N) =O[Filter.atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ (-(3 / 2 : ℝ))) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_minNonzeroRootSumNorm_seven_le
  refine Asymptotics.IsBigO.of_bound C (Filter.eventually_atTop.2 ⟨1, fun N hN ↦ ?_⟩)
  have hf_pos : 0 < minNonzeroRootSumNorm 7 N := minNonzeroRootSumNorm_pos (by omega) hN
  have hrpow_pos : 0 < (N : ℝ) ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_pos_of_pos (by exact_mod_cast hN) _
  rw [Real.norm_of_nonneg hf_pos.le, Real.norm_of_nonneg hrpow_pos.le]
  exact hC N hN

end Papers.arxiv_2607_06098

end
