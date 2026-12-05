module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuerong Bian, Xu Xu, "Combinatorial Calabi
   flows on infinitely triangulated surfaces", arXiv:2610.25745,
   https://arxiv.org/abs/2610.25745. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DiscreteConformal.HyperbolicTriangle
public import Papers.arxiv_2610_25745.HyperbolicDefs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Hyperbolic Vertex-Scaling Stability, Thresholds, and Existence Time

Defines the hyperbolic first-derivative bound constant `hyperC1`, the explicit positive
vertex-scaling stability threshold `hyperDelta0`, and the hyperbolic short-time existence time
`hyperExistenceTime`, and proves the hyperbolic vertex-scaling angle stability lemma (`lem: hvac`)
and persistence of $\epsilon / 2$-uniform nondegeneracy (`rem: hvzl`) directly from scratch using
scale-free half-side hyperbolic identities.

## Main declarations

- `Papers.arxiv_2610_25745.hyperC1`, `Papers.arxiv_2610_25745.hyperC1_def`,
  `Papers.arxiv_2610_25745.hyperC1_pos`.
- `Papers.arxiv_2610_25745.hyperDelta0`, `Papers.arxiv_2610_25745.hyperDelta0_def`,
  `Papers.arxiv_2610_25745.hyperDelta0_pos`.
- `Papers.arxiv_2610_25745.hyperExistenceTime`,
  `Papers.arxiv_2610_25745.hyperExistenceTime_def`,
  `Papers.arxiv_2610_25745.hyperExistenceTime_pos`,
  `Papers.arxiv_2610_25745.hyperC1_mul_hyperExistenceTime`.
- `Papers.arxiv_2610_25745.hyperTriangle_vertexScaling_stability` (`lem: hvac`).
- `Papers.arxiv_2610_25745.isPHUniformlyNondegenerate_hyperConformalScale_of_le_hyperDelta0`
  (`rem: hvzl`),
  `Papers.arxiv_2610_25745.isPHUniformlyNondegenerate_hyperConformalScale_of_linfNorm_le`,
  `Papers.arxiv_2610_25745.isHyperStarAdmissible_of_le_hyperDelta0`.

## Source correspondence

Corresponds to Section 3.2 (`Lem: HUniformFirstDer`, `lem: hvac`, `rem: hvzl`, and `T₂` in the
proof of `thm:vxste` (b)) of Yuerong Bian and Xu Xu, *Combinatorial Calabi Flows on Infinitely
Triangulated Surfaces* (`arXiv:2610.25745v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_25745

open DiscreteConformal AbstractSimplicialComplex PreAbstractSimplicialComplex Set

section HyperbolicStabilitySection

variable {V : Type*}

/-! ### 1. First-Derivative Bound Constant, Stability Threshold, and Existence Time -/

/-- Uniform first-derivative bound constant
$\mathcal C_1(\epsilon, D) = \pi D^2 \cot \epsilon + 2 D (D + 2) \pi \cot \epsilon$
from `Lem: HUniformFirstDer`. -/
noncomputable def hyperC1 (ε : ℝ) (D : ℕ) : ℝ :=
  Real.pi * (D : ℝ) ^ 2 * Real.cot ε + 2 * (D : ℝ) * ((D : ℝ) + 2) * Real.pi * Real.cot ε

/-- Defining equality for `hyperC1`. -/
theorem hyperC1_def (ε : ℝ) (D : ℕ) :
    hyperC1 ε D =
      Real.pi * (D : ℝ) ^ 2 * Real.cot ε +
        2 * (D : ℝ) * ((D : ℝ) + 2) * Real.pi * Real.cot ε := by rfl

/-- Positivity of `hyperC1 ε D` for `ε ∈ (0, π / 2)` and `0 < D`. -/
theorem hyperC1_pos {ε : ℝ} {D : ℕ} (hε : 0 < ε) (hpi : ε < Real.pi / 2) (hD : 0 < D) :
    0 < hyperC1 ε D := by
  have hcot : 0 < Real.cot ε := cot_pos_of_pos_lt_pi_div_two hε hpi
  have hDr : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  rw [hyperC1_def]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  positivity

/-- Explicit positive conformal-factor stability threshold $\delta_0(\epsilon) > 0$ ensuring
triangle admissibility and $|\widehat\theta_r - \theta_r| \le \epsilon / 2$ under hyperbolic
vertex scaling. -/
noncomputable def hyperDelta0 (ε : ℝ) : ℝ :=
  let ε₀ := min ε (Real.pi / 3)
  let s₁ := Real.sin ε₀
  let η := 2 * Real.sin (ε₀ / 2) * Real.sin (ε₀ / 4)
  (1 / 6 : ℝ) * Real.log (1 + min (s₁ ^ 10 / 40) (s₁ ^ 4 * η / 60))

/-- Defining equality for `hyperDelta0`. -/
theorem hyperDelta0_def (ε : ℝ) :
    hyperDelta0 ε =
      (1 / 6 : ℝ) *
        Real.log
          (1 +
            min (Real.sin (min ε (Real.pi / 3)) ^ 10 / 40)
              (Real.sin (min ε (Real.pi / 3)) ^ 4 *
                  (2 * Real.sin (min ε (Real.pi / 3) / 2) *
                    Real.sin (min ε (Real.pi / 3) / 4)) / 60)) := by rfl

/-- Positivity of `hyperDelta0 ε` for every `ε > 0`. -/
theorem hyperDelta0_pos {ε : ℝ} (hε : 0 < ε) : 0 < hyperDelta0 ε := by
  rw [hyperDelta0_def]
  set ε₀ := min ε (Real.pi / 3)
  have hε₀ : 0 < ε₀ := lt_min hε (by linarith only [Real.pi_pos])
  have hε₀_le : ε₀ ≤ Real.pi / 3 := min_le_right _ _
  have hs₁ : 0 < Real.sin ε₀ :=
    Real.sin_pos_of_pos_of_lt_pi hε₀ (by linarith only [hε₀_le, Real.pi_pos])
  have hs₂ : 0 < Real.sin (ε₀ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith only [hε₀]) (by linarith only [hε₀_le, Real.pi_pos])
  have hs₄ : 0 < Real.sin (ε₀ / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith only [hε₀]) (by linarith only [hε₀_le, Real.pi_pos])
  have hmin :
      0 <
        min (Real.sin ε₀ ^ 10 / 40)
          (Real.sin ε₀ ^ 4 * (2 * Real.sin (ε₀ / 2) * Real.sin (ε₀ / 4)) / 60) :=
    lt_min (by positivity) (by positivity)
  have hlog :
      0 <
        Real.log
          (1 +
            min (Real.sin ε₀ ^ 10 / 40)
              (Real.sin ε₀ ^ 4 * (2 * Real.sin (ε₀ / 2) * Real.sin (ε₀ / 4)) / 60)) :=
    Real.log_pos (by linarith only [hmin])
  positivity

/-- Hyperbolic short-time existence time
$T_2(\epsilon, D) = \delta_0(\epsilon) / (2 \mathcal C_1(\epsilon / 2, D))$. -/
noncomputable def hyperExistenceTime (ε : ℝ) (D : ℕ) : ℝ :=
  hyperDelta0 ε / (2 * hyperC1 (ε / 2) D)

/-- Defining equality for `hyperExistenceTime`. -/
theorem hyperExistenceTime_def (ε : ℝ) (D : ℕ) :
    hyperExistenceTime ε D = hyperDelta0 ε / (2 * hyperC1 (ε / 2) D) := by rfl

/-- Positivity of `hyperExistenceTime ε D` for `ε ∈ (0, π)` and `0 < D`. -/
theorem hyperExistenceTime_pos {ε : ℝ} {D : ℕ} (hε : 0 < ε) (hpi : ε < Real.pi) (hD : 0 < D) :
    0 < hyperExistenceTime ε D := by
  rw [hyperExistenceTime_def]
  exact div_pos (hyperDelta0_pos hε)
    (mul_pos two_pos (hyperC1_pos (half_pos hε) (by linarith only [hpi]) hD))

/-- Multiplying `hyperC1 (ε / 2) D` by `hyperExistenceTime ε D` yields `hyperDelta0 ε / 2`. -/
theorem hyperC1_mul_hyperExistenceTime {ε : ℝ} {D : ℕ} (hε : 0 < ε) (hpi : ε < Real.pi)
    (hD : 0 < D) :
    hyperC1 (ε / 2) D * hyperExistenceTime ε D = hyperDelta0 ε / 2 := by
  have hc_ne : hyperC1 (ε / 2) D ≠ 0 :=
    (hyperC1_pos (half_pos hε) (by linarith only [hpi]) hD).ne'
  rw [hyperExistenceTime_def]
  field_simp

/-! ### 2. Half-Side Hyperbolic Algebra and Elementary Analytic Bounds -/

private lemma abs_exp_sub_one_le {t M : ℝ} (ht : |t| ≤ M) :
    |Real.exp t - 1| ≤ Real.exp M - 1 := by
  have htle : t ≤ M := (abs_le.mp ht).2
  have hneg : -t ≤ M := by linarith only [(abs_le.mp ht).1]
  rcases le_total 0 t with h0 | h0
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp h0))]
    exact sub_le_sub_right (Real.exp_le_exp.mpr htle) 1
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr h0)), neg_sub]
    have hprod : 1 - Real.exp t = Real.exp t * (Real.exp (-t) - 1) := by
      have hexp : Real.exp t * Real.exp (-t) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linarith only [hexp]
    rw [hprod]
    have h1 : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr h0
    have h2 : 0 ≤ Real.exp (-t) - 1 := sub_nonneg.mpr (Real.one_le_exp (neg_nonneg.mpr h0))
    have h3 : Real.exp (-t) - 1 ≤ Real.exp M - 1 := sub_le_sub_right (Real.exp_le_exp.mpr hneg) 1
    calc
      Real.exp t * (Real.exp (-t) - 1) ≤ 1 * (Real.exp M - 1) :=
        mul_le_mul h1 h3 h2 zero_le_one
      _ = Real.exp M - 1 := one_mul _

private lemma abs_half_sum_le {a b δ : ℝ} (ha : |a| ≤ δ) (hb : |b| ≤ δ) :
    |(a + b) / 2| ≤ δ := by
  rw [abs_le] at ha hb ⊢
  constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2]

private lemma abs_sqrt_one_add_sq_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.sqrt (1 + y ^ 2) - Real.sqrt (1 + x ^ 2)| ≤ |y - x| := by
  set sy := Real.sqrt (1 + y ^ 2)
  set sx := Real.sqrt (1 + x ^ 2)
  have hsy_ge : y ≤ sy := by
    rw [← Real.sqrt_sq hy]
    exact Real.sqrt_le_sqrt (by linarith only)
  have hsx_ge : x ≤ sx := by
    rw [← Real.sqrt_sq hx]
    exact Real.sqrt_le_sqrt (by linarith only)
  have hsy_pos : 0 < sy := Real.sqrt_pos.mpr (by positivity)
  have hsx_pos : 0 < sx := Real.sqrt_pos.mpr (by positivity)
  have hdiff : sy ^ 2 - sx ^ 2 = y ^ 2 - x ^ 2 := by
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    ring
  have hfac : |sy - sx| * (sy + sx) = |y - x| * (y + x) := by
    rw [← abs_of_pos (add_pos hsy_pos hsx_pos), ← abs_of_nonneg (add_nonneg hy hx),
      ← abs_mul, ← abs_mul]
    congr 1
    linarith only [hdiff]
  have hle : |sy - sx| * (sy + sx) ≤ |y - x| * (sy + sx) := by
    rw [hfac]
    exact mul_le_mul_of_nonneg_left (add_le_add hsy_ge hsx_ge) (abs_nonneg _)
  exact le_of_mul_le_mul_right hle (add_pos hsy_pos hsx_pos)

private lemma cosh_eq_one_add_two_sinh_half_sq (d : ℝ) :
    Real.cosh d = 1 + 2 * Real.sinh (d / 2) ^ 2 := by
  have h := Real.cosh_two_mul (d / 2)
  rw [show 2 * (d / 2) = d by ring, Real.cosh_sq] at h
  linarith only [h]

private lemma sinh_eq_two_mul_sinh_half_mul_sqrt (d : ℝ) :
    Real.sinh d = 2 * Real.sinh (d / 2) * Real.sqrt (1 + Real.sinh (d / 2) ^ 2) := by
  have h := Real.sinh_two_mul (d / 2)
  rw [show 2 * (d / 2) = d by ring] at h
  have hsq : 1 + Real.sinh (d / 2) ^ 2 = Real.cosh (d / 2) ^ 2 := by
    linarith only [Real.cosh_sq_sub_sinh_sq (d / 2)]
  rw [hsq, Real.sqrt_sq (Real.cosh_pos _).le]
  exact h

private lemma hyperGram_cosh_halfSide (x₀ x₁ x₂ : ℝ) :
    let c₀ := 1 + 2 * x₀ ^ 2
    let c₁ := 1 + 2 * x₁ ^ 2
    let c₂ := 1 + 2 * x₂ ^ 2
    1 + 2 * c₀ * c₁ * c₂ - c₀ ^ 2 - c₁ ^ 2 - c₂ ^ 2 =
      4 * (2 * x₀ ^ 2 * x₁ ^ 2 + 2 * x₀ ^ 2 * x₂ ^ 2 + 2 * x₁ ^ 2 * x₂ ^ 2 -
        x₀ ^ 4 - x₁ ^ 4 - x₂ ^ 4) + 16 * x₀ ^ 2 * x₁ ^ 2 * x₂ ^ 2 := by
  dsimp only
  ring

private lemma hyperTriCosAngle_eq_halfSide {d : V → V → ℝ} {i j k : V}
    (hij : 0 < d i j) (hik : 0 < d i k) :
    let x₀ := Real.sinh (d j k / 2)
    let x₁ := Real.sinh (d i k / 2)
    let x₂ := Real.sinh (d i j / 2)
    hyperTriCosAngle d i j k =
      (x₁ / (2 * x₂) + x₂ / (2 * x₁) - x₀ ^ 2 / (2 * x₁ * x₂) + x₁ * x₂) /
        (Real.sqrt (1 + x₁ ^ 2) * Real.sqrt (1 + x₂ ^ 2)) := by
  dsimp only
  set x₀ := Real.sinh (d j k / 2)
  set x₁ := Real.sinh (d i k / 2)
  set x₂ := Real.sinh (d i j / 2)
  have hx₁ : 0 < x₁ := Real.sinh_pos_iff.mpr (half_pos hik)
  have hx₂ : 0 < x₂ := Real.sinh_pos_iff.mpr (half_pos hij)
  have hs₁ : 0 < Real.sqrt (1 + x₁ ^ 2) := by positivity
  have hs₂ : 0 < Real.sqrt (1 + x₂ ^ 2) := by positivity
  rw [hyperTriCosAngle_def, cosh_eq_one_add_two_sinh_half_sq (d i j),
    cosh_eq_one_add_two_sinh_half_sq (d i k), cosh_eq_one_add_two_sinh_half_sq (d j k),
    sinh_eq_two_mul_sinh_half_mul_sqrt (d i j),
    sinh_eq_two_mul_sinh_half_mul_sqrt (d i k)]
  field_simp
  ring

private lemma sin_ge_of_mem_Icc_sub_pi {ε θ : ℝ} (hε : 0 < ε) (hθ₁ : ε ≤ θ)
    (hθ₂ : θ ≤ Real.pi - ε) : Real.sin ε ≤ Real.sin θ := by
  by_cases hhalf : θ ≤ Real.pi / 2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [hε, Real.pi_pos]) hhalf hθ₁
  · push Not at hhalf
    rw [← Real.sin_pi_sub θ]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [hε, hθ₂, Real.pi_pos])
      (by linarith only [hhalf]) (by linarith only [hθ₂])

/-! ### 3. Half-Side Bounds and Proof of `lem: hvac` and `rem: hvzl` -/

private lemma sqrt_cosh_sq_sub_one_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (Real.cosh x ^ 2 - 1) = Real.sinh x := by
  have h1 : Real.cosh x ^ 2 - 1 = Real.sinh x ^ 2 := by
    linarith only [Real.cosh_sq_sub_sinh_sq x]
  rw [h1, Real.sqrt_sq (Real.sinh_nonneg_iff.mpr hx)]

private lemma halfSide_div_le_of_sin_ratio {xa xb ra rb s₁ sa sb : ℝ}
    (hs₁_pos : 0 < s₁) (hxa : 0 < xa) (hxb : 0 < xb)
    (hra : 1 ≤ ra) (hrb_ge : 1 ≤ rb) (hrb : rb ≤ 2 / s₁)
    (hsa_le : sa ≤ 1) (hsb_ge : s₁ ≤ sb)
    (hrel : 2 * xa * ra * sb = 2 * xb * rb * sa) :
    xa / xb ≤ 2 / s₁ ^ 2 := by
  have hra_pos : 0 < ra := by linarith only [hra]
  have hrb_pos : 0 < rb := by linarith only [hrb_ge]
  have hsb_pos : 0 < sb := lt_of_lt_of_le hs₁_pos hsb_ge
  have hratio : xa / xb = (sa / sb) * (rb / ra) := by
    field_simp
    linarith only [hrel]
  have h1 : sa / sb ≤ 1 / s₁ := by
    calc sa / sb ≤ 1 / sb := div_le_div_of_nonneg_right hsa_le hsb_pos.le
      _ ≤ 1 / s₁ := one_div_le_one_div_of_le hs₁_pos hsb_ge
  have h2 : rb / ra ≤ 2 / s₁ := by
    calc rb / ra ≤ rb / 1 := div_le_div_of_nonneg_left hrb_pos.le zero_lt_one hra
      _ = rb := div_one rb
      _ ≤ 2 / s₁ := hrb
  have hsa_nn : 0 ≤ sa := by
    have hprod : 0 ≤ 2 * xa * ra * sb := by positivity
    rw [hrel] at hprod
    by_contra! hneg
    have hrhs : 2 * xb * rb * sa < 0 := mul_neg_of_pos_of_neg (by positivity) hneg
    linarith only [hprod, hrhs]
  calc xa / xb = (sa / sb) * (rb / ra) := hratio
    _ ≤ (1 / s₁) * (2 / s₁) := mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = 2 / s₁ ^ 2 := by ring

private lemma delta_exp_props {ε : ℝ} (hε : 0 < ε) (hpi3 : ε < Real.pi / 3) :
    let s₁ := Real.sin ε
    let η := 2 * Real.sin (ε / 2) * Real.sin (ε / 4)
    let M := Real.exp (6 * hyperDelta0 ε) - 1
    0 < η ∧ M = min (s₁ ^ 10 / 40) (s₁ ^ 4 * η / 60) ∧ 0 ≤ M ∧
      M ≤ s₁ ^ 10 / 40 ∧ M ≤ s₁ ^ 4 * η / 60 ∧ M ≤ 1 ∧
      ∀ {t : ℝ}, |t| ≤ 6 * hyperDelta0 ε → |Real.exp t - 1| ≤ M := by
  dsimp only
  set s₁ := Real.sin ε
  set η := 2 * Real.sin (ε / 2) * Real.sin (ε / 4)
  have hη_pos : 0 < η := by
    have h2 : 0 < Real.sin (ε / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith only [hε]) (by linarith only [hpi3, Real.pi_pos])
    have h4 : 0 < Real.sin (ε / 4) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith only [hε]) (by linarith only [hpi3, Real.pi_pos])
    positivity
  have hmin_eps : min ε (Real.pi / 3) = ε := min_eq_left hpi3.le
  have h6 : 6 * hyperDelta0 ε = Real.log (1 + min (s₁ ^ 10 / 40) (s₁ ^ 4 * η / 60)) := by
    rw [hyperDelta0_def, hmin_eps]
    ring
  have hs₁_pos : 0 < s₁ := Real.sin_pos_of_pos_of_lt_pi hε (by linarith only [hpi3, Real.pi_pos])
  have hM_eq : Real.exp (6 * hyperDelta0 ε) - 1 = min (s₁ ^ 10 / 40) (s₁ ^ 4 * η / 60) := by
    rw [h6, Real.exp_log (by positivity)]
    ring
  have hM_nn : 0 ≤ Real.exp (6 * hyperDelta0 ε) - 1 := by
    rw [hM_eq]
    exact le_min (by positivity) (by positivity)
  have hM_10 : Real.exp (6 * hyperDelta0 ε) - 1 ≤ s₁ ^ 10 / 40 := by
    rw [hM_eq]; exact min_le_left _ _
  have hM_eta : Real.exp (6 * hyperDelta0 ε) - 1 ≤ s₁ ^ 4 * η / 60 := by
    rw [hM_eq]; exact min_le_right _ _
  have hM_one : Real.exp (6 * hyperDelta0 ε) - 1 ≤ 1 := by
    have hs10 : s₁ ^ 10 ≤ 1 := pow_le_one₀ hs₁_pos.le (Real.sin_le_one ε)
    linarith only [hM_10, hs10]
  exact ⟨hη_pos, hM_eq, hM_nn, hM_10, hM_eta, hM_one, fun ht ↦ abs_exp_sub_one_le ht⟩

private lemma halfSide_bounds_of_angles_ge {T : AbstractSimplicialComplex V} {d₀ : V → V → ℝ}
    (hd₀ : IsPHMetric T d₀) {i j k : V} (htri : IsTriangle T i j k)
    {ε : ℝ} (hε : 0 < ε) (hθi : ε ≤ hyperTriAngle d₀ i j k)
    (hθj : ε ≤ hyperTriAngle d₀ j k i) (hθk : ε ≤ hyperTriAngle d₀ k i j) :
    let s₁ := Real.sin ε
    let x₀ := Real.sinh (d₀ j k / 2)
    let x₁ := Real.sinh (d₀ i k / 2)
    let x₂ := Real.sinh (d₀ i j / 2)
    ε < Real.pi / 3 ∧ 0 < s₁ ∧ s₁ ≤ 1 ∧ 0 < x₀ ∧ 0 < x₁ ∧ 0 < x₂ ∧
      x₀ ≤ s₁⁻¹ ∧ x₁ ≤ s₁⁻¹ ∧ x₂ ≤ s₁⁻¹ ∧
      x₀ / x₁ ≤ 2 / s₁ ^ 2 ∧ x₀ / x₂ ≤ 2 / s₁ ^ 2 ∧
      x₁ / x₀ ≤ 2 / s₁ ^ 2 ∧ x₁ / x₂ ≤ 2 / s₁ ^ 2 ∧
      x₂ / x₀ ≤ 2 / s₁ ^ 2 ∧ x₂ / x₁ ≤ 2 / s₁ ^ 2 ∧
      16 * s₁ ^ 2 * (x₁ ^ 2 * x₂ ^ 2) ≤
        4 * (2 * x₀ ^ 2 * x₁ ^ 2 + 2 * x₀ ^ 2 * x₂ ^ 2 + 2 * x₁ ^ 2 * x₂ ^ 2 -
          x₀ ^ 4 - x₁ ^ 4 - x₂ ^ 4) + 16 * x₀ ^ 2 * x₁ ^ 2 * x₂ ^ 2 := by
  dsimp only
  set s₁ := Real.sin ε
  set x₀ := Real.sinh (d₀ j k / 2)
  set x₁ := Real.sinh (d₀ i k / 2)
  set x₂ := Real.sinh (d₀ i j / 2)
  have hsum := hyperTriAngle_sum_lt_pi hd₀ htri
  have hpi3 : ε < Real.pi / 3 := by linarith only [hsum, hθi, hθj, hθk]
  have hs₁_pos : 0 < s₁ := Real.sin_pos_of_pos_of_lt_pi hε (by linarith only [hpi3, Real.pi_pos])
  have hs₁_le : s₁ ≤ 1 := Real.sin_le_one ε
  have hx₀_pos : 0 < x₀ := Real.sinh_pos_iff.mpr (half_pos (hd₀.pos_23 htri))
  have hx₁_pos : 0 < x₁ := Real.sinh_pos_iff.mpr (half_pos (hd₀.pos_13 htri))
  have hx₂_pos : 0 < x₂ := Real.sinh_pos_iff.mpr (half_pos (hd₀.pos_12 htri))
  have hc₀ : Real.cosh (d₀ j k) ≤ 2 / s₁ ^ 2 :=
    cosh_le_two_div_sin_sq_of_angles_ge hd₀ htri.rot hε hθj hθk hθi
  have hc₁ : Real.cosh (d₀ i k) ≤ 2 / s₁ ^ 2 := by
    rw [hd₀.symm i k]
    exact cosh_le_two_div_sin_sq_of_angles_ge hd₀ htri.rot' hε hθk hθi hθj
  have hc₂ : Real.cosh (d₀ i j) ≤ 2 / s₁ ^ 2 :=
    cosh_le_two_div_sin_sq_of_angles_ge hd₀ htri hε hθi hθj hθk
  have hx_le : ∀ {d : ℝ}, Real.cosh d ≤ 2 / s₁ ^ 2 → 0 < Real.sinh (d / 2) →
      Real.sinh (d / 2) ≤ s₁⁻¹ := by
    intro d hc hx
    rw [cosh_eq_one_add_two_sinh_half_sq] at hc
    have hsq : Real.sinh (d / 2) ^ 2 ≤ (s₁⁻¹) ^ 2 := by
      rw [inv_pow]
      linarith only [hc, show (2 : ℝ) / s₁ ^ 2 = 2 * (s₁ ^ 2)⁻¹ by ring]
    have habs : |Real.sinh (d / 2)| ≤ |s₁⁻¹| := sq_le_sq.mp hsq
    rwa [abs_of_pos hx, abs_of_pos (inv_pos.mpr hs₁_pos)] at habs
  have hx₀_le := hx_le hc₀ hx₀_pos
  have hx₁_le := hx_le hc₁ hx₁_pos
  have hx₂_le := hx_le hc₂ hx₂_pos
  set r₀ := Real.sqrt (1 + x₀ ^ 2)
  set r₁ := Real.sqrt (1 + x₁ ^ 2)
  set r₂ := Real.sqrt (1 + x₂ ^ 2)
  have hr_ge : ∀ x : ℝ, 1 ≤ Real.sqrt (1 + x ^ 2) := fun x ↦
    Real.one_le_sqrt.mpr (by linarith only [sq_nonneg x])
  have hr_le : ∀ {x : ℝ}, 0 ≤ x → x ≤ s₁⁻¹ → Real.sqrt (1 + x ^ 2) ≤ 2 / s₁ := by
    intro x hx0 hx
    have hx2 : x ^ 2 ≤ s₁⁻¹ ^ 2 := pow_le_pow_left₀ hx0 hx 2
    rw [inv_pow] at hx2
    have hs1_sq : s₁ ^ 2 ≤ 1 := by nlinarith only [hs₁_pos, hs₁_le]
    have h1_le_inv : 1 ≤ (s₁ ^ 2)⁻¹ := one_le_inv_iff₀.mpr ⟨by positivity, hs1_sq⟩
    have h4 : 1 + x ^ 2 ≤ (2 / s₁) ^ 2 := by
      rw [div_pow, div_eq_mul_inv]
      linarith only [hx2, h1_le_inv]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, h4⟩
  have hr₀_ge := hr_ge x₀
  have hr₁_ge := hr_ge x₁
  have hr₂_ge := hr_ge x₂
  have hr₀_le := hr_le hx₀_pos.le hx₀_le
  have hr₁_le := hr_le hx₁_pos.le hx₁_le
  have hr₂_le := hr_le hx₂_pos.le hx₂_le
  have hadm0 := isHyperTriAdmissible_of_isPHMetric hd₀ htri
  have hadm := hadm0
  simp only [Pi.zero_apply] at hadm
  have hc_all := hyperCoshEdgeLen_vertexScaling d₀ (0 : V → ℝ) (i := i) (j := j) (k := k)
  simp only [hyperConformalScale_zero, Pi.zero_apply] at hc_all
  set G₀ := hyperGramDet (fun _ ↦ 0) (hvsη d₀ i j k) ![0, 0, 0]
  have hG₀_pos : 0 < G₀ := hadm.hyperGramDet_pos
  have hsin_i : Real.sin (hyperTriAngle d₀ i j k) =
      Real.sqrt G₀ / (Real.sinh (d₀ i k) * Real.sinh (d₀ i j)) := by
    have h := hadm.sin_hyperAngle 0
    obtain ⟨h0, _, _⟩ := hyperTriAngle_conformalScale_eq_hyperAngle_all hd₀.symm
      (hd₀.pos_12 htri).le (hd₀.pos_13 htri).le (hd₀.pos_23 htri).le hadm0
    simp only [hyperConformalScale_zero, Pi.zero_apply] at h0
    rw [← h0, triNext_zero, triPrev_zero] at h
    change Real.sin (hyperTriAngle d₀ i j k) = Real.sqrt G₀ /
        (Real.sqrt (hyperCoshEdgeLen (fun _ ↦ 0) (hvsη d₀ i j k) ![0, 0, 0] 1 ^ 2 - 1) *
          Real.sqrt (hyperCoshEdgeLen (fun _ ↦ 0) (hvsη d₀ i j k) ![0, 0, 0] 2 ^ 2 - 1)) at h
    rw [hc_all.2.1, hc_all.2.2, sqrt_cosh_sq_sub_one_of_nonneg (hd₀.pos_13 htri).le,
      sqrt_cosh_sq_sub_one_of_nonneg (hd₀.pos_12 htri).le] at h
    exact h
  have hsin_j : Real.sin (hyperTriAngle d₀ j k i) =
      Real.sqrt G₀ / (Real.sinh (d₀ i j) * Real.sinh (d₀ j k)) := by
    have h := hadm.sin_hyperAngle 1
    obtain ⟨_, h1, _⟩ := hyperTriAngle_conformalScale_eq_hyperAngle_all hd₀.symm
      (hd₀.pos_12 htri).le (hd₀.pos_13 htri).le (hd₀.pos_23 htri).le hadm0
    simp only [hyperConformalScale_zero, Pi.zero_apply] at h1
    rw [← h1, triNext_one, triPrev_one] at h
    change Real.sin (hyperTriAngle d₀ j k i) = Real.sqrt G₀ /
        (Real.sqrt (hyperCoshEdgeLen (fun _ ↦ 0) (hvsη d₀ i j k) ![0, 0, 0] 2 ^ 2 - 1) *
          Real.sqrt (hyperCoshEdgeLen (fun _ ↦ 0) (hvsη d₀ i j k) ![0, 0, 0] 0 ^ 2 - 1)) at h
    rw [hc_all.1, hc_all.2.2, sqrt_cosh_sq_sub_one_of_nonneg (hd₀.pos_12 htri).le,
      sqrt_cosh_sq_sub_one_of_nonneg (hd₀.pos_23 htri).le] at h
    exact h
  have hsin_k : Real.sin (hyperTriAngle d₀ k i j) =
      Real.sqrt G₀ / (Real.sinh (d₀ j k) * Real.sinh (d₀ i k)) := by
    have h := hadm.sin_hyperAngle 2
    obtain ⟨_, _, h2⟩ := hyperTriAngle_conformalScale_eq_hyperAngle_all hd₀.symm
      (hd₀.pos_12 htri).le (hd₀.pos_13 htri).le (hd₀.pos_23 htri).le hadm0
    simp only [hyperConformalScale_zero, Pi.zero_apply] at h2
    rw [← h2, triNext_two, triPrev_two] at h
    change Real.sin (hyperTriAngle d₀ k i j) = Real.sqrt G₀ /
        (Real.sqrt (hyperCoshEdgeLen (fun _ ↦ 0) (hvsη d₀ i j k) ![0, 0, 0] 0 ^ 2 - 1) *
          Real.sqrt (hyperCoshEdgeLen (fun _ ↦ 0) (hvsη d₀ i j k) ![0, 0, 0] 1 ^ 2 - 1)) at h
    rw [hc_all.1, hc_all.2.1, sqrt_cosh_sq_sub_one_of_nonneg (hd₀.pos_23 htri).le,
      sqrt_cosh_sq_sub_one_of_nonneg (hd₀.pos_13 htri).le] at h
    exact h
  have hsi_ge : s₁ ≤ Real.sin (hyperTriAngle d₀ i j k) :=
    sin_ge_of_mem_Icc_sub_pi hε hθi (by linarith only [hsum, hθj, hθk, hε])
  have hsj_ge : s₁ ≤ Real.sin (hyperTriAngle d₀ j k i) :=
    sin_ge_of_mem_Icc_sub_pi hε hθj (by linarith only [hsum, hθi, hθk, hε])
  have hsk_ge : s₁ ≤ Real.sin (hyperTriAngle d₀ k i j) :=
    sin_ge_of_mem_Icc_sub_pi hε hθk (by linarith only [hsum, hθi, hθj, hε])
  have hs₀_eq : Real.sinh (d₀ j k) = 2 * x₀ * r₀ := sinh_eq_two_mul_sinh_half_mul_sqrt (d₀ j k)
  have hs₁_eq : Real.sinh (d₀ i k) = 2 * x₁ * r₁ := sinh_eq_two_mul_sinh_half_mul_sqrt (d₀ i k)
  have hs₂_eq : Real.sinh (d₀ i j) = 2 * x₂ * r₂ := sinh_eq_two_mul_sinh_half_mul_sqrt (d₀ i j)
  have hs₀_pos : 0 < Real.sinh (d₀ j k) := Real.sinh_pos_iff.mpr (hd₀.pos_23 htri)
  have hs₁'_pos : 0 < Real.sinh (d₀ i k) := Real.sinh_pos_iff.mpr (hd₀.pos_13 htri)
  have hs₂'_pos : 0 < Real.sinh (d₀ i j) := Real.sinh_pos_iff.mpr (hd₀.pos_12 htri)
  have hrel01 : 2 * x₀ * r₀ * Real.sin (hyperTriAngle d₀ j k i) =
      2 * x₁ * r₁ * Real.sin (hyperTriAngle d₀ i j k) := by
    rw [← hs₀_eq, ← hs₁_eq, hsin_i, hsin_j]; field_simp
  have hrel02 : 2 * x₀ * r₀ * Real.sin (hyperTriAngle d₀ k i j) =
      2 * x₂ * r₂ * Real.sin (hyperTriAngle d₀ i j k) := by
    rw [← hs₀_eq, ← hs₂_eq, hsin_i, hsin_k]; field_simp
  have hrel12 : 2 * x₁ * r₁ * Real.sin (hyperTriAngle d₀ k i j) =
      2 * x₂ * r₂ * Real.sin (hyperTriAngle d₀ j k i) := by
    rw [← hs₁_eq, ← hs₂_eq, hsin_j, hsin_k]; field_simp
  have hG₀_eq : G₀ =
      4 * (2 * x₀ ^ 2 * x₁ ^ 2 + 2 * x₀ ^ 2 * x₂ ^ 2 + 2 * x₁ ^ 2 * x₂ ^ 2 -
        x₀ ^ 4 - x₁ ^ 4 - x₂ ^ 4) + 16 * x₀ ^ 2 * x₁ ^ 2 * x₂ ^ 2 := by
    have hcG : G₀ = 1 + 2 * Real.cosh (d₀ j k) * Real.cosh (d₀ i k) * Real.cosh (d₀ i j) -
        Real.cosh (d₀ j k) ^ 2 - Real.cosh (d₀ i k) ^ 2 - Real.cosh (d₀ i j) ^ 2 := by
      rw [show G₀ = hyperGramDet (fun _ ↦ 0) (hvsη d₀ i j k) ![0, 0, 0] from rfl,
        hyperGramDet_def]
      change 1 + 2 * hyperCoshEdgeLen (fun _ ↦ 0) (hvsη d₀ i j k) ![0, 0, 0] 0 *
          hyperCoshEdgeLen (fun _ ↦ 0) (hvsη d₀ i j k) ![0, 0, 0] 1 *
          hyperCoshEdgeLen (fun _ ↦ 0) (hvsη d₀ i j k) ![0, 0, 0] 2 -
        hyperCoshEdgeLen (fun _ ↦ 0) (hvsη d₀ i j k) ![0, 0, 0] 0 ^ 2 -
        hyperCoshEdgeLen (fun _ ↦ 0) (hvsη d₀ i j k) ![0, 0, 0] 1 ^ 2 -
        hyperCoshEdgeLen (fun _ ↦ 0) (hvsη d₀ i j k) ![0, 0, 0] 2 ^ 2 = _
      rw [hc_all.1, hc_all.2.1, hc_all.2.2]
    rw [hcG, cosh_eq_one_add_two_sinh_half_sq (d₀ j k),
      cosh_eq_one_add_two_sinh_half_sq (d₀ i k), cosh_eq_one_add_two_sinh_half_sq (d₀ i j)]
    exact hyperGram_cosh_halfSide x₀ x₁ x₂
  have hG₀_lb : 16 * s₁ ^ 2 * (x₁ ^ 2 * x₂ ^ 2) ≤ G₀ := by
    have hsq : Real.sin (hyperTriAngle d₀ i j k) ^ 2 *
        (Real.sinh (d₀ i k) ^ 2 * Real.sinh (d₀ i j) ^ 2) = G₀ := by
      rw [hsin_i]
      have : Real.sqrt G₀ ^ 2 = G₀ := Real.sq_sqrt hG₀_pos.le
      field_simp; rw [this]
    have hs₁_sq : s₁ ^ 2 ≤ Real.sin (hyperTriAngle d₀ i j k) ^ 2 :=
      pow_le_pow_left₀ hs₁_pos.le hsi_ge 2
    have hr₁_sq : 1 ≤ r₁ ^ 2 := by nlinarith only [hr₁_ge]
    have hr₂_sq : 1 ≤ r₂ ^ 2 := by nlinarith only [hr₂_ge]
    have hx₁_sq : 4 * x₁ ^ 2 ≤ Real.sinh (d₀ i k) ^ 2 := by
      rw [hs₁_eq]; nlinarith only [hr₁_sq, sq_nonneg x₁]
    have hx₂_sq : 4 * x₂ ^ 2 ≤ Real.sinh (d₀ i j) ^ 2 := by
      rw [hs₂_eq]; nlinarith only [hr₂_sq, sq_nonneg x₂]
    calc 16 * s₁ ^ 2 * (x₁ ^ 2 * x₂ ^ 2)
        = s₁ ^ 2 * ((4 * x₁ ^ 2) * (4 * x₂ ^ 2)) := by ring
      _ ≤ Real.sin (hyperTriAngle d₀ i j k) ^ 2 *
            (Real.sinh (d₀ i k) ^ 2 * Real.sinh (d₀ i j) ^ 2) :=
          mul_le_mul hs₁_sq (mul_le_mul hx₁_sq hx₂_sq (by positivity) (by positivity))
            (by positivity) (by positivity)
      _ = G₀ := hsq
  refine ⟨hpi3, hs₁_pos, hs₁_le, hx₀_pos, hx₁_pos, hx₂_pos, hx₀_le, hx₁_le, hx₂_le,
    halfSide_div_le_of_sin_ratio hs₁_pos hx₀_pos hx₁_pos hr₀_ge hr₁_ge hr₁_le
      (Real.sin_le_one _) hsj_ge hrel01,
    halfSide_div_le_of_sin_ratio hs₁_pos hx₀_pos hx₂_pos hr₀_ge hr₂_ge hr₂_le
      (Real.sin_le_one _) hsk_ge hrel02,
    halfSide_div_le_of_sin_ratio hs₁_pos hx₁_pos hx₀_pos hr₁_ge hr₀_ge hr₀_le
      (Real.sin_le_one _) hsi_ge hrel01.symm,
    halfSide_div_le_of_sin_ratio hs₁_pos hx₁_pos hx₂_pos hr₁_ge hr₂_ge hr₂_le
      (Real.sin_le_one _) hsk_ge hrel12,
    halfSide_div_le_of_sin_ratio hs₁_pos hx₂_pos hx₀_pos hr₂_ge hr₀_ge hr₀_le
      (Real.sin_le_one _) hsi_ge hrel02.symm,
    halfSide_div_le_of_sin_ratio hs₁_pos hx₂_pos hx₁_pos hr₂_ge hr₁_ge hr₁_le
      (Real.sin_le_one _) hsj_ge hrel12.symm,
    hG₀_eq ▸ hG₀_lb⟩

private lemma hyperTriangle_vertexScaling_strictIneq {T : AbstractSimplicialComplex V}
    {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀) {i j k : V} (htri : IsTriangle T i j k)
    {ε : ℝ} (hε : 0 < ε) (hθi : ε ≤ hyperTriAngle d₀ i j k)
    (hθj : ε ≤ hyperTriAngle d₀ j k i) (hθk : ε ≤ hyperTriAngle d₀ k i j)
    {u : V → ℝ} (hui : |u i| ≤ hyperDelta0 ε) (huj : |u j| ≤ hyperDelta0 ε)
    (huk : |u k| ≤ hyperDelta0 ε) :
    hyperConformalScale u d₀ j k <
        hyperConformalScale u d₀ i j + hyperConformalScale u d₀ i k ∧
      hyperConformalScale u d₀ i k <
        hyperConformalScale u d₀ i j + hyperConformalScale u d₀ j k ∧
      hyperConformalScale u d₀ i j <
        hyperConformalScale u d₀ j k + hyperConformalScale u d₀ i k := by
  set d := hyperConformalScale u d₀
  obtain ⟨hpi3, hs₁_pos, hs₁_le, hx₀_pos, hx₁_pos, hx₂_pos, hx₀_le, _, _,
      hx01, hx02, _, hx12, _, hx21, hG₀_lb⟩ :=
    halfSide_bounds_of_angles_ge hd₀ htri hε hθi hθj hθk
  set s₁ := Real.sin ε
  set x₀ := Real.sinh (d₀ j k / 2)
  set x₁ := Real.sinh (d₀ i k / 2)
  set x₂ := Real.sinh (d₀ i j / 2)
  set α₀ := (u j + u k) / 2
  set α₁ := (u i + u k) / 2
  set α₂ := (u i + u j) / 2
  have hα₀ : |α₀| ≤ hyperDelta0 ε := abs_half_sum_le huj huk
  have hα₁ : |α₁| ≤ hyperDelta0 ε := abs_half_sum_le hui huk
  have hα₂ : |α₂| ≤ hyperDelta0 ε := abs_half_sum_le hui huj
  set y₀ := Real.sinh (d j k / 2)
  set y₁ := Real.sinh (d i k / 2)
  set y₂ := Real.sinh (d i j / 2)
  have hy₀_eq : y₀ = Real.exp α₀ * x₀ := sinh_half_hyperConformalScale u d₀ j k
  have hy₁_eq : y₁ = Real.exp α₁ * x₁ := sinh_half_hyperConformalScale u d₀ i k
  have hy₂_eq : y₂ = Real.exp α₂ * x₂ := sinh_half_hyperConformalScale u d₀ i j
  obtain ⟨_, _, hM_nn, hM_le, _, _, hbound_exp⟩ := delta_exp_props hε hpi3
  set M := Real.exp (6 * hyperDelta0 ε) - 1
  have hδ : 0 < hyperDelta0 ε := hyperDelta0_pos hε
  have h01 : |2 * (α₀ + α₁)| ≤ 6 * hyperDelta0 ε := by
    rw [abs_mul, abs_of_nonneg (by norm_num)]
    linarith only [abs_add_le α₀ α₁, hα₀, hα₁, hδ]
  have h02 : |2 * (α₀ + α₂)| ≤ 6 * hyperDelta0 ε := by
    rw [abs_mul, abs_of_nonneg (by norm_num)]
    linarith only [abs_add_le α₀ α₂, hα₀, hα₂, hδ]
  have h12 : |2 * (α₁ + α₂)| ≤ 6 * hyperDelta0 ε := by
    rw [abs_mul, abs_of_nonneg (by norm_num)]
    linarith only [abs_add_le α₁ α₂, hα₁, hα₂, hδ]
  have h40 : |4 * α₀| ≤ 6 * hyperDelta0 ε := by
    rw [abs_mul, abs_of_nonneg (by norm_num)]; linarith only [hα₀, hδ]
  have h41 : |4 * α₁| ≤ 6 * hyperDelta0 ε := by
    rw [abs_mul, abs_of_nonneg (by norm_num)]; linarith only [hα₁, hδ]
  have h42 : |4 * α₂| ≤ 6 * hyperDelta0 ε := by
    rw [abs_mul, abs_of_nonneg (by norm_num)]; linarith only [hα₂, hδ]
  have h012 : |2 * (α₀ + α₁ + α₂)| ≤ 6 * hyperDelta0 ε := by
    rw [abs_mul, abs_of_nonneg (by norm_num)]
    linarith only [abs_add_le (α₀ + α₁) α₂, abs_add_le α₀ α₁, hα₀, hα₁, hα₂]
  set Fx :=
    4 * (2 * x₀ ^ 2 * x₁ ^ 2 + 2 * x₀ ^ 2 * x₂ ^ 2 + 2 * x₁ ^ 2 * x₂ ^ 2 -
      x₀ ^ 4 - x₁ ^ 4 - x₂ ^ 4) + 16 * x₀ ^ 2 * x₁ ^ 2 * x₂ ^ 2
  set Fy :=
    4 * (2 * y₀ ^ 2 * y₁ ^ 2 + 2 * y₀ ^ 2 * y₂ ^ 2 + 2 * y₁ ^ 2 * y₂ ^ 2 -
      y₀ ^ 4 - y₁ ^ 4 - y₂ ^ 4) + 16 * y₀ ^ 2 * y₁ ^ 2 * y₂ ^ 2
  have hexp_diff : Fy - Fx =
      8 * (Real.exp (2 * (α₀ + α₁)) - 1) * x₀ ^ 2 * x₁ ^ 2 +
      8 * (Real.exp (2 * (α₀ + α₂)) - 1) * x₀ ^ 2 * x₂ ^ 2 +
      8 * (Real.exp (2 * (α₁ + α₂)) - 1) * x₁ ^ 2 * x₂ ^ 2 -
      4 * (Real.exp (4 * α₀) - 1) * x₀ ^ 4 -
      4 * (Real.exp (4 * α₁) - 1) * x₁ ^ 4 -
      4 * (Real.exp (4 * α₂) - 1) * x₂ ^ 4 +
      16 * (Real.exp (2 * (α₀ + α₁ + α₂)) - 1) * x₀ ^ 2 * x₁ ^ 2 * x₂ ^ 2 := by
    have e01 : Real.exp α₀ ^ 2 * Real.exp α₁ ^ 2 = Real.exp (2 * (α₀ + α₁)) := by
      rw [← mul_pow, ← Real.exp_add, sq, ← Real.exp_add]; congr 1; ring
    have e02 : Real.exp α₀ ^ 2 * Real.exp α₂ ^ 2 = Real.exp (2 * (α₀ + α₂)) := by
      rw [← mul_pow, ← Real.exp_add, sq, ← Real.exp_add]; congr 1; ring
    have e12 : Real.exp α₁ ^ 2 * Real.exp α₂ ^ 2 = Real.exp (2 * (α₁ + α₂)) := by
      rw [← mul_pow, ← Real.exp_add, sq, ← Real.exp_add]; congr 1; ring
    have e4 : ∀ a : ℝ, Real.exp a ^ 4 = Real.exp (4 * a) := fun a ↦ by
      have e2 : Real.exp a ^ 2 = Real.exp (2 * a) := by
        rw [sq, ← Real.exp_add, two_mul]
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, e2, sq, ← Real.exp_add]
      congr 1; ring
    have e012 : Real.exp α₀ ^ 2 * Real.exp α₁ ^ 2 * Real.exp α₂ ^ 2 =
        Real.exp (2 * (α₀ + α₁ + α₂)) := by
      rw [e01, sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    dsimp only [Fx, Fy]; rw [hy₀_eq, hy₁_eq, hy₂_eq]
    linear_combination 8 * x₀ ^ 2 * x₁ ^ 2 * e01 + 8 * x₀ ^ 2 * x₂ ^ 2 * e02 +
      8 * x₁ ^ 2 * x₂ ^ 2 * e12 - 4 * x₀ ^ 4 * e4 α₀ - 4 * x₁ ^ 4 * e4 α₁ -
      4 * x₂ ^ 4 * e4 α₂ + 16 * x₀ ^ 2 * x₁ ^ 2 * x₂ ^ 2 * e012
  have hinv_pow : ∀ a b : ℕ, a ≤ b → 1 / s₁ ^ a ≤ 1 / s₁ ^ b := fun a b hab ↦
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_of_le_one hs₁_pos.le hs₁_le hab)
  have hx₀_sq_le : x₀ ^ 2 ≤ 1 / s₁ ^ 2 :=
    (pow_le_pow_left₀ hx₀_pos.le hx₀_le 2).trans_eq (by ring)
  have hx02_sq : (x₀ / x₂) ^ 2 ≤ 4 / s₁ ^ 4 :=
    (pow_le_pow_left₀ (div_pos hx₀_pos hx₂_pos).le hx02 2).trans_eq (by ring)
  have hx01_sq : (x₀ / x₁) ^ 2 ≤ 4 / s₁ ^ 4 :=
    (pow_le_pow_left₀ (div_pos hx₀_pos hx₁_pos).le hx01 2).trans_eq (by ring)
  have hx12_sq : (x₁ / x₂) ^ 2 ≤ 4 / s₁ ^ 4 :=
    (pow_le_pow_left₀ (div_pos hx₁_pos hx₂_pos).le hx12 2).trans_eq (by ring)
  have hx21_sq : (x₂ / x₁) ^ 2 ≤ 4 / s₁ ^ 4 :=
    (pow_le_pow_left₀ (div_pos hx₂_pos hx₁_pos).le hx21 2).trans_eq (by ring)
  set P := x₁ ^ 2 * x₂ ^ 2
  have hP_pos : 0 < P := mul_pos (sq_pos_of_pos hx₁_pos) (sq_pos_of_pos hx₂_pos)
  set Q := M / s₁ ^ 8 * P
  have hpow48 : 1 / s₁ ^ 4 ≤ 1 / s₁ ^ 8 := hinv_pow 4 8 (by omega)
  have hpow28 : 1 / s₁ ^ 2 ≤ 1 / s₁ ^ 8 := hinv_pow 2 8 (by omega)
  have h1_le_8 : 1 ≤ 1 / s₁ ^ 8 :=
    (one_le_div (by positivity)).mpr (pow_le_one₀ hs₁_pos.le hs₁_le)
  have ht1 : |8 * (Real.exp (2 * (α₀ + α₁)) - 1) * x₀ ^ 2 * x₁ ^ 2| ≤ 32 * Q := by
    have heq : |8 * (Real.exp (2 * (α₀ + α₁)) - 1) * x₀ ^ 2 * x₁ ^ 2| =
        8 * |Real.exp (2 * (α₀ + α₁)) - 1| * ((x₀ / x₂) ^ 2 * P) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num),
        abs_of_nonneg (sq_nonneg x₀), abs_of_nonneg (sq_nonneg x₁)]
      dsimp only [P]; field_simp
    rw [heq]
    calc 8 * |Real.exp (2 * (α₀ + α₁)) - 1| * ((x₀ / x₂) ^ 2 * P)
        ≤ 8 * M * ((4 / s₁ ^ 4) * P) := by gcongr; exact hbound_exp h01
      _ = 32 * M * (1 / s₁ ^ 4) * P := by ring
      _ ≤ 32 * M * (1 / s₁ ^ 8) * P := by gcongr
      _ = 32 * Q := by dsimp only [Q]; ring
  have ht2 : |8 * (Real.exp (2 * (α₀ + α₂)) - 1) * x₀ ^ 2 * x₂ ^ 2| ≤ 32 * Q := by
    have heq : |8 * (Real.exp (2 * (α₀ + α₂)) - 1) * x₀ ^ 2 * x₂ ^ 2| =
        8 * |Real.exp (2 * (α₀ + α₂)) - 1| * ((x₀ / x₁) ^ 2 * P) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num),
        abs_of_nonneg (sq_nonneg x₀), abs_of_nonneg (sq_nonneg x₂)]
      dsimp only [P]; field_simp
    rw [heq]
    calc 8 * |Real.exp (2 * (α₀ + α₂)) - 1| * ((x₀ / x₁) ^ 2 * P)
        ≤ 8 * M * ((4 / s₁ ^ 4) * P) := by gcongr; exact hbound_exp h02
      _ = 32 * M * (1 / s₁ ^ 4) * P := by ring
      _ ≤ 32 * M * (1 / s₁ ^ 8) * P := by gcongr
      _ = 32 * Q := by dsimp only [Q]; ring
  have ht3 : |8 * (Real.exp (2 * (α₁ + α₂)) - 1) * x₁ ^ 2 * x₂ ^ 2| ≤ 8 * Q := by
    have heq : |8 * (Real.exp (2 * (α₁ + α₂)) - 1) * x₁ ^ 2 * x₂ ^ 2| =
        8 * |Real.exp (2 * (α₁ + α₂)) - 1| * P := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num),
        abs_of_nonneg (sq_nonneg x₁), abs_of_nonneg (sq_nonneg x₂)]
      dsimp only [P]; ring
    rw [heq]
    calc 8 * |Real.exp (2 * (α₁ + α₂)) - 1| * P
        ≤ 8 * M * 1 * P := by rw [mul_one]; gcongr; exact hbound_exp h12
      _ ≤ 8 * M * (1 / s₁ ^ 8) * P := by gcongr
      _ = 8 * Q := by dsimp only [Q]; ring
  have ht4 : |4 * (Real.exp (4 * α₀) - 1) * x₀ ^ 4| ≤ 64 * Q := by
    have heq : |4 * (Real.exp (4 * α₀) - 1) * x₀ ^ 4| =
        4 * |Real.exp (4 * α₀) - 1| * ((x₀ / x₁) ^ 2 * (x₀ / x₂) ^ 2 * P) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (pow_nonneg hx₀_pos.le 4)]
      dsimp only [P]; field_simp
    rw [heq]
    calc 4 * |Real.exp (4 * α₀) - 1| * ((x₀ / x₁) ^ 2 * (x₀ / x₂) ^ 2 * P)
        ≤ 4 * M * ((4 / s₁ ^ 4) * (4 / s₁ ^ 4) * P) := by gcongr; exact hbound_exp h40
      _ = 64 * Q := by dsimp only [Q]; ring
  have ht5 : |4 * (Real.exp (4 * α₁) - 1) * x₁ ^ 4| ≤ 16 * Q := by
    have heq : |4 * (Real.exp (4 * α₁) - 1) * x₁ ^ 4| =
        4 * |Real.exp (4 * α₁) - 1| * ((x₁ / x₂) ^ 2 * P) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (pow_nonneg hx₁_pos.le 4)]
      dsimp only [P]; field_simp
    rw [heq]
    calc 4 * |Real.exp (4 * α₁) - 1| * ((x₁ / x₂) ^ 2 * P)
        ≤ 4 * M * ((4 / s₁ ^ 4) * P) := by gcongr; exact hbound_exp h41
      _ = 16 * M * (1 / s₁ ^ 4) * P := by ring
      _ ≤ 16 * M * (1 / s₁ ^ 8) * P := by gcongr
      _ = 16 * Q := by dsimp only [Q]; ring
  have ht6 : |4 * (Real.exp (4 * α₂) - 1) * x₂ ^ 4| ≤ 16 * Q := by
    have heq : |4 * (Real.exp (4 * α₂) - 1) * x₂ ^ 4| =
        4 * |Real.exp (4 * α₂) - 1| * ((x₂ / x₁) ^ 2 * P) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (pow_nonneg hx₂_pos.le 4)]
      dsimp only [P]; field_simp
    rw [heq]
    calc 4 * |Real.exp (4 * α₂) - 1| * ((x₂ / x₁) ^ 2 * P)
        ≤ 4 * M * ((4 / s₁ ^ 4) * P) := by gcongr; exact hbound_exp h42
      _ = 16 * M * (1 / s₁ ^ 4) * P := by ring
      _ ≤ 16 * M * (1 / s₁ ^ 8) * P := by gcongr
      _ = 16 * Q := by dsimp only [Q]; ring
  have ht7 : |16 * (Real.exp (2 * (α₀ + α₁ + α₂)) - 1) * x₀ ^ 2 * x₁ ^ 2 * x₂ ^ 2| ≤ 16 * Q := by
    have heq : |16 * (Real.exp (2 * (α₀ + α₁ + α₂)) - 1) * x₀ ^ 2 * x₁ ^ 2 * x₂ ^ 2| =
        16 * |Real.exp (2 * (α₀ + α₁ + α₂)) - 1| * x₀ ^ 2 * P := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num),
        abs_of_nonneg (sq_nonneg x₀), abs_of_nonneg (sq_nonneg x₁), abs_of_nonneg (sq_nonneg x₂)]
      dsimp only [P]; ring
    rw [heq]
    calc 16 * |Real.exp (2 * (α₀ + α₁ + α₂)) - 1| * x₀ ^ 2 * P
        ≤ 16 * M * (1 / s₁ ^ 2) * P := by gcongr; exact hbound_exp h012
      _ ≤ 16 * M * (1 / s₁ ^ 8) * P := by gcongr
      _ = 16 * Q := by dsimp only [Q]; ring
  have hdiff_le : |Fy - Fx| ≤ 184 * Q := by
    rw [hexp_diff]
    have ha1 := abs_add_le
      (8 * (Real.exp (2 * (α₀ + α₁)) - 1) * x₀ ^ 2 * x₁ ^ 2 +
        8 * (Real.exp (2 * (α₀ + α₂)) - 1) * x₀ ^ 2 * x₂ ^ 2 +
        8 * (Real.exp (2 * (α₁ + α₂)) - 1) * x₁ ^ 2 * x₂ ^ 2 -
        4 * (Real.exp (4 * α₀) - 1) * x₀ ^ 4 -
        4 * (Real.exp (4 * α₁) - 1) * x₁ ^ 4 -
        4 * (Real.exp (4 * α₂) - 1) * x₂ ^ 4)
      (16 * (Real.exp (2 * (α₀ + α₁ + α₂)) - 1) * x₀ ^ 2 * x₁ ^ 2 * x₂ ^ 2)
    have ha2 := abs_sub
      (8 * (Real.exp (2 * (α₀ + α₁)) - 1) * x₀ ^ 2 * x₁ ^ 2 +
        8 * (Real.exp (2 * (α₀ + α₂)) - 1) * x₀ ^ 2 * x₂ ^ 2 +
        8 * (Real.exp (2 * (α₁ + α₂)) - 1) * x₁ ^ 2 * x₂ ^ 2 -
        4 * (Real.exp (4 * α₀) - 1) * x₀ ^ 4 -
        4 * (Real.exp (4 * α₁) - 1) * x₁ ^ 4)
      (4 * (Real.exp (4 * α₂) - 1) * x₂ ^ 4)
    have ha3 := abs_sub
      (8 * (Real.exp (2 * (α₀ + α₁)) - 1) * x₀ ^ 2 * x₁ ^ 2 +
        8 * (Real.exp (2 * (α₀ + α₂)) - 1) * x₀ ^ 2 * x₂ ^ 2 +
        8 * (Real.exp (2 * (α₁ + α₂)) - 1) * x₁ ^ 2 * x₂ ^ 2 -
        4 * (Real.exp (4 * α₀) - 1) * x₀ ^ 4)
      (4 * (Real.exp (4 * α₁) - 1) * x₁ ^ 4)
    have ha4 := abs_sub
      (8 * (Real.exp (2 * (α₀ + α₁)) - 1) * x₀ ^ 2 * x₁ ^ 2 +
        8 * (Real.exp (2 * (α₀ + α₂)) - 1) * x₀ ^ 2 * x₂ ^ 2 +
        8 * (Real.exp (2 * (α₁ + α₂)) - 1) * x₁ ^ 2 * x₂ ^ 2)
      (4 * (Real.exp (4 * α₀) - 1) * x₀ ^ 4)
    have ha5 := abs_add_le
      (8 * (Real.exp (2 * (α₀ + α₁)) - 1) * x₀ ^ 2 * x₁ ^ 2 +
        8 * (Real.exp (2 * (α₀ + α₂)) - 1) * x₀ ^ 2 * x₂ ^ 2)
      (8 * (Real.exp (2 * (α₁ + α₂)) - 1) * x₁ ^ 2 * x₂ ^ 2)
    have ha6 := abs_add_le
      (8 * (Real.exp (2 * (α₀ + α₁)) - 1) * x₀ ^ 2 * x₁ ^ 2)
      (8 * (Real.exp (2 * (α₀ + α₂)) - 1) * x₀ ^ 2 * x₂ ^ 2)
    linarith only [ha1, ha2, ha3, ha4, ha5, ha6, ht1, ht2, ht3, ht4, ht5, ht6, ht7]
  have h184 : 184 * M / s₁ ^ 8 < 16 * s₁ ^ 2 := by
    have hcalc : 184 * M / s₁ ^ 8 ≤ (184 / 40) * s₁ ^ 2 := by
      have hs8 : 0 < s₁ ^ 8 := by positivity
      calc 184 * M / s₁ ^ 8 ≤ 184 * (s₁ ^ 10 / 40) / s₁ ^ 8 := by gcongr
        _ = (184 / 40) * s₁ ^ 2 := by field_simp
    have hs2 : 0 < s₁ ^ 2 := by positivity
    linarith only [hcalc, hs2]
  have hFy_pos : 0 < Fy := by
    have hlow : Fx - |Fy - Fx| ≤ Fy := by linarith only [neg_abs_le (Fy - Fx)]
    have h1 : (184 * M / s₁ ^ 8) * P < (16 * s₁ ^ 2) * P :=
      mul_lt_mul_of_pos_right h184 hP_pos
    have hq_eq : 184 * Q = (184 * M / s₁ ^ 8) * P := by dsimp only [Q]; ring
    linarith only [hlow, hG₀_lb, hdiff_le, h1, hq_eq]
  have hd_jk_pos : 0 < d j k := hyperConformalScale_pos_iff.mpr (hd₀.pos_23 htri)
  have hd_ik_pos : 0 < d i k := hyperConformalScale_pos_iff.mpr (hd₀.pos_13 htri)
  have hd_ij_pos : 0 < d i j := hyperConformalScale_pos_iff.mpr (hd₀.pos_12 htri)
  set l : Fin 3 → ℝ := ![d j k, d i k, d i j]
  have hl_pos : ∀ m : Fin 3, 0 < l m := fun m ↦ by fin_cases m <;> assumption
  have hl0 : l 0 = d j k := rfl
  have hl1 : l 1 = d i k := rfl
  have hl2 : l 2 = d i j := rfl
  have hG_pos :
      0 < 1 + 2 * Real.cosh (l 0) * Real.cosh (l 1) * Real.cosh (l 2) -
        Real.cosh (l 0) ^ 2 - Real.cosh (l 1) ^ 2 - Real.cosh (l 2) ^ 2 := by
    rw [hl0, hl1, hl2, cosh_eq_one_add_two_sinh_half_sq (d j k),
      cosh_eq_one_add_two_sinh_half_sq (d i k), cosh_eq_one_add_two_sinh_half_sq (d i j)]
    rw [hyperGram_cosh_halfSide]
    exact hFy_pos
  have hineq := (strictTriangleIneq_iff_hyperGram_cosh_pos hl_pos).mpr hG_pos
  have hi0 := hineq 0
  have hi1 := hineq 1
  have hi2 := hineq 2
  rw [triNext_zero, triPrev_zero, hl0, hl1, hl2] at hi0
  rw [triNext_one, triPrev_one, hl0, hl1, hl2] at hi1
  rw [triNext_two, triPrev_two, hl0, hl1, hl2] at hi2
  exact ⟨by linarith only [hi0], hi1, hi2⟩

private lemma hyperTriangle_vertexScaling_angle_le {T : AbstractSimplicialComplex V}
    {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀) {i j k : V} (htri : IsTriangle T i j k)
    {ε : ℝ} (hε : 0 < ε) (hθi : ε ≤ hyperTriAngle d₀ i j k)
    (hθj : ε ≤ hyperTriAngle d₀ j k i) (hθk : ε ≤ hyperTriAngle d₀ k i j)
    {u : V → ℝ} (hui : |u i| ≤ hyperDelta0 ε) (huj : |u j| ≤ hyperDelta0 ε)
    (huk : |u k| ≤ hyperDelta0 ε) :
    |hyperTriAngle (hyperConformalScale u d₀) i j k - hyperTriAngle d₀ i j k| ≤ ε / 2 := by
  set d := hyperConformalScale u d₀
  obtain ⟨h0, h1, h2⟩ :=
    hyperTriangle_vertexScaling_strictIneq hd₀ htri hε hθi hθj hθk hui huj huk
  obtain ⟨hpi3, hs₁_pos, hs₁_le, hx₀_pos, hx₁_pos, hx₂_pos, _, hx₁_le, hx₂_le,
      hx01, hx02, _, hx12, _, hx21, _⟩ :=
    halfSide_bounds_of_angles_ge hd₀ htri hε hθi hθj hθk
  set s₁ := Real.sin ε
  set η := 2 * Real.sin (ε / 2) * Real.sin (ε / 4)
  set x₀ := Real.sinh (d₀ j k / 2)
  set x₁ := Real.sinh (d₀ i k / 2)
  set x₂ := Real.sinh (d₀ i j / 2)
  set α₀ := (u j + u k) / 2
  set α₁ := (u i + u k) / 2
  set α₂ := (u i + u j) / 2
  have hα₀ : |α₀| ≤ hyperDelta0 ε := abs_half_sum_le huj huk
  have hα₁ : |α₁| ≤ hyperDelta0 ε := abs_half_sum_le hui huk
  have hα₂ : |α₂| ≤ hyperDelta0 ε := abs_half_sum_le hui huj
  set y₀ := Real.sinh (d j k / 2)
  set y₁ := Real.sinh (d i k / 2)
  set y₂ := Real.sinh (d i j / 2)
  have hy₀_eq : y₀ = Real.exp α₀ * x₀ := sinh_half_hyperConformalScale u d₀ j k
  have hy₁_eq : y₁ = Real.exp α₁ * x₁ := sinh_half_hyperConformalScale u d₀ i k
  have hy₂_eq : y₂ = Real.exp α₂ * x₂ := sinh_half_hyperConformalScale u d₀ i j
  obtain ⟨_, hM_eq, hM_nn, _, hM_le_eta, hM_le_one, hbound_exp⟩ := delta_exp_props hε hpi3
  set M := Real.exp (6 * hyperDelta0 ε) - 1
  have hδ : 0 < hyperDelta0 ε := hyperDelta0_pos hε
  have hd_jk_pos : 0 < d j k := hyperConformalScale_pos_iff.mpr (hd₀.pos_23 htri)
  have hd_ik_pos : 0 < d i k := hyperConformalScale_pos_iff.mpr (hd₀.pos_13 htri)
  have hd_ij_pos : 0 < d i j := hyperConformalScale_pos_iff.mpr (hd₀.pos_12 htri)
  have hy₁_pos : 0 < y₁ := Real.sinh_pos_iff.mpr (half_pos hd_ik_pos)
  have hy₂_pos : 0 < y₂ := Real.sinh_pos_iff.mpr (half_pos hd_ij_pos)
  have hcos_d₀ : hyperTriCosAngle d₀ i j k =
      (x₁ / (2 * x₂) + x₂ / (2 * x₁) - x₀ ^ 2 / (2 * x₁ * x₂) + x₁ * x₂) /
        (Real.sqrt (1 + x₁ ^ 2) * Real.sqrt (1 + x₂ ^ 2)) :=
    hyperTriCosAngle_eq_halfSide (hd₀.pos_12 htri) (hd₀.pos_13 htri)
  have hcos_d : hyperTriCosAngle d i j k =
      (y₁ / (2 * y₂) + y₂ / (2 * y₁) - y₀ ^ 2 / (2 * y₁ * y₂) + y₁ * y₂) /
        (Real.sqrt (1 + y₁ ^ 2) * Real.sqrt (1 + y₂ ^ 2)) :=
    hyperTriCosAngle_eq_halfSide hd_ij_pos hd_ik_pos
  set Ax := x₁ / (2 * x₂) + x₂ / (2 * x₁) - x₀ ^ 2 / (2 * x₁ * x₂) + x₁ * x₂
  set Ay := y₁ / (2 * y₂) + y₂ / (2 * y₁) - y₀ ^ 2 / (2 * y₁ * y₂) + y₁ * y₂
  set Bx := Real.sqrt (1 + x₁ ^ 2) * Real.sqrt (1 + x₂ ^ 2)
  set By := Real.sqrt (1 + y₁ ^ 2) * Real.sqrt (1 + y₂ ^ 2)
  have hpow24 : 1 / s₁ ^ 2 ≤ 1 / s₁ ^ 4 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_of_le_one hs₁_pos.le hs₁_le (by omega))
  have ha12 : |α₁ - α₂| ≤ 6 * hyperDelta0 ε := by
    linarith only [abs_sub α₁ α₂, hα₁, hα₂, hδ]
  have ha21 : |α₂ - α₁| ≤ 6 * hyperDelta0 ε := by rwa [abs_sub_comm]
  have ha2012 : |2 * α₀ - α₁ - α₂| ≤ 6 * hyperDelta0 ε := by
    have h2 : |2 * α₀| = 2 * |α₀| := by rw [abs_mul, abs_of_nonneg (by norm_num)]
    linarith only [abs_sub (2 * α₀ - α₁) α₂, abs_sub (2 * α₀) α₁, h2, hα₀, hα₁, hα₂, hδ]
  have ha_sum12 : |α₁ + α₂| ≤ 6 * hyperDelta0 ε := by
    linarith only [abs_add_le α₁ α₂, hα₁, hα₂, hδ]
  have hq1 : y₁ / (2 * y₂) - x₁ / (2 * x₂) =
      (Real.exp (α₁ - α₂) - 1) * (x₁ / (2 * x₂)) := by
    rw [hy₁_eq, hy₂_eq, show α₁ - α₂ = α₁ + -α₂ from rfl, Real.exp_add, Real.exp_neg]; field_simp
  have hq2 : y₂ / (2 * y₁) - x₂ / (2 * x₁) =
      (Real.exp (α₂ - α₁) - 1) * (x₂ / (2 * x₁)) := by
    rw [hy₁_eq, hy₂_eq, show α₂ - α₁ = α₂ + -α₁ from rfl, Real.exp_add, Real.exp_neg]; field_simp
  have hq3 : y₀ ^ 2 / (2 * y₁ * y₂) - x₀ ^ 2 / (2 * x₁ * x₂) =
      (Real.exp (2 * α₀ - α₁ - α₂) - 1) * (x₀ ^ 2 / (2 * x₁ * x₂)) := by
    rw [hy₀_eq, hy₁_eq, hy₂_eq, show 2 * α₀ - α₁ - α₂ = (α₀ + α₀) + -(α₁ + α₂) by ring,
      Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_add]
    field_simp
  have hq4 : y₁ * y₂ - x₁ * x₂ = (Real.exp (α₁ + α₂) - 1) * (x₁ * x₂) := by
    rw [hy₁_eq, hy₂_eq, Real.exp_add]; ring
  set R := M / s₁ ^ 4
  have hA_diff : |Ay - Ax| ≤ 5 * R := by
    have hAd : Ay - Ax =
        (y₁ / (2 * y₂) - x₁ / (2 * x₂)) + (y₂ / (2 * y₁) - x₂ / (2 * x₁)) -
          (y₀ ^ 2 / (2 * y₁ * y₂) - x₀ ^ 2 / (2 * x₁ * x₂)) + (y₁ * y₂ - x₁ * x₂) := by
      dsimp only [Ay, Ax]; ring
    have hb1 : |y₁ / (2 * y₂) - x₁ / (2 * x₂)| ≤ R := by
      rw [hq1, abs_mul, abs_of_pos (div_pos hx₁_pos (by positivity))]
      have hdiv : x₁ / (2 * x₂) ≤ 1 / s₁ ^ 2 := by
        rw [show x₁ / (2 * x₂) = (1 / 2) * (x₁ / x₂) by ring]
        rw [show (1 : ℝ) / s₁ ^ 2 = (1 / 2) * (2 / s₁ ^ 2) by ring]
        exact mul_le_mul_of_nonneg_left hx12 (by norm_num)
      calc |Real.exp (α₁ - α₂) - 1| * (x₁ / (2 * x₂))
          ≤ M * (1 / s₁ ^ 2) := mul_le_mul (hbound_exp ha12) hdiv (by positivity) hM_nn
        _ ≤ M * (1 / s₁ ^ 4) := mul_le_mul_of_nonneg_left hpow24 hM_nn
        _ = R := by dsimp only [R]; ring
    have hb2 : |y₂ / (2 * y₁) - x₂ / (2 * x₁)| ≤ R := by
      rw [hq2, abs_mul, abs_of_pos (div_pos hx₂_pos (by positivity))]
      have hdiv : x₂ / (2 * x₁) ≤ 1 / s₁ ^ 2 := by
        rw [show x₂ / (2 * x₁) = (1 / 2) * (x₂ / x₁) by ring]
        rw [show (1 : ℝ) / s₁ ^ 2 = (1 / 2) * (2 / s₁ ^ 2) by ring]
        exact mul_le_mul_of_nonneg_left hx21 (by norm_num)
      calc |Real.exp (α₂ - α₁) - 1| * (x₂ / (2 * x₁))
          ≤ M * (1 / s₁ ^ 2) := mul_le_mul (hbound_exp ha21) hdiv (by positivity) hM_nn
        _ ≤ M * (1 / s₁ ^ 4) := mul_le_mul_of_nonneg_left hpow24 hM_nn
        _ = R := by dsimp only [R]; ring
    have hb3 : |y₀ ^ 2 / (2 * y₁ * y₂) - x₀ ^ 2 / (2 * x₁ * x₂)| ≤ 2 * R := by
      rw [hq3, abs_mul, abs_of_pos (div_pos (sq_pos_of_pos hx₀_pos) (by positivity))]
      have hdiv : x₀ ^ 2 / (2 * x₁ * x₂) ≤ 2 / s₁ ^ 4 := by
        rw [show x₀ ^ 2 / (2 * x₁ * x₂) = (1 / 2) * ((x₀ / x₁) * (x₀ / x₂)) by ring]
        calc (1 / 2 : ℝ) * ((x₀ / x₁) * (x₀ / x₂))
            ≤ (1 / 2 : ℝ) * ((2 / s₁ ^ 2) * (2 / s₁ ^ 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hx01 hx02 (by positivity) (by positivity))
                (by norm_num)
          _ = 2 / s₁ ^ 4 := by ring
      calc |Real.exp (2 * α₀ - α₁ - α₂) - 1| * (x₀ ^ 2 / (2 * x₁ * x₂))
          ≤ M * (2 / s₁ ^ 4) := mul_le_mul (hbound_exp ha2012) hdiv (by positivity) hM_nn
        _ = 2 * R := by dsimp only [R]; ring
    have hb4 : |y₁ * y₂ - x₁ * x₂| ≤ R := by
      rw [hq4, abs_mul, abs_of_pos (mul_pos hx₁_pos hx₂_pos)]
      have hmul : x₁ * x₂ ≤ 1 / s₁ ^ 2 := by
        calc x₁ * x₂ ≤ s₁⁻¹ * s₁⁻¹ := mul_le_mul hx₁_le hx₂_le hx₂_pos.le (by positivity)
          _ = 1 / s₁ ^ 2 := by ring
      calc |Real.exp (α₁ + α₂) - 1| * (x₁ * x₂)
          ≤ M * (1 / s₁ ^ 2) := mul_le_mul (hbound_exp ha_sum12) hmul (by positivity) hM_nn
        _ ≤ M * (1 / s₁ ^ 4) := mul_le_mul_of_nonneg_left hpow24 hM_nn
        _ = R := by dsimp only [R]; ring
    rw [hAd]
    have h1' := abs_add_le
      (y₁ / (2 * y₂) - x₁ / (2 * x₂) + (y₂ / (2 * y₁) - x₂ / (2 * x₁)) -
        (y₀ ^ 2 / (2 * y₁ * y₂) - x₀ ^ 2 / (2 * x₁ * x₂)))
      (y₁ * y₂ - x₁ * x₂)
    have h2' := abs_sub (y₁ / (2 * y₂) - x₁ / (2 * x₂) + (y₂ / (2 * y₁) - x₂ / (2 * x₁)))
      (y₀ ^ 2 / (2 * y₁ * y₂) - x₀ ^ 2 / (2 * x₁ * x₂))
    have h3' := abs_add_le (y₁ / (2 * y₂) - x₁ / (2 * x₂)) (y₂ / (2 * y₁) - x₂ / (2 * x₁))
    linarith only [h1', h2', h3', hb1, hb2, hb3, hb4]
  have hexp6_le_two : Real.exp (6 * hyperDelta0 ε) ≤ 2 := by
    have : Real.exp (6 * hyperDelta0 ε) = M + 1 := by dsimp only [M]; ring
    linarith only [this, hM_le_one]
  have hy₂_le : y₂ ≤ 2 / s₁ := by
    have ha₂_6 : α₂ ≤ 6 * hyperDelta0 ε := by linarith only [(abs_le.mp hα₂).2, hδ]
    have he2 : Real.exp α₂ ≤ 2 := (Real.exp_le_exp.mpr ha₂_6).trans hexp6_le_two
    rw [hy₂_eq]
    calc Real.exp α₂ * x₂ ≤ 2 * s₁⁻¹ := mul_le_mul he2 hx₂_le hx₂_pos.le (by positivity)
      _ = 2 / s₁ := by ring
  have hsry₂_le : Real.sqrt (1 + y₂ ^ 2) ≤ 4 / s₁ := by
    have hs1_sq : s₁ ^ 2 ≤ 1 := by nlinarith only [hs₁_pos, hs₁_le]
    have h1_le : 1 ≤ 1 / s₁ ^ 2 := (one_le_div (by positivity)).mpr hs1_sq
    have hy₂_sq : y₂ ^ 2 ≤ 4 * (1 / s₁ ^ 2) :=
      (pow_le_pow_left₀ hy₂_pos.le hy₂_le 2).trans_eq (by ring)
    have h4_sq : 1 + y₂ ^ 2 ≤ (4 / s₁) ^ 2 := by
      have hrhs : (4 / s₁) ^ 2 = 16 * (1 / s₁ ^ 2) := by ring
      linarith only [h1_le, hy₂_sq, hrhs]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, h4_sq⟩
  have hsrx₁_le : Real.sqrt (1 + x₁ ^ 2) ≤ 2 / s₁ := by
    have hs1_sq : s₁ ^ 2 ≤ 1 := by nlinarith only [hs₁_pos, hs₁_le]
    have h1_le : 1 ≤ 1 / s₁ ^ 2 := (one_le_div (by positivity)).mpr hs1_sq
    have hx₁_sq : x₁ ^ 2 ≤ 1 / s₁ ^ 2 :=
      (pow_le_pow_left₀ hx₁_pos.le hx₁_le 2).trans_eq (by ring)
    have h2_sq : 1 + x₁ ^ 2 ≤ (2 / s₁) ^ 2 := by
      have hrhs : (2 / s₁) ^ 2 = 4 * (1 / s₁ ^ 2) := by ring
      linarith only [h1_le, hx₁_sq, hrhs]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, h2_sq⟩
  have hsr_diff1 : |Real.sqrt (1 + y₁ ^ 2) - Real.sqrt (1 + x₁ ^ 2)| ≤ M / s₁ := by
    have h1' := abs_sqrt_one_add_sq_sub_le hx₁_pos.le hy₁_pos.le
    have h2' : |y₁ - x₁| = |Real.exp α₁ - 1| * x₁ := by
      rw [hy₁_eq, show Real.exp α₁ * x₁ - x₁ = (Real.exp α₁ - 1) * x₁ by ring,
        abs_mul, abs_of_pos hx₁_pos]
    have h3' : |α₁| ≤ 6 * hyperDelta0 ε := by linarith only [hα₁, hδ]
    calc |Real.sqrt (1 + y₁ ^ 2) - Real.sqrt (1 + x₁ ^ 2)|
        ≤ |Real.exp α₁ - 1| * x₁ := h1'.trans_eq h2'
      _ ≤ M * s₁⁻¹ := mul_le_mul (hbound_exp h3') hx₁_le hx₁_pos.le hM_nn
      _ = M / s₁ := by ring
  have hsr_diff2 : |Real.sqrt (1 + y₂ ^ 2) - Real.sqrt (1 + x₂ ^ 2)| ≤ M / s₁ := by
    have h1' := abs_sqrt_one_add_sq_sub_le hx₂_pos.le hy₂_pos.le
    have h2' : |y₂ - x₂| = |Real.exp α₂ - 1| * x₂ := by
      rw [hy₂_eq, show Real.exp α₂ * x₂ - x₂ = (Real.exp α₂ - 1) * x₂ by ring,
        abs_mul, abs_of_pos hx₂_pos]
    have h3' : |α₂| ≤ 6 * hyperDelta0 ε := by linarith only [hα₂, hδ]
    calc |Real.sqrt (1 + y₂ ^ 2) - Real.sqrt (1 + x₂ ^ 2)|
        ≤ |Real.exp α₂ - 1| * x₂ := h1'.trans_eq h2'
      _ ≤ M * s₁⁻¹ := mul_le_mul (hbound_exp h3') hx₂_le hx₂_pos.le hM_nn
      _ = M / s₁ := by ring
  have hB_diff : |By - Bx| ≤ 6 * M / s₁ ^ 2 := by
    have hBd : By - Bx =
        (Real.sqrt (1 + y₁ ^ 2) - Real.sqrt (1 + x₁ ^ 2)) * Real.sqrt (1 + y₂ ^ 2) +
          Real.sqrt (1 + x₁ ^ 2) * (Real.sqrt (1 + y₂ ^ 2) - Real.sqrt (1 + x₂ ^ 2)) := by
      dsimp only [By, Bx]; ring
    rw [hBd]
    calc |(Real.sqrt (1 + y₁ ^ 2) - Real.sqrt (1 + x₁ ^ 2)) * Real.sqrt (1 + y₂ ^ 2) +
            Real.sqrt (1 + x₁ ^ 2) * (Real.sqrt (1 + y₂ ^ 2) - Real.sqrt (1 + x₂ ^ 2))|
        ≤ |(Real.sqrt (1 + y₁ ^ 2) - Real.sqrt (1 + x₁ ^ 2)) * Real.sqrt (1 + y₂ ^ 2)| +
            |Real.sqrt (1 + x₁ ^ 2) * (Real.sqrt (1 + y₂ ^ 2) - Real.sqrt (1 + x₂ ^ 2))| :=
          abs_add_le _ _
      _ = |Real.sqrt (1 + y₁ ^ 2) - Real.sqrt (1 + x₁ ^ 2)| * Real.sqrt (1 + y₂ ^ 2) +
            Real.sqrt (1 + x₁ ^ 2) * |Real.sqrt (1 + y₂ ^ 2) - Real.sqrt (1 + x₂ ^ 2)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
            abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ (M / s₁) * (4 / s₁) + (2 / s₁) * (M / s₁) :=
          add_le_add (mul_le_mul hsr_diff1 hsry₂_le (Real.sqrt_nonneg _) (by positivity))
            (mul_le_mul hsrx₁_le hsr_diff2 (abs_nonneg _) (by positivity))
      _ = 6 * M / s₁ ^ 2 := by ring
  have hBx_ge : 1 ≤ Bx := by
    dsimp only [Bx]
    have ha := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg x₁))
    have hb := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg x₂))
    nlinarith only [ha, hb]
  have hBy_ge : 1 ≤ By := by
    dsimp only [By]
    have ha := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg y₁))
    have hb := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg y₂))
    nlinarith only [ha, hb]
  have hcos_d₀_val : Real.cos (hyperTriAngle d₀ i j k) = Ax / Bx := by
    rw [cos_hyperTriAngle hd₀ htri, hcos_d₀]
  have hAxBx_le : |Ax / Bx| ≤ 1 := by
    rw [← hcos_d₀_val]
    exact Real.abs_cos_le_one _
  have hcos_diff_lt : |hyperTriCosAngle d i j k - hyperTriCosAngle d₀ i j k| < η := by
    rw [hcos_d, hcos_d₀]
    have hid : Ay / By - Ax / Bx = (Ay - Ax) / By + (Ax / Bx) * ((Bx - By) / By) := by
      have hBx0 : Bx ≠ 0 := by linarith only [hBx_ge]
      have hBy0 : By ≠ 0 := by linarith only [hBy_ge]
      field_simp; ring
    rw [hid]
    have hBy_pos : 0 < By := by linarith only [hBy_ge]
    have hle1 : |(Ay - Ax) / By| ≤ 5 * R := by
      rw [abs_div, abs_of_pos hBy_pos]
      exact (div_le_self (abs_nonneg _) hBy_ge).trans hA_diff
    have hle2 : |(Ax / Bx) * ((Bx - By) / By)| ≤ 6 * R := by
      rw [abs_mul]
      have hdiv : |(Bx - By) / By| ≤ 6 * R := by
        rw [abs_div, abs_of_pos hBy_pos, abs_sub_comm]
        calc |By - Bx| / By ≤ |By - Bx| := div_le_self (abs_nonneg _) hBy_ge
          _ ≤ 6 * M / s₁ ^ 2 := hB_diff
          _ = 6 * M * (1 / s₁ ^ 2) := by ring
          _ ≤ 6 * M * (1 / s₁ ^ 4) := by gcongr
          _ = 6 * R := by dsimp only [R]; ring
      calc |Ax / Bx| * |(Bx - By) / By|
          ≤ 1 * (6 * R) := mul_le_mul hAxBx_le hdiv (by positivity) zero_le_one
        _ = 6 * R := one_mul _
    have h11 : |(Ay - Ax) / By + (Ax / Bx) * ((Bx - By) / By)| ≤ 11 * R := by
      calc |(Ay - Ax) / By + (Ax / Bx) * ((Bx - By) / By)|
          ≤ |(Ay - Ax) / By| + |(Ax / Bx) * ((Bx - By) / By)| := abs_add_le _ _
        _ ≤ 5 * R + 6 * R := add_le_add hle1 hle2
        _ = 11 * R := by ring
    have h11_eq : 11 * R = 11 * M / s₁ ^ 4 := by dsimp only [R]; ring
    have hlt : 11 * M / s₁ ^ 4 < η := by
      have hs4 : 0 < s₁ ^ 4 := by positivity
      have hη_pos : 0 < η := (delta_exp_props hε hpi3).1
      calc 11 * M / s₁ ^ 4 ≤ 11 * (s₁ ^ 4 * η / 60) / s₁ ^ 4 := by gcongr
        _ = (11 / 60 : ℝ) * η := by field_simp
        _ < η := by linarith only [hη_pos]
    exact h11.trans_lt (h11_eq ▸ hlt)
  have hadm_u : IsHyperTriAdmissible (fun _ ↦ 0) (hvsη d₀ i j k) ![u i, u j, u k] := by
    rw [isHyperTriAdmissible_vertexScaling_iff (hd₀.pos_12 htri) (hd₀.pos_13 htri)
      (hd₀.pos_23 htri)]
    exact ⟨by linarith only [h0], by linarith only [h1], by linarith only [h2]⟩
  have hcos_d_val : Real.cos (hyperTriAngle d i j k) = hyperTriCosAngle d i j k := by
    have hc := hadm_u.cos_hyperAngle 0
    have ha := hyperTriAngle_conformalScale_eq_hyperAngle (hd₀.pos_12 htri).le
      (hd₀.pos_13 htri).le (hd₀.pos_23 htri).le hadm_u
    rw [← ha] at hc
    rw [hc, hyperCosAngle_def, triNext_zero, triPrev_zero]
    obtain ⟨hl0, hl1, hl2⟩ := hyperEdgeLen_vertexScaling d₀ u
      (hd₀.pos_12 htri).le (hd₀.pos_13 htri).le (hd₀.pos_23 htri).le
    rw [hl0, hl1, hl2, hyperTriCosAngle_def]
    ring
  set θ := hyperTriAngle d₀ i j k
  set θhat := hyperTriAngle d i j k
  have hsum := hyperTriAngle_sum_lt_pi hd₀ htri
  have hθ_lt : θ < Real.pi - 2 * ε := by linarith only [hsum, hθj, hθk]
  have hcos_upper_id :
      Real.cos θ - Real.cos (θ + ε / 2) = 2 * Real.sin (θ + ε / 4) * Real.sin (ε / 4) := by
    have h1' := Real.cos_add (θ + ε / 4) (ε / 4)
    have h2' := Real.cos_sub (θ + ε / 4) (ε / 4)
    rw [show θ + ε / 4 + ε / 4 = θ + ε / 2 by ring] at h1'
    rw [show θ + ε / 4 - ε / 4 = θ by ring] at h2'
    linarith only [h1', h2']
  have hcos_lower_id :
      Real.cos (θ - ε / 2) - Real.cos θ = 2 * Real.sin (θ - ε / 4) * Real.sin (ε / 4) := by
    have h1' := Real.cos_add (θ - ε / 4) (ε / 4)
    have h2' := Real.cos_sub (θ - ε / 4) (ε / 4)
    rw [show θ - ε / 4 + ε / 4 = θ by ring] at h1'
    rw [show θ - ε / 4 - ε / 4 = θ - ε / 2 by ring] at h2'
    linarith only [h1', h2']
  have hsin_eps4 : 0 < Real.sin (ε / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith only [hε]) (by linarith only [hpi3, Real.pi_pos])
  have hsin_up_ge : Real.sin (ε / 2) ≤ Real.sin (θ + ε / 4) :=
    sin_ge_of_mem_Icc_sub_pi (half_pos hε) (by linarith only [hε, hθi])
      (by linarith only [hθ_lt, hε])
  have hsin_lo_ge : Real.sin (ε / 2) ≤ Real.sin (θ - ε / 4) :=
    sin_ge_of_mem_Icc_sub_pi (half_pos hε) (by linarith only [hε, hθi])
      (by linarith only [hθ_lt, hε])
  have hη_le_up : η ≤ Real.cos θ - Real.cos (θ + ε / 2) := by
    rw [hcos_upper_id]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsin_up_ge zero_le_two)
      hsin_eps4.le
  have hη_le_lo : η ≤ Real.cos (θ - ε / 2) - Real.cos θ := by
    rw [hcos_lower_id]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsin_lo_ge zero_le_two)
      hsin_eps4.le
  have hcos_abs : |Real.cos θhat - Real.cos θ| < η := by
    rwa [hcos_d_val, cos_hyperTriAngle hd₀ htri]
  have hcos_gt : Real.cos (θ + ε / 2) < Real.cos θhat := by
    linarith only [(abs_lt.mp hcos_abs).1, hη_le_up]
  have hcos_lt : Real.cos θhat < Real.cos (θ - ε / 2) := by
    linarith only [(abs_lt.mp hcos_abs).2, hη_le_lo]
  have hθhat_mem : θhat ∈ Icc 0 Real.pi := by
    dsimp only [θhat]; rw [hyperTriAngle_def]
    exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hup_mem : θ + ε / 2 ∈ Icc 0 Real.pi :=
    ⟨by linarith only [hε, hθi], by linarith only [hθ_lt, hε]⟩
  have hlo_mem : θ - ε / 2 ∈ Icc 0 Real.pi :=
    ⟨by linarith only [hε, hθi], by linarith only [hθ_lt, hε]⟩
  have hlt1 : θ - ε / 2 < θhat := by
    by_contra! hle
    have := Real.strictAntiOn_cos.antitoneOn hθhat_mem hlo_mem hle
    linarith only [this, hcos_lt]
  have hlt2 : θhat < θ + ε / 2 := by
    by_contra! hle
    have := Real.strictAntiOn_cos.antitoneOn hup_mem hθhat_mem hle
    linarith only [this, hcos_gt]
  exact abs_le.mpr ⟨by linarith only [hlt1], by linarith only [hlt2]⟩

/-- Hyperbolic vertex-scaling angle stability (`lem: hvac`): if every interior angle of a
triangle `{i, j, k}` under a PH metric `d₀` is at least `ε > 0` and `|u i|, |u j|, |u k| ≤
hyperDelta0 ε`, then `hyperConformalScale u d₀` satisfies all three strict triangle inequalities
on `{i, j, k}` and each angle changes by at most `ε / 2`. -/
theorem hyperTriangle_vertexScaling_stability {T : AbstractSimplicialComplex V}
    {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀) {i j k : V} (htri : IsTriangle T i j k)
    {ε : ℝ} (hε : 0 < ε) (hθi : ε ≤ hyperTriAngle d₀ i j k)
    (hθj : ε ≤ hyperTriAngle d₀ j k i) (hθk : ε ≤ hyperTriAngle d₀ k i j)
    {u : V → ℝ} (hui : |u i| ≤ hyperDelta0 ε) (huj : |u j| ≤ hyperDelta0 ε)
    (huk : |u k| ≤ hyperDelta0 ε) :
    hyperConformalScale u d₀ j k <
        hyperConformalScale u d₀ i j + hyperConformalScale u d₀ i k ∧
      hyperConformalScale u d₀ i k <
        hyperConformalScale u d₀ i j + hyperConformalScale u d₀ j k ∧
      hyperConformalScale u d₀ i j <
        hyperConformalScale u d₀ j k + hyperConformalScale u d₀ i k ∧
      |hyperTriAngle (hyperConformalScale u d₀) i j k - hyperTriAngle d₀ i j k| ≤ ε / 2 ∧
      |hyperTriAngle (hyperConformalScale u d₀) j k i - hyperTriAngle d₀ j k i| ≤ ε / 2 ∧
      |hyperTriAngle (hyperConformalScale u d₀) k i j - hyperTriAngle d₀ k i j| ≤ ε / 2 := by
  obtain ⟨h0, h1, h2⟩ :=
    hyperTriangle_vertexScaling_strictIneq hd₀ htri hε hθi hθj hθk hui huj huk
  exact ⟨h0, h1, h2,
    hyperTriangle_vertexScaling_angle_le hd₀ htri hε hθi hθj hθk hui huj huk,
    hyperTriangle_vertexScaling_angle_le hd₀ htri.rot hε hθj hθk hθi huj huk hui,
    hyperTriangle_vertexScaling_angle_le hd₀ htri.rot' hε hθk hθi hθj huk hui huj⟩

/-- Persistence of uniform nondegeneracy under small hyperbolic vertex scaling (`rem: hvzl`):
if `d₀` is an `ε`-uniformly nondegenerate PH metric on `T` and `‖u‖_{L^∞} ≤ hyperDelta0 ε`, then
`hyperConformalScale u d₀` is an `(ε / 2)`-uniformly nondegenerate PH metric on `T`. -/
theorem isPHUniformlyNondegenerate_hyperConformalScale_of_le_hyperDelta0
    {T : AbstractSimplicialComplex V} {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀)
    {ε : ℝ} (hnd : IsPHUniformlyNondegenerate T d₀ ε)
    {u : V → ℝ} (hu : ∀ i : V, |u i| ≤ hyperDelta0 ε) :
    IsPHMetric T (hyperConformalScale u d₀) ∧
      IsPHUniformlyNondegenerate T (hyperConformalScale u d₀) (ε / 2) := by
  obtain ⟨hε, hnd_ang⟩ := isPHUniformlyNondegenerate_iff.mp hnd
  refine ⟨?_, ?_⟩
  · rw [isPHMetric_iff]
    refine ⟨fun i j ↦ hyperConformalScale_symm hd₀.symm u i j,
      fun i j hij ↦ hyperConformalScale_pos_iff.mpr (hd₀.pos_of_adj hij), fun i j k htri ↦ ?_⟩
    exact (hyperTriangle_vertexScaling_stability hd₀ htri hε
      (hnd_ang i j k htri) (hnd_ang j k i htri.rot) (hnd_ang k i j htri.rot')
      (hu i) (hu j) (hu k)).1
  · rw [isPHUniformlyNondegenerate_iff]
    refine ⟨half_pos hε, fun i j k htri ↦ ?_⟩
    have hst := (hyperTriangle_vertexScaling_stability hd₀ htri hε
      (hnd_ang i j k htri) (hnd_ang j k i htri.rot) (hnd_ang k i j htri.rot')
      (hu i) (hu j) (hu k)).2.2.2.1
    have hθ := hnd_ang i j k htri
    linarith only [hst, hθ, (abs_le.mp hst).1]

/-- $L^\infty$-norm variant of `isPHUniformlyNondegenerate_hyperConformalScale_of_le_hyperDelta0`:
whenever `IsLInfBounded u` and `linfNorm u ≤ hyperDelta0 ε`, `hyperConformalScale u d₀` is an
`(ε / 2)`-uniformly nondegenerate PH metric on `T`. -/
theorem isPHUniformlyNondegenerate_hyperConformalScale_of_linfNorm_le
    {T : AbstractSimplicialComplex V} {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀)
    {ε : ℝ} (hnd : IsPHUniformlyNondegenerate T d₀ ε) {u : V → ℝ} (hu_bdd : IsLInfBounded u)
    (hnorm : linfNorm u ≤ hyperDelta0 ε) :
    IsPHMetric T (hyperConformalScale u d₀) ∧
      IsPHUniformlyNondegenerate T (hyperConformalScale u d₀) (ε / 2) :=
  isPHUniformlyNondegenerate_hyperConformalScale_of_le_hyperDelta0 hd₀ hnd
    fun i ↦ (abs_le_linfNorm hu_bdd i).trans hnorm

/-- Every vertex scaling `u` satisfying `∀ i : V, |u i| ≤ hyperDelta0 ε` is hyperbolically
star-admissible at every vertex `i : V`. -/
theorem isHyperStarAdmissible_of_le_hyperDelta0 {T : AbstractSimplicialComplex V}
    {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀) {ε : ℝ}
    (hnd : IsPHUniformlyNondegenerate T d₀ ε) {u : V → ℝ}
    (hu : ∀ i : V, |u i| ≤ hyperDelta0 ε) (i : V) :
    IsHyperStarAdmissible T d₀ i u :=
  isHyperStarAdmissible_of_isPHMetric hd₀
    (isPHUniformlyNondegenerate_hyperConformalScale_of_le_hyperDelta0 hd₀ hnd hu).1 i

end HyperbolicStabilitySection

end Papers.arxiv_2610_25745
