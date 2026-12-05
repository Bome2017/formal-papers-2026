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

public import PaperLib.Geometry.DiscreteConformal.VertexScaling
public import Papers.arxiv_2610_25745.Surface

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Euclidean Vertex-Scaling Angle Stability and Short-Time Thresholds

Develops from scratch the explicit Euclidean vertex-scaling stability threshold `euclidDelta0`,
the short-time existence horizon `euclidExistenceTime`, the single-triangle angle perturbation
and nondegeneracy estimate (`lem: evzl`), and the global preservation of $\epsilon / 2$-uniform
nondegeneracy under bounded Euclidean conformal factors (`rem: evzl`).

## Main declarations

- `Papers.arxiv_2610_25745.euclidDelta0`, `Papers.arxiv_2610_25745.euclidDelta0_def`,
  `Papers.arxiv_2610_25745.euclidDelta0_pos`: explicit positive stability threshold
  $\delta_0(\epsilon) > 0$.
- `Papers.arxiv_2610_25745.euclidExistenceTime`,
  `Papers.arxiv_2610_25745.euclidExistenceTime_def`,
  `Papers.arxiv_2610_25745.euclidExistenceTime_pos`,
  `Papers.arxiv_2610_25745.pi_mul_sq_mul_cot_mul_euclidExistenceTime`: Euclidean Calabi flow
  short-time existence horizon
  $T_1(\epsilon, D) = \delta_0(\epsilon) / (2 \pi D^2 \cot(\epsilon/2))$.
- `Papers.arxiv_2610_25745.euclidTriangle_vertexScaling_stability`: strict triangle inequalities
  and $\epsilon / 2$ angle perturbation estimate for Euclidean vertex scalings (`lem: evzl`).
- `Papers.arxiv_2610_25745.euclid_single_triangle_stability`: surface-independent three-edge
  formulation of Euclidean vertex-scaling stability.
- `Papers.arxiv_2610_25745.isUniformlyNondegenerate_conformalScale_of_le_euclidDelta0`,
  `Papers.arxiv_2610_25745.isUniformlyNondegenerate_conformalScale_of_linfNorm_le`,
  `Papers.arxiv_2610_25745.isStarAdmissible_of_le_euclidDelta0`: preservation of
  $\epsilon / 2$-uniform nondegeneracy and star admissibility (`rem: evzl`).

## Source correspondence

Corresponds to `lem: evzl`, `rem: evzl`, and the Euclidean short-time horizon $T_1(\epsilon, D)$
in Section 2.2 of Yuerong Bian and Xu Xu, *Combinatorial Calabi Flows on Infinitely Triangulated
Surfaces* (`arXiv:2610.25745v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_25745

open DiscreteConformal AbstractSimplicialComplex PreAbstractSimplicialComplex Set

/-! ### 1. Explicit Threshold `euclidDelta0` and Existence Horizon `euclidExistenceTime` -/

section Thresholds

/-- Explicit Euclidean vertex-scaling stability threshold $\delta_0(\epsilon) > 0$ guaranteeing
preservation of strict triangle inequalities and $\epsilon / 2$ angle stability. -/
noncomputable def euclidDelta0 (ε : ℝ) : ℝ :=
  let ε₀ := min ε (Real.pi / 3)
  let s₁ := Real.sin ε₀
  let η := 2 * Real.sin (ε₀ / 2) * Real.sin (ε₀ / 4)
  (1 / 2 : ℝ) * Real.log (1 + min (s₁ ^ 5) (s₁ ^ 2 * η / 3))

/-- Defining formula for `euclidDelta0`. -/
theorem euclidDelta0_def (ε : ℝ) :
    euclidDelta0 ε =
      (1 / 2 : ℝ) * Real.log
        (1 + min (Real.sin (min ε (Real.pi / 3)) ^ 5)
          (Real.sin (min ε (Real.pi / 3)) ^ 2 *
            (2 * Real.sin (min ε (Real.pi / 3) / 2) *
              Real.sin (min ε (Real.pi / 3) / 4)) / 3)) := by
  rfl

/-- The Euclidean vertex-scaling stability threshold `euclidDelta0 ε` is strictly positive for
every `ε > 0`. -/
theorem euclidDelta0_pos {ε : ℝ} (hε : 0 < ε) : 0 < euclidDelta0 ε := by
  rw [euclidDelta0_def]
  set ε₀ := min ε (Real.pi / 3)
  have hε₀_pos : 0 < ε₀ := lt_min hε (div_pos Real.pi_pos (by norm_num))
  have hε₀_le : ε₀ ≤ Real.pi / 3 := min_le_right ε (Real.pi / 3)
  have hs₁ : 0 < Real.sin ε₀ :=
    Real.sin_pos_of_pos_of_lt_pi hε₀_pos (by linarith [Real.pi_pos])
  have hs₂ : 0 < Real.sin (ε₀ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hs₄ : 0 < Real.sin (ε₀ / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hmin : 0 < min (Real.sin ε₀ ^ 5)
      (Real.sin ε₀ ^ 2 * (2 * Real.sin (ε₀ / 2) * Real.sin (ε₀ / 4)) / 3) :=
    lt_min (by positivity) (by positivity)
  have hlog : 0 < Real.log (1 + min (Real.sin ε₀ ^ 5)
      (Real.sin ε₀ ^ 2 * (2 * Real.sin (ε₀ / 2) * Real.sin (ε₀ / 4)) / 3)) :=
    Real.log_pos (by linarith)
  positivity

private lemma euclidDelta0_eq_of_le {ε : ℝ} (hε_le : ε ≤ Real.pi / 3) :
    euclidDelta0 ε =
      (1 / 2 : ℝ) * Real.log
        (1 + min (Real.sin ε ^ 5)
          (Real.sin ε ^ 2 * (2 * Real.sin (ε / 2) * Real.sin (ε / 4)) / 3)) := by
  rw [euclidDelta0_def, min_eq_left hε_le]

private lemma exp_two_mul_euclidDelta0 {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ Real.pi / 3) :
    Real.exp (2 * euclidDelta0 ε) =
      1 + min (Real.sin ε ^ 5)
        (Real.sin ε ^ 2 * (2 * Real.sin (ε / 2) * Real.sin (ε / 4)) / 3) := by
  have hs₁ : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε (by linarith [Real.pi_pos])
  have hs₂ : 0 < Real.sin (ε / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hs₄ : 0 < Real.sin (ε / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hpos : 0 < 1 + min (Real.sin ε ^ 5)
      (Real.sin ε ^ 2 * (2 * Real.sin (ε / 2) * Real.sin (ε / 4)) / 3) := by
    have hmin : 0 < min (Real.sin ε ^ 5)
        (Real.sin ε ^ 2 * (2 * Real.sin (ε / 2) * Real.sin (ε / 4)) / 3) :=
      lt_min (by positivity) (by positivity)
    linarith
  rw [euclidDelta0_eq_of_le hε_le]
  rw [show 2 * ((1 / 2 : ℝ) * Real.log (1 + min (Real.sin ε ^ 5)
      (Real.sin ε ^ 2 * (2 * Real.sin (ε / 2) * Real.sin (ε / 4)) / 3))) =
    Real.log (1 + min (Real.sin ε ^ 5)
      (Real.sin ε ^ 2 * (2 * Real.sin (ε / 2) * Real.sin (ε / 4)) / 3)) by ring]
  exact Real.exp_log hpos

/-- Explicit short-time existence horizon
$T_1(\epsilon, D) = \delta_0(\epsilon) / (2 \pi D^2 \cot(\epsilon / 2))$
for the Euclidean combinatorial Calabi flow. -/
noncomputable def euclidExistenceTime (ε : ℝ) (D : ℕ) : ℝ :=
  euclidDelta0 ε / (2 * Real.pi * (D : ℝ) ^ 2 * Real.cot (ε / 2))

/-- Defining formula for `euclidExistenceTime`. -/
theorem euclidExistenceTime_def (ε : ℝ) (D : ℕ) :
    euclidExistenceTime ε D =
      euclidDelta0 ε / (2 * Real.pi * (D : ℝ) ^ 2 * Real.cot (ε / 2)) := by
  rfl

/-- The Euclidean short-time existence horizon `euclidExistenceTime ε D` is strictly positive for
`0 < ε < π` and `0 < D`. -/
theorem euclidExistenceTime_pos {ε : ℝ} {D : ℕ} (hε : 0 < ε) (hε_lt : ε < Real.pi)
    (hD : 0 < D) : 0 < euclidExistenceTime ε D := by
  rw [euclidExistenceTime_def]
  have hδ : 0 < euclidDelta0 ε := euclidDelta0_pos hε
  have hcot : 0 < Real.cot (ε / 2) :=
    cot_pos_of_pos_lt_pi_div_two (half_pos hε) (by linarith)
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  positivity

/-- Multiplying the Euclidean first-derivative growth rate `π * D^2 * cot(ε / 2)` by
`euclidExistenceTime ε D` yields `euclidDelta0 ε / 2`. -/
theorem pi_mul_sq_mul_cot_mul_euclidExistenceTime {ε : ℝ} {D : ℕ} (hε : 0 < ε)
    (hε_lt : ε < Real.pi) (hD : 0 < D) :
    Real.pi * (D : ℝ) ^ 2 * Real.cot (ε / 2) * euclidExistenceTime ε D =
      euclidDelta0 ε / 2 := by
  rw [euclidExistenceTime_def]
  have hcot : Real.cot (ε / 2) ≠ 0 :=
    (cot_pos_of_pos_lt_pi_div_two (half_pos hε) (by linarith)).ne'
  have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

end Thresholds

/-! ### 2. Elementary Exponential, Trigonometric, and Single-Triangle Lemmas -/

section ElementaryEstimates

private lemma abs_exp_sub_one_le {x B : ℝ} (hB : 0 ≤ B) (hx : |x| ≤ B) :
    |Real.exp x - 1| ≤ Real.exp B - 1 := by
  have hxb := abs_le.mp hx
  have h1 : Real.exp x - 1 ≤ Real.exp B - 1 := by linarith [Real.exp_le_exp.mpr hxb.2]
  have hneg : 1 - Real.exp (-B) ≤ Real.exp B - 1 := by
    have hmul : Real.exp (-B) * (Real.exp B - 1) ≤ 1 * (Real.exp B - 1) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hB))
        (sub_nonneg.mpr (Real.one_le_exp hB))
    have hexp : Real.exp (-B) * (Real.exp B - 1) = 1 - Real.exp (-B) := by
      rw [mul_sub, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linarith
  have h2 : -(Real.exp B - 1) ≤ Real.exp x - 1 := by linarith [Real.exp_le_exp.mpr hxb.1]
  exact abs_le.mpr ⟨h2, h1⟩

private lemma sin_ge_of_mem_Icc_pi_sub {α θ : ℝ} (hα : 0 < α) (h1 : α ≤ θ)
    (h2 : θ ≤ Real.pi - α) : Real.sin α ≤ Real.sin θ := by
  by_cases hhalf : θ ≤ Real.pi / 2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hhalf h1
  · push Not at hhalf
    rw [← Real.sin_pi_sub θ]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

private lemma strict_triIneq_one {V : Type*} {T : AbstractSimplicialComplex V} {l₀ : V → V → ℝ}
    (hl₀ : IsPLMetric T l₀) {i j k : V} (htri : IsTriangle T i j k) {ε : ℝ} (hε : 0 < ε)
    (hθi : ε ≤ triAngle l₀ i j k) (hθj : ε ≤ triAngle l₀ j k i) (hθk : ε ≤ triAngle l₀ k i j)
    {u : V → ℝ} (hui : |u i| ≤ euclidDelta0 ε) (huj : |u j| ≤ euclidDelta0 ε)
    (huk : |u k| ≤ euclidDelta0 ε) :
    conformalScale u l₀ j k < conformalScale u l₀ i j + conformalScale u l₀ i k := by
  have hsum : triAngle l₀ i j k + triAngle l₀ j k i + triAngle l₀ k i j = Real.pi :=
    triAngle_sum_eq_pi hl₀ htri
  have hε_le : ε ≤ Real.pi / 3 := by linarith
  have hs₁_pos : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε (by linarith [Real.pi_pos])
  have hs₁_le : Real.sin ε ≤ 1 := Real.sin_le_one ε
  have ha : 0 < l₀ j k := hl₀.pos_23 htri
  have hb : 0 < l₀ i k := hl₀.pos_13 htri
  have hc : 0 < l₀ i j := hl₀.pos_12 htri
  have hrot := sin_le_div_and_div_le_inv_sin_of_angles_ge hl₀ htri.rot hε hθj hθk hθi
  have hrot' := sin_le_div_and_div_le_inv_sin_of_angles_ge hl₀ htri.rot' hε hθk hθi hθj
  rw [hl₀.symm j i] at hrot
  rw [hl₀.symm k i, hl₀.symm k j] at hrot'
  have hc_ge : Real.sin ε * l₀ j k ≤ l₀ i j := by
    have h1 : l₀ j k ≤ (Real.sin ε)⁻¹ * l₀ i j := (div_le_iff₀ hc).mp hrot.2
    have h2 : Real.sin ε * l₀ j k ≤ Real.sin ε * ((Real.sin ε)⁻¹ * l₀ i j) :=
      mul_le_mul_of_nonneg_left h1 hs₁_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hs₁_pos.ne', one_mul] at h2
  have hc_le : l₀ i j ≤ (Real.sin ε)⁻¹ * l₀ j k := by
    have h1 : Real.sin ε * l₀ i j ≤ l₀ j k := (le_div_iff₀ hc).mp hrot.1
    have h2 : (Real.sin ε)⁻¹ * (Real.sin ε * l₀ i j) ≤ (Real.sin ε)⁻¹ * l₀ j k :=
      mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hs₁_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hs₁_pos.ne', one_mul] at h2
  have hb_ge : Real.sin ε * l₀ j k ≤ l₀ i k := (le_div_iff₀ ha).mp hrot'.1
  have hb_le : l₀ i k ≤ (Real.sin ε)⁻¹ * l₀ j k := (div_le_iff₀ ha).mp hrot'.2
  have ha_le : l₀ j k ≤ (Real.sin ε)⁻¹ * l₀ j k :=
    le_mul_of_one_le_left ha.le ((one_le_inv₀ hs₁_pos).mpr hs₁_le)
  have hcos_ge : 2 * Real.sin ε ^ 2 - 1 ≤ Real.cos (triAngle l₀ i j k) := by
    have hcos_mono : Real.cos (Real.pi - 2 * ε) ≤ Real.cos (triAngle l₀ i j k) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (triAngle_pos hl₀ htri).le
        (by linarith [Real.pi_pos]) (by linarith)
    rw [Real.cos_pi_sub, Real.cos_two_mul'] at hcos_mono
    linarith [Real.sin_sq_add_cos_sq ε]
  have h1cos : 2 * Real.sin ε ^ 2 ≤ 1 + triCosAngle l₀ i j k := by
    rw [← cos_triAngle hl₀ htri]
    linarith
  have hsq_diff : (l₀ i j + l₀ i k) ^ 2 - l₀ j k ^ 2 =
      2 * l₀ i j * l₀ i k * (1 + triCosAngle l₀ i j k) := by
    rw [triCosAngle_def]
    field_simp
    ring
  have hprod_ge : Real.sin ε ^ 2 * l₀ j k ^ 2 ≤ l₀ i j * l₀ i k := by
    have hmul := mul_le_mul hc_ge hb_ge (by positivity) hc.le
    nlinarith
  have hsq_lb : 4 * Real.sin ε ^ 4 * l₀ j k ^ 2 ≤ (l₀ i j + l₀ i k) ^ 2 - l₀ j k ^ 2 := by
    calc
      4 * Real.sin ε ^ 4 * l₀ j k ^ 2
          = 2 * (Real.sin ε ^ 2 * l₀ j k ^ 2) * (2 * Real.sin ε ^ 2) := by ring
      _ ≤ 2 * (l₀ i j * l₀ i k) * (2 * Real.sin ε ^ 2) := by
          nlinarith [sq_nonneg (Real.sin ε)]
      _ ≤ 2 * l₀ i j * l₀ i k * (1 + triCosAngle l₀ i j k) := by
          nlinarith [mul_pos hc hb]
      _ = (l₀ i j + l₀ i k) ^ 2 - l₀ j k ^ 2 := hsq_diff.symm
  have hperim_le : l₀ i j + l₀ i k + l₀ j k ≤ 3 * (Real.sin ε)⁻¹ * l₀ j k := by linarith
  have hgap_pos : 0 < l₀ i j + l₀ i k - l₀ j k := sub_pos.mpr (hl₀.triangle_ineq htri)
  have hmul_gap : 4 * Real.sin ε ^ 4 * l₀ j k ^ 2 ≤
      3 * (Real.sin ε)⁻¹ * l₀ j k * (l₀ i j + l₀ i k - l₀ j k) := by
    have hfac : (l₀ i j + l₀ i k) ^ 2 - l₀ j k ^ 2 =
        (l₀ i j + l₀ i k + l₀ j k) * (l₀ i j + l₀ i k - l₀ j k) := by ring
    have hperim_mul : (l₀ i j + l₀ i k + l₀ j k) * (l₀ i j + l₀ i k - l₀ j k) ≤
        (3 * (Real.sin ε)⁻¹ * l₀ j k) * (l₀ i j + l₀ i k - l₀ j k) :=
      mul_le_mul_of_nonneg_right hperim_le hgap_pos.le
    linarith
  have hmul_sin : 4 * Real.sin ε ^ 5 * l₀ j k ^ 2 ≤
      3 * l₀ j k * (l₀ i j + l₀ i k - l₀ j k) := by
    have h := mul_le_mul_of_nonneg_left hmul_gap hs₁_pos.le
    calc
      4 * Real.sin ε ^ 5 * l₀ j k ^ 2
          = Real.sin ε * (4 * Real.sin ε ^ 4 * l₀ j k ^ 2) := by ring
      _ ≤ Real.sin ε * (3 * (Real.sin ε)⁻¹ * l₀ j k * (l₀ i j + l₀ i k - l₀ j k)) := h
      _ = 3 * l₀ j k * (l₀ i j + l₀ i k - l₀ j k) := by
          rw [show Real.sin ε * (3 * (Real.sin ε)⁻¹ * l₀ j k * (l₀ i j + l₀ i k - l₀ j k)) =
            (Real.sin ε * (Real.sin ε)⁻¹) * (3 * l₀ j k * (l₀ i j + l₀ i k - l₀ j k)) by ring,
            mul_inv_cancel₀ hs₁_pos.ne', one_mul]
  have hgap_lb : 4 * Real.sin ε ^ 5 * l₀ j k ≤ 3 * (l₀ i j + l₀ i k - l₀ j k) := by
    nlinarith
  have hstrict_raw : (1 + Real.sin ε ^ 5) * l₀ j k < l₀ i j + l₀ i k := by
    have hs5 : 0 < Real.sin ε ^ 5 * l₀ j k := by positivity
    linarith
  set δ := euclidDelta0 ε
  have hexp_le : Real.exp (2 * δ) ≤ 1 + Real.sin ε ^ 5 := by
    rw [exp_two_mul_euclidDelta0 hε hε_le]
    linarith [min_le_left (Real.sin ε ^ 5)
      (Real.sin ε ^ 2 * (2 * Real.sin (ε / 2) * Real.sin (ε / 4)) / 3)]
  have hui_b := abs_le.mp hui
  have huj_b := abs_le.mp huj
  have huk_b := abs_le.mp huk
  have hjk_le : conformalScale u l₀ j k ≤ Real.exp δ * l₀ j k := by
    rw [conformalScale_apply]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) ha.le
  have hij_ge : Real.exp (-δ) * l₀ i j ≤ conformalScale u l₀ i j := by
    rw [conformalScale_apply]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hc.le
  have hik_ge : Real.exp (-δ) * l₀ i k ≤ conformalScale u l₀ i k := by
    rw [conformalScale_apply]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hb.le
  have hexp_split : Real.exp δ = Real.exp (-δ) * Real.exp (2 * δ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    conformalScale u l₀ j k ≤ Real.exp δ * l₀ j k := hjk_le
    _ = Real.exp (-δ) * (Real.exp (2 * δ) * l₀ j k) := by rw [hexp_split, mul_assoc]
    _ ≤ Real.exp (-δ) * ((1 + Real.sin ε ^ 5) * l₀ j k) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp_le ha.le)
          (Real.exp_pos (-δ)).le
    _ < Real.exp (-δ) * (l₀ i j + l₀ i k) :=
        mul_lt_mul_of_pos_left hstrict_raw (Real.exp_pos (-δ))
    _ ≤ conformalScale u l₀ i j + conformalScale u l₀ i k := by linarith

private lemma abs_triAngle_sub_le_one {V : Type*} {T : AbstractSimplicialComplex V}
    {l₀ : V → V → ℝ} (hl₀ : IsPLMetric T l₀) {i j k : V} (htri : IsTriangle T i j k)
    {ε : ℝ} (hε : 0 < ε) (hθi : ε ≤ triAngle l₀ i j k) (hθj : ε ≤ triAngle l₀ j k i)
    (hθk : ε ≤ triAngle l₀ k i j) {u : V → ℝ} (hui : |u i| ≤ euclidDelta0 ε)
    (huj : |u j| ≤ euclidDelta0 ε) (huk : |u k| ≤ euclidDelta0 ε) :
    |triAngle (conformalScale u l₀) i j k - triAngle l₀ i j k| ≤ ε / 2 := by
  have hsum : triAngle l₀ i j k + triAngle l₀ j k i + triAngle l₀ k i j = Real.pi :=
    triAngle_sum_eq_pi hl₀ htri
  have hε_le : ε ≤ Real.pi / 3 := by linarith
  have hs₁_pos : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε (by linarith [Real.pi_pos])
  have hs₁_le : Real.sin ε ≤ 1 := Real.sin_le_one ε
  have ha : 0 < l₀ j k := hl₀.pos_23 htri
  have hb : 0 < l₀ i k := hl₀.pos_13 htri
  have hc : 0 < l₀ i j := hl₀.pos_12 htri
  have horig := sin_le_div_and_div_le_inv_sin_of_angles_ge hl₀ htri hε hθi hθj hθk
  have hrot := sin_le_div_and_div_le_inv_sin_of_angles_ge hl₀ htri.rot hε hθj hθk hθi
  have hrot' := sin_le_div_and_div_le_inv_sin_of_angles_ge hl₀ htri.rot' hε hθk hθi hθj
  rw [hl₀.symm j i] at hrot
  rw [hl₀.symm k i, hl₀.symm k j] at hrot'
  have hinv_le : (Real.sin ε)⁻¹ ≤ (Real.sin ε ^ 2)⁻¹ := by
    have h1 : (1 : ℝ) ≤ (Real.sin ε)⁻¹ := (one_le_inv₀ hs₁_pos).mpr hs₁_le
    calc
      (Real.sin ε)⁻¹ = (Real.sin ε)⁻¹ * 1 := (mul_one _).symm
      _ ≤ (Real.sin ε)⁻¹ * (Real.sin ε)⁻¹ :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hs₁_pos.le)
      _ = (Real.sin ε ^ 2)⁻¹ := by rw [← mul_inv, sq]
  have h_ij_ik : l₀ i j / l₀ i k ≤ (Real.sin ε ^ 2)⁻¹ := horig.2.trans hinv_le
  have h_ik_ij : l₀ i k / l₀ i j ≤ (Real.sin ε ^ 2)⁻¹ := by
    have h1 : Real.sin ε * l₀ i k ≤ l₀ i j := (le_div_iff₀ hb).mp horig.1
    have hle : l₀ i k / l₀ i j ≤ (Real.sin ε)⁻¹ := by
      rw [div_le_iff₀ hc]
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hs₁_pos.le)
      rw [← mul_assoc, inv_mul_cancel₀ hs₁_pos.ne', one_mul] at h2
      linarith
    exact hle.trans hinv_le
  have h_jk_ij : l₀ j k / l₀ i j ≤ (Real.sin ε)⁻¹ := hrot.2
  have h_jk_ik : l₀ j k / l₀ i k ≤ (Real.sin ε)⁻¹ := by
    rw [div_le_iff₀ hb]
    have h1 : Real.sin ε * l₀ j k ≤ l₀ i k := (le_div_iff₀ ha).mp hrot'.1
    have h2 : (Real.sin ε)⁻¹ * (Real.sin ε * l₀ j k) ≤ (Real.sin ε)⁻¹ * l₀ i k :=
      mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hs₁_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hs₁_pos.ne', one_mul] at h2
  have h_jk_prod : l₀ j k / l₀ i j * (l₀ j k / l₀ i k) ≤ (Real.sin ε ^ 2)⁻¹ := by
    calc
      l₀ j k / l₀ i j * (l₀ j k / l₀ i k) ≤ (Real.sin ε)⁻¹ * (Real.sin ε)⁻¹ :=
          mul_le_mul h_jk_ij h_jk_ik (by positivity) (inv_nonneg.mpr hs₁_pos.le)
      _ = (Real.sin ε ^ 2)⁻¹ := by rw [← mul_inv, sq]
  have hcos_diff_eq : triCosAngle (conformalScale u l₀) i j k - triCosAngle l₀ i j k =
      (1 / 2 : ℝ) * (Real.exp ((u k - u j) / 2) - 1) * (l₀ i k / l₀ i j) +
        (1 / 2 : ℝ) * (Real.exp ((u j - u k) / 2) - 1) * (l₀ i j / l₀ i k) -
        (1 / 2 : ℝ) * (Real.exp ((u j + u k) / 2 - u i) - 1) *
          ((l₀ j k / l₀ i j) * (l₀ j k / l₀ i k)) := by
    let ei := Real.exp (u i / 2)
    let ej := Real.exp (u j / 2)
    let ek := Real.exp (u k / 2)
    have hei : ei ≠ 0 := (Real.exp_pos _).ne'
    have hej : ej ≠ 0 := (Real.exp_pos _).ne'
    have hek : ek ≠ 0 := (Real.exp_pos _).ne'
    have hij_exp : Real.exp ((u i + u j) / 2) = ei * ej := by
      dsimp only [ei, ej]; rw [← Real.exp_add]; congr 1; ring
    have hik_exp : Real.exp ((u i + u k) / 2) = ei * ek := by
      dsimp only [ei, ek]; rw [← Real.exp_add]; congr 1; ring
    have hjk_exp : Real.exp ((u j + u k) / 2) = ej * ek := by
      dsimp only [ej, ek]; rw [← Real.exp_add]; congr 1; ring
    have hkj_exp : Real.exp ((u k - u j) / 2) = ek / ej := by
      dsimp only [ek, ej]; rw [← Real.exp_sub]; congr 1; ring
    have hjk_sub_exp : Real.exp ((u j - u k) / 2) = ej / ek := by
      dsimp only [ej, ek]; rw [← Real.exp_sub]; congr 1; ring
    have hjki_exp : Real.exp ((u j + u k) / 2 - u i) = (ej * ek) / (ei * ei) := by
      dsimp only [ei, ej, ek]; rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]; congr 1; ring
    rw [triCosAngle_def, triCosAngle_def, conformalScale_apply, conformalScale_apply,
      conformalScale_apply, hij_exp, hik_exp, hjk_exp, hkj_exp, hjk_sub_exp, hjki_exp]
    have hb0 : l₀ i k ≠ 0 := hb.ne'
    have hc0 : l₀ i j ≠ 0 := hc.ne'
    field_simp
    ring
  set δ := euclidDelta0 ε
  have hδ_pos : 0 < δ := euclidDelta0_pos hε
  have hB : 0 ≤ 2 * δ := by linarith
  have hexp1 : |Real.exp ((u k - u j) / 2) - 1| ≤ Real.exp (2 * δ) - 1 := by
    refine abs_exp_sub_one_le hB ?_
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsub := abs_sub (u k) (u j)
    linarith
  have hexp2 : |Real.exp ((u j - u k) / 2) - 1| ≤ Real.exp (2 * δ) - 1 := by
    refine abs_exp_sub_one_le hB ?_
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsub := abs_sub (u j) (u k)
    linarith
  have hexp3 : |Real.exp ((u j + u k) / 2 - u i) - 1| ≤ Real.exp (2 * δ) - 1 := by
    refine abs_exp_sub_one_le hB ?_
    have h1 : |(u j + u k) / 2 - u i| ≤ |(u j + u k) / 2| + |u i| := abs_sub _ _
    have h2 : |(u j + u k) / 2| ≤ (|u j| + |u k|) / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_add_le (u j) (u k)]
    linarith
  set η := 2 * Real.sin (ε / 2) * Real.sin (ε / 4)
  have hs₂_pos : 0 < Real.sin (ε / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hs₄_pos : 0 < Real.sin (ε / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hη_pos : 0 < η := by positivity
  have hexp_sub_le : Real.exp (2 * δ) - 1 ≤ Real.sin ε ^ 2 * η / 3 := by
    have heq := exp_two_mul_euclidDelta0 hε hε_le
    change Real.exp (2 * δ) = 1 + min (Real.sin ε ^ 5) (Real.sin ε ^ 2 * η / 3) at heq
    linarith [min_le_right (Real.sin ε ^ 5) (Real.sin ε ^ 2 * η / 3)]
  have hcos_abs_lt : |triCosAngle (conformalScale u l₀) i j k - triCosAngle l₀ i j k| < η := by
    have htri_ineq : |triCosAngle (conformalScale u l₀) i j k - triCosAngle l₀ i j k| ≤
        |(1 / 2 : ℝ) * (Real.exp ((u k - u j) / 2) - 1) * (l₀ i k / l₀ i j)| +
          |(1 / 2 : ℝ) * (Real.exp ((u j - u k) / 2) - 1) * (l₀ i j / l₀ i k)| +
          |(1 / 2 : ℝ) * (Real.exp ((u j + u k) / 2 - u i) - 1) *
            ((l₀ j k / l₀ i j) * (l₀ j k / l₀ i k))| := by
      rw [hcos_diff_eq]
      exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hexp_nn : 0 ≤ Real.exp (2 * δ) - 1 := sub_nonneg.mpr (Real.one_le_exp hB)
    have ht1 : |(1 / 2 : ℝ) * (Real.exp ((u k - u j) / 2) - 1) * (l₀ i k / l₀ i j)| ≤
        (1 / 2 : ℝ) * (Real.exp (2 * δ) - 1) * (Real.sin ε ^ 2)⁻¹ := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_pos (div_pos hb hc)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hexp1 (by norm_num)) h_ik_ij (by positivity)
        (mul_nonneg (by norm_num) hexp_nn)
    have ht2 : |(1 / 2 : ℝ) * (Real.exp ((u j - u k) / 2) - 1) * (l₀ i j / l₀ i k)| ≤
        (1 / 2 : ℝ) * (Real.exp (2 * δ) - 1) * (Real.sin ε ^ 2)⁻¹ := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_pos (div_pos hc hb)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hexp2 (by norm_num)) h_ij_ik (by positivity)
        (mul_nonneg (by norm_num) hexp_nn)
    have ht3 : |(1 / 2 : ℝ) * (Real.exp ((u j + u k) / 2 - u i) - 1) *
        ((l₀ j k / l₀ i j) * (l₀ j k / l₀ i k))| ≤
        (1 / 2 : ℝ) * (Real.exp (2 * δ) - 1) * (Real.sin ε ^ 2)⁻¹ := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_pos (mul_pos (div_pos ha hc) (div_pos ha hb))]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hexp3 (by norm_num)) h_jk_prod (by positivity)
        (mul_nonneg (by norm_num) hexp_nn)
    have hsum_le : |triCosAngle (conformalScale u l₀) i j k - triCosAngle l₀ i j k| ≤
        (3 / 2 : ℝ) * (Real.exp (2 * δ) - 1) * (Real.sin ε ^ 2)⁻¹ := by linarith
    have hbound : (3 / 2 : ℝ) * (Real.exp (2 * δ) - 1) * (Real.sin ε ^ 2)⁻¹ ≤ η / 2 := by
      calc
        (3 / 2 : ℝ) * (Real.exp (2 * δ) - 1) * (Real.sin ε ^ 2)⁻¹
            ≤ (3 / 2 : ℝ) * (Real.sin ε ^ 2 * η / 3) * (Real.sin ε ^ 2)⁻¹ := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hexp_sub_le (by norm_num)) (by positivity)
        _ = η / 2 := by
            have hs2_ne : Real.sin ε ^ 2 ≠ 0 := (pow_pos hs₁_pos 2).ne'
            field_simp
    linarith
  set θ := triAngle l₀ i j k
  have hθ_le : θ ≤ Real.pi - 2 * ε := by linarith
  have hcos_θ : Real.cos θ = triCosAngle l₀ i j k := cos_triAngle hl₀ htri
  have hcos_lower_gap : η ≤ Real.cos (θ - ε / 2) - Real.cos θ := by
    have hsub := Real.cos_sub_cos (θ - ε / 2) θ
    have heq1 : (θ - ε / 2 + θ) / 2 = θ - ε / 4 := by ring
    have heq2 : (θ - ε / 2 - θ) / 2 = -(ε / 4) := by ring
    rw [heq1, heq2, Real.sin_neg] at hsub
    have hsin_ge : Real.sin (ε / 2) ≤ Real.sin (θ - ε / 4) :=
      sin_ge_of_mem_Icc_pi_sub (by linarith) (by linarith) (by linarith)
    have hprod : η ≤ 2 * Real.sin (θ - ε / 4) * Real.sin (ε / 4) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsin_ge (by norm_num)) hs₄_pos.le
    linarith
  have hcos_upper_gap : η ≤ Real.cos θ - Real.cos (θ + ε / 2) := by
    have hsub := Real.cos_sub_cos θ (θ + ε / 2)
    have heq1 : (θ + (θ + ε / 2)) / 2 = θ + ε / 4 := by ring
    have heq2 : (θ - (θ + ε / 2)) / 2 = -(ε / 4) := by ring
    rw [heq1, heq2, Real.sin_neg] at hsub
    have hsin_ge : Real.sin (ε / 2) ≤ Real.sin (θ + ε / 4) :=
      sin_ge_of_mem_Icc_pi_sub (by linarith) (by linarith) (by linarith)
    have hprod : η ≤ 2 * Real.sin (θ + ε / 4) * Real.sin (ε / 4) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsin_ge (by norm_num)) hs₄_pos.le
    linarith
  have hcos_b := abs_lt.mp hcos_abs_lt
  have hlt_left : Real.cos (θ + ε / 2) < triCosAngle (conformalScale u l₀) i j k := by linarith
  have hlt_right : triCosAngle (conformalScale u l₀) i j k < Real.cos (θ - ε / 2) := by linarith
  have hc_ge : -1 ≤ triCosAngle (conformalScale u l₀) i j k :=
    (Real.neg_one_le_cos (θ + ε / 2)).trans hlt_left.le
  have hc_le : triCosAngle (conformalScale u l₀) i j k ≤ 1 :=
    hlt_right.le.trans (Real.cos_le_one (θ - ε / 2))
  set θ' := triAngle (conformalScale u l₀) i j k
  have hcos_θ' : Real.cos θ' = triCosAngle (conformalScale u l₀) i j k := by
    dsimp only [θ']
    rw [triAngle_def, Real.cos_arccos hc_ge hc_le]
  have hθ'_mem : θ' ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hleft_mem : θ - ε / 2 ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨by linarith, by linarith⟩
  have hright_mem : θ + ε / 2 ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨by linarith, by linarith⟩
  have hθ'_gt : θ - ε / 2 < θ' :=
    (Real.strictAntiOn_cos.lt_iff_gt hθ'_mem hleft_mem).mp (by linarith)
  have hθ'_lt : θ' < θ + ε / 2 :=
    (Real.strictAntiOn_cos.lt_iff_gt hright_mem hθ'_mem).mp (by linarith)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end ElementaryEstimates

/-! ### 3. Euclidean Vertex-Scaling Stability (`lem: evzl`, `rem: evzl`) -/

section StabilityTheorems

/-- Euclidean vertex-scaling stability (`lem: evzl`): on a triangle `{i, j, k}` of a PL metric
`l₀` whose three interior angles are at least `ε > 0`, any vertex scaling `u` with
`|u i|, |u j|, |u k| ≤ euclidDelta0 ε` preserves all three strict triangle inequalities and
perturbs each interior angle by at most `ε / 2`. -/
theorem euclidTriangle_vertexScaling_stability {V : Type*} {T : AbstractSimplicialComplex V}
    {l₀ : V → V → ℝ} (hl₀ : IsPLMetric T l₀) {i j k : V} (htri : IsTriangle T i j k)
    {ε : ℝ} (hε : 0 < ε) (hθi : ε ≤ triAngle l₀ i j k) (hθj : ε ≤ triAngle l₀ j k i)
    (hθk : ε ≤ triAngle l₀ k i j) {u : V → ℝ} (hui : |u i| ≤ euclidDelta0 ε)
    (huj : |u j| ≤ euclidDelta0 ε) (huk : |u k| ≤ euclidDelta0 ε) :
    (conformalScale u l₀ j k < conformalScale u l₀ i j + conformalScale u l₀ i k ∧
      conformalScale u l₀ i k < conformalScale u l₀ i j + conformalScale u l₀ j k ∧
      conformalScale u l₀ i j < conformalScale u l₀ j k + conformalScale u l₀ i k) ∧
      |triAngle (conformalScale u l₀) i j k - triAngle l₀ i j k| ≤ ε / 2 ∧
      |triAngle (conformalScale u l₀) j k i - triAngle l₀ j k i| ≤ ε / 2 ∧
      |triAngle (conformalScale u l₀) k i j - triAngle l₀ k i j| ≤ ε / 2 := by
  have htri1 := strict_triIneq_one hl₀ htri hε hθi hθj hθk hui huj huk
  have htri2 := strict_triIneq_one hl₀ htri.rot hε hθj hθk hθi huj huk hui
  have htri3 := strict_triIneq_one hl₀ htri.rot' hε hθk hθi hθj huk hui huj
  rw [conformalScale_symm hl₀.symm u k i, conformalScale_symm hl₀.symm u j i] at htri2
  rw [conformalScale_symm hl₀.symm u k i, conformalScale_symm hl₀.symm u k j] at htri3
  have ha1 := abs_triAngle_sub_le_one hl₀ htri hε hθi hθj hθk hui huj huk
  have ha2 := abs_triAngle_sub_le_one hl₀ htri.rot hε hθj hθk hθi huj huk hui
  have ha3 := abs_triAngle_sub_le_one hl₀ htri.rot' hε hθk hθi hθj huk hui huj
  exact ⟨⟨htri1, by linarith, by linarith⟩, ha1, ha2, ha3⟩

/-- Surface-independent three-edge formulation of Euclidean vertex-scaling stability: for positive
side lengths `(a, b, c)` satisfying strict triangle inequalities and interior angles at least
`ε > 0`, scaling by `(u₀, u₁, u₂)` with `|u₀|, |u₁|, |u₂| ≤ euclidDelta0 ε` preserves all three
strict triangle inequalities and changes each angle by at most `ε / 2`. -/
theorem euclid_single_triangle_stability {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : a < b + c) (hbca : b < c + a) (hcab : c < a + b) {ε : ℝ} (hε : 0 < ε)
    (hθa : ε ≤ Real.arccos ((b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c)))
    (hθb : ε ≤ Real.arccos ((c ^ 2 + a ^ 2 - b ^ 2) / (2 * c * a)))
    (hθc : ε ≤ Real.arccos ((a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b)))
    {u₀ u₁ u₂ : ℝ} (hu₀ : |u₀| ≤ euclidDelta0 ε) (hu₁ : |u₁| ≤ euclidDelta0 ε)
    (hu₂ : |u₂| ≤ euclidDelta0 ε) :
    let a' := Real.exp ((u₁ + u₂) / 2) * a
    let b' := Real.exp ((u₀ + u₂) / 2) * b
    let c' := Real.exp ((u₀ + u₁) / 2) * c
    (a' < b' + c' ∧ b' < c' + a' ∧ c' < a' + b') ∧
      |Real.arccos ((b' ^ 2 + c' ^ 2 - a' ^ 2) / (2 * b' * c')) -
        Real.arccos ((b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c))| ≤ ε / 2 ∧
      |Real.arccos ((c' ^ 2 + a' ^ 2 - b' ^ 2) / (2 * c' * a')) -
        Real.arccos ((c ^ 2 + a ^ 2 - b ^ 2) / (2 * c * a))| ≤ ε / 2 ∧
      |Real.arccos ((a' ^ 2 + b' ^ 2 - c' ^ 2) / (2 * a' * b')) -
        Real.arccos ((a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b))| ≤ ε / 2 := by
  let l₀ : Fin 3 → Fin 3 → ℝ := fun p q ↦
    match p.1, q.1 with
    | 0, 1 | 1, 0 => c
    | 0, 2 | 2, 0 => b
    | _, _ => a
  let u : Fin 3 → ℝ := fun p ↦ if p = 0 then u₀ else if p = 1 then u₁ else u₂
  have hl₀ : IsPLMetric diskSingleTriangle l₀ := by
    refine ⟨fun p q ↦ ?_, fun p q _ ↦ ?_, fun p q r htr ↦ ?_⟩
    · fin_cases p <;> fin_cases q <;> rfl
    · fin_cases p <;> fin_cases q <;> assumption
    · rw [isTriangle_iff] at htr
      rcases htr with ⟨hpq, hqr, hrp, _⟩
      have habc' : a < c + b := by linarith
      have hbca' : b < a + c := by linarith
      have hcab' : c < b + a := by linarith
      fin_cases p <;> fin_cases q <;> fin_cases r <;>
        first
        | exact absurd rfl hpq
        | exact absurd rfl hqr
        | exact absurd rfl hrp
        | exact habc
        | exact habc'
        | exact hbca
        | exact hbca'
        | exact hcab
        | exact hcab'
  have htri : IsTriangle diskSingleTriangle 0 1 2 := by
    rw [isTriangle_iff]
    change 0 ≠ 1 ∧ 1 ≠ 2 ∧ 2 ≠ 0 ∧ ({0, 1, 2} : Finset (Fin 3)) ∈ diskSingleTriangle.faces
    rw [diskSingleTriangle_def]
    decide
  have h01 : l₀ 0 1 = c := rfl
  have h10 : l₀ 1 0 = c := rfl
  have h02 : l₀ 0 2 = b := rfl
  have h20 : l₀ 2 0 = b := rfl
  have h12 : l₀ 1 2 = a := rfl
  have h21 : l₀ 2 1 = a := rfl
  have hu0 : u 0 = u₀ := rfl
  have hu1 : u 1 = u₁ := rfl
  have hu2 : u 2 = u₂ := rfl
  have hcos0 : triCosAngle l₀ 0 1 2 = (b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c) := by
    rw [triCosAngle_def, h01, h02, h12]; ring
  have hcos1 : triCosAngle l₀ 1 2 0 = (c ^ 2 + a ^ 2 - b ^ 2) / (2 * c * a) := by
    rw [triCosAngle_def, h12, h10, h20]; ring
  have hcos2 : triCosAngle l₀ 2 0 1 = (a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b) := by
    rw [triCosAngle_def, h20, h21, h01]; ring
  have hθ0 : ε ≤ triAngle l₀ 0 1 2 := by rw [triAngle_def, hcos0]; exact hθa
  have hθ1 : ε ≤ triAngle l₀ 1 2 0 := by rw [triAngle_def, hcos1]; exact hθb
  have hθ2 : ε ≤ triAngle l₀ 2 0 1 := by rw [triAngle_def, hcos2]; exact hθc
  have hstab := euclidTriangle_vertexScaling_stability hl₀ htri hε hθ0 hθ1 hθ2
    (u := u) (by simpa [hu0] using hu₀) (by simpa [hu1] using hu₁) (by simpa [hu2] using hu₂)
  dsimp only
  have hs01 : conformalScale u l₀ 0 1 = Real.exp ((u₀ + u₁) / 2) * c := by
    rw [conformalScale_apply, hu0, hu1, h01]
  have hs10 : conformalScale u l₀ 1 0 = Real.exp ((u₀ + u₁) / 2) * c := by
    rw [conformalScale_apply, hu1, hu0, h10, add_comm]
  have hs02 : conformalScale u l₀ 0 2 = Real.exp ((u₀ + u₂) / 2) * b := by
    rw [conformalScale_apply, hu0, hu2, h02]
  have hs20 : conformalScale u l₀ 2 0 = Real.exp ((u₀ + u₂) / 2) * b := by
    rw [conformalScale_apply, hu2, hu0, h20, add_comm]
  have hs12 : conformalScale u l₀ 1 2 = Real.exp ((u₁ + u₂) / 2) * a := by
    rw [conformalScale_apply, hu1, hu2, h12]
  have hs21 : conformalScale u l₀ 2 1 = Real.exp ((u₁ + u₂) / 2) * a := by
    rw [conformalScale_apply, hu2, hu1, h21, add_comm]
  have hcos0' : triCosAngle (conformalScale u l₀) 0 1 2 =
      ((Real.exp ((u₀ + u₂) / 2) * b) ^ 2 + (Real.exp ((u₀ + u₁) / 2) * c) ^ 2 -
        (Real.exp ((u₁ + u₂) / 2) * a) ^ 2) /
        (2 * (Real.exp ((u₀ + u₂) / 2) * b) * (Real.exp ((u₀ + u₁) / 2) * c)) := by
    rw [triCosAngle_def, hs01, hs02, hs12]; ring
  have hcos1' : triCosAngle (conformalScale u l₀) 1 2 0 =
      ((Real.exp ((u₀ + u₁) / 2) * c) ^ 2 + (Real.exp ((u₁ + u₂) / 2) * a) ^ 2 -
        (Real.exp ((u₀ + u₂) / 2) * b) ^ 2) /
        (2 * (Real.exp ((u₀ + u₁) / 2) * c) * (Real.exp ((u₁ + u₂) / 2) * a)) := by
    rw [triCosAngle_def, hs12, hs10, hs20]; ring
  have hcos2' : triCosAngle (conformalScale u l₀) 2 0 1 =
      ((Real.exp ((u₁ + u₂) / 2) * a) ^ 2 + (Real.exp ((u₀ + u₂) / 2) * b) ^ 2 -
        (Real.exp ((u₀ + u₁) / 2) * c) ^ 2) /
        (2 * (Real.exp ((u₁ + u₂) / 2) * a) * (Real.exp ((u₀ + u₂) / 2) * b)) := by
    rw [triCosAngle_def, hs20, hs21, hs01]; ring
  rcases hstab with ⟨⟨ht1, ht2, ht3⟩, ha1, ha2, ha3⟩
  rw [hs12, hs01, hs02] at ht1
  rw [hs02, hs01, hs12] at ht2
  rw [hs01, hs12, hs02] at ht3
  rw [triAngle_def, triAngle_def, hcos0', hcos0] at ha1
  rw [triAngle_def, triAngle_def, hcos1', hcos1] at ha2
  rw [triAngle_def, triAngle_def, hcos2', hcos2] at ha3
  exact ⟨⟨by linarith, by linarith, by linarith⟩, ha1, ha2, ha3⟩

/-- Global nondegeneracy preservation (`rem: evzl`): if `l₀` is an `ε`-uniformly nondegenerate
PL metric on `T` and `|u i| ≤ euclidDelta0 ε` for all `i : V`, then `conformalScale u l₀` is an
`(ε / 2)`-uniformly nondegenerate PL metric on `T`. -/
theorem isUniformlyNondegenerate_conformalScale_of_le_euclidDelta0 {V : Type*}
    {T : AbstractSimplicialComplex V} {l₀ : V → V → ℝ} (hl₀ : IsPLMetric T l₀) {ε : ℝ}
    (hnd : IsUniformlyNondegenerate T l₀ ε) {u : V → ℝ}
    (hu : ∀ i : V, |u i| ≤ euclidDelta0 ε) :
    IsPLMetric T (conformalScale u l₀) ∧
      IsUniformlyNondegenerate T (conformalScale u l₀) (ε / 2) := by
  have hPL : IsPLMetric T (conformalScale u l₀) := by
    refine ⟨conformalScale_symm hl₀.symm u,
      fun i j hij ↦ conformalScale_pos_iff.mpr (hl₀.pos_of_adj hij), fun i j k htri ↦ ?_⟩
    exact (euclidTriangle_vertexScaling_stability hl₀ htri hnd.1 (hnd.2 i j k htri)
      (hnd.2 j k i htri.rot) (hnd.2 k i j htri.rot') (hu i) (hu j) (hu k)).1.1
  have hND : IsUniformlyNondegenerate T (conformalScale u l₀) (ε / 2) := by
    refine ⟨half_pos hnd.1, fun i j k htri ↦ ?_⟩
    have hθ := hnd.2 i j k htri
    have hstab := (euclidTriangle_vertexScaling_stability hl₀ htri hnd.1 hθ
      (hnd.2 j k i htri.rot) (hnd.2 k i j htri.rot') (hu i) (hu j) (hu k)).2.1
    linarith [(abs_le.mp hstab).1]
  exact ⟨hPL, hND⟩

/-- $L^\infty$-norm variant of `isUniformlyNondegenerate_conformalScale_of_le_euclidDelta0`:
whenever `IsLInfBounded u` and `linfNorm u ≤ euclidDelta0 ε`, `conformalScale u l₀` is an
`(ε / 2)`-uniformly nondegenerate PL metric on `T`. -/
theorem isUniformlyNondegenerate_conformalScale_of_linfNorm_le {V : Type*}
    {T : AbstractSimplicialComplex V} {l₀ : V → V → ℝ} (hl₀ : IsPLMetric T l₀) {ε : ℝ}
    (hnd : IsUniformlyNondegenerate T l₀ ε) {u : V → ℝ} (hu_bdd : IsLInfBounded u)
    (hnorm : linfNorm u ≤ euclidDelta0 ε) :
    IsPLMetric T (conformalScale u l₀) ∧
      IsUniformlyNondegenerate T (conformalScale u l₀) (ε / 2) :=
  isUniformlyNondegenerate_conformalScale_of_le_euclidDelta0 hl₀ hnd
    fun i ↦ (abs_le_linfNorm hu_bdd i).trans hnorm

/-- Every vertex scaling `u` satisfying `∀ i : V, |u i| ≤ euclidDelta0 ε` is star-admissible at
every vertex `i : V`. -/
theorem isStarAdmissible_of_le_euclidDelta0 {V : Type*} {T : AbstractSimplicialComplex V}
    {l₀ : V → V → ℝ} (hl₀ : IsPLMetric T l₀) {ε : ℝ} (hnd : IsUniformlyNondegenerate T l₀ ε)
    {u : V → ℝ} (hu : ∀ i : V, |u i| ≤ euclidDelta0 ε) (i : V) :
    IsStarAdmissible T l₀ i u :=
  isStarAdmissible_of_isPLMetric hl₀
    (isUniformlyNondegenerate_conformalScale_of_le_euclidDelta0 hl₀ hnd hu).1 i

end StabilityTheorems

end Papers.arxiv_2610_25745
