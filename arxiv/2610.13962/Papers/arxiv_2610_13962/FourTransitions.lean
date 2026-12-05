module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Agarwal, "A Power-Diagram Upper Bound
   for Twenty-Six Variable-Radius Disks in a Square", arXiv:2610.13962 (v1),
   https://arxiv.org/abs/2610.13962. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13962.PolygonInequality

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Four-Transition Corner Relaxation, Closed-Form Reciprocal Cost, and Penalized Bounds

This module formalizes the continuous exterior-angle analysis for the four-transition boundary
regime ($T = 4$) in `EuclideanSpace ℝ (Fin 2)`:

* **Simplex reciprocal-tangent functional $\Phi$**: `invSumTan` evaluates
  $(\sum_j \tan y_j)^{-1}$ on $[0, \pi / 2)^m$ and vanishes when some $y_j = \pi / 2$ (guarding
  Mathlib's totalized `Real.tan (π / 2) = 0`), and is concave on the capped simplex
  $\{y \in [0, \pi / 2]^m \mid \sum_j y_j = \pi\}$.
* **Corner-cell relaxation $\mathcal{Y}_m(s)$, domain $I_m$, and closed form**:
  `cornerRelaxedSet`, `cornerAngleDomain`,
  `cornerMaxRecipCost`, and `cornerTanCost` capture the
  one-parameter relaxation at a square-corner cell, its Jensen--MVT closed form across $m = 3$,
  $m = 4$, and $m \ge 5$, concavity of $q_m$ on $I_m$, and $r^2 \le \mathrm{area}(P) \, q_m(s)$.
* **Penalized supremum $H_m$ and linear envelope**: `cornerPenalizedSup` defines
  $H_m = \sup_{s \in I_m} (q_m(s) + (s - \pi) / 50)$, proves the certified bounds for $m = 3, 4, 5$
  and $m \ge 6$, deduces $H_m \le 0.2100 + 0.0106 \min(m, 6)$, and sums over four corner cells
  with $\sum_w s_w = 4\pi$ to obtain $\sum_w q_{m_w}(s_w) \le 0.84 + 0.0106 R$.

## Main declarations

* `invSumTan`, `concaveOn_invSumTan`.
* `cornerRelaxedSet`, `cornerAngleDomain`,
  `cornerRelaxedSet_nonempty_iff`.
* `cornerMaxRecipCost`, `cornerTanCost`,
  `cornerTanCost_pos_of_five_le`,
  `cornerMaxRecipCost_eq_inv_cornerTanCost_of_five_le`,
  `cornerMaxRecipCost_four_of_mem_Icc_pi`,
  `cornerMaxRecipCost_four_eq_inv_cornerTanCost_of_mem_Ioc`,
  `cornerMaxRecipCost_three_pi`,
  `cornerMaxRecipCost_three_eq_inv_cornerTanCost_of_mem_Ioc`,
  `cornerMaxRecipCost_three_le`, `concaveOn_cornerMaxRecipCost`.
* `exteriorAngle_add_mem_cornerAngleDomain`,
  `inv_sum_tan_half_exteriorAngle_le_cornerMaxRecipCost`,
  `sq_le_volume_real_hull_mul_cornerMaxRecipCost`.
* `cornerPenalizedSup`,
  `cornerMaxRecipCost_add_le_cornerPenalizedSup`,
  `cornerPenalizedSup_three_lt`, `cornerPenalizedSup_four_lt`,
  `cornerPenalizedSup_five_lt`,
  `cornerPenalizedSup_lt_of_six_le`,
  `cornerPenalizedSup_le_envelope`,
  `sum_cornerMaxRecipCost_le_of_sum_eq_four_pi`.

## Source correspondence

* `sections/proof.tex` (`\label{sec:upper-proof}`, subsection "Exactly four transitions"):
  - Simplex reciprocal-tangent functional $\Phi$ and concavity (`\label{eq:Phi-concave}`):
    `invSumTan`, `concaveOn_invSumTan`.
  - Corner relaxation $\mathcal{Y}_m(s)$, domain $I_m$, closed-form $q_m(s) = 1 / F_m(s)$
    (`\label{eq:Fms}`), concavity of $q_m$, and local polygon bridge:
    `cornerRelaxedSet`, `cornerAngleDomain`,
    `cornerRelaxedSet_nonempty_iff`, `cornerMaxRecipCost`,
    `cornerTanCost`,
    `cornerMaxRecipCost_eq_inv_cornerTanCost_of_five_le`,
    `cornerMaxRecipCost_four_of_mem_Icc_pi`,
    `cornerMaxRecipCost_four_eq_inv_cornerTanCost_of_mem_Ioc`,
    `cornerMaxRecipCost_three_pi`,
    `cornerMaxRecipCost_three_eq_inv_cornerTanCost_of_mem_Ioc`,
    `concaveOn_cornerMaxRecipCost`,
    `sq_le_volume_real_hull_mul_cornerMaxRecipCost`.
  - Penalized supremum $H_m$ (`\label{eq:Hm}`), scalar bounds (`\label{lem:H-bounds}`,
    `\label{eq:D-lower}`, `\label{eq:H-envelope}`), and sum (`\label{eq:corner-contribution}`):
    `cornerPenalizedSup`, `cornerPenalizedSup_three_lt`,
    `cornerPenalizedSup_four_lt`, `cornerPenalizedSup_five_lt`,
    `cornerPenalizedSup_lt_of_six_le`,
    `cornerPenalizedSup_le_envelope`,
    `sum_cornerMaxRecipCost_le_of_sum_eq_four_pi`.

-/

public section

namespace Papers.arxiv_2610_13962

open EuclideanGeometry Filter MeasureTheory Metric Real Set
open scoped Topology

/-! ### Private analytic and trigonometric helpers -/

section PrivateHelpers

private lemma cos_pos_of_mem_Ico {x : ℝ} (hx : x ∈ Ico 0 (Real.pi / 2)) : 0 < Real.cos x :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hx.1], hx.2⟩

private lemma hasDerivAt_tan_eq_one_add_sq {x : ℝ} (hx : x ∈ Ico 0 (Real.pi / 2)) :
    HasDerivAt Real.tan (1 + Real.tan x ^ 2) x := by
  have hcos : Real.cos x ≠ 0 := (cos_pos_of_mem_Ico hx).ne'
  have hsec : 1 / Real.cos x ^ 2 = 1 + Real.tan x ^ 2 := by
    rw [Real.tan_eq_sin_div_cos, div_pow]; field_simp [hcos]
    linarith [Real.sin_sq_add_cos_sq x]
  simpa [hsec] using Real.hasDerivAt_tan hcos

private lemma tan_nonneg_of_mem_Ico {x : ℝ} (hx : x ∈ Ico 0 (Real.pi / 2)) : 0 ≤ Real.tan x :=
  hx.1.trans (Real.le_tan hx.1 hx.2)

private lemma convexOn_tan_Ico : ConvexOn ℝ (Ico 0 (Real.pi / 2)) Real.tan := by
  have hcont : ContinuousOn Real.tan (Ico 0 (Real.pi / 2)) := fun x hx ↦
    (Real.hasDerivAt_tan (cos_pos_of_mem_Ico hx).ne').continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ Real.tan (interior (Ico 0 (Real.pi / 2))) := by
    rw [interior_Ico]; exact fun x hx ↦ (Real.hasDerivAt_tan
      (cos_pos_of_mem_Ico ⟨hx.1.le, hx.2⟩).ne').differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn (deriv Real.tan) (interior (Ico 0 (Real.pi / 2))) := by
    rw [interior_Ico]; intro a ha b hb hab
    have hca : 0 < Real.cos a := cos_pos_of_mem_Ico ⟨ha.1.le, ha.2⟩
    have hcb : 0 < Real.cos b := cos_pos_of_mem_Ico ⟨hb.1.le, hb.2⟩
    rw [(Real.hasDerivAt_tan hca.ne').deriv, (Real.hasDerivAt_tan hcb.ne').deriv]
    have hcos_le : Real.cos b ≤ Real.cos a := Real.antitoneOn_cos
      ⟨ha.1.le, by linarith [ha.2, Real.pi_pos]⟩ ⟨hb.1.le, by linarith [hb.2, Real.pi_pos]⟩ hab
    exact one_div_le_one_div_of_le (sq_pos_of_pos hcb) (pow_le_pow_left₀ hcb.le hcos_le 2)
  exact hmono.convexOn_of_deriv (convex_Ico 0 (Real.pi / 2)) hcont hdiff

private lemma card_mul_tan_mean_le_sum {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (p : ι → ℝ)
    (hp : ∀ i ∈ s, p i ∈ Ico 0 (Real.pi / 2)) :
    (s.card : ℝ) * Real.tan ((∑ i ∈ s, p i) / (s.card : ℝ)) ≤ ∑ i ∈ s, Real.tan (p i) := by
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hw_nn : ∀ i ∈ s, (0 : ℝ) ≤ (s.card : ℝ)⁻¹ := fun _ _ ↦ inv_nonneg.mpr hcard_pos.le
  have hw_sum : ∑ _i ∈ s, (s.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
  have hj := convexOn_tan_Ico.map_sum_le hw_nn hw_sum hp
  simp only [smul_eq_mul] at hj
  rwa [← Finset.mul_sum, ← Finset.mul_sum, inv_mul_eq_div, inv_mul_eq_div,
    le_div_iff₀' hcard_pos] at hj

private lemma one_add_two_mul_sub_le_tan {x : ℝ} (hx : x ∈ Ico (Real.pi / 4) (Real.pi / 2)) :
    1 + 2 * (x - Real.pi / 4) ≤ Real.tan x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hlt
  · simp [Real.tan_pi_div_four]
  · have hpi4 : Real.pi / 4 ∈ Ico 0 (Real.pi / 2) := ⟨by positivity, by linarith [Real.pi_pos]⟩
    have hd : HasDerivAt Real.tan 2 (Real.pi / 4) := by
      convert hasDerivAt_tan_eq_one_add_sq hpi4 using 1; rw [Real.tan_pi_div_four]; norm_num
    have hsl := convexOn_tan_Ico.le_slope_of_hasDerivAt hpi4 ⟨by linarith [Real.pi_pos], hx.2⟩
      hlt hd
    rw [slope_def_field, Real.tan_pi_div_four, le_div_iff₀ (sub_pos.mpr hlt)] at hsl; linarith

private lemma tan_sub_tan_le_two_mul {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ Real.pi / 4) :
    Real.tan b - Real.tan a ≤ 2 * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hcont : ContinuousOn Real.tan (Icc a b) := fun x hx ↦
      (Real.hasDerivAt_tan (cos_pos_of_mem_Ico ⟨ha.trans hx.1,
        by linarith [hx.2, Real.pi_pos]⟩).ne').continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ Real.tan (Ioo a b) := fun x hx ↦
      (Real.hasDerivAt_tan (cos_pos_of_mem_Ico ⟨ha.trans hx.1.le,
        by linarith [hx.2, Real.pi_pos]⟩).ne').differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope Real.tan hlt hcont hdiff
    have hc_mem : c ∈ Ico 0 (Real.pi / 2) := ⟨ha.trans hc.1.le, by linarith [hc.2, Real.pi_pos]⟩
    have hdc : deriv Real.tan c = 1 + Real.tan c ^ 2 := (hasDerivAt_tan_eq_one_add_sq hc_mem).deriv
    have htc_le : Real.tan c ≤ 1 := by
      rw [← Real.tan_pi_div_four]
      exact (StrictMonoOn.monotoneOn Real.strictMonoOn_tan)
        ⟨by linarith [hc_mem.1, Real.pi_pos], hc_mem.2⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (hc.2.le.trans hb)
    have hd_le : deriv Real.tan c ≤ 2 := by rw [hdc]; nlinarith [tan_nonneg_of_mem_Ico hc_mem]
    rwa [hslope, div_le_iff₀ (sub_pos.mpr hlt)] at hd_le

private lemma csSup_image_eq_of_mem_of_le {α : Type*} {S : Set α} {f : α → ℝ} {B : ℝ}
    {x₀ : α} (hx₀ : x₀ ∈ S) (hval : f x₀ = B) (hle : ∀ x ∈ S, f x ≤ B) :
    sSup (f '' S) = B := by
  refine le_antisymm (csSup_le ⟨f x₀, ⟨x₀, hx₀, rfl⟩⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hle x hx)) ?_
  rw [← hval]; exact le_csSup ⟨B, by rintro _ ⟨x, hx, rfl⟩; exact hle x hx⟩ ⟨x₀, hx₀, rfl⟩

private lemma sum_fin_split_two {m : ℕ} (hm : 2 ≤ m) (g : Fin m → ℝ) :
    ∑ j : Fin m, g j =
      g ⟨0, by omega⟩ + g ⟨1, by omega⟩ + ∑ k : Fin (m - 2), g ⟨k.val + 2, by omega⟩ := by
  let e : Fin (2 + (m - 2)) ≃ Fin m := finCongr (by omega)
  rw [← Equiv.sum_comp e g, Fin.sum_univ_add, Fin.sum_univ_two]
  refine congrArg₂ _ rfl (Finset.sum_congr rfl fun k _ ↦ congrArg g (Fin.ext ?_))
  dsimp [e]; omega

private lemma sum_fin_split_three {m : ℕ} (hm : 3 ≤ m) (g : Fin m → ℝ) :
    ∑ j : Fin m, g j =
      g ⟨0, by omega⟩ + g ⟨1, by omega⟩ + g ⟨2, by omega⟩ +
        ∑ k : Fin (m - 3), g ⟨k.val + 3, by omega⟩ := by
  let e : Fin (3 + (m - 3)) ≃ Fin m := finCongr (by omega)
  rw [← Equiv.sum_comp e g, Fin.sum_univ_add, Fin.sum_univ_three]
  refine congrArg₂ _ rfl (Finset.sum_congr rfl fun k _ ↦ congrArg g (Fin.ext ?_))
  dsimp [e]; omega

end PrivateHelpers

/-! ### Section 1: Simplex Reciprocal-Tangent Functional $\Phi$ and Concavity -/

section SimplexFunctional

/-- Reciprocal-tangent functional $\Phi(y) = (\sum_j \tan y_j)^{-1}$ on $[0, \pi / 2)^m$, extended
by $0$ outside $[0, \pi / 2)^m$ (guarding Mathlib's totalized `Real.tan (π / 2) = 0`). -/
noncomputable def invSumTan {m : ℕ} (y : Fin m → ℝ) : ℝ :=
  if ∀ j, 0 ≤ y j ∧ y j < Real.pi / 2 then (∑ j, Real.tan (y j))⁻¹ else 0

/-- Definitional unfolding of `invSumTan`. -/
lemma invSumTan_def {m : ℕ} (y : Fin m → ℝ) :
    invSumTan y = if ∀ j, 0 ≤ y j ∧ y j < Real.pi / 2 then (∑ j, Real.tan (y j))⁻¹ else 0 := by rfl

/-- On $[0, \pi / 2)^m$, `invSumTan y` equals `(∑ j, Real.tan (y j))⁻¹`. -/
lemma invSumTan_of_lt_pi_div_two {m : ℕ} {y : Fin m → ℝ} (hy : ∀ j, 0 ≤ y j ∧ y j < Real.pi / 2) :
    invSumTan y = (∑ j, Real.tan (y j))⁻¹ := by rw [invSumTan_def]; split_ifs; rfl

/-- Outside $[0, \pi / 2)^m$, `invSumTan y` vanishes. -/
lemma invSumTan_of_not_lt_pi_div_two {m : ℕ} {y : Fin m → ℝ}
    (hy : ¬ ∀ j, 0 ≤ y j ∧ y j < Real.pi / 2) : invSumTan y = 0 := by
  rw [invSumTan_def]; split_ifs; rfl

/-- `invSumTan` is everywhere nonnegative. -/
theorem invSumTan_nonneg {m : ℕ} (y : Fin m → ℝ) : 0 ≤ invSumTan y := by
  rw [invSumTan_def]; split_ifs with hy
  · exact inv_nonneg.mpr (Finset.sum_nonneg fun j _ ↦ tan_nonneg_of_mem_Ico (hy j))
  · exact le_rfl

private lemma convex_simplex_lt (m : ℕ) :
    Convex ℝ {y : Fin m → ℝ | (∀ j, 0 ≤ y j ∧ y j < Real.pi / 2) ∧ ∑ j, y j = Real.pi} := by
  intro y hy z hz a b ha hb hab
  refine ⟨fun j ↦ ⟨by dsimp; nlinarith [(hy.1 j).1, (hz.1 j).1], ?_⟩, ?_⟩
  · dsimp; rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1]; simp [(hz.1 j).2]
    · have h1 : a * (Real.pi / 2) + b * (Real.pi / 2) = Real.pi / 2 := by
        linear_combination (Real.pi / 2) * hab
      nlinarith [(hy.1 j).2, (hz.1 j).2]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hy.2, hz.2]; linear_combination Real.pi * hab

private lemma convex_simplex_le (m : ℕ) :
    Convex ℝ {y : Fin m → ℝ | (∀ j, 0 ≤ y j ∧ y j ≤ Real.pi / 2) ∧ ∑ j, y j = Real.pi} := by
  intro y hy z hz a b ha hb hab
  refine ⟨fun j ↦ ⟨by dsimp; nlinarith [(hy.1 j).1, (hz.1 j).1], ?_⟩, ?_⟩
  · dsimp
    have h1 : a * (Real.pi / 2) + b * (Real.pi / 2) = Real.pi / 2 := by
      linear_combination (Real.pi / 2) * hab
    nlinarith [ha, hb, (hy.1 j).2, (hz.1 j).2]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hy.2, hz.2]; linear_combination Real.pi * hab

private lemma concaveOn_invSumTan_open (m : ℕ) :
    ConcaveOn ℝ {y : Fin m → ℝ | (∀ j, 0 ≤ y j ∧ y j < Real.pi / 2) ∧ ∑ j, y j = Real.pi}
      invSumTan := by
  set S₀ : Set (Fin m → ℝ) :=
    {y : Fin m → ℝ | (∀ j, 0 ≤ y j ∧ y j < Real.pi / 2) ∧ ∑ j, y j = Real.pi}
  have hconv : Convex ℝ S₀ := convex_simplex_lt m
  refine ⟨hconv, fun y hy z hz a b ha hb hab ↦ ?_⟩
  let v : Fin m → ℝ := z - y
  have hv_sum : ∑ j : Fin m, v j = 0 := by simp [v, Finset.sum_sub_distrib, hy.2, hz.2]
  have hseg_mem : ∀ t ∈ Icc (0 : ℝ) 1, y + t • v ∈ S₀ := fun t ht ↦ by
    have heq : y + t • v = (1 - t) • y + t • z := by ext j; simp [v]; ring
    rw [heq]; exact hconv hy hz (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  let D : ℝ → ℝ := fun t ↦ ∑ j : Fin m, Real.tan (y j + t * v j)
  let D1 : ℝ → ℝ := fun t ↦ ∑ j : Fin m, Real.tan (y j + t * v j) ^ 2 * v j
  let D2 : ℝ → ℝ := fun t ↦
    2 * ∑ j : Fin m, Real.tan (y j + t * v j) * (1 + Real.tan (y j + t * v j) ^ 2) * v j ^ 2
  have hD_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < D t := fun t ht ↦ by
    have hmem := hseg_mem t ht
    exact Real.pi_pos.trans_le <| hmem.2 ▸
      Finset.sum_le_sum fun j _ ↦ Real.le_tan (hmem.1 j).1 (hmem.1 j).2
  have hlin : ∀ (t : ℝ) (j : Fin m), HasDerivAt (fun s : ℝ ↦ y j + s * v j) (v j) t :=
    fun t j ↦ by simpa using ((hasDerivAt_id t).mul_const (v j)).const_add (y j)
  have htan_lin : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j : Fin m,
      HasDerivAt (fun s ↦ Real.tan (y j + s * v j))
        ((1 + Real.tan (y j + t * v j) ^ 2) * v j) t := fun t ht j ↦
    HasDerivAt.comp (h₂ := Real.tan) (h := fun s ↦ y j + s * v j) t
      (hasDerivAt_tan_eq_one_add_sq (hseg_mem t ht |>.1 j)) (hlin t j)
  have hD_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt D (D1 t) t := fun t ht ↦ by
    have hd : HasDerivAt D (∑ j : Fin m, (1 + Real.tan (y j + t * v j) ^ 2) * v j) t :=
      HasDerivAt.fun_sum fun j _ ↦ htan_lin t ht j
    have hsimp : (∑ j : Fin m, (1 + Real.tan (y j + t * v j) ^ 2) * v j) = D1 t := by
      simp only [D1, add_mul, one_mul, Finset.sum_add_distrib, hv_sum, zero_add]
    rwa [hsimp] at hd
  have hD1_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt D1 (D2 t) t := fun t ht ↦ by
    have hd : HasDerivAt D1 (∑ j : Fin m,
        (2 * Real.tan (y j + t * v j) ^ 1 *
          ((1 + Real.tan (y j + t * v j) ^ 2) * v j)) * v j) t :=
      HasDerivAt.fun_sum fun j _ ↦ (HasDerivAt.fun_pow (htan_lin t ht j) 2).mul_const (v j)
    have hsimp : (∑ j : Fin m, (2 * Real.tan (y j + t * v j) ^ 1 *
        ((1 + Real.tan (y j + t * v j) ^ 2) * v j)) * v j) = D2 t := by
      dsimp [D2]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rwa [hsimp] at hd
  let f : ℝ → ℝ := fun t ↦ (D t)⁻¹
  let f1 : ℝ → ℝ := fun t ↦ -D1 t / D t ^ 2
  let f2 : ℝ → ℝ := fun t ↦ (2 * D1 t ^ 2 - D t * D2 t) / D t ^ 3
  have hf_cont : ContinuousOn f (Icc 0 1) := fun t ht ↦
    ((hD_deriv t ht).continuousAt.inv₀ (hD_pos t ht).ne').continuousWithinAt
  have hf_d1 : ∀ t ∈ interior (Icc (0 : ℝ) 1), HasDerivWithinAt f (f1 t)
      (interior (Icc 0 1)) t := fun t ht ↦
    (HasDerivAt.fun_inv (hD_deriv t (interior_subset ht))
      (hD_pos t (interior_subset ht)).ne').hasDerivWithinAt
  have hf_d2 : ∀ t ∈ interior (Icc (0 : ℝ) 1), HasDerivWithinAt f1 (f2 t)
      (interior (Icc 0 1)) t := fun t ht ↦ by
    have ht' := interior_subset ht
    have hDp : 0 < D t := hD_pos t ht'
    have hq : HasDerivAt f1
        ((-D2 t * D t ^ 2 - -D1 t * (2 * D t ^ 1 * D1 t)) / (D t ^ 2) ^ 2) t :=
      (hD1_deriv t ht').neg.div (HasDerivAt.fun_pow (hD_deriv t ht') 2) (pow_ne_zero 2 hDp.ne')
    have heq : (-D2 t * D t ^ 2 - -D1 t * (2 * D t ^ 1 * D1 t)) / (D t ^ 2) ^ 2 = f2 t := by
      dsimp [f2]; field_simp [hDp.ne']; ring
    rw [heq] at hq; exact hq.hasDerivWithinAt
  have hf2_nonpos : ∀ t ∈ interior (Icc (0 : ℝ) 1), f2 t ≤ 0 := fun t ht ↦ by
    have ht' := interior_subset ht
    have hmem := hseg_mem t ht'
    have hDp : 0 < D t := hD_pos t ht'
    let u : Fin m → ℝ := fun j ↦ Real.tan (y j + t * v j)
    have hu_nn : ∀ j, 0 ≤ u j := fun j ↦ tan_nonneg_of_mem_Ico (hmem.1 j)
    let A : Fin m → ℝ := fun j ↦ Real.sqrt (u j) * Real.sqrt (1 + u j ^ 2) * v j
    let B : Fin m → ℝ := fun j ↦ u j * Real.sqrt (u j) / Real.sqrt (1 + u j ^ 2)
    have hAB : ∀ j, A j * B j = u j ^ 2 * v j := fun j ↦ by
      have hs1 : 0 < Real.sqrt (1 + u j ^ 2) := Real.sqrt_pos.mpr (by positivity)
      dsimp [A, B]; field_simp [hs1.ne']; linear_combination u j * v j * Real.sq_sqrt (hu_nn j)
    have hA2 : ∀ j, A j ^ 2 = u j * (1 + u j ^ 2) * v j ^ 2 := fun j ↦ by
      dsimp [A]; rw [mul_pow, mul_pow, Real.sq_sqrt (hu_nn j), Real.sq_sqrt (by positivity)]
    have hB2_le : ∀ j, B j ^ 2 ≤ u j := fun j ↦ by
      dsimp [B]; rw [div_pow, mul_pow, Real.sq_sqrt (hu_nn j), Real.sq_sqrt (by positivity),
        div_le_iff₀ (by positivity)]
      nlinarith [hu_nn j, sq_nonneg (u j)]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ A B
    simp_rw [hAB, hA2] at hcs
    have h1 : D1 t ^ 2 ≤ (∑ j : Fin m, u j * (1 + u j ^ 2) * v j ^ 2) * D t :=
      hcs.trans <| mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hB2_le j)
        (Finset.sum_nonneg fun j _ ↦ by have := hu_nn j; positivity)
    dsimp [D2, u] at h1 ⊢
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hf_conc : ConcaveOn ℝ (Icc 0 1) f :=
    concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 1) hf_cont hf_d1 hf_d2 hf2_nonpos
  have hineq := hf_conc.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    ha hb hab
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hineq
  have hf0 : f 0 = invSumTan y := by rw [invSumTan_of_lt_pi_div_two hy.1]; simp [f, D]
  have hf1 : f 1 = invSumTan z := by rw [invSumTan_of_lt_pi_div_two hz.1]; simp [f, D, v]
  have hfb : f b = invSumTan (a • y + b • z) := by
    have hcomb : a • y + b • z = y + b • v := by
      have ha_eq : a = 1 - b := by linarith
      ext j; simp [ha_eq, v]; ring
    rw [hcomb, invSumTan_of_lt_pi_div_two (hseg_mem b ⟨hb, by linarith⟩).1]; simp [f, D]
  rwa [hf0, hf1, hfb] at hineq

/-- **Concavity of the reciprocal-tangent functional $\Phi$**:
`invSumTan` is concave on $\{y \in [0, \pi / 2]^m \mid \sum_{j = 1}^m y_j = \pi\}$. -/
theorem concaveOn_invSumTan (m : ℕ) :
    ConcaveOn ℝ
      {y : Fin m → ℝ | (∀ j, 0 ≤ y j ∧ y j ≤ Real.pi / 2) ∧ ∑ j, y j = Real.pi}
      invSumTan := by
  set S : Set (Fin m → ℝ) :=
    {y : Fin m → ℝ | (∀ j, 0 ≤ y j ∧ y j ≤ Real.pi / 2) ∧ ∑ j, y j = Real.pi}
  have hconv : Convex ℝ S := convex_simplex_le m
  rcases lt_or_ge m 3 with hm_lt | hm3
  · refine ⟨hconv, fun y hy z hz a b ha hb hab ↦ ?_⟩
    interval_cases m
    · have := hy.2; simp at this; linarith [Real.pi_pos]
    · have h0 := (hy.1 0).2; have hs := hy.2; simp at hs; linarith [Real.pi_pos]
    · have hyz : y = z := by
        have hy0 := (hy.1 0).2; have hy1 := (hy.1 1).2; have hys := hy.2
        have hz0 := (hz.1 0).2; have hz1 := (hz.1 1).2; have hzs := hz.2
        rw [Fin.sum_univ_two] at hys hzs; ext j; fin_cases j <;> dsimp <;> linarith
      subst hyz; simp_rw [← add_smul, hab, one_smul]; exact le_rfl
  · set S₀ : Set (Fin m → ℝ) :=
      {y : Fin m → ℝ | (∀ j, 0 ≤ y j ∧ y j < Real.pi / 2) ∧ ∑ j, y j = Real.pi}
    have hopen := concaveOn_invSumTan_open m
    let c : Fin m → ℝ := fun _ ↦ Real.pi / (m : ℝ)
    have hc_mem : c ∈ S₀ := by
      have hm_gt : (2 : ℝ) < (m : ℝ) := by exact_mod_cast (show 2 < m by omega)
      refine ⟨fun _ ↦ ⟨by positivity, ?_⟩, ?_⟩
      · dsimp [c]; rw [div_lt_div_iff₀ (by positivity) two_pos]; nlinarith [Real.pi_pos]
      · simp [c, mul_div_cancel₀ _ (by positivity : (m : ℝ) ≠ 0)]
    have hmixed : ∀ {y z : Fin m → ℝ} {a b : ℝ}, y ∈ S₀ → z ∈ S → ¬ (∀ j, 0 ≤ z j ∧
        z j < Real.pi / 2) → 0 < a → 0 < b → a + b = 1 →
        a * invSumTan y + b * invSumTan z ≤ invSumTan (a • y + b • z) := by
      intro y z a b hy hz hnz ha hb hab
      rw [invSumTan_of_not_lt_pi_div_two hnz, mul_zero, add_zero]
      set w := a • y + b • z
      have hy_S : y ∈ S := ⟨fun k ↦ ⟨(hy.1 k).1, (hy.1 k).2.le⟩, hy.2⟩
      have hw_mem : w ∈ S₀ := by
        refine ⟨fun j ↦ ⟨((hconv hy_S hz ha.le hb.le hab).1 j).1, ?_⟩,
          (hconv hy_S hz ha.le hb.le hab).2⟩
        dsimp [w]
        have h1 : a * (Real.pi / 2) + b * (Real.pi / 2) = Real.pi / 2 := by
          linear_combination (Real.pi / 2) * hab
        nlinarith [(hy.1 j).2, (hz.1 j).2]
      rw [invSumTan_of_lt_pi_div_two hw_mem.1]
      let g : ℝ → ℝ := fun ε ↦
        (∑ j : Fin m, Real.tan ((a • y + b • ((1 - ε) • z + ε • c)) j))⁻¹
      have hg0 : g 0 = (∑ j : Fin m, Real.tan (w j))⁻¹ := by dsimp [g, w]; simp
      have hsum_pos : 0 < ∑ j : Fin m, Real.tan (w j) :=
        Real.pi_pos.trans_le <| hw_mem.2 ▸
          Finset.sum_le_sum fun j _ ↦ Real.le_tan (hw_mem.1 j).1 (hw_mem.1 j).2
      have hcont_at : ContinuousAt g 0 := by
        have hsum_deriv : HasDerivAt (fun ε : ℝ ↦
            ∑ j : Fin m, Real.tan ((a • y + b • ((1 - ε) • z + ε • c)) j))
            (∑ j : Fin m, (1 + Real.tan (w j) ^ 2) * (b * (c j - z j))) 0 := by
          refine HasDerivAt.fun_sum fun j _ ↦ ?_
          have hlin : HasDerivAt (fun ε : ℝ ↦
              (a • y + b • ((1 - ε) • z + ε • c)) j) (b * (c j - z j)) 0 := by
            have h1 : HasDerivAt (fun ε : ℝ ↦ a * y j + b * ((1 - ε) * z j + ε * c j))
                (0 + b * ((0 - 1) * z j + 1 * c j)) 0 :=
              (hasDerivAt_const (0 : ℝ) (a * y j)).add <|
                (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)).mul_const (z j) |>.add
                  ((hasDerivAt_id 0).mul_const (c j))).const_mul b
            convert h1 using 1; ring
          have hval0 : (a • y + b • ((1 - (0 : ℝ)) • z + (0 : ℝ) • c)) j = w j := by
            dsimp [w]; simp
          have ht := hasDerivAt_tan_eq_one_add_sq (hw_mem.1 j)
          rw [← hval0] at ht; have hc' := ht.comp 0 hlin; rwa [hval0] at hc'
        have hsum0 : (∑ j : Fin m, Real.tan ((a • y + b • ((1 - (0 : ℝ)) • z + (0 : ℝ) • c)) j)) =
            ∑ j : Fin m, Real.tan (w j) := by dsimp [w]; simp
        exact hsum_deriv.continuousAt.inv₀ (by rw [hsum0]; exact hsum_pos.ne')
      have htend : Tendsto g (𝓝[>] 0) (𝓝 (∑ j : Fin m, Real.tan (w j))⁻¹) := by
        rw [← hg0]; exact hcont_at.tendsto.mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), a * invSumTan y ≤ g ε := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
        let zε := (1 - ε) • z + ε • c
        have hzε : zε ∈ S₀ := by
          refine ⟨fun j ↦ ⟨by dsimp [zε]; nlinarith [(hz.1 j).1, (hc_mem.1 j).1, hε.1, hε.2], ?_⟩,
            ?_⟩
          · dsimp [zε]
            calc (1 - ε) * z j + ε * c j < (1 - ε) * (Real.pi / 2) + ε * (Real.pi / 2) := by
                  nlinarith [(hz.1 j).2, (hc_mem.1 j).2, hε.1, hε.2]
              _ = Real.pi / 2 := by ring
          · simp only [zε, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
              ← Finset.mul_sum, hz.2, hc_mem.2]; ring
        have hwε : a • y + b • zε ∈ S₀ := hopen.1 hy hzε ha.le hb.le hab
        have hconc := hopen.2 hy hzε ha.le hb.le hab
        simp only [smul_eq_mul] at hconc
        rw [invSumTan_of_lt_pi_div_two hwε.1] at hconc
        linarith [mul_nonneg hb.le (invSumTan_nonneg zε)]
      exact ge_of_tendsto htend hev
    refine ⟨hconv, fun y hy z hz a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_mul, zero_smul, zero_add] at hab ⊢; rw [hab, one_mul, one_smul]
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · simp only [zero_mul, zero_smul, add_zero] at hab ⊢; rw [hab, one_mul, one_smul]
      · by_cases hpy : ∀ j, 0 ≤ y j ∧ y j < Real.pi / 2
        · by_cases hpz : ∀ j, 0 ≤ z j ∧ z j < Real.pi / 2
          · exact hopen.2 ⟨hpy, hy.2⟩ ⟨hpz, hz.2⟩ ha hb hab
          · exact hmixed ⟨hpy, hy.2⟩ hz hpz ha_pos hb_pos hab
        · by_cases hpz : ∀ j, 0 ≤ z j ∧ z j < Real.pi / 2
          · rw [add_comm (a * _), add_comm (a • y)]
            exact hmixed ⟨hpz, hz.2⟩ hy hpy hb_pos ha_pos (by linarith)
          · rw [invSumTan_of_not_lt_pi_div_two hpy, invSumTan_of_not_lt_pi_div_two hpz]
            linarith [invSumTan_nonneg (a • y + b • z)]

end SimplexFunctional

/-! ### Section 2: Corner Relaxation $\mathcal{Y}_m(s)$, Domain $I_m$, and Closed Form -/

section CornerRelaxationAndClosedForm

/-- Relaxed half-exterior-angle constraint set $\mathcal{Y}_m(s)$ for an $m$-sided square-corner
cell with transition exterior-angle sum $s$ (empty for $m < 3$). -/
noncomputable def cornerRelaxedSet (m : ℕ) (s : ℝ) : Set (Fin m → ℝ) :=
  if h : 3 ≤ m then
    {y : Fin m → ℝ | (∀ j, 0 ≤ y j ∧ y j ≤ Real.pi / 2) ∧ ∑ j, y j = Real.pi ∧
      y ⟨0, by omega⟩ + y ⟨1, by omega⟩ = s / 2 ∧ Real.pi / 4 ≤ y ⟨2, by omega⟩}
  else ∅

/-- Definitional unfolding of `cornerRelaxedSet`. -/
lemma cornerRelaxedSet_def (m : ℕ) (s : ℝ) :
    cornerRelaxedSet m s = if h : 3 ≤ m then
      {y : Fin m → ℝ | (∀ j, 0 ≤ y j ∧ y j ≤ Real.pi / 2) ∧ ∑ j, y j = Real.pi ∧
        y ⟨0, by omega⟩ + y ⟨1, by omega⟩ = s / 2 ∧ Real.pi / 4 ≤ y ⟨2, by omega⟩} else ∅ := by rfl

/-- Membership characterization for `cornerRelaxedSet` when $3 \le m$. -/
lemma mem_cornerRelaxedSet_iff_of_three_le {m : ℕ} (hm : 3 ≤ m) {s : ℝ} {y : Fin m → ℝ} :
    y ∈ cornerRelaxedSet m s ↔ (∀ j, 0 ≤ y j ∧ y j ≤ Real.pi / 2) ∧ ∑ j, y j = Real.pi ∧
      y ⟨0, by omega⟩ + y ⟨1, by omega⟩ = s / 2 ∧ Real.pi / 4 ≤ y ⟨2, by omega⟩ := by
  rw [cornerRelaxedSet_def]; split_ifs; rfl

/-- Domain $I_m = \{s \in \mathbb{R} \mid \mathcal{Y}_m(s) \ne \varnothing\}$: $[\pi, 3\pi / 2]$
for $m = 3$, $[0, 3\pi / 2]$ for $m \ge 4$, and $\varnothing$ for $m < 3$. -/
noncomputable def cornerAngleDomain (m : ℕ) : Set ℝ :=
  if m = 3 then Icc Real.pi (3 * Real.pi / 2) else if 4 ≤ m then Icc 0 (3 * Real.pi / 2) else ∅

/-- Definitional unfolding of `cornerAngleDomain`. -/
lemma cornerAngleDomain_def (m : ℕ) :
    cornerAngleDomain m = if m = 3 then Icc Real.pi (3 * Real.pi / 2)
      else if 4 ≤ m then Icc 0 (3 * Real.pi / 2) else ∅ := by rfl

@[simp, grind =]
lemma cornerAngleDomain_three : cornerAngleDomain 3 = Icc Real.pi (3 * Real.pi / 2) := by
  rw [cornerAngleDomain_def]; simp

lemma cornerAngleDomain_of_four_le {m : ℕ} (hm : 4 ≤ m) :
    cornerAngleDomain m = Icc 0 (3 * Real.pi / 2) := by
  rw [cornerAngleDomain_def]; split_ifs <;> first | rfl | omega

/-- `cornerAngleDomain m` is convex for every $m \in \mathbb{N}$. -/
theorem convex_cornerAngleDomain (m : ℕ) : Convex ℝ (cornerAngleDomain m) := by
  rw [cornerAngleDomain_def]; split_ifs <;> first | exact convex_Icc _ _ | exact convex_empty

/-- For $m \ge 3$, $\pi \in I_m$, so `cornerAngleDomain m` is nonempty. -/
theorem pi_mem_cornerAngleDomain {m : ℕ} (hm : 3 ≤ m) : Real.pi ∈ cornerAngleDomain m := by
  rcases eq_or_lt_of_le hm with rfl | hm4
  · rw [cornerAngleDomain_three]; exact ⟨le_rfl, by linarith [Real.pi_pos]⟩
  · rw [cornerAngleDomain_of_four_le hm4]; exact ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩

private noncomputable def cornerWitness {m : ℕ} (_hm : 3 ≤ m) (s : ℝ) : Fin m → ℝ :=
  if s ≤ (6 - (m : ℝ)) * Real.pi / 2 then
    fun j ↦ if j.val < 2 then s / 4 else (2 * Real.pi - s) / (2 * ((m : ℝ) - 2))
  else
    fun j ↦ if j.val < 2 then s / 4 else if j.val = 2 then Real.pi / 4
      else (3 * Real.pi / 2 - s) / (2 * ((m : ℝ) - 3))

private lemma cornerWitness_mem {m : ℕ} (hm : 3 ≤ m) {s : ℝ} (hs : s ∈ cornerAngleDomain m) :
    cornerWitness hm s ∈ cornerRelaxedSet m s := by
  have hs_bounds : 0 ≤ s ∧ s ≤ 3 * Real.pi / 2 ∧ (m = 3 → Real.pi ≤ s) := by
    rcases eq_or_lt_of_le hm with rfl | hm4
    · rw [cornerAngleDomain_three] at hs
      exact ⟨by linarith [Real.pi_pos, hs.1], hs.2, fun _ ↦ hs.1⟩
    · rw [cornerAngleDomain_of_four_le hm4] at hs; exact ⟨hs.1, hs.2, fun _ ↦ by omega⟩
  rw [mem_cornerRelaxedSet_iff_of_three_le hm]; unfold cornerWitness
  split_ifs with hbranch
  · have hm2_pos : (0 : ℝ) < (m : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm; linarith
    set v := (2 * Real.pi - s) / (2 * ((m : ℝ) - 2))
    have hv_ge : Real.pi / 4 ≤ v := by dsimp [v]; rw [le_div_iff₀ (by positivity)]; linarith
    have hv_le : v ≤ Real.pi / 2 := by
      dsimp [v]; rw [div_le_iff₀ (by positivity)]
      rcases eq_or_lt_of_le hm with rfl | hm4
      · norm_num; linarith [hs_bounds.2.2 rfl]
      · have : (4 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm4; nlinarith [Real.pi_pos, hs_bounds.1]
    refine ⟨fun j ↦ ?_, ?_, ?_, ?_⟩
    · dsimp; split_ifs
      · exact ⟨by linarith [hs_bounds.1], by linarith [hs_bounds.2.1, Real.pi_pos]⟩
      · exact ⟨by linarith [Real.pi_pos], hv_le⟩
    · rw [sum_fin_split_two (by omega)]
      simp only [show (0 : ℕ) < 2 by omega, show (1 : ℕ) < 2 by omega, ↓reduceIte,
        show ∀ k : Fin (m - 2), ¬ (k.val + 2 < 2) by omega, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul, Nat.cast_sub (show 2 ≤ m by omega), Nat.cast_ofNat]
      dsimp [v]; field_simp [hm2_pos.ne']; ring
    · change (if (0 : ℕ) < 2 then s / 4 else v) + (if (1 : ℕ) < 2 then s / 4 else v) = s / 2
      simp only [show (0 : ℕ) < 2 by omega, show (1 : ℕ) < 2 by omega, ↓reduceIte]; ring
    · change Real.pi / 4 ≤ if (2 : ℕ) < 2 then s / 4 else v
      simp only [show ¬ ((2 : ℕ) < 2) by omega, ↓reduceIte]; exact hv_ge
  · push Not at hbranch
    have hm4 : 4 ≤ m := by
      by_contra hlt; have hm3 : m = 3 := by omega
      subst hm3; norm_num at hbranch; linarith [hs_bounds.2.1]
    have hm3_pos : (0 : ℝ) < (m : ℝ) - 3 := by
      have : (4 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm4; linarith
    set u := (3 * Real.pi / 2 - s) / (2 * ((m : ℝ) - 3))
    have hu_nn : 0 ≤ u := div_nonneg (by linarith [hs_bounds.2.1]) (by positivity)
    have hu_lt : u < Real.pi / 4 := by dsimp [u]; rw [div_lt_iff₀ (by positivity)]; linarith
    refine ⟨fun j ↦ ?_, ?_, ?_, ?_⟩
    · dsimp; split_ifs
      · exact ⟨by linarith [hs_bounds.1], by linarith [hs_bounds.2.1, Real.pi_pos]⟩
      · exact ⟨by positivity, by linarith [Real.pi_pos]⟩
      · exact ⟨hu_nn, by linarith [Real.pi_pos]⟩
    · rw [sum_fin_split_three hm]
      simp only [show (0 : ℕ) < 2 by omega, show (1 : ℕ) < 2 by omega, ↓reduceIte,
        show ¬ (2 < 2) by omega, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        show ∀ k : Fin (m - 3), ¬ (k.val + 3 < 2) by omega,
        show ∀ k : Fin (m - 3), ¬ (k.val + 3 = 2) by omega,
        Nat.cast_sub (show 3 ≤ m by omega), Nat.cast_ofNat]
      dsimp [u]; field_simp [hm3_pos.ne']; ring
    · change (if (0 : ℕ) < 2 then s / 4 else if (0 : ℕ) = 2 then Real.pi / 4 else u) +
          (if (1 : ℕ) < 2 then s / 4 else if (1 : ℕ) = 2 then Real.pi / 4 else u) = s / 2
      simp only [show (0 : ℕ) < 2 by omega, show (1 : ℕ) < 2 by omega, ↓reduceIte]; ring
    · change Real.pi / 4 ≤ if (2 : ℕ) < 2 then s / 4 else if (2 : ℕ) = 2 then Real.pi / 4 else u
      simp

/-- **Feasible domain characterization**: for $m \ge 3$, $\mathcal{Y}_m(s)$ is nonempty iff
$s \in I_m$. -/
theorem cornerRelaxedSet_nonempty_iff {m : ℕ} (hm : 3 ≤ m) {s : ℝ} :
    (cornerRelaxedSet m s).Nonempty ↔ s ∈ cornerAngleDomain m := by
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hs ↦ ⟨cornerWitness hm s, cornerWitness_mem hm hs⟩⟩
  rw [mem_cornerRelaxedSet_iff_of_three_le hm] at hy
  obtain ⟨hbnd, hsum, h01, h2⟩ := hy
  have hs0 : 0 ≤ s := by linarith [(hbnd ⟨0, by omega⟩).1, (hbnd ⟨1, by omega⟩).1]
  have hsplit := sum_fin_split_three hm y
  have hrem_nn : 0 ≤ ∑ k : Fin (m - 3), y ⟨k.val + 3, by omega⟩ :=
    Finset.sum_nonneg fun k _ ↦ (hbnd _).1
  have hs_hi : s ≤ 3 * Real.pi / 2 := by linarith
  rcases eq_or_lt_of_le hm with rfl | hm4
  · rw [cornerAngleDomain_three]
    have hrem0 : ∑ k : Fin (3 - 3), y ⟨k.val + 3, by omega⟩ = 0 := by simp
    rw [hrem0, add_zero] at hsplit; exact ⟨by linarith [(hbnd ⟨2, by omega⟩).2], hs_hi⟩
  · rw [cornerAngleDomain_of_four_le hm4]; exact ⟨hs0, hs_hi⟩

/-- Maximum reciprocal-tangent cost $q_m(s) = \sup_{y \in \mathcal{Y}_m(s)} \Phi(y)$. -/
noncomputable def cornerMaxRecipCost (m : ℕ) (s : ℝ) : ℝ := sSup (invSumTan '' cornerRelaxedSet m s)

/-- Definitional unfolding of `cornerMaxRecipCost`. -/
lemma cornerMaxRecipCost_def (m : ℕ) (s : ℝ) :
    cornerMaxRecipCost m s = sSup (invSumTan '' cornerRelaxedSet m s) := by rfl

private lemma invSumTan_le_pi_inv_of_mem {m : ℕ} {s : ℝ} {y : Fin m → ℝ}
    (hy : y ∈ cornerRelaxedSet m s) :
    invSumTan y ≤ Real.pi⁻¹ := by
  rw [cornerRelaxedSet_def] at hy; split_ifs at hy with hm
  · by_cases hlt : ∀ j, 0 ≤ y j ∧ y j < Real.pi / 2
    · rw [invSumTan_of_lt_pi_div_two hlt]
      exact inv_anti₀ Real.pi_pos <| hy.2.1 ▸
        Finset.sum_le_sum fun j _ ↦ Real.le_tan (hlt j).1 (hlt j).2
    · rw [invSumTan_of_not_lt_pi_div_two hlt]; positivity
  · exact hy.elim

/-- The image `invSumTan '' cornerRelaxedSet m s` is bounded above for all $m$ and $s$. -/
theorem bddAbove_image_invSumTan_cornerRelaxedSet (m : ℕ) (s : ℝ) :
    BddAbove (invSumTan '' cornerRelaxedSet m s) :=
  ⟨Real.pi⁻¹, by rintro _ ⟨y, hy, rfl⟩; exact invSumTan_le_pi_inv_of_mem hy⟩

/-- Every $y \in \mathcal{Y}_m(s)$ satisfies `invSumTan y ≤ cornerMaxRecipCost m s`. -/
theorem invSumTan_le_cornerMaxRecipCost {m : ℕ} {s : ℝ} {y : Fin m → ℝ}
    (hy : y ∈ cornerRelaxedSet m s) :
    invSumTan y ≤ cornerMaxRecipCost m s :=
  le_csSup (bddAbove_image_invSumTan_cornerRelaxedSet m s) ⟨y, hy, rfl⟩

/-- `cornerMaxRecipCost m s` is nonnegative for all $m$ and $s$. -/
theorem cornerMaxRecipCost_nonneg (m : ℕ) (s : ℝ) : 0 ≤ cornerMaxRecipCost m s := by
  by_cases hne : (cornerRelaxedSet m s).Nonempty
  · obtain ⟨y, hy⟩ := hne
    exact (invSumTan_nonneg y).trans (invSumTan_le_cornerMaxRecipCost hy)
  · rw [cornerMaxRecipCost_def, Set.not_nonempty_iff_eq_empty.mp hne]; simp

/-- Closed-form tangent cost $F_m(s)$ minimizing $\sum_j \tan y_j$ over
$\mathcal{Y}_m(s)$. -/
noncomputable def cornerTanCost (m : ℕ) (s : ℝ) : ℝ :=
  if s ≤ (6 - (m : ℝ)) * Real.pi / 2 then
    2 * Real.tan (s / 4) + ((m : ℝ) - 2) * Real.tan ((2 * Real.pi - s) / (2 * ((m : ℝ) - 2)))
  else 1 + 2 * Real.tan (s / 4) +
    ((m : ℝ) - 3) * Real.tan ((3 * Real.pi / 2 - s) / (2 * ((m : ℝ) - 3)))

/-- Definitional unfolding of `cornerTanCost`. -/
lemma cornerTanCost_def (m : ℕ) (s : ℝ) :
    cornerTanCost m s = if s ≤ (6 - (m : ℝ)) * Real.pi / 2 then
      2 * Real.tan (s / 4) + ((m : ℝ) - 2) * Real.tan ((2 * Real.pi - s) / (2 * ((m : ℝ) - 2)))
    else 1 + 2 * Real.tan (s / 4) +
      ((m : ℝ) - 3) * Real.tan ((3 * Real.pi / 2 - s) / (2 * ((m : ℝ) - 3))) := by rfl

private lemma cornerTanCost_le_sum_tan {m : ℕ} (hm : 3 ≤ m) {s : ℝ} {y : Fin m → ℝ}
    (hy : y ∈ cornerRelaxedSet m s) (hlt : ∀ j, 0 ≤ y j ∧ y j < Real.pi / 2) :
    cornerTanCost m s ≤ ∑ j : Fin m, Real.tan (y j) := by
  rw [mem_cornerRelaxedSet_iff_of_three_le hm] at hy
  obtain ⟨_, hsum, h01, h2⟩ := hy
  have h01_tan :
      2 * Real.tan (s / 4) ≤ Real.tan (y ⟨0, by omega⟩) + Real.tan (y ⟨1, by omega⟩) := by
    let p : Fin 2 → ℝ := ![y ⟨0, by omega⟩, y ⟨1, by omega⟩]
    have hj := card_mul_tan_mean_le_sum Finset.univ Finset.univ_nonempty p
      (fun i _ ↦ by fin_cases i <;> exact hlt _)
    rw [Finset.card_fin, Nat.cast_ofNat, Fin.sum_univ_two, Fin.sum_univ_two] at hj
    dsimp [p] at hj; rwa [h01, show s / 2 / 2 = s / 4 by ring] at hj
  rw [cornerTanCost_def]; split_ifs with hbranch
  · rw [sum_fin_split_two (by omega)]
    have hsum_val := sum_fin_split_two (by omega) y
    have hrem_sum : ∑ k : Fin (m - 2), y ⟨k.val + 2, by omega⟩ = (2 * Real.pi - s) / 2 := by
      linarith
    have hne : (Finset.univ : Finset (Fin (m - 2))).Nonempty := by
      have : Nonempty (Fin (m - 2)) := Fin.pos_iff_nonempty.mp (by omega)
      exact Finset.univ_nonempty
    have hj := card_mul_tan_mean_le_sum Finset.univ hne
      (fun k : Fin (m - 2) ↦ y ⟨k.val + 2, by omega⟩) (fun k _ ↦ hlt _)
    rw [Finset.card_fin, Nat.cast_sub (show 2 ≤ m by omega), Nat.cast_ofNat, hrem_sum,
      div_div] at hj; linarith
  · push Not at hbranch
    have hm4 : 4 ≤ m := by
      by_contra hc; have hm3 : m = 3 := by omega
      subst hm3; have hsplit := sum_fin_split_three le_rfl y
      have hrem0 : ∑ k : Fin (3 - 3), y ⟨k.val + 3, by omega⟩ = 0 := by simp
      rw [hrem0, add_zero] at hsplit; norm_num at hbranch; linarith
    have hm3_pos : (0 : ℝ) < (m : ℝ) - 3 := by
      have : (4 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm4; linarith
    rw [sum_fin_split_three hm]
    have hsum_val := sum_fin_split_three hm y
    set E := y ⟨2, by omega⟩ - Real.pi / 4
    have hE_nn : 0 ≤ E := sub_nonneg.mpr h2
    have htan2 : 1 + 2 * E ≤ Real.tan (y ⟨2, by omega⟩) :=
      one_add_two_mul_sub_le_tan ⟨h2, (hlt ⟨2, by omega⟩).2⟩
    have hrem_sum : ∑ k : Fin (m - 3), y ⟨k.val + 3, by omega⟩ =
        (3 * Real.pi / 2 - s) / 2 - E := by dsimp [E]; linarith
    have hrem_nn : 0 ≤ (3 * Real.pi / 2 - s) / 2 - E := by
      rw [← hrem_sum]; exact Finset.sum_nonneg fun k _ ↦ (hlt _).1
    have hne : (Finset.univ : Finset (Fin (m - 3))).Nonempty := by
      have : Nonempty (Fin (m - 3)) := Fin.pos_iff_nonempty.mp (by omega)
      exact Finset.univ_nonempty
    have hj := card_mul_tan_mean_le_sum Finset.univ hne
      (fun k : Fin (m - 3) ↦ y ⟨k.val + 3, by omega⟩) (fun k _ ↦ hlt _)
    rw [Finset.card_fin, Nat.cast_sub hm, Nat.cast_ofNat, hrem_sum] at hj
    set u := (3 * Real.pi / 2 - s) / (2 * ((m : ℝ) - 3))
    set u' := ((3 * Real.pi / 2 - s) / 2 - E) / ((m : ℝ) - 3)
    have hu'_eq : u - u' = E / ((m : ℝ) - 3) := by dsimp [u, u']; field_simp [hm3_pos.ne']; ring
    have hu_lt_pi4 : u < Real.pi / 4 := by dsimp [u]; rw [div_lt_iff₀ (by positivity)]; linarith
    have hmvt := tan_sub_tan_le_two_mul (div_nonneg hrem_nn hm3_pos.le)
      (by linarith [div_nonneg hE_nn hm3_pos.le]) hu_lt_pi4.le
    rw [hu'_eq] at hmvt
    have hmul := mul_le_mul_of_nonneg_left hmvt hm3_pos.le
    have hcancel : ((m : ℝ) - 3) * (2 * (E / ((m : ℝ) - 3))) = 2 * E := by
      field_simp [hm3_pos.ne']
    rw [mul_sub, hcancel] at hmul; linarith

private lemma sum_tan_cornerWitness {m : ℕ} (hm : 3 ≤ m) (s : ℝ) :
    ∑ j : Fin m, Real.tan (cornerWitness hm s j) = cornerTanCost m s := by
  unfold cornerWitness; rw [cornerTanCost_def]; split_ifs with hbranch
  · rw [sum_fin_split_two (by omega)]
    simp [show (0 : ℕ) < 2 by omega, show (1 : ℕ) < 2 by omega,
      show ∀ k : Fin (m - 2), ¬ (k.val + 2 < 2) by omega,
      Nat.cast_sub (show 2 ≤ m by omega)]; ring
  · rw [sum_fin_split_three hm]
    simp [show (0 : ℕ) < 2 by omega, show (1 : ℕ) < 2 by omega,
      show ∀ k : Fin (m - 3), ¬ (k.val + 3 < 2) by omega,
      show ∀ k : Fin (m - 3), ¬ (k.val + 3 = 2) by omega,
      Real.tan_pi_div_four, Nat.cast_sub hm]; ring

private lemma cornerMaxRecipCost_eq_inv_of_witness_lt {m : ℕ} (hm : 3 ≤ m) {s : ℝ}
    (hs : s ∈ cornerAngleDomain m)
    (hw_lt : ∀ j, 0 ≤ cornerWitness hm s j ∧ cornerWitness hm s j < Real.pi / 2)
    (hF_pos : 0 < cornerTanCost m s) :
    cornerMaxRecipCost m s = (cornerTanCost m s)⁻¹ := by
  refine csSup_image_eq_of_mem_of_le (cornerWitness_mem hm hs)
    (by rw [invSumTan_of_lt_pi_div_two hw_lt, sum_tan_cornerWitness hm s]) fun y hy ↦ ?_
  by_cases hlt : ∀ j, 0 ≤ y j ∧ y j < Real.pi / 2
  · rw [invSumTan_of_lt_pi_div_two hlt]; exact inv_anti₀ hF_pos (cornerTanCost_le_sum_tan hm hy hlt)
  · rw [invSumTan_of_not_lt_pi_div_two hlt]; exact inv_nonneg.mpr hF_pos.le

private lemma cornerWitness_lt_of_gt_four_sub {m : ℕ} (hm : 3 ≤ m) {s : ℝ}
    (hs : s ∈ cornerAngleDomain m) (hgt : (4 - (m : ℝ)) * Real.pi < s) :
    (∀ j, 0 ≤ cornerWitness hm s j ∧ cornerWitness hm s j < Real.pi / 2) ∧
      0 < cornerTanCost m s := by
  have hw_mem := (mem_cornerRelaxedSet_iff_of_three_le hm).mp (cornerWitness_mem hm hs)
  have hs0 : 0 ≤ s ∧ s ≤ 3 * Real.pi / 2 := by
    rcases eq_or_lt_of_le hm with rfl | hm4
    · rw [cornerAngleDomain_three] at hs; exact ⟨by linarith [Real.pi_pos, hs.1], hs.2⟩
    · rw [cornerAngleDomain_of_four_le hm4] at hs; exact hs
  have hw_lt : ∀ j, 0 ≤ cornerWitness hm s j ∧ cornerWitness hm s j < Real.pi / 2 := fun j ↦ by
    refine ⟨(hw_mem.1 j).1, ?_⟩; unfold cornerWitness; split_ifs with hbranch
    · dsimp; split_ifs
      · linarith [hs0.2, Real.pi_pos]
      · have hm2_pos : (0 : ℝ) < (m : ℝ) - 2 := by
          have : (3 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm; linarith
        rw [div_lt_iff₀ (by positivity)]; linarith
    · dsimp; split_ifs
      · linarith [hs0.2, Real.pi_pos]
      · linarith [Real.pi_pos]
      · push Not at hbranch
        have hm4 : 4 ≤ m := by
          by_contra hc; have hm3 : m = 3 := by omega
          subst hm3; norm_num at hbranch; linarith [hs0.2]
        have hm3_pos : (0 : ℝ) < (m : ℝ) - 3 := by
          have : (4 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm4; linarith
        have hu_lt : (3 * Real.pi / 2 - s) / (2 * ((m : ℝ) - 3)) < Real.pi / 4 := by
          rw [div_lt_iff₀ (by positivity)]; linarith
        linarith [Real.pi_pos]
  refine ⟨hw_lt, ?_⟩; rw [← sum_tan_cornerWitness hm s]
  exact Real.pi_pos.trans_le <| hw_mem.2.1 ▸
    Finset.sum_le_sum fun j _ ↦ Real.le_tan (hw_lt j).1 (hw_lt j).2

/-- For $m \ge 5$ and $s \in [0, 3\pi / 2]$, `cornerTanCost m s` is strictly positive. -/
theorem cornerTanCost_pos_of_five_le {m : ℕ} (hm : 5 ≤ m) {s : ℝ}
    (hs : s ∈ Icc 0 (3 * Real.pi / 2)) :
    0 < cornerTanCost m s := by
  have hs_dom : s ∈ cornerAngleDomain m := by rwa [cornerAngleDomain_of_four_le (by omega)]
  have hgt : (4 - (m : ℝ)) * Real.pi < s := by
    have : (5 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm; nlinarith [Real.pi_pos, hs.1]
  exact (cornerWitness_lt_of_gt_four_sub (by omega) hs_dom hgt).2

/-- **Closed-form reciprocal cost for $m \ge 5$**: for all
$s \in [0, 3\pi / 2]$, `cornerMaxRecipCost m s = (cornerTanCost m s)⁻¹`. -/
theorem cornerMaxRecipCost_eq_inv_cornerTanCost_of_five_le {m : ℕ} (hm : 5 ≤ m) {s : ℝ}
    (hs : s ∈ Icc 0 (3 * Real.pi / 2)) :
    cornerMaxRecipCost m s = (cornerTanCost m s)⁻¹ := by
  have hs_dom : s ∈ cornerAngleDomain m := by rwa [cornerAngleDomain_of_four_le (by omega)]
  have hgt : (4 - (m : ℝ)) * Real.pi < s := by
    have : (5 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm; nlinarith [Real.pi_pos, hs.1]
  obtain ⟨hw_lt, hF_pos⟩ := cornerWitness_lt_of_gt_four_sub (by omega) hs_dom hgt
  exact cornerMaxRecipCost_eq_inv_of_witness_lt (by omega) hs_dom hw_lt hF_pos

/-- For $m = 4$ and $s \in (0, 3\pi / 2]$, `cornerTanCost 4 s` is strictly positive. -/
theorem cornerTanCost_four_pos_of_mem_Ioc {s : ℝ} (hs : s ∈ Ioc 0 (3 * Real.pi / 2)) :
    0 < cornerTanCost 4 s :=
  (cornerWitness_lt_of_gt_four_sub (by omega)
    (by rw [cornerAngleDomain_of_four_le le_rfl]; exact ⟨hs.1.le, hs.2⟩)
    (by norm_num; exact hs.1)).2

/-- For $m = 4$ and $s \in (\pi, 3\pi / 2]$, `cornerMaxRecipCost 4 s = (cornerTanCost 4 s)⁻¹`. -/
theorem cornerMaxRecipCost_four_eq_inv_cornerTanCost_of_mem_Ioc {s : ℝ}
    (hs : s ∈ Ioc Real.pi (3 * Real.pi / 2)) :
    cornerMaxRecipCost 4 s = (cornerTanCost 4 s)⁻¹ := by
  have hs_pos : 0 < s := Real.pi_pos.trans hs.1
  have hs_dom : s ∈ cornerAngleDomain 4 := by
    rw [cornerAngleDomain_of_four_le le_rfl]; exact ⟨hs_pos.le, hs.2⟩
  obtain ⟨hw_lt, hF_pos⟩ := cornerWitness_lt_of_gt_four_sub (m := 4) (by omega) hs_dom
    (by norm_num; exact hs_pos)
  exact cornerMaxRecipCost_eq_inv_of_witness_lt (by omega) hs_dom hw_lt hF_pos

private lemma invSumTan_four_zero {y : Fin 4 → ℝ} (hy : y ∈ cornerRelaxedSet 4 0) :
    invSumTan y = 0 := by
  rw [mem_cornerRelaxedSet_iff_of_three_le (by omega)] at hy
  obtain ⟨hbnd, hsum, h01, _⟩ := hy; rw [Fin.sum_univ_four] at hsum
  have h01' : y 0 + y 1 = 0 / 2 := h01
  have hy2 : y 2 = Real.pi / 2 := by linarith [(hbnd 0).1, (hbnd 1).1, (hbnd 2).2, (hbnd 3).2]
  exact invSumTan_of_not_lt_pi_div_two fun h ↦ (h 2).2.ne hy2

/-- **Closed-form reciprocal cost for $m = 4$ on $[0, \pi]$**:
`cornerMaxRecipCost 4 s = Real.sin (s / 2) / 4` (including $s = 0$, where both sides equal $0$). -/
theorem cornerMaxRecipCost_four_of_mem_Icc_pi {s : ℝ} (hs : s ∈ Icc 0 Real.pi) :
    cornerMaxRecipCost 4 s = Real.sin (s / 2) / 4 := by
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · simp only [zero_div, Real.sin_zero]
    have h0_dom : (0 : ℝ) ∈ cornerAngleDomain 4 := by
      rw [cornerAngleDomain_of_four_le le_rfl]; exact ⟨le_rfl, by linarith [Real.pi_pos]⟩
    obtain ⟨y₀, hy₀⟩ := (cornerRelaxedSet_nonempty_iff (by omega)).mpr h0_dom
    exact csSup_image_eq_of_mem_of_le hy₀ (invSumTan_four_zero hy₀)
      fun _ hy ↦ (invSumTan_four_zero hy).le
  · have hs_dom : s ∈ cornerAngleDomain 4 := by
      rw [cornerAngleDomain_of_four_le le_rfl]; exact ⟨hs_pos.le, by linarith [Real.pi_pos, hs.2]⟩
    obtain ⟨hw_lt, hF_pos⟩ := cornerWitness_lt_of_gt_four_sub (m := 4) (by omega) hs_dom
      (by norm_num; exact hs_pos)
    rw [cornerMaxRecipCost_eq_inv_of_witness_lt (by omega) hs_dom hw_lt hF_pos, cornerTanCost_def]
    split_ifs with hle_sw
    · have hsin4 : 0 < Real.sin (s / 4) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos, hs.2])
      have hcos4 : 0 < Real.cos (s / 4) := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [Real.pi_pos, hs_pos], by linarith [Real.pi_pos, hs.2]⟩
      have hcomp : (2 * Real.pi - s) / (2 * ((4 : ℕ) - 2 : ℝ)) = Real.pi / 2 - s / 4 := by
        norm_num; ring
      rw [hcomp, show ((4 : ℕ) - 2 : ℝ) = 2 by norm_num, Real.tan_pi_div_two_sub,
        Real.tan_eq_sin_div_cos, inv_div]
      have h2sin : Real.sin (s / 2) = 2 * Real.sin (s / 4) * Real.cos (s / 4) := by
        conv_lhs => rw [show s / 2 = 2 * (s / 4) by ring, Real.sin_two_mul]
      rw [h2sin]; apply inv_eq_of_mul_eq_one_right
      field_simp [hsin4.ne', hcos4.ne']
      linear_combination 4 * Real.sin_sq_add_cos_sq (s / 4)
    · exfalso; push_cast at hle_sw; linarith [hs.2]

private lemma invSumTan_three_pi {y : Fin 3 → ℝ} (hy : y ∈ cornerRelaxedSet 3 Real.pi) :
    invSumTan y = 0 := by
  rw [mem_cornerRelaxedSet_iff_of_three_le le_rfl] at hy
  obtain ⟨_, hsum, h01, _⟩ := hy; rw [Fin.sum_univ_three] at hsum
  have h01' : y 0 + y 1 = Real.pi / 2 := h01
  exact invSumTan_of_not_lt_pi_div_two fun h ↦ (h 2).2.ne (by linarith)

/-- At $s = \pi$ for $m = 3$, every vector in $\mathcal{Y}_3(\pi)$ has $y_2 = \pi / 2$, so
`cornerMaxRecipCost 3 Real.pi = 0`. -/
@[simp, grind =]
theorem cornerMaxRecipCost_three_pi : cornerMaxRecipCost 3 Real.pi = 0 := by
  obtain ⟨y₀, hy₀⟩ := (cornerRelaxedSet_nonempty_iff le_rfl).mpr (pi_mem_cornerAngleDomain le_rfl)
  exact csSup_image_eq_of_mem_of_le hy₀ (invSumTan_three_pi hy₀)
    fun _ hy ↦ (invSumTan_three_pi hy).le

/-- For $m = 3$ and $s \in (\pi, 3\pi / 2]$, `cornerTanCost 3 s` is strictly positive. -/
theorem cornerTanCost_three_pos_of_mem_Ioc {s : ℝ} (hs : s ∈ Ioc Real.pi (3 * Real.pi / 2)) :
    0 < cornerTanCost 3 s :=
  (cornerWitness_lt_of_gt_four_sub le_rfl (by rw [cornerAngleDomain_three]; exact ⟨hs.1.le, hs.2⟩)
    (by norm_num; exact hs.1)).2

/-- **Closed-form reciprocal cost for $m = 3$ on $(\pi, 3\pi / 2]$**:
`cornerMaxRecipCost 3 s = (cornerTanCost 3 s)⁻¹`. -/
theorem cornerMaxRecipCost_three_eq_inv_cornerTanCost_of_mem_Ioc {s : ℝ}
    (hs : s ∈ Ioc Real.pi (3 * Real.pi / 2)) :
    cornerMaxRecipCost 3 s = (cornerTanCost 3 s)⁻¹ := by
  have hs_dom : s ∈ cornerAngleDomain 3 := by rw [cornerAngleDomain_three]; exact ⟨hs.1.le, hs.2⟩
  obtain ⟨hw_lt, hF_pos⟩ := cornerWitness_lt_of_gt_four_sub le_rfl hs_dom (by norm_num; exact hs.1)
  exact cornerMaxRecipCost_eq_inv_of_witness_lt le_rfl hs_dom hw_lt hF_pos

/-- **Equilateral-triangle upper bound for $m = 3$**: for every $s \in I_3$,
`cornerMaxRecipCost 3 s ≤ 1 / (3 * Real.sqrt 3)`. -/
theorem cornerMaxRecipCost_three_le {s : ℝ} (hs : s ∈ cornerAngleDomain 3) :
    cornerMaxRecipCost 3 s ≤ 1 / (3 * Real.sqrt 3) := by
  rw [cornerAngleDomain_three] at hs
  rcases eq_or_lt_of_le hs.1 with rfl | hgt
  · rw [cornerMaxRecipCost_three_pi]; positivity
  · rw [cornerMaxRecipCost_three_eq_inv_cornerTanCost_of_mem_Ioc ⟨hgt, hs.2⟩]
    have hF3 : 3 * Real.sqrt 3 ≤ cornerTanCost 3 s := by
      rw [cornerTanCost_def]; split_ifs with hsw
      · let p : Fin 3 → ℝ := ![s / 4, s / 4, (2 * Real.pi - s) / 2]
        have hp : ∀ i ∈ (Finset.univ : Finset (Fin 3)), p i ∈ Ico 0 (Real.pi / 2) := fun i _ ↦ by
          fin_cases i <;> dsimp [p] <;>
            exact ⟨by linarith [Real.pi_pos, hgt, hs.2], by linarith [Real.pi_pos, hgt, hs.2]⟩
        have hj := card_mul_tan_mean_le_sum Finset.univ Finset.univ_nonempty p hp
        rw [Finset.card_fin, Nat.cast_ofNat, Fin.sum_univ_three, Fin.sum_univ_three] at hj
        dsimp [p] at hj
        rw [show (s / 4 + s / 4 + (2 * Real.pi - s) / 2) / 3 = Real.pi / 3 by ring,
          Real.tan_pi_div_three] at hj
        have harg : (2 * Real.pi - s) / (2 * ((3 : ℕ) - 2 : ℝ)) = (2 * Real.pi - s) / 2 := by
          norm_num
        rw [harg, show ((3 : ℕ) - 2 : ℝ) = 1 by norm_num, one_mul]; linarith
      · exfalso; push_cast at hsw; linarith [hs.2]
    rw [one_div]; exact inv_anti₀ (by positivity) hF3

private lemma exists_mem_cornerRelaxedSet_eq {m : ℕ} (hm : 3 ≤ m) {s : ℝ}
    (hs : s ∈ cornerAngleDomain m) :
    ∃ y ∈ cornerRelaxedSet m s, invSumTan y = cornerMaxRecipCost m s := by
  by_cases hgt : (4 - (m : ℝ)) * Real.pi < s
  · obtain ⟨hw_lt, hF_pos⟩ := cornerWitness_lt_of_gt_four_sub hm hs hgt
    exact ⟨cornerWitness hm s, cornerWitness_mem hm hs, by
      rw [cornerMaxRecipCost_eq_inv_of_witness_lt hm hs hw_lt hF_pos,
        invSumTan_of_lt_pi_div_two hw_lt, sum_tan_cornerWitness hm s]⟩
  · obtain ⟨y₀, hy₀⟩ := (cornerRelaxedSet_nonempty_iff hm).mpr hs
    refine ⟨y₀, hy₀, ?_⟩
    rcases eq_or_lt_of_le hm with rfl | hm4
    · rw [cornerAngleDomain_three] at hs
      have hsp : s = Real.pi := by push_cast at hgt; linarith [hs.1]
      subst hsp; rw [cornerMaxRecipCost_three_pi]; exact invSumTan_three_pi hy₀
    · have hm4' : 4 ≤ m := hm4
      rcases eq_or_lt_of_le hm4' with rfl | hm5
      · rw [cornerAngleDomain_of_four_le le_rfl] at hs
        have hs0 : s = 0 := by push_cast at hgt; linarith [hs.1]
        subst hs0; rw [cornerMaxRecipCost_four_of_mem_Icc_pi ⟨le_rfl, Real.pi_pos.le⟩]
        simp only [zero_div, Real.sin_zero]; exact invSumTan_four_zero hy₀
      · exfalso; rw [cornerAngleDomain_of_four_le (by omega)] at hs
        have : (5 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm5; nlinarith [Real.pi_pos, hs.1]

/-- **Concavity of $q_m(s)$ on $I_m$**: partial maximization of `invSumTan` over the convex fibers
`cornerRelaxedSet m s` preserves concavity on `cornerAngleDomain m`. -/
theorem concaveOn_cornerMaxRecipCost {m : ℕ} (hm : 3 ≤ m) :
    ConcaveOn ℝ (cornerAngleDomain m) (cornerMaxRecipCost m) := by
  refine ⟨convex_cornerAngleDomain m, fun s₁ hs₁ s₂ hs₂ a b ha hb hab ↦ ?_⟩
  obtain ⟨y₁, hy₁_mem, hy₁_val⟩ := exists_mem_cornerRelaxedSet_eq hm hs₁
  obtain ⟨y₂, hy₂_mem, hy₂_val⟩ := exists_mem_cornerRelaxedSet_eq hm hs₂
  rw [mem_cornerRelaxedSet_iff_of_three_le hm] at hy₁_mem hy₂_mem
  have hcomb_simp := convex_simplex_le m ⟨hy₁_mem.1, hy₁_mem.2.1⟩ ⟨hy₂_mem.1, hy₂_mem.2.1⟩
    ha hb hab
  have hcomb_mem : a • y₁ + b • y₂ ∈ cornerRelaxedSet m (a • s₁ + b • s₂) := by
    rw [mem_cornerRelaxedSet_iff_of_three_le hm]
    refine ⟨hcomb_simp.1, hcomb_simp.2, ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination a * hy₁_mem.2.2.1 + b * hy₂_mem.2.2.1
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc Real.pi / 4 = a * (Real.pi / 4) + b * (Real.pi / 4) := by
            linear_combination -(Real.pi / 4) * hab
        _ ≤ a * y₁ ⟨2, by omega⟩ + b * y₂ ⟨2, by omega⟩ := by
            nlinarith [ha, hb, hy₁_mem.2.2.2, hy₂_mem.2.2.2]
  have hphi := (concaveOn_invSumTan m).2 ⟨hy₁_mem.1, hy₁_mem.2.1⟩ ⟨hy₂_mem.1, hy₂_mem.2.1⟩
    ha hb hab
  simp only [smul_eq_mul] at hphi ⊢; rw [hy₁_val, hy₂_val] at hphi
  exact hphi.trans (invSumTan_le_cornerMaxRecipCost hcomb_mem)

end CornerRelaxationAndClosedForm

/-! ### Section 3: Containing-Polygon Bridge to `cornerMaxRecipCost` -/

section PolygonBridge

private lemma exists_perm_three_of_ne {m : ℕ} (hm : 3 ≤ m) {j_c j₁ j₂ : Fin m}
    (h₁₂ : j₁ ≠ j₂) (h₁c : j₁ ≠ j_c) (h₂c : j₂ ≠ j_c) :
    ∃ σ : Equiv.Perm (Fin m),
      σ ⟨0, by omega⟩ = j₁ ∧ σ ⟨1, by omega⟩ = j₂ ∧ σ ⟨2, by omega⟩ = j_c := by
  classical
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  let i₂ : Fin m := ⟨2, by omega⟩
  have h01 : i₀ ≠ i₁ := fun h ↦ by injection h with h'; omega
  have h02 : i₀ ≠ i₂ := fun h ↦ by injection h with h'; omega
  have h12 : i₁ ≠ i₂ := fun h ↦ by injection h with h'; omega
  let σ₁ := Equiv.swap i₀ j₁
  have hσ₁_0 : σ₁ i₀ = j₁ := Equiv.swap_apply_left i₀ j₁
  have hj₂_ne : σ₁.symm j₂ ≠ i₀ := fun heq ↦ h₁₂ <| by
    have := congrArg σ₁ heq; simpa [hσ₁_0] using this.symm
  let σ₂ := (Equiv.swap i₁ (σ₁.symm j₂)).trans σ₁
  have hσ₂_0 : σ₂ i₀ = j₁ := by
    change σ₁ (Equiv.swap i₁ (σ₁.symm j₂) i₀) = j₁
    rw [Equiv.swap_apply_of_ne_of_ne h01 hj₂_ne.symm, hσ₁_0]
  have hσ₂_1 : σ₂ i₁ = j₂ := by
    change σ₁ (Equiv.swap i₁ (σ₁.symm j₂) i₁) = j₂
    rw [Equiv.swap_apply_left, Equiv.apply_symm_apply]
  have hjc_ne0 : σ₂.symm j_c ≠ i₀ := fun heq ↦ h₁c <| by
    have := congrArg σ₂ heq; simpa [hσ₂_0] using this.symm
  have hjc_ne1 : σ₂.symm j_c ≠ i₁ := fun heq ↦ h₂c <| by
    have := congrArg σ₂ heq; simpa [hσ₂_1] using this.symm
  refine ⟨(Equiv.swap i₂ (σ₂.symm j_c)).trans σ₂, ?_, ?_, ?_⟩
  · change σ₂ (Equiv.swap i₂ (σ₂.symm j_c) i₀) = j₁
    rw [Equiv.swap_apply_of_ne_of_ne h02 hjc_ne0.symm, hσ₂_0]
  · change σ₂ (Equiv.swap i₂ (σ₂.symm j_c) i₁) = j₂
    rw [Equiv.swap_apply_of_ne_of_ne h12 hjc_ne1.symm, hσ₂_1]
  · change σ₂ (Equiv.swap i₂ (σ₂.symm j_c) i₂) = j_c
    rw [Equiv.swap_apply_left, Equiv.apply_symm_apply]

/-- For a strictly positively convex planar $m$-gon with `exteriorAngle poly j_c = Real.pi / 2` and
distinct vertices $j_1, j_2, j_c$, the reciprocal tangent-half-angle sum is bounded above by
`cornerMaxRecipCost m (exteriorAngle poly j₁ + exteriorAngle poly j₂)`. -/
theorem inv_sum_tan_half_exteriorAngle_le_cornerMaxRecipCost {m : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    (h : poly.IsStrictlyPosConvex stdPlaneOrientation) {j_c j₁ j₂ : Fin m}
    (h₁₂ : j₁ ≠ j₂) (h₁c : j₁ ≠ j_c) (h₂c : j₂ ≠ j_c)
    (hc : exteriorAngle poly j_c = Real.pi / 2) :
    (∑ j : Fin m, Real.tan (exteriorAngle poly j / 2))⁻¹ ≤
      cornerMaxRecipCost m (exteriorAngle poly j₁ + exteriorAngle poly j₂) := by
  obtain ⟨σ, hσ0, hσ1, hσ2⟩ := exists_perm_three_of_ne h.three_le h₁₂ h₁c h₂c
  let y : Fin m → ℝ := fun k ↦ exteriorAngle poly (σ k) / 2
  have hy_lt : ∀ k, 0 ≤ y k ∧ y k < Real.pi / 2 := fun k ↦
    ⟨by dsimp [y]; linarith [exteriorAngle_pos h (σ k)],
      by dsimp [y]; linarith [exteriorAngle_lt_pi h (σ k)]⟩
  have hy_mem : y ∈ cornerRelaxedSet m (exteriorAngle poly j₁ + exteriorAngle poly j₂) :=
    (mem_cornerRelaxedSet_iff_of_three_le h.three_le).mpr ⟨fun k ↦ ⟨(hy_lt k).1, (hy_lt k).2.le⟩,
      by simp_rw [y, div_eq_mul_inv, ← Finset.sum_mul, Equiv.sum_comp σ (exteriorAngle poly),
        sum_exteriorAngle h]; ring,
      by dsimp [y]; rw [hσ0, hσ1]; ring, by dsimp [y]; rw [hσ2, hc]; linarith⟩
  rw [show (∑ j : Fin m, Real.tan (exteriorAngle poly j / 2))⁻¹ = invSumTan y by
    rw [invSumTan_of_lt_pi_div_two hy_lt]; congr 1
    exact (Equiv.sum_comp σ (fun j ↦ Real.tan (exteriorAngle poly j / 2))).symm]
  exact invSumTan_le_cornerMaxRecipCost hy_mem

/-- For a strictly positively convex planar $m$-gon having a right-angled vertex $j_c$
(`exteriorAngle poly j_c = Real.pi / 2`) and two distinct vertices $j_1, j_2$ distinct from $j_c$,
`exteriorAngle poly j₁ + exteriorAngle poly j₂ ∈ cornerAngleDomain m`. -/
theorem exteriorAngle_add_mem_cornerAngleDomain {m : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    (h : poly.IsStrictlyPosConvex stdPlaneOrientation) {j_c j₁ j₂ : Fin m}
    (h₁₂ : j₁ ≠ j₂) (h₁c : j₁ ≠ j_c) (h₂c : j₂ ≠ j_c)
    (hc : exteriorAngle poly j_c = Real.pi / 2) :
    exteriorAngle poly j₁ + exteriorAngle poly j₂ ∈ cornerAngleDomain m := by
  obtain ⟨σ, hσ0, hσ1, hσ2⟩ := exists_perm_three_of_ne h.three_le h₁₂ h₁c h₂c
  exact (cornerRelaxedSet_nonempty_iff h.three_le).mp ⟨fun k ↦ exteriorAngle poly (σ k) / 2,
    (mem_cornerRelaxedSet_iff_of_three_le h.three_le).mpr
      ⟨fun k ↦ ⟨by linarith [exteriorAngle_pos h (σ k)],
        by linarith [exteriorAngle_lt_pi h (σ k)]⟩,
      by simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Equiv.sum_comp σ (exteriorAngle poly),
        sum_exteriorAngle h]; ring,
      by rw [hσ0, hσ1]; ring, by rw [hσ2, hc]; linarith⟩⟩

/-- **Local area-to-radius inequality for a square-corner cell**: if a strictly positively convex
planar $m$-gon contains `Metric.closedBall z₀ r` ($r > 0$), has right-angled vertex $j_c$
(`exteriorAngle poly j_c = Real.pi / 2`), and has distinct transition vertices $j_1, j_2$ distinct
from $j_c$, then $r^2$ is at most `volume.real (poly.hull ℝ)` times
`cornerMaxRecipCost m (exteriorAngle poly j₁ + exteriorAngle poly j₂)`. -/
theorem sq_le_volume_real_hull_mul_cornerMaxRecipCost {m : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    (h : poly.IsStrictlyPosConvex stdPlaneOrientation) {j_c j₁ j₂ : Fin m}
    (h₁₂ : j₁ ≠ j₂) (h₁c : j₁ ≠ j_c) (h₂c : j₂ ≠ j_c)
    (hc : exteriorAngle poly j_c = Real.pi / 2)
    {z₀ : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall z₀ r ⊆ poly.hull ℝ) :
    r ^ 2 ≤ MeasureTheory.volume.real (poly.hull ℝ) *
      cornerMaxRecipCost m (exteriorAngle poly j₁ + exteriorAngle poly j₂) := by
  have harea := mul_sum_tan_half_exteriorAngle_le_volume_real_hull h hr hball
  have hsum_pos : 0 < ∑ j : Fin m, Real.tan (exteriorAngle poly j / 2) := by
    have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (by have := h.three_le; omega)
    refine Finset.sum_pos (fun j _ ↦ Real.tan_pos_of_pos_of_lt_pi_div_two
      (by linarith [exteriorAngle_pos h j])
      (by linarith [exteriorAngle_lt_pi h j])) Finset.univ_nonempty
  exact ((le_mul_inv_iff₀ hsum_pos).mpr harea).trans <| mul_le_mul_of_nonneg_left
    (inv_sum_tan_half_exteriorAngle_le_cornerMaxRecipCost h h₁₂ h₁c h₂c hc)
    MeasureTheory.measureReal_nonneg

end PolygonBridge

/-! ### Section 4: Penalized Supremum $H_m$, Four-Transition Scalar Bounds, and Sum Bound -/

section PenalizedSupremumAndBounds

/-- Penalized corner-cell supremum
$H_m = \sup_{s \in I_m} \bigl(q_m(s) + (s - \pi) / 50\bigr)$. -/
noncomputable def cornerPenalizedSup (m : ℕ) : ℝ :=
  sSup ((fun s ↦ cornerMaxRecipCost m s + (s - Real.pi) / 50) '' cornerAngleDomain m)

/-- Definitional unfolding of `cornerPenalizedSup`. -/
lemma cornerPenalizedSup_def (m : ℕ) : cornerPenalizedSup m =
    sSup ((fun s ↦ cornerMaxRecipCost m s + (s - Real.pi) / 50) '' cornerAngleDomain m) := by rfl

private lemma bddAbove_cornerPenalizedImage {m : ℕ} (hm : 3 ≤ m) :
    BddAbove ((fun s ↦ cornerMaxRecipCost m s + (s - Real.pi) / 50) '' cornerAngleDomain m) := by
  refine ⟨Real.pi⁻¹ + Real.pi / 100, ?_⟩; rintro _ ⟨s, hs, rfl⟩
  have hs_hi : s ≤ 3 * Real.pi / 2 := by
    rcases eq_or_lt_of_le hm with rfl | hm4
    · rw [cornerAngleDomain_three] at hs; exact hs.2
    · rw [cornerAngleDomain_of_four_le hm4] at hs; exact hs.2
  obtain ⟨y, hy⟩ := (cornerRelaxedSet_nonempty_iff hm).mpr hs
  have hq_le : cornerMaxRecipCost m s ≤ Real.pi⁻¹ :=
    csSup_le ⟨invSumTan y, ⟨y, hy, rfl⟩⟩ fun _ ⟨_, hz, hzv⟩ ↦ hzv ▸ invSumTan_le_pi_inv_of_mem hz
  linarith

/-- Pointwise bound $q_m(s) + (s - \pi) / 50 \le H_m$ for $m \ge 3$ and $s \in I_m$. -/
theorem cornerMaxRecipCost_add_le_cornerPenalizedSup {m : ℕ} (hm : 3 ≤ m) {s : ℝ}
    (hs : s ∈ cornerAngleDomain m) :
    cornerMaxRecipCost m s + (s - Real.pi) / 50 ≤ cornerPenalizedSup m :=
  le_csSup (bddAbove_cornerPenalizedImage hm) ⟨s, hs, rfl⟩

private lemma cornerPenalizedSup_le_of_forall {m : ℕ} (hm : 3 ≤ m) {B : ℝ}
    (hB : ∀ s ∈ cornerAngleDomain m, cornerMaxRecipCost m s + (s - Real.pi) / 50 ≤ B) :
    cornerPenalizedSup m ≤ B :=
  csSup_le ⟨_, ⟨Real.pi, pi_mem_cornerAngleDomain hm, rfl⟩⟩ fun _ ⟨s, hs, hsv⟩ ↦ hsv ▸ hB s hs

/-- **Penalized corner bound for $m = 3$**: $H_3 < 230 / 1000$. -/
theorem cornerPenalizedSup_three_lt : cornerPenalizedSup 3 < 230 / 1000 := by
  have hle : cornerPenalizedSup 3 ≤ 1 / (3 * Real.sqrt 3) + Real.pi / 100 := by
    refine cornerPenalizedSup_le_of_forall le_rfl fun s hs ↦ ?_
    have hq := cornerMaxRecipCost_three_le hs
    rw [cornerAngleDomain_three] at hs; linarith [hs.2]
  have hsqrt3 : (17 / 10 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17 / 10)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h1 : 1 / (3 * Real.sqrt 3) < 10 / 51 :=
    (one_div_lt_one_div_of_lt (by positivity) (by linarith : 3 * (17 / 10 : ℝ) < 3 * √3)).trans_eq
      (by norm_num)
  linarith [Real.pi_lt_d2]

private lemma tan_pi_div_eight : Real.tan (Real.pi / 8) = Real.sqrt 2 - 1 := by
  set u := Real.tan (Real.pi / 8)
  have hu_pos : 0 < u := Real.tan_pos_of_pos_of_lt_pi_div_two
    (by positivity) (by linarith [Real.pi_pos])
  have hu_lt1 : u < 1 := by
    rw [← Real.tan_pi_div_four]
    exact Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
  have hcos8 : 0 < Real.cos (Real.pi / 8) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h2 : Real.tan (Real.pi / 4) = 2 * u / (1 - u ^ 2) := by
    have hu_sc : u = Real.sin (Real.pi / 8) / Real.cos (Real.pi / 8) := Real.tan_eq_sin_div_cos _
    rw [show Real.pi / 4 = 2 * (Real.pi / 8) by ring, Real.tan_eq_sin_div_cos,
      Real.sin_two_mul, Real.cos_two_mul', hu_sc]
    have hdiff : Real.cos (Real.pi / 8) ^ 2 - Real.sin (Real.pi / 8) ^ 2 =
        (1 - u ^ 2) * Real.cos (Real.pi / 8) ^ 2 := by rw [hu_sc]; field_simp [hcos8.ne']
    have hc2 : Real.cos (Real.pi / 8) ^ 2 - Real.sin (Real.pi / 8) ^ 2 ≠ 0 := by
      rw [hdiff]; exact mul_ne_zero (by nlinarith) (pow_ne_zero 2 hcos8.ne')
    field_simp [hcos8.ne', hc2, (by nlinarith : 1 - u ^ 2 ≠ 0)]
  rw [Real.tan_pi_div_four] at h2
  have heq : (u + 1) ^ 2 = 2 := by field_simp [(by nlinarith : 1 - u ^ 2 ≠ 0)] at h2; nlinarith
  have hsqrt := congrArg Real.sqrt heq
  rw [Real.sqrt_sq (by linarith)] at hsqrt; linarith

/-- **Penalized corner bound for $m = 4$**: $H_4 < 2524 / 10000$. -/
theorem cornerPenalizedSup_four_lt : cornerPenalizedSup 4 < 2524 / 10000 := by
  have hle : cornerPenalizedSup 4 ≤ 25235 / 100000 := by
    refine cornerPenalizedSup_le_of_forall (by omega) fun s hs ↦ ?_
    rw [cornerAngleDomain_of_four_le le_rfl] at hs
    rcases le_or_gt s Real.pi with hs_pi | hs_gt
    · rw [cornerMaxRecipCost_four_of_mem_Icc_pi ⟨hs.1, hs_pi⟩]; linarith [Real.sin_le_one (s / 2)]
    · rw [cornerMaxRecipCost_four_eq_inv_cornerTanCost_of_mem_Ioc ⟨hs_gt, hs.2⟩, cornerTanCost_def]
      split_ifs with hsw
      · exfalso; push_cast at hsw; linarith
      · set θ := (s - Real.pi) / 4
        set t := Real.tan θ
        have hθ_pos : 0 < θ := by dsimp [θ]; linarith
        have hθ_le : θ ≤ Real.pi / 8 := by dsimp [θ]; linarith [hs.2]
        have ht_pos : 0 < t :=
          Real.tan_pos_of_pos_of_lt_pi_div_two hθ_pos (by linarith [Real.pi_pos])
        have ht_le : t ≤ Real.sqrt 2 - 1 := by
          rw [← tan_pi_div_eight]
          exact (StrictMonoOn.monotoneOn Real.strictMonoOn_tan)
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ_le
        have ht_42 : t < 42 / 100 := by
          have hs2 : Real.sqrt 2 < 142 / 100 := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 142 / 100)]
            exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
          linarith
        have hcos_θ : 0 < Real.cos θ :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        have htan_add : Real.tan (s / 4) = (1 + t) / (1 - t) := by
          rw [show s / 4 = Real.pi / 4 + θ by dsimp [θ]; ring, Real.tan_eq_sin_div_cos,
            Real.sin_add, Real.cos_add, Real.sin_pi_div_four, Real.cos_pi_div_four]
          have ht_def : t = Real.sin θ / Real.cos θ := Real.tan_eq_sin_div_cos θ
          have hc_sub : Real.sqrt 2 / 2 * Real.cos θ - Real.sqrt 2 / 2 * Real.sin θ =
              (Real.sqrt 2 / 2 * Real.cos θ) * (1 - t) := by rw [ht_def]; field_simp [hcos_θ.ne']
          have hc_add : Real.sqrt 2 / 2 * Real.cos θ + Real.sqrt 2 / 2 * Real.sin θ =
              (Real.sqrt 2 / 2 * Real.cos θ) * (1 + t) := by rw [ht_def]; field_simp [hcos_θ.ne']
          rw [hc_add, hc_sub]; exact mul_div_mul_left (1 + t) (1 - t) (by positivity)
        have htan_sub2 : Real.tan ((3 * Real.pi / 2 - s) / (2 * ((4 : ℕ) - 3 : ℝ))) =
            (1 - 2 * t - t ^ 2) / (1 + 2 * t - t ^ 2) := by
          have harg : (3 * Real.pi / 2 - s) / (2 * ((4 : ℕ) - 3 : ℝ)) = Real.pi / 4 - 2 * θ := by
            dsimp [θ]; norm_num; ring
          rw [harg, Real.tan_eq_sin_div_cos, Real.sin_sub, Real.cos_sub, Real.sin_pi_div_four,
            Real.cos_pi_div_four, Real.sin_two_mul, Real.cos_two_mul']
          have ht_def : t = Real.sin θ / Real.cos θ := Real.tan_eq_sin_div_cos θ
          have hnum_eq : Real.sqrt 2 / 2 * (Real.cos θ ^ 2 - Real.sin θ ^ 2) -
              Real.sqrt 2 / 2 * (2 * Real.sin θ * Real.cos θ) =
              (Real.sqrt 2 / 2 * Real.cos θ ^ 2) * (1 - 2 * t - t ^ 2) := by
            rw [ht_def]; field_simp [hcos_θ.ne']; ring
          have hden_eq : Real.sqrt 2 / 2 * (Real.cos θ ^ 2 - Real.sin θ ^ 2) +
              Real.sqrt 2 / 2 * (2 * Real.sin θ * Real.cos θ) =
              (Real.sqrt 2 / 2 * Real.cos θ ^ 2) * (1 + 2 * t - t ^ 2) := by
            rw [ht_def]; field_simp [hcos_θ.ne']; ring
          rw [hnum_eq, hden_eq]; exact mul_div_mul_left _ _ (by positivity)
        rw [htan_add, htan_sub2, show ((4 : ℕ) - 3 : ℝ) = 1 by norm_num, one_mul]
        have h1t_pos : 0 < 1 - t := by linarith
        have hq_pos : 0 < 1 + 2 * t - t ^ 2 := by nlinarith
        have hprod1 : (1 + 2 * ((1 + t) / (1 - t)) + (1 - 2 * t - t ^ 2) / (1 + 2 * t - t ^ 2)) *
            ((1 - t) * (1 + 2 * t - t ^ 2) / (4 * (t + 1))) = 1 := by
          field_simp [h1t_pos.ne', hq_pos.ne', (by linarith : t + 1 ≠ 0)]; ring
        rw [inv_eq_of_mul_eq_one_right hprod1]
        have hpen : (s - Real.pi) / 50 ≤ 2 * t / 25 := by
          have hθ_lt_t : θ ≤ t := Real.le_tan hθ_pos.le (by linarith [Real.pi_pos])
          have hs_eq : (s - Real.pi) / 50 = 2 * θ / 25 := by dsimp [θ]; ring
          linarith
        suffices (1 - t) * (1 + 2 * t - t ^ 2) / (4 * (t + 1)) + 2 * t / 25 ≤ 25235 / 100000 by
          linarith
        rw [div_add_div _ _ (by positivity) (by norm_num), div_le_iff₀ (by positivity)]
        rcases le_or_gt t (1 / 10) with ht10 | ht10
        · nlinarith [sq_nonneg t, sq_nonneg (16125 / 10 * t - 97)]
        · nlinarith [sq_nonneg (t - 1 / 10)]
  linarith

private lemma nonneg_of_deriv_nonneg_Ici (f f' : ℝ → ℝ) (hf0 : f 0 = 0)
    (hd : ∀ t, HasDerivAt f (f' t) t) (hnn : ∀ t > 0, 0 ≤ f' t) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ f x := by
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
      rw [interior_Ici] at ht; rw [(hd t).deriv]; exact hnn t ht
  have hle := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx
  rwa [hf0] at hle

private lemma cos_le_quartic {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  suffices 0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x by linarith
  exact nonneg_of_deriv_nonneg_Ici (fun s ↦ (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s)
    (fun t ↦ ((0 - 2 * t ^ 1 / 2) + 4 * t ^ 3 / 24) - -Real.sin t) (by simp)
    (fun t ↦ (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
      ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t))
    (fun t ht ↦ by linarith [Real.sin_ge_sub_cube ht.le]) hx

private lemma sin_le_quintic {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  suffices 0 ≤ (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x by linarith
  exact nonneg_of_deriv_nonneg_Ici (fun s ↦ (s - s ^ 3 / 6 + s ^ 5 / 120) - Real.sin s)
    (fun t ↦ ((1 - 3 * t ^ 2 / 6) + 5 * t ^ 4 / 120) - Real.cos t) (by simp)
    (fun t ↦ (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
      ((hasDerivAt_pow 5 t).div_const 120)).sub (Real.hasDerivAt_sin t))
    (fun t ht ↦ by linarith [cos_le_quartic ht.le]) hx

private lemma sextic_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  suffices 0 ≤ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) by linarith
  exact nonneg_of_deriv_nonneg_Ici (fun s ↦ Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720))
    (fun t ↦ -Real.sin t - (((0 - 2 * t ^ 1 / 2) + 4 * t ^ 3 / 24) - 6 * t ^ 5 / 720)) (by simp)
    (fun t ↦ (Real.hasDerivAt_cos t).sub <|
      (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720))
    (fun t ht ↦ by linarith [sin_le_quintic ht.le]) hx

private lemma septic_le_sin {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  suffices 0 ≤ Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040) by linarith
  exact nonneg_of_deriv_nonneg_Ici
    (fun s ↦ Real.sin s - (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040))
    (fun t ↦ Real.cos t - (((1 - 3 * t ^ 2 / 6) + 5 * t ^ 4 / 120) - 7 * t ^ 6 / 5040)) (by simp)
    (fun t ↦ (Real.hasDerivAt_sin t).sub <|
      (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040))
    (fun t ht ↦ by linarith [sextic_le_cos ht.le]) hx

private lemma concaveOn_le_tangent {S : Set ℝ} {f : ℝ → ℝ} {x y f' : ℝ}
    (hfc : ConcaveOn ℝ S f) (hx : x ∈ S) (hy : y ∈ S) (hf' : HasDerivAt f f' x) :
    f y ≤ f x + f' * (y - x) := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · have hsl := hfc.slope_le_of_hasDerivAt hx hy hlt hf'
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hlt)] at hsl; linarith
  · simp
  · have hsl := hfc.le_slope_of_hasDerivAt hy hx hgt hf'
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hgt)] at hsl; linarith

private lemma tan_bracket_of_mem_Icc {x lo hi tlo thi : ℝ} (hlo0 : 0 ≤ lo) (htlo0 : 0 ≤ tlo)
    (hthi0 : 0 ≤ thi) (hx : x ∈ Icc lo hi) (hhi_pi : hi < Real.pi / 2)
    (htlo : tlo * (1 - lo ^ 2 / 2 + lo ^ 4 / 24) ≤
      lo - lo ^ 3 / 6 + lo ^ 5 / 120 - lo ^ 7 / 5040)
    (hthi : hi - hi ^ 3 / 6 + hi ^ 5 / 120 ≤
      thi * (1 - hi ^ 2 / 2 + hi ^ 4 / 24 - hi ^ 6 / 720)) :
    tlo ≤ Real.tan x ∧ Real.tan x ≤ thi := by
  have hmono := StrictMonoOn.monotoneOn Real.strictMonoOn_tan
  have hlo_mem : lo ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], lt_of_le_of_lt (hx.1.trans hx.2) hhi_pi⟩
  have hx_mem : x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos, hlo0, hx.1], lt_of_le_of_lt hx.2 hhi_pi⟩
  have hhi_mem : hi ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos, hlo0, hx.1, hx.2], hhi_pi⟩
  have hhi0 : 0 ≤ hi := hlo0.trans (hx.1.trans hx.2)
  have h1 : tlo ≤ Real.tan lo := by
    rw [Real.tan_eq_sin_div_cos, le_div_iff₀ (Real.cos_pos_of_mem_Ioo hlo_mem)]
    exact (mul_le_mul_of_nonneg_left (cos_le_quartic hlo0) htlo0).trans
      (htlo.trans (septic_le_sin hlo0))
  have h2 : Real.tan hi ≤ thi := by
    rw [Real.tan_eq_sin_div_cos, div_le_iff₀ (Real.cos_pos_of_mem_Ioo hhi_mem)]
    exact (sin_le_quintic hhi0).trans
      (hthi.trans (mul_le_mul_of_nonneg_left (sextic_le_cos hhi0) hthi0))
  exact ⟨h1.trans (hmono hlo_mem hx_mem hx.1), (hmono hx_mem hhi_mem hx.2).trans h2⟩

/-- **Penalized corner bound for $m = 5$**: $H_5 < 263 / 1000$, proved via concavity of
$h_5(s) = q_5(s) + (s - \pi) / 50$ and the global tangent bound at $s_5 = (927296 / 10^6) \pi$. -/
theorem cornerPenalizedSup_five_lt : cornerPenalizedSup 5 < 263 / 1000 := by
  have hpi_lo := Real.pi_gt_d20
  have hpi_hi := Real.pi_lt_d20
  let h5 : ℝ → ℝ := fun s ↦ cornerMaxRecipCost 5 s + (s - Real.pi) / 50
  have hh5_conc : ConcaveOn ℝ (Icc 0 (3 * Real.pi / 2)) h5 := by
    have hq := concaveOn_cornerMaxRecipCost (m := 5) (by omega)
    rw [cornerAngleDomain_of_four_le (by omega)] at hq
    exact hq.add ⟨convex_Icc _ _, fun _ _ _ _ _ _ _ _ hab ↦ by
      simp only [smul_eq_mul]; exact (le_of_eq (by linear_combination -(Real.pi / 50) * hab)).ge⟩
  set s5 : ℝ := (927296 / 1000000) * Real.pi
  have hs5_mem : s5 ∈ Icc 0 (3 * Real.pi / 2) :=
    ⟨by dsimp [s5]; positivity, by dsimp [s5]; linarith [Real.pi_pos]⟩
  set a5 := s5 / 4
  set b5 := (3 * Real.pi / 2 - s5) / 4
  have ha5_mem : a5 ∈ Icc (72829 / 100000) (7283 / 10000) := by
    dsimp [a5, s5]; constructor <;> linarith
  have hb5_mem : b5 ∈ Icc (2249 / 5000) (44981 / 100000) := by
    dsimp [b5, s5]; constructor <;> linarith
  have hta := tan_bracket_of_mem_Icc (tlo := 89159 / 100000) (thi := 8919 / 10000)
    (by norm_num) (by norm_num) (by norm_num) ha5_mem (by linarith) (by norm_num) (by norm_num)
  have htb := tan_bracket_of_mem_Icc (tlo := 1207 / 2500) (thi := 48283 / 100000)
    (by norm_num) (by norm_num) (by norm_num) hb5_mem (by linarith) (by norm_num) (by norm_num)
  set F5 := 1 + 2 * Real.tan a5 + 2 * Real.tan b5
  set F5p := (Real.tan a5 ^ 2 - Real.tan b5 ^ 2) / 2
  have hF5_lo : 187439 / 50000 ≤ F5 := by dsimp [F5]; linarith [hta.1, htb.1]
  have hF5_hi : F5 ≤ 187473 / 50000 := by dsimp [F5]; linarith [hta.2, htb.2]
  have hF5_pos : 0 < F5 := by linarith
  have hF5p_lo : 702259899 / 2500000000 ≤ F5p := by dsimp [F5p]; nlinarith [hta.1, htb.2]
  have hF5p_hi : F5p ≤ 56238977 / 200000000 := by dsimp [F5p]; nlinarith [hta.2, htb.1]
  have hh5_deriv : HasDerivAt h5 (-F5p / F5 ^ 2 + 1 / 50) s5 := by
    let G : ℝ → ℝ := fun s ↦ 1 + 2 * Real.tan (s / 4) + 2 * Real.tan ((3 * Real.pi / 2 - s) / 4)
    have hda : HasDerivAt (fun s : ℝ ↦ Real.tan (s / 4))
        ((1 + Real.tan a5 ^ 2) * (1 / 4)) s5 :=
      (hasDerivAt_tan_eq_one_add_sq ⟨by change 0 ≤ a5; linarith [ha5_mem.1],
        by change a5 < Real.pi / 2; linarith [ha5_mem.2]⟩).comp s5
        (by simpa using (hasDerivAt_id s5).div_const 4)
    have hdb : HasDerivAt (fun s : ℝ ↦ Real.tan ((3 * Real.pi / 2 - s) / 4))
        ((1 + Real.tan b5 ^ 2) * ((0 - 1) / 4)) s5 :=
      (hasDerivAt_tan_eq_one_add_sq ⟨by change 0 ≤ b5; linarith [hb5_mem.1],
        by change b5 < Real.pi / 2; linarith [hb5_mem.2]⟩).comp s5
        (((hasDerivAt_const s5 (3 * Real.pi / 2)).sub (hasDerivAt_id s5)).div_const 4)
    have hdG : HasDerivAt G F5p s5 := by
      convert ((hasDerivAt_const s5 (1 : ℝ)).add (hda.const_mul 2)).add (hdb.const_mul 2) using 1
      dsimp [F5p]; ring
    have hev : cornerMaxRecipCost 5 =ᶠ[𝓝 s5] fun s ↦ (G s)⁻¹ := by
      filter_upwards [Ioo_mem_nhds (by dsimp [s5]; linarith : Real.pi / 2 < s5)
        (by dsimp [s5]; linarith : s5 < 3 * Real.pi / 2)] with s hs
      rw [cornerMaxRecipCost_eq_inv_cornerTanCost_of_five_le le_rfl
        ⟨by linarith [Real.pi_pos, hs.1], hs.2.le⟩, cornerTanCost_def]
      split_ifs with hsw
      · exfalso; push_cast at hsw; linarith [hs.1]
      · congr 1; norm_num; rfl
    have hdlin : HasDerivAt (fun s : ℝ ↦ (s - Real.pi) / 50) (1 / 50) s5 := by
      simpa using ((hasDerivAt_id s5).sub (hasDerivAt_const s5 Real.pi)).div_const 50
    exact (hev.hasDerivAt_iff.mpr (HasDerivAt.fun_inv hdG hF5_pos.ne')).add hdlin
  have hderiv_abs : |-F5p / F5 ^ 2 + 1 / 50| ≤ 19 / 1000000 := by
    rw [abs_le, neg_div]
    have hdiv_hi : F5p / F5 ^ 2 ≤ 1 / 50 + 19 / 1000000 :=
      (div_le_div₀ (by norm_num) hF5p_hi (by norm_num)
        (pow_le_pow_left₀ (by norm_num) hF5_lo 2)).trans (by norm_num)
    have hdiv_lo : 1 / 50 - 19 / 1000000 ≤ F5p / F5 ^ 2 :=
      (by norm_num : (1 / 50 - 19 / 1000000 : ℝ) ≤
        702259899 / 2500000000 / (187473 / 50000) ^ 2).trans
        (div_le_div₀ (by linarith) hF5p_lo (sq_pos_of_pos hF5_pos)
          (pow_le_pow_left₀ hF5_pos.le hF5_hi 2))
    constructor <;> linarith
  have hh5_s5 : h5 s5 ≤ (50000 / 187439 : ℝ) + (s5 - Real.pi) / 50 := by
    dsimp [h5]
    rw [cornerMaxRecipCost_eq_inv_cornerTanCost_of_five_le le_rfl hs5_mem, cornerTanCost_def]
    split_ifs with hsw
    · exfalso; push_cast at hsw; dsimp [s5] at hsw; linarith
    · have hF_eq : 1 + 2 * Real.tan (s5 / 4) +
          ((5 : ℕ) - 3 : ℝ) * Real.tan ((3 * Real.pi / 2 - s5) / (2 * ((5 : ℕ) - 3 : ℝ))) =
          F5 := by norm_num; rfl
      rw [hF_eq]
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 187439 / 50000) hF5_lo
      have hval : (187439 / 50000 : ℝ)⁻¹ = 50000 / 187439 := by norm_num
      linarith
  have hle : cornerPenalizedSup 5 ≤ 2625 / 10000 := by
    refine cornerPenalizedSup_le_of_forall (by omega) fun s hs ↦ ?_
    rw [cornerAngleDomain_of_four_le (by omega)] at hs
    have htan_bd : cornerMaxRecipCost 5 s + (s - Real.pi) / 50 ≤
        h5 s5 + (-F5p / F5 ^ 2 + 1 / 50) * (s - s5) :=
      concaveOn_le_tangent hh5_conc hs5_mem hs hh5_deriv
    have habs_s : |s - s5| ≤ 3 * Real.pi / 2 := by
      rw [abs_le]; constructor <;> linarith [hs.1, hs.2, hs5_mem.1, hs5_mem.2]
    have hprod : (-F5p / F5 ^ 2 + 1 / 50) * (s - s5) ≤
        (19 / 1000000) * (3 * Real.pi / 2) :=
      (le_abs_self _).trans <| (abs_mul _ _).le.trans <|
        mul_le_mul hderiv_abs habs_s (abs_nonneg _) (by norm_num)
    have hs5_diff : (s5 - Real.pi) / 50 = (-72704 / 50000000) * Real.pi := by dsimp [s5]; ring
    linarith
  linarith

private lemma add_cube_div_three_le_tan {x : ℝ} (hx : x ∈ Ico 0 (Real.pi / 2)) :
    x + x ^ 3 / 3 ≤ Real.tan x := by
  let f : ℝ → ℝ := fun t ↦ Real.tan t - (t + t ^ 3 / 3)
  have hcont : ContinuousOn f (Ico 0 (Real.pi / 2)) := fun t ht ↦
    ((Real.hasDerivAt_tan (cos_pos_of_mem_Ico ht).ne').continuousAt.sub
      (by fun_prop)).continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Ico 0 (Real.pi / 2))) := by
    rw [interior_Ico]; exact fun t ht ↦ ((Real.hasDerivAt_tan
      (cos_pos_of_mem_Ico ⟨ht.1.le, ht.2⟩).ne').differentiableAt.sub
      (by fun_prop)).differentiableWithinAt
  have hmono : MonotoneOn f (Ico 0 (Real.pi / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 (Real.pi / 2)) hcont hdiff fun t ht ↦ ?_
    rw [interior_Ico] at ht
    have hd : HasDerivAt f ((1 + Real.tan t ^ 2) - (1 + 3 * t ^ 2 / 3)) t :=
      (hasDerivAt_tan_eq_one_add_sq ⟨ht.1.le, ht.2⟩).sub
        ((hasDerivAt_id t).add ((hasDerivAt_pow 3 t).div_const 3))
    rw [hd.deriv]; nlinarith [Real.le_tan ht.1.le ht.2, ht.1]
  have h0 := hmono ⟨le_rfl, by linarith [Real.pi_pos]⟩ hx hx.1
  simp [f] at h0; linarith

/-- **Penalized corner bound for $m \ge 6$**: $H_m < 273 / 1000$. -/
theorem cornerPenalizedSup_lt_of_six_le {m : ℕ} (hm : 6 ≤ m) :
    cornerPenalizedSup m < 273 / 1000 := by
  have hle : cornerPenalizedSup m ≤ 2725 / 10000 := by
    refine cornerPenalizedSup_le_of_forall (by omega) fun s hs ↦ ?_
    rw [cornerAngleDomain_of_four_le (by omega)] at hs
    rw [cornerMaxRecipCost_eq_inv_cornerTanCost_of_five_le (by omega) hs]
    have hD_le : 1 + 3 * Real.pi / 4 + s ^ 3 / 96 ≤ cornerTanCost m s := by
      rw [cornerTanCost_def]; split_ifs with hbranch
      · have hm_ge : (6 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
        have hs0 : s = 0 := by nlinarith [Real.pi_pos, hs.1]
        have hm6 : m = 6 := by
          by_contra hne; have hm7 : 7 ≤ m := by omega
          have : (7 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm7; nlinarith [Real.pi_pos, hs.1]
        subst hs0 hm6
        have harg : (2 * Real.pi - 0) / (2 * ((6 : ℕ) - 2 : ℝ)) = Real.pi / 4 := by
          norm_num; ring
        rw [harg, Real.tan_pi_div_four]; norm_num [Real.tan_zero]; linarith [Real.pi_lt_four]
      · have ht1 := add_cube_div_three_le_tan (x := s / 4)
          ⟨by linarith [hs.1], by linarith [hs.2, Real.pi_pos]⟩
        have hm3_ge : (3 : ℝ) ≤ (m : ℝ) - 3 := by
          have : (6 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm; linarith
        set u := (3 * Real.pi / 2 - s) / (2 * ((m : ℝ) - 3))
        have hu_mem : u ∈ Ico 0 (Real.pi / 2) := ⟨div_nonneg (by linarith [hs.2]) (by linarith),
          by rw [div_lt_iff₀ (by linarith)]; nlinarith [Real.pi_pos, hs.1]⟩
        have ht2 := Real.le_tan hu_mem.1 hu_mem.2
        have heq : ((m : ℝ) - 3) * u = (3 * Real.pi / 2 - s) / 2 := by
          dsimp [u]; field_simp [(by linarith : (m : ℝ) - 3 ≠ 0)]
        nlinarith
    have hD0_pos : 0 < 671 / 200 + s ^ 3 / 96 := by have := hs.1; positivity
    have hinv_le : (cornerTanCost m s)⁻¹ ≤ (671 / 200 + s ^ 3 / 96)⁻¹ :=
      inv_anti₀ hD0_pos (by linarith [Real.pi_gt_d2])
    have hs_lt6 : s ≤ 6 := by linarith [hs.2, Real.pi_lt_four]
    have hquartic : 1 ≤ (3353 / 10000 - s / 50) * (671 / 200 + s ^ 3 / 96) := by
      let L := (980183 / 1250000000 : ℝ) - (121 / 1250000) * (s - 72 / 25)
      let R := (19809 / 1000000 : ℝ) + (1049 / 960000) * (s - 72 / 25) -
        (s - 72 / 25) ^ 2 / 4800
      have hL : 0 ≤ L := by
        rw [show L = (1328663 / 1250000000) * ((6 - s) / 6) +
          (602663 / 1250000000) * (s / 6) by dsimp [L]; ring]; nlinarith [hs.1, hs_lt6]
      have hR : 0 ≤ R := by
        rw [show R = (7467 / 500000) * ((6 - s) / 6) + (84761 / 4000000) * (s / 6) +
          s * (6 - s) / 4800 by dsimp [R]; ring]; nlinarith [hs.1, hs_lt6]
      have hid : (3353 / 10000 - s / 50) * (671 / 200 + s ^ 3 / 96) - 1 =
          L + (s - 72 / 25) ^ 2 * R := by dsimp [L, R]; ring
      nlinarith [sq_nonneg (s - 72 / 25)]
    have hpsi := (div_le_iff₀ hD0_pos).mpr hquartic
    rw [← inv_eq_one_div] at hpsi; linarith [Real.pi_gt_d2]
  linarith

/-- **Piecewise-linear envelope for $H_m$**: for every $m \ge 3$,
$H_m \le 0.2100 + 0.0106 \min(m, 6)$. -/
theorem cornerPenalizedSup_le_envelope {m : ℕ} (hm : 3 ≤ m) :
    cornerPenalizedSup m ≤ 2100 / 10000 + (106 / 10000) * ((min m 6 : ℕ) : ℝ) := by
  rcases lt_or_ge m 6 with hm6 | hm6
  · interval_cases m <;> norm_num <;>
      linarith [cornerPenalizedSup_three_lt, cornerPenalizedSup_four_lt, cornerPenalizedSup_five_lt]
  · rw [Nat.min_eq_right hm6]; norm_num; linarith [cornerPenalizedSup_lt_of_six_le hm6]

/-- **Four-corner reciprocal-cost sum bound**: if four corner
cells have side counts $m_w \ge 3$ and transition exterior-angle sums $s_w \in I_{m_w}$ satisfying
$\sum_{w = 0}^3 s_w = 4\pi$, then
$\sum_{w = 0}^3 q_{m_w}(s_w) \le 0.84 + 0.0106 \sum_{w = 0}^3 \min(m_w, 6)$. -/
theorem sum_cornerMaxRecipCost_le_of_sum_eq_four_pi {m : Fin 4 → ℕ} {s : Fin 4 → ℝ}
    (hm : ∀ w, 3 ≤ m w) (hs : ∀ w, s w ∈ cornerAngleDomain (m w))
    (hsum : ∑ w, s w = 4 * Real.pi) :
    ∑ w, cornerMaxRecipCost (m w) (s w) ≤
      84 / 100 + (106 / 10000) * ∑ w : Fin 4, ((min (m w) 6 : ℕ) : ℝ) := by
  have hsum_ineq := Finset.sum_le_sum fun w (_ : w ∈ (Finset.univ : Finset (Fin 4))) ↦
    (cornerMaxRecipCost_add_le_cornerPenalizedSup (hm w) (hs w)).trans
      (cornerPenalizedSup_le_envelope (hm w))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul] at hsum_ineq
  have hpen_zero : ∑ w : Fin 4, (s w - Real.pi) / 50 = 0 := by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, hsum, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]; ring
  linarith

end PenalizedSupremumAndBounds

end Papers.arxiv_2610_13962
