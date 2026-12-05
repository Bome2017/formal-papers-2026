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

public import Papers.arxiv_2610_13962.Defs
public import Papers.arxiv_2610_13962.FourTransitions
public import Papers.arxiv_2610_13962.MarkedAngleCost

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Finite Coefficient Certificate and Branch-Total Comparisons

This module formalizes Lemma 3.7 (`\label{lem:finite-certificate}`) and the branch-total numerical
comparisons for $26$ variable-radius disks in the unit square:

* **Five-plane constants**: `fivePlaneH1` ($h_1$), `fivePlaneH2` ($h_2$), `fivePlaneC5` ($C_5$),
  `fivePlaneB5` ($B_5$), `fivePlaneA5` ($A_5$), `fivePlaneDeltaStar` ($\delta_*$),
  `fivePlaneDeltaZero` ($\delta_0$), and `fiveTransitionCap` ($V_5$).
* **Old-plane certificate**: $C < 0$, $q_k(m) \le A + B m + C k$ on feasible pairs and
  $\mathcal{F}_{29}$, equality solely at $(5, 0), (6, 0), (4, 4)$, and slack $> 2.8804896149 \cdot
  10^{-5}$ elsewhere.
* **Five-plane certificate**: $B_5 > 0$, $q_k(m) \le A_5 + B_5 m + C_5 k$ for $m \ge 3, k \le 3$
  with equality solely at $(6, 0), (5, 1), (5, 2)$, marked slack $\ge \delta_*$, unmarked saving
  $A_5 + B_5 m - g_m \ge \delta_0 (6 - m)$, and $\delta_* < 2 \delta_0$.
* **Slope, branch, and global bounds**: certified intervals for $g_7 - g_6$, $g_6 - g_5$,
  $V_5 - \delta_*$, $26 A + 148 B + 10 C$, $2 g_5 + 23 g_6$, and $U^2$, plus maximization of
  $0.84 + 0.0106 R + O(R)$ at $R = 18$ with value $U^2$.

## Source correspondence

* `sections/proof.tex`: `\label{lem:finite-certificate}`, `\label{eq:old-plane}`--
  `\label{eq:global-comparison-intervals}`, `\label{eq:T4-bound}`, `\label{eq:V5}`.

-/

public section

namespace Papers.arxiv_2610_13962

open Real Set

/-! ### Section 1: Five-Plane Constants and Algebraic Identities -/

section FivePlaneDefinitions

/-- Tight five-transition value $h_1 = q_1(5) = (1 + 4 \tan(3\pi / 16))^{-1}$. -/
noncomputable def fivePlaneH1 : ℝ := 1 / (1 + 4 * Real.tan (3 * Real.pi / 16))

/-- Definitional unfolding of `fivePlaneH1`. -/
lemma fivePlaneH1_def : fivePlaneH1 = 1 / (1 + 4 * Real.tan (3 * Real.pi / 16)) := by rfl

/-- Identification $q_1(5) = h_1$ at $(m, k) = (5, 1)$. -/
theorem markedRecipCost_one_five_eq_fivePlaneH1 : markedRecipCost 1 5 = fivePlaneH1 := by
  rw [markedRecipCost_one_five, fivePlaneH1_def]

/-- Tight five-transition value $h_2 = q_2(5) = 2 - \sqrt{3}$. -/
noncomputable def fivePlaneH2 : ℝ := 2 - Real.sqrt 3

/-- Definitional unfolding of `fivePlaneH2`. -/
lemma fivePlaneH2_def : fivePlaneH2 = 2 - Real.sqrt 3 := by rfl

/-- Identification $q_2(5) = h_2$ at $(m, k) = (5, 2)$. -/
theorem markedRecipCost_two_five_eq_fivePlaneH2 : markedRecipCost 2 5 = fivePlaneH2 := by
  rw [markedRecipCost_two_five, fivePlaneH2_def]

/-- Mark-count slope $C_5 = h_2 - h_1$ of the five-transition supporting plane. -/
noncomputable def fivePlaneC5 : ℝ := fivePlaneH2 - fivePlaneH1

/-- Definitional unfolding of `fivePlaneC5`. -/
lemma fivePlaneC5_def : fivePlaneC5 = fivePlaneH2 - fivePlaneH1 := by rfl

/-- Side-count slope $B_5 = g_6 - 2 h_1 + h_2$ of the five-transition supporting plane. -/
noncomputable def fivePlaneB5 : ℝ := regularRecipCost 6 - 2 * fivePlaneH1 + fivePlaneH2

/-- Definitional unfolding of `fivePlaneB5`. -/
lemma fivePlaneB5_def : fivePlaneB5 = regularRecipCost 6 - 2 * fivePlaneH1 + fivePlaneH2 := by rfl

/-- Intercept $A_5 = g_6 - 6 B_5$ of the five-transition supporting plane. -/
noncomputable def fivePlaneA5 : ℝ := regularRecipCost 6 - 6 * fivePlaneB5

/-- Definitional unfolding of `fivePlaneA5`. -/
lemma fivePlaneA5_def : fivePlaneA5 = regularRecipCost 6 - 6 * fivePlaneB5 := by rfl

/-- Minimum marked-cell slack $\delta_* = A_5 + 4 B_5 + 3 C_5 - 1 / 4$ on the five-plane. -/
noncomputable def fivePlaneDeltaStar : ℝ :=
  fivePlaneA5 + 4 * fivePlaneB5 + 3 * fivePlaneC5 - 1 / 4

/-- Definitional unfolding of `fivePlaneDeltaStar`. -/
lemma fivePlaneDeltaStar_def :
    fivePlaneDeltaStar = fivePlaneA5 + 4 * fivePlaneB5 + 3 * fivePlaneC5 - 1 / 4 := by rfl

/-- Unmarked pentagon gap $\delta_0 = A_5 + 5 B_5 - g_5$ on the five-plane. -/
noncomputable def fivePlaneDeltaZero : ℝ := fivePlaneA5 + 5 * fivePlaneB5 - regularRecipCost 5

/-- Definitional unfolding of `fivePlaneDeltaZero`. -/
lemma fivePlaneDeltaZero_def :
    fivePlaneDeltaZero = fivePlaneA5 + 5 * fivePlaneB5 - regularRecipCost 5 := by rfl

/-- Aggregate affine cap $V_5 = 26 A_5 + 149 B_5 + 9 C_5$ for the $T = 5$ branch. -/
noncomputable def fiveTransitionCap : ℝ :=
  26 * fivePlaneA5 + 149 * fivePlaneB5 + 9 * fivePlaneC5

/-- Definitional unfolding of `fiveTransitionCap`. -/
lemma fiveTransitionCap_def :
    fiveTransitionCap = 26 * fivePlaneA5 + 149 * fivePlaneB5 + 9 * fivePlaneC5 := by rfl

private lemma markedRecipCost_of_le_four (k : ℕ) {m : ℕ} (hm : m ≤ 4) :
    markedRecipCost k m = regularRecipCost m := by
  rw [markedRecipCost_def, markedTanCost_of_le_four k hm, regularRecipCost_def,
    regularRecipCostReal_def]

private lemma oldPlane_eq_five_zero :
    markedRecipCost 0 5 = oldPlaneA + oldPlaneB * ((5 : ℕ) : ℝ) + oldPlaneC * ((0 : ℕ) : ℝ) := by
  rw [markedRecipCost_zero, oldPlaneA_def, oldPlaneB_def]; push_cast; ring

private lemma oldPlane_eq_six_zero :
    markedRecipCost 0 6 = oldPlaneA + oldPlaneB * ((6 : ℕ) : ℝ) + oldPlaneC * ((0 : ℕ) : ℝ) := by
  rw [markedRecipCost_zero, oldPlaneA_def, oldPlaneB_def]; push_cast; ring

private lemma oldPlane_eq_four_four :
    markedRecipCost 4 4 = oldPlaneA + oldPlaneB * ((4 : ℕ) : ℝ) + oldPlaneC * ((4 : ℕ) : ℝ) := by
  rw [markedRecipCost_four_four, oldPlaneA_def, oldPlaneB_def, oldPlaneC_def]; push_cast; ring

/-- The mark-count coefficient $C = (1 / 4 - 2 g_5 + g_6) / 4$ of the old plane is negative. -/
theorem oldPlaneC_neg : oldPlaneC < 0 := by
  have hlt := regularRecipCost_lt_oldPlane (m := 4) (by omega) (by omega) (by omega)
  have heq := oldPlane_eq_four_four
  rw [regularRecipCost_four] at hlt; rw [markedRecipCost_four_four] at heq
  push_cast at hlt heq; linarith

private lemma fivePlane_eq_six_zero :
    markedRecipCost 0 6 =
      fivePlaneA5 + fivePlaneB5 * ((6 : ℕ) : ℝ) + fivePlaneC5 * ((0 : ℕ) : ℝ) := by
  rw [markedRecipCost_zero, fivePlaneA5_def]; push_cast; ring

private lemma fivePlane_eq_five_one :
    markedRecipCost 1 5 =
      fivePlaneA5 + fivePlaneB5 * ((5 : ℕ) : ℝ) + fivePlaneC5 * ((1 : ℕ) : ℝ) := by
  rw [markedRecipCost_one_five_eq_fivePlaneH1, fivePlaneA5_def, fivePlaneB5_def, fivePlaneC5_def]
  push_cast; ring

private lemma fivePlane_eq_five_two :
    markedRecipCost 2 5 =
      fivePlaneA5 + fivePlaneB5 * ((5 : ℕ) : ℝ) + fivePlaneC5 * ((2 : ℕ) : ℝ) := by
  rw [markedRecipCost_two_five_eq_fivePlaneH2, fivePlaneA5_def, fivePlaneB5_def, fivePlaneC5_def]
  push_cast; ring

/-- **Unmarked cell saving on the five-plane**: for every $m \ge 3$,
$A_5 + B_5 m - g_m \ge \delta_0 (6 - m)$. -/
theorem fivePlane_unmarked_saving {m : ℕ} (hm : 3 ≤ m) :
    fivePlaneDeltaZero * (6 - (m : ℝ)) ≤
      fivePlaneA5 + fivePlaneB5 * (m : ℝ) - regularRecipCost m := by
  have hold := regularRecipCost_le_oldPlane hm
  rw [oldPlaneA_def, oldPlaneB_def] at hold; rw [fivePlaneDeltaZero_def, fivePlaneA5_def]; linarith

private lemma regularRecipCost_le_secant_six_seven {m : ℕ} (hm : 6 ≤ m) :
    regularRecipCost m ≤
      regularRecipCost 6 + ((m - 6 : ℕ) : ℝ) * (regularRecipCost 7 - regularRecipCost 6) := by
  rcases eq_or_lt_of_le hm with rfl | hm6
  · simp
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm6) with rfl | hm7
    · norm_num
    · have hm_mem : (m : ℝ) ∈ Set.Ici (3 : ℝ) := Set.mem_Ici.mpr (by exact_mod_cast (by omega))
      have hm_gt7 : (7 : ℝ) < (m : ℝ) := by exact_mod_cast hm7
      have hslope := strictConcaveOn_regularRecipCostReal.concaveOn.slope_anti_adjacent
        (by norm_num : (6 : ℝ) ∈ Set.Ici 3) hm_mem (by norm_num : (6 : ℝ) < 7) hm_gt7
      rw [show (7 : ℝ) - 6 = 1 by norm_num, div_one, div_le_iff₀ (by linarith)] at hslope
      rw [regularRecipCost_def, regularRecipCost_def, regularRecipCost_def, Nat.cast_sub hm]
      push_cast; nlinarith

end FivePlaneDefinitions

/-! ### Section 2: Radical Identities, Taylor Brackets, and Certified Rational Enclosures -/

section RationalEnclosures

private lemma nonneg_of_deriv_nonneg_Ici (f f' : ℝ → ℝ) (hf0 : f 0 = 0)
    (hd : ∀ t, HasDerivAt f (f' t) t) (hnn : ∀ t > 0, 0 ≤ f' t) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ f x := by
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
      rw [interior_Ici] at ht; rw [(hd t).deriv]; exact hnn t ht
  simpa [hf0] using hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx

private lemma cos_le_quartic {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  suffices 0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x by linarith
  exact nonneg_of_deriv_nonneg_Ici _ _ (by simp)
    (fun t ↦ (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
      ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t))
    (fun _ ht ↦ by linarith [Real.sin_ge_sub_cube ht.le]) hx

private lemma sin_le_quintic {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  suffices 0 ≤ (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x by linarith
  exact nonneg_of_deriv_nonneg_Ici _ _ (by simp)
    (fun t ↦ (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
      ((hasDerivAt_pow 5 t).div_const 120)).sub (Real.hasDerivAt_sin t))
    (fun _ ht ↦ by linarith [cos_le_quartic ht.le]) hx

private lemma sextic_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  suffices 0 ≤ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) by linarith
  exact nonneg_of_deriv_nonneg_Ici _ _ (by simp) (fun t ↦ (Real.hasDerivAt_cos t).sub <|
    (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
      ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720))
    (fun _ ht ↦ by linarith [sin_le_quintic ht.le]) hx

private lemma septic_le_sin {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  suffices 0 ≤ Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040) by linarith
  exact nonneg_of_deriv_nonneg_Ici _ _ (by simp) (fun t ↦ (Real.hasDerivAt_sin t).sub <|
    (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
      ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040))
    (fun _ ht ↦ by linarith [sextic_le_cos ht.le]) hx

private lemma tan_pi_ratio_bounds {p q lo hi tlo thi : ℝ}
    (hc : 0 ≤ p ∧ 0 < q ∧ 0 ≤ lo ∧ hi ≤ 3 / 2 ∧ 0 ≤ tlo ∧ 0 ≤ thi ∧
      lo * q ≤ p * 3.14159265358979323846 ∧ p * 3.14159265358979323847 ≤ hi * q ∧
      tlo * (1 - lo ^ 2 / 2 + lo ^ 4 / 24) ≤ lo - lo ^ 3 / 6 + lo ^ 5 / 120 - lo ^ 7 / 5040 ∧
      hi - hi ^ 3 / 6 + hi ^ 5 / 120 ≤ thi * (1 - hi ^ 2 / 2 + hi ^ 4 / 24 - hi ^ 6 / 720)) :
    tlo ≤ Real.tan (p * Real.pi / q) ∧ Real.tan (p * Real.pi / q) ≤ thi := by
  obtain ⟨hp, hq, hlo0, hhi_le, htlo0, hthi0, halo, hahi, htlo, hthi⟩ := hc
  have hx : p * Real.pi / q ∈ Icc lo hi :=
    ⟨(le_div_iff₀ hq).mpr (halo.trans (mul_le_mul_of_nonneg_left Real.pi_gt_d20.le hp)),
      (div_le_iff₀ hq).mpr ((mul_le_mul_of_nonneg_left Real.pi_lt_d20.le hp).trans hahi)⟩
  have hhi_pi : hi < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hmono := StrictMonoOn.monotoneOn Real.strictMonoOn_tan
  have hlo_mem : lo ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], lt_of_le_of_lt (hx.1.trans hx.2) hhi_pi⟩
  have hx_mem : p * Real.pi / q ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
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

private lemma tan_two_mul_bounds {θ ulo uhi rlo rhi : ℝ}
    (hc : 0 ≤ ulo ∧ uhi < 1 ∧ 0 ≤ rlo ∧ 0 ≤ rhi ∧
      rlo * (1 - ulo ^ 2) ≤ 2 * ulo ∧ 2 * uhi ≤ rhi * (1 - uhi ^ 2))
    (hu : ulo ≤ Real.tan θ ∧ Real.tan θ ≤ uhi) :
    rlo ≤ Real.tan (2 * θ) ∧ Real.tan (2 * θ) ≤ rhi := by
  obtain ⟨hu0, huhi1, hrlo0, hrhi0, hlo, hhi⟩ := hc
  set t := Real.tan θ
  have ht_nn : 0 ≤ t := hu0.trans hu.1
  have h1t : 0 < 1 - t ^ 2 := by nlinarith [hu.2]
  have hsq1 : ulo ^ 2 ≤ t ^ 2 := by nlinarith [hu.1]
  have hsq2 : t ^ 2 ≤ uhi ^ 2 := by nlinarith [hu.2]
  rw [Real.tan_two_mul, le_div_iff₀ h1t, div_le_iff₀ h1t]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left (by linarith : 1 - t ^ 2 ≤ 1 - ulo ^ 2) hrlo0],
    by linarith [mul_le_mul_of_nonneg_left (by linarith : 1 - uhi ^ 2 ≤ 1 - t ^ 2) hrhi0]⟩

private lemma inv_bounds_of_bounds {x xlo xhi rlo rhi : ℝ} (hxlo : 0 < xlo)
    (hx1 : xlo ≤ x) (hx2 : x ≤ xhi) (hlo : rlo * xhi ≤ 1) (hhi : 1 ≤ rhi * xlo) :
    rlo ≤ x⁻¹ ∧ x⁻¹ ≤ rhi := by
  have hx_pos : 0 < x := lt_of_lt_of_le hxlo hx1
  exact ⟨(one_div x ▸ (le_div_iff₀ hx_pos).mpr (by rcases le_or_gt rlo 0 <;> nlinarith)),
    (one_div x ▸ (div_le_iff₀ hx_pos).mpr (by nlinarith))⟩

private lemma sqrt_bounds_of_bounds {x lo hi : ℝ} (hlo0 : 0 ≤ lo) (hhi0 : 0 ≤ hi)
    (hlo : lo ^ 2 ≤ x) (hhi : x ≤ hi ^ 2) : lo ≤ Real.sqrt x ∧ Real.sqrt x ≤ hi :=
  ⟨by rw [← Real.sqrt_sq hlo0]; exact Real.sqrt_le_sqrt hlo,
    by rw [← Real.sqrt_sq hhi0]; exact Real.sqrt_le_sqrt hhi⟩

private lemma tan_pi_div_eight_eq : Real.tan (Real.pi / 8) = Real.sqrt 2 - 1 := by
  set u := Real.tan (Real.pi / 8)
  have hu_pos : 0 < u :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by linarith [Real.pi_pos])
  have hu_lt1 : u < 1 := by
    rw [← Real.tan_pi_div_four]
    exact Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
  have hdbl : 2 * u / (1 - u ^ 2) = 1 := by
    rw [← Real.tan_two_mul, show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.tan_pi_div_four]
  have hmul := (div_eq_iff (by nlinarith : 1 - u ^ 2 ≠ 0)).mp hdbl
  have hsum : u + 1 = Real.sqrt 2 := by
    rw [← show (u + 1) ^ 2 = 2 by linarith, Real.sqrt_sq (by linarith)]
  linarith

private lemma tan_three_pi_div_sixteen_eq :
    Real.tan (3 * Real.pi / 16) = Real.sqrt (4 - 2 * Real.sqrt 2) - Real.sqrt 2 + 1 := by
  set t := Real.tan (3 * Real.pi / 16)
  have ht_pos : 0 < t :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by linarith [Real.pi_pos])
  have ht_lt1 : t < 1 := by
    rw [← Real.tan_pi_div_four]
    exact Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_gt1 : 1 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have ht38 : Real.tan (3 * Real.pi / 8) = Real.sqrt 2 + 1 := by
    rw [show 3 * Real.pi / 8 = Real.pi / 2 - Real.pi / 8 by ring, Real.tan_pi_div_two_sub,
      tan_pi_div_eight_eq]
    exact inv_eq_of_mul_eq_one_right (by linear_combination hsq2)
  have hdbl : (Real.sqrt 2 + 1) * (1 - t ^ 2) = 2 * t := by
    have h := Real.tan_two_mul (x := 3 * Real.pi / 16)
    rw [show 2 * (3 * Real.pi / 16) = 3 * Real.pi / 8 by ring, ht38] at h
    exact ((div_eq_iff (by nlinarith : 1 - t ^ 2 ≠ 0)).mp h.symm).symm
  have hquad : (t + Real.sqrt 2 - 1) ^ 2 = 4 - 2 * Real.sqrt 2 := by
    linear_combination -(Real.sqrt 2 - 1) * hdbl + (2 - t ^ 2) * hsq2
  have hsum : t + Real.sqrt 2 - 1 = Real.sqrt (4 - 2 * Real.sqrt 2) := by
    rw [← hquad, Real.sqrt_sq (by linarith)]
  linarith

private lemma tan_pi_div_five_eq : Real.tan (Real.pi / 5) = Real.sqrt (5 - 2 * Real.sqrt 5) := by
  have hc : Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 4 := Real.cos_pi_div_five
  have hs_pos : 0 < Real.sin (Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have ht_pos : 0 < Real.tan (Real.pi / 5) := by
    rw [Real.tan_eq_sin_div_cos, hc]; positivity
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have ht_sq : Real.tan (Real.pi / 5) ^ 2 = 5 - 2 * Real.sqrt 5 := by
    rw [Real.tan_eq_sin_div_cos, div_pow]
    have h1 := Real.sin_sq_add_cos_sq (Real.pi / 5)
    rw [hc] at h1 ⊢; rw [div_eq_iff (by positivity : ((1 + Real.sqrt 5) / 4) ^ 2 ≠ 0)]
    linear_combination h1 + (Real.sqrt 5 - 1) / 8 * hsq5
  rw [← ht_sq, Real.sqrt_sq ht_pos.le]

private lemma sqrt_three_mem_Ioo :
    17320508075688772935274 / 10 ^ 22 < Real.sqrt 3 ∧
      Real.sqrt 3 < 17320508075688772935275 / 10 ^ 22 :=
  ⟨by rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 17320508075688772935274 / 10 ^ 22)]
      exact Real.sqrt_lt_sqrt (by positivity) (by norm_num),
    by rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 17320508075688772935275 / 10 ^ 22)]
       exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)⟩

private lemma sqrt_two_bounds :
    141421356237309504880168 / 10 ^ 23 ≤ Real.sqrt 2 ∧
      Real.sqrt 2 ≤ 141421356237309504880169 / 10 ^ 23 :=
  sqrt_bounds_of_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma regularRecipCost_three_lt : regularRecipCost 3 < 192451 / 10 ^ 6 := by
  rw [regularRecipCost_three, div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * Real.sqrt 3)]
  nlinarith [sqrt_three_mem_Ioo.1]

private lemma regularRecipCost_six_bounds :
    2886751345948128822545 / 10 ^ 22 ≤ regularRecipCost 6 ∧
      regularRecipCost 6 ≤ 2886751345948128822546 / 10 ^ 22 := by
  rw [regularRecipCost_six, one_div]; have hs := sqrt_three_mem_Ioo
  exact inv_bounds_of_bounds (xlo := 2 * (17320508075688772935274 / 10 ^ 22))
    (xhi := 2 * (17320508075688772935275 / 10 ^ 22))
    (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num)

private lemma fivePlaneH2_mem_Ioo :
    2 - 17320508075688772935275 / 10 ^ 22 < fivePlaneH2 ∧
      fivePlaneH2 < 2 - 17320508075688772935274 / 10 ^ 22 := by
  rw [fivePlaneH2_def]
  exact ⟨by linarith [sqrt_three_mem_Ioo.2], by linarith [sqrt_three_mem_Ioo.1]⟩

private lemma fivePlaneH1_bounds :
    2722781707996708397005 / 10 ^ 22 ≤ fivePlaneH1 ∧
      fivePlaneH1 ≤ 2722781707996708397006 / 10 ^ 22 := by
  rw [fivePlaneH1_def, one_div, tan_three_pi_div_sixteen_eq]; have hs2 := sqrt_two_bounds
  have hrad := sqrt_bounds_of_bounds (x := 4 - 2 * Real.sqrt 2)
    (lo := 108239220029239396879944 / 10 ^ 23) (hi := 108239220029239396879946 / 10 ^ 23)
    (by norm_num) (by norm_num) (by linarith) (by linarith)
  exact inv_bounds_of_bounds
    (xlo := 1 + 4 * (108239220029239396879944 / 10 ^ 23 -
      141421356237309504880169 / 10 ^ 23 + 1))
    (xhi := 1 + 4 * (108239220029239396879946 / 10 ^ 23 -
      141421356237309504880168 / 10 ^ 23 + 1))
    (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num)

private lemma regularRecipCost_five_bounds :
    2752763840942347076414 / 10 ^ 22 ≤ regularRecipCost 5 ∧
      regularRecipCost 5 ≤ 2752763840942347076415 / 10 ^ 22 := by
  rw [regularRecipCost_def, regularRecipCostReal_def, Nat.cast_ofNat, tan_pi_div_five_eq]
  have hs5 := sqrt_bounds_of_bounds (x := 5)
    (lo := 223606797749978969640917 / 10 ^ 23) (hi := 223606797749978969640918 / 10 ^ 23)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ht5 := sqrt_bounds_of_bounds (x := 5 - 2 * Real.sqrt 5)
    (lo := 72654252800536088589545 / 10 ^ 23) (hi := 72654252800536088589548 / 10 ^ 23)
    (by norm_num) (by norm_num) (by linarith) (by linarith)
  exact inv_bounds_of_bounds (xlo := 5 * (72654252800536088589545 / 10 ^ 23))
    (xhi := 5 * (72654252800536088589548 / 10 ^ 23))
    (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num)

private lemma regularRecipCost_seven_bounds :
    29664591379600 / 10 ^ 14 ≤ regularRecipCost 7 ∧
      regularRecipCost 7 ≤ 29664591379611 / 10 ^ 14 := by
  have h224 := tan_pi_ratio_bounds (p := 1) (q := 224) (lo := 14024967203525 / 10 ^ 15)
    (hi := 14024967203526 / 10 ^ 15) (tlo := 14025886844852 / 10 ^ 15)
    (thi := 14025886844855 / 10 ^ 15) (by norm_num)
  have h112 := tan_two_mul_bounds (rlo := 28057293274802 / 10 ^ 15)
    (rhi := 28057293274809 / 10 ^ 15) (by norm_num) h224
  have h56 := tan_two_mul_bounds (rlo := 56158795410741 / 10 ^ 15)
    (rhi := 56158795410756 / 10 ^ 15) (by norm_num) h112
  have h28 := tan_two_mul_bounds (rlo := 112672939900093 / 10 ^ 15)
    (rhi := 112672939900125 / 10 ^ 15) (by norm_num) h56
  have h14 := tan_two_mul_bounds (rlo := 228243474390112 / 10 ^ 15)
    (rhi := 228243474390179 / 10 ^ 15) (by norm_num) h28
  have h7 := tan_two_mul_bounds (rlo := 481574618807439 / 10 ^ 15)
    (rhi := 481574618807597 / 10 ^ 15) (by norm_num) h14
  rw [show (2 : ℝ) * (2 * (2 * (2 * (2 * (1 * Real.pi / 224))))) = Real.pi / 7 by ring] at h7
  rw [regularRecipCost_def, regularRecipCostReal_def, Nat.cast_ofNat]
  exact inv_bounds_of_bounds (xlo := 7 * (481574618807439 / 10 ^ 15))
    (xhi := 7 * (481574618807597 / 10 ^ 15))
    (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num)

private lemma markedRecipCost_one_six_bounds :
    2818780 / 10 ^ 7 ≤ markedRecipCost 1 6 ∧ markedRecipCost 1 6 ≤ 2818821 / 10 ^ 7 := by
  have ht := tan_pi_ratio_bounds (p := 3) (q := 20) (lo := 4712388 / 10 ^ 7)
    (hi := 4712389 / 10 ^ 7) (tlo := 5095166 / 10 ^ 7) (thi := 5095267 / 10 ^ 7) (by norm_num)
  rw [markedRecipCost_def, markedTanCost_of_five_le 1 (by omega),
    show (4 - ((1 : ℕ) : ℝ)) * Real.pi / (4 * (((6 : ℕ) : ℝ) - ((1 : ℕ) : ℝ))) =
      3 * Real.pi / 20 by push_cast; ring]
  exact inv_bounds_of_bounds (xlo := 1 + 5 * (5095166 / 10 ^ 7))
    (xhi := 1 + 5 * (5095267 / 10 ^ 7))
    (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by norm_num) (by norm_num)

private lemma markedRecipCost_three_five_bounds :
    2612038 / 10 ^ 7 ≤ markedRecipCost 3 5 ∧ markedRecipCost 3 5 ≤ 2612039 / 10 ^ 7 := by
  have hs2 := sqrt_two_bounds
  rw [markedRecipCost_def, markedTanCost_of_five_le 3 (by omega),
    show (4 - ((3 : ℕ) : ℝ)) * Real.pi / (4 * (((5 : ℕ) : ℝ) - ((3 : ℕ) : ℝ))) =
      Real.pi / 8 by push_cast; ring, tan_pi_div_eight_eq]
  exact inv_bounds_of_bounds (xlo := 3 + 2 * (14142135 / 10 ^ 7 - 1))
    (xhi := 3 + 2 * (14142136 / 10 ^ 7 - 1))
    (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by norm_num) (by norm_num)

private lemma markedRecipCost_two_six_bounds :
    2734590 / 10 ^ 7 ≤ markedRecipCost 2 6 ∧ markedRecipCost 2 6 ≤ 2734591 / 10 ^ 7 := by
  have hs2 := sqrt_two_bounds
  rw [markedRecipCost_def, markedTanCost_of_five_le 2 (by omega),
    show (4 - ((2 : ℕ) : ℝ)) * Real.pi / (4 * (((6 : ℕ) : ℝ) - ((2 : ℕ) : ℝ))) =
      Real.pi / 8 by push_cast; ring, tan_pi_div_eight_eq]
  exact inv_bounds_of_bounds (xlo := 2 + 4 * (14142135 / 10 ^ 7 - 1))
    (xhi := 2 + 4 * (14142136 / 10 ^ 7 - 1))
    (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by norm_num) (by norm_num)

private lemma markedRecipCost_three_six_bounds :
    2628916 / 10 ^ 7 ≤ markedRecipCost 3 6 ∧ markedRecipCost 3 6 ≤ 2628918 / 10 ^ 7 := by
  have ht := tan_pi_ratio_bounds (p := 1) (q := 12) (lo := 2617993 / 10 ^ 7)
    (hi := 2617994 / 10 ^ 7) (tlo := 2679489 / 10 ^ 7) (thi := 2679493 / 10 ^ 7) (by norm_num)
  rw [markedRecipCost_def, markedTanCost_of_five_le 3 (by omega),
    show (4 - ((3 : ℕ) : ℝ)) * Real.pi / (4 * (((6 : ℕ) : ℝ) - ((3 : ℕ) : ℝ))) =
      1 * Real.pi / 12 by push_cast; ring]
  exact inv_bounds_of_bounds (xlo := 3 + 3 * (2679489 / 10 ^ 7))
    (xhi := 3 + 3 * (2679493 / 10 ^ 7))
    (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by norm_num) (by norm_num)

end RationalEnclosures

/-! ### Section 3: Certified Interval Bounds and the $T = 4$ Balanced Maximum -/

section IntervalTheorems

/-- Certified interval enclosure $0.01206798542659390 < B_5 < 0.01206798542659392$. -/
theorem fivePlaneB5_mem_Ioo :
    1206798542659390 / 10 ^ 17 < fivePlaneB5 ∧ fivePlaneB5 < 1206798542659392 / 10 ^ 17 := by
  rw [fivePlaneB5_def]; have hg6 := regularRecipCost_six_bounds; have hh1 := fivePlaneH1_bounds
  have hh2 := fivePlaneH2_mem_Ioo; exact ⟨by linarith, by linarith⟩

/-- Strict positivity $B_5 > 0$ of the five-plane side-count slope. -/
theorem fivePlaneB5_pos : 0 < fivePlaneB5 := by linarith [fivePlaneB5_mem_Ioo.1]

/-- Certified interval enclosure $0.0015522286359806639 < \delta_* < 0.0015522286359806640$. -/
theorem fivePlaneDeltaStar_mem_Ioo :
    15522286359806639 / 10 ^ 19 < fivePlaneDeltaStar ∧
      fivePlaneDeltaStar < 15522286359806640 / 10 ^ 19 := by
  rw [fivePlaneDeltaStar_def, fivePlaneA5_def, fivePlaneB5_def, fivePlaneC5_def]
  have hg6 := regularRecipCost_six_bounds; have hh1 := fivePlaneH1_bounds
  have hh2 := fivePlaneH2_mem_Ioo; exact ⟨by linarith, by linarith⟩

/-- Lower bound $\delta_* > 0.00155222863598066$ (`\label{eq:delta-star}`). -/
theorem fivePlaneDeltaStar_gt : 155222863598066 / 10 ^ 17 < fivePlaneDeltaStar := by
  linarith [fivePlaneDeltaStar_mem_Ioo.1]

/-- Certified interval enclosure $0.0013307650739842652 < \delta_0 < 0.0013307650739842654$. -/
theorem fivePlaneDeltaZero_mem_Ioo :
    13307650739842652 / 10 ^ 19 < fivePlaneDeltaZero ∧
      fivePlaneDeltaZero < 13307650739842654 / 10 ^ 19 := by
  rw [fivePlaneDeltaZero_def, fivePlaneA5_def, fivePlaneB5_def]
  have hg5 := regularRecipCost_five_bounds; have hg6 := regularRecipCost_six_bounds
  have hh1 := fivePlaneH1_bounds; have hh2 := fivePlaneH2_mem_Ioo; exact ⟨by linarith, by linarith⟩

/-- Lower bound $\delta_0 > 0.00133076507398426$ (`\label{eq:delta-zero}`). -/
theorem fivePlaneDeltaZero_gt : 133076507398426 / 10 ^ 17 < fivePlaneDeltaZero := by
  linarith [fivePlaneDeltaZero_mem_Ioo.1]

/-- Certified interval enclosure
$0.0011093015119878664 < 2 \delta_0 - \delta_* < 0.0011093015119878670$. -/
theorem two_mul_fivePlaneDeltaZero_sub_deltaStar_mem_Ioo :
    11093015119878664 / 10 ^ 19 < 2 * fivePlaneDeltaZero - fivePlaneDeltaStar ∧
      2 * fivePlaneDeltaZero - fivePlaneDeltaStar < 11093015119878670 / 10 ^ 19 := by
  have hd0 := fivePlaneDeltaZero_mem_Ioo; have hds := fivePlaneDeltaStar_mem_Ioo
  exact ⟨by linarith, by linarith⟩

/-- Strict gap comparison $\delta_* < 2 \delta_0$. -/
theorem fivePlaneDeltaStar_lt_two_mul_deltaZero : fivePlaneDeltaStar < 2 * fivePlaneDeltaZero := by
  linarith [two_mul_fivePlaneDeltaZero_sub_deltaStar_mem_Ioo.1]

/-- Certified slope interval $0.00797077920 < g_7 - g_6 < 0.00797077921$
(`\label{eq:slope-intervals}`). -/
theorem regularRecipCost_seven_sub_six_mem_Ioo :
    797077920 / 10 ^ 11 < regularRecipCost 7 - regularRecipCost 6 ∧
      regularRecipCost 7 - regularRecipCost 6 < 797077921 / 10 ^ 11 := by
  have hg6 := regularRecipCost_six_bounds; have hg7 := regularRecipCost_seven_bounds
  exact ⟨by linarith, by linarith⟩

/-- Certified slope interval $0.01339875050 < g_6 - g_5 < 0.01339875051$
(`\label{eq:slope-intervals}`). -/
theorem regularRecipCost_six_sub_five_mem_Ioo :
    1339875050 / 10 ^ 11 < regularRecipCost 6 - regularRecipCost 5 ∧
      regularRecipCost 6 - regularRecipCost 5 < 1339875051 / 10 ^ 11 := by
  have hg5 := regularRecipCost_five_bounds; have hg6 := regularRecipCost_six_bounds
  exact ⟨by linarith, by linarith⟩

/-- Five-transition total cap bound $V_5 - \delta_* < 7.380565$ (`\label{eq:final-intervals}`). -/
theorem fiveTransitionCap_sub_deltaStar_lt :
    fiveTransitionCap - fivePlaneDeltaStar < 7380565 / 10 ^ 6 := by
  rw [fiveTransitionCap_def, fivePlaneDeltaStar_def, fivePlaneA5_def, fivePlaneB5_def,
    fivePlaneC5_def]
  have hg6 := regularRecipCost_six_bounds; have hh1 := fivePlaneH1_bounds
  linarith [fivePlaneH2_mem_Ioo.2]

/-- Six-transition affine total bound $26 A + 148 B + 10 C < 7.368670$
(`\label{eq:final-intervals}`). -/
theorem sixTransitionAffine_lt :
    26 * oldPlaneA + 148 * oldPlaneB + 10 * oldPlaneC < 7368670 / 10 ^ 6 := by
  rw [oldPlaneA_def, oldPlaneB_def, oldPlaneC_def]
  linarith [regularRecipCost_five_bounds.2, regularRecipCost_six_bounds.2]

/-- Multi-corner constant enclosure $4 < 2 g_5 + 23 g_6 < 7.190081$
(`\label{eq:global-comparison-intervals}`). -/
theorem multiCornerConst_mem_Ioo :
    4 < 2 * regularRecipCost 5 + 23 * regularRecipCost 6 ∧
      2 * regularRecipCost 5 + 23 * regularRecipCost 6 < 7190081 / 10 ^ 6 := by
  have hg5 := regularRecipCost_five_bounds; have hg6 := regularRecipCost_six_bounds
  exact ⟨by linarith, by linarith⟩

/-- Squared global upper-bound enclosure $7.38165296 < U^2 < 7.38165297$
(`\label{eq:global-comparison-intervals}`). -/
theorem upperBound26Sq_mem_Ioo :
    738165296 / 10 ^ 8 < upperBound26Sq ∧ upperBound26Sq < 738165297 / 10 ^ 8 := by
  rw [upperBound26Sq_def, div_eq_mul_inv (11 : ℝ)]; have hs := sqrt_three_mem_Ioo
  have hinv := inv_bounds_of_bounds (x := Real.sqrt 3)
    (rlo := 57735026918 / 10 ^ 11) (rhi := 57735026920 / 10 ^ 11)
    (xlo := 17320508075688772935274 / 10 ^ 22) (xhi := 17320508075688772935275 / 10 ^ 22)
    (by norm_num) hs.1.le hs.2.le (by norm_num) (by norm_num)
  exact ⟨by linarith, by linarith⟩

/-- At $R = 18$, the $T = 4$ balanced total $0.84 + 0.0106 R + O(R)$ equals
$U^2 = \frac{2577}{2500} + \frac{11}{\sqrt{3}}$ (`\label{eq:T4-bound}`). -/
theorem fourTransition_balanced_eighteen_eq :
    84 / 100 + (106 / 10000) * (18 : ℝ) + ordinaryBalancedBound 18 = upperBound26Sq := by
  rw [ordinaryBalancedBound_def, upperBound26Sq_def]; norm_num [regularRecipCost_six]; ring

/-- For every $12 \le R \le 24$, the $T = 4$ balanced total satisfies
$0.84 + 0.0106 R + O(R) \le U^2$ (`\label{eq:T4-bound}`). -/
theorem fourTransition_balanced_le_upperBound26Sq {R : ℕ} (hR₁ : 12 ≤ R) (hR₂ : R ≤ 24) :
    84 / 100 + (106 / 10000) * (R : ℝ) + ordinaryBalancedBound R ≤ upperBound26Sq := by
  rw [← fourTransition_balanced_eighteen_eq]
  have hs76 := regularRecipCost_seven_sub_six_mem_Ioo.2
  have hs65 := regularRecipCost_six_sub_five_mem_Ioo.1
  interval_cases R <;>
    simp only [ordinaryBalancedBound_def, Nat.reduceLeDiff, ↓reduceIte, Nat.reduceAdd,
      Nat.reduceSub, Nat.cast_ofNat, Nat.cast_zero] <;> linarith

end IntervalTheorems

/-! ### Section 4: Old-Plane and Five-Plane Inequalities, Equalities, and Slacks -/

section PlaneCertificates

private lemma oldPlane_slack_gt_of_feasible {m k : ℕ} (h : IsFeasibleSideMarkPair m k)
    (h50 : ¬(m = 5 ∧ k = 0)) (h60 : ¬(m = 6 ∧ k = 0)) (h44 : ¬(m = 4 ∧ k = 4)) :
    28804896149 / 10 ^ 15 <
      oldPlaneA + oldPlaneB * (m : ℝ) + oldPlaneC * (k : ℝ) - markedRecipCost k m := by
  rw [isFeasibleSideMarkPair_iff] at h; obtain ⟨hm, hk_min, hk4⟩ := h
  have hk_le4 : k ≤ 4 := le_trans hk_min (min_le_left 4 m)
  rcases eq_or_ne k 4 with rfl | hkne4
  · exfalso; exact h44 ⟨hk4 rfl, rfl⟩
  have hk3 : k ≤ 3 := by omega
  have hg5 := regularRecipCost_five_bounds; have hg6 := regularRecipCost_six_bounds
  rcases eq_or_lt_of_le hm with rfl | hm4
  · rw [markedRecipCost_of_le_four k (by omega), oldPlaneA_def, oldPlaneB_def, oldPlaneC_def]
    have hk_r : (k : ℝ) ≤ 3 := by exact_mod_cast hk3
    push_cast; nlinarith [regularRecipCost_three_lt, oldPlaneC_neg]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm4) with rfl | hm5
  · rw [markedRecipCost_of_le_four k le_rfl, regularRecipCost_four, oldPlaneA_def, oldPlaneB_def,
      oldPlaneC_def]
    have hk_r : (k : ℝ) ≤ 3 := by exact_mod_cast hk3
    push_cast; nlinarith
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm5) with rfl | hm6
  · interval_cases k
    · exfalso; exact h50 ⟨rfl, rfl⟩
    · rw [markedRecipCost_one_five_eq_fivePlaneH1, oldPlaneA_def, oldPlaneB_def, oldPlaneC_def]
      push_cast; linarith [fivePlaneH1_bounds.2]
    · rw [markedRecipCost_two_five_eq_fivePlaneH2, oldPlaneA_def, oldPlaneB_def, oldPlaneC_def]
      push_cast; linarith [fivePlaneH2_mem_Ioo.2]
    · rw [oldPlaneA_def, oldPlaneB_def, oldPlaneC_def]
      push_cast; linarith [markedRecipCost_three_five_bounds.2]
  · have hm_ge6 : 6 ≤ m := Nat.succ_le_of_lt hm6
    have hm_cast : (m : ℝ) = 6 + ((m - 6 : ℕ) : ℝ) := by rw [Nat.cast_sub hm_ge6]; push_cast; ring
    have ht0 : (0 : ℝ) ≤ ((m - 6 : ℕ) : ℝ) := Nat.cast_nonneg _
    interval_cases k
    · have hm_ne6 : m ≠ 6 := fun h6 ↦ h60 ⟨h6, rfl⟩
      have ht1 : (1 : ℝ) ≤ ((m - 6 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m - 6)
      have hsec := regularRecipCost_le_secant_six_seven hm_ge6
      rw [markedRecipCost_zero, hm_cast, oldPlaneA_def, oldPlaneB_def]
      push_cast; nlinarith [regularRecipCost_seven_bounds.2]
    · have hsec := markedRecipCost_secant_le (by omega) hm_ge6
      rw [markedRecipCost_one_five_eq_fivePlaneH1] at hsec
      rw [hm_cast, oldPlaneA_def, oldPlaneB_def, oldPlaneC_def]
      push_cast; nlinarith [fivePlaneH1_bounds.1, markedRecipCost_one_six_bounds.2]
    · have hsec := markedRecipCost_secant_le (by omega) hm_ge6
      rw [markedRecipCost_two_five_eq_fivePlaneH2] at hsec
      rw [hm_cast, oldPlaneA_def, oldPlaneB_def, oldPlaneC_def]
      push_cast; nlinarith [fivePlaneH2_mem_Ioo.1, markedRecipCost_two_six_bounds.2]
    · have hsec := markedRecipCost_secant_le (by omega) hm_ge6
      rw [hm_cast, oldPlaneA_def, oldPlaneB_def, oldPlaneC_def]
      push_cast; nlinarith [markedRecipCost_three_five_bounds.1, markedRecipCost_three_six_bounds.2]

/-- **Old-plane inequality**: for every feasible side-mark pair $(m, k)$,
$q_k(m) \le A + B m + C k$ (`\label{eq:old-plane}`). -/
theorem markedRecipCost_le_oldPlane {m k : ℕ} (h : IsFeasibleSideMarkPair m k) :
    markedRecipCost k m ≤ oldPlaneA + oldPlaneB * (m : ℝ) + oldPlaneC * (k : ℝ) := by
  by_cases h50 : m = 5 ∧ k = 0
  · rcases h50 with ⟨rfl, rfl⟩; exact oldPlane_eq_five_zero.le
  by_cases h60 : m = 6 ∧ k = 0
  · rcases h60 with ⟨rfl, rfl⟩; exact oldPlane_eq_six_zero.le
  by_cases h44 : m = 4 ∧ k = 4
  · rcases h44 with ⟨rfl, rfl⟩; exact oldPlane_eq_four_four.le
  linarith [oldPlane_slack_gt_of_feasible h h50 h60 h44]

/-- **Old-plane inequality on $\mathcal{F}_{29}$**: for every $(m, k) \in \mathcal{F}_{29}$,
$q_k(m) \le A + B m + C k$ (`\label{eq:old-plane}`). -/
theorem markedRecipCost_le_oldPlane_of_feasible29 {m k : ℕ} (h : IsFeasibleSideMarkPair29 m k) :
    markedRecipCost k m ≤ oldPlaneA + oldPlaneB * (m : ℝ) + oldPlaneC * (k : ℝ) :=
  markedRecipCost_le_oldPlane h.isFeasibleSideMarkPair

/-- **Old-plane minimum non-tight slack**: for every $(m, k) \in \mathcal{F}_{29}$ other than
$(5, 0)$, $(6, 0)$, and $(4, 4)$, the slack $A + B m + C k - q_k(m)$ strictly exceeds
$2.8804896149 \times 10^{-5}$. -/
theorem oldPlane_slack_gt {m k : ℕ} (h : IsFeasibleSideMarkPair29 m k)
    (h50 : ¬(m = 5 ∧ k = 0)) (h60 : ¬(m = 6 ∧ k = 0)) (h44 : ¬(m = 4 ∧ k = 4)) :
    28804896149 / 10 ^ 15 <
      oldPlaneA + oldPlaneB * (m : ℝ) + oldPlaneC * (k : ℝ) - markedRecipCost k m :=
  oldPlane_slack_gt_of_feasible h.isFeasibleSideMarkPair h50 h60 h44

/-- **Old-plane tight locus**: on $\mathcal{F}_{29}$, equality $q_k(m) = A + B m + C k$ holds if
and only if $(m, k) \in \{(5, 0), (6, 0), (4, 4)\}$. -/
theorem markedRecipCost_eq_oldPlane_iff {m k : ℕ} (h : IsFeasibleSideMarkPair29 m k) :
    markedRecipCost k m = oldPlaneA + oldPlaneB * (m : ℝ) + oldPlaneC * (k : ℝ) ↔
      (m = 5 ∧ k = 0) ∨ (m = 6 ∧ k = 0) ∨ (m = 4 ∧ k = 4) := by
  refine ⟨fun heq ↦ by_contra fun hnot ↦ ?_, ?_⟩
  · have hslack := oldPlane_slack_gt h (fun h50 ↦ hnot (Or.inl h50))
      (fun h60 ↦ hnot (Or.inr (Or.inl h60))) (fun h44 ↦ hnot (Or.inr (Or.inr h44)))
    linarith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact oldPlane_eq_five_zero
    · exact oldPlane_eq_six_zero
    · exact oldPlane_eq_four_four

private lemma fivePlaneC5_neg : fivePlaneC5 < 0 := by
  rw [fivePlaneC5_def]; linarith [fivePlaneH2_mem_Ioo.2, fivePlaneH1_bounds.1]

/-- **Marked slack on the five-plane**: for $m \ge 3$ and $1 \le k \le 3$ with
$(m, k) \notin \{(5, 1), (5, 2)\}$,
$A_5 + B_5 m + C_5 k - q_k(m) \ge \delta_*$ (`\label{eq:delta-star}`). -/
theorem fivePlane_marked_slack_ge_deltaStar {m k : ℕ} (hm : 3 ≤ m) (hk1 : 1 ≤ k) (hk3 : k ≤ 3)
    (h51 : ¬(m = 5 ∧ k = 1)) (h52 : ¬(m = 5 ∧ k = 2)) :
    fivePlaneDeltaStar ≤
      fivePlaneA5 + fivePlaneB5 * (m : ℝ) + fivePlaneC5 * (k : ℝ) - markedRecipCost k m := by
  have hk_r : (k : ℝ) ≤ 3 := by exact_mod_cast hk3
  have hC5 := fivePlaneC5_neg
  rcases eq_or_lt_of_le hm with rfl | hm4
  · rw [markedRecipCost_of_le_four k (by omega), fivePlaneDeltaStar_def]
    push_cast; nlinarith [regularRecipCost_three_lt, fivePlaneB5_mem_Ioo.2]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm4) with rfl | hm5
  · rw [markedRecipCost_of_le_four k le_rfl, regularRecipCost_four, fivePlaneDeltaStar_def]
    push_cast; nlinarith
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm5) with rfl | hm6
  · interval_cases k
    · exfalso; exact h51 ⟨rfl, rfl⟩
    · exfalso; exact h52 ⟨rfl, rfl⟩
    · rw [fivePlaneDeltaStar_def]
      push_cast; linarith [fivePlaneB5_mem_Ioo.1, markedRecipCost_three_five_bounds.2]
  · have hm_ge6 : 6 ≤ m := Nat.succ_le_of_lt hm6
    have hm_cast : (m : ℝ) = 6 + ((m - 6 : ℕ) : ℝ) := by rw [Nat.cast_sub hm_ge6]; push_cast; ring
    have ht0 : (0 : ℝ) ≤ ((m - 6 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hg6 := regularRecipCost_six_bounds; have hh1 := fivePlaneH1_bounds
    have hh2 := fivePlaneH2_mem_Ioo
    have hds := fivePlaneDeltaStar_mem_Ioo.2; have hB5 := fivePlaneB5_mem_Ioo.1
    interval_cases k
    · have hsec := markedRecipCost_secant_le (by omega) hm_ge6
      rw [markedRecipCost_one_five_eq_fivePlaneH1] at hsec
      rw [hm_cast, fivePlaneA5_def, fivePlaneC5_def]
      push_cast; nlinarith [markedRecipCost_one_six_bounds.2]
    · have hsec := markedRecipCost_secant_le (by omega) hm_ge6
      rw [markedRecipCost_two_five_eq_fivePlaneH2] at hsec
      rw [hm_cast, fivePlaneA5_def, fivePlaneC5_def]
      push_cast; nlinarith [markedRecipCost_two_six_bounds.2]
    · have hsec := markedRecipCost_secant_le (by omega) hm_ge6
      rw [hm_cast, fivePlaneA5_def, fivePlaneC5_def]
      push_cast; nlinarith [markedRecipCost_three_five_bounds.1, markedRecipCost_three_six_bounds.2]

private lemma fivePlane_lt_of_ne {m k : ℕ} (hm : 3 ≤ m) (hk : k ≤ 3)
    (h60 : ¬(m = 6 ∧ k = 0)) (h51 : ¬(m = 5 ∧ k = 1)) (h52 : ¬(m = 5 ∧ k = 2)) :
    markedRecipCost k m < fivePlaneA5 + fivePlaneB5 * (m : ℝ) + fivePlaneC5 * (k : ℝ) := by
  rcases eq_or_ne k 0 with rfl | hkne0
  · rw [markedRecipCost_zero]
    rcases le_or_gt m 6 with hm6 | hm7
    · have hm_lt6 : (m : ℝ) ≤ 5 := by exact_mod_cast (by omega : m ≤ 5)
      have hsav := fivePlane_unmarked_saving hm
      push_cast; nlinarith [fivePlaneDeltaZero_gt]
    · have hm_ge6 : 6 ≤ m := by omega
      have hm_cast : (m : ℝ) = 6 + ((m - 6 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hm_ge6]; push_cast; ring
      have ht1 : (1 : ℝ) ≤ ((m - 6 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m - 6)
      have hsec := regularRecipCost_le_secant_six_seven hm_ge6
      rw [hm_cast, fivePlaneA5_def]
      push_cast; nlinarith [fivePlaneB5_mem_Ioo.1, regularRecipCost_seven_sub_six_mem_Ioo.2]
  · linarith [fivePlane_marked_slack_ge_deltaStar hm (by omega) hk h51 h52, fivePlaneDeltaStar_gt]

/-- **Five-plane inequality**: for every $m \ge 3$ and $0 \le k \le 3$,
$q_k(m) \le A_5 + B_5 m + C_5 k$ (`\label{eq:five-plane}`). -/
theorem markedRecipCost_le_fivePlane {m k : ℕ} (hm : 3 ≤ m) (hk : k ≤ 3) :
    markedRecipCost k m ≤ fivePlaneA5 + fivePlaneB5 * (m : ℝ) + fivePlaneC5 * (k : ℝ) := by
  by_cases h60 : m = 6 ∧ k = 0
  · rcases h60 with ⟨rfl, rfl⟩; exact fivePlane_eq_six_zero.le
  by_cases h51 : m = 5 ∧ k = 1
  · rcases h51 with ⟨rfl, rfl⟩; exact fivePlane_eq_five_one.le
  by_cases h52 : m = 5 ∧ k = 2
  · rcases h52 with ⟨rfl, rfl⟩; exact fivePlane_eq_five_two.le
  exact (fivePlane_lt_of_ne hm hk h60 h51 h52).le

private lemma fivePlane_lt_of_feasible29 {m k : ℕ} (h : IsFeasibleSideMarkPair29 m k)
    (hk : k ≤ 3) (h60 : ¬(m = 6 ∧ k = 0)) (h51 : ¬(m = 5 ∧ k = 1))
    (h52 : ¬(m = 5 ∧ k = 2)) :
    markedRecipCost k m < fivePlaneA5 + fivePlaneB5 * (m : ℝ) + fivePlaneC5 * (k : ℝ) :=
  fivePlane_lt_of_ne (isFeasibleSideMarkPair29_iff.mp h).1 hk h60 h51 h52

/-- **Five-plane tight locus**: for $3 \le m \le 29$ and $0 \le k \le 3$, equality
$q_k(m) = A_5 + B_5 m + C_5 k$ holds if and only if $(m, k) \in \{(6, 0), (5, 1), (5, 2)\}$. -/
theorem markedRecipCost_eq_fivePlane_iff {m k : ℕ} (hm : 3 ≤ m) (hm29 : m ≤ 29) (hk : k ≤ 3) :
    markedRecipCost k m = fivePlaneA5 + fivePlaneB5 * (m : ℝ) + fivePlaneC5 * (k : ℝ) ↔
      (m = 6 ∧ k = 0) ∨ (m = 5 ∧ k = 1) ∨ (m = 5 ∧ k = 2) := by
  have hfeas : IsFeasibleSideMarkPair29 m k :=
    isFeasibleSideMarkPair29_iff.mpr ⟨hm, hm29, le_min (by omega) (by omega), by omega⟩
  refine ⟨fun heq ↦ by_contra fun hnot ↦ ?_, ?_⟩
  · have hlt := fivePlane_lt_of_feasible29 hfeas hk (fun h60 ↦ hnot (Or.inl h60))
      (fun h51 ↦ hnot (Or.inr (Or.inl h51))) (fun h52 ↦ hnot (Or.inr (Or.inr h52)))
    linarith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact fivePlane_eq_six_zero
    · exact fivePlane_eq_five_one
    · exact fivePlane_eq_five_two

end PlaneCertificates

end Papers.arxiv_2610_13962
