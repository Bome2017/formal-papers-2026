module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yijia Fang, Hao Huang, "Average pairwise
   Hamming distance of a subset in a hypercube", arXiv:2610.40486,
   https://arxiv.org/abs/2610.40486v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.IntermediateValue

/-!
# Trigonometric Potential Lower Bound

Formalization of the trigonometric potential function $\Phi(u)$ and its sharp piecewise-linear
lower bound $\Phi(u) \ge 8 \max(|u| - 2, 0)$ with equality characterization
$|u| \in \{1, 3, 5\}$, proved by evenness, $4$-shift identity
$\Phi(u) - \Phi(u - 4) = 8(u - 2)$, monotonicity via the second derivative on $[0, 1]$, and the
$\sin v \le v$ bound for $u \ge 1$.

## Main declarations

- `Papers.arxiv_2610_40486.phiPotential`: the trigonometric potential
  $\Phi(u) = u^2 - 1 + \frac{4}{\pi}\cos\frac{\pi u}{2} - \frac{2}{3\pi}\cos^2\frac{\pi u}{2}$.
- `Papers.arxiv_2610_40486.phiPotential_neg`,
  `Papers.arxiv_2610_40486.phiPotential_sub_four`: symmetry and shift identities.
- `Papers.arxiv_2610_40486.phiPotential_nonneg_of_nonneg`,
  `Papers.arxiv_2610_40486.phiPotential_eq_zero_iff_of_nonneg`: non-negativity and unique root
  $u = 1$ on $[0, \infty)$.
- `Papers.arxiv_2610_40486.phiPotential_ge`,
  `Papers.arxiv_2610_40486.phiPotential_eq_iff`: the bound $\Phi(u) \ge 8(|u| - 2)_+$ and
  equality characterization $|u| \in \{1, 3, 5\}$.

## Source correspondence

- `main.tex` (`arXiv:2610.40486v1`):
  - Section 2 (`main.tex:139-162`, ): `phiPotential`,
    `phiPotential_neg`, `phiPotential_sub_four`, `phiPotential_nonneg_of_nonneg`,
    `phiPotential_eq_zero_iff_of_nonneg`, `phiPotential_ge`, `phiPotential_eq_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_40486

section PotentialDefinition

/-- Trigonometric potential function
$\Phi(u) = u^2 - 1 + \frac{4}{\pi}\cos\left(\frac{\pi u}{2}\right) -
\frac{2}{3\pi}\cos^2\left(\frac{\pi u}{2}\right)$. -/
noncomputable def phiPotential (u : ℝ) : ℝ :=
  u ^ 2 - 1 + 4 / Real.pi * Real.cos (Real.pi * u / 2) -
    2 / (3 * Real.pi) * (Real.cos (Real.pi * u / 2)) ^ 2

/-- Definitional unfolding of `phiPotential`. -/
lemma phiPotential_def :
    phiPotential = fun u : ℝ ↦
      u ^ 2 - 1 + 4 / Real.pi * Real.cos (Real.pi * u / 2) -
        2 / (3 * Real.pi) * (Real.cos (Real.pi * u / 2)) ^ 2 := by
  unfold phiPotential
  rfl

/-- Pointwise evaluation of `phiPotential`. -/
@[simp, grind =]
lemma phiPotential_apply (u : ℝ) :
    phiPotential u =
      u ^ 2 - 1 + 4 / Real.pi * Real.cos (Real.pi * u / 2) -
        2 / (3 * Real.pi) * (Real.cos (Real.pi * u / 2)) ^ 2 := by
  unfold phiPotential
  rfl

/-- Evenness of `phiPotential`: $\Phi(-u) = \Phi(u)$. -/
lemma phiPotential_neg (u : ℝ) : phiPotential (-u) = phiPotential u := by
  simp only [phiPotential_apply]
  have hcos : Real.cos (Real.pi * -u / 2) = Real.cos (Real.pi * u / 2) := by
    rw [show Real.pi * -u / 2 = -(Real.pi * u / 2) by ring, Real.cos_neg]
  rw [hcos]
  ring

/-- Absolute-value invariance of `phiPotential`: $\Phi(|u|) = \Phi(u)$. -/
lemma phiPotential_abs (u : ℝ) : phiPotential |u| = phiPotential u := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
  · rw [abs_of_nonpos hu, phiPotential_neg]

/-- Evaluation of `phiPotential` at $u = 1$: $\Phi(1) = 0$. -/
lemma phiPotential_one : phiPotential 1 = 0 := by
  simp [phiPotential_apply]

/-- Shift identity for `phiPotential`: $\Phi(u) - \Phi(u - 4) = 8(u - 2)$. -/
lemma phiPotential_sub_four (u : ℝ) : phiPotential u - phiPotential (u - 4) = 8 * (u - 2) := by
  simp only [phiPotential_apply]
  have hcos : Real.cos (Real.pi * (u - 4) / 2) = Real.cos (Real.pi * u / 2) := by
    rw [show Real.pi * (u - 4) / 2 = Real.pi * u / 2 - 2 * Real.pi by ring,
      Real.cos_sub_two_pi]
  rw [hcos]
  ring

end PotentialDefinition

section LargeArgumentCase

private lemma pi_div_four_mul_phiPotential_eq (u : ℝ) :
    (Real.pi / 4) * phiPotential u =
      (Real.pi * (u - 1) / 2 - Real.sin (Real.pi * (u - 1) / 2)) +
        ((Real.pi * (u - 1) / 2) ^ 2 / Real.pi -
          (Real.sin (Real.pi * (u - 1) / 2)) ^ 2 / 6) := by
  set v : ℝ := Real.pi * (u - 1) / 2
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hu : u = 1 + 2 * v / Real.pi := by
    dsimp [v]
    field_simp [hpi]
    ring
  have hcos : Real.cos (Real.pi * u / 2) = -Real.sin v := by
    rw [show Real.pi * u / 2 = v + Real.pi / 2 by dsimp [v]; ring,
      Real.cos_add_pi_div_two]
  rw [phiPotential_apply, hcos, hu]
  field_simp [hpi]
  ring

private lemma phiPotential_nonneg_of_one_le {u : ℝ} (hu : 1 ≤ u) : 0 ≤ phiPotential u := by
  set v : ℝ := Real.pi * (u - 1) / 2
  have hv : 0 ≤ v := by positivity
  have h1 : 0 ≤ v - Real.sin v := sub_nonneg.mpr (Real.sin_le hv)
  have hsq : (Real.sin v) ^ 2 ≤ v ^ 2 := Real.sin_sq_le_sq
  have hpi6 : Real.pi < 6 := lt_trans Real.pi_lt_four (by norm_num)
  have h2 : 0 ≤ v ^ 2 / Real.pi - (Real.sin v) ^ 2 / 6 := by
    have hsplit : v ^ 2 / Real.pi - (Real.sin v) ^ 2 / 6 =
        (v ^ 2 - (Real.sin v) ^ 2) / 6 + v ^ 2 * (1 / Real.pi - 1 / 6) := by
      field_simp [Real.pi_ne_zero]
      ring
    rw [hsplit]
    have hdiff : 0 ≤ 1 / Real.pi - 1 / 6 := by
      rw [sub_nonneg, one_div_le_one_div (by norm_num) Real.pi_pos]
      exact hpi6.le
    exact add_nonneg (div_nonneg (sub_nonneg.mpr hsq) (by norm_num))
      (mul_nonneg (sq_nonneg v) hdiff)
  have hmul : 0 ≤ (Real.pi / 4) * phiPotential u := by
    rw [pi_div_four_mul_phiPotential_eq]
    exact add_nonneg h1 h2
  exact nonneg_of_mul_nonneg_right hmul (by positivity)

private lemma phiPotential_pos_of_one_lt {u : ℝ} (hu : 1 < u) : 0 < phiPotential u := by
  set v : ℝ := Real.pi * (u - 1) / 2
  have hvpos : 0 < v := by
    dsimp [v]
    exact div_pos (mul_pos Real.pi_pos (sub_pos.mpr hu)) (by norm_num)
  have h1 : 0 ≤ v - Real.sin v := sub_nonneg.mpr (Real.sin_le hvpos.le)
  have hsq : (Real.sin v) ^ 2 ≤ v ^ 2 := Real.sin_sq_le_sq
  have hpi6 : Real.pi < 6 := lt_trans Real.pi_lt_four (by norm_num)
  have hdiff : 0 < 1 / Real.pi - 1 / 6 := by
    rw [sub_pos, one_div_lt_one_div (by norm_num) Real.pi_pos]
    exact hpi6
  have h2 : 0 < v ^ 2 / Real.pi - (Real.sin v) ^ 2 / 6 := by
    have hsplit : v ^ 2 / Real.pi - (Real.sin v) ^ 2 / 6 =
        (v ^ 2 - (Real.sin v) ^ 2) / 6 + v ^ 2 * (1 / Real.pi - 1 / 6) := by
      field_simp [Real.pi_ne_zero]
      ring
    rw [hsplit]
    exact add_pos_of_nonneg_of_pos (div_nonneg (sub_nonneg.mpr hsq) (by norm_num))
      (mul_pos (sq_pos_of_pos hvpos) hdiff)
  have hmul : 0 < (Real.pi / 4) * phiPotential u := by
    rw [pi_div_four_mul_phiPotential_eq]
    exact add_pos_of_nonneg_of_pos h1 h2
  exact pos_of_mul_pos_right hmul (by positivity)

end LargeArgumentCase

section UnitIntervalCase

private noncomputable def dPhi (t : ℝ) : ℝ :=
  2 * t - 2 * Real.sin (Real.pi * t / 2) +
    2 / 3 * Real.cos (Real.pi * t / 2) * Real.sin (Real.pi * t / 2)

private lemma dPhi_zero : dPhi 0 = 0 := by
  simp [dPhi]

private lemma dPhi_one : dPhi 1 = 0 := by
  simp [dPhi]

private noncomputable def Q (c : ℝ) : ℝ :=
  2 * Real.pi / 3 * c ^ 2 - Real.pi * c + (2 - Real.pi / 3)

private lemma Q_eq_completed_square (c : ℝ) :
    Q c = 2 * Real.pi / 3 * (c - 3 / 4) ^ 2 + (2 - 17 * Real.pi / 24) := by
  dsimp [Q]
  ring

private lemma Q_zero_pos : 0 < Q 0 := by
  dsimp [Q]
  linarith [Real.pi_lt_four]

private lemma Q_three_quarters_neg : Q (3 / 4) < 0 := by
  rw [Q_eq_completed_square]
  linarith [Real.pi_gt_three]

private lemma Q_one_neg : Q 1 < 0 := by
  dsimp [Q]
  linarith [Real.pi_gt_three]

private lemma continuous_Q : Continuous Q := by
  unfold Q
  fun_prop

private lemma hasDerivAt_phiPotential (t : ℝ) : HasDerivAt phiPotential (dPhi t) t := by
  rw [phiPotential_def]
  have hθ : HasDerivAt (fun s : ℝ ↦ Real.pi * s / 2) (Real.pi * 1 / 2) t :=
    ((hasDerivAt_id t).const_mul Real.pi).div_const 2
  have hc : HasDerivAt (fun s : ℝ ↦ Real.cos (Real.pi * s / 2))
      (-Real.sin (Real.pi * t / 2) * (Real.pi * 1 / 2)) t := hθ.cos
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 - 1) (((2 : ℕ) : ℝ) * t ^ (2 - 1)) t :=
    (hasDerivAt_pow 2 t).sub_const 1
  have h2 : HasDerivAt (fun s : ℝ ↦ 4 / Real.pi * Real.cos (Real.pi * s / 2))
      (4 / Real.pi * (-Real.sin (Real.pi * t / 2) * (Real.pi * 1 / 2))) t :=
    hc.const_mul (4 / Real.pi)
  have h3 : HasDerivAt (fun s : ℝ ↦ 2 / (3 * Real.pi) * (Real.cos (Real.pi * s / 2)) ^ 2)
      (2 / (3 * Real.pi) *
        (((2 : ℕ) : ℝ) * Real.cos (Real.pi * t / 2) ^ (2 - 1) *
          (-Real.sin (Real.pi * t / 2) * (Real.pi * 1 / 2)))) t :=
    (hc.pow 2).const_mul (2 / (3 * Real.pi))
  refine ((h1.add h2).sub h3).congr_deriv ?_
  dsimp [dPhi]
  field_simp [Real.pi_ne_zero]
  norm_num
  ring

private lemma continuous_phiPotential : Continuous phiPotential := by
  rw [phiPotential_def]
  fun_prop

private lemma hasDerivAt_dPhi (t : ℝ) :
    HasDerivAt dPhi (Q (Real.cos (Real.pi * t / 2))) t := by
  unfold dPhi
  have hθ : HasDerivAt (fun s : ℝ ↦ Real.pi * s / 2) (Real.pi * 1 / 2) t :=
    ((hasDerivAt_id t).const_mul Real.pi).div_const 2
  have hs : HasDerivAt (fun s : ℝ ↦ Real.sin (Real.pi * s / 2))
      (Real.cos (Real.pi * t / 2) * (Real.pi * 1 / 2)) t := hθ.sin
  have hc : HasDerivAt (fun s : ℝ ↦ Real.cos (Real.pi * s / 2))
      (-Real.sin (Real.pi * t / 2) * (Real.pi * 1 / 2)) t := hθ.cos
  have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s) (2 * 1) t :=
    (hasDerivAt_id t).const_mul 2
  have h2 : HasDerivAt (fun s : ℝ ↦ 2 * Real.sin (Real.pi * s / 2))
      (2 * (Real.cos (Real.pi * t / 2) * (Real.pi * 1 / 2))) t :=
    hs.const_mul 2
  have h3 :
      HasDerivAt (fun s : ℝ ↦ 2 / 3 * Real.cos (Real.pi * s / 2) * Real.sin (Real.pi * s / 2))
      ((2 / 3 * (-Real.sin (Real.pi * t / 2) * (Real.pi * 1 / 2))) *
          Real.sin (Real.pi * t / 2) +
        (2 / 3 * Real.cos (Real.pi * t / 2)) *
          (Real.cos (Real.pi * t / 2) * (Real.pi * 1 / 2))) t :=
    (hc.const_mul (2 / 3)).mul hs
  refine ((h1.sub h2).add h3).congr_deriv ?_
  dsimp [Q]
  have htrig : Real.sin (Real.pi * t / 2) ^ 2 = 1 - Real.cos (Real.pi * t / 2) ^ 2 :=
    eq_sub_of_add_eq (Real.sin_sq_add_cos_sq _)
  ring_nf at htrig ⊢
  rw [htrig]
  ring

private lemma continuous_dPhi : Continuous dPhi := by
  unfold dPhi
  fun_prop

private lemma exists_root_Q : ∃ c₀ ∈ Set.Ioo (0 : ℝ) (3 / 4), Q c₀ = 0 := by
  have hivt := intermediate_value_Icc' (a := (0 : ℝ)) (b := 3 / 4) (by norm_num)
    continuous_Q.continuousOn
  have hmem : (0 : ℝ) ∈ Set.Icc (Q (3 / 4)) (Q 0) :=
    ⟨Q_three_quarters_neg.le, Q_zero_pos.le⟩
  rcases hivt hmem with ⟨c₀, hc₀, hQc₀⟩
  refine ⟨c₀, ⟨lt_of_le_of_ne hc₀.1 ?_, lt_of_le_of_ne hc₀.2 ?_⟩, hQc₀⟩
  · rintro rfl
    linarith [Q_zero_pos, hQc₀]
  · intro heq
    rw [heq] at hQc₀
    linarith [Q_three_quarters_neg, hQc₀]

private lemma Q_pos_of_lt {c₀ c : ℝ} (hc₀_mem : c₀ ∈ Set.Ioo (0 : ℝ) (3 / 4))
    (hQc₀ : Q c₀ = 0) (hc : c < c₀) : 0 < Q c := by
  have hsq : (c₀ - 3 / 4) ^ 2 < (c - 3 / 4) ^ 2 := by
    have : 0 < 3 / 4 - c₀ := sub_pos.mpr hc₀_mem.2
    nlinarith
  have hpi : 0 < 2 * Real.pi / 3 := by positivity
  have hdiff : Q c - Q c₀ = 2 * Real.pi / 3 * ((c - 3 / 4) ^ 2 - (c₀ - 3 / 4) ^ 2) := by
    rw [Q_eq_completed_square c, Q_eq_completed_square c₀]
    ring
  nlinarith

private lemma Q_neg_of_gt_le_one {c₀ c : ℝ}
    (hQc₀ : Q c₀ = 0) (hc0 : c₀ < c) (hc1 : c ≤ 1) : Q c < 0 := by
  rcases le_or_gt c (3 / 4) with hc34 | hc34
  · have hsq : (c - 3 / 4) ^ 2 < (c₀ - 3 / 4) ^ 2 := by
      have : 0 ≤ 3 / 4 - c := sub_nonneg.mpr hc34
      nlinarith
    have hpi : 0 < 2 * Real.pi / 3 := by positivity
    have hdiff : Q c - Q c₀ = 2 * Real.pi / 3 * ((c - 3 / 4) ^ 2 - (c₀ - 3 / 4) ^ 2) := by
      rw [Q_eq_completed_square c, Q_eq_completed_square c₀]
      ring
    nlinarith
  · have hsq : (c - 3 / 4) ^ 2 ≤ (1 - 3 / 4) ^ 2 := by
      have : 0 < c - 3 / 4 := sub_pos.mpr hc34
      nlinarith
    have hpi : 0 < 2 * Real.pi / 3 := by positivity
    have hdiff : Q c - Q 1 = 2 * Real.pi / 3 * ((c - 3 / 4) ^ 2 - (1 - 3 / 4) ^ 2) := by
      rw [Q_eq_completed_square c, Q_eq_completed_square 1]
      ring
    have hle : Q c ≤ Q 1 := by nlinarith
    exact lt_of_le_of_lt hle Q_one_neg

private lemma strictAntiOn_cos_half_pi :
    StrictAntiOn (fun t : ℝ ↦ Real.cos (Real.pi * t / 2)) (Set.Icc 0 1) := by
  intro a ha b hb hab
  have ha' : Real.pi * a / 2 ∈ Set.Icc 0 Real.pi := by
    constructor <;> nlinarith [ha.1, ha.2, Real.pi_pos]
  have hb' : Real.pi * b / 2 ∈ Set.Icc 0 Real.pi := by
    constructor <;> nlinarith [hb.1, hb.2, Real.pi_pos]
  have hlt : Real.pi * a / 2 < Real.pi * b / 2 := by
    nlinarith [Real.pi_pos]
  exact Real.strictAntiOn_cos ha' hb' hlt

private lemma exists_inflection_point {c₀ : ℝ} (hc₀ : c₀ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ t₀ ∈ Set.Ioo (0 : ℝ) 1, Real.cos (Real.pi * t₀ / 2) = c₀ := by
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.cos (Real.pi * t / 2)) (Set.Icc 0 1) := by
    fun_prop
  have hivt := intermediate_value_Icc' (a := (0 : ℝ)) (b := 1) (by norm_num) hcont
  have hmem : c₀ ∈ Set.Icc (Real.cos (Real.pi * 1 / 2)) (Real.cos (Real.pi * 0 / 2)) := by
    simp only [mul_one, mul_zero, zero_div, Real.cos_pi_div_two, Real.cos_zero]
    exact ⟨hc₀.1.le, hc₀.2.le⟩
  rcases hivt hmem with ⟨t₀, ht₀, hct₀⟩
  refine ⟨t₀, ⟨lt_of_le_of_ne ht₀.1 ?_, lt_of_le_of_ne ht₀.2 ?_⟩, hct₀⟩
  · rintro rfl
    simp only [mul_zero, zero_div, Real.cos_zero] at hct₀
    linarith [hc₀.2]
  · rintro rfl
    simp only [mul_one, Real.cos_pi_div_two] at hct₀
    linarith [hc₀.1]

private lemma dPhi_neg_on_Ioo_zero_one : ∀ t ∈ Set.Ioo (0 : ℝ) 1, dPhi t < 0 := by
  rcases exists_root_Q with ⟨c₀, hc₀_mem, hQc₀⟩
  have hc₀_unit : c₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hc₀_mem.1, lt_trans hc₀_mem.2 (by norm_num)⟩
  rcases exists_inflection_point hc₀_unit with ⟨t₀, ht₀_mem, ht₀_eq⟩
  have hanti_left : StrictAntiOn dPhi (Set.Icc 0 t₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 t₀) continuous_dPhi.continuousOn ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hasDerivAt_dPhi t).deriv]
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, (lt_trans ht.2 ht₀_mem.2).le⟩
    have ht0_icc : t₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨ht₀_mem.1.le, ht₀_mem.2.le⟩
    have hgt : c₀ < Real.cos (Real.pi * t / 2) := by
      rw [← ht₀_eq]
      exact strictAntiOn_cos_half_pi ht_icc ht0_icc ht.2
    exact Q_neg_of_gt_le_one hQc₀ hgt (Real.cos_le_one _)
  have hmono_right : StrictMonoOn dPhi (Set.Icc t₀ 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc t₀ 1) continuous_dPhi.continuousOn ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hasDerivAt_dPhi t).deriv]
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨(lt_trans ht₀_mem.1 ht.1).le, ht.2.le⟩
    have ht0_icc : t₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨ht₀_mem.1.le, ht₀_mem.2.le⟩
    have hlt : Real.cos (Real.pi * t / 2) < c₀ := by
      rw [← ht₀_eq]
      exact strictAntiOn_cos_half_pi ht0_icc ht_icc ht.1
    exact Q_pos_of_lt hc₀_mem hQc₀ hlt
  intro t ht
  rcases le_or_gt t t₀ with hle | hgt
  · have hlt : dPhi t < dPhi 0 :=
      hanti_left ⟨le_rfl, ht₀_mem.1.le⟩ ⟨ht.1.le, hle⟩ ht.1
    simpa [dPhi_zero] using hlt
  · have hlt : dPhi t < dPhi 1 :=
      hmono_right ⟨hgt.le, ht.2.le⟩ ⟨ht₀_mem.2.le, le_rfl⟩ ht.2
    simpa [dPhi_one] using hlt

private lemma strictAntiOn_phiPotential_Icc_zero_one :
    StrictAntiOn phiPotential (Set.Icc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) continuous_phiPotential.continuousOn ?_
  intro t ht
  rw [interior_Icc] at ht
  rw [(hasDerivAt_phiPotential t).deriv]
  exact dPhi_neg_on_Ioo_zero_one t ht

private lemma phiPotential_pos_of_mem_Ico {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    0 < phiPotential u := by
  have hlt : phiPotential 1 < phiPotential u :=
    strictAntiOn_phiPotential_Icc_zero_one ⟨hu0, hu1.le⟩ ⟨zero_le_one, le_rfl⟩ hu1
  simpa [phiPotential_one] using hlt

end UnitIntervalCase

section MainBounds

/-- Non-negativity of `phiPotential` on $[0, \infty)$: $\Phi(u) \ge 0$ for all $u \ge 0$. -/
theorem phiPotential_nonneg_of_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ phiPotential u := by
  rcases lt_or_ge u 1 with hu1 | hu1
  · exact (phiPotential_pos_of_mem_Ico hu hu1).le
  · exact phiPotential_nonneg_of_one_le hu1

/-- Unique root of `phiPotential` on $[0, \infty)$: for $u \ge 0$, $\Phi(u) = 0 \iff u = 1$. -/
theorem phiPotential_eq_zero_iff_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    phiPotential u = 0 ↔ u = 1 := by
  constructor
  · intro hzero
    rcases lt_trichotomy u 1 with hlt | heq | hgt
    · exact absurd hzero (phiPotential_pos_of_mem_Ico hu hlt).ne'
    · exact heq
    · exact absurd hzero (phiPotential_pos_of_one_lt hgt).ne'
  · rintro rfl
    exact phiPotential_one

/-- Lower bound for `phiPotential`:
$\Phi(u) \ge 8 \max(|u| - 2, 0)$ for all $u \in \mathbb{R}$. -/
theorem phiPotential_ge (u : ℝ) : 8 * max (|u| - 2) 0 ≤ phiPotential u := by
  rw [← phiPotential_abs u]
  set w : ℝ := |u|
  have hw : 0 ≤ w := abs_nonneg u
  rcases le_or_gt w 2 with hw2 | hw2
  · rw [max_eq_right (sub_nonpos.mpr hw2), mul_zero]
    exact phiPotential_nonneg_of_nonneg hw
  · rw [max_eq_left (sub_nonneg.mpr hw2.le)]
    have hshift := phiPotential_sub_four w
    have hnonneg : 0 ≤ phiPotential (w - 4) := by
      rw [← phiPotential_abs (w - 4)]
      exact phiPotential_nonneg_of_nonneg (abs_nonneg _)
    linarith

/-- Equality characterization for `phiPotential_ge`:
$\Phi(u) = 8 \max(|u| - 2, 0) \iff |u| = 1 \lor |u| = 3 \lor |u| = 5$. -/
theorem phiPotential_eq_iff (u : ℝ) :
    phiPotential u = 8 * max (|u| - 2) 0 ↔ |u| = 1 ∨ |u| = 3 ∨ |u| = 5 := by
  rw [← phiPotential_abs u]
  set w : ℝ := |u|
  have hw : 0 ≤ w := abs_nonneg u
  rcases le_or_gt w 2 with hw2 | hw2
  · rw [max_eq_right (sub_nonpos.mpr hw2), mul_zero, phiPotential_eq_zero_iff_of_nonneg hw]
    constructor
    · intro h
      exact Or.inl h
    · rintro (h | h | h)
      · exact h
      · linarith
      · linarith
  · rw [max_eq_left (sub_nonneg.mpr hw2.le)]
    have hshift := phiPotential_sub_four w
    have heq_iff : phiPotential w = 8 * (w - 2) ↔ phiPotential |w - 4| = 0 := by
      rw [phiPotential_abs (w - 4)]
      constructor <;> intro h <;> linarith
    rw [heq_iff, phiPotential_eq_zero_iff_of_nonneg (abs_nonneg _), abs_eq (by norm_num)]
    constructor
    · rintro (h | h)
      · exact Or.inr (Or.inr (by linarith))
      · exact Or.inr (Or.inl (by linarith))
    · rintro (h | h | h)
      · linarith
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)

end MainBounds

end Papers.arxiv_2610_40486
