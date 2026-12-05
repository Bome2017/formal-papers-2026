module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Arne Decadt, Yanni Dong, Tao
   Hu, Quanyu Tang, "On the maximum product of distances of diameter $2$ point sets",
   arXiv:2603.07088, https://arxiv.org/abs/2603.07088. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_07088.Defs
public import Papers.arxiv_2603_07088.PerturbedPolygon

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# General Odd-Frequency Triangular-Wave Perturbations

Formalizes the "Other odd frequencies" remark of `arXiv:2603.07088`:

For any odd frequency $m$, the radial perturbation $g_m(\theta) = \mathrm{tri}(m\theta)$ defines
a perturbed $n$-gon `pertConfigFreq m t n` that remains diameter-$2$ feasible for all even
$n \ge 8$ and $0 \le t \le \frac{1}{2(m+1)n}$.

## Main declarations

- `Papers.arxiv_2603_07088.gPerturbFreq`, `gPerturbFreq_def`: odd-frequency wave
  $\mathrm{tri}(m\theta)$
- `Papers.arxiv_2603_07088.pertConfigFreq`, `pertConfigFreq_def`: perturbed configuration
- `Papers.arxiv_2603_07088.isDiamTwoFeasible_pertConfigFreq_of_le`,
  `exists_pertAmp_isDiamTwoFeasible_pertConfigFreq`: diameter-$2$ feasibility for even $n \ge 8$

## Source correspondence

- `paper.tex`, `arXiv:2603.07088`: Section 5 (Remark: Other odd
  frequencies)

## Formalization Notes

None.
-/

public section

open Filter Set Finset Complex Real
open scoped Topology BigOperators

namespace Papers.arxiv_2603_07088

/-! ### General Odd Frequencies (Remark: Other Odd Frequencies) -/

/-- General odd-frequency triangular-wave perturbation $g_m(\theta) = \mathrm{tri}(m\theta)$. -/
noncomputable def gPerturbFreq (m : ℕ) (θ : ℝ) : ℝ :=
  tri ((m : ℝ) * θ)

theorem gPerturbFreq_def (m : ℕ) (θ : ℝ) : gPerturbFreq m θ = tri ((m : ℝ) * θ) := by rfl

/-- General odd-frequency perturbed $n$-gon $z_k = (1 + t \, \mathrm{tri}(m \theta_k)) \zeta_k$. -/
noncomputable def pertConfigFreq (m : ℕ) (t : ℝ) (n : ℕ) (k : Fin n) : ℂ :=
  ((1 + t * gPerturbFreq m (pertAngle n k) : ℝ) : ℂ) * rootsOfUnity n k

theorem pertConfigFreq_def (m : ℕ) (t : ℝ) (n : ℕ) (k : Fin n) :
    pertConfigFreq m t n k =
      ((1 + t * gPerturbFreq m (pertAngle n k) : ℝ) : ℂ) * rootsOfUnity n k := by rfl

theorem abs_gPerturbFreq_le_one (m : ℕ) (θ : ℝ) : |gPerturbFreq m θ| ≤ 1 := by
  rw [gPerturbFreq_def]; exact abs_tri_le_one _

theorem gPerturbFreq_add_two_pi (m : ℕ) (θ : ℝ) :
    gPerturbFreq m (θ + 2 * Real.pi) = gPerturbFreq m θ := by
  rw [gPerturbFreq_def, gPerturbFreq_def,
    show (m : ℝ) * (θ + 2 * Real.pi) = (m : ℝ) * θ + ((m : ℤ) : ℝ) * (2 * Real.pi) by
      push_cast; ring,
    tri_add_int_mul_two_pi]

theorem gPerturbFreq_add_int_mul_two_pi (m : ℕ) (θ : ℝ) (k : ℤ) :
    gPerturbFreq m (θ + k * (2 * Real.pi)) = gPerturbFreq m θ := by
  rw [gPerturbFreq_def, gPerturbFreq_def,
    show (m : ℝ) * (θ + k * (2 * Real.pi)) =
      (m : ℝ) * θ + (((m : ℤ) * k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
    tri_add_int_mul_two_pi]

/-- Antipodal antisymmetry of $g_m(\theta) = \mathrm{tri}(m\theta)$ for odd $m$:
$g_m(\theta + \pi) = -g_m(\theta)$. -/
theorem gPerturbFreq_add_pi_of_odd {m : ℕ} (hm : Odd m) (θ : ℝ) :
    gPerturbFreq m (θ + Real.pi) = -gPerturbFreq m θ := by
  obtain ⟨q, rfl⟩ := hm
  rw [gPerturbFreq_def, gPerturbFreq_def,
    show ((2 * q + 1 : ℕ) : ℝ) * (θ + Real.pi) =
      (((2 * q + 1 : ℕ) : ℝ) * θ + Real.pi) + (q : ℤ) * (2 * Real.pi) by push_cast; ring,
    tri_add_int_mul_two_pi, tri_add_pi]

/-- Circular Lipschitz bound for $g_m(\theta) = \mathrm{tri}(m\theta)$:
$|g_m(\theta) - g_m(\varphi)| \le \frac{2m}{\pi} d(\theta, \varphi)$. -/
theorem abs_gPerturbFreq_sub_le (m : ℕ) (θ φ : ℝ) :
    |gPerturbFreq m θ - gPerturbFreq m φ| ≤ (2 * (m : ℝ) / Real.pi) * circDist θ φ := by
  rw [gPerturbFreq_def, gPerturbFreq_def]
  calc |tri ((m : ℝ) * θ) - tri ((m : ℝ) * φ)|
      ≤ 2 / Real.pi * circDist ((m : ℝ) * θ) ((m : ℝ) * φ) := abs_tri_sub_le _ _
    _ ≤ 2 / Real.pi * ((m : ℝ) * circDist θ φ) :=
        mul_le_mul_of_nonneg_left (circDist_natCast_mul_le m θ φ) (by positivity)
    _ = (2 * (m : ℝ) / Real.pi) * circDist θ φ := by ring

private theorem norm_sq_pertConfigFreq_sub (m : ℕ) (t : ℝ) (n : ℕ) (i j : Fin n) :
    ‖pertConfigFreq m t n i - pertConfigFreq m t n j‖ ^ 2 =
      (1 + t * gPerturbFreq m (pertAngle n i)) ^ 2 +
        (1 + t * gPerturbFreq m (pertAngle n j)) ^ 2 -
      2 * (1 + t * gPerturbFreq m (pertAngle n i)) *
        (1 + t * gPerturbFreq m (pertAngle n j)) *
        Real.cos (circDist (pertAngle n i) (pertAngle n j)) := by
  set r₁ := 1 + t * gPerturbFreq m (pertAngle n i)
  set r₂ := 1 + t * gPerturbFreq m (pertAngle n j)
  set θ₁ := pertAngle n i; set θ₂ := pertAngle n j
  rw [pertConfigFreq_def, pertConfigFreq_def, rootsOfUnity_eq_exp_pertAngle,
    rootsOfUnity_eq_exp_pertAngle, cos_circDist θ₁ θ₂]
  have hfactor : ((r₁ : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I) -
        (r₂ : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I)) =
      Complex.exp ((θ₂ : ℂ) * Complex.I) *
        ((r₁ : ℂ) * Complex.exp (((θ₁ - θ₂ : ℝ) : ℂ) * Complex.I) - (r₂ : ℂ)) := by
    rw [mul_sub, mul_left_comm, ← Complex.exp_add,
      show (θ₂ : ℂ) * Complex.I + ((θ₁ - θ₂ : ℝ) : ℂ) * Complex.I = (θ₁ : ℂ) * Complex.I by
        push_cast; ring]
    ring
  rw [hfactor, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero,
    Complex.sub_im, Complex.mul_im, add_zero]
  linear_combination r₁ ^ 2 * Real.sin_sq_add_cos_sq (θ₁ - θ₂)

private theorem pertConfigFreq_term1_le {α : ℝ} (hα0 : 0 ≤ α) (hα_pi : α ≤ Real.pi / 2) :
    -4 * Real.sin (α / 2) ^ 2 ≤ -(3 / 4) * α ^ 2 := by
  have hα_lt : α ≤ 1.6 := hα_pi.trans (by linarith [Real.pi_lt_d2])
  have hx1 : α / 2 ≤ 1 := by linarith
  have hx_nn : 0 ≤ α / 2 - (α / 2) ^ 3 / 6 := by nlinarith [sq_nonneg (α / 2)]
  have hsq_sin := pow_le_pow_left₀ hx_nn (Real.sin_ge_sub_cube (by positivity)) 2
  have hexp_sq : (α / 2 - (α / 2) ^ 3 / 6) ^ 2 = α ^ 2 / 4 - α ^ 4 / 48 + α ^ 6 / 2304 := by
    ring
  have hα4 : α ^ 4 ≤ 3 * α ^ 2 := by
    have : α ^ 2 ≤ 3 := by nlinarith
    nlinarith [sq_nonneg α]
  have h6_nn : 0 ≤ α ^ 6 / 2304 := by positivity
  linarith

private theorem pertConfigFreq_term2_le {m n : ℕ} {t α a b : ℝ}
    (hn_pos : 0 < (n : ℝ)) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / (2 * ((m : ℝ) + 1) * n))
    (hα0 : 0 ≤ α) (hα_ge : 2 * Real.pi / n ≤ α)
    (hab_lip : |a - b| ≤ (2 * (m : ℝ) / Real.pi) * α) :
    2 * t * (a - b) * (1 + Real.cos α) ≤ 2 / 9 * α ^ 2 := by
  set Lm : ℝ := 2 * (m : ℝ) / Real.pi
  have hLm_nn : 0 ≤ Lm := by positivity
  have hcos1 : 0 ≤ 1 + Real.cos α := by linarith [Real.neg_one_le_cos α]
  have hcos2 : 1 + Real.cos α ≤ 2 := by linarith [Real.cos_le_one α]
  have h1 : 2 * t * (a - b) * (1 + Real.cos α) ≤ 4 * t * Lm * α := by
    have h2 : 2 * t * (a - b) * (1 + Real.cos α) ≤
        2 * t * (Lm * α) * (1 + Real.cos α) := by
      gcongr; exact (le_abs_self _).trans hab_lip
    have h3 : 2 * t * (Lm * α) * (1 + Real.cos α) ≤ 2 * t * (Lm * α) * 2 := by gcongr
    linarith
  have hinv_n : (1 : ℝ) / n ≤ α / (2 * Real.pi) := by
    rw [div_le_div_iff₀ hn_pos Real.two_pi_pos]
    nlinarith [(div_le_iff₀ hn_pos).mp hα_ge]
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have htLm : 4 * t * Lm ≤ 2 / 9 * α := calc 4 * t * Lm
      ≤ 4 * (1 / (2 * ((m : ℝ) + 1) * n)) * (2 * (m : ℝ) / Real.pi) := by gcongr
    _ = (4 * ((m : ℝ) / ((m : ℝ) + 1)) / Real.pi) * (1 / n) := by
        field_simp [hn_pos.ne', Real.pi_ne_zero, show (m : ℝ) + 1 ≠ 0 by positivity]
    _ ≤ (4 * 1 / 3) * (α / (2 * Real.pi)) := by
        gcongr; exact (div_le_one (by positivity)).mpr (by linarith)
    _ = 2 / (3 * Real.pi) * α := by ring
    _ ≤ 2 / 9 * α := by gcongr; nlinarith
  calc 2 * t * (a - b) * (1 + Real.cos α) ≤ 4 * t * Lm * α := h1
    _ ≤ (2 / 9 * α) * α := by gcongr
    _ = 2 / 9 * α ^ 2 := by ring

private theorem pertConfigFreq_term3_le {m n : ℕ} {t α a b : ℝ}
    (hm1 : 1 ≤ m) (hn : 8 ≤ n) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / (2 * ((m : ℝ) + 1) * n))
    (ha_bd : |a| ≤ 1) (hb_bd : |b| ≤ 1)
    (hab_lip : |a - b| ≤ (2 * (m : ℝ) / Real.pi) * α) :
    t ^ 2 * ((a - b) ^ 2 + 2 * (1 - Real.cos α) * (a * b)) ≤ 1 / 100 * α ^ 2 := by
  set Lm : ℝ := 2 * (m : ℝ) / Real.pi
  have hLm_nn : 0 ≤ Lm := by positivity
  have hsq_ab : (a - b) ^ 2 ≤ (Lm * α) ^ 2 := by
    rw [← sq_abs (a - b)]; exact pow_le_pow_left₀ (abs_nonneg _) hab_lip 2
  have h1_cos_le : 1 - Real.cos α ≤ α ^ 2 / 2 := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := α)]
  have hab1 : a * b ≤ 1 := (le_abs_self _).trans
    ((abs_mul a b).symm ▸ (mul_le_mul ha_bd hb_bd (abs_nonneg _) zero_le_one).trans_eq
      (one_mul 1))
  have hprod : 2 * (1 - Real.cos α) * (a * b) ≤ α ^ 2 :=
    (mul_le_mul_of_nonneg_left hab1 (by linarith [Real.cos_le_one α])).trans (by linarith)
  have htLm_le : t * Lm ≤ 1 / 24 := by
    have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
    have hpi3 : 3 < Real.pi := Real.pi_gt_three
    calc t * Lm
        ≤ (1 / (2 * ((m : ℝ) + 1) * n)) * (2 * (m : ℝ) / Real.pi) := by gcongr
      _ = ((m : ℝ) / ((m : ℝ) + 1)) / (Real.pi * n) := by
          field_simp [Real.pi_ne_zero, show (n : ℝ) ≠ 0 by positivity,
            show (m : ℝ) + 1 ≠ 0 by positivity]
      _ ≤ 1 / (3 * 8) := by
          gcongr
          exact (div_le_one (by positivity)).mpr (by linarith)
      _ = 1 / 24 := by norm_num
  have ht_le : t ≤ 1 / 32 := by
    have hm1_r : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
    have hden : (32 : ℝ) ≤ 2 * ((m : ℝ) + 1) * n := by nlinarith
    exact ht1.trans
      ((one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 32) hden).trans_eq (by norm_num))
  have htLm2 : (t * Lm) ^ 2 ≤ (1 / 24 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) htLm_le 2
  have ht2 : t ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := pow_le_pow_left₀ ht0 ht_le 2
  calc t ^ 2 * ((a - b) ^ 2 + 2 * (1 - Real.cos α) * (a * b))
      ≤ t ^ 2 * (Lm ^ 2 * α ^ 2 + α ^ 2) := by
        gcongr; linarith [show (Lm * α) ^ 2 = Lm ^ 2 * α ^ 2 by ring]
    _ = ((t * Lm) ^ 2 + t ^ 2) * α ^ 2 := by ring
    _ ≤ ((1 / 24 : ℝ) ^ 2 + (1 / 32 : ℝ) ^ 2) * α ^ 2 := by gcongr
    _ ≤ 1 / 100 * α ^ 2 := by nlinarith [sq_nonneg α]

/-- Remark (`Other odd frequencies`): for any odd frequency `m`, even `n ≥ 8`, and small
perturbation amplitude `0 ≤ t ≤ 1 / (2 * (m + 1) * n)`, the generalized configuration
`pertConfigFreq m t n` is diameter-`2` feasible. -/
theorem isDiamTwoFeasible_pertConfigFreq_of_le {m n : ℕ} (hm : Odd m) (heven : Even n)
    (hn : 8 ≤ n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / (2 * ((m : ℝ) + 1) * n)) :
    IsDiamTwoFeasible (pertConfigFreq m t n) := by
  rw [isDiamTwoFeasible_iff]
  intro i j
  obtain ⟨p, hp_eq⟩ := heven
  have hn_pos : (0 : ℝ) < n := by positivity
  have hm_pos : 1 ≤ m := by obtain ⟨q, rfl⟩ := hm; omega
  have ht_third : t ≤ 1 / 3 := by
    have hden : (3 : ℝ) ≤ 2 * ((m : ℝ) + 1) * n := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
      have : (8 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    exact ht1.trans ((one_div_le_one_div_of_le (by norm_num) hden).trans_eq (by norm_num))
  set θ₁ := pertAngle n i; set θ₂ := pertAngle n j
  obtain ⟨k, hk⟩ := exists_int_circDist_eq θ₁ θ₂
  set z_int : ℤ := (i : ℤ) - (j : ℤ) + k * (n : ℤ)
  set s : ℕ := z_int.natAbs
  have hd_eq : circDist θ₁ θ₂ = 2 * Real.pi * (s : ℝ) / n := by
    rw [hk]; dsimp [θ₁, θ₂]; rw [pertAngle_def, pertAngle_def]
    have hcast : 2 * Real.pi * (i : ℕ) / n - 2 * Real.pi * (j : ℕ) / n +
        (k : ℝ) * (2 * Real.pi) = 2 * Real.pi * (z_int : ℝ) / n := by
      dsimp [z_int]; push_cast; field_simp [hn_pos.ne']
    rw [hcast, abs_div, abs_mul, abs_of_pos Real.two_pi_pos, abs_of_pos hn_pos,
      ← Int.cast_abs, Int.abs_eq_natAbs]; rfl
  have hs_le : s ≤ p := by
    have hle := circDist_le_pi θ₁ θ₂
    rw [hd_eq, div_le_iff₀ hn_pos] at hle
    have hnm : (n : ℝ) = 2 * (p : ℝ) := by exact_mod_cast (by omega : n = 2 * p)
    have hpi_le : Real.pi * (2 * (s : ℝ)) ≤ Real.pi * (2 * (p : ℝ)) := calc
      Real.pi * (2 * (s : ℝ)) = 2 * Real.pi * (s : ℝ) := by ring
      _ ≤ Real.pi * (n : ℝ) := hle
      _ = Real.pi * (2 * (p : ℝ)) := by rw [hnm]
    exact (Nat.cast_le (α := ℝ)).mp (by linarith [(mul_le_mul_iff_right₀ Real.pi_pos).mp hpi_le])
  suffices hsq : ‖pertConfigFreq m t n i - pertConfigFreq m t n j‖ ^ 2 ≤ 4 by
    have h2 : ‖pertConfigFreq m t n i - pertConfigFreq m t n j‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by linarith
    exact ((sq_le_sq.mp h2).trans (by norm_num)).trans'
      (by rw [abs_of_nonneg (norm_nonneg _)])
  rw [norm_sq_pertConfigFreq_sub]
  by_cases hs_anti : s = p
  · have hcos_anti : Real.cos (circDist θ₁ θ₂) = -1 := by
      have hp_pos : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
      rw [hd_eq, hs_anti, show (n : ℝ) = 2 * (p : ℝ) by exact_mod_cast (by omega : n = 2 * p),
        show 2 * Real.pi * (p : ℝ) / (2 * (p : ℝ)) = Real.pi by field_simp [hp_pos], Real.cos_pi]
    have hz_eq : z_int = (p : ℤ) ∨ z_int = -(p : ℤ) := by
      have : (z_int.natAbs : ℤ) = (p : ℤ) := by exact_mod_cast hs_anti
      rcases Int.natAbs_eq z_int with h | h <;> omega
    have hθ_anti : ∃ q : ℤ, θ₂ = θ₁ + Real.pi + q * (2 * Real.pi) := by
      have hnm : (n : ℝ) = 2 * (p : ℝ) := by exact_mod_cast (by omega : n = 2 * p)
      rcases hz_eq with h | h
      · refine ⟨k - 1, ?_⟩
        have hj : (j : ℝ) = (i : ℝ) + (k : ℝ) * n - p := by
          exact_mod_cast (by dsimp [z_int] at h; omega)
        dsimp [θ₂, θ₁]; rw [pertAngle_def, pertAngle_def, hj]
        push_cast; field_simp [hn_pos.ne']; rw [hnm]; ring
      · refine ⟨k, ?_⟩
        have hj : (j : ℝ) = (i : ℝ) + (k : ℝ) * n + p := by
          exact_mod_cast (by dsimp [z_int] at h; omega)
        dsimp [θ₂, θ₁]; rw [pertAngle_def, pertAngle_def, hj]
        field_simp [hn_pos.ne']; rw [hnm]; ring
    obtain ⟨q, hq⟩ := hθ_anti
    have hg_anti : gPerturbFreq m θ₂ = -gPerturbFreq m θ₁ := by
      rw [hq, gPerturbFreq_add_int_mul_two_pi, gPerturbFreq_add_pi_of_odd hm]
    rw [show pertAngle n i = θ₁ from rfl, show pertAngle n j = θ₂ from rfl, hcos_anti, hg_anti]
    linarith [show (1 + t * gPerturbFreq m θ₁) ^ 2 + (1 + t * -gPerturbFreq m θ₁) ^ 2 -
      2 * (1 + t * gPerturbFreq m θ₁) * (1 + t * -gPerturbFreq m θ₁) * (-1) = 4 by ring]
  · set a := gPerturbFreq m θ₁
    set r₁ := 1 + t * a
    set r₂ := 1 + t * gPerturbFreq m θ₂
    have ha_bd : |a| ≤ 1 := abs_gPerturbFreq_le_one m θ₁
    have hg2_bd : |gPerturbFreq m θ₂| ≤ 1 := abs_gPerturbFreq_le_one m θ₂
    have hr1_pos : 0 ≤ r₁ := by nlinarith [(abs_le.mp ha_bd).1]
    have hr2_pos : 0 ≤ r₂ := by nlinarith [(abs_le.mp hg2_bd).1]
    have hr1_le : r₁ ≤ 4 / 3 := by nlinarith [(abs_le.mp ha_bd).2]
    have hr2_le : r₂ ≤ 4 / 3 := by nlinarith [(abs_le.mp hg2_bd).2]
    by_cases h2s : 2 * s ≤ p
    · have hd_le_half : circDist θ₁ θ₂ ≤ Real.pi / 2 := by
        rw [hd_eq, div_le_iff₀ hn_pos]
        have h2s_real : 2 * (s : ℝ) ≤ p := by exact_mod_cast h2s
        have hnm : (n : ℝ) = 2 * (p : ℝ) := by exact_mod_cast (by omega : n = 2 * p)
        rw [hnm]; nlinarith [Real.pi_pos]
      have hcos_nonneg : 0 ≤ Real.cos (circDist θ₁ θ₂) := Real.cos_nonneg_of_mem_Icc
        ⟨(circDist_nonneg _ _).trans' (by linarith [Real.pi_pos]), hd_le_half⟩
      have hprod_nn : 0 ≤ 2 * r₁ * r₂ * Real.cos (circDist θ₁ θ₂) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hr1_pos) hr2_pos) hcos_nonneg
      nlinarith
    · set ℓ : ℕ := p - s
      have hℓ1 : 1 ≤ ℓ := by omega
      have hℓ4 : 4 * ℓ < n := by omega
      set ψ : ℝ := θ₂ - Real.pi
      set b := gPerturbFreq m ψ
      have hgj : gPerturbFreq m θ₂ = -b := by
        dsimp [b, ψ]
        conv_lhs => rw [show θ₂ = (θ₂ - Real.pi) + Real.pi by ring]
        exact gPerturbFreq_add_pi_of_odd hm _
      set α : ℝ := Real.pi - circDist θ₁ θ₂
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
      have hα_eq : α = 2 * Real.pi * (ℓ : ℝ) / n := by
        dsimp [α]; rw [hd_eq, Nat.cast_sub (by omega : s ≤ p)]
        have hnm : (n : ℝ) = 2 * (p : ℝ) := by exact_mod_cast (by omega : n = 2 * p)
        rw [hnm]; field_simp [hp_pos.ne']
      have hα_nonneg : 0 ≤ α := by rw [hα_eq]; positivity
      have hα_le_half_pi : α ≤ Real.pi / 2 := by
        rw [hα_eq, div_le_div_iff₀ hn_pos (by norm_num)]
        have : 4 * (ℓ : ℝ) ≤ n := by exact_mod_cast hℓ4.le
        nlinarith [Real.pi_pos]
      have hα_ge_two_pi_div_n : 2 * Real.pi / n ≤ α := by
        rw [hα_eq]
        exact div_le_div_of_nonneg_right
          (le_mul_of_one_le_right Real.two_pi_pos.le (by exact_mod_cast hℓ1)) hn_pos.le
      have hcos_d : Real.cos (circDist θ₁ θ₂) = -Real.cos α := by
        rw [show circDist θ₁ θ₂ = Real.pi - α by dsimp [α]; ring, Real.cos_pi_sub]
      have hcirc_psi : circDist θ₁ ψ = α := by
        rw [circDist_def]
        have hcos_psi : Real.cos (θ₁ - ψ) = Real.cos α := by
          rw [show θ₁ - ψ = (θ₁ - θ₂) + Real.pi by dsimp [ψ]; ring,
            Real.cos_add_pi, ← cos_circDist, hcos_d, neg_neg]
        rw [hcos_psi, Real.arccos_cos hα_nonneg (hα_le_half_pi.trans (by linarith [Real.pi_pos]))]
      have hab_lip : |a - b| ≤ (2 * (m : ℝ) / Real.pi) * α := by
        dsimp [a, b]; simpa [hcirc_psi] using abs_gPerturbFreq_sub_le m θ₁ ψ
      have hb_bd : |b| ≤ 1 := abs_gPerturbFreq_le_one m ψ
      have hr2_eq : r₂ = 1 - t * b := by dsimp [r₂]; rw [hgj]; ring
      have hexpand : r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos (circDist θ₁ θ₂) - 4 =
          -4 * Real.sin (α / 2) ^ 2 + 2 * t * (a - b) * (1 + Real.cos α) +
            t ^ 2 * ((a - b) ^ 2 + 2 * (1 - Real.cos α) * (a * b)) := by
        rw [hcos_d, hr2_eq]; dsimp [r₁]
        have hsin2 : 4 * Real.sin (α / 2) ^ 2 = 2 * (1 - Real.cos α) := by
          rw [Real.sin_sq_eq_half_sub, mul_div_cancel₀ _ two_ne_zero]; ring
        linarith [show (1 + t * a) ^ 2 + (1 - t * b) ^ 2 -
            2 * (1 + t * a) * (1 - t * b) * (-Real.cos α) - 4 =
            -2 * (1 - Real.cos α) + 2 * t * (a - b) * (1 + Real.cos α) +
            t ^ 2 * ((a - b) ^ 2 + 2 * (1 - Real.cos α) * (a * b)) by ring]
      have hterm1 := pertConfigFreq_term1_le hα_nonneg hα_le_half_pi
      have hterm2 := pertConfigFreq_term2_le hn_pos ht0 ht1 hα_nonneg hα_ge_two_pi_div_n hab_lip
      have hterm3 := pertConfigFreq_term3_le hm_pos hn ht0 ht1 ha_bd hb_bd hab_lip
      have hsum_neg : r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos (circDist θ₁ θ₂) - 4 ≤ 0 := by
        rw [hexpand]; linarith [sq_nonneg α]
      linarith

/-- Remark (`Other odd frequencies`, existential form): for every odd frequency `m`, there
exists `c > 0` such that for all even `n ≥ 8` and `0 ≤ t ≤ c / n`, `pertConfigFreq m t n` is
diameter-`2` feasible. -/
theorem exists_pertAmp_isDiamTwoFeasible_pertConfigFreq {m : ℕ} (hm : Odd m) :
    ∃ c > 0, ∀ {n : ℕ}, Even n → 8 ≤ n → ∀ t ∈ Set.Icc 0 (c / (n : ℝ)),
      IsDiamTwoFeasible (pertConfigFreq m t n) := by
  refine ⟨1 / (2 * ((m : ℝ) + 1)), by positivity, fun {n} heven hn t ht ↦ ?_⟩
  refine isDiamTwoFeasible_pertConfigFreq_of_le hm heven hn ht.1 ?_
  calc t ≤ (1 / (2 * ((m : ℝ) + 1))) / (n : ℝ) := ht.2
    _ = 1 / (2 * ((m : ℝ) + 1) * (n : ℝ)) := by rw [div_div]

end Papers.arxiv_2603_07088
