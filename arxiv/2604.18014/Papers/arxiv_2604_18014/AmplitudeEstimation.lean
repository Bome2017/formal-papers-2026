module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijun Feng, Yongzhen Xu, Lvzhou Li, Gongde
   Guo, Song Lin, "Exponential quantum space advantage for Shannon entropy estimation in data
   streams", arXiv:2604.18014, https://arxiv.org/abs/2604.18014. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.Finset.Median
public import CslibFrontier.Foundations.Quantum.Fourier
public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Amplitude Estimation (Brassard–Høyer–Mosca–Tapp 2002) (`arXiv:2604.18014`)

This module proves Brassard–Høyer–Mosca–Tapp (2002) Theorem 12 (Quantum Amplitude Estimation)
and median-trick probability amplification unconditionally under standard Lean axioms, building
on `Cslib.Quantum.qft`, `Cslib.Quantum.measure`, `Cslib.median`, and
`Cslib.Probability.PMF.iid`:

- Elementary trigonometric and Fejér-kernel bounds (`abs_sin_sq_sub_sin_sq_le`,
  `eight_div_pi_sq_le_sinc_sq_pair`, `fejerKernel_eq_sin_sq_div`, `sinc_sq_le_fejerKernel`).
- Grover iterate `groverIterate`, QAE quantum state `qaeState`, normalization (`norm_qaeState`),
  and exact precision-register distribution (`qae_regProb_eq`).
- Single-shot BHMT guarantee (`qae_single_shot_guarantee`, `qae_single_shot_fail_le_one_third`):
  with probability at least `8 / π² ≥ 2 / 3`, `|sin²(π y / M) - ν| ≤ 2π √ν / M + π² / M²`.
- General PMF median amplification (`pmf_median_amplify_le`, `eight_ninths_pow_medianPairs_le`).
-/

public section

namespace Papers.arxiv_2604_18014

open Finset Real Complex
open scoped InnerProductSpace Matrix

/-! ### Elementary trigonometric and Fejér-kernel bounds for BHMT -/

/-- Lipschitz-type error bound for `sin²`: if `0 ≤ θ ≤ π / 2` and `|θHat - θ| ≤ δ`, then
`|sin² θHat - sin² θ| ≤ 2 δ sin θ + δ²`. -/
theorem abs_sin_sq_sub_sin_sq_le {θ θHat δ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi / 2)
    (hdiff : |θHat - θ| ≤ δ) :
    |Real.sin θHat ^ 2 - Real.sin θ ^ 2| ≤ 2 * δ * Real.sin θ + δ ^ 2 := by
  have hsin_nonneg : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith)
  have h1 : |Real.sin θHat - Real.sin θ| ≤ δ := (Real.abs_sin_sub_sin_le θHat θ).trans hdiff
  have h2 : |Real.sin θHat + Real.sin θ| ≤ 2 * Real.sin θ + δ := by
    calc |Real.sin θHat + Real.sin θ|
        = |2 * Real.sin θ + (Real.sin θHat - Real.sin θ)| := by congr 1; ring
      _ ≤ |2 * Real.sin θ| + |Real.sin θHat - Real.sin θ| := abs_add_le _ _
      _ = 2 * Real.sin θ + |Real.sin θHat - Real.sin θ| := by rw [abs_of_nonneg (by linarith)]
      _ ≤ 2 * Real.sin θ + δ := by linarith
  calc |Real.sin θHat ^ 2 - Real.sin θ ^ 2|
      = |(Real.sin θHat - Real.sin θ) * (Real.sin θHat + Real.sin θ)| := by congr 1; ring
    _ = |Real.sin θHat - Real.sin θ| * |Real.sin θHat + Real.sin θ| := abs_mul _ _
    _ ≤ δ * (2 * Real.sin θ + δ) :=
        mul_le_mul h1 h2 (abs_nonneg _) (le_trans (abs_nonneg _) h1)
    _ = 2 * δ * Real.sin θ + δ ^ 2 := by ring

private theorem one_sub_sq_div_two_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 ≤ Real.cos x := by
  have hmono : MonotoneOn (fun t => Real.cos t - (1 - t ^ 2 / 2)) (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht => ?_
    have ht0 : 0 ≤ t := by
      have : t ∈ Set.Ioi (0 : ℝ) := by simpa only [interior_Ici] using ht
      exact le_of_lt this
    have hderiv : deriv (fun s => Real.cos s - (1 - s ^ 2 / 2)) t = t - Real.sin t := by
      have h1 : HasDerivAt (fun s => Real.cos s - (1 - s ^ 2 / 2)) (-Real.sin t - (0 - t)) t := by
        have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
          simpa using (hasDerivAt_pow 2 t).div_const 2
        exact (Real.hasDerivAt_cos t).sub ((hasDerivAt_const t (1 : ℝ)).sub hsq)
      rw [h1.deriv]; ring
    rw [hderiv]
    linarith [Real.sin_le ht0]
  have h0 := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hx hx
  simp only [Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_zero, sub_self] at h0
  linarith

private theorem sub_cube_div_six_le_sin {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  have hmono : MonotoneOn (fun t => Real.sin t - (t - t ^ 3 / 6)) (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht => ?_
    have ht0 : 0 ≤ t := by
      have : t ∈ Set.Ioi (0 : ℝ) := by simpa only [interior_Ici] using ht
      exact le_of_lt this
    have hderiv :
        deriv (fun s => Real.sin s - (s - s ^ 3 / 6)) t = Real.cos t - (1 - t ^ 2 / 2) := by
      have h1 : HasDerivAt (fun s => Real.sin s - (s - s ^ 3 / 6))
          (Real.cos t - (1 - 3 * t ^ 2 / 6)) t := by
        have hcu : HasDerivAt (fun s : ℝ => s ^ 3 / 6) (3 * t ^ 2 / 6) t := by
          simpa using (hasDerivAt_pow 3 t).div_const 6
        exact (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).sub hcu)
      rw [h1.deriv]; ring
    rw [hderiv]
    linarith [one_sub_sq_div_two_le_cos ht0]
  have h0 := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hx hx
  simp only [Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_self] at h0
  linarith

private theorem cos_le_taylor4 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hmono :
      MonotoneOn (fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht => ?_
    have ht0 : 0 ≤ t := by
      have : t ∈ Set.Ioi (0 : ℝ) := by simpa only [interior_Ici] using ht
      exact le_of_lt this
    have hderiv : deriv (fun s => (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s) t =
        Real.sin t - (t - t ^ 3 / 6) := by
      have h1 : HasDerivAt (fun s => (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s)
          ((0 - 2 * t / 2 + 4 * t ^ 3 / 24) - (-Real.sin t)) t := by
        have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) (2 * t / 2) t := by
          simpa using (hasDerivAt_pow 2 t).div_const 2
        have h4 : HasDerivAt (fun s : ℝ => s ^ 4 / 24) (4 * t ^ 3 / 24) t := by
          simpa using (hasDerivAt_pow 4 t).div_const 24
        exact (((hasDerivAt_const t (1 : ℝ)).sub h2).add h4).sub (Real.hasDerivAt_cos t)
      rw [h1.deriv]; ring
    rw [hderiv]
    linarith [sub_cube_div_six_le_sin ht0]
  have h0 := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hx hx
  simp only [Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_zero, add_zero, sub_self] at h0
  linarith

private theorem sin_le_taylor5 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have hmono :
      MonotoneOn (fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t) (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht => ?_
    have ht0 : 0 ≤ t := by
      have : t ∈ Set.Ioi (0 : ℝ) := by simpa only [interior_Ici] using ht
      exact le_of_lt this
    have hderiv : deriv (fun s => (s - s ^ 3 / 6 + s ^ 5 / 120) - Real.sin s) t =
        (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t := by
      have h1 : HasDerivAt (fun s => (s - s ^ 3 / 6 + s ^ 5 / 120) - Real.sin s)
          ((1 - 3 * t ^ 2 / 6 + 5 * t ^ 4 / 120) - Real.cos t) t := by
        have h3 : HasDerivAt (fun s : ℝ => s ^ 3 / 6) (3 * t ^ 2 / 6) t := by
          simpa using (hasDerivAt_pow 3 t).div_const 6
        have h5 : HasDerivAt (fun s : ℝ => s ^ 5 / 120) (5 * t ^ 4 / 120) t := by
          simpa using (hasDerivAt_pow 5 t).div_const 120
        exact (((hasDerivAt_id t).sub h3).add h5).sub (Real.hasDerivAt_sin t)
      rw [h1.deriv]; ring
    rw [hderiv]
    linarith [cos_le_taylor4 ht0]
  have h0 := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hx hx
  simp only [Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    add_zero, sub_self] at h0
  linarith

private theorem taylor6_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have hmono :
      MonotoneOn (fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
        (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht => ?_
    have ht0 : 0 ≤ t := by
      have : t ∈ Set.Ioi (0 : ℝ) := by simpa only [interior_Ici] using ht
      exact le_of_lt this
    have hderiv :
        deriv (fun s => Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720)) t =
          (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t := by
      have h1 : HasDerivAt (fun s => Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720))
          (-Real.sin t - (0 - 2 * t / 2 + 4 * t ^ 3 / 24 - 6 * t ^ 5 / 720)) t := by
        have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) (2 * t / 2) t := by
          simpa using (hasDerivAt_pow 2 t).div_const 2
        have h4 : HasDerivAt (fun s : ℝ => s ^ 4 / 24) (4 * t ^ 3 / 24) t := by
          simpa using (hasDerivAt_pow 4 t).div_const 24
        have h6 : HasDerivAt (fun s : ℝ => s ^ 6 / 720) (6 * t ^ 5 / 720) t := by
          simpa using (hasDerivAt_pow 6 t).div_const 720
        exact (Real.hasDerivAt_cos t).sub ((((hasDerivAt_const t (1 : ℝ)).sub h2).add h4).sub h6)
      rw [h1.deriv]; ring
    rw [hderiv]
    linarith [sin_le_taylor5 ht0]
  have h0 := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hx hx
  simp only [Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_zero, add_zero, sub_self] at h0
  linarith

/-- Key trigonometric inequality underlying the BHMT `8 / π²` lower bound:
for all `t ∈ [0, 1 / 2]`, `(1 - 4 t²) (1 - t²) ≤ cos (π t)`. -/
private theorem poly_le_cos_pi_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    (1 - 4 * t ^ 2) * (1 - t ^ 2) ≤ Real.cos (Real.pi * t) := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  by_cases hsplit : t ≤ 0.35
  · have h6 := taylor6_le_cos (mul_nonneg Real.pi_pos.le ht0)
    have hu0 : 0 ≤ t ^ 2 := sq_nonneg t
    have hu1 : t ^ 2 ≤ 0.1225 := by nlinarith
    have hpi2_hi : Real.pi ^ 2 < 9.87 := by nlinarith
    have hpi4_lo : (97.39 : ℝ) < Real.pi ^ 4 := by
      have hpi2_lo : (9.869 : ℝ) < Real.pi ^ 2 := by nlinarith
      nlinarith
    have hpi6_hi : Real.pi ^ 6 < 962 := by
      have hpi4_hi : Real.pi ^ 4 < 97.42 := by nlinarith
      nlinarith
    have hterm :
        (Real.pi * t) ^ 6 / 720 ≤ (962 / 720) * (t ^ 2) ^ 3 := by
      have h1 : (Real.pi * t) ^ 6 = Real.pi ^ 6 * (t ^ 2) ^ 3 := by ring
      rw [h1]
      nlinarith [pow_nonneg hu0 3]
    have hquad :
        1 - (Real.pi * t) ^ 2 / 2 + (Real.pi * t) ^ 4 / 24 - (Real.pi * t) ^ 6 / 720 ≥
          (1 - 4 * t ^ 2) * (1 - t ^ 2) := by
      have h2 : (Real.pi * t) ^ 2 = Real.pi ^ 2 * t ^ 2 := by ring
      have h4 : (Real.pi * t) ^ 4 = Real.pi ^ 4 * (t ^ 2) ^ 2 := by ring
      rw [h2, h4]
      have hrem : (962 / 720 : ℝ) * (t ^ 2) ^ 3 ≤ 0.025 * t ^ 2 := by
        have : (t ^ 2) ^ 2 ≤ 0.1225 ^ 2 := by nlinarith
        nlinarith
      nlinarith
    linarith
  · push Not at hsplit
    set s : ℝ := 1 / 2 - t with hs_def
    have hs0 : 0 ≤ s := by linarith
    have hs1 : s ≤ 0.15 := by linarith
    have hcos_eq : Real.cos (Real.pi * t) = Real.sin (Real.pi * s) := by
      have ht_eq : Real.pi * t = Real.pi / 2 - Real.pi * s := by rw [hs_def]; ring
      rw [ht_eq, Real.cos_pi_div_two_sub]
    rw [hcos_eq]
    have hsin := sub_cube_div_six_le_sin (mul_nonneg Real.pi_pos.le hs0)
    have hpoly : (1 - 4 * t ^ 2) * (1 - t ^ 2) = 3 * s + s ^ 2 - 8 * s ^ 3 + 4 * s ^ 4 := by
      rw [hs_def]; ring
    rw [hpoly]
    have hpi3_hi : Real.pi ^ 3 / 6 < 5.2 := by
      have hpi2_hi : Real.pi ^ 2 < 9.87 := by nlinarith
      nlinarith
    have hcube : (Real.pi * s) ^ 3 / 6 ≤ 5.2 * s ^ 3 := by
      have h1 : (Real.pi * s) ^ 3 / 6 = (Real.pi ^ 3 / 6) * s ^ 3 := by ring
      rw [h1]
      nlinarith [pow_nonneg hs0 3]
    have hdiff : 0 ≤ 0.1415 - s + 2.2 * s ^ 2 := by nlinarith [sq_nonneg (s - 0.227)]
    have hs3 : 2.2 * s ^ 2 ≤ 2.8 * s ^ 2 - 4 * s ^ 3 := by nlinarith [sq_nonneg s]
    nlinarith [sq_nonneg s, pow_nonneg hs0 3]

/-- **BHMT `8 / π²` lower bound**: for all `α ∈ (0, 1)`,
`8 / π² ≤ sin²(π α) / (π α)² + sin²(π (1 - α)) / (π (1 - α))²`. -/
theorem eight_div_pi_sq_le_sinc_sq_pair {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    8 / Real.pi ^ 2 ≤
      Real.sin (Real.pi * α) ^ 2 / (Real.pi * α) ^ 2 +
        Real.sin (Real.pi * (1 - α)) ^ 2 / (Real.pi * (1 - α)) ^ 2 := by
  have hsym : Real.sin (Real.pi * (1 - α)) = Real.sin (Real.pi * α) := by
    have : Real.pi * (1 - α) = Real.pi - Real.pi * α := by ring
    rw [this, Real.sin_pi_sub]
  rw [hsym]
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1a : 0 < 1 - α := by linarith
  suffices hmain : 8 ≤ Real.sin (Real.pi * α) ^ 2 * (1 / α ^ 2 + 1 / (1 - α) ^ 2) by
    have hrew :
        Real.sin (Real.pi * α) ^ 2 / (Real.pi * α) ^ 2 +
          Real.sin (Real.pi * α) ^ 2 / (Real.pi * (1 - α)) ^ 2 =
        (Real.sin (Real.pi * α) ^ 2 * (1 / α ^ 2 + 1 / (1 - α) ^ 2)) / Real.pi ^ 2 := by
      field_simp [hpi.ne', h0.ne', h1a.ne']
    rw [hrew]
    exact div_le_div_of_nonneg_right hmain (sq_nonneg _)
  set t : ℝ := |1 / 2 - α|
  have ht0 : 0 ≤ t := abs_nonneg _
  have ht1 : t ≤ 1 / 2 := by
    rw [abs_le]
    constructor <;> linarith
  have hsin_eq : Real.sin (Real.pi * α) = Real.cos (Real.pi * t) := by
    have hsub : Real.pi * α = Real.pi / 2 - Real.pi * (1 / 2 - α) := by ring
    rw [hsub, Real.sin_pi_div_two_sub]
    rcases abs_cases (1 / 2 - α) with ⟨he, _⟩ | ⟨he, _⟩
    · simp only [t, he]
    · simp only [t, he, mul_neg, Real.cos_neg]
  have hden : 1 / α ^ 2 + 1 / (1 - α) ^ 2 = 8 * (1 + 4 * t ^ 2) / (1 - 4 * t ^ 2) ^ 2 := by
    have ht_sq : t ^ 2 = (1 / 2 - α) ^ 2 := sq_abs _
    have hprod : 1 - 4 * t ^ 2 = 4 * α * (1 - α) := by rw [ht_sq]; ring
    have hpos : 0 < 1 - 4 * t ^ 2 := by rw [hprod]; positivity
    field_simp [h0.ne', h1a.ne', hpos.ne']
    rw [ht_sq]
    ring
  rw [hsin_eq, hden]
  have hprod_pos : 0 < 1 - 4 * t ^ 2 := by
    have ht_sq : t ^ 2 = (1 / 2 - α) ^ 2 := sq_abs _
    have : 1 - 4 * t ^ 2 = 4 * α * (1 - α) := by rw [ht_sq]; ring
    rw [this]; positivity
  have hcos := poly_le_cos_pi_mul ht0 ht1
  have hpoly_nonneg : 0 ≤ (1 - 4 * t ^ 2) * (1 - t ^ 2) :=
    mul_nonneg hprod_pos.le (by nlinarith)
  have hcos_sq : ((1 - 4 * t ^ 2) * (1 - t ^ 2)) ^ 2 ≤ Real.cos (Real.pi * t) ^ 2 :=
    pow_le_pow_left₀ hpoly_nonneg hcos 2
  have hkey : 1 ≤ (1 - t ^ 2) ^ 2 * (1 + 4 * t ^ 2) := by
    have : (1 - t ^ 2) ^ 2 * (1 + 4 * t ^ 2) - 1 = t ^ 2 * (2 - 7 * t ^ 2 + 4 * t ^ 4) := by ring
    have h14 : t ^ 2 ≤ 1 / 4 := by nlinarith
    have hpos2 : 0 ≤ 2 - 7 * t ^ 2 + 4 * t ^ 4 := by nlinarith [sq_nonneg (t ^ 2)]
    nlinarith [sq_nonneg t]
  have hstep :
      8 * (1 - 4 * t ^ 2) ^ 2 ≤
        Real.cos (Real.pi * t) ^ 2 * (8 * (1 + 4 * t ^ 2)) := by
    calc 8 * (1 - 4 * t ^ 2) ^ 2
        ≤ 8 * (1 - 4 * t ^ 2) ^ 2 * ((1 - t ^ 2) ^ 2 * (1 + 4 * t ^ 2)) := by
          nlinarith [sq_nonneg (1 - 4 * t ^ 2)]
      _ = ((1 - 4 * t ^ 2) * (1 - t ^ 2)) ^ 2 * (8 * (1 + 4 * t ^ 2)) := by ring
      _ ≤ Real.cos (Real.pi * t) ^ 2 * (8 * (1 + 4 * t ^ 2)) :=
          mul_le_mul_of_nonneg_right hcos_sq (by positivity)
  rw [mul_div_assoc', le_div_iff₀ (pow_pos hprod_pos 2)]
  exact hstep

/-- The Fejér / QPE probability kernel
`K_M(Δ) = ‖(1 / M) ∑_{k=0}^{M-1} exp(2πi k Δ)‖²`. -/
noncomputable def fejerKernel (M : ℕ) (Δ : ℝ) : ℝ :=
  ‖((M : ℂ)⁻¹) * ∑ k : Fin M, Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (Δ : ℂ))‖ ^ 2

theorem fejerKernel_nonneg (M : ℕ) (Δ : ℝ) : 0 ≤ fejerKernel M Δ := by
  unfold fejerKernel; positivity

/-- At any integer shift `Δ = n`, `fejerKernel M n = 1` for `M > 0`. -/
theorem fejerKernel_int {M : ℕ} (hM : 0 < M) (n : ℤ) : fejerKernel M (n : ℝ) = 1 := by
  unfold fejerKernel
  have hterm : ∀ k : Fin M,
      Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * ((n : ℝ) : ℂ)) = 1 := by
    intro k
    have hmul :
        2 * Real.pi * Complex.I * (k.val : ℂ) * ((n : ℝ) : ℂ) =
          (((k.val : ℤ) * n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hmul, Complex.exp_int_mul_two_pi_mul_I]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [inv_mul_cancel₀ hM0, norm_one, one_pow]

/-- Closed-form geometric series identity for `fejerKernel M Δ` when `sin(π Δ) ≠ 0`. -/
theorem fejerKernel_eq_sin_sq_div {M : ℕ} (hM : 0 < M) {Δ : ℝ}
    (hsin : Real.sin (Real.pi * Δ) ≠ 0) :
    fejerKernel M Δ =
      Real.sin (Real.pi * M * Δ) ^ 2 / ((M : ℝ) ^ 2 * Real.sin (Real.pi * Δ) ^ 2) := by
  unfold fejerKernel
  set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (Δ : ℂ))
  have hnorm_sub : ∀ t : ℝ, ‖Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) - 1‖ =
      2 * |Real.sin (Real.pi * t)| := by
    intro t
    have hfac : Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) - 1 =
        Complex.exp (Real.pi * Complex.I * (t : ℂ)) *
          (Complex.exp (Real.pi * Complex.I * (t : ℂ)) -
            Complex.exp (-(Real.pi * Complex.I * (t : ℂ)))) := by
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      congr 2; ring
    have hsin_eq :
        Complex.exp (Real.pi * Complex.I * (t : ℂ)) -
            Complex.exp (-(Real.pi * Complex.I * (t : ℂ))) =
          2 * Complex.I * (Real.sin (Real.pi * t) : ℂ) := by
      rw [Complex.ofReal_sin, Complex.sin, Complex.ofReal_mul]
      have h1 : (Real.pi : ℂ) * (t : ℂ) * Complex.I = Real.pi * Complex.I * (t : ℂ) := by ring
      have h2 : -((Real.pi : ℂ) * (t : ℂ)) * Complex.I = -(Real.pi * Complex.I * (t : ℂ)) := by ring
      rw [h1, h2]
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination -(Complex.exp (-(Real.pi * Complex.I * (t : ℂ))) -
        Complex.exp (Real.pi * Complex.I * (t : ℂ))) * hI
    rw [hfac, hsin_eq, norm_mul]
    have hunit : ‖Complex.exp (Real.pi * Complex.I * (t : ℂ))‖ = 1 := by
      have : Real.pi * Complex.I * (t : ℂ) = ((Real.pi * t : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hunit, one_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
  have hz_ne : z ≠ 1 := by
    intro hz1
    have h0 := hnorm_sub Δ
    rw [show Complex.exp (2 * Real.pi * Complex.I * (Δ : ℂ)) = z from rfl, hz1, sub_self,
      norm_zero] at h0
    have : |Real.sin (Real.pi * Δ)| = 0 := by linarith
    exact hsin (abs_eq_zero.mp this)
  have hsum :
      ∑ k : Fin M, Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (Δ : ℂ)) =
        (z ^ M - 1) / (z - 1) := by
    have hpow : ∀ k : Fin M,
        Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (Δ : ℂ)) = z ^ k.val := by
      intro k
      rw [← Complex.exp_nat_mul]
      congr 1; ring
    simp_rw [hpow, Fin.sum_univ_eq_sum_range (fun k => z ^ k)]
    exact geom_sum_eq hz_ne M
  have hzM : z ^ M = Complex.exp (2 * Real.pi * Complex.I * ((M * Δ : ℝ) : ℂ)) := by
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  rw [hsum, norm_mul, norm_inv, Complex.norm_natCast, norm_div, hzM, hnorm_sub (M * Δ),
    hnorm_sub Δ, mul_pow, inv_pow, div_pow, mul_pow, mul_pow, sq_abs, sq_abs]
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hmul_assoc : Real.pi * (M * Δ) = Real.pi * M * Δ := by ring
  rw [hmul_assoc]
  field_simp [hM0, hsin]

/-- Lower bound `sin²(π M Δ) / (π M Δ)² ≤ fejerKernel M Δ` whenever `0 < |Δ| < 1`. -/
theorem sinc_sq_le_fejerKernel {M : ℕ} (hM : 0 < M) {Δ : ℝ} (hΔ0 : Δ ≠ 0)
    (hΔ1 : |Δ| < 1) :
    Real.sin (Real.pi * M * Δ) ^ 2 / (Real.pi * M * Δ) ^ 2 ≤ fejerKernel M Δ := by
  have hsin_ne : Real.sin (Real.pi * Δ) ≠ 0 := by
    intro hzero
    rcases Real.sin_eq_zero_iff.mp hzero with ⟨k, hk⟩
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hk_eq : (k : ℝ) = Δ := by
      have : Real.pi * (k : ℝ) = Real.pi * Δ := by linarith
      exact mul_left_cancel₀ hpi this
    have hk_abs : |(k : ℝ)| < 1 := hk_eq ▸ hΔ1
    have hk_zero : k = 0 := by
      have h1 : -1 < (k : ℝ) ∧ (k : ℝ) < 1 := abs_lt.mp hk_abs
      have h2 : (-1 : ℤ) < k := by exact_mod_cast h1.1
      have h3 : k < (1 : ℤ) := by exact_mod_cast h1.2
      omega
    subst hk_zero
    exact hΔ0 (by simpa using hk_eq.symm)
  rw [fejerKernel_eq_sin_sq_div hM hsin_ne]
  have hle : |Real.sin (Real.pi * Δ)| ≤ |Real.pi * Δ| := Real.abs_sin_le_abs
  have hsq : Real.sin (Real.pi * Δ) ^ 2 ≤ (Real.pi * Δ) ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hle 2
    simpa only [sq_abs] using this
  have hden_pos : 0 < (M : ℝ) ^ 2 * Real.sin (Real.pi * Δ) ^ 2 :=
    mul_pos (pow_pos (Nat.cast_pos.mpr hM) 2) (sq_pos_of_ne_zero hsin_ne)
  have hden_le : (M : ℝ) ^ 2 * Real.sin (Real.pi * Δ) ^ 2 ≤ (Real.pi * M * Δ) ^ 2 := by
    calc (M : ℝ) ^ 2 * Real.sin (Real.pi * Δ) ^ 2
        ≤ (M : ℝ) ^ 2 * (Real.pi * Δ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ = (Real.pi * M * Δ) ^ 2 := by ring
  exact div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le

/-! ### Grover iterate and Quantum Amplitude Estimation on `ZMod M × ι` -/

section QAE

variable {ι : Type*} [Fintype ι]

/-- Phase-flip unitary `S_χ` negating basis states where `good x = true`. -/
noncomputable def phaseFlipGood (good : ι → Bool) :
    EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι where
  toLinearMap :=
    { toFun := fun v => WithLp.toLp 2 fun x => if good x then -v.ofLp x else v.ofLp x
      map_add' := fun u v => by
        ext x
        simp only [WithLp.ofLp_add, Pi.add_apply]
        split_ifs <;> ring
      map_smul' := fun c v => by
        ext x
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
  norm_map' := fun v => by
    change ‖(WithLp.toLp 2 fun x => if good x then -v.ofLp x else v.ofLp x : EuclideanSpace ℂ ι)‖ =
      ‖v‖
    have hsq :
        ‖(WithLp.toLp 2 fun x => if good x then -v.ofLp x else v.ofLp x : EuclideanSpace ℂ ι)‖ ^ 2 =
          ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun x _ => ?_
      change ‖if good x then -v.ofLp x else v.ofLp x‖ ^ 2 = ‖v.ofLp x‖ ^ 2
      split_ifs <;> simp
    nlinarith [norm_nonneg v,
      norm_nonneg (WithLp.toLp 2 (fun x => if good x then -v.ofLp x else v.ofLp x) :
        EuclideanSpace ℂ ι)]

@[simp] theorem phaseFlipGood_apply (good : ι → Bool) (v : EuclideanSpace ℂ ι) (x : ι) :
    (phaseFlipGood good v).ofLp x = if good x then -v.ofLp x else v.ofLp x := by
  rfl

/-- Reflection unitary `S_ψ v = 2 ⟪ψ, v⟫ ψ - v` about a unit vector `ψ`. -/
noncomputable def reflectAbout (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) :
    EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι where
  toLinearMap :=
    { toFun := fun v => (2 * ⟪ψ, v⟫_ℂ) • ψ - v
      map_add' := fun u v => by
        simp only [inner_add_right, mul_add, add_smul]
        abel
      map_smul' := fun c v => by
        simp only [inner_smul_right, RingHom.id_apply]
        rw [show 2 * (c * ⟪ψ, v⟫_ℂ) = c * (2 * ⟪ψ, v⟫_ℂ) by ring, mul_smul, smul_sub] }
  norm_map' := fun v => by
    change ‖(2 * ⟪ψ, v⟫_ℂ) • ψ - v‖ = ‖v‖
    have hsq : ‖(2 * ⟪ψ, v⟫_ℂ) • ψ - v‖ ^ 2 = ‖v‖ ^ 2 := by
      have hinner : ⟪(2 * ⟪ψ, v⟫_ℂ) • ψ - v, (2 * ⟪ψ, v⟫_ℂ) • ψ - v⟫_ℂ = ⟪v, v⟫_ℂ := by
        have hψ1 : ⟪ψ, ψ⟫_ℂ = 1 := by
          rw [inner_self_eq_norm_sq_to_K, hψ]; simp
        simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hψ1,
          map_mul, conj_ofNat]
        have hcomm : ⟪v, ψ⟫_ℂ = (starRingEnd ℂ) ⟪ψ, v⟫_ℂ := (inner_conj_symm v ψ).symm
        rw [hcomm]
        ring
      have hre := congrArg Complex.re hinner
      simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
        Complex.ofReal_re] at hre
      exact hre
    nlinarith [norm_nonneg v, norm_nonneg ((2 * ⟪ψ, v⟫_ℂ) • ψ - v)]

@[simp] theorem reflectAbout_apply (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1)
    (v : EuclideanSpace ℂ ι) :
    reflectAbout ψ hψ v = (2 * ⟪ψ, v⟫_ℂ) • ψ - v := by
  rfl

/-- The **Grover / amplitude-amplification iterate** `Q = S_ψ ∘ S_χ`. -/
noncomputable def groverIterate (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) (good : ι → Bool) :
    EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  (reflectAbout ψ hψ).comp (phaseFlipGood good)

theorem groverIterate_apply (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) (good : ι → Bool)
    (v : EuclideanSpace ℂ ι) :
    groverIterate ψ hψ good v = reflectAbout ψ hψ (phaseFlipGood good v) := by
  rfl

/-- The quantum state produced by Quantum Amplitude Estimation with precision parameter `M ≥ 1`
(`ZMod M` precision register tensored with workspace `ι`): prepare uniform superposition on
`ZMod M` times `ψ`, apply controlled-`Q^{k.val}`, then apply `QFT_M†` to the precision register. -/
noncomputable def qaeState (M : ℕ) [NeZero M] (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1)
    (good : ι → Bool) : EuclideanSpace ℂ (ZMod M × ι) :=
  WithLp.toLp 2 fun p =>
    ((M : ℂ)⁻¹) * ∑ k : ZMod M,
      (star (Cslib.Quantum.qft M : Matrix (ZMod M) (ZMod M) ℂ) p.1 k * (Real.sqrt M : ℂ)) *
        (((groverIterate ψ hψ good) ^ k.val) ψ).ofLp p.2

theorem qaeState_ofLp_eq (M : ℕ) [NeZero M] (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1)
    (good : ι → Bool) (y : ZMod M) (x : ι) :
    (qaeState M ψ hψ good).ofLp (y, x) =
      ((M : ℂ)⁻¹) * ∑ k : ZMod M,
        (star (Cslib.Quantum.qft M : Matrix (ZMod M) (ZMod M) ℂ) y k * (Real.sqrt M : ℂ)) *
          (((groverIterate ψ hψ good) ^ k.val) ψ).ofLp x := by
  rfl

/-- Explicit formula for the `(y, x)` amplitude of `qaeState`. -/
theorem qaeState_apply (M : ℕ) [NeZero M] (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1)
    (good : ι → Bool) (y : ZMod M) (x : ι) :
    (qaeState M ψ hψ good).ofLp (y, x) =
      ((M : ℂ)⁻¹) * ∑ k : Fin M,
        Complex.exp (-2 * Real.pi * Complex.I * (y.val : ℂ) * (k.val : ℂ) / (M : ℂ)) *
          (((groverIterate ψ hψ good) ^ k.val) ψ).ofLp x := by
  have hMpos : 0 < M := NeZero.pos M
  have hsqrt_ne : (Real.sqrt M : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hMpos)).ne'
  let e : Fin M ≃ ZMod M :=
    { toFun := fun k => (k.val : ZMod M)
      invFun := fun z => ⟨z.val, ZMod.val_lt z⟩
      left_inv := fun k => Fin.ext (ZMod.val_natCast_of_lt k.isLt)
      right_inv := fun z => ZMod.natCast_zmod_val z }
  simp only [qaeState, WithLp.ofLp_toLp]
  congr 1
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk_val : (e k).val = k.val := ZMod.val_natCast_of_lt k.isLt
  rw [hk_val]
  congr 1
  rw [Matrix.star_apply, Cslib.Quantum.qft_apply_eq_exp, hk_val, Complex.star_def,
    map_div₀, Complex.conj_ofReal, ← Complex.exp_conj, div_mul_cancel₀ _ hsqrt_ne]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_natCast,
    Complex.conj_I]
  ring

/-- The QAE state `qaeState M ψ hψ good` is normalized (`‖qaeState‖ = 1`). -/
theorem norm_qaeState (M : ℕ) [NeZero M] (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1)
    (good : ι → Bool) : ‖qaeState M ψ hψ good‖ = 1 := by
  have hMpos : 0 < M := NeZero.pos M
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
  have hsqrt : (Real.sqrt M : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hMpos)).ne'
  let U : Matrix (ZMod M) (ZMod M) ℂ := star (Cslib.Quantum.qft M : Matrix (ZMod M) (ZMod M) ℂ)
  have hUunit : star U * U = 1 := by
    simp only [U, star_star]
    exact Matrix.mem_unitaryGroup_iff.mp (Cslib.Quantum.qft M).2
  have hnorm_sq : ‖qaeState M ψ hψ good‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
    have hx_sum : ∀ x : ι,
        ∑ y : ZMod M, ‖(qaeState M ψ hψ good).ofLp (y, x)‖ ^ 2 =
          (M : ℝ)⁻¹ * ∑ k : ZMod M, ‖(((groverIterate ψ hψ good) ^ k.val) ψ).ofLp x‖ ^ 2 := by
      intro x
      let v : ZMod M → ℂ := fun k => (((groverIterate ψ hψ good) ^ k.val) ψ).ofLp x
      have hvec : ∀ y : ZMod M,
          (qaeState M ψ hψ good).ofLp (y, x) = ((Real.sqrt M : ℂ)⁻¹) * (U *ᵥ v) y := by
        intro y
        simp only [qaeState, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, U, v]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hM_eq : (M : ℂ)⁻¹ * (Real.sqrt M : ℂ) = (Real.sqrt M : ℂ)⁻¹ := by
          have hs2 : (Real.sqrt M : ℂ) * (Real.sqrt M : ℂ) = (M : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg M),
              Complex.ofReal_natCast]
          have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
          field_simp [hsqrt, hMc]
          rw [sq]
          exact hs2
        calc (M : ℂ)⁻¹ * (star (Cslib.Quantum.qft M : Matrix (ZMod M) (ZMod M) ℂ) y k *
              (Real.sqrt M : ℂ) * (((groverIterate ψ hψ good) ^ k.val) ψ).ofLp x)
            = ((M : ℂ)⁻¹ * (Real.sqrt M : ℂ)) *
                (star (Cslib.Quantum.qft M : Matrix (ZMod M) (ZMod M) ℂ) y k *
                  (((groverIterate ψ hψ good) ^ k.val) ψ).ofLp x) := by ring
          _ = (Real.sqrt M : ℂ)⁻¹ * _ := by rw [hM_eq]
      simp_rw [hvec, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
        Real.sq_sqrt (Nat.cast_nonneg M), ← Finset.mul_sum]
      congr 1
      have hinner : dotProduct (star (U *ᵥ v)) (U *ᵥ v) = dotProduct (star v) v := by
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
        have hU' : Uᴴ * U = 1 := hUunit
        rw [hU', Matrix.vecMul_one]
      have hre := congrArg Complex.re hinner
      have hdot_norm : ∀ w : ZMod M → ℂ, (dotProduct (star w) w).re = ∑ k : ZMod M, ‖w k‖ ^ 2 := by
        intro w
        simp only [dotProduct, Pi.star_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      rwa [hdot_norm, hdot_norm] at hre
    simp_rw [hx_sum, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hk_norm : ∀ k : ZMod M,
        ∑ x : ι, ‖(((groverIterate ψ hψ good) ^ k.val) ψ).ofLp x‖ ^ 2 = 1 := by
      intro k
      rw [← EuclideanSpace.norm_sq_eq]
      have hiter : ∀ n : ℕ, ‖((groverIterate ψ hψ good) ^ n) ψ‖ = 1 := by
        intro n
        induction n with
        | zero => simpa using hψ
        | succ n ih =>
          rw [pow_succ']
          change ‖groverIterate ψ hψ good (((groverIterate ψ hψ good) ^ n) ψ)‖ = 1
          rw [LinearIsometry.norm_map, ih]
      rw [hiter k.val, one_pow]
    simp only [hk_norm, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hMne
  nlinarith [norm_nonneg (qaeState M ψ hψ good)]

private theorem qae_regProb_eq_interior (M : ℕ) [NeZero M] (ψ : EuclideanSpace ℂ ι)
    (hψ : ‖ψ‖ = 1) (good : ι → Bool) (y : ZMod M) (ν θ : ℝ)
    (ψ₀ ψ₁ : EuclideanSpace ℂ ι)
    (hdecomp : ψ = ψ₀ + ψ₁) (horth : ⟪ψ₀, ψ₁⟫_ℂ = 0)
    (hnorm1_sq : ‖ψ₁‖ ^ 2 = ν) (hnorm0_sq : ‖ψ₀‖ ^ 2 = 1 - ν)
    (hν_pos : 0 < ν) (h1ν_pos : 0 < 1 - ν)
    (hsin_θ : Real.sin θ = Real.sqrt ν) (hcos_θ : Real.cos θ = Real.sqrt (1 - ν))
    (hS0 : phaseFlipGood good ψ₀ = ψ₀) (hS1 : phaseFlipGood good ψ₁ = -ψ₁) :
    ∑ x : ι, ‖(qaeState M ψ hψ good).ofLp (y, x)‖ ^ 2 =
      (1 / 2) * fejerKernel M (θ / Real.pi - (y.val : ℝ) / M) +
        (1 / 2) * fejerKernel M (-θ / Real.pi - (y.val : ℝ) / M) := by
  have hMpos : 0 < M := NeZero.pos M
  have hsν : 0 < Real.sqrt ν := Real.sqrt_pos.mpr hν_pos
  have hs1ν : 0 < Real.sqrt (1 - ν) := Real.sqrt_pos.mpr h1ν_pos
  set e₀ : EuclideanSpace ℂ ι := (((Real.sqrt (1 - ν))⁻¹ : ℝ) : ℂ) • ψ₀ with he₀_def
  set e₁ : EuclideanSpace ℂ ι := (((Real.sqrt ν)⁻¹ : ℝ) : ℂ) • ψ₁ with he₁_def
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [he₀_def, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs1ν)]
    have h0 : ‖ψ₀‖ = Real.sqrt (1 - ν) := by
      rw [← Real.sqrt_sq (norm_nonneg ψ₀), hnorm0_sq]
    rw [h0, inv_mul_cancel₀ hs1ν.ne']
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [he₁_def, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsν)]
    have h1 : ‖ψ₁‖ = Real.sqrt ν := by
      rw [← Real.sqrt_sq (norm_nonneg ψ₁), hnorm1_sq]
    rw [h1, inv_mul_cancel₀ hsν.ne']
  have he_orth : ⟪e₀, e₁⟫_ℂ = 0 := by
    rw [he₀_def, he₁_def, inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero]
  have hψ_e : ψ = (Real.cos θ : ℂ) • e₀ + (Real.sin θ : ℂ) • e₁ := by
    rw [hcos_θ, hsin_θ, he₀_def, he₁_def]
    simp only [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hs1ν.ne',
      mul_inv_cancel₀ hsν.ne', Complex.ofReal_one, one_smul]
    exact hdecomp
  have hSe₀ : phaseFlipGood good e₀ = e₀ := by
    rw [he₀_def, map_smul, hS0]
  have hSe₁ : phaseFlipGood good e₁ = -e₁ := by
    rw [he₁_def, map_smul, hS1, smul_neg]
  have hinner_comb : ∀ (a b : ℂ) (u v w : EuclideanSpace ℂ ι),
      ⟪a • u + b • v, w⟫_ℂ = (starRingEnd ℂ) a * ⟪u, w⟫_ℂ + (starRingEnd ℂ) b * ⟪v, w⟫_ℂ :=
    fun a b u v w => by rw [inner_add_left, inner_smul_left, inner_smul_left]
  have hinner_e₀ : ⟪ψ, e₀⟫_ℂ = (Real.cos θ : ℂ) := by
    rw [hψ_e, hinner_comb, inner_self_eq_norm_sq_to_K, he₀_norm, ← inner_conj_symm e₁ e₀,
      he_orth, Complex.conj_ofReal, Complex.conj_ofReal]
    simp
  have hinner_e₁ : ⟪ψ, e₁⟫_ℂ = (Real.sin θ : ℂ) := by
    rw [hψ_e, hinner_comb, he_orth, inner_self_eq_norm_sq_to_K, he₁_norm,
      Complex.conj_ofReal, Complex.conj_ofReal]
    simp
  have hQe₀ : groverIterate ψ hψ good e₀ =
      (Real.cos (2 * θ) : ℂ) • e₀ + (Real.sin (2 * θ) : ℂ) • e₁ := by
    rw [groverIterate, LinearIsometry.coe_comp, Function.comp_apply, hSe₀, reflectAbout_apply,
      hinner_e₀, hψ_e, Real.cos_two_mul, Real.sin_two_mul]
    push_cast
    module
  have hQe₁ : groverIterate ψ hψ good e₁ =
      (-(Real.sin (2 * θ) : ℂ)) • e₀ + (Real.cos (2 * θ) : ℂ) • e₁ := by
    have hcos2 : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
      linarith [Real.cos_two_mul' θ, Real.sin_sq_add_cos_sq θ]
    rw [groverIterate, LinearIsometry.coe_comp, Function.comp_apply, hSe₁, reflectAbout_apply,
      inner_neg_right, hinner_e₁, hψ_e, hcos2, Real.sin_two_mul]
    push_cast
    module
  let c2 : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  set uPlus : EuclideanSpace ℂ ι := c2 • (e₀ - Complex.I • e₁) with huPlus_def
  set uMinus : EuclideanSpace ℂ ι := c2 • (e₀ + Complex.I • e₁) with huMinus_def
  have hc2_sq : c2 * c2 = (2 : ℂ)⁻¹ := by
    simp only [c2, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast; rfl
  have hnorm_onb : ∀ (α β : ℂ) (u v : EuclideanSpace ℂ ι),
      ‖u‖ = 1 → ‖v‖ = 1 → ⟪u, v⟫_ℂ = 0 →
      ‖α • u + β • v‖ ^ 2 = ‖α‖ ^ 2 + ‖β‖ ^ 2 := by
    intro α β u v hu hv huv
    have h0 : ⟪α • u, β • v⟫_ℂ = 0 := by rw [inner_smul_left, inner_smul_right, huv]; simp
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (α • u) (β • v) h0
    simpa [sq, norm_smul, hu, hv] using hpyth
  have hc2_norm_sq : ‖c2‖ ^ 2 = 1 / 2 := by
    simp only [c2, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  have huP_norm : ‖uPlus‖ = 1 := by
    have hsq : ‖uPlus‖ ^ 2 = 1 := by
      have heq : uPlus = c2 • e₀ + (-(c2 * Complex.I)) • e₁ := by
        rw [huPlus_def]; module
      rw [heq, hnorm_onb _ _ e₀ e₁ he₀_norm he₁_norm he_orth, norm_neg, norm_mul,
        Complex.norm_I, mul_one, hc2_norm_sq]
      norm_num
    nlinarith [norm_nonneg uPlus]
  have huM_norm : ‖uMinus‖ = 1 := by
    have hsq : ‖uMinus‖ ^ 2 = 1 := by
      have heq : uMinus = c2 • e₀ + (c2 * Complex.I) • e₁ := by
        rw [huMinus_def]; module
      rw [heq, hnorm_onb _ _ e₀ e₁ he₀_norm he₁_norm he_orth, norm_mul,
        Complex.norm_I, mul_one, hc2_norm_sq]
      norm_num
    nlinarith [norm_nonneg uMinus]
  have hu_orth : ⟪uPlus, uMinus⟫_ℂ = 0 := by
    have hP : uPlus = c2 • e₀ + (-(c2 * Complex.I)) • e₁ := by rw [huPlus_def]; module
    have hM : uMinus = c2 • e₀ + (c2 * Complex.I) • e₁ := by rw [huMinus_def]; module
    have hinner_onb : ∀ (a b c d : ℂ) (u v : EuclideanSpace ℂ ι),
        ‖u‖ = 1 → ‖v‖ = 1 → ⟪u, v⟫_ℂ = 0 →
        ⟪a • u + b • v, c • u + d • v⟫_ℂ =
          (starRingEnd ℂ) a * c + (starRingEnd ℂ) b * d := by
      intro a b c d u v hu hv huv
      have hvu : ⟪v, u⟫_ℂ = 0 := by rw [← inner_conj_symm, huv, map_zero]
      rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K,
        inner_self_eq_norm_sq_to_K, hu, hv, huv, hvu]
      simp
    rw [hP, hM, hinner_onb _ _ _ _ e₀ e₁ he₀_norm he₁_norm he_orth]
    have hc2_conj : (starRingEnd ℂ) c2 = c2 := Complex.conj_ofReal _
    simp only [map_neg, map_mul, Complex.conj_I, hc2_conj]
    have hI : -Complex.I * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
    calc c2 * c2 + -(c2 * -Complex.I) * (c2 * Complex.I)
        = c2 * c2 * (1 - (-Complex.I * Complex.I)) := by ring
      _ = 0 := by rw [hI, sub_self, mul_zero]
  have hQuP : groverIterate ψ hψ good uPlus =
      Complex.exp (2 * Complex.I * (θ : ℂ)) • uPlus := by
    rw [huPlus_def]
    simp only [map_smul, map_sub, hQe₀, hQe₁]
    have hexp : Complex.exp (2 * Complex.I * (θ : ℂ)) =
        (Real.cos (2 * θ) : ℂ) + (Real.sin (2 * θ) : ℂ) * Complex.I := by
      rw [show 2 * Complex.I * (θ : ℂ) = ((2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    rw [hexp]
    ext x
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, WithLp.ofLp_add, Pi.smul_apply, Pi.sub_apply,
      Pi.add_apply, smul_eq_mul]
    linear_combination (c2 * (Real.sin (2 * θ) : ℂ) * e₁.ofLp x) * Complex.I_sq
  have hQuM : groverIterate ψ hψ good uMinus =
      Complex.exp (-2 * Complex.I * (θ : ℂ)) • uMinus := by
    rw [huMinus_def]
    simp only [map_smul, map_add, hQe₀, hQe₁]
    have hexp : Complex.exp (-2 * Complex.I * (θ : ℂ)) =
        (Real.cos (2 * θ) : ℂ) - (Real.sin (2 * θ) : ℂ) * Complex.I := by
      rw [show -2 * Complex.I * (θ : ℂ) = ((-(2 * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
        Real.sin_neg]
      push_cast; ring
    rw [hexp]
    ext x
    simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    linear_combination (c2 * (Real.sin (2 * θ) : ℂ) * e₁.ofLp x) * Complex.I_sq
  have hψ_u : ψ =
      (c2 * Complex.exp (Complex.I * (θ : ℂ))) • uPlus +
        (c2 * Complex.exp (-Complex.I * (θ : ℂ))) • uMinus := by
    have heP : Complex.exp (Complex.I * (θ : ℂ)) =
        (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    have heM : Complex.exp (-Complex.I * (θ : ℂ)) =
        (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
      rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
        Real.sin_neg]
      push_cast; ring
    rw [hψ_e, heP, heM, huPlus_def, huMinus_def]
    ext x
    simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have h1 :
        c2 * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) *
            (c2 * (e₀.ofLp x - Complex.I * e₁.ofLp x)) +
          c2 * ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I) *
            (c2 * (e₀.ofLp x + Complex.I * e₁.ofLp x)) =
        (2 * (c2 * c2)) *
          ((Real.cos θ : ℂ) * e₀.ofLp x - Complex.I ^ 2 * ((Real.sin θ : ℂ) * e₁.ofLp x)) := by
      ring
    rw [h1, hc2_sq, Complex.I_sq]
    ring
  have hQpow : ∀ k : ℕ, ((groverIterate ψ hψ good) ^ k) ψ =
      (c2 * Complex.exp (Complex.I * (θ : ℂ)) *
        Complex.exp (2 * Complex.I * (k : ℂ) * (θ : ℂ))) • uPlus +
      (c2 * Complex.exp (-Complex.I * (θ : ℂ)) *
        Complex.exp (-2 * Complex.I * (k : ℂ) * (θ : ℂ))) • uMinus := by
    intro k
    induction k with
    | zero => simp [hψ_u]
    | succ k ih =>
      rw [pow_succ']
      change groverIterate ψ hψ good (((groverIterate ψ hψ good) ^ k) ψ) = _
      have hmul_smul : ∀ (a b : ℂ) (v : EuclideanSpace ℂ ι), a • (b • v) = (a * b) • v :=
        fun a b v => smul_smul a b v
      rw [ih, map_add, LinearIsometry.map_smul _ _ uPlus, LinearIsometry.map_smul _ _ uMinus,
        hQuP, hQuM, hmul_smul _ _ uPlus, hmul_smul _ _ uMinus]
      have h1 :
          c2 * Complex.exp (Complex.I * (θ : ℂ)) *
              Complex.exp (2 * Complex.I * (k : ℂ) * (θ : ℂ)) *
              Complex.exp (2 * Complex.I * (θ : ℂ)) =
            c2 * Complex.exp (Complex.I * (θ : ℂ)) *
              Complex.exp (2 * Complex.I * ((k + 1 : ℕ) : ℂ) * (θ : ℂ)) := by
        rw [mul_assoc (c2 * Complex.exp _), ← Complex.exp_add]
        congr 2; push_cast; ring
      have h2 :
          c2 * Complex.exp (-Complex.I * (θ : ℂ)) *
              Complex.exp (-2 * Complex.I * (k : ℂ) * (θ : ℂ)) *
              Complex.exp (-2 * Complex.I * (θ : ℂ)) =
            c2 * Complex.exp (-Complex.I * (θ : ℂ)) *
              Complex.exp (-2 * Complex.I * ((k + 1 : ℕ) : ℂ) * (θ : ℂ)) := by
        rw [mul_assoc (c2 * Complex.exp _), ← Complex.exp_add]
        congr 2; push_cast; ring
      rw [h1, h2]
  let aPlus : ℂ := c2 * Complex.exp (Complex.I * (θ : ℂ)) *
    ((M : ℂ)⁻¹ * ∑ k : Fin M,
      Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) *
        ((θ / Real.pi - (y.val : ℝ) / M : ℝ) : ℂ)))
  let aMinus : ℂ := c2 * Complex.exp (-Complex.I * (θ : ℂ)) *
    ((M : ℂ)⁻¹ * ∑ k : Fin M,
      Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) *
        ((-θ / Real.pi - (y.val : ℝ) / M : ℝ) : ℂ)))
  have hslice : ∀ x : ι,
      (qaeState M ψ hψ good).ofLp (y, x) = (aPlus • uPlus + aMinus • uMinus).ofLp x := by
    intro x
    rw [qaeState_apply]
    simp_rw [hQpow, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, mul_add, Finset.sum_add_distrib, mul_add]
    have hP :
        (M : ℂ)⁻¹ * ∑ k : Fin M,
            Complex.exp (-2 * Real.pi * Complex.I * (y.val : ℂ) * (k.val : ℂ) / (M : ℂ)) *
              (c2 * Complex.exp (Complex.I * (θ : ℂ)) *
                Complex.exp (2 * Complex.I * (k.val : ℂ) * (θ : ℂ)) * uPlus.ofLp x) =
          aPlus * uPlus.ofLp x := by
      simp only [aPlus]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hexp :
          Complex.exp (-2 * Real.pi * Complex.I * (y.val : ℂ) * (k.val : ℂ) / (M : ℂ)) *
            Complex.exp (2 * Complex.I * (k.val : ℂ) * (θ : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) *
            ((θ / Real.pi - (y.val : ℝ) / M : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1; push_cast; field_simp [Real.pi_ne_zero, Nat.cast_ne_zero.mpr hMpos.ne']; ring
      calc (M : ℂ)⁻¹ *
            (Complex.exp (-2 * Real.pi * Complex.I * (y.val : ℂ) * (k.val : ℂ) / (M : ℂ)) *
              (c2 * Complex.exp (Complex.I * (θ : ℂ)) *
                Complex.exp (2 * Complex.I * (k.val : ℂ) * (θ : ℂ)) * uPlus.ofLp x))
          = c2 * Complex.exp (Complex.I * (θ : ℂ)) * (M : ℂ)⁻¹ *
              (Complex.exp (-2 * Real.pi * Complex.I * (y.val : ℂ) * (k.val : ℂ) / (M : ℂ)) *
                Complex.exp (2 * Complex.I * (k.val : ℂ) * (θ : ℂ))) * uPlus.ofLp x := by ring
        _ = _ := by rw [hexp]; ring
    have hM_term :
        (M : ℂ)⁻¹ * ∑ k : Fin M,
            Complex.exp (-2 * Real.pi * Complex.I * (y.val : ℂ) * (k.val : ℂ) / (M : ℂ)) *
              (c2 * Complex.exp (-Complex.I * (θ : ℂ)) *
                Complex.exp (-2 * Complex.I * (k.val : ℂ) * (θ : ℂ)) * uMinus.ofLp x) =
          aMinus * uMinus.ofLp x := by
      simp only [aMinus]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hexp :
          Complex.exp (-2 * Real.pi * Complex.I * (y.val : ℂ) * (k.val : ℂ) / (M : ℂ)) *
            Complex.exp (-2 * Complex.I * (k.val : ℂ) * (θ : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) *
            ((-θ / Real.pi - (y.val : ℝ) / M : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1; push_cast; field_simp [Real.pi_ne_zero, Nat.cast_ne_zero.mpr hMpos.ne']; ring
      calc (M : ℂ)⁻¹ *
            (Complex.exp (-2 * Real.pi * Complex.I * (y.val : ℂ) * (k.val : ℂ) / (M : ℂ)) *
              (c2 * Complex.exp (-Complex.I * (θ : ℂ)) *
                Complex.exp (-2 * Complex.I * (k.val : ℂ) * (θ : ℂ)) * uMinus.ofLp x))
          = c2 * Complex.exp (-Complex.I * (θ : ℂ)) * (M : ℂ)⁻¹ *
              (Complex.exp (-2 * Real.pi * Complex.I * (y.val : ℂ) * (k.val : ℂ) / (M : ℂ)) *
                Complex.exp (-2 * Complex.I * (k.val : ℂ) * (θ : ℂ))) * uMinus.ofLp x := by
            ring
        _ = _ := by rw [hexp]; ring
    rw [hP, hM_term]
  simp_rw [hslice]
  rw [← EuclideanSpace.norm_sq_eq,
    hnorm_onb aPlus aMinus uPlus uMinus huP_norm huM_norm hu_orth]
  have hexpP_norm : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
  have hexpM_norm : ‖Complex.exp (-Complex.I * (θ : ℂ))‖ = 1 := by
    rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (-θ)
  have haP : ‖aPlus‖ ^ 2 = (1 / 2) * fejerKernel M (θ / Real.pi - (y.val : ℝ) / M) := by
    dsimp only [aPlus]
    rw [norm_mul, norm_mul, hexpP_norm, mul_one, mul_pow, hc2_norm_sq, fejerKernel]
  have haM : ‖aMinus‖ ^ 2 = (1 / 2) * fejerKernel M (-θ / Real.pi - (y.val : ℝ) / M) := by
    dsimp only [aMinus]
    rw [norm_mul, norm_mul, hexpM_norm, mul_one, mul_pow, hc2_norm_sq, fejerKernel]
  rw [haP, haM]


/-- Exact probability of measuring `y : ZMod M` in the precision register of `qaeState`,
expressed via the Fejér kernel at angle `θ = arcsin √ν`. -/
theorem qae_regProb_eq (M : ℕ) [NeZero M] (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1)
    (good : ι → Bool) (y : ZMod M) :
    let ν := Cslib.Quantum.measureProb ψ (Finset.univ.filter fun x => good x = true)
    let θ := Real.arcsin (Real.sqrt ν)
    ∑ x : ι, ‖(qaeState M ψ hψ good).ofLp (y, x)‖ ^ 2 =
      (1 / 2) * fejerKernel M (θ / Real.pi - (y.val : ℝ) / M) +
        (1 / 2) * fejerKernel M (-θ / Real.pi - (y.val : ℝ) / M) := by
  intro ν θ
  have hMpos : 0 < M := NeZero.pos M
  let ψ₁ : EuclideanSpace ℂ ι :=
    WithLp.toLp 2 fun x => if good x then ψ.ofLp x else 0
  let ψ₀ : EuclideanSpace ℂ ι :=
    WithLp.toLp 2 fun x => if good x then 0 else ψ.ofLp x
  have hdecomp : ψ = ψ₀ + ψ₁ := by
    ext x
    simp only [ψ₀, ψ₁, WithLp.ofLp_add, Pi.add_apply]
    change ψ.ofLp x = (if good x = true then 0 else ψ.ofLp x) +
      (if good x = true then ψ.ofLp x else 0)
    split_ifs <;> simp
  have horth : ⟪ψ₀, ψ₁⟫_ℂ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_eq_zero fun x _ => ?_
    simp only [ψ₀, ψ₁, Pi.star_apply]
    change (if good x = true then ψ.ofLp x else 0) *
      star (if good x = true then 0 else ψ.ofLp x) = 0
    split_ifs <;> simp
  have hnorm1_sq : ‖ψ₁‖ ^ 2 = ν := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [ν, Cslib.Quantum.measureProb, ψ₁]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => good x = true)]
    have h0 : ∑ x ∈ Finset.univ.filter (fun x => ¬ good x = true),
        ‖(WithLp.toLp 2 fun x => if good x = true then ψ.ofLp x else 0 :
          EuclideanSpace ℂ ι).ofLp x‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      change ‖if good x = true then ψ.ofLp x else 0‖ ^ 2 = 0
      simp [(Finset.mem_filter.mp hx).2]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun x hx => ?_
    change ‖if good x = true then ψ.ofLp x else 0‖ ^ 2 = ‖ψ.ofLp x‖ ^ 2
    simp [(Finset.mem_filter.mp hx).2]
  have hnorm0_sq : ‖ψ₀‖ ^ 2 = 1 - ν := by
    have hsum : ‖ψ₀‖ ^ 2 + ‖ψ₁‖ ^ 2 = 1 := by
      have h1 : ‖ψ₀ + ψ₁‖ ^ 2 = ‖ψ₀‖ ^ 2 + ‖ψ₁‖ ^ 2 := by
        have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero ψ₀ ψ₁ horth
        simpa [sq] using this
      rw [← hdecomp, hψ, one_pow] at h1
      exact h1.symm
    linarith
  have hν0 : 0 ≤ ν := by nlinarith [norm_nonneg ψ₁]
  have hν1 : ν ≤ 1 := by nlinarith [norm_nonneg ψ₀]
  have hsin_θ : Real.sin θ = Real.sqrt ν :=
    Real.sin_arcsin (by linarith [Real.sqrt_nonneg ν]) (by rw [Real.sqrt_le_one]; exact hν1)
  have hcos_θ : Real.cos θ = Real.sqrt (1 - ν) := by
    rw [Real.cos_arcsin, Real.sq_sqrt hν0]
  by_cases hν_zero : ν = 0
  · have hψ₁0 : ψ₁ = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg ψ₁])
    have hψ_eq : ψ = ψ₀ := by rw [hdecomp, hψ₁0, add_zero]
    have hQψ : groverIterate ψ hψ good ψ = ψ := by
      have hS : phaseFlipGood good ψ = ψ := by
        ext x
        rw [phaseFlipGood_apply, hψ_eq]
        change (if good x = true then -(if good x = true then 0 else ψ.ofLp x)
          else (if good x = true then 0 else ψ.ofLp x)) =
          (if good x = true then 0 else ψ.ofLp x)
        split_ifs <;> simp
      rw [groverIterate, LinearIsometry.coe_comp, Function.comp_apply, hS, reflectAbout_apply,
        inner_self_eq_norm_sq_to_K, hψ]
      simp [two_smul]
    have hQpow : ∀ k : ℕ, ((groverIterate ψ hψ good) ^ k) ψ = ψ := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ']
        change groverIterate ψ hψ good (((groverIterate ψ hψ good) ^ k) ψ) = ψ
        rw [ih, hQψ]
    have hθ0 : θ = 0 := by simp [θ, hν_zero]
    simp_rw [qaeState_apply, hQpow, ← Finset.sum_mul, ← mul_assoc]
    simp_rw [norm_mul, mul_pow, ← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq, hψ, one_pow,
      mul_one]
    rw [← mul_pow, ← norm_mul]
    have hfejer :
        ‖(M : ℂ)⁻¹ * ∑ k : Fin M,
            Complex.exp (-2 * Real.pi * Complex.I * (y.val : ℂ) * (k.val : ℂ) / (M : ℂ))‖ ^ 2 =
          fejerKernel M (-(y.val : ℝ) / M) := by
      unfold fejerKernel
      congr 2; congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1; push_cast; ring
    rw [hfejer, hθ0, zero_div, neg_zero, zero_div, zero_sub, neg_div]
    ring
  · by_cases hν_one : ν = 1
    · have hψ₀0 : ψ₀ = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg ψ₀])
      have hψ_eq : ψ = ψ₁ := by rw [hdecomp, hψ₀0, zero_add]
      have hQψ : groverIterate ψ hψ good ψ = -ψ := by
        have hS : phaseFlipGood good ψ = -ψ := by
          ext x
          rw [phaseFlipGood_apply, hψ_eq]
          simp only [WithLp.ofLp_neg, Pi.neg_apply]
          change (if good x = true then -(if good x = true then ψ.ofLp x else 0)
            else (if good x = true then ψ.ofLp x else 0)) =
            -(if good x = true then ψ.ofLp x else 0)
          split_ifs <;> simp
        rw [groverIterate, LinearIsometry.coe_comp, Function.comp_apply, hS, reflectAbout_apply,
          inner_neg_right, inner_self_eq_norm_sq_to_K, hψ]
        simp only [one_pow, map_one, mul_neg, mul_one, sub_neg_eq_add, neg_smul, two_smul]
        abel
      have hQpow : ∀ k : ℕ, ((groverIterate ψ hψ good) ^ k) ψ = ((-1 : ℂ) ^ k) • ψ := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ']
          change groverIterate ψ hψ good (((groverIterate ψ hψ good) ^ k) ψ) = _
          rw [ih, map_smul, hQψ, smul_neg, pow_succ, mul_neg_one, neg_smul]
      have hθpi : θ = Real.pi / 2 := by simp [θ, hν_one]
      have hneg1 : ∀ k : ℕ, (-1 : ℂ) ^ k = Complex.exp (Real.pi * Complex.I * (k : ℂ)) := by
        intro k
        rw [show Real.pi * Complex.I * (k : ℂ) = (k : ℂ) * (Real.pi * Complex.I) by ring,
          Complex.exp_nat_mul, Complex.exp_pi_mul_I]
      simp_rw [qaeState_apply, hQpow, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        ← mul_assoc, ← Finset.sum_mul, ← mul_assoc]
      simp_rw [norm_mul, mul_pow, ← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq, hψ, one_pow,
        mul_one]
      rw [← mul_pow, ← norm_mul]
      have hfejer_plus :
          ‖(M : ℂ)⁻¹ * ∑ k : Fin M,
              Complex.exp (-2 * Real.pi * Complex.I * (y.val : ℂ) * (k.val : ℂ) / (M : ℂ)) *
                (-1 : ℂ) ^ k.val‖ ^ 2 =
            fejerKernel M (1 / 2 - (y.val : ℝ) / M) := by
        unfold fejerKernel
        congr 2; congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hneg1, ← Complex.exp_add]
        congr 1; push_cast; field_simp [Nat.cast_ne_zero.mpr hMpos.ne']; ring
      have hfejer_minus :
          fejerKernel M (-1 / 2 - (y.val : ℝ) / M) = fejerKernel M (1 / 2 - (y.val : ℝ) / M) := by
        unfold fejerKernel
        congr 2; congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        have hdiff :
            2 * Real.pi * Complex.I * (k.val : ℂ) * ((-1 / 2 - (y.val : ℝ) / M : ℝ) : ℂ) =
              2 * Real.pi * Complex.I * (k.val : ℂ) * ((1 / 2 - (y.val : ℝ) / M : ℝ) : ℂ) +
                ((-k.val : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; ring
        rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [hfejer_plus, hθpi, show Real.pi / 2 / Real.pi = 1 / 2 by field_simp [Real.pi_ne_zero],
        show -(Real.pi / 2) / Real.pi = -1 / 2 by field_simp [Real.pi_ne_zero], hfejer_minus]
      ring
    · have hν_pos : 0 < ν := lt_of_le_of_ne hν0 (Ne.symm hν_zero)
      have h1ν_pos : 0 < 1 - ν := sub_pos.mpr (lt_of_le_of_ne hν1 hν_one)
      have hS0 : phaseFlipGood good ψ₀ = ψ₀ := by
        ext x
        rw [phaseFlipGood_apply]
        change (if good x = true then -(if good x = true then 0 else ψ.ofLp x)
          else (if good x = true then 0 else ψ.ofLp x)) =
          (if good x = true then 0 else ψ.ofLp x)
        split_ifs <;> simp
      have hS1 : phaseFlipGood good ψ₁ = -ψ₁ := by
        ext x
        rw [phaseFlipGood_apply]
        simp only [WithLp.ofLp_neg, Pi.neg_apply]
        change (if good x = true then -(if good x = true then ψ.ofLp x else 0)
          else (if good x = true then ψ.ofLp x else 0)) =
          -(if good x = true then ψ.ofLp x else 0)
        split_ifs <;> simp
      exact qae_regProb_eq_interior M ψ hψ good y ν θ ψ₀ ψ₁ hdecomp horth hnorm1_sq hnorm0_sq
        hν_pos h1ν_pos hsin_θ hcos_θ hS0 hS1

/-- The QAE estimator readout map from a measured basis state `y : ZMod M` to
`sin²(π * y.val / M) ∈ [0, 1]`. -/
noncomputable def qaeEstimate (M : ℕ) (y : ZMod M) : ℝ :=
  Real.sin (Real.pi * (y.val : ℝ) / M) ^ 2

/-- The single-shot QAE output distribution on `ℝ`. -/
noncomputable def qaeSingleShotPMF (M : ℕ) [NeZero M] (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1)
    (good : ι → Bool) : PMF ℝ :=
  (Cslib.Quantum.measure (qaeState M ψ hψ good) (norm_qaeState M ψ hψ good)).map
    (fun p => qaeEstimate M p.1)

theorem qaeSingleShotPMF_eq (M : ℕ) [NeZero M] (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1)
    (good : ι → Bool) :
    qaeSingleShotPMF M ψ hψ good =
      (Cslib.Quantum.measure (qaeState M ψ hψ good) (norm_qaeState M ψ hψ good)).map
        (fun p => qaeEstimate M p.1) := by
  rfl

/-- **Brassard–Høyer–Mosca–Tapp (2002) Theorem 12 (Single-Shot QAE Guarantee)**:
for any `M ≥ 2`, measuring `qaeState M ψ hψ good` yields an estimate `νHat = sin²(π y / M)`
satisfying `|νHat - ν| ≤ 2π √ν / M + π² / M²` with probability at least `8 / π²`. -/
theorem qae_single_shot_guarantee (M : ℕ) [NeZero M] (hM2 : 2 ≤ M)
    (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) (good : ι → Bool) :
    let ν := Cslib.Quantum.measureProb ψ (Finset.univ.filter fun x => good x = true)
    ((qaeSingleShotPMF M ψ hψ good).toOuterMeasure
      {v | 2 * Real.pi * Real.sqrt ν / M + Real.pi ^ 2 / (M : ℝ) ^ 2 < |v - ν|}).toReal ≤
        1 - 8 / Real.pi ^ 2 := by
  classical
  intro ν
  have hMpos : 0 < M := by omega
  have hMreal : (0 : ℝ) < M := Nat.cast_pos.mpr hMpos
  have hM2R : (2 : ℝ) ≤ M := by exact_mod_cast hM2
  have hν0 : 0 ≤ ν := Cslib.Quantum.measureProb_nonneg _ _
  have hν1 : ν ≤ 1 := by
    calc ν ≤ Cslib.Quantum.measureProb ψ Finset.univ :=
          Cslib.Quantum.measureProb_le_measureProb_univ _ _
      _ = ‖ψ‖ ^ 2 := Cslib.Quantum.measureProb_univ ψ
      _ = 1 := by rw [hψ, one_pow]
  set θ : ℝ := Real.arcsin (Real.sqrt ν)
  have hθ0 : 0 ≤ θ := Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _)
  have hθ1 : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hsin_θ : Real.sin θ = Real.sqrt ν :=
    Real.sin_arcsin (by linarith [Real.sqrt_nonneg ν]) (by rw [Real.sqrt_le_one]; exact hν1)
  have hsin_sq_θ : Real.sin θ ^ 2 = ν := by rw [hsin_θ, Real.sq_sqrt hν0]
  set a : ℝ := (M : ℝ) * θ / Real.pi
  have ha0 : 0 ≤ a := by positivity
  have ha_le : a ≤ (M : ℝ) / 2 := by
    rw [div_le_iff₀ Real.pi_pos]
    have : θ * 2 ≤ Real.pi := by linarith
    nlinarith
  set k : ℕ := ⌊a⌋₊
  have hk_le : (k : ℝ) ≤ a := Nat.floor_le ha0
  have ha_lt_k1 : a < (k : ℝ) + 1 := Nat.lt_floor_add_one a
  have hk_lt_M : k < M := by
    have hk_le_half : (k : ℝ) ≤ (M : ℝ) / 2 := hk_le.trans ha_le
    have hlt : (k : ℝ) < (M : ℝ) := by linarith
    exact_mod_cast hlt
  let y1 : ZMod M := (k : ZMod M)
  let y2 : ZMod M := ((k + 1 : ℕ) : ZMod M)
  let S : Finset (ZMod M) := {y1, y2, -y1, -y2}
  have hgood_S : ∀ y ∈ S,
      |qaeEstimate M y - ν| ≤ 2 * Real.pi * Real.sqrt ν / M + Real.pi ^ 2 / (M : ℝ) ^ 2 := by
    have hbound_k : ∀ j : ℕ, |((j : ℝ) - a)| ≤ 1 →
        |Real.sin (Real.pi * (((j : ZMod M).val : ℝ)) / M) ^ 2 - ν| ≤
          2 * Real.pi * Real.sqrt ν / M + Real.pi ^ 2 / (M : ℝ) ^ 2 := by
      intro j hj
      have hsin_mod : Real.sin (Real.pi * (((j : ZMod M).val : ℝ)) / M) ^ 2 =
          Real.sin (Real.pi * (j : ℝ) / M) ^ 2 := by
        have hq : j = M * (j / M) + j % M := (Nat.div_add_mod j M).symm
        have hval : (j : ZMod M).val = j % M := ZMod.val_natCast (n := M) j
        rw [hval]
        have harg : Real.pi * (j : ℝ) / M =
            Real.pi * ((j % M : ℕ) : ℝ) / M + ((j / M : ℕ) : ℝ) * Real.pi := by
          have hj_cast : (j : ℝ) = (M : ℝ) * ((j / M : ℕ) : ℝ) + ((j % M : ℕ) : ℝ) := by
            exact_mod_cast hq
          rw [hj_cast]
          field_simp [hMreal.ne']
          ring
        rw [harg, Real.sin_add_nat_mul_pi, mul_pow, ← pow_mul, mul_comm (j / M) 2, pow_mul,
          neg_one_sq, one_pow, one_mul]
      rw [hsin_mod]
      have hdiff : |Real.pi * (j : ℝ) / M - θ| ≤ Real.pi / M := by
        have heq : Real.pi * (j : ℝ) / M - θ = (Real.pi / M) * ((j : ℝ) - a) := by
          simp only [a]; field_simp [Real.pi_ne_zero, hMreal.ne']
        rw [heq, abs_mul, abs_of_pos (div_pos Real.pi_pos hMreal)]
        calc Real.pi / M * |(j : ℝ) - a| ≤ Real.pi / M * 1 :=
              mul_le_mul_of_nonneg_left hj (by positivity)
          _ = Real.pi / M := mul_one _
      have h := abs_sin_sq_sub_sin_sq_le hθ0 hθ1 hdiff
      calc |Real.sin (Real.pi * (j : ℝ) / M) ^ 2 - ν|
          = |Real.sin (Real.pi * (j : ℝ) / M) ^ 2 - Real.sin θ ^ 2| := by rw [hsin_sq_θ]
        _ ≤ 2 * (Real.pi / M) * Real.sin θ + (Real.pi / M) ^ 2 := h
        _ = 2 * Real.pi * Real.sqrt ν / M + Real.pi ^ 2 / (M : ℝ) ^ 2 := by
            rw [hsin_θ]; ring
    have hneg_est : ∀ z : ZMod M, qaeEstimate M (-z) = qaeEstimate M z := by
      intro z
      unfold qaeEstimate
      by_cases hz : z = 0
      · simp [hz]
      · have : NeZero z := ⟨hz⟩
        have hneg_val : (-z).val = M - z.val := ZMod.val_neg_of_ne_zero z
        rw [hneg_val, Nat.cast_sub (ZMod.val_lt z).le]
        have harg : Real.pi * ((M : ℝ) - (z.val : ℝ)) / M =
            Real.pi - Real.pi * (z.val : ℝ) / M := by
          field_simp [hMreal.ne']
        rw [harg, Real.sin_pi_sub]
    intro y hy
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact hbound_k k (by rw [abs_le]; constructor <;> linarith)
    · exact hbound_k (k + 1) (by push_cast; rw [abs_le]; constructor <;> linarith)
    · rw [hneg_est]; exact hbound_k k (by rw [abs_le]; constructor <;> linarith)
    · rw [hneg_est]; exact hbound_k (k + 1) (by push_cast; rw [abs_le]; constructor <;> linarith)
  have hS_prob : 8 / Real.pi ^ 2 ≤
      ∑ y ∈ S, ∑ x : ι, ‖(qaeState M ψ hψ good).ofLp (y, x)‖ ^ 2 := by
    simp_rw [qae_regProb_eq]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hfejer_per : ∀ (Δ : ℝ) (z : ℤ), fejerKernel M (Δ + z) = fejerKernel M Δ := by
      intro Δ z
      unfold fejerKernel
      congr 2; congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have harg :
          2 * Real.pi * Complex.I * (j.val : ℂ) * ((Δ + (z : ℝ) : ℝ) : ℂ) =
            2 * Real.pi * Complex.I * (j.val : ℂ) * (Δ : ℂ) +
              (((j.val : ℤ) * z : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hval_y1 : (y1.val : ℝ) = (k : ℝ) := by
      exact_mod_cast ZMod.val_natCast_of_lt hk_lt_M
    have hval_y2_mod : ∃ q : ℤ, ((y2.val : ℝ) / M) = ((k : ℝ) + 1) / M - q := by
      by_cases hk1 : k + 1 < M
      · refine ⟨0, ?_⟩
        have hv : y2.val = k + 1 := ZMod.val_natCast_of_lt hk1
        rw [hv]; push_cast; ring
      · have hk1_eq : k + 1 = M := by omega
        refine ⟨1, ?_⟩
        have hv : y2.val = 0 := by
          have hy2_eq : y2 = (M : ZMod M) := by dsimp only [y2]; rw [hk1_eq]
          rw [hy2_eq, ZMod.natCast_self, ZMod.val_zero]
        have hk1_real : (k : ℝ) + 1 = (M : ℝ) := by exact_mod_cast hk1_eq
        rw [hv, hk1_real]; push_cast; field_simp [hMreal.ne']; ring
    have hval_neg : ∀ z : ZMod M, ∃ q : ℤ, ((-z).val : ℝ) / M = -(z.val : ℝ) / M + q := by
      intro z
      by_cases hz : z = 0
      · refine ⟨0, ?_⟩; simp [hz]
      · refine ⟨1, ?_⟩
        have : NeZero z := ⟨hz⟩
        rw [ZMod.val_neg_of_ne_zero z, Nat.cast_sub (ZMod.val_lt z).le]
        push_cast; field_simp [hMreal.ne']; ring
    have hy1_ne_y2 : y1 ≠ y2 := by
      intro hEq
      have h1 : (1 : ZMod M) = 0 := by
        have h : (k : ZMod M) + 1 = (k : ZMod M) := by simpa [y1, y2, Nat.cast_add] using hEq.symm
        simpa using h
      have hM1 : M = 1 := ZMod.subsingleton_iff.mp (subsingleton_of_zero_eq_one h1.symm)
      omega
    have hny1_ne_ny2 : -y1 ≠ -y2 := fun h => hy1_ne_y2 (neg_inj.mp h)
    set α : ℝ := a - (k : ℝ)
    have hα0 : 0 ≤ α := by linarith
    have hα1 : α < 1 := by linarith
    have hplus : 8 / Real.pi ^ 2 ≤
        ∑ y ∈ S, fejerKernel M (θ / Real.pi - (y.val : ℝ) / M) := by
      have hsub : ({y1, y2} : Finset (ZMod M)) ⊆ S := by
        intro z hz; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl <;> tauto
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
        fejerKernel_nonneg _ _)
      rw [Finset.sum_pair hy1_ne_y2]
      have h1_arg : θ / Real.pi - (y1.val : ℝ) / M = α / M := by
        rw [hval_y1]; simp only [α, a]; field_simp [Real.pi_ne_zero, hMreal.ne']
      obtain ⟨q2, hq2⟩ := hval_y2_mod
      have h2_arg : θ / Real.pi - (y2.val : ℝ) / M = (-(1 - α) / M) + q2 := by
        rw [hq2]; simp only [α, a]; field_simp [Real.pi_ne_zero, hMreal.ne']; ring
      rw [h1_arg, h2_arg, hfejer_per]
      rcases eq_or_lt_of_le hα0 with hα_eq | hα_pos
      · rw [← hα_eq, zero_div]
        have h1 : fejerKernel M 0 = 1 := by simpa using fejerKernel_int hMpos 0
        rw [h1]
        have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have h8 : 8 / Real.pi ^ 2 ≤ 1 := by
          rw [div_le_one (pow_pos Real.pi_pos 2)]; nlinarith
        linarith [fejerKernel_nonneg M (-(1 - 0) / M)]
      · have hb1 := sinc_sq_le_fejerKernel hMpos
          (div_ne_zero hα_pos.ne' hMreal.ne')
          (by rw [abs_of_pos (div_pos hα_pos hMreal), div_lt_one hMreal]; linarith)
        have hb2 := sinc_sq_le_fejerKernel hMpos
          (div_ne_zero (by linarith : -(1 - α) ≠ 0) hMreal.ne')
          (by
            rw [abs_div, abs_neg, abs_of_pos (by linarith : 0 < 1 - α), abs_of_pos hMreal,
              div_lt_one hMreal]
            linarith)
        have h1_eq : Real.pi * (M : ℝ) * (α / M) = Real.pi * α := by
          field_simp [hMreal.ne']
        have h2_eq : Real.pi * (M : ℝ) * (-(1 - α) / M) = -(Real.pi * (1 - α)) := by
          field_simp [hMreal.ne']
        rw [h1_eq] at hb1
        rw [h2_eq, Real.sin_neg, neg_sq, neg_sq] at hb2
        linarith [eight_div_pi_sq_le_sinc_sq_pair hα_pos hα1]
    have hminus : 8 / Real.pi ^ 2 ≤
        ∑ y ∈ S, fejerKernel M (-θ / Real.pi - (y.val : ℝ) / M) := by
      have hsub : ({-y1, -y2} : Finset (ZMod M)) ⊆ S := by
        intro z hz; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl <;> tauto
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
        fejerKernel_nonneg _ _)
      rw [Finset.sum_pair hny1_ne_ny2]
      obtain ⟨q1, hq1⟩ := hval_neg y1
      obtain ⟨q2, hq2⟩ := hval_neg y2
      obtain ⟨q2', hq2'⟩ := hval_y2_mod
      have h1_arg : -θ / Real.pi - ((-y1).val : ℝ) / M = (-α / M) + (-q1 : ℤ) := by
        rw [hq1, hval_y1]; simp only [α, a]; push_cast
        field_simp [Real.pi_ne_zero, hMreal.ne']; ring
      have h2_arg : -θ / Real.pi - ((-y2).val : ℝ) / M = ((1 - α) / M) + (-(q2 + q2') : ℤ) := by
        have hq2'' : -(y2.val : ℝ) / M = -(((k : ℝ) + 1) / M - q2') := by
          rw [neg_div, hq2']
        rw [hq2, hq2'']; simp only [α, a]; push_cast
        field_simp [Real.pi_ne_zero, hMreal.ne']; ring
      rw [h1_arg, h2_arg, hfejer_per, hfejer_per]
      rcases eq_or_lt_of_le hα0 with hα_eq | hα_pos
      · rw [← hα_eq, neg_zero, zero_div]
        have h1 : fejerKernel M 0 = 1 := by simpa using fejerKernel_int hMpos 0
        rw [h1]
        have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have h8 : 8 / Real.pi ^ 2 ≤ 1 := by
          rw [div_le_one (pow_pos Real.pi_pos 2)]; nlinarith
        linarith [fejerKernel_nonneg M ((1 - 0) / M)]
      · have hb1 := sinc_sq_le_fejerKernel hMpos
          (div_ne_zero (by linarith : -α ≠ 0) hMreal.ne')
          (by
            rw [abs_div, abs_neg, abs_of_pos hα_pos, abs_of_pos hMreal, div_lt_one hMreal]
            linarith)
        have hb2 := sinc_sq_le_fejerKernel hMpos
          (div_ne_zero (by linarith : 1 - α ≠ 0) hMreal.ne')
          (by rw [abs_of_pos (div_pos (by linarith) hMreal), div_lt_one hMreal]; linarith)
        have h1_eq : Real.pi * (M : ℝ) * (-α / M) = -(Real.pi * α) := by
          field_simp [hMreal.ne']
        have h2_eq : Real.pi * (M : ℝ) * ((1 - α) / M) = Real.pi * (1 - α) := by
          field_simp [hMreal.ne']
        rw [h1_eq, Real.sin_neg, neg_sq, neg_sq] at hb1
        rw [h2_eq] at hb2
        linarith [eight_div_pi_sq_le_sinc_sq_pair hα_pos hα1]
    linarith
  let T : Finset (ZMod M × ι) := S ×ˢ Finset.univ
  have hbad_sub :
      ((fun p : ZMod M × ι => qaeEstimate M p.1) ⁻¹'
        {v | 2 * Real.pi * Real.sqrt ν / M + Real.pi ^ 2 / (M : ℝ) ^ 2 < |v - ν|}) ⊆
      (Tᶜ : Finset (ZMod M × ι)) := by
    intro p hp
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hp
    simp only [Finset.mem_coe, Finset.mem_compl, T, Finset.mem_product, Finset.mem_univ, and_true]
    intro hpS
    exact not_le_of_gt hp (hgood_S p.1 hpS)
  rw [qaeSingleShotPMF, PMF.toOuterMeasure_map_apply]
  refine (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (PMF.toOuterMeasure_mono _ fun p hp => hbad_sub hp.1)).trans ?_
  rw [Cslib.Quantum.measure_toOuterMeasure_apply,
    ENNReal.toReal_ofReal (Cslib.Quantum.measureProb_nonneg _ _),
    Cslib.Quantum.measureProb_compl, norm_qaeState, one_pow]
  have hT_prob : Cslib.Quantum.measureProb (qaeState M ψ hψ good) T =
      ∑ y ∈ S, ∑ x : ι, ‖(qaeState M ψ hψ good).ofLp (y, x)‖ ^ 2 := by
    simp only [Cslib.Quantum.measureProb, T, Finset.sum_product]
  linarith

/-- Single-shot QAE fails with probability at most `1 / 3` (since `1 - 8 / π² < 1 / 3`). -/
theorem qae_single_shot_fail_le_one_third (M : ℕ) [NeZero M] (hM2 : 2 ≤ M)
    (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) (good : ι → Bool) :
    let ν := Cslib.Quantum.measureProb ψ (Finset.univ.filter fun x => good x = true)
    ((qaeSingleShotPMF M ψ hψ good).toOuterMeasure
      {v | 2 * Real.pi * Real.sqrt ν / M + Real.pi ^ 2 / (M : ℝ) ^ 2 < |v - ν|}).toReal ≤
        1 / 3 := by
  refine (qae_single_shot_guarantee M hM2 ψ hψ good).trans ?_
  have hpi : Real.pi < 3.15 := by linarith [Real.pi_lt_d4]
  have hpi2 : Real.pi ^ 2 < 12 := by nlinarith [Real.pi_pos]
  have hge : (2 : ℝ) / 3 ≤ 8 / Real.pi ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (pow_pos Real.pi_pos 2)]
    linarith
  linarith

end QAE

/-! ### Median-trick probability amplification for arbitrary `PMF ℝ` -/

/-- **General PMF Median Trick**: if a real-valued estimator `μ : PMF ℝ` misses `ν` by more than
`t` with probability at most `1 / 3`, then the median of `2 * r` independent draws misses `ν` by
more than `t` with probability at most `(8 / 9) ^ r`. -/
theorem pmf_median_amplify_le (μ : PMF ℝ) {ν t : ℝ}
    (hμ : (μ.toOuterMeasure {v | t < |v - ν|}).toReal ≤ 1 / 3) (r : ℕ) :
    (((Cslib.Probability.PMF.iid μ (2 * r)).map Cslib.median).toOuterMeasure
      {v | t < |v - ν|}).toReal ≤ (8 / 9 : ℝ) ^ r := by
  classical
  let bad : ℝ → Bool := fun v => decide (t < |v - ν|)
  have hq : ((μ.map bad) true).toReal ≤ 1 / 3 := by
    have hpre : bad ⁻¹' {true} = {v | t < |v - ν|} := by
      ext v; simp [bad]
    have h1 : (μ.map bad) true = μ.toOuterMeasure {v | t < |v - ν|} := by
      rw [← hpre, ← PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_singleton]
    rw [h1]
    exact hμ
  have hiid := Cslib.Probability.PMF.iid_card_ge_le hq (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2) r
  have h4 : (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ r = (8 / 9 : ℝ) ^ r := by norm_num
  rw [h4, Cslib.Probability.PMF.iid_map, PMF.toOuterMeasure_map_apply] at hiid
  rw [PMF.toOuterMeasure_map_apply]
  refine (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (PMF.toOuterMeasure_mono _ ?_)).trans hiid
  rintro ω ⟨hω, _⟩
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hω ⊢
  by_contra hlt
  push Not at hlt
  have hgood_cnt :
      Fintype.card (Fin (2 * r)) <
        2 * (Finset.univ.filter fun i : Fin (2 * r) => |ω i - ν| ≤ t).card := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 * r)))) (fun i => bad (ω i) = true)
    rw [Finset.card_univ, Fintype.card_fin] at hsum
    have hcompl_eq :
        (Finset.univ.filter fun i : Fin (2 * r) => ¬ bad (ω i) = true) =
          (Finset.univ.filter fun i : Fin (2 * r) => |ω i - ν| ≤ t) := by
      ext i
      simp [bad, not_lt]
    rw [hcompl_eq] at hsum
    rw [Fintype.card_fin]
    omega
  exact not_le_of_gt hω (Cslib.abs_median_sub_le hgood_cnt)

/-- Number of median pairs `r(δ)` sufficient so that `(8 / 9) ^ r(δ) ≤ δ` for `0 < δ < 1`. -/
noncomputable def medianPairs (δ : ℝ) : ℕ :=
  Nat.ceil (Real.log (1 / δ) / Real.log (9 / 8))

/-- Explicit ceiling formula for `medianPairs δ`. -/
theorem medianPairs_eq (δ : ℝ) :
    medianPairs δ = Nat.ceil (Real.log (1 / δ) / Real.log (9 / 8)) := by
  rfl

/-- `(8 / 9) ^ (medianPairs δ) ≤ δ` for every `0 < δ`. -/
theorem eight_ninths_pow_medianPairs_le {δ : ℝ} (hδ0 : 0 < δ) :
    (8 / 9 : ℝ) ^ medianPairs δ ≤ δ := by
  have hlog_pos : 0 < Real.log (9 / 8) := Real.log_pos (by norm_num)
  have hceil : Real.log (1 / δ) / Real.log (9 / 8) ≤ (medianPairs δ : ℝ) :=
    Nat.le_ceil _
  have h1 : Real.log (1 / δ) ≤ (medianPairs δ : ℝ) * Real.log (9 / 8) :=
    (div_le_iff₀ hlog_pos).mp hceil
  have h2 : (medianPairs δ : ℝ) * Real.log (8 / 9) ≤ Real.log δ := by
    have hinv1 : Real.log (1 / δ) = -Real.log δ := by simp [Real.log_inv]
    have hinv2 : Real.log (9 / 8) = -Real.log (8 / 9) := by
      rw [← Real.log_inv]; norm_num
    rw [hinv1, hinv2] at h1
    linarith
  calc (8 / 9 : ℝ) ^ medianPairs δ
      = Real.exp ((medianPairs δ : ℝ) * Real.log (8 / 9)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]
    _ ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr h2
    _ = δ := Real.exp_log hδ0

end Papers.arxiv_2604_18014
