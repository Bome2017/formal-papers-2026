module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratyay Datta, Aniruddha Deshmukh, Ashisha
   Kumar, "On certain mapping properties of a weighted totally geodesic $k$-plane transform on
   the real hyperbolic space", arXiv:2610.39502, https://arxiv.org/abs/2610.39502v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
public import Papers.arxiv_2610_39502.RadialTransforms

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Dual Weighted `k`-Plane Transform of Hyperbolic Sine–Cosine Powers

This module formalizes Proposition 3.13 (`\label{DualSinhCoshPowers}`, Eq. `(3.12)`) of Datta,
Deshmukh, and Kumar (`arXiv:2610.39502v1`), computing the exact formula for `R_α^*` acting on
`ξ ↦ sinh^{γ₁} d(0, ξ) cosh^{γ₂} d(0, ξ)` in terms of Gamma functions and Gauss's hypergeometric
function `₂F₁`, together with the Erratum 1 counterexample (`n = 3, k = 1, α = 1, γ₁ = γ₂ = 0`).

## Main declarations

* `Papers.arxiv_2610_39502.ordinaryHypergeometric_pos_of_pos_of_abs_lt_one`,
* `Papers.arxiv_2610_39502.eDualWeightedKPlaneTransform_sinh_cosh`,
* `Papers.arxiv_2610_39502.dualWeightedKPlaneTransform_sinh_cosh`,
* `Papers.arxiv_2610_39502.erratum1_dualSinhCoshPowers_missing_half`.

## Source correspondence

* Section 3 (`\label{TransfosmPreliminariesSection}`, lines 404–432):
  * Proposition 3.13 (`\label{DualSinhCoshPowers}`, Eq. `(3.12)`
    `\label{DualSinhCpshPowersEquation}`):
    `dualWeightedKPlaneTransform_sinh_cosh` (and `eDualWeightedKPlaneTransform_sinh_cosh`),
    with the missing factor `1 / 2` restored.

## Formalization Notes

* **Erratum 1 (Proposition 3.13 `\label{DualSinhCoshPowers}`, Eq. `(3.12)`)**:
  The substitution `s² = sinh² d(0, x) t` produces `ds = (1 / 2) sinh² d(0, x) s⁻¹ dt`, so the
  printed formula in Eq. `(3.12)` omits an overall factor `1 / 2`. We prove the repaired identity
  with `1 / 2` in `dualWeightedKPlaneTransform_sinh_cosh` and give an explicit counterexample to
  the printed formula (`erratum1_dualSinhCoshPowers_missing_half`) at `n = 3, k = 1, α = 1,
  γ₁ = γ₂ = 0`, where `R₁^* 1 = 1` everywhere while the printed RHS equals `2`.
-/

public section

noncomputable section

open Bundle Manifold MeasureTheory Metric Set Filter Topology
open TauCeti TauCeti.Manifold TauCeti.Mostow
open scoped ENNReal InnerProductSpace Manifold Matrix Real Interval

namespace Papers.arxiv_2610_39502

/-! ### 1. Positivity of `₂F₁` for Positive Parameters -/

/-- Positivity of Gauss's hypergeometric function `ordinaryHypergeometric a b c x` when
`0 < a`, `a < c`, and `x ∈ [0, 1)` (actually any `|x| < 1` via Euler's integral!). -/
theorem ordinaryHypergeometric_pos_of_pos_of_abs_lt_one {a b c x : ℝ}
    (ha : 0 < a) (hac : a < c) (hx : |x| < 1) :
    0 < ordinaryHypergeometric a b c x := by
  rw [Real.ordinaryHypergeometric_eq_euler_integral b ha hac hx]
  refine mul_pos (div_pos (Real.Gamma_pos_of_pos (ha.trans hac))
    (mul_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos (sub_pos.mpr hac)))) ?_
  rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  have hI_int : IntervalIntegrable
      (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (c - a - 1) * (1 - x * t) ^ (-b)) volume 0 1 := by
    let M : ℝ := (max (1 - |x|)⁻¹ (1 + |x|)) ^ |b|
    have hxt_bnd : ∀ t ∈ Icc (0 : ℝ) 1, (1 - x * t) ^ (-b) ≤ M := by
      intro t ht
      have hpos : 0 < 1 - x * t := by
        have h1 : |x * t| < 1 := by
          rw [abs_mul, abs_of_nonneg ht.1]
          exact (mul_le_of_le_one_right (abs_nonneg x) ht.2).trans_lt hx
        linarith [(abs_lt.mp h1).2]
      have hlo : 1 - |x| ≤ 1 - x * t := by
        have : x * t ≤ |x| := (le_abs_self (x * t)).trans (by
          rw [abs_mul, abs_of_nonneg ht.1]; exact mul_le_of_le_one_right (abs_nonneg x) ht.2)
        linarith
      have hhi : 1 - x * t ≤ 1 + |x| := by
        have : -|x| ≤ x * t := by
          have := (neg_abs_le (x * t))
          have h2 : |x * t| ≤ |x| := by
            rw [abs_mul, abs_of_nonneg ht.1]; exact mul_le_of_le_one_right (abs_nonneg x) ht.2
          linarith
        linarith
      have h1x : 0 < 1 - |x| := sub_pos.mpr hx
      by_cases hb0 : 0 ≤ -b
      · calc (1 - x * t) ^ (-b) ≤ (1 + |x|) ^ (-b) :=
            Real.rpow_le_rpow hpos.le hhi hb0
          _ ≤ (max (1 - |x|)⁻¹ (1 + |x|)) ^ (-b) :=
            Real.rpow_le_rpow (by positivity) (le_max_right _ _) hb0
          _ = M := by simp [M, abs_of_nonpos (by linarith : b ≤ 0)]
      · have hb_pos : 0 < b := by linarith
        have hinv : (1 - x * t)⁻¹ ≤ (1 - |x|)⁻¹ :=
          inv_anti₀ h1x hlo
        have hpow_eq : (1 - x * t) ^ (-b) = ((1 - x * t)⁻¹) ^ b := by
          rw [Real.rpow_neg hpos.le, Real.inv_rpow hpos.le]
        rw [hpow_eq]
        calc ((1 - x * t)⁻¹) ^ b ≤ ((1 - |x|)⁻¹) ^ b :=
            Real.rpow_le_rpow (inv_nonneg.mpr hpos.le) hinv hb_pos.le
          _ ≤ (max (1 - |x|)⁻¹ (1 + |x|)) ^ b :=
            Real.rpow_le_rpow (inv_nonneg.mpr h1x.le) (le_max_left _ _) hb_pos.le
          _ = M := by simp [M, abs_of_pos hb_pos]
    have hbeta : IntervalIntegrable (fun t : ℝ ↦ M * (t ^ (a - 1) * (1 - t) ^ (c - a - 1)))
        volume 0 1 :=
      (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha (sub_pos.mpr hac)
        ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩).const_mul M
    have hsm : AEStronglyMeasurable
        (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (c - a - 1) * (1 - x * t) ^ (-b))
        (volume.restrict (Ι 0 1)) := by
      have hm_eq : volume.restrict (Ι (0 : ℝ) 1) = volume.restrict (Ioo (0 : ℝ) 1) := by
        rw [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
        exact Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
      rw [hm_eq]
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      have h1_c : ContinuousOn (fun t : ℝ ↦ 1 - t) (Ioo 0 1) :=
        continuousOn_const.sub continuousOn_id
      have hxt_c : ContinuousOn (fun t : ℝ ↦ 1 - x * t) (Ioo 0 1) :=
        continuousOn_const.sub (continuousOn_const.mul continuousOn_id)
      refine (((continuousOn_id : ContinuousOn (fun t : ℝ ↦ t) (Ioo 0 1)).rpow_const
          fun t (ht : t ∈ Ioo (0 : ℝ) 1) ↦ Or.inl ht.1.ne').mul
        (h1_c.rpow_const fun t (ht : t ∈ Ioo (0 : ℝ) 1) ↦ Or.inl (sub_ne_zero.mpr ht.2.ne'))).mul
        (hxt_c.rpow_const fun t (ht : t ∈ Ioo (0 : ℝ) 1) ↦ Or.inl (by
          have h1 : |x * t| < 1 := by
            rw [abs_mul, abs_of_pos ht.1]
            exact (mul_le_of_le_one_right (abs_nonneg x) ht.2.le).trans_lt hx
          have hlt : x * t < 1 := (abs_lt.mp h1).2
          linarith))
    refine hbeta.mono_fun' hsm ?_
    have h1_ae : ∀ᵐ t ∂volume.restrict (Ι (0 : ℝ) 1), t ≠ 1 := by
      rw [ae_iff]
      have hsub : {a : ℝ | ¬a ≠ 1} ⊆ {1} := fun t ht ↦ by simpa using ht
      exact measure_mono_null hsub (by
        rw [Measure.restrict_apply (measurableSet_singleton _)]
        exact measure_mono_null Set.inter_subset_left (measure_singleton (1 : ℝ)))
    filter_upwards [ae_restrict_mem measurableSet_uIoc, h1_ae] with t ht hne
    rw [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
    have ht0 : 0 < t := ht.1
    have ht1 : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht.2 hne)
    have hxt_pos : 0 < 1 - x * t := by
      have h1 : |x * t| < 1 := by
        rw [abs_mul, abs_of_pos ht0]
        exact (mul_le_of_le_one_right (abs_nonneg x) ht.2).trans_lt hx
      linarith [(abs_lt.mp h1).2]
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos ht0 _).le
      (Real.rpow_pos_of_pos ht1 _).le) (Real.rpow_pos_of_pos hxt_pos _).le)]
    calc t ^ (a - 1) * (1 - t) ^ (c - a - 1) * (1 - x * t) ^ (-b)
        ≤ t ^ (a - 1) * (1 - t) ^ (c - a - 1) * M :=
          mul_le_mul_of_nonneg_left (hxt_bnd t ⟨ht0.le, ht.2⟩)
            (mul_nonneg (Real.rpow_pos_of_pos ht0 _).le (Real.rpow_pos_of_pos ht1 _).le)
      _ = M * (t ^ (a - 1) * (1 - t) ^ (c - a - 1)) := by ring
  have hint_pos : IntegrableOn
      (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (c - a - 1) * (1 - x * t) ^ (-b)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).mp hI_int
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hint_pos).mpr ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hxt : 0 < 1 - x * t := by
      have h1 : |x * t| < 1 := by
        rw [abs_mul, abs_of_pos ht.1]
        exact (mul_le_of_le_one_right (abs_nonneg x) ht.2).trans_lt hx
      linarith [(abs_lt.mp h1).2]
    exact mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos ht.1 _).le
      (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _)) (Real.rpow_pos_of_pos hxt _).le
  · have hsub : Ioo (0 : ℝ) 1 ⊆
        Function.support (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (c - a - 1) * (1 - x * t) ^ (-b)) ∩
          Ioc 0 1 := by
      intro t ht
      have hxt : 0 < 1 - x * t := by
        have h1 : |x * t| < 1 := by
          rw [abs_mul, abs_of_pos ht.1]
          exact (mul_le_of_le_one_right (abs_nonneg x) ht.2.le).trans_lt hx
        linarith [(abs_lt.mp h1).2]
      refine ⟨?_, ⟨ht.1, ht.2.le⟩⟩
      change t ^ (a - 1) * (1 - t) ^ (c - a - 1) * (1 - x * t) ^ (-b) ≠ 0
      exact (mul_pos (mul_pos (Real.rpow_pos_of_pos ht.1 _)
        (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _))
        (Real.rpow_pos_of_pos hxt _)).ne'
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    simp

/-! ### 2. Proposition 3.13 (`DualSinhCoshPowers`, Eq. `(3.12)`) -/

private lemma dual_sinh_cosh_integrable_t {A B D S : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hS : 0 < S) :
    IntegrableOn (fun t : ℝ ↦ t ^ (A - 1) * (1 - t) ^ (B - 1) * (1 + S ^ 2 * t) ^ (-D))
      (Ioo 0 1) := by
  let M : ℝ := (max 1 (1 + S ^ 2)) ^ |D|
  have hbnd : ∀ t ∈ Ioo (0 : ℝ) 1, (1 + S ^ 2 * t) ^ (-D) ≤ M := by
    intro t ht
    have hpos : 0 < 1 + S ^ 2 * t := by nlinarith [ht.1, sq_nonneg S]
    have hge1 : 1 ≤ 1 + S ^ 2 * t := by nlinarith [ht.1, sq_nonneg S]
    have hle : 1 + S ^ 2 * t ≤ 1 + S ^ 2 := by nlinarith [ht.2, sq_nonneg S]
    by_cases hD0 : 0 ≤ -D
    · calc (1 + S ^ 2 * t) ^ (-D) ≤ (1 + S ^ 2) ^ (-D) :=
          Real.rpow_le_rpow hpos.le hle hD0
        _ ≤ (max 1 (1 + S ^ 2)) ^ (-D) :=
          Real.rpow_le_rpow (by positivity) (le_max_right _ _) hD0
        _ = M := by simp [M, abs_of_nonpos (by linarith : D ≤ 0)]
    · have hDpos : 0 < D := by linarith
      have h1 : (1 + S ^ 2 * t) ^ (-D) ≤ 1 := by
        rw [Real.rpow_neg hpos.le, inv_le_one_iff₀]
        exact Or.inr (Real.one_le_rpow hge1 hDpos.le)
      have hM : 1 ≤ M := Real.one_le_rpow (le_max_left _ _) (abs_nonneg _)
      exact h1.trans hM
  have hbeta : IntegrableOn (fun t : ℝ ↦ M * (t ^ (A - 1) * (1 - t) ^ (B - 1))) (Ioo 0 1) := by
    have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).mp
      ((TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hA hB
        ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩).const_mul M)
    exact hi.mono_set Ioo_subset_Ioc_self
  have hsm : AEStronglyMeasurable
      (fun t : ℝ ↦ t ^ (A - 1) * (1 - t) ^ (B - 1) * (1 + S ^ 2 * t) ^ (-D))
      (volume.restrict (Ioo 0 1)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    have h1_c : ContinuousOn (fun t : ℝ ↦ 1 - t) (Ioo 0 1) :=
      continuousOn_const.sub continuousOn_id
    have h1s_c : ContinuousOn (fun t : ℝ ↦ 1 + S ^ 2 * t) (Ioo 0 1) :=
      continuousOn_const.add (continuousOn_const.mul continuousOn_id)
    have hc1 : ContinuousOn (fun t : ℝ ↦ t ^ (A - 1)) (Ioo 0 1) :=
      (continuousOn_id : ContinuousOn (fun t : ℝ ↦ t) (Ioo 0 1)).rpow_const
        fun t (ht : t ∈ Ioo (0 : ℝ) 1) ↦ Or.inl ht.1.ne'
    have hc2 : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ (B - 1)) (Ioo 0 1) :=
      h1_c.rpow_const fun t (ht : t ∈ Ioo (0 : ℝ) 1) ↦ Or.inl (sub_pos.mpr ht.2).ne'
    have hc3 : ContinuousOn (fun t : ℝ ↦ (1 + S ^ 2 * t) ^ (-D)) (Ioo 0 1) :=
      h1s_c.rpow_const fun t (ht : t ∈ Ioo (0 : ℝ) 1) ↦ Or.inl (by nlinarith [ht.1, sq_nonneg S])
    exact (hc1.mul hc2).mul hc3
  refine hbeta.mono' hsm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have h1st : 0 < 1 + S ^ 2 * t := by nlinarith [ht.1, sq_nonneg S]
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos ht.1 _).le
    (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _).le) (Real.rpow_pos_of_pos h1st _).le)]
  calc t ^ (A - 1) * (1 - t) ^ (B - 1) * (1 + S ^ 2 * t) ^ (-D)
      ≤ t ^ (A - 1) * (1 - t) ^ (B - 1) * M :=
        mul_le_mul_of_nonneg_left (hbnd t ht)
          (mul_nonneg (Real.rpow_pos_of_pos ht.1 _).le
            (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _).le)
    _ = M * (t ^ (A - 1) * (1 - t) ^ (B - 1)) := by ring

private lemma dual_sinh_cosh_integral_eval {m k : ℕ} (hk : k ≤ m) (α γ₁ γ₂ r : ℝ)
    (hα : 0 < α) (hγ₁ : (k : ℝ) - ((m + 1 : ℕ) : ℝ) < γ₁) (hr : 0 < r) :
    let S := Real.sinh r
    (∫ s in Ioo (0 : ℝ) S,
        s ^ (γ₁ + (m - k : ℕ)) * (1 + s ^ 2) ^ (-(α - (k : ℝ) - γ₂) / 2) *
          (S ^ 2 - s ^ 2) ^ (α / 2 - 1)) =
      (1 / 2 : ℝ) * S ^ (γ₁ + (m - k : ℕ) + α - 1) *
        (Real.Gamma ((γ₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / 2) * Real.Gamma (α / 2) /
          Real.Gamma ((γ₁ + α + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / 2)) *
        Real.cosh r ^ (γ₂ - α + (k : ℝ)) *
        ordinaryHypergeometric ((α - (k : ℝ) - γ₂) / 2) (α / 2)
          ((γ₁ + α + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / 2) (Real.tanh r ^ 2) := by
  intro S
  have hS : 0 < S := Real.sinh_pos_iff.mpr hr
  have hS2 : 0 < S ^ 2 := sq_pos_of_pos hS
  let g : ℝ → ℝ := fun s ↦ s ^ (γ₁ + (m - k : ℕ) - 1) *
    (1 + s ^ 2) ^ (-((α - (k : ℝ) - γ₂) / 2)) * (S ^ 2 - s ^ 2) ^ (α / 2 - 1)
  let φ : ℝ → ℝ := fun t ↦ S * Real.sqrt t
  have hS_inj : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt φ (S / (2 * Real.sqrt t)) (Ioo 0 1) t := by
    intro t ht
    have hd := ((hasDerivAt_id t).sqrt ht.1.ne').const_mul S
    refine hd.hasDerivWithinAt.congr_deriv ?_
    change S * (1 / (2 * Real.sqrt t)) = S / (2 * Real.sqrt t)
    ring
  have hbij : InjOn φ (Ioo 0 1) := by
    intro t₁ ht₁ t₂ ht₂ h
    have : Real.sqrt t₁ = Real.sqrt t₂ := mul_left_cancel₀ hS.ne' h
    exact (Real.sqrt_inj ht₁.1.le ht₂.1.le).mp this
  have him : φ '' Ioo 0 1 = Ioo 0 S := by
    ext s; constructor
    · rintro ⟨t, ht, rfl⟩
      have hsq_lt : Real.sqrt t < 1 := (Real.sqrt_lt ht.1.le zero_le_one).mpr (by simpa using ht.2)
      exact ⟨mul_pos hS (Real.sqrt_pos.mpr ht.1), by nlinarith⟩
    · rintro ⟨hs0, hsS⟩
      refine ⟨(s / S) ^ 2, ⟨sq_pos_of_pos (div_pos hs0 hS), ?_⟩, ?_⟩
      · have hlt : s / S < 1 := (div_lt_one hS).mpr hsS
        nlinarith [div_nonneg hs0.le hS.le]
      · simp [φ, Real.sqrt_sq (div_nonneg hs0.le hS.le), mul_div_cancel₀ _ hS.ne']
  have hchg := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hS_inj hbij
    (fun s ↦ (s : ℝ) * g s)
  have heq_lhs : (∫ s in Ioo (0 : ℝ) S,
      s ^ (γ₁ + (m - k : ℕ)) * (1 + s ^ 2) ^ (-(α - (k : ℝ) - γ₂) / 2) *
        (S ^ 2 - s ^ 2) ^ (α / 2 - 1)) =
      ∫ s in Ioo (0 : ℝ) S, s * g s := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hs0 : 0 < s := hs.1
    rw [show γ₁ + (m - k : ℕ) = (γ₁ + (m - k : ℕ) - 1) + 1 by ring,
      Real.rpow_add hs0, Real.rpow_one]
    simp only [g, neg_div]
    ring
  rw [heq_lhs, ← him, hchg]
  have heq_t : ∫ t in Ioo (0 : ℝ) 1,
      |S / (2 * Real.sqrt t)| • (φ t * g (φ t)) =
      ((1 / 2 : ℝ) * S ^ (γ₁ + (m - k : ℕ) + α - 1)) *
        ∫ t in Ioo (0 : ℝ) 1,
          t ^ ((γ₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / 2 - 1) *
            (1 - t) ^ (α / 2 - 1) * (1 + S ^ 2 * t) ^ (-((α - (k : ℝ) - γ₂) / 2)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ht0 : 0 < t := ht.1
    have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
    have hφ_pos : 0 < φ t := mul_pos hS (Real.sqrt_pos.mpr ht0)
    have hderiv_pos : 0 < S / (2 * Real.sqrt t) := by positivity
    rw [smul_eq_mul, abs_of_pos hderiv_pos]
    have hp1 : φ t * (φ t) ^ (γ₁ + (m - k : ℕ) - 1) = (φ t) ^ (γ₁ + (m - k : ℕ)) := by
      nth_rw 1 [← Real.rpow_one (φ t)]
      rw [← Real.rpow_add hφ_pos]
      congr 1; ring
    have hp2 : (φ t) ^ (γ₁ + (m - k : ℕ)) = S ^ (γ₁ + (m - k : ℕ)) *
        t ^ ((γ₁ + (m - k : ℕ)) / 2) := by
      rw [show φ t = S * t ^ (1 / 2 : ℝ) by simp [φ, Real.sqrt_eq_rpow],
        Real.mul_rpow hS.le (Real.rpow_nonneg ht0.le _), ← Real.rpow_mul ht0.le]
      congr 2; ring
    have hp3 : (S ^ 2 - (φ t) ^ 2) ^ (α / 2 - 1) = S ^ (α - 2) * (1 - t) ^ (α / 2 - 1) := by
      have hsqφ : (φ t) ^ 2 = S ^ 2 * t := by dsimp only [φ]; rw [mul_pow, hsq]
      rw [hsqφ, show S ^ 2 - S ^ 2 * t = S ^ 2 * (1 - t) by ring,
        Real.mul_rpow hS2.le (sub_nonneg.mpr ht.2.le),
        ← Real.rpow_natCast S 2, ← Real.rpow_mul hS.le]
      congr 2; push_cast; ring
    have hp4 : (S / (2 * Real.sqrt t)) * t ^ ((γ₁ + (m - k : ℕ)) / 2) =
        (1 / 2 : ℝ) * S * t ^ ((γ₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / 2 - 1) := by
      have hmk : ((m - k : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) - (k : ℝ) - 1 := by
        rw [Nat.cast_sub hk, Nat.cast_add]; ring
      rw [hmk, show Real.sqrt t = t ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow t, div_eq_mul_inv,
        mul_inv, ← Real.rpow_neg ht0.le]
      calc S * ((2 : ℝ)⁻¹ * t ^ (-(1 / 2 : ℝ))) *
            t ^ ((γ₁ + (((m + 1 : ℕ) : ℝ) - (k : ℝ) - 1)) / 2)
          = (1 / 2 : ℝ) * S *
              (t ^ (-(1 / 2 : ℝ)) * t ^ ((γ₁ + (((m + 1 : ℕ) : ℝ) - (k : ℝ) - 1)) / 2)) := by
            ring
        _ = (1 / 2 : ℝ) * S * t ^ ((γ₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / 2 - 1) := by
            rw [← Real.rpow_add ht0]
            congr 2; ring
    have hφ2 : (φ t) ^ 2 = S ^ 2 * t := by dsimp only [φ]; rw [mul_pow, hsq]
    have hSpow : S * S ^ (γ₁ + (m - k : ℕ)) * S ^ (α - 2) =
        S ^ (γ₁ + (m - k : ℕ) + α - 1) := by
      calc S * S ^ (γ₁ + (m - k : ℕ)) * S ^ (α - 2)
          = (S ^ (1 : ℝ) * S ^ (γ₁ + (m - k : ℕ))) * S ^ (α - 2) := by rw [Real.rpow_one]
        _ = S ^ (1 + (γ₁ + (m - k : ℕ))) * S ^ (α - 2) := by rw [← Real.rpow_add hS]
        _ = S ^ (1 + (γ₁ + (m - k : ℕ)) + (α - 2)) := by rw [← Real.rpow_add hS]
        _ = S ^ (γ₁ + (m - k : ℕ) + α - 1) := by congr 1; ring
    dsimp only [g]
    calc (S / (2 * Real.sqrt t)) *
          (φ t * ((φ t) ^ (γ₁ + (m - k : ℕ) - 1) * (1 + (φ t) ^ 2) ^ (-((α - (k : ℝ) - γ₂) / 2)) *
            (S ^ 2 - (φ t) ^ 2) ^ (α / 2 - 1)))
        = (S / (2 * Real.sqrt t)) * ((φ t * (φ t) ^ (γ₁ + (m - k : ℕ) - 1)) *
            (S ^ 2 - (φ t) ^ 2) ^ (α / 2 - 1)) *
            (1 + (φ t) ^ 2) ^ (-((α - (k : ℝ) - γ₂) / 2)) := by ring
      _ = ((S / (2 * Real.sqrt t)) * t ^ ((γ₁ + (m - k : ℕ)) / 2)) *
            S ^ (γ₁ + (m - k : ℕ)) * S ^ (α - 2) * (1 - t) ^ (α / 2 - 1) *
            (1 + S ^ 2 * t) ^ (-((α - (k : ℝ) - γ₂) / 2)) := by
          rw [hp1, hp2, hp3, hφ2]; ring
      _ = (1 / 2 : ℝ) * (S * S ^ (γ₁ + (m - k : ℕ)) * S ^ (α - 2)) *
            (t ^ ((γ₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / 2 - 1) * (1 - t) ^ (α / 2 - 1) *
              (1 + S ^ 2 * t) ^ (-((α - (k : ℝ) - γ₂) / 2))) := by
          rw [hp4]; ring
      _ = (1 / 2 : ℝ) * S ^ (γ₁ + (m - k : ℕ) + α - 1) *
            (t ^ ((γ₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / 2 - 1) * (1 - t) ^ (α / 2 - 1) *
              (1 + S ^ 2 * t) ^ (-((α - (k : ℝ) - γ₂) / 2))) := by rw [hSpow]
  rw [heq_t]
  let A : ℝ := (γ₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / 2
  let B : ℝ := α / 2
  let C : ℝ := (γ₁ + α + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / 2
  let D : ℝ := (α - (k : ℝ) - γ₂) / 2
  have hA : 0 < A := by dsimp [A]; linarith
  have hB : 0 < B := by dsimp [B]; linarith
  have hC : B + A = C := by dsimp [A, B, C]; ring
  have hBC : B < C := by linarith
  have hCA : C - B = A := by linarith
  have h_tanh_sq_lt : |Real.tanh r ^ 2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg _), sq_lt_one_iff_abs_lt_one]
    exact Real.abs_tanh_lt_one r
  have hrefl :
      (∫ t in Ioo (0 : ℝ) 1, t ^ (A - 1) * (1 - t) ^ (B - 1) * (1 + S ^ 2 * t) ^ (-D)) =
        Real.cosh r ^ (γ₂ - α + (k : ℝ)) *
          ∫ u in (0 : ℝ)..1,
            u ^ (B - 1) * (1 - u) ^ (C - B - 1) * (1 - (Real.tanh r ^ 2) * u) ^ (-D) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun t : ℝ ↦ t ^ (A - 1) * (1 - t) ^ (B - 1) * (1 + S ^ 2 * t) ^ (-D))
      (1 : ℝ) (a := 0) (b := 1)
    rw [sub_zero, sub_self] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu ↦ ?_)
    have heq_arg : 1 + S ^ 2 * (1 - u) = Real.cosh r ^ 2 * (1 - Real.tanh r ^ 2 * u) := by
      have hc : Real.cosh r ≠ 0 := (Real.cosh_pos r).ne'
      dsimp [S]
      rw [Real.tanh_eq_sinh_div_cosh]
      field_simp [hc]
      nlinarith [Real.cosh_sq_sub_sinh_sq r]
    have hpow_cosh : (Real.cosh r ^ 2) ^ (-D) = Real.cosh r ^ (γ₂ - α + (k : ℝ)) := by
      rw [← Real.rpow_natCast (Real.cosh r) 2, ← Real.rpow_mul (Real.cosh_pos r).le]
      congr 1; dsimp [D]; ring
    have hnn1 : 0 ≤ Real.cosh r ^ 2 := sq_nonneg _
    have hnn2 : 0 ≤ 1 - Real.tanh r ^ 2 * u := by
      rw [uIoc_of_le zero_le_one] at hu
      have h1 : |Real.tanh r ^ 2 * u| < 1 := by
        rw [abs_mul, abs_of_pos hu.1]
        exact (mul_le_of_le_one_right (abs_nonneg _) hu.2).trans_lt h_tanh_sq_lt
      linarith [(abs_lt.mp h1).2]
    rw [sub_sub_cancel, heq_arg, Real.mul_rpow hnn1 hnn2, hpow_cosh, hCA]
    ring
  have heuler := Real.ordinaryHypergeometric_eq_euler_integral D hB hBC h_tanh_sq_lt
  have hGA : Real.Gamma A ≠ 0 := (Real.Gamma_pos_of_pos hA).ne'
  have hGB : Real.Gamma B ≠ 0 := (Real.Gamma_pos_of_pos hB).ne'
  have hGC : Real.Gamma C ≠ 0 := (Real.Gamma_pos_of_pos (hB.trans hBC)).ne'
  have heuler' :
      ∫ u in (0 : ℝ)..1, u ^ (B - 1) * (1 - u) ^ (C - B - 1) * (1 - Real.tanh r ^ 2 * u) ^ (-D) =
        (Real.Gamma A * Real.Gamma B / Real.Gamma C) *
          ordinaryHypergeometric B D C (Real.tanh r ^ 2) := by
    have heq0 :
        ordinaryHypergeometric B D C (Real.tanh r ^ 2) =
          (Real.Gamma C / (Real.Gamma B * Real.Gamma A)) *
            ∫ u in (0 : ℝ)..1,
              u ^ (B - 1) * (1 - u) ^ (C - B - 1) * (1 - Real.tanh r ^ 2 * u) ^ (-D) := by
      rw [← hCA]
      exact heuler
    have hmul := congrArg (fun x : ℝ ↦ (Real.Gamma A * Real.Gamma B / Real.Gamma C) * x) heq0
    rw [← mul_assoc] at hmul
    have hcanc : (Real.Gamma A * Real.Gamma B / Real.Gamma C) *
        (Real.Gamma C / (Real.Gamma B * Real.Gamma A)) = 1 := by
      field_simp [hGA, hGB, hGC]
    rw [hcanc, one_mul] at hmul
    exact hmul.symm
  rw [hrefl, heuler', ordinaryHypergeometric_symm B D C]
  dsimp only [A, B, C, D]
  ring

private lemma dual_sinh_cosh_integrable_s {m k : ℕ} (hk : k ≤ m) {α γ₁ γ₂ r : ℝ}
    (hα : 0 < α) (hγ₁ : (k : ℝ) - ((m + 1 : ℕ) : ℝ) < γ₁) (hr : 0 < r) :
    let S := Real.sinh r
    IntegrableOn (fun s : ℝ ↦ s ^ (γ₁ + (m - k : ℕ)) *
      (1 + s ^ 2) ^ (-(α - (k : ℝ) - γ₂) / 2) * (S ^ 2 - s ^ 2) ^ (α / 2 - 1)) (Ioo 0 S) := by
  intro S
  have hS : 0 < S := Real.sinh_pos_iff.mpr hr
  have hS2 : 0 < S ^ 2 := sq_pos_of_pos hS
  let f : ℝ → ℝ := fun s ↦ s ^ (γ₁ + (m - k : ℕ)) *
    (1 + s ^ 2) ^ (-(α - (k : ℝ) - γ₂) / 2) * (S ^ 2 - s ^ 2) ^ (α / 2 - 1)
  let ψ : ℝ → ℝ := fun s ↦ s ^ 2 / S ^ 2
  have hψ_diff : ∀ s ∈ Ioo (0 : ℝ) S, HasDerivWithinAt ψ (2 * s / S ^ 2) (Ioo 0 S) s :=
    fun s _ ↦ by
      have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2 / S ^ 2) (2 * s ^ 1 / S ^ 2) s := by
        simpa using (hasDerivAt_pow 2 s).div_const (S ^ 2)
      refine hd.hasDerivWithinAt.congr_deriv ?_
      ring
  have hψ_bij : InjOn ψ (Ioo 0 S) := fun s₁ hs₁ s₂ hs₂ h ↦ by
    have hsq : s₁ ^ 2 = s₂ ^ 2 :=
      mul_right_cancel₀ (inv_ne_zero hS2.ne') (by simpa [ψ, div_eq_mul_inv] using h)
    have hsqrt := congrArg Real.sqrt hsq
    simpa [Real.sqrt_sq hs₁.1.le, Real.sqrt_sq hs₂.1.le] using hsqrt
  have hψ_im : ψ '' Ioo 0 S = Ioo 0 1 := by
    ext t; constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨div_pos (sq_pos_of_pos hs.1) hS2, (div_lt_one hS2).mpr (by nlinarith [hs.1, hs.2])⟩
    · rintro ⟨ht0, ht1⟩
      refine ⟨S * Real.sqrt t, ⟨mul_pos hS (Real.sqrt_pos.mpr ht0), ?_⟩, ?_⟩
      · have hsq_lt : Real.sqrt t < 1 := (Real.sqrt_lt ht0.le zero_le_one).mpr (by simpa using ht1)
        nlinarith
      · simp [ψ, mul_pow, Real.sq_sqrt ht0.le, hS2.ne']
  let A : ℝ := (γ₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / 2
  let B : ℝ := α / 2
  let D : ℝ := (α - (k : ℝ) - γ₂) / 2
  have hA : 0 < A := by dsimp [A]; linarith
  have hB : 0 < B := by dsimp [B]; linarith
  let g : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * S ^ (γ₁ + (m - k : ℕ) + α - 1) *
    (t ^ (A - 1) * (1 - t) ^ (B - 1) * (1 + S ^ 2 * t) ^ (-D))
  have hg_int : IntegrableOn g (Ioo 0 1) :=
    (dual_sinh_cosh_integrable_t hA hB hS).const_mul _
  rw [← hψ_im] at hg_int
  have hpull := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    hψ_diff hψ_bij g).mp hg_int
  refine hpull.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
  have hs0 : 0 < s := hs.1
  have hsS : s < S := hs.2
  have hψ_s : ψ s = s ^ 2 / S ^ 2 := rfl
  have h1_sub : 1 - ψ s = (S ^ 2 - s ^ 2) / S ^ 2 := by dsimp [ψ]; field_simp [hS2.ne']
  have hderiv_pos : 0 < 2 * s / S ^ 2 := by positivity
  change |2 * s / S ^ 2| * g (ψ s) = f s
  rw [abs_of_pos hderiv_pos]
  dsimp only [g]
  have hpA : ψ s ^ (A - 1) = (s ^ (γ₁ + (m - k : ℕ) - 1)) / S ^ (γ₁ + (m - k : ℕ) - 1) := by
    have hmk : ((m - k : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) - (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk, Nat.cast_add]; ring
    rw [hψ_s, Real.div_rpow (sq_nonneg s) hS2.le, ← Real.rpow_natCast s 2,
      ← Real.rpow_mul hs0.le, ← Real.rpow_natCast S 2, ← Real.rpow_mul hS.le]
    congr 2
    · dsimp [A]; rw [hmk]; ring
    · dsimp [A]; rw [hmk]; ring
  have hpB : (1 - ψ s) ^ (B - 1) = (S ^ 2 - s ^ 2) ^ (α / 2 - 1) / S ^ (α - 2) := by
    rw [h1_sub, Real.div_rpow (by nlinarith) hS2.le, ← Real.rpow_natCast S 2,
      ← Real.rpow_mul hS.le]
    congr 2
    dsimp [B]; ring
  have harg : 1 + S ^ 2 * ψ s = 1 + s ^ 2 := by dsimp [ψ]; field_simp [hS2.ne']
  have hs_pow : s * s ^ (γ₁ + (m - k : ℕ) - 1) = s ^ (γ₁ + (m - k : ℕ)) := by
    nth_rw 1 [← Real.rpow_one s]
    rw [← Real.rpow_add hs0]
    congr 1; ring
  have hS_pow : S ^ (γ₁ + (m - k : ℕ) + α - 1) /
      (S ^ 2 * S ^ (γ₁ + (m - k : ℕ) - 1) * S ^ (α - 2)) = 1 := by
    rw [← Real.rpow_natCast S 2, ← Real.rpow_add hS, ← Real.rpow_add hS]
    have hexp : ((2 : ℕ) : ℝ) + (γ₁ + (m - k : ℕ) - 1) + (α - 2) = γ₁ + (m - k : ℕ) + α - 1 := by
      push_cast; ring
    rw [hexp, div_self (Real.rpow_pos_of_pos hS _).ne']
  rw [hpA, hpB, harg]
  have hD : -D = -(α - (k : ℝ) - γ₂) / 2 := by dsimp [D]; ring
  rw [hD]
  have hfinal := calc (2 * s / S ^ 2) * ((1 / 2 : ℝ) * S ^ (γ₁ + (m - k : ℕ) + α - 1) *
        ((s ^ (γ₁ + (m - k : ℕ) - 1) / S ^ (γ₁ + (m - k : ℕ) - 1)) *
          ((S ^ 2 - s ^ 2) ^ (α / 2 - 1) / S ^ (α - 2)) *
          (1 + s ^ 2) ^ (-(α - (k : ℝ) - γ₂) / 2)))
      = (s * s ^ (γ₁ + (m - k : ℕ) - 1)) * (1 + s ^ 2) ^ (-(α - (k : ℝ) - γ₂) / 2) *
          (S ^ 2 - s ^ 2) ^ (α / 2 - 1) *
          (S ^ (γ₁ + (m - k : ℕ) + α - 1) /
            (S ^ 2 * S ^ (γ₁ + (m - k : ℕ) - 1) * S ^ (α - 2))) := by ring
    _ = f s := by dsimp only [f]; rw [hs_pow, hS_pow, mul_one]
  exact hfinal

/-- Extended nonnegative evaluation of `R_α^*` on hyperbolic sine–cosh powers: for `1 ≤ k ≤ m`,
`0 < α`, `γ₁ > k - (m + 1)`, and `x ≠ hypOrigin m`, `eDualWeightedKPlaneTransform hk α` applied to
`ξ ↦ ENNReal.ofReal (sinh^{γ₁} d(0, ξ) * cosh^{γ₂} d(0, ξ))` equals the Gamma–hypergeometric
expression with explicit leading factor `1 / 2`. -/
theorem eDualWeightedKPlaneTransform_sinh_cosh {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α γ₁ γ₂ : ℝ} (hα : 0 < α) (hγ₁ : (k : ℝ) - ((m + 1 : ℕ) : ℝ) < γ₁)
    {x : HypSpace m} (hx : x ≠ hypOrigin m) :
    eDualWeightedKPlaneTransform hk α
        (radialXiKOf fun s ↦ ENNReal.ofReal (s ^ γ₁ * (1 + s ^ 2) ^ (γ₂ / 2))) x =
      ENNReal.ofReal
        ((1 / 2 : ℝ) * (sphereArea k * sphereArea (m + 1 - k) / sphereArea (m + 1)) *
          (Real.Gamma ((γ₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / 2) * Real.Gamma (α / 2) /
            Real.Gamma ((γ₁ + α + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / 2)) *
          Real.sinh (hypDist (hypOrigin m) x) ^ (γ₁ + α - (k : ℝ)) *
          Real.cosh (hypDist (hypOrigin m) x) ^ (γ₂ - α + (k : ℝ)) *
          ordinaryHypergeometric ((α - (k : ℝ) - γ₂) / 2) (α / 2)
            ((γ₁ + α + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / 2)
            (Real.tanh (hypDist (hypOrigin m) x) ^ 2)) := by
  have hr : 0 < hypDist (hypOrigin m) x :=
    lt_of_le_of_ne (hypDist_nonneg _ _) fun h ↦ hx (hypDist_eq_zero.mp h.symm).symm
  have hS : 0 < Real.sinh (hypDist (hypOrigin m) x) := Real.sinh_pos_iff.mpr hr
  have hPhi_meas : Measurable (fun s : ℝ ↦ ENNReal.ofReal (s ^ γ₁ * (1 + s ^ 2) ^ (γ₂ / 2))) :=
    (((measurable_id.pow_const _).mul
      ((continuous_const.add (continuous_id.pow 2)).measurable.pow_const _))).ennreal_ofReal
  rw [eDualWeightedKPlaneTransform_radialXiKOf hk1 hk α hPhi_meas hx]
  let S := Real.sinh (hypDist (hypOrigin m) x)
  let fR : ℝ → ℝ := fun s ↦ s ^ (γ₁ + (m - k : ℕ)) *
    (1 + s ^ 2) ^ (-(α - (k : ℝ) - γ₂) / 2) *
    (S ^ 2 - s ^ 2) ^ (α / 2 - 1)
  have hfR_int : IntegrableOn fR (Ioo 0 S) :=
    dual_sinh_cosh_integrable_s hk hα hγ₁ hr
  have hfR_nn : ∀ᵐ s ∂volume.restrict (Ioo 0 S), 0 ≤ fR s :=
    (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hs.1.le _)
        (Real.rpow_nonneg (by positivity) _))
        (Real.rpow_nonneg (by nlinarith [hs.1, hs.2]) _)
  have hcongr_s : ∫⁻ s in Ioo 0 S,
      ENNReal.ofReal (s ^ γ₁ * (1 + s ^ 2) ^ (γ₂ / 2)) *
        ENNReal.ofReal ((1 + s ^ 2) ^ (-((α - (k : ℝ)) / 2)) * s ^ (m - k) *
          (S ^ 2 - s ^ 2) ^ (α / 2 - 1)) =
      ∫⁻ s in Ioo 0 S, ENNReal.ofReal (fR s) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hs0 : 0 < s := hs.1
    have h1s : 0 < 1 + s ^ 2 := by positivity
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hp_s : s ^ γ₁ * s ^ (m - k) = s ^ (γ₁ + (m - k : ℕ)) := by
      rw [← Real.rpow_natCast s (m - k), ← Real.rpow_add hs0]
    have hp_1s : (1 + s ^ 2) ^ (γ₂ / 2) * (1 + s ^ 2) ^ (-((α - (k : ℝ)) / 2)) =
        (1 + s ^ 2) ^ (-(α - (k : ℝ) - γ₂) / 2) := by
      rw [← Real.rpow_add h1s]
      congr 1; ring
    calc (s ^ γ₁ * (1 + s ^ 2) ^ (γ₂ / 2)) *
          ((1 + s ^ 2) ^ (-((α - (k : ℝ)) / 2)) * s ^ (m - k) * (S ^ 2 - s ^ 2) ^ (α / 2 - 1))
        = (s ^ γ₁ * s ^ (m - k)) *
            ((1 + s ^ 2) ^ (γ₂ / 2) * (1 + s ^ 2) ^ (-((α - (k : ℝ)) / 2))) *
            (S ^ 2 - s ^ 2) ^ (α / 2 - 1) := by ring
      _ = fR s := by rw [hp_s, hp_1s]
  have heval := dual_sinh_cosh_integral_eval hk α γ₁ γ₂ (hypDist (hypOrigin m) x) hα hγ₁ hr
  have hofReal_int := (ofReal_integral_eq_lintegral_ofReal hfR_int hfR_nn).symm
  have hcongr_eq :
      ∫⁻ s in Ioo 0 S,
        ENNReal.ofReal (s ^ γ₁ * (1 + s ^ 2) ^ (γ₂ / 2)) *
          ENNReal.ofReal ((1 + s ^ 2) ^ (-((α - (k : ℝ)) / 2)) * s ^ (m - k) *
            (S ^ 2 - s ^ 2) ^ (α / 2 - 1)) =
      ENNReal.ofReal (∫ s in Ioo 0 S, fR s) := hcongr_s.trans hofReal_int
  have hcoeff_nn : 0 ≤ (sphereArea k * sphereArea (m + 1 - k) / sphereArea (m + 1)) /
      S ^ ((m : ℝ) - 1) :=
    div_nonneg (div_nonneg (mul_nonneg (sphereArea_nonneg _) (sphereArea_nonneg _))
      (sphereArea_nonneg _)) (Real.rpow_nonneg hS.le _)
  change ENNReal.ofReal
      ((sphereArea k * sphereArea (m + 1 - k) / sphereArea (m + 1)) / S ^ ((m : ℝ) - 1)) *
      (∫⁻ s in Ioo 0 S,
        ENNReal.ofReal (s ^ γ₁ * (1 + s ^ 2) ^ (γ₂ / 2)) *
          ENNReal.ofReal ((1 + s ^ 2) ^ (-((α - (k : ℝ)) / 2)) * s ^ (m - k) *
            (S ^ 2 - s ^ 2) ^ (α / 2 - 1))) = _
  rw [hcongr_eq, heval, ← ENNReal.ofReal_mul hcoeff_nn]
  congr 1
  have hS_comb : S ^ (γ₁ + (m - k : ℕ) + α - 1) / S ^ ((m : ℝ) - 1) = S ^ (γ₁ + α - (k : ℝ)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hS.le, ← Real.rpow_add hS]
    congr 1
    rw [Nat.cast_sub hk]
    ring
  calc ((sphereArea k * sphereArea (m + 1 - k) / sphereArea (m + 1)) / S ^ ((m : ℝ) - 1)) *
        ((1 / 2 : ℝ) * S ^ (γ₁ + (m - k : ℕ) + α - 1) *
          (Real.Gamma ((γ₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / 2) * Real.Gamma (α / 2) /
            Real.Gamma ((γ₁ + α + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / 2)) *
          Real.cosh (hypDist (hypOrigin m) x) ^ (γ₂ - α + (k : ℝ)) *
          ordinaryHypergeometric ((α - (k : ℝ) - γ₂) / 2) (α / 2)
            ((γ₁ + α + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / 2)
            (Real.tanh (hypDist (hypOrigin m) x) ^ 2))
      = (1 / 2 : ℝ) * (sphereArea k * sphereArea (m + 1 - k) / sphereArea (m + 1)) *
          (Real.Gamma ((γ₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / 2) * Real.Gamma (α / 2) /
            Real.Gamma ((γ₁ + α + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / 2)) *
          (S ^ (γ₁ + (m - k : ℕ) + α - 1) / S ^ ((m : ℝ) - 1)) *
          Real.cosh (hypDist (hypOrigin m) x) ^ (γ₂ - α + (k : ℝ)) *
          ordinaryHypergeometric ((α - (k : ℝ) - γ₂) / 2) (α / 2)
            ((γ₁ + α + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / 2)
            (Real.tanh (hypDist (hypOrigin m) x) ^ 2) := by ring
    _ = _ := by rw [hS_comb]

/-- Exact evaluation of `R_α^*` on hyperbolic sine–cosh powers (with the leading factor `1 / 2`):
for `1 ≤ k ≤ m`, `0 < α`, `γ₁ > k - (m + 1)`, and `x ≠ hypOrigin m`,
`dualWeightedKPlaneTransform hk α (fun ξ ↦ sinh^{γ₁} d(0, ξ) * cosh^{γ₂} d(0, ξ)) x` equals
`(1 / 2) * (|S^{k-1}| |S^{m-k}| / |S^m|) * (Γ((γ₁ + n - k)/2) Γ(α/2) / Γ((γ₁ + α + n - k)/2)) *
sinh^{γ₁ + α - k} d(0, x) * cosh^{γ₂ - α + k} d(0, x) *
₂F₁((α - k - γ₂)/2, α/2; (γ₁ + α + n - k)/2; tanh² d(0, x))`. -/
theorem dualWeightedKPlaneTransform_sinh_cosh {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α γ₁ γ₂ : ℝ} (hα : 0 < α) (hγ₁ : (k : ℝ) - ((m + 1 : ℕ) : ℝ) < γ₁)
    {x : HypSpace m} (hx : x ≠ hypOrigin m) :
    dualWeightedKPlaneTransform hk α
        (fun ξ : XiK m k ↦ Real.sinh (distOriginXiK ξ) ^ γ₁ * Real.cosh (distOriginXiK ξ) ^ γ₂)
        x =
      (1 / 2 : ℝ) * (sphereArea k * sphereArea (m + 1 - k) / sphereArea (m + 1)) *
        (Real.Gamma ((γ₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / 2) * Real.Gamma (α / 2) /
          Real.Gamma ((γ₁ + α + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / 2)) *
        Real.sinh (hypDist (hypOrigin m) x) ^ (γ₁ + α - (k : ℝ)) *
        Real.cosh (hypDist (hypOrigin m) x) ^ (γ₂ - α + (k : ℝ)) *
        ordinaryHypergeometric ((α - (k : ℝ) - γ₂) / 2) (α / 2)
          ((γ₁ + α + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / 2)
          (Real.tanh (hypDist (hypOrigin m) x) ^ 2) := by
  have hr : 0 < hypDist (hypOrigin m) x :=
    lt_of_le_of_ne (hypDist_nonneg _ _) fun h ↦ hx (hypDist_eq_zero.mp h.symm).symm
  have hS : 0 < Real.sinh (hypDist (hypOrigin m) x) := Real.sinh_pos_iff.mpr hr
  let φ₀ : ℝ → ℝ := fun s ↦ s ^ γ₁ * (1 + s ^ 2) ^ (γ₂ / 2)
  have hφ_eq :
      (fun ξ : XiK m k ↦ Real.sinh (distOriginXiK ξ) ^ γ₁ * Real.cosh (distOriginXiK ξ) ^ γ₂) =
        radialXiKOf φ₀ := by
    ext ξ
    rw [radialXiKOf_apply]
    dsimp only [φ₀]
    have h1s : 1 + Real.sinh (distOriginXiK ξ) ^ 2 = Real.cosh (distOriginXiK ξ) ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq (distOriginXiK ξ)]
    rw [h1s, ← Real.rpow_natCast (Real.cosh _) 2, ← Real.rpow_mul (Real.cosh_pos _).le]
    congr 2; push_cast; ring
  have hφ₀_sm : StronglyMeasurable φ₀ :=
    ((measurable_id.pow_const γ₁).mul
      ((continuous_const.add (continuous_id.pow 2)).measurable.pow_const
        (γ₂ / 2))).stronglyMeasurable
  rw [hφ_eq, dualWeightedKPlaneTransform_radialXiKOf hk1 hk α hφ₀_sm hx]
  let S := Real.sinh (hypDist (hypOrigin m) x)
  have heval := dual_sinh_cosh_integral_eval hk α γ₁ γ₂ (hypDist (hypOrigin m) x) hα hγ₁ hr
  have hint_eq :
      ∫ s in Ioo 0 S,
          ((1 + s ^ 2) ^ (-((α - (k : ℝ)) / 2)) * s ^ (m - k) *
            (S ^ 2 - s ^ 2) ^ (α / 2 - 1)) • φ₀ s =
        ∫ s in Ioo 0 S,
          s ^ (γ₁ + (m - k : ℕ)) * (1 + s ^ 2) ^ (-(α - (k : ℝ) - γ₂) / 2) *
            (S ^ 2 - s ^ 2) ^ (α / 2 - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hs0 : 0 < s := hs.1
    have h1s : 0 < 1 + s ^ 2 := by positivity
    dsimp only [φ₀]
    rw [smul_eq_mul]
    have hp_s : s ^ (m - k) * s ^ γ₁ = s ^ (γ₁ + (m - k : ℕ)) := by
      rw [mul_comm, ← Real.rpow_natCast s (m - k), ← Real.rpow_add hs0]
    have hp_1s : (1 + s ^ 2) ^ (-((α - (k : ℝ)) / 2)) * (1 + s ^ 2) ^ (γ₂ / 2) =
        (1 + s ^ 2) ^ (-(α - (k : ℝ) - γ₂) / 2) := by
      rw [← Real.rpow_add h1s]; congr 1; ring
    calc (1 + s ^ 2) ^ (-((α - (k : ℝ)) / 2)) * s ^ (m - k) * (S ^ 2 - s ^ 2) ^ (α / 2 - 1) *
          (s ^ γ₁ * (1 + s ^ 2) ^ (γ₂ / 2))
        = (s ^ (m - k) * s ^ γ₁) *
            ((1 + s ^ 2) ^ (-((α - (k : ℝ)) / 2)) * (1 + s ^ 2) ^ (γ₂ / 2)) *
            (S ^ 2 - s ^ 2) ^ (α / 2 - 1) := by ring
      _ = _ := by rw [hp_s, hp_1s]
  rw [smul_eq_mul, hint_eq]
  change ((sphereArea k * sphereArea (m + 1 - k) / sphereArea (m + 1)) / S ^ ((m : ℝ) - 1)) *
      (∫ s in Ioo 0 S,
        s ^ (γ₁ + (m - k : ℕ)) * (1 + s ^ 2) ^ (-(α - (k : ℝ) - γ₂) / 2) *
          (S ^ 2 - s ^ 2) ^ (α / 2 - 1)) = _
  rw [heval]
  have hS_comb : S ^ (γ₁ + (m - k : ℕ) + α - 1) / S ^ ((m : ℝ) - 1) = S ^ (γ₁ + α - (k : ℝ)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hS.le, ← Real.rpow_add hS]
    congr 1; rw [Nat.cast_sub hk]; ring
  calc ((sphereArea k * sphereArea (m + 1 - k) / sphereArea (m + 1)) / S ^ ((m : ℝ) - 1)) *
        ((1 / 2 : ℝ) * S ^ (γ₁ + (m - k : ℕ) + α - 1) *
          (Real.Gamma ((γ₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / 2) * Real.Gamma (α / 2) /
            Real.Gamma ((γ₁ + α + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / 2)) *
          Real.cosh (hypDist (hypOrigin m) x) ^ (γ₂ - α + (k : ℝ)) *
          ordinaryHypergeometric ((α - (k : ℝ) - γ₂) / 2) (α / 2)
            ((γ₁ + α + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / 2)
            (Real.tanh (hypDist (hypOrigin m) x) ^ 2))
      = (1 / 2 : ℝ) * (sphereArea k * sphereArea (m + 1 - k) / sphereArea (m + 1)) *
          (Real.Gamma ((γ₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / 2) * Real.Gamma (α / 2) /
            Real.Gamma ((γ₁ + α + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / 2)) *
          (S ^ (γ₁ + (m - k : ℕ) + α - 1) / S ^ ((m : ℝ) - 1)) *
          Real.cosh (hypDist (hypOrigin m) x) ^ (γ₂ - α + (k : ℝ)) *
          ordinaryHypergeometric ((α - (k : ℝ) - γ₂) / 2) (α / 2)
            ((γ₁ + α + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / 2)
            (Real.tanh (hypDist (hypOrigin m) x) ^ 2) := by ring
    _ = _ := by rw [hS_comb]

/-- Counterexample showing that omitting the leading factor `1 / 2` in the hyperbolic sine–cosh
dual power formula is false: for `n = 3` (`m = 2`), `k = 1`, `α = 1`, `γ₁ = 0`, `γ₂ = 0`
(`φ ≡ 1` on `Ξ₁(ℍ³)`), and any `x ≠ hypOrigin 2`, `R₁^* 1(x) = 1` whereas the unhalved RHS
evaluates to `2 ≠ 1`. -/
theorem erratum1_dualSinhCoshPowers_missing_half :
    ∃ x : HypSpace 2, x ≠ hypOrigin 2 ∧
      let m : ℕ := 2
      let k : ℕ := 1
      let hk : k ≤ m := by omega
      let α : ℝ := 1
      let γ₁ : ℝ := 0
      let γ₂ : ℝ := 0
      let φ : XiK m k → ℝ := fun ξ ↦
        Real.sinh (distOriginXiK ξ) ^ γ₁ * Real.cosh (distOriginXiK ξ) ^ γ₂
      let printedRHS : ℝ :=
        (sphereArea k * sphereArea (m + 1 - k) / sphereArea (m + 1)) *
          (Real.Gamma ((γ₁ + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / 2) * Real.Gamma (α / 2) /
            Real.Gamma ((γ₁ + α + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / 2)) *
          Real.sinh (hypDist (hypOrigin m) x) ^ (γ₁ + α - (k : ℝ)) *
          Real.cosh (hypDist (hypOrigin m) x) ^ (γ₂ - α + (k : ℝ)) *
          ordinaryHypergeometric ((α - (k : ℝ) - γ₂) / 2) (α / 2)
            ((γ₁ + α + ((m + 1 : ℕ) : ℝ) - (k : ℝ)) / 2)
            (Real.tanh (hypDist (hypOrigin m) x) ^ 2)
      dualWeightedKPlaneTransform hk α φ x = 1 ∧ printedRHS = 2 ∧
        dualWeightedKPlaneTransform hk α φ x ≠ printedRHS := by
  let x : HypSpace 2 := hypPolarOrigin 1 ⟨EuclideanSpace.single 0 1, by simp⟩
  have hdist1 : hypDist (hypOrigin 2) x = 1 :=
    hypDist_hypOrigin_hypPolarOrigin (le_of_lt zero_lt_one) _
  have hx : x ≠ hypOrigin 2 := fun h ↦ by
    have := congrArg (hypDist (hypOrigin 2)) h
    rw [hdist1, hypDist_self] at this
    exact one_ne_zero this
  refine ⟨x, hx, ?_⟩
  dsimp only
  have h1 : ∀ ξ : XiK 2 1,
      Real.sinh (distOriginXiK ξ) ^ (0 : ℝ) * Real.cosh (distOriginXiK ξ) ^ (0 : ℝ) = 1 :=
    fun ξ ↦ by simp
  have hlhs : dualWeightedKPlaneTransform (by decide : 1 ≤ 2) (1 : ℝ)
      (fun ξ : XiK 2 1 ↦
        Real.sinh (distOriginXiK ξ) ^ (0 : ℝ) * Real.cosh (distOriginXiK ξ) ^ (0 : ℝ)) x = 1 := by
    simp_rw [h1]
    rw [dualWeightedKPlaneTransform_def]
    simp only [Nat.cast_one, sub_self, Real.rpow_zero, integral_const, smul_eq_mul, mul_one]
    have _hprob : IsProbabilityMeasure (xiKThroughMeasure 2 1 (by decide) x) := inferInstance
    simp
  have hrep := dualWeightedKPlaneTransform_sinh_cosh (m := 2) (k := 1) le_rfl (by decide)
    (α := 1) (γ₁ := 0) (γ₂ := 0) one_pos (by norm_num) hx
  rw [hlhs] at hrep
  have h2 :
      (sphereArea 1 * sphereArea (2 + 1 - 1) / sphereArea (2 + 1)) *
          (Real.Gamma (((0 : ℝ) + ((2 + 1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / 2) * Real.Gamma (1 / 2) /
            Real.Gamma (((0 : ℝ) + 1 + ((2 + 1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / 2)) *
          Real.sinh (hypDist (hypOrigin 2) x) ^ ((0 : ℝ) + 1 - ((1 : ℕ) : ℝ)) *
          Real.cosh (hypDist (hypOrigin 2) x) ^ ((0 : ℝ) - 1 + ((1 : ℕ) : ℝ)) *
          ordinaryHypergeometric ((1 - ((1 : ℕ) : ℝ) - 0) / 2) (1 / 2)
            (((0 : ℝ) + 1 + ((2 + 1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / 2)
            (Real.tanh (hypDist (hypOrigin 2) x) ^ 2) = 2 := by
    have : (2 : ℝ) * ((1 / 2 : ℝ) * (sphereArea 1 * sphereArea (2 + 1 - 1) / sphereArea (2 + 1)) *
        (Real.Gamma (((0 : ℝ) + ((2 + 1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / 2) * Real.Gamma (1 / 2) /
          Real.Gamma (((0 : ℝ) + 1 + ((2 + 1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / 2)) *
        Real.sinh (hypDist (hypOrigin 2) x) ^ ((0 : ℝ) + 1 - ((1 : ℕ) : ℝ)) *
        Real.cosh (hypDist (hypOrigin 2) x) ^ ((0 : ℝ) - 1 + ((1 : ℕ) : ℝ)) *
        ordinaryHypergeometric ((1 - ((1 : ℕ) : ℝ) - 0) / 2) (1 / 2)
          (((0 : ℝ) + 1 + ((2 + 1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / 2)
          (Real.tanh (hypDist (hypOrigin 2) x) ^ 2)) =
      (sphereArea 1 * sphereArea (2 + 1 - 1) / sphereArea (2 + 1)) *
        (Real.Gamma (((0 : ℝ) + ((2 + 1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / 2) * Real.Gamma (1 / 2) /
          Real.Gamma (((0 : ℝ) + 1 + ((2 + 1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / 2)) *
        Real.sinh (hypDist (hypOrigin 2) x) ^ ((0 : ℝ) + 1 - ((1 : ℕ) : ℝ)) *
        Real.cosh (hypDist (hypOrigin 2) x) ^ ((0 : ℝ) - 1 + ((1 : ℕ) : ℝ)) *
        ordinaryHypergeometric ((1 - ((1 : ℕ) : ℝ) - 0) / 2) (1 / 2)
          (((0 : ℝ) + 1 + ((2 + 1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / 2)
          (Real.tanh (hypDist (hypOrigin 2) x) ^ 2) := by ring
    rw [← this, ← hrep]
    norm_num
  refine ⟨hlhs, h2, ?_⟩
  rw [hlhs, h2]
  norm_num

end Papers.arxiv_2610_39502

end

