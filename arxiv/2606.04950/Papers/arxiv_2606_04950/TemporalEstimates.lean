module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Bernardi, Alberto Lanconelli, "The
   Tricomi equation in the hyperbolic half plane under additive space-time Gaussian White Noise
   perturbation", arXiv:2606.04950, https://arxiv.org/abs/2606.04950. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2606_04950.AiryPropagator

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2606_04950.AiryAsymptotics

/-!
# Deterministic Propagator Increment Estimates for Temporal Hölder Regularity

This module formalizes under standard Lean axioms the deterministic frequency-time integral
bounds on the Tricomi Fourier propagator $C(t, r, \rho)$ establishing linear growth in $|t - s|$
for the temporal increment kernel on every compact horizon $[0, T]$.

1. **Elementary improper minimum integrals on $(0, \infty)$**: evaluates
   $\int_0^\infty \min\{A \rho^{-2}, B\}\, d\rho = 2\sqrt{AB}$ for $A, B > 0$ by splitting at
   $\rho_0 = \sqrt{A / B}$, together with the $O(\delta^{6/5})$ bound on
   $\int_0^\infty \min\{\rho^{-2}, \delta^2 \rho^{-1/3}\}\, d\rho$ by splitting at
   $\rho_1 = \delta^{-6/5}$.
2. **Pointwise propagator and time-increment estimates**: combines the negative-axis global Airy
   amplitude and derivative bounds $|\mathrm{Ai}(-x)| + |\mathrm{Bi}(-x)| \le C(1 + x)^{-1/4}$ and
   $|\mathrm{Ai}'(-x)| + |\mathrm{Bi}'(-x)| \le C(1 + x)^{1/4}$ with the Mean Value Theorem in the
   first time variable to prove the small-frequency Lipschitz bounds on
   $(0, t^{-3/2}]$, the global $\rho^{-2/3}$ and $\rho^{-1}(tr)^{-1/4}$ amplitude bounds, the
   $\rho^{1/6}$ derivative bound for $\rho \ge 1$, and the combined minimum estimate
   $|C(t, r, \rho) - C(s, r, \rho)| \le C r^{-1/4} \min\{\rho^{-1} s^{-1/4}, (t - s) t^{1/4}\}$
   in the oscillatory regime $\rho^{-2/3} \le r \le s \le t$.
3. **Integrability and linear horizon bounds**: proves `IntegrableOn` on $(0, \infty)$ for both
   temporal increment kernels
   $I_1 = \int_0^\infty \int_0^s (C(t, r, \rho) - C(s, r, \rho))^2\, dr\, d\rho$ and
   $I_2 = \int_0^\infty \int_s^t C(t, r, \rho)^2\, dr\, d\rho$, and establishes uniform bounds
   $I_1 \le C_1 (t - s)$, $I_2 \le C_2 (t - s)$, and $I_1 + I_2 \le C (t - s)$ for all
   $0 \le s \le t \le T$.

## Main declarations

* `Papers.arxiv_2606_04950.integrableOn_Ioi_min_inv_sq`,
  `Papers.arxiv_2606_04950.integral_Ioi_min_inv_sq_eq`,
  `Papers.arxiv_2606_04950.integral_Ioi_min_inv_sq_le`: integrability and exact identity
  $\int_0^\infty \min\{A \rho^{-2}, B\}\, d\rho = 2\sqrt{AB}$.
* `Papers.arxiv_2606_04950.exists_abs_tricomiPropagator_le_global`,
  `Papers.arxiv_2606_04950.exists_abs_deriv_tricomiPropagator_left_le`: unified global amplitude
  and first-derivative bounds on $C(t, r, \rho)$ for $\rho > 0$ and $t, r \ge 0$.
* `Papers.arxiv_2606_04950.exists_abs_tricomiPropagator_le_of_le_rpow_neg_three_halves`,
  `Papers.arxiv_2606_04950.exists_abs_tricomiPropagator_sub_le_of_le_rpow_neg_three_halves`,
  `Papers.arxiv_2606_04950.exists_abs_tricomiPropagator_le_inv_mul_rpow`,
  `Papers.arxiv_2606_04950.exists_abs_tricomiPropagator_sub_le_rpow_neg_two_thirds`,
  `Papers.arxiv_2606_04950.exists_abs_tricomiPropagator_sub_le_rpow_one_sixth`,
  `Papers.arxiv_2606_04950.exists_abs_tricomiPropagator_sub_le_min`: regime-specific propagator
  and time-difference bounds across small, intermediate, and oscillatory frequencies.
* `Papers.arxiv_2606_04950.integrableOn_temporalDiffKernel`,
  `Papers.arxiv_2606_04950.integrableOn_temporalTailKernel`,
  `Papers.arxiv_2606_04950.exists_integral_temporalDiffKernel_le`,
  `Papers.arxiv_2606_04950.exists_integral_temporalTailKernel_le`,
  `Papers.arxiv_2606_04950.exists_temporalIncrementKernel_le`: integrability on $(0, \infty)$
  and $O_T(t - s)$ bounds for $I_1$, $I_2$, and $I_1 + I_2$.

## Source correspondence

* `Additive_Tricomi.tex`, Section 4 (`\label{proof corollary2}`,
  proof of Corollary 1.3, lines 921--1091):
  - Equation (line 1046): `integrableOn_Ioi_min_inv_sq`, `integral_Ioi_min_inv_sq_eq`,
    `integral_Ioi_min_inv_sq_le`.
  - Equation `\eqref{eq:small-rho-bounds}` (lines 967--982):
    `exists_abs_tricomiPropagator_le_of_le_rpow_neg_three_halves`,
    `exists_abs_tricomiPropagator_sub_le_of_le_rpow_neg_three_halves`.
  - Equations (lines 1011, 1015, 1070) and `\eqref{eq:large-r-difference}` (lines 1036--1039):
    `exists_abs_tricomiPropagator_le_rpow_neg_two_thirds`,
    `exists_abs_tricomiPropagator_sub_le_rpow_neg_two_thirds`,
    `exists_abs_tricomiPropagator_sub_le_rpow_one_sixth`,
    `exists_abs_tricomiPropagator_le_inv_mul_rpow`,
    `exists_abs_tricomiPropagator_sub_le_min`.
  - Equations `\eqref{eq:small-rho-I1}`, `\eqref{eq:small-rho-I2}`, `\eqref{eq:I1-small-r}`,
    `\eqref{eq:I1-large-r}`, `\eqref{eq:I1-final}`, and `\eqref{eq:I2-final}` (lines 984--1091):
    `integrableOn_temporalDiffKernel`, `integrableOn_temporalTailKernel`,
    `exists_integral_temporalDiffKernel_le`, `exists_integral_temporalTailKernel_le`,
    `exists_temporalIncrementKernel_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology Interval

namespace Papers.arxiv_2606_04950

/-! ### 1. Elementary improper minimum integrals on `(0, ∞)` -/

private lemma rpow_le_rpow_of_nonpos_local {a b p : ℝ} (ha : 0 < a) (hab : a ≤ b) (hp : p ≤ 0) :
    b ^ p ≤ a ^ p := by
  have hb : 0 < b := ha.trans_le hab
  rw [show p = -(-p) by ring, Real.rpow_neg hb.le, Real.rpow_neg ha.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos ha _) (Real.rpow_le_rpow ha.le hab (by linarith))

private lemma min_sq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (min a b) ^ 2 = min (a ^ 2) (b ^ 2) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (pow_le_pow_left₀ ha h 2)]
  · rw [min_eq_right h, min_eq_right (pow_le_pow_left₀ hb h 2)]

private lemma setIntegral_le_of_subset {f : ℝ → ℝ} {s t : Set ℝ}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : s ⊆ t)
    (hf_int : IntegrableOn f t) (hf_nonneg : ∀ x ∈ t, 0 ≤ f x) :
    ∫ x in s, f x ≤ ∫ x in t, f x := by
  have hunion : s ∪ (t \ s) = t := union_sdiff_cancel hst
  rw [← hunion, setIntegral_union disjoint_sdiff_self_right (ht.diff hs)
    (hf_int.mono_set hst) (hf_int.mono_set sdiff_subset)]
  exact le_add_of_nonneg_right (setIntegral_nonneg (ht.diff hs) fun x hx ↦ hf_nonneg x hx.1)

private lemma integrableOn_and_setIntegral_le {f g : ℝ → ℝ} {s : Set ℝ}
    (hs : MeasurableSet s) (hf_meas : AEStronglyMeasurable f (volume.restrict s))
    (hg_int : IntegrableOn g s)
    (hf_nonneg : ∀ x ∈ s, 0 ≤ f x) (hfg : ∀ x ∈ s, f x ≤ g x) :
    IntegrableOn f s ∧ ∫ x in s, f x ≤ ∫ x in s, g x := by
  have hf_int : IntegrableOn f s := by
    refine hg_int.mono' hf_meas ?_
    filter_upwards [ae_restrict_mem hs] with x hx
    rw [Real.norm_of_nonneg (hf_nonneg x hx)]
    exact hfg x hx
  exact ⟨hf_int, setIntegral_mono_on hf_int hg_int hs hfg⟩

private lemma rpow_neg_two_eq_inv_sq {ρ : ℝ} (hρ : 0 < ρ) : ρ ^ (-2 : ℝ) = (ρ ^ 2)⁻¹ := by
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hρ.le, Real.rpow_natCast]

/-- Integrability of $\rho \mapsto \min\{A \rho^{-2}, B\}$ on $(0, \infty)$ for $A, B \ge 0$. -/
theorem integrableOn_Ioi_min_inv_sq {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    IntegrableOn (fun ρ : ℝ ↦ min (A * ρ ^ (-2 : ℝ)) B) (Ioi (0 : ℝ)) := by
  rcases hA.eq_or_lt with rfl | hA_pos
  · refine integrableOn_zero.congr_fun (fun ρ _ ↦ ?_) measurableSet_Ioi
    rw [zero_mul, min_eq_left hB]
  rcases hB.eq_or_lt with rfl | hB_pos
  · refine integrableOn_zero.congr_fun (fun ρ hρ ↦ ?_) measurableSet_Ioi
    exact (min_eq_right (mul_nonneg hA_pos.le (Real.rpow_nonneg hρ.le _))).symm
  let ρ₀ : ℝ := Real.sqrt (A / B)
  have hρ₀_pos : 0 < ρ₀ := Real.sqrt_pos.mpr (div_pos hA_pos hB_pos)
  have hcont : ContinuousOn (fun ρ : ℝ ↦ min (A * ρ ^ (-2 : ℝ)) B) (Ioi 0) :=
    (continuousOn_const.mul (continuousOn_id.rpow_const fun ρ (hρ : 0 < ρ) ↦
      Or.inl hρ.ne')).inf continuousOn_const
  have hnonneg : ∀ ρ : ℝ, 0 < ρ → 0 ≤ min (A * ρ ^ (-2 : ℝ)) B :=
    fun ρ hρ ↦ le_min (mul_nonneg hA_pos.le (Real.rpow_nonneg hρ.le _)) hB_pos.le
  have h1 : IntegrableOn (fun ρ : ℝ ↦ min (A * ρ ^ (-2 : ℝ)) B) (Ioc 0 ρ₀) :=
    (integrableOn_and_setIntegral_le measurableSet_Ioc
      ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (fun ρ hρ ↦ hnonneg ρ hρ.1) (fun _ _ ↦ min_le_right _ _)).1
  have h2 : IntegrableOn (fun ρ : ℝ ↦ min (A * ρ ^ (-2 : ℝ)) B) (Ioi ρ₀) :=
    (integrableOn_and_setIntegral_le measurableSet_Ioi
      ((hcont.mono (Ioi_subset_Ioi hρ₀_pos.le)).aestronglyMeasurable measurableSet_Ioi)
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hρ₀_pos).const_mul A)
      (fun ρ hρ ↦ hnonneg ρ (hρ₀_pos.trans hρ)) (fun _ _ ↦ min_le_left _ _)).1
  rw [← Ioc_union_Ioi_eq_Ioi hρ₀_pos.le]
  exact h1.union h2

/-- Exact value $\int_0^\infty \min\{A \rho^{-2}, B\}\, d\rho = 2\sqrt{AB}$ for $A, B > 0$. -/
theorem integral_Ioi_min_inv_sq_eq {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∫ ρ in Ioi (0 : ℝ), min (A * ρ ^ (-2 : ℝ)) B = 2 * Real.sqrt (A * B) := by
  let ρ₀ : ℝ := Real.sqrt (A / B)
  have hρ₀_pos : 0 < ρ₀ := Real.sqrt_pos.mpr (div_pos hA hB)
  have hρ₀_sq : ρ₀ ^ 2 = A / B := Real.sq_sqrt (div_nonneg hA.le hB.le)
  have hint := integrableOn_Ioi_min_inv_sq hA.le hB.le
  rw [← Ioc_union_Ioi_eq_Ioi hρ₀_pos.le,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hρ₀_pos.le))]
  have h_left : ∫ ρ in Ioc 0 ρ₀, min (A * ρ ^ (-2 : ℝ)) B = Real.sqrt (A * B) := by
    have hcongr : ∫ ρ in Ioc 0 ρ₀, min (A * ρ ^ (-2 : ℝ)) B = ∫ _ in Ioc 0 ρ₀, B := by
      refine setIntegral_congr_fun measurableSet_Ioc fun ρ hρ ↦ min_eq_right ?_
      rw [rpow_neg_two_eq_inv_sq hρ.1]
      have hinv : (A / B)⁻¹ ≤ (ρ ^ 2)⁻¹ :=
        inv_anti₀ (pow_pos hρ.1 2) (hρ₀_sq ▸ pow_le_pow_left₀ hρ.1.le hρ.2 2)
      calc B = A * (A / B)⁻¹ := by field_simp [hA.ne', hB.ne']
        _ ≤ A * (ρ ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hinv hA.le
    rw [hcongr, setIntegral_const, Real.volume_real_Ioc_of_le hρ₀_pos.le, sub_zero, smul_eq_mul]
    have hsqB : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hB).ne'
    calc ρ₀ * B = (Real.sqrt A / Real.sqrt B) * (Real.sqrt B ^ 2) := by
            dsimp [ρ₀]; rw [Real.sqrt_div hA.le, Real.sq_sqrt hB.le]
      _ = Real.sqrt A * Real.sqrt B := by field_simp [hsqB]
      _ = Real.sqrt (A * B) := (Real.sqrt_mul hA.le B).symm
  have h_right : ∫ ρ in Ioi ρ₀, min (A * ρ ^ (-2 : ℝ)) B = Real.sqrt (A * B) := by
    have hcongr : ∫ ρ in Ioi ρ₀, min (A * ρ ^ (-2 : ℝ)) B =
        ∫ ρ in Ioi ρ₀, A * ρ ^ (-2 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun ρ (hρ : ρ₀ < ρ) ↦ min_eq_left ?_
      rw [rpow_neg_two_eq_inv_sq (hρ₀_pos.trans hρ)]
      have hinv : (ρ ^ 2)⁻¹ ≤ (A / B)⁻¹ :=
        inv_anti₀ (div_pos hA hB) (hρ₀_sq ▸ pow_le_pow_left₀ hρ₀_pos.le hρ.le 2)
      calc A * (ρ ^ 2)⁻¹ ≤ A * (A / B)⁻¹ := mul_le_mul_of_nonneg_left hinv hA.le
        _ = B := by field_simp [hA.ne', hB.ne']
    rw [hcongr, MeasureTheory.integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hρ₀_pos,
      show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
    have hsqA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
    have hsqB : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hB).ne'
    calc A * (-ρ₀⁻¹ / -1) = (Real.sqrt A ^ 2) * (Real.sqrt A / Real.sqrt B)⁻¹ := by
            dsimp [ρ₀]; rw [Real.sqrt_div hA.le, Real.sq_sqrt hA.le]; ring
      _ = Real.sqrt A * Real.sqrt B := by field_simp [hsqA, hsqB]
      _ = Real.sqrt (A * B) := (Real.sqrt_mul hA.le B).symm
  rw [h_left, h_right]; ring

/-- Upper bound $\int_0^\infty \min\{A \rho^{-2}, B\}\, d\rho \le 2\sqrt{AB}$ for $A, B > 0$. -/
theorem integral_Ioi_min_inv_sq_le {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∫ ρ in Set.Ioi (0 : ℝ), min (A * ρ ^ (-2 : ℝ)) B ≤ 2 * Real.sqrt (A * B) :=
  (integral_Ioi_min_inv_sq_eq hA hB).le

/-- Nonnegative extension $\int_0^\infty \min\{A \rho^{-2}, B\}\, d\rho \le 2\sqrt{AB}$ valid for
all $A, B \ge 0$. -/
theorem integral_Ioi_min_inv_sq_le_of_nonneg {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∫ ρ in Set.Ioi (0 : ℝ), min (A * ρ ^ (-2 : ℝ)) B ≤ 2 * Real.sqrt (A * B) := by
  rcases hA.eq_or_lt with rfl | hA_pos
  · rw [(setIntegral_congr_fun (g := fun _ ↦ (0 : ℝ)) measurableSet_Ioi fun ρ _ ↦ by
      rw [zero_mul, min_eq_left hB]).trans (integral_zero _ _)]
    simp
  rcases hB.eq_or_lt with rfl | hB_pos
  · rw [(setIntegral_congr_fun (g := fun _ ↦ (0 : ℝ)) measurableSet_Ioi fun ρ hρ ↦
      min_eq_right (mul_nonneg hA_pos.le (Real.rpow_nonneg hρ.le _))).trans (integral_zero _ _)]
    simp
  exact integral_Ioi_min_inv_sq_le hA_pos hB_pos

private lemma integrableOn_and_integral_Ioi_min_inv_sq_rpow_neg_third {δ : ℝ} (hδ : 0 ≤ δ) :
    IntegrableOn (fun ρ : ℝ ↦ min (ρ ^ (-2 : ℝ)) (δ ^ 2 * ρ ^ (-(1 / 3 : ℝ)))) (Ioi 0) ∧
      ∫ ρ in Ioi (0 : ℝ), min (ρ ^ (-2 : ℝ)) (δ ^ 2 * ρ ^ (-(1 / 3 : ℝ))) ≤
        (5 / 2 : ℝ) * δ ^ (6 / 5 : ℝ) := by
  let g : ℝ → ℝ := fun ρ ↦ min (ρ ^ (-2 : ℝ)) (δ ^ 2 * ρ ^ (-(1 / 3 : ℝ)))
  rcases hδ.eq_or_lt with rfl | hδ_pos
  · have hg0 : ∀ ρ ∈ Ioi (0 : ℝ), g ρ = 0 := fun ρ hρ ↦ by
      dsimp [g]; rw [sq, zero_mul, zero_mul, min_eq_right (Real.rpow_nonneg hρ.le _)]
    refine ⟨integrableOn_zero.congr_fun (fun ρ hρ ↦ (hg0 ρ hρ).symm) measurableSet_Ioi, ?_⟩
    rw [(setIntegral_congr_fun measurableSet_Ioi hg0).trans (integral_zero _ _),
      Real.zero_rpow (by norm_num), mul_zero]
  let ρ₁ : ℝ := δ ^ (-(6 / 5 : ℝ))
  have hρ₁_pos : 0 < ρ₁ := Real.rpow_pos_of_pos hδ_pos _
  have hg_cont : ContinuousOn g (Ioi 0) :=
    (continuousOn_id.rpow_const fun ρ (hρ : 0 < ρ) ↦ Or.inl hρ.ne').inf
      (continuousOn_const.mul (continuousOn_id.rpow_const fun ρ (hρ : 0 < ρ) ↦ Or.inl hρ.ne'))
  have hg_nonneg : ∀ ρ : ℝ, 0 < ρ → 0 ≤ g ρ := fun ρ hρ ↦
    le_min (Real.rpow_nonneg hρ.le _) (mul_nonneg (sq_nonneg δ) (Real.rpow_nonneg hρ.le _))
  have hint_rpow : IntegrableOn (fun ρ : ℝ ↦ δ ^ 2 * ρ ^ (-(1 / 3 : ℝ))) (Ioc 0 ρ₁) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hρ₁_pos.le).mp
      ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 3))).const_mul
        (δ ^ 2))
  obtain ⟨hg1_int, hg1_le⟩ := integrableOn_and_setIntegral_le measurableSet_Ioc
    ((hg_cont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
    hint_rpow (fun ρ hρ ↦ hg_nonneg ρ hρ.1) (fun _ _ ↦ min_le_right _ _)
  obtain ⟨hg2_int, hg2_le⟩ := integrableOn_and_setIntegral_le measurableSet_Ioi
    ((hg_cont.mono (Ioi_subset_Ioi hρ₁_pos.le)).aestronglyMeasurable measurableSet_Ioi)
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hρ₁_pos)
    (fun ρ hρ ↦ hg_nonneg ρ (hρ₁_pos.trans hρ)) (fun _ _ ↦ min_le_left _ _)
  refine ⟨by rw [← Ioc_union_Ioi_eq_Ioi hρ₁_pos.le]; exact hg1_int.union hg2_int, ?_⟩
  rw [← Ioc_union_Ioi_eq_Ioi hρ₁_pos.le,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hg1_int hg2_int]
  have hval1 : ∫ ρ in Ioc 0 ρ₁, δ ^ 2 * ρ ^ (-(1 / 3 : ℝ)) = (3 / 2 : ℝ) * δ ^ (6 / 5 : ℝ) := by
    rw [← intervalIntegral.integral_of_le hρ₁_pos.le, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 3))),
      show -(1 / 3 : ℝ) + 1 = 2 / 3 by norm_num, Real.zero_rpow (by norm_num), sub_zero]
    have hpow : ρ₁ ^ (2 / 3 : ℝ) = δ ^ (-(4 / 5 : ℝ)) := by
      dsimp [ρ₁]; rw [← Real.rpow_mul hδ_pos.le]; congr 1; norm_num
    have hmul : δ ^ 2 * δ ^ (-(4 / 5 : ℝ)) = δ ^ (6 / 5 : ℝ) := by
      rw [← Real.rpow_natCast δ 2, ← Real.rpow_add hδ_pos]; congr 1; norm_num
    rw [hpow]
    calc δ ^ 2 * (δ ^ (-(4 / 5 : ℝ)) / (2 / 3 : ℝ))
        = (3 / 2 : ℝ) * (δ ^ 2 * δ ^ (-(4 / 5 : ℝ))) := by ring
      _ = (3 / 2 : ℝ) * δ ^ (6 / 5 : ℝ) := by rw [hmul]
  have hval2 : ∫ ρ in Ioi ρ₁, ρ ^ (-2 : ℝ) = δ ^ (6 / 5 : ℝ) := by
    rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hρ₁_pos,
      show (-2 : ℝ) + 1 = -1 by norm_num]
    calc -ρ₁ ^ (-1 : ℝ) / -1 = ρ₁ ^ (-1 : ℝ) := by ring
      _ = δ ^ (6 / 5 : ℝ) := by
            dsimp [ρ₁]; rw [← Real.rpow_mul hδ_pos.le]; congr 1; norm_num
  linarith [hg1_le, hg2_le, hval1, hval2]

/-! ### 2. Pointwise propagator and time-increment estimates -/

private lemma abs_cross_le (a b c d : ℝ) :
    |b * c - a * d| ≤ (|a| + |b|) * (|c| + |d|) := by
  calc |b * c - a * d|
      ≤ |b * c| + |a * d| := abs_sub _ _
    _ = |b| * |c| + |a| * |d| := by rw [abs_mul, abs_mul]
    _ ≤ (|a| + |b|) * (|c| + |d|) := by
        nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg c, abs_nonneg d]

private lemma abs_tricomiPropagator_sub_le_of_deriv_le {s t r ρ M : ℝ} (hst : s ≤ t)
    (hM : ∀ τ ∈ Icc s t, |deriv (fun u ↦ tricomiPropagator u r ρ) τ| ≤ M) :
    |tricomiPropagator t r ρ - tricomiPropagator s r ρ| ≤ M * (t - s) := by
  have hmv := (convex_Icc s t).norm_image_sub_le_of_norm_deriv_le
    (f := fun u ↦ tricomiPropagator u r ρ)
    (fun u _ ↦ differentiable_tricomiPropagator_left r ρ u)
    (fun τ hτ ↦ by rw [Real.norm_eq_abs]; exact hM τ hτ)
    (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst)
  simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)] using hmv

/-- Unified global amplitude bound on $C(t, r, \rho)$ for $\rho > 0$ and $t, r \ge 0$:
$|C(t, r, \rho)| \le C \rho^{-2/3} (1 + \rho^{2/3} t)^{-1/4} (1 + \rho^{2/3} r)^{-1/4}$. -/
theorem exists_abs_tricomiPropagator_le_global :
    ∃ C > 0, ∀ t r ρ : ℝ, 0 ≤ t → 0 ≤ r → 0 < ρ →
      |tricomiPropagator t r ρ| ≤
        C * ρ ^ (-(2 / 3 : ℝ)) * (1 + ρ ^ (2 / 3 : ℝ) * t) ^ (-(1 / 4 : ℝ)) *
          (1 + ρ ^ (2 / 3 : ℝ) * r) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨C₀, hC₀, hAiBi⟩ := exists_abs_airyAi_add_abs_airyBi_neg_le
  refine ⟨Real.pi * C₀ ^ 2, by positivity, fun t r ρ ht hr hρ ↦ ?_⟩
  set a : ℝ := ρ ^ (2 / 3 : ℝ)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hρ _
  have hat : 0 ≤ a * t := mul_nonneg ha_pos.le ht
  have har : 0 ≤ a * r := mul_nonneg ha_pos.le hr
  have hpref : |-(Real.pi / a)| = Real.pi * ρ ^ (-(2 / 3 : ℝ)) := by
    rw [abs_neg, abs_div, abs_of_pos Real.pi_pos, abs_of_pos ha_pos, div_eq_mul_inv,
      ← Real.rpow_neg hρ.le]
  rw [tricomiPropagator_of_pos hρ t r, abs_mul, hpref]
  have hcross := (abs_cross_le (Real.airyAi (-(a * t))) (Real.airyBi (-(a * t)))
    (Real.airyAi (-(a * r))) (Real.airyBi (-(a * r)))).trans
    (mul_le_mul (hAiBi (a * t) hat) (hAiBi (a * r) har)
      (by positivity) (by positivity))
  calc Real.pi * ρ ^ (-(2 / 3 : ℝ)) *
        |Real.airyBi (-(a * t)) * Real.airyAi (-(a * r)) -
          Real.airyAi (-(a * t)) * Real.airyBi (-(a * r))|
      ≤ Real.pi * ρ ^ (-(2 / 3 : ℝ)) *
          ((C₀ * (1 + a * t) ^ (-(1 / 4 : ℝ))) * (C₀ * (1 + a * r) ^ (-(1 / 4 : ℝ)))) :=
        mul_le_mul_of_nonneg_left hcross (by positivity)
    _ = Real.pi * C₀ ^ 2 * ρ ^ (-(2 / 3 : ℝ)) * (1 + a * t) ^ (-(1 / 4 : ℝ)) *
          (1 + a * r) ^ (-(1 / 4 : ℝ)) := by ring

/-- Uniform $O(\rho^{-2/3})$ bound on $C(t, r, \rho)$ for $\rho > 0$ and $t, r \ge 0$. -/
theorem exists_abs_tricomiPropagator_le_rpow_neg_two_thirds :
    ∃ C > 0, ∀ t r ρ : ℝ, 0 ≤ t → 0 ≤ r → 0 < ρ →
      |tricomiPropagator t r ρ| ≤ C * ρ ^ (-(2 / 3 : ℝ)) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_tricomiPropagator_le_global
  refine ⟨C, hC, fun t r ρ ht hr hρ ↦ ?_⟩
  have ha : 0 ≤ ρ ^ (2 / 3 : ℝ) := Real.rpow_nonneg hρ.le _
  have h1 : (1 + ρ ^ (2 / 3 : ℝ) * t) ^ (-(1 / 4 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith) (by norm_num)
  have h2 : (1 + ρ ^ (2 / 3 : ℝ) * r) ^ (-(1 / 4 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith) (by norm_num)
  calc |tricomiPropagator t r ρ|
      ≤ C * ρ ^ (-(2 / 3 : ℝ)) * (1 + ρ ^ (2 / 3 : ℝ) * t) ^ (-(1 / 4 : ℝ)) *
          (1 + ρ ^ (2 / 3 : ℝ) * r) ^ (-(1 / 4 : ℝ)) := hbd t r ρ ht hr hρ
    _ ≤ C * ρ ^ (-(2 / 3 : ℝ)) * 1 * 1 := by
          gcongr
    _ = C * ρ ^ (-(2 / 3 : ℝ)) := by ring

/-- Uniform $O(\rho^{-2/3})$ bound on the propagator increment $C(t, r, \rho) - C(s, r, \rho)$ for
$\rho > 0$ and $t, s, r \ge 0$. -/
theorem exists_abs_tricomiPropagator_sub_le_rpow_neg_two_thirds :
    ∃ C > 0, ∀ t s r ρ : ℝ, 0 ≤ t → 0 ≤ s → 0 ≤ r → 0 < ρ →
      |tricomiPropagator t r ρ - tricomiPropagator s r ρ| ≤ C * ρ ^ (-(2 / 3 : ℝ)) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_tricomiPropagator_le_rpow_neg_two_thirds
  refine ⟨2 * C, by positivity, fun t s r ρ ht hs hr hρ ↦ ?_⟩
  calc |tricomiPropagator t r ρ - tricomiPropagator s r ρ|
      ≤ |tricomiPropagator t r ρ| + |tricomiPropagator s r ρ| := abs_sub _ _
    _ ≤ C * ρ ^ (-(2 / 3 : ℝ)) + C * ρ ^ (-(2 / 3 : ℝ)) :=
        add_le_add (hbd t r ρ ht hr hρ) (hbd s r ρ hs hr hρ)
    _ = 2 * C * ρ ^ (-(2 / 3 : ℝ)) := by ring

/-- Global homogeneous amplitude bound $|C(t, r, \rho)| \le C \rho^{-1} (tr)^{-1/4}$ for
$t, r, \rho > 0$. -/
theorem exists_abs_tricomiPropagator_le_inv_mul_rpow :
    ∃ C > 0, ∀ t r ρ : ℝ, 0 < t → 0 < r → 0 < ρ →
      |tricomiPropagator t r ρ| ≤ C * ρ⁻¹ * (t * r) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_tricomiPropagator_le_global
  refine ⟨C, hC, fun t r ρ ht hr hρ ↦ ?_⟩
  set a : ℝ := ρ ^ (2 / 3 : ℝ)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hρ _
  have h1 : (1 + a * t) ^ (-(1 / 4 : ℝ)) ≤ ρ ^ (-(1 / 6 : ℝ)) * t ^ (-(1 / 4 : ℝ)) := by
    calc (1 + a * t) ^ (-(1 / 4 : ℝ))
        ≤ (a * t) ^ (-(1 / 4 : ℝ)) :=
          rpow_le_rpow_of_nonpos_local (mul_pos ha_pos ht) (by linarith) (by norm_num)
      _ = a ^ (-(1 / 4 : ℝ)) * t ^ (-(1 / 4 : ℝ)) := Real.mul_rpow ha_pos.le ht.le
      _ = ρ ^ (-(1 / 6 : ℝ)) * t ^ (-(1 / 4 : ℝ)) := by
          dsimp [a]; rw [← Real.rpow_mul hρ.le]; congr 2; norm_num
  have h2 : (1 + a * r) ^ (-(1 / 4 : ℝ)) ≤ ρ ^ (-(1 / 6 : ℝ)) * r ^ (-(1 / 4 : ℝ)) := by
    calc (1 + a * r) ^ (-(1 / 4 : ℝ))
        ≤ (a * r) ^ (-(1 / 4 : ℝ)) :=
          rpow_le_rpow_of_nonpos_local (mul_pos ha_pos hr) (by linarith) (by norm_num)
      _ = a ^ (-(1 / 4 : ℝ)) * r ^ (-(1 / 4 : ℝ)) := Real.mul_rpow ha_pos.le hr.le
      _ = ρ ^ (-(1 / 6 : ℝ)) * r ^ (-(1 / 4 : ℝ)) := by
          dsimp [a]; rw [← Real.rpow_mul hρ.le]; congr 2; norm_num
  have hρ_prod : ρ ^ (-(2 / 3 : ℝ)) * ρ ^ (-(1 / 6 : ℝ)) * ρ ^ (-(1 / 6 : ℝ)) = ρ⁻¹ := by
    rw [← Real.rpow_add hρ, ← Real.rpow_add hρ,
      show -(2 / 3 : ℝ) + -(1 / 6) + -(1 / 6) = -1 by norm_num, Real.rpow_neg_one]
  have htr : t ^ (-(1 / 4 : ℝ)) * r ^ (-(1 / 4 : ℝ)) = (t * r) ^ (-(1 / 4 : ℝ)) :=
    (Real.mul_rpow ht.le hr.le).symm
  calc |tricomiPropagator t r ρ|
      ≤ C * ρ ^ (-(2 / 3 : ℝ)) * (1 + a * t) ^ (-(1 / 4 : ℝ)) *
          (1 + a * r) ^ (-(1 / 4 : ℝ)) := hbd t r ρ ht.le hr.le hρ
    _ ≤ C * ρ ^ (-(2 / 3 : ℝ)) * (ρ ^ (-(1 / 6 : ℝ)) * t ^ (-(1 / 4 : ℝ))) *
          (ρ ^ (-(1 / 6 : ℝ)) * r ^ (-(1 / 4 : ℝ))) := by gcongr
    _ = C * (ρ ^ (-(2 / 3 : ℝ)) * ρ ^ (-(1 / 6 : ℝ)) * ρ ^ (-(1 / 6 : ℝ))) *
          (t ^ (-(1 / 4 : ℝ)) * r ^ (-(1 / 4 : ℝ))) := by ring
    _ = C * ρ⁻¹ * (t * r) ^ (-(1 / 4 : ℝ)) := by rw [hρ_prod, htr]

/-- Unified global bound on the first time derivative $\partial_\tau C(\tau, r, \rho)$ for
$\rho > 0$ and $\tau, r \ge 0$:
$|\partial_\tau C(\tau, r, \rho)| \le C (1 + \rho^{2/3} \tau)^{1/4} (1 + \rho^{2/3} r)^{-1/4}$. -/
theorem exists_abs_deriv_tricomiPropagator_left_le :
    ∃ C > 0, ∀ τ r ρ : ℝ, 0 ≤ τ → 0 ≤ r → 0 < ρ →
      |deriv (fun u ↦ tricomiPropagator u r ρ) τ| ≤
        C * (1 + ρ ^ (2 / 3 : ℝ) * τ) ^ (1 / 4 : ℝ) *
          (1 + ρ ^ (2 / 3 : ℝ) * r) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨C₀, hC₀, hAiBi⟩ := exists_abs_airyAi_add_abs_airyBi_neg_le
  obtain ⟨C₁, hC₁, hdAiBi⟩ := exists_abs_deriv_airyAi_add_abs_deriv_airyBi_neg_le
  refine ⟨Real.pi * C₁ * C₀, by positivity, fun τ r ρ hτ hr hρ ↦ ?_⟩
  set a : ℝ := ρ ^ (2 / 3 : ℝ)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hρ _
  rw [deriv_tricomiPropagator_left hρ τ r, abs_mul, abs_of_pos Real.pi_pos]
  have hcross := (abs_cross_le (deriv Real.airyAi (-(a * τ))) (deriv Real.airyBi (-(a * τ)))
    (Real.airyAi (-(a * r))) (Real.airyBi (-(a * r)))).trans
    (mul_le_mul (hdAiBi (a * τ) (mul_nonneg ha_pos.le hτ))
      (hAiBi (a * r) (mul_nonneg ha_pos.le hr)) (by positivity) (by positivity))
  calc Real.pi * |deriv Real.airyBi (-(a * τ)) * Real.airyAi (-(a * r)) -
          deriv Real.airyAi (-(a * τ)) * Real.airyBi (-(a * r))|
      ≤ Real.pi * ((C₁ * (1 + a * τ) ^ (1 / 4 : ℝ)) * (C₀ * (1 + a * r) ^ (-(1 / 4 : ℝ)))) :=
        mul_le_mul_of_nonneg_left hcross Real.pi_pos.le
    _ = Real.pi * C₁ * C₀ * (1 + a * τ) ^ (1 / 4 : ℝ) * (1 + a * r) ^ (-(1 / 4 : ℝ)) := by ring

private lemma rho_rpow_two_thirds_mul_le_one {t τ ρ : ℝ} (ht : 0 < t) (hρ0 : 0 < ρ)
    (hρ : ρ ≤ t ^ (-(3 / 2 : ℝ))) (hτ0 : 0 ≤ τ) (hτt : τ ≤ t) :
    ρ ^ (2 / 3 : ℝ) * τ ≤ 1 := by
  have ha_le : ρ ^ (2 / 3 : ℝ) ≤ t⁻¹ := by
    calc ρ ^ (2 / 3 : ℝ)
        ≤ (t ^ (-(3 / 2 : ℝ))) ^ (2 / 3 : ℝ) := Real.rpow_le_rpow hρ0.le hρ (by norm_num)
      _ = t ^ (-1 : ℝ) := by rw [← Real.rpow_mul ht.le]; congr 1; norm_num
      _ = t⁻¹ := Real.rpow_neg_one t
  exact (mul_le_mul ha_le hτt hτ0 (inv_nonneg.mpr ht.le)).trans_eq (inv_mul_cancel₀ ht.ne')

/-- Small-frequency Lipschitz increment bound $|C(t, r, \rho) - C(s, r, \rho)| \le C (t - s)$ for
$0 < \rho \le t^{-3/2}$, $0 \le s \le t$, and $0 \le r$. -/
theorem exists_abs_tricomiPropagator_sub_le_of_le_rpow_neg_three_halves :
    ∃ C > 0, ∀ t s r ρ : ℝ, 0 < t → 0 < ρ → ρ ≤ t ^ (-(3 / 2 : ℝ)) → 0 ≤ s → s ≤ t → 0 ≤ r →
      |tricomiPropagator t r ρ - tricomiPropagator s r ρ| ≤ C * (t - s) := by
  obtain ⟨C, hC, hd⟩ := exists_abs_deriv_tricomiPropagator_left_le
  refine ⟨C * (2 : ℝ) ^ (1 / 4 : ℝ), by positivity, fun t s r ρ ht hρ0 hρ hs0 hst hr0 ↦ ?_⟩
  refine abs_tricomiPropagator_sub_le_of_deriv_le hst fun τ hτ ↦ ?_
  have hτ0 : 0 ≤ τ := hs0.trans hτ.1
  have h1 : (1 + ρ ^ (2 / 3 : ℝ) * τ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (by positivity)
      (by linarith [rho_rpow_two_thirds_mul_le_one ht hρ0 hρ hτ0 hτ.2]) (by norm_num)
  have h2 : (1 + ρ ^ (2 / 3 : ℝ) * r) ^ (-(1 / 4 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos
      (by linarith [mul_nonneg (Real.rpow_nonneg hρ0.le (2 / 3 : ℝ)) hr0]) (by norm_num)
  calc |deriv (fun u ↦ tricomiPropagator u r ρ) τ|
      ≤ C * (1 + ρ ^ (2 / 3 : ℝ) * τ) ^ (1 / 4 : ℝ) *
          (1 + ρ ^ (2 / 3 : ℝ) * r) ^ (-(1 / 4 : ℝ)) := hd τ r ρ hτ0 hr0 hρ0
    _ ≤ C * (2 : ℝ) ^ (1 / 4 : ℝ) * 1 := by gcongr
    _ = C * (2 : ℝ) ^ (1 / 4 : ℝ) := mul_one _

/-- Small-frequency linear bound $|C(t, r, \rho)| \le C (t - r)$ for $0 < \rho \le t^{-3/2}$ and
$0 \le r \le t$. -/
theorem exists_abs_tricomiPropagator_le_of_le_rpow_neg_three_halves :
    ∃ C > 0, ∀ t r ρ : ℝ, 0 < t → 0 < ρ → ρ ≤ t ^ (-(3 / 2 : ℝ)) → 0 ≤ r → r ≤ t →
      |tricomiPropagator t r ρ| ≤ C * (t - r) := by
  obtain ⟨C, hC, hsub⟩ := exists_abs_tricomiPropagator_sub_le_of_le_rpow_neg_three_halves
  refine ⟨C, hC, fun t r ρ ht hρ0 hρ hr0 hrt ↦ ?_⟩
  simpa [tricomiPropagator_diag] using hsub t r r ρ ht hρ0 hρ hr0 hrt hr0

/-- Bounded-frequency Lipschitz bound $|C(t, r, \rho) - C(s, r, \rho)| \le C_T (t - s)$ on
$[0, T]$ for $0 < \rho \le 1$ and $r \ge 0$. -/
theorem exists_abs_tricomiPropagator_sub_le_of_rho_le_one (T : ℝ) (hT : 0 ≤ T) :
    ∃ C > 0, ∀ s t r ρ : ℝ, 0 ≤ s → s ≤ t → t ≤ T → 0 ≤ r → 0 < ρ → ρ ≤ 1 →
      |tricomiPropagator t r ρ - tricomiPropagator s r ρ| ≤ C * (t - s) := by
  obtain ⟨C, hC, hd⟩ := exists_abs_deriv_tricomiPropagator_left_le
  refine ⟨C * (1 + T) ^ (1 / 4 : ℝ), mul_pos hC (Real.rpow_pos_of_pos (by linarith) _),
    fun s t r ρ hs hst htT hr hρ0 hρ1 ↦ ?_⟩
  refine abs_tricomiPropagator_sub_le_of_deriv_le hst fun τ hτ ↦ ?_
  have hτ0 : 0 ≤ τ := hs.trans hτ.1
  have haτ : ρ ^ (2 / 3 : ℝ) * τ ≤ T := by
    simpa using mul_le_mul (Real.rpow_le_one hρ0.le hρ1 (by norm_num))
      (hτ.2.trans htT) hτ0 zero_le_one
  have h1 : (1 + ρ ^ (2 / 3 : ℝ) * τ) ^ (1 / 4 : ℝ) ≤ (1 + T) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (by linarith [mul_nonneg (Real.rpow_nonneg hρ0.le (2 / 3 : ℝ)) hτ0])
      (by linarith) (by norm_num)
  have h2 : (1 + ρ ^ (2 / 3 : ℝ) * r) ^ (-(1 / 4 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos
      (by linarith [mul_nonneg (Real.rpow_nonneg hρ0.le (2 / 3 : ℝ)) hr]) (by norm_num)
  calc |deriv (fun u ↦ tricomiPropagator u r ρ) τ|
      ≤ C * (1 + ρ ^ (2 / 3 : ℝ) * τ) ^ (1 / 4 : ℝ) *
          (1 + ρ ^ (2 / 3 : ℝ) * r) ^ (-(1 / 4 : ℝ)) := hd τ r ρ hτ0 hr hρ0
    _ ≤ C * (1 + T) ^ (1 / 4 : ℝ) * 1 := by gcongr
    _ = C * (1 + T) ^ (1 / 4 : ℝ) := mul_one _

/-- High-frequency Mean Value Theorem bound
$|C(t, r, \rho) - C(s, r, \rho)| \le C_T (t - s) \rho^{1/6}$ on $[0, T]$ for $\rho \ge 1$ and
$r \ge 0$. -/
theorem exists_abs_tricomiPropagator_sub_le_rpow_one_sixth (T : ℝ) (hT : 0 ≤ T) :
    ∃ C > 0, ∀ s t r ρ : ℝ, 0 ≤ s → s ≤ t → t ≤ T → 0 ≤ r → 1 ≤ ρ →
      |tricomiPropagator t r ρ - tricomiPropagator s r ρ| ≤
        C * (t - s) * ρ ^ (1 / 6 : ℝ) := by
  obtain ⟨C, hC, hd⟩ := exists_abs_deriv_tricomiPropagator_left_le
  refine ⟨C * (1 + T) ^ (1 / 4 : ℝ), mul_pos hC (Real.rpow_pos_of_pos (by linarith) _),
    fun s t r ρ hs hst htT hr hρ1 ↦ ?_⟩
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ1
  have hsub := abs_tricomiPropagator_sub_le_of_deriv_le (r := r) (ρ := ρ) hst fun τ hτ ↦ by
    have hτ0 : 0 ≤ τ := hs.trans hτ.1
    have hτT : τ ≤ T := hτ.2.trans htT
    have ha1 : 1 ≤ ρ ^ (2 / 3 : ℝ) := Real.one_le_rpow hρ1 (by norm_num)
    have hbound_arg : 1 + ρ ^ (2 / 3 : ℝ) * τ ≤ (1 + T) * ρ ^ (2 / 3 : ℝ) := by
      nlinarith [Real.rpow_nonneg hρ0.le (2 / 3 : ℝ)]
    have h1 : (1 + ρ ^ (2 / 3 : ℝ) * τ) ^ (1 / 4 : ℝ) ≤
        (1 + T) ^ (1 / 4 : ℝ) * ρ ^ (1 / 6 : ℝ) := by
      calc (1 + ρ ^ (2 / 3 : ℝ) * τ) ^ (1 / 4 : ℝ)
          ≤ ((1 + T) * ρ ^ (2 / 3 : ℝ)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hbound_arg (by norm_num)
        _ = (1 + T) ^ (1 / 4 : ℝ) * (ρ ^ (2 / 3 : ℝ)) ^ (1 / 4 : ℝ) :=
            Real.mul_rpow (by linarith) (by positivity)
        _ = (1 + T) ^ (1 / 4 : ℝ) * ρ ^ (1 / 6 : ℝ) := by
            rw [← Real.rpow_mul hρ0.le]; congr 2; norm_num
    have h2 : (1 + ρ ^ (2 / 3 : ℝ) * r) ^ (-(1 / 4 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos
        (by linarith [mul_nonneg (Real.rpow_nonneg hρ0.le (2 / 3 : ℝ)) hr]) (by norm_num)
    calc |deriv (fun u ↦ tricomiPropagator u r ρ) τ|
        ≤ C * (1 + ρ ^ (2 / 3 : ℝ) * τ) ^ (1 / 4 : ℝ) *
            (1 + ρ ^ (2 / 3 : ℝ) * r) ^ (-(1 / 4 : ℝ)) := hd τ r ρ hτ0 hr hρ0
      _ ≤ C * ((1 + T) ^ (1 / 4 : ℝ) * ρ ^ (1 / 6 : ℝ)) * 1 := by gcongr
      _ = C * (1 + T) ^ (1 / 4 : ℝ) * ρ ^ (1 / 6 : ℝ) := by ring
  calc |tricomiPropagator t r ρ - tricomiPropagator s r ρ|
      ≤ (C * (1 + T) ^ (1 / 4 : ℝ) * ρ ^ (1 / 6 : ℝ)) * (t - s) := hsub
    _ = C * (1 + T) ^ (1 / 4 : ℝ) * (t - s) * ρ ^ (1 / 6 : ℝ) := by ring

/-- Combined amplitude and Mean Value Theorem increment estimate in the oscillatory regime
$\rho^{-2/3} \le r \le s \le t$ ($\rho > 0$):
$|C(t, r, \rho) - C(s, r, \rho)| \le C r^{-1/4} \min\{\rho^{-1} s^{-1/4}, (t - s) t^{1/4}\}$. -/
theorem exists_abs_tricomiPropagator_sub_le_min :
    ∃ C > 0, ∀ s t r ρ : ℝ, 0 < ρ → ρ ^ (-(2 / 3 : ℝ)) ≤ r → r ≤ s → s ≤ t →
      |tricomiPropagator t r ρ - tricomiPropagator s r ρ| ≤
        C * r ^ (-(1 / 4 : ℝ)) *
          min (ρ⁻¹ * s ^ (-(1 / 4 : ℝ))) ((t - s) * t ^ (1 / 4 : ℝ)) := by
  obtain ⟨C₀, hC₀, hamp⟩ := exists_abs_tricomiPropagator_le_inv_mul_rpow
  obtain ⟨C₁, hC₁, hder⟩ := exists_abs_deriv_tricomiPropagator_left_le
  let C : ℝ := max (2 * C₀) (C₁ * (2 : ℝ) ^ (1 / 4 : ℝ))
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun s t r ρ hρ hρr hrs hst ↦ ?_⟩
  have hr_pos : 0 < r := (Real.rpow_pos_of_pos hρ _).trans_le hρr
  have hs_pos : 0 < s := hr_pos.trans_le hrs
  have ht_pos : 0 < t := hs_pos.trans_le hst
  rw [mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ?_ ?_
  · have hts_pow : t ^ (-(1 / 4 : ℝ)) ≤ s ^ (-(1 / 4 : ℝ)) :=
      rpow_le_rpow_of_nonpos_local hs_pos hst (by norm_num)
    have h_at_t : |tricomiPropagator t r ρ| ≤ C₀ * ρ⁻¹ * s ^ (-(1 / 4 : ℝ)) *
        r ^ (-(1 / 4 : ℝ)) := by
      calc |tricomiPropagator t r ρ|
          ≤ C₀ * ρ⁻¹ * (t * r) ^ (-(1 / 4 : ℝ)) := hamp t r ρ ht_pos hr_pos hρ
        _ = C₀ * ρ⁻¹ * t ^ (-(1 / 4 : ℝ)) * r ^ (-(1 / 4 : ℝ)) := by
            rw [Real.mul_rpow ht_pos.le hr_pos.le]; ring
        _ ≤ C₀ * ρ⁻¹ * s ^ (-(1 / 4 : ℝ)) * r ^ (-(1 / 4 : ℝ)) := by gcongr
    have h_at_s : |tricomiPropagator s r ρ| ≤ C₀ * ρ⁻¹ * s ^ (-(1 / 4 : ℝ)) *
        r ^ (-(1 / 4 : ℝ)) := by
      calc |tricomiPropagator s r ρ|
          ≤ C₀ * ρ⁻¹ * (s * r) ^ (-(1 / 4 : ℝ)) := hamp s r ρ hs_pos hr_pos hρ
        _ = C₀ * ρ⁻¹ * s ^ (-(1 / 4 : ℝ)) * r ^ (-(1 / 4 : ℝ)) := by
            rw [Real.mul_rpow hs_pos.le hr_pos.le]; ring
    have h2C : 2 * C₀ ≤ C := le_max_left _ _
    calc |tricomiPropagator t r ρ - tricomiPropagator s r ρ|
        ≤ |tricomiPropagator t r ρ| + |tricomiPropagator s r ρ| := abs_sub _ _
      _ ≤ 2 * C₀ * r ^ (-(1 / 4 : ℝ)) * (ρ⁻¹ * s ^ (-(1 / 4 : ℝ))) := by linarith [h_at_t, h_at_s]
      _ ≤ C * r ^ (-(1 / 4 : ℝ)) * (ρ⁻¹ * s ^ (-(1 / 4 : ℝ))) := by gcongr
  · have h1_ar : 1 ≤ ρ ^ (2 / 3 : ℝ) * r := by
      calc (1 : ℝ) = ρ ^ (2 / 3 : ℝ) * ρ ^ (-(2 / 3 : ℝ)) := by
              rw [← Real.rpow_add hρ, show (2 / 3 : ℝ) + -(2 / 3) = 0 by norm_num, Real.rpow_zero]
        _ ≤ ρ ^ (2 / 3 : ℝ) * r := mul_le_mul_of_nonneg_left hρr (Real.rpow_nonneg hρ.le _)
    have hmvt := abs_tricomiPropagator_sub_le_of_deriv_le (r := r) (ρ := ρ) hst fun τ hτ ↦ by
      have hrτ : r ≤ τ := hrs.trans hτ.1
      have hτ_pos : 0 < τ := hr_pos.trans_le hrτ
      have h1_aτ : 1 ≤ ρ ^ (2 / 3 : ℝ) * τ :=
        h1_ar.trans (mul_le_mul_of_nonneg_left hrτ (Real.rpow_nonneg hρ.le _))
      have harg_τ : 1 + ρ ^ (2 / 3 : ℝ) * τ ≤ 2 * ρ ^ (2 / 3 : ℝ) * t := by
        linarith [mul_le_mul_of_nonneg_left hτ.2 (Real.rpow_nonneg hρ.le (2 / 3 : ℝ))]
      have h_upper : (1 + ρ ^ (2 / 3 : ℝ) * τ) ^ (1 / 4 : ℝ) ≤
          (2 : ℝ) ^ (1 / 4 : ℝ) * ρ ^ (1 / 6 : ℝ) * t ^ (1 / 4 : ℝ) := by
        calc (1 + ρ ^ (2 / 3 : ℝ) * τ) ^ (1 / 4 : ℝ)
            ≤ (2 * ρ ^ (2 / 3 : ℝ) * t) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow (by positivity) harg_τ (by norm_num)
          _ = (2 : ℝ) ^ (1 / 4 : ℝ) * (ρ ^ (2 / 3 : ℝ)) ^ (1 / 4 : ℝ) * t ^ (1 / 4 : ℝ) := by
              rw [Real.mul_rpow (by positivity) ht_pos.le,
                Real.mul_rpow (by norm_num) (by positivity)]
          _ = (2 : ℝ) ^ (1 / 4 : ℝ) * ρ ^ (1 / 6 : ℝ) * t ^ (1 / 4 : ℝ) := by
              rw [← Real.rpow_mul hρ.le]; congr 2; norm_num
      have h_lower : (1 + ρ ^ (2 / 3 : ℝ) * r) ^ (-(1 / 4 : ℝ)) ≤
          ρ ^ (-(1 / 6 : ℝ)) * r ^ (-(1 / 4 : ℝ)) := by
        calc (1 + ρ ^ (2 / 3 : ℝ) * r) ^ (-(1 / 4 : ℝ))
            ≤ (ρ ^ (2 / 3 : ℝ) * r) ^ (-(1 / 4 : ℝ)) :=
              rpow_le_rpow_of_nonpos_local (by positivity) (by linarith) (by norm_num)
          _ = (ρ ^ (2 / 3 : ℝ)) ^ (-(1 / 4 : ℝ)) * r ^ (-(1 / 4 : ℝ)) :=
              Real.mul_rpow (by positivity) hr_pos.le
          _ = ρ ^ (-(1 / 6 : ℝ)) * r ^ (-(1 / 4 : ℝ)) := by
              rw [← Real.rpow_mul hρ.le]; congr 2; norm_num
      have hcancel : ρ ^ (1 / 6 : ℝ) * ρ ^ (-(1 / 6 : ℝ)) = 1 := by
        rw [← Real.rpow_add hρ, show (1 / 6 : ℝ) + -(1 / 6) = 0 by norm_num, Real.rpow_zero]
      calc |deriv (fun u ↦ tricomiPropagator u r ρ) τ|
          ≤ C₁ * (1 + ρ ^ (2 / 3 : ℝ) * τ) ^ (1 / 4 : ℝ) *
              (1 + ρ ^ (2 / 3 : ℝ) * r) ^ (-(1 / 4 : ℝ)) := hder τ r ρ hτ_pos.le hr_pos.le hρ
        _ ≤ C₁ * ((2 : ℝ) ^ (1 / 4 : ℝ) * ρ ^ (1 / 6 : ℝ) * t ^ (1 / 4 : ℝ)) *
              (ρ ^ (-(1 / 6 : ℝ)) * r ^ (-(1 / 4 : ℝ))) := by gcongr
        _ = C₁ * (2 : ℝ) ^ (1 / 4 : ℝ) * (ρ ^ (1 / 6 : ℝ) * ρ ^ (-(1 / 6 : ℝ))) *
              t ^ (1 / 4 : ℝ) * r ^ (-(1 / 4 : ℝ)) := by ring
        _ = C₁ * (2 : ℝ) ^ (1 / 4 : ℝ) * t ^ (1 / 4 : ℝ) * r ^ (-(1 / 4 : ℝ)) := by
              rw [hcancel]; ring
    have hC1 : C₁ * (2 : ℝ) ^ (1 / 4 : ℝ) ≤ C := le_max_right _ _
    have hts0 : 0 ≤ t - s := sub_nonneg.mpr hst
    calc |tricomiPropagator t r ρ - tricomiPropagator s r ρ|
        ≤ (C₁ * (2 : ℝ) ^ (1 / 4 : ℝ) * t ^ (1 / 4 : ℝ) * r ^ (-(1 / 4 : ℝ))) * (t - s) := hmvt
      _ = (C₁ * (2 : ℝ) ^ (1 / 4 : ℝ)) * r ^ (-(1 / 4 : ℝ)) * ((t - s) * t ^ (1 / 4 : ℝ)) := by
            ring
      _ ≤ C * r ^ (-(1 / 4 : ℝ)) * ((t - s) * t ^ (1 / 4 : ℝ)) := by gcongr

/-! ### 3. Integrability and linear horizon bounds for `I₁` and `I₂` -/

private lemma continuousOn_temporalDiffKernel (s t : ℝ) :
    ContinuousOn
      (fun ρ : ℝ ↦ ∫ r in (0 : ℝ)..s, (tricomiPropagator t r ρ - tricomiPropagator s r ρ) ^ 2)
      (Ici 0) := by
  let g : ℝ → ℝ → ℝ := fun ρ r ↦ (tricomiPropagator t r |ρ| - tricomiPropagator s r |ρ|) ^ 2
  have hg : Continuous g.uncurry := by
    have hc1 : Continuous (fun p : ℝ × ℝ ↦ tricomiPropagator t p.2 |p.1|) :=
      continuous_tricomiPropagator_uncurry.comp
        (continuous_const.prodMk (continuous_snd.prodMk continuous_fst))
    have hc2 : Continuous (fun p : ℝ × ℝ ↦ tricomiPropagator s p.2 |p.1|) :=
      continuous_tricomiPropagator_uncurry.comp
        (continuous_const.prodMk (continuous_snd.prodMk continuous_fst))
    exact (hc1.sub hc2).pow 2
  have hcont : Continuous (fun ρ : ℝ ↦ ∫ r in (0 : ℝ)..s, g ρ r) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg 0 s
  refine hcont.continuousOn.congr fun ρ (hρ : 0 ≤ ρ) ↦ ?_
  simp only [g, abs_of_nonneg hρ]

private lemma continuousOn_temporalTailKernel (s t : ℝ) :
    ContinuousOn
      (fun ρ : ℝ ↦ ∫ r in s..t, (tricomiPropagator t r ρ) ^ 2)
      (Ici 0) := by
  let g : ℝ → ℝ → ℝ := fun ρ r ↦ (tricomiPropagator t r |ρ|) ^ 2
  have hg : Continuous g.uncurry :=
    (continuous_tricomiPropagator_uncurry.comp
      (continuous_const.prodMk (continuous_snd.prodMk continuous_fst))).pow 2
  have hcont : Continuous (fun ρ : ℝ ↦ ∫ r in s..t, g ρ r) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg s t
  refine hcont.continuousOn.congr fun ρ (hρ : 0 ≤ ρ) ↦ ?_
  simp only [g, abs_of_nonneg hρ]

private lemma intervalIntegral_sq_nonneg {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    0 ≤ ∫ r in a..b, (f r) ^ 2 :=
  intervalIntegral.integral_nonneg hab fun r _ ↦ sq_nonneg (f r)

private lemma intervalIntegral_le_of_le_const {a b M : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : Continuous f) (hM : ∀ r ∈ Icc a b, f r ≤ M) :
    ∫ r in a..b, f r ≤ (b - a) * M := by
  calc ∫ r in a..b, f r
      ≤ ∫ _ in a..b, M :=
        intervalIntegral.integral_mono_on hab (hf.intervalIntegrable a b) intervalIntegrable_const
          hM
    _ = (b - a) * M := by simp

private lemma integral_large_r_diff_le {s t ρ C : ℝ} (hs : 0 < s) (hst : s ≤ t) (hρ : 0 < ρ)
    (hbd : ∀ r : ℝ, ρ ^ (-(2 / 3 : ℝ)) ≤ r → r ≤ s →
      |tricomiPropagator t r ρ - tricomiPropagator s r ρ| ≤
        C * r ^ (-(1 / 4 : ℝ)) *
          min (ρ⁻¹ * s ^ (-(1 / 4 : ℝ))) ((t - s) * t ^ (1 / 4 : ℝ))) :
    ∫ r in min s (ρ ^ (-(2 / 3 : ℝ)))..s,
        (tricomiPropagator t r ρ - tricomiPropagator s r ρ) ^ 2 ≤
      2 * C ^ 2 * Real.sqrt s *
        min (s ^ (-(1 / 2 : ℝ)) * ρ ^ (-2 : ℝ)) ((t - s) ^ 2 * t ^ (1 / 2 : ℝ)) := by
  have ht_pos : 0 < t := hs.trans_le hst
  have hts0 : 0 ≤ t - s := sub_nonneg.mpr hst
  set m : ℝ := min s (ρ ^ (-(2 / 3 : ℝ)))
  set K : ℝ := C ^ 2 * min (s ^ (-(1 / 2 : ℝ)) * ρ ^ (-2 : ℝ)) ((t - s) ^ 2 * t ^ (1 / 2 : ℝ))
  have hK_nonneg : 0 ≤ K :=
    mul_nonneg (sq_nonneg C) (le_min (by positivity) (by positivity))
  rcases le_or_gt s (ρ ^ (-(2 / 3 : ℝ))) with hs_le | h_lt_s
  · have hm : m = s := min_eq_left hs_le
    rw [hm, intervalIntegral.integral_same]
    exact mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg s))
      (le_min (by positivity) (by positivity))
  · have hm : m = ρ ^ (-(2 / 3 : ℝ)) := min_eq_right h_lt_s.le
    have hm_pos : 0 < m := by rw [hm]; exact Real.rpow_pos_of_pos hρ _
    have hms : m ≤ s := min_le_left _ _
    have hf_cont :
        Continuous (fun r : ℝ ↦ (tricomiPropagator t r ρ - tricomiPropagator s r ρ) ^ 2) :=
      (((contDiff_tricomiPropagator ρ).continuous.comp
          (continuous_const.prodMk continuous_id)).sub
        ((contDiff_tricomiPropagator ρ).continuous.comp
          (continuous_const.prodMk continuous_id))).pow 2
    have hpt : ∀ r ∈ Icc m s,
        (tricomiPropagator t r ρ - tricomiPropagator s r ρ) ^ 2 ≤ K * r ^ (-(1 / 2 : ℝ)) := by
      intro r hr
      have hr_pos : 0 < r := hm_pos.trans_le hr.1
      have hρr : ρ ^ (-(2 / 3 : ℝ)) ≤ r := hm ▸ hr.1
      have habs := hbd r hρr hr.2
      have hsq : (tricomiPropagator t r ρ - tricomiPropagator s r ρ) ^ 2 ≤
          (C * r ^ (-(1 / 4 : ℝ)) *
            min (ρ⁻¹ * s ^ (-(1 / 4 : ℝ))) ((t - s) * t ^ (1 / 4 : ℝ))) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hr_sq : (r ^ (-(1 / 4 : ℝ))) ^ 2 = r ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hr_pos.le]; congr 1; norm_num
      have hs_sq : (s ^ (-(1 / 4 : ℝ))) ^ 2 = s ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hs.le]; congr 1; norm_num
      have ht_sq : (t ^ (1 / 4 : ℝ)) ^ 2 = t ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht_pos.le]; congr 1; norm_num
      have hρ_sq : (ρ⁻¹) ^ 2 = ρ ^ (-2 : ℝ) := by
        rw [inv_pow, rpow_neg_two_eq_inv_sq hρ]
      have hmin_sq : (min (ρ⁻¹ * s ^ (-(1 / 4 : ℝ))) ((t - s) * t ^ (1 / 4 : ℝ))) ^ 2 =
          min (s ^ (-(1 / 2 : ℝ)) * ρ ^ (-2 : ℝ)) ((t - s) ^ 2 * t ^ (1 / 2 : ℝ)) := by
        rw [min_sq_of_nonneg (by positivity) (by positivity), mul_pow, mul_pow,
          hρ_sq, hs_sq, ht_sq, mul_comm (ρ ^ (-2 : ℝ))]
      calc (tricomiPropagator t r ρ - tricomiPropagator s r ρ) ^ 2
          ≤ C ^ 2 * (r ^ (-(1 / 4 : ℝ))) ^ 2 *
              (min (ρ⁻¹ * s ^ (-(1 / 4 : ℝ))) ((t - s) * t ^ (1 / 4 : ℝ))) ^ 2 := by
              nlinarith [hsq]
        _ = K * r ^ (-(1 / 2 : ℝ)) := by dsimp [K]; rw [hr_sq, hmin_sq]; ring
    have hint_rhs : IntervalIntegrable (fun r : ℝ ↦ K * r ^ (-(1 / 2 : ℝ))) volume m s :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))).const_mul K
    have hrpow_int : ∫ r in m..s, r ^ (-(1 / 2 : ℝ)) ≤ 2 * Real.sqrt s := by
      rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2))),
        show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      linarith [Real.sqrt_nonneg m]
    calc ∫ r in m..s, (tricomiPropagator t r ρ - tricomiPropagator s r ρ) ^ 2
        ≤ ∫ r in m..s, K * r ^ (-(1 / 2 : ℝ)) :=
          intervalIntegral.integral_mono_on hms (hf_cont.intervalIntegrable m s) hint_rhs hpt
      _ = K * ∫ r in m..s, r ^ (-(1 / 2 : ℝ)) := intervalIntegral.integral_const_mul _ _
      _ ≤ K * (2 * Real.sqrt s) := mul_le_mul_of_nonneg_left hrpow_int hK_nonneg
      _ = 2 * C ^ 2 * Real.sqrt s *
            min (s ^ (-(1 / 2 : ℝ)) * ρ ^ (-2 : ℝ)) ((t - s) ^ 2 * t ^ (1 / 2 : ℝ)) := by
          dsimp [K]; ring

private theorem integrableOn_and_integral_temporalDiffKernel_le_core (T : ℝ) (hT : 0 ≤ T) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      IntegrableOn
          (fun ρ : ℝ ↦ ∫ r in (0 : ℝ)..s, (tricomiPropagator t r ρ - tricomiPropagator s r ρ) ^ 2)
          (Ioi 0) ∧
        (∫ ρ in Ioi (0 : ℝ),
          ∫ r in (0 : ℝ)..s, (tricomiPropagator t r ρ - tricomiPropagator s r ρ) ^ 2) ≤
          C₁ * (t - s) := by
  obtain ⟨C_sub0, hC_sub0, hsub_neg23⟩ := exists_abs_tricomiPropagator_sub_le_rpow_neg_two_thirds
  obtain ⟨C_low, hC_low, hsub_low⟩ := exists_abs_tricomiPropagator_sub_le_of_rho_le_one T hT
  obtain ⟨C_high, hC_high, hsub_high⟩ := exists_abs_tricomiPropagator_sub_le_rpow_one_sixth T hT
  obtain ⟨C_lr, hC_lr, hsub_lr⟩ := exists_abs_tricomiPropagator_sub_le_min
  let K_T : ℝ := max C_sub0 C_high
  have hKT_pos : 0 < K_T := lt_of_lt_of_le hC_sub0 (le_max_left _ _)
  let C₁ : ℝ := C_low ^ 2 * T ^ 2 + (5 / 2 : ℝ) * K_T ^ 2 * T ^ (1 / 5 : ℝ) +
    4 * C_lr ^ 2 * T ^ (1 / 2 : ℝ)
  have hC₁_nonneg : 0 ≤ C₁ := by positivity
  refine ⟨C₁, hC₁_nonneg, fun s t hs hst htT ↦ ?_⟩
  let F : ℝ → ℝ := fun ρ ↦
    ∫ r in (0 : ℝ)..s, (tricomiPropagator t r ρ - tricomiPropagator s r ρ) ^ 2
  have hF_cont : ContinuousOn F (Ici 0) := continuousOn_temporalDiffKernel s t
  have hF_nonneg : ∀ ρ : ℝ, 0 ≤ F ρ := fun ρ ↦ intervalIntegral_sq_nonneg hs _
  let δ : ℝ := t - s
  have hδ_nonneg : 0 ≤ δ := sub_nonneg.mpr hst
  have hsT : s ≤ T := hst.trans htT
  have hδT : δ ≤ T := by linarith
  rcases hs.eq_or_lt with rfl | hs_pos
  · have hF0 : ∀ ρ : ℝ, F ρ = 0 := fun ρ ↦ by simp [F]
    refine ⟨integrableOn_zero.congr_fun (fun ρ _ ↦ (hF0 ρ).symm) measurableSet_Ioi, ?_⟩
    rw [(setIntegral_congr_fun measurableSet_Ioi fun ρ _ ↦ hF0 ρ).trans (integral_zero _ _)]
    exact mul_nonneg hC₁_nonneg hδ_nonneg
  -- Split `Ioi 0 = Ioc 0 1 ∪ Ioi 1`.
  have hf_cont_r (ρ : ℝ) :
      Continuous (fun r : ℝ ↦ (tricomiPropagator t r ρ - tricomiPropagator s r ρ) ^ 2) :=
    (((contDiff_tricomiPropagator ρ).continuous.comp
        (continuous_const.prodMk continuous_id)).sub
      ((contDiff_tricomiPropagator ρ).continuous.comp
        (continuous_const.prodMk continuous_id))).pow 2
  -- Region 1: `ρ ∈ Ioc 0 1`
  obtain ⟨hF1_int, hF1_le⟩ := integrableOn_and_setIntegral_le measurableSet_Ioc
    ((hF_cont.mono (Ioc_subset_Ioi_self.trans Ioi_subset_Ici_self)).aestronglyMeasurable
      measurableSet_Ioc)
    (integrableOn_const (C := s * (C_low * δ) ^ 2) (hs := measure_Ioc_lt_top.ne))
    (fun ρ _ ↦ hF_nonneg ρ)
    (fun ρ hρ ↦ by
      have hle := intervalIntegral_le_of_le_const hs (hf_cont_r ρ) fun r hr ↦ by
        have habs := hsub_low s t r ρ hs_pos.le hst htT hr.1 hρ.1 hρ.2
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      simpa [F, δ] using hle)
  have h_reg1 : ∫ ρ in Ioc 0 1, F ρ ≤ C_low ^ 2 * T ^ 2 * δ := by
    rw [setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one, sub_zero, smul_eq_mul,
      one_mul] at hF1_le
    have hsδ : s * δ ≤ T ^ 2 := by nlinarith [hs_pos.le, hsT, hδ_nonneg, hδT]
    calc ∫ ρ in Ioc 0 1, F ρ
        ≤ C_low ^ 2 * (s * δ) * δ := by linarith [hF1_le]
      _ ≤ C_low ^ 2 * T ^ 2 * δ := by gcongr
  -- Region 2: `ρ ∈ Ioi 1`
  let G₁ : ℝ → ℝ := fun ρ ↦ K_T ^ 2 * min (ρ ^ (-2 : ℝ)) (δ ^ 2 * ρ ^ (-(1 / 3 : ℝ)))
  let G₂ : ℝ → ℝ := fun ρ ↦
    2 * C_lr ^ 2 * Real.sqrt s *
      min (s ^ (-(1 / 2 : ℝ)) * ρ ^ (-2 : ℝ)) (δ ^ 2 * t ^ (1 / 2 : ℝ))
  obtain ⟨hmin1_int, hmin1_le⟩ :=
    integrableOn_and_integral_Ioi_min_inv_sq_rpow_neg_third hδ_nonneg
  have hG1_int_Ioi0 : IntegrableOn G₁ (Ioi 0) := hmin1_int.const_mul (K_T ^ 2)
  have ht_pos : 0 < t := hs_pos.trans_le hst
  have hG2_int_Ioi0 : IntegrableOn G₂ (Ioi 0) :=
    (integrableOn_Ioi_min_inv_sq (Real.rpow_nonneg hs_pos.le _)
      (mul_nonneg (sq_nonneg δ) (Real.rpow_nonneg ht_pos.le _))).const_mul
      (2 * C_lr ^ 2 * Real.sqrt s)
  have hG_int : IntegrableOn (fun ρ ↦ G₁ ρ + G₂ ρ) (Ioi 1) :=
    (hG1_int_Ioi0.mono_set (Ioi_subset_Ioi zero_le_one)).add
      (hG2_int_Ioi0.mono_set (Ioi_subset_Ioi zero_le_one))
  have hF_le_G : ∀ ρ ∈ Ioi (1 : ℝ), F ρ ≤ G₁ ρ + G₂ ρ := by
    intro ρ (hρ1 : 1 < ρ)
    have hρ0 : 0 < ρ := zero_lt_one.trans hρ1
    set m : ℝ := min s (ρ ^ (-(2 / 3 : ℝ)))
    have hm0 : 0 ≤ m := le_min hs_pos.le (Real.rpow_nonneg hρ0.le _)
    have hsplit : F ρ =
        (∫ r in (0 : ℝ)..m, (tricomiPropagator t r ρ - tricomiPropagator s r ρ) ^ 2) +
          ∫ r in m..s, (tricomiPropagator t r ρ - tricomiPropagator s r ρ) ^ 2 :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((hf_cont_r ρ).intervalIntegrable 0 m) ((hf_cont_r ρ).intervalIntegrable m s)).symm
    have hpart1 : ∫ r in (0 : ℝ)..m,
        (tricomiPropagator t r ρ - tricomiPropagator s r ρ) ^ 2 ≤ G₁ ρ := by
      have hpt : ∀ r ∈ Icc 0 m,
          (tricomiPropagator t r ρ - tricomiPropagator s r ρ) ^ 2 ≤
            K_T ^ 2 * min (ρ ^ (-(4 / 3 : ℝ))) (δ ^ 2 * ρ ^ (1 / 3 : ℝ)) := by
        intro r hr
        have hb1 : |tricomiPropagator t r ρ - tricomiPropagator s r ρ| ≤
            K_T * ρ ^ (-(2 / 3 : ℝ)) :=
          (hsub_neg23 t s r ρ ht_pos.le hs_pos.le hr.1 hρ0).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hρ0.le _))
        have hb2 : |tricomiPropagator t r ρ - tricomiPropagator s r ρ| ≤
            K_T * (δ * ρ ^ (1 / 6 : ℝ)) := by
          calc |tricomiPropagator t r ρ - tricomiPropagator s r ρ|
              ≤ C_high * δ * ρ ^ (1 / 6 : ℝ) :=
                hsub_high s t r ρ hs_pos.le hst htT hr.1 hρ1.le
            _ = C_high * (δ * ρ ^ (1 / 6 : ℝ)) := by ring
            _ ≤ K_T * (δ * ρ ^ (1 / 6 : ℝ)) :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        have hmin_le : |tricomiPropagator t r ρ - tricomiPropagator s r ρ| ≤
            K_T * min (ρ ^ (-(2 / 3 : ℝ))) (δ * ρ ^ (1 / 6 : ℝ)) := by
          rw [mul_min_of_nonneg _ _ hKT_pos.le]
          exact le_min hb1 hb2
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hmin_le 2
        rw [sq_abs, mul_pow, min_sq_of_nonneg (by positivity) (by positivity), mul_pow,
          ← Real.rpow_natCast (ρ ^ (-(2 / 3 : ℝ))) 2, ← Real.rpow_mul hρ0.le,
          ← Real.rpow_natCast (ρ ^ (1 / 6 : ℝ)) 2, ← Real.rpow_mul hρ0.le,
          show -(2 / 3 : ℝ) * (2 : ℕ) = -(4 / 3) by norm_num,
          show (1 / 6 : ℝ) * (2 : ℕ) = 1 / 3 by norm_num] at hsq
        exact hsq
      have hint_le := intervalIntegral_le_of_le_const hm0 (hf_cont_r ρ) hpt
      rw [sub_zero] at hint_le
      have hm_le : m ≤ ρ ^ (-(2 / 3 : ℝ)) := min_le_right _ _
      have hp1 : ρ ^ (-(2 / 3 : ℝ)) * ρ ^ (-(4 / 3 : ℝ)) = ρ ^ (-2 : ℝ) := by
        rw [← Real.rpow_add hρ0]; congr 1; norm_num
      have hp2 : ρ ^ (-(2 / 3 : ℝ)) * (δ ^ 2 * ρ ^ (1 / 3 : ℝ)) =
          δ ^ 2 * ρ ^ (-(1 / 3 : ℝ)) := by
        calc ρ ^ (-(2 / 3 : ℝ)) * (δ ^ 2 * ρ ^ (1 / 3 : ℝ))
            = δ ^ 2 * (ρ ^ (-(2 / 3 : ℝ)) * ρ ^ (1 / 3 : ℝ)) := by ring
          _ = δ ^ 2 * ρ ^ (-(2 / 3 : ℝ) + 1 / 3) := by rw [← Real.rpow_add hρ0]
          _ = δ ^ 2 * ρ ^ (-(1 / 3 : ℝ)) := by norm_num
      calc ∫ r in (0 : ℝ)..m, (tricomiPropagator t r ρ - tricomiPropagator s r ρ) ^ 2
          ≤ m * (K_T ^ 2 * min (ρ ^ (-(4 / 3 : ℝ))) (δ ^ 2 * ρ ^ (1 / 3 : ℝ))) := hint_le
        _ ≤ ρ ^ (-(2 / 3 : ℝ)) *
              (K_T ^ 2 * min (ρ ^ (-(4 / 3 : ℝ))) (δ ^ 2 * ρ ^ (1 / 3 : ℝ))) :=
            mul_le_mul_of_nonneg_right hm_le
              (mul_nonneg (sq_nonneg _) (le_min (by positivity) (by positivity)))
        _ = K_T ^ 2 * (ρ ^ (-(2 / 3 : ℝ)) *
              min (ρ ^ (-(4 / 3 : ℝ))) (δ ^ 2 * ρ ^ (1 / 3 : ℝ))) := by ring
        _ = G₁ ρ := by
              dsimp [G₁]
              rw [mul_min_of_nonneg _ _ (Real.rpow_nonneg hρ0.le _), hp1, hp2]
    have hpart2 : ∫ r in m..s,
        (tricomiPropagator t r ρ - tricomiPropagator s r ρ) ^ 2 ≤ G₂ ρ :=
      integral_large_r_diff_le hs_pos hst hρ0 fun r hρr hrs ↦
        hsub_lr s t r ρ hρ0 hρr hrs hst
    rw [hsplit]
    exact add_le_add hpart1 hpart2
  obtain ⟨hF2_int, hF2_le⟩ := integrableOn_and_setIntegral_le measurableSet_Ioi
    ((hF_cont.mono ((Ioi_subset_Ioi zero_le_one).trans Ioi_subset_Ici_self)).aestronglyMeasurable
      measurableSet_Ioi)
    hG_int (fun ρ _ ↦ hF_nonneg ρ) hF_le_G
  have hF_int : IntegrableOn F (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
    exact hF1_int.union hF2_int
  refine ⟨hF_int, ?_⟩
  -- Bound `∫_{Ioi 1} G₁` and `∫_{Ioi 1} G₂` via `Ioi 1 ⊆ Ioi 0`.
  have hG1_bound : ∫ ρ in Ioi (1 : ℝ), G₁ ρ ≤
      (5 / 2 : ℝ) * K_T ^ 2 * T ^ (1 / 5 : ℝ) * δ := by
    have hsub1 : ∫ ρ in Ioi (1 : ℝ), G₁ ρ ≤ ∫ ρ in Ioi (0 : ℝ), G₁ ρ :=
      setIntegral_le_of_subset measurableSet_Ioi measurableSet_Ioi (Ioi_subset_Ioi zero_le_one)
        hG1_int_Ioi0 fun ρ hρ ↦ mul_nonneg (sq_nonneg _)
          (le_min (Real.rpow_nonneg hρ.le _)
            (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hρ.le _)))
    have hδ65 : δ ^ (6 / 5 : ℝ) ≤ T ^ (1 / 5 : ℝ) * δ := by
      rcases hδ_nonneg.eq_or_lt with hδ0 | hδ_pos
      · rw [← hδ0, Real.zero_rpow (by norm_num), mul_zero]
      · calc δ ^ (6 / 5 : ℝ)
            = δ ^ (1 / 5 : ℝ) * δ ^ (1 : ℝ) := by
                rw [← Real.rpow_add hδ_pos]; congr 1; norm_num
          _ = δ ^ (1 / 5 : ℝ) * δ := by rw [Real.rpow_one]
          _ ≤ T ^ (1 / 5 : ℝ) * δ :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hδ_pos.le hδT (by norm_num))
                hδ_nonneg
    calc ∫ ρ in Ioi (1 : ℝ), G₁ ρ
        ≤ ∫ ρ in Ioi (0 : ℝ), G₁ ρ := hsub1
      _ = K_T ^ 2 * ∫ ρ in Ioi (0 : ℝ),
            min (ρ ^ (-2 : ℝ)) (δ ^ 2 * ρ ^ (-(1 / 3 : ℝ))) :=
          MeasureTheory.integral_const_mul _ _
      _ ≤ K_T ^ 2 * ((5 / 2 : ℝ) * δ ^ (6 / 5 : ℝ)) :=
          mul_le_mul_of_nonneg_left hmin1_le (sq_nonneg _)
      _ = (5 / 2 : ℝ) * K_T ^ 2 * δ ^ (6 / 5 : ℝ) := by ring
      _ ≤ (5 / 2 : ℝ) * K_T ^ 2 * (T ^ (1 / 5 : ℝ) * δ) :=
          mul_le_mul_of_nonneg_left hδ65 (by positivity)
      _ = (5 / 2 : ℝ) * K_T ^ 2 * T ^ (1 / 5 : ℝ) * δ := by ring
  have hG2_bound : ∫ ρ in Ioi (1 : ℝ), G₂ ρ ≤ 4 * C_lr ^ 2 * T ^ (1 / 2 : ℝ) * δ := by
    have hsub2 : ∫ ρ in Ioi (1 : ℝ), G₂ ρ ≤ ∫ ρ in Ioi (0 : ℝ), G₂ ρ :=
      setIntegral_le_of_subset measurableSet_Ioi measurableSet_Ioi (Ioi_subset_Ioi zero_le_one)
        hG2_int_Ioi0 fun ρ hρ ↦ mul_nonneg (by positivity)
          (le_min (mul_nonneg (Real.rpow_nonneg hs_pos.le _) (Real.rpow_nonneg hρ.le _))
            (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg ht_pos.le _)))
    have hmin2 := integral_Ioi_min_inv_sq_le_of_nonneg
      (Real.rpow_nonneg hs_pos.le (-(1 / 2 : ℝ)))
      (mul_nonneg (sq_nonneg δ) (Real.rpow_nonneg ht_pos.le (1 / 2 : ℝ)))
    have hsqrt_alg :
        Real.sqrt s * Real.sqrt (s ^ (-(1 / 2 : ℝ)) * (δ ^ 2 * t ^ (1 / 2 : ℝ))) ≤
          T ^ (1 / 2 : ℝ) * δ := by
      have hsq_prod :
          Real.sqrt s * Real.sqrt (s ^ (-(1 / 2 : ℝ)) * (δ ^ 2 * t ^ (1 / 2 : ℝ))) =
            s ^ (1 / 4 : ℝ) * t ^ (1 / 4 : ℝ) * δ := by
        rw [Real.sqrt_mul (Real.rpow_nonneg hs_pos.le _), Real.sqrt_mul (sq_nonneg δ),
          Real.sqrt_sq hδ_nonneg, Real.sqrt_eq_rpow s,
          Real.sqrt_eq_rpow (s ^ (-(1 / 2 : ℝ))), Real.sqrt_eq_rpow (t ^ (1 / 2 : ℝ)),
          ← Real.rpow_mul hs_pos.le, ← Real.rpow_mul ht_pos.le,
          show -(1 / 2 : ℝ) * (1 / 2) = -(1 / 4) by norm_num,
          show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num]
        calc s ^ (1 / 2 : ℝ) * (s ^ (-(1 / 4 : ℝ)) * (δ * t ^ (1 / 4 : ℝ)))
            = (s ^ (1 / 2 : ℝ) * s ^ (-(1 / 4 : ℝ))) * t ^ (1 / 4 : ℝ) * δ := by ring
          _ = s ^ (1 / 4 : ℝ) * t ^ (1 / 4 : ℝ) * δ := by
                rw [← Real.rpow_add hs_pos]; congr 2; norm_num
      have hst_pow : s ^ (1 / 4 : ℝ) * t ^ (1 / 4 : ℝ) ≤ T ^ (1 / 2 : ℝ) := by
        calc s ^ (1 / 4 : ℝ) * t ^ (1 / 4 : ℝ)
            ≤ T ^ (1 / 4 : ℝ) * T ^ (1 / 4 : ℝ) :=
              mul_le_mul (Real.rpow_le_rpow hs_pos.le hsT (by norm_num))
                (Real.rpow_le_rpow ht_pos.le htT (by norm_num)) (by positivity) (by positivity)
          _ = T ^ (1 / 2 : ℝ) := by
              rcases hT.eq_or_lt with rfl | hT_pos
              · simp
              · rw [← Real.rpow_add hT_pos]; congr 1; norm_num
      rw [hsq_prod]
      exact mul_le_mul_of_nonneg_right hst_pow hδ_nonneg
    calc ∫ ρ in Ioi (1 : ℝ), G₂ ρ
        ≤ ∫ ρ in Ioi (0 : ℝ), G₂ ρ := hsub2
      _ = 2 * C_lr ^ 2 * Real.sqrt s *
            ∫ ρ in Ioi (0 : ℝ),
              min (s ^ (-(1 / 2 : ℝ)) * ρ ^ (-2 : ℝ)) (δ ^ 2 * t ^ (1 / 2 : ℝ)) :=
          MeasureTheory.integral_const_mul _ _
      _ ≤ 2 * C_lr ^ 2 * Real.sqrt s *
            (2 * Real.sqrt (s ^ (-(1 / 2 : ℝ)) * (δ ^ 2 * t ^ (1 / 2 : ℝ)))) :=
          mul_le_mul_of_nonneg_left hmin2 (by positivity)
      _ = 4 * C_lr ^ 2 *
            (Real.sqrt s * Real.sqrt (s ^ (-(1 / 2 : ℝ)) * (δ ^ 2 * t ^ (1 / 2 : ℝ)))) := by
          ring
      _ ≤ 4 * C_lr ^ 2 * (T ^ (1 / 2 : ℝ) * δ) :=
          mul_le_mul_of_nonneg_left hsqrt_alg (by positivity)
      _ = 4 * C_lr ^ 2 * T ^ (1 / 2 : ℝ) * δ := by ring
  have h_reg2 : ∫ ρ in Ioi (1 : ℝ), F ρ ≤
      ((5 / 2 : ℝ) * K_T ^ 2 * T ^ (1 / 5 : ℝ) + 4 * C_lr ^ 2 * T ^ (1 / 2 : ℝ)) * δ := by
    rw [MeasureTheory.integral_add (hG1_int_Ioi0.mono_set (Ioi_subset_Ioi zero_le_one))
      (hG2_int_Ioi0.mono_set (Ioi_subset_Ioi zero_le_one))] at hF2_le
    linarith [hF2_le, hG1_bound, hG2_bound]
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hF1_int hF2_int]
  dsimp [C₁, δ] at h_reg1 h_reg2 ⊢
  linarith [h_reg1, h_reg2]

private theorem integrableOn_and_integral_temporalTailKernel_le_core (T : ℝ) (hT : 0 ≤ T) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      IntegrableOn
          (fun ρ : ℝ ↦ ∫ r in s..t, (tricomiPropagator t r ρ) ^ 2)
          (Ioi 0) ∧
        (∫ ρ in Ioi (0 : ℝ), ∫ r in s..t, (tricomiPropagator t r ρ) ^ 2) ≤
          C₂ * (t - s) := by
  obtain ⟨M₀, hM₀, hsmall⟩ := exists_abs_tricomiPropagator_le_of_le_rpow_neg_three_halves
  obtain ⟨C₀, hC₀, hamp⟩ := exists_abs_tricomiPropagator_le_inv_mul_rpow
  let C₂ : ℝ := (M₀ ^ 2 + 2 * C₀ ^ 2) * T ^ (1 / 2 : ℝ)
  have hC₂_nonneg : 0 ≤ C₂ := by positivity
  refine ⟨C₂, hC₂_nonneg, fun s t hs hst htT ↦ ?_⟩
  let F : ℝ → ℝ := fun ρ ↦ ∫ r in s..t, (tricomiPropagator t r ρ) ^ 2
  have hF_cont : ContinuousOn F (Ici 0) := continuousOn_temporalTailKernel s t
  have hF_nonneg : ∀ ρ : ℝ, 0 ≤ F ρ := fun ρ ↦ intervalIntegral_sq_nonneg hst _
  let δ : ℝ := t - s
  have hδ_nonneg : 0 ≤ δ := sub_nonneg.mpr hst
  rcases hst.eq_or_lt with rfl | hst_lt
  · have hF0 : ∀ ρ : ℝ, F ρ = 0 := fun ρ ↦ by simp [F]
    refine ⟨integrableOn_zero.congr_fun (fun ρ _ ↦ (hF0 ρ).symm) measurableSet_Ioi, ?_⟩
    rw [(setIntegral_congr_fun measurableSet_Ioi fun ρ _ ↦ hF0 ρ).trans (integral_zero _ _)]
    simp
  have ht_pos : 0 < t := hs.trans_lt hst_lt
  have hδ_le_t : δ ≤ t := by dsimp [δ]; linarith
  let ρ_t : ℝ := t ^ (-(3 / 2 : ℝ))
  have hρ_t_pos : 0 < ρ_t := Real.rpow_pos_of_pos ht_pos _
  have hf_cont_r (ρ : ℝ) : Continuous (fun r : ℝ ↦ (tricomiPropagator t r ρ) ^ 2) :=
    ((contDiff_tricomiPropagator ρ).continuous.comp
      (continuous_const.prodMk continuous_id)).pow 2
  -- Region 1: `0 < ρ ≤ ρ_t`
  obtain ⟨hF1_int, hF1_le⟩ := integrableOn_and_setIntegral_le measurableSet_Ioc
    ((hF_cont.mono (Ioc_subset_Ioi_self.trans Ioi_subset_Ici_self)).aestronglyMeasurable
      measurableSet_Ioc)
    (integrableOn_const (C := δ * (M₀ * δ) ^ 2) (hs := measure_Ioc_lt_top.ne))
    (fun ρ _ ↦ hF_nonneg ρ)
    (fun ρ hρ ↦ by
      have hpt : ∀ r ∈ Icc s t, (tricomiPropagator t r ρ) ^ 2 ≤ (M₀ * δ) ^ 2 := fun r hr ↦ by
        have habs : |tricomiPropagator t r ρ| ≤ M₀ * δ := by
          calc |tricomiPropagator t r ρ|
              ≤ M₀ * (t - r) := hsmall t r ρ ht_pos hρ.1 hρ.2 (hs.trans hr.1) hr.2
            _ ≤ M₀ * δ := mul_le_mul_of_nonneg_left (by dsimp [δ]; linarith [hr.1]) hM₀.le
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      simpa [δ] using intervalIntegral_le_of_le_const hst (hf_cont_r ρ) hpt)
  have h_reg1 : ∫ ρ in Ioc 0 ρ_t, F ρ ≤ M₀ ^ 2 * T ^ (1 / 2 : ℝ) * δ := by
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hρ_t_pos.le, sub_zero, smul_eq_mul] at hF1_le
    have hδ2 : δ ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hδ_nonneg hδ_le_t 2
    have hpow_t : ρ_t * t ^ 2 = t ^ (1 / 2 : ℝ) := by
      dsimp [ρ_t]
      rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht_pos]; congr 1; norm_num
    have htT_half : t ^ (1 / 2 : ℝ) ≤ T ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow ht_pos.le htT (by norm_num)
    calc ∫ ρ in Ioc 0 ρ_t, F ρ
        ≤ ρ_t * (δ * (M₀ * δ) ^ 2) := hF1_le
      _ = M₀ ^ 2 * (ρ_t * δ ^ 2) * δ := by ring
      _ ≤ M₀ ^ 2 * (ρ_t * t ^ 2) * δ := by gcongr
      _ = M₀ ^ 2 * t ^ (1 / 2 : ℝ) * δ := by rw [hpow_t]
      _ ≤ M₀ ^ 2 * T ^ (1 / 2 : ℝ) * δ := by gcongr
  -- Region 2: `ρ > ρ_t`
  let K₂ : ℝ := 2 * C₀ ^ 2 * t ^ (-(1 / 2 : ℝ)) * (Real.sqrt t - Real.sqrt s)
  have hsqrt_le : Real.sqrt s ≤ Real.sqrt t := Real.sqrt_le_sqrt hst
  have hK₂_nonneg : 0 ≤ K₂ := by
    dsimp [K₂]; exact mul_nonneg (by positivity) (sub_nonneg.mpr hsqrt_le)
  have hF_le_tail : ∀ ρ ∈ Ioi ρ_t, F ρ ≤ K₂ * ρ ^ (-2 : ℝ) := by
    intro ρ (hρ_gt : ρ_t < ρ)
    have hρ0 : 0 < ρ := hρ_t_pos.trans hρ_gt
    let c_ρ : ℝ := C₀ ^ 2 * ρ ^ (-2 : ℝ) * t ^ (-(1 / 2 : ℝ))
    have hc_ρ : 0 ≤ c_ρ := by positivity
    have hint_f : IntegrableOn (fun r : ℝ ↦ (tricomiPropagator t r ρ) ^ 2) (Ioc s t) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp
        ((hf_cont_r ρ).intervalIntegrable s t)
    have hint_rpow_ivl : IntervalIntegrable (fun r : ℝ ↦ r ^ (-(1 / 2 : ℝ))) volume s t :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))
    have hint_g : IntegrableOn (fun r : ℝ ↦ c_ρ * r ^ (-(1 / 2 : ℝ))) (Ioc s t) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp (hint_rpow_ivl.const_mul c_ρ)
    have hpt : ∀ r ∈ Ioc s t, (tricomiPropagator t r ρ) ^ 2 ≤ c_ρ * r ^ (-(1 / 2 : ℝ)) := by
      intro r hr
      have hr_pos : 0 < r := hs.trans_lt hr.1
      have habs := hamp t r ρ ht_pos hr_pos hρ0
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs, mul_pow, mul_pow, inv_pow, ← rpow_neg_two_eq_inv_sq hρ0,
        Real.mul_rpow ht_pos.le hr_pos.le, mul_pow,
        ← Real.rpow_natCast (t ^ (-(1 / 4 : ℝ))) 2, ← Real.rpow_mul ht_pos.le,
        ← Real.rpow_natCast (r ^ (-(1 / 4 : ℝ))) 2, ← Real.rpow_mul hr_pos.le,
        show -(1 / 4 : ℝ) * (2 : ℕ) = -(1 / 2) by norm_num] at hsq
      dsimp [c_ρ]
      linarith [hsq]
    have hmono := setIntegral_mono_on hint_f hint_g measurableSet_Ioc hpt
    rw [← intervalIntegral.integral_of_le hst, ← intervalIntegral.integral_of_le hst,
      intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2))),
      show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_eq_rpow] at hmono
    calc F ρ
        ≤ c_ρ * ((Real.sqrt t - Real.sqrt s) / (1 / 2 : ℝ)) := hmono
      _ = K₂ * ρ ^ (-2 : ℝ) := by dsimp [c_ρ, K₂]; ring
  obtain ⟨hF2_int, hF2_le⟩ := integrableOn_and_setIntegral_le measurableSet_Ioi
    ((hF_cont.mono ((Ioi_subset_Ioi hρ_t_pos.le).trans Ioi_subset_Ici_self)).aestronglyMeasurable
      measurableSet_Ioi)
    ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hρ_t_pos).const_mul K₂)
    (fun ρ _ ↦ hF_nonneg ρ) hF_le_tail
  have hF_int : IntegrableOn F (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi hρ_t_pos.le]
    exact hF1_int.union hF2_int
  refine ⟨hF_int, ?_⟩
  have h_reg2 : ∫ ρ in Ioi ρ_t, F ρ ≤ 2 * C₀ ^ 2 * T ^ (1 / 2 : ℝ) * δ := by
    have hIoi_rpow : ∫ ρ in Ioi ρ_t, ρ ^ (-2 : ℝ) = t ^ (3 / 2 : ℝ) := by
      rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hρ_t_pos,
        show (-2 : ℝ) + 1 = -1 by norm_num]
      calc -ρ_t ^ (-1 : ℝ) / -1 = ρ_t ^ (-1 : ℝ) := by ring
        _ = t ^ (3 / 2 : ℝ) := by
              dsimp [ρ_t]; rw [← Real.rpow_mul ht_pos.le]; congr 1; norm_num
    have hsqrt_diff : Real.sqrt t * (Real.sqrt t - Real.sqrt s) ≤ δ := by
      have hprod : (Real.sqrt t + Real.sqrt s) * (Real.sqrt t - Real.sqrt s) = δ := by
        calc (Real.sqrt t + Real.sqrt s) * (Real.sqrt t - Real.sqrt s)
            = Real.sqrt t ^ 2 - Real.sqrt s ^ 2 := by ring
          _ = t - s := by rw [Real.sq_sqrt ht_pos.le, Real.sq_sqrt hs]
      nlinarith [Real.sqrt_nonneg s, hsqrt_le, hprod]
    have ht_alg : t ^ (3 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ)) * (Real.sqrt t - Real.sqrt s) ≤
        T ^ (1 / 2 : ℝ) * δ := by
      have hpow1 : t ^ (3 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ)) = Real.sqrt t * Real.sqrt t := by
        rw [← Real.rpow_add ht_pos, show (3 / 2 : ℝ) + -(1 / 2) = 1 by norm_num,
          Real.rpow_one, Real.mul_self_sqrt ht_pos.le]
      have hsq_tT : Real.sqrt t ≤ T ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow ht_pos.le htT (by norm_num)
      calc t ^ (3 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ)) * (Real.sqrt t - Real.sqrt s)
          = Real.sqrt t * (Real.sqrt t * (Real.sqrt t - Real.sqrt s)) := by rw [hpow1]; ring
        _ ≤ Real.sqrt t * δ := mul_le_mul_of_nonneg_left hsqrt_diff (Real.sqrt_nonneg t)
        _ ≤ T ^ (1 / 2 : ℝ) * δ := mul_le_mul_of_nonneg_right hsq_tT hδ_nonneg
    calc ∫ ρ in Ioi ρ_t, F ρ
        ≤ ∫ ρ in Ioi ρ_t, K₂ * ρ ^ (-2 : ℝ) := hF2_le
      _ = K₂ * ∫ ρ in Ioi ρ_t, ρ ^ (-2 : ℝ) := MeasureTheory.integral_const_mul _ _
      _ = 2 * C₀ ^ 2 * (t ^ (3 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ)) * (Real.sqrt t - Real.sqrt s)) := by
          rw [hIoi_rpow]; dsimp [K₂]; ring
      _ ≤ 2 * C₀ ^ 2 * (T ^ (1 / 2 : ℝ) * δ) :=
          mul_le_mul_of_nonneg_left ht_alg (by positivity)
      _ = 2 * C₀ ^ 2 * T ^ (1 / 2 : ℝ) * δ := by ring
  rw [← Ioc_union_Ioi_eq_Ioi hρ_t_pos.le,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hF1_int hF2_int]
  dsimp [C₂, δ] at h_reg1 h_reg2 ⊢
  linarith [h_reg1, h_reg2]

/-- Integrability on $(0, \infty)$ of the past-history temporal increment kernel
$\rho \mapsto \int_0^s (C(t, r, \rho) - C(s, r, \rho))^2\, dr$ for all $0 \le s \le t$. -/
theorem integrableOn_temporalDiffKernel {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    MeasureTheory.IntegrableOn
      (fun ρ : ℝ ↦ ∫ r in (0 : ℝ)..s, (tricomiPropagator t r ρ - tricomiPropagator s r ρ) ^ 2)
      (Set.Ioi 0) := by
  obtain ⟨_, _, h⟩ := integrableOn_and_integral_temporalDiffKernel_le_core t (hs.trans hst)
  exact (h s t hs hst le_rfl).1

/-- Integrability on $(0, \infty)$ of the new-noise temporal tail kernel
$\rho \mapsto \int_s^t C(t, r, \rho)^2\, dr$ for all $0 \le s \le t$. -/
theorem integrableOn_temporalTailKernel {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    MeasureTheory.IntegrableOn
      (fun ρ : ℝ ↦ ∫ r in s..t, (tricomiPropagator t r ρ) ^ 2)
      (Set.Ioi 0) := by
  obtain ⟨_, _, h⟩ := integrableOn_and_integral_temporalTailKernel_le_core t (hs.trans hst)
  exact (h s t hs hst le_rfl).1

/-- Linear horizon bound $I_1 \le C_1 (t - s)$ on $[0, T]$ for the past-history propagator
increment integral $\int_0^\infty \int_0^s (C(t, r, \rho) - C(s, r, \rho))^2\, dr\, d\rho$. -/
theorem exists_integral_temporalDiffKernel_le (T : ℝ) (hT : 0 ≤ T) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      ∫ ρ in Set.Ioi (0 : ℝ),
        ∫ r in (0 : ℝ)..s, (tricomiPropagator t r ρ - tricomiPropagator s r ρ) ^ 2 ≤
        C₁ * (t - s) := by
  obtain ⟨C₁, hC₁, h⟩ := integrableOn_and_integral_temporalDiffKernel_le_core T hT
  exact ⟨C₁, hC₁, fun s t hs hst htT ↦ (h s t hs hst htT).2⟩

/-- Linear horizon bound $I_2 \le C_2 (t - s)$ on $[0, T]$ for the new-noise propagator tail
integral $\int_0^\infty \int_s^t C(t, r, \rho)^2\, dr\, d\rho$. -/
theorem exists_integral_temporalTailKernel_le (T : ℝ) (hT : 0 ≤ T) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      ∫ ρ in Set.Ioi (0 : ℝ), ∫ r in s..t, (tricomiPropagator t r ρ) ^ 2 ≤
        C₂ * (t - s) := by
  obtain ⟨C₂, hC₂, h⟩ := integrableOn_and_integral_temporalTailKernel_le_core T hT
  exact ⟨C₂, hC₂, fun s t hs hst htT ↦ (h s t hs hst htT).2⟩

/-- Combined linear horizon bound $I_1 + I_2 \le C (t - s)$ on $[0, T]$ for the full deterministic
temporal increment kernel of the stochastic Tricomi solution. -/
theorem exists_temporalIncrementKernel_le :
    ∀ T : ℝ, 0 ≤ T → ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      ∫ ρ in Set.Ioi (0 : ℝ),
        ((∫ r in (0 : ℝ)..s, (tricomiPropagator t r ρ - tricomiPropagator s r ρ) ^ 2) +
          (∫ r in s..t, (tricomiPropagator t r ρ) ^ 2)) ≤
        C * (t - s) := by
  intro T hT
  obtain ⟨C₁, hC₁, h₁⟩ := exists_integral_temporalDiffKernel_le T hT
  obtain ⟨C₂, hC₂, h₂⟩ := exists_integral_temporalTailKernel_le T hT
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun s t hs hst htT ↦ ?_⟩
  rw [MeasureTheory.integral_add (integrableOn_temporalDiffKernel hs hst)
    (integrableOn_temporalTailKernel hs hst)]
  linarith [h₁ s t hs hst htT, h₂ s t hs hst htT]

/-- Integrability on $(0, \infty)$ of the single-time variance kernel
$\rho \mapsto \int_0^t C(t, r, \rho)^2\, dr$ for all $t \ge 0$. -/
theorem integrableOn_varianceKernel {t : ℝ} (ht : 0 ≤ t) :
    MeasureTheory.IntegrableOn
      (fun ρ : ℝ ↦ ∫ r in (0 : ℝ)..t, (tricomiPropagator t r ρ) ^ 2)
      (Set.Ioi 0) :=
  integrableOn_temporalTailKernel le_rfl ht

/-- Linear horizon bound $\int_0^\infty \int_0^t C(t, r, \rho)^2\, dr\, d\rho \le C t$ on $[0, T]$
for the single-time variance kernel. -/
theorem exists_integral_varianceKernel_le (T : ℝ) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → t ≤ T →
      ∫ ρ in Set.Ioi (0 : ℝ), ∫ r in (0 : ℝ)..t, (tricomiPropagator t r ρ) ^ 2 ≤ C * t := by
  obtain ⟨C₂, hC₂, h₂⟩ := exists_integral_temporalTailKernel_le T hT
  refine ⟨C₂, hC₂, fun t ht0 htT ↦ ?_⟩
  simpa using h₂ 0 t le_rfl ht0 htT

end Papers.arxiv_2606_04950

end
