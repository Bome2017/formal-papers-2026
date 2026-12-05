module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roozbeh Gharakhloo, Nicholas S. Witte, "The
   $2j-k$ and $j-2k$ Bi-orthogonal Polynomials on the Unit Circle: Further Properties and
   Riemann-Hilbert Characterizations", arXiv:2607.00231, https://arxiv.org/abs/2607.00231.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_00231.BiOrthogonalExistence

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Cauchy-Transform Representations, Asymptotics, and Boundary Jump of `assocH`

Unit-circle Cauchy-transform representations (`hS`, `hS0`), holomorphy off $\mathbb{T}$,
$z \to 0$ limit `hHatCoeff`, large-$z$ asymptotic expansion up to $O(z^{-2n-6})$, and continuous
Hölder boundary extensions `assocHPlus` and `assocHMinus` with their Plemelj--Sokhotskii additive
jump for `assocH`, following Gharakhloo and Witte (`arXiv:2607.00231v1`). All results are proved
under standard Lean axioms.

## Main declarations

* `hS`, `hS0`, `assocH_eq_z_inv_mul_circleCauchyTransform_sub`,
  `assocH_eq_circleCauchyTransform_add_alt`: unit-circle Cauchy representations of $H_n(z; s)$.
* `differentiableOn_assocH`, `tendsto_assocH_nhds_zero`, `assocH_isBigO_cobounded`: holomorphy
  off $\mathbb{T}$, $z \to 0$ limit $\widehat{H}_n(s)$, and large-$z$ expansion.
* `assocHPlus`, `assocHMinus`, `continuousOn_assocHPlus`, `eqOn_assocHPlus`,
  `continuousOn_assocHMinus`, `eqOn_assocHMinus`, `assocHPlus_sub_assocHMinus`: continuous
  extensions and additive jump on the unit circle.

## Source correspondence

* Section 7.1 asymptotics and additive jump of $H_n(z; s)$.
-/

public section

namespace Papers.arxiv_2607_00231

open Asymptotics Bornology Filter MeasureTheory Metric Set Topology

/-! ### Elementary Circle-Integral and Kernel Helpers -/

section Helpers

private lemma circleMap_zero_one_eq_exp (θ : ℝ) :
    circleMap (0 : ℂ) 1 θ = Complex.exp (Complex.I * θ) := by
  simp [circleMap, mul_comm]

private lemma norm_exp_I_mul (θ : ℝ) : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma exp_I_mul_mem_sphere (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) ∈ sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_exp_I_mul]

private lemma exp_I_mul_ne_zero (θ : ℝ) : Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 :=
  Complex.exp_ne_zero _

private lemma continuous_exp_I_mul : Continuous fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ)) :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma exp_I_mul_sub_ne_zero {z : ℂ} (hz : z ∉ sphere (0 : ℂ) 1) (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) - z ≠ 0 := fun h ↦
  hz ((sub_eq_zero.mp h).symm ▸ exp_I_mul_mem_sphere θ)

private lemma exp_I_mul_sq_sub_sq_ne_zero {z : ℂ} (hz : z ∉ sphere (0 : ℂ) 1) (θ : ℝ) :
    (Complex.exp (Complex.I * (θ : ℂ))) ^ 2 - z ^ 2 ≠ 0 := by
  have h1 : Complex.exp (Complex.I * (θ : ℂ)) - z ≠ 0 := exp_I_mul_sub_ne_zero hz θ
  have h2 : Complex.exp (Complex.I * (θ : ℂ)) + z ≠ 0 := by
    have hz' : -z ∉ sphere (0 : ℂ) 1 := by simpa [mem_sphere_zero_iff_norm] using hz
    simpa [sub_neg_eq_add] using exp_I_mul_sub_ne_zero hz' θ
  rw [sq_sub_sq]; exact mul_ne_zero h2 h1

private lemma intervalIntegrable_poly_inv_w_zpow_mul {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1)
    (P : Polynomial ℂ) (k : ℤ) {G : ℝ → ℂ} (hG : Continuous G) :
    IntervalIntegrable (fun θ : ℝ ↦ P.eval (Complex.exp (Complex.I * θ))⁻¹ *
      w (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ k * G θ)
      volume 0 (2 * Real.pi) := by
  have hw' : IntervalIntegrable (fun θ : ℝ ↦ w (Complex.exp (Complex.I * θ)))
      volume 0 (2 * Real.pi) :=
    ((circleIntegrable_def w 0 1).mp hw).congr fun θ _ ↦ by rw [circleMap_zero_one_eq_exp]
  have hPG : Continuous fun θ : ℝ ↦ P.eval (Complex.exp (Complex.I * θ))⁻¹ *
      (Complex.exp (Complex.I * θ)) ^ k * G θ :=
    ((P.differentiable.continuous.comp (continuous_exp_I_mul.inv₀ exp_I_mul_ne_zero)).mul
      (continuous_exp_I_mul.zpow₀ k fun θ ↦ Or.inl (exp_I_mul_ne_zero θ))).mul hG
  exact (hw'.mul_continuousOn hPG.continuousOn).congr fun θ _ ↦ by ring

private lemma intervalIntegrable_poly_inv_w_zpow {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1)
    (P : Polynomial ℂ) (k : ℤ) :
    IntervalIntegrable (fun θ : ℝ ↦ P.eval (Complex.exp (Complex.I * θ))⁻¹ *
      w (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ k)
      volume 0 (2 * Real.pi) :=
  (intervalIntegrable_poly_inv_w_zpow_mul hw P k continuous_const).congr fun θ _ ↦ by
    rw [mul_one]

private lemma circleIntegrable_of_holder {w : ℂ → ℂ} {α H : ℝ} (hα : 0 < α)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α) :
    CircleIntegrable w 0 1 := by
  have hH0 : 0 ≤ H := by
    have h := hwH 1 (by simp) (-1) (by simp)
    have hn : (0 : ℝ) < ‖(1 : ℂ) - (-1)‖ ^ α := by
      rw [show (1 : ℂ) - (-1) = 2 by ring, Complex.norm_ofNat]; positivity
    nlinarith [norm_nonneg (w 1 - w (-1))]
  have hc : ContinuousOn w (sphere (0 : ℂ) 1) := by
    rw [Metric.continuousOn_iff]; intro η hη ε hε
    refine ⟨(ε / (H + 1)) ^ (1 / α), Real.rpow_pos_of_pos (by positivity) _, fun ζ hζ hd ↦ ?_⟩
    rw [dist_eq_norm] at hd ⊢
    calc ‖w ζ - w η‖ ≤ (H + 1) * ‖ζ - η‖ ^ α := (hwH ζ hζ η hη).trans (by gcongr; linarith)
      _ < (H + 1) * ((ε / (H + 1)) ^ (1 / α)) ^ α :=
          mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (norm_nonneg _) hd hα) (by linarith)
      _ = ε := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one]
          field_simp [(by linarith : (0 : ℝ) < H + 1).ne']
  exact hc.circleIntegrable (by norm_num)

private lemma eventually_norm_gt_cobounded (R : ℝ) :
    ∀ᶠ z : ℂ in cobounded ℂ, R < ‖z‖ := by
  filter_upwards [isBounded_def.mp
    (isBounded_closedBall : Bornology.IsBounded (closedBall (0 : ℂ) R))] with z hz
  simpa [mem_compl_iff, mem_closedBall_zero_iff, not_le] using hz

end Helpers

/-! ### Cauchy-Transform Representations, Holomorphy, and Asymptotics of `assocH` -/

section AssocHCauchy

/-- The unit-circle Cauchy density $S_n(\zeta^{-1}; s) w(\zeta) \zeta^{-s - 1}$ in the
difference representation of $H_n(z; s)$ for $z \neq 0$. -/
noncomputable def hS (w : ℂ → ℂ) (s : ℤ) (n : ℕ) (ζ : ℂ) : ℂ :=
  (polyS (circleMoment w) s n).eval ζ⁻¹ * w ζ * ζ ^ (-s - 1)

/-- Definitional formula for `hS`. -/
theorem hS_def (w : ℂ → ℂ) (s : ℤ) (n : ℕ) :
    hS w s n = fun ζ ↦ (polyS (circleMoment w) s n).eval ζ⁻¹ * w ζ * ζ ^ (-s - 1) := by
  unfold hS; rfl

/-- Pointwise evaluation of `hS`. -/
@[simp, grind =] theorem hS_apply (w : ℂ → ℂ) (s : ℤ) (n : ℕ) (ζ : ℂ) :
    hS w s n ζ = (polyS (circleMoment w) s n).eval ζ⁻¹ * w ζ * ζ ^ (-s - 1) := by
  unfold hS; rfl

/-- The uniform unit-circle Cauchy density $S_n(\zeta^{-1}; s) w(\zeta) \zeta^{-s - 2}$ in the
additive representation of $H_n(z; s)$ valid across $z = 0$. -/
noncomputable def hS0 (w : ℂ → ℂ) (s : ℤ) (n : ℕ) (ζ : ℂ) : ℂ :=
  (polyS (circleMoment w) s n).eval ζ⁻¹ * w ζ * ζ ^ (-s - 2)

/-- Definitional formula for `hS0`. -/
theorem hS0_def (w : ℂ → ℂ) (s : ℤ) (n : ℕ) :
    hS0 w s n = fun ζ ↦ (polyS (circleMoment w) s n).eval ζ⁻¹ * w ζ * ζ ^ (-s - 2) := by
  unfold hS0; rfl

/-- Pointwise evaluation of `hS0`. -/
@[simp, grind =] theorem hS0_apply (w : ℂ → ℂ) (s : ℤ) (n : ℕ) (ζ : ℂ) :
    hS0 w s n ζ = (polyS (circleMoment w) s n).eval ζ⁻¹ * w ζ * ζ ^ (-s - 2) := by
  unfold hS0; rfl

private lemma circleIntegrable_hS0 {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1) (s : ℤ) (n : ℕ) :
    CircleIntegrable (hS0 w s n) 0 1 := by
  rw [circleIntegrable_def]
  exact (intervalIntegrable_poly_inv_w_zpow hw (polyS (circleMoment w) s n) (-s - 2)).congr
    fun θ _ ↦ by rw [circleMap_zero_one_eq_exp, hS0_apply]

/-- Difference-of-Cauchy-transforms representation of `assocH w s n z` for `z ∉ sphere 0 1`,
`z ≠ 0`. -/
theorem assocH_eq_z_inv_mul_circleCauchyTransform_sub {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1)
    (s : ℤ) (n : ℕ) {z : ℂ} (hz : z ∉ sphere (0 : ℂ) 1) (hz0 : z ≠ 0) :
    assocH w s n z = z⁻¹ * (Complex.circleCauchyTransform (hS w s n) z -
      Complex.circleCauchyTransform (hS w s n) (-z)) := by
  have hns : -z ∉ sphere (0 : ℂ) 1 := by simpa [mem_sphere_zero_iff_norm] using hz
  let S := polyS (circleMoment w) s n
  have hkerC : ∀ {z' : ℂ}, z' ∉ sphere (0 : ℂ) 1 →
      Continuous fun θ : ℝ ↦ Complex.exp (Complex.I * θ) / (Complex.exp (Complex.I * θ) - z') :=
    fun hz' ↦ continuous_exp_I_mul.div (continuous_exp_I_mul.sub continuous_const)
      (exp_I_mul_sub_ne_zero hz')
  have hi1 : IntervalIntegrable (fun θ : ℝ ↦ hS w s n (Complex.exp (Complex.I * θ)) *
      (Complex.exp (Complex.I * θ) / (Complex.exp (Complex.I * θ) - z)))
      volume 0 (2 * Real.pi) :=
    (intervalIntegrable_poly_inv_w_zpow_mul hw S (-s - 1) (hkerC hz)).congr fun θ _ ↦ by
      rw [hS_apply]
  have hi2 : IntervalIntegrable (fun θ : ℝ ↦ hS w s n (Complex.exp (Complex.I * θ)) *
      (Complex.exp (Complex.I * θ) / (Complex.exp (Complex.I * θ) - -z)))
      volume 0 (2 * Real.pi) :=
    (intervalIntegrable_poly_inv_w_zpow_mul hw S (-s - 1) (hkerC hns)).congr fun θ _ ↦ by
      rw [hS_apply]
  rw [Complex.circleCauchyTransform_def, Complex.circleCauchyTransform_def, ← mul_sub,
    ← intervalIntegral.integral_sub hi1 hi2, ← mul_assoc, mul_comm z⁻¹ (2 * Real.pi : ℂ)⁻¹,
    mul_assoc, ← intervalIntegral.integral_const_mul z⁻¹, assocH_def,
    mul_left_comm (2 : ℂ) (2 * Real.pi : ℂ)⁻¹ _, ← intervalIntegral.integral_const_mul (2 : ℂ)]
  congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  set ζ := Complex.exp (Complex.I * (θ : ℂ))
  have hζ0 : ζ ≠ 0 := exp_I_mul_ne_zero θ
  have hsq : ζ ^ 2 - z ^ 2 ≠ 0 := exp_I_mul_sq_sub_sq_ne_zero hz θ
  have h1 : ζ - z ≠ 0 := exp_I_mul_sub_ne_zero hz θ
  have h2 : ζ + z ≠ 0 := by simpa [sub_neg_eq_add] using exp_I_mul_sub_ne_zero hns θ
  have hpow : ζ ^ (-s - 1) * ζ = ζ ^ (-s) := by
    rw [← zpow_add_one₀ hζ0]; congr 1; ring
  have halg : z⁻¹ * (ζ ^ (-s - 1) * (ζ / (ζ - z)) - ζ ^ (-s - 1) * (ζ / (ζ + z))) =
      2 * (ζ ^ (-s) * (1 / (ζ ^ 2 - z ^ 2))) := by
    calc z⁻¹ * (ζ ^ (-s - 1) * (ζ / (ζ - z)) - ζ ^ (-s - 1) * (ζ / (ζ + z)))
        = z⁻¹ * (ζ ^ (-s - 1) * ζ) * (1 / (ζ - z) - 1 / (ζ + z)) := by ring
      _ = z⁻¹ * ζ ^ (-s) * (1 / (ζ - z) - 1 / (ζ + z)) := by rw [hpow]
      _ = 2 * (ζ ^ (-s) * (1 / (ζ ^ 2 - z ^ 2))) := by
          field_simp [hz0, h1, h2, hsq]; ring
  rw [hS_apply, sub_neg_eq_add]
  rw [show 2 * (S.eval ζ⁻¹ * w ζ * ζ ^ (-s) * (1 / (ζ ^ 2 - z ^ 2))) =
      S.eval ζ⁻¹ * w ζ * (2 * (ζ ^ (-s) * (1 / (ζ ^ 2 - z ^ 2)))) by ring, ← halg]
  ring

/-- Uniform additive unit-circle Cauchy-transform representation of `assocH w s n z` valid for
all `z ∉ Metric.sphere 0 1` (including `z = 0`) and all `n : ℕ`. -/
theorem assocH_eq_circleCauchyTransform_add_alt {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1)
    (s : ℤ) (n : ℕ) {z : ℂ} (hz : z ∉ sphere (0 : ℂ) 1) :
    assocH w s n z = Complex.circleCauchyTransform (hS0 w s n) z +
      Complex.circleCauchyTransform (hS0 w s n) (-z) := by
  have hns : -z ∉ sphere (0 : ℂ) 1 := by simpa [mem_sphere_zero_iff_norm] using hz
  let S := polyS (circleMoment w) s n
  have hkerC : ∀ {z' : ℂ}, z' ∉ sphere (0 : ℂ) 1 →
      Continuous fun θ : ℝ ↦ Complex.exp (Complex.I * θ) / (Complex.exp (Complex.I * θ) - z') :=
    fun hz' ↦ continuous_exp_I_mul.div (continuous_exp_I_mul.sub continuous_const)
      (exp_I_mul_sub_ne_zero hz')
  have hi1 : IntervalIntegrable (fun θ : ℝ ↦ hS0 w s n (Complex.exp (Complex.I * θ)) *
      (Complex.exp (Complex.I * θ) / (Complex.exp (Complex.I * θ) - z)))
      volume 0 (2 * Real.pi) :=
    (intervalIntegrable_poly_inv_w_zpow_mul hw S (-s - 2) (hkerC hz)).congr fun θ _ ↦ by
      rw [hS0_apply]
  have hi2 : IntervalIntegrable (fun θ : ℝ ↦ hS0 w s n (Complex.exp (Complex.I * θ)) *
      (Complex.exp (Complex.I * θ) / (Complex.exp (Complex.I * θ) - -z)))
      volume 0 (2 * Real.pi) :=
    (intervalIntegrable_poly_inv_w_zpow_mul hw S (-s - 2) (hkerC hns)).congr fun θ _ ↦ by
      rw [hS0_apply]
  rw [Complex.circleCauchyTransform_def, Complex.circleCauchyTransform_def, ← mul_add,
    ← intervalIntegral.integral_add hi1 hi2, assocH_def,
    mul_left_comm (2 : ℂ) (2 * Real.pi : ℂ)⁻¹ _, ← intervalIntegral.integral_const_mul (2 : ℂ)]
  congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  set ζ := Complex.exp (Complex.I * (θ : ℂ))
  have hζ0 : ζ ≠ 0 := exp_I_mul_ne_zero θ
  have hsq : ζ ^ 2 - z ^ 2 ≠ 0 := exp_I_mul_sq_sub_sq_ne_zero hz θ
  have h1 : ζ - z ≠ 0 := exp_I_mul_sub_ne_zero hz θ
  have h2 : ζ + z ≠ 0 := by simpa [sub_neg_eq_add] using exp_I_mul_sub_ne_zero hns θ
  have hpow : ζ ^ (-s - 2) * ζ ^ 2 = ζ ^ (-s) := by
    rw [← zpow_natCast ζ 2, ← zpow_add₀ hζ0]; congr 1; ring
  have halg : ζ ^ (-s - 2) * (ζ / (ζ - z)) + ζ ^ (-s - 2) * (ζ / (ζ + z)) =
      2 * (ζ ^ (-s) * (1 / (ζ ^ 2 - z ^ 2))) := by
    calc ζ ^ (-s - 2) * (ζ / (ζ - z)) + ζ ^ (-s - 2) * (ζ / (ζ + z))
        = (ζ ^ (-s - 2) * ζ ^ 2) * (2 / (ζ ^ 2 - z ^ 2)) := by
            field_simp [h1, h2, hsq]; ring
      _ = 2 * (ζ ^ (-s) * (1 / (ζ ^ 2 - z ^ 2))) := by rw [hpow]; ring
  rw [hS0_apply, sub_neg_eq_add]
  rw [show 2 * (S.eval ζ⁻¹ * w ζ * ζ ^ (-s) * (1 / (ζ ^ 2 - z ^ 2))) =
      S.eval ζ⁻¹ * w ζ * (2 * (ζ ^ (-s) * (1 / (ζ ^ 2 - z ^ 2)))) by ring, ← halg]
  ring

/-- Holomorphicity of `assocH w s n` on `(Metric.sphere 0 1)ᶜ`. -/
theorem differentiableOn_assocH {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1) (s : ℤ) (n : ℕ) :
    DifferentiableOn ℂ (assocH w s n) (sphere (0 : ℂ) 1)ᶜ := by
  have hc := Complex.differentiableOn_circleCauchyTransform_compl_sphere
    (circleIntegrable_hS0 hw s n)
  have hc_neg : DifferentiableOn ℂ (fun z ↦ Complex.circleCauchyTransform (hS0 w s n) (-z))
      (sphere (0 : ℂ) 1)ᶜ :=
    hc.comp differentiable_neg.differentiableOn fun z hz ↦ by
      simpa [mem_sphere_zero_iff_norm] using hz
  exact (hc.add hc_neg).congr fun z hz ↦ by
    dsimp only [Pi.add_apply]; exact assocH_eq_circleCauchyTransform_add_alt hw s n hz

/-- Continuity limit `Tendsto (assocH w s n) (nhds 0) (nhds (hHatCoeff w s n))`. -/
theorem tendsto_assocH_nhds_zero {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1) (s : ℤ) (n : ℕ) :
    Tendsto (assocH w s n) (nhds 0) (nhds (hHatCoeff w s n)) := by
  have hcont : ContinuousAt (assocH w s n) 0 :=
    (differentiableOn_assocH hw s n).continuousOn.continuousAt
      (isClosed_sphere.isOpen_compl.mem_nhds (by simp))
  simpa only [← hHatCoeff_eq_assocH_zero w s n] using hcont.tendsto

private lemma inv_sq_sub_sq_eq_sum_add {ζ z : ℂ} (hz0 : z ≠ 0) (hsq : ζ ^ 2 - z ^ 2 ≠ 0)
    (N : ℕ) :
    1 / (ζ ^ 2 - z ^ 2) =
      -(∑ l ∈ Finset.range N, z ^ (-2 * (l : ℤ) - 2) * ζ ^ (2 * l)) +
        z ^ (-2 * (N : ℤ)) * ζ ^ (2 * N) / (ζ ^ 2 - z ^ 2) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hpz : z ^ (-2 * ((k + 1 : ℕ) : ℤ)) = z ^ (-2 * (k : ℤ) - 2) := by congr 1; omega
    have hpow : z ^ (-2 * (k : ℤ) - 2) = z ^ (-2 * (k : ℤ)) * (z ^ 2)⁻¹ := by
      rw [← zpow_natCast z 2, ← zpow_neg, ← zpow_add₀ hz0]; rfl
    have hζ : ζ ^ (2 * (k + 1)) = ζ ^ (2 * k) * ζ ^ 2 := by ring
    rw [hpz, hpow, hζ]
    field_simp [pow_ne_zero 2 hz0, hsq]; ring

/-- Large-`z` asymptotic expansion of `assocH w s n z` up to `O(z ^ (-2 * n - 6))`. -/
theorem assocH_isBigO_cobounded {w : ℂ → ℂ} (hw : CircleIntegrable w 0 1) {s : ℤ} {n : ℕ}
    (hEn : detE (circleMoment w) s n ≠ 0) :
    (fun z : ℂ ↦ assocH w s n z -
        (-2 * normG (circleMoment w) s n * z ^ (-2 * (n : ℤ) - 2) +
          uCoeff w s n * z ^ (-2 * (n : ℤ) - 4)))
      =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (-2 * (n : ℤ) - 6)) := by
  let S := polyS (circleMoment w) s n
  have hint_norm : IntervalIntegrable (fun θ : ℝ ↦
      ‖S.eval (Complex.exp (Complex.I * θ))⁻¹ * w (Complex.exp (Complex.I * θ))‖)
      volume 0 (2 * Real.pi) :=
    (intervalIntegrable_poly_inv_w_zpow hw S 0).norm.congr fun θ _ ↦ by simp
  let I0 : ℝ := ∫ θ in (0 : ℝ)..(2 * Real.pi),
    ‖S.eval (Complex.exp (Complex.I * θ))⁻¹ * w (Complex.exp (Complex.I * θ))‖
  rw [Asymptotics.isBigO_iff]; refine ⟨4 * (2 * Real.pi)⁻¹ * I0, ?_⟩
  filter_upwards [eventually_norm_gt_cobounded 2] with z hz
  have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hzs : z ∉ sphere (0 : ℂ) 1 := by simp [(by linarith : ‖z‖ ≠ 1)]
  have hdenC : Continuous fun θ : ℝ ↦ (Complex.exp (Complex.I * θ)) ^ 2 - z ^ 2 :=
    (continuous_exp_I_mul.pow 2).sub continuous_const
  let J : ℂ := ∫ θ in (0 : ℝ)..(2 * Real.pi), S.eval (Complex.exp (Complex.I * θ))⁻¹ *
    w (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ (2 * (n : ℤ) + 4 - s) *
    (z ^ (-2 * (n : ℤ) - 4) / ((Complex.exp (Complex.I * θ)) ^ 2 - z ^ 2))
  have hrem_int : IntervalIntegrable (fun θ : ℝ ↦ S.eval (Complex.exp (Complex.I * θ))⁻¹ *
      w (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ (2 * (n : ℤ) + 4 - s) *
      (z ^ (-2 * (n : ℤ) - 4) / ((Complex.exp (Complex.I * θ)) ^ 2 - z ^ 2)))
      volume 0 (2 * Real.pi) :=
    intervalIntegrable_poly_inv_w_zpow_mul hw S (2 * (n : ℤ) + 4 - s)
      ((continuous_const (y := z ^ (-2 * (n : ℤ) - 4))).div hdenC
        (exp_I_mul_sq_sub_sq_ne_zero hzs))
  have h0_int : IntervalIntegrable (fun θ : ℝ ↦ S.eval (Complex.exp (Complex.I * θ))⁻¹ *
      w (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ (-s) *
      (1 / ((Complex.exp (Complex.I * θ)) ^ 2 - z ^ 2))) volume 0 (2 * Real.pi) :=
    intervalIntegrable_poly_inv_w_zpow_mul hw S (-s)
      (continuous_const.div hdenC (exp_I_mul_sq_sub_sq_ne_zero hzs))
  let Fterm : ℕ → ℝ → ℂ := fun l θ ↦ z ^ (-2 * (l : ℤ) - 2) *
    (S.eval (Complex.exp (Complex.I * θ))⁻¹ * w (Complex.exp (Complex.I * θ)) *
      (Complex.exp (Complex.I * θ)) ^ (2 * (l : ℤ) - s))
  have hF_int : ∀ l : ℕ, IntervalIntegrable (Fterm l) volume 0 (2 * Real.pi) := fun l ↦
    (intervalIntegrable_poly_inv_w_zpow hw S (2 * (l : ℤ) - s)).const_mul _
  have hsum_int : IntervalIntegrable (fun θ : ℝ ↦ ∑ l ∈ Finset.range (n + 2), Fterm l θ)
      volume 0 (2 * Real.pi) :=
    (IntervalIntegrable.sum (Finset.range (n + 2)) fun l _ ↦ hF_int l).congr
      fun θ _ ↦ Finset.sum_apply θ _ _
  have hsum_neg : IntervalIntegrable (fun θ : ℝ ↦ -∑ l ∈ Finset.range (n + 2), Fterm l θ)
      volume 0 (2 * Real.pi) := hsum_int.neg
  have hker : ∫ θ in (0 : ℝ)..(2 * Real.pi), S.eval (Complex.exp (Complex.I * θ))⁻¹ *
      w (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ (-s) *
      (1 / ((Complex.exp (Complex.I * θ)) ^ 2 - z ^ 2)) =
      -(∑ l ∈ Finset.range (n + 2), z ^ (-2 * (l : ℤ) - 2) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), S.eval (Complex.exp (Complex.I * θ))⁻¹ *
          w (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ (2 * (l : ℤ) - s)) +
      J := by
    have hsum_eq : -(∑ l ∈ Finset.range (n + 2), z ^ (-2 * (l : ℤ) - 2) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), S.eval (Complex.exp (Complex.I * θ))⁻¹ *
          w (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ (2 * (l : ℤ) - s)) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), -(∑ l ∈ Finset.range (n + 2), Fterm l θ) := by
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_finsetSum fun l _ ↦ hF_int l]
      congr 1; refine Finset.sum_congr rfl fun l _ ↦ (intervalIntegral.integral_const_mul _ _).symm
    rw [hsum_eq, ← intervalIntegral.integral_add hsum_neg hrem_int]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    set ζ := Complex.exp (Complex.I * (θ : ℂ))
    have hζ0 := exp_I_mul_ne_zero θ
    have hsq := exp_I_mul_sq_sub_sq_ne_zero hzs θ
    have hinv := inv_sq_sub_sq_eq_sum_add hz0 hsq (n + 2)
    have hpowL : ∀ l : ℕ, ζ ^ (-s) * ζ ^ (2 * l) = ζ ^ (2 * (l : ℤ) - s) := fun l ↦ by
      rw [← zpow_natCast ζ (2 * l), ← zpow_add₀ hζ0]; congr 1; push_cast; ring
    have hpowR : ζ ^ (-s) * ζ ^ (2 * (n + 2)) = ζ ^ (2 * (n : ℤ) + 4 - s) := by
      rw [← zpow_natCast ζ (2 * (n + 2)), ← zpow_add₀ hζ0]; congr 1; push_cast; ring
    have hpowZ : z ^ (-2 * ((n + 2 : ℕ) : ℤ)) = z ^ (-2 * (n : ℤ) - 4) := by congr 1; omega
    calc S.eval ζ⁻¹ * w ζ * ζ ^ (-s) * (1 / (ζ ^ 2 - z ^ 2))
        = S.eval ζ⁻¹ * w ζ * ζ ^ (-s) * (-(∑ l ∈ Finset.range (n + 2),
            z ^ (-2 * (l : ℤ) - 2) * ζ ^ (2 * l)) +
            z ^ (-2 * (n : ℤ) - 4) * ζ ^ (2 * (n + 2)) / (ζ ^ 2 - z ^ 2)) := by
            rw [hinv, hpowZ]
      _ = -(∑ l ∈ Finset.range (n + 2), z ^ (-2 * (l : ℤ) - 2) *
            (S.eval ζ⁻¹ * w ζ * (ζ ^ (-s) * ζ ^ (2 * l)))) +
            S.eval ζ⁻¹ * w ζ * (ζ ^ (-s) * ζ ^ (2 * (n + 2))) *
              (z ^ (-2 * (n : ℤ) - 4) / (ζ ^ 2 - z ^ 2)) := by
            rw [mul_add, mul_neg, Finset.mul_sum]; congr 1
            · congr 1; refine Finset.sum_congr rfl fun l _ ↦ by ring
            · ring
      _ = -(∑ l ∈ Finset.range (n + 2), Fterm l θ) +
            S.eval ζ⁻¹ * w ζ * ζ ^ (2 * (n : ℤ) + 4 - s) *
              (z ^ (-2 * (n : ℤ) - 4) / (ζ ^ 2 - z ^ 2)) := by
            rw [hpowR]; simp_rw [hpowL]; rfl
  have hpair : ∀ l : ℕ, l ≤ n →
      (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), S.eval (Complex.exp (Complex.I * θ))⁻¹ *
        w (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ (2 * (l : ℤ) - s) =
      if l = n then normG (circleMoment w) s n else 0 := fun l hl ↦ by
    have ho := circleSlantedPairingRS_X_pow_polyS hw hEn hl
    rw [circleSlantedPairingRS_def, Complex.circleFourierCoeff_def] at ho
    rw [← ho]; congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    set ζ := Complex.exp (Complex.I * (θ : ℂ))
    have hζ0 := exp_I_mul_ne_zero θ
    have hpow : (ζ ^ 2) ^ l * ζ ^ (-s) = ζ ^ (2 * (l : ℤ) - s) := by
      rw [← pow_mul, ← zpow_natCast ζ (2 * l), ← zpow_add₀ hζ0,
        show ((2 * l : ℕ) : ℤ) + -s = 2 * (l : ℤ) - s by push_cast; ring]
    rw [Polynomial.eval_pow, Polynomial.eval_X, neg_zero, zpow_zero, mul_one]; dsimp only [S]
    rw [← hpow]; ring
  have hsum_eval : 2 * ((2 * Real.pi : ℂ)⁻¹ * -(∑ l ∈ Finset.range (n + 2),
      z ^ (-2 * (l : ℤ) - 2) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        S.eval (Complex.exp (Complex.I * θ))⁻¹ * w (Complex.exp (Complex.I * θ)) *
          (Complex.exp (Complex.I * θ)) ^ (2 * (l : ℤ) - s))) =
      -2 * normG (circleMoment w) s n * z ^ (-2 * (n : ℤ) - 2) +
        uCoeff w s n * z ^ (-2 * (n : ℤ) - 4) := by
    rw [mul_neg, Finset.mul_sum, Finset.sum_range_succ, Finset.sum_range_succ]
    have hlow : ∑ l ∈ Finset.range n, (2 * Real.pi : ℂ)⁻¹ * (z ^ (-2 * (l : ℤ) - 2) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), S.eval (Complex.exp (Complex.I * θ))⁻¹ *
          w (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ (2 * (l : ℤ) - s)) =
        0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      have hlt : l < n := Finset.mem_range.mp hl
      have hp := hpair l hlt.le
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt.ne)] at hp
      rw [mul_left_comm, hp, mul_zero]
    have hn_eq : (2 * Real.pi : ℂ)⁻¹ * (z ^ (-2 * (n : ℤ) - 2) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), S.eval (Complex.exp (Complex.I * θ))⁻¹ *
          w (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ (2 * (n : ℤ) - s)) =
        normG (circleMoment w) s n * z ^ (-2 * (n : ℤ) - 2) := by
      have hp := hpair n le_rfl
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hp
      rw [mul_left_comm, hp, mul_comm]
    have hu_eq : (2 * Real.pi : ℂ)⁻¹ * (z ^ (-2 * ((n + 1 : ℕ) : ℤ) - 2) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), S.eval (Complex.exp (Complex.I * θ))⁻¹ *
          w (Complex.exp (Complex.I * θ)) *
          (Complex.exp (Complex.I * θ)) ^ (2 * ((n + 1 : ℕ) : ℤ) - s)) =
        -2⁻¹ * uCoeff w s n * z ^ (-2 * (n : ℤ) - 4) := by
      dsimp only [S]
      rw [uCoeff_def, Complex.circleFourierCoeff_def]
      simp only [neg_zero, zpow_zero, mul_one, show 2 * ((n + 1 : ℕ) : ℤ) - s =
        2 * (n : ℤ) + 2 - s by omega, show -2 * ((n + 1 : ℕ) : ℤ) - 2 =
        -2 * (n : ℤ) - 4 by omega]
      ring
    rw [hlow, zero_add, hn_eq, hu_eq]; ring
  have hdiff : assocH w s n z - (-2 * normG (circleMoment w) s n * z ^ (-2 * (n : ℤ) - 2) +
      uCoeff w s n * z ^ (-2 * (n : ℤ) - 4)) = 2 * ((2 * Real.pi : ℂ)⁻¹ * J) := by
    rw [assocH_def]; dsimp only [S] at hker ⊢; rw [hker, mul_add, mul_add, hsum_eval]; ring
  have hbd : ‖J‖ ≤ (2 * ‖z‖ ^ (-2 * (n : ℤ) - 6)) * I0 := by
    calc ‖J‖ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖S.eval (Complex.exp (Complex.I * θ))⁻¹ *
            w (Complex.exp (Complex.I * θ)) *
            (Complex.exp (Complex.I * θ)) ^ (2 * (n : ℤ) + 4 - s) *
            (z ^ (-2 * (n : ℤ) - 4) / ((Complex.exp (Complex.I * θ)) ^ 2 - z ^ 2))‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by positivity)
      _ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), (2 * ‖z‖ ^ (-2 * (n : ℤ) - 6)) *
            ‖S.eval (Complex.exp (Complex.I * θ))⁻¹ * w (Complex.exp (Complex.I * θ))‖ := by
          refine intervalIntegral.integral_mono_on (by positivity) hrem_int.norm
            (hint_norm.const_mul _) fun θ _ ↦ ?_
          rw [norm_mul, norm_mul, norm_div, norm_zpow, norm_exp_I_mul, one_zpow, mul_one, norm_zpow]
          have h1 := norm_sub_norm_le (z ^ 2) ((Complex.exp (Complex.I * (θ : ℂ))) ^ 2)
          rw [norm_sub_rev, norm_pow, norm_pow, norm_exp_I_mul, one_pow] at h1
          have hden_ge : ‖z‖ ^ 2 / 2 ≤ ‖(Complex.exp (Complex.I * (θ : ℂ))) ^ 2 - z ^ 2‖ := by
            have : 4 < ‖z‖ ^ 2 := by nlinarith
            linarith
          have hden_pos : 0 < ‖(Complex.exp (Complex.I * (θ : ℂ))) ^ 2 - z ^ 2‖ :=
            norm_pos_iff.mpr (exp_I_mul_sq_sub_sq_ne_zero hzs θ)
          have hinv : (‖(Complex.exp (Complex.I * (θ : ℂ))) ^ 2 - z ^ 2‖)⁻¹ ≤
              2 * ‖z‖ ^ (-2 : ℤ) := by
            rw [zpow_neg, zpow_two, ← sq, inv_le_iff_one_le_mul₀ hden_pos]
            calc (1 : ℝ) = (2 * (‖z‖ ^ 2)⁻¹) * (‖z‖ ^ 2 / 2) := by
                  field_simp [(by positivity : ‖z‖ ^ 2 ≠ 0)]
              _ ≤ (2 * (‖z‖ ^ 2)⁻¹) * ‖(Complex.exp (Complex.I * (θ : ℂ))) ^ 2 - z ^ 2‖ := by
                  gcongr
          have hdiv_le : ‖z‖ ^ (-2 * (n : ℤ) - 4) /
              ‖(Complex.exp (Complex.I * (θ : ℂ))) ^ 2 - z ^ 2‖ ≤
              2 * ‖z‖ ^ (-2 * (n : ℤ) - 6) := by
            rw [div_eq_mul_inv]
            calc ‖z‖ ^ (-2 * (n : ℤ) - 4) *
                  (‖(Complex.exp (Complex.I * (θ : ℂ))) ^ 2 - z ^ 2‖)⁻¹
                ≤ ‖z‖ ^ (-2 * (n : ℤ) - 4) * (2 * ‖z‖ ^ (-2 : ℤ)) := by gcongr
              _ = 2 * ‖z‖ ^ (-2 * (n : ℤ) - 6) := by
                  rw [mul_left_comm, ← zpow_add₀ (by positivity : (‖z‖ : ℝ) ≠ 0)]; congr 2; ring
          calc ‖S.eval (Complex.exp (Complex.I * θ))⁻¹ * w (Complex.exp (Complex.I * θ))‖ * _
              ≤ ‖S.eval (Complex.exp (Complex.I * θ))⁻¹ * w (Complex.exp (Complex.I * θ))‖ *
                  (2 * ‖z‖ ^ (-2 * (n : ℤ) - 6)) := by gcongr
            _ = _ := by ring
      _ = (2 * ‖z‖ ^ (-2 * (n : ℤ) - 6)) * I0 := intervalIntegral.integral_const_mul _ _
  have h2pi : ‖(2 * Real.pi : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [hdiff, norm_mul, norm_mul, Complex.norm_ofNat, h2pi]
  calc 2 * ((2 * Real.pi)⁻¹ * ‖J‖)
      ≤ 2 * ((2 * Real.pi)⁻¹ * ((2 * ‖z‖ ^ (-2 * (n : ℤ) - 6)) * I0)) := by gcongr
    _ = 4 * (2 * Real.pi)⁻¹ * I0 * ‖z ^ (-2 * (n : ℤ) - 6)‖ := by rw [norm_zpow]; ring

end AssocHCauchy

/-! ### Continuous Extensions and Plemelj--Sokhotskii Jump of `assocH` -/

section AssocHBoundary

private lemma holderOn_sphere_poly_inv (p : Polynomial ℂ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ H : ℝ, ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1,
      ‖p.eval ζ⁻¹ - p.eval η⁻¹‖ ≤ H * ‖ζ - η‖ ^ α := by
  obtain ⟨Hp, hHp⟩ := Complex.holderOn_sphere_polynomial p hα hα1
  refine ⟨Hp, fun ζ hζ η hη ↦ ?_⟩
  have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  have hη1 : ‖η‖ = 1 := mem_sphere_zero_iff_norm.mp hη
  have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (by rw [hζ1]; exact zero_lt_one)
  have hη0 : η ≠ 0 := norm_pos_iff.mp (by rw [hη1]; exact zero_lt_one)
  have hζi : ζ⁻¹ ∈ sphere (0 : ℂ) 1 := by simp [hζ1]
  have hηi : η⁻¹ ∈ sphere (0 : ℂ) 1 := by simp [hη1]
  have hdist : ‖ζ⁻¹ - η⁻¹‖ = ‖ζ - η‖ := by
    rw [show ζ⁻¹ - η⁻¹ = (η - ζ) / (ζ * η) by field_simp [hζ0, hη0], norm_div, norm_mul,
      hζ1, hη1, mul_one, div_one, norm_sub_rev]
  simpa only [hdist] using hHp ζ⁻¹ hζi η⁻¹ hηi

private lemma holderOn_sphere_hS0 {w : ℂ → ℂ} {α H : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α)
    (s : ℤ) (n : ℕ) :
    ∃ Hs : ℝ, ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1,
      ‖hS0 w s n ζ - hS0 w s n η‖ ≤ Hs * ‖ζ - η‖ ^ α := by
  obtain ⟨H1, hH1⟩ := holderOn_sphere_poly_inv (polyS (circleMoment w) s n) hα hα1
  obtain ⟨H2, hH2⟩ := Complex.holderOn_sphere_mul hα hH1 hwH
  obtain ⟨H3, hH3⟩ := Complex.holderOn_sphere_zpow (-s - 2) hα hα1
  obtain ⟨Hs, hHs⟩ := Complex.holderOn_sphere_mul hα hH2 hH3
  exact ⟨Hs, fun ζ hζ η hη ↦ by simpa only [hS0_apply] using hHs ζ hζ η hη⟩

/-- Continuous interior extension $H_{n,+}(z; s)$ of `assocH w s n` to `Metric.closedBall 0 1`. -/
noncomputable def assocHPlus (w : ℂ → ℂ) (s : ℤ) (n : ℕ) (z : ℂ) : ℂ :=
  Complex.circleCauchyExtPlus (hS0 w s n) z + Complex.circleCauchyExtPlus (hS0 w s n) (-z)

/-- Definitional formula for `assocHPlus`. -/
theorem assocHPlus_def (w : ℂ → ℂ) (s : ℤ) (n : ℕ) :
    assocHPlus w s n = fun z ↦
      Complex.circleCauchyExtPlus (hS0 w s n) z + Complex.circleCauchyExtPlus (hS0 w s n) (-z) := by
  unfold assocHPlus; rfl

/-- Pointwise evaluation of `assocHPlus`. -/
@[simp, grind =] theorem assocHPlus_apply (w : ℂ → ℂ) (s : ℤ) (n : ℕ) (z : ℂ) :
    assocHPlus w s n z =
      Complex.circleCauchyExtPlus (hS0 w s n) z + Complex.circleCauchyExtPlus (hS0 w s n) (-z) := by
  unfold assocHPlus; rfl

/-- Continuous exterior extension $H_{n,-}(z; s)$ of `assocH w s n` to `(Metric.ball 0 1)ᶜ`. -/
noncomputable def assocHMinus (w : ℂ → ℂ) (s : ℤ) (n : ℕ) (z : ℂ) : ℂ :=
  Complex.circleCauchyExtMinus (hS0 w s n) z + Complex.circleCauchyExtMinus (hS0 w s n) (-z)

/-- Definitional formula for `assocHMinus`. -/
theorem assocHMinus_def (w : ℂ → ℂ) (s : ℤ) (n : ℕ) :
    assocHMinus w s n = fun z ↦
      Complex.circleCauchyExtMinus (hS0 w s n) z +
        Complex.circleCauchyExtMinus (hS0 w s n) (-z) := by
  unfold assocHMinus; rfl

/-- Pointwise evaluation of `assocHMinus`. -/
@[simp, grind =] theorem assocHMinus_apply (w : ℂ → ℂ) (s : ℤ) (n : ℕ) (z : ℂ) :
    assocHMinus w s n z =
      Complex.circleCauchyExtMinus (hS0 w s n) z +
        Complex.circleCauchyExtMinus (hS0 w s n) (-z) := by
  unfold assocHMinus; rfl

/-- Continuity of `assocHPlus w s n` on `Metric.closedBall 0 1`. -/
theorem continuousOn_assocHPlus {w : ℂ → ℂ} {α H : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α)
    (s : ℤ) (n : ℕ) :
    ContinuousOn (assocHPlus w s n) (closedBall (0 : ℂ) 1) := by
  obtain ⟨Hs, hHs⟩ := holderOn_sphere_hS0 hα hα1 hwH s n
  have h1 := Complex.continuousOn_circleCauchyExtPlus hα hα1 hHs
  exact h1.add (h1.comp continuous_neg.continuousOn fun z hz ↦ by
    simpa [mem_closedBall_zero_iff] using hz)

/-- Agreement `assocHPlus w s n = assocH w s n` on `Metric.ball 0 1`. -/
theorem eqOn_assocHPlus {w : ℂ → ℂ} {α H : ℝ} (hα : 0 < α)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α)
    (s : ℤ) (n : ℕ) :
    Set.EqOn (assocHPlus w s n) (assocH w s n) (ball (0 : ℂ) 1) := by
  have hw := circleIntegrable_of_holder hα hwH
  intro z hz; have hlt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [assocHPlus_apply, Complex.circleCauchyExtPlus_of_norm_lt_one _ hlt,
    Complex.circleCauchyExtPlus_of_norm_lt_one _ (by simpa using hlt),
    assocH_eq_circleCauchyTransform_add_alt hw s n (by simp [hlt.ne])]

/-- Continuity of `assocHMinus w s n` on `(Metric.ball 0 1)ᶜ`. -/
theorem continuousOn_assocHMinus {w : ℂ → ℂ} {α H : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α)
    (s : ℤ) (n : ℕ) :
    ContinuousOn (assocHMinus w s n) (ball (0 : ℂ) 1)ᶜ := by
  obtain ⟨Hs, hHs⟩ := holderOn_sphere_hS0 hα hα1 hwH s n
  have h1 := Complex.continuousOn_circleCauchyExtMinus hα hα1 hHs
  exact h1.add (h1.comp continuous_neg.continuousOn fun z hz ↦ by
    simpa [mem_compl_iff, mem_ball_zero_iff] using hz)

/-- Agreement `assocHMinus w s n = assocH w s n` on `(Metric.closedBall 0 1)ᶜ`. -/
theorem eqOn_assocHMinus {w : ℂ → ℂ} {α H : ℝ} (hα : 0 < α)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α)
    (s : ℤ) (n : ℕ) :
    Set.EqOn (assocHMinus w s n) (assocH w s n) (closedBall (0 : ℂ) 1)ᶜ := by
  have hw := circleIntegrable_of_holder hα hwH
  intro z hz; rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz
  rw [assocHMinus_apply, Complex.circleCauchyExtMinus_of_one_lt_norm _ hz,
    Complex.circleCauchyExtMinus_of_one_lt_norm _ (by simpa using hz),
    assocH_eq_circleCauchyTransform_add_alt hw s n (by simp [hz.ne'])]

/-- Pointwise Plemelj--Sokhotskii additive jump formula for `assocH` on `Metric.sphere 0 1`. -/
theorem assocHPlus_sub_assocHMinus {w : ℂ → ℂ} {α H : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hwH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖w ζ - w η‖ ≤ H * ‖ζ - η‖ ^ α)
    (s : ℤ) (n : ℕ) {η : ℂ} (hη : η ∈ sphere (0 : ℂ) 1) :
    assocHPlus w s n η - assocHMinus w s n η = η ^ (-s - 2) *
      ((polyS (circleMoment w) s n).eval η⁻¹ * w η +
        (-1 : ℂ) ^ s * (polyS (circleMoment w) s n).eval (-η)⁻¹ * w (-η)) := by
  obtain ⟨Hs, hHs⟩ := holderOn_sphere_hS0 hα hα1 hwH s n
  have hη1 : ‖η‖ = 1 := mem_sphere_zero_iff_norm.mp hη
  have hneg : -η ∈ sphere (0 : ℂ) 1 := by simpa [mem_sphere_zero_iff_norm] using hη1
  have hneg1 : ‖-η‖ = 1 := mem_sphere_zero_iff_norm.mp hneg
  have hj1 := Complex.circleCauchyBdryPlus_sub_circleCauchyBdryMinus hα hα1 hHs hη
  have hj2 := Complex.circleCauchyBdryPlus_sub_circleCauchyBdryMinus hα hα1 hHs hneg
  have hsub : assocHPlus w s n η - assocHMinus w s n η = hS0 w s n η + hS0 w s n (-η) := by
    rw [assocHPlus_apply, assocHMinus_apply,
      Complex.circleCauchyExtPlus_of_one_le_norm _ hη1.ge,
      Complex.circleCauchyExtPlus_of_one_le_norm _ hneg1.ge,
      Complex.circleCauchyExtMinus_of_norm_le_one _ hη1.le,
      Complex.circleCauchyExtMinus_of_norm_le_one _ hneg1.le]
    linear_combination hj1 + hj2
  have hpow : (-η) ^ (-s - 2) = (-1 : ℂ) ^ s * η ^ (-s - 2) := by
    have h1 : (-1 : ℂ) ^ (-s) = (-1 : ℂ) ^ s := by rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
    have h2 : (-1 : ℂ) ^ (-2 : ℤ) = 1 := Even.neg_one_zpow ⟨-1, by omega⟩
    rw [neg_eq_neg_one_mul, mul_zpow, show -s - 2 = -s + (-2 : ℤ) by ring,
      zpow_add₀ (by norm_num), h1, h2, mul_one, show -s + (-2 : ℤ) = -s - 2 by ring]
  rw [hsub, hS0_apply, hS0_apply, hpow]; ring

end AssocHBoundary

end Papers.arxiv_2607_00231
