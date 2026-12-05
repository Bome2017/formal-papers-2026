module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Power, "Robustness of random-walk
   Metropolis for steep potentials", arXiv:2608.20279, https://arxiv.org/abs/2608.20279v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20279.ExamplesPower

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Affine Curvature Growth, Exponential Potential $\cosh(\|x\|)$, and Nonconvex Perturbations

Formalization of Sections 3.4 and 3.5 of Sam Power,
*Robustness of random-walk Metropolis for steep potentials* (`arXiv:2608.20279`):

- **Section 3.4 (Affine curvature growth & exponential potential)**:
  - Exact closed-form localization constant for $(L_0, L_1)$-smooth profiles
    $$\mathcal{K}^{(c)}_{d,\sigma}(L_0 + L_1 \cdot) =
      c\,\varphi\bigl(L_1 \sigma \sqrt{c d}\bigr)\,\max\{L_0 d \sigma^2,\, L_1 d \sigma\}$$
    (`scaledLocalizationConst_affine_eq`).
  - Explicit step-size threshold $\eta_c = \min\{c^{-1/2}, (4 c (\exp 1 - 2))^{-1}\}$ ensuring
    $\mathcal{K}^{(c)}_{d,\sigma} \le 1/4$ at $\sigma = \eta \min\{(L_0 d)^{-1/2}, (L_1 d)^{-1}\}$
    (`scaledLocalizationConst_affine_le_quarter`) and uniform RWM acceptance
    (`l0l1_acceptance_bound`).
  - Concrete exponential potential $U(x) = \cosh(\|x\|)$ (`coshNormPotential`), proving
    $\|\nabla^2 U(x)\|_{\mathrm{op}} \le \sqrt{1 + \|\nabla U(x)\|^2} \le 1 + \|\nabla U(x)\|$
    (`isL0L1Smooth_coshNormPotential`) and uniform acceptance at $\sigma = \eta / d$
    (`coshNormPotential_acceptance_bound`).
- **Section 3.5 (Bounded-force, nonconvex perturbations)**:
  - Stability of $G$-smoothness and $(L_0, L_1)$-smoothness under $C^2$ perturbations $W$ with
    $\sup_x \|\nabla W(x)\| \le B_0$ and $\sup_x \|\nabla^2 W(x)\|_{\mathrm{op}} \le B_1$, yielding
    $\widetilde{G}(s) = B_1 + G(s + B_0)$ (`isCurvatureForceSmooth_add_of_bounded_deriv`,
    `isL0L1Smooth_add_of_bounded_deriv`).
  - Concrete nonconvex oscillatory potential $U(x) = p^{-1} \|x\|^p + a \cos(\langle v, x \rangle)$
    ($p > 2, a > 0, \|v\| = 1$), proving negative Hessian curvature $-a$ at the origin in
    direction $v$ and nonconvexity (`oscillatoryPowerPotential_hessian_origin_dir`,
    `not_convexOn_oscillatoryPowerPotential`), $(L_{0, p, a}, L_{\beta, p}, \beta)$-smoothness with
    $L_{0, p, a} = a + (p - 1) a^\beta$ and $L_{\beta, p} = p - 1$
    (`isCurvatureForceSmooth_oscillatoryPowerPotential`), and uniform acceptance at scale
    $\sigma \asymp d^{-(p - 1)/p}$ (`oscillatoryPowerPotential_acceptance_bound`).

## Main declarations

- `scaledLocalizationConst_affine_eq`: exact affine $\mathcal{K}^{(c)}_{d,\sigma}$.
- `affineThresholdEta`, `scaledLocalizationConst_affine_le_quarter`, `l0l1_acceptance_bound`.
- `coshNormPotential`, `isL0L1Smooth_coshNormPotential`, `coshNormPotential_acceptance_bound`.
- `isCurvatureForceSmooth_add_of_bounded_deriv`, `isL0L1Smooth_add_of_bounded_deriv`.
- `oscillatoryPowerPotential`, `oscillatoryPowerPotential_hessian_origin_dir`,
  `not_convexOn_oscillatoryPowerPotential`, `isCurvatureForceSmooth_oscillatoryPowerPotential`,
  `oscillatoryPowerPotential_acceptance_bound`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2608_20279

/-! ### Section 3.4: Exact affine localization constant and threshold $\eta_c$ -/

/-- Integral representation $\varphi(u) = \int_0^1 (1 - t) e^{u t}\,dt$ for $u \ge 0$. -/
theorem varPhi_integral_eq {u : ℝ} (hu : 0 ≤ u) :
    varPhi u = ∫ t in (0 : ℝ)..1, (1 - t) * Real.exp (u * t) := by
  have h1 := averagedProfile_affine_eq (L₀ := 1) (L₁ := 1) (r := u) (s := 0)
    zero_le_one zero_lt_one hu le_rfl
  rw [averagedProfile_def] at h1
  have hcongr : ∫ t in (0 : ℝ)..1,
      (1 - t) * (1 + 1 * comparisonFlow (fun x ↦ 1 + 1 * x) (t * u) 0) =
      ∫ t in (0 : ℝ)..1, (1 - t) * Real.exp (u * t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    congr 1
    rw [affine_comp_comparisonFlow zero_le_one zero_lt_one (mul_nonneg ht.1 hu) le_rfl]
    norm_num; ring
  rw [hcongr] at h1
  simp only [one_mul, mul_zero, add_zero] at h1
  linarith

/-- Monotonicity of $\varphi$ on $[0, \infty)$. -/
theorem varPhi_mono {u₁ u₂ : ℝ} (hu1 : 0 ≤ u₁) (hle : u₁ ≤ u₂) :
    varPhi u₁ ≤ varPhi u₂ := by
  rw [varPhi_integral_eq hu1, varPhi_integral_eq (hu1.trans hle)]
  refine intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
    fun t ht ↦ ?_
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hexp : Real.exp (u₁ * t) ≤ Real.exp (u₂ * t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle ht.1)
  exact mul_le_mul_of_nonneg_left hexp h1t

/-- Positivity of $\varphi(u)$ for all $u \ge 0$. -/
theorem varPhi_pos {u : ℝ} (hu : 0 ≤ u) : 0 < varPhi u := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · norm_num
  · rw [varPhi_of_ne_zero hpos.ne']
    have hlt := Real.add_one_lt_exp hpos.ne'
    exact div_pos (by linarith) (sq_pos_of_pos hpos)

/-- Exact evaluation $\varphi(1) = \exp(1) - 2$. -/
theorem varPhi_one : varPhi 1 = Real.exp 1 - 2 := by
  rw [varPhi_of_ne_zero one_ne_zero]
  norm_num; ring

/-- Positivity $\exp(1) - 2 > 0$. -/
theorem exp_one_sub_two_pos : 0 < Real.exp 1 - 2 := by
  have hlt := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
  linarith

/-- **Exact affine localization constant (§3.4)**: for $d \ge 1$, $L_0 \ge 0$, $L_1 > 0$,
$c > 0$, and $\sigma > 0$,
$$\mathcal{K}^{(c)}_{d,\sigma}(L_0 + L_1 \cdot) =
  c\,\varphi\bigl(L_1 \sigma \sqrt{c d}\bigr)\,\max\{L_0 d \sigma^2,\, L_1 d \sigma\}.$$ -/
theorem scaledLocalizationConst_affine_eq {d : ℕ} (hd : 1 ≤ d) {L₀ L₁ c σ : ℝ}
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 < L₁) (hc : 0 < c) (hσ : 0 < σ) :
    scaledLocalizationConst c d σ (fun s ↦ L₀ + L₁ * s) =
      c * varPhi (L₁ * σ * Real.sqrt (c * d)) * max (L₀ * d * σ ^ 2) (L₁ * d * σ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  let r := σ * Real.sqrt (c * d)
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hr_sq : r ^ 2 = c * d * σ ^ 2 := by
    dsimp only [r]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hphi_pos : 0 < c * varPhi (L₁ * r) := mul_pos hc (varPhi_pos (by positivity))
  have hvp_nn : 0 ≤ 2 * varPhi (L₁ * r) :=
    mul_nonneg zero_le_two (varPhi_pos (by positivity)).le
  let M := max (L₀ * d * σ ^ 2) (L₁ * d * σ)
  have hM_nn : 0 ≤ M := le_max_of_le_left (by positivity)
  have hterm_eq : ∀ s : ℝ, 0 ≤ s →
      r ^ 2 / 2 * (averagedProfile (fun u ↦ L₀ + L₁ * u) r s / (1 + σ * s)) =
        c * varPhi (L₁ * r) *
          ((L₀ * d * σ ^ 2 + (L₁ * d * σ) * (σ * s)) / (1 + σ * s)) := fun s hs ↦ by
    rw [averagedProfile_affine_eq hL₀ hL₁ hr_pos.le hs, hr_sq]
    ring
  have hbdd : BddAbove
      ((fun s : ℝ ↦ averagedProfile (fun u ↦ L₀ + L₁ * u) r s / (1 + σ * s)) '' Ici 0) := by
    refine ⟨2 * varPhi (L₁ * r) * max L₀ (L₁ / σ), ?_⟩
    rintro _ ⟨s, (hs : 0 ≤ s), rfl⟩
    dsimp only
    rw [averagedProfile_affine_eq hL₀ hL₁ hr_pos.le hs, div_le_iff₀ (by positivity)]
    have hA : L₀ ≤ max L₀ (L₁ / σ) := le_max_left _ _
    have hB : L₁ ≤ max L₀ (L₁ / σ) * σ := (div_le_iff₀ hσ).mp (le_max_right _ _)
    have hlin : L₀ + L₁ * s ≤ max L₀ (L₁ / σ) * (1 + σ * s) := by nlinarith
    calc 2 * varPhi (L₁ * r) * (L₀ + L₁ * s)
        ≤ 2 * varPhi (L₁ * r) * (max L₀ (L₁ / σ) * (1 + σ * s)) :=
          mul_le_mul_of_nonneg_left hlin hvp_nn
      _ = 2 * varPhi (L₁ * r) * max L₀ (L₁ / σ) * (1 + σ * s) := by ring
  rw [scaledLocalizationConst_def, localizationConst_def, mul_assoc L₁ σ]
  change r ^ 2 / 2 *
      sSup ((fun s : ℝ ↦ averagedProfile (fun u ↦ L₀ + L₁ * u) r s / (1 + σ * s)) '' Ici 0) =
    c * varPhi (L₁ * r) * M
  apply le_antisymm
  · have hsup_le :
        sSup ((fun s : ℝ ↦ averagedProfile (fun u ↦ L₀ + L₁ * u) r s / (1 + σ * s)) '' Ici 0) ≤
          2 * varPhi (L₁ * r) * (M / (d * σ ^ 2)) := by
      refine csSup_le ⟨averagedProfile (fun u ↦ L₀ + L₁ * u) r 0 / (1 + σ * 0), 0, le_rfl, rfl⟩ ?_
      rintro _ ⟨s, (hs : 0 ≤ s), rfl⟩
      dsimp only
      rw [averagedProfile_affine_eq hL₀ hL₁ hr_pos.le hs, div_le_iff₀ (by positivity)]
      have h1 : L₀ * d * σ ^ 2 ≤ M := le_max_left _ _
      have h2 : L₁ * d * σ ≤ M := le_max_right _ _
      have hlin_M : L₀ * d * σ ^ 2 + (L₁ * d * σ) * (σ * s) ≤ M * (1 + σ * s) := by
        nlinarith [mul_nonneg hσ.le hs]
      have hnum : (L₀ + L₁ * s) * (d * σ ^ 2) ≤ M * (1 + σ * s) := by
        calc (L₀ + L₁ * s) * (d * σ ^ 2)
            = L₀ * d * σ ^ 2 + (L₁ * d * σ) * (σ * s) := by ring
          _ ≤ M * (1 + σ * s) := hlin_M
      have hden_pos : 0 < d * σ ^ 2 := by positivity
      have hdiv_le : L₀ + L₁ * s ≤ M / (d * σ ^ 2) * (1 + σ * s) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
        exact hnum
      calc 2 * varPhi (L₁ * r) * (L₀ + L₁ * s)
          ≤ 2 * varPhi (L₁ * r) * (M / (d * σ ^ 2) * (1 + σ * s)) :=
            mul_le_mul_of_nonneg_left hdiv_le hvp_nn
        _ = 2 * varPhi (L₁ * r) * (M / (d * σ ^ 2)) * (1 + σ * s) := by ring
    calc r ^ 2 / 2 *
          sSup ((fun s : ℝ ↦ averagedProfile (fun u ↦ L₀ + L₁ * u) r s / (1 + σ * s)) '' Ici 0)
        ≤ r ^ 2 / 2 * (2 * varPhi (L₁ * r) * (M / (d * σ ^ 2))) :=
          mul_le_mul_of_nonneg_left hsup_le (by positivity)
      _ = c * varPhi (L₁ * r) * M := by
          rw [hr_sq]
          have hne : d * σ ^ 2 ≠ 0 := by positivity
          field_simp [hne]
  · have hM_le : M ≤ (c * varPhi (L₁ * r))⁻¹ *
        (r ^ 2 / 2 *
          sSup
            ((fun s : ℝ ↦ averagedProfile (fun u ↦ L₀ + L₁ * u) r s / (1 + σ * s)) '' Ici 0)) := by
      refine max_le ?_ ?_
      · have h0 := le_csSup hbdd ⟨(0 : ℝ), le_rfl, rfl⟩
        have hmul := mul_le_mul_of_nonneg_left h0 (show 0 ≤ r ^ 2 / 2 by positivity)
        rw [hterm_eq 0 le_rfl] at hmul
        simp only [mul_zero, add_zero, div_one] at hmul
        rw [le_inv_mul_iff₀ hphi_pos]
        exact hmul
      · by_contra hlt
        push Not at hlt
        set S :=
          sSup ((fun s : ℝ ↦ averagedProfile (fun u ↦ L₀ + L₁ * u) r s / (1 + σ * s)) '' Ici 0)
        set T := (c * varPhi (L₁ * r))⁻¹ * (r ^ 2 / 2 * S)
        have hT_lt : T < L₁ * d * σ := hlt
        have hgap : 0 < L₁ * d * σ - T := sub_pos.mpr hT_lt
        have hT_nn : 0 ≤ T := by
          dsimp only [T, S]
          have h0_nn : 0 ≤ averagedProfile (fun u ↦ L₀ + L₁ * u) r 0 / (1 + σ * 0) :=
            div_nonneg
              (averagedProfile_nonneg (isCurvatureProfile_affine hL₀ hL₁.le) hr_pos.le le_rfl)
              (by positivity)
          exact mul_nonneg (inv_nonneg.mpr hphi_pos.le)
            (mul_nonneg (by positivity) (h0_nn.trans (le_csSup hbdd ⟨0, le_rfl, rfl⟩)))
        let s₀ : ℝ := (T + 1) / (σ * (L₁ * d * σ - T))
        have hs₀_pos : 0 < s₀ := by dsimp only [s₀]; positivity
        have hs₀_mem := le_csSup hbdd ⟨s₀, hs₀_pos.le, rfl⟩
        have hmul := mul_le_mul_of_nonneg_left hs₀_mem (show 0 ≤ r ^ 2 / 2 by positivity)
        rw [hterm_eq s₀ hs₀_pos.le] at hmul
        have hT_eq : c * varPhi (L₁ * r) * T = r ^ 2 / 2 * S := by
          dsimp only [T]
          rw [mul_inv_cancel_left₀ hphi_pos.ne']
        rw [← hT_eq] at hmul
        have hquot : T < (L₀ * d * σ ^ 2 + (L₁ * d * σ) * (σ * s₀)) / (1 + σ * s₀) := by
          rw [lt_div_iff₀ (by positivity)]
          have hcancel : σ * s₀ * (L₁ * d * σ - T) = T + 1 := by
            dsimp only [s₀]
            field_simp [hσ.ne', hgap.ne']
            exact div_self (by linarith)
          have hcancel' : L₁ * d * σ * (σ * s₀) - T * (σ * s₀) = T + 1 := by
            linear_combination hcancel
          have hrhs : T * (1 + σ * s₀) = T + T * (σ * s₀) := by ring
          have hL₀_nn : 0 ≤ L₀ * d * σ ^ 2 := by positivity
          linarith
        nlinarith
    exact (mul_le_mul_of_nonneg_left hM_le hphi_pos.le).trans_eq
      (mul_inv_cancel_left₀ hphi_pos.ne' _)

/-- Explicit numerical prefactor $\eta_c := \min\{c^{-1/2}, (4 c (\exp 1 - 2))^{-1}\}$
guaranteeing $\mathcal{K}^{(c)}_{d,\sigma} \le 1/4$ for $(L_0, L_1)$-smooth potentials (§3.4). -/
noncomputable def affineThresholdEta (c : ℝ) : ℝ :=
  min (c ^ (-(1 / 2 : ℝ))) (1 / (4 * c * (Real.exp 1 - 2)))

/-- Positivity of `affineThresholdEta c` for $c > 0$. -/
theorem affineThresholdEta_pos {c : ℝ} (hc : 0 < c) : 0 < affineThresholdEta c := by
  have he := exp_one_sub_two_pos
  dsimp only [affineThresholdEta]
  exact lt_min (Real.rpow_pos_of_pos hc _) (by positivity)

/-- **Affine localization threshold (§3.4)**: for $d \ge 1$, $L_0 > 0$, $L_1 > 0$, $c \ge 1$, and
$0 < \eta \le \eta_c$, the step size $\sigma = \eta \min\{(L_0 d)^{-1/2}, (L_1 d)^{-1}\}$ satisfies
$\mathcal{K}^{(c)}_{d,\sigma}(L_0 + L_1 \cdot) \le 1/4$. -/
theorem scaledLocalizationConst_affine_le_quarter {d : ℕ} (hd : 1 ≤ d) {L₀ L₁ c η : ℝ}
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hc : 1 ≤ c) (hη0 : 0 < η) (hη : η ≤ affineThresholdEta c) :
    let σ := η * min ((L₀ * d) ^ (-(1 / 2 : ℝ))) ((L₁ * d)⁻¹)
    scaledLocalizationConst c d σ (fun s ↦ L₀ + L₁ * s) ≤ 1 / 4 := by
  intro σ
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ge1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hc_pos : 0 < c := zero_lt_one.trans_le hc
  have hσ_pos : 0 < σ := by
    dsimp only [σ]
    exact mul_pos hη0 (lt_min (Real.rpow_pos_of_pos (by positivity) _) (by positivity))
  have hη_le_csqrt : η ≤ c ^ (-(1 / 2 : ℝ)) := hη.trans (min_le_left _ _)
  have hη_le_exp : η ≤ 1 / (4 * c * (Real.exp 1 - 2)) := hη.trans (min_le_right _ _)
  have hη_le_one : η ≤ 1 := by
    have hc_rpow : c ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hc (by norm_num)
    exact hη_le_csqrt.trans hc_rpow
  have hL₀_term : L₀ * d * σ ^ 2 ≤ η := by
    have hσ_le : σ ≤ η * (L₀ * d) ^ (-(1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) hη0.le
    have hσ_sq : σ ^ 2 ≤ η ^ 2 * (L₀ * d)⁻¹ := by
      calc σ ^ 2 ≤ (η * (L₀ * d) ^ (-(1 / 2 : ℝ))) ^ 2 :=
            sq_le_sq.mpr (by rw [abs_of_pos hσ_pos, abs_of_nonneg (by positivity)]; exact hσ_le)
        _ = η ^ 2 * ((L₀ * d) ^ (-(1 / 2 : ℝ))) ^ 2 := mul_pow _ _ _
        _ = η ^ 2 * (L₀ * d)⁻¹ := by
            rw [← Real.rpow_natCast ((L₀ * d) ^ (-(1 / 2 : ℝ))) 2,
              ← Real.rpow_mul (by positivity)]
            norm_num [Real.rpow_neg_one]
    have h1 : L₀ * d * σ ^ 2 ≤ η ^ 2 := by
      calc L₀ * d * σ ^ 2 ≤ L₀ * d * (η ^ 2 * (L₀ * d)⁻¹) :=
            mul_le_mul_of_nonneg_left hσ_sq (by positivity)
        _ = η ^ 2 := by
            have hne : L₀ * (d : ℝ) ≠ 0 := by positivity
            field_simp [hne]
    nlinarith
  have hL₁_term : L₁ * d * σ ≤ η := by
    have hσ_le : σ ≤ η * (L₁ * d)⁻¹ :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hη0.le
    calc L₁ * d * σ ≤ L₁ * d * (η * (L₁ * d)⁻¹) :=
          mul_le_mul_of_nonneg_left hσ_le (by positivity)
      _ = η := by
          have hne : L₁ * (d : ℝ) ≠ 0 := by positivity
          field_simp [hne]
  have harg_le1 : L₁ * σ * Real.sqrt (c * d) ≤ 1 := by
    have hsqrt_le : Real.sqrt (c * d) ≤ Real.sqrt c * (d : ℝ) := by
      rw [Real.sqrt_mul hc_pos.le]
      have hsqd : Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
        calc Real.sqrt (d : ℝ) ≤ Real.sqrt ((d : ℝ) ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith)
          _ = (d : ℝ) := Real.sqrt_sq hd_pos.le
      exact mul_le_mul_of_nonneg_left hsqd (Real.sqrt_nonneg c)
    have hcsqrt : c ^ (-(1 / 2 : ℝ)) * Real.sqrt c = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hc_pos]
      norm_num
    calc L₁ * σ * Real.sqrt (c * d)
        ≤ L₁ * σ * (Real.sqrt c * (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      _ = (L₁ * d * σ) * Real.sqrt c := by ring
      _ ≤ η * Real.sqrt c := mul_le_mul_of_nonneg_right hL₁_term (Real.sqrt_nonneg c)
      _ ≤ c ^ (-(1 / 2 : ℝ)) * Real.sqrt c :=
          mul_le_mul_of_nonneg_right hη_le_csqrt (Real.sqrt_nonneg c)
      _ = 1 := hcsqrt
  rw [scaledLocalizationConst_affine_eq hd hL₀.le hL₁ hc_pos hσ_pos]
  have hvp_le : varPhi (L₁ * σ * Real.sqrt (c * d)) ≤ Real.exp 1 - 2 := by
    rw [← varPhi_one]
    exact varPhi_mono (by positivity) harg_le1
  have hmax_le : max (L₀ * d * σ ^ 2) (L₁ * d * σ) ≤ η := max_le hL₀_term hL₁_term
  have he := exp_one_sub_two_pos
  calc c * varPhi (L₁ * σ * Real.sqrt (c * d)) * max (L₀ * d * σ ^ 2) (L₁ * d * σ)
      ≤ c * (Real.exp 1 - 2) * η := by
        have h1 : c * varPhi (L₁ * σ * Real.sqrt (c * d)) ≤ c * (Real.exp 1 - 2) :=
          mul_le_mul_of_nonneg_left hvp_le hc_pos.le
        exact mul_le_mul h1 hmax_le (le_max_of_le_left (by positivity)) (by positivity)
    _ ≤ c * (Real.exp 1 - 2) * (1 / (4 * c * (Real.exp 1 - 2))) :=
        mul_le_mul_of_nonneg_left hη_le_exp (by positivity)
    _ = 1 / 4 := by
        field_simp [hc_pos.ne', he.ne']

/-- **Uniform acceptance bound for $(L_0, L_1)$-smooth potentials (§3.4)**: for $d \ge 2$,
$L_0, L_1 > 0$, $\delta \in (0, 1)$, and $0 < \eta \le \eta_{c_{d,\delta}}$, the step size
$\sigma = \eta \min\{(L_0 d)^{-1/2}, (L_1 d)^{-1}\}$ yields
$\underline{\alpha}_\sigma > \frac{1}{6}(1 - \delta)$. -/
theorem l0l1_acceptance_bound {d : ℕ} (hd : 2 ≤ d) {L₀ L₁ δ η : ℝ}
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁)
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsL0L1Smooth L₀ L₁ U)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hη0 : 0 < η) (hη : η ≤ affineThresholdEta (laurentMassartThreshold d δ)) :
    let σ := η * min ((L₀ * d) ^ (-(1 / 2 : ℝ))) ((L₁ * d)⁻¹)
    1 / 6 * (1 - δ) < rwmWorstCaseAccept U σ := by
  intro σ
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hc := one_lt_laurentMassartThreshold hd hδ0 hδ1
  have hK := scaledLocalizationConst_affine_le_quarter (by omega : 1 ≤ d) hL₀ hL₁ hc.le hη0 hη
  have hσ_pos : 0 < σ := by
    dsimp only [σ]
    exact mul_pos hη0 (lt_min (Real.rpow_pos_of_pos (by positivity) _) (by positivity))
  have hU_prof : IsCurvatureForceSmooth (fun s ↦ L₀ + L₁ * s) U :=
    (isL0L1Smooth_iff_isCurvatureForceSmooth (L₀ := L₀) (L₁ := L₁) U).mp hU
  have hacc := acceptance_gt_one_sixth_of_le_quarter hd
    (isCurvatureProfile_affine hL₀.le hL₁.le) hU_prof hδ0 hδ1 hσ_pos hK
  exact hacc.1.trans_le hacc.2

/-! ### Exponential potential $U(x) = \cosh(\|x\|)$ (§3.4) -/

/-- The radial hyperbolic cosine potential $U(x) := \cosh(\|x\|)$ on a normed space $E$ (§3.4). -/
noncomputable def coshNormPotential {E : Type*} [NormedAddCommGroup E] (x : E) : ℝ :=
  Real.cosh ‖x‖

private noncomputable def coshCoeff1 (r : ℝ) : ℝ :=
  if r = 0 then 1 else Real.sinh r / r

private noncomputable def coshCoeff2 (r : ℝ) : ℝ :=
  if r = 0 then 1 / 3 else (r * Real.cosh r - Real.sinh r) / r ^ 3

private lemma abs_sinh_sub_self_le {r : ℝ} (hr : 0 ≤ r) :
    |Real.sinh r - r| ≤ 1 / 2 * r ^ 2 * Real.cosh r := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp
  · have h1 : ∀ t : ℝ,
        HasDerivAt (fun u : ℝ ↦ Real.sinh u - u) (Real.cosh t - 1) t := fun t ↦ by
      convert (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t) using 1
      rfl
    obtain ⟨ξ₁, ⟨hξ₁0, hξ₁r⟩, hmvt1⟩ := exists_hasDerivAt_eq_slope
      (fun u : ℝ ↦ Real.sinh u - u) (fun t : ℝ ↦ Real.cosh t - 1) hr_pos
      (fun t _ ↦ (h1 t).continuousAt.continuousWithinAt)
      (fun t _ ↦ h1 t)
    simp only [Real.sinh_zero, sub_zero] at hmvt1
    rw [eq_div_iff hr_pos.ne'] at hmvt1
    have h2 : ∀ t : ℝ,
        HasDerivAt (fun u : ℝ ↦ Real.cosh u - 1) (Real.sinh t) t := fun t ↦
      (Real.hasDerivAt_cosh t).sub_const (1 : ℝ)
    obtain ⟨ξ₂, ⟨hξ₂0, hξ₂ξ₁⟩, hmvt2⟩ := exists_hasDerivAt_eq_slope
      (fun u : ℝ ↦ Real.cosh u - 1) Real.sinh hξ₁0
      (fun t _ ↦ (h2 t).continuousAt.continuousWithinAt)
      (fun t _ ↦ h2 t)
    simp only [Real.cosh_zero, sub_self, sub_zero] at hmvt2
    rw [eq_div_iff hξ₁0.ne'] at hmvt2
    have hsinh_nn : 0 ≤ Real.sinh ξ₂ := Real.sinh_nonneg_iff.mpr hξ₂0.le
    have hsinh_le : Real.sinh ξ₂ ≤ Real.cosh r := by
      calc Real.sinh ξ₂ ≤ Real.cosh ξ₂ := (Real.sinh_lt_cosh ξ₂).le
        _ ≤ Real.cosh r := Real.cosh_le_cosh.mpr (by
            rw [abs_of_pos hξ₂0, abs_of_pos hr_pos]; linarith)
    have hnonneg : 0 ≤ Real.sinh r - r := by
      rw [← hmvt1, ← hmvt2]
      exact mul_nonneg (mul_nonneg hsinh_nn hξ₁0.le) hr_pos.le
    rw [abs_of_nonneg hnonneg]
    let φ : ℝ → ℝ := fun u ↦ Real.sinh u - u - 1 / 2 * u ^ 2 * Real.cosh r
    have hφ_deriv : ∀ u : ℝ, HasDerivAt φ (Real.cosh u - 1 - u * Real.cosh r) u := fun u ↦ by
      have ha := (Real.hasDerivAt_sinh u).sub (hasDerivAt_id u)
      have hb : HasDerivAt (fun y : ℝ ↦ 1 / 2 * y ^ 2 * Real.cosh r)
          (1 / 2 * (2 * u ^ 1) * Real.cosh r) u := by
        convert (hasDerivAt_pow 2 u).const_mul (1 / 2 * Real.cosh r) using 1
        · funext y; ring
        · norm_num; ring
      refine ((ha.sub hb).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
      · dsimp only [φ, Pi.sub_apply, id_eq]
      · ring
    obtain ⟨η, ⟨hη0, hηr⟩, hmvtφ⟩ := exists_hasDerivAt_eq_slope φ
      (fun u ↦ Real.cosh u - 1 - u * Real.cosh r) hr_pos
      (fun u _ ↦ (hφ_deriv u).continuousAt.continuousWithinAt)
      (fun u _ ↦ hφ_deriv u)
    dsimp only [φ] at hmvtφ
    simp only [Real.sinh_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_mul] at hmvtφ
    rw [eq_div_iff hr_pos.ne'] at hmvtφ
    obtain ⟨ζ, ⟨hζ0, hζη⟩, hmvtζ⟩ := exists_hasDerivAt_eq_slope
      (fun u : ℝ ↦ Real.cosh u - 1) Real.sinh hη0
      (fun t _ ↦ (h2 t).continuousAt.continuousWithinAt)
      (fun t _ ↦ h2 t)
    simp only [Real.cosh_zero, sub_self, sub_zero] at hmvtζ
    rw [eq_div_iff hη0.ne'] at hmvtζ
    have hζ_le : Real.sinh ζ ≤ Real.cosh r :=
      (Real.sinh_lt_cosh ζ).le.trans (Real.cosh_le_cosh.mpr (by
        rw [abs_of_pos hζ0, abs_of_pos hr_pos]; linarith))
    have hφ'_le : Real.cosh η - 1 - η * Real.cosh r ≤ 0 := by
      rw [← hmvtζ]
      nlinarith [Real.sinh_nonneg_iff.mpr hζ0.le]
    have hφr_le : Real.sinh r - r - 1 / 2 * r ^ 2 * Real.cosh r ≤ 0 := by
      rw [← hmvtφ]
      exact mul_nonpos_of_nonpos_of_nonneg hφ'_le hr_pos.le
    linarith

private lemma abs_rcosh_sub_sinh_sub_third_le {r : ℝ} (hr : 0 ≤ r) :
    |r * Real.cosh r - Real.sinh r - 1 / 3 * r ^ 3| ≤ 3 * r ^ 4 * Real.cosh r := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp
  · let g : ℝ → ℝ := fun u ↦ u * Real.cosh u - Real.sinh u - 1 / 3 * u ^ 3
    let g' : ℝ → ℝ := fun u ↦ u * Real.sinh u - u ^ 2
    let g'' : ℝ → ℝ := fun u ↦ Real.sinh u + u * Real.cosh u - 2 * u
    let g''' : ℝ → ℝ := fun u ↦ 2 * (Real.cosh u - 1) + u * Real.sinh u
    have hg1 : ∀ u : ℝ, HasDerivAt g (g' u) u := fun u ↦ by
      have h1 := ((hasDerivAt_id u).mul (Real.hasDerivAt_cosh u)).sub (Real.hasDerivAt_sinh u)
      have h2 := ((hasDerivAt_pow 3 u).const_mul (1 / 3 : ℝ))
      refine ((h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
      · dsimp only [g, Pi.sub_apply, Pi.mul_apply, id_eq]
      · dsimp only [g', id_eq]; norm_num; ring
    have hg2 : ∀ u : ℝ, HasDerivAt g' (g'' u) u := fun u ↦ by
      have h1 := ((hasDerivAt_id u).mul (Real.hasDerivAt_sinh u)).sub (hasDerivAt_pow 2 u)
      refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
      · dsimp only [g', Pi.sub_apply, Pi.mul_apply, id_eq]
      · dsimp only [g'', id_eq]; norm_num
    have hg3 : ∀ u : ℝ, HasDerivAt g'' (g''' u) u := fun u ↦ by
      have h1 := (Real.hasDerivAt_sinh u).add ((hasDerivAt_id u).mul (Real.hasDerivAt_cosh u))
      have h2 := (hasDerivAt_id u).const_mul (2 : ℝ)
      refine ((h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
      · dsimp only [g'', Pi.sub_apply, Pi.add_apply, Pi.mul_apply, id_eq]
      · dsimp only [g''', id_eq]; ring
    obtain ⟨ξ₁, ⟨hξ₁0, hξ₁r⟩, hm1⟩ := exists_hasDerivAt_eq_slope g g' hr_pos
      (fun u _ ↦ (hg1 u).continuousAt.continuousWithinAt) (fun u _ ↦ hg1 u)
    obtain ⟨ξ₂, ⟨hξ₂0, hξ₂1⟩, hm2⟩ := exists_hasDerivAt_eq_slope g' g'' hξ₁0
      (fun u _ ↦ (hg2 u).continuousAt.continuousWithinAt) (fun u _ ↦ hg2 u)
    obtain ⟨ξ₃, ⟨hξ₃0, hξ₃2⟩, hm3⟩ := exists_hasDerivAt_eq_slope g'' g''' hξ₂0
      (fun u _ ↦ (hg3 u).continuousAt.continuousWithinAt) (fun u _ ↦ hg3 u)
    dsimp only [g, g', g''] at hm1 hm2 hm3
    simp only [zero_mul, Real.sinh_zero, sub_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at hm1 hm2 hm3
    rw [eq_div_iff hr_pos.ne'] at hm1
    rw [eq_div_iff hξ₁0.ne'] at hm2
    rw [eq_div_iff hξ₂0.ne'] at hm3
    have hcosh_sub : 0 ≤ Real.cosh ξ₃ - 1 ∧ Real.cosh ξ₃ - 1 ≤ ξ₃ * Real.cosh r := by
      have h1 : ∀ u : ℝ, HasDerivAt (fun v : ℝ ↦ Real.cosh v - 1) (Real.sinh u) u := fun u ↦
        (Real.hasDerivAt_cosh u).sub_const (1 : ℝ)
      obtain ⟨ζ, ⟨hζ0, hζ3⟩, hmζ⟩ := exists_hasDerivAt_eq_slope
        (fun v : ℝ ↦ Real.cosh v - 1) Real.sinh hξ₃0
        (fun u _ ↦ (h1 u).continuousAt.continuousWithinAt) (fun u _ ↦ h1 u)
      simp only [Real.cosh_zero, sub_self, sub_zero] at hmζ
      rw [eq_div_iff hξ₃0.ne'] at hmζ
      have hζ_le : Real.sinh ζ ≤ Real.cosh r :=
        (Real.sinh_lt_cosh ζ).le.trans (Real.cosh_le_cosh.mpr (by
          rw [abs_of_pos hζ0, abs_of_pos hr_pos]; linarith))
      rw [← hmζ]
      exact ⟨mul_nonneg (Real.sinh_nonneg_iff.mpr hζ0.le) hξ₃0.le,
        by nlinarith [Real.sinh_nonneg_iff.mpr hζ0.le]⟩
    have hξ₃_sinh : 0 ≤ ξ₃ * Real.sinh ξ₃ ∧ ξ₃ * Real.sinh ξ₃ ≤ r * Real.cosh r := by
      have hle : Real.sinh ξ₃ ≤ Real.cosh r :=
        (Real.sinh_lt_cosh ξ₃).le.trans (Real.cosh_le_cosh.mpr (by
          rw [abs_of_pos hξ₃0, abs_of_pos hr_pos]; linarith))
      exact ⟨mul_nonneg hξ₃0.le (Real.sinh_nonneg_iff.mpr hξ₃0.le),
        by nlinarith [Real.sinh_nonneg_iff.mpr hξ₃0.le]⟩
    have hg3_bound : 0 ≤ g''' ξ₃ ∧ g''' ξ₃ ≤ 3 * r * Real.cosh r := by
      dsimp only [g''']
      refine ⟨by linarith [hcosh_sub.1, hξ₃_sinh.1], ?_⟩
      nlinarith [hcosh_sub.2, hξ₃_sinh.2, Real.cosh_pos r]
    have hg_nn : 0 ≤ g r := by
      dsimp only [g]
      have h2_nn : 0 ≤ Real.sinh ξ₂ + ξ₂ * Real.cosh ξ₂ - 2 * ξ₂ := by
        rw [← hm3]; exact mul_nonneg hg3_bound.1 hξ₂0.le
      have h1_nn : 0 ≤ ξ₁ * Real.sinh ξ₁ - ξ₁ ^ 2 := by
        rw [← hm2]; exact mul_nonneg h2_nn hξ₁0.le
      rw [← hm1]; exact mul_nonneg h1_nn hr_pos.le
    have hg_ub : g r ≤ 3 * r ^ 4 * Real.cosh r := by
      dsimp only [g]
      have h2_ub : Real.sinh ξ₂ + ξ₂ * Real.cosh ξ₂ - 2 * ξ₂ ≤ 3 * r ^ 2 * Real.cosh r := by
        calc Real.sinh ξ₂ + ξ₂ * Real.cosh ξ₂ - 2 * ξ₂ = g''' ξ₃ * ξ₂ := hm3.symm
          _ ≤ (3 * r * Real.cosh r) * r :=
              mul_le_mul hg3_bound.2 (by linarith) hξ₂0.le (by positivity)
          _ = 3 * r ^ 2 * Real.cosh r := by ring
      have h1_ub : ξ₁ * Real.sinh ξ₁ - ξ₁ ^ 2 ≤ 3 * r ^ 3 * Real.cosh r := by
        calc ξ₁ * Real.sinh ξ₁ - ξ₁ ^ 2 = (Real.sinh ξ₂ + ξ₂ * Real.cosh ξ₂ - 2 * ξ₂) * ξ₁ :=
              hm2.symm
          _ ≤ (3 * r ^ 2 * Real.cosh r) * r :=
              mul_le_mul h2_ub (by linarith) hξ₁0.le (by positivity)
          _ = 3 * r ^ 3 * Real.cosh r := by ring
      calc r * Real.cosh r - Real.sinh r - 1 / 3 * r ^ 3 = (ξ₁ * Real.sinh ξ₁ - ξ₁ ^ 2) * r :=
            hm1.symm
        _ ≤ (3 * r ^ 3 * Real.cosh r) * r :=
            mul_le_mul h1_ub le_rfl hr_pos.le (by positivity)
        _ = 3 * r ^ 4 * Real.cosh r := by ring
    change |g r| ≤ 3 * r ^ 4 * Real.cosh r
    rw [abs_of_nonneg hg_nn]
    exact hg_ub

private lemma continuousAt_coshCoeff1_zero : ContinuousAt coshCoeff1 0 := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  let δ : ℝ := min 1 (2 * ε / Real.cosh 1)
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  refine ⟨δ, hδ, fun r hr ↦ ?_⟩
  rw [dist_zero_right, Real.norm_eq_abs] at hr
  rcases eq_or_ne r 0 with rfl | hr0
  · simp [hε]
  · have habs_pos : 0 < |r| := abs_pos.mpr hr0
    have habs_lt1 : |r| < 1 := hr.trans_le (min_le_left _ _)
    have heq : coshCoeff1 r - coshCoeff1 0 = (Real.sinh |r| - |r|) / |r| := by
      simp only [coshCoeff1, hr0, ↓reduceIte]
      rcases lt_trichotomy r 0 with hneg | rfl | hpos
      · rw [abs_of_neg hneg, Real.sinh_neg]
        field_simp [hneg.ne]; ring
      · exact absurd rfl hr0
      · rw [abs_of_pos hpos]
        field_simp [hpos.ne']
    rw [Real.dist_eq, heq, abs_div, abs_of_pos habs_pos, div_lt_iff₀ habs_pos]
    have hb := abs_sinh_sub_self_le habs_pos.le
    have hcosh_le : Real.cosh |r| ≤ Real.cosh 1 :=
      Real.cosh_le_cosh.mpr (by rw [abs_abs, abs_of_pos zero_lt_one]; exact habs_lt1.le)
    have hlt_eps : 1 / 2 * |r| * Real.cosh 1 < ε := by
      have hlt := hr.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ (Real.cosh_pos 1)] at hlt
      linarith
    calc |(Real.sinh |r| - |r|)|
        ≤ 1 / 2 * |r| ^ 2 * Real.cosh |r| := hb
      _ ≤ 1 / 2 * |r| ^ 2 * Real.cosh 1 := by gcongr
      _ = (1 / 2 * |r| * Real.cosh 1) * |r| := by ring
      _ < ε * |r| := mul_lt_mul_of_pos_right hlt_eps habs_pos

private lemma continuousAt_coshCoeff2_zero : ContinuousAt coshCoeff2 0 := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  let δ : ℝ := min 1 (ε / (3 * Real.cosh 1))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  refine ⟨δ, hδ, fun r hr ↦ ?_⟩
  rw [dist_zero_right, Real.norm_eq_abs] at hr
  rcases eq_or_ne r 0 with rfl | hr0
  · simp [hε]
  · have habs_pos : 0 < |r| := abs_pos.mpr hr0
    have habs_lt1 : |r| < 1 := hr.trans_le (min_le_left _ _)
    have heq : coshCoeff2 r - coshCoeff2 0 =
        (|r| * Real.cosh |r| - Real.sinh |r| - 1 / 3 * |r| ^ 3) / |r| ^ 3 := by
      simp only [coshCoeff2, hr0, ↓reduceIte]
      rcases lt_trichotomy r 0 with hneg | rfl | hpos
      · rw [abs_of_neg hneg, Real.cosh_neg, Real.sinh_neg]
        field_simp [hneg.ne]; ring
      · exact absurd rfl hr0
      · rw [abs_of_pos hpos]
        field_simp [hpos.ne']
    rw [Real.dist_eq, heq, abs_div, abs_of_pos (pow_pos habs_pos 3),
      div_lt_iff₀ (pow_pos habs_pos 3)]
    have hb := abs_rcosh_sub_sinh_sub_third_le habs_pos.le
    have hcosh_le : Real.cosh |r| ≤ Real.cosh 1 :=
      Real.cosh_le_cosh.mpr (by rw [abs_abs, abs_of_pos zero_lt_one]; exact habs_lt1.le)
    have hlt_eps : 3 * |r| * Real.cosh 1 < ε := by
      have hlt := hr.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ (by positivity)] at hlt
      linarith
    calc |(|r| * Real.cosh |r| - Real.sinh |r| - 1 / 3 * |r| ^ 3)|
        ≤ 3 * |r| ^ 4 * Real.cosh |r| := hb
      _ ≤ 3 * |r| ^ 4 * Real.cosh 1 := by gcongr
      _ = (3 * |r| * Real.cosh 1) * |r| ^ 3 := by ring
      _ < ε * |r| ^ 3 := mul_lt_mul_of_pos_right hlt_eps (pow_pos habs_pos 3)

private noncomputable def coshNormHessian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : E) : E →L[ℝ] (E →L[ℝ] ℝ) :=
  let I₂ : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  coshCoeff1 ‖x‖ • I₂ + coshCoeff2 ‖x‖ • ((I₂ x).smulRight (I₂ x))

private lemma hasFDerivAt_norm_of_ne_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E ↦ ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsq : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    have h2 : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
    rw [← h2, Nat.cast_smul_eq_nsmul]
    exact (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hsqrt := hsq.sqrt (sq_pos_of_pos hx_pos).ne'
  have heq : (fun y : E ↦ Real.sqrt (‖y‖ ^ 2)) = fun y : E ↦ ‖y‖ := by
    funext y; exact Real.sqrt_sq (norm_nonneg y)
  rw [heq, Real.sqrt_sq hx_pos.le] at hsqrt
  refine hsqrt.congr_fderiv ?_
  ext h
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  field_simp [hx_pos.ne']

private lemma hasFDerivAt_coshNormPotential {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : E) :
    HasFDerivAt (coshNormPotential (E := E)) (coshCoeff1 ‖x‖ • innerSL ℝ x) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [norm_zero, coshCoeff1, ↓reduceIte, map_zero, smul_zero]
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : E)
      (lt_min zero_lt_one (div_pos hc (mul_pos two_pos (Real.cosh_pos 1))))]
      with h hh
    rw [mem_ball_zero_iff] at hh
    simp only [coshNormPotential, zero_add, norm_zero, Real.cosh_zero,
      zero_apply, sub_zero, Real.norm_eq_abs]
    have h1 : ∀ u : ℝ, HasDerivAt (fun v : ℝ ↦ Real.cosh v - 1) (Real.sinh u) u :=
      fun u ↦ (Real.hasDerivAt_cosh u).sub_const (1 : ℝ)
    rcases eq_or_ne h 0 with rfl | hh0
    · simp
    · have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh0
      obtain ⟨ξ, ⟨hξ0, hξh⟩, hmvt⟩ := exists_hasDerivAt_eq_slope
        (fun v : ℝ ↦ Real.cosh v - 1) Real.sinh hh_pos
        (fun u _ ↦ (h1 u).continuousAt.continuousWithinAt)
        (fun u _ ↦ h1 u)
      simp only [Real.cosh_zero, sub_self, sub_zero] at hmvt
      rw [eq_div_iff hh_pos.ne'] at hmvt
      have hh_lt_one : ‖h‖ ≤ 1 := (hh.trans_le (min_le_left _ _)).le
      have hcosh_le : Real.cosh ξ ≤ Real.cosh 1 :=
        Real.cosh_le_cosh.mpr (by
          rw [abs_of_pos hξ0, abs_of_pos zero_lt_one]; linarith)
      have hnonneg : 0 ≤ Real.cosh ‖h‖ - 1 := by
        rw [← hmvt]; exact mul_nonneg (Real.sinh_nonneg_iff.mpr hξ0.le) hh_pos.le
      rw [abs_of_nonneg hnonneg, ← hmvt]
      have hsinh_sub := abs_sinh_sub_self_le hξ0.le
      have hlin_sinh : ξ ≤ Real.sinh ξ := by
        obtain ⟨ζ, _, hmζ⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh hξ0
          (fun u _ ↦ Real.continuous_sinh.continuousAt.continuousWithinAt)
          (fun u _ ↦ Real.hasDerivAt_sinh u)
        simp only [Real.sinh_zero, sub_zero] at hmζ
        rw [eq_div_iff hξ0.ne'] at hmζ
        nlinarith [Real.one_le_cosh ζ]
      rw [abs_of_nonneg (sub_nonneg.mpr hlin_sinh)] at hsinh_sub
      have hξ_sq : ξ ^ 2 ≤ ‖h‖ := by nlinarith
      have hsinh_le_c : Real.sinh ξ ≤ c := by
        have h1_le : (1 : ℝ) ≤ Real.cosh 1 := Real.one_le_cosh 1
        have hnorm_c : 2 * Real.cosh 1 * ‖h‖ ≤ c := by
          have hlt := (hh.trans_le (min_le_right _ _)).le
          rw [le_div_iff₀ (mul_pos two_pos (Real.cosh_pos 1))] at hlt
          linarith
        nlinarith
      exact mul_le_mul_of_nonneg_right hsinh_le_c hh_pos.le
  · have hnorm := hasFDerivAt_norm_of_ne_zero hx
    have hcomp := (Real.hasDerivAt_cosh ‖x‖).comp_hasFDerivAt x hnorm
    refine hcomp.congr_fderiv ?_
    ext h
    have hx_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    simp only [coshCoeff1, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hx_ne),
      smul_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp [hx_ne]

private lemma hasFDerivAt_fderiv_coshNormPotential {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : E) :
    HasFDerivAt (fun y : E ↦ coshCoeff1 ‖y‖ • innerSL ℝ y) (coshNormHessian x) x := by
  let I₂ : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  rcases eq_or_ne x 0 with rfl | hx
  · have h0 : coshNormHessian (0 : E) = I₂ := by
      simp [coshNormHessian, coshCoeff1, I₂]
    rw [h0, hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : E)
      (lt_min zero_lt_one (div_pos (mul_pos two_pos hc) (Real.cosh_pos 1)))]
      with h hh
    rw [mem_ball_zero_iff] at hh
    simp only [zero_add, norm_zero, coshCoeff1, ↓reduceIte, map_zero, smul_zero, sub_zero]
    have hsub : coshCoeff1 ‖h‖ • I₂ h - I₂ h = (coshCoeff1 ‖h‖ - 1) • I₂ h := by
      ext v
      simp [I₂, sub_smul]
    change ‖coshCoeff1 ‖h‖ • I₂ h - I₂ h‖ ≤ c * ‖h‖
    rw [hsub]
    rcases eq_or_ne h 0 with rfl | hh0
    · simp
    · have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh0
      have hdiff : |coshCoeff1 ‖h‖ - 1| ≤ 1 / 2 * ‖h‖ * Real.cosh 1 := by
        dsimp only [coshCoeff1]
        rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hh_pos.ne')]
        have heq : Real.sinh ‖h‖ / ‖h‖ - 1 = (Real.sinh ‖h‖ - ‖h‖) / ‖h‖ := by
          field_simp [hh_pos.ne']
        rw [heq, abs_div, abs_of_pos hh_pos, div_le_iff₀ hh_pos]
        have hb := abs_sinh_sub_self_le hh_pos.le
        have hcosh_le : Real.cosh ‖h‖ ≤ Real.cosh 1 :=
          Real.cosh_le_cosh.mpr (by
            rw [abs_of_pos hh_pos, abs_of_pos zero_lt_one]
            exact (hh.trans_le (min_le_left _ _)).le)
        nlinarith [sq_nonneg ‖h‖]
      have hlin_c : 1 / 2 * ‖h‖ * Real.cosh 1 ≤ c := by
        have hlt := (hh.trans_le (min_le_right _ _)).le
        rw [le_div_iff₀ (Real.cosh_pos 1)] at hlt
        linarith
      have hinner_norm : ‖innerSL ℝ h‖ ≤ ‖h‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg h) fun v ↦ by
          simpa [innerSL_apply_apply] using abs_real_inner_le_norm h v
      calc ‖(coshCoeff1 ‖h‖ - 1) • innerSL ℝ h‖
          = |coshCoeff1 ‖h‖ - 1| * ‖innerSL ℝ h‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ |coshCoeff1 ‖h‖ - 1| * ‖h‖ :=
            mul_le_mul_of_nonneg_left hinner_norm (abs_nonneg _)
        _ ≤ (1 / 2 * ‖h‖ * Real.cosh 1) * ‖h‖ :=
            mul_le_mul_of_nonneg_right hdiff hh_pos.le
        _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hlin_c hh_pos.le
  · have hx_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hnorm := hasFDerivAt_norm_of_ne_zero hx
    have h1_deriv : HasDerivAt (fun r : ℝ ↦ Real.sinh r / r)
        ((‖x‖ * Real.cosh ‖x‖ - Real.sinh ‖x‖) / ‖x‖ ^ 2) ‖x‖ := by
      refine (((Real.hasDerivAt_sinh ‖x‖).div (hasDerivAt_id ‖x‖) hx_ne).congr_of_eventuallyEq
        (Eventually.of_forall fun r ↦ by simp [div_eq_mul_inv])).congr_deriv ?_
      simp only [id_eq]; ring
    have h1_fderiv : HasFDerivAt (fun y : E ↦ coshCoeff1 ‖y‖)
        (((‖x‖ * Real.cosh ‖x‖ - Real.sinh ‖x‖) / ‖x‖ ^ 3) • innerSL ℝ x) x := by
      have hopen : {y : E | ‖y‖ ≠ 0} ∈ 𝓝 x :=
        (isOpen_ne.preimage continuous_norm).mem_nhds hx_ne
      have hcomp := h1_deriv.comp_hasFDerivAt x hnorm
      have hcongr : (fun y : E ↦ coshCoeff1 ‖y‖) =ᶠ[𝓝 x] fun y : E ↦ Real.sinh ‖y‖ / ‖y‖ := by
        filter_upwards [hopen] with y hy
        dsimp only [coshCoeff1]
        rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hy)]
      refine (hcomp.congr_of_eventuallyEq hcongr).congr_fderiv ?_
      ext h
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
      field_simp [hx_ne]
    have hlin : HasFDerivAt (fun y : E ↦ innerSL ℝ y) I₂ x := (innerSL ℝ).hasFDerivAt
    have hprod := h1_fderiv.smul hlin
    refine hprod.congr_fderiv ?_
    dsimp only [coshNormHessian, coshCoeff1, coshCoeff2, I₂]
    rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hx_ne),
      ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hx_ne)]
    ext h v
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, smul_eq_mul]
    have hxh : ((innerSL ℝ) x) h = ⟪x, h⟫ := rfl
    have hxv : ((innerSL ℝ) x) v = ⟪x, v⟫ := rfl
    rw [hxh, hxv]
    field_simp [hx_ne]

private lemma continuous_inner_smulRight_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    Continuous (fun y : E ↦
      let I₂ : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
      (I₂ y).smulRight (I₂ y)) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  let B : ℝ := 2 * ‖x‖ + 1
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨min 1 (ε / B), lt_min zero_lt_one (div_pos hε hB), fun y hy ↦ ?_⟩
  rw [dist_eq_norm] at hy ⊢
  have hy_lt1 : ‖y - x‖ < 1 := hy.trans_le (min_le_left _ _)
  have hy_norm : ‖y‖ ≤ ‖x‖ + 1 := by
    calc ‖y‖ = ‖(y - x) + x‖ := by simp
      _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
      _ ≤ 1 + ‖x‖ := by linarith
      _ = ‖x‖ + 1 := add_comm _ _
  have hop_diff :
      ‖(let I₂ : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ; (I₂ y).smulRight (I₂ y)) -
        (let I₂ : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ; (I₂ x).smulRight (I₂ x))‖ ≤
        B * ‖y - x‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    change ‖⟪y, h⟫ * ⟪y, v⟫ - ⟪x, h⟫ * ⟪x, v⟫‖ ≤ B * ‖y - x‖ * ‖h‖ * ‖v‖
    have hid : ⟪y, h⟫ * ⟪y, v⟫ - ⟪x, h⟫ * ⟪x, v⟫ =
        ⟪y - x, h⟫ * ⟪y, v⟫ + ⟪x, h⟫ * ⟪y - x, v⟫ := by
      rw [inner_sub_left, inner_sub_left]; ring
    rw [hid]
    have h1 : |⟪y - x, h⟫| ≤ ‖y - x‖ * ‖h‖ := abs_real_inner_le_norm _ _
    have h2 : |⟪y, v⟫| ≤ ‖y‖ * ‖v‖ := abs_real_inner_le_norm _ _
    have h3 : |⟪x, h⟫| ≤ ‖x‖ * ‖h‖ := abs_real_inner_le_norm _ _
    have h4 : |⟪y - x, v⟫| ≤ ‖y - x‖ * ‖v‖ := abs_real_inner_le_norm _ _
    calc |⟪y - x, h⟫ * ⟪y, v⟫ + ⟪x, h⟫ * ⟪y - x, v⟫|
        ≤ |⟪y - x, h⟫ * ⟪y, v⟫| + |⟪x, h⟫ * ⟪y - x, v⟫| := abs_add_le _ _
      _ = |⟪y - x, h⟫| * |⟪y, v⟫| + |⟪x, h⟫| * |⟪y - x, v⟫| := by rw [abs_mul, abs_mul]
      _ ≤ (‖y - x‖ * ‖h‖) * (‖y‖ * ‖v‖) + (‖x‖ * ‖h‖) * (‖y - x‖ * ‖v‖) := by gcongr
      _ = (‖y‖ + ‖x‖) * ‖y - x‖ * ‖h‖ * ‖v‖ := by ring
      _ ≤ B * ‖y - x‖ * ‖h‖ * ‖v‖ := by
          have hsum_le : ‖y‖ + ‖x‖ ≤ B := by dsimp only [B]; linarith
          gcongr
  have hlt_eps : B * ‖y - x‖ < ε := by
    have hlt := hy.trans_le (min_le_right _ _)
    have hdiv : B * ‖y - x‖ < B * (ε / B) := mul_lt_mul_of_pos_left hlt hB
    rwa [mul_div_cancel₀ ε hB.ne'] at hdiv
  exact hop_diff.trans_lt hlt_eps

private lemma continuous_coshNormHessian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    Continuous (coshNormHessian (E := E)) := by
  have hc1 : Continuous (fun y : E ↦ coshCoeff1 ‖y‖) := by
    rw [continuous_iff_continuousAt]
    intro x
    rcases eq_or_ne ‖x‖ 0 with hx0 | hx_ne
    · have h0 : ContinuousAt coshCoeff1 ‖x‖ := by
        rw [hx0]; exact continuousAt_coshCoeff1_zero
      exact h0.comp continuous_norm.continuousAt
    · have hopen : {y : E | ‖y‖ ≠ 0} ∈ 𝓝 x :=
        (isOpen_ne.preimage continuous_norm).mem_nhds hx_ne
      have hcongr : (fun y : E ↦ coshCoeff1 ‖y‖) =ᶠ[𝓝 x] fun y : E ↦ Real.sinh ‖y‖ / ‖y‖ := by
        filter_upwards [hopen] with y hy
        dsimp only [coshCoeff1]
        rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hy)]
      refine ContinuousAt.congr ?_ hcongr.symm
      exact (Real.continuous_sinh.comp continuous_norm).continuousAt.div
        continuous_norm.continuousAt hx_ne
  have hc2 : Continuous (fun y : E ↦ coshCoeff2 ‖y‖) := by
    rw [continuous_iff_continuousAt]
    intro x
    rcases eq_or_ne ‖x‖ 0 with hx0 | hx_ne
    · have h0 : ContinuousAt coshCoeff2 ‖x‖ := by
        rw [hx0]; exact continuousAt_coshCoeff2_zero
      exact h0.comp continuous_norm.continuousAt
    · have hopen : {y : E | ‖y‖ ≠ 0} ∈ 𝓝 x :=
        (isOpen_ne.preimage continuous_norm).mem_nhds hx_ne
      have hcongr : (fun y : E ↦ coshCoeff2 ‖y‖) =ᶠ[𝓝 x]
          fun y : E ↦ (‖y‖ * Real.cosh ‖y‖ - Real.sinh ‖y‖) / ‖y‖ ^ 3 := by
        filter_upwards [hopen] with y hy
        dsimp only [coshCoeff2]
        rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hy)]
      refine ContinuousAt.congr ?_ hcongr.symm
      have hnum : ContinuousAt (fun y : E ↦ ‖y‖ * Real.cosh ‖y‖ - Real.sinh ‖y‖) x :=
        (continuous_norm.mul (Real.continuous_cosh.comp continuous_norm)).sub
          (Real.continuous_sinh.comp continuous_norm) |>.continuousAt
      exact hnum.div (continuous_norm.pow 3).continuousAt (pow_ne_zero 3 hx_ne)
  exact (hc1.smul continuous_const).add (hc2.smul continuous_inner_smulRight_inner)

private lemma gradient_coshNormPotential_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (y : E) :
    gradient (coshNormPotential (E := E)) y = coshCoeff1 ‖y‖ • y := by
  dsimp only [gradient]
  rw [(hasFDerivAt_coshNormPotential y).fderiv, map_smul]
  congr 1
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [InnerProductSpace.toDual_symm_apply, innerSL_apply_apply]

private def coshGradFDeriv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) : E →L[ℝ] E := by
  classical
  exact if x = 0 then ContinuousLinearMap.id ℝ E
  else
    coshCoeff1 ‖x‖ • ContinuousLinearMap.id ℝ E +
      coshCoeff2 ‖x‖ • ((innerSL ℝ x).smulRight x)

private lemma hasFDerivAt_gradient_coshNormPotential {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (x : E) :
    HasFDerivAt (gradient (coshNormPotential (E := E))) (coshGradFDeriv x) x := by
  classical
  have heq : gradient (coshNormPotential (E := E)) = fun y : E ↦ coshCoeff1 ‖y‖ • y := by
    funext y; exact gradient_coshNormPotential_eq y
  rw [heq]
  rcases eq_or_ne x 0 with rfl | hx
  · have h0 : coshGradFDeriv (0 : E) = ContinuousLinearMap.id ℝ E := by
      simp [coshGradFDeriv]
    rw [h0, hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : E)
      (lt_min zero_lt_one (div_pos (mul_pos two_pos hc) (Real.cosh_pos 1)))]
      with h hh
    rw [mem_ball_zero_iff] at hh
    simp only [zero_add, norm_zero, ContinuousLinearMap.id_apply, smul_zero, sub_zero]
    rcases eq_or_ne h 0 with rfl | hh0
    · simp
    · have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh0
      have hdiff : |coshCoeff1 ‖h‖ - 1| ≤ 1 / 2 * ‖h‖ * Real.cosh 1 := by
        dsimp only [coshCoeff1]
        rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hh_pos.ne')]
        have heq1 : Real.sinh ‖h‖ / ‖h‖ - 1 = (Real.sinh ‖h‖ - ‖h‖) / ‖h‖ := by
          field_simp [hh_pos.ne']
        rw [heq1, abs_div, abs_of_pos hh_pos, div_le_iff₀ hh_pos]
        have hb := abs_sinh_sub_self_le hh_pos.le
        have hcosh_le : Real.cosh ‖h‖ ≤ Real.cosh 1 :=
          Real.cosh_le_cosh.mpr (by
            rw [abs_of_pos hh_pos, abs_of_pos zero_lt_one]
            exact (hh.trans_le (min_le_left _ _)).le)
        nlinarith [sq_nonneg ‖h‖]
      have hlin_c : 1 / 2 * ‖h‖ * Real.cosh 1 ≤ c := by
        have hlt := (hh.trans_le (min_le_right _ _)).le
        rw [le_div_iff₀ (Real.cosh_pos 1)] at hlt
        linarith
      have hsub : coshCoeff1 ‖h‖ • h - h = (coshCoeff1 ‖h‖ - 1) • h := by
        rw [sub_smul, one_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs]
      calc |coshCoeff1 ‖h‖ - 1| * ‖h‖
          ≤ (1 / 2 * ‖h‖ * Real.cosh 1) * ‖h‖ :=
            mul_le_mul_of_nonneg_right hdiff hh_pos.le
        _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hlin_c hh_pos.le
  · have hx_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hnorm := hasFDerivAt_norm_of_ne_zero hx
    have h1_deriv : HasDerivAt (fun r : ℝ ↦ Real.sinh r / r)
        ((‖x‖ * Real.cosh ‖x‖ - Real.sinh ‖x‖) / ‖x‖ ^ 2) ‖x‖ := by
      refine (((Real.hasDerivAt_sinh ‖x‖).div (hasDerivAt_id ‖x‖) hx_ne).congr_of_eventuallyEq
        (Eventually.of_forall fun r ↦ by simp [div_eq_mul_inv])).congr_deriv ?_
      simp only [id_eq]; ring
    have h1_fderiv : HasFDerivAt (fun y : E ↦ coshCoeff1 ‖y‖)
        (((‖x‖ * Real.cosh ‖x‖ - Real.sinh ‖x‖) / ‖x‖ ^ 3) • innerSL ℝ x) x := by
      have hopen : {y : E | ‖y‖ ≠ 0} ∈ 𝓝 x :=
        (isOpen_ne.preimage continuous_norm).mem_nhds hx_ne
      have hcomp := h1_deriv.comp_hasFDerivAt x hnorm
      have hcongr : (fun y : E ↦ coshCoeff1 ‖y‖) =ᶠ[𝓝 x] fun y : E ↦ Real.sinh ‖y‖ / ‖y‖ := by
        filter_upwards [hopen] with y hy
        dsimp only [coshCoeff1]
        rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hy)]
      refine (hcomp.congr_of_eventuallyEq hcongr).congr_fderiv ?_
      ext h
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
      field_simp [hx_ne]
    have hprod := h1_fderiv.smul (hasFDerivAt_id x)
    refine hprod.congr_fderiv ?_
    dsimp only [coshGradFDeriv, coshCoeff1, coshCoeff2]
    rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hx),
      ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hx_ne),
      ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hx_ne)]
    ext h
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul, id_eq]
    rw [smul_smul]

/-- **Exponential example smoothness (§3.4)**: $U(x) = \cosh(\|x\|)$ is $C^2$ on any real
Hilbert space $E$ and satisfies
$$\|\nabla^2 U(x)\|_{\mathrm{op}} \le \sqrt{1 + \|\nabla U(x)\|^2} \le 1 + \|\nabla U(x)\|,$$
so $U$ is $(1, 1)$-smooth. -/
theorem isL0L1Smooth_coshNormPotential {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] :
    IsL0L1Smooth 1 1 (coshNormPotential (E := E)) := by
  classical
  have hc2 : ContDiff ℝ 2 (coshNormPotential (E := E)) :=
    contDiff_two_of_hasFDerivAt hasFDerivAt_coshNormPotential
      hasFDerivAt_fderiv_coshNormPotential continuous_coshNormHessian
  refine ⟨hc2, fun x ↦ ?_⟩
  rw [(hasFDerivAt_gradient_coshNormPotential x).fderiv]
  have hhess_le_cosh : ‖coshGradFDeriv x‖ ≤ Real.cosh ‖x‖ := by
    rcases eq_or_ne x 0 with rfl | hx
    · dsimp only [coshGradFDeriv]
      simp only [↓reduceIte, norm_zero, Real.cosh_zero]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h ↦ by simp
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hrcosh_ge : 0 ≤ ‖x‖ * Real.cosh ‖x‖ - Real.sinh ‖x‖ := by
        have hd : ∀ u : ℝ,
            HasDerivAt (fun v : ℝ ↦ v * Real.cosh v - Real.sinh v) (u * Real.sinh u) u :=
          fun u ↦ by
          have ha := ((hasDerivAt_id u).mul (Real.hasDerivAt_cosh u)).sub (Real.hasDerivAt_sinh u)
          refine (ha.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ rfl)).congr_deriv ?_
          simp only [id_eq]; ring
        obtain ⟨ξ, ⟨hξ0, hξx⟩, hmvt⟩ := exists_hasDerivAt_eq_slope
          (fun v : ℝ ↦ v * Real.cosh v - Real.sinh v) (fun u ↦ u * Real.sinh u) hx_pos
          (fun u _ ↦ (hd u).continuousAt.continuousWithinAt)
          (fun u _ ↦ hd u)
        simp only [zero_mul, Real.sinh_zero, sub_self, sub_zero] at hmvt
        rw [eq_div_iff hx_pos.ne'] at hmvt
        rw [← hmvt]
        exact mul_nonneg (mul_nonneg hξ0.le (Real.sinh_nonneg_iff.mpr hξ0.le)) hx_pos.le
      have hc1_nn : 0 ≤ coshCoeff1 ‖x‖ := by
        dsimp only [coshCoeff1]
        rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hx_pos.ne')]
        exact div_nonneg (Real.sinh_nonneg_iff.mpr hx_pos.le) hx_pos.le
      have hc2_nn : 0 ≤ coshCoeff2 ‖x‖ := by
        dsimp only [coshCoeff2]
        rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hx_pos.ne')]
        exact div_nonneg hrcosh_ge (pow_nonneg hx_pos.le 3)
      dsimp only [coshGradFDeriv]
      rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hx)]
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.cosh_pos ‖x‖).le fun h ↦ ?_
      simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
      have hid : coshCoeff1 ‖x‖ + coshCoeff2 ‖x‖ * ‖x‖ ^ 2 = Real.cosh ‖x‖ := by
        dsimp only [coshCoeff1, coshCoeff2]
        rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hx_pos.ne'),
          ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hx_pos.ne')]
        field_simp [hx_pos.ne']; ring
      have hinner : |⟪x, h⟫| ≤ ‖x‖ * ‖h‖ := abs_real_inner_le_norm x h
      calc ‖coshCoeff1 ‖x‖ • h + coshCoeff2 ‖x‖ • ⟪x, h⟫ • x‖
          ≤ ‖coshCoeff1 ‖x‖ • h‖ + ‖coshCoeff2 ‖x‖ • ⟪x, h⟫ • x‖ := norm_add_le _ _
        _ = coshCoeff1 ‖x‖ * ‖h‖ + coshCoeff2 ‖x‖ * (|⟪x, h⟫| * ‖x‖) := by
            rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              Real.norm_eq_abs, abs_of_nonneg hc1_nn, abs_of_nonneg hc2_nn]
        _ ≤ coshCoeff1 ‖x‖ * ‖h‖ + coshCoeff2 ‖x‖ * ((‖x‖ * ‖h‖) * ‖x‖) := by gcongr
        _ = (coshCoeff1 ‖x‖ + coshCoeff2 ‖x‖ * ‖x‖ ^ 2) * ‖h‖ := by ring
        _ = Real.cosh ‖x‖ * ‖h‖ := by rw [hid]
  have hgrad_norm : ‖gradient (coshNormPotential (E := E)) x‖ = Real.sinh ‖x‖ := by
    rw [gradient_coshNormPotential_eq, norm_smul, Real.norm_eq_abs]
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      dsimp only [coshCoeff1]
      rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hx_pos.ne'),
        abs_of_nonneg (div_nonneg (Real.sinh_nonneg_iff.mpr hx_pos.le) hx_pos.le),
        div_mul_cancel₀ _ hx_pos.ne']
  have hcosh_le_one_add_sinh : Real.cosh ‖x‖ ≤ 1 + Real.sinh ‖x‖ := by
    have hsinh_nn : 0 ≤ Real.sinh ‖x‖ := Real.sinh_nonneg_iff.mpr (norm_nonneg x)
    have hsq : Real.cosh ‖x‖ ^ 2 ≤ (1 + Real.sinh ‖x‖) ^ 2 := by
      have hid := Real.cosh_sq ‖x‖
      nlinarith
    nlinarith [Real.cosh_pos ‖x‖]
  rw [one_mul, hgrad_norm]
  exact hhess_le_cosh.trans hcosh_le_one_add_sinh

/-- **Uniform acceptance bound for $U(x) = \cosh(\|x\|)$ (§3.4)**: for $d \ge 2$,
$\delta \in (0, 1)$, and $0 < \eta \le \eta_{c_{d,\delta}}$, the step size $\sigma = \eta / d$
yields $\underline{\alpha}_{\eta / d}(\cosh \|\cdot\|) > \frac{1}{6}(1 - \delta)$. -/
theorem coshNormPotential_acceptance_bound {d : ℕ} (hd : 2 ≤ d) {δ η : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hη0 : 0 < η)
    (hη : η ≤ affineThresholdEta (laurentMassartThreshold d δ)) :
    1 / 6 * (1 - δ) <
      rwmWorstCaseAccept (coshNormPotential (E := EuclideanSpace ℝ (Fin d))) (η / d) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ge1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr (by omega)
  have hmin_eq : min ((1 * (d : ℝ)) ^ (-(1 / 2 : ℝ))) ((1 * (d : ℝ))⁻¹) = (d : ℝ)⁻¹ := by
    simp only [one_mul]
    rw [min_eq_right]
    rw [← Real.rpow_neg_one (d : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hd_ge1 (by norm_num)
  have hacc := l0l1_acceptance_bound hd zero_lt_one zero_lt_one
    (isL0L1Smooth_coshNormPotential (E := EuclideanSpace ℝ (Fin d))) hδ0 hδ1 hη0 hη
  dsimp only at hacc
  rw [hmin_eq, ← div_eq_mul_inv] at hacc
  exact hacc

/-! ### Section 3.5: Bounded-force perturbations and nonconvex oscillatory potentials -/

/-- **Stability of curvature-force smoothness under bounded $C^2$ perturbations (§3.5)**:
if $V$ is $G$-smooth (`IsCurvatureProfile G`) and $W \in C^2(E, \mathbb{R})$ satisfies
$\|\nabla W(x)\| \le B_0$ and $\|\nabla^2 W(x)\|_{\mathrm{op}} \le B_1$ globally ($B_0, B_1 \ge 0$),
then $U = V + W$ is $\widetilde{G}$-smooth with $\widetilde{G}(s) = B_1 + G(s + B_0)$. -/
theorem isCurvatureForceSmooth_add_of_bounded_deriv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {G : ℝ → ℝ} (hG : IsCurvatureProfile G) {V W : E → ℝ}
    (hV : IsCurvatureForceSmooth G V) (hW2 : ContDiff ℝ 2 W)
    {B₀ B₁ : ℝ} (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (hW_grad : ∀ x : E, ‖gradient W x‖ ≤ B₀)
    (hW_hess : ∀ x : E, ‖fderiv ℝ (gradient W) x‖ ≤ B₁) :
    IsCurvatureProfile (fun s ↦ B₁ + G (s + B₀)) ∧
      IsCurvatureForceSmooth (fun s ↦ B₁ + G (s + B₀)) (fun x ↦ V x + W x) := by
  refine ⟨?_, ⟨hV.1.add hW2, fun x ↦ ?_⟩⟩
  · refine ⟨continuousOn_const.add (hG.continuousOn.comp
        (continuous_id.add continuous_const).continuousOn
        fun s hs ↦ Set.mem_Ici.mpr (add_nonneg (Set.mem_Ici.mp hs) hB₀)),
      fun s₁ (hs₁ : 0 ≤ s₁) s₂ (hs₂ : 0 ≤ s₂) hle ↦
        add_le_add_right (hG.monotoneOn (add_nonneg hs₁ hB₀) (add_nonneg hs₂ hB₀) (by linarith)) B₁,
      fun s (hs : 0 ≤ s) ↦ add_nonneg hB₁ (hG.nonneg (add_nonneg hs hB₀)),
      ?_⟩
    obtain ⟨A, B, hA, hB, hAB⟩ := hG.exists_affine_majorant
    refine ⟨B₁ + A + B * B₀, B, by positivity, hB, fun s hs ↦ ?_⟩
    have := hAB (s + B₀) (add_nonneg hs hB₀)
    linarith
  · have hgrad_add : gradient (fun y ↦ V y + W y) = fun y ↦ gradient V y + gradient W y := by
      funext y
      have hVy : DifferentiableAt ℝ V y := (hV.1.differentiable (by norm_num)).differentiableAt
      have hWy : DifferentiableAt ℝ W y := (hW2.differentiable (by norm_num)).differentiableAt
      dsimp only [gradient]
      rw [show (fun y ↦ V y + W y) = V + W from rfl, fderiv_add hVy hWy, map_add]
    have hV_gdiff : DifferentiableAt ℝ (gradient V) x :=
      ((contDiff_one_gradient hV.1).differentiable (by norm_num)).differentiableAt
    have hW_gdiff : DifferentiableAt ℝ (gradient W) x :=
      ((contDiff_one_gradient hW2).differentiable (by norm_num)).differentiableAt
    have hfgrad_add : fderiv ℝ (gradient (fun y ↦ V y + W y)) x =
        fderiv ℝ (gradient V) x + fderiv ℝ (gradient W) x := by
      rw [hgrad_add, show (fun y ↦ gradient V y + gradient W y) = gradient V + gradient W from rfl,
        fderiv_add hV_gdiff hW_gdiff]
    have hgradV_le : ‖gradient V x‖ ≤ ‖gradient (fun y ↦ V y + W y) x‖ + B₀ := by
      have hgv : gradient V x = gradient (fun y ↦ V y + W y) x - gradient W x := by
        rw [hgrad_add]; simp
      calc ‖gradient V x‖ = ‖gradient (fun y ↦ V y + W y) x - gradient W x‖ := by rw [hgv]
        _ ≤ ‖gradient (fun y ↦ V y + W y) x‖ + ‖gradient W x‖ := norm_sub_le _ _
        _ ≤ ‖gradient (fun y ↦ V y + W y) x‖ + B₀ := by linarith [hW_grad x]
    calc ‖fderiv ℝ (gradient (fun y ↦ V y + W y)) x‖
        = ‖fderiv ℝ (gradient V) x + fderiv ℝ (gradient W) x‖ := by rw [hfgrad_add]
      _ ≤ ‖fderiv ℝ (gradient V) x‖ + ‖fderiv ℝ (gradient W) x‖ := norm_add_le _ _
      _ ≤ G ‖gradient V x‖ + B₁ := add_le_add (hV.2 x) (hW_hess x)
      _ ≤ G (‖gradient (fun y ↦ V y + W y) x‖ + B₀) + B₁ :=
          add_le_add_left
            (hG.monotoneOn (norm_nonneg _) (add_nonneg (norm_nonneg _) hB₀) hgradV_le) B₁
      _ = B₁ + G (‖gradient (fun y ↦ V y + W y) x‖ + B₀) := add_comm _ _

/-- **Stability of $(L_0, L_1)$-smoothness under bounded $C^2$ perturbations (§3.5)**:
if $V$ is $(L_0, L_1)$-smooth and $W \in C^2(E, \mathbb{R})$ has $\|\nabla W(x)\| \le B_0$ and
$\|\nabla^2 W(x)\|_{\mathrm{op}} \le B_1$, then $V + W$ is
$(L_0 + B_1 + L_1 B_0, L_1)$-smooth. -/
theorem isL0L1Smooth_add_of_bounded_deriv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {L₀ L₁ B₀ B₁ : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    {V W : E → ℝ} (hV : IsL0L1Smooth L₀ L₁ V) (hW2 : ContDiff ℝ 2 W)
    (hW_grad : ∀ x : E, ‖gradient W x‖ ≤ B₀)
    (hW_hess : ∀ x : E, ‖fderiv ℝ (gradient W) x‖ ≤ B₁) :
    IsL0L1Smooth (L₀ + B₁ + L₁ * B₀) L₁ (fun x ↦ V x + W x) := by
  have hV' := (isL0L1Smooth_iff_isCurvatureForceSmooth (L₀ := L₀) (L₁ := L₁) V).mp hV
  obtain ⟨_, hU'⟩ := isCurvatureForceSmooth_add_of_bounded_deriv
    (isCurvatureProfile_affine hL₀ hL₁) hV' hW2 hB₀ hB₁ hW_grad hW_hess
  rw [isL0L1Smooth_iff_isCurvatureForceSmooth (L₀ := L₀ + B₁ + L₁ * B₀) (L₁ := L₁)]
  refine ⟨hU'.1, fun x ↦ ?_⟩
  calc ‖fderiv ℝ (gradient (fun y ↦ V y + W y)) x‖
      ≤ B₁ + (L₀ + L₁ * (‖gradient (fun y ↦ V y + W y) x‖ + B₀)) := hU'.2 x
    _ = L₀ + B₁ + L₁ * B₀ + L₁ * ‖gradient (fun y ↦ V y + W y) x‖ := by ring

/-- Concrete nonconvex oscillatory potential (§3.5):
$$U(x) := p^{-1} \|x\|^p + a \cos(\langle v, x \rangle).$$ -/
noncomputable def oscillatoryPowerPotential {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p a : ℝ) (v x : E) : ℝ :=
  radialPowerPotential p x + a * Real.cos ⟪v, x⟫

private lemma contDiff_oscillatoryPerturbation {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a : ℝ) (v : E) :
    ContDiff ℝ 2 (fun x : E ↦ a * Real.cos ⟪v, x⟫) := by
  have hlin : ContDiff ℝ 2 (fun x : E ↦ ⟪v, x⟫) := (innerSL ℝ v).contDiff
  exact contDiff_const.mul (Real.contDiff_cos.comp hlin)

private lemma gradient_oscillatoryPerturbation {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (a : ℝ) (v x : E) :
    gradient (fun y : E ↦ a * Real.cos ⟪v, y⟫) x = (-a * Real.sin ⟪v, x⟫) • v := by
  have hf : HasFDerivAt (fun y : E ↦ a * Real.cos ⟪v, y⟫)
      ((-a * Real.sin ⟪v, x⟫) • innerSL ℝ v) x := by
    have hcomp := (Real.hasDerivAt_cos ⟪v, x⟫).comp_hasFDerivAt x (innerSL ℝ v).hasFDerivAt
    refine (hcomp.const_mul a).congr_fderiv ?_
    ext h
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  dsimp only [gradient]
  rw [hf.fderiv, map_smul]
  congr 1
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [InnerProductSpace.toDual_symm_apply, innerSL_apply_apply]

private lemma fderiv_gradient_oscillatoryPerturbation {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (a : ℝ) (v x : E) :
    fderiv ℝ (gradient (fun y : E ↦ a * Real.cos ⟪v, y⟫)) x =
      (-a * Real.cos ⟪v, x⟫) • ((innerSL ℝ v).smulRight v) := by
  have heq : gradient (fun y : E ↦ a * Real.cos ⟪v, y⟫) =
      fun y : E ↦ (-a * Real.sin ⟪v, y⟫) • v := by
    funext y; exact gradient_oscillatoryPerturbation a v y
  rw [heq]
  have hf : HasFDerivAt (fun y : E ↦ (-a * Real.sin ⟪v, y⟫) • v)
      ((-a * Real.cos ⟪v, x⟫) • ((innerSL ℝ v).smulRight v)) x := by
    have hcomp := (Real.hasDerivAt_sin ⟪v, x⟫).comp_hasFDerivAt x (innerSL ℝ v).hasFDerivAt
    have hsmul := (hcomp.const_mul (-a)).smul_const v
    refine hsmul.congr_fderiv ?_
    ext h
    simp only [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul]
    rw [smul_smul, mul_assoc]
  exact hf.fderiv

/-- **Negative Hessian curvature at the origin (§3.5)**: for $p > 2$, $a \in \mathbb{R}$, and a
unit vector $v \in E$ ($\|v\| = 1$), the Hessian of
$U(x) = p^{-1}\|x\|^p + a \cos(\langle v, x \rangle)$ at $0$ satisfies
$$\langle \nabla^2 U(0) v, v \rangle = -a.$$ -/
theorem oscillatoryPowerPotential_hessian_origin_dir {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {p a : ℝ} (hp : 2 < p) {v : E} (hv : ‖v‖ = 1) :
    ⟪(fderiv ℝ (gradient (oscillatoryPowerPotential p a v)) 0) v, v⟫ = -a := by
  have hp1 : 0 < p - 1 := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have hV_diff : DifferentiableAt ℝ (gradient (radialPowerPotential p (E := E))) 0 :=
    ((contDiff_one_gradient (isCurvatureForceSmooth_radialPowerPotential hp).1).differentiable
      (by norm_num)).differentiableAt
  have hW_diff : DifferentiableAt ℝ (gradient (fun y : E ↦ a * Real.cos ⟪v, y⟫)) 0 :=
    ((contDiff_one_gradient (contDiff_oscillatoryPerturbation a v)).differentiable
      (by norm_num)).differentiableAt
  have hgrad_sum : gradient (oscillatoryPowerPotential p a v) =
      fun y : E ↦ gradient (radialPowerPotential p (E := E)) y +
        gradient (fun z : E ↦ a * Real.cos ⟪v, z⟫) y := by
    funext y
    have hVy : DifferentiableAt ℝ (radialPowerPotential p (E := E)) y :=
      ((isCurvatureForceSmooth_radialPowerPotential hp).1.differentiable
        (by norm_num)).differentiableAt
    have hWy : DifferentiableAt ℝ (fun z : E ↦ a * Real.cos ⟪v, z⟫) y :=
      ((contDiff_oscillatoryPerturbation a v).differentiable (by norm_num)).differentiableAt
    have heq_fn : oscillatoryPowerPotential p a v =
        radialPowerPotential p + (fun z : E ↦ a * Real.cos ⟪v, z⟫) := rfl
    dsimp only [gradient]
    rw [heq_fn, fderiv_add hVy hWy, map_add]
  have hf_sum : fderiv ℝ (gradient (oscillatoryPowerPotential p a v)) 0 =
      fderiv ℝ (gradient (radialPowerPotential p (E := E))) 0 +
        fderiv ℝ (gradient (fun z : E ↦ a * Real.cos ⟪v, z⟫)) 0 := by
    rw [hgrad_sum,
      show (fun y : E ↦ gradient (radialPowerPotential p (E := E)) y +
          gradient (fun z : E ↦ a * Real.cos ⟪v, z⟫) y) =
        gradient (radialPowerPotential p (E := E)) +
          gradient (fun z : E ↦ a * Real.cos ⟪v, z⟫) from rfl,
      fderiv_add hV_diff hW_diff]
  have hV_hess0 : fderiv ℝ (gradient (radialPowerPotential p (E := E))) 0 = 0 := by
    have hop := (isCurvatureForceSmooth_radialPowerPotential hp).2 (0 : E)
    rw [gradient_radialPowerPotential hp (0 : E)] at hop
    have hgrad0 : ‖(‖(0 : E)‖ ^ (p - 2)) • (0 : E)‖ = (0 : ℝ) := by simp
    rw [hgrad0] at hop
    simp only [powerProfile_def, Real.zero_rpow (by positivity : (p - 2) / (p - 1) ≠ 0),
      mul_zero, add_zero] at hop
    exact norm_le_zero_iff.mp hop
  rw [hf_sum, add_apply, hV_hess0, zero_apply, zero_add,
    fderiv_gradient_oscillatoryPerturbation]
  simp only [inner_zero_right, Real.cos_zero, mul_one, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  have hvv : ⟪v, v⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hv, one_pow]
  rw [hvv, one_smul, inner_smul_left, RCLike.conj_to_real, hvv]
  ring

/-- **Global nonconvexity for every $a > 0$ (§3.5)**:
$U(x) = p^{-1}\|x\|^p + a \cos(\langle v, x \rangle)$
is not convex on $E$ whenever $p > 2$, $a > 0$, and $\|v\| = 1$. -/
theorem not_convexOn_oscillatoryPowerPotential {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p a : ℝ} (hp : 2 < p) (ha : 0 < a) {v : E} (hv : ‖v‖ = 1) :
    ¬ ConvexOn ℝ univ (oscillatoryPowerPotential p a v) := by
  intro hconv
  have hp_pos : 0 < p := by linarith
  have hp2 : 0 < p - 2 := sub_pos.mpr hp
  let ε : ℝ := min 1 ((p * a / 8) ^ (1 / (p - 2)))
  have hε_pos : 0 < ε := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_pow : ε ^ (p - 2) ≤ p * a / 8 := by
    calc ε ^ (p - 2) ≤ ((p * a / 8) ^ (1 / (p - 2))) ^ (p - 2) :=
          Real.rpow_le_rpow hε_pos.le (min_le_right _ _) hp2.le
      _ = (p * a / 8) ^ (1 / (p - 2) * (p - 2)) := by rw [← Real.rpow_mul (by positivity)]
      _ = p * a / 8 := by rw [one_div_mul_cancel hp2.ne', Real.rpow_one]
  have hsec := hconv.2 (mem_univ (ε • v)) (mem_univ ((-ε) • v))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hmid : (1 / 2 : ℝ) • (ε • v) + (1 / 2 : ℝ) • ((-ε) • v) = 0 := by module
  rw [hmid] at hsec
  have hU0 : oscillatoryPowerPotential p a v (0 : E) = a := by
    simp [oscillatoryPowerPotential, radialPowerPotential_def, Real.zero_rpow hp_pos.ne']
  rw [hU0] at hsec
  simp only [oscillatoryPowerPotential, radialPowerPotential_def,
    norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos hε_pos, abs_neg,
    inner_smul_right, real_inner_self_eq_norm_sq, one_pow, Real.cos_neg, smul_eq_mul] at hsec
  have hcos_ub : Real.cos ε ≤ 1 - ε ^ 2 / 4 := by
    have hcos_gt := Real.cos_bound (x := ε) (by rw [abs_of_pos hε_pos]; exact hε_le1)
    have habs_cos := abs_le.mp hcos_gt
    rw [abs_of_pos hε_pos] at habs_cos
    have hpow4 : ε ^ 4 ≤ ε ^ 2 := by
      have : ε ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg ε]
    linarith
  have hε_p : ε ^ p = ε ^ (p - 2) * ε ^ 2 := by
    rw [← Real.rpow_natCast ε 2, ← Real.rpow_add hε_pos]
    congr 1; push_cast; ring
  have hterm_p : p⁻¹ * ε ^ p ≤ a * ε ^ 2 / 8 := by
    rw [← div_eq_inv_mul, hε_p, div_le_iff₀ hp_pos]
    have h1 : ε ^ (p - 2) * ε ^ 2 ≤ (p * a / 8) * ε ^ 2 :=
      mul_le_mul_of_nonneg_right hε_pow (sq_nonneg ε)
    linarith
  have hsq_pos : 0 < ε ^ 2 := sq_pos_of_pos hε_pos
  nlinarith

/-- **Curvature-force smoothness of the nonconvex oscillatory potential (§3.5)**:
for $p > 2$, $a > 0$, and $\|v\| = 1$, with $\beta = (p - 2)/(p - 1)$,
$L_{0, p, a} := a + (p - 1) a^\beta$, and $L_{\beta, p} := p - 1$, the potential
$U(x) = p^{-1}\|x\|^p + a \cos(\langle v, x \rangle)$ is
$(L_{0, p, a}, L_{\beta, p}, \beta)$-smooth. -/
theorem isCurvatureForceSmooth_oscillatoryPowerPotential {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {p a : ℝ} (hp : 2 < p) (ha : 0 < a)
    {v : E} (hv : ‖v‖ = 1) :
    let β := (p - 2) / (p - 1)
    let L₀_pa := a + (p - 1) * a ^ β
    let Lβ_p := p - 1
    IsCurvatureForceSmooth (powerProfile L₀_pa Lβ_p β) (oscillatoryPowerPotential p a v) := by
  intro β L₀_pa Lβ_p
  have hp1 : 0 < p - 1 := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have hβ0 : 0 < β := div_pos hp2 hp1
  have hβ1 : β ≤ 1 := by dsimp only [β]; rw [div_le_one hp1]; linarith
  have hW_grad : ∀ x : E, ‖gradient (fun y : E ↦ a * Real.cos ⟪v, y⟫) x‖ ≤ a := fun x ↦ by
    rw [gradient_oscillatoryPerturbation, norm_smul, hv, mul_one, Real.norm_eq_abs,
      abs_mul, abs_neg, abs_of_pos ha]
    have hsin : |Real.sin ⟪v, x⟫| ≤ 1 := Real.abs_sin_le_one _
    nlinarith
  have hW_hess : ∀ x : E,
      ‖fderiv ℝ (gradient (fun y : E ↦ a * Real.cos ⟪v, y⟫)) x‖ ≤ a := fun x ↦ by
    rw [fderiv_gradient_oscillatoryPerturbation]
    refine ContinuousLinearMap.opNorm_le_bound _ ha.le fun h : E ↦ ?_
    simp only [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    rw [norm_smul, norm_smul, hv, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_neg, abs_of_pos ha]
    have hcos : |Real.cos ⟪v, x⟫| ≤ 1 := Real.abs_cos_le_one _
    have hvh : |⟪v, h⟫| ≤ ‖h‖ := by simpa [hv] using abs_real_inner_le_norm v h
    calc a * |Real.cos ⟪v, x⟫| * |⟪v, h⟫|
        ≤ (a * 1) * ‖h‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hcos ha.le) hvh (abs_nonneg _) (by positivity)
      _ = a * ‖h‖ := by ring
  obtain ⟨_, hpert⟩ := isCurvatureForceSmooth_add_of_bounded_deriv
    (isCurvatureProfile_powerProfile le_rfl hp1.le hβ0 hβ1)
    (isCurvatureForceSmooth_radialPowerPotential (E := E) hp)
    (contDiff_oscillatoryPerturbation a v) ha.le ha.le hW_grad hW_hess
  refine ⟨hpert.1, fun x ↦ ?_⟩
  have hstep := hpert.2 x
  change ‖fderiv ℝ (gradient (oscillatoryPowerPotential p a v)) x‖ ≤
    a + (0 + (p - 1) * (‖gradient (oscillatoryPowerPotential p a v) x‖ + a) ^ β) at hstep
  have hsub := Real.rpow_add_le_add_rpow
    (norm_nonneg (gradient (oscillatoryPowerPotential p a v) x)) ha.le hβ0.le hβ1
  rw [powerProfile_def]
  dsimp only [L₀_pa, Lβ_p]
  nlinarith

/-- **Uniform acceptance bound for the nonconvex oscillatory potential (§3.5)**: for $d \ge 2$,
$p > 2$, $a > 0$, unit vector $v \in \mathbb{R}^d$, $\delta \in (0, 1)$, and
$0 < \eta \le \eta(\beta, c_{d,\delta})$, the step size
$$\sigma = \eta \min\bigl\{(L_{0, p, a} d)^{-1/2},\, (L_{\beta, p} d)^{-(p - 1)/p}\bigr\}$$
yields $\underline{\alpha}_\sigma > \frac{1}{6}(1 - \delta)$. -/
theorem oscillatoryPowerPotential_acceptance_bound {d : ℕ} (hd : 2 ≤ d) {p a δ η : ℝ}
    (hp : 2 < p) (ha : 0 < a) {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hη0 : 0 < η) (hη : η ≤ powerStepPrefactor ((p - 2) / (p - 1)) (laurentMassartThreshold d δ)) :
    let β := (p - 2) / (p - 1)
    let L₀_pa := a + (p - 1) * a ^ β
    let Lβ_p := p - 1
    let σ := η * min ((L₀_pa * d) ^ (-(1 / 2 : ℝ))) ((Lβ_p * d) ^ (-((p - 1) / p)))
    1 / 6 * (1 - δ) < rwmWorstCaseAccept (oscillatoryPowerPotential p a v) σ := by
  intro β L₀_pa Lβ_p σ
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have hβ0 : 0 < β := div_pos hp2 hp1
  have hβ1 : β < 1 := by dsimp only [β]; rw [div_lt_one hp1]; linarith
  have hL₀_pos : 0 < L₀_pa := by dsimp only [L₀_pa]; positivity
  have h2β : 2 - β = p / (p - 1) := by dsimp only [β]; field_simp [hp1.ne']; ring
  have hinv2β : -(1 / (2 - β)) = -((p - 1) / p) := by
    rw [h2β]; field_simp [hp0.ne', hp1.ne']
  have hacc := powerProfile_acceptance_bound hd hL₀_pos hp1 hβ0 hβ1
    (isCurvatureForceSmooth_oscillatoryPowerPotential hp ha hv) hδ0 hδ1 hη0 hη
  dsimp only at hacc
  rw [hinv2β] at hacc
  exact hacc

end Papers.arxiv_2608_20279

end

