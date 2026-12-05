module

/- Source paper attribution (adapted work):
   Adapted from: Christian Klein, Svetlana Roudenko, and Nikola Stoilov,
   "The 3D critical Zakharov--Kuznetsov equation: blow-up and soliton dynamics",
   arXiv:2608.15086 (v1), https://arxiv.org/abs/2608.15086v1.
   Copyright (c) 2026 Christian Klein, Svetlana Roudenko, and Nikola Stoilov;
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: adapted into an AI-generated Lean 4
   formalization; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2608_15086.GroundState

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Benchmark Initial Data, Threshold Regimes, and Two-Bump Overlap Analysis for 3D Critical ZK

Formalizes under standard Lean axioms the four families of initial data, exact mass and critical
energy identities, sharp mass/energy threshold amplitudes, strict threshold ordering, and two-bump
overlap bounds from Section 5 of Christian Klein, Svetlana Roudenko, and Nikola Stoilov,
*"The 3D critical Zakharov--Kuznetsov equation: blow-up and soliton dynamics"*, arXiv:2608.15086v1.

## Main declarations

* `Papers.arxiv_2608_15086.scaledGroundState3D`,
  `Papers.arxiv_2608_15086.zkMass_scaledGroundState3D`,
  `Papers.arxiv_2608_15086.zkCritEnergy3D_scaledGroundState3D_parts`,
  `Papers.arxiv_2608_15086.zkCritEnergy3D_scaledGroundState3D`,
  `Papers.arxiv_2608_15086.zkMass_lt_and_zkCritEnergy3D_pos_scaledGroundState3D`,
  `Papers.arxiv_2608_15086.zkMass_gt_and_zkCritEnergy3D_neg_scaledGroundState3D_eleven_tenths`:
  perturbed ground-state initial data $u_0 = A Q$ in $H^1(\mathbb{R}^3)$ and its subcritical and
  supercritical ($A = 1.1$) mass/energy regimes.
* `Papers.arxiv_2608_15086.gaussian3DFun`, `Papers.arxiv_2608_15086.gaussian3D`,
  `Papers.arxiv_2608_15086.zkMass_gaussian3D`, `Papers.arxiv_2608_15086.gaussianMassThreshold`,
  `Papers.arxiv_2608_15086.zkMass_gaussian3D_lt_iff`,
  `Papers.arxiv_2608_15086.zkCritEnergy3D_gaussian3D`,
  `Papers.arxiv_2608_15086.gaussianEnergyThreshold`,
  `Papers.arxiv_2608_15086.zkCritEnergy3D_gaussian3D_eq_zero_iff`,
  `Papers.arxiv_2608_15086.zkCritEnergy3D_gaussian3D_pos_iff`,
  `Papers.arxiv_2608_15086.zkCritEnergy3D_gaussian3D_neg_iff`,
  `Papers.arxiv_2608_15086.gaussianMassThreshold_lt_gaussianEnergyThreshold`,
  `Papers.arxiv_2608_15086.gaussianEnergyThreshold_one_bounds`,
  `Papers.arxiv_2608_15086.zkCritEnergy3D_gaussian3D_six_point_five_neg`,
  `Papers.arxiv_2608_15086.zkMass_gaussian3D_six_point_five_gt`: single-Gaussian initial data
  $u_0(X) = A e^{-\alpha \|X\|^2}$, exact mass and energy formulas, mass and energy threshold
  amplitudes $A_M(\alpha) < A_E(\alpha)$, tight enclosure $5.93 < A_E(1) < 5.95$, and benchmark
  supercritical witness $A = 6.5$, $\alpha = 1$.
* `Papers.arxiv_2608_15086.doubleGaussian3D`, `Papers.arxiv_2608_15086.paperDoubleGaussian3D`,
  `Papers.arxiv_2608_15086.zkMass_doubleGaussian3D`,
  `Papers.arxiv_2608_15086.zkMass_paperDoubleGaussian3D`,
  `Papers.arxiv_2608_15086.zkMass_groundState3D_lt_paperDoubleGaussian3D`,
  `Papers.arxiv_2608_15086.zkCritEnergy3D_gaussian3D_five_pos`: $z$-separated double-Gaussian
  initial
  data, exact overlap mass formula, supercritical total mass at $(A, \alpha, d) = (5, 1, \pi/2)$,
  and positive single-bump energy.
* `Papers.arxiv_2608_15086.doubleSoliton3D`,
  `Papers.arxiv_2608_15086.zkMass_doubleSoliton3D_gt`,
  `Papers.arxiv_2608_15086.zkCritEnergy3D_ninetyFivePercent_groundState3D`,
  `Papers.arxiv_2608_15086.line917_transposed_middle_term_neg_and_ne`: $y$-separated
  double-soliton
  initial data $u_0 = 0.95 Q(x, y - \pi/2, z) + 0.95 Q(x, y + \pi/2, z)$, strict overlap mass bound
  $M[u_0] > 1.8 M[Q]$, repaired single-bump energy identity $E[0.95 Q] > 0$, and counterexample for
  the transposed intermediate display on line 917.

## Source correspondence

From `ZK3crit-August2026.tex` (arXiv:2608.15086v1):

* Section 5.1 (lines 760--773) — `Papers.arxiv_2608_15086.scaledGroundState3D`,
  `Papers.arxiv_2608_15086.zkMass_scaledGroundState3D`,
  `Papers.arxiv_2608_15086.zkCritEnergy3D_scaledGroundState3D_parts`,
  `Papers.arxiv_2608_15086.zkCritEnergy3D_scaledGroundState3D`,
  `Papers.arxiv_2608_15086.zkMass_lt_and_zkCritEnergy3D_pos_scaledGroundState3D`,
  `Papers.arxiv_2608_15086.zkMass_gt_and_zkCritEnergy3D_neg_scaledGroundState3D`,
  `Papers.arxiv_2608_15086.zkMass_gt_and_zkCritEnergy3D_neg_scaledGroundState3D_eleven_tenths`.
* `\label{ID:Gauss}`,
  Section 5.2 (lines 796--831) — `Papers.arxiv_2608_15086.gaussian3DFun`,
  `Papers.arxiv_2608_15086.gaussian3D`,
  `Papers.arxiv_2608_15086.zkMass_gaussian3D`, `Papers.arxiv_2608_15086.gaussianMassThreshold`,
  `Papers.arxiv_2608_15086.gaussianMassThreshold_eq_norm_value`,
  `Papers.arxiv_2608_15086.zkMass_gaussian3D_lt_iff`,
  `Papers.arxiv_2608_15086.zkCritEnergy3D_gaussian3D`,
  `Papers.arxiv_2608_15086.zkCritEnergy3D_gaussian3D_of_nonneg`,
  `Papers.arxiv_2608_15086.gaussianEnergyThreshold`,
  `Papers.arxiv_2608_15086.zkCritEnergy3D_gaussian3D_eq_zero_iff`,
  `Papers.arxiv_2608_15086.zkCritEnergy3D_gaussian3D_pos_iff`,
  `Papers.arxiv_2608_15086.zkCritEnergy3D_gaussian3D_neg_iff`,
  `Papers.arxiv_2608_15086.gaussianMassThreshold_lt_gaussianEnergyThreshold`,
  `Papers.arxiv_2608_15086.gaussianEnergyThreshold_one_bounds`,
  `Papers.arxiv_2608_15086.zkCritEnergy3D_gaussian3D_six_point_five_neg`,
  `Papers.arxiv_2608_15086.zkMass_gaussian3D_six_point_five_gt`.
* `\label{E:doubleG}`, Section 5.3 (lines 853--872) —
  `Papers.arxiv_2608_15086.doubleGaussian3D`,
  `Papers.arxiv_2608_15086.value_doubleGaussian3D_ae`,
  `Papers.arxiv_2608_15086.zkMass_doubleGaussian3D`,
  `Papers.arxiv_2608_15086.paperDoubleGaussian3D`,
  `Papers.arxiv_2608_15086.zkMass_paperDoubleGaussian3D`,
  `Papers.arxiv_2608_15086.zkMass_groundState3D_lt_paperDoubleGaussian3D`,
  `Papers.arxiv_2608_15086.zkCritEnergy3D_gaussian3D_five_pos`.
* `\label{E:doubleQ}`, Section 5.4 (lines 904--922) — `Papers.arxiv_2608_15086.doubleSoliton3D`,
  `Papers.arxiv_2608_15086.value_doubleSoliton3D_ae`,
  `Papers.arxiv_2608_15086.zkMass_doubleSoliton3D_component`,
  `Papers.arxiv_2608_15086.zkMass_doubleSoliton3D_gt_threeSixtyOne_twoHundredths`,
  `Papers.arxiv_2608_15086.zkMass_doubleSoliton3D_gt`,
  `Papers.arxiv_2608_15086.zkCritEnergy3D_ninetyFivePercent_groundState3D`,
  `Papers.arxiv_2608_15086.line917_transposed_middle_term_neg_and_ne`.

## Formalization Notes

* Section 5.4, line 917 (arXiv:2608.15086v1): in the intermediate step of the single-bump energy
  display for $0.95 Q$, the prefactor $3/10$ and exponent $10/3$ on the potential integral are
  transposed as $-\frac{10}{3} \, 0.95^{3/10} \|Q\|_{L^{10/3}}^{10/3}$ instead of
  $-\frac{3}{10} \, 0.95^{10/3} \|Q\|_{L^{10/3}}^{10/3}$; the final expression
  $\frac{3}{4}(0.95^2 - 0.95^{10/3}) M[Q]$ stated on the same line is unaffected. Both the repaired
  identity (`Papers.arxiv_2608_15086.zkCritEnergy3D_ninetyFivePercent_groundState3D`) and the
  negativity
  of the literal intermediate expression on `groundState3D`
  (`Papers.arxiv_2608_15086.line917_transposed_middle_term_neg_and_ne`) are formalized below.
-/

public section
noncomputable section

namespace Papers.arxiv_2608_15086

open Asymptotics Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace Topology

local notation "ℝ^[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "⊤Ω[" d "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
local notation "H₀¹(" Ω ")" => TauCeti.W1p0 volume Ω 2
local notation "H¹(" Ω ")" => TauCeti.W1p volume Ω 2

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### Superposition mass expansion and critical-energy amplitude scaling -/

section ScalingAndSuperposition

private lemma coe_w1p0_add3 (u v : H₀¹(⊤Ω[3])) :
    ((u + v : H₀¹(⊤Ω[3])) : H¹(⊤Ω[3])) = (u : H¹(⊤Ω[3])) + (v : H¹(⊤Ω[3])) := rfl
private lemma coe_w1p0_neg3 (u : H₀¹(⊤Ω[3])) :
    ((-u : H₀¹(⊤Ω[3])) : H¹(⊤Ω[3])) = -(u : H¹(⊤Ω[3])) := rfl
private lemma coe_w1p0_smul3 (c : ℝ) (u : H₀¹(⊤Ω[3])) :
    ((c • u : H₀¹(⊤Ω[3])) : H¹(⊤Ω[3])) = c • (u : H¹(⊤Ω[3])) := rfl
private lemma w1p0_value_add3 (u v : H₀¹(⊤Ω[3])) :
    TauCeti.W1p.value ((u + v : H₀¹(⊤Ω[3])) : H¹(⊤Ω[3])) =
      TauCeti.W1p.value (u : H¹(⊤Ω[3])) + TauCeti.W1p.value (v : H¹(⊤Ω[3])) := by
  rw [coe_w1p0_add3]
  exact TauCeti.W1p.value_add (mu := volume) (Omega := ⊤Ω[3]) (p := 2) (u : H¹(⊤Ω[3]))
    (v : H¹(⊤Ω[3]))
private lemma w1p0_value_neg3 (u : H₀¹(⊤Ω[3])) :
    TauCeti.W1p.value ((-u : H₀¹(⊤Ω[3])) : H¹(⊤Ω[3])) = -TauCeti.W1p.value (u : H¹(⊤Ω[3])) := by
  rw [coe_w1p0_neg3]
  exact TauCeti.W1p.value_neg (mu := volume) (Omega := ⊤Ω[3]) (p := 2) (u : H¹(⊤Ω[3]))
private lemma w1p0_value_smul3 (c : ℝ) (u : H₀¹(⊤Ω[3])) :
    TauCeti.W1p.value ((c • u : H₀¹(⊤Ω[3])) : H¹(⊤Ω[3])) =
      c • TauCeti.W1p.value (u : H¹(⊤Ω[3])) := by
  rw [coe_w1p0_smul3]
  exact TauCeti.W1p.value_smul (mu := volume) (Omega := ⊤Ω[3]) (p := 2) c (u : H¹(⊤Ω[3]))
private lemma w1p0_gradient_smul3 (c : ℝ) (u : H₀¹(⊤Ω[3])) :
    TauCeti.W1p.gradient ((c • u : H₀¹(⊤Ω[3])) : H¹(⊤Ω[3])) =
      c • TauCeti.W1p.gradient (u : H¹(⊤Ω[3])) := by
  rw [coe_w1p0_smul3]
  exact TauCeti.W1p.gradient_smul (mu := volume) (Omega := ⊤Ω[3]) (p := 2) c (u : H¹(⊤Ω[3]))
private lemma w1p0_value_add3_ae (u v : H₀¹(⊤Ω[3])) :
    (TauCeti.W1p.value ((u + v : H₀¹(⊤Ω[3])) : H¹(⊤Ω[3])) : ℝ^[3] → ℝ) =ᵐ[volume]
      fun x ↦ TauCeti.W1p.value (u : H¹(⊤Ω[3])) x + TauCeti.W1p.value (v : H¹(⊤Ω[3])) x := by
  rw [w1p0_value_add3]
  have ha := Lp.coeFn_add (TauCeti.W1p.value (u : H¹(⊤Ω[3]))) (TauCeti.W1p.value (v : H¹(⊤Ω[3])))
  simp only [Opens.coe_top, Measure.restrict_univ] at ha
  exact ha.mono fun _ hx ↦ hx
private lemma w1p0_value_neg3_ae (u : H₀¹(⊤Ω[3])) :
    (TauCeti.W1p.value ((-u : H₀¹(⊤Ω[3])) : H¹(⊤Ω[3])) : ℝ^[3] → ℝ) =ᵐ[volume]
      fun x ↦ -TauCeti.W1p.value (u : H¹(⊤Ω[3])) x := by
  rw [w1p0_value_neg3]
  have hn := Lp.coeFn_neg (TauCeti.W1p.value (u : H¹(⊤Ω[3])))
  simp only [Opens.coe_top, Measure.restrict_univ] at hn
  exact hn.mono fun _ hx ↦ hx
private lemma w1p0_value_smul3_ae (c : ℝ) (u : H₀¹(⊤Ω[3])) :
    (TauCeti.W1p.value ((c • u : H₀¹(⊤Ω[3])) : H¹(⊤Ω[3])) : ℝ^[3] → ℝ) =ᵐ[volume]
      fun x ↦ c * TauCeti.W1p.value (u : H¹(⊤Ω[3])) x := by
  rw [w1p0_value_smul3]
  have hs := Lp.coeFn_smul c (TauCeti.W1p.value (u : H¹(⊤Ω[3])))
  simp only [Opens.coe_top, Measure.restrict_univ] at hs
  exact hs.mono fun _ hx ↦ by dsimp only; rw [hx, Pi.smul_apply, smul_eq_mul]
private lemma w1p0_gradient_smul3_ae (c : ℝ) (u : H₀¹(⊤Ω[3])) :
    (TauCeti.W1p.gradient ((c • u : H₀¹(⊤Ω[3])) : H¹(⊤Ω[3])) : ℝ^[3] → ℝ^[3]) =ᵐ[volume]
      fun x ↦ c • TauCeti.W1p.gradient (u : H¹(⊤Ω[3])) x := by
  rw [w1p0_gradient_smul3]
  have hs := Lp.coeFn_smul c (TauCeti.W1p.gradient (u : H¹(⊤Ω[3])))
  simp only [Opens.coe_top, Measure.restrict_univ] at hs
  exact hs.mono fun _ hx ↦ hx
private lemma value_translateUniv3_of_ae (y : ℝ^[3]) (u : H₀¹(⊤Ω[3])) {f : ℝ^[3] → ℝ}
    (hu : (TauCeti.W1p.value (u : H¹(⊤Ω[3])) : ℝ^[3] → ℝ) =ᵐ[volume] f) :
    (TauCeti.W1p.value (TauCeti.W1p0.translateUniv y u : H¹(⊤Ω[3])) : ℝ^[3] → ℝ) =ᵐ[volume]
      fun x ↦ f (x - y) := by
  have hc := (measurePreserving_sub_right volume y).quasiMeasurePreserving.ae_eq_comp hu
  filter_upwards [TauCeti.W1p0.value_translateUniv_ae y u, hc] with x ht hx
  dsimp only [Function.comp_apply] at hx ⊢; rw [ht, hx]
private lemma value_doubleTranslate3_of_ae (y₁ y₂ : ℝ^[3]) (u : H₀¹(⊤Ω[3])) {f : ℝ^[3] → ℝ}
    (hu : (TauCeti.W1p.value (u : H¹(⊤Ω[3])) : ℝ^[3] → ℝ) =ᵐ[volume] f) :
    (TauCeti.W1p.value
      ((TauCeti.W1p0.translateUniv y₁ u + TauCeti.W1p0.translateUniv y₂ u : H₀¹(⊤Ω[3])) :
        H¹(⊤Ω[3])) : ℝ^[3] → ℝ) =ᵐ[volume] fun x ↦ f (x - y₁) + f (x - y₂) := by
  filter_upwards [w1p0_value_add3_ae (TauCeti.W1p0.translateUniv y₁ u)
      (TauCeti.W1p0.translateUniv y₂ u),
    value_translateUniv3_of_ae y₁ u hu, value_translateUniv3_of_ae y₂ u hu] with _ ha h₁ h₂
  exact ha.trans (congr_arg₂ (· + ·) h₁ h₂)
private lemma norm_lp_grad_smul_sq (c : ℝ)
    (g : Lp ℝ^[3] 2 (volume.restrict (⊤Ω[3] : Set ℝ^[3]))) :
    ‖c • g‖ ^ 2 = c ^ 2 * ‖g‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq (c • g), ← Lp.integral_norm_sq_eq_norm_sq g,
    ← integral_const_mul]
  exact integral_congr_ae ((Lp.coeFn_smul c g).mono fun _ hx ↦ by
    dsimp only; rw [hx, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs])
private lemma integral_sq_lp_add3 (f g : Lp ℝ 2 (volume.restrict (⊤Ω[3] : Set ℝ^[3]))) :
    (∫ x : ℝ^[3], |(f + g : Lp ℝ 2 (volume.restrict (⊤Ω[3] : Set ℝ^[3]))) x| ^ 2) =
      (∫ x : ℝ^[3], |f x| ^ 2) + (∫ x : ℝ^[3], |g x| ^ 2) + 2 * ∫ x : ℝ^[3], f x * g x := by
  have hf : Integrable (fun x : ℝ^[3] ↦ |f x| ^ 2) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ, sq_abs] using (Lp.memLp f).integrable_sq
  have hg : Integrable (fun x : ℝ^[3] ↦ |g x| ^ 2) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ, sq_abs] using (Lp.memLp g).integrable_sq
  have hfg : Integrable (fun x : ℝ^[3] ↦ f x * g x) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ, Pi.mul_def] using
      (Lp.memLp f).integrable_mul (Lp.memLp g)
  have hadd := Lp.coeFn_add f g
  simp only [Opens.coe_top, Measure.restrict_univ] at hadd
  have hae : (fun x : ℝ^[3] ↦ |(f + g : Lp ℝ 2 (volume.restrict (⊤Ω[3] : Set ℝ^[3]))) x| ^ 2)
      =ᵐ[volume] fun x : ℝ^[3] ↦ (|f x| ^ 2 + |g x| ^ 2) + 2 * (f x * g x) :=
    hadd.mono fun _ hx ↦ by dsimp only; rw [hx, Pi.add_apply, sq_abs, sq_abs, sq_abs]; ring
  have hfg_sum : Integrable (fun x : ℝ^[3] ↦ |f x| ^ 2 + |g x| ^ 2) volume := hf.add hg
  rw [integral_congr_ae hae, integral_add hfg_sum (hfg.const_mul 2), integral_add hf hg,
    integral_const_mul]

/-- Two-profile $L^2(\mathbb{R}^3)$ mass expansion with explicit spatial overlap integral:
$M[u + v] = M[u] + M[v] + 2 \int_{\mathbb{R}^3} u(x) v(x) \, dx$. -/
theorem zkMass_add (u v : H₀¹(⊤Ω[3])) :
    zkMass (u + v) = zkMass u + zkMass v +
      2 * ∫ x : ℝ^[3],
        TauCeti.W1p.value (u : H¹(⊤Ω[3])) x * TauCeti.W1p.value (v : H¹(⊤Ω[3])) x := by
  have hval := (congrArg (fun w : Lp ℝ 2 (volume.restrict (⊤Ω[3] : Set ℝ^[3])) ↦
      ∫ x : ℝ^[3], |w x| ^ 2) (w1p0_value_add3 u v)).trans
    (integral_sq_lp_add3 (TauCeti.W1p.value (u : H¹(⊤Ω[3]))) (TauCeti.W1p.value (v : H¹(⊤Ω[3]))))
  linear_combination zkMass_eq_integral_sq (u + v) - zkMass_eq_integral_sq u -
    zkMass_eq_integral_sq v + hval

/-- Amplitude scaling of the 3D critical ZK energy functional:
$E[c u] = \frac{1}{2} c^2 \|\nabla u\|_{L^2(\mathbb{R}^3)}^2 -
\frac{3}{10} |c|^{10/3} \int_{\mathbb{R}^3} |u(x)|^{10/3} \, dx$. -/
theorem zkCritEnergy3D_smul (c : ℝ) (u : H₀¹(⊤Ω[3])) :
    zkCritEnergy3D (c • u) =
      (1 / 2 : ℝ) * c ^ 2 * ‖TauCeti.W1p.gradient (u : H¹(⊤Ω[3]))‖ ^ 2 -
        (3 / 10 : ℝ) * |c| ^ (10 / 3 : ℝ) *
          ∫ x : ℝ^[3], |TauCeti.W1p.value (u : H¹(⊤Ω[3])) x| ^ (10 / 3 : ℝ) := by
  have hg := (congrArg (fun z ↦ ‖z‖ ^ 2) (w1p0_gradient_smul3 c u)).trans
    (norm_lp_grad_smul_sq c (TauCeti.W1p.gradient (u : H¹(⊤Ω[3]))))
  have hae : (fun x : ℝ^[3] ↦
      |TauCeti.W1p.value ((c • u : H₀¹(⊤Ω[3])) : H¹(⊤Ω[3])) x| ^ (10 / 3 : ℝ))
      =ᵐ[volume] fun x ↦ |c| ^ (10 / 3 : ℝ) *
        |TauCeti.W1p.value (u : H¹(⊤Ω[3])) x| ^ (10 / 3 : ℝ) :=
    (w1p0_value_smul3_ae c u).mono fun _ hx ↦ by
      dsimp only at hx ⊢; rw [hx, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  have hpot :
      (∫ x : ℝ^[3], |TauCeti.W1p.value ((c • u : H₀¹(⊤Ω[3])) : H¹(⊤Ω[3])) x| ^ (10 / 3 : ℝ)) =
        |c| ^ (10 / 3 : ℝ) *
          ∫ x : ℝ^[3], |TauCeti.W1p.value (u : H¹(⊤Ω[3])) x| ^ (10 / 3 : ℝ) := by
    rw [integral_congr_ae hae, integral_const_mul]
  linear_combination zkCritEnergy3D_eq (c • u) + (1 / 2 : ℝ) * hg - (3 / 10 : ℝ) * hpot

end ScalingAndSuperposition

/-! ### Section 5.1: Perturbed ground-state initial data $u_0 = A Q$ -/

section PerturbedGroundState

/-- Perturbed ground-state initial data $u_0(X) = A Q(X)$ in $H^1(\mathbb{R}^3)$. -/
def scaledGroundState3D (A : ℝ) : H₀¹(⊤Ω[3]) := A • groundState3D
/-- Definitional equality for `Papers.arxiv_2608_15086.scaledGroundState3D`. -/
theorem scaledGroundState3D_def (A : ℝ) : scaledGroundState3D A = A • groundState3D := by rfl
/-- At zero amplitude $A = 0$, `scaledGroundState3D` vanishes. -/
@[simp, grind =] theorem scaledGroundState3D_zero : scaledGroundState3D 0 = 0 := by
  rw [scaledGroundState3D_def, zero_smul ℝ groundState3D]
/-- At unit amplitude $A = 1$, `scaledGroundState3D` recovers `groundState3D`. -/
@[simp, grind =] theorem scaledGroundState3D_one : scaledGroundState3D 1 = groundState3D := by
  rw [scaledGroundState3D_def, one_smul ℝ groundState3D]
/-- Oddness of `scaledGroundState3D` in the amplitude parameter $A$. -/
@[simp, grind =] theorem scaledGroundState3D_neg (A : ℝ) :
    scaledGroundState3D (-A) = -scaledGroundState3D A := by
  rw [scaledGroundState3D_def, scaledGroundState3D_def]
  refine TauCeti.W1p0.ext_value (p := 2) (Lp.ext ?_)
  simp only [Opens.coe_top, Measure.restrict_univ]
  filter_upwards [w1p0_value_smul3_ae (-A) groundState3D, w1p0_value_neg3_ae (A • groundState3D),
    w1p0_value_smul3_ae A groundState3D] with x h1 h2 h3
  have halg : -A * TauCeti.W1p.value (groundState3D : H¹(⊤Ω[3])) x =
      -(A * TauCeti.W1p.value (groundState3D : H¹(⊤Ω[3])) x) := by ring
  exact h1.trans (halg.trans ((congrArg Neg.neg h3.symm).trans h2.symm))
/-- Almost-everywhere pointwise formula $(A Q)(X) = A \, Q(X)$ for `scaledGroundState3D A`. -/
theorem value_scaledGroundState3D_ae (A : ℝ) :
    (TauCeti.W1p.value (scaledGroundState3D A : H¹(⊤Ω[3])) : ℝ^[3] → ℝ) =ᵐ[volume]
      fun x ↦ A * groundState3DFun x := by
  rw [scaledGroundState3D_def]
  filter_upwards [w1p0_value_smul3_ae A groundState3D, value_groundState3D_ae] with _ hx hq
  rw [hx, hq]
/-- Almost-everywhere weak-gradient formula $\nabla(A Q)(X) = A \nabla Q(X)$ for
`scaledGroundState3D A`. -/
theorem gradient_scaledGroundState3D_ae (A : ℝ) :
    (TauCeti.W1p.gradient (scaledGroundState3D A : H¹(⊤Ω[3])) : ℝ^[3] → ℝ^[3]) =ᵐ[volume]
      fun x ↦ A • ∇ groundState3DFun x := by
  rw [scaledGroundState3D_def]
  filter_upwards [w1p0_gradient_smul3_ae A groundState3D, gradient_groundState3D_ae] with _ hx hq
  exact hx.trans (congrArg (A • ·) hq)
/-- Quadratic mass scaling $M[A Q] = A^2 M[Q]$ for perturbed ground-state initial data. -/
@[simp, grind =] theorem zkMass_scaledGroundState3D (A : ℝ) :
    zkMass (scaledGroundState3D A) = A ^ 2 * zkMass groundState3D := by
  rw [scaledGroundState3D_def, zkMass_smul]
/-- Kinetic-minus-potential decomposition of the 3D critical energy $E[A Q]$. -/
theorem zkCritEnergy3D_scaledGroundState3D_parts (A : ℝ) :
    zkCritEnergy3D (scaledGroundState3D A) =
      (1 / 2 : ℝ) * A ^ 2 * ‖TauCeti.W1p.gradient (groundState3D : H¹(⊤Ω[3]))‖ ^ 2 -
        (3 / 10 : ℝ) * |A| ^ (10 / 3 : ℝ) *
          ∫ x : ℝ^[3], |TauCeti.W1p.value (groundState3D : H¹(⊤Ω[3])) x| ^ (10 / 3 : ℝ) := by
  rw [scaledGroundState3D_def, zkCritEnergy3D_smul]
/-- Closed-form Pokhozhaev energy identity
$E[A Q] = \frac{3}{4} (A^2 - |A|^{10/3}) M[Q]$ for perturbed ground-state initial data. -/
theorem zkCritEnergy3D_scaledGroundState3D (A : ℝ) :
    zkCritEnergy3D (scaledGroundState3D A) =
      (3 / 4 : ℝ) * (A ^ 2 - |A| ^ (10 / 3 : ℝ)) * zkMass groundState3D := by
  rw [zkCritEnergy3D_scaledGroundState3D_parts, groundState3D_norm_gradient_sq,
    groundState3D_integral_rpow]; ring
/-- Subcritical perturbed ground-state regime ($0 < |A| < 1$): strictly subthreshold mass
$M[A Q] < M[Q]$ and strictly positive critical energy $0 < E[A Q]$. -/
theorem zkMass_lt_and_zkCritEnergy3D_pos_scaledGroundState3D {A : ℝ}
    (hA0 : 0 < |A|) (hA1 : |A| < 1) :
    zkMass (scaledGroundState3D A) < zkMass groundState3D ∧
      0 < zkCritEnergy3D (scaledGroundState3D A) := by
  have hsq_lt : A ^ 2 < 1 := by rw [← sq_abs]; nlinarith
  have hrpow_lt : |A| ^ (10 / 3 : ℝ) < A ^ 2 := by
    have h := Real.rpow_lt_rpow_of_exponent_gt hA0 hA1 (by norm_num : (2 : ℝ) < 10 / 3)
    rwa [Real.rpow_two, sq_abs] at h
  exact ⟨by rw [zkMass_scaledGroundState3D]; exact
      (mul_lt_mul_of_pos_right hsq_lt zkMass_groundState3D_pos).trans_eq (one_mul _),
    by rw [zkCritEnergy3D_scaledGroundState3D]; exact
      mul_pos (mul_pos (by norm_num) (sub_pos.mpr hrpow_lt)) zkMass_groundState3D_pos⟩
/-- Supercritical perturbed ground-state regime ($1 < |A|$): strictly supercritical mass
$M[Q] < M[A Q]$ and strictly negative critical energy $E[A Q] < 0$. -/
theorem zkMass_gt_and_zkCritEnergy3D_neg_scaledGroundState3D {A : ℝ} (hA1 : 1 < |A|) :
    zkMass groundState3D < zkMass (scaledGroundState3D A) ∧
      zkCritEnergy3D (scaledGroundState3D A) < 0 := by
  have hsq_gt : 1 < A ^ 2 := by rw [← sq_abs]; nlinarith
  have hrpow_gt : A ^ 2 < |A| ^ (10 / 3 : ℝ) := by
    have h := Real.rpow_lt_rpow_of_exponent_lt hA1 (by norm_num : (2 : ℝ) < 10 / 3)
    rwa [Real.rpow_two, sq_abs] at h
  exact ⟨by rw [zkMass_scaledGroundState3D]; exact
      (one_mul _).symm.trans_lt (mul_lt_mul_of_pos_right hsq_gt zkMass_groundState3D_pos),
    by rw [zkCritEnergy3D_scaledGroundState3D]; exact
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr hrpow_gt))
        zkMass_groundState3D_pos⟩
/-- Paper benchmark witness $u_0 = 1.1 Q$ (`A = 11 / 10`): strictly supercritical mass
$M[Q] < M[1.1 Q]$ and strictly negative critical energy $E[1.1 Q] < 0$. -/
theorem zkMass_gt_and_zkCritEnergy3D_neg_scaledGroundState3D_eleven_tenths :
    zkMass groundState3D < zkMass (scaledGroundState3D (11 / 10 : ℝ)) ∧
      zkCritEnergy3D (scaledGroundState3D (11 / 10 : ℝ)) < 0 :=
  zkMass_gt_and_zkCritEnergy3D_neg_scaledGroundState3D (by norm_num)

end PerturbedGroundState

/-! ### Section 5.2: Single Gaussian initial data and mass/energy thresholds -/

section SingleGaussian

private lemma integrable_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    Integrable (fun t : ℝ ↦ t ^ 2 * Real.exp (-b * t ^ 2)) volume := by
  simpa only [Real.rpow_two] using
    integrable_rpow_mul_exp_neg_mul_sq hb (by norm_num : (-1 : ℝ) < 2)
private lemma tendsto_mul_exp_neg_mul_sq_atTop {b : ℝ} (hb : 0 < b) :
    Tendsto (fun t : ℝ ↦ -(t / (2 * b)) * Real.exp (-b * t ^ 2)) atTop (𝓝 0) := by
  have ho := rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hb 1
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t)) atTop (𝓝 0) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))).congr
      (fun t ↦ by simp only [Function.comp_apply, id_eq]; ring_nf)
  have h1 : Tendsto (fun t : ℝ ↦ t * Real.exp (-b * t ^ 2)) atTop (𝓝 0) :=
    (ho.tendsto_zero_of_tendsto hexp).congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _; rw [Real.rpow_one])
  simpa only [mul_zero] using (h1.const_mul (-(1 / (2 * b)))).congr (fun t ↦ by ring)
private lemma integral_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    (∫ t : ℝ, t ^ 2 * Real.exp (-b * t ^ 2)) = (1 / (2 * b)) * √(Real.pi / b) := by
  let F : ℝ → ℝ := fun t ↦ -(t / (2 * b)) * Real.exp (-b * t ^ 2)
  let f : ℝ → ℝ := fun t ↦ t ^ 2 * Real.exp (-b * t ^ 2) - (1 / (2 * b)) * Real.exp (-b * t ^ 2)
  have hderiv : ∀ t : ℝ, HasDerivAt F (f t) t := fun t ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ -(s / (2 * b))) (-(1 / (2 * b))) t :=
      ((hasDerivAt_id' t).div_const (2 * b)).neg.congr_deriv (by ring)
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-b * s ^ 2))
        ((-2 * b * t) * Real.exp (-b * t ^ 2)) t :=
      (((hasDerivAt_pow 2 t).const_mul (-b)).exp).congr_deriv (by ring)
    exact (hd1.mul hd2).congr_deriv (by dsimp only [f]; field_simp [hb.ne']; ring)
  have hint_f : Integrable f volume :=
    (integrable_sq_mul_exp_neg_mul_sq hb).sub ((integrable_exp_neg_mul_sq hb).const_mul _)
  have htop : Tendsto F atTop (𝓝 0) := tendsto_mul_exp_neg_mul_sq_atTop hb
  have hbot : Tendsto F atBot (𝓝 0) := by
    have h := (htop.comp tendsto_neg_atBot_atTop).neg; rw [neg_zero] at h
    exact h.congr fun t ↦ by dsimp only [F, Function.comp_apply]; ring_nf
  have hzero := integral_of_hasDerivAt_of_tendsto hderiv hint_f hbot htop
  rw [sub_zero, integral_sub (integrable_sq_mul_exp_neg_mul_sq hb)
    ((integrable_exp_neg_mul_sq hb).const_mul _), integral_const_mul, integral_gaussian b] at hzero
  linarith
private lemma sqrt_cube_eq_rpow_three_halves {s : ℝ} (hs : 0 ≤ s) :
    (√s) ^ 3 = s ^ (3 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hs]; norm_num
private lemma integrable_exp_neg_mul_norm_sq_3d {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ^[3] ↦ Real.exp (-b * ‖x‖ ^ 2)) volume := by
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding]
  have hfun : ((fun x : ℝ^[3] ↦ Real.exp (-b * ‖x‖ ^ 2)) ∘ WithLp.toLp 2) =
      fun v : Fin 3 → ℝ ↦ ∏ j : Fin 3, Real.exp (-b * v j ^ 2) := by
    ext v; dsimp only [Function.comp_apply]
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, ← Real.exp_sum]
  change Integrable ((fun x : ℝ^[3] ↦ Real.exp (-b * ‖x‖ ^ 2)) ∘ WithLp.toLp 2) volume
  rw [hfun]; exact Integrable.fintype_prod (f := fun _ (t : ℝ) ↦ Real.exp (-b * t ^ 2))
    (fun _ ↦ integrable_exp_neg_mul_sq hb)
private lemma integral_exp_neg_mul_norm_sq_3d {b : ℝ} (hb : 0 < b) :
    (∫ x : ℝ^[3], Real.exp (-b * ‖x‖ ^ 2)) = (Real.pi / b) ^ (3 / 2 : ℝ) := by
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding]
  have hfun : (fun v : Fin 3 → ℝ ↦ Real.exp (-b * ‖(WithLp.toLp 2 v : ℝ^[3])‖ ^ 2)) =
      fun v : Fin 3 → ℝ ↦ ∏ j : Fin 3, Real.exp (-b * v j ^ 2) := by
    ext v; rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, ← Real.exp_sum]
  rw [hfun, integral_fintype_prod_volume_eq_prod (f := fun _ (t : ℝ) ↦ Real.exp (-b * t ^ 2))]
  simp only [integral_gaussian b, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact sqrt_cube_eq_rpow_three_halves (div_nonneg Real.pi_pos.le hb.le)
private lemma coord_sq_gaussian_eq_prod {b : ℝ} (i : Fin 3) (v : Fin 3 → ℝ) :
    v i ^ 2 * Real.exp (-b * ‖(WithLp.toLp 2 v : ℝ^[3])‖ ^ 2) =
      ∏ j : Fin 3, (if j = i then v j ^ 2 else 1) * Real.exp (-b * v j ^ 2) := by
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum, EuclideanSpace.real_norm_sq_eq]
  have hprod : (∏ j : Fin 3, if j = i then v j ^ 2 else 1) = v i ^ 2 := by
    simp [Finset.prod_ite_eq']
  rw [hprod]
private lemma integrable_coord_sq_mul_exp_neg_mul_norm_sq_3d {b : ℝ} (hb : 0 < b) (i : Fin 3) :
    Integrable (fun x : ℝ^[3] ↦ x i ^ 2 * Real.exp (-b * ‖x‖ ^ 2)) volume := by
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding]
  change Integrable (fun v : Fin 3 → ℝ ↦
    v i ^ 2 * Real.exp (-b * ‖(WithLp.toLp 2 v : ℝ^[3])‖ ^ 2)) volume
  simp_rw [coord_sq_gaussian_eq_prod i]
  refine Integrable.fintype_prod
    (f := fun j (t : ℝ) ↦ (if j = i then t ^ 2 else 1) * Real.exp (-b * t ^ 2)) fun j ↦ ?_
  rcases eq_or_ne j i with rfl | hji
  · simpa only [↓reduceIte] using integrable_sq_mul_exp_neg_mul_sq hb
  · simpa only [hji, ↓reduceIte, one_mul] using integrable_exp_neg_mul_sq hb
private lemma norm_sq_mul_exp_eq_add3 {b : ℝ} (x : ℝ^[3]) :
    ‖x‖ ^ 2 * Real.exp (-b * ‖x‖ ^ 2) =
      (x 0 ^ 2 * Real.exp (-b * ‖x‖ ^ 2) + x 1 ^ 2 * Real.exp (-b * ‖x‖ ^ 2)) +
        x 2 ^ 2 * Real.exp (-b * ‖x‖ ^ 2) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; ring
private lemma integrable_norm_sq_mul_exp_neg_mul_norm_sq_3d {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ^[3] ↦ ‖x‖ ^ 2 * Real.exp (-b * ‖x‖ ^ 2)) volume := by
  simp_rw [norm_sq_mul_exp_eq_add3]
  exact ((integrable_coord_sq_mul_exp_neg_mul_norm_sq_3d hb 0).add
    (integrable_coord_sq_mul_exp_neg_mul_norm_sq_3d hb 1)).add
    (integrable_coord_sq_mul_exp_neg_mul_norm_sq_3d hb 2)
private lemma integral_norm_sq_mul_exp_neg_mul_norm_sq_3d {b : ℝ} (hb : 0 < b) :
    (∫ x : ℝ^[3], ‖x‖ ^ 2 * Real.exp (-b * ‖x‖ ^ 2)) =
      (3 / (2 * b)) * (Real.pi / b) ^ (3 / 2 : ℝ) := by
  have hcoord : ∀ i : Fin 3, (∫ x : ℝ^[3], x i ^ 2 * Real.exp (-b * ‖x‖ ^ 2)) =
      (1 / (2 * b)) * (Real.pi / b) ^ (3 / 2 : ℝ) := fun i ↦ by
    rw [← (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding]
    change (∫ v : Fin 3 → ℝ, v i ^ 2 * Real.exp (-b * ‖(WithLp.toLp 2 v : ℝ^[3])‖ ^ 2)) = _
    simp_rw [coord_sq_gaussian_eq_prod i]
    rw [integral_fintype_prod_volume_eq_prod
      (f := fun j (t : ℝ) ↦ (if j = i then t ^ 2 else 1) * Real.exp (-b * t ^ 2))]
    have hfac : ∀ j : Fin 3, (∫ t : ℝ, (if j = i then t ^ 2 else 1) * Real.exp (-b * t ^ 2)) =
        (if j = i then 1 / (2 * b) else 1) * √(Real.pi / b) := fun j ↦ by
      rcases eq_or_ne j i with rfl | hji
      · simp only [↓reduceIte, integral_sq_mul_exp_neg_mul_sq hb]
      · simp only [hji, ↓reduceIte, one_mul, integral_gaussian b]
    have hite : (∏ j : Fin 3, if j = i then 1 / (2 * b) else 1) = 1 / (2 * b) := by
      simp [Finset.prod_ite_eq']
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      hite, sqrt_cube_eq_rpow_three_halves (div_nonneg Real.pi_pos.le hb.le)]
  have hi := integrable_coord_sq_mul_exp_neg_mul_norm_sq_3d hb
  have hi01 : Integrable (fun x : ℝ^[3] ↦
      x 0 ^ 2 * Real.exp (-b * ‖x‖ ^ 2) + x 1 ^ 2 * Real.exp (-b * ‖x‖ ^ 2)) volume :=
    (hi 0).add (hi 1)
  simp_rw [norm_sq_mul_exp_eq_add3]
  rw [integral_add hi01 (hi 2), integral_add (hi 0) (hi 1), hcoord 0, hcoord 1, hcoord 2]; ring

/-- Classical 3D centered Gaussian profile $g_{A, \alpha}(X) = A e^{-\alpha \|X\|^2}$ on
$\mathbb{R}^3$. -/
def gaussian3DFun (A α : ℝ) (x : ℝ^[3]) : ℝ := A * Real.exp (-α * ‖x‖ ^ 2)
/-- Definitional equality for `Papers.arxiv_2608_15086.gaussian3DFun`. -/
theorem gaussian3DFun_def (A α : ℝ) (x : ℝ^[3]) :
    gaussian3DFun A α x = A * Real.exp (-α * ‖x‖ ^ 2) := by rfl
/-- At zero amplitude $A = 0$, `gaussian3DFun` vanishes identically. -/
@[simp, grind =] theorem gaussian3DFun_zero_left (α : ℝ) (x : ℝ^[3]) :
    gaussian3DFun 0 α x = 0 := by rw [gaussian3DFun_def, zero_mul]
/-- At the origin $X = 0$, `gaussian3DFun A α 0 = A`. -/
@[simp, grind =] theorem gaussian3DFun_at_zero (A α : ℝ) : gaussian3DFun A α 0 = A := by
  rw [gaussian3DFun_def, norm_zero, zero_pow two_ne_zero, mul_zero, Real.exp_zero, mul_one]
/-- `gaussian3DFun A α` is $C^2$ on $\mathbb{R}^3$. -/
theorem contDiff_gaussian3DFun (A α : ℝ) : ContDiff ℝ 2 (gaussian3DFun A α) :=
  contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_norm_sq ℝ)))
/-- Explicit gradient formula $\nabla g_{A, \alpha}(X) = -2 \alpha \, g_{A, \alpha}(X) \, X$ on
$\mathbb{R}^3$. -/
theorem gradient_gaussian3DFun (A α : ℝ) (x : ℝ^[3]) :
    ∇ (gaussian3DFun A α) x = (-2 * α * gaussian3DFun A α x) • x := by
  have hfd : HasFDerivAt (gaussian3DFun A α)
      ((-2 * α * gaussian3DFun A α x) • innerSL ℝ x) x := by
    have hns : HasFDerivAt (fun y : ℝ^[3] ↦ -α * ‖y‖ ^ 2) ((-2 * α) • innerSL ℝ x) x := by
      refine (((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (-α)).congr_fderiv ?_
      ext v; simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
    refine (hns.exp.const_mul A).congr_fderiv ?_
    ext v; simp only [gaussian3DFun_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
  apply (InnerProductSpace.toDual ℝ ℝ^[3]).injective; ext v
  rw [InnerProductSpace.toDual_apply_apply, inner_gradient_left, hfd.fderiv,
    InnerProductSpace.toDual_apply_apply]
  simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, inner_smul_left,
    RCLike.conj_to_real, smul_eq_mul]

private lemma norm_gradient_gaussian3DFun_sq (A α : ℝ) (x : ℝ^[3]) :
    ‖∇ (gaussian3DFun A α) x‖ ^ 2 =
      (4 * α ^ 2 * A ^ 2) * (‖x‖ ^ 2 * Real.exp (-(2 * α) * ‖x‖ ^ 2)) := by
  rw [gradient_gaussian3DFun, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, gaussian3DFun_def,
    mul_pow (-2 * α), mul_pow A (Real.exp _), ← Real.exp_nat_mul]
  push_cast; ring_nf

/-- For $\alpha > 0$, `gaussian3DFun A α` belongs to $L^2(\mathbb{R}^3)$. -/
theorem memLp_gaussian3DFun_val (A : ℝ) {α : ℝ} (hα : 0 < α) :
    MemLp (gaussian3DFun A α) 2 (volume.restrict ⊤Ω[3]) := by
  simp only [Opens.coe_top, Measure.restrict_univ]
  rw [memLp_two_iff_integrable_sq_norm (contDiff_gaussian3DFun A α).continuous.aestronglyMeasurable]
  have hfun : (fun x : ℝ^[3] ↦ ‖gaussian3DFun A α x‖ ^ 2) =
      fun x : ℝ^[3] ↦ A ^ 2 * Real.exp (-(2 * α) * ‖x‖ ^ 2) := by
    ext x; rw [Real.norm_eq_abs, sq_abs, gaussian3DFun_def, mul_pow, ← Real.exp_nat_mul]
    push_cast; ring_nf
  rw [hfun]; exact (integrable_exp_neg_mul_norm_sq_3d (by positivity)).const_mul (A ^ 2)
/-- For $\alpha > 0$, $\nabla(\mathrm{gaussian3DFun}\; A\; \alpha)$ belongs to
$L^2(\mathbb{R}^3; \mathbb{R}^3)$. -/
theorem memLp_gaussian3DFun_grad (A : ℝ) {α : ℝ} (hα : 0 < α) :
    MemLp (∇ (gaussian3DFun A α)) 2 (volume.restrict ⊤Ω[3]) := by
  simp only [Opens.coe_top, Measure.restrict_univ]
  have hcont : Continuous (∇ (gaussian3DFun A α)) := by
    rw [show ∇ (gaussian3DFun A α) = fun x : ℝ^[3] ↦ (-2 * α * gaussian3DFun A α x) • x from
      funext (gradient_gaussian3DFun A α)]
    exact (continuous_const.mul (contDiff_gaussian3DFun A α).continuous).smul continuous_id
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  simp_rw [norm_gradient_gaussian3DFun_sq]
  exact (integrable_norm_sq_mul_exp_neg_mul_norm_sq_3d (by positivity)).const_mul _

private def gaussian3DW1p (A α : ℝ) (hα : 0 < α) : H¹(⊤Ω[3]) :=
  TauCeti.W1p.mk ((memLp_gaussian3DFun_val A hα).toLp _)
    ((memLp_gaussian3DFun_grad A hα).toLp _) <| by
      have hcl := TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) (Ω := ⊤Ω[3])
        ((contDiff_gaussian3DFun A α).of_le one_le_two).contDiffOn
      refine (hcl.congr_ae (memLp_gaussian3DFun_val A hα).coeFn_toLp.symm).congr_ae_deriv ?_
      filter_upwards [(memLp_gaussian3DFun_grad A hα).coeFn_toLp] with x hx; rw [hx]

/-- Single-Gaussian initial data $u_0(X) = A e^{-\alpha \|X\|^2}$ in $H^1(\mathbb{R}^3)$ for
$\alpha > 0$. -/
def gaussian3D (A α : ℝ) (hα : 0 < α) : H₀¹(⊤Ω[3]) :=
  ⟨gaussian3DW1p A α hα,
    TauCeti.W1p.mem_w1p0Submodule_top ENNReal.ofNat_ne_top (gaussian3DW1p A α hα)⟩
/-- Definitional characterization of the $L^2(\mathbb{R}^3)$ value and weak-gradient components of
`Papers.arxiv_2608_15086.gaussian3D`. -/
theorem gaussian3D_def (A α : ℝ) (hα : 0 < α) :
    TauCeti.W1p.value (gaussian3D A α hα : H¹(⊤Ω[3])) =
        (memLp_gaussian3DFun_val A hα).toLp (gaussian3DFun A α) ∧
      TauCeti.W1p.gradient (gaussian3D A α hα : H¹(⊤Ω[3])) =
        (memLp_gaussian3DFun_grad A hα).toLp (∇ (gaussian3DFun A α)) :=
  ⟨TauCeti.W1p.value_mk _ _ _, TauCeti.W1p.gradient_mk _ _ _⟩
/-- Almost-everywhere pointwise value formula for `gaussian3D A α hα`. -/
theorem value_gaussian3D_ae (A : ℝ) {α : ℝ} (hα : 0 < α) :
    (TauCeti.W1p.value (gaussian3D A α hα : H¹(⊤Ω[3])) : ℝ^[3] → ℝ) =ᵐ[volume]
      gaussian3DFun A α := by
  have h : (TauCeti.W1p.value (gaussian3D A α hα : H¹(⊤Ω[3])) : ℝ^[3] → ℝ)
      =ᵐ[volume.restrict ⊤Ω[3]] gaussian3DFun A α := by
    rw [(gaussian3D_def A α hα).1]; exact (memLp_gaussian3DFun_val A hα).coeFn_toLp
  simpa only [Opens.coe_top, Measure.restrict_univ] using h
/-- Almost-everywhere weak-gradient formula for `gaussian3D A α hα`. -/
theorem gradient_gaussian3D_ae (A : ℝ) {α : ℝ} (hα : 0 < α) :
    (TauCeti.W1p.gradient (gaussian3D A α hα : H¹(⊤Ω[3])) : ℝ^[3] → ℝ^[3]) =ᵐ[volume]
      ∇ (gaussian3DFun A α) := by
  have h : (TauCeti.W1p.gradient (gaussian3D A α hα : H¹(⊤Ω[3])) : ℝ^[3] → ℝ^[3])
      =ᵐ[volume.restrict ⊤Ω[3]] ∇ (gaussian3DFun A α) := by
    rw [(gaussian3D_def A α hα).2]; exact (memLp_gaussian3DFun_grad A hα).coeFn_toLp
  simpa only [Opens.coe_top, Measure.restrict_univ] using h
/-- At zero amplitude $A = 0$, `gaussian3D` vanishes in $H^1(\mathbb{R}^3)$. -/
@[simp, grind =] theorem gaussian3D_zero_left {α : ℝ} (hα : 0 < α) : gaussian3D 0 α hα = 0 := by
  refine TauCeti.W1p0.ext_value (p := 2) (Lp.ext ?_)
  rw [Submodule.coe_zero, TauCeti.W1p.value_zero]
  have hz := Lp.coeFn_zero ℝ 2 (volume.restrict (⊤Ω[3] : Set ℝ^[3]))
  simp only [Opens.coe_top, Measure.restrict_univ] at hz ⊢
  filter_upwards [value_gaussian3D_ae 0 hα, hz] with x hx h0
  rw [hx, gaussian3DFun_zero_left, h0, Pi.zero_apply]
/-- Exact $L^2(\mathbb{R}^3)$ mass of a 3D Gaussian:
$M[A e^{-\alpha \|X\|^2}] = A^2 \bigl(\frac{\pi}{2 \alpha}\bigr)^{3/2}$ ($\alpha > 0$). -/
theorem zkMass_gaussian3D (A : ℝ) {α : ℝ} (hα : 0 < α) :
    zkMass (gaussian3D A α hα) = A ^ 2 * (Real.pi / (2 * α)) ^ (3 / 2 : ℝ) := by
  rw [zkMass_eq_integral_sq]
  have hae : (fun x : ℝ^[3] ↦ |TauCeti.W1p.value (gaussian3D A α hα : H¹(⊤Ω[3])) x| ^ 2)
      =ᵐ[volume] fun x : ℝ^[3] ↦ A ^ 2 * Real.exp (-(2 * α) * ‖x‖ ^ 2) :=
    (value_gaussian3D_ae A hα).mono fun x hx ↦ by
      dsimp only; rw [hx, sq_abs, gaussian3DFun_def, mul_pow, ← Real.exp_nat_mul]
      push_cast; ring_nf
  rw [integral_congr_ae hae, integral_const_mul,
    integral_exp_neg_mul_norm_sq_3d (by positivity : 0 < 2 * α)]
/-- Exact squared weak-gradient norm of `gaussian3D A α hα`:
$\|\nabla(A e^{-\alpha \|X\|^2})\|_{L^2(\mathbb{R}^3)}^2 =
3 \alpha A^2 \bigl(\frac{\pi}{2 \alpha}\bigr)^{3/2}$. -/
theorem gaussian3D_norm_gradient_sq (A : ℝ) {α : ℝ} (hα : 0 < α) :
    ‖TauCeti.W1p.gradient (gaussian3D A α hα : H¹(⊤Ω[3]))‖ ^ 2 =
      3 * α * A ^ 2 * (Real.pi / (2 * α)) ^ (3 / 2 : ℝ) := by
  have h := Lp.integral_norm_sq_eq_norm_sq (TauCeti.W1p.gradient (gaussian3D A α hα : H¹(⊤Ω[3])))
  simp only [Opens.coe_top, Measure.restrict_univ] at h; rw [← h]
  have hae : (fun x : ℝ^[3] ↦ ‖TauCeti.W1p.gradient (gaussian3D A α hα : H¹(⊤Ω[3])) x‖ ^ 2)
      =ᵐ[volume]
      fun x : ℝ^[3] ↦ (4 * α ^ 2 * A ^ 2) * (‖x‖ ^ 2 * Real.exp (-(2 * α) * ‖x‖ ^ 2)) :=
    (gradient_gaussian3D_ae A hα).mono fun x hx ↦ by
      dsimp only; rw [hx, norm_gradient_gaussian3DFun_sq]
  rw [integral_congr_ae hae, integral_const_mul,
    integral_norm_sq_mul_exp_neg_mul_norm_sq_3d (by positivity : 0 < 2 * α)]
  field_simp [hα.ne']; ring
/-- Exact $L^{10/3}(\mathbb{R}^3)$ potential integral of `gaussian3D A α hα`:
$\int_{\mathbb{R}^3} |A e^{-\alpha \|X\|^2}|^{10/3} \, dX =
|A|^{10/3} \bigl(\frac{3 \pi}{10 \alpha}\bigr)^{3/2}$. -/
theorem gaussian3D_integral_rpow (A : ℝ) {α : ℝ} (hα : 0 < α) :
    (∫ x : ℝ^[3], |TauCeti.W1p.value (gaussian3D A α hα : H¹(⊤Ω[3])) x| ^ (10 / 3 : ℝ)) =
      |A| ^ (10 / 3 : ℝ) * (3 * Real.pi / (10 * α)) ^ (3 / 2 : ℝ) := by
  have hae : (fun x : ℝ^[3] ↦
        |TauCeti.W1p.value (gaussian3D A α hα : H¹(⊤Ω[3])) x| ^ (10 / 3 : ℝ))
      =ᵐ[volume] fun x : ℝ^[3] ↦ |A| ^ (10 / 3 : ℝ) * Real.exp (-(10 * α / 3) * ‖x‖ ^ 2) :=
    (value_gaussian3D_ae A hα).mono fun x hx ↦ by
      dsimp only; rw [hx, gaussian3DFun_def, abs_mul, abs_of_pos (Real.exp_pos _),
        Real.mul_rpow (abs_nonneg A) (Real.exp_pos _).le, ← Real.exp_mul]; congr 2; ring
  rw [integral_congr_ae hae, integral_const_mul,
    integral_exp_neg_mul_norm_sq_3d (by positivity : 0 < 10 * α / 3),
    show Real.pi / (10 * α / 3) = 3 * Real.pi / (10 * α) by field_simp [hα.ne']]

/-- Gaussian mass-threshold amplitude
$A_M(\alpha) = \sqrt{M[Q]} \bigl(\frac{2 \alpha}{\pi}\bigr)^{3/4}$. -/
def gaussianMassThreshold (α : ℝ) : ℝ :=
  √(zkMass groundState3D) * (2 * α / Real.pi) ^ (3 / 4 : ℝ)
/-- Definitional equality for `Papers.arxiv_2608_15086.gaussianMassThreshold`. -/
theorem gaussianMassThreshold_def (α : ℝ) :
    gaussianMassThreshold α = √(zkMass groundState3D) * (2 * α / Real.pi) ^ (3 / 4 : ℝ) := by rfl
/-- Equivalent $L^2$-norm formula
$A_M(\alpha) = \|Q\|_{L^2(\mathbb{R}^3)} \bigl(\frac{2 \alpha}{\pi}\bigr)^{3/4}$ for
`gaussianMassThreshold`. -/
theorem gaussianMassThreshold_eq_norm_value (α : ℝ) :
    gaussianMassThreshold α =
      ‖TauCeti.W1p.value (groundState3D : H¹(⊤Ω[3]))‖ * (2 * α / Real.pi) ^ (3 / 4 : ℝ) := by
  rw [gaussianMassThreshold_def, zkMass_def, Real.sqrt_sq (norm_nonneg _)]
/-- For $\alpha > 0$, the Gaussian mass-threshold amplitude $A_M(\alpha)$ is strictly positive. -/
theorem gaussianMassThreshold_pos {α : ℝ} (hα : 0 < α) : 0 < gaussianMassThreshold α := by
  rw [gaussianMassThreshold_def]
  exact mul_pos (Real.sqrt_pos.mpr zkMass_groundState3D_pos)
    (Real.rpow_pos_of_pos (div_pos (by positivity) Real.pi_pos) _)

private lemma sq_gaussianMassThreshold_mul {α : ℝ} (hα : 0 < α) :
    (gaussianMassThreshold α) ^ 2 * (Real.pi / (2 * α)) ^ (3 / 2 : ℝ) = zkMass groundState3D := by
  have h1 : 0 < 2 * α / Real.pi := div_pos (by positivity) Real.pi_pos
  have h2 : 0 < Real.pi / (2 * α) := div_pos Real.pi_pos (by positivity)
  rw [gaussianMassThreshold_def, mul_pow, Real.sq_sqrt zkMass_groundState3D_pos.le,
    ← Real.rpow_two ((2 * α / Real.pi) ^ (3 / 4 : ℝ)), ← Real.rpow_mul h1.le,
    show (3 / 4 : ℝ) * 2 = 3 / 2 by norm_num, mul_assoc, ← Real.mul_rpow h1.le h2.le,
    show (2 * α / Real.pi) * (Real.pi / (2 * α)) = 1 by field_simp [hα.ne', Real.pi_pos.ne'],
    Real.one_rpow, mul_one]

/-- At $A = A_M(\alpha)$ ($\alpha > 0$), the single Gaussian attains the exact ground-state mass
$M[Q]$. -/
@[simp, grind =] theorem zkMass_gaussian3D_gaussianMassThreshold {α : ℝ} (hα : 0 < α) :
    zkMass (gaussian3D (gaussianMassThreshold α) α hα) = zkMass groundState3D := by
  rw [zkMass_gaussian3D _ hα, sq_gaussianMassThreshold_mul hα]
/-- Sharp mass-threshold criterion: for $\alpha > 0$,
$M[A e^{-\alpha \|X\|^2}] < M[Q] \iff |A| < A_M(\alpha)$. -/
theorem zkMass_gaussian3D_lt_iff {A α : ℝ} (hα : 0 < α) :
    zkMass (gaussian3D A α hα) < zkMass groundState3D ↔ |A| < gaussianMassThreshold α := by
  have hp : 0 < (Real.pi / (2 * α)) ^ (3 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (div_pos Real.pi_pos (by positivity)) _
  rw [zkMass_gaussian3D A hα, ← sq_gaussianMassThreshold_mul hα, mul_lt_mul_iff_left₀ hp,
    sq_lt_sq, abs_of_pos (gaussianMassThreshold_pos hα)]
/-- Critical mass equality characterization: for $\alpha > 0$,
$M[A e^{-\alpha \|X\|^2}] = M[Q] \iff |A| = A_M(\alpha)$. -/
theorem zkMass_gaussian3D_eq_iff {A α : ℝ} (hα : 0 < α) :
    zkMass (gaussian3D A α hα) = zkMass groundState3D ↔ |A| = gaussianMassThreshold α := by
  have hp : (Real.pi / (2 * α)) ^ (3 / 2 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos (div_pos Real.pi_pos (by positivity)) _).ne'
  rw [zkMass_gaussian3D A hα, ← sq_gaussianMassThreshold_mul hα, mul_eq_mul_right_iff,
    or_iff_left hp, sq_eq_sq_iff_abs_eq_abs, abs_of_pos (gaussianMassThreshold_pos hα)]
/-- Supercritical mass characterization: for $\alpha > 0$,
$M[Q] < M[A e^{-\alpha \|X\|^2}] \iff A_M(\alpha) < |A|$. -/
theorem zkMass_groundState3D_lt_gaussian3D_iff {A α : ℝ} (hα : 0 < α) :
    zkMass groundState3D < zkMass (gaussian3D A α hα) ↔ gaussianMassThreshold α < |A| := by
  have hp : 0 < (Real.pi / (2 * α)) ^ (3 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (div_pos Real.pi_pos (by positivity)) _
  rw [zkMass_gaussian3D A hα, ← sq_gaussianMassThreshold_mul hα, mul_lt_mul_iff_left₀ hp,
    sq_lt_sq, abs_of_pos (gaussianMassThreshold_pos hα)]
/-- Exact 3D critical ZK energy of single-Gaussian initial data:
$E[A e^{-\alpha \|X\|^2}] = \frac{3}{2} \alpha A^2 \bigl(\frac{\pi}{2 \alpha}\bigr)^{3/2} -
\frac{3}{10} |A|^{10/3} \bigl(\frac{3 \pi}{10 \alpha}\bigr)^{3/2}$ ($\alpha > 0$). -/
theorem zkCritEnergy3D_gaussian3D (A : ℝ) {α : ℝ} (hα : 0 < α) :
    zkCritEnergy3D (gaussian3D A α hα) =
      (3 / 2 : ℝ) * α * A ^ 2 * (Real.pi / (2 * α)) ^ (3 / 2 : ℝ) -
        (3 / 10 : ℝ) * |A| ^ (10 / 3 : ℝ) * (3 * Real.pi / (10 * α)) ^ (3 / 2 : ℝ) := by
  rw [zkCritEnergy3D_eq, gaussian3D_norm_gradient_sq A hα, gaussian3D_integral_rpow A hα]; ring
/-- Nonnegative-amplitude specialization of `zkCritEnergy3D_gaussian3D` ($A \ge 0$,
$\alpha > 0$). -/
theorem zkCritEnergy3D_gaussian3D_of_nonneg {A : ℝ} (hA : 0 ≤ A) {α : ℝ} (hα : 0 < α) :
    zkCritEnergy3D (gaussian3D A α hα) =
      (3 / 2 : ℝ) * α * A ^ 2 * (Real.pi / (2 * α)) ^ (3 / 2 : ℝ) -
        (3 / 10 : ℝ) * A ^ (10 / 3 : ℝ) * (3 * Real.pi / (10 * α)) ^ (3 / 2 : ℝ) := by
  rw [zkCritEnergy3D_gaussian3D A hα, abs_of_nonneg hA]

/-- Gaussian energy-threshold amplitude:
$A_E(\alpha) = \frac{5}{9} \, 15^{7/8} \alpha^{3/4}$. -/
def gaussianEnergyThreshold (α : ℝ) : ℝ :=
  (5 / 9 : ℝ) * (15 : ℝ) ^ (7 / 8 : ℝ) * α ^ (3 / 4 : ℝ)
/-- Definitional equality for `Papers.arxiv_2608_15086.gaussianEnergyThreshold`. -/
theorem gaussianEnergyThreshold_def (α : ℝ) :
    gaussianEnergyThreshold α = (5 / 9 : ℝ) * (15 : ℝ) ^ (7 / 8 : ℝ) * α ^ (3 / 4 : ℝ) := by rfl
/-- For $\alpha > 0$, the Gaussian energy-threshold amplitude $A_E(\alpha)$ is strictly positive. -/
theorem gaussianEnergyThreshold_pos {α : ℝ} (hα : 0 < α) : 0 < gaussianEnergyThreshold α := by
  rw [gaussianEnergyThreshold_def]
  exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _))
    (Real.rpow_pos_of_pos hα _)

private lemma gaussianEnergyThreshold_pow_eight {α : ℝ} (hα : 0 ≤ α) :
    (gaussianEnergyThreshold α) ^ 8 = ((5 : ℝ) ^ 15 / (3 : ℝ) ^ 9) * α ^ 6 := by
  rw [gaussianEnergyThreshold_def, mul_pow, mul_pow,
    ← Real.rpow_natCast ((15 : ℝ) ^ (7 / 8 : ℝ)) 8,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 15),
    show (7 / 8 : ℝ) * (8 : ℕ) = (7 : ℕ) by norm_num, Real.rpow_natCast,
    ← Real.rpow_natCast (α ^ (3 / 4 : ℝ)) 8, ← Real.rpow_mul hα,
    show (3 / 4 : ℝ) * (8 : ℕ) = (6 : ℕ) by norm_num, Real.rpow_natCast]
  norm_num
private lemma gaussianEnergyThreshold_rpow_four_thirds {α : ℝ} (hα : 0 < α) :
    (3 / 10 : ℝ) * (3 / 5 : ℝ) ^ (3 / 2 : ℝ) * (gaussianEnergyThreshold α) ^ (4 / 3 : ℝ) =
      (3 / 2 : ℝ) * α := by
  have hlhs_pos : 0 ≤ (3 / 10 : ℝ) * (3 / 5 : ℝ) ^ (3 / 2 : ℝ) *
      (gaussianEnergyThreshold α) ^ (4 / 3 : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _))
      (Real.rpow_nonneg (gaussianEnergyThreshold_pos hα).le _)
  refine (pow_left_inj₀ hlhs_pos (by positivity) (by decide : 6 ≠ 0)).mp ?_
  rw [mul_pow, mul_pow, ← Real.rpow_natCast ((3 / 5 : ℝ) ^ (3 / 2 : ℝ)) 6,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 5),
    show (3 / 2 : ℝ) * (6 : ℕ) = (9 : ℕ) by norm_num, Real.rpow_natCast,
    ← Real.rpow_natCast ((gaussianEnergyThreshold α) ^ (4 / 3 : ℝ)) 6,
    ← Real.rpow_mul (gaussianEnergyThreshold_pos hα).le,
    show (4 / 3 : ℝ) * (6 : ℕ) = (8 : ℕ) by norm_num, Real.rpow_natCast,
    gaussianEnergyThreshold_pow_eight hα.le, mul_pow]
  norm_num; ring
private lemma zkCritEnergy3D_gaussian3D_factored {A α : ℝ} (hA : 0 < A) (hα : 0 < α) :
    zkCritEnergy3D (gaussian3D A α hα) =
      A ^ 2 * (Real.pi / (2 * α)) ^ (3 / 2 : ℝ) * (3 / 10 : ℝ) * (3 / 5 : ℝ) ^ (3 / 2 : ℝ) *
        ((gaussianEnergyThreshold α) ^ (4 / 3 : ℝ) - A ^ (4 / 3 : ℝ)) := by
  rw [zkCritEnergy3D_gaussian3D_of_nonneg hA.le hα]
  have hp_split : (3 * Real.pi / (10 * α)) ^ (3 / 2 : ℝ) =
      (3 / 5 : ℝ) ^ (3 / 2 : ℝ) * (Real.pi / (2 * α)) ^ (3 / 2 : ℝ) := by
    rw [← Real.mul_rpow (by norm_num) (div_nonneg Real.pi_pos.le (by positivity)),
      show (3 / 5 : ℝ) * (Real.pi / (2 * α)) = 3 * Real.pi / (10 * α) by ring]
  have hA_split : A ^ (10 / 3 : ℝ) = A ^ 2 * A ^ (4 / 3 : ℝ) := by
    rw [← Real.rpow_two A, ← Real.rpow_add hA]; norm_num
  have hth := gaussianEnergyThreshold_rpow_four_thirds hα
  rw [hp_split, hA_split]
  linear_combination A ^ 2 * (Real.pi / (2 * α)) ^ (3 / 2 : ℝ) * hth.symm
private lemma gaussian_energy_prefactor_pos {A α : ℝ} (hA : 0 < A) (hα : 0 < α) :
    0 < A ^ 2 * (Real.pi / (2 * α)) ^ (3 / 2 : ℝ) * (3 / 10 : ℝ) *
      (3 / 5 : ℝ) ^ (3 / 2 : ℝ) :=
  mul_pos (mul_pos (mul_pos (sq_pos_of_pos hA)
    (Real.rpow_pos_of_pos (div_pos Real.pi_pos (by positivity)) _)) (by norm_num))
    (Real.rpow_pos_of_pos (by norm_num) _)

/-- For $A > 0$ and $\alpha > 0$, the single-Gaussian critical energy vanishes if and only if
$A = A_E(\alpha)$. -/
theorem zkCritEnergy3D_gaussian3D_eq_zero_iff {A α : ℝ} (hA : 0 < A) (hα : 0 < α) :
    zkCritEnergy3D (gaussian3D A α hα) = 0 ↔ A = gaussianEnergyThreshold α := by
  rw [zkCritEnergy3D_gaussian3D_factored hA hα, mul_eq_zero,
    or_iff_right (gaussian_energy_prefactor_pos hA hα).ne', sub_eq_zero, eq_comm]
  exact ⟨fun h ↦ (Real.rpow_left_inj hA.le (gaussianEnergyThreshold_pos hα).le
      (by norm_num : (4 / 3 : ℝ) ≠ 0)).mp h, fun h ↦ congrArg (· ^ (4 / 3 : ℝ)) h⟩
/-- For $A > 0$ and $\alpha > 0$, the single-Gaussian critical energy is strictly positive if and
only if $A < A_E(\alpha)$. -/
theorem zkCritEnergy3D_gaussian3D_pos_iff {A α : ℝ} (hA : 0 < A) (hα : 0 < α) :
    0 < zkCritEnergy3D (gaussian3D A α hα) ↔ A < gaussianEnergyThreshold α := by
  rw [zkCritEnergy3D_gaussian3D_factored hA hα,
    mul_pos_iff_of_pos_left (gaussian_energy_prefactor_pos hA hα), sub_pos,
    Real.rpow_lt_rpow_iff hA.le (gaussianEnergyThreshold_pos hα).le (by norm_num : (0 : ℝ) < 4 / 3)]
/-- For $A > 0$ and $\alpha > 0$, the single-Gaussian critical energy is strictly negative if and
only if $A_E(\alpha) < A$. -/
theorem zkCritEnergy3D_gaussian3D_neg_iff {A α : ℝ} (hA : 0 < A) (hα : 0 < α) :
    zkCritEnergy3D (gaussian3D A α hα) < 0 ↔ gaussianEnergyThreshold α < A := by
  have hpref := gaussian_energy_prefactor_pos hA hα
  rw [zkCritEnergy3D_gaussian3D_factored hA hα]
  exact ⟨fun h ↦ (Real.rpow_lt_rpow_iff (gaussianEnergyThreshold_pos hα).le hA.le
      (by norm_num : (0 : ℝ) < 4 / 3)).mp (by nlinarith),
    fun h ↦ mul_neg_of_pos_of_neg hpref (sub_neg.mpr
      ((Real.rpow_lt_rpow_iff (gaussianEnergyThreshold_pos hα).le hA.le
        (by norm_num : (0 : ℝ) < 4 / 3)).mpr h))⟩

private lemma gaussianMassThreshold_le_gaussianEnergyThreshold {α : ℝ} (hα : 0 < α) :
    gaussianMassThreshold α ≤ gaussianEnergyThreshold α := by
  by_contra hlt; push Not at hlt
  set A : ℝ := (gaussianEnergyThreshold α + gaussianMassThreshold α) / 2
  have hAE : gaussianEnergyThreshold α < A := by dsimp only [A]; linarith
  have hAM : A < gaussianMassThreshold α := by dsimp only [A]; linarith
  have hA_pos : 0 < A := (gaussianEnergyThreshold_pos hα).trans hAE
  have hgt := zkMass_gt_groundState3D_of_zkCritEnergy3D_neg
    ((zkCritEnergy3D_gaussian3D_neg_iff hA_pos hα).mpr hAE)
  have hlt_mass := (zkMass_gaussian3D_lt_iff hα).mpr ((abs_of_pos hA_pos).trans_lt hAM)
  linarith
private lemma norm_single_zero_one : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp [EuclideanSpace.single]
  nlinarith [norm_nonneg (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))]
private lemma gaussian_yukawa_prod_tendsto_zero (A₀ : ℝ) (hA₀ : 0 < A₀) (y : ℝ^[3]) :
    let e₀ : ℝ^[3] := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    Tendsto (fun r : ℝ ↦ A₀ * Real.exp (-(1 / 2 : ℝ) * ‖y + r • e₀‖ ^ 2) * Real.exp r * r)
      atTop (𝓝 0) := by
  intro e₀
  have hlim : Tendsto (fun r : ℝ ↦ A₀ * (r * Real.exp (-r))) atTop (𝓝 0) := by
    simpa only [pow_one, mul_zero] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul A₀
  refine squeeze_zero' (eventually_ge_atTop (0 : ℝ) |>.mono fun r hr ↦ by positivity) ?_ hlim
  filter_upwards [eventually_ge_atTop (max 16 (2 * ‖y‖))] with r hr
  have hr16 : 16 ≤ r := (le_max_left 16 (2 * ‖y‖)).trans hr
  have hry : 2 * ‖y‖ ≤ r := (le_max_right 16 (2 * ‖y‖)).trans hr
  have hr_pos : 0 < r := by linarith
  have hre_norm : ‖r • e₀‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr_pos.le, norm_single_zero_one, mul_one]
  have htri : r / 2 ≤ ‖y + r • e₀‖ := by
    have h := norm_sub_norm_le (r • e₀) (-y)
    rw [sub_neg_eq_add, add_comm (r • e₀) y, norm_neg, hre_norm] at h; linarith
  have hsq : r ^ 2 / 4 ≤ ‖y + r • e₀‖ ^ 2 := by nlinarith
  have hexp_le : -(1 / 2 : ℝ) * ‖y + r • e₀‖ ^ 2 + r ≤ -r := by nlinarith
  calc A₀ * Real.exp (-(1 / 2 : ℝ) * ‖y + r • e₀‖ ^ 2) * Real.exp r * r
      = A₀ * (r * Real.exp (-(1 / 2 : ℝ) * ‖y + r • e₀‖ ^ 2 + r)) := by rw [Real.exp_add]; ring
    _ ≤ A₀ * (r * Real.exp (-r)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hr_pos.le) hA₀.le
private lemma autonomousEnergy_crit3_eq_zkCritEnergy3D (u : H₀¹(⊤Ω[3])) :
    TauCeti.autonomousEnergy ⊤Ω[3] (2 + 4 / (3 : ℕ)) u = zkCritEnergy3D u := by
  rw [zkCritEnergy3D_def, zkEnergyPow_def]
  exact congrArg (fun q : ℝ ↦ TauCeti.autonomousEnergy ⊤Ω[3] q u) (by norm_num)
private lemma isMassNehariMember_and_action_eq_of_zero_energy (v : H₀¹(⊤Ω[3]))
    (hv_mass : zkMass v = zkMass groundState3D)
    (hv_grad : ‖TauCeti.W1p.gradient (v : H¹(⊤Ω[3]))‖ ^ 2 = (3 / 2 : ℝ) * zkMass groundState3D)
    (hv_en : zkCritEnergy3D v = 0) :
    TauCeti.IsMassNehariMember ⊤Ω[3] (2 + 4 / (3 : ℕ)) 1 0 v ∧
      TauCeti.autonomousAction ⊤Ω[3] (2 + 4 / (3 : ℕ)) 1 v =
        TauCeti.autonomousAction ⊤Ω[3] (2 + 4 / (3 : ℕ)) 1 groundState3D := by
  have hv_val_sq : ‖TauCeti.W1p.value (v : H¹(⊤Ω[3]))‖ ^ 2 = zkMass groundState3D :=
    (zkMass_def v).symm.trans hv_mass
  have hv_ne : v ≠ 0 := zkMass_pos_iff.mp (hv_mass.symm ▸ zkMass_groundState3D_pos)
  have h10 : (∫ x : ℝ^[3], |TauCeti.W1p.value (v : H¹(⊤Ω[3])) x| ^ (10 / 3 : ℝ)) =
      (5 / 2 : ℝ) * zkMass groundState3D := by linarith [zkCritEnergy3D_eq v]
  have hv_pot : (∫ x : ℝ^[3], |TauCeti.W1p.value (v : H¹(⊤Ω[3])) x| ^ (2 + 4 / (3 : ℕ) : ℝ)) =
      (5 / 2 : ℝ) * zkMass groundState3D :=
    (congrArg (fun q : ℝ ↦ ∫ x : ℝ^[3], |TauCeti.W1p.value (v : H¹(⊤Ω[3])) x| ^ q)
      (by norm_num : (2 + 4 / (3 : ℕ) : ℝ) = 10 / 3)).trans h10
  refine ⟨TauCeti.isMassNehariMember_iff.mpr ⟨hv_ne, by simp, ?_, ?_⟩, ?_⟩
  · simp only [Opens.coe_top, Measure.restrict_univ]
    exact (congrArg (fun q : ℝ ↦
      Integrable (fun x : ℝ^[3] ↦ |TauCeti.W1p.value (v : H¹(⊤Ω[3])) x| ^ q) volume)
      (by norm_num : (10 / 3 : ℝ) = 2 + 4 / (3 : ℕ))).mp (gagliardoNirenberg_3d v).1
  · simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero, one_mul, Opens.coe_top,
      setIntegral_univ]; linarith
  · rw [TauCeti.autonomousAction_def, TauCeti.autonomousAction_def,
      autonomousEnergy_crit3_eq_zkCritEnergy3D v,
      autonomousEnergy_crit3_eq_zkCritEnergy3D groundState3D,
      hv_en, zkCritEnergy3D_groundState3D, hv_val_sq, zkMass_def]
private lemma exists_translate_groundState3D_of_nehari (v : H₀¹(⊤Ω[3]))
    (hv_neh : TauCeti.IsMassNehariMember ⊤Ω[3] (2 + 4 / (3 : ℕ)) 1 0 v)
    (hact_eq : TauCeti.autonomousAction ⊤Ω[3] (2 + 4 / (3 : ℕ)) 1 v =
      TauCeti.autonomousAction ⊤Ω[3] (2 + 4 / (3 : ℕ)) 1 groundState3D) :
    ∃ y : ℝ^[3], (fun x : ℝ^[3] ↦ |TauCeti.W1p.value (v : H¹(⊤Ω[3])) x|) =ᵐ[volume]
      fun x : ℝ^[3] ↦ groundState3DFun (x - y) := by
  have hgs_eq : groundState3D =
      (TauCeti.kwong_fixedFreq_uniqueness_proof
        (TauCeti.isEnergySubcritical_massCritical (by decide : 1 ≤ 3)) zero_lt_one).choose :=
    groundState3D_def.trans (critGroundState_def 3 (by decide))
  have hact_kw := hact_eq.trans
    (congrArg (TauCeti.autonomousAction ⊤Ω[3] (2 + 4 / (3 : ℕ)) 1) hgs_eq)
  obtain ⟨y, hy_kw⟩ := (((TauCeti.kwong_fixedFreq_uniqueness_proof
    (TauCeti.isEnergySubcritical_massCritical (by decide : 1 ≤ 3))
    zero_lt_one).choose_spec.choose_spec.2.2.2.2.2.2.2 v hv_neh).2).mp hact_kw
  have hy : v = TauCeti.W1p0.translateUniv y groundState3D ∨
      v = -TauCeti.W1p0.translateUniv y groundState3D :=
    hy_kw.imp (fun h ↦ h.trans (congrArg (TauCeti.W1p0.translateUniv y) hgs_eq.symm))
      (fun h ↦ h.trans (congrArg (fun w ↦ -TauCeti.W1p0.translateUniv y w) hgs_eq.symm))
  have hq_ae : (fun x : ℝ^[3] ↦
      |TauCeti.W1p.value (TauCeti.W1p0.translateUniv y groundState3D : H¹(⊤Ω[3])) x|)
      =ᵐ[volume] fun x : ℝ^[3] ↦ groundState3DFun (x - y) :=
    (value_translateUniv3_of_ae y groundState3D value_groundState3D_ae).mono fun x hx ↦ by
      dsimp only; rw [hx, abs_of_pos (groundState3DFun_pos (x - y))]
  refine ⟨y, ?_⟩
  rcases hy with hpos | hneg
  · rw [hpos]; exact hq_ae
  · rw [hneg]
    filter_upwards [w1p0_value_neg3_ae (TauCeti.W1p0.translateUniv y groundState3D),
      hq_ae] with x hx hq
    rw [hx, abs_neg, hq]
private lemma gaussianMassThreshold_half_ne_gaussianEnergyThreshold_half :
    gaussianMassThreshold (1 / 2 : ℝ) ≠ gaussianEnergyThreshold (1 / 2 : ℝ) := by
  intro heq
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hA₀ : 0 < gaussianEnergyThreshold (1 / 2 : ℝ) := gaussianEnergyThreshold_pos hα
  have hv_mass : zkMass (gaussian3D (gaussianEnergyThreshold (1 / 2 : ℝ)) (1 / 2 : ℝ) hα) =
      zkMass groundState3D := by rw [← heq, zkMass_gaussian3D_gaussianMassThreshold hα]
  have hv_grad : ‖TauCeti.W1p.gradient
      (gaussian3D (gaussianEnergyThreshold (1 / 2 : ℝ)) (1 / 2 : ℝ) hα : H¹(⊤Ω[3]))‖ ^ 2 =
      (3 / 2 : ℝ) * zkMass groundState3D := by
    have hm := zkMass_gaussian3D (gaussianEnergyThreshold (1 / 2 : ℝ)) hα
    rw [hv_mass] at hm; rw [gaussian3D_norm_gradient_sq _ hα]
    linear_combination (3 / 2 : ℝ) * hm.symm
  have hv_en :
      zkCritEnergy3D (gaussian3D (gaussianEnergyThreshold (1 / 2 : ℝ)) (1 / 2 : ℝ) hα) = 0 :=
    (zkCritEnergy3D_gaussian3D_eq_zero_iff hA₀ hα).mpr rfl
  obtain ⟨hv_neh, hact_eq⟩ := isMassNehariMember_and_action_eq_of_zero_energy
    (gaussian3D (gaussianEnergyThreshold (1 / 2 : ℝ)) (1 / 2 : ℝ) hα) hv_mass hv_grad hv_en
  obtain ⟨y, hy_ae⟩ := exists_translate_groundState3D_of_nehari _ hv_neh hact_eq
  have hv_ae : (fun x : ℝ^[3] ↦ |TauCeti.W1p.value
      (gaussian3D (gaussianEnergyThreshold (1 / 2 : ℝ)) (1 / 2 : ℝ) hα : H¹(⊤Ω[3])) x|)
      =ᵐ[volume] gaussian3DFun (gaussianEnergyThreshold (1 / 2 : ℝ)) (1 / 2 : ℝ) :=
    (value_gaussian3D_ae _ hα).mono fun x hx ↦ by
      dsimp only; rw [hx, gaussian3DFun_def, abs_of_pos (mul_pos hA₀ (Real.exp_pos _))]
  have hfun_eq : gaussian3DFun (gaussianEnergyThreshold (1 / 2 : ℝ)) (1 / 2 : ℝ) =
      fun x : ℝ^[3] ↦ groundState3DFun (x - y) :=
    ((contDiff_gaussian3DFun _ (1 / 2 : ℝ)).continuous.ae_eq_iff_eq volume
      (contDiff_groundState3DFun.continuous.comp (continuous_id.sub continuous_const))).mp
      (hv_ae.symm.trans hy_ae)
  obtain ⟨c₁, hc₁_pos, hlim_Q, _⟩ := groundState3DRad_yukawa_asymptotics
  let e₀ : ℝ^[3] := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hlim_zero : Tendsto (fun r : ℝ ↦ groundState3DRad r * Real.exp r * r) atTop (𝓝 0) := by
    refine (gaussian_yukawa_prod_tendsto_zero _ hA₀ y).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hpt := congrFun hfun_eq (y + r • e₀)
    rw [add_sub_cancel_left, groundState3DFun_apply, norm_smul, Real.norm_of_nonneg hr.le,
      norm_single_zero_one, mul_one, gaussian3DFun_def] at hpt
    rw [← hpt]
  linarith [tendsto_nhds_unique hlim_Q hlim_zero]

/-- **Strict ordering of the Gaussian mass and energy thresholds**: for every $\alpha > 0$,
$A_M(\alpha) < A_E(\alpha)$, reflecting that a Gaussian profile cannot attain equality in
Weinstein's 3D Gagliardo--Nirenberg inequality. -/
theorem gaussianMassThreshold_lt_gaussianEnergyThreshold {α : ℝ} (hα : 0 < α) :
    gaussianMassThreshold α < gaussianEnergyThreshold α := by
  refine lt_of_le_of_ne (gaussianMassThreshold_le_gaussianEnergyThreshold hα) fun heq ↦ ?_
  apply gaussianMassThreshold_half_ne_gaussianEnergyThreshold_half
  have hscale : ∀ β : ℝ, 0 < β →
      gaussianMassThreshold β = gaussianMassThreshold 1 * β ^ (3 / 4 : ℝ) ∧
        gaussianEnergyThreshold β = gaussianEnergyThreshold 1 * β ^ (3 / 4 : ℝ) := fun β hβ ↦
    ⟨by rw [gaussianMassThreshold_def, gaussianMassThreshold_def, mul_one,
          show 2 * β / Real.pi = (2 / Real.pi) * β by ring,
          Real.mul_rpow (div_nonneg zero_le_two Real.pi_pos.le) hβ.le, mul_assoc],
      by rw [gaussianEnergyThreshold_def, gaussianEnergyThreshold_def, Real.one_rpow, mul_one]⟩
  have h1_eq : gaussianMassThreshold 1 = gaussianEnergyThreshold 1 := by
    rw [(hscale α hα).1, (hscale α hα).2] at heq
    exact mul_right_cancel₀ (Real.rpow_pos_of_pos hα _).ne' heq
  rw [(hscale (1 / 2) (by norm_num)).1, (hscale (1 / 2) (by norm_num)).2, h1_eq]
/-- Strict supercriticality of the Gaussian energy-threshold mass at $\alpha = 1$:
$M[Q] < A_E(1)^2 (\pi / 2)^{3/2}$. -/
theorem zkMass_groundState3D_lt_gaussianEnergyThreshold_one_sq :
    zkMass groundState3D < (gaussianEnergyThreshold 1) ^ 2 * (Real.pi / 2) ^ (3 / 2 : ℝ) := by
  have h := (zkMass_groundState3D_lt_gaussian3D_iff
      zero_lt_one (A := gaussianEnergyThreshold 1)).mpr
    ((gaussianMassThreshold_lt_gaussianEnergyThreshold zero_lt_one).trans_eq
      (abs_of_pos (gaussianEnergyThreshold_pos zero_lt_one)).symm)
  rwa [zkMass_gaussian3D _ zero_lt_one, mul_one] at h
/-- Tight rational enclosure $5.93 < A_E(1) < 5.95$ for the unit-width Gaussian energy-threshold
amplitude $A_E(1) = \frac{5}{9} \, 15^{7/8} \approx 5.94$. -/
theorem gaussianEnergyThreshold_one_bounds :
    (593 / 100 : ℝ) < gaussianEnergyThreshold 1 ∧
      gaussianEnergyThreshold 1 < (595 / 100 : ℝ) := by
  have hpos : 0 < gaussianEnergyThreshold 1 := gaussianEnergyThreshold_pos zero_lt_one
  have hp8 := gaussianEnergyThreshold_pow_eight zero_le_one; rw [one_pow, mul_one] at hp8
  exact ⟨lt_of_pow_lt_pow_left₀ 8 hpos.le (by rw [hp8]; norm_num),
    lt_of_pow_lt_pow_left₀ 8 (by norm_num : (0 : ℝ) ≤ 595 / 100) (by rw [hp8]; norm_num)⟩
/-- At the paper's single-Gaussian simulation benchmark $A = 6.5$ (`13 / 2`), $\alpha = 1$, the
3D critical ZK energy is strictly negative: $E[6.5 e^{-\|X\|^2}] < 0$. -/
theorem zkCritEnergy3D_gaussian3D_six_point_five_neg :
    zkCritEnergy3D (gaussian3D (13 / 2 : ℝ) 1 zero_lt_one) < 0 :=
  (zkCritEnergy3D_gaussian3D_neg_iff (by norm_num) zero_lt_one).mpr
    (gaussianEnergyThreshold_one_bounds.2.trans (by norm_num))
/-- At the paper's single-Gaussian simulation benchmark $A = 6.5$ (`13 / 2`), $\alpha = 1$, the
mass is strictly above the ground-state threshold: $M[Q] < M[6.5 e^{-\|X\|^2}]$. -/
theorem zkMass_gaussian3D_six_point_five_gt :
    zkMass groundState3D < zkMass (gaussian3D (13 / 2 : ℝ) 1 zero_lt_one) :=
  zkMass_gt_groundState3D_of_zkCritEnergy3D_neg zkCritEnergy3D_gaussian3D_six_point_five_neg
/-- Combined supercritical mass and negative energy witness for $u_0(X) = 6.5 e^{-\|X\|^2}$. -/
theorem zkMass_gt_and_zkCritEnergy3D_neg_gaussian3D_six_point_five :
    zkMass groundState3D < zkMass (gaussian3D (13 / 2 : ℝ) 1 zero_lt_one) ∧
      zkCritEnergy3D (gaussian3D (13 / 2 : ℝ) 1 zero_lt_one) < 0 :=
  ⟨zkMass_gaussian3D_six_point_five_gt, zkCritEnergy3D_gaussian3D_six_point_five_neg⟩

end SingleGaussian

/-! ### Section 5.3: Double Gaussian initial data -/

section DoubleGaussian

/-- Two-bump $z$-separated Gaussian initial data
$u_0(x, y, z) = A e^{-\alpha(x^2 + y^2 + (z - d)^2)} + A e^{-\alpha(x^2 + y^2 + (z + d)^2)}$ in
$H^1(\mathbb{R}^3)$ ($\alpha > 0$). -/
def doubleGaussian3D (A α d : ℝ) (hα : 0 < α) : H₀¹(⊤Ω[3]) :=
  TauCeti.W1p0.translateUniv (EuclideanSpace.single (2 : Fin 3) d) (gaussian3D A α hα) +
    TauCeti.W1p0.translateUniv (EuclideanSpace.single (2 : Fin 3) (-d)) (gaussian3D A α hα)
/-- Definitional equality for `Papers.arxiv_2608_15086.doubleGaussian3D`. -/
theorem doubleGaussian3D_def (A α d : ℝ) (hα : 0 < α) :
    doubleGaussian3D A α d hα =
      TauCeti.W1p0.translateUniv (EuclideanSpace.single (2 : Fin 3) d) (gaussian3D A α hα) +
        TauCeti.W1p0.translateUniv (EuclideanSpace.single (2 : Fin 3) (-d))
          (gaussian3D A α hα) := by rfl

private lemma norm_sq_sub_single_two (x : ℝ^[3]) (c : ℝ) :
    ‖x - EuclideanSpace.single (2 : Fin 3) c‖ ^ 2 =
      (x 0) ^ 2 + (x 1) ^ 2 + (x 2 - c) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp [EuclideanSpace.single]
private lemma doubleGaussian_overlap_pointwise (A α d : ℝ) (x : ℝ^[3]) :
    gaussian3DFun A α (x - EuclideanSpace.single (2 : Fin 3) d) *
        gaussian3DFun A α (x - EuclideanSpace.single (2 : Fin 3) (-d)) =
      (A ^ 2 * Real.exp (-2 * α * d ^ 2)) * Real.exp (-(2 * α) * ‖x‖ ^ 2) := by
  rw [gaussian3DFun_def, gaussian3DFun_def, norm_sq_sub_single_two x d,
    norm_sq_sub_single_two x (-d), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have hexp_eq :
      Real.exp (-α * (x 0 ^ 2 + x 1 ^ 2 + (x 2 - d) ^ 2)) *
          Real.exp (-α * (x 0 ^ 2 + x 1 ^ 2 + (x 2 - -d) ^ 2)) =
        Real.exp (-2 * α * d ^ 2) * Real.exp (-(2 * α) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  linear_combination A ^ 2 * hexp_eq

/-- Almost-everywhere coordinate value formula matching `\label{E:doubleG}`:
$(u_0)(x, y, z) = A e^{-\alpha(x^2 + y^2 + (z - d)^2)} + A e^{-\alpha(x^2 + y^2 + (z + d)^2)}$. -/
theorem value_doubleGaussian3D_ae (A : ℝ) {α : ℝ} (d : ℝ) (hα : 0 < α) :
    (TauCeti.W1p.value (doubleGaussian3D A α d hα : H¹(⊤Ω[3])) : ℝ^[3] → ℝ) =ᵐ[volume]
      fun x : ℝ^[3] ↦
        A * Real.exp (-α * ((x 0) ^ 2 + (x 1) ^ 2 + (x 2 - d) ^ 2)) +
          A * Real.exp (-α * ((x 0) ^ 2 + (x 1) ^ 2 + (x 2 + d) ^ 2)) := by
  rw [doubleGaussian3D_def]
  exact (value_doubleTranslate3_of_ae (EuclideanSpace.single (2 : Fin 3) d)
    (EuclideanSpace.single (2 : Fin 3) (-d)) (gaussian3D A α hα)
    (value_gaussian3D_ae A hα)).mono fun x hx ↦ hx.trans (by
      dsimp only; rw [gaussian3DFun_def, gaussian3DFun_def, norm_sq_sub_single_two x d,
        norm_sq_sub_single_two x (-d), sub_neg_eq_add])
/-- Exact overlap mass formula for $z$-separated double-Gaussian initial data:
$M[u_0] = 2 A^2 \bigl(\frac{\pi}{2 \alpha}\bigr)^{3/2} \bigl(1 + e^{-2 \alpha d^2}\bigr)$
($\alpha > 0$). -/
theorem zkMass_doubleGaussian3D (A : ℝ) {α : ℝ} (d : ℝ) (hα : 0 < α) :
    zkMass (doubleGaussian3D A α d hα) =
      2 * A ^ 2 * (Real.pi / (2 * α)) ^ (3 / 2 : ℝ) * (1 + Real.exp (-2 * α * d ^ 2)) := by
  let y₁ : ℝ^[3] := EuclideanSpace.single (2 : Fin 3) d
  let y₂ : ℝ^[3] := EuclideanSpace.single (2 : Fin 3) (-d)
  let g₁ : H₀¹(⊤Ω[3]) := TauCeti.W1p0.translateUniv y₁ (gaussian3D A α hα)
  let g₂ : H₀¹(⊤Ω[3]) := TauCeti.W1p0.translateUniv y₂ (gaussian3D A α hα)
  rw [doubleGaussian3D_def, zkMass_add g₁ g₂, zkMass_translateUniv, zkMass_translateUniv,
    zkMass_gaussian3D A hα]
  have hae : (fun x : ℝ^[3] ↦
        TauCeti.W1p.value (g₁ : H¹(⊤Ω[3])) x * TauCeti.W1p.value (g₂ : H¹(⊤Ω[3])) x) =ᵐ[volume]
      fun x : ℝ^[3] ↦ (A ^ 2 * Real.exp (-2 * α * d ^ 2)) * Real.exp (-(2 * α) * ‖x‖ ^ 2) := by
    filter_upwards [value_translateUniv3_of_ae y₁ (gaussian3D A α hα) (value_gaussian3D_ae A hα),
      value_translateUniv3_of_ae y₂ (gaussian3D A α hα) (value_gaussian3D_ae A hα)] with x h₁ h₂
    rw [h₁, h₂, doubleGaussian_overlap_pointwise A α d x]
  rw [integral_congr_ae hae, integral_const_mul,
    integral_exp_neg_mul_norm_sq_3d (by positivity : 0 < 2 * α)]; ring

/-- The benchmark double-Gaussian initial condition
$u_0(x, y, z) = 5 e^{-(x^2 + y^2 + (z - \pi/2)^2)} + 5 e^{-(x^2 + y^2 + (z + \pi/2)^2)}$ from
Section 5.3. -/
def paperDoubleGaussian3D : H₀¹(⊤Ω[3]) := doubleGaussian3D 5 1 (Real.pi / 2) zero_lt_one
/-- Definitional equality for `Papers.arxiv_2608_15086.paperDoubleGaussian3D`. -/
theorem paperDoubleGaussian3D_def :
    paperDoubleGaussian3D = doubleGaussian3D 5 1 (Real.pi / 2) zero_lt_one := by rfl
/-- Exact mass identity for the Section 5.3 double-Gaussian benchmark:
$M[u_0] = 50 (\pi / 2)^{3/2} (1 + e^{-\pi^2 / 2})$. -/
theorem zkMass_paperDoubleGaussian3D :
    zkMass paperDoubleGaussian3D =
      50 * (Real.pi / 2) ^ (3 / 2 : ℝ) * (1 + Real.exp (-Real.pi ^ 2 / 2)) := by
  rw [paperDoubleGaussian3D_def, zkMass_doubleGaussian3D 5 (Real.pi / 2) zero_lt_one]
  congr 1 <;> [norm_num; (congr 2; ring)]
/-- Supercritical total mass $M[Q] < M[u_0]$ for `paperDoubleGaussian3D` (Section 5.3, line 867). -/
theorem zkMass_groundState3D_lt_paperDoubleGaussian3D :
    zkMass groundState3D < zkMass paperDoubleGaussian3D := by
  have hp : 0 < (Real.pi / 2) ^ (3 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (div_pos Real.pi_pos zero_lt_two) _
  have hsq : (gaussianEnergyThreshold 1) ^ 2 < 50 := by
    nlinarith [gaussianEnergyThreshold_one_bounds.2, gaussianEnergyThreshold_pos zero_lt_one]
  have hexp : 1 < 1 + Real.exp (-Real.pi ^ 2 / 2) := by linarith [Real.exp_pos (-Real.pi ^ 2 / 2)]
  calc zkMass groundState3D
      < (gaussianEnergyThreshold 1) ^ 2 * (Real.pi / 2) ^ (3 / 2 : ℝ) :=
        zkMass_groundState3D_lt_gaussianEnergyThreshold_one_sq
    _ < 50 * (Real.pi / 2) ^ (3 / 2 : ℝ) := mul_lt_mul_of_pos_right hsq hp
    _ < 50 * (Real.pi / 2) ^ (3 / 2 : ℝ) * (1 + Real.exp (-Real.pi ^ 2 / 2)) :=
        (mul_one _).symm.trans_lt (mul_lt_mul_of_pos_left hexp (by positivity))
    _ = zkMass paperDoubleGaussian3D := zkMass_paperDoubleGaussian3D.symm
/-- Each individual bump $5 e^{-\|X\|^2}$ of `paperDoubleGaussian3D` has strictly positive 3D
critical ZK energy (Section 5.3, line 871). -/
theorem zkCritEnergy3D_gaussian3D_five_pos :
    0 < zkCritEnergy3D (gaussian3D 5 1 zero_lt_one) :=
  (zkCritEnergy3D_gaussian3D_pos_iff (by norm_num) zero_lt_one).mpr
    ((by norm_num : (5 : ℝ) < 593 / 100).trans gaussianEnergyThreshold_one_bounds.1)

end DoubleGaussian

/-! ### Section 5.4: Double soliton initial data and line 917 discrepancy analysis -/

section DoubleSoliton

/-- Two-bump $y$-separated perturbed ground-state initial data
$u_0(x, y, z) = 0.95 \, Q(x, y - \pi/2, z) + 0.95 \, Q(x, y + \pi/2, z)$ in $H^1(\mathbb{R}^3)$. -/
def doubleSoliton3D : H₀¹(⊤Ω[3]) :=
  (19 / 20 : ℝ) •
      TauCeti.W1p0.translateUniv (EuclideanSpace.single (1 : Fin 3) (Real.pi / 2)) groundState3D +
    (19 / 20 : ℝ) •
      TauCeti.W1p0.translateUniv (EuclideanSpace.single (1 : Fin 3) (-Real.pi / 2)) groundState3D
/-- Definitional equality for `Papers.arxiv_2608_15086.doubleSoliton3D`. -/
theorem doubleSoliton3D_def :
    doubleSoliton3D =
      (19 / 20 : ℝ) •
          TauCeti.W1p0.translateUniv (EuclideanSpace.single (1 : Fin 3) (Real.pi / 2))
            groundState3D +
        (19 / 20 : ℝ) •
          TauCeti.W1p0.translateUniv (EuclideanSpace.single (1 : Fin 3) (-Real.pi / 2))
            groundState3D := by rfl

private lemma value_smul_translate_groundState3D_ae (c : ℝ) (y : ℝ^[3]) :
    (TauCeti.W1p.value ((c • TauCeti.W1p0.translateUniv y groundState3D : H₀¹(⊤Ω[3])) : H¹(⊤Ω[3])) :
      ℝ^[3] → ℝ) =ᵐ[volume] fun x : ℝ^[3] ↦ c * groundState3DFun (x - y) := by
  filter_upwards [w1p0_value_smul3_ae c (TauCeti.W1p0.translateUniv y groundState3D),
    value_translateUniv3_of_ae y groundState3D value_groundState3D_ae] with _ h1 h2
  rw [h1, h2]
private lemma sub_single_neg_half_pi (x : ℝ^[3]) :
    x - EuclideanSpace.single (1 : Fin 3) (-Real.pi / 2) =
      x + EuclideanSpace.single (1 : Fin 3) (Real.pi / 2) := by
  ext j; by_cases h : j = 1 <;> simp [EuclideanSpace.single, h]; ring

/-- Almost-everywhere pointwise value formula matching `\label{E:doubleQ}`:
$u_0(X) = 0.95 \, Q(X - (0, \pi/2, 0)) + 0.95 \, Q(X + (0, \pi/2, 0))$. -/
theorem value_doubleSoliton3D_ae :
    (TauCeti.W1p.value (doubleSoliton3D : H¹(⊤Ω[3])) : ℝ^[3] → ℝ) =ᵐ[volume]
      fun x : ℝ^[3] ↦
        (19 / 20 : ℝ) * groundState3DFun (x - EuclideanSpace.single (1 : Fin 3) (Real.pi / 2)) +
          (19 / 20 : ℝ) *
            groundState3DFun (x + EuclideanSpace.single (1 : Fin 3) (Real.pi / 2)) := by
  let s₁ : H₀¹(⊤Ω[3]) := (19 / 20 : ℝ) •
    TauCeti.W1p0.translateUniv (EuclideanSpace.single (1 : Fin 3) (Real.pi / 2)) groundState3D
  let s₂ : H₀¹(⊤Ω[3]) := (19 / 20 : ℝ) •
    TauCeti.W1p0.translateUniv (EuclideanSpace.single (1 : Fin 3) (-Real.pi / 2)) groundState3D
  rw [doubleSoliton3D_def]
  filter_upwards [w1p0_value_add3_ae s₁ s₂,
    value_smul_translate_groundState3D_ae (19 / 20 : ℝ)
      (EuclideanSpace.single (1 : Fin 3) (Real.pi / 2)),
    value_smul_translate_groundState3D_ae (19 / 20 : ℝ)
      (EuclideanSpace.single (1 : Fin 3) (-Real.pi / 2))] with x ha h₁ h₂
  change TauCeti.W1p.value ((s₁ + s₂ : H₀¹(⊤Ω[3])) : H¹(⊤Ω[3])) x = _
  rw [ha, h₁, h₂, sub_single_neg_half_pi x]
/-- Each translated $0.95 Q$ component bump has exact mass
$0.95^2 M[Q] = \frac{361}{400} M[Q] = 0.9025 \, M[Q]$ (Section 5.4, line 910). -/
theorem zkMass_doubleSoliton3D_component (y : ℝ^[3]) :
    zkMass ((19 / 20 : ℝ) • TauCeti.W1p0.translateUniv y groundState3D) =
      (361 / 400 : ℝ) * zkMass groundState3D := by
  rw [zkMass_smul, zkMass_translateUniv]; norm_num
/-- Because `groundState3DFun` is strictly positive everywhere on $\mathbb{R}^3$, the spatial
overlap integral of the two $0.95 Q$ bumps is strictly positive, giving
$\frac{361}{200} M[Q] = 1.805 \, M[Q] < M[u_0]$. -/
theorem zkMass_doubleSoliton3D_gt_threeSixtyOne_twoHundredths :
    (361 / 200 : ℝ) * zkMass groundState3D < zkMass doubleSoliton3D := by
  let y₁ : ℝ^[3] := EuclideanSpace.single (1 : Fin 3) (Real.pi / 2)
  let y₂ : ℝ^[3] := EuclideanSpace.single (1 : Fin 3) (-Real.pi / 2)
  let s₁ : H₀¹(⊤Ω[3]) := (19 / 20 : ℝ) • TauCeti.W1p0.translateUniv y₁ groundState3D
  let s₂ : H₀¹(⊤Ω[3]) := (19 / 20 : ℝ) • TauCeti.W1p0.translateUniv y₂ groundState3D
  rw [doubleSoliton3D_def, zkMass_add s₁ s₂, zkMass_doubleSoliton3D_component y₁,
    zkMass_doubleSoliton3D_component y₂]
  have hmul_int : Integrable (fun x : ℝ^[3] ↦
      TauCeti.W1p.value (s₁ : H¹(⊤Ω[3])) x * TauCeti.W1p.value (s₂ : H¹(⊤Ω[3])) x) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ, Pi.mul_def] using
      (Lp.memLp (TauCeti.W1p.value (s₁ : H¹(⊤Ω[3])))).integrable_mul
        (Lp.memLp (TauCeti.W1p.value (s₂ : H¹(⊤Ω[3]))))
  let overlap : ℝ^[3] → ℝ := fun x ↦
    ((19 / 20 : ℝ) * groundState3DFun (x - y₁)) * ((19 / 20 : ℝ) * groundState3DFun (x - y₂))
  have hae : (fun x : ℝ^[3] ↦
      TauCeti.W1p.value (s₁ : H¹(⊤Ω[3])) x * TauCeti.W1p.value (s₂ : H¹(⊤Ω[3])) x) =ᵐ[volume]
      overlap := by
    filter_upwards [value_smul_translate_groundState3D_ae (19 / 20 : ℝ) y₁,
      value_smul_translate_groundState3D_ae (19 / 20 : ℝ) y₂] with _ h₁ h₂
    dsimp only [overlap] at h₁ h₂ ⊢; rw [h₁, h₂]
  have hov_cont : Continuous overlap :=
    (continuous_const.mul (contDiff_groundState3DFun.continuous.comp
      (continuous_id.sub continuous_const))).mul
      (continuous_const.mul (contDiff_groundState3DFun.continuous.comp
        (continuous_id.sub continuous_const)))
  have hov_pos : ∀ x : ℝ^[3], 0 < overlap x := fun x ↦
    mul_pos (mul_pos (by norm_num) (groundState3DFun_pos (x - y₁)))
      (mul_pos (by norm_num) (groundState3DFun_pos (x - y₂)))
  have hint_pos : 0 < ∫ x : ℝ^[3], overlap x :=
    integral_pos_of_integrable_nonneg_ne_zero hov_cont (hmul_int.congr hae)
      (fun x ↦ (hov_pos x).le) (hov_pos 0).ne'
  rw [integral_congr_ae hae]; linarith
/-- Strict lower bound $1.8 \, M[Q] < M[u_0]$ on the double-soliton mass (Section 5.4, line 910). -/
theorem zkMass_doubleSoliton3D_gt :
    (9 / 5 : ℝ) * zkMass groundState3D < zkMass doubleSoliton3D :=
  lt_trans
    (mul_lt_mul_of_pos_right (by norm_num : (9 / 5 : ℝ) < 361 / 200) zkMass_groundState3D_pos)
    zkMass_doubleSoliton3D_gt_threeSixtyOne_twoHundredths
/-- **Repaired single-bump energy identity** (Section 5.4, line 917): for $0.95 Q$, the potential
term has prefactor $\frac{3}{10}$ and exponent $\frac{10}{3}$, yielding
$E[0.95 Q] = \frac{3}{4} (0.95^2 - 0.95^{10/3}) M[Q] > 0$. -/
theorem zkCritEnergy3D_ninetyFivePercent_groundState3D :
    zkCritEnergy3D (scaledGroundState3D (19 / 20 : ℝ)) =
        (1 / 2 : ℝ) * (19 / 20 : ℝ) ^ 2 * ‖TauCeti.W1p.gradient (groundState3D : H¹(⊤Ω[3]))‖ ^ 2 -
          (3 / 10 : ℝ) * (19 / 20 : ℝ) ^ (10 / 3 : ℝ) *
            (∫ x : ℝ^[3], |TauCeti.W1p.value (groundState3D : H¹(⊤Ω[3])) x| ^ (10 / 3 : ℝ)) ∧
      zkCritEnergy3D (scaledGroundState3D (19 / 20 : ℝ)) =
        (3 / 4 : ℝ) * ((19 / 20 : ℝ) ^ 2 - (19 / 20 : ℝ) ^ (10 / 3 : ℝ)) * zkMass groundState3D ∧
      0 < zkCritEnergy3D (scaledGroundState3D (19 / 20 : ℝ)) := by
  have habs : |(19 / 20 : ℝ)| = 19 / 20 := abs_of_pos (by norm_num)
  exact ⟨by rw [zkCritEnergy3D_scaledGroundState3D_parts, habs],
    by rw [zkCritEnergy3D_scaledGroundState3D, habs],
    (zkMass_lt_and_zkCritEnergy3D_pos_scaledGroundState3D
      (by rw [habs]; norm_num) (by rw [habs]; norm_num)).2⟩
/-- **Discrepancy witness for Section 5.4, line 917**: on the genuine 3D ground state $Q$, the
literal intermediate expression
$\frac{1}{2} \, 0.95^2 \|\nabla Q\|_{L^2}^2 - \frac{10}{3} \, 0.95^{3/10} \|Q\|_{L^{10/3}}^{10/3}$
is strictly negative, hence distinct from both $E[0.95 Q]$ and
$\frac{3}{4} (0.95^2 - 0.95^{10/3}) M[Q]$. -/
theorem line917_transposed_middle_term_neg_and_ne :
    (1 / 2 : ℝ) * (19 / 20 : ℝ) ^ 2 * ‖TauCeti.W1p.gradient (groundState3D : H¹(⊤Ω[3]))‖ ^ 2 -
        (10 / 3 : ℝ) * (19 / 20 : ℝ) ^ (3 / 10 : ℝ) *
          (∫ x : ℝ^[3], |TauCeti.W1p.value (groundState3D : H¹(⊤Ω[3])) x| ^ (10 / 3 : ℝ)) < 0 ∧
      (1 / 2 : ℝ) * (19 / 20 : ℝ) ^ 2 * ‖TauCeti.W1p.gradient (groundState3D : H¹(⊤Ω[3]))‖ ^ 2 -
          (10 / 3 : ℝ) * (19 / 20 : ℝ) ^ (3 / 10 : ℝ) *
            (∫ x : ℝ^[3], |TauCeti.W1p.value (groundState3D : H¹(⊤Ω[3])) x| ^ (10 / 3 : ℝ)) ≠
        zkCritEnergy3D (scaledGroundState3D (19 / 20 : ℝ)) ∧
      (1 / 2 : ℝ) * (19 / 20 : ℝ) ^ 2 * ‖TauCeti.W1p.gradient (groundState3D : H¹(⊤Ω[3]))‖ ^ 2 -
          (10 / 3 : ℝ) * (19 / 20 : ℝ) ^ (3 / 10 : ℝ) *
            (∫ x : ℝ^[3], |TauCeti.W1p.value (groundState3D : H¹(⊤Ω[3])) x| ^ (10 / 3 : ℝ)) ≠
        (3 / 4 : ℝ) * ((19 / 20 : ℝ) ^ 2 - (19 / 20 : ℝ) ^ (10 / 3 : ℝ)) *
          zkMass groundState3D := by
  obtain ⟨_, hE_eq, hE_pos⟩ := zkCritEnergy3D_ninetyFivePercent_groundState3D
  have hneg :
      (1 / 2 : ℝ) * (19 / 20 : ℝ) ^ 2 * ‖TauCeti.W1p.gradient (groundState3D : H¹(⊤Ω[3]))‖ ^ 2 -
          (10 / 3 : ℝ) * (19 / 20 : ℝ) ^ (3 / 10 : ℝ) *
            (∫ x : ℝ^[3],
              |TauCeti.W1p.value (groundState3D : H¹(⊤Ω[3])) x| ^ (10 / 3 : ℝ)) < 0 := by
    rw [groundState3D_norm_gradient_sq, groundState3D_integral_rpow]
    have hrpow_gt : (19 / 20 : ℝ) < (19 / 20 : ℝ) ^ (3 / 10 : ℝ) := by
      have h := Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0 : ℝ) < 19 / 20)
        (by norm_num : (19 / 20 : ℝ) < 1) (by norm_num : (3 / 10 : ℝ) < 1)
      rwa [Real.rpow_one] at h
    have hcoef_neg : (1 / 2 : ℝ) * (19 / 20 : ℝ) ^ 2 * (3 / 2 : ℝ) -
        (10 / 3 : ℝ) * (19 / 20 : ℝ) ^ (3 / 10 : ℝ) * (5 / 2 : ℝ) < 0 := by linarith
    calc (1 / 2 : ℝ) * (19 / 20 : ℝ) ^ 2 * ((3 / 2 : ℝ) * zkMass groundState3D) -
            (10 / 3 : ℝ) * (19 / 20 : ℝ) ^ (3 / 10 : ℝ) * ((5 / 2 : ℝ) * zkMass groundState3D)
        = ((1 / 2 : ℝ) * (19 / 20 : ℝ) ^ 2 * (3 / 2 : ℝ) -
            (10 / 3 : ℝ) * (19 / 20 : ℝ) ^ (3 / 10 : ℝ) * (5 / 2 : ℝ)) *
            zkMass groundState3D := by ring
      _ < 0 := mul_neg_of_neg_of_pos hcoef_neg zkMass_groundState3D_pos
  exact ⟨hneg, by linarith, by linarith⟩

end DoubleSoliton

end Papers.arxiv_2608_15086

end
end
