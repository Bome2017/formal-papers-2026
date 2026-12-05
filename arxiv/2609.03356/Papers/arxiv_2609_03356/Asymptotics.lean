module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Akrout, Robert W. Heath,
   "Finite-SNR Closed Form for the Square Marčenko-Pastur MIMO Capacity", arXiv:2609.03356 (v1),
   https://arxiv.org/abs/2609.03356v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2609_03356.ParametricCapacity

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Asymptotics, Isotropic Comparison, and Cutoff Parametrization at $\beta = 1$

This module formalizes the differential properties, spectral-edge bounds, low-SNR and high-SNR
asymptotic expansions, no-CSIT isotropic capacity comparison, cutoff-eigenvalue parametrization,
and concrete benchmarks of the square ($\beta = 1$) Marčenko–Pastur full-CSIT capacity curve from
Subsection IV-B and Section V of `arXiv:2609.03356v1`.

## Main declarations

* Derivative, monotonicity, and spectral-edge sandwich: `hasDerivAt_parametricCapacity`,
  `deriv_parametricCapacity_eq_lambdaOfAngle_mul_deriv_parametricSNR`,
  `deriv_parametricCapacity_neg`, `continuousOn_parametricCapacity_Ioo`,
  `strictAntiOn_parametricCapacity_Ioc`, `strictAntiOn_parametricCapacity`,
  `parametricCapacity_pos`, `lambdaOfAngle_mul_parametricSNR_le_parametricCapacity`,
  `parametricCapacity_le_four_mul_parametricSNR`.
* Low-SNR slope, fifth-order expansions, and exact $O(\delta^7)$ remainders:
  `tendsto_parametricCapacity_div_parametricSNR_pi_div_two`,
  `tendsto_parametricSNR_pi_div_two_sub_div_pow_five`,
  `tendsto_parametricCapacity_pi_div_two_sub_div_pow_five`,
  `tendsto_parametricSNR_pi_div_two_sub_sub_div_pow_seven`,
  `isBigO_parametricSNR_pi_div_two_sub_pow_seven`,
  `tendsto_parametricCapacity_pi_div_two_sub_sub_div_pow_seven`,
  `isBigO_parametricCapacity_pi_div_two_sub_pow_seven`.
* High-SNR asymptote and no-CSIT isotropic comparison:
  `tendsto_parametricCapacity_sub_log_parametricSNR_zero`,
  `shannonTransform_marchenkoPasturMeasure_one_eq`,
  `tendsto_shannonTransform_marchenkoPasturMeasure_one_sub_log`,
  `shannonTransform_marchenkoPasturMeasure_one_le_parametricCapacity`,
  `tendsto_waterfillGain_zero`.
* Cutoff-eigenvalue parametrization and $\theta_0 = \pi / 4$ benchmarks:
  `snrOfCutoff`, `capacityOfCutoff`, `snrOfCutoff_eq_explicit`, `capacityOfCutoff_eq_explicit`,
  `bijOn_snrOfCutoff`, `parametricSNR_pi_div_four`, `parametricCapacity_pi_div_four`.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2609.03356v1`):
  - Section II and Section V: isotropic no-CSIT
    closed-form capacity, high-SNR asymptote $\log\mathsf{SNR} - 1$, waterfilling gain positivity,
    and vanishing gain as $\mathsf{SNR} \to \infty$.
  - Subsection IV-B: low-SNR fifth-order expansions with $O(\delta^7)$
    remainders, low-SNR slope $4$, high-SNR asymptote, and explicit cutoff-eigenvalue
    parametrization in $\lambda_{\mathrm{cut}} \in (0, 4)$.

## Formalization Notes

None.
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace Papers.arxiv_2609_03356

/-! ### Derivative, Monotonicity, and Spectral-Edge Sandwich for $\mathsf{C}(\theta_0)$ -/

section MonotonicityAndSandwich

/-- Derivative of `parametricCapacity` on $(0, \pi)$:
$\mathsf{C}'(\theta_0) = -\frac{8}{\pi}\cot\theta_0\,J_0(\theta_0)$. -/
theorem hasDerivAt_parametricCapacity {θ₀ : ℝ} (hθ0 : 0 < θ₀) (hθpi : θ₀ < π) :
    HasDerivAt parametricCapacity
      (-(8 / π) * (Real.cos θ₀ / Real.sin θ₀) * integralJ0 θ₀) θ₀ := by
  have hsin : 0 < Real.sin θ₀ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  have hmul2 : HasDerivAt (fun t : ℝ ↦ (2 : ℝ) * t) 2 θ₀ := by
    simpa using (hasDerivAt_id θ₀).const_mul (2 : ℝ)
  have h1 : HasDerivAt
      (fun θ : ℝ ↦ -(2 * Real.log 2 + 1) + (4 * θ / π) * Real.log 2 +
        (2 / π) * clausen2 (2 * θ))
      (-(4 / π) * Real.log (Real.sin θ₀)) θ₀ := by
    have hcl : HasDerivAt (fun t : ℝ ↦ (2 / π) * clausen2 (2 * t))
        ((2 / π) * (-2 * Real.log (2 * Real.sin θ₀))) θ₀ := by
      have hd := ((hasDerivAt_clausen2 (by linarith : 0 < 2 * θ₀)
        (by linarith : 2 * θ₀ < 2 * π)).comp θ₀ hmul2).const_mul (2 / π)
      rw [mul_div_cancel_left₀ θ₀ two_ne_zero] at hd
      exact hd.congr_deriv (by ring)
    have hlin : HasDerivAt
        (fun θ : ℝ ↦ -(2 * Real.log 2 + 1) + (4 * θ / π) * Real.log 2)
        ((4 / π) * Real.log 2) θ₀ :=
      ((((hasDerivAt_id θ₀).const_mul (4 : ℝ)).div_const π).mul_const (Real.log 2)
        |>.const_add (-(2 * Real.log 2 + 1))).congr_deriv (by ring)
    refine (hlin.add hcl).congr_deriv ?_
    rw [Real.log_mul two_ne_zero hsin.ne']; ring
  have ha : HasDerivAt (fun θ : ℝ ↦ 2 * θ / π) (2 / π) θ₀ := by
    simpa using ((hasDerivAt_id θ₀).const_mul (2 : ℝ)).div_const π
  have hb : HasDerivAt (fun θ : ℝ ↦ Real.sin (2 * θ) / π) ((2 / π) * Real.cos (2 * θ₀)) θ₀ :=
    (((Real.hasDerivAt_sin (2 * θ₀)).comp θ₀ hmul2).div_const π).congr_deriv (by ring)
  have h3 : HasDerivAt (fun θ : ℝ ↦ (2 - 4 * θ / π) * Real.log (Real.sin θ))
      (-(4 / π) * Real.log (Real.sin θ₀) +
        (2 - 4 * θ₀ / π) * (Real.cos θ₀ / Real.sin θ₀)) θ₀ := by
    have hc : HasDerivAt (fun θ : ℝ ↦ 2 - 4 * θ / π) (-(4 / π)) θ₀ := by
      simpa using (((hasDerivAt_id θ₀).const_mul (4 : ℝ)).div_const π).const_sub 2
    exact hc.mul ((Real.hasDerivAt_sin θ₀).log hsin.ne')
  have hcomb : HasDerivAt parametricCapacity
      ((-(4 / π) * Real.log (Real.sin θ₀) + (2 / π)) + (2 / π) * Real.cos (2 * θ₀) -
        (-(4 / π) * Real.log (Real.sin θ₀) +
          (2 - 4 * θ₀ / π) * (Real.cos θ₀ / Real.sin θ₀))) θ₀ := by
    rw [funext parametricCapacity_def]
    exact ((h1.add ha).add hb).sub h3
  refine hcomb.congr_deriv ?_
  rw [integralJ0_def, Real.sin_two_mul, Real.cos_two_mul]
  field_simp [hsin.ne', Real.pi_ne_zero]
  ring

/-- Differential waterfilling identity: for every $\theta_0 \in (0, \pi)$,
$\mathsf{C}'(\theta_0) = 4\sin^2\theta_0 \cdot \mathsf{SNR}'(\theta_0)
  = \lambda(\theta_0)\,\mathsf{SNR}'(\theta_0)$. -/
theorem deriv_parametricCapacity_eq_lambdaOfAngle_mul_deriv_parametricSNR {θ₀ : ℝ}
    (hθ0 : 0 < θ₀) (hθpi : θ₀ < π) :
    deriv parametricCapacity θ₀ = lambdaOfAngle θ₀ * deriv parametricSNR θ₀ := by
  have hsin : 0 < Real.sin θ₀ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  rw [(hasDerivAt_parametricCapacity hθ0 hθpi).deriv,
    (hasDerivAt_parametricSNR hsin.ne').deriv, lambdaOfAngle_def, integralJ0_def]
  field_simp [hsin.ne', Real.pi_ne_zero]
  ring

/-- On $(0, \pi / 2)$, the derivative of `parametricCapacity` is strictly negative. -/
theorem deriv_parametricCapacity_neg {θ₀ : ℝ} (hθ0 : 0 < θ₀) (hθ2 : θ₀ < π / 2) :
    deriv parametricCapacity θ₀ < 0 := by
  rw [deriv_parametricCapacity_eq_lambdaOfAngle_mul_deriv_parametricSNR hθ0
    (by linarith [Real.pi_pos])]
  exact mul_neg_of_pos_of_neg
    (lambdaOfAngle_pos hθ0 (by linarith [Real.pi_pos]))
    (deriv_parametricSNR_neg hθ0 hθ2)

/-- `parametricCapacity` is continuous on $(0, \pi)$. -/
theorem continuousOn_parametricCapacity_Ioo : ContinuousOn parametricCapacity (Ioo 0 π) :=
  fun _ hθ ↦ (hasDerivAt_parametricCapacity hθ.1 hθ.2).continuousAt.continuousWithinAt

/-- `parametricCapacity` is strictly decreasing on $(0, \pi / 2]$. -/
theorem strictAntiOn_parametricCapacity_Ioc :
    StrictAntiOn parametricCapacity (Ioc 0 (π / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (π / 2)) ?_ fun θ hθ ↦ ?_
  · exact continuousOn_parametricCapacity_Ioo.mono fun x hx ↦
      ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩
  · rw [interior_Ioc] at hθ
    exact deriv_parametricCapacity_neg hθ.1 hθ.2

/-- `parametricCapacity` is strictly decreasing on $(0, \pi / 2)$. -/
theorem strictAntiOn_parametricCapacity :
    StrictAntiOn parametricCapacity (Ioo 0 (π / 2)) :=
  strictAntiOn_parametricCapacity_Ioc.mono Ioo_subset_Ioc_self

/-- For every $\theta_0 \in (0, \pi / 2)$, the capacity $\mathsf{C}(\theta_0)$ is strictly
positive. -/
theorem parametricCapacity_pos {θ₀ : ℝ} (hθ0 : 0 < θ₀) (hθ2 : θ₀ < π / 2) :
    0 < parametricCapacity θ₀ := by
  have hlt := strictAntiOn_parametricCapacity_Ioc ⟨hθ0, hθ2.le⟩ ⟨by positivity, le_rfl⟩ hθ2
  rwa [parametricCapacity_pi_div_two] at hlt

/-- Cutoff-edge lower bound on capacity: for every $\theta_0 \in (0, \pi / 2]$,
$4\sin^2\theta_0 \cdot \mathsf{SNR}(\theta_0) \le \mathsf{C}(\theta_0)$. -/
theorem lambdaOfAngle_mul_parametricSNR_le_parametricCapacity {θ₀ : ℝ} (hθ0 : 0 < θ₀)
    (hθ2 : θ₀ ≤ π / 2) :
    lambdaOfAngle θ₀ * parametricSNR θ₀ ≤ parametricCapacity θ₀ := by
  let f : ℝ → ℝ := fun θ ↦ parametricCapacity θ - lambdaOfAngle θ₀ * parametricSNR θ
  have hanti : StrictAntiOn f (Icc θ₀ (π / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc θ₀ (π / 2)) ?_ fun θ hθ ↦ ?_
    · refine ContinuousOn.sub ?_ (continuousOn_const.mul ?_)
      · exact continuousOn_parametricCapacity_Ioo.mono fun x hx ↦
          ⟨hθ0.trans_le hx.1, by linarith [hx.2, Real.pi_pos]⟩
      · exact continuousOn_parametricSNR_Ioo.mono fun x hx ↦
          ⟨hθ0.trans_le hx.1, by linarith [hx.2, Real.pi_pos]⟩
    · rw [interior_Icc] at hθ
      have hθ_pos : 0 < θ := hθ0.trans hθ.1
      have hθ_pi : θ < π := by linarith [hθ.2, Real.pi_pos]
      have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_pi).ne'
      have hd : HasDerivAt f
          (deriv parametricCapacity θ - lambdaOfAngle θ₀ * deriv parametricSNR θ) θ :=
        (hasDerivAt_parametricCapacity hθ_pos hθ_pi).differentiableAt.hasDerivAt.sub
          ((hasDerivAt_parametricSNR hsin).differentiableAt.hasDerivAt.const_mul
            (lambdaOfAngle θ₀))
      rw [hd.deriv, deriv_parametricCapacity_eq_lambdaOfAngle_mul_deriv_parametricSNR hθ_pos hθ_pi]
      have hlt_lam : lambdaOfAngle θ₀ < lambdaOfAngle θ :=
        strictMonoOn_lambdaOfAngle ⟨hθ0.le, hθ2⟩ ⟨hθ_pos.le, hθ.2.le⟩ hθ.1
      have hneg : deriv parametricSNR θ < 0 := deriv_parametricSNR_neg hθ_pos hθ.2
      nlinarith
  have hge := hanti.antitoneOn ⟨le_rfl, hθ2⟩ ⟨hθ2, le_rfl⟩ hθ2
  have hf_pi : f (π / 2) = 0 := by simp [f]
  rw [hf_pi] at hge
  dsimp [f] at hge
  linarith

/-- Upper spectral-edge bound on capacity: for every $\theta_0 \in (0, \pi / 2]$,
$\mathsf{C}(\theta_0) \le 4\,\mathsf{SNR}(\theta_0)$. -/
theorem parametricCapacity_le_four_mul_parametricSNR {θ₀ : ℝ} (hθ0 : 0 < θ₀)
    (hθ2 : θ₀ ≤ π / 2) :
    parametricCapacity θ₀ ≤ 4 * parametricSNR θ₀ := by
  let f : ℝ → ℝ := fun θ ↦ 4 * parametricSNR θ - parametricCapacity θ
  have hanti : StrictAntiOn f (Icc θ₀ (π / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc θ₀ (π / 2)) ?_ fun θ hθ ↦ ?_
    · refine ContinuousOn.sub (continuousOn_const.mul ?_) ?_
      · exact continuousOn_parametricSNR_Ioo.mono fun x hx ↦
          ⟨hθ0.trans_le hx.1, by linarith [hx.2, Real.pi_pos]⟩
      · exact continuousOn_parametricCapacity_Ioo.mono fun x hx ↦
          ⟨hθ0.trans_le hx.1, by linarith [hx.2, Real.pi_pos]⟩
    · rw [interior_Icc] at hθ
      have hθ_pos : 0 < θ := hθ0.trans hθ.1
      have hθ_pi : θ < π := by linarith [hθ.2, Real.pi_pos]
      have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_pi).ne'
      have hd : HasDerivAt f (4 * deriv parametricSNR θ - deriv parametricCapacity θ) θ :=
        ((hasDerivAt_parametricSNR hsin).differentiableAt.hasDerivAt.const_mul 4).sub
          (hasDerivAt_parametricCapacity hθ_pos hθ_pi).differentiableAt.hasDerivAt
      rw [hd.deriv, deriv_parametricCapacity_eq_lambdaOfAngle_mul_deriv_parametricSNR hθ_pos hθ_pi]
      have hlt_lam : lambdaOfAngle θ < 4 := by
        rw [← lambdaOfAngle_pi_div_two]
        exact strictMonoOn_lambdaOfAngle ⟨hθ_pos.le, hθ.2.le⟩ ⟨by positivity, le_rfl⟩ hθ.2
      have hneg : deriv parametricSNR θ < 0 := deriv_parametricSNR_neg hθ_pos hθ.2
      nlinarith
  have hge := hanti.antitoneOn ⟨le_rfl, hθ2⟩ ⟨hθ2, le_rfl⟩ hθ2
  have hf_pi : f (π / 2) = 0 := by simp [f]
  rw [hf_pi] at hge
  dsimp [f] at hge
  linarith

end MonotonicityAndSandwich

/-! ### Low-SNR Slope, Fifth-Order Expansions, and $O(\delta^7)$ Remainders -/

section LowSNRAsymptotics

/-- Exact low-SNR slope theorem: as $\theta_0 \to (\pi / 2)^-$ (equivalently
$\mathsf{SNR} \to 0^+$), the ratio $\mathsf{C}(\theta_0) / \mathsf{SNR}(\theta_0)$ converges to
the upper Marčenko–Pastur spectral edge $b(1) = 4$. -/
theorem tendsto_parametricCapacity_div_parametricSNR_pi_div_two :
    Tendsto (fun θ₀ : ℝ ↦ parametricCapacity θ₀ / parametricSNR θ₀)
      (𝓝[<] (π / 2)) (𝓝 4) := by
  have hlow : Tendsto lambdaOfAngle (𝓝[<] (π / 2)) (𝓝 4) := by
    have hcont : Continuous lambdaOfAngle := by rw [funext lambdaOfAngle_def]; fun_prop
    rw [← lambdaOfAngle_pi_div_two]
    exact (hcont.tendsto (π / 2)).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT (by positivity : 0 < π / 2)] with θ₀ hθ₀
    exact (le_div_iff₀ (parametricSNR_pos hθ₀.1 hθ₀.2)).mpr
      (lambdaOfAngle_mul_parametricSNR_le_parametricCapacity hθ₀.1 hθ₀.2.le)
  · filter_upwards [Ioo_mem_nhdsLT (by positivity : 0 < π / 2)] with θ₀ hθ₀
    exact (div_le_iff₀ (parametricSNR_pos hθ₀.1 hθ₀.2)).mpr
      (parametricCapacity_le_four_mul_parametricSNR hθ₀.1 hθ₀.2.le)

private lemma tendsto_sin_div_self_nhdsGT_zero :
    Tendsto (fun x : ℝ ↦ Real.sin x / x) (𝓝[>] 0) (𝓝 1) := by
  have hd : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
  have hl : Tendsto (fun x : ℝ ↦ Real.sin x / x) (𝓝[≠] 0) (𝓝 1) := by
    simpa [div_eq_inv_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hd
  exact hl.mono_left (nhdsWithin_mono 0 fun _ h ↦ ne_of_gt h)

private lemma tendsto_div_pow_succ_of_hasDerivAt_zero {f f' : ℝ → ℝ} {k : ℕ} {r L : ℝ}
    (hr : 0 < r) (hfa : Tendsto f (𝓝[>] 0) (𝓝 0))
    (hderiv : ∀ x ∈ Ioo 0 r, HasDerivAt f (f' x) x)
    (hlim : Tendsto (fun x : ℝ ↦ f' x / x ^ k) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun x : ℝ ↦ f x / x ^ (k + 1)) (𝓝[>] 0) (𝓝 (L / (k + 1 : ℝ))) := by
  have hg_deriv : ∀ x ∈ Ioo 0 r,
      HasDerivAt (fun t : ℝ ↦ t ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * x ^ k) x := fun x _ ↦ by
    simpa using hasDerivAt_pow (k + 1) x
  have hg' : ∀ x ∈ Ioo 0 r, ((k + 1 : ℕ) : ℝ) * x ^ k ≠ 0 := fun x hx ↦ by
    have hx0 : 0 < x := hx.1
    positivity
  have hga : Tendsto (fun t : ℝ ↦ t ^ (k + 1)) (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_pow (Nat.succ_ne_zero k)] using
      ((continuous_pow (k + 1)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hratio : Tendsto (fun x : ℝ ↦ f' x / (((k + 1 : ℕ) : ℝ) * x ^ k))
      (𝓝[>] 0) (𝓝 (L / (k + 1 : ℝ))) := by
    have hrew : (fun x : ℝ ↦ f' x / (((k + 1 : ℕ) : ℝ) * x ^ k)) =
        fun x : ℝ ↦ (f' x / x ^ k) / (k + 1 : ℝ) := by
      ext x; rw [div_div, mul_comm ((k + 1 : ℕ) : ℝ), Nat.cast_add, Nat.cast_one]
    rw [hrew]
    exact hlim.div_const ((k : ℝ) + 1)
  exact HasDerivAt.lhopital_zero_right_on_Ioo hr hderiv hg_deriv hg' hfa hga hratio

private lemma tendsto_div_pow_of_sub_div_pow_add_two {g : ℝ → ℝ} {k : ℕ} {c L : ℝ}
    (h : Tendsto (fun δ : ℝ ↦ (g δ - c * δ ^ k) / δ ^ (k + 2)) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun δ : ℝ ↦ g δ / δ ^ k) (𝓝[>] 0) (𝓝 c) := by
  have hsq : Tendsto (fun δ : ℝ ↦ δ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hmul : Tendsto (fun δ : ℝ ↦ (g δ - c * δ ^ k) / δ ^ (k + 2) * δ ^ 2 + c)
      (𝓝[>] 0) (𝓝 c) := by
    simpa using (h.mul hsq).add (tendsto_const_nhds (x := c))
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  rw [pow_add]
  field_simp [hδ.ne']
  ring

private lemma isBigO_of_tendsto_div_pow {g : ℝ → ℝ} {k : ℕ} {L : ℝ}
    (h : Tendsto (fun δ : ℝ ↦ g δ / δ ^ k) (𝓝[>] 0) (𝓝 L)) :
    g =O[𝓝[>] 0] fun δ : ℝ ↦ δ ^ k := by
  have hmul := (h.isBigO_one ℝ).mul (isBigO_refl (fun δ : ℝ ↦ δ ^ k) (𝓝[>] 0))
  refine hmul.congr' ?_ (Eventually.of_forall fun _ ↦ one_mul _)
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  exact div_mul_cancel₀ (g δ) (pow_ne_zero k hδ.ne')

private lemma tendsto_one_sub_cos_div_sq :
    Tendsto (fun x : ℝ ↦ (1 - Real.cos x) / x ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have hhalf : Tendsto (fun x : ℝ ↦ x / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.mono self_mem_nhdsWithin fun _ hx ↦ half_pos hx⟩
    have hc : Continuous fun x : ℝ ↦ x / 2 := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hrew : (fun x : ℝ ↦ (1 - Real.cos x) / x ^ 2) =
      fun x : ℝ ↦ (1 / 2) * (Real.sin (x / 2) / (x / 2)) ^ 2 := by
    ext x
    have hc : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
      have h := Real.cos_two_mul' (x / 2)
      rw [show 2 * (x / 2) = x by ring] at h
      linarith [Real.sin_sq_add_cos_sq (x / 2)]
    rw [hc, div_pow]; ring
  rw [hrew]
  simpa using ((tendsto_sin_div_self_nhdsGT_zero.comp hhalf).pow 2).const_mul (1 / 2 : ℝ)

private lemma tendsto_sin_sub_self_div_cube :
    Tendsto (fun x : ℝ ↦ (Real.sin x - x) / x ^ 3) (𝓝[>] 0) (𝓝 (-(1 / 6))) := by
  have hfa : Tendsto (fun x : ℝ ↦ Real.sin x - x) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun x : ℝ ↦ Real.sin x - x := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ Real.sin t - t) (-(1 - Real.cos x)) x := fun x _ ↦
    ((Real.hasDerivAt_sin x).sub (hasDerivAt_id x)).congr_deriv (by ring)
  have hlim2 : Tendsto (fun x : ℝ ↦ -(1 - Real.cos x) / x ^ 2) (𝓝[>] 0) (𝓝 (-(1 / 2))) := by
    simpa only [neg_div] using tendsto_one_sub_cos_div_sq.neg
  have h3 := tendsto_div_pow_succ_of_hasDerivAt_zero zero_lt_one hfa hderiv hlim2
  norm_num at h3
  exact h3

private lemma tendsto_sub_half_sin_two_mul_sub_div_pow_five :
    Tendsto (fun δ : ℝ ↦ (δ - (1 / 2) * Real.sin (2 * δ) - (2 / 3) * δ ^ 3) / δ ^ 5)
      (𝓝[>] 0) (𝓝 (-(2 / 15))) := by
  let f : ℝ → ℝ := fun δ ↦ δ - (1 / 2) * Real.sin (2 * δ) - (2 / 3) * δ ^ 3
  have hfa : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous f := by dsimp [f]; fun_prop
    simpa [f] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (2 * (Real.sin x ^ 2 - x ^ 2)) x := fun x _ ↦ by
    have hmul : HasDerivAt (fun t : ℝ ↦ (2 : ℝ) * t) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    have hsin : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.sin (2 * t)) (Real.cos (2 * x)) x :=
      (((Real.hasDerivAt_sin (2 * x)).comp x hmul).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    have hcube : HasDerivAt (fun t : ℝ ↦ (2 / 3 : ℝ) * t ^ 3) (2 * x ^ 2) x :=
      ((hasDerivAt_pow 3 x).const_mul (2 / 3 : ℝ)).congr_deriv (by norm_num; ring)
    refine (((hasDerivAt_id x).sub hsin).sub hcube).congr_deriv ?_
    have hc := Real.cos_two_mul' x
    linarith [Real.sin_sq_add_cos_sq x]
  have hlim4 : Tendsto (fun x : ℝ ↦ 2 * (Real.sin x ^ 2 - x ^ 2) / x ^ 4)
      (𝓝[>] 0) (𝓝 (-(2 / 3))) := by
    have hrew : (fun x : ℝ ↦ 2 * (Real.sin x ^ 2 - x ^ 2) / x ^ 4) =ᶠ[𝓝[>] 0]
        fun x : ℝ ↦ 2 * ((Real.sin x - x) / x ^ 3) * (Real.sin x / x + 1) := by
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      field_simp [hx.ne']; ring
    refine Tendsto.congr' hrew.symm ?_
    convert (tendsto_sin_sub_self_div_cube.const_mul 2).mul
      (tendsto_sin_div_self_nhdsGT_zero.add (tendsto_const_nhds (x := (1 : ℝ)))) using 1
    norm_num
  have h5 := tendsto_div_pow_succ_of_hasDerivAt_zero zero_lt_one hfa hderiv hlim4
  norm_num at h5
  exact h5

private lemma hasDerivAt_parametricSNR_pi_div_two_sub {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < π / 4) :
    HasDerivAt (fun t : ℝ ↦ parametricSNR (π / 2 - t))
      (((Real.sin δ / Real.cos δ ^ 3) * (δ - (1 / 2) * Real.sin (2 * δ))) / π) δ := by
  have hsub : HasDerivAt (fun t : ℝ ↦ π / 2 - t) (-1) δ := by
    simpa using (hasDerivAt_id δ).const_sub (π / 2)
  have hsin : Real.sin (π / 2 - δ) ≠ 0 := by
    rw [Real.sin_pi_div_two_sub]
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hδ0, Real.pi_pos],
      by linarith [hδ4, Real.pi_pos]⟩).ne'
  refine ((hasDerivAt_parametricSNR hsin).comp δ hsub).congr_deriv ?_
  have h2 : Real.sin (2 * (π / 2 - δ)) = Real.sin (2 * δ) := by
    rw [show 2 * (π / 2 - δ) = π - 2 * δ by ring, Real.sin_pi_sub]
  rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, h2]; ring

private lemma tendsto_deriv_parametricSNR_pi_div_two_sub_sub_div_pow_six :
    Tendsto (fun δ : ℝ ↦
        (((Real.sin δ / Real.cos δ ^ 3) * (δ - (1 / 2) * Real.sin (2 * δ))) / π -
          (2 / 3) * δ ^ 4 / π) / δ ^ 6)
      (𝓝[>] 0) (𝓝 (34 / (45 * π))) := by
  have hcube : Tendsto (fun δ : ℝ ↦ (δ - (1 / 2) * Real.sin (2 * δ)) / δ ^ 3)
      (𝓝[>] 0) (𝓝 (2 / 3)) :=
    tendsto_div_pow_of_sub_div_pow_add_two tendsto_sub_half_sin_two_mul_sub_div_pow_five
  have hcos : Tendsto Real.cos (𝓝[>] 0) (𝓝 1) := by
    simpa using (Real.continuous_cos.tendsto 0).mono_left nhdsWithin_le_nhds
  have hcos_inv : Tendsto (fun δ : ℝ ↦ 1 / Real.cos δ ^ 3) (𝓝[>] 0) (𝓝 1) := by
    simpa using (hcos.pow 3).inv₀ (by norm_num)
  have hB : Tendsto (fun δ : ℝ ↦ (1 / Real.cos δ ^ 3 - 1) / δ ^ 2) (𝓝[>] 0) (𝓝 (3 / 2)) := by
    have hrew : (fun δ : ℝ ↦ (1 / Real.cos δ ^ 3 - 1) / δ ^ 2) =ᶠ[𝓝[>] 0]
        fun δ : ℝ ↦ ((1 - Real.cos δ) / δ ^ 2) *
          ((1 + Real.cos δ + Real.cos δ ^ 2) / Real.cos δ ^ 3) := by
      filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < π / 4)] with δ hδ
      have hcp : Real.cos δ ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [hδ.1, Real.pi_pos],
          by linarith [hδ.2, Real.pi_pos]⟩).ne'
      field_simp [hcp, hδ.1.ne']; ring
    refine Tendsto.congr' hrew.symm ?_
    have hpoly : Tendsto (fun δ : ℝ ↦ (1 + Real.cos δ + Real.cos δ ^ 2) / Real.cos δ ^ 3)
        (𝓝[>] 0) (𝓝 3) := by
      have hc : ContinuousAt (fun δ : ℝ ↦ (1 + Real.cos δ + Real.cos δ ^ 2) / Real.cos δ ^ 3) 0 :=
        ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
      convert hc.tendsto.mono_left nhdsWithin_le_nhds using 1; norm_num
    convert tendsto_one_sub_cos_div_sq.mul hpoly using 1; norm_num
  have hrew : (fun δ : ℝ ↦
        (((Real.sin δ / Real.cos δ ^ 3) * (δ - (1 / 2) * Real.sin (2 * δ))) / π -
          (2 / 3) * δ ^ 4 / π) / δ ^ 6) =ᶠ[𝓝[>] 0]
      fun δ : ℝ ↦
        (((Real.sin δ - δ) / δ ^ 3) * (1 / Real.cos δ ^ 3) *
            ((δ - (1 / 2) * Real.sin (2 * δ)) / δ ^ 3) +
          ((1 / Real.cos δ ^ 3 - 1) / δ ^ 2) *
            ((δ - (1 / 2) * Real.sin (2 * δ)) / δ ^ 3) +
          (δ - (1 / 2) * Real.sin (2 * δ) - (2 / 3) * δ ^ 3) / δ ^ 5) / π := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < π / 4)] with δ hδ
    have hcp : Real.cos δ ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hδ.1, Real.pi_pos],
        by linarith [hδ.2, Real.pi_pos]⟩).ne'
    field_simp [hcp, hδ.1.ne', Real.pi_ne_zero]; ring
  refine Tendsto.congr' hrew.symm ?_
  have hsum := (((tendsto_sin_sub_self_div_cube.mul hcos_inv).mul hcube).add
    (hB.mul hcube)).add tendsto_sub_half_sin_two_mul_sub_div_pow_five |>.div_const π
  convert hsum using 2
  field_simp [Real.pi_ne_zero]; ring

/-- Exact seventh-order remainder of the low-SNR expansion around $\theta_0 = \pi / 2 - \delta$:
$\lim_{\delta \to 0^+} \frac{\mathsf{SNR}(\pi / 2 - \delta) - \frac{2\delta^5}{15\pi}}{\delta^7}
  = \frac{34}{315\pi}$. -/
theorem tendsto_parametricSNR_pi_div_two_sub_sub_div_pow_seven :
    Tendsto (fun δ : ℝ ↦ (parametricSNR (π / 2 - δ) - 2 * δ ^ 5 / (15 * π)) / δ ^ 7)
      (𝓝[>] 0) (𝓝 (34 / (315 * π))) := by
  let g : ℝ → ℝ := fun δ ↦ parametricSNR (π / 2 - δ) - 2 * δ ^ 5 / (15 * π)
  have hga : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have hc_snr : ContinuousAt parametricSNR (π / 2 - 0) :=
      continuousOn_parametricSNR_Ioo.continuousAt
        (Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))
    have hc_g : ContinuousAt g 0 :=
      (hc_snr.comp (by fun_prop : Continuous fun δ : ℝ ↦ π / 2 - δ).continuousAt).sub
        (by fun_prop)
    simpa [g] using hc_g.tendsto.mono_left nhdsWithin_le_nhds
  have hderiv : ∀ δ ∈ Ioo 0 (π / 4), HasDerivAt g
      (((Real.sin δ / Real.cos δ ^ 3) * (δ - (1 / 2) * Real.sin (2 * δ))) / π -
        (2 / 3) * δ ^ 4 / π) δ := fun δ hδ ↦ by
    have hp : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 5 / (15 * π)) ((2 / 3) * δ ^ 4 / π) δ :=
      (((hasDerivAt_pow 5 δ).const_mul (2 : ℝ)).div_const (15 * π)).congr_deriv
        (by field_simp [Real.pi_ne_zero]; ring)
    exact (hasDerivAt_parametricSNR_pi_div_two_sub hδ.1 hδ.2).sub hp
  have h7 := tendsto_div_pow_succ_of_hasDerivAt_zero (by positivity : 0 < π / 4) hga hderiv
    tendsto_deriv_parametricSNR_pi_div_two_sub_sub_div_pow_six
  convert h7 using 2; ring

/-- Seventh-order Big-O remainder bound for the low-SNR expansion:
$\mathsf{SNR}(\pi / 2 - \delta) - \frac{2\delta^5}{15\pi} = O(\delta^7)$ as $\delta \to 0^+$. -/
theorem isBigO_parametricSNR_pi_div_two_sub_pow_seven :
    (fun δ : ℝ ↦ parametricSNR (π / 2 - δ) - 2 * δ ^ 5 / (15 * π)) =O[𝓝[>] 0]
      fun δ : ℝ ↦ δ ^ 7 :=
  isBigO_of_tendsto_div_pow tendsto_parametricSNR_pi_div_two_sub_sub_div_pow_seven

/-- Fifth-order low-SNR expansion around $\theta_0 = \pi / 2 - \delta$:
$\mathsf{SNR}(\pi / 2 - \delta) = \frac{2\delta^5}{15\pi} + O(\delta^7)$, i.e.,
$\lim_{\delta \to 0^+} \frac{\mathsf{SNR}(\pi / 2 - \delta)}{\delta^5} = \frac{2}{15\pi}$. -/
theorem tendsto_parametricSNR_pi_div_two_sub_div_pow_five :
    Tendsto (fun δ : ℝ ↦ parametricSNR (π / 2 - δ) / δ ^ 5)
      (𝓝[>] 0) (𝓝 (2 / (15 * π))) := by
  have h := tendsto_parametricSNR_pi_div_two_sub_sub_div_pow_seven
  have hrew : (fun δ : ℝ ↦ (parametricSNR (π / 2 - δ) - 2 * δ ^ 5 / (15 * π)) / δ ^ 7) =
      fun δ : ℝ ↦ (parametricSNR (π / 2 - δ) - (2 / (15 * π)) * δ ^ 5) / δ ^ (5 + 2) := by
    ext δ; ring
  rw [hrew] at h
  exact tendsto_div_pow_of_sub_div_pow_add_two h

/-- Exact seventh-order remainder of the low-SNR capacity expansion around
$\theta_0 = \pi / 2 - \delta$:
$\lim_{\delta \to 0^+} \frac{\mathsf{C}(\pi / 2 - \delta) - \frac{8\delta^5}{15\pi}}{\delta^7}
  = \frac{16}{315\pi}$. -/
theorem tendsto_parametricCapacity_pi_div_two_sub_sub_div_pow_seven :
    Tendsto (fun δ : ℝ ↦ (parametricCapacity (π / 2 - δ) - 8 * δ ^ 5 / (15 * π)) / δ ^ 7)
      (𝓝[>] 0) (𝓝 (16 / (315 * π))) := by
  let h : ℝ → ℝ := fun δ ↦ parametricCapacity (π / 2 - δ) - 8 * δ ^ 5 / (15 * π)
  let f' : ℝ → ℝ := fun δ ↦
    ((Real.sin δ / Real.cos δ ^ 3) * (δ - (1 / 2) * Real.sin (2 * δ))) / π
  let h' : ℝ → ℝ := fun δ ↦
    4 * Real.cos δ ^ 2 * (f' δ - (2 / 3) * δ ^ 4 / π) -
      (8 / 3) * Real.sin δ ^ 2 * δ ^ 4 / π
  have hha : Tendsto h (𝓝[>] 0) (𝓝 0) := by
    have hc_cap : ContinuousAt parametricCapacity (π / 2 - 0) :=
      continuousOn_parametricCapacity_Ioo.continuousAt
        (Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))
    have hc_h : ContinuousAt h 0 :=
      (hc_cap.comp (by fun_prop : Continuous fun δ : ℝ ↦ π / 2 - δ).continuousAt).sub
        (by fun_prop)
    simpa [h] using hc_h.tendsto.mono_left nhdsWithin_le_nhds
  have hderiv : ∀ δ ∈ Ioo 0 (π / 4), HasDerivAt h (h' δ) δ := fun δ hδ ↦ by
    have hθ0 : 0 < π / 2 - δ := by linarith [hδ.2, Real.pi_pos]
    have hθpi : π / 2 - δ < π := by linarith [hδ.1, Real.pi_pos]
    have hsub : HasDerivAt (fun t : ℝ ↦ π / 2 - t) (-1) δ := by
      simpa using (hasDerivAt_id δ).const_sub (π / 2)
    have hcap_d : HasDerivAt (fun t : ℝ ↦ parametricCapacity (π / 2 - t))
        (4 * Real.cos δ ^ 2 * f' δ) δ := by
      have hcap0 := hasDerivAt_parametricCapacity hθ0 hθpi
      have hsnr0 := hasDerivAt_parametricSNR (Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi).ne'
      have hf'_eq : f' δ = -(deriv parametricSNR (π / 2 - δ)) := by
        have heq := (hasDerivAt_parametricSNR_pi_div_two_sub hδ.1 hδ.2).unique (hsnr0.comp δ hsub)
        rw [hsnr0.deriv]; linarith
      refine (hcap0.comp δ hsub).congr_deriv ?_
      rw [← hcap0.deriv, deriv_parametricCapacity_eq_lambdaOfAngle_mul_deriv_parametricSNR hθ0 hθpi,
        lambdaOfAngle_def, Real.sin_pi_div_two_sub, hf'_eq]
      ring
    have hp : HasDerivAt (fun t : ℝ ↦ 8 * t ^ 5 / (15 * π)) ((8 / 3) * δ ^ 4 / π) δ :=
      (((hasDerivAt_pow 5 δ).const_mul (8 : ℝ)).div_const (15 * π)).congr_deriv
        (by field_simp [Real.pi_ne_zero]; ring)
    refine (hcap_d.sub hp).congr_deriv ?_
    dsimp [h']
    have hsc := Real.sin_sq_add_cos_sq δ
    field_simp [Real.pi_ne_zero]
    linear_combination 8 * δ ^ 4 * hsc
  have hlim6 : Tendsto (fun δ : ℝ ↦ h' δ / δ ^ 6) (𝓝[>] 0) (𝓝 (16 / (45 * π))) := by
    have hrew : (fun δ : ℝ ↦ h' δ / δ ^ 6) =ᶠ[𝓝[>] 0]
        fun δ : ℝ ↦ 4 * Real.cos δ ^ 2 * ((f' δ - (2 / 3) * δ ^ 4 / π) / δ ^ 6) -
          (8 / (3 * π)) * (Real.sin δ / δ) ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      dsimp [h', f']; field_simp [hδ.ne', Real.pi_ne_zero]
    refine Tendsto.congr' hrew.symm ?_
    have hcos : Tendsto Real.cos (𝓝[>] 0) (𝓝 1) := by
      simpa using (Real.continuous_cos.tendsto 0).mono_left nhdsWithin_le_nhds
    have h1 := ((hcos.pow 2).const_mul 4).mul
      tendsto_deriv_parametricSNR_pi_div_two_sub_sub_div_pow_six
    have h2 := (tendsto_sin_div_self_nhdsGT_zero.pow 2).const_mul (8 / (3 * π))
    convert h1.sub h2 using 2
    field_simp [Real.pi_ne_zero]; ring
  have h7 := tendsto_div_pow_succ_of_hasDerivAt_zero (by positivity : 0 < π / 4) hha hderiv hlim6
  convert h7 using 2; ring

/-- Seventh-order Big-O remainder bound for the low-SNR capacity expansion:
$\mathsf{C}(\pi / 2 - \delta) - \frac{8\delta^5}{15\pi} = O(\delta^7)$ as $\delta \to 0^+$. -/
theorem isBigO_parametricCapacity_pi_div_two_sub_pow_seven :
    (fun δ : ℝ ↦ parametricCapacity (π / 2 - δ) - 8 * δ ^ 5 / (15 * π)) =O[𝓝[>] 0]
      fun δ : ℝ ↦ δ ^ 7 :=
  isBigO_of_tendsto_div_pow tendsto_parametricCapacity_pi_div_two_sub_sub_div_pow_seven

/-- Fifth-order low-SNR capacity expansion around $\theta_0 = \pi / 2 - \delta$:
$\mathsf{C}(\pi / 2 - \delta) = \frac{8\delta^5}{15\pi} + O(\delta^7)$, i.e.,
$\lim_{\delta \to 0^+} \frac{\mathsf{C}(\pi / 2 - \delta)}{\delta^5} = \frac{8}{15\pi}$. -/
theorem tendsto_parametricCapacity_pi_div_two_sub_div_pow_five :
    Tendsto (fun δ : ℝ ↦ parametricCapacity (π / 2 - δ) / δ ^ 5)
      (𝓝[>] 0) (𝓝 (8 / (15 * π))) := by
  have h := tendsto_parametricCapacity_pi_div_two_sub_sub_div_pow_seven
  have hrew : (fun δ : ℝ ↦ (parametricCapacity (π / 2 - δ) - 8 * δ ^ 5 / (15 * π)) / δ ^ 7) =
      fun δ : ℝ ↦ (parametricCapacity (π / 2 - δ) - (8 / (15 * π)) * δ ^ 5) / δ ^ (5 + 2) := by
    ext δ; ring
  rw [hrew] at h
  exact tendsto_div_pow_of_sub_div_pow_add_two h

end LowSNRAsymptotics

/-! ### High-SNR Asymptote and No-CSIT Isotropic Capacity Comparison -/

section HighSNRAndIsotropicComparison

/-- High-SNR asymptote of full-CSIT capacity at $\beta = 1$: as $\theta_0 \to 0^+$
($\mathsf{SNR} \to \infty$),
$\lim_{\theta_0 \to 0^+} (\mathsf{C}(\theta_0) - (\log\mathsf{SNR}(\theta_0) - 1)) = 0$. -/
theorem tendsto_parametricCapacity_sub_log_parametricSNR_zero :
    Tendsto (fun θ₀ : ℝ ↦ parametricCapacity θ₀ - (Real.log (parametricSNR θ₀) - 1))
      (𝓝[>] 0) (𝓝 0) := by
  have hlog_sin_div : Tendsto (fun θ : ℝ ↦ Real.log (Real.sin θ / θ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp tendsto_sin_div_self_nhdsGT_zero
  have hlog_snr : Tendsto (fun θ : ℝ ↦ Real.log (4 * θ ^ 2 * parametricSNR θ))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp tendsto_four_mul_sq_mul_parametricSNR_zero
  have h0 : Tendsto (fun θ : ℝ ↦ θ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have htheta_log_sin : Tendsto (fun θ : ℝ ↦ θ * Real.log (Real.sin θ)) (𝓝[>] 0) (𝓝 0) := by
    have hrew : (fun θ : ℝ ↦ θ * Real.log (Real.sin θ)) =ᶠ[𝓝[>] 0]
        fun θ : ℝ ↦ θ * Real.log (Real.sin θ / θ) + θ * Real.log θ := by
      filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
      rw [Real.log_div (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne' hθ.1.ne']; ring
    have htl : Tendsto (fun θ : ℝ ↦ θ * Real.log θ) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Real.rpow_one, mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
    refine Tendsto.congr' hrew.symm ?_
    simpa using (h0.mul hlog_sin_div).add htl
  have hrew : (fun θ₀ : ℝ ↦ parametricCapacity θ₀ - (Real.log (parametricSNR θ₀) - 1)) =ᶠ[𝓝[>] 0]
      fun θ₀ : ℝ ↦
        (4 * θ₀ / π) * Real.log 2 + (2 / π) * clausen2 (2 * θ₀) +
          2 * θ₀ / π + Real.sin (2 * θ₀) / π + (4 / π) * (θ₀ * Real.log (Real.sin θ₀)) -
          2 * Real.log (Real.sin θ₀ / θ₀) - Real.log (4 * θ₀ ^ 2 * parametricSNR θ₀) := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < π / 2)] with θ₀ hθ₀
    have hθ0 : 0 < θ₀ := hθ₀.1
    have hsin : 0 < Real.sin θ₀ :=
      Real.sin_pos_of_pos_of_lt_pi hθ₀.1 (by linarith [hθ₀.2, Real.pi_pos])
    have hsnr : 0 < parametricSNR θ₀ := parametricSNR_pos hθ₀.1 hθ₀.2
    have hlog2 : Real.log (4 * θ₀ ^ 2 * parametricSNR θ₀) =
        2 * Real.log 2 + 2 * Real.log θ₀ + Real.log (parametricSNR θ₀) := by
      rw [Real.log_mul (by positivity) hsnr.ne',
        show (4 : ℝ) * θ₀ ^ 2 = 2 ^ 2 * θ₀ ^ 2 by norm_num,
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      push_cast; ring
    rw [parametricCapacity_def, Real.log_div hsin.ne' hθ₀.1.ne', hlog2]; ring
  refine Tendsto.congr' hrew.symm ?_
  have hcl : Tendsto (fun θ : ℝ ↦ clausen2 (2 * θ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((by fun_prop : Continuous fun θ : ℝ ↦ clausen2 (2 * θ)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have hsin2 : Tendsto (fun θ : ℝ ↦ Real.sin (2 * θ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((by fun_prop : Continuous fun θ : ℝ ↦ Real.sin (2 * θ)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  simpa using
    (((((((h0.const_mul 4).div_const π).mul_const (Real.log 2)).add
      (hcl.const_mul (2 / π))).add ((h0.const_mul 2).div_const π)).add (hsin2.div_const π)).add
      (htheta_log_sin.const_mul (4 / π))).sub (hlog_sin_div.const_mul 2) |>.sub hlog_snr

/-- Closed-form no-CSIT isotropic capacity (Shannon transform) of the square ($\beta = 1$)
Marčenko–Pastur channel: for every $\mathsf{SNR} > 0$,
$\mathcal{V}_{1}(\mathsf{SNR}) = 2\log\!\left(\frac{1 + \sqrt{1 + 4\,\mathsf{SNR}}}{2}\right)
  - \frac{(\sqrt{1 + 4\,\mathsf{SNR}} - 1)^2}{4\,\mathsf{SNR}}$. -/
theorem shannonTransform_marchenkoPasturMeasure_one_eq {snr : ℝ} (hsnr : 0 < snr) :
    shannonTransform (marchenkoPasturMeasure 1) snr =
      2 * Real.log ((1 + √(1 + 4 * snr)) / 2) - (√(1 + 4 * snr) - 1) ^ 2 / (4 * snr) := by
  rw [shannonTransform_marchenkoPasturMeasure]
  have htv := marchenkoPasturShannonTransform_inv_eq zero_lt_one hsnr
  rw [inv_one, div_one, one_mul] at htv
  have haux : tulinoVerduAux snr 1 = (√(1 + 4 * snr) - 1) ^ 2 := by
    rw [tulinoVerduAux_def, Real.sqrt_one,
      show snr * (1 + 1 : ℝ) ^ 2 + 1 = 1 + 4 * snr by ring,
      show snr * (1 - 1 : ℝ) ^ 2 + 1 = 1 by ring, Real.sqrt_one]
  have harg : 1 + snr - tulinoVerduAux snr 1 / 4 = (1 + √(1 + 4 * snr)) / 2 := by
    rw [haux]
    have hsq : √(1 + 4 * snr) ^ 2 = 1 + 4 * snr := Real.sq_sqrt (by linarith)
    nlinarith
  rw [htv, harg, haux]; ring

/-- High-SNR asymptote of the square ($\beta = 1$) isotropic no-CSIT capacity:
$\lim_{\mathsf{SNR} \to \infty} (\mathcal{V}_{1}(\mathsf{SNR}) - (\log\mathsf{SNR} - 1)) = 0$. -/
theorem tendsto_shannonTransform_marchenkoPasturMeasure_one_sub_log :
    Tendsto (fun snr : ℝ ↦
        shannonTransform (marchenkoPasturMeasure 1) snr - (Real.log snr - 1))
      atTop (𝓝 0) := by
  have hrew : (fun snr : ℝ ↦
        shannonTransform (marchenkoPasturMeasure 1) snr - (Real.log snr - 1)) =ᶠ[atTop]
      fun snr : ℝ ↦
        2 * Real.log (1 / (2 * √snr) + √(1 + 1 / (4 * snr))) +
          (1 - (√(1 + 1 / (4 * snr)) - 1 / (2 * √snr)) ^ 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with snr hsnr
    have hsqrt_pos : 0 < √snr := Real.sqrt_pos.mpr hsnr
    have h4s : (2 * √snr) ^ 2 = 4 * snr := by rw [mul_pow, Real.sq_sqrt hsnr.le]; ring
    have hroot : √(1 + 4 * snr) / (2 * √snr) = √(1 + 1 / (4 * snr)) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * √snr), ← Real.sqrt_div (by positivity),
        h4s]
      congr 1; field_simp [hsnr.ne']; ring
    have harg : (1 + √(1 + 4 * snr)) / 2 =
        √snr * (1 / (2 * √snr) + √(1 + 1 / (4 * snr))) := by
      rw [← hroot]; field_simp [hsqrt_pos.ne']
    have hlog : 2 * Real.log ((1 + √(1 + 4 * snr)) / 2) - Real.log snr =
        2 * Real.log (1 / (2 * √snr) + √(1 + 1 / (4 * snr))) := by
      have hpos : 0 < 1 / (2 * √snr) + √(1 + 1 / (4 * snr)) := by positivity
      rw [harg, Real.log_mul hsqrt_pos.ne' hpos.ne', Real.log_sqrt hsnr.le]; ring
    have hfrac : (√(1 + 4 * snr) - 1) ^ 2 / (4 * snr) =
        (√(1 + 1 / (4 * snr)) - 1 / (2 * √snr)) ^ 2 := by
      rw [← hroot, ← h4s, ← div_pow]
      congr 1; field_simp [hsqrt_pos.ne']
    rw [shannonTransform_marchenkoPasturMeasure_one_eq hsnr, hfrac]; linarith
  refine Tendsto.congr' hrew.symm ?_
  have hinv_s : Tendsto (fun snr : ℝ ↦ 1 / (4 * snr)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_div, id_eq] using tendsto_inv_atTop_zero.comp
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4) tendsto_id)
  have hinv_sqrt : Tendsto (fun snr : ℝ ↦ 1 / (2 * √snr)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) Real.tendsto_sqrt_atTop)
  have hrad : Tendsto (fun snr : ℝ ↦ √(1 + 1 / (4 * snr))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun snr : ℝ ↦ 1 + 1 / (4 * snr)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv_s
    simpa only [Function.comp_def, Real.sqrt_one] using (Real.continuous_sqrt.tendsto 1).comp h1
  have hlog_lim : Tendsto
      (fun snr : ℝ ↦ 2 * Real.log (1 / (2 * √snr) + √(1 + 1 / (4 * snr)))) atTop (𝓝 0) := by
    have hsum : Tendsto (fun snr : ℝ ↦ 1 / (2 * √snr) + √(1 + 1 / (4 * snr))) atTop (𝓝 1) := by
      simpa using hinv_sqrt.add hrad
    have hl : Tendsto (fun snr : ℝ ↦ Real.log (1 / (2 * √snr) + √(1 + 1 / (4 * snr))))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp hsum
    simpa using hl.const_mul 2
  have hsub_lim : Tendsto
      (fun snr : ℝ ↦ 1 - (√(1 + 1 / (4 * snr)) - 1 / (2 * √snr)) ^ 2) atTop (𝓝 0) := by
    have hd : Tendsto (fun snr : ℝ ↦ √(1 + 1 / (4 * snr)) - 1 / (2 * √snr)) atTop (𝓝 1) := by
      simpa using hrad.sub hinv_sqrt
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hd.pow 2)
  simpa using hlog_lim.add hsub_lim

private lemma integral_mul_mpDensity_one_eq_intervalIntegral (g : ℝ → ℝ) :
    ∫ x, g x * mpDensity 1 x = ∫ l in (0 : ℝ)..4, g l * mpDensity 1 l := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 4),
    ← MeasureTheory.setIntegral_univ (f := fun x : ℝ ↦ g x * mpDensity 1 x) (μ := volume)]
  refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero MeasurableSet.univ.nullMeasurableSet
    (subset_univ _) ?_
  filter_upwards with x hx
  have hnot : x ∉ Ioo (marchenkoPasturLowerEdge 1) (marchenkoPasturUpperEdge 1) := by
    intro hmem
    rw [show marchenkoPasturLowerEdge 1 = 0 from mpLowerEdge_one,
      show marchenkoPasturUpperEdge 1 = 4 from mpUpperEdge_one] at hmem
    exact hx.2 ⟨hmem.1, hmem.2.le⟩
  simp [show mpDensity 1 x = 0 from marchenkoPasturDensity_of_notMem_Ioo hnot]

/-- Waterfilling dominance over no-CSIT isotropic signaling at $\beta = 1$: for every
$\theta_0 \in (0, \pi / 2)$, the full-CSIT capacity $\mathsf{C}(\theta_0)$ is at least the
isotropic Shannon transform $\mathcal{V}_{1}(\mathsf{SNR}(\theta_0))$. -/
theorem shannonTransform_marchenkoPasturMeasure_one_le_parametricCapacity {θ₀ : ℝ}
    (hθ0 : 0 < θ₀) (hθ2 : θ₀ < π / 2) :
    shannonTransform (marchenkoPasturMeasure 1) (parametricSNR θ₀) ≤
      parametricCapacity θ₀ := by
  set snr := parametricSNR θ₀
  set ν := kappaOfAngle θ₀ / snr
  set c := lambdaOfAngle θ₀
  have hsnr : 0 < snr := parametricSNR_pos hθ0 hθ2
  have hν : 0 < ν := div_pos (kappaOfAngle_pos hθ0 (by linarith [Real.pi_pos])) hsnr
  have hsin : 0 < Real.sin θ₀ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have hc_pos : 0 < c := lambdaOfAngle_pos hθ0 (by linarith [Real.pi_pos])
  have hc_le4 : c ≤ 4 := lambdaOfAngle_le_four θ₀
  have hcut : waterfillCutoff 1 snr ν = c :=
    waterfillCutoff_one_eq_lambdaOfAngle hsnr.ne' hsin.ne'
  have hcut_eq : 1 / (snr * ν) = c := by rwa [waterfillCutoff_def] at hcut
  have hmp_cont_c4 : ContinuousOn (mpDensity 1) (Icc c 4) := by
    rw [funext mpDensity_one_eq_mpSquareDensity, funext mpSquareDensity_def]
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun l hl ↦ ?_
    have hlp : 0 < l := hc_pos.trans_le hl.1
    positivity
  have hiso_eq : shannonTransform (marchenkoPasturMeasure 1) snr =
      ∫ l in (0 : ℝ)..4, Real.log (1 + snr * l) * mpDensity 1 l := by
    have hmeas : marchenkoPasturMeasure 1 =
        volume.withDensity (fun x ↦ ENNReal.ofReal (mpDensity 1 x)) := by
      have h1 := marchenkoPasturMeasure_eq_marchenkoPastur (γ := (1 : ℝ)) zero_le_one
      have h2 := marchenkoPastur_eq_withDensity_mpDensity_of_le_one (y := (1 : NNReal))
        zero_lt_one le_rfl
      simpa using h1.trans h2
    rw [shannonTransform_def, hmeas,
      integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hcongr : (fun x : ℝ ↦ (ENNReal.ofReal (mpDensity 1 x)).toReal •
        Real.log (1 + snr * x)) = fun x : ℝ ↦ Real.log (1 + snr * x) * mpDensity 1 x := by
      ext x; rw [ENNReal.toReal_ofReal (mpDensity_nonneg 1 x), smul_eq_mul, mul_comm]
    rw [hcongr, integral_mul_mpDensity_one_eq_intervalIntegral]
  have hint_iso : IntervalIntegrable (fun l : ℝ ↦ Real.log (1 + snr * l) * mpDensity 1 l)
      volume 0 4 := by
    have hdom : Integrable (fun l : ℝ ↦ Real.log (1 + snr * 4) * mpDensity 1 l) volume :=
      (integrable_marchenkoPasturDensity 1).const_mul (Real.log (1 + snr * 4))
    refine (hdom.mono' (by fun_prop) (Eventually.of_forall fun l ↦ ?_)).intervalIntegrable
    by_cases hl : l ∈ Ioo (marchenkoPasturLowerEdge 1) (marchenkoPasturUpperEdge 1)
    · rw [show marchenkoPasturLowerEdge 1 = 0 from mpLowerEdge_one,
        show marchenkoPasturUpperEdge 1 = 4 from mpUpperEdge_one] at hl
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (Real.log_nonneg (by nlinarith [hl.1])) (mpDensity_nonneg 1 l))]
      exact mul_le_mul_of_nonneg_right
        (Real.log_le_log (by nlinarith [hl.1]) (by nlinarith [hl.2])) (mpDensity_nonneg 1 l)
    · simp [show mpDensity 1 l = 0 from marchenkoPasturDensity_of_notMem_Ioo hl]
  have hint_wf : IntervalIntegrable
      (fun l : ℝ ↦ max (Real.log (snr * ν * l)) 0 * mpDensity 1 l) volume 0 4 := by
    have h0c : IntervalIntegrable
        (fun l : ℝ ↦ max (Real.log (snr * ν * l)) 0 * mpDensity 1 l) volume 0 c := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hc_pos.le]
      refine (integrableOn_zero (s := Ioc 0 c) (μ := volume)).congr_fun (fun l hl ↦ ?_)
        measurableSet_Ioc
      have hprod : snr * ν * l ≤ 1 := by
        have hle : l ≤ 1 / (snr * ν) := hcut_eq.symm ▸ hl.2
        rwa [le_div_iff₀ (mul_pos hsnr hν), mul_comm l] at hle
      rw [max_eq_right (Real.log_nonpos (mul_pos (mul_pos hsnr hν) hl.1).le hprod), zero_mul]
    have hc4 : IntervalIntegrable
        (fun l : ℝ ↦ max (Real.log (snr * ν * l)) 0 * mpDensity 1 l) volume c 4 := by
      have hcont : ContinuousOn (fun l : ℝ ↦ max (Real.log (snr * ν * l)) 0 * mpDensity 1 l)
          (Icc c 4) :=
        ContinuousOn.mul (ContinuousOn.sup (ContinuousOn.log
          (continuousOn_const.mul continuousOn_id) fun l hl ↦ by
            have hlp : 0 < l := hc_pos.trans_le hl.1; positivity) continuousOn_const) hmp_cont_c4
      exact hcont.intervalIntegrable_of_Icc hc_le4
    exact h0c.trans hc4
  have hwf_0c : ∀ l ∈ Ioc 0 c, waterfillPower ν snr l * mpDensity 1 l = 0 := fun l hl ↦ by
    rw [waterfillPower_eq_zero_of_le hν hsnr hl.1 (hcut_eq.symm ▸ hl.2), zero_mul]
  have hwf_c4 : ∀ l ∈ Ioc c 4,
      waterfillPower ν snr l * mpDensity 1 l = (ν - 1 / (snr * l)) * mpDensity 1 l := fun l hl ↦ by
    rw [waterfillPower_eq_sub_of_le hν hsnr (hc_pos.trans hl.1) (hcut_eq.symm ▸ hl.1.le)]
  have hint_pow_0c : IntervalIntegrable (fun l : ℝ ↦ waterfillPower ν snr l * mpDensity 1 l)
      volume 0 c := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hc_pos.le]
    exact (integrableOn_zero (s := Ioc 0 c) (μ := volume)).congr_fun
      (fun l hl ↦ (hwf_0c l hl).symm) measurableSet_Ioc
  have hint_pow_c4 : IntervalIntegrable (fun l : ℝ ↦ waterfillPower ν snr l * mpDensity 1 l)
      volume c 4 := by
    have hcont : ContinuousOn (fun l : ℝ ↦ (ν - 1 / (snr * l)) * mpDensity 1 l) (Icc c 4) :=
      ContinuousOn.mul (continuousOn_const.sub (continuousOn_const.div
        (continuousOn_const.mul continuousOn_id) fun l hl ↦ by
          have hlp : 0 < l := hc_pos.trans_le hl.1; positivity)) hmp_cont_c4
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hc_le4]
    exact (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
      (fun l hl ↦ (hwf_c4 l hl).symm) measurableSet_Ioc
  have hint_pow := hint_pow_0c.trans hint_pow_c4
  have hint_mp : IntervalIntegrable (mpDensity 1) volume 0 4 :=
    (integrable_marchenkoPasturDensity 1).intervalIntegrable
  have hmp_val : ∫ l in (0 : ℝ)..4, mpDensity 1 l = 1 := by
    have h := integral_mul_mpDensity_one_eq_intervalIntegral (fun _ ↦ 1)
    simp only [one_mul] at h
    rw [← h, integral_marchenkoPasturDensity zero_lt_one]; norm_num
  have hpow_val : ∫ l in (0 : ℝ)..4, waterfillPower ν snr l * mpDensity 1 l = 1 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_pow_0c hint_pow_c4,
      intervalIntegral.integral_of_le hc_pos.le, setIntegral_eq_zero_of_forall_eq_zero hwf_0c,
      zero_add, intervalIntegral.integral_of_le hc_le4,
      setIntegral_congr_fun measurableSet_Ioc hwf_c4, ← intervalIntegral.integral_of_le hc_le4]
    have h1 : ∫ l in c..4, (ν - 1 / (snr * l)) * mpDensity 1 l =
        mpPowerConstraintIntegral 1 snr ν := by
      rw [mpPowerConstraintIntegral_def, mpLowerEdge_one, mpUpperEdge_one, hcut,
        max_eq_right hc_pos.le]
    rw [h1, mpPowerConstraintIntegral_one_parametricSNR hθ0 hθ2]
  have hwf_val : ∫ l in (0 : ℝ)..4, max (Real.log (snr * ν * l)) 0 * mpDensity 1 l =
      parametricCapacity θ₀ := by
    rw [← mpWaterfillCapacityPosPart_one_eq_parametricCapacity hθ0 hθ2,
      mpWaterfillCapacityPosPart_def, one_mul, mpLowerEdge_one, mpUpperEdge_one]
    congr 1; ext l; rw [div_one, mul_comm ν snr]
  have hrhs_int := hint_wf.add ((hint_mp.sub hint_pow).const_mul ν⁻¹)
  have hle : ∫ l in (0 : ℝ)..4, Real.log (1 + snr * l) * mpDensity 1 l ≤
      ∫ l in (0 : ℝ)..4, (max (Real.log (snr * ν * l)) 0 * mpDensity 1 l +
        ν⁻¹ * (mpDensity 1 l - waterfillPower ν snr l * mpDensity 1 l)) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 4),
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 4)]
    refine setIntegral_mono_on hint_iso.1 hrhs_int.1 measurableSet_Ioc fun l hl ↦ ?_
    have hkkt := log_one_add_le_waterfillPower_add hν hsnr hl.1.le zero_le_one
    rw [mul_one, log_one_add_snr_mul_waterfillPower hν hsnr hl.1] at hkkt
    have hmul := mul_le_mul_of_nonneg_right hkkt (mpDensity_nonneg 1 l)
    linarith
  rw [hiso_eq]
  rw [intervalIntegral.integral_add hint_wf ((hint_mp.sub hint_pow).const_mul ν⁻¹),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hint_mp hint_pow,
    hwf_val, hmp_val, hpow_val, sub_self, mul_zero, add_zero] at hle
  exact hle

/-- Vanishing of the waterfilling gain at high SNR: as $\theta_0 \to 0^+$
($\mathsf{SNR} \to \infty$), the gap
$\mathsf{C}(\theta_0) - \mathcal{V}_{1}(\mathsf{SNR}(\theta_0))$ between full-CSIT
waterfilling and no-CSIT isotropic signaling converges to $0$. -/
theorem tendsto_waterfillGain_zero :
    Tendsto (fun θ₀ : ℝ ↦
        parametricCapacity θ₀ - shannonTransform (marchenkoPasturMeasure 1) (parametricSNR θ₀))
      (𝓝[>] 0) (𝓝 0) := by
  have hiso : Tendsto
      (fun θ₀ : ℝ ↦ shannonTransform (marchenkoPasturMeasure 1) (parametricSNR θ₀) -
        (Real.log (parametricSNR θ₀) - 1))
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_shannonTransform_marchenkoPasturMeasure_one_sub_log.comp
      tendsto_parametricSNR_zero_atTop
  simpa only [sub_zero, sub_sub_sub_cancel_right] using
    tendsto_parametricCapacity_sub_log_parametricSNR_zero.sub hiso

end HighSNRAndIsotropicComparison

/-! ### Cutoff-Eigenvalue Parametrization and Concrete Benchmarks -/

section CutoffParametrizationAndBenchmarks

/-- Operating SNR parameterized directly by the waterfilling cutoff eigenvalue
$\lambda_{\mathrm{cut}} \in (0, 4)$ via $\theta_0(\lambda_{\mathrm{cut}}) =
\arcsin(\sqrt{\lambda_{\mathrm{cut}}} / 2)$. -/
noncomputable def snrOfCutoff (lcut : ℝ) : ℝ :=
  parametricSNR (angleOfCutoff lcut)

/-- Definitional unfolding of `snrOfCutoff`. -/
theorem snrOfCutoff_def (lcut : ℝ) :
    snrOfCutoff lcut = parametricSNR (angleOfCutoff lcut) := by
  rfl

/-- Full-CSIT capacity parameterized directly by the waterfilling cutoff eigenvalue
$\lambda_{\mathrm{cut}} \in (0, 4)$ via $\theta_0(\lambda_{\mathrm{cut}}) =
\arcsin(\sqrt{\lambda_{\mathrm{cut}}} / 2)$. -/
noncomputable def capacityOfCutoff (lcut : ℝ) : ℝ :=
  parametricCapacity (angleOfCutoff lcut)

/-- Definitional unfolding of `capacityOfCutoff`. -/
theorem capacityOfCutoff_def (lcut : ℝ) :
    capacityOfCutoff lcut = parametricCapacity (angleOfCutoff lcut) := by
  rfl

/-- Explicit closed form of `snrOfCutoff` in terms of $\lambda_{\mathrm{cut}} \in (0, 4]$:
$\mathsf{SNR}(\lambda_{\mathrm{cut}}) = \frac{1}{\pi}\left[\left(\frac{\pi}{2} -
\arcsin\frac{\sqrt{\lambda_{\mathrm{cut}}}}{2}\right)\left(1 +
\frac{2}{\lambda_{\mathrm{cut}}}\right) -
\frac{3}{2}\sqrt{\frac{4 - \lambda_{\mathrm{cut}}}{\lambda_{\mathrm{cut}}}}\right]$. -/
theorem snrOfCutoff_eq_explicit {lcut : ℝ} (hl0 : 0 < lcut) (hl4 : lcut ≤ 4) :
    snrOfCutoff lcut =
      (1 / π) * ((π / 2 - Real.arcsin (√lcut / 2)) * (1 + 2 / lcut) -
        (3 / 2) * √((4 - lcut) / lcut)) := by
  rw [snrOfCutoff_def, parametricSNR_def, sin_angleOfCutoff hl4, cos_angleOfCutoff hl0.le hl4,
    angleOfCutoff_def, div_pow, Real.sq_sqrt hl0.le, Real.sqrt_div' (4 - lcut) hl0.le]
  have hsqrt : √lcut ≠ 0 := (Real.sqrt_pos.mpr hl0).ne'
  field_simp [hl0.ne', hsqrt]

/-- Explicit closed form of `capacityOfCutoff` in terms of $\lambda_{\mathrm{cut}} \in (0, 4]$:
$\mathsf{C}(\lambda_{\mathrm{cut}}) = -(2\log 2 + 1)
  + \frac{4\arcsin(\sqrt{\lambda_{\mathrm{cut}}}/2)}{\pi}\log 2
  + \frac{2}{\pi}\mathrm{Cl}_2\!\left(2\arcsin\frac{\sqrt{\lambda_{\mathrm{cut}}}}{2}\right)
  + \frac{2\arcsin(\sqrt{\lambda_{\mathrm{cut}}}/2)}{\pi}
  + \frac{\sqrt{\lambda_{\mathrm{cut}}(4 - \lambda_{\mathrm{cut}})}}{2\pi}
  - \left(2 - \frac{4\arcsin(\sqrt{\lambda_{\mathrm{cut}}}/2)}{\pi}\right)
    \log\!\left(\frac{\sqrt{\lambda_{\mathrm{cut}}}}{2}\right)$. -/
theorem capacityOfCutoff_eq_explicit {lcut : ℝ} (hl0 : 0 < lcut) (hl4 : lcut ≤ 4) :
    capacityOfCutoff lcut =
      -(2 * Real.log 2 + 1) + (4 * Real.arcsin (√lcut / 2) / π) * Real.log 2 +
        (2 / π) * clausen2 (2 * Real.arcsin (√lcut / 2)) +
        2 * Real.arcsin (√lcut / 2) / π + √(lcut * (4 - lcut)) / (2 * π) -
        (2 - 4 * Real.arcsin (√lcut / 2) / π) * Real.log (√lcut / 2) := by
  rw [capacityOfCutoff_def, parametricCapacity_def, Real.sin_two_mul, sin_angleOfCutoff hl4,
    cos_angleOfCutoff hl0.le hl4, angleOfCutoff_def, Real.sqrt_mul hl0.le]
  ring

/-- `snrOfCutoff` maps $(0, 4)$ bijectively onto $(0, \infty)$. -/
theorem bijOn_snrOfCutoff : BijOn snrOfCutoff (Ioo 0 4) (Ioi 0) := by
  have hbij_angle : BijOn angleOfCutoff (Ioo 0 4) (Ioo 0 (π / 2)) := by
    refine ⟨fun l hl ↦ ?_, ?_, fun θ hθ ↦ ?_⟩
    · rw [mem_Ioo, angleOfCutoff_def]
      refine ⟨Real.arcsin_pos.mpr (div_pos (Real.sqrt_pos.mpr hl.1) zero_lt_two), ?_⟩
      rw [Real.arcsin_lt_pi_div_two, div_lt_one zero_lt_two, ← Real.sqrt_sq zero_lt_two.le]
      exact Real.sqrt_lt_sqrt hl.1.le (by norm_num [hl.2])
    · intro l₁ hl₁ l₂ hl₂ heq
      have h := congrArg lambdaOfAngle heq
      rwa [lambdaOfAngle_angleOfCutoff hl₁.1.le hl₁.2.le,
        lambdaOfAngle_angleOfCutoff hl₂.1.le hl₂.2.le] at h
    · exact ⟨lambdaOfAngle θ, bijOn_lambdaOfAngle_Ioo.mapsTo hθ,
        angleOfCutoff_lambdaOfAngle hθ.1.le hθ.2.le⟩
  exact bijOn_parametricSNR.comp hbij_angle

/-- Concrete operating-point benchmark at $\theta_0 = \pi / 4$ ($\lambda_{\mathrm{cut}} = 2$):
$\mathsf{SNR}(\pi / 4) = \frac{\pi - 3}{2\pi} > 0$. -/
theorem parametricSNR_pi_div_four :
    parametricSNR (π / 4) = (π - 3) / (2 * π) ∧ 0 < parametricSNR (π / 4) := by
  refine ⟨?_, parametricSNR_pos (by positivity) (by linarith [Real.pi_pos])⟩
  rw [parametricSNR_def, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have hsq : (√2 / 2 : ℝ) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
  have hdiv : (√2 / 2 : ℝ) / (√2 / 2) = 1 := div_self (by positivity)
  rw [hsq, hdiv]
  field_simp [Real.pi_ne_zero]; ring

/-- Concrete capacity benchmark at $\theta_0 = \pi / 4$ ($\lambda_{\mathrm{cut}} = 2$):
$\mathsf{C}(\pi / 4) = \frac{2}{\pi}\mathrm{Cl}_2(\pi / 2) + \frac{1}{\pi} - \frac{1}{2}
  - \frac{1}{2}\log 2 > 0$. -/
theorem parametricCapacity_pi_div_four :
    parametricCapacity (π / 4) =
      (2 / π) * clausen2 (π / 2) + 1 / π - 1 / 2 - (1 / 2) * Real.log 2 ∧
      0 < parametricCapacity (π / 4) := by
  refine ⟨?_, parametricCapacity_pos (by positivity) (by linarith [Real.pi_pos])⟩
  rw [parametricCapacity_def, show (2 : ℝ) * (π / 4) = π / 2 by ring,
    Real.sin_pi_div_two, Real.sin_pi_div_four]
  have hlog : Real.log (√2 / 2) = -(1 / 2) * Real.log 2 := by
    have hsqrt2 : (√2 / 2 : ℝ) = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg zero_le_two, ← Real.sqrt_eq_rpow,
        show (√2 : ℝ)⁻¹ = √2 / (√2 * √2) by field_simp, Real.mul_self_sqrt zero_le_two]
    rw [hsqrt2, Real.log_rpow zero_lt_two]
  rw [hlog]
  field_simp [Real.pi_ne_zero]; ring

end CutoffParametrizationAndBenchmarks

end Papers.arxiv_2609_03356
