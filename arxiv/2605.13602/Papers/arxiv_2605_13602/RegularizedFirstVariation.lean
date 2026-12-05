module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohan Abeyaratne, Roberto Paroni, Marco
   Picchi Scardaoni, "Surface Growth Driven by an Optimality Criterion", arXiv:2605.13602 (v1),
   https://arxiv.org/abs/2605.13602v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2605_13602.VariationalGrowth
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First-Variation Optimality Condition for the Regularized Incremental Growth Problem

Formalization of the discrete regularized energy functional, the contact-set test variation space
$\mathcal{A}_i$, interior admissibility of perturbations $h_i + s\varphi_i$ in
`RegularizedAdmissibleHeights`, the first-variation Euler--Lagrange optimality equation, and its
strict-growth constant-moment benchmark verification.

## Main declarations

- `discreteRegEnergy`, `discreteRegEnergy_eq_regularizedObjective`: regularized incremental
  objective functional $\int_0^\ell c(x, h(x))\,dx + \frac{1}{2\tau}\int_0^\ell
  (h(x) - h_{\mathrm{prev}}(x))^2\,dx$ and its equivalence with `regularizedObjective`.
- `AdmissibleVariation`, `IsInteriorVariation`, `admissible_perturbation_of_isInteriorVariation`:
  space $\mathcal{A}_i$ of zero-mean test variations vanishing on $\{x \mid h_i(x) = h_{i-1}(x)\}$
  and interior admissibility of perturbations $h_i + s\varphi_i$ in `RegularizedAdmissibleHeights`.
- `first_variation_eq_zero_of_isMinimizer`,
  `first_variation_eq_zero_of_isRegularizedGrowthMinimizer`,
  `first_variation_constantMoment_nonvacuous`: first-variation weak optimality equation
  $\int_0^\ell \big(c'(x, h_i(x)) + \frac{1}{\tau}(h_i(x) - h_{i-1}(x))\big)\varphi_i(x)\,dx = 0$
  and positive-growth benchmark verification.

## Source correspondence

- Section 5, equations `\label{prob_i}` and `\label{prob_i_wf}` (`arXiv:2605.13602v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_13602

open Filter MeasureTheory Set Topology

/-! ### Discrete Regularized Problem and First-Variation Optimality Condition -/

private lemma intervalIntegrable_mul_of_continuousOn {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 ℓ) (hg : ContinuousOn g (Icc (0 : ℝ) ℓ)) :
    IntervalIntegrable (fun x ↦ f x * g x) volume 0 ℓ := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  set M : ℝ := max M₀ 0
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioc 0 ℓ)) :=
    (hg.intervalIntegrable_of_Icc hℓ).1.aestronglyMeasurable
  refine ⟨?_, ?_⟩
  · refine (hf.1.norm.mul_const M).mono' (hf.1.aestronglyMeasurable.mul hg_meas) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (le_trans (hM₀ x (Ioc_subset_Icc_self hx)) (le_max_left M₀ 0)) (norm_nonneg _)
  · rw [Ioc_eq_empty (not_lt.mpr hℓ)]
    exact integrableOn_empty

/-- Regularized incremental objective functional
$\int_0^\ell c(x, h(x))\,dx + \frac{1}{2\tau}\int_0^\ell (h(x) - h_{\mathrm{prev}}(x))^2\,dx$
with compliance density $c(x, y)$ and regularization parameter $\tau > 0$. -/
noncomputable def discreteRegEnergy (ℓ τ : ℝ) (c : ℝ → ℝ → ℝ) (hPrev h : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..ℓ, (c x (h x) + (1 / (2 * τ)) * (h x - hPrev x) ^ 2)

theorem discreteRegEnergy_def (ℓ τ : ℝ) (c : ℝ → ℝ → ℝ) (hPrev h : ℝ → ℝ) :
    discreteRegEnergy ℓ τ c hPrev h =
      ∫ x in (0 : ℝ)..ℓ, (c x (h x) + (1 / (2 * τ)) * (h x - hPrev x) ^ 2) :=
  rfl

/-- Equivalence between `discreteRegEnergy` and `regularizedObjective` for integrable compliance
density and quadratic penalty. -/
theorem discreteRegEnergy_eq_regularizedObjective {ℓ τ : ℝ} {c : ℝ → ℝ → ℝ} {hPrev h : ℝ → ℝ}
    (hc_int : IntervalIntegrable (fun x ↦ c x (h x)) volume 0 ℓ)
    (hsq_int : IntervalIntegrable (fun x ↦ (h x - hPrev x) ^ 2) volume 0 ℓ) :
    discreteRegEnergy ℓ τ c hPrev h =
      regularizedObjective ℓ τ (fun u ↦ ∫ x in (0 : ℝ)..ℓ, c x (u x)) hPrev h := by
  rw [discreteRegEnergy_def, regularizedObjective_def,
    intervalIntegral.integral_add hc_int (hsq_int.const_mul (1 / (2 * τ))),
    intervalIntegral.integral_const_mul]

/-- Space $\mathcal{A}_i$ of admissible variations $\varphi : [0,\ell] \to \mathbb{R}$ that are
continuous on $[0,\ell]$, satisfy $\int_0^\ell \varphi(x)\,dx = 0$, and vanish on the contact
set $\{x \in [0,\ell] \mid h(x) = h_{\mathrm{prev}}(x)\}$. -/
def AdmissibleVariation (ℓ : ℝ) (h hPrev : ℝ → ℝ) : Set (ℝ → ℝ) :=
  {φ | ContinuousOn φ (Icc (0 : ℝ) ℓ) ∧
    (∫ x in (0 : ℝ)..ℓ, φ x) = 0 ∧
    ∀ x ∈ Icc (0 : ℝ) ℓ, h x = hPrev x → φ x = 0}

theorem admissibleVariation_def (ℓ : ℝ) (h hPrev : ℝ → ℝ) :
    AdmissibleVariation ℓ h hPrev =
      {φ | ContinuousOn φ (Icc (0 : ℝ) ℓ) ∧
        (∫ x in (0 : ℝ)..ℓ, φ x) = 0 ∧
        ∀ x ∈ Icc (0 : ℝ) ℓ, h x = hPrev x → φ x = 0} :=
  rfl

/-- Quantitative interior admissibility condition: $\varphi \in \mathcal{A}_i$ satisfies
$|\varphi(x)| \le C(h(x) - h_{\mathrm{prev}}(x))$ on $[0,\ell]$ for some $C > 0$, ensuring that
$h + s\varphi \ge h_{\mathrm{prev}}$ on $[0,\ell]$ for all $|s| \le C^{-1}$. -/
def IsInteriorVariation (ℓ : ℝ) (h hPrev φ : ℝ → ℝ) : Prop :=
  φ ∈ AdmissibleVariation ℓ h hPrev ∧
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Icc (0 : ℝ) ℓ, |φ x| ≤ C * (h x - hPrev x)

theorem isInteriorVariation_def (ℓ : ℝ) (h hPrev φ : ℝ → ℝ) :
    IsInteriorVariation ℓ h hPrev φ ↔
      φ ∈ AdmissibleVariation ℓ h hPrev ∧
        ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Icc (0 : ℝ) ℓ, |φ x| ≤ C * (h x - hPrev x) :=
  Iff.rfl

/-- For $h \in \mathrm{RegularizedAdmissibleHeights}\ \ell\ h_{\mathrm{prev}}\ m$ and an interior
admissible variation $\varphi$ with $|\varphi| \le C(h - h_{\mathrm{prev}})$, the perturbed profile
$h + s\varphi$ lies in `RegularizedAdmissibleHeights ℓ hPrev m` whenever $|s| \le C^{-1}$. -/
theorem admissible_perturbation_of_isInteriorVariation {ℓ m : ℝ} (hℓ : 0 ≤ ℓ)
    {h hPrev φ : ℝ → ℝ}
    (hh : h ∈ RegularizedAdmissibleHeights ℓ hPrev m)
    (hφ : IsInteriorVariation ℓ h hPrev φ) :
    ∃ r > 0, ∀ s : ℝ, |s| ≤ r →
      (fun x ↦ h x + s * φ x) ∈ RegularizedAdmissibleHeights ℓ hPrev m := by
  rcases hh with ⟨⟨hh_int, hmass, hh_ge⟩, hsq_int⟩
  have hsub_int : IntervalIntegrable (fun x ↦ h x - hPrev x) volume 0 ℓ :=
    intervalIntegrable_sub_of_mem_regularizedAdmissibleHeights hℓ ⟨⟨hh_int, hmass, hh_ge⟩, hsq_int⟩
  rcases hφ with ⟨⟨hφ_cont, hφ_zero, _⟩, C, hC, hbound⟩
  have hφ_int : IntervalIntegrable φ volume 0 ℓ := hφ_cont.intervalIntegrable_of_Icc hℓ
  have hquad_int : IntervalIntegrable (fun x ↦ (h x - hPrev x) * φ x) volume 0 ℓ :=
    intervalIntegrable_mul_of_continuousOn hℓ hsub_int hφ_cont
  have hφ_sq_int : IntervalIntegrable (fun x ↦ φ x ^ 2) volume 0 ℓ :=
    (hφ_cont.pow 2).intervalIntegrable_of_Icc hℓ
  refine ⟨C⁻¹, inv_pos.mpr hC, fun s hs ↦ ⟨⟨hh_int.add (hφ_int.const_mul s), ?_, ?_⟩, ?_⟩⟩
  · rw [beamMass_def] at hmass ⊢
    rw [intervalIntegral.integral_add hh_int (hφ_int.const_mul s),
      intervalIntegral.integral_const_mul, hmass, hφ_zero, mul_zero, add_zero]
  · intro x hx
    have habs : |s * φ x| ≤ h x - hPrev x := by
      calc |s * φ x| = |s| * |φ x| := abs_mul s (φ x)
        _ ≤ C⁻¹ * (C * (h x - hPrev x)) :=
          mul_le_mul hs (hbound x hx) (abs_nonneg _) (le_of_lt (inv_pos.mpr hC))
        _ = h x - hPrev x := by field_simp [ne_of_gt hC]
    linarith [(abs_le.mp habs).1]
  · have hexp : (fun x ↦ (h x + s * φ x - hPrev x) ^ 2) =
        fun x ↦ (h x - hPrev x) ^ 2 + 2 * s * ((h x - hPrev x) * φ x) + s ^ 2 * φ x ^ 2 := by
      ext x
      ring
    rw [hexp]
    exact (hsq_int.add (hquad_int.const_mul (2 * s))).add (hφ_sq_int.const_mul (s ^ 2))

/-- First-variation necessary optimality condition `\label{prob_i_wf}` for the regularized
incremental problem `\label{prob_i}`: if $h \in \mathrm{RegularizedAdmissibleHeights}\ \ell\
h_{\mathrm{prev}}\ m$ minimizes `discreteRegEnergy ℓ τ c hPrev` over finite-compliance profiles in
`RegularizedAdmissibleHeights ℓ hPrev m`, and $y \mapsto c(x, y)$ has bounded derivative $c'(x, y)$
on $\{y \mid |y - h(x)| \le \delta\}$ ($\delta > 0$), then for every interior admissible variation
$\varphi$, $\int_0^\ell \big(c'(x, h(x)) + \frac{1}{\tau}(h(x) - h_{\mathrm{prev}}(x))\big)
\varphi(x)\,dx = 0$. -/
theorem first_variation_eq_zero_of_isMinimizer {ℓ τ m δ : ℝ}
    (hℓ : 0 ≤ ℓ) (hτ : 0 < τ) (hδ_pos : 0 < δ)
    {c c' : ℝ → ℝ → ℝ} {hPrev h φ : ℝ → ℝ}
    (hh_adm : h ∈ RegularizedAdmissibleHeights ℓ hPrev m)
    (hc_meas : ∀ s : ℝ, (∀ x ∈ Icc (0 : ℝ) ℓ, |s * φ x| ≤ δ) →
      AEStronglyMeasurable (fun x ↦ c x (h x + s * φ x)) (volume.restrict (uIoc 0 ℓ)))
    (hc_int0 : IntervalIntegrable (fun x ↦ c x (h x)) volume 0 ℓ)
    (hc'_meas : AEStronglyMeasurable (fun x ↦ c' x (h x) * φ x) (volume.restrict (uIoc 0 ℓ)))
    (hc_hasDeriv : ∀ x ∈ Icc (0 : ℝ) ℓ, ∀ y : ℝ, |y - h x| ≤ δ →
      HasDerivAt (fun z ↦ c x z) (c' x y) y)
    {Kc : ℝ} (hKc : 0 ≤ Kc)
    (hc'_bound : ∀ x ∈ Icc (0 : ℝ) ℓ, ∀ y : ℝ, |y - h x| ≤ δ → |c' x y| ≤ Kc)
    (hmin : ∀ hTilde ∈ RegularizedAdmissibleHeights ℓ hPrev m,
      IntervalIntegrable (fun x ↦ c x (hTilde x)) volume 0 ℓ →
        discreteRegEnergy ℓ τ c hPrev h ≤ discreteRegEnergy ℓ τ c hPrev hTilde)
    (hφ : IsInteriorVariation ℓ h hPrev φ) :
    (∫ x in (0 : ℝ)..ℓ, (c' x (h x) + (1 / τ) * (h x - hPrev x)) * φ x) = 0 := by
  rcases admissible_perturbation_of_isInteriorVariation hℓ hh_adm hφ with ⟨r, hr, hadm⟩
  have hdiff_sq_int : IntervalIntegrable (fun x ↦ (h x - hPrev x) ^ 2) volume 0 ℓ := hh_adm.2
  have hsub_int : IntervalIntegrable (fun x ↦ h x - hPrev x) volume 0 ℓ :=
    intervalIntegrable_sub_of_mem_regularizedAdmissibleHeights hℓ hh_adm
  rcases hφ with ⟨⟨hφ_cont, _, _⟩, _⟩
  have hquad_int : IntervalIntegrable (fun x ↦ (h x - hPrev x) * φ x) volume 0 ℓ :=
    intervalIntegrable_mul_of_continuousOn hℓ hsub_int hφ_cont
  have hφ_sq_int : IntervalIntegrable (fun x ↦ φ x ^ 2) volume 0 ℓ :=
    (hφ_cont.pow 2).intervalIntegrable_of_Icc hℓ
  obtain ⟨Mφ, hMφ_pos, hMφ⟩ : ∃ Mφ > 0, ∀ x ∈ Icc (0 : ℝ) ℓ, |φ x| ≤ Mφ := by
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cont
    refine ⟨max M₀ 1, by positivity, fun x hx ↦ ?_⟩
    simpa [Real.norm_eq_abs] using le_trans (hM₀ x hx) (le_max_left M₀ 1)
  set ε₀ : ℝ := min 1 (δ * Mφ⁻¹)
  have hε₀ : 0 < ε₀ := lt_min zero_lt_one (mul_pos hδ_pos (inv_pos.mpr hMφ_pos))
  have htube : ∀ {s : ℝ}, s ∈ Metric.ball (0 : ℝ) ε₀ → ∀ x ∈ Icc (0 : ℝ) ℓ, |s * φ x| ≤ δ := by
    intro s hs x hx
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    have hsM : |s| ≤ δ * Mφ⁻¹ := le_of_lt (lt_of_lt_of_le hs (min_le_right 1 (δ * Mφ⁻¹)))
    rw [abs_mul]
    calc |s| * |φ x| ≤ (δ * Mφ⁻¹) * Mφ :=
          mul_le_mul hsM (hMφ x hx) (abs_nonneg _) (by positivity)
      _ = δ := by field_simp [ne_of_gt hMφ_pos]
  have hc_int_tube : ∀ {s : ℝ}, s ∈ Metric.ball (0 : ℝ) ε₀ →
      IntervalIntegrable (fun x ↦ c x (h x + s * φ x)) volume 0 ℓ := by
    intro s hs
    refine ⟨?_, ?_⟩
    · have hm := hc_meas s (htube hs)
      rw [uIoc_of_le hℓ] at hm
      refine (hc_int0.1.norm.add (intervalIntegrable_const (c := Kc * δ) (a := 0) (b := ℓ)).1).mono'
        hm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hxIcc : x ∈ Icc (0 : ℝ) ℓ := Ioc_subset_Icc_self hx
      have hsδ : |s * φ x| ≤ δ := htube hs x hxIcc
      set J : Set ℝ := Icc (h x - δ) (h x + δ)
      have hx0 : h x ∈ J := ⟨by linarith, by linarith⟩
      have hxs : h x + s * φ x ∈ J := by
        rcases abs_le.mp hsδ with ⟨h1, h2⟩
        exact ⟨by linarith, by linarith⟩
      have hmvt : ‖c x (h x + s * φ x) - c x (h x)‖ ≤ Kc * ‖(h x + s * φ x) - h x‖ := by
        refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f' := fun y ↦ c' x y) ?_ ?_ (convex_Icc _ _) hx0 hxs
        · intro y hy
          exact (hc_hasDeriv x hxIcc y (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
            ).hasDerivWithinAt
        · intro y hy
          rw [Real.norm_eq_abs]
          exact hc'_bound x hxIcc y (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
      simp only [Pi.add_apply]
      have hstep1 : ‖c x (h x + s * φ x)‖ ≤
          ‖c x (h x)‖ + ‖c x (h x + s * φ x) - c x (h x)‖ := by
        simpa [add_sub_cancel] using norm_add_le (c x (h x)) (c x (h x + s * φ x) - c x (h x))
      have hstep2 : Kc * ‖(h x + s * φ x) - h x‖ ≤ Kc * δ := by
        rw [add_sub_cancel_left, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hsδ hKc
      linarith
    · rw [Ioc_eq_empty (not_lt.mpr hℓ)]
      exact integrableOn_empty
  set F : ℝ → ℝ → ℝ := fun s x ↦
    c x (h x + s * φ x) + (1 / (2 * τ)) * (h x + s * φ x - hPrev x) ^ 2
  set F' : ℝ → ℝ → ℝ := fun s x ↦
    (c' x (h x + s * φ x) + (1 / τ) * (h x + s * φ x - hPrev x)) * φ x
  set bound : ℝ → ℝ := fun x ↦
    Kc * Mφ + (1 / τ) * (|h x - hPrev x| * Mφ + Mφ ^ 2)
  have hF_meas : ∀ᶠ s in 𝓝 (0 : ℝ), AEStronglyMeasurable (F s) (volume.restrict (uIoc 0 ℓ)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε₀] with s hs
    have hq_int : IntervalIntegrable
        (fun x ↦ (1 / (2 * τ)) * (h x + s * φ x - hPrev x) ^ 2) volume 0 ℓ := by
      have hexp : (fun x ↦ (1 / (2 * τ)) * (h x + s * φ x - hPrev x) ^ 2) =
          fun x ↦ (1 / (2 * τ)) * ((h x - hPrev x) ^ 2 + 2 * s * ((h x - hPrev x) * φ x) +
            s ^ 2 * φ x ^ 2) := by
        ext x
        ring
      rw [hexp]
      exact ((hdiff_sq_int.add (hquad_int.const_mul (2 * s))).add
        (hφ_sq_int.const_mul (s ^ 2))).const_mul (1 / (2 * τ))
    have hq_meas : AEStronglyMeasurable
        (fun x ↦ (1 / (2 * τ)) * (h x + s * φ x - hPrev x) ^ 2) (volume.restrict (uIoc 0 ℓ)) := by
      rw [uIoc_of_le hℓ]
      exact hq_int.1.aestronglyMeasurable
    exact (hc_meas s (htube hs)).add hq_meas
  have hF_int0 : IntervalIntegrable (F 0) volume 0 ℓ := by
    have h0eq : F 0 = fun x ↦ c x (h x) + (1 / (2 * τ)) * (h x - hPrev x) ^ 2 := by
      ext x
      simp [F]
    rw [h0eq]
    exact hc_int0.add (hdiff_sq_int.const_mul (1 / (2 * τ)))
  have hF'_meas : AEStronglyMeasurable (F' 0) (volume.restrict (uIoc 0 ℓ)) := by
    have h0eq : F' 0 = fun x ↦ c' x (h x) * φ x + (1 / τ) * ((h x - hPrev x) * φ x) := by
      ext x
      simp [F']
      ring
    rw [h0eq]
    have hq'_meas : AEStronglyMeasurable
        (fun x ↦ (1 / τ) * ((h x - hPrev x) * φ x)) (volume.restrict (uIoc 0 ℓ)) := by
      rw [uIoc_of_le hℓ]
      exact (hquad_int.const_mul (1 / τ)).1.aestronglyMeasurable
    exact hc'_meas.add hq'_meas
  have hbound_int : IntervalIntegrable bound volume 0 ℓ :=
    intervalIntegrable_const.add (((hsub_int.abs.mul_const Mφ).add
      intervalIntegrable_const).const_mul (1 / τ))
  have hF_diff : ∀ᵐ x ∂volume, x ∈ uIoc 0 ℓ →
      ∀ s ∈ Metric.ball (0 : ℝ) ε₀, HasDerivAt (fun t ↦ F t x) (F' s x) s := by
    refine Filter.Eventually.of_forall fun x hx s hs ↦ ?_
    rw [uIoc_of_le hℓ] at hx
    have hxIcc : x ∈ Icc (0 : ℝ) ℓ := Ioc_subset_Icc_self hx
    have hδ : |(h x + s * φ x) - h x| ≤ δ := by
      simpa [add_sub_cancel_left] using htube hs x hxIcc
    have harg : HasDerivAt (fun t ↦ h x + t * φ x) (φ x) s := by
      have hd := (hasDerivAt_const s (h x)).add ((hasDerivAt_id s).mul_const (φ x))
      exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by ring)
    have h1 : HasDerivAt (fun t ↦ c x (h x + t * φ x))
        (c' x (h x + s * φ x) * φ x) s :=
      (hc_hasDeriv x hxIcc (h x + s * φ x) hδ).comp s harg
    have harg2 : HasDerivAt (fun t ↦ h x + t * φ x - hPrev x) (φ x) s := by
      have hd := harg.sub (hasDerivAt_const s (hPrev x))
      exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by ring)
    have h2 : HasDerivAt (fun t ↦ (1 / (2 * τ)) * (h x + t * φ x - hPrev x) ^ 2)
        ((1 / τ) * (h x + s * φ x - hPrev x) * φ x) s := by
      refine (((harg2.pow 2).const_mul (1 / (2 * τ))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      field_simp [ne_of_gt hτ]
      ring
    convert h1.add h2 using 1
    simp only [F']
    ring
  have hF'_bound : ∀ᵐ x ∂volume, x ∈ uIoc 0 ℓ →
      ∀ s ∈ Metric.ball (0 : ℝ) ε₀, ‖F' s x‖ ≤ bound x := by
    refine Filter.Eventually.of_forall fun x hx s hs ↦ ?_
    rw [uIoc_of_le hℓ] at hx
    have hxIcc : x ∈ Icc (0 : ℝ) ℓ := Ioc_subset_Icc_self hx
    have hs1 : |s| ≤ 1 := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
      exact le_of_lt (lt_of_lt_of_le hs (min_le_left 1 (δ * Mφ⁻¹)))
    have hδ : |(h x + s * φ x) - h x| ≤ δ := by
      simpa [add_sub_cancel_left] using htube hs x hxIcc
    rw [Real.norm_eq_abs]
    have htri : |F' s x| ≤
        |c' x (h x + s * φ x)| * |φ x| +
          (1 / τ) * (|h x - hPrev x| + |s| * |φ x|) * |φ x| := by
      have hexp : F' s x = c' x (h x + s * φ x) * φ x +
          (1 / τ) * ((h x - hPrev x) + s * φ x) * φ x := by
        simp only [F']
        ring
      rw [hexp]
      calc |c' x (h x + s * φ x) * φ x + (1 / τ) * ((h x - hPrev x) + s * φ x) * φ x|
          ≤ |c' x (h x + s * φ x) * φ x| +
              |(1 / τ) * ((h x - hPrev x) + s * φ x) * φ x| := abs_add_le _ _
        _ = |c' x (h x + s * φ x)| * |φ x| +
              (1 / τ) * |(h x - hPrev x) + s * φ x| * |φ x| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hτ)]
        _ ≤ |c' x (h x + s * φ x)| * |φ x| +
              (1 / τ) * (|h x - hPrev x| + |s| * |φ x|) * |φ x| := by
            gcongr
            calc |(h x - hPrev x) + s * φ x| ≤ |h x - hPrev x| + |s * φ x| := abs_add_le _ _
              _ = |h x - hPrev x| + |s| * |φ x| := by rw [abs_mul]
    have hφx := hMφ x hxIcc
    have hc'x := hc'_bound x hxIcc (h x + s * φ x) hδ
    have hterm1 : |c' x (h x + s * φ x)| * |φ x| ≤ Kc * Mφ :=
      mul_le_mul hc'x hφx (abs_nonneg _) hKc
    have hterm2 : (1 / τ) * (|h x - hPrev x| + |s| * |φ x|) * |φ x| ≤
        (1 / τ) * (|h x - hPrev x| * Mφ + Mφ ^ 2) := by
      have hsub : (|h x - hPrev x| + |s| * |φ x|) * |φ x| ≤
          |h x - hPrev x| * Mφ + Mφ ^ 2 := by
        calc (|h x - hPrev x| + |s| * |φ x|) * |φ x|
            ≤ (|h x - hPrev x| + 1 * Mφ) * Mφ :=
              mul_le_mul
                (add_le_add_right (mul_le_mul hs1 hφx (abs_nonneg _) zero_le_one) _)
                hφx (abs_nonneg _) (by positivity)
          _ = |h x - hPrev x| * Mφ + Mφ ^ 2 := by ring
      have hmul := mul_le_mul_of_nonneg_left hsub (le_of_lt (one_div_pos.mpr hτ))
      linarith [show (1 / τ) * (|h x - hPrev x| + |s| * |φ x|) * |φ x| =
        (1 / τ) * ((|h x - hPrev x| + |s| * |φ x|) * |φ x|) by ring]
    dsimp only [bound]
    linarith
  have hderiv :=
    (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds (0 : ℝ) hε₀) hF_meas hF_int0 hF'_meas hF'_bound hbound_int hF_diff).2
  set r' : ℝ := min r (ε₀ / 2)
  have hr' : 0 < r' := lt_min hr (half_pos hε₀)
  have hloc : IsLocalMin
      (fun s ↦ ∫ x in (0 : ℝ)..ℓ, F s x) (0 : ℝ) := by
    rw [IsLocalMin, IsMinFilter]
    filter_upwards [Icc_mem_nhds (neg_lt_zero.mpr hr') hr'] with s hs
    have hs_abs : |s| ≤ r' := abs_le.mpr hs
    have hadm_s := hadm s (le_trans hs_abs (min_le_left r (ε₀ / 2)))
    have hs_ball : s ∈ Metric.ball (0 : ℝ) ε₀ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact lt_of_le_of_lt (le_trans hs_abs (min_le_right r (ε₀ / 2))) (half_lt_self hε₀)
    have h0eq : (fun x ↦ h x + (0 : ℝ) * φ x) = h := by ext x; ring
    simpa [discreteRegEnergy, F, h0eq] using
      hmin (fun x ↦ h x + s * φ x) hadm_s (hc_int_tube hs_ball)
  have hzero := hloc.hasDerivAt_eq_zero hderiv
  have hF0_eq : (∫ x in (0 : ℝ)..ℓ, F' 0 x) =
      ∫ x in (0 : ℝ)..ℓ, (c' x (h x) + (1 / τ) * (h x - hPrev x)) * φ x := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp [F']
  rwa [hF0_eq] at hzero

/-- Specialization of `first_variation_eq_zero_of_isMinimizer` directly to solutions of
`IsRegularizedGrowthMinimizer`. -/
theorem first_variation_eq_zero_of_isRegularizedGrowthMinimizer {ℓ τ m δ : ℝ}
    (hℓ : 0 ≤ ℓ) (hτ : 0 < τ) (hδ_pos : 0 < δ)
    {c c' : ℝ → ℝ → ℝ} {hPrev h φ : ℝ → ℝ}
    (hc_int0 : IntervalIntegrable (fun x ↦ c x (h x)) volume 0 ℓ)
    (hc_meas : ∀ s : ℝ, (∀ x ∈ Icc (0 : ℝ) ℓ, |s * φ x| ≤ δ) →
      AEStronglyMeasurable (fun x ↦ c x (h x + s * φ x)) (volume.restrict (uIoc 0 ℓ)))
    (hc'_meas : AEStronglyMeasurable (fun x ↦ c' x (h x) * φ x) (volume.restrict (uIoc 0 ℓ)))
    (hc_hasDeriv : ∀ x ∈ Icc (0 : ℝ) ℓ, ∀ y : ℝ, |y - h x| ≤ δ →
      HasDerivAt (fun z ↦ c x z) (c' x y) y)
    {Kc : ℝ} (hKc : 0 ≤ Kc)
    (hc'_bound : ∀ x ∈ Icc (0 : ℝ) ℓ, ∀ y : ℝ, |y - h x| ≤ δ → |c' x y| ≤ Kc)
    (hmin : IsRegularizedGrowthMinimizer ℓ τ m (fun u ↦ ∫ x in (0 : ℝ)..ℓ, c x (u x)) hPrev h)
    (hφ : IsInteriorVariation ℓ h hPrev φ) :
    (∫ x in (0 : ℝ)..ℓ, (c' x (h x) + (1 / τ) * (h x - hPrev x)) * φ x) = 0 := by
  refine first_variation_eq_zero_of_isMinimizer hℓ hτ hδ_pos hmin.1 hc_meas hc_int0 hc'_meas
    hc_hasDeriv hKc hc'_bound ?_ hφ
  intro hTilde hhTilde hc_tilde
  rw [discreteRegEnergy_eq_regularizedObjective hc_int0 hmin.1.2,
    discreteRegEnergy_eq_regularizedObjective hc_tilde hhTilde.2]
  exact hmin.2 hTilde hhTilde

/-- Concrete non-vacuity verification on a strict-growth constant-moment benchmark ($\ell = 20$,
$E = 10^5$, $M = 20$, $h_0 = 3/10$, $m_1 = 8 > 6 = h_0 \ell$, $\tau = 1/100$): the uniform accreted
profile $h_1 \equiv 2/5$ satisfies `IsRegularizedGrowthMinimizer` for the baseline compliance
density $c(x, y) = 12 M^2 / (E y^3)$, $\varphi(x) = x - 10$ is a non-zero interior admissible
variation, and `first_variation_eq_zero_of_isRegularizedGrowthMinimizer` applies directly. -/
theorem first_variation_constantMoment_nonvacuous :
    let ℓ : ℝ := 20
    let τ : ℝ := 1 / 100
    let m₁ : ℝ := 8
    let h₀ : ℝ → ℝ := fun _ ↦ 3 / 10
    let h₁ : ℝ → ℝ := fun _ ↦ 2 / 5
    let c : ℝ → ℝ → ℝ := fun _ y ↦ 12 * (20 : ℝ) ^ 2 / ((10 : ℝ) ^ 5 * y ^ 3)
    let c' : ℝ → ℝ → ℝ := fun _ y ↦ -36 * (20 : ℝ) ^ 2 / ((10 : ℝ) ^ 5 * y ^ 4)
    let φ : ℝ → ℝ := fun x ↦ x - 10
    beamMass ℓ h₀ < m₁ ∧
      φ 0 ≠ 0 ∧
      IsInteriorVariation ℓ h₁ h₀ φ ∧
      IsRegularizedGrowthMinimizer ℓ τ m₁ (fun u ↦ ∫ x in (0 : ℝ)..ℓ, c x (u x)) h₀ h₁ ∧
      (∫ x in (0 : ℝ)..ℓ, (c' x (h₁ x) + (1 / τ) * (h₁ x - h₀ x)) * φ x) = 0 := by
  dsimp only
  set ℓ : ℝ := 20
  set τ : ℝ := 1 / 100
  set m₁ : ℝ := 8
  set h₀ : ℝ → ℝ := fun _ ↦ 3 / 10
  set h₁ : ℝ → ℝ := fun _ ↦ 2 / 5
  set c : ℝ → ℝ → ℝ := fun _ y ↦ 12 * (20 : ℝ) ^ 2 / ((10 : ℝ) ^ 5 * y ^ 3)
  set c' : ℝ → ℝ → ℝ := fun _ y ↦ -36 * (20 : ℝ) ^ 2 / ((10 : ℝ) ^ 5 * y ^ 4)
  set φ : ℝ → ℝ := fun x ↦ x - 10
  have hℓ : (0 : ℝ) ≤ ℓ := by norm_num [ℓ]
  have hm_lt : beamMass ℓ h₀ < m₁ := by
    rw [beamMass_const]
    norm_num [ℓ, h₀, m₁]
  have hφ_zero : (∫ x in (0 : ℝ)..ℓ, φ x) = 0 := by
    have hderiv_q : ∀ x ∈ uIcc (0 : ℝ) 20,
        HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2 - 10 * s) (x - 10) x := by
      intro x _
      have hp := ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
      have hl : HasDerivAt (fun s : ℝ ↦ 10 * s) 10 x := by
        simpa using (hasDerivAt_id x).const_mul 10
      exact hp.sub hl
    rw [show (∫ x in (0 : ℝ)..ℓ, φ x) = ∫ x in (0 : ℝ)..20, (x - 10) from rfl,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_q
        ((continuous_id.sub continuous_const).intervalIntegrable 0 20)]
    norm_num
  have hφ_intVar : IsInteriorVariation ℓ h₁ h₀ φ := by
    refine ⟨⟨(continuous_id.sub continuous_const).continuousOn, hφ_zero, ?_⟩, 100, by norm_num, ?_⟩
    · intro x _ hbad
      norm_num [h₁, h₀] at hbad
    · intro x hx
      rw [abs_le]
      dsimp only [φ, h₁, h₀, ℓ] at hx ⊢
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hc_h₁_int : IntervalIntegrable (fun x ↦ c x (h₁ x)) volume 0 ℓ := by
    dsimp only [c, h₁]
    exact intervalIntegrable_const
  have hsq_h₁_int : IntervalIntegrable (fun x ↦ (h₁ x - h₀ x) ^ 2) volume 0 ℓ := by
    dsimp only [h₁, h₀]
    exact intervalIntegrable_const
  have hh₁_adm : h₁ ∈ RegularizedAdmissibleHeights ℓ h₀ m₁ := by
    refine ⟨⟨intervalIntegrable_const, ?_, fun _ _ ↦ by norm_num [h₀, h₁]⟩, hsq_h₁_int⟩
    rw [beamMass_const]
    norm_num [ℓ, h₁, m₁]
  have hmin : IsRegularizedGrowthMinimizer ℓ τ m₁ (fun u ↦ ∫ x in (0 : ℝ)..ℓ, c x (u x)) h₀ h₁ := by
    refine ⟨hh₁_adm, fun u hu ↦ ?_⟩
    have hcu_int : IntervalIntegrable (fun x ↦ c x (u x)) volume 0 ℓ := by
      let g : ℝ → ℝ := fun z ↦ 12 * (20 : ℝ) ^ 2 / ((10 : ℝ) ^ 5 * (max z (3 / 10)) ^ 3)
      have hg_cont : Continuous g := by
        refine continuous_const.div
          (continuous_const.mul ((continuous_id.max continuous_const).pow 3)) fun z ↦ ?_
        have hpos : (0 : ℝ) < max z (3 / 10) :=
          lt_of_lt_of_le (by norm_num) (le_max_right z (3 / 10))
        positivity
      have hm_cu : AEStronglyMeasurable (fun x ↦ c x (u x)) (volume.restrict (Ioc 0 ℓ)) := by
        refine (hg_cont.comp_aestronglyMeasurable hu.1.1.aestronglyMeasurable).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        have hux : 3 / 10 ≤ u x := hu.1.2.2 x (Ioc_subset_Icc_self hx)
        simp [g, c, max_eq_left hux]
      refine ⟨(intervalIntegrable_const (c := (2 : ℝ)) (a := 0) (b := ℓ)).1.mono' hm_cu ?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        have hux : 3 / 10 ≤ u x := hu.1.2.2 x (Ioc_subset_Icc_self hx)
        have hpow : (3 / 10 : ℝ) ^ 3 ≤ u x ^ 3 := pow_le_pow_left₀ (by norm_num) hux 3
        rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp only [c]; positivity)]
        have hle : c x (u x) ≤ 12 * (20 : ℝ) ^ 2 / ((10 : ℝ) ^ 5 * (3 / 10 : ℝ) ^ 3) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num)
            (mul_le_mul_of_nonneg_left hpow (by norm_num))
        linarith [show 12 * (20 : ℝ) ^ 2 / ((10 : ℝ) ^ 5 * (3 / 10 : ℝ) ^ 3) ≤ 2 by norm_num]
      · rw [Ioc_eq_empty (not_lt.mpr hℓ)]
        exact integrableOn_empty
    have hu_diff_zero : (∫ x in (0 : ℝ)..ℓ, (u x - 2 / 5)) = 0 := by
      rw [intervalIntegral.integral_sub hu.1.1 intervalIntegrable_const,
        ← beamMass_def, hu.1.2.1]
      simp [ℓ, m₁]
      norm_num
    have hc_le : (∫ x in (0 : ℝ)..ℓ, c x (h₁ x)) ≤ ∫ x in (0 : ℝ)..ℓ, c x (u x) := by
      set α : ℝ := -36 * (20 : ℝ) ^ 2 / ((10 : ℝ) ^ 5 * (2 / 5 : ℝ) ^ 4)
      have hlin_int : IntervalIntegrable (fun x ↦ c x (h₁ x) + α * (u x - 2 / 5)) volume 0 ℓ :=
        hc_h₁_int.add ((hu.1.1.sub intervalIntegrable_const).const_mul α)
      have hpt : ∀ x ∈ Icc (0 : ℝ) ℓ, c x (h₁ x) + α * (u x - 2 / 5) ≤ c x (u x) := by
        intro x hx
        have hux : 0 < u x := lt_of_lt_of_le (by norm_num) (hu.1.2.2 x hx)
        have hdiff : c x (u x) - (c x (h₁ x) + α * (u x - 2 / 5)) =
            12 * (20 : ℝ) ^ 2 * (u x - 2 / 5) ^ 2 *
              (3 * u x ^ 2 + 2 * (2 / 5) * u x + (2 / 5) ^ 2) /
              ((10 : ℝ) ^ 5 * (2 / 5 : ℝ) ^ 4 * u x ^ 3) := by
          dsimp only [c, h₁, α]
          field_simp [hux.ne']
          ring
        linarith [show 0 ≤ 12 * (20 : ℝ) ^ 2 * (u x - 2 / 5) ^ 2 *
          (3 * u x ^ 2 + 2 * (2 / 5) * u x + (2 / 5) ^ 2) /
          ((10 : ℝ) ^ 5 * (2 / 5 : ℝ) ^ 4 * u x ^ 3) by positivity]
      have hint_le := intervalIntegral.integral_mono_on hℓ hlin_int hcu_int hpt
      rw [intervalIntegral.integral_add hc_h₁_int
          ((hu.1.1.sub intervalIntegrable_const).const_mul α),
        intervalIntegral.integral_const_mul, hu_diff_zero, mul_zero, add_zero] at hint_le
      exact hint_le
    have hq_le : (∫ x in (0 : ℝ)..ℓ, (h₁ x - h₀ x) ^ 2) ≤
        ∫ x in (0 : ℝ)..ℓ, (u x - h₀ x) ^ 2 := by
      have hlin_int : IntervalIntegrable
          (fun x ↦ (h₁ x - h₀ x) ^ 2 + (1 / 5 : ℝ) * (u x - 2 / 5)) volume 0 ℓ :=
        hsq_h₁_int.add ((hu.1.1.sub intervalIntegrable_const).const_mul (1 / 5))
      have hpt : ∀ x ∈ Icc (0 : ℝ) ℓ,
          (h₁ x - h₀ x) ^ 2 + (1 / 5 : ℝ) * (u x - 2 / 5) ≤ (u x - h₀ x) ^ 2 := by
        intro x _
        have hdiff : (u x - h₀ x) ^ 2 - ((h₁ x - h₀ x) ^ 2 + (1 / 5 : ℝ) * (u x - 2 / 5)) =
            (u x - 2 / 5) ^ 2 := by
          dsimp only [h₁, h₀]
          ring
        linarith [sq_nonneg (u x - 2 / 5)]
      have hint_le := intervalIntegral.integral_mono_on hℓ hlin_int hu.2 hpt
      rw [intervalIntegral.integral_add hsq_h₁_int
          ((hu.1.1.sub intervalIntegrable_const).const_mul (1 / 5)),
        intervalIntegral.integral_const_mul, hu_diff_zero, mul_zero, add_zero] at hint_le
      exact hint_le
    rw [regularizedObjective_def, regularizedObjective_def]
    exact add_le_add hc_le (mul_le_mul_of_nonneg_left hq_le (by norm_num [τ]))
  refine ⟨hm_lt, by norm_num [φ], hφ_intVar, hmin, ?_⟩
  suffices hfv : (∫ x in (0 : ℝ)..ℓ, (c' x (h₁ x) + (1 / τ) * (h₁ x - h₀ x)) * φ x) = 0 by
    simpa only [c', h₁, h₀, φ, ℓ] using hfv
  refine first_variation_eq_zero_of_isRegularizedGrowthMinimizer (c' := c') (δ := 1 / 5)
    (Kc := 100) hℓ (by norm_num [τ]) (by norm_num) hc_h₁_int ?_ ?_ ?_ (by norm_num) ?_
    hmin hφ_intVar
  · intro s hs
    have hcont : ContinuousOn (fun x ↦ c x (h₁ x + s * φ x)) (Icc 0 ℓ) := by
      refine continuousOn_const.div
        (continuousOn_const.mul ((continuousOn_const.add
          (continuousOn_const.mul (continuous_id.sub continuous_const).continuousOn)).pow 3))
        fun x hx ↦ ?_
      have hy : 1 / 5 ≤ h₁ x + s * φ x := by
        linarith [(abs_le.mp (hs x hx)).1, show h₁ x = 2 / 5 from rfl]
      positivity
    rw [uIoc_of_le hℓ]
    exact (hcont.intervalIntegrable_of_Icc hℓ).1.aestronglyMeasurable
  · rw [uIoc_of_le hℓ]
    have hcont' : ContinuousOn (fun x ↦ c' x (h₁ x) * φ x) (Icc 0 ℓ) := by
      dsimp only [c', h₁, φ]
      exact continuousOn_const.mul (continuousOn_id.sub continuousOn_const)
    exact (hcont'.intervalIntegrable_of_Icc (μ := volume) hℓ).1.aestronglyMeasurable
  · intro x _ y hy
    have hy_pos : 0 < y := by linarith [(abs_le.mp hy).1, show h₁ x = 2 / 5 from rfl]
    refine (((hasDerivAt_pow 3 y).inv (by positivity)).const_mul
      (12 * (20 : ℝ) ^ 2 / (10 : ℝ) ^ 5) |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ ?_)).congr_deriv ?_
    · simp only [c, Pi.inv_apply]
      ring
    · dsimp only [c']
      push_cast
      field_simp [hy_pos.ne']
      ring
  · intro x _ y hy
    have hy_ge : 1 / 5 ≤ y := by linarith [(abs_le.mp hy).1, show h₁ x = 2 / 5 from rfl]
    have hpow : (1 / 5 : ℝ) ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ (by norm_num) hy_ge 4
    dsimp only [c']
    have hneg : -36 * (20 : ℝ) ^ 2 / ((10 : ℝ) ^ 5 * y ^ 4) =
        -(36 * (20 : ℝ) ^ 2 / ((10 : ℝ) ^ 5 * y ^ 4)) := by ring
    rw [hneg, abs_neg, abs_of_pos (by positivity)]
    have hle : 36 * (20 : ℝ) ^ 2 / ((10 : ℝ) ^ 5 * y ^ 4) ≤
        36 * (20 : ℝ) ^ 2 / ((10 : ℝ) ^ 5 * (1 / 5 : ℝ) ^ 4) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (mul_le_mul_of_nonneg_left hpow (by norm_num))
    linarith [show 36 * (20 : ℝ) ^ 2 / ((10 : ℝ) ^ 5 * (1 / 5 : ℝ) ^ 4) ≤ 100 by norm_num]

end Papers.arxiv_2605_13602

end
