module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanwen Zhang, "Fast Evaluation of the
   Azimuthal Fourier Modes of the 3D Helmholtz Green's Function and Their Derivatives",
   arXiv:2605.09952, https://arxiv.org/abs/2605.09952, DOI:
   https://doi.org/10.1016/j.jcp.2026.115464. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse
public import Papers.arxiv_2605_09952.ContourGeometry
public import Papers.arxiv_2605_09952.Recurrences
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.Laurent.Expansion
import TauCeti.Analysis.Complex.PowerSeries.FourierCoeff

/-!
# Azimuthal Decoupling, Recurrence Propagation, Jet Assembly, and Mode Decay

This module formalizes azimuthal convolution decoupling, upward and downward two-step recurrence
propagation, cylindrical first- and second-derivative jet assembly, diagonal-dominance inverse
bounds, and Bernstein–Laurent geometric mode decay for *Fast Evaluation of the Azimuthal Fourier
Modes of the 3D Helmholtz Green's Function and Their Derivatives* (`arXiv:2605.09952`) under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_09952.azimuthalConvolution_mode_eq`,
  `Papers.arxiv_2605_09952.azimuthalSurfaceBIE_mode_eq`
* `Papers.arxiv_2605_09952.upwardTwoTerm`, `Papers.arxiv_2605_09952.upwardCombined`,
  `Papers.arxiv_2605_09952.recoverLocal`
* `Papers.arxiv_2605_09952.downwardTwoTerm`, `Papers.arxiv_2605_09952.downwardCombined`,
  `Papers.arxiv_2605_09952.downwardTwoTerm_zero_seed_sub_eq`,
  `Papers.arxiv_2605_09952.downwardTwoTerm_zero_seed_sub_norm_le`,
  `Papers.arxiv_2605_09952.downwardCombined_zero_seed_sub_eq`,
  `Papers.arxiv_2605_09952.downwardCombined_zero_seed_sub_norm_le`
* `Papers.arxiv_2605_09952.CylindricalDerivJet`,
  `Papers.arxiv_2605_09952.assembleCylindricalJet`,
  `Papers.arxiv_2605_09952.exactCylindricalJet`,
  `Papers.arxiv_2605_09952.assembleCylindricalJet_eq_exactCylindricalJet`
* `Papers.arxiv_2605_09952.norm_inv_mulVec_le_of_strictDiagDominant`,
  `Papers.arxiv_2605_09952.strictDiagDominant_margin_pentaMatrix`
* `Papers.arxiv_2605_09952.exists_geometric_decay_modalGreenDimless`,
  `Papers.arxiv_2605_09952.exists_geometric_decay_modalGreen`

## Source correspondence

`main1.tex`:
* Section 1:
  `Papers.arxiv_2605_09952.azimuthalConvolution_mode_eq`,
  `Papers.arxiv_2605_09952.azimuthalSurfaceBIE_mode_eq`.
* Section 3.2.2 and Section 6.2:
  `Papers.arxiv_2605_09952.upwardTwoTerm`, `Papers.arxiv_2605_09952.upwardCombined`,
  `Papers.arxiv_2605_09952.recoverLocal`, `Papers.arxiv_2605_09952.CylindricalDerivJet`,
  `Papers.arxiv_2605_09952.assembleCylindricalJet_eq_exactCylindricalJet`.
* Section 5 and Section 6.3:
  `Papers.arxiv_2605_09952.downwardTwoTerm`, `Papers.arxiv_2605_09952.downwardCombined`,
  `Papers.arxiv_2605_09952.norm_inv_mulVec_le_of_strictDiagDominant`,
  `Papers.arxiv_2605_09952.strictDiagDominant_margin_pentaMatrix`,
  `Papers.arxiv_2605_09952.exists_geometric_decay_modalGreenDimless`,
  `Papers.arxiv_2605_09952.exists_geometric_decay_modalGreen`.

## Formalization Notes

None.
-/

public section
open Complex MeasureTheory Filter Set
open scoped Topology Real Matrix

namespace Papers.arxiv_2605_09952

/-! ### Part 1: Section 1 azimuthal Fourier convolution decoupling -/

private lemma periodic_mul_fourierMode {K : ℝ → ℂ} (hK : Function.Periodic K (2 * Real.pi))
    (m : ℤ) : Function.Periodic (fun θ ↦ K θ * cexp (-I * (m : ℂ) * (θ : ℂ))) (2 * Real.pi) := by
  intro θ; dsimp only
  have hsplit : -I * (m : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) =
      -I * (m : ℂ) * (θ : ℂ) + ((-m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * I) := by push_cast; ring
  rw [hK θ, hsplit, exp_add, exp_int_mul_two_pi_mul_I, mul_one]

/-- **Azimuthal Fourier convolution decoupling**: for continuous $2\pi$-periodic `K` and continuous
`σ`, the $m$-th Fourier mode of their azimuthal convolution equals $2\pi$ times the product of their
$m$-th Fourier modes. -/
theorem azimuthalConvolution_mode_eq {K σ : ℝ → ℂ} (hK_cont : Continuous K)
    (hσ_cont : Continuous σ) (hK_per : Function.Periodic K (2 * Real.pi)) (m : ℤ) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ φ in (-Real.pi)..Real.pi,
        (∫ φ' in (-Real.pi)..Real.pi, K (φ - φ') * σ φ') * cexp (-I * (m : ℂ) * (φ : ℂ)) =
      (2 * Real.pi : ℂ) *
        (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
          K θ * cexp (-I * (m : ℂ) * (θ : ℂ))) *
        (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ φ' in (-Real.pi)..Real.pi,
          σ φ' * cexp (-I * (m : ℂ) * (φ' : ℂ))) := by
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let F : ℝ → ℝ → ℂ := fun φ φ' ↦ K (φ - φ') * σ φ' * cexp (-I * (m : ℂ) * (φ : ℂ))
  have hF_cont : Continuous (Function.uncurry F) :=
    (((hK_cont.comp (continuous_fst.sub continuous_snd)).mul (hσ_cont.comp continuous_snd)).mul
      (continuous_const.mul (continuous_ofReal.comp continuous_fst)).cexp)
  let μ : Measure ℝ := volume.restrict (Ioc (-Real.pi) Real.pi)
  have hF_int : Integrable (Function.uncurry F) (μ.prod μ) := by
    rw [Measure.prod_restrict]
    exact (hF_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hswap : (∫ φ in (-Real.pi)..Real.pi, ∫ φ' in (-Real.pi)..Real.pi, F φ φ') =
      ∫ φ' in (-Real.pi)..Real.pi, ∫ φ in (-Real.pi)..Real.pi, F φ φ' := by
    simp only [intervalIntegral.integral_of_le hle]; exact integral_integral_swap hF_int
  have hpull_in : (∫ φ in (-Real.pi)..Real.pi,
        (∫ φ' in (-Real.pi)..Real.pi, K (φ - φ') * σ φ') * cexp (-I * (m : ℂ) * (φ : ℂ))) =
      ∫ φ in (-Real.pi)..Real.pi, ∫ φ' in (-Real.pi)..Real.pi, F φ φ' :=
    intervalIntegral.integral_congr fun _ _ ↦ (intervalIntegral.integral_mul_const _ _).symm
  let g : ℝ → ℂ := fun θ ↦ K θ * cexp (-I * (m : ℂ) * (θ : ℂ))
  have hg_per : Function.Periodic g (2 * Real.pi) := periodic_mul_fourierMode hK_per m
  have hinner : ∀ φ' : ℝ, (∫ φ in (-Real.pi)..Real.pi, F φ φ') =
      (∫ θ in (-Real.pi)..Real.pi, g θ) * (σ φ' * cexp (-I * (m : ℂ) * (φ' : ℂ))) := fun φ' ↦ by
    have hfac : ∀ φ, F φ φ' = g (φ - φ') * (σ φ' * cexp (-I * (m : ℂ) * (φ' : ℂ))) := fun φ ↦ by
      have hexp : cexp (-I * (m : ℂ) * (φ : ℂ)) =
          cexp (-I * (m : ℂ) * ((φ - φ' : ℝ) : ℂ)) * cexp (-I * (m : ℂ) * (φ' : ℂ)) := by
        rw [← exp_add]; congr 1; push_cast; ring
      dsimp only [F, g]; rw [hexp]; ring
    simp_rw [hfac, intervalIntegral.integral_mul_const]; congr 1
    rw [intervalIntegral.integral_comp_sub_right g φ',
      show Real.pi - φ' = (-Real.pi - φ') + 2 * Real.pi by ring,
      hg_per.intervalIntegral_add_eq (-Real.pi - φ') (-Real.pi),
      show -Real.pi + 2 * Real.pi = Real.pi by ring]
  rw [hpull_in, hswap, intervalIntegral.integral_congr fun φ' _ ↦ hinner φ',
    intervalIntegral.integral_const_mul]
  have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  dsimp only [g]; push_cast at h2pi ⊢; field_simp [h2pi]

/-- **Modal decoupling of an axisymmetric boundary integral equation**: if a continuous surface
density `σ`, rotationally invariant kernel `K`, and right-hand side `f` satisfy
$\sigma_0(\varphi) + \int_a^b \left(\int_{-\pi}^{\pi} K(s', \varphi - \varphi')
\sigma(s', \varphi')\,\mathrm{d}\varphi'\right) r'(s')\,\mathrm{d}s' = f(\varphi)$ for all
$\varphi \in \mathbb{R}$ (with $a \le b$), then their $m$-th azimuthal Fourier modes satisfy the
one-dimensional integral equation
$\sigma_{0,m} + 2\pi \int_a^b K_m(s')\,\sigma_m(s')\,r'(s')\,\mathrm{d}s' = f_m$. -/
theorem azimuthalSurfaceBIE_mode_eq {a b : ℝ} (hab : a ≤ b) {K σ : ℝ → ℝ → ℂ} {r' : ℝ → ℝ}
    {σ₀ f : ℝ → ℂ} (hK_cont : Continuous (Function.uncurry K))
    (hσ_cont : Continuous (Function.uncurry σ)) (hr'_cont : Continuous r')
    (hσ₀_cont : Continuous σ₀) (hK_per : ∀ s', Function.Periodic (K s') (2 * Real.pi))
    (hbie : ∀ φ : ℝ,
      σ₀ φ + ∫ s' in a..b,
        (∫ φ' in (-Real.pi)..Real.pi, K s' (φ - φ') * σ s' φ') * (r' s' : ℂ) = f φ)
    (m : ℤ) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ φ in (-Real.pi)..Real.pi, σ₀ φ * cexp (-I * (m : ℂ) * (φ : ℂ))) +
      (2 * Real.pi : ℂ) * ∫ s' in a..b,
        (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ θ in (-Real.pi)..Real.pi, K s' θ * cexp (-I * (m : ℂ) * (θ : ℂ))) *
        (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ φ' in (-Real.pi)..Real.pi, σ s' φ' * cexp (-I * (m : ℂ) * (φ' : ℂ))) *
        (r' s' : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ φ in (-Real.pi)..Real.pi, f φ * cexp (-I * (m : ℂ) * (φ : ℂ)) := by
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let e : ℝ → ℂ := fun φ ↦ cexp (-I * (m : ℂ) * (φ : ℂ))
  have he_cont : Continuous e := (continuous_const.mul continuous_ofReal).cexp
  let C : ℝ × ℝ → ℂ := fun p ↦ ∫ φ' in (-Real.pi)..Real.pi, K p.2 (p.1 - φ') * σ p.2 φ'
  have hC_cont : Continuous C :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((hK_cont.comp ((continuous_snd.comp continuous_fst).prodMk
        ((continuous_fst.comp continuous_fst).sub continuous_snd))).mul
        (hσ_cont.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
      (-Real.pi) Real.pi
  let G : ℝ → ℝ → ℂ := fun φ s' ↦ (C (φ, s') * (r' s' : ℂ)) * e φ
  have hG_cont : Continuous (Function.uncurry G) :=
    (hC_cont.mul (continuous_ofReal.comp (hr'_cont.comp continuous_snd))).mul
      (he_cont.comp continuous_fst)
  let μ₁ : Measure ℝ := volume.restrict (Ioc (-Real.pi) Real.pi)
  let μ₂ : Measure ℝ := volume.restrict (Ioc a b)
  have hG_int : Integrable (Function.uncurry G) (μ₁.prod μ₂) := by
    rw [Measure.prod_restrict]
    exact (hG_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hswap : (∫ φ in (-Real.pi)..Real.pi, ∫ s' in a..b, G φ s') =
      ∫ s' in a..b, ∫ φ in (-Real.pi)..Real.pi, G φ s' := by
    simp only [intervalIntegral.integral_of_le hpi_le, intervalIntegral.integral_of_le hab]
    exact integral_integral_swap hG_int
  have hint_cont : Continuous fun φ : ℝ ↦ ∫ s' in a..b, C (φ, s') * (r' s' : ℂ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (hC_cont.mul (continuous_ofReal.comp (hr'_cont.comp continuous_snd))) a b
  have hf_eq : (∫ φ in (-Real.pi)..Real.pi, f φ * e φ) =
      (∫ φ in (-Real.pi)..Real.pi, σ₀ φ * e φ) +
        ∫ φ in (-Real.pi)..Real.pi, (∫ s' in a..b, C (φ, s') * (r' s' : ℂ)) * e φ := by
    have hcongr : ∀ φ : ℝ, f φ * e φ =
        σ₀ φ * e φ + (∫ s' in a..b, C (φ, s') * (r' s' : ℂ)) * e φ := fun φ ↦ by
      rw [← hbie φ, add_mul]
    simp_rw [hcongr]
    exact intervalIntegral.integral_add ((hσ₀_cont.mul he_cont).intervalIntegrable _ _)
      ((hint_cont.mul he_cont).intervalIntegrable _ _)
  have hpull : (∫ φ in (-Real.pi)..Real.pi, (∫ s' in a..b, C (φ, s') * (r' s' : ℂ)) * e φ) =
      ∫ φ in (-Real.pi)..Real.pi, ∫ s' in a..b, G φ s' :=
    intervalIntegral.integral_congr fun _ _ ↦ (intervalIntegral.integral_mul_const _ _).symm
  have hslice : ∀ s' : ℝ,
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ φ in (-Real.pi)..Real.pi, G φ s') =
        (2 * Real.pi : ℂ) *
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ θ in (-Real.pi)..Real.pi, K s' θ * cexp (-I * (m : ℂ) * (θ : ℂ))) *
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ φ' in (-Real.pi)..Real.pi, σ s' φ' * cexp (-I * (m : ℂ) * (φ' : ℂ))) *
          (r' s' : ℂ) := fun s' ↦ by
    have hrew : (∫ φ in (-Real.pi)..Real.pi, G φ s') =
        (∫ φ in (-Real.pi)..Real.pi, C (φ, s') * e φ) * (r' s' : ℂ) := by
      rw [← intervalIntegral.integral_mul_const]
      exact intervalIntegral.integral_congr fun φ _ ↦ by dsimp only [G]; ring
    have hK_s : Continuous (K s') := hK_cont.comp (continuous_const.prodMk continuous_id)
    have hσ_s : Continuous (σ s') := hσ_cont.comp (continuous_const.prodMk continuous_id)
    rw [hrew, ← mul_assoc]
    dsimp only [C, e]
    rw [azimuthalConvolution_mode_eq hK_s hσ_s (hK_per s') m]
  rw [hf_eq, mul_add, hpull, hswap]
  congr 1
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s' _ ↦ ?_
  rw [hslice s']
  ring

/-! ### Part 2.1–2.2: Upward recurrence operators, local recovery, and exactness -/

private noncomputable def upwardStep2 (step : ℕ → ℂ) (u0 u1 : ℂ) : ℕ → ℂ
  | 0 => u0 | 1 => u1 | m + 2 => upwardStep2 step u0 u1 m + step (m + 1)
private noncomputable def combStep (b : ℝ) (src : ℕ → ℂ) (n : ℕ) : ℂ :=
  (b : ℂ)⁻¹ * (-(((n + 1 : ℕ) : ℝ) : ℂ) * src (n + 1) +
    ((2 * (n : ℝ) : ℝ) : ℂ) * src n - (((n - 1 : ℕ) : ℝ) : ℂ) * src (n - 1))
private lemma upwardStep2_congr {step₁ step₂ : ℕ → ℂ} (u0 u1 : ℂ) (m : ℕ)
    (hstep : ∀ k : ℕ, 1 ≤ k → k < m → step₁ k = step₂ k) :
    upwardStep2 step₁ u0 u1 m = upwardStep2 step₂ u0 u1 m := by
  induction m using Nat.strong_induction_on with | ind m ih =>
  match m with
  | 0 | 1 => rfl
  | n + 2 =>
    exact congrArg₂ (· + ·) (ih n (by omega) fun k hk1 hkn ↦ hstep k hk1 (by omega))
      (hstep (n + 1) (by omega) (by omega))
private lemma upwardStep2_eq_of_recur (step u : ℕ → ℂ)
    (hrec : ∀ n : ℕ, 1 ≤ n → u (n + 1) - u (n - 1) = step n) (m : ℕ) :
    upwardStep2 step (u 0) (u 1) m = u m := by
  induction m using Nat.strong_induction_on with | ind m ih =>
  match m with
  | 0 | 1 => rfl
  | n + 2 =>
    dsimp only [upwardStep2]; rw [ih n (by omega)]
    have hstep := hrec (n + 1) (by omega); simp only [Nat.add_sub_cancel] at hstep
    linear_combination -hstep

/-- Upward two-term recurrence operator solving
$d_{m+2} = d_m + \frac{2(m+1)}{b}\,\mathrm{src}_{m+1}$ from seeds $(d_0, d_1)$. -/
noncomputable def upwardTwoTerm (b : ℝ) (src : ℕ → ℂ) (d0 d1 : ℂ) : ℕ → ℂ :=
  upwardStep2 (fun n ↦ ((2 * (n : ℝ) / b : ℝ) : ℂ) * src n) d0 d1
/-- Upward combined recurrence operator solving
$s_{m+2} = s_m + \frac{1}{b}\bigl(-(m+2)\,\mathrm{src}_{m+2} + 2(m+1)\,\mathrm{src}_{m+1}
- m\,\mathrm{src}_m\bigr)$ from seeds $(s_0, s_1)$. -/
noncomputable def upwardCombined (b : ℝ) (src : ℕ → ℂ) (s0 s1 : ℂ) : ℕ → ℂ :=
  upwardStep2 (combStep b src) s0 s1
/-- Pointwise local recovery operator returning `-d 1` at `m = 0` and
`-(1 / 2) * (d (m + 1) + d (m - 1))` for `m ≥ 1`. -/
noncomputable def recoverLocal (d : ℕ → ℂ) (m : ℕ) : ℂ :=
  if m = 0 then -d 1 else -(1 / 2 : ℂ) * (d (m + 1) + d (m - 1))

section UpwardAPI
variable (b : ℝ) (src : ℕ → ℂ) (d0 d1 s0 s1 : ℂ)
theorem upwardTwoTerm_def (m : ℕ) : upwardTwoTerm b src d0 d1 m = match m with
    | 0 => d0 | 1 => d1 | n + 2 => upwardTwoTerm b src d0 d1 n +
        ((2 * ((n + 1 : ℕ) : ℝ) / b : ℝ) : ℂ) * src (n + 1) := by
  cases m with | zero => rfl | succ n => cases n <;> rfl
@[simp, grind =] theorem upwardTwoTerm_zero : upwardTwoTerm b src d0 d1 0 = d0 := by rfl
@[simp, grind =] theorem upwardTwoTerm_one : upwardTwoTerm b src d0 d1 1 = d1 := by rfl
@[simp, grind =] theorem upwardTwoTerm_add_two (m : ℕ) : upwardTwoTerm b src d0 d1 (m + 2) =
    upwardTwoTerm b src d0 d1 m + ((2 * ((m + 1 : ℕ) : ℝ) / b : ℝ) : ℂ) * src (m + 1) := by rfl
theorem upwardTwoTerm_add_one_sub_sub_one {m : ℕ} (hm : 1 ≤ m) :
    upwardTwoTerm b src d0 d1 (m + 1) - upwardTwoTerm b src d0 d1 (m - 1) =
      ((2 * (m : ℝ) / b : ℝ) : ℂ) * src m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [Nat.add_sub_cancel, upwardTwoTerm_add_two, add_sub_cancel_left]
theorem upwardCombined_def (m : ℕ) : upwardCombined b src s0 s1 m = match m with
    | 0 => s0 | 1 => s1 | n + 2 => upwardCombined b src s0 s1 n + (b : ℂ)⁻¹ *
        (-(((n + 2 : ℕ) : ℝ) : ℂ) * src (n + 2) +
          ((2 * ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * src (n + 1) - ((n : ℝ) : ℂ) * src n) := by
  cases m with | zero => rfl | succ n => cases n <;> rfl
@[simp, grind =] theorem upwardCombined_zero : upwardCombined b src s0 s1 0 = s0 := by rfl
@[simp, grind =] theorem upwardCombined_one : upwardCombined b src s0 s1 1 = s1 := by rfl
@[simp, grind =] theorem upwardCombined_add_two (m : ℕ) :
    upwardCombined b src s0 s1 (m + 2) = upwardCombined b src s0 s1 m + (b : ℂ)⁻¹ *
      (-(((m + 2 : ℕ) : ℝ) : ℂ) * src (m + 2) +
        ((2 * ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) * src (m + 1) - ((m : ℝ) : ℂ) * src m) := by rfl
end UpwardAPI

/-- Source-index locality of `upwardTwoTerm`: mode `m` depends only on `src k` for `1 ≤ k < m`. -/
theorem upwardTwoTerm_congr (b : ℝ) {src₁ src₂ : ℕ → ℂ} (d0 d1 : ℂ) (m : ℕ)
    (hsrc : ∀ k : ℕ, 1 ≤ k → k < m → src₁ k = src₂ k) :
    upwardTwoTerm b src₁ d0 d1 m = upwardTwoTerm b src₂ d0 d1 m :=
  upwardStep2_congr d0 d1 m fun k hk1 hkm ↦ by rw [hsrc k hk1 hkm]
/-- Any sequence `d` satisfying the upward two-term step identity is recovered by
`upwardTwoTerm`. -/
theorem upwardTwoTerm_eq_of_recur (b : ℝ) (src d : ℕ → ℂ) (m : ℕ)
    (hrec : ∀ n : ℕ, 1 ≤ n → d (n + 1) - d (n - 1) = ((2 * (n : ℝ) / b : ℝ) : ℂ) * src n) :
    upwardTwoTerm b src (d 0) (d 1) m = d m := upwardStep2_eq_of_recur _ d hrec m
/-- Source-index locality of `upwardCombined`: mode `m` depends only on `src k` for `k ≤ m`. -/
theorem upwardCombined_congr (b : ℝ) {src₁ src₂ : ℕ → ℂ} (s0 s1 : ℂ) (m : ℕ)
    (hsrc : ∀ k : ℕ, k ≤ m → src₁ k = src₂ k) :
    upwardCombined b src₁ s0 s1 m = upwardCombined b src₂ s0 s1 m :=
  upwardStep2_congr s0 s1 m fun k _ hkm ↦ by
    dsimp only [combStep]; rw [hsrc (k + 1) (by omega), hsrc k (by omega), hsrc (k - 1) (by omega)]
/-- Any sequence `s` satisfying the upward three-point combined step identity is recovered by
`upwardCombined`. -/
theorem upwardCombined_eq_of_recur (b : ℝ) (src s : ℕ → ℂ) (m : ℕ)
    (hrec : ∀ n : ℕ, 1 ≤ n → s (n + 1) = s (n - 1) + (b : ℂ)⁻¹ *
      (-(((n + 1 : ℕ) : ℝ) : ℂ) * src (n + 1) + ((2 * (n : ℝ) : ℝ) : ℂ) * src n -
        (((n - 1 : ℕ) : ℝ) : ℂ) * src (n - 1))) :
    upwardCombined b src (s 0) (s 1) m = s m :=
  upwardStep2_eq_of_recur _ s (fun n hn ↦ by dsimp only [combStep]; rw [hrec n hn]; ring) m
theorem recoverLocal_def (d : ℕ → ℂ) (m : ℕ) :
    recoverLocal d m = if m = 0 then -d 1 else -(1 / 2 : ℂ) * (d (m + 1) + d (m - 1)) := by rfl
@[simp, grind =] theorem recoverLocal_zero (d : ℕ → ℂ) : recoverLocal d 0 = -d 1 := by
  simp [recoverLocal_def]
@[simp, grind =] theorem recoverLocal_succ (d : ℕ → ℂ) (m : ℕ) :
    recoverLocal d (m + 1) = -(1 / 2 : ℂ) * (d (m + 2) + d m) := by simp [recoverLocal_def]
/-- Explicit formula for `recoverLocal` at positive mode indices `1 ≤ m`. -/
theorem recoverLocal_of_one_le (d : ℕ → ℂ) {m : ℕ} (hm : 1 ≤ m) :
    recoverLocal d m = -(1 / 2 : ℂ) * (d (m + 1) + d (m - 1)) := by
  rw [recoverLocal_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
/-- Congruence for `recoverLocal` depending only on `d k` for `k ≤ m + 1`. -/
theorem recoverLocal_congr {d₁ d₂ : ℕ → ℂ} (m : ℕ) (hd : ∀ k : ℕ, k ≤ m + 1 → d₁ k = d₂ k) :
    recoverLocal d₁ m = recoverLocal d₂ m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [hd 1 (by omega)]
  · rw [recoverLocal_of_one_le d₁ (by omega), recoverLocal_of_one_le d₂ (by omega),
      hd (m + 1) (by omega), hd (m - 1) (by omega)]

section UpwardExact
variable (k : ℝ) {a b : ℝ} (hab : |b| < a) (hb : b ≠ 0) (m : ℕ)
include hab hb
/-- Upward two-term propagation from `modalGreenAB` recovers `modalGreenABDa`. -/
theorem upwardTwoTerm_modalGreenAB_eq_da : upwardTwoTerm b (modalGreenAB k · a b)
    (modalGreenABDa k 0 a b) (modalGreenABDa k 1 a b) m = modalGreenABDa k m a b :=
  upwardTwoTerm_eq_of_recur b _ (modalGreenABDa k · a b) m
    fun _ hn ↦ modalGreenABDa_add_one_sub_sub_one k hn hab hb
/-- Upward two-term propagation from `modalGreenABDa` recovers `modalGreenABD2a`. -/
theorem upwardTwoTerm_modalGreenABDa_eq_d2a : upwardTwoTerm b (modalGreenABDa k · a b)
    (modalGreenABD2a k 0 a b) (modalGreenABD2a k 1 a b) m = modalGreenABD2a k m a b :=
  upwardTwoTerm_eq_of_recur b _ (modalGreenABD2a k · a b) m
    fun _ hn ↦ modalGreenABD2a_add_one_sub_sub_one k hn hab hb
/-- Upward combined propagation from `modalGreenAB` recovers `modalGreenABDaAddDb`. -/
theorem upwardCombined_modalGreenAB_eq_daAddDb : upwardCombined b (modalGreenAB k · a b)
    (modalGreenABDaAddDb k 0 a b) (modalGreenABDaAddDb k 1 a b) m = modalGreenABDaAddDb k m a b :=
  upwardCombined_eq_of_recur b _ (modalGreenABDaAddDb k · a b) m
    fun _ hn ↦ modalGreenABDaAddDb_add_one k hn hab hb
/-- Upward combined propagation from `modalGreenABDa` recovers `modalGreenABD2aAddDab`. -/
theorem upwardCombined_modalGreenABDa_eq_d2aAddDab : upwardCombined b (modalGreenABDa k · a b)
    (modalGreenABD2aAddDab k 0 a b) (modalGreenABD2aAddDab k 1 a b) m =
      modalGreenABD2aAddDab k m a b :=
  upwardCombined_eq_of_recur b _ (modalGreenABD2aAddDab k · a b) m
    fun _ hn ↦ modalGreenABD2aAddDab_add_one k hn hab hb
end UpwardExact

/-- Local recovery of `modalGreenABDb` from `modalGreenABDa`. -/
theorem recoverLocal_da_eq_db (k : ℝ) {a b : ℝ} (hab : |b| < a) (m : ℕ) :
    recoverLocal (modalGreenABDa k · a b) m = modalGreenABDb k m a b := by
  rcases m with _ | _ <;> [exact (modalGreenABDb_zero k a b).symm;
    exact (modalGreenABDb_eq_neg_half_add k (by omega) hab).symm]
/-- Local recovery of `modalGreenABDab` from `modalGreenABD2a`. -/
theorem recoverLocal_d2a_eq_dab (k : ℝ) {a b : ℝ} (hab : |b| < a) (m : ℕ) :
    recoverLocal (modalGreenABD2a k · a b) m = modalGreenABDab k m a b := by
  rcases m with _ | _ <;> [exact (modalGreenABDab_zero k a b).symm;
    exact (modalGreenABDab_eq_neg_half_add k (by omega) hab).symm]
/-- Local recovery of `modalGreenABDabAddD2b` from `modalGreenABD2aAddDab`. -/
theorem recoverLocal_d2aAddDab_eq_dabAddD2b (k : ℝ) {a b : ℝ} (hab : |b| < a) (m : ℕ) :
    recoverLocal (modalGreenABD2aAddDab k · a b) m = modalGreenABDabAddD2b k m a b := by
  rcases m with _ | _ <;> [exact (modalGreenABDabAddD2b_zero k a b).symm;
    exact (modalGreenABDabAddD2b_eq_neg_half_add k (by omega) hab).symm]

/-! ### Part 2.3: Downward recurrence operators, exact recovery, and zero-seed bounds -/

private noncomputable def downwardStep2 (step : ℕ → ℂ) (M' : ℕ) (uTop0 uTop1 : ℂ) (m : ℕ) : ℂ :=
  if M' + 2 ≤ m then 0 else if m = M' + 1 then uTop1 else if m = M' then uTop0
  else downwardStep2 step M' uTop0 uTop1 (m + 2) - step (m + 1)
termination_by M' + 2 - m
decreasing_by omega
private lemma downwardStep2_def (step : ℕ → ℂ) (M' : ℕ) (uTop0 uTop1 : ℂ) (m : ℕ) :
    downwardStep2 step M' uTop0 uTop1 m =
      if M' + 2 ≤ m then 0 else if m = M' + 1 then uTop1 else if m = M' then uTop0
      else downwardStep2 step M' uTop0 uTop1 (m + 2) - step (m + 1) := by rw [downwardStep2]
private lemma downwardStep2_congr {step₁ step₂ : ℕ → ℂ} (M' : ℕ) (uTop0 uTop1 : ℂ) (m : ℕ)
    (hstep : ∀ k : ℕ, m + 1 ≤ k → k ≤ M' → step₁ k = step₂ k) :
    downwardStep2 step₁ M' uTop0 uTop1 m = downwardStep2 step₂ M' uTop0 uTop1 m := by
  induction h : M' + 2 - m using Nat.strong_induction_on generalizing m with | ind d ih =>
  rw [downwardStep2_def step₁, downwardStep2_def step₂]; split_ifs with h1 h2 h3 <;> try rfl
  rw [ih (M' + 2 - (m + 2)) (by omega) (m + 2) (fun k hk1 hk2 ↦ hstep k (by omega) hk2) rfl,
    hstep (m + 1) (by omega) (by omega)]
private lemma downwardStep2_eq_of_recur (step u : ℕ → ℂ) (M' : ℕ)
    (hrec : ∀ n : ℕ, 1 ≤ n → n ≤ M' → u (n + 1) - u (n - 1) = step n) {m : ℕ} (hm : m ≤ M' + 1) :
    downwardStep2 step M' (u M') (u (M' + 1)) m = u m := by
  induction h : M' + 1 - m using Nat.strong_induction_on generalizing m with | ind k ih =>
  rw [downwardStep2_def]; split_ifs with h1 h2 h3
  · omega
  · exact congrArg u h2.symm
  · exact congrArg u h3.symm
  · rw [ih (M' + 1 - (m + 2)) (by omega) (by omega) rfl]
    have hstep := hrec (m + 1) (by omega) (by omega); simp only [Nat.add_sub_cancel] at hstep
    linear_combination hstep
private lemma downwardStep2_zero_seed_sub_eq (step u : ℕ → ℂ) (M' : ℕ)
    (hrec : ∀ n : ℕ, 1 ≤ n → n ≤ M' → u (n + 1) - u (n - 1) = step n) {m : ℕ} (hm : m ≤ M' + 1) :
    downwardStep2 step M' 0 0 m - u m = if Even (M' + 1 - m) then -u (M' + 1) else -u M' := by
  induction h : M' + 1 - m using Nat.strong_induction_on generalizing m with | ind k ih =>
  subst h; rw [downwardStep2_def]; rcases eq_or_lt_of_le hm with rfl | hlt1
  · simp
  · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt1) with rfl | hlt0
    · simp
    · simp only [show ¬ M' + 2 ≤ m by omega, show m ≠ M' + 1 by omega, show m ≠ M' by omega,
        ↓reduceIte]
      have hih := ih (M' + 1 - (m + 2)) (by omega) (by omega) rfl
      have hstep := hrec (m + 1) (by omega) (by omega); simp only [Nat.add_sub_cancel] at hstep
      have hpar : Even (M' + 1 - (m + 2)) ↔ Even (M' + 1 - m) := by
        rw [show M' + 1 - m = (M' + 1 - (m + 2)) + 2 by omega]
        exact ⟨fun ⟨r, hr⟩ ↦ ⟨r + 1, by omega⟩, fun ⟨r, hr⟩ ↦ ⟨r - 1, by omega⟩⟩
      have hlhs : downwardStep2 step M' 0 0 (m + 2) - step (m + 1) - u m =
          downwardStep2 step M' 0 0 (m + 2) - u (m + 2) := by linear_combination hstep
      rw [hlhs, hih]; exact if_congr hpar rfl rfl
private lemma downwardStep2_zero_seed_sub_norm_le (step step' u : ℕ → ℂ) (f : ℕ → ℝ) (M' : ℕ)
    (hf_nn : ∀ n : ℕ, 0 ≤ f n) (hf_le : ∀ n : ℕ, 1 ≤ n → n ≤ M' → ‖step' n - step n‖ ≤ f n)
    (hrec : ∀ n : ℕ, 1 ≤ n → n ≤ M' → u (n + 1) - u (n - 1) = step n) {m : ℕ} (hm : m ≤ M' + 1) :
    ‖downwardStep2 step' M' 0 0 m - u m‖ ≤
      max ‖u M'‖ ‖u (M' + 1)‖ + ∑ k ∈ Finset.Ico (m + 1) (M' + 1), f k := by
  induction h : M' + 1 - m using Nat.strong_induction_on generalizing m with | ind k ih =>
  rw [downwardStep2_def]; rcases eq_or_lt_of_le hm with rfl | hlt1
  · simp
  · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt1) with rfl | hlt0
    · simp
    · simp only [show ¬ M' + 2 ≤ m by omega, show m ≠ M' + 1 by omega, show m ≠ M' by omega,
        ↓reduceIte]
      have hih := ih (M' + 1 - (m + 2)) (by omega) (by omega) rfl
      have hstep := hrec (m + 1) (by omega) (by omega); simp only [Nat.add_sub_cancel] at hstep
      have hdiff : downwardStep2 step' M' 0 0 (m + 2) - step' (m + 1) - u m =
          (downwardStep2 step' M' 0 0 (m + 2) - u (m + 2)) - (step' (m + 1) - step (m + 1)) := by
        linear_combination hstep
      have hsum_le : f (m + 1) + ∑ j ∈ Finset.Ico (m + 3) (M' + 1), f j ≤
          ∑ j ∈ Finset.Ico (m + 1) (M' + 1), f j := by
        rw [← Finset.sum_insert (by simp)]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun j hj ↦ by simp only [Finset.mem_insert, Finset.mem_Ico] at hj ⊢; omega)
          fun j _ _ ↦ hf_nn j
      have hterm := hf_le (m + 1) (by omega) (by omega)
      rw [hdiff]; linarith [norm_sub_le (downwardStep2 step' M' 0 0 (m + 2) - u (m + 2))
        (step' (m + 1) - step (m + 1))]

/-- Downward two-term recurrence operator vanishing for $m \ge M' + 2$, taking seeds `dTop0`,
`dTop1` at $M', M' + 1$, and stepping downward for $m < M'$. -/
noncomputable def downwardTwoTerm (b : ℝ) (src : ℕ → ℂ) (M' : ℕ) (dTop0 dTop1 : ℂ) (m : ℕ) : ℂ :=
  downwardStep2 (fun n ↦ ((2 * (n : ℝ) / b : ℝ) : ℂ) * src n) M' dTop0 dTop1 m
/-- Downward combined recurrence operator vanishing for $m \ge M' + 2$, taking seeds `sTop0`,
`sTop1` at $M', M' + 1$, and stepping downward for $m < M'$. -/
noncomputable def downwardCombined (b : ℝ) (src : ℕ → ℂ) (M' : ℕ) (sTop0 sTop1 : ℂ) (m : ℕ) : ℂ :=
  downwardStep2 (combStep b src) M' sTop0 sTop1 m

section DownwardAPI
variable (b : ℝ) (src : ℕ → ℂ) (M' : ℕ) (dTop0 dTop1 sTop0 sTop1 : ℂ)
theorem downwardTwoTerm_def (m : ℕ) : downwardTwoTerm b src M' dTop0 dTop1 m =
    if M' + 2 ≤ m then 0 else if m = M' + 1 then dTop1 else if m = M' then dTop0
    else downwardTwoTerm b src M' dTop0 dTop1 (m + 2) -
      ((2 * ((m + 1 : ℕ) : ℝ) / b : ℝ) : ℂ) * src (m + 1) := by
  dsimp only [downwardTwoTerm]; rw [downwardStep2]
@[simp, grind =] theorem downwardTwoTerm_top :
    downwardTwoTerm b src M' dTop0 dTop1 M' = dTop0 := by rw [downwardTwoTerm_def]; simp
@[simp, grind =] theorem downwardTwoTerm_top_succ :
    downwardTwoTerm b src M' dTop0 dTop1 (M' + 1) = dTop1 := by rw [downwardTwoTerm_def]; simp
/-- Outside $0 \le m \le M' + 1$, `downwardTwoTerm` vanishes. -/
theorem downwardTwoTerm_of_add_two_le {m : ℕ} (hm : M' + 2 ≤ m) :
    downwardTwoTerm b src M' dTop0 dTop1 m = 0 := by
  rw [downwardTwoTerm_def, ite_eq_left_iff.mpr fun h ↦ absurd hm h]
/-- Downward step identity for `downwardTwoTerm` when `m < M'`. -/
theorem downwardTwoTerm_of_lt {m : ℕ} (hm : m < M') : downwardTwoTerm b src M' dTop0 dTop1 m =
    downwardTwoTerm b src M' dTop0 dTop1 (m + 2) -
      ((2 * ((m + 1 : ℕ) : ℝ) / b : ℝ) : ℂ) * src (m + 1) := by
  rw [downwardTwoTerm_def]
  simp only [show ¬ M' + 2 ≤ m by omega, show m ≠ M' + 1 by omega, show m ≠ M' by omega,
    ↓reduceIte]
theorem downwardCombined_def (m : ℕ) : downwardCombined b src M' sTop0 sTop1 m =
    if M' + 2 ≤ m then 0 else if m = M' + 1 then sTop1 else if m = M' then sTop0
    else downwardCombined b src M' sTop0 sTop1 (m + 2) - (b : ℂ)⁻¹ *
      (-(((m + 2 : ℕ) : ℝ) : ℂ) * src (m + 2) +
        ((2 * ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) * src (m + 1) - ((m : ℝ) : ℂ) * src m) := by
  dsimp only [downwardCombined]; rw [downwardStep2]; rfl
@[simp, grind =] theorem downwardCombined_top :
    downwardCombined b src M' sTop0 sTop1 M' = sTop0 := by rw [downwardCombined_def]; simp
@[simp, grind =] theorem downwardCombined_top_succ :
    downwardCombined b src M' sTop0 sTop1 (M' + 1) = sTop1 := by rw [downwardCombined_def]; simp
/-- Outside $0 \le m \le M' + 1$, `downwardCombined` vanishes. -/
theorem downwardCombined_of_add_two_le {m : ℕ} (hm : M' + 2 ≤ m) :
    downwardCombined b src M' sTop0 sTop1 m = 0 := by
  rw [downwardCombined_def, ite_eq_left_iff.mpr fun h ↦ absurd hm h]
/-- Downward step identity for `downwardCombined` when `m < M'`. -/
theorem downwardCombined_of_lt {m : ℕ} (hm : m < M') : downwardCombined b src M' sTop0 sTop1 m =
    downwardCombined b src M' sTop0 sTop1 (m + 2) - (b : ℂ)⁻¹ *
      (-(((m + 2 : ℕ) : ℝ) : ℂ) * src (m + 2) +
        ((2 * ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) * src (m + 1) - ((m : ℝ) : ℂ) * src m) := by
  rw [downwardCombined_def]
  simp only [show ¬ M' + 2 ≤ m by omega, show m ≠ M' + 1 by omega, show m ≠ M' by omega,
    ↓reduceIte]
end DownwardAPI

/-- Source-index locality of `downwardTwoTerm`: mode `m` depends only on `src k` for
`m + 1 ≤ k ≤ M'`. -/
theorem downwardTwoTerm_congr (b : ℝ) {src₁ src₂ : ℕ → ℂ} (M' : ℕ) (dTop0 dTop1 : ℂ) (m : ℕ)
    (hsrc : ∀ k : ℕ, m + 1 ≤ k → k ≤ M' → src₁ k = src₂ k) :
    downwardTwoTerm b src₁ M' dTop0 dTop1 m = downwardTwoTerm b src₂ M' dTop0 dTop1 m :=
  downwardStep2_congr M' dTop0 dTop1 m fun k hk1 hk2 ↦ by rw [hsrc k hk1 hk2]
/-- Any sequence `d` satisfying the two-term recurrence on `1 ≤ n ≤ M'` is recovered by
`downwardTwoTerm` from top seeds `(d M', d (M' + 1))`. -/
theorem downwardTwoTerm_eq_of_recur (b : ℝ) (src d : ℕ → ℂ) (M' : ℕ)
    (hrec : ∀ n : ℕ, 1 ≤ n → n ≤ M' → d (n + 1) - d (n - 1) = ((2 * (n : ℝ) / b : ℝ) : ℂ) * src n)
    {m : ℕ} (hm : m ≤ M' + 1) : downwardTwoTerm b src M' (d M') (d (M' + 1)) m = d m :=
  downwardStep2_eq_of_recur _ d M' hrec hm
/-- **Zero-seed exact error identity**: with exact source `src`, zero seeds `(0, 0)` shift every
mode `m ≤ M' + 1` by `-d M'` or `-d (M' + 1)` with zero growth in `M' - m`. -/
theorem downwardTwoTerm_zero_seed_sub_eq (b : ℝ) (src d : ℕ → ℂ) (M' : ℕ)
    (hrec : ∀ n : ℕ, 1 ≤ n → n ≤ M' → d (n + 1) - d (n - 1) = ((2 * (n : ℝ) / b : ℝ) : ℂ) * src n)
    {m : ℕ} (hm : m ≤ M' + 1) :
    downwardTwoTerm b src M' 0 0 m - d m = if Even (M' + 1 - m) then -d (M' + 1) else -d M' :=
  downwardStep2_zero_seed_sub_eq _ d M' hrec hm
/-- **Perturbation bound for zero-seeded `downwardTwoTerm`** on `m ≤ M' + 1`. -/
theorem downwardTwoTerm_zero_seed_sub_norm_le (b : ℝ) (src src' d : ℕ → ℂ) (M' : ℕ)
    (hrec : ∀ n : ℕ, 1 ≤ n → n ≤ M' → d (n + 1) - d (n - 1) = ((2 * (n : ℝ) / b : ℝ) : ℂ) * src n)
    {m : ℕ} (hm : m ≤ M' + 1) :
    ‖downwardTwoTerm b src' M' 0 0 m - d m‖ ≤ max ‖d M'‖ ‖d (M' + 1)‖ +
      ∑ k ∈ Finset.Ico (m + 1) (M' + 1), (2 * (k : ℝ) / |b|) * ‖src' k - src k‖ := by
  refine downwardStep2_zero_seed_sub_norm_le _ _ d _ M' (fun _ ↦ by positivity)
    (fun n _ _ ↦ ?_) hrec hm
  rw [← mul_sub, norm_mul, norm_real, Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity)]
/-- Source-index locality of `downwardCombined`: mode `m` depends only on `src k` for
`m ≤ k ≤ M' + 1`. -/
theorem downwardCombined_congr (b : ℝ) {src₁ src₂ : ℕ → ℂ} (M' : ℕ) (sTop0 sTop1 : ℂ) (m : ℕ)
    (hsrc : ∀ k : ℕ, m ≤ k → k ≤ M' + 1 → src₁ k = src₂ k) :
    downwardCombined b src₁ M' sTop0 sTop1 m = downwardCombined b src₂ M' sTop0 sTop1 m :=
  downwardStep2_congr M' sTop0 sTop1 m fun k _ _ ↦ by
    dsimp only [combStep]; rw [hsrc (k + 1) (by omega) (by omega), hsrc k (by omega) (by omega),
      hsrc (k - 1) (by omega) (by omega)]
/-- Any sequence `s` satisfying the combined recurrence on `1 ≤ n ≤ M'` is recovered by
`downwardCombined` from top seeds `(s M', s (M' + 1))`. -/
theorem downwardCombined_eq_of_recur (b : ℝ) (src s : ℕ → ℂ) (M' : ℕ)
    (hrec : ∀ n : ℕ, 1 ≤ n → n ≤ M' → s (n + 1) = s (n - 1) + (b : ℂ)⁻¹ *
      (-(((n + 1 : ℕ) : ℝ) : ℂ) * src (n + 1) + ((2 * (n : ℝ) : ℝ) : ℂ) * src n -
        (((n - 1 : ℕ) : ℝ) : ℂ) * src (n - 1))) {m : ℕ} (hm : m ≤ M' + 1) :
    downwardCombined b src M' (s M') (s (M' + 1)) m = s m :=
  downwardStep2_eq_of_recur _ s M'
    (fun n hn1 hn2 ↦ by dsimp only [combStep]; rw [hrec n hn1 hn2]; ring) hm
/-- **Zero-seed exact error identity for `downwardCombined`** with exact source `src`. -/
theorem downwardCombined_zero_seed_sub_eq (b : ℝ) (src s : ℕ → ℂ) (M' : ℕ)
    (hrec : ∀ n : ℕ, 1 ≤ n → n ≤ M' → s (n + 1) = s (n - 1) + (b : ℂ)⁻¹ *
      (-(((n + 1 : ℕ) : ℝ) : ℂ) * src (n + 1) + ((2 * (n : ℝ) : ℝ) : ℂ) * src n -
        (((n - 1 : ℕ) : ℝ) : ℂ) * src (n - 1))) {m : ℕ} (hm : m ≤ M' + 1) :
    downwardCombined b src M' 0 0 m - s m = if Even (M' + 1 - m) then -s (M' + 1) else -s M' :=
  downwardStep2_zero_seed_sub_eq _ s M'
    (fun n hn1 hn2 ↦ by dsimp only [combStep]; rw [hrec n hn1 hn2]; ring) hm
/-- **Perturbation bound for zero-seeded `downwardCombined`** on `m ≤ M' + 1`. -/
theorem downwardCombined_zero_seed_sub_norm_le (b : ℝ) (src src' s : ℕ → ℂ) (M' : ℕ)
    (hrec : ∀ n : ℕ, 1 ≤ n → n ≤ M' → s (n + 1) = s (n - 1) + (b : ℂ)⁻¹ *
      (-(((n + 1 : ℕ) : ℝ) : ℂ) * src (n + 1) + ((2 * (n : ℝ) : ℝ) : ℂ) * src n -
        (((n - 1 : ℕ) : ℝ) : ℂ) * src (n - 1))) {m : ℕ} (hm : m ≤ M' + 1) :
    ‖downwardCombined b src' M' 0 0 m - s m‖ ≤ max ‖s M'‖ ‖s (M' + 1)‖ +
      ∑ n ∈ Finset.Ico (m + 1) (M' + 1), |b|⁻¹ *
        (((n + 1 : ℕ) : ℝ) * ‖src' (n + 1) - src (n + 1)‖ +
          2 * (n : ℝ) * ‖src' n - src n‖ + ((n - 1 : ℕ) : ℝ) * ‖src' (n - 1) - src (n - 1)‖) := by
  refine downwardStep2_zero_seed_sub_norm_le (combStep b src) (combStep b src') s _ M'
    (fun _ ↦ by positivity) (fun n _ _ ↦ ?_)
    (fun n hn1 hn2 ↦ by dsimp only [combStep]; rw [hrec n hn1 hn2]; ring) hm
  have halg : combStep b src' n - combStep b src n = combStep b (fun k ↦ src' k - src k) n := by
    dsimp only [combStep]; ring
  have habs : ∀ k : ℕ, |(k : ℝ)| = (k : ℝ) := fun k ↦ abs_of_nonneg k.cast_nonneg
  rw [halg]; dsimp only [combStep]; rw [norm_mul, norm_inv, norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (by positivity)
  refine (add_le_add_left (norm_add_le _ _) _).trans_eq ?_
  simp only [norm_mul, norm_neg, norm_real, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), habs]

section DownwardExact
variable (k : ℝ) {a b : ℝ} (hab : |b| < a) (hb : b ≠ 0) (M' : ℕ) {m : ℕ} (hm : m ≤ M' + 1)
include hab hb hm
/-- Downward two-term propagation from `modalGreenAB` recovers `modalGreenABDa` on `m ≤ M' + 1`. -/
theorem downwardTwoTerm_modalGreenAB_eq_da : downwardTwoTerm b (modalGreenAB k · a b) M'
    (modalGreenABDa k M' a b) (modalGreenABDa k (M' + 1) a b) m = modalGreenABDa k m a b :=
  downwardTwoTerm_eq_of_recur b _ (modalGreenABDa k · a b) M'
    (fun _ hn _ ↦ modalGreenABDa_add_one_sub_sub_one k hn hab hb) hm
/-- Downward two-term propagation from `modalGreenABDa` recovers `modalGreenABD2a` on
`m ≤ M' + 1`. -/
theorem downwardTwoTerm_modalGreenABDa_eq_d2a : downwardTwoTerm b (modalGreenABDa k · a b) M'
    (modalGreenABD2a k M' a b) (modalGreenABD2a k (M' + 1) a b) m = modalGreenABD2a k m a b :=
  downwardTwoTerm_eq_of_recur b _ (modalGreenABD2a k · a b) M'
    (fun _ hn _ ↦ modalGreenABD2a_add_one_sub_sub_one k hn hab hb) hm
/-- Downward combined propagation from `modalGreenAB` recovers `modalGreenABDaAddDb` on
`m ≤ M' + 1`. -/
theorem downwardCombined_modalGreenAB_eq_daAddDb : downwardCombined b (modalGreenAB k · a b) M'
    (modalGreenABDaAddDb k M' a b) (modalGreenABDaAddDb k (M' + 1) a b) m =
      modalGreenABDaAddDb k m a b :=
  downwardCombined_eq_of_recur b _ (modalGreenABDaAddDb k · a b) M'
    (fun _ hn _ ↦ modalGreenABDaAddDb_add_one k hn hab hb) hm
/-- Downward combined propagation from `modalGreenABDa` recovers `modalGreenABD2aAddDab` on
`m ≤ M' + 1`. -/
theorem downwardCombined_modalGreenABDa_eq_d2aAddDab : downwardCombined b (modalGreenABDa k · a b)
    M' (modalGreenABD2aAddDab k M' a b) (modalGreenABD2aAddDab k (M' + 1) a b) m =
      modalGreenABD2aAddDab k m a b :=
  downwardCombined_eq_of_recur b _ (modalGreenABD2aAddDab k · a b) M'
    (fun _ hn _ ↦ modalGreenABD2aAddDab_add_one k hn hab hb) hm
end DownwardExact

/-! ### Part 2.4: Cylindrical first- and second-derivative jet -/

/-- Value and all 4 first-order and 10 second-order cylindrical partial derivatives of $G_{k,m}$
with respect to $(r, z, r', z')$. -/
@[ext] structure CylindricalDerivJet where
  /-- Modal Green's function value $G_{k,m}$. -/
  val : ℂ
  /-- First partial $\partial G_{k,m} / \partial r$. -/
  dr : ℂ
  /-- First partial $\partial G_{k,m} / \partial r'$. -/
  dr' : ℂ
  /-- First partial $\partial G_{k,m} / \partial z$. -/
  dz : ℂ
  /-- First partial $\partial G_{k,m} / \partial z'$. -/
  dz' : ℂ
  /-- Second partial $\partial^2 G_{k,m} / \partial r^2$. -/
  drr : ℂ
  /-- Second partial $\partial^2 G_{k,m} / \partial r'^2$. -/
  dr'r' : ℂ
  /-- Mixed second partial $\partial^2 G_{k,m} / \partial r \partial r'$. -/
  drr' : ℂ
  /-- Mixed second partial $\partial^2 G_{k,m} / \partial r \partial z$. -/
  drz : ℂ
  /-- Mixed second partial $\partial^2 G_{k,m} / \partial r' \partial z$. -/
  dr'z : ℂ
  /-- Second partial $\partial^2 G_{k,m} / \partial z^2$. -/
  dzz : ℂ
  /-- Mixed second partial $\partial^2 G_{k,m} / \partial r \partial z'$. -/
  drz' : ℂ
  /-- Mixed second partial $\partial^2 G_{k,m} / \partial r' \partial z'$. -/
  dr'z' : ℂ
  /-- Mixed second partial $\partial^2 G_{k,m} / \partial z \partial z'$. -/
  dzz' : ℂ
  /-- Second partial $\partial^2 G_{k,m} / \partial z'^2$. -/
  dz'z' : ℂ

/-- Cancellation-free assembly of `CylindricalDerivJet` from `val` and the 7 $(a, b)$-derivative
quantities (`da`, `db`, `daAddDb`, `d2a`, `dab`, `s1`, `s2`). -/
noncomputable def assembleCylindricalJet (r z r' z' : ℝ)
    (v a b ab a2 ab1 s1 s2 : ℂ) : CylindricalDerivJet :=
  ⟨v, cylFirstDerivR r r' a ab, cylFirstDerivR' r r' a ab, cylFirstDerivZ z z' a,
    cylFirstDerivZ' z z' a, cylSecondDerivRR r r' a ab1 s1 s2,
    cylSecondDerivR'R' r r' a ab1 s1 s2, cylSecondDerivRR' r r' b ab1 s1 s2,
    cylSecondDerivRZ r z r' z' ab1 s1, cylSecondDerivR'Z r z r' z' ab1 s1,
    cylSecondDerivZZ z z' a a2, cylSecondDerivRZ' r z r' z' ab1 s1,
    cylSecondDerivR'Z' r z r' z' ab1 s1, cylSecondDerivZZ' z z' a a2,
    cylSecondDerivZ'Z' z z' a a2⟩
@[simp, grind =] theorem assembleCylindricalJet_def (r z r' z' : ℝ) (v a b ab a2 ab1 s1 s2 : ℂ) :
    assembleCylindricalJet r z r' z' v a b ab a2 ab1 s1 s2 =
      ⟨v, cylFirstDerivR r r' a ab, cylFirstDerivR' r r' a ab, cylFirstDerivZ z z' a,
        cylFirstDerivZ' z z' a, cylSecondDerivRR r r' a ab1 s1 s2,
        cylSecondDerivR'R' r r' a ab1 s1 s2, cylSecondDerivRR' r r' b ab1 s1 s2,
        cylSecondDerivRZ r z r' z' ab1 s1, cylSecondDerivR'Z r z r' z' ab1 s1,
        cylSecondDerivZZ z z' a a2, cylSecondDerivRZ' r z r' z' ab1 s1,
        cylSecondDerivR'Z' r z r' z' ab1 s1, cylSecondDerivZZ' z z' a a2,
        cylSecondDerivZ'Z' z z' a a2⟩ := by rfl

/-- True cylindrical derivative jet of `modalGreen k m` defined directly via `deriv`. -/
noncomputable def exactCylindricalJet (k : ℝ) (m : ℤ) (r z r' z' : ℝ) : CylindricalDerivJet :=
  ⟨modalGreen k m r z r' z',
    deriv (modalGreen k m · z r' z') r, deriv (modalGreen k m r z · z') r',
    deriv (modalGreen k m r · r' z') z, deriv (modalGreen k m r z r' ·) z',
    deriv (fun s ↦ deriv (modalGreen k m · z r' z') s) r,
    deriv (fun s ↦ deriv (modalGreen k m r z · z') s) r',
    deriv (fun s ↦ deriv (modalGreen k m s z · z') r') r,
    deriv (fun s ↦ deriv (modalGreen k m s · r' z') z) r,
    deriv (fun s ↦ deriv (modalGreen k m r · s z') z) r',
    deriv (fun w ↦ deriv (modalGreen k m r · r' z') w) z,
    deriv (fun s ↦ deriv (modalGreen k m s z r' ·) z') r,
    deriv (fun s ↦ deriv (modalGreen k m r z s ·) z') r',
    deriv (fun w ↦ deriv (modalGreen k m r w r' ·) z') z,
    deriv (fun w ↦ deriv (modalGreen k m r z r' ·) w) z'⟩
@[simp, grind =] theorem exactCylindricalJet_def (k : ℝ) (m : ℤ) (r z r' z' : ℝ) :
    exactCylindricalJet k m r z r' z' =
      ⟨modalGreen k m r z r' z',
        deriv (modalGreen k m · z r' z') r, deriv (modalGreen k m r z · z') r',
        deriv (modalGreen k m r · r' z') z, deriv (modalGreen k m r z r' ·) z',
        deriv (fun s ↦ deriv (modalGreen k m · z r' z') s) r,
        deriv (fun s ↦ deriv (modalGreen k m r z · z') s) r',
        deriv (fun s ↦ deriv (modalGreen k m s z · z') r') r,
        deriv (fun s ↦ deriv (modalGreen k m s · r' z') z) r,
        deriv (fun s ↦ deriv (modalGreen k m r · s z') z) r',
        deriv (fun w ↦ deriv (modalGreen k m r · r' z') w) z,
        deriv (fun s ↦ deriv (modalGreen k m s z r' ·) z') r,
        deriv (fun s ↦ deriv (modalGreen k m r z s ·) z') r',
        deriv (fun w ↦ deriv (modalGreen k m r w r' ·) z') z,
        deriv (fun w ↦ deriv (modalGreen k m r z r' ·) w) z'⟩ := by rfl

/-- Assembling `CylindricalDerivJet` from `modalGreen` and the 7 $(a, b)$-derivative integrals
produces `exactCylindricalJet` whenever $|2rr'| < r^2 + r'^2 + (z - z')^2$. -/
theorem assembleCylindricalJet_eq_exactCylindricalJet (k : ℝ) (m : ℤ) {r z r' z' : ℝ}
    (hab : |2 * r * r'| < r ^ 2 + r' ^ 2 + (z - z') ^ 2) :
    assembleCylindricalJet r z r' z' (modalGreen k m r z r' z')
      (modalGreenABDa k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))
      (modalGreenABDb k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))
      (modalGreenABDaAddDb k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))
      (modalGreenABD2a k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))
      (modalGreenABDab k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))
      (modalGreenABD2aAddDab k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r'))
      (modalGreenABDabAddD2b k m.natAbs (r ^ 2 + r' ^ 2 + (z - z') ^ 2) (2 * r * r')) =
      exactCylindricalJet k m r z r' z' := by
  ext <;> simp [deriv_modalGreen_r k m hab, deriv_modalGreen_r' k m hab,
    deriv_modalGreen_z k m hab, deriv_modalGreen_z' k m hab, deriv_modalGreen_rr k m hab,
    deriv_modalGreen_r'r' k m hab, deriv_modalGreen_rr' k m hab, deriv_modalGreen_rz k m hab,
    deriv_modalGreen_r'z k m hab, deriv_modalGreen_zz k m hab, deriv_modalGreen_rz' k m hab,
    deriv_modalGreen_r'z' k m hab, deriv_modalGreen_zz' k m hab, deriv_modalGreen_z'z' k m hab]

/-! ### Part 3: Strict diagonal-dominance inverse bound and geometric mode decay -/

/-- **Componentwise $\ell^\infty$ inverse bound under strict row diagonal dominance**: if
`A : Matrix (Fin n) (Fin n) ℂ` has uniform row dominance margin `δ > 0`, then `A` is a unit and
`‖v j‖ ≤ B` for all `j` implies `‖(A⁻¹ *ᵥ v) i‖ ≤ B / δ` for all `i`. -/
theorem norm_inv_mulVec_le_of_strictDiagDominant {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hA : ∀ i : Fin n, δ + ∑ j ∈ Finset.univ.erase i, ‖A i j‖ ≤ ‖A i i‖) :
    IsUnit A ∧ ∀ (v : Fin n → ℂ) {B : ℝ}, 0 ≤ B → (∀ j, ‖v j‖ ≤ B) →
      ∀ i, ‖(A⁻¹ *ᵥ v) i‖ ≤ B / δ := by
  have hmargin : ∀ i : Fin n, δ ≤ A.rowDomMargin i := fun i ↦ by
    rw [Matrix.rowDomMargin_def, Matrix.offDiagRowSum_def]; linarith [hA i]
  refine ⟨Matrix.isUnit_of_pos_le_rowDomMargin hδ hmargin, fun v B hB hv i ↦ ?_⟩
  exact (norm_le_pi_norm (A⁻¹ *ᵥ v) i).trans
    ((Matrix.norm_inv_mulVec_le_of_pos_le_rowDomMargin hδ hmargin v).trans
      ((mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hB).mpr hv)
        (inv_nonneg.mpr hδ.le)).trans_eq (div_eq_inv_mul B δ).symm))

/-- Uniform $M$-independent positive row diagonal dominance margin
`1 - |b| / a - k² b² / (12 a)` for `pentaMatrix k a b M` in the low-frequency regime. -/
theorem strictDiagDominant_margin_pentaMatrix {k a b : ℝ} (ha : 0 < a)
    (hk : k ^ 2 * b ^ 2 < 12 * a * (1 - |b| / a)) (M : ℕ) (i : Fin (M - 3)) :
    (1 - |b| / a - k ^ 2 * b ^ 2 / (12 * a)) +
        ∑ j ∈ Finset.univ.erase i, ‖pentaMatrix k a b M i j‖ ≤ ‖pentaMatrix k a b M i i‖ := by
  set m : ℕ := i.val + 2
  have hm_sq : (3 : ℝ) ≤ (m : ℝ) ^ 2 - 1 := by
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
    nlinarith
  have h8 : k ^ 2 * b ^ 2 / (8 * a * ((m : ℝ) ^ 2 - 1)) ≤ k ^ 2 * b ^ 2 / (24 * a) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  have h24 : 2 * (k ^ 2 * b ^ 2 / (24 * a)) = k ^ 2 * b ^ 2 / (12 * a) := by
    field_simp [ha.ne']; ring
  have hk_div : k ^ 2 * b ^ 2 / (12 * a) < 1 - |b| / a :=
    (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hdiag : 0 < 1 - k ^ 2 * b ^ 2 / (8 * a * ((m : ℝ) ^ 2 - 1)) := by
    linarith [show (0 : ℝ) ≤ |b| / a by positivity]
  rw [pentaMatrix_apply_diag, recurCoeffZero_def, norm_real, Real.norm_eq_abs, abs_of_pos hdiag]
  linarith [sum_erase_norm_pentaMatrix_le (k := k) (b := b) ha M i]

private noncomputable def holoWaveKernel (α κ : ℝ) (w : ℂ) : ℂ :=
  cexp (I * (κ : ℂ) * (1 - (α : ℂ) * w) ^ (1 / 2 : ℂ)) / (1 - (α : ℂ) * w) ^ (1 / 2 : ℂ)

private lemma holoWaveKernel_bernstein_bounds {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (κ : ℝ) :
    let ρ : ℝ := 1 + betaMinus α
    let M : ℝ := Real.exp (|κ| * Real.sqrt (1 + α * ρ)) / Real.sqrt ((1 - α) / 2)
    1 < ρ ∧ 0 < M ∧ DifferentiableOn ℂ (holoWaveKernel α κ) (bernsteinEllipse ρ) ∧
      ∀ w ∈ bernsteinEllipse ρ, ‖holoWaveKernel α κ w‖ ≤ M := by
  intro ρ M
  have hρ1 : 1 < ρ := by linarith [betaMinus_pos hα0 hα1]
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ1
  have ha_lt : bernsteinSemiMajor ρ < (1 + α⁻¹) / 2 := by
    have hsq : (ρ - 1) ^ 2 = α⁻¹ - 1 := by
      dsimp only [ρ]; rw [add_sub_cancel_left, betaMinus_sq hα0 hα1.le]
    have hsemi : 2 * ρ * bernsteinSemiMajor ρ = (ρ - 1) ^ 2 + 2 * ρ := by
      rw [bernsteinSemiMajor_def]; field_simp [hρ0.ne']; ring
    nlinarith [sub_pos.mpr ((one_lt_inv₀ hα0).mpr hα1)]
  have hw_est : ∀ w ∈ bernsteinEllipse ρ,
      (1 - α) / 2 ≤ (1 - (α : ℂ) * w).re ∧ ‖1 - (α : ℂ) * w‖ ≤ 1 + α * ρ := by
    intro w hw; rw [bernsteinEllipse_def] at hw; obtain ⟨z, ⟨hz1, hz2⟩, rfl⟩ := hw
    have hs0 : 0 < ‖z‖ := (inv_pos.mpr hρ0).trans hz1
    have hmaj : (‖z‖ + ‖z‖⁻¹) / 2 < bernsteinSemiMajor ρ := by
      have hid : 2 * ‖z‖ * (bernsteinSemiMajor ρ - (‖z‖ + ‖z‖⁻¹) / 2) =
          (ρ - ‖z‖) * (‖z‖ - ρ⁻¹) := by
        rw [bernsteinSemiMajor_def]; field_simp [hs0.ne', hρ0.ne']; ring
      nlinarith [mul_pos (sub_pos.mpr hz2) (sub_pos.mpr hz1)]
    have hw_norm : ‖joukowsky z‖ < bernsteinSemiMajor ρ := by
      rw [joukowsky_def, norm_div, Complex.norm_ofNat]; linarith [norm_add_le z z⁻¹, norm_inv z]
    have hw_re : (joukowsky z).re < (1 + α⁻¹) / 2 := (re_le_norm _).trans_lt (hw_norm.trans ha_lt)
    have hα_half : α * ((1 + α⁻¹) / 2) = (1 + α) / 2 := by field_simp [hα0.ne']; ring
    have hlow : (1 - α) / 2 ≤ (1 - (α : ℂ) * joukowsky z).re := by
      simp only [sub_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]; nlinarith
    have hmaj_ρ : bernsteinSemiMajor ρ < ρ := by
      rw [bernsteinSemiMajor_def]; linarith [inv_lt_one_of_one_lt₀ hρ1]
    refine ⟨hlow, (norm_sub_le _ _).trans ?_⟩
    rw [norm_one, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hα0]
    gcongr; exact (hw_norm.trans hmaj_ρ).le
  refine ⟨hρ1, div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by linarith)), fun w hw ↦ ?_,
    fun w hw ↦ ?_⟩
  · have hre_pos : 0 < (1 - (α : ℂ) * w).re := by linarith [(hw_est w hw).1]
    have hd_sqrt : DifferentiableAt ℂ (fun z : ℂ ↦ (1 - (α : ℂ) * z) ^ (1 / 2 : ℂ)) w :=
      ((differentiableAt_const 1).sub (differentiableAt_id.const_mul (α : ℂ))).cpow_const
        (mem_slitPlane_iff.mpr (Or.inl hre_pos))
    exact (((hd_sqrt.const_mul (I * (κ : ℂ))).cexp).div hd_sqrt
      (cpow_ne_zero_iff.mpr (Or.inl fun h0 ↦ by simp [h0] at hre_pos))).differentiableWithinAt
  · obtain ⟨hlow, hhigh⟩ := hw_est w hw
    set ζ : ℂ := 1 - (α : ℂ) * w
    have hζ_norm_low : (1 - α) / 2 ≤ ‖ζ‖ := hlow.trans (re_le_norm ζ)
    have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le (by linarith) hζ_norm_low).ne'
    have hsqrt_norm : ‖ζ ^ (1 / 2 : ℂ)‖ = Real.sqrt ‖ζ‖ := by
      rw [norm_cpow_of_ne_zero hζ_ne, show (1 / 2 : ℂ).re = (1 / 2 : ℝ) by norm_num,
        show (1 / 2 : ℂ).im = 0 by norm_num, mul_zero, Real.exp_zero, div_one, Real.sqrt_eq_rpow]
    have hexp_high : ‖cexp (I * (κ : ℂ) * ζ ^ (1 / 2 : ℂ))‖ ≤
        Real.exp (|κ| * Real.sqrt (1 + α * ρ)) := by
      rw [norm_exp]; refine Real.exp_le_exp.mpr ((re_le_norm _).trans ?_)
      rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs, hsqrt_norm]; gcongr
    dsimp only [holoWaveKernel, M]; rw [norm_div, hsqrt_norm]
    exact div_le_div₀ (Real.exp_nonneg _) hexp_high (Real.sqrt_pos.mpr (by linarith))
      (Real.sqrt_le_sqrt hζ_norm_low)

private lemma modalGreenDimless_eq_circleLaurentCoeff {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (κ : ℝ) (m : ℕ) : modalGreenDimless α κ m = ((4 * Real.pi : ℝ) : ℂ)⁻¹ *
      TauCeti.circleLaurentCoeff (holoWaveKernel α κ ∘ joukowsky) 0 1 (m : ℤ) := by
  let F : ℝ → ℂ := fun θ ↦ holoWaveKernel α κ (Real.cos θ)
  have hF_eq : ∀ θ : ℝ, F θ = cexp (I * (κ : ℂ) * (Real.sqrt (1 - α * Real.cos θ) : ℂ)) /
      (Real.sqrt (1 - α * Real.cos θ) : ℂ) := fun θ ↦ by
    have hw_pos : 0 < 1 - α * Real.cos θ := by nlinarith [Real.cos_le_one θ]
    have hcpow : ((1 - α * Real.cos θ : ℝ) : ℂ) ^ (1 / 2 : ℂ) =
        (Real.sqrt (1 - α * Real.cos θ) : ℂ) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← ofReal_cpow hw_pos.le,
        Real.sqrt_eq_rpow]
    dsimp only [F, holoWaveKernel]
    rw [show 1 - (α : ℂ) * (Real.cos θ : ℂ) = ((1 - α * Real.cos θ : ℝ) : ℂ) by push_cast; ring,
      hcpow]
  have hF_cont : Continuous F := by
    rw [funext hF_eq]
    have hs : Continuous fun θ : ℝ ↦ (Real.sqrt (1 - α * Real.cos θ) : ℂ) :=
      continuous_ofReal.comp (continuous_const.sub (continuous_const.mul Real.continuous_cos)).sqrt
    exact Continuous.div (continuous_const.mul hs).cexp hs fun θ ↦
      ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by nlinarith [Real.cos_le_one θ])).ne'
  let G : ℝ → ℂ := fun θ ↦ F θ * cexp (-I * (m : ℂ) * (θ : ℂ))
  have hG_cont : Continuous G := hF_cont.mul (continuous_const.mul continuous_ofReal).cexp
  rw [TauCeti.circleLaurentCoeff_natCast, TauCeti.coeff_cauchyPowerSeries _ 0 one_ne_zero m]
  simp only [smul_eq_mul]
  have hunit : (∫ θ in (0 : ℝ)..2 * Real.pi, circleMap 0 1 θ ^ (-(m : ℤ)) *
        (holoWaveKernel α κ ∘ joukowsky) (circleMap 0 1 θ)) = ∫ θ in (0 : ℝ)..2 * Real.pi, G θ := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hcm : circleMap 0 1 θ = cexp ((θ : ℂ) * I) := by simp [circleMap]
    have hzpow : cexp ((θ : ℂ) * I) ^ (-(m : ℤ)) = cexp (-I * (m : ℂ) * (θ : ℂ)) := by
      rw [← exp_int_mul]; congr 1; push_cast; ring
    rw [Function.comp_apply, hcm, joukowsky_exp_ofReal_mul_I, hzpow]; dsimp only [F, G]; ring
  have hrefl : (∫ θ in Real.pi..2 * Real.pi, G θ) =
      ∫ θ in (0 : ℝ)..Real.pi, G (2 * Real.pi - θ) := by
    have hc := intervalIntegral.integral_comp_sub_left G (2 * Real.pi) (a := 0) (b := Real.pi)
    exact (hc.trans (by rw [sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring])).symm
  have hsum_G : ∀ θ : ℝ, G θ + G (2 * Real.pi - θ) =
      2 * (F θ * (Real.cos ((m : ℝ) * θ) : ℂ)) := fun θ ↦ by
    have hF_2pi : F (2 * Real.pi - θ) = F θ := by
      simp only [F, sub_eq_neg_add, Real.cos_add_two_pi, Real.cos_neg]
    have hexp_2pi : cexp (-I * (m : ℂ) * ((2 * Real.pi - θ : ℝ) : ℂ)) =
        cexp ((((m : ℝ) * θ : ℝ) : ℂ) * I) := by
      have hsplit : -I * (m : ℂ) * ((2 * Real.pi - θ : ℝ) : ℂ) =
          ((((m : ℝ) * θ : ℝ) : ℂ) * I) + ((-m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * I) := by
        push_cast; ring
      rw [hsplit, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
    have hexp_neg : cexp (-I * (m : ℂ) * (θ : ℂ)) = cexp ((-(((m : ℝ) * θ : ℝ) : ℂ)) * I) := by
      congr 1; push_cast; ring
    dsimp only [G]; rw [hF_2pi, hexp_2pi, hexp_neg, ofReal_cos ((m : ℝ) * θ)]
    linear_combination -F θ * two_cos (((m : ℝ) * θ : ℝ) : ℂ)
  have h2pi_eq : (∫ θ in (0 : ℝ)..2 * Real.pi, G θ) =
      2 * ∫ θ in (0 : ℝ)..Real.pi, F θ * (Real.cos ((m : ℝ) * θ) : ℂ) := by
    have hG_sub : Continuous fun θ : ℝ ↦ G (2 * Real.pi - θ) :=
      hG_cont.comp (continuous_const.sub continuous_id)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hG_cont.intervalIntegrable 0 Real.pi)
      (hG_cont.intervalIntegrable Real.pi (2 * Real.pi)), hrefl,
      ← intervalIntegral.integral_add (hG_cont.intervalIntegrable 0 Real.pi)
        (hG_sub.intervalIntegrable 0 Real.pi), ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ ↦ hsum_G θ
  rw [hunit, h2pi_eq, modalGreenDimless_def,
    intervalIntegral.integral_congr fun θ _ ↦ by rw [← hF_eq θ]]
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp [hpi]

/-- **Geometric mode decay of `modalGreenDimless`**: for any $0 < \alpha < 1$ and $\kappa \in
\mathbb{R}$, there exist $C > 0$ and $q \in (0, 1)$ such that
$\|\mathrm{modalGreenDimless}(\alpha, \kappa, m)\| \le C q^m$ for all $m \in \mathbb{N}$. -/
theorem exists_geometric_decay_modalGreenDimless {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (κ : ℝ) :
    ∃ C > 0, ∃ q ∈ Set.Ioo (0 : ℝ) 1, ∀ m : ℕ, ‖modalGreenDimless α κ m‖ ≤ C * q ^ m := by
  let ρ : ℝ := 1 + betaMinus α
  let M : ℝ := Real.exp (|κ| * Real.sqrt (1 + α * ρ)) / Real.sqrt ((1 - α) / 2)
  obtain ⟨hρ1, hM_pos, hdiff, hbound⟩ := holoWaveKernel_bernstein_bounds hα0 hα1 κ
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ1
  have hinv_lt : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ1
  let A : Set ℂ := Metric.eball (0 : ℂ) (ENNReal.ofReal ρ) \ Metric.closedBall (0 : ℂ) ρ⁻¹
  have hA_sub : ∀ z ∈ A, ρ⁻¹ < ‖z‖ ∧ ‖z‖ < ρ := fun z hz ↦ by
    refine ⟨lt_of_not_ge fun hle ↦ hz.2 (by rwa [Metric.mem_closedBall, dist_zero_right]), ?_⟩
    have hed : edist z 0 < ENNReal.ofReal ρ := hz.1
    rw [edist_zero_right, eNorm_eq_nnNorm] at hed; exact ENNReal.coe_lt_ofReal.mp hed
  have h0_notMem : (0 : ℂ) ∉ A := fun h0 ↦ by
    have hlt := (hA_sub 0 h0).1; simp only [norm_zero] at hlt; linarith [inv_pos.mpr hρ0]
  have hG_diff : DifferentiableOn ℂ (holoWaveKernel α κ ∘ joukowsky) A :=
    hdiff.comp (differentiableOn_joukowsky h0_notMem)
      fun z hz ↦ joukowsky_mem_bernsteinEllipse (hA_sub z hz).1 (hA_sub z hz).2
  have hser := hG_diff.hasLaurentSeriesOnAnnulus (inv_nonneg.mpr hρ0.le) hinv_lt
    ((ENNReal.ofReal_lt_ofReal_iff hρ0).mpr hρ1)
  let r : ℝ := (1 + ρ) / 2
  have hr1 : 1 < r := by dsimp only [r]; linarith
  have hrρ : r < ρ := by dsimp only [r]; linarith
  have hinv_r : ρ⁻¹ < r := hinv_lt.trans hr1
  refine ⟨M / (4 * Real.pi), div_pos hM_pos (by positivity), r⁻¹,
    ⟨inv_pos.mpr (zero_lt_one.trans hr1), inv_lt_one_of_one_lt₀ hr1⟩, fun m ↦ ?_⟩
  rw [modalGreenDimless_eq_circleLaurentCoeff hα0 hα1 κ m, norm_mul, norm_inv, norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 4 * Real.pi),
    ← hser.circleLaurentCoeff_eq hinv_r ((ENNReal.ofReal_lt_ofReal_iff hρ0).mpr hrρ) (m : ℤ)]
  have hc_le : ‖TauCeti.circleLaurentCoeff (holoWaveKernel α κ ∘ joukowsky) 0 r (m : ℤ)‖ ≤
      M * (r⁻¹) ^ m := by
    refine (TauCeti.norm_circleLaurentCoeff_le (M := M) (zero_lt_one.trans hr1).le
      (fun z hz ↦ ?_) (m : ℤ)).trans_eq (by simp [zpow_neg, zpow_natCast, inv_pow])
    have hzr : ‖z‖ = r := mem_sphere_zero_iff_norm.mp hz
    exact hbound _ (joukowsky_mem_bernsteinEllipse (hzr.symm ▸ hinv_r) (hzr.symm ▸ hrρ))
  exact ((mul_le_mul_of_nonneg_left hc_le (by positivity)).trans_eq (by ring))

/-- **Geometric mode decay of `modalGreen`**: for off-axis distinct cylindrical points
($r > 0$, $r' > 0$, $(r, z) \neq (r', z')$), there exist $C > 0$ and $q \in (0, 1)$ such that
$\|G_{k,m}(r, z, r', z')\| \le C q^m$ for all $m \in \mathbb{N}$. -/
theorem exists_geometric_decay_modalGreen (k : ℝ) {r z r' z' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hsep : (r, z) ≠ (r', z')) :
    ∃ C > 0, ∃ q ∈ Set.Ioo (0 : ℝ) 1, ∀ m : ℕ, ‖modalGreen k (m : ℤ) r z r' z'‖ ≤ C * q ^ m := by
  have hR_pos : 0 < refRadius r z r' z' := refRadius_pos (Or.inl hsep)
  obtain ⟨C₀, hC₀, q, hq, hdec⟩ := exists_geometric_decay_modalGreenDimless
    (singularityParam_pos hr hr' z z') (singularityParam_lt_one hsep) (dimlessKappa k r z r' z')
  refine ⟨C₀ / refRadius r z r' z', div_pos hC₀ hR_pos, q, hq, fun m ↦ ?_⟩
  rw [modalGreen_eq_refRadius_mul_dimless k (m : ℤ) hr.le hr'.le hsep, Int.natAbs_natCast,
    norm_mul, norm_inv, norm_real, Real.norm_eq_abs, abs_of_pos hR_pos]
  exact (mul_le_mul_of_nonneg_left (hdec m) (by positivity)).trans_eq (by ring)

end Papers.arxiv_2605_09952
