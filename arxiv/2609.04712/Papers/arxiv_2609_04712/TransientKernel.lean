module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Yinjun-Wang, Madeleine Udell,
   "Convex Modeling of Price Cross-Impact over Time", arXiv:2609.04712,
   https://arxiv.org/abs/2609.04712. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Power-Law Decay Kernel and Positive Semidefiniteness of the Symmetrized Kernel

Formalizes the power-law temporal decay kernel $k(h) = (1 + h/\tau)^{-\beta}$, its
representation as a Gamma mixture of exponential kernels
(Section 3.3, Step 1), the positive semidefiniteness of exponential kernels via the Cauchy
characteristic function (Section 3.3, Step 2), and the Loewner lower bound
$\mathbf{G} \succeq \frac{1}{2}\mathbf{I}_T$ on the symmetrized kernel matrix
$\mathbf{G} = \frac{1}{2}(\mathbf{K} + \mathbf{K}^\top)$.

## Main declarations

* `powerLawKernel`: power-law decay kernel $k(h) = (1 + h/\tau)^{-\beta}$.
* `powerLawKernel_eq_gamma_integral`: Gamma-mixture representation
  $k(h) = \frac{1}{\Gamma(\beta)} \int_0^\infty r^{\beta-1} e^{-r} e^{-(r/\tau)h}\,dr$.
* `expAbs_eq_cauchy_integral` and `expKernelMatrix_posSemidef`: Cauchy characteristic function
  identity $e^{-c|h|} = \frac{1}{\pi}\int_{-\infty}^\infty \frac{c}{c^2+\omega^2}
  e^{i\omega h}\,d\omega$ and positive semidefiniteness of $(e^{-c|a_t - a_s|})_{t,s}$.
* `absKernelMatrix_posSemidef`: positive semidefiniteness of $H_{ts} = k(|a_t - a_s|)$.
* `symKernelMatrix_eq`, `symKernelMatrix_ge_half_one`, and `symKernelMatrix_posSemidef`:
  identity $\mathbf{G} = \frac{1}{2}(\mathbf{I}_T + \mathbf{H})$ and Loewner bound
  $\mathbf{G} \ge \frac{1}{2}\mathbf{I}_T$.

## Source correspondence

* `Introduction.tex`, Section 3.2 and
  Section 3.3 (`\label{s-convexity}`, Steps 1–2 and $\mathbf{G} \succeq \frac{1}{2}\mathbf{I}_T$).

## Formalization Notes

* None.
-/

public section

namespace Papers.arxiv_2609_04712

open Matrix BigOperators MeasureTheory Set
open scoped MatrixOrder

section PowerLawKernel

/-- Power-law temporal decay kernel $k(h) = (1 + h/\tau)^{-\beta}$ with timescale $\tau > 0$ and
exponent $\beta > 0$. -/
@[expose]
noncomputable def powerLawKernel (τ β h : ℝ) : ℝ :=
  (1 + h / τ) ^ (-β)

lemma powerLawKernel_def :
    powerLawKernel = fun τ β h => (1 + h / τ) ^ (-β) :=
  rfl

@[simp]
lemma powerLawKernel_apply (τ β h : ℝ) :
    powerLawKernel τ β h = (1 + h / τ) ^ (-β) :=
  rfl

lemma powerLawKernel_zero (τ β : ℝ) :
    powerLawKernel τ β 0 = 1 := by
  simp [powerLawKernel_apply]

lemma powerLawKernel_pos {τ β h : ℝ} (hτ : 0 < τ) (hh : 0 ≤ h) :
    0 < powerLawKernel τ β h := by
  rw [powerLawKernel_apply]
  have hbase : 0 < 1 + h / τ := by linarith [div_nonneg hh hτ.le]
  exact Real.rpow_pos_of_pos hbase (-β)

lemma powerLawKernel_le_one {τ β h : ℝ} (hτ : 0 < τ) (hβ : 0 ≤ β) (hh : 0 ≤ h) :
    powerLawKernel τ β h ≤ 1 := by
  have hbase : 0 < 1 + h / τ := by linarith [div_nonneg hh hτ.le]
  rw [powerLawKernel_apply, Real.rpow_neg hbase.le]
  refine inv_le_one_of_one_le₀ ?_
  exact Real.one_le_rpow (by linarith [div_nonneg hh hτ.le]) hβ

/-- The power-law decay kernel $k(\cdot)$ is nonincreasing on $[0, \infty)$. -/
theorem powerLawKernel_antitone {τ β h₁ h₂ : ℝ}
    (hτ : 0 < τ) (hβ : 0 ≤ β) (hh₁ : 0 ≤ h₁) (h₁₂ : h₁ ≤ h₂) :
    powerLawKernel τ β h₂ ≤ powerLawKernel τ β h₁ := by
  have hh₂ : 0 ≤ h₂ := le_trans hh₁ h₁₂
  have hb1 : 0 < 1 + h₁ / τ := by linarith [div_nonneg hh₁ hτ.le]
  have hb2 : 0 < 1 + h₂ / τ := by linarith [div_nonneg hh₂ hτ.le]
  rw [powerLawKernel_apply, powerLawKernel_apply,
    Real.rpow_neg hb2.le, Real.rpow_neg hb1.le]
  refine inv_anti₀ (Real.rpow_pos_of_pos hb1 β) ?_
  refine Real.rpow_le_rpow hb1.le ?_ hβ
  linarith [div_le_div_of_nonneg_right h₁₂ hτ.le]

/-- Larger timescale $\tau$ yields slower decay ($k_{\tau_1,\beta}(h) \le k_{\tau_2,\beta}(h)$
for $0 < \tau_1 \le \tau_2$ and $h \ge 0$). -/
theorem powerLawKernel_antitone_tau {τ₁ τ₂ β h : ℝ}
    (hτ₁ : 0 < τ₁) (hτ₁₂ : τ₁ ≤ τ₂) (hβ : 0 ≤ β) (hh : 0 ≤ h) :
    powerLawKernel τ₁ β h ≤ powerLawKernel τ₂ β h := by
  have hτ₂ : 0 < τ₂ := lt_of_lt_of_le hτ₁ hτ₁₂
  have hb1 : 0 < 1 + h / τ₁ := by linarith [div_nonneg hh hτ₁.le]
  have hb2 : 0 < 1 + h / τ₂ := by linarith [div_nonneg hh hτ₂.le]
  rw [powerLawKernel_apply, powerLawKernel_apply,
    Real.rpow_neg hb1.le, Real.rpow_neg hb2.le]
  refine inv_anti₀ (Real.rpow_pos_of_pos hb2 β) ?_
  refine Real.rpow_le_rpow hb2.le ?_ hβ
  linarith [div_le_div_of_nonneg_left hh hτ₁ hτ₁₂]

end PowerLawKernel

section GammaRepresentation

/-- **Section 3.3, Step 1**: the power-law decay kernel is a Gamma-weighted mixture of
exponential decay kernels,
$$k(h) = \frac{1}{\Gamma(\beta)} \int_0^\infty r^{\beta - 1} e^{-r} e^{-(r/\tau) h}\,dr.$$ -/
theorem powerLawKernel_eq_gamma_integral {τ β h : ℝ} (hτ : 0 < τ) (hβ : 0 < β) (hh : 0 ≤ h) :
    powerLawKernel τ β h =
      (Real.Gamma β)⁻¹ *
        ∫ r in Ioi (0 : ℝ), r ^ (β - 1) * Real.exp (-r) * Real.exp (-(r / τ) * h) := by
  have hc : 0 < 1 + h / τ := by linarith [div_nonneg hh hτ.le]
  have hint := Real.integral_rpow_mul_exp_neg_mul_Ioi hβ hc
  have hcongr :
      (∫ r in Ioi (0 : ℝ), r ^ (β - 1) * Real.exp (-r) * Real.exp (-(r / τ) * h)) =
        ∫ r in Ioi (0 : ℝ), r ^ (β - 1) * Real.exp (-((1 + h / τ) * r)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hcongr, hint, powerLawKernel_apply, Real.rpow_neg hc.le, one_div, Real.inv_rpow hc.le]
  have hγ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  rw [mul_comm ((1 + h / τ) ^ β)⁻¹, inv_mul_cancel_left₀ hγ]

end GammaRepresentation

section ExponentialKernelPSD

private lemma integrable_finset_sum_aux {ι α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} (s : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine h1.congr (.of_forall fun x => ?_)
    simp [Finset.sum_insert ha]

private lemma sum_integral_eq_integral_sum {ι α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α}
    (s : Finset ι) (f : ι → α → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∑ i ∈ s, ∫ x, f i x ∂μ) = ∫ x, (∑ i ∈ s, f i x) ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ← MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_aux s f fun i hi => hf i (Finset.mem_insert_of_mem hi))]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp [Finset.sum_insert ha]

/-- **Section 3.3, Step 2 (Cauchy characteristic function)**: for $c > 0$ and $h \in \mathbb{R}$,
$$e^{-c|h|} = \frac{1}{\pi}\int_{-\infty}^\infty \frac{c}{c^2 + \omega^2}
e^{i\omega h}\,d\omega.$$ -/
theorem expAbs_eq_cauchy_integral {c : ℝ} (hc : 0 < c) (h : ℝ) :
    ((Real.exp (-c * |h|) : ℝ) : ℂ) =
      ((Real.pi)⁻¹ : ℂ) *
        ∫ ω : ℝ, ((c / (c ^ 2 + ω ^ 2) : ℝ) : ℂ) *
          Complex.exp ((h : ℂ) * (ω : ℂ) * Complex.I) := by
  let γ : NNReal := ⟨c, hc.le⟩
  have hγ : γ ≠ 0 := ne_of_gt hc
  have hγc : (γ : ℝ) = c := rfl
  have hosc := TauCeti.Probability.integral_exp_mul_I_mul_cauchyPDFReal_zero_loc (γ := γ) hγ h
  have hcongr :
      (∫ ω : ℝ, Complex.exp ((h : ℂ) * (ω : ℂ) * Complex.I) *
          (ProbabilityTheory.cauchyPDFReal 0 γ ω : ℂ)) =
        ((Real.pi)⁻¹ : ℂ) *
          ∫ ω : ℝ, ((c / (c ^ 2 + ω ^ 2) : ℝ) : ℂ) *
            Complex.exp ((h : ℂ) * (ω : ℂ) * Complex.I) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    dsimp only
    have hpdf :
        ProbabilityTheory.cauchyPDFReal 0 γ ω = Real.pi⁻¹ * (c * (c ^ 2 + ω ^ 2)⁻¹) := by
      rw [ProbabilityTheory.cauchyPDFReal_def, hγc]
      simp only [sub_zero]
      ring
    rw [hpdf]
    push_cast
    simp only [div_eq_mul_inv]
    ring
  rw [hcongr, hγc] at hosc
  have hneg : -(c * |h|) = -c * |h| := by ring
  rw [hneg] at hosc
  exact hosc.symm

private lemma complex_sum_normSq_eq {T : ℕ} (a z : Fin T → ℝ) (ω : ℝ) :
    ∑ t : Fin T, ∑ s : Fin T,
      ((z t : ℂ) * (z s : ℂ)) * Complex.exp (((a t : ℂ) - (a s : ℂ)) * (ω : ℂ) * Complex.I) =
      ((‖∑ t : Fin T, (z t : ℂ) * Complex.exp ((a t : ℂ) * (ω : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) := by
  let S : ℂ := ∑ t : Fin T, (z t : ℂ) * Complex.exp ((a t : ℂ) * (ω : ℂ) * Complex.I)
  have hnormSq : ((‖S‖ ^ 2 : ℝ) : ℂ) = S * star S := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [hnormSq]
  have hstar :
      star S = ∑ s : Fin T, (z s : ℂ) * Complex.exp (-(a s : ℂ) * (ω : ℂ) * Complex.I) := by
    simp only [S, map_sum, map_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 2
    simp only [Complex.conj_I]
    ring
  rw [hstar, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
  have hexp_sub :
      Complex.exp (((a t : ℂ) - (a s : ℂ)) * (ω : ℂ) * Complex.I) =
        Complex.exp ((a t : ℂ) * (ω : ℂ) * Complex.I) *
          Complex.exp (-(a s : ℂ) * (ω : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hexp_sub]
  ring

/-- **Section 3.3, Step 2 (quadratic form identity)**:
$$\sum_{t, s} z_t z_s e^{-c|a_t - a_s|} =
  \frac{1}{\pi}\int_{-\infty}^\infty \frac{c}{c^2 + \omega^2}
  \Big\|\sum_{t=1}^T z_t e^{i\omega a_t}\Big\|^2\,d\omega.$$ -/
theorem expKernelQuadratic_eq_integral {c : ℝ} (hc : 0 < c) {T : ℕ} (a z : Fin T → ℝ) :
    (∑ t : Fin T, ∑ s : Fin T, z t * z s * Real.exp (-c * |a t - a s|)) =
      Real.pi⁻¹ *
        ∫ ω : ℝ, (c / (c ^ 2 + ω ^ 2)) *
          ‖∑ t : Fin T, (z t : ℂ) * Complex.exp ((a t : ℂ) * (ω : ℂ) * Complex.I)‖ ^ 2 := by
  let γ : NNReal := ⟨c, hc.le⟩
  have hγc : (γ : ℝ) = c := rfl
  have hint_pair : ∀ t s : Fin T,
      Integrable (fun ω : ℝ =>
        ((z t * z s : ℝ) : ℂ) *
          (((c / (c ^ 2 + ω ^ 2) : ℝ) : ℂ) *
            Complex.exp (((a t - a s : ℝ) : ℂ) * (ω : ℂ) * Complex.I))) := by
    intro t s
    have hdom : Integrable (fun ω : ℝ =>
        (|z t * z s| * Real.pi) * ProbabilityTheory.cauchyPDFReal 0 γ ω) :=
      (ProbabilityTheory.integrable_cauchyPDFReal 0).const_mul _
    refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun ω => ?_)
    have hexp :
        (((a t - a s : ℝ) : ℂ) * (ω : ℂ) * Complex.I) =
          (((a t - a s) * ω : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, hexp,
      Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (div_pos hc (by positivity)), ProbabilityTheory.cauchyPDFReal_def, hγc]
    have hpi : Real.pi * Real.pi⁻¹ = 1 := mul_inv_cancel₀ Real.pi_ne_zero
    simp only [sub_zero, div_eq_mul_inv]
    refine le_of_eq ?_
    calc
      |z t * z s| * (c * (c ^ 2 + ω ^ 2)⁻¹) =
          (Real.pi * Real.pi⁻¹) * (|z t * z s| * (c * (c ^ 2 + ω ^ 2)⁻¹)) := by
        rw [hpi, one_mul]
      _ = |z t * z s| * Real.pi * (Real.pi⁻¹ * c * (ω ^ 2 + c ^ 2)⁻¹) := by ring
  have hpoint : ∀ ω : ℝ,
      (∑ t : Fin T, ∑ s : Fin T,
        ((z t * z s : ℝ) : ℂ) *
          (((c / (c ^ 2 + ω ^ 2) : ℝ) : ℂ) *
            Complex.exp (((a t - a s : ℝ) : ℂ) * (ω : ℂ) * Complex.I))) =
      (((c / (c ^ 2 + ω ^ 2)) *
        ‖∑ t : Fin T, (z t : ℂ) * Complex.exp ((a t : ℂ) * (ω : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) := by
    intro ω
    have hfactor :
        (∑ t : Fin T, ∑ s : Fin T,
          ((z t * z s : ℝ) : ℂ) *
            (((c / (c ^ 2 + ω ^ 2) : ℝ) : ℂ) *
              Complex.exp (((a t - a s : ℝ) : ℂ) * (ω : ℂ) * Complex.I))) =
        ((c / (c ^ 2 + ω ^ 2) : ℝ) : ℂ) *
          ∑ t : Fin T, ∑ s : Fin T,
            ((z t : ℂ) * (z s : ℂ)) *
              Complex.exp (((a t : ℂ) - (a s : ℂ)) * (ω : ℂ) * Complex.I) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      push_cast
      ring
    rw [hfactor, complex_sum_normSq_eq, Complex.ofReal_mul]
  have hcomplex :
      (∑ t : Fin T, ∑ s : Fin T, ((z t * z s * Real.exp (-c * |a t - a s|) : ℝ) : ℂ)) =
        ((Real.pi)⁻¹ : ℂ) *
          ∫ ω : ℝ, (((c / (c ^ 2 + ω ^ 2)) *
            ‖∑ t : Fin T, (z t : ℂ) * Complex.exp ((a t : ℂ) * (ω : ℂ) * Complex.I)‖ ^ 2 : ℝ) :
              ℂ) := by
    simp_rw [Complex.ofReal_mul]
    simp_rw [expAbs_eq_cauchy_integral hc]
    have hpull :
        (∑ t : Fin T, ∑ s : Fin T,
            ((z t : ℂ) * (z s : ℂ)) * (((Real.pi)⁻¹ : ℂ) *
              ∫ ω : ℝ, ((c / (c ^ 2 + ω ^ 2) : ℝ) : ℂ) *
                Complex.exp (((a t - a s : ℝ) : ℂ) * (ω : ℂ) * Complex.I))) =
          ((Real.pi)⁻¹ : ℂ) *
            ∑ t : Fin T, ∑ s : Fin T,
              ∫ ω : ℝ, ((z t * z s : ℝ) : ℂ) *
                (((c / (c ^ 2 + ω ^ 2) : ℝ) : ℂ) *
                  Complex.exp (((a t - a s : ℝ) : ℂ) * (ω : ℂ) * Complex.I)) := by
      simp_rw [← integral_const_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun ω => ?_)
      push_cast
      ring
    rw [hpull]
    congr 1
    simp_rw [sum_integral_eq_integral_sum _ _ (fun s _ => hint_pair _ s)]
    rw [sum_integral_eq_integral_sum _ _ (fun t _ =>
      integrable_finset_sum_aux _ _ (fun s _ => hint_pair t s))]
    exact integral_congr_ae
      (.of_forall fun ω => by simpa [Complex.ofReal_mul] using hpoint ω)
  have hint_total :
      Integrable (fun ω : ℝ =>
        (((c / (c ^ 2 + ω ^ 2)) *
          ‖∑ t : Fin T, (z t : ℂ) * Complex.exp ((a t : ℂ) * (ω : ℂ) * Complex.I)‖ ^ 2 : ℝ) :
            ℂ)) := by
    have hsum_int := integrable_finset_sum_aux (Finset.univ : Finset (Fin T))
      (fun t ω => ∑ s : Fin T, ((z t * z s : ℝ) : ℂ) *
        (((c / (c ^ 2 + ω ^ 2) : ℝ) : ℂ) *
          Complex.exp (((a t - a s : ℝ) : ℂ) * (ω : ℂ) * Complex.I)))
      (fun t _ => integrable_finset_sum_aux _ _ (fun s _ => hint_pair t s))
    exact hsum_int.congr
      (.of_forall fun ω => by simpa [Complex.ofReal_mul] using hpoint ω)
  have hre := congrArg Complex.re hcomplex
  rw [← Complex.ofReal_inv, Complex.re_ofReal_mul] at hre
  simp only [Complex.re_sum, Complex.ofReal_re] at hre
  have hre' := integral_re hint_total
  simp only [RCLike.re_to_complex, Complex.ofReal_re] at hre'
  rw [← hre'] at hre
  exact hre

/-- Every exponential distance kernel matrix $E^{(c)}_{ts} = e^{-c|a_t - a_s|}$ ($c > 0$)
is positive semidefinite. -/
theorem expKernelMatrix_posSemidef {c : ℝ} (hc : 0 < c) {T : ℕ} (a : Fin T → ℝ) :
    (Matrix.of (fun t s : Fin T => Real.exp (-c * |a t - a s|))).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z => ?_
  · ext t s
    simp [Matrix.conjTranspose_apply, abs_sub_comm]
  · simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum]
    have hrew :
        (∑ t : Fin T, ∑ s : Fin T, z t * (Real.exp (-c * |a t - a s|) * z s)) =
          ∑ t : Fin T, ∑ s : Fin T, z t * z s * Real.exp (-c * |a t - a s|) := by
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => by ring
    rw [hrew, expKernelQuadratic_eq_integral hc a z]
    refine mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) ?_
    refine integral_nonneg fun ω => ?_
    positivity

end ExponentialKernelPSD

section KernelMatrices

variable {T : ℕ}

/-- Symmetric distance kernel matrix $H_{ts} = k(|a_t - a_s|)$. -/
@[expose]
noncomputable def absKernelMatrix (τ β : ℝ) (a : Fin T → ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  Matrix.of (fun t s => powerLawKernel τ β |a t - a s|)

lemma absKernelMatrix_def (τ β : ℝ) (a : Fin T → ℝ) :
    absKernelMatrix τ β a = Matrix.of (fun t s => powerLawKernel τ β |a t - a s|) :=
  rfl

@[simp]
lemma absKernelMatrix_apply (τ β : ℝ) (a : Fin T → ℝ) (t s : Fin T) :
    absKernelMatrix τ β a t s = powerLawKernel τ β |a t - a s| :=
  rfl

/-- **Section 3.3**: the symmetric distance kernel matrix $\mathbf{H}$ is positive semidefinite
for any $\tau, \beta > 0$ and any dates $a_1, \dots, a_T \in \mathbb{R}$. -/
theorem absKernelMatrix_posSemidef {τ β : ℝ} (hτ : 0 < τ) (hβ : 0 < β) (a : Fin T → ℝ) :
    (absKernelMatrix τ β a).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z => ?_
  · ext t s
    simp [Matrix.conjTranspose_apply, abs_sub_comm]
  · simp only [dotProduct, Matrix.mulVec, absKernelMatrix_apply, star_trivial, Finset.mul_sum]
    have hrew :
        (∑ t : Fin T, ∑ s : Fin T, z t * (powerLawKernel τ β |a t - a s| * z s)) =
          ∑ t : Fin T, ∑ s : Fin T, z t * z s * powerLawKernel τ β |a t - a s| := by
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => by ring
    rw [hrew]
    simp_rw [powerLawKernel_eq_gamma_integral hτ hβ (abs_nonneg _)]
    have hint_pair : ∀ t s : Fin T,
        IntegrableOn (fun r : ℝ =>
          (z t * z s) * (r ^ (β - 1) * Real.exp (-r) * Real.exp (-(r / τ) * |a t - a s|)))
          (Ioi 0) := by
      intro t s
      have hc : 0 < 1 + |a t - a s| / τ := by
        linarith [div_nonneg (abs_nonneg (a t - a s)) hτ.le]
      have hgamma_conv : IntegrableOn (fun u : ℝ => u ^ (β - 1) * Real.exp (-u)) (Ioi 0) :=
        (Real.GammaIntegral_convergent hβ).congr_fun
          (fun u _ => mul_comm _ _) measurableSet_Ioi
      have hint0 :
          IntegrableOn (fun r : ℝ => r ^ (β - 1) * Real.exp (-((1 + |a t - a s| / τ) * r)))
            (Ioi 0) := by
        have hcomp := (integrableOn_Ioi_comp_mul_left_iff
          (fun u : ℝ => u ^ (β - 1) * Real.exp (-u)) 0 hc).mpr
          (by simpa [mul_zero] using hgamma_conv)
        refine MeasureTheory.IntegrableOn.congr_fun
          (hcomp.const_mul ((1 + |a t - a s| / τ) ^ (β - 1))⁻¹)
          (fun r hr => ?_) measurableSet_Ioi
        have hrpos : 0 < r := mem_Ioi.mp hr
        rw [Real.mul_rpow hc.le hrpos.le]
        have hpow : (1 + |a t - a s| / τ) ^ (β - 1) ≠ 0 :=
          (Real.rpow_pos_of_pos hc (β - 1)).ne'
        field_simp [hpow]
      refine MeasureTheory.IntegrableOn.congr_fun
        (hint0.const_mul (z t * z s)) (fun r _ => ?_) measurableSet_Ioi
      rw [mul_assoc (r ^ (β - 1)), ← Real.exp_add]
      congr 3
      ring
    have hpull :
        (∑ t : Fin T, ∑ s : Fin T, z t * z s * ((Real.Gamma β)⁻¹ *
            ∫ r in Ioi (0 : ℝ),
              r ^ (β - 1) * Real.exp (-r) * Real.exp (-(r / τ) * |a t - a s|))) =
          (Real.Gamma β)⁻¹ * ∑ t : Fin T, ∑ s : Fin T,
            ∫ r in Ioi (0 : ℝ),
              (z t * z s) *
                (r ^ (β - 1) * Real.exp (-r) * Real.exp (-(r / τ) * |a t - a s|)) := by
      simp_rw [← integral_const_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
      ring
    rw [hpull]
    refine mul_nonneg (inv_nonneg.mpr (Real.Gamma_pos_of_pos hβ).le) ?_
    simp_rw [sum_integral_eq_integral_sum _ _ (fun s _ => hint_pair _ s)]
    rw [sum_integral_eq_integral_sum _ _ (fun t _ =>
      integrable_finset_sum_aux _ _ (fun s _ => hint_pair t s))]
    refine setIntegral_nonneg measurableSet_Ioi fun r hr => ?_
    have hrpos : 0 < r := mem_Ioi.mp hr
    have hquad :
        0 ≤ ∑ t : Fin T, ∑ s : Fin T, z t * z s * Real.exp (-(r / τ) * |a t - a s|) := by
      have hpsd := expKernelMatrix_posSemidef (div_pos hrpos hτ) a
      simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm] using
        hpsd.dotProduct_mulVec_nonneg z
    have hfactor :
        (∑ t : Fin T, ∑ s : Fin T,
            (z t * z s) * (r ^ (β - 1) * Real.exp (-r) * Real.exp (-(r / τ) * |a t - a s|))) =
          (r ^ (β - 1) * Real.exp (-r)) *
            (∑ t : Fin T, ∑ s : Fin T, z t * z s * Real.exp (-(r / τ) * |a t - a s|)) := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
      ring
    rw [hfactor]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hrpos.le _) (Real.exp_nonneg _)) hquad

/-- Lower-triangular causal temporal kernel matrix $\mathbf{K} \in \mathbb{R}^{T \times T}$:
$K_{ts} = k(a_t - a_s)$ for $s \le t$ and $0$ for $s > t$. -/
@[expose]
noncomputable def causalKernelMatrix (τ β : ℝ) (a : Fin T → ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  Matrix.of (fun t s => if s ≤ t then powerLawKernel τ β (a t - a s) else 0)

lemma causalKernelMatrix_def (τ β : ℝ) (a : Fin T → ℝ) :
    causalKernelMatrix τ β a =
      Matrix.of (fun t s => if s ≤ t then powerLawKernel τ β (a t - a s) else 0) :=
  rfl

@[simp]
lemma causalKernelMatrix_apply (τ β : ℝ) (a : Fin T → ℝ) (t s : Fin T) :
    causalKernelMatrix τ β a t s = if s ≤ t then powerLawKernel τ β (a t - a s) else 0 :=
  rfl

/-- Symmetrized temporal kernel matrix $\mathbf{G} = \frac{1}{2}(\mathbf{K} + \mathbf{K}^\top)$. -/
@[expose]
noncomputable def symKernelMatrix (τ β : ℝ) (a : Fin T → ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  (1 / 2 : ℝ) • (causalKernelMatrix τ β a + (causalKernelMatrix τ β a)ᵀ)

lemma symKernelMatrix_def (τ β : ℝ) (a : Fin T → ℝ) :
    symKernelMatrix τ β a =
      (1 / 2 : ℝ) • (causalKernelMatrix τ β a + (causalKernelMatrix τ β a)ᵀ) :=
  rfl

@[simp]
lemma symKernelMatrix_apply (τ β : ℝ) (a : Fin T → ℝ) (t s : Fin T) :
    symKernelMatrix τ β a t s =
      (1 / 2 : ℝ) *
        ((if s ≤ t then powerLawKernel τ β (a t - a s) else 0) +
         (if t ≤ s then powerLawKernel τ β (a s - a t) else 0)) := by
  simp [symKernelMatrix_def]

/-- **Section 3.3**: for nondecreasing dates $a_1 \le \dots \le a_T$, the symmetrized causal
kernel satisfies $\mathbf{G} = \frac{1}{2}(\mathbf{I}_T + \mathbf{H})$. -/
theorem symKernelMatrix_eq (τ β : ℝ) {a : Fin T → ℝ} (ha : Monotone a) :
    symKernelMatrix τ β a =
      (1 / 2 : ℝ) • ((1 : Matrix (Fin T) (Fin T) ℝ) + absKernelMatrix τ β a) := by
  ext t s
  simp only [symKernelMatrix_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
    absKernelMatrix_apply, smul_eq_mul]
  congr 1
  rcases lt_trichotomy s t with hst | rfl | hts
  · have hle : s ≤ t := le_of_lt hst
    have hnle : ¬ t ≤ s := not_le.mpr hst
    have habs : |a t - a s| = a t - a s := abs_of_nonneg (sub_nonneg.mpr (ha hle))
    simp [hle, hnle, ne_of_gt hst, habs]
  · simp
  · have hle : t ≤ s := le_of_lt hts
    have hnle : ¬ s ≤ t := not_le.mpr hts
    have habs : |a t - a s| = a s - a t := by
      rw [abs_sub_comm]
      exact abs_of_nonneg (sub_nonneg.mpr (ha hle))
    simp [hle, hnle, ne_of_lt hts, habs]

/-- **Section 3.3**: $\mathbf{G} \ge \frac{1}{2}\mathbf{I}_T$ in the Loewner positive
semidefinite order. -/
theorem symKernelMatrix_ge_half_one {τ β : ℝ} (hτ : 0 < τ) (hβ : 0 < β)
    {a : Fin T → ℝ} (ha : Monotone a) :
    (1 / 2 : ℝ) • (1 : Matrix (Fin T) (Fin T) ℝ) ≤ symKernelMatrix τ β a := by
  rw [Matrix.le_iff, symKernelMatrix_eq τ β ha]
  have hdiff :
      (1 / 2 : ℝ) • ((1 : Matrix (Fin T) (Fin T) ℝ) + absKernelMatrix τ β a) -
          (1 / 2 : ℝ) • (1 : Matrix (Fin T) (Fin T) ℝ) =
        (1 / 2 : ℝ) • absKernelMatrix τ β a := by
    rw [smul_add, add_sub_cancel_left]
  rw [hdiff]
  exact (absKernelMatrix_posSemidef hτ hβ a).smul (by norm_num)

/-- The symmetrized temporal kernel matrix $\mathbf{G}$ is positive semidefinite. -/
theorem symKernelMatrix_posSemidef {τ β : ℝ} (hτ : 0 < τ) (hβ : 0 < β)
    {a : Fin T → ℝ} (ha : Monotone a) :
    (symKernelMatrix τ β a).PosSemidef := by
  rw [symKernelMatrix_eq τ β ha]
  exact ((Matrix.PosSemidef.one).add (absKernelMatrix_posSemidef hτ hβ a)).smul (by norm_num)

end KernelMatrices

end Papers.arxiv_2609_04712
