module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladan Jaguzović, Đorđije Vujadinović,
   "Toeplitz operators on pluriharmonic Fock spaces", arXiv:2605.23256,
   https://arxiv.org/abs/2605.23256. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23256.FockBasis

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The Holomorphic Fock Projection $P_{p,\alpha}$ on $L_\alpha^p(\mathbb{C}^n)$

This module constructs and analyzes the holomorphic Fock projection $P_{p,\alpha}$ from
$L_\alpha^p(\mathbb{C}^n)$ ($1 \le p < \infty$, $\alpha > 0$) onto the holomorphic Fock space
$\mathcal{F}_\alpha^p(\mathbb{C}^n)$:

1. **Kernel integral operator `fockProjFun`**:
   $$(P_\alpha f)(z) = \int_{\mathbb{C}^n} f(w) e^{\langle w, z \rangle_\mathbb{C}/\alpha}
     \, \mathrm{d}\lambda_{2,\alpha}(w)
   = \frac{1}{(\pi\alpha)^n} \int_{\mathbb{C}^n} f(w) e^{\langle w, z \rangle_\mathbb{C}/\alpha}
     e^{-\|w\|^2/\alpha} \, \mathrm{d}A(w).$$
2. **Entire output & kernel domination**: for every $f \in L_\alpha^p$ ($1 \le p$), the kernel
   integrand and its $z$-derivative admit locally uniform integrable Gaussian bounds, so
   `fockProjFun α n f` is entire (`differentiable_fockProjFun`).
3. **$L_\alpha^p$-boundedness with norm $\le 2^n$**: completing the square in the exponent reduces
   $|P_\alpha f(z)| e^{-\|z\|^2/(2\alpha)}$ to $2^n$ times an average against a translated
   `gaussianMeasure α 1 n`, and Jensen's inequality plus Tonelli's theorem yield
   `‖P_{p,\alpha} f‖_{p,\alpha} \le 2^n ‖f‖_{p,\alpha}` (`eLpNorm_fockProjFun_le`, `fockProjCLM`,
   `norm_fockProjCLM_le`).
4. **Reproducing and anti-holomorphic annihilation identities**: `fockProjFun α n g = g` for
   entire $g \in L_\alpha^p$ and `fockProjFun α n (conj ∘ h) = 0` for entire $h \in L_\alpha^p$
   with $h(0) = 0$.

## Source correspondence

From `Pluriharmonic-Fock-spaces.tex`:

* Section 1 (`Introduction`, L94–98) and Section 2.4 (L266): $P_{p,\alpha} : L_\alpha^p \to
  \mathcal{F}_\alpha^p$ and $\|P_{p,\alpha}\| \le 2^n$.
-/

public section

noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology InnerProductSpace
open scoped Real ENNReal ComplexConjugate

namespace Papers.arxiv_2605_23256

/-! ### 1. Kernel Integral `fockProjFun` and Weighted Integrability -/

section KernelIntegrability

/-- Integral formula for the holomorphic Fock projection `P_α f` on `EuclideanSpace ℂ (Fin n)`. -/
@[expose] def fockProjFun (α : ℝ) (n : ℕ) (f : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  ∫ w, f w * Complex.exp (⟪w, z⟫_ℂ / (α : ℂ)) ∂gaussianMeasure α 2 n

theorem fockProjFun_def (α : ℝ) (n : ℕ) (f : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    fockProjFun α n f z =
      ∫ w, f w * Complex.exp (⟪w, z⟫_ℂ / (α : ℂ)) ∂gaussianMeasure α 2 n :=
  rfl

private lemma integrable_exp_neg_mul_norm_sq {c : ℝ} (hc : 0 < c) (n : ℕ) :
    Integrable (fun w : EuclideanSpace ℂ (Fin n) ↦ Real.exp (-c * ‖w‖ ^ 2)) volume := by
  have hα : 0 < 1 / (2 * c) := by positivity
  have : Fact (0 < 1 / (2 * c)) := ⟨hα⟩
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  have hint := (integrable_gaussianMeasure_iff hα one_pos n
    (f := fun _ : EuclideanSpace ℂ (Fin n) ↦ (1 : ℝ))).mp (integrable_const 1)
  refine hint.congr (ae_of_all _ fun w ↦ ?_)
  simp only [smul_eq_mul, mul_one]
  congr 1; field_simp

private lemma rpow_le_one_add_rpow {u p : ℝ} (hu : 0 ≤ u) (hp : 1 ≤ p) : u ≤ 1 + u ^ p := by
  rcases le_or_gt u 1 with hu1 | hu1
  · linarith [Real.rpow_nonneg hu p]
  · calc u = u ^ (1 : ℝ) := (Real.rpow_one u).symm
      _ ≤ u ^ p := Real.rpow_le_rpow_of_exponent_le hu1.le hp
      _ ≤ 1 + u ^ p := le_add_of_nonneg_left zero_le_one

private lemma integrable_weighted_of_memLp {α p : ℝ} (hα : 0 < α) (hp : 1 ≤ p) {n : ℕ}
    {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hm : MemLp f (ENNReal.ofReal p) (gaussianMeasure α p n)) :
    Integrable (fun w ↦ ‖f w‖ ^ p * Real.exp (-p * ‖w‖ ^ 2 / (2 * α))) volume ∧
      AEStronglyMeasurable (fun w ↦ ‖f w‖ * Real.exp (-‖w‖ ^ 2 / (2 * α))) volume := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hmw := (memLp_gaussianMeasure_iff_weighted hα hp0).mp hm
  have hm_vol : AEStronglyMeasurable f volume :=
    hm.aestronglyMeasurable.mono_ac (volume_absolutelyContinuous_gaussianMeasure hα hp0 n)
  have hexp_cont : Continuous (fun w : EuclideanSpace ℂ (Fin n) ↦
      Real.exp (-‖w‖ ^ 2 / (2 * α))) := by fun_prop
  have hpow_int : Integrable (fun w ↦ ‖f w‖ ^ p * Real.exp (-p * ‖w‖ ^ 2 / (2 * α))) volume := by
    have heq : (fun w : EuclideanSpace ℂ (Fin n) ↦
        ‖f w‖ ^ p * Real.exp (-p * ‖w‖ ^ 2 / (2 * α))) =
        fun w ↦ ‖f w * ((Real.exp (-‖w‖ ^ 2 / (2 * α)) : ℝ) : ℂ)‖ ^ p := by
      ext w
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
        Real.mul_rpow (norm_nonneg _) (Real.exp_nonneg _), ← Real.exp_mul]
      congr 2; ring
    rw [heq]
    have hfin := hmw.eLpNorm_lt_top
    have hpne : ENNReal.ofReal p ≠ 0 := by simpa using hp0
    have hptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
    have hpow_lt : eLpNorm (fun w ↦ f w * ((Real.exp (-‖w‖ ^ 2 / (2 * α)) : ℝ) : ℂ))
        (ENNReal.ofReal p) volume ^ p < ∞ := ENNReal.rpow_lt_top_of_nonneg hp0.le hfin.ne
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne hptop hmw.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le, one_div, ← ENNReal.rpow_mul, inv_mul_cancel₀ hp0.ne',
      ENNReal.rpow_one] at hpow_lt
    refine ⟨((hm_vol.norm.aemeasurable.mul hexp_cont.aemeasurable).pow_const p).aestronglyMeasurable
      |>.congr (ae_of_all _ fun w ↦ by
        simp only [Pi.mul_apply, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_nonneg _)]), ?_⟩
    rw [HasFiniteIntegral]
    refine lt_of_le_of_lt (lintegral_mono fun w ↦ ?_) hpow_lt
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]
  exact ⟨hpow_int, (hm_vol.norm.aemeasurable.mul hexp_cont.aemeasurable).aestronglyMeasurable⟩

private lemma integrable_weighted_exp_mul_norm_le {α p : ℝ} (hα : 0 < α) (hp : 1 ≤ p)
    (R : ℝ) {n : ℕ} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hm : MemLp f (ENNReal.ofReal p) (gaussianMeasure α p n)) :
    Integrable (fun w ↦ (1 + ‖w‖ / α) * (‖f w‖ * Real.exp (R * ‖w‖ / α - ‖w‖ ^ 2 / α)))
      volume := by
  obtain ⟨hpow_int, hfw_meas⟩ := integrable_weighted_of_memLp hα hp hm
  have hexp_int : Integrable (fun w : EuclideanSpace ℂ (Fin n) ↦
      Real.exp (-(1 / (8 * α)) * ‖w‖ ^ 2)) volume :=
    integrable_exp_neg_mul_norm_sq (by positivity) n
  let C₀ : ℝ := 9 * Real.exp (R ^ 2 / α + 1 / (8 * α))
  have hC₀ : 0 ≤ C₀ := by positivity
  have hbound : ∀ w : EuclideanSpace ℂ (Fin n),
      (1 + ‖w‖ / α) * (‖f w‖ * Real.exp (R * ‖w‖ / α - ‖w‖ ^ 2 / α)) ≤
        C₀ * (Real.exp (-(1 / (8 * α)) * ‖w‖ ^ 2) +
          ‖f w‖ ^ p * Real.exp (-p * ‖w‖ ^ 2 / (2 * α))) := fun w ↦ by
    have hpoly : 1 + ‖w‖ / α ≤ 9 * Real.exp ((‖w‖ ^ 2 + 1) / (8 * α)) := by
      have hw : 0 ≤ ‖w‖ := norm_nonneg w
      have hsq : 0 ≤ (‖w‖ - 1) ^ 2 := sq_nonneg _
      have h1 : ‖w‖ / α ≤ (‖w‖ ^ 2 + 1) / α := div_le_div_of_nonneg_right (by nlinarith) hα.le
      have h2 : (‖w‖ ^ 2 + 1) / α = 8 * ((‖w‖ ^ 2 + 1) / (8 * α)) := by field_simp
      have h3 : 1 + ‖w‖ / α ≤ 9 * ((‖w‖ ^ 2 + 1) / (8 * α) + 1) := by
        nlinarith [show 0 ≤ (‖w‖ ^ 2 + 1) / (8 * α) by positivity]
      exact h3.trans (mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp ((‖w‖ ^ 2 + 1) / (8 * α))]) (by norm_num))
    have hquad : R * ‖w‖ / α - ‖w‖ ^ 2 / (2 * α) ≤ R ^ 2 / α - ‖w‖ ^ 2 / (4 * α) := by
      have hsq : 0 ≤ (‖w‖ / 2 - R) ^ 2 := sq_nonneg _
      have hsub : R * ‖w‖ - ‖w‖ ^ 2 / 4 ≤ R ^ 2 := by linarith
      have : R * ‖w‖ / α - ‖w‖ ^ 2 / (2 * α) - (R ^ 2 / α - ‖w‖ ^ 2 / (4 * α)) =
          (R * ‖w‖ - ‖w‖ ^ 2 / 4 - R ^ 2) / α := by ring
      linarith [div_nonpos_of_nonpos_of_nonneg (by linarith : R * ‖w‖ - ‖w‖ ^ 2 / 4 - R ^ 2 ≤ 0)
        hα.le]
    have hexp_eq : Real.exp (R * ‖w‖ / α - ‖w‖ ^ 2 / α) =
        Real.exp (-‖w‖ ^ 2 / (2 * α)) * Real.exp (R * ‖w‖ / α - ‖w‖ ^ 2 / (2 * α)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_comb : Real.exp ((‖w‖ ^ 2 + 1) / (8 * α)) *
        Real.exp (R * ‖w‖ / α - ‖w‖ ^ 2 / (2 * α)) ≤
        Real.exp (R ^ 2 / α + 1 / (8 * α)) * Real.exp (-(1 / (8 * α)) * ‖w‖ ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      linarith [show (‖w‖ ^ 2 + 1) / (8 * α) + (R * ‖w‖ / α - ‖w‖ ^ 2 / (2 * α)) =
          R * ‖w‖ / α - ‖w‖ ^ 2 / (2 * α) + ‖w‖ ^ 2 / (8 * α) + 1 / (8 * α) by ring,
        show R ^ 2 / α + 1 / (8 * α) + -(1 / (8 * α)) * ‖w‖ ^ 2 =
          (R ^ 2 / α - ‖w‖ ^ 2 / (4 * α)) + ‖w‖ ^ 2 / (8 * α) + 1 / (8 * α) by ring]
    have hprod_ge : (1 + ‖w‖ / α) * Real.exp (R * ‖w‖ / α - ‖w‖ ^ 2 / α) ≤
        C₀ * Real.exp (-(1 / (8 * α)) * ‖w‖ ^ 2) * Real.exp (-‖w‖ ^ 2 / (2 * α)) := by
      calc (1 + ‖w‖ / α) * Real.exp (R * ‖w‖ / α - ‖w‖ ^ 2 / α)
          ≤ (9 * Real.exp ((‖w‖ ^ 2 + 1) / (8 * α))) *
              (Real.exp (-‖w‖ ^ 2 / (2 * α)) * Real.exp (R * ‖w‖ / α - ‖w‖ ^ 2 / (2 * α))) := by
              rw [hexp_eq]; exact mul_le_mul_of_nonneg_right hpoly (by positivity)
        _ = 9 * (Real.exp ((‖w‖ ^ 2 + 1) / (8 * α)) *
              Real.exp (R * ‖w‖ / α - ‖w‖ ^ 2 / (2 * α))) * Real.exp (-‖w‖ ^ 2 / (2 * α)) := by
              ring
        _ ≤ 9 * (Real.exp (R ^ 2 / α + 1 / (8 * α)) *
              Real.exp (-(1 / (8 * α)) * ‖w‖ ^ 2)) * Real.exp (-‖w‖ ^ 2 / (2 * α)) := by
              gcongr
        _ = C₀ * Real.exp (-(1 / (8 * α)) * ‖w‖ ^ 2) * Real.exp (-‖w‖ ^ 2 / (2 * α)) := by
              dsimp [C₀]; ring
    set u := ‖f w‖ * Real.exp (-‖w‖ ^ 2 / (2 * α))
    have hu_nn : 0 ≤ u := mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    have hu_le : u ≤ 1 + u ^ p := rpow_le_one_add_rpow hu_nn hp
    have hu_pow : u ^ p = ‖f w‖ ^ p * Real.exp (-p * ‖w‖ ^ 2 / (2 * α)) := by
      dsimp [u]
      rw [Real.mul_rpow (norm_nonneg _) (Real.exp_nonneg _), ← Real.exp_mul]
      congr 2; ring
    have hexp_le1 : Real.exp (-(1 / (8 * α)) * ‖w‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (by positivity)) (sq_nonneg _))
    calc (1 + ‖w‖ / α) * (‖f w‖ * Real.exp (R * ‖w‖ / α - ‖w‖ ^ 2 / α))
        = ((1 + ‖w‖ / α) * Real.exp (R * ‖w‖ / α - ‖w‖ ^ 2 / α)) * ‖f w‖ := by ring
      _ ≤ (C₀ * Real.exp (-(1 / (8 * α)) * ‖w‖ ^ 2) * Real.exp (-‖w‖ ^ 2 / (2 * α))) * ‖f w‖ :=
            mul_le_mul_of_nonneg_right hprod_ge (norm_nonneg _)
      _ = C₀ * Real.exp (-(1 / (8 * α)) * ‖w‖ ^ 2) * u := by dsimp [u]; ring
      _ ≤ C₀ * Real.exp (-(1 / (8 * α)) * ‖w‖ ^ 2) * (1 + u ^ p) := by gcongr
      _ = C₀ * (Real.exp (-(1 / (8 * α)) * ‖w‖ ^ 2) +
            Real.exp (-(1 / (8 * α)) * ‖w‖ ^ 2) * u ^ p) := by ring
      _ ≤ C₀ * (Real.exp (-(1 / (8 * α)) * ‖w‖ ^ 2) + 1 * u ^ p) := by gcongr
      _ = C₀ * (Real.exp (-(1 / (8 * α)) * ‖w‖ ^ 2) +
            ‖f w‖ ^ p * Real.exp (-p * ‖w‖ ^ 2 / (2 * α))) := by rw [one_mul, hu_pow]
  have hmeas : AEStronglyMeasurable (fun w : EuclideanSpace ℂ (Fin n) ↦
      (1 + ‖w‖ / α) * (‖f w‖ * Real.exp (R * ‖w‖ / α - ‖w‖ ^ 2 / α))) volume := by
    have heq : (fun w : EuclideanSpace ℂ (Fin n) ↦
        (1 + ‖w‖ / α) * (‖f w‖ * Real.exp (R * ‖w‖ / α - ‖w‖ ^ 2 / α))) =
        fun w ↦ (1 + ‖w‖ / α) * Real.exp (R * ‖w‖ / α - ‖w‖ ^ 2 / (2 * α)) *
          (‖f w‖ * Real.exp (-‖w‖ ^ 2 / (2 * α))) := by
      ext w
      have h1 : Real.exp (R * ‖w‖ / α - ‖w‖ ^ 2 / α) =
          Real.exp (R * ‖w‖ / α - ‖w‖ ^ 2 / (2 * α)) * Real.exp (-‖w‖ ^ 2 / (2 * α)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h1]; ring
    rw [heq]
    exact (by fun_prop : Continuous fun w : EuclideanSpace ℂ (Fin n) ↦
      (1 + ‖w‖ / α) * Real.exp (R * ‖w‖ / α - ‖w‖ ^ 2 / (2 * α))).aestronglyMeasurable.mul
      hfw_meas
  refine (hexp_int.add hpow_int |>.const_mul C₀).mono' hmeas (ae_of_all _ fun w ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact hbound w

private lemma integrable_kernel_bound {α p : ℝ} (hα : 0 < α) (hp : 1 ≤ p) (R : ℝ)
    {n : ℕ} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hm : MemLp f (ENNReal.ofReal p) (gaussianMeasure α p n)) :
    Integrable (fun w ↦ (1 + ‖w‖ / α) * (‖f w‖ * Real.exp (R * ‖w‖ / α)))
      (gaussianMeasure α 2 n) := by
  rw [integrable_gaussianMeasure_iff hα two_pos n]
  exact (integrable_weighted_exp_mul_norm_le hα hp R hm).congr (ae_of_all _ fun w ↦ by
    simp only [smul_eq_mul]
    rw [show Real.exp (R * ‖w‖ / α - ‖w‖ ^ 2 / α) =
        Real.exp (-2 * ‖w‖ ^ 2 / (2 * α)) * Real.exp (R * ‖w‖ / α) by
      rw [← Real.exp_add]; congr 1; ring]
    ring)

/-- For `f ∈ L^p_α(ℂⁿ)` (`1 ≤ p`, `0 < α`) and every `z : EuclideanSpace ℂ (Fin n)`, the Fock
projection integrand `w ↦ f w * exp (⟪w, z⟫_ℂ / α)` is integrable wrt `gaussianMeasure α 2 n`. -/
theorem integrable_fockProjKernel_of_memLp {α p : ℝ} (hα : 0 < α) (hp : 1 ≤ p) {n : ℕ}
    {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hm : MemLp f (ENNReal.ofReal p) (gaussianMeasure α p n)) (z : EuclideanSpace ℂ (Fin n)) :
    Integrable (fun w ↦ f w * Complex.exp (⟪w, z⟫_ℂ / (α : ℂ))) (gaussianMeasure α 2 n) := by
  have hint := integrable_kernel_bound hα hp ‖z‖ hm
  have hm_gauss : AEStronglyMeasurable f (gaussianMeasure α 2 n) :=
    (hm.aestronglyMeasurable.mono_ac (volume_absolutelyContinuous_gaussianMeasure hα
      (zero_lt_one.trans_le hp) n)).mono_ac (withDensity_absolutelyContinuous _ _)
  refine hint.mono' (hm_gauss.mul (by fun_prop)) (ae_of_all _ fun w ↦ ?_)
  rw [norm_mul, Complex.norm_exp]
  have hre : (⟪w, z⟫_ℂ / (α : ℂ)).re ≤ ‖z‖ * ‖w‖ / α := by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, ← div_eq_mul_inv]
    refine div_le_div_of_nonneg_right ?_ hα.le
    calc (⟪w, z⟫_ℂ).re ≤ ‖⟪w, z⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖w‖ * ‖z‖ := norm_inner_le_norm w z
      _ = ‖z‖ * ‖w‖ := mul_comm _ _
  calc ‖f w‖ * Real.exp (⟪w, z⟫_ℂ / (α : ℂ)).re
      ≤ ‖f w‖ * Real.exp (‖z‖ * ‖w‖ / α) := by gcongr
    _ ≤ (1 + ‖w‖ / α) * (‖f w‖ * Real.exp (‖z‖ * ‖w‖ / α)) :=
        le_mul_of_one_le_left (by positivity) (by linarith [div_nonneg (norm_nonneg w) hα.le])

end KernelIntegrability

/-! ### 2. Entire Regularity and $L_\alpha^p$ Boundedness ($‖P_{p,\alpha}‖ \le 2^n$) -/

section EntireAndBounded

/-- For every `f ∈ L^p_α(ℂⁿ)` (`1 ≤ p`, `0 < α`), `fockProjFun α n f` is entire. -/
theorem differentiable_fockProjFun {α p : ℝ} (hα : 0 < α) (hp : 1 ≤ p) {n : ℕ}
    {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hm : MemLp f (ENNReal.ofReal p) (gaussianMeasure α p n)) :
    Differentiable ℂ (fockProjFun α n f) := by
  intro z₀
  set R : ℝ := ‖z₀‖ + 1
  let F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) → ℂ :=
    fun z w ↦ f w * Complex.exp (⟪w, z⟫_ℂ / (α : ℂ))
  let F' : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) →
      EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ :=
    fun z w ↦ (f w * Complex.exp (⟪w, z⟫_ℂ / (α : ℂ))) • ((α : ℂ)⁻¹ • innerSL ℂ w)
  let bound : EuclideanSpace ℂ (Fin n) → ℝ :=
    fun w ↦ (1 + ‖w‖ / α) * (‖f w‖ * Real.exp (R * ‖w‖ / α))
  have hbound_int : Integrable bound (gaussianMeasure α 2 n) :=
    integrable_kernel_bound hα hp R hm
  have hdiff : ∀ (w : EuclideanSpace ℂ (Fin n)) (z : EuclideanSpace ℂ (Fin n)),
      HasFDerivAt (F · w) (F' z w) z := fun w z ↦ by
    have hl : HasFDerivAt (fun x : EuclideanSpace ℂ (Fin n) ↦ ⟪w, x⟫_ℂ / (α : ℂ))
        ((α : ℂ)⁻¹ • innerSL ℂ w) z := by
      have hid := (innerSL ℂ w).hasFDerivAt (x := z)
      simpa only [div_eq_inv_mul, innerSL_apply_apply] using hid.const_mul (α : ℂ)⁻¹
    refine (hl.cexp.const_mul (f w)).congr_fderiv ?_
    ext v
    simp [F', smul_eq_mul, mul_assoc]
  have hm_gauss : AEStronglyMeasurable f (gaussianMeasure α 2 n) :=
    (hm.aestronglyMeasurable.mono_ac (volume_absolutelyContinuous_gaussianMeasure hα
      (zero_lt_one.trans_le hp) n)).mono_ac (withDensity_absolutelyContinuous _ _)
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) (gaussianMeasure α 2 n) :=
    Eventually.of_forall fun z ↦ hm_gauss.mul (by fun_prop)
  have hF'_meas : AEStronglyMeasurable (F' z₀) (gaussianMeasure α 2 n) := by
    have hcont : Continuous (fun w : EuclideanSpace ℂ (Fin n) ↦
        Complex.exp (⟪w, z₀⟫_ℂ / (α : ℂ)) • ((α : ℂ)⁻¹ • innerSL ℂ w)) :=
      (((continuous_id.inner continuous_const).div_const _).cexp).smul
        ((innerSL ℂ : EuclideanSpace ℂ (Fin n) →L⋆[ℂ] _).continuous.const_smul (α : ℂ)⁻¹)
    exact (hm_gauss.smul hcont.aestronglyMeasurable).congr (ae_of_all _ fun w ↦ by
      ext v; simp [F', smul_eq_mul, mul_assoc])
  have h_bound : ∀ᵐ w ∂gaussianMeasure α 2 n, ∀ z ∈ ball z₀ 1, ‖F' z w‖ ≤ bound w :=
    ae_of_all _ fun w z hz ↦ by
      have hzR : ‖z‖ ≤ R := (norm_le_insert' z z₀).trans (by
        have := mem_ball.mp hz; rw [dist_eq_norm] at this; dsimp [R]; linarith)
      have hre : (⟪w, z⟫_ℂ / (α : ℂ)).re ≤ R * ‖w‖ / α := by
        rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, ← div_eq_mul_inv]
        refine div_le_div_of_nonneg_right ?_ hα.le
        calc (⟪w, z⟫_ℂ).re ≤ ‖⟪w, z⟫_ℂ‖ := Complex.re_le_norm _
          _ ≤ ‖w‖ * ‖z‖ := norm_inner_le_norm w z
          _ = ‖z‖ * ‖w‖ := mul_comm _ _
          _ ≤ R * ‖w‖ := mul_le_mul_of_nonneg_right hzR (norm_nonneg _)
      have hinner_norm : ‖innerSL ℂ w‖ ≤ ‖w‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg w) fun v ↦ by
          simpa [innerSL_apply_apply] using norm_inner_le_norm w v
      dsimp [F', bound]
      rw [norm_smul, norm_mul, Complex.norm_exp, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hα.le, ← div_eq_inv_mul]
      calc ‖f w‖ * Real.exp (⟪w, z⟫_ℂ / (α : ℂ)).re * (‖innerSL ℂ w‖ / α)
          ≤ ‖f w‖ * Real.exp (R * ‖w‖ / α) * (‖w‖ / α) := by gcongr
        _ ≤ ‖f w‖ * Real.exp (R * ‖w‖ / α) * (1 + ‖w‖ / α) := by gcongr; linarith
        _ = (1 + ‖w‖ / α) * (‖f w‖ * Real.exp (R * ‖w‖ / α)) := by ring
  exact (hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds z₀ one_pos) hF_meas
    (integrable_fockProjKernel_of_memLp hα hp hm z₀) hF'_meas h_bound hbound_int
    (ae_of_all _ fun w z _ ↦ hdiff w z)).differentiableAt

private lemma integrable_shift_rpow_gaussianMeasure {α p : ℝ} (hα : 0 < α) (hp : 1 ≤ p) {n : ℕ}
    {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hm : MemLp f (ENNReal.ofReal p) (gaussianMeasure α p n))
    (z : EuclideanSpace ℂ (Fin n)) :
    Integrable (fun u ↦ (‖f (z + u)‖ * Real.exp (-‖z + u‖ ^ 2 / (2 * α))) ^ p)
      (gaussianMeasure α 1 n) := by
  have : Fact (0 < α) := ⟨hα⟩
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  obtain ⟨hpow_int, hfw_meas⟩ := integrable_weighted_of_memLp hα hp hm
  set F : EuclideanSpace ℂ (Fin n) → ℝ := fun w ↦ ‖f w‖ * Real.exp (-‖w‖ ^ 2 / (2 * α))
  rw [integrable_gaussianMeasure_iff hα one_pos n]
  have hshift : Integrable (fun u ↦ F (z + u) ^ p) volume := by
    have hvol_eq : (fun u ↦ F (z + u) ^ p) =
        fun u ↦ ‖f (z + u)‖ ^ p * Real.exp (-p * ‖z + u‖ ^ 2 / (2 * α)) := by
      ext u; dsimp [F]
      rw [Real.mul_rpow (norm_nonneg _) (Real.exp_nonneg _), ← Real.exp_mul]
      congr 2; ring
    rw [hvol_eq]
    exact ((measurePreserving_add_left volume z).integrable_comp_emb
      (Homeomorph.addLeft z).measurableEmbedding).mpr hpow_int
  refine hshift.mono' ((by fun_prop : Continuous fun u : EuclideanSpace ℂ (Fin n) ↦
      Real.exp (-1 * ‖u‖ ^ 2 / (2 * α))).aestronglyMeasurable.smul
      ((hfw_meas.comp_quasiMeasurePreserving
        (measurePreserving_add_left volume z).quasiMeasurePreserving).aemeasurable.pow_const
        p).aestronglyMeasurable) (ae_of_all _ fun u ↦ ?_)
  have hFu : 0 ≤ F (z + u) := mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
  rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg hFu _))]
  have hexp1 : Real.exp (-1 * ‖u‖ ^ 2 / (2 * α)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)) (by positivity))
  exact mul_le_of_le_one_left (Real.rpow_nonneg hFu _) hexp1

private lemma fockProjFun_pointwise_le {α p : ℝ} (hα : 0 < α) (hp : 1 ≤ p) {n : ℕ}
    {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hm : MemLp f (ENNReal.ofReal p) (gaussianMeasure α p n))
    (z : EuclideanSpace ℂ (Fin n)) :
    ‖fockProjFun α n f z‖ ^ p * Real.exp (-p * ‖z‖ ^ 2 / (2 * α)) ≤
      ((2 : ℝ) ^ n) ^ p *
        ∫ u, (‖f (z + u)‖ * Real.exp (-‖z + u‖ ^ 2 / (2 * α))) ^ p ∂gaussianMeasure α 1 n := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have : Fact (0 < α) := ⟨hα⟩
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  obtain ⟨_, hfw_meas⟩ := integrable_weighted_of_memLp hα hp hm
  set F : EuclideanSpace ℂ (Fin n) → ℝ := fun w ↦ ‖f w‖ * Real.exp (-‖w‖ ^ 2 / (2 * α))
  have hF_shift_pow_int : Integrable (fun u ↦ F (z + u) ^ p) (gaussianMeasure α 1 n) :=
    integrable_shift_rpow_gaussianMeasure hα hp hm z
  have hF_shift_meas : AEStronglyMeasurable (fun u ↦ F (z + u)) (gaussianMeasure α 1 n) :=
    (hfw_meas.comp_quasiMeasurePreserving
      (measurePreserving_add_left volume z).quasiMeasurePreserving).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hF_shift_int : Integrable (fun u ↦ F (z + u)) (gaussianMeasure α 1 n) := by
    refine ((integrable_const (1 : ℝ)).add hF_shift_pow_int).mono' hF_shift_meas
      (ae_of_all _ fun u ↦ ?_)
    have hFu : 0 ≤ F (z + u) := mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    rw [Real.norm_of_nonneg hFu]
    exact rpow_le_one_add_rpow hFu hp
  have hpt_le : ‖fockProjFun α n f z‖ * Real.exp (-‖z‖ ^ 2 / (2 * α)) ≤
      (2 : ℝ) ^ n * ∫ u, F (z + u) ∂gaussianMeasure α 1 n := by
    rw [fockProjFun_def, integral_gaussianMeasure hα two_pos n, Complex.real_smul,
      show (2 / (2 * Real.pi * α)) ^ n = (2 : ℝ) ^ n * (1 / (2 * Real.pi * α)) ^ n by
        rw [← mul_pow]; congr 1; ring]
    have hnorm_int : ‖∫ w, Real.exp (-2 * ‖w‖ ^ 2 / (2 * α)) •
        (f w * Complex.exp (⟪w, z⟫_ℂ / (α : ℂ)))‖ ≤
        ∫ w, ‖f w‖ * Real.exp (-‖w‖ ^ 2 / α + (⟪w, z⟫_ℂ / (α : ℂ)).re) := by
      refine (norm_integral_le_integral_norm _).trans_eq
        (integral_congr_ae (ae_of_all _ fun w ↦ ?_))
      dsimp only
      rw [Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
        norm_mul, Complex.norm_exp, mul_left_comm, ← Real.exp_add]
      congr 2; ring
    have hshift_eq : (∫ w, ‖f w‖ * Real.exp (-‖w‖ ^ 2 / α + (⟪w, z⟫_ℂ / (α : ℂ)).re)) *
        Real.exp (-‖z‖ ^ 2 / (2 * α)) =
        ∫ u, F (z + u) * Real.exp (-1 * ‖u‖ ^ 2 / (2 * α)) := by
      rw [← integral_mul_const, ← integral_add_left_eq_self _ z]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      have hre : (⟪z + u, z⟫_ℂ / (α : ℂ)).re = (‖z‖ ^ 2 + (⟪u, z⟫_ℂ).re) / α := by
        rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, ← div_eq_mul_inv, inner_add_left]
        simp only [Complex.add_re, inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap,
          ← Complex.ofReal_pow, Complex.ofReal_re]
      have hsq : ‖z + u‖ ^ 2 = ‖z‖ ^ 2 + 2 * (⟪u, z⟫_ℂ).re + ‖u‖ ^ 2 := by
        rw [norm_add_sq (𝕜 := ℂ) z u, ← inner_conj_symm u z, RCLike.re_to_complex, Complex.conj_re]
      dsimp [F]
      rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add, hre]
      congr 2; rw [hsq]; ring
    have hgauss1 : ∫ u, F (z + u) ∂gaussianMeasure α 1 n =
        (1 / (2 * Real.pi * α)) ^ n * ∫ u, Real.exp (-1 * ‖u‖ ^ 2 / (2 * α)) * F (z + u) := by
      rw [integral_gaussianMeasure hα one_pos n, smul_eq_mul]; rfl
    have htrans_comm : ∫ u, Real.exp (-1 * ‖u‖ ^ 2 / (2 * α)) * F (z + u) =
        ∫ u, F (z + u) * Real.exp (-1 * ‖u‖ ^ 2 / (2 * α)) :=
      integral_congr_ae (ae_of_all _ fun u ↦ mul_comm _ _)
    calc ‖((((2 : ℝ) ^ n * (1 / (2 * Real.pi * α)) ^ n : ℝ) : ℂ) *
          ∫ w, Real.exp (-2 * ‖w‖ ^ 2 / (2 * α)) •
            (f w * Complex.exp (⟪w, z⟫_ℂ / (α : ℂ))))‖ * Real.exp (-‖z‖ ^ 2 / (2 * α))
        = (2 : ℝ) ^ n * (1 / (2 * Real.pi * α)) ^ n *
            (‖∫ w, Real.exp (-2 * ‖w‖ ^ 2 / (2 * α)) •
              (f w * Complex.exp (⟪w, z⟫_ℂ / (α : ℂ)))‖ * Real.exp (-‖z‖ ^ 2 / (2 * α))) := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; ring
      _ ≤ (2 : ℝ) ^ n * (1 / (2 * Real.pi * α)) ^ n *
            ((∫ w, ‖f w‖ * Real.exp (-‖w‖ ^ 2 / α + (⟪w, z⟫_ℂ / (α : ℂ)).re)) *
              Real.exp (-‖z‖ ^ 2 / (2 * α))) := by gcongr
      _ = (2 : ℝ) ^ n * ∫ u, F (z + u) ∂gaussianMeasure α 1 n := by
            rw [hshift_eq, hgauss1, htrans_comm]; ring
  have hjensen : (∫ u, F (z + u) ∂gaussianMeasure α 1 n) ^ p ≤
      ∫ u, F (z + u) ^ p ∂gaussianMeasure α 1 n :=
    (convexOn_rpow hp).map_integral_le
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp0.le) isClosed_Ici
      (ae_of_all _ fun u ↦ mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
      hF_shift_int hF_shift_pow_int
  have hlhs_eq : ‖fockProjFun α n f z‖ ^ p * Real.exp (-p * ‖z‖ ^ 2 / (2 * α)) =
      (‖fockProjFun α n f z‖ * Real.exp (-‖z‖ ^ 2 / (2 * α))) ^ p := by
    rw [Real.mul_rpow (norm_nonneg _) (Real.exp_nonneg _), ← Real.exp_mul]
    congr 2; ring
  calc ‖fockProjFun α n f z‖ ^ p * Real.exp (-p * ‖z‖ ^ 2 / (2 * α))
      = (‖fockProjFun α n f z‖ * Real.exp (-‖z‖ ^ 2 / (2 * α))) ^ p := hlhs_eq
    _ ≤ ((2 : ℝ) ^ n * ∫ u, F (z + u) ∂gaussianMeasure α 1 n) ^ p :=
          Real.rpow_le_rpow (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) hpt_le hp0.le
    _ = ((2 : ℝ) ^ n) ^ p * (∫ u, F (z + u) ∂gaussianMeasure α 1 n) ^ p :=
          Real.mul_rpow (by positivity)
            (integral_nonneg fun u ↦ mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
    _ ≤ ((2 : ℝ) ^ n) ^ p * ∫ u, F (z + u) ^ p ∂gaussianMeasure α 1 n := by gcongr

/-- Explicit $L_\alpha^p$-boundedness of `fockProjFun` with operator constant at most `2 ^ n` for
every `1 ≤ p < ∞` and `0 < α`. -/
theorem eLpNorm_fockProjFun_le {α p : ℝ} (hα : 0 < α) (hp : 1 ≤ p) {n : ℕ}
    {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hm : MemLp f (ENNReal.ofReal p) (gaussianMeasure α p n)) :
    eLpNorm (fockProjFun α n f) (ENNReal.ofReal p) (gaussianMeasure α p n) ≤
      ENNReal.ofReal ((2 : ℝ) ^ n) * eLpNorm f (ENNReal.ofReal p) (gaussianMeasure α p n) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have : Fact (0 < α) := ⟨hα⟩
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  have hdiff := differentiable_fockProjFun hα hp hm
  have hPmeas : AEStronglyMeasurable (fockProjFun α n f) (gaussianMeasure α p n) :=
    hdiff.continuous.aestronglyMeasurable
  have hf_meas : AEStronglyMeasurable f (gaussianMeasure α p n) := hm.aestronglyMeasurable
  have hf_vol : AEStronglyMeasurable f volume :=
    hf_meas.mono_ac (volume_absolutelyContinuous_gaussianMeasure hα hp0 n)
  let F : EuclideanSpace ℂ (Fin n) → ℝ := fun w ↦ ‖f w‖ * Real.exp (-‖w‖ ^ 2 / (2 * α))
  let f₀ : EuclideanSpace ℂ (Fin n) → ℂ := hf_vol.mk f
  have hf₀_meas : Measurable f₀ := hf_vol.stronglyMeasurable_mk.measurable
  have hf₀_ae : f =ᵐ[volume] f₀ := hf_vol.ae_eq_mk
  let F₀ : EuclideanSpace ℂ (Fin n) → ℝ := fun w ↦ ‖f₀ w‖ * Real.exp (-‖w‖ ^ 2 / (2 * α))
  have hF₀_meas : Measurable F₀ := hf₀_meas.norm.mul (by fun_prop)
  have hlint : ∫⁻ z, ENNReal.ofReal (‖fockProjFun α n f z‖ ^ p *
      Real.exp (-p * ‖z‖ ^ 2 / (2 * α))) ≤
      ENNReal.ofReal (((2 : ℝ) ^ n) ^ p) *
        ∫⁻ w, ENNReal.ofReal (‖f w‖ ^ p * Real.exp (-p * ‖w‖ ^ 2 / (2 * α))) := by
    have hstep1 : ∀ z, ENNReal.ofReal (‖fockProjFun α n f z‖ ^ p *
        Real.exp (-p * ‖z‖ ^ 2 / (2 * α))) ≤
        ENNReal.ofReal (((2 : ℝ) ^ n) ^ p) *
          ∫⁻ u, ENNReal.ofReal (F₀ (z + u) ^ p) ∂gaussianMeasure α 1 n := fun z ↦ by
      have hpw := fockProjFun_pointwise_le hα hp hm z
      have hle := ENNReal.ofReal_le_ofReal hpw
      conv_rhs at hle => rw [ENNReal.ofReal_mul (by positivity)]
      refine hle.trans_eq ?_
      congr 1
      have hF_ae : (fun u ↦ F (z + u) ^ p) =ᵐ[gaussianMeasure α 1 n] fun u ↦ F₀ (z + u) ^ p := by
        have hvol_ae : (fun u ↦ f (z + u)) =ᵐ[volume] fun u ↦ f₀ (z + u) :=
          (measurePreserving_add_left volume z).quasiMeasurePreserving.ae_eq_comp hf₀_ae
        filter_upwards [(withDensity_absolutelyContinuous _ _) hvol_ae] with u hu
        dsimp [F, F₀]; rw [hu]
      have hF₀_int : Integrable (fun u ↦ F₀ (z + u) ^ p) (gaussianMeasure α 1 n) :=
        (integrable_shift_rpow_gaussianMeasure hα hp hm z).congr hF_ae
      rw [integral_congr_ae hF_ae,
        ofReal_integral_eq_lintegral_ofReal hF₀_int
          (ae_of_all _ fun u ↦ Real.rpow_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) p)]
    calc ∫⁻ z, ENNReal.ofReal (‖fockProjFun α n f z‖ ^ p * Real.exp (-p * ‖z‖ ^ 2 / (2 * α)))
        ≤ ∫⁻ z, ENNReal.ofReal (((2 : ℝ) ^ n) ^ p) *
            ∫⁻ u, ENNReal.ofReal (F₀ (z + u) ^ p) ∂gaussianMeasure α 1 n :=
            lintegral_mono hstep1
      _ = ENNReal.ofReal (((2 : ℝ) ^ n) ^ p) *
            ∫⁻ z, ∫⁻ u, ENNReal.ofReal (F₀ (z + u) ^ p) ∂gaussianMeasure α 1 n :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (((2 : ℝ) ^ n) ^ p) *
            ∫⁻ u, ∫⁻ z, ENNReal.ofReal (F₀ (z + u) ^ p) ∂volume ∂gaussianMeasure α 1 n := by
            congr 1
            exact lintegral_lintegral_swap
              (((hF₀_meas.comp measurable_add).pow_const p).ennreal_ofReal).aemeasurable
      _ = ENNReal.ofReal (((2 : ℝ) ^ n) ^ p) *
            ∫⁻ u, ∫⁻ w, ENNReal.ofReal (F₀ w ^ p) ∂volume ∂gaussianMeasure α 1 n := by
            congr 1; refine lintegral_congr fun u ↦ ?_
            exact lintegral_add_right_eq_self (fun w ↦ ENNReal.ofReal (F₀ w ^ p)) u
      _ = ENNReal.ofReal (((2 : ℝ) ^ n) ^ p) *
            ∫⁻ w, ENNReal.ofReal (‖f w‖ ^ p * Real.exp (-p * ‖w‖ ^ 2 / (2 * α))) := by
            rw [lintegral_const, gaussianMeasure_univ hα one_pos n, mul_one]
            congr 1
            refine lintegral_congr_ae ?_
            filter_upwards [hf₀_ae] with w hw
            dsimp [F₀]
            rw [← hw, Real.mul_rpow (norm_nonneg _) (Real.exp_nonneg _), ← Real.exp_mul]
            congr 3; ring
  have hrpow_le : eLpNorm (fockProjFun α n f) (ENNReal.ofReal p) (gaussianMeasure α p n) ^ p ≤
      ENNReal.ofReal ((2 : ℝ) ^ n) ^ p *
        eLpNorm f (ENNReal.ofReal p) (gaussianMeasure α p n) ^ p := by
    rw [eLpNorm_rpow_gaussianMeasure_eq_lintegral hα hp0 hPmeas,
      eLpNorm_rpow_gaussianMeasure_eq_lintegral hα hp0 hf_meas,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le]
    calc ENNReal.ofReal ((p / (2 * Real.pi * α)) ^ n) *
          ∫⁻ z, ENNReal.ofReal (‖fockProjFun α n f z‖ ^ p * Real.exp (-p * ‖z‖ ^ 2 / (2 * α)))
        ≤ ENNReal.ofReal ((p / (2 * Real.pi * α)) ^ n) *
            (ENNReal.ofReal (((2 : ℝ) ^ n) ^ p) *
              ∫⁻ w, ENNReal.ofReal (‖f w‖ ^ p * Real.exp (-p * ‖w‖ ^ 2 / (2 * α)))) := by
            gcongr
      _ = ENNReal.ofReal (((2 : ℝ) ^ n) ^ p) * (ENNReal.ofReal ((p / (2 * Real.pi * α)) ^ n) *
            ∫⁻ w, ENNReal.ofReal (‖f w‖ ^ p * Real.exp (-p * ‖w‖ ^ 2 / (2 * α)))) := by
            rw [mul_left_comm]
  have h1p : (1 / p : ℝ) ≥ 0 := by positivity
  have hr := ENNReal.rpow_le_rpow hrpow_le h1p
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ h1p, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    mul_one_div_cancel hp0.ne', ENNReal.rpow_one, ENNReal.rpow_one] at hr

/-- For `f ∈ L^p_α(ℂⁿ)` (`1 ≤ p`, `0 < α`), `fockProjFun α n f` belongs to
`L^p(gaussianMeasure α p n)`. -/
theorem memLp_fockProjFun {α p : ℝ} (hα : 0 < α) (hp : 1 ≤ p) {n : ℕ}
    {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hm : MemLp f (ENNReal.ofReal p) (gaussianMeasure α p n)) :
    MemLp (fockProjFun α n f) (ENNReal.ofReal p) (gaussianMeasure α p n) := by
  rw [MemLp, lt_top_iff_ne_top]
  exact ((eLpNorm_fockProjFun_le hα hp hm).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm.eLpNorm_lt_top)).ne

theorem fockProjFun_congr_ae {α p : ℝ} (hα : 0 < α) (hp : 1 ≤ p) {n : ℕ}
    {f₁ f₂ : EuclideanSpace ℂ (Fin n) → ℂ} (h : f₁ =ᵐ[gaussianMeasure α p n] f₂) :
    fockProjFun α n f₁ = fockProjFun α n f₂ := by
  ext z
  have hvol : f₁ =ᵐ[volume] f₂ :=
    (volume_absolutelyContinuous_gaussianMeasure hα (zero_lt_one.trans_le hp) n).ae_eq h
  have h2 : f₁ =ᵐ[gaussianMeasure α 2 n] f₂ := (withDensity_absolutelyContinuous _ _).ae_eq hvol
  refine integral_congr_ae ?_
  filter_upwards [h2] with w hw
  rw [hw]

theorem fockProjFun_add {α p : ℝ} (hα : 0 < α) (hp : 1 ≤ p) {n : ℕ}
    {f₁ f₂ : EuclideanSpace ℂ (Fin n) → ℂ}
    (h₁ : MemLp f₁ (ENNReal.ofReal p) (gaussianMeasure α p n))
    (h₂ : MemLp f₂ (ENNReal.ofReal p) (gaussianMeasure α p n))
    (z : EuclideanSpace ℂ (Fin n)) :
    fockProjFun α n (f₁ + f₂) z = fockProjFun α n f₁ z + fockProjFun α n f₂ z := by
  simp only [fockProjFun_def, Pi.add_apply, add_mul]
  exact integral_add (integrable_fockProjKernel_of_memLp hα hp h₁ z)
    (integrable_fockProjKernel_of_memLp hα hp h₂ z)

theorem fockProjFun_smul {α : ℝ} {n : ℕ} (c : ℂ) (f : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    fockProjFun α n (c • f) z = c * fockProjFun α n f z := by
  simp only [fockProjFun_def, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c _

end EntireAndBounded

/-! ### 3. Bounded Operator `fockProjCLM`, Reproducing Identity & Anti-Holomorphic Annihilation -/

section ProjectionCLM

private lemma norm_fockProjToLp_le (α p : ℝ) [hα : Fact (0 < α)] [hp : Fact (1 ≤ ENNReal.ofReal p)]
    (n : ℕ) (u : Lp ℂ (ENNReal.ofReal p) (gaussianMeasure α p n)) :
    ‖(memLp_fockProjFun hα.out (ENNReal.one_le_ofReal.mp hp.out) (Lp.memLp u)).toLp
      (fockProjFun α n u)‖ ≤ (2 : ℝ) ^ n * ‖u‖ := by
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.mp hp.out
  rw [Lp.norm_def, Lp.norm_def,
    eLpNorm_congr_ae (memLp_fockProjFun hα.out hp1 (Lp.memLp u)).coeFn_toLp]
  have hle := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp u).eLpNorm_lt_top.ne)
    (eLpNorm_fockProjFun_le hα.out hp1 (Lp.memLp u))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hle
  exact hle

/-- Holomorphic Fock projection `P_{p,α} : L^p_α(ℂⁿ) →L[ℂ] L^p_α(ℂⁿ)` (`1 ≤ p`, `0 < α`). -/
def fockProjCLM (α p : ℝ) [hα : Fact (0 < α)] [hp : Fact (1 ≤ ENNReal.ofReal p)] (n : ℕ) :
    Lp ℂ (ENNReal.ofReal p) (gaussianMeasure α p n) →L[ℂ]
      Lp ℂ (ENNReal.ofReal p) (gaussianMeasure α p n) :=
  let hp1 : 1 ≤ p := ENNReal.one_le_ofReal.mp hp.out
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_fockProjFun hα.out hp1 (Lp.memLp u)).toLp (fockProjFun α n u)
      map_add' := fun u v ↦ Lp.ext <| by
        filter_upwards [(memLp_fockProjFun hα.out hp1 (Lp.memLp (u + v))).coeFn_toLp,
          Lp.coeFn_add ((memLp_fockProjFun hα.out hp1 (Lp.memLp u)).toLp (fockProjFun α n u))
            ((memLp_fockProjFun hα.out hp1 (Lp.memLp v)).toLp (fockProjFun α n v)),
          (memLp_fockProjFun hα.out hp1 (Lp.memLp u)).coeFn_toLp,
          (memLp_fockProjFun hα.out hp1 (Lp.memLp v)).coeFn_toLp] with z hz hadd hz1 hz2
        have hcongr := congrFun (fockProjFun_congr_ae hα.out hp1 (Lp.coeFn_add u v)) z
        simp only [Pi.add_apply] at hadd ⊢
        rw [hz, hcongr, fockProjFun_add hα.out hp1 (Lp.memLp u) (Lp.memLp v) z, hadd, hz1, hz2]
      map_smul' := fun c u ↦ Lp.ext <| by
        filter_upwards [(memLp_fockProjFun hα.out hp1 (Lp.memLp (c • u))).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_fockProjFun hα.out hp1 (Lp.memLp u)).toLp (fockProjFun α n u)),
          (memLp_fockProjFun hα.out hp1 (Lp.memLp u)).coeFn_toLp] with z hz hsmul hzu
        have hcongr := congrFun (fockProjFun_congr_ae hα.out hp1 (Lp.coeFn_smul c u)) z
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at hsmul ⊢
        rw [hz, hcongr, fockProjFun_smul, hsmul, hzu] }
    ((2 : ℝ) ^ n) (norm_fockProjToLp_le α p n)

/-- The operator norm of `fockProjCLM α p n` is at most `2 ^ n`. -/
theorem norm_fockProjCLM_le (α p : ℝ) [Fact (0 < α)] [Fact (1 ≤ ENNReal.ofReal p)] (n : ℕ) :
    ‖fockProjCLM α p n‖ ≤ (2 : ℝ) ^ n :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (norm_fockProjToLp_le α p n)

/-- `fockProjCLM α p n u` agrees `gaussianMeasure α p n`-a.e. with `fockProjFun α n u`. -/
theorem coeFn_fockProjCLM (α p : ℝ) [hα : Fact (0 < α)] [hp : Fact (1 ≤ ENNReal.ofReal p)]
    (n : ℕ) (u : Lp ℂ (ENNReal.ofReal p) (gaussianMeasure α p n)) :
    (fockProjCLM α p n u : EuclideanSpace ℂ (Fin n) → ℂ) =ᵐ[gaussianMeasure α p n]
      fockProjFun α n u :=
  (memLp_fockProjFun hα.out (ENNReal.one_le_ofReal.mp hp.out) (Lp.memLp u)).coeFn_toLp

/-- Every output of `fockProjCLM α p n` lies in `holomorphicFockSubmodule α p n`. -/
theorem fockProjCLM_mem_holomorphicFockSubmodule (α p : ℝ) [hα : Fact (0 < α)]
    [hp : Fact (1 ≤ ENNReal.ofReal p)] (n : ℕ)
    (u : Lp ℂ (ENNReal.ofReal p) (gaussianMeasure α p n)) :
    fockProjCLM α p n u ∈ holomorphicFockSubmodule α p n :=
  mem_holomorphicFockSubmodule_iff.mpr ⟨fockProjFun α n u,
    differentiable_fockProjFun hα.out (ENNReal.one_le_ofReal.mp hp.out) (Lp.memLp u),
    coeFn_fockProjCLM α p n u⟩

private lemma differentiable_inner_right {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) :
    Differentiable ℂ (fun u : EuclideanSpace ℂ (Fin n) ↦ ⟪z, u⟫_ℂ) := by
  have heq : (fun u : EuclideanSpace ℂ (Fin n) ↦ ⟪z, u⟫_ℂ) =
      fun u ↦ ∑ i : Fin n, (EuclideanSpace.equiv (Fin n) ℂ u i) * conj (z i) := by
    ext u
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [RCLike.inner_apply]
  rw [heq]
  exact Differentiable.fun_sum fun i _ ↦
    ((differentiable_apply i).comp (EuclideanSpace.equiv (Fin n) ℂ).differentiable).mul
      (differentiable_const _)

private lemma exp_shift_alg {α : ℝ} (hα : α ≠ 0) {n : ℕ} (z u : EuclideanSpace ℂ (Fin n)) :
    Complex.exp (⟪z + u, z⟫_ℂ / (α : ℂ)) *
        ((Real.exp (-2 * ‖z + u‖ ^ 2 / (2 * α)) : ℝ) : ℂ) =
      Complex.exp (-⟪z, u⟫_ℂ / (α : ℂ)) * ((Real.exp (-2 * ‖u‖ ^ 2 / (2 * α)) : ℝ) : ℂ) := by
  rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hsq : (‖z + u‖ : ℂ) ^ 2 =
      (‖z‖ : ℂ) ^ 2 + ⟪u, z⟫_ℂ + ⟪z, u⟫_ℂ + (‖u‖ : ℂ) ^ 2 := by
    have h1 : ‖z + u‖ ^ 2 = ‖z‖ ^ 2 + 2 * (⟪u, z⟫_ℂ).re + ‖u‖ ^ 2 := by
      rw [norm_add_sq (𝕜 := ℂ) z u, ← inner_conj_symm u z, RCLike.re_to_complex, Complex.conj_re]
    have h2 : (2 : ℂ) * ↑(⟪u, z⟫_ℂ).re = ⟪u, z⟫_ℂ + ⟪z, u⟫_ℂ := by
      rw [← inner_conj_symm z u, Complex.add_conj]; push_cast; ring
    rw [← Complex.ofReal_pow, h1]; push_cast; rw [h2]; ring
  have hzz : ⟪z, z⟫_ℂ = (‖z‖ : ℂ) ^ 2 := by
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) z
    simpa only [Complex.coe_algebraMap, Complex.ofReal_pow] using h
  rw [inner_add_left (𝕜 := ℂ), hzz]
  push_cast
  rw [hsq]
  field_simp [hα]
  ring

/-- Reproducing property of `fockProjFun`: for any entire function `g ∈ L^p_α(ℂⁿ)` (`1 ≤ p`,
`0 < α`), `fockProjFun α n g = g`. -/
theorem fockProjFun_entire_eq_self {α p : ℝ} (hα : 0 < α) (hp : 1 ≤ p) {n : ℕ}
    {g : EuclideanSpace ℂ (Fin n) → ℂ} (hg : Differentiable ℂ g)
    (hm : MemLp g (ENNReal.ofReal p) (gaussianMeasure α p n)) :
    fockProjFun α n g = g := by
  ext z
  have hint := integrable_fockProjKernel_of_memLp hα hp hm z
  let G : EuclideanSpace ℂ (Fin n) → ℂ := fun u ↦ g (z + u) * Complex.exp (-⟪z, u⟫_ℂ / (α : ℂ))
  have hG_diff : Differentiable ℂ G := by
    have hexp : Differentiable ℂ (fun u : EuclideanSpace ℂ (Fin n) ↦ -⟪z, u⟫_ℂ / (α : ℂ)) := by
      have heq : (fun u : EuclideanSpace ℂ (Fin n) ↦ -⟪z, u⟫_ℂ / (α : ℂ)) =
          fun u ↦ ⟪z, u⟫_ℂ * (-(α : ℂ)⁻¹) := by ext u; ring
      rw [heq]
      exact (differentiable_inner_right z).mul (differentiable_const (-(α : ℂ)⁻¹))
    exact (hg.comp (differentiable_id.const_add z)).mul hexp.cexp
  have hint_vol : Integrable (fun w ↦ Real.exp (-2 * ‖w‖ ^ 2 / (2 * α)) •
      (g w * Complex.exp (⟪w, z⟫_ℂ / (α : ℂ)))) volume :=
    (integrable_gaussianMeasure_iff hα two_pos n).mp hint
  have hint_G : Integrable G (gaussianMeasure α 2 n) := by
    rw [integrable_gaussianMeasure_iff hα two_pos n]
    refine (((measurePreserving_add_left volume z).integrable_comp_emb
      (Homeomorph.addLeft z).measurableEmbedding).mpr hint_vol).congr (ae_of_all _ fun u ↦ ?_)
    change ((Real.exp (-2 * ‖z + u‖ ^ 2 / (2 * α)) : ℝ) : ℂ) *
        (g (z + u) * Complex.exp (⟪z + u, z⟫_ℂ / (α : ℂ))) =
      Real.exp (-2 * ‖u‖ ^ 2 / (2 * α)) • G u
    rw [Complex.real_smul]
    calc ((Real.exp (-2 * ‖z + u‖ ^ 2 / (2 * α)) : ℝ) : ℂ) *
          (g (z + u) * Complex.exp (⟪z + u, z⟫_ℂ / (α : ℂ)))
        = g (z + u) * (Complex.exp (⟪z + u, z⟫_ℂ / (α : ℂ)) *
            ((Real.exp (-2 * ‖z + u‖ ^ 2 / (2 * α)) : ℝ) : ℂ)) := by ring
      _ = g (z + u) * (Complex.exp (-⟪z, u⟫_ℂ / (α : ℂ)) *
            ((Real.exp (-2 * ‖u‖ ^ 2 / (2 * α)) : ℝ) : ℂ)) := by rw [exp_shift_alg hα.ne' z u]
      _ = ((Real.exp (-2 * ‖u‖ ^ 2 / (2 * α)) : ℝ) : ℂ) * G u := by dsimp [G]; ring
  rw [fockProjFun_def, integral_gaussianMeasure hα two_pos n,
    ← integral_add_left_eq_self _ z]
  have heq : (∫ u, Real.exp (-2 * ‖z + u‖ ^ 2 / (2 * α)) •
        (g (z + u) * Complex.exp (⟪z + u, z⟫_ℂ / (α : ℂ)))) =
      ∫ u, Real.exp (-2 * ‖u‖ ^ 2 / (2 * α)) • G u := by
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    simp only [Complex.real_smul]
    calc ((Real.exp (-2 * ‖z + u‖ ^ 2 / (2 * α)) : ℝ) : ℂ) *
          (g (z + u) * Complex.exp (⟪z + u, z⟫_ℂ / (α : ℂ)))
        = g (z + u) * (Complex.exp (⟪z + u, z⟫_ℂ / (α : ℂ)) *
            ((Real.exp (-2 * ‖z + u‖ ^ 2 / (2 * α)) : ℝ) : ℂ)) := by ring
      _ = g (z + u) * (Complex.exp (-⟪z, u⟫_ℂ / (α : ℂ)) *
            ((Real.exp (-2 * ‖u‖ ^ 2 / (2 * α)) : ℝ) : ℂ)) := by rw [exp_shift_alg hα.ne' z u]
      _ = ((Real.exp (-2 * ‖u‖ ^ 2 / (2 * α)) : ℝ) : ℂ) * G u := by dsimp [G]; ring
  rw [heq, ← integral_gaussianMeasure hα two_pos n G,
    integral_entire_gaussianMeasure_eq_zero hα two_pos hG_diff hint_G]
  simp [G]

/-- Anti-holomorphic annihilation: for any entire `h ∈ L^p_α(ℂⁿ)` (`1 ≤ p`, `0 < α`) with
`h 0 = 0`, `fockProjFun α n (fun w ↦ conj (h w)) = 0`. -/
theorem fockProjFun_conj_entire_eq_zero {α p : ℝ} (hα : 0 < α) (hp : 1 ≤ p) {n : ℕ}
    {h : EuclideanSpace ℂ (Fin n) → ℂ} (hh : Differentiable ℂ h) (hh0 : h 0 = 0)
    (hm : MemLp h (ENNReal.ofReal p) (gaussianMeasure α p n)) :
    fockProjFun α n (fun w ↦ conj (h w)) = 0 := by
  ext z
  have hm_conj : MemLp (fun w ↦ conj (h w)) (ENNReal.ofReal p) (gaussianMeasure α p n) := by
    have hmeas_conj := Complex.continuous_conj.comp_aestronglyMeasurable hm.aestronglyMeasurable
    have heq : eLpNorm (fun w ↦ conj (h w)) (ENNReal.ofReal p) (gaussianMeasure α p n) =
        eLpNorm h (ENNReal.ofReal p) (gaussianMeasure α p n) :=
      eLpNorm_congr_norm_ae hmeas_conj hm.aestronglyMeasurable
        (ae_of_all _ fun w ↦ by rw [Complex.norm_conj])
    rw [MemLp, heq]
    exact hm.eLpNorm_lt_top
  have hint := integrable_fockProjKernel_of_memLp hα hp hm_conj z
  let H : EuclideanSpace ℂ (Fin n) → ℂ := fun w ↦ h w * Complex.exp (⟪z, w⟫_ℂ / (α : ℂ))
  have hH_diff : Differentiable ℂ H := by
    have hexp : Differentiable ℂ (fun w : EuclideanSpace ℂ (Fin n) ↦ ⟪z, w⟫_ℂ / (α : ℂ)) := by
      have heq : (fun w : EuclideanSpace ℂ (Fin n) ↦ ⟪z, w⟫_ℂ / (α : ℂ)) =
          fun w ↦ ⟪z, w⟫_ℂ * ((α : ℂ)⁻¹) := by ext w; ring
      rw [heq]
      exact (differentiable_inner_right z).mul (differentiable_const ((α : ℂ)⁻¹))
    exact hh.mul hexp.cexp
  have hint_H : Integrable H (gaussianMeasure α 2 n) := by
    have hconj := (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hint
    refine hconj.congr (ae_of_all _ fun w ↦ ?_)
    change conj (conj (h w) * Complex.exp (⟪w, z⟫_ℂ / (α : ℂ))) = H w
    simp only [map_mul, Complex.conj_conj, ← Complex.exp_conj, map_div₀, Complex.conj_ofReal,
      inner_conj_symm, H]
  have hconj_int : conj (fockProjFun α n (fun w ↦ conj (h w)) z) =
      ∫ w, H w ∂gaussianMeasure α 2 n := by
    rw [fockProjFun_def, ← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    simp only [map_mul, Complex.conj_conj, ← Complex.exp_conj, map_div₀, Complex.conj_ofReal,
      inner_conj_symm, H]
  rw [integral_entire_gaussianMeasure_eq_zero hα two_pos hH_diff hint_H] at hconj_int
  have hH0 : H 0 = 0 := by simp [H, hh0]
  rw [hH0] at hconj_int
  have h0 := congrArg conj hconj_int
  simpa only [Complex.conj_conj, map_zero, Pi.zero_apply] using h0

/-- `fockProjCLM α p n` acts as the identity on `holomorphicFockSubmodule α p n`. -/
theorem fockProjCLM_of_mem_holomorphicFockSubmodule (α p : ℝ) [hα : Fact (0 < α)]
    [hp : Fact (1 ≤ ENNReal.ofReal p)] (n : ℕ)
    {u : Lp ℂ (ENNReal.ofReal p) (gaussianMeasure α p n)}
    (hu : u ∈ holomorphicFockSubmodule α p n) :
    fockProjCLM α p n u = u := by
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.mp hp.out
  obtain ⟨g, hg, hae⟩ := mem_holomorphicFockSubmodule_iff.mp hu
  have hmg : MemLp g (ENNReal.ofReal p) (gaussianMeasure α p n) := (Lp.memLp u).ae_eq hae
  refine Lp.ext ?_
  filter_upwards [coeFn_fockProjCLM α p n u, hae] with z h1 h2
  have heq := congrFun (fockProjFun_congr_ae hα.out hp1 hae) z
  rw [fockProjFun_entire_eq_self hα.out hp1 hg hmg] at heq
  rw [h1, heq, h2]

/-- Idempotence of `fockProjCLM α p n`. -/
@[simp]
theorem fockProjCLM_idem (α p : ℝ) [Fact (0 < α)] [Fact (1 ≤ ENNReal.ofReal p)] (n : ℕ)
    (u : Lp ℂ (ENNReal.ofReal p) (gaussianMeasure α p n)) :
    fockProjCLM α p n (fockProjCLM α p n u) = fockProjCLM α p n u :=
  fockProjCLM_of_mem_holomorphicFockSubmodule α p n
    (fockProjCLM_mem_holomorphicFockSubmodule α p n u)

end ProjectionCLM

end Papers.arxiv_2605_23256
